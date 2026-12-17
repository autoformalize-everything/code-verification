/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
public meta import Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
meta import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
public meta import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval -- proof-setup: allow-public-import

/-!
# Elaboration-Time Literal `CertTable` Emitter

Evaluates a topologically ordered `List NodeSkel` at elaboration time using compiled Lean
(`meta` phase — zero `unsafe`, zero axioms) to emit shared DAG `DY.Bytes` terms, deduplicated
RLE-compressed `HwBytes` literals, literal `BinTree CertNode` and `Trie Nat` trees, and
kernel-checked `IdTreeSound` proofs via `Table.Defs.idTreeSound_of_cert`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder

open DY.Libsignal (HwBytes)

@[expose] def b00 : HwBytes := [0x00#8]
@[expose] def b01 : HwBytes := [0x01#8]
@[expose] def b02 : HwBytes := [0x02#8]
@[expose] def b03 : HwBytes := [0x03#8]
@[expose] def b05 : HwBytes := [0x05#8]
@[expose] def b08 : HwBytes := [0x08#8]
@[expose] def bU32_0 : HwBytes := [0x00#8, 0x00#8, 0x00#8, 0x00#8]
@[expose] def bU32_1 : HwBytes := [0x01#8, 0x00#8, 0x00#8, 0x00#8]
@[expose] def bU32_2 : HwBytes := [0x02#8, 0x00#8, 0x00#8, 0x00#8]
@[expose] def bZ32 : HwBytes := List.replicate 32 0x00#8
@[expose] def bFF32 : HwBytes := List.replicate 32 0xff#8
@[expose] def bAlice : HwBytes := [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8]
@[expose] def bBob : HwBytes := [0x62#8, 0x6f#8, 0x62#8]
@[expose] def bPqxdhInfo : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x54#8, 0x65#8, 0x78#8, 0x74#8, 0x5f#8,
   0x58#8, 0x32#8, 0x35#8, 0x35#8, 0x31#8, 0x39#8, 0x5f#8, 0x53#8, 0x48#8, 0x41#8, 0x2d#8, 0x32#8,
   0x35#8, 0x36#8, 0x5f#8, 0x43#8, 0x52#8, 0x59#8, 0x53#8, 0x54#8, 0x41#8, 0x4c#8, 0x53#8, 0x2d#8,
   0x4b#8, 0x59#8, 0x42#8, 0x45#8, 0x52#8, 0x2d#8, 0x31#8, 0x30#8, 0x32#8, 0x34#8]
@[expose] def bRatchetInfo : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x52#8, 0x61#8, 0x74#8, 0x63#8, 0x68#8,
   0x65#8, 0x74#8]
@[expose] def bMsgKeysInfo : HwBytes :=
  [0x57#8, 0x68#8, 0x69#8, 0x73#8, 0x70#8, 0x65#8, 0x72#8, 0x4d#8, 0x65#8, 0x73#8, 0x73#8, 0x61#8,
   0x67#8, 0x65#8, 0x4b#8, 0x65#8, 0x79#8, 0x73#8]

open Lean (Name Environment Expr Level mkConst mkNatLit mkApp mkApp2 mkApp3 mkAppN getEnv getCurrNamespace)
open Lean.Elab.Command (CommandElabM liftCoreM)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement (OpaqueSymbolSemantics Ghost)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (Trie emptyTrie trieInsert hashTermNat)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.Defs
  (BinTree NodeSkel CertNode CertTable
   skelChildren skelTerm skelEval btMapTerm btMapSkelTerm btMapTerm_branch)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tDh tKdf tSym tTr8 tVar
   tKemPk tKemEnc tKemSS tVk tSig
   tSInit tSSendSt tSSendK tSSendM tSRecvSt tSRecvK tSChain tTrW)

private meta def btInsertMeta {α : Type} : Nat → BinTree α → Nat → α → BinTree α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, k, v =>
    if k % 2 == 0 then .branch (btInsertMeta d .empty (k / 2) v) .empty
    else .branch .empty (btInsertMeta d .empty (k / 2) v)
  | d + 1, .leaf _, k, v =>
    if k % 2 == 0 then .branch (btInsertMeta d .empty (k / 2) v) .empty
    else .branch .empty (btInsertMeta d .empty (k / 2) v)
  | d + 1, .branch lo hi, k, v =>
    if k % 2 == 0 then .branch (btInsertMeta d lo (k / 2) v) hi
    else .branch lo (btInsertMeta d hi (k / 2) v)

private meta def bv8Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
private meta def hwBytesTy : Expr := mkApp (mkConst ``List [Level.zero]) bv8Ty
private meta def natTy : Expr := mkConst ``Nat
private meta def certNodeTy : Expr := mkConst ``CertNode
private meta def binTreeCertTy : Expr := mkApp (mkConst ``BinTree) certNodeTy
private meta def dyBytesTy : Expr :=
  mkApp (mkConst ``DY.Bytes) (mkConst ``DY.Libsignal.Composed.instBytesFunctor_symbolic)
private meta def binTreeBytesTy : Expr := mkApp (mkConst ``BinTree) dyBytesTy
private meta def trieNatTy : Expr := mkApp (mkConst ``Trie) natTy

private meta def mkBv8 (b : BitVec 8) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b.toNat)

private meta def mkU8 (u : UInt8) : Expr := mkApp (mkConst ``UInt8.ofNat) (mkNatLit u.toNat)
private meta def mkU32 (u : UInt32) : Expr := mkApp (mkConst ``UInt32.ofNat) (mkNatLit u.toNat)

private meta def mkLitList (bs : List (BitVec 8)) : Expr :=
  bs.foldr (fun b acc => mkApp3 (mkConst ``List.cons [Level.zero]) bv8Ty (mkBv8 b) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) bv8Ty)

private meta def mkHwBytesExpr (bs : HwBytes) : Expr :=
  let rec runs (acc : List (BitVec 8 × Nat)) : List (BitVec 8) → List (BitVec 8 × Nat)
    | [] => acc.reverse
    | b :: rest =>
      match acc with
      | (b0, n) :: tl => if b0 == b then runs ((b0, n + 1) :: tl) rest else runs ((b, 1) :: acc) rest
      | [] => runs [(b, 1)] rest
  let rec build (litAcc : List (BitVec 8)) (chunks : List Expr) : List (BitVec 8 × Nat) → List Expr
    | [] =>
      let cs := if litAcc.isEmpty then chunks else mkLitList litAcc.reverse :: chunks
      cs.reverse
    | (b, n) :: rest =>
      if n ≥ 8 then
        let cs := if litAcc.isEmpty then chunks else mkLitList litAcc.reverse :: chunks
        let rep := mkApp3 (mkConst ``List.replicate [Level.zero]) bv8Ty (mkNatLit n) (mkBv8 b)
        build [] (rep :: cs) rest
      else
        build (List.replicate n b ++ litAcc) chunks rest
  match build [] [] (runs [] bs) with
  | [] => mkApp (mkConst ``List.nil [Level.zero]) bv8Ty
  | [e] => e
  | e :: es => es.foldl (fun acc x => mkApp3 (mkConst ``List.append [Level.zero]) bv8Ty acc x) e

private meta def mkNatListExpr (xs : List Nat) : Expr :=
  xs.foldr (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) natTy (mkNatLit n) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) natTy)

private meta def mkTrieExpr : Trie Nat → Expr
  | .leaf xs => mkApp2 (mkConst ``Trie.leaf) natTy (mkNatListExpr xs)
  | .branch lo hi => mkApp3 (mkConst ``Trie.branch) natTy (mkTrieExpr lo) (mkTrieExpr hi)

private meta def fieldItemTy : Expr := mkConst ``DY.TrWire.FieldItem

private meta def mkPbValueExpr : DY.TrWire.PbValue → Expr
  | .varint n => mkApp (mkConst ``DY.TrWire.PbValue.varint) (mkNatLit n)
  | .bytes b => mkApp (mkConst ``DY.TrWire.PbValue.bytes) (mkHwBytesExpr b)
  | .unknown wt p =>
    mkApp2 (mkConst ``DY.TrWire.PbValue.unknown) (mkNatLit wt) (mkHwBytesExpr p)

private meta def mkFieldItemExpr : DY.TrWire.FieldItem → Expr
  | .known tag kp vp =>
    mkApp3 (mkConst ``DY.TrWire.FieldItem.known) (mkNatLit tag) (mkNatLit kp) (mkNatLit vp)
  | .extra tag val kp vp =>
    mkAppN (mkConst ``DY.TrWire.FieldItem.extra)
      #[mkNatLit tag, mkPbValueExpr val, mkNatLit kp, mkNatLit vp]

private meta def mkEncodingVariationExpr (ev : DY.TrWire.EncodingVariation) : Expr :=
  if ev == DY.TrWire.canonicalVariation then
    mkConst ``DY.TrWire.canonicalVariation
  else
    let fs := ev.fields.foldr
      (fun f acc => mkApp3 (mkConst ``List.cons [Level.zero]) fieldItemTy (mkFieldItemExpr f) acc)
      (mkApp (mkConst ``List.nil [Level.zero]) fieldItemTy)
    mkAppN (mkConst ``DY.TrWire.EncodingVariation.mk)
      #[mkNatLit ev.versionLowNibble, mkHwBytesExpr ev.ratchetKeyTrailingBytes,
        mkNatLit ev.counterHigh, mkNatLit ev.previousCounterHigh, fs]

private meta def mkTermExpr (tNames : Array Name) (litExpr : HwBytes → Expr) : NodeSkel → Expr
  | .rnd ts sz => mkApp2 (mkConst ``tRnd) (mkNatLit ts) (mkNatLit sz)
  | .lit bs => mkApp (mkConst ``tLit) (litExpr bs)
  | .cat l r => mkApp2 (mkConst ``tCat) (mkConst tNames[l]!) (mkConst tNames[r]!)
  | .dhPk s => mkApp (mkConst ``tDhPk) (mkConst tNames[s]!)
  | .dh p s => mkApp2 (mkConst ``tDh) (mkConst tNames[p]!) (mkConst tNames[s]!)
  | .kdf a b => mkApp2 (mkConst ``tKdf) (mkConst tNames[a]!) (mkConst tNames[b]!)
  | .sym k iv m => mkApp3 (mkConst ``tSym) (mkConst tNames[k]!) (mkConst tNames[iv]!) (mkConst tNames[m]!)
  | .tr8 a => mkApp (mkConst ``tTr8) (mkConst tNames[a]!)
  | .var k t v =>
    mkApp3 (mkConst ``tVar) (mkConst tNames[k]!)
      (mkApp2 (mkConst ``Fin.ofNat) (mkNatLit 8) (mkNatLit t.val))
      (mkApp2 (mkConst ``Fin.ofNat) (mkNatLit 4) (mkNatLit v.val))
  | .kemPk s => mkApp (mkConst ``tKemPk) (mkConst tNames[s]!)
  | .kemEnc p e => mkApp2 (mkConst ``tKemEnc) (mkConst tNames[p]!) (mkConst tNames[e]!)
  | .kemSS p e => mkApp2 (mkConst ``tKemSS) (mkConst tNames[p]!) (mkConst tNames[e]!)
  | .vk s => mkApp (mkConst ``tVk) (mkConst tNames[s]!)
  | .sig s n m => mkApp3 (mkConst ``tSig) (mkConst tNames[s]!) (mkConst tNames[n]!) (mkConst tNames[m]!)
  | .sInit a p => mkApp2 (mkConst ``tSInit) (mkConst tNames[a]!) (mkConst tNames[p]!)
  | .sSendSt a b => mkApp2 (mkConst ``tSSendSt) (mkConst tNames[a]!) (mkConst tNames[b]!)
  | .sSendK a b => mkApp2 (mkConst ``tSSendK) (mkConst tNames[a]!) (mkConst tNames[b]!)
  | .sSendM a b => mkApp2 (mkConst ``tSSendM) (mkConst tNames[a]!) (mkConst tNames[b]!)
  | .sRecvSt a b => mkApp2 (mkConst ``tSRecvSt) (mkConst tNames[a]!) (mkConst tNames[b]!)
  | .sRecvK a b => mkApp2 (mkConst ``tSRecvK) (mkConst tNames[a]!) (mkConst tNames[b]!)
  | .sChain a p idx =>
    mkApp3 (mkConst ``tSChain) (mkConst tNames[a]!) (mkConst tNames[p]!) (mkConst tNames[idx]!)
  | .trW ver rk cnt pcnt ct pq ev =>
    mkAppN (mkConst ``tTrW)
      #[mkU8 ver, mkConst tNames[rk]!, mkU32 cnt, mkU32 pcnt,
        mkConst tNames[ct]!, mkConst tNames[pq]!, mkEncodingVariationExpr ev]

private meta def mkSkelExpr (litExpr : HwBytes → Expr) : NodeSkel → Expr
  | .rnd ts sz => mkApp2 (mkConst ``NodeSkel.rnd) (mkNatLit ts) (mkNatLit sz)
  | .lit bs => mkApp (mkConst ``NodeSkel.lit) (litExpr bs)
  | .cat l r => mkApp2 (mkConst ``NodeSkel.cat) (mkNatLit l) (mkNatLit r)
  | .dhPk s => mkApp (mkConst ``NodeSkel.dhPk) (mkNatLit s)
  | .dh p s => mkApp2 (mkConst ``NodeSkel.dh) (mkNatLit p) (mkNatLit s)
  | .kdf a b => mkApp2 (mkConst ``NodeSkel.kdf) (mkNatLit a) (mkNatLit b)
  | .sym k iv m => mkApp3 (mkConst ``NodeSkel.sym) (mkNatLit k) (mkNatLit iv) (mkNatLit m)
  | .tr8 a => mkApp (mkConst ``NodeSkel.tr8) (mkNatLit a)
  | .var k t v =>
    mkApp3 (mkConst ``NodeSkel.var) (mkNatLit k)
      (mkApp2 (mkConst ``Fin.ofNat) (mkNatLit 8) (mkNatLit t.val))
      (mkApp2 (mkConst ``Fin.ofNat) (mkNatLit 4) (mkNatLit v.val))
  | .kemPk s => mkApp (mkConst ``NodeSkel.kemPk) (mkNatLit s)
  | .kemEnc p e => mkApp2 (mkConst ``NodeSkel.kemEnc) (mkNatLit p) (mkNatLit e)
  | .kemSS p e => mkApp2 (mkConst ``NodeSkel.kemSS) (mkNatLit p) (mkNatLit e)
  | .vk s => mkApp (mkConst ``NodeSkel.vk) (mkNatLit s)
  | .sig s n m => mkApp3 (mkConst ``NodeSkel.sig) (mkNatLit s) (mkNatLit n) (mkNatLit m)
  | .sInit a p => mkApp2 (mkConst ``NodeSkel.sInit) (mkNatLit a) (mkNatLit p)
  | .sSendSt a b => mkApp2 (mkConst ``NodeSkel.sSendSt) (mkNatLit a) (mkNatLit b)
  | .sSendK a b => mkApp2 (mkConst ``NodeSkel.sSendK) (mkNatLit a) (mkNatLit b)
  | .sSendM a b => mkApp2 (mkConst ``NodeSkel.sSendM) (mkNatLit a) (mkNatLit b)
  | .sRecvSt a b => mkApp2 (mkConst ``NodeSkel.sRecvSt) (mkNatLit a) (mkNatLit b)
  | .sRecvK a b => mkApp2 (mkConst ``NodeSkel.sRecvK) (mkNatLit a) (mkNatLit b)
  | .sChain a p idx => mkApp3 (mkConst ``NodeSkel.sChain) (mkNatLit a) (mkNatLit p) (mkNatLit idx)
  | .trW ver rk cnt pcnt ct pq ev =>
    mkAppN (mkConst ``NodeSkel.trW)
      #[mkU8 ver, mkNatLit rk, mkU32 cnt, mkU32 pcnt,
        mkNatLit ct, mkNatLit pq, mkEncodingVariationExpr ev]

private meta def mkBinTreeExpr (ndExprs : Array Expr) : BinTree Nat → Expr
  | .empty => mkApp (mkConst ``BinTree.empty) certNodeTy
  | .leaf id => mkApp2 (mkConst ``BinTree.leaf) certNodeTy ndExprs[id]!
  | .branch lo hi =>
    mkApp3 (mkConst ``BinTree.branch) certNodeTy
      (mkBinTreeExpr ndExprs lo) (mkBinTreeExpr ndExprs hi)

private meta def exprMaxHeight (env : Environment) (e : Expr) : UInt32 :=
  e.foldConsts 0 fun c acc =>
    match env.find? c with
    | some (.defnInfo d) =>
      match d.hints with
      | .regular h => max acc h
      | _ => acc
    | _ => acc

private meta def addExposedDef (declName : Name) (ty val : Expr) : CommandElabM Unit := do
  let env ← getEnv
  let h := exprMaxHeight env val + 1
  liftCoreM <| Lean.addDecl
    (.defnDecl {
      name := declName
      levelParams := []
      type := ty
      value := val
      hints := .regular h
      safety := .safe
    }) (forceExpose := true)

private meta def addCheckedThm (declName : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| Lean.addDecl
    (.thmDecl {
      name := declName
      levelParams := []
      type := ty
      value := val
    })

/-- Emit `<ns>.<pfx>Table : CertTable`, `<ns>.<pfx>_idTree`, `<ns>.<pfx>_sub_*`, and
`<ns>.<pfx>_wire : btMapTerm = btMapSkelTerm` from `skels`, using compiled native evaluation
strictly to construct the literal terms, then kernel-checking `btMapTerm` (`rfl`). -/
meta def emitCertTable (pfx : String) (d hashDepth splitDepth : Nat)
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (skels : List NodeSkel) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let mut terms : Array DY.Bytes := #[]
  let mut bytesArr : Array HwBytes := #[]
  let mut hmArr : Array Bool := #[]
  let mut idTreeNat : BinTree Nat := .empty
  let mut hashTrie : Trie Nat := emptyTrie hashDepth
  let mut bytesMap : Std.HashMap HwBytes Name := {}
  let mut tNames : Array Name := #[]
  let mut bNames : Array Name := #[]
  let mut ndExprs : Array Expr := #[]
  let mut nextB : Nat := 0
  let getBytesName (bs : HwBytes) (bm : Std.HashMap HwBytes Name) (nb : Nat) :
      CommandElabM (Name × Std.HashMap HwBytes Name × Nat) := do
    match bm.get? bs with
    | some nm => return (nm, bm, nb)
    | none =>
      let nm := ns ++ Name.mkSimple s!"{pfx}_b_{nb}"
      addExposedDef nm hwBytesTy (mkHwBytesExpr bs)
      return (nm, bm.insert bs nm, nb + 1)
  let cap := 2 ^ d
  if skels.length > cap then
    Lean.throwError "emitCertTable ({pfx}): {skels.length} skeletons exceed depth-{d} capacity ({cap})"
  for (sk, id) in skels.zipIdx do
    for c in skelChildren sk do
      if c ≥ id then
        Lean.throwError "emitCertTable ({pfx}): node {id} references non-earlier child {c} (must be < {id})"
    let term := skelTerm (fun c => terms.getD c (tRnd 0 0)) sk
    let (bs, hm) := skelEval i S g term (fun c => bytesArr[c]!) sk
    terms := terms.push term
    bytesArr := bytesArr.push bs
    hmArr := hmArr.push hm
    idTreeNat := btInsertMeta d idTreeNat id id
    hashTrie := trieInsert hashTrie (hashTermNat 4 term) id
    let mut litName? : Option Name := none
    if let .lit lbs := sk then
      let (lnm, bm', nb') ← getBytesName lbs bytesMap nextB
      bytesMap := bm'; nextB := nb'; litName? := some lnm
    let (bnm, bm', nb') ← getBytesName bs bytesMap nextB
    bytesMap := bm'; nextB := nb'
    let litLookup (lbs : HwBytes) : Expr :=
      match litName? with
      | some nm => mkConst nm
      | none => mkHwBytesExpr lbs
    let tnm := ns ++ Name.mkSimple s!"{pfx}_t_{id}"
    addExposedDef tnm dyBytesTy (mkTermExpr tNames litLookup sk)
    tNames := tNames.push tnm
    bNames := bNames.push bnm
    let nd := mkAppN (mkConst ``CertNode.mk)
      #[mkNatLit id, mkConst tnm, mkSkelExpr litLookup sk, mkConst bnm,
        mkConst (if hm then ``Bool.true else ``Bool.false)]
    ndExprs := ndExprs.push nd
  let idTreeName := ns ++ Name.mkSimple s!"{pfx}_idTree"
  let rec emitSub (depth : Nat) (tag : String) (tr : BinTree Nat) :
      CommandElabM (Expr × List (Name × Expr)) := do
    match depth, tr with
    | 0, _ =>
      let nm := ns ++ Name.mkSimple s!"{pfx}_sub_{tag}"
      addExposedDef nm binTreeCertTy (mkBinTreeExpr ndExprs tr)
      return (mkConst nm, [(nm, mkConst nm)])
    | dp + 1, .branch lo hi =>
      let (loE, loLs) ← emitSub dp (tag ++ "0") lo
      let (hiE, hiLs) ← emitSub dp (tag ++ "1") hi
      return (mkApp3 (mkConst ``BinTree.branch) certNodeTy loE hiE, loLs ++ hiLs)
    | _, _ =>
      let nm := ns ++ Name.mkSimple s!"{pfx}_sub_{tag}"
      addExposedDef nm binTreeCertTy (mkBinTreeExpr ndExprs tr)
      return (mkConst nm, [(nm, mkConst nm)])
  let (idTreeVal, _subs) ← emitSub splitDepth "" idTreeNat
  addExposedDef idTreeName binTreeCertTy idTreeVal
  let idTreeC := mkConst idTreeName
  let hashTrieName := ns ++ Name.mkSimple s!"{pfx}_hashTrie"
  addExposedDef hashTrieName trieNatTy (mkTrieExpr hashTrie)
  let tableName := ns ++ Name.mkSimple s!"{pfx}Table"
  addExposedDef tableName (mkConst ``CertTable)
    (mkApp3 (mkConst ``CertTable.mk) (mkNatLit d) idTreeC (mkConst hashTrieName))
  let rec proveWire (depth : Nat) (tag : String) (tr : BinTree Nat) :
      CommandElabM (Expr × Expr) := do
    match depth, tr with
    | dp + 1, .branch lo hi =>
      let (loE, loW) ← proveWire dp (tag ++ "0") lo
      let (hiE, hiW) ← proveWire dp (tag ++ "1") hi
      let brE := mkApp3 (mkConst ``BinTree.branch) certNodeTy loE hiE
      let wPf := mkAppN (mkConst ``btMapTerm_branch) #[mkNatLit d, idTreeC, loE, hiE, loW, hiW]
      return (brE, wPf)
    | _, _ =>
      let subNm := ns ++ Name.mkSimple s!"{pfx}_sub_{tag}"
      let subE := mkConst subNm
      let wNm := ns ++ Name.mkSimple s!"{pfx}_wire_{tag}"
      let wLhs := mkApp (mkConst ``btMapTerm) subE
      let wRhs := mkApp3 (mkConst ``btMapSkelTerm) (mkNatLit d) idTreeC subE
      addCheckedThm wNm (mkApp3 (mkConst ``Eq [Level.one]) binTreeBytesTy wLhs wRhs)
        (mkApp2 (mkConst ``Eq.refl [Level.one]) binTreeBytesTy wLhs)
      return (subE, mkConst wNm)
  let (_, wirePf) ← proveWire splitDepth "" idTreeNat
  let wireName := ns ++ Name.mkSimple s!"{pfx}_wire"
  let wireLhs := mkApp (mkConst ``btMapTerm) idTreeC
  let wireRhs := mkApp3 (mkConst ``btMapSkelTerm) (mkNatLit d) idTreeC idTreeC
  addCheckedThm wireName (mkApp3 (mkConst ``Eq [Level.one]) binTreeBytesTy wireLhs wireRhs) wirePf

end Symbolic.Proofs.Tests.CliNonvacuity.Table.Builder
