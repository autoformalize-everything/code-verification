/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.Core.Dfrac
public import ProofLib.Sep.Tree
public import ProofLib.Sep.SpatialPlanner
import ProofLib.Pure.Bytes
public meta import Lean
public meta import AsmCore.Pure.Bytes
public meta import ProofLib.Core.Dfrac
public meta import ProofLib.Sep.Tree
public meta import ProofLib.Sep.SpatialPlanner
public meta import ProofLib.BV.SliceSmt

/-!
# Architecture-Neutral Reflected Spatial Tactics Core (`ProofLib.Sep.TacticsCore`)

- **Layer / Role**: Untrusted separation-logic proof automation (`ProofLib:Proof`, zero ISA-specific
  imports, zero recursive framing typeclasses).
- **Purpose**: Provides the shared `MetaM` spatial reflection engine and tactics (`sep_perm`,
  `sep_cancel`, `sep_frame`, `sep_frame!`, `sep_rw`, `sep_apply`) dispatching dynamically over
  every separation logic registered via `AtomSep.registerSepOps`.
-/

@[expose] public section

namespace AtomSep

theorem bv64_rfl (x : BitVec 64) : x = x := rfl

theorem byteList_rfl (bs : List (BitVec 8)) : bs = bs := rfl

theorem dfrac_rfl (dq : Dfrac) : dq = dq := rfl

theorem nat_rfl (n : Nat) : n = n := rfl

theorem nat_max_eq_max (a b : Nat) : Nat.max a b = max a b := rfl

theorem nat_min_eq_min (a b : Nat) : Nat.min a b = min a b := rfl

theorem bv64_ofNat_toNat (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat]; rfl

theorem bv64_add_ofNat_add (base : BitVec 64) (a b : Nat) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem bv64_eq_add_zero (base addr : BitVec 64) (h : base + BitVec.ofNat 64 0 = addr) :
    base = addr := by
  rw [← h]; exact (BitVec.add_zero base).symm

theorem bv64_canon_zero (x : BitVec 64) : x = x + BitVec.ofNat 64 0 :=
  (BitVec.add_zero x).symm

theorem bv64_canon_add (e root : BitVec 64) (k1 : Nat) (rhs : BitVec 64) (kOut : Nat)
    (h1 : e = root + BitVec.ofNat 64 k1)
    (hsum : BitVec.ofNat 64 k1 + rhs = BitVec.ofNat 64 kOut) :
    e + rhs = root + BitVec.ofNat 64 kOut := by
  rw [h1, BitVec.add_assoc, hsum]

theorem bv64_canon_sub (e root : BitVec 64) (k1 : Nat) (rhs : BitVec 64) (kOut : Nat)
    (h1 : e = root + BitVec.ofNat 64 k1)
    (hdiff : BitVec.ofNat 64 k1 - rhs = BitVec.ofNat 64 kOut) :
    e - rhs = root + BitVec.ofNat 64 kOut := by
  rw [h1, BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg, hdiff]

theorem bv64_canon_eq (a b rootA rootB : BitVec 64) (k : Nat)
    (ha : a = rootA + BitVec.ofNat 64 k)
    (hb : b = rootB + BitVec.ofNat 64 k)
    (hr : rootA = rootB) :
    a = b := by
  rw [ha, hb, hr]

theorem bv64_add_ofNat_toNat (base lhs rhs : BitVec 64) (hb : base = lhs) :
    base + BitVec.ofNat 64 rhs.toNat = lhs + rhs := by
  subst hb; rw [bv64_ofNat_toNat]

theorem bv64_add_ofNat_congr (base lhs addr : BitVec 64) (off : Nat)
    (hb : base = lhs) (h : lhs + BitVec.ofNat 64 off = addr) :
    base + BitVec.ofNat 64 off = addr := by
  subst hb; exact h

theorem bv64_add_ofNat_trans (base mid addr : BitVec 64) (off1 off2 sumOff : Nat)
    (h1 : base + BitVec.ofNat 64 off1 = mid)
    (h2 : mid + BitVec.ofNat 64 off2 = addr)
    (hsum : off1 + off2 = sumOff) :
    base + BitVec.ofNat 64 sumOff = addr := by
  subst hsum; rw [← h2, ← h1, bv64_add_ofNat_add]

theorem take_append_drop_take_append_drop {α : Type _} (bs : List α) (off len : Nat) :
    bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) = bs := by
  rw [← List.take_add, List.take_append_drop]

theorem length_drop_take_of_le {α : Type _} {bs : List α} {off len : Nat}
    (h : off + len ≤ bs.length) :
    ((bs.drop off).take len).length = len := by
  rw [List.length_take, List.length_drop]
  omega

theorem length_take_eq_of_le {α : Type _} (bs : List α) {len : Nat} (hle : len ≤ bs.length) :
    (bs.take len).length = len :=
  List.length_take_of_le hle

theorem length_drop_eq_of_add_eq {α : Type _} (bs : List α) {off len : Nat}
    (heq : off + len = bs.length) :
    (bs.drop off).length = len := by
  rw [List.length_drop]; omega

theorem drop_eq_drop_take_of_eq {α : Type _} {bs out : List α} {off len : Nat}
    (heq : off + len = bs.length) (ht : (bs.drop off).take len = out) :
    bs.drop off = out := by
  rw [← ht, List.take_of_length_le]; rw [List.length_drop]; omega


end AtomSep

end

/-! ## `MetaM` Reflection Engine & Spatial Tactics -/

@[expose] public meta section

register_option atomsep.sep.autoCloseResiduals : Bool := {
  defValue := false
  descr := "Enable bounded BitVec/byte-slice side-obligation closing and same-head congruence matching inside `sep_frame` and `sym_ret`."
}

namespace AtomSep

open Lean Meta Elab Tactic

/-- Result of flattening a nested `SepProp` expression into a literal `sepBig` list. -/
structure FlatSepConj where
  /-- Flattened non-`emp` spatial/pure atoms in left-to-right order. -/
  atoms : Array Expr
  /-- Literal `List SepProp` expression `[P_0, ..., P_{n-1}]`. -/
  listExpr : Expr
  /-- Kernel proof of `e = sepBig listExpr`. -/
  eqProof : Expr
  deriving Inhabited

/-- Result of pulling a single atom at index `idx` to the front of `sepBig`. -/
structure PullAtomResult where
  /-- The pulled atom `atoms[idx]`. -/
  atom : Expr
  /-- Remaining atoms (`atoms` unchanged when duplicated, else `atoms.eraseIdx idx`). -/
  restAtoms : Array Expr
  /-- Literal `List SepProp` expression for `restAtoms`. -/
  restListExpr : Expr
  /-- Kernel proof of `sepBig listExpr = (atom ∗ sepBig restListExpr)`. -/
  eqProof : Expr
  /-- Whether `atom` was duplicated via `SepPersistent` rather than consumed. -/
  wasDuplicated : Bool
  deriving Inhabited

/-- Result of pulling all atoms of a target `SepProp` to the front of `lhs`. -/
structure PullFrontResult where
  /-- Instantiated target `SepProp` matched at the front. -/
  target : Expr
  /-- Remaining frame atoms after pulling `target`. -/
  frameAtoms : Array Expr
  /-- Clean right-associated `SepProp` expression for `frameAtoms` (`emp` if empty). -/
  frameExpr : Expr
  /-- Kernel proof of `lhs = (target ∗ frameExpr)`. -/
  eqProof : Expr
  deriving Inhabited

namespace SepTacImpl

def sepPropConstOps (ops : SepOpsNames) : Expr := mkConst ops.propTy

def mkSepNil (ops : SepOpsNames) : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ops.propTy)

def mkSepCons (hd tl : Expr) (ops : SepOpsNames) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ops.propTy) hd tl

def extractSepBigLiteral? (e : Expr) (ops : SepOpsNames) :
    Option (Option (Expr × Expr)) :=
  let c := e.cleanupAnnotations
  match ops.extractSepBigArg? c with
  | none => none
  | some lstRaw =>
    let lst := lstRaw.cleanupAnnotations
    if lst.isAppOfArity ``List.nil 1 then
      some none
    else if lst.isAppOfArity ``List.cons 3 then
      let hd := lst.getArg! 1
      let tl := lst.getArg! 2
      some (some (hd, ops.mkSepBig tl))
    else
      none

partial def flattenAux (e : Expr) (revAtoms : Array Expr) (accList : Expr)
    (ops : SepOpsNames) :
    Array Expr × Expr × Expr :=
  let c := e.cleanupAnnotations
  if c.isConstOf ops.emp then
    (revAtoms, accList, mkApp (ops.mkComb ops.flattenEmp) accList)
  else if c.isAppOfArity ops.sepConj 2 then
    let p := c.getArg! 0
    let q := c.getArg! 1
    let (revMid, midList, hq) := flattenAux q revAtoms accList ops
    let (revOut, outList, hp) := flattenAux p revMid midList ops
    let prf := mkApp7 (ops.mkComb ops.flattenSepConj) p q accList midList outList hq hp
    (revOut, outList, prf)
  else
    match extractSepBigLiteral? c ops with
    | some none =>
      (revAtoms, accList, mkApp (ops.mkComb ops.flattenEmp) accList)
    | some (some (p, q)) =>
      let (revMid, midList, hq) := flattenAux q revAtoms accList ops
      let (revOut, outList, hp) := flattenAux p revMid midList ops
      let prf := mkApp7 (ops.mkComb ops.flattenSepConj) p q accList midList outList hq hp
      (revOut, outList, prf)
    | none =>
      let outList := mkSepCons e accList ops
      let prf := mkApp2 (ops.mkComb ops.flattenAtom) e accList
      (revAtoms.push e, outList, prf)

def pullLinearAt (atoms : Array Expr) (idx : Nat) (ops : SepOpsNames) :
    Array Expr × Expr × Expr := Id.run do
  let p := atoms[idx]!
  let mut tailList := mkSepNil ops
  let mut t := atoms.size
  while t > idx + 1 do
    t := t - 1
    tailList := mkSepCons atoms[t]! tailList ops
  let mut curInList := mkSepCons p tailList ops
  let mut curOutList := tailList
  let mut curPrf := mkApp2 (ops.mkComb ops.sepBigPullHead) p tailList
  let mut k := idx
  while k > 0 do
    k := k - 1
    let q := atoms[k]!
    curPrf := mkApp5 (ops.mkComb ops.sepBigPullTail) q p curInList curOutList curPrf
    curInList := mkSepCons q curInList ops
    curOutList := mkSepCons q curOutList ops
  return (atoms.eraseIdx! idx, curOutList, curPrf)

def mkByteSingleton (v : Expr) : Expr :=
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  mkApp3 (mkConst ``List.cons [Level.zero]) bv8 v
    (mkApp (mkConst ``List.nil [Level.zero]) bv8)

/-- View `ptsTo` or `@[expose]` scalar `ptsToU*` as `(addr, dq, bytesExpr)`. -/
def asPtsToOps? (e : Expr) (ops : SepOpsNames) : Option (Expr × Expr × Expr) :=
  let c := e.cleanupAnnotations
  if ops.ptsTo?.any (fun nm => c.isAppOfArity nm 3) then
    some (c.getArg! 0, c.getArg! 1, c.getArg! 2)
  else if ops.ptsToU8?.any (fun nm => c.isAppOfArity nm 3) then
    some (c.getArg! 0, c.getArg! 1, mkByteSingleton (c.getArg! 2))
  else if ops.ptsToU16?.any (fun nm => c.isAppOfArity nm 3) then
    some (c.getArg! 0, c.getArg! 1, mkApp (mkConst ``AsmCore.leBytes16) (c.getArg! 2))
  else if ops.ptsToU32?.any (fun nm => c.isAppOfArity nm 3) then
    some (c.getArg! 0, c.getArg! 1, mkApp (mkConst ``AsmCore.leBytes32) (c.getArg! 2))
  else if ops.ptsToU64?.any (fun nm => c.isAppOfArity nm 3) then
    some (c.getArg! 0, c.getArg! 1, mkApp (mkConst ``AsmCore.leBytes64) (c.getArg! 2))
  else if ops.ptsToU128?.any (fun nm => c.isAppOfArity nm 3) then
    some (c.getArg! 0, c.getArg! 1, mkApp (mkConst ``AsmCore.leBytes128) (c.getArg! 2))
  else
    none

/-- Expand `@[expose]` scalar/code wrappers to their canonical `ptsTo`/`codeAt` forms. -/
def expandExposedAtomOps (e : Expr) (ops : SepOpsNames) : Expr :=
  let c := e.cleanupAnnotations
  if let (some ptsNm, some (addr, dq, bs)) := (ops.ptsTo?, asPtsToOps? c ops) then
    mkApp3 (mkConst ptsNm) addr dq bs
  else if let (some codeAtNm, some codeWordNm) := (ops.codeAt?, ops.codeWordAt?) then
    if c.isAppOfArity codeWordNm 2 then
      let pc := c.getArg! 0
      let w := c.getArg! 1
      mkApp2 (mkConst codeAtNm) pc (mkApp (mkConst ``AsmCore.leBytes32) w)
    else c
  else
    c

def knownHeadFamily? (ops : SepOpsNames) (nm : Name) : Option Name :=
  if let some ptsNm := ops.ptsTo? then
    if nm == ptsNm || ops.ptsToU8? == some nm || ops.ptsToU16? == some nm ||
       ops.ptsToU32? == some nm || ops.ptsToU64? == some nm || ops.ptsToU128? == some nm ||
       ops.extraPtsToAliases.contains nm then
      some ptsNm
    else if let some codeAtNm := ops.codeAt? then
      if nm == codeAtNm || ops.codeWordAt? == some nm then some codeAtNm
      else if nm == ops.pure || nm == ops.emp || nm == ops.sepConj || nm == ops.bupd ||
              ops.sepExists? == some nm || ops.sepForall? == some nm ||
              ops.ptsToUninit? == some nm || ops.stackBelow? == some nm ||
              ops.execAt? == some nm || ops.compoundConns.contains nm ||
              ops.spatialAddrPreds.contains nm || ops.extraKnownHeads.contains nm then
        some nm
      else none
    else if nm == ops.pure || nm == ops.emp || nm == ops.sepConj || nm == ops.bupd ||
            ops.sepExists? == some nm || ops.sepForall? == some nm ||
            ops.ptsToUninit? == some nm || ops.stackBelow? == some nm ||
            ops.execAt? == some nm || ops.compoundConns.contains nm ||
            ops.spatialAddrPreds.contains nm || ops.extraKnownHeads.contains nm then
      some nm
    else none
  else if let some codeAtNm := ops.codeAt? then
    if nm == codeAtNm || ops.codeWordAt? == some nm then some codeAtNm
    else if nm == ops.pure || nm == ops.emp || nm == ops.sepConj || nm == ops.bupd ||
            ops.sepExists? == some nm || ops.sepForall? == some nm ||
            ops.ptsToUninit? == some nm || ops.stackBelow? == some nm ||
            ops.execAt? == some nm || ops.compoundConns.contains nm ||
            ops.spatialAddrPreds.contains nm || ops.extraKnownHeads.contains nm then
      some nm
    else none
  else if nm == ops.pure || nm == ops.emp || nm == ops.sepConj || nm == ops.bupd ||
          ops.sepExists? == some nm || ops.sepForall? == some nm ||
          ops.ptsToUninit? == some nm || ops.stackBelow? == some nm ||
          ops.execAt? == some nm || ops.compoundConns.contains nm ||
          ops.spatialAddrPreds.contains nm || ops.extraKnownHeads.contains nm then
    some nm
  else
    none

def isCompoundSepConn (nm : Name) (ops : SepOpsNames) : Bool :=
  nm == ops.sepConj || nm == ops.bupd || ops.compoundConns.contains nm

def isObjLinkAtomPred (nm : Name) : Bool :=
  nm == `AtomSep.ObjLink.CodeAtomLoaded ||
  nm == `AtomSep.ObjLink.CodeAtomRangeLoaded ||
  nm == `AtomSep.ObjLink.RODataAtomLoaded ||
  nm == `AtomSep.ObjLink.RWDataAtomInit ||
  nm == `AtomSep.ObjLink.BssDataAtomInit

def atomFamilyOps? (e : Expr) (ops : SepOpsNames) : Option Name :=
  match e.cleanupAnnotations.getAppFn.constName? with
  | some nm => knownHeadFamily? ops nm
  | none => none

def isBareMVar (e : Expr) : Bool :=
  e.cleanupAnnotations.getAppFn.isMVar

def asNatLitVal? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  match c.nat? with
  | some n => some n
  | none => c.rawNatLit?

def mkBv64OfNat (nExpr : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nExpr

def asBv64OfNatArg? (e : Expr) : Option Expr :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 && asNatLitVal? (c.getArg! 0) == some 64 then
    some (c.getArg! 1)
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && asNatLitVal? (ty.getArg! 0) == some 64 then
      (asNatLitVal? (c.getArg! 1)).map mkNatLit
    else
      none
  else
    none

def asBv64Add? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && asNatLitVal? (ty.getArg! 0) == some 64 then
      some (c.getArg! 4, c.getArg! 5)
    else
      none
  else if c.isAppOfArity ``Add.add 4 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && asNatLitVal? (ty.getArg! 0) == some 64 then
      some (c.getArg! 2, c.getArg! 3)
    else
      none
  else if c.isAppOfArity ``BitVec.add 3 && asNatLitVal? (c.getArg! 0) == some 64 then
    some (c.getArg! 1, c.getArg! 2)
  else
    none

def asBv64Sub? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HSub.hSub 6 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && asNatLitVal? (ty.getArg! 0) == some 64 then
      some (c.getArg! 4, c.getArg! 5)
    else
      none
  else if c.isAppOfArity ``Sub.sub 4 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && asNatLitVal? (ty.getArg! 0) == some 64 then
      some (c.getArg! 2, c.getArg! 3)
    else
      none
  else if c.isAppOfArity ``BitVec.sub 3 && asNatLitVal? (c.getArg! 0) == some 64 then
    some (c.getArg! 1, c.getArg! 2)
  else
    none

def isPrimArithHead (nm : Name) : Bool :=
  let root := nm.getRoot
  root == `BitVec || root == `Fin || root == `Nat || root == `Int || root == `UInt8 ||
  root == `UInt16 || root == `UInt32 || root == `UInt64 || root == `USize ||
  root == `HAdd || root == `HSub || root == `HMul || root == `HDiv || root == `HMod ||
  root == `HPow || root == `HAnd || root == `HOr || root == `HXor ||
  root == `HShiftLeft || root == `HShiftRight || root == `Complement || root == `Neg ||
  root == `OfNat || root == `List || root == `Bool || root == `BEq || root == `Ord ||
  root == `GetElem || root == `HAppend || root == `Append || root == `DecidableEq ||
  root == `Array

@[inline] def withNoZetaDelta {α : Type} (k : MetaM α) : MetaM α :=
  withConfig (fun cfg => { cfg with zetaDelta := false }) k

@[inline] def isDefEqReducibleNoZetaDelta (a b : Expr) : MetaM Bool :=
  withNoZetaDelta <| withReducibleAndInstances <| isDefEq a b

def unfoldUserBitVecDefs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun s => do
    let fn := s.cleanupAnnotations.getAppFn
    if let .const nm _ := fn then
      if !isPrimArithHead nm then
        if let some u ← unfoldDefinition? s then
          return .visit u
    return .continue)

def isSpatialAddrPred (nm : Name) (ops : SepOpsNames) : Bool :=
  ops.spatialAddrPreds.contains nm

def fvarNonPropLetValue? (fid : FVarId) : MetaM (Option Expr) := do
  match (← getLCtx).find? fid with
  | some decl => nonPropLetValueM? decl
  | none => return none

def unfoldTopUserAddr (e : Expr) : MetaM Expr := do
  let mut cur := e
  for _ in [0 : 8] do
    cur ← withNoZetaDelta <| whnfCore cur
    let c := cur.cleanupAnnotations
    if let some fid := c.fvarId? then
      if let some val ← fvarNonPropLetValue? fid then
        if (val.find? fun s =>
              s.isConstOf ``GetElem.getElem || s.isConstOf ``GetElem?.getElem?).isNone then
          cur := val
          continue
    if let .proj tyNm idx sub := c then
      if let some fid := sub.cleanupAnnotations.fvarId? then
        if let some val ← fvarNonPropLetValue? fid then
          if (val.find? fun s =>
                s.isConstOf ``GetElem.getElem || s.isConstOf ``GetElem?.getElem?).isNone then
            cur := .proj tyNm idx val
            continue
    let fn := c.getAppFn
    if let .const nm _ := fn then
      if !isPrimArithHead nm &&
         nm != `AtomSep.ObjLink.LinkPlacement.atomAddr &&
         nm != `AtomSep.ObjLink.LinkPlacement.symAddr &&
         nm != `AtomSep.ObjLink.LinkPlacement.gotSlot then
        if let some u ← unfoldDefinition? cur then
          cur := u
          continue
    break
  return cur

def asLinkPlacementProj? (e : Expr) : Option (Name × Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity `AtomSep.ObjLink.LinkPlacement.atomAddr 2 then
    some (`AtomSep.ObjLink.LinkPlacement.atomAddr, c.getArg! 0, c.getArg! 1)
  else if c.isAppOfArity `AtomSep.ObjLink.LinkPlacement.symAddr 2 then
    some (`AtomSep.ObjLink.LinkPlacement.symAddr, c.getArg! 0, c.getArg! 1)
  else if c.isAppOfArity `AtomSep.ObjLink.LinkPlacement.gotSlot 2 then
    some (`AtomSep.ObjLink.LinkPlacement.gotSlot, c.getArg! 0, c.getArg! 1)
  else
    none

def isSymbolicPlacementVar (pl : Expr) : MetaM Bool := do
  let c := pl.cleanupAnnotations
  if c.isMVar then return true
  if let some fid := c.fvarId? then
    return !(← fid.getDecl).hasValue (allowNondep := true)
  return false

def isNonPrimLogicHead (nm : Name) : Bool :=
  nm == ``Eq || nm == ``Ne || nm == ``And || nm == ``Or || nm == ``Iff || nm == ``Not ||
  nm == ``Exists || nm == ``ite || nm == ``dite ||
  nm == `AtomSep.ObjLink.LinkPlacement.atomAddr ||
  nm == `AtomSep.ObjLink.LinkPlacement.symAddr ||
  nm == `AtomSep.ObjLink.LinkPlacement.gotSlot

def isSafeOpenArithWrapper (nm : Name) : Bool :=
  nm == ``BitVec.truncate || nm == ``BitVec.setWidth || nm == ``BitVec.toNat ||
  nm == ``LE.le || nm == ``LT.lt || nm == ``GE.ge || nm == ``GT.gt ||
  nm == ``Max.max || nm == ``Min.min || nm == ``Nat.instMax || nm == ``instMinNat ||
  nm == ``instLENat || nm == ``instLTNat ||
  nm == ``instLEFin || nm == ``instLTFin ||
  nm == ``instLEBitVec || nm == ``instLTBitVec

def defBodyHasRecursor (env : Environment) (nm : Name) : Bool :=
  match env.find? nm with
  | some (.defnInfo di) =>
    (di.value.find? fun sub =>
      match sub with
      | .const c _ =>
        match env.find? c with
        | some (.recInfo _) => true
        | _ => c.getString! == "brecOn" || c.getString! == "rec"
      | _ => false).isSome
  | _ => true

def asNatAddPair? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
     (c.getArg! 1).cleanupAnnotations.isConstOf ``Nat && (c.getArg! 2).cleanupAnnotations.isConstOf ``Nat then
    some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``Nat.add 2 then
    some (c.getArg! 0, c.getArg! 1)
  else
    none

def asNatSubPair? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HSub.hSub 6 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
     (c.getArg! 1).cleanupAnnotations.isConstOf ``Nat && (c.getArg! 2).cleanupAnnotations.isConstOf ``Nat then
    some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``Nat.sub 2 then
    some (c.getArg! 0, c.getArg! 1)
  else
    none

def evalClosedCondDecide? (cond decInst : Expr) : MetaM (Option Bool) := do
  if cond.hasFVar || cond.hasExprMVar || cond.hasLooseBVars ||
     decInst.hasExprMVar || decInst.hasLooseBVars then
    return none
  if (cond.find? fun s => s.isConstOf ``List.replicate).isSome then
    return none
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Lean.Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return none
  let localLim := 500 * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then return none
  MonadRuntimeException.tryCatchRuntimeEx
    (do
      let bVal ← withTheReader Lean.Core.Context
        (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } })
        (whnf (mkApp2 (mkConst ``Decidable.decide) cond decInst))
      let bc := bVal.cleanupAnnotations
      if bc.isConstOf ``Bool.true then return some true
      if bc.isConstOf ``Bool.false then return some false
      return none)
    (fun ex => do
      if ex.isInterrupt || (ex.isMaxHeartbeat && !cappedLocally) then
        throw ex
      return none)

partial def normOpenHead (e : Expr) (fuel : Nat := 8) : MetaM Expr := do
  let ec := e.cleanupAnnotations
  if fuel > 0 && ec.isAppOfArity ``ite 5 then
    let cond := ec.getArg! 1
    let decInst := ec.getArg! 2
    if let some b ← evalClosedCondDecide? cond decInst then
      return (← normOpenHead (ec.getArg! (if b then 3 else 4)) (fuel - 1))
  if fuel > 0 && ec.isAppOfArity ``dite 5 then
    let cond := ec.getArg! 1
    let decInst := ec.getArg! 2
    if let some b ← evalClosedCondDecide? cond decInst then
      if b then
        let prf := mkApp3 (mkConst ``of_decide_eq_true) cond decInst
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
        return (← normOpenHead ((ec.getArg! 3).beta #[prf]) (fuel - 1))
      else
        let prf := mkApp3 (mkConst ``of_decide_eq_false) cond decInst
          (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
        return (← normOpenHead ((ec.getArg! 4).beta #[prf]) (fuel - 1))
  let er := (← withNoZetaDelta <| withReducible <| whnf e).cleanupAnnotations
  if er.isAppOfArity ``Not 1 then
    return Expr.forallE `_ (er.getArg! 0) (mkConst ``False) .default
  if fuel > 0 then
    if er.isAppOfArity ``Max.max 4 && (er.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
      return mkApp2 (mkConst ``Nat.max) (er.getArg! 2) (er.getArg! 3)
    if er.isAppOfArity ``Min.min 4 && (er.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
      return mkApp2 (mkConst ``Nat.min) (er.getArg! 2) (er.getArg! 3)
    if er.isAppOfArity ``List.drop 3 && evalGroundNat? (er.getArg! 1) == some 0 then
      return (← normOpenHead (er.getArg! 2) (fuel - 1))
    if er.isAppOfArity ``List.take 3 && evalGroundNat? (er.getArg! 1) == some 0 then
      let u := match er.getAppFn.constLevels! with | lv :: _ => lv | [] => Level.zero
      return mkApp (mkConst ``List.nil [u]) (er.getArg! 0)
    if let some (lhsA, rhsA) := asNatAddPair? er then
      if evalGroundNat? rhsA == some 0 then
        return (← normOpenHead lhsA (fuel - 1))
    if let some (lhsS, rhsS) := asNatSubPair? er then
      if let some n2 := evalGroundNat? rhsS then
        if n2 == 0 then
          return (← normOpenHead lhsS (fuel - 1))
        if n2 ≤ 256 then
          if let some (baseN, rhsAdd) := asNatAddPair? lhsS then
            if let some n1 := evalGroundNat? rhsAdd then
              if n1 ≥ n2 && n1 ≤ 256 then
                if n1 == n2 then
                  return (← normOpenHead baseN (fuel - 1))
                else
                  let addConst := mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
                    (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
                    (mkApp2 (mkConst ``instHAdd [Level.zero]) (mkConst ``Nat) (mkConst ``instAddNat))
                    baseN (mkNatLit (n1 - n2))
                  return addConst
    if er.isAppOfArity ``ite 5 then
      let cond := er.getArg! 1
      let decInst := er.getArg! 2
      if let some b ← evalClosedCondDecide? cond decInst then
        return (← normOpenHead (er.getArg! (if b then 3 else 4)) (fuel - 1))
    if er.isAppOfArity ``dite 5 then
      let cond := er.getArg! 1
      let decInst := er.getArg! 2
      if let some b ← evalClosedCondDecide? cond decInst then
        if b then
          let prf := mkApp3 (mkConst ``of_decide_eq_true) cond decInst
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
          return (← normOpenHead ((er.getArg! 3).beta #[prf]) (fuel - 1))
        else
          let prf := mkApp3 (mkConst ``of_decide_eq_false) cond decInst
            (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false))
          return (← normOpenHead ((er.getArg! 4).beta #[prf]) (fuel - 1))
    if let .const nm _ := er.getAppFn.cleanupAnnotations then
      if let some mInfo ← getMatcherInfo? nm then
        let args := er.getAppArgs
        if args.size ≥ mInfo.arity && mInfo.numDiscrs > 0 then
          let firstDiscr := mInfo.getFirstDiscrPos
          let mut allDiscrsClosed := true
          for j in [0 : mInfo.numDiscrs] do
            let d := args[firstDiscr + j]!
            if d.hasFVar || d.hasExprMVar || d.hasLooseBVars ||
               (d.find? fun s => s.isConstOf ``List.replicate).isSome then
              allDiscrsClosed := false
          if allDiscrsClosed then
            if let .reduced val ← withNoZetaDelta <| reduceMatcher? er then
              return (← normOpenHead val (fuel - 1))
  return er

/-- Normalize closed `List.take` / `List.drop` chains over `List.replicate` in `O(1)`. -/
partial def simpClosedTakeReplicate (e : Expr) (fuel : Nat := 6) : Expr :=
  if fuel == 0 then e.cleanupAnnotations else
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``List.take 3 then
    let inner := simpClosedTakeReplicate (c.getArg! 2) (fuel - 1)
    if inner.isAppOfArity ``List.replicate 3 then
      if let (some k, some n) := (evalGroundNat? (c.getArg! 1), evalGroundNat? (inner.getArg! 1)) then
        mkApp3 (mkConst ``List.replicate [Level.zero])
          (inner.getArg! 0) (mkNatLit (Nat.min k n)) (inner.getArg! 2)
      else c
    else c
  else if c.isAppOfArity ``List.drop 3 then
    let inner := simpClosedTakeReplicate (c.getArg! 2) (fuel - 1)
    if inner.isAppOfArity ``List.replicate 3 then
      if let (some k, some n) := (evalGroundNat? (c.getArg! 1), evalGroundNat? (inner.getArg! 1)) then
        mkApp3 (mkConst ``List.replicate [Level.zero])
          (inner.getArg! 0) (mkNatLit (n - k)) (inner.getArg! 2)
      else c
    else c
  else c

/-- Run `isDefEq` under a tight per-call heartbeat cap (`maxOptHeartbeats` in `maxHeartbeats` option
    units), catching local `maxHeartbeat` runtime exceptions via `tryCatchRuntimeEx`, rolling back
    `MetaM` state, and returning `false` cleanly. -/
def isDefEqCapped (a b : Expr) (maxOptHeartbeats : Nat := 1500) (noZetaDelta : Bool := false) :
    MetaM Bool := do
  let s ← saveState
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Lean.Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return false
  let localLim := maxOptHeartbeats * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return false
  MonadRuntimeException.tryCatchRuntimeEx
    (do
      let act := if noZetaDelta then withNoZetaDelta (isDefEq a b) else isDefEq a b
      let ok ← withTheReader Lean.Core.Context
        (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } })
        act
      if ok then return true
      restoreState s
      return false)
    (fun ex => do
      restoreState s
      if ex.isInterrupt then
        throw ex
      if ex.isMaxHeartbeat && !cappedLocally then
        throw ex
      return false)

partial def peelClosedUserDefs (env : Environment) (e : Expr) (fuel : Nat := 4) : MetaM Expr := do
  if fuel == 0 then return e.cleanupAnnotations
  let c := e.cleanupAnnotations
  if let .const nm _ := c.getAppFn.cleanupAnnotations then
    if !isPrimArithHead nm && !isNonPrimLogicHead nm &&
       !env.isConstructor nm && !env.isProjectionFn nm && !defBodyHasRecursor env nm then
      if let some u ← unfoldDefinition? c then
        return (← peelClosedUserDefs env u (fuel - 1))
  return c

/-- Detect multi-KiB (`> 2048`) closed `List.replicate` / `List.range` / `List.range'` generators so
    speculative `isDefEq` never WHNF-expands huge byte lists. -/
def hasLargeClosedListGen (e : Expr) : Bool :=
  (e.find? fun s =>
    let sc := s.cleanupAnnotations
    if sc.isAppOfArity ``List.replicate 3 then
      match evalGroundNat? (sc.getArg! 1) with
      | some n => n > 2048
      | none => false
    else if sc.isAppOfArity ``List.range 1 then
      match evalGroundNat? (sc.getArg! 0) with
      | some n => n > 2048
      | none => false
    else if sc.isAppOfArity ``List.range' 3 then
      match evalGroundNat? (sc.getArg! 1) with
      | some n => n > 2048
      | none => false
    else
      false).isSome

/-- Safe definitional equality for closed (`!hasFVar && !hasExprMVar`) expressions, rejecting
    unequal ground values and multi-KiB closed list generators in `O(1)` and capping fallback heartbeats. -/
partial def isDefEqClosedSafe (a b : Expr) (fuel : Nat := 8) : MetaM Bool := do
  let ca := simpClosedTakeReplicate a
  let cb := simpClosedTakeReplicate b
  if ca == cb then return true
  let env ← getEnv
  if fastDisjointGround env ca cb || fastDisjointByteLists env ca cb then
    return false
  if fuel > 0 && ca.isAppOfArity ``List.replicate 3 && cb.isAppOfArity ``List.replicate 3 then
    if !(← isDefEqClosedSafe (ca.getArg! 1) (cb.getArg! 1) (fuel - 1)) then
      return false
    if evalGroundNat? (ca.getArg! 1) == some 0 then
      return true
    return (← isDefEqClosedSafe (ca.getArg! 2) (cb.getArg! 2) (fuel - 1))
  let sR ← saveState
  if (← isDefEqReducibleNoZetaDelta ca cb) then return true
  restoreState sR
  let pa := simpClosedTakeReplicate (← peelClosedUserDefs env ca)
  let pb := simpClosedTakeReplicate (← peelClosedUserDefs env cb)
  if pa == pb then return true
  if fastDisjointGround env pa pb || fastDisjointByteLists env pa pb then
    return false
  if hasLargeClosedListGen pa || hasLargeClosedListGen pb then
    return false
  return (← isDefEqCapped pa pb 2500)

/-- Check definitional equality of two mvar-free expressions without unfolding recursive or
    primitive arithmetic definitions (`BitVec.add`, `BitVec.toNat`, `Nat.add`, `Nat.mod`,
    `Nat.ble`, `List.append`, etc.) on open (`hasFVar`) terms. -/
partial def isDefEqOpenSafe (a b : Expr) (fuel : Nat := 64) : MetaM Bool := do
  let a ← instIfMVar a
  let b ← instIfMVar b
  if a == b then return true
  if a.hasExprMVar || b.hasExprMVar then return false
  let env ← getEnv
  if fastDisjointGround env a b || fastDisjointByteLists env a b then
    return false
  let (rA, kA, hadA) := splitBv64BaseOff a
  let (rB, kB, hadB) := splitBv64BaseOff b
  if (hadA || hadB) && rA == rB && kA != kB then
    return false
  if !a.hasFVar && !b.hasFVar then
    return (← isDefEqClosedSafe a b)
  let s0 ← saveState
  if (← isDefEqReducibleNoZetaDelta a b) then return true
  restoreState s0
  if fuel == 0 then return false
  let ar ← normOpenHead a
  let br ← normOpenHead b
  if ar == br then return true
  if fastDisjointGround env ar br || fastDisjointByteLists env ar br then
    return false
  if !ar.hasFVar && !br.hasFVar then
    return (← isDefEqClosedSafe ar br)
  if let (.forallE nm domA bodyA _, .forallE _ domB bodyB _) := (ar, br) then
    if !(← isDefEqOpenSafe domA domB (fuel - 1)) then return false
    if !bodyA.hasLooseBVars && !bodyB.hasLooseBVars then
      return (← isDefEqOpenSafe bodyA bodyB (fuel - 1))
    return (← withLocalDeclD nm domA fun x =>
      isDefEqOpenSafe (bodyA.instantiate1 x) (bodyB.instantiate1 x) (fuel - 1))
  if let (.lam nm domA bodyA _, .lam _ domB bodyB _) := (ar, br) then
    if !(← isDefEqOpenSafe domA domB (fuel - 1)) then return false
    return (← withLocalDeclD nm domA fun x =>
      isDefEqOpenSafe (bodyA.instantiate1 x) (bodyB.instantiate1 x) (fuel - 1))
  if let (.proj tyA iA sA, .proj tyB iB sB) := (ar, br) then
    if tyA == tyB && iA == iB then
      if (← isDefEqOpenSafe sA sB (fuel - 1)) then return true
  if ar.isApp && br.isApp then
    let fnA := ar.getAppFn.cleanupAnnotations
    let fnB := br.getAppFn.cleanupAnnotations
    let argsA := ar.getAppArgs
    let argsB := br.getAppArgs
    if argsA.size == argsB.size && argsA.size > 0 then
      let fnOk ←
        if fnA == fnB then Pure.pure true
        else
          let sF ← saveState
          let ok ← isDefEqReducibleNoZetaDelta fnA fnB
          if ok then Pure.pure true
          else
            restoreState sF
            if fnA.isProj || fnB.isProj || fnA.isFVar || fnB.isFVar then
              isDefEqOpenSafe fnA fnB (fuel - 1)
            else
              Pure.pure false
      if fnOk then
        let mut idx := argsA.size
        let mut allOk := true
        while idx > 0 && allOk do
          idx := idx - 1
          if !(← isDefEqOpenSafe argsA[idx]! argsB[idx]! (fuel - 1)) then
            allOk := false
        if allOk then return true
  let rec unfoldLetHead? (e : Expr) : MetaM (Option Expr) := do
    let fn := e.getAppFn.cleanupAnnotations
    match fn with
    | .fvar fid =>
      if let some val ← fvarNonPropLetValue? fid then
        return some (mkAppN val e.getAppArgs)
      return none
    | .proj tyNm idx s =>
      if let some s' ← unfoldLetHead? s then
        return some (mkAppN (.proj tyNm idx s') e.getAppArgs)
      return none
    | .const nm _ =>
      if let some pInfo := env.getProjectionFnInfo? nm then
        let args := e.getAppArgs
        if !pInfo.fromClass && args.size > pInfo.numParams then
          if let some maj' ← unfoldLetHead? args[pInfo.numParams]! then
            return some (mkAppN e.getAppFn (args.set! pInfo.numParams maj'))
      return none
    | _ => return none
  if let some uA ← unfoldLetHead? ar then
    return (← isDefEqOpenSafe uA br (fuel - 1))
  if let some uB ← unfoldLetHead? br then
    return (← isDefEqOpenSafe ar uB (fuel - 1))
  let canUnfoldOpen (nm : Name) : Bool :=
    !env.isConstructor nm &&
    (isSafeOpenArithWrapper nm ||
     (!isPrimArithHead nm && !isNonPrimLogicHead nm && !defBodyHasRecursor env nm))
  let rec unfoldConstHead? (e : Expr) : MetaM (Option Expr) := do
    let fn := e.getAppFn.cleanupAnnotations
    match fn with
    | .const nm _ =>
      if canUnfoldOpen nm then
        unfoldDefinition? e
      else
        return none
    | .proj tyNm idx s =>
      if let some s' ← unfoldConstHead? s then
        return some (mkAppN (.proj tyNm idx s') e.getAppArgs)
      return none
    | _ => return none
  if let some uA ← unfoldConstHead? ar then
    return (← isDefEqOpenSafe uA br (fuel - 1))
  if let some uB ← unfoldConstHead? br then
    return (← isDefEqOpenSafe ar uB (fuel - 1))
  let checkStructEta (ctorApp other : Expr) : MetaM Bool := do
    let .const ctorNm _ := ctorApp.getAppFn.cleanupAnnotations | return false
    let some (.ctorInfo ci) := env.find? ctorNm | return false
    if ci.numFields == 0 || ci.numFields > 32 || (Lean.getStructureInfo? env ci.induct).isNone then
      return false
    let rec isPropCtor : Expr → Bool
      | .forallE _ _ b _ => isPropCtor b
      | .sort .zero => true
      | _ => false
    if isPropCtor ci.type then
      return false
    let args := ctorApp.getAppArgs
    if args.size != ci.numParams + ci.numFields then return false
    let otherTy := (← withNoZetaDelta <| withReducible <| whnf (← inferType other)).cleanupAnnotations
    if !otherTy.getAppFn.cleanupAnnotations.isConstOf ci.induct then return false
    for i in [0 : ci.numFields] do
      if !(← isDefEqOpenSafe args[ci.numParams + i]! (Expr.proj ci.induct i other) (fuel - 1)) then
        return false
    return true
  if ar.isApp && (← checkStructEta ar br) then
    return true
  if br.isApp && (← checkStructEta br ar) then
    return true
  return false

partial def matchBv64AddrDefEq (a1 a2 : Expr) (allowMVar : Bool) (fuel : Nat := 8) : MetaM Bool := do
  if fuel == 0 then return false
  let a1 ← instIfMVar a1
  let a2 ← instIfMVar a2
  if a1 == a2 then return true
  if !allowMVar && (a1.hasExprMVar || a2.hasExprMVar) then return false
  if !a1.hasExprMVar && !a2.hasExprMVar then
    if let (some (64, v1), some (64, v2)) := (evalGroundBitVec? a1, evalGroundBitVec? a2) then
      if v1 != v2 then return false
    let (r1, k1, _) := splitBv64BaseOff a1
    let (r2, k2, _) := splitBv64BaseOff a2
    if r1 == r2 && k1 != k2 then return false
    let lctx ← getLCtx
    if let (some f1, some f2) := (isRigidCDeclFVar? lctx r1, isRigidCDeclFVar? lctx r2) then
      if f1 != f2 then return false
    if !a1.hasFVar && !a2.hasFVar then
      return (← isDefEqClosedSafe a1 a2)
  let s ← saveState
  if (← isDefEqReducibleNoZetaDelta a1 a2) then return true
  restoreState s
  let u1 ← unfoldTopUserAddr a1
  let u2 ← unfoldTopUserAddr a2
  if u1 == u2 then return true
  if !u1.hasExprMVar && !u2.hasExprMVar then
    if let (some (64, v1), some (64, v2)) := (evalGroundBitVec? u1, evalGroundBitVec? u2) then
      if v1 != v2 then return false
    let (rU1, kU1, _) := splitBv64BaseOff u1
    let (rU2, kU2, _) := splitBv64BaseOff u2
    if rU1 == rU2 && kU1 != kU2 then return false
    if !u1.hasFVar && !u2.hasFVar then
      return (← isDefEqClosedSafe u1 u2)
  match asBv64Add? u1, asBv64Add? u2 with
  | some (b1, k1), some (b2, k2) =>
    let sA ← saveState
    if (← matchBv64AddrDefEq k1 k2 allowMVar (fuel - 1)) then
      if (← matchBv64AddrDefEq b1 b2 allowMVar (fuel - 1)) then
        return true
    restoreState sA
    return false
  | some _, none | none, some _ =>
    if allowMVar && (isBareMVar u1 || isBareMVar u2) then
      return (← isDefEq u1 u2)
    return false
  | none, none =>
    match asBv64Sub? u1, asBv64Sub? u2 with
    | some (b1, k1), some (b2, k2) =>
      let sS ← saveState
      if (← matchBv64AddrDefEq k1 k2 allowMVar (fuel - 1)) then
        if (← matchBv64AddrDefEq b1 b2 allowMVar (fuel - 1)) then
          return true
      restoreState sS
      return false
    | some _, none | none, some _ =>
      if allowMVar && (isBareMVar u1 || isBareMVar u2) then
        return (← isDefEq u1 u2)
      return false
    | none, none =>
      if let (some (nm1, pl1, key1), some (nm2, pl2, key2)) :=
          (asLinkPlacementProj? u1, asLinkPlacementProj? u2) then
        if (← isSymbolicPlacementVar pl1) && (← isSymbolicPlacementVar pl2) then
          if nm1 != nm2 then
            return false
          let env ← getEnv
          if !key1.hasExprMVar && !key2.hasExprMVar then
            if fastDisjointGround env key1 key2 then return false
            if nm1 == `AtomSep.ObjLink.LinkPlacement.atomAddr then
              if let (some id1, some id2) := (← decodeAtomIdMinimal? key1, ← decodeAtomIdMinimal? key2) then
                if id1 != id2 then return false
          let sL ← saveState
          let keyOk ←
            if key1 == key2 then Pure.pure true
            else if (← withReducibleAndInstances <| isDefEq key1 key2) then Pure.pure true
            else if !key1.hasExprMVar && !key2.hasExprMVar then isDefEqOpenSafe key1 key2
            else isDefEq key1 key2
          if keyOk then
            let plOk ←
              if pl1 == pl2 then Pure.pure true
              else if (← withReducibleAndInstances <| isDefEq pl1 pl2) then Pure.pure true
              else if !pl1.hasExprMVar && !pl2.hasExprMVar then isDefEqOpenSafe pl1 pl2
              else isDefEq pl1 pl2
            if plOk then
              return true
          restoreState sL
          return false
      if !u1.hasExprMVar && !u2.hasExprMVar then
        return (← isDefEqOpenSafe u1 u2)
      let sD ← saveState
      if (← withReducibleAndInstances <| isDefEq u1 u2) then return true
      restoreState sD
      if isBareMVar u1 || isBareMVar u2 then
        let sB ← saveState
        if (← isDefEq u1 u2) then return true
        restoreState sB
      return false

def asListAppendArgs? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAppend.hAppend 6 then
    some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``List.append 3 then
    some (c.getArg! 1, c.getArg! 2)
  else
    none

partial def typeRetSortIsProp : Expr → Bool
  | .forallE _ _ b _ => typeRetSortIsProp b
  | .sort .zero => true
  | _ => false

partial def expandSafeLets (e : Expr) (fuel : Nat := 4) : MetaM Expr := do
  if fuel == 0 || !e.hasFVar then return e
  let e1 ← Meta.transform e (pre := fun sub => do
    if let .fvar fid := sub then
      if let some val ← fvarNonPropLetValue? fid then
        if val.approxDepth.toNat < 48 &&
           (val.find? fun s =>
             s.isConstOf ``GetElem.getElem || s.isConstOf ``GetElem?.getElem?).isNone then
          return .done val
    return .continue)
  if e1 == e then return e else expandSafeLets e1 (fuel - 1)

partial def peelSafeUserDefs (env : Environment) (e : Expr) (fuel : Nat := 4) : MetaM Expr := do
  if fuel == 0 then return e
  let c := e.cleanupAnnotations
  if let .fvar fid := c.getAppFn.cleanupAnnotations then
    if let some val ← fvarNonPropLetValue? fid then
      if val.approxDepth.toNat < 48 &&
         (val.find? fun s =>
           s.isConstOf ``GetElem.getElem || s.isConstOf ``GetElem?.getElem?).isNone then
        return (← peelSafeUserDefs env ((mkAppN val c.getAppArgs).headBeta) (fuel - 1))
  if let .const nm _ := c.getAppFn.cleanupAnnotations then
    if !isPrimArithHead nm && !isNonPrimLogicHead nm &&
       !env.isConstructor nm && !env.isProjectionFn nm && !defBodyHasRecursor env nm then
      if let some u ← unfoldDefinition? c then
        return (← peelSafeUserDefs env u (fuel - 1))
  return c

def isScalarFallbackType (ty : Expr) : Bool :=
  match ty.cleanupAnnotations.getAppFn.cleanupAnnotations.constName? with
  | some nm =>
    nm == ``Nat || nm == ``Int || nm == ``Bool || nm == ``Char || nm == ``String ||
    nm == ``UInt8 || nm == ``UInt16 || nm == ``UInt32 || nm == ``UInt64 || nm == ``USize ||
    nm == ``BitVec || nm == ``Fin || nm == ``Dfrac || nm == ``Qp ||
    nm == `Arm64.Reg || nm == `Arm64.MemWidth || nm == `Arm64.RegWidth || nm == `Arm64.PState ||
    nm == `AsmCore.MemWidth || nm == `AsmCore.RegWidth || nm == `AsmCore.PState
  | none => false

def isDisallowedLeafFallbackType (env : Environment) (ty : Expr) : Bool :=
  let tc := ty.cleanupAnnotations
  match tc.getAppFn.cleanupAnnotations.constName? with
  | some nm =>
    if nm == ``List || nm == ``Array then
      true
    else if nm == ``BitVec || nm == ``Fin || nm == `Arm64.PState || nm == `AsmCore.PState then
      false
    else
      match Lean.getStructureInfo? env nm with
      | some info => info.fieldNames.size > 4
      | none => false
  | none => false

/-- Guarded `O(1)`-candidate definitional-equality fallback: checks same-head congruence before and
    after peeling non-recursive wrappers, forbids WHNF-expanding `List` byte lists or wide user
    structures, and caps leaf `isDefEq` at 1,500 heartbeats via `tryCatchRuntimeEx`. -/
partial def isDefEqBucketFallback (x y : Expr) (allowMVar : Bool) (fuel : Nat := 8) :
    MetaM Bool := do
  if fuel == 0 then return false
  let x ← instIfMVar x
  let y ← instIfMVar y
  if x == y then return true
  if !allowMVar && (x.hasExprMVar || y.hasExprMVar) then return false
  let env ← getEnv
  if !x.hasExprMVar && !y.hasExprMVar then
    if fastDisjointGround env x y || fastDisjointByteLists env x y then return false
    let (rx, kx, hadX) := splitBv64BaseOff x
    let (ry, ky, hadY) := splitBv64BaseOff y
    if (hadX || hadY) && rx == ry && kx != ky then return false
    if !x.hasFVar && !y.hasFVar then
      return (← isDefEqClosedSafe x y)
  if allowMVar && (isBareMVar x || isBareMVar y) then
    return (← isDefEqCapped x y 1500)
  let sRed0 ← saveState
  if (← isDefEqReducibleNoZetaDelta x y) then return true
  restoreState sRed0
  let trySameHeadCongr (a b : Expr) : MetaM (Option Bool) := do
    if fuel > 1 && a.isApp && b.isApp && !a.isAppOfArity ``List.cons 3 then
      let fnA := a.getAppFn.cleanupAnnotations
      let fnB := b.getAppFn.cleanupAnnotations
      if fnA == fnB && !fnA.hasExprMVar then
        let argsA := a.getAppArgs
        let argsB := b.getAppArgs
        if argsA.size == argsB.size && argsA.size > 0 && argsA.size ≤ 80 then
          let isCtor := match fnA.constName? with | some cNm => env.isConstructor cNm | none => false
          let sCongr ← saveState
          let mut k := argsA.size
          let mut allOk := true
          while k > 0 && allOk do
            k := k - 1
            if !(← isDefEqBucketFallback argsA[k]! argsB[k]! allowMVar (fuel - 1)) then
              allOk := false
          if allOk then return some true
          restoreState sCongr
          if isCtor then return some false
    return none
  let xc := x.cleanupAnnotations
  let yc := y.cleanupAnnotations
  if let some res ← trySameHeadCongr xc yc then
    return res
  let ux ← peelSafeUserDefs env x
  let uy ← peelSafeUserDefs env y
  let cx := simpClosedTakeReplicate ux
  let cy := simpClosedTakeReplicate uy
  if cx == cy then return true
  if !cx.hasExprMVar && !cy.hasExprMVar then
    if fastDisjointGround env cx cy || fastDisjointByteLists env cx cy then return false
    if !cx.hasFVar && !cy.hasFVar then
      return (← isDefEqClosedSafe cx cy)
  if allowMVar && (isBareMVar cx || isBareMVar cy) then
    return (← isDefEqCapped cx cy 1500)
  if cx.isAppOfArity ``List.replicate 3 && cy.isAppOfArity ``List.replicate 3 then
    let sR ← saveState
    if (← isDefEqBucketFallback (cx.getArg! 1) (cy.getArg! 1) allowMVar (fuel - 1)) then
      if evalGroundNat? (cx.getArg! 1) == some 0 then
        return true
      if (← isDefEqBucketFallback (cx.getArg! 2) (cy.getArg! 2) allowMVar (fuel - 1)) then
        return true
    restoreState sR
    return false
  if cx.isAppOfArity ``List.replicate 3 || cy.isAppOfArity ``List.replicate 3 then
    return false
  if cx != xc || cy != yc then
    let sRed1 ← saveState
    if (← isDefEqReducibleNoZetaDelta cx cy) then return true
    restoreState sRed1
    if let some res ← trySameHeadCongr cx cy then
      return res
  let ty := (← withNoZetaDelta <| withReducible <| whnf (← inferType cx)).cleanupAnnotations
  if isDisallowedLeafFallbackType env ty then
    return false
  if (← isDefEqCapped cx cy 1500 (noZetaDelta := true)) then return true
  if isScalarFallbackType ty && (cx.hasFVar || cy.hasFVar) then
    let lx ← expandSafeLets cx 2
    let ly ← expandSafeLets cy 2
    if lx != cx || ly != cy then
      return (← isDefEqCapped lx ly 1500 (noZetaDelta := true))
  return false

/-- Safely normalize trivial open `List` redexes (`[] ++ ys`, `(x :: xs) ++ ys`, `take 0`, `drop 0`)
    without unfolding `List.replicate N` (`N > 0`) or stuck open appends. -/
partial def normOpenListHead (lctx : LocalContext) (e : Expr) (fuel : Nat := 64) : Expr :=
  if fuel == 0 then e else
  let c0 := e.cleanupAnnotations
  let c :=
    match c0.fvarId? with
    | some fid =>
      match lctx.find? fid with
      | some decl =>
        match decl.value? (allowNondep := true) with
        | some val =>
          let vc := val.cleanupAnnotations
          if vc.isAppOfArity ``List.nil 1 || vc.isAppOfArity ``List.cons 3 ||
             (asListAppendArgs? vc).isSome then
            vc
          else
            c0
        | none => c0
      | none => c0
    | none => c0
  if c.isAppOfArity ``List.take 3 && evalGroundNat? (c.getArg! 1) == some 0 then
    mkApp (mkConst ``List.nil [Level.zero]) (c.getArg! 0)
  else if c.isAppOfArity ``List.drop 3 && evalGroundNat? (c.getArg! 1) == some 0 then
    normOpenListHead lctx (c.getArg! 2) (fuel - 1)
  else if c.isAppOfArity ``List.replicate 3 && evalGroundNat? (c.getArg! 1) == some 0 then
    mkApp (mkConst ``List.nil [Level.zero]) (c.getArg! 0)
  else if let some (lhs, rhs) := asListAppendArgs? c then
    let lc := (normOpenListHead lctx lhs (fuel - 1)).cleanupAnnotations
    if lc.isAppOfArity ``List.nil 1 then
      normOpenListHead lctx rhs (fuel - 1)
    else if lc.isAppOfArity ``List.cons 3 then
      let elemTy := lc.getArg! 0
      let hd := lc.getArg! 1
      let tl := lc.getArg! 2
      let restApp := mkApp3 (mkConst ``List.append [Level.zero]) elemTy tl rhs
      mkApp3 (mkConst ``List.cons [Level.zero]) elemTy hd (normOpenListHead lctx restApp (fuel - 1))
    else
      c
  else
    c

partial def matchOpenListExpr (l1 l2 : Expr) (allowMVar : Bool) (fuel : Nat := 64)
    (bucketMatched : Bool := false) : MetaM Bool := do
  if fuel == 0 then return false
  let l1 ← instIfMVar l1
  let l2 ← instIfMVar l2
  if l1 == l2 then return true
  if !allowMVar && (l1.hasExprMVar || l2.hasExprMVar) then return false
  let env ← getEnv
  if !l1.hasExprMVar && !l2.hasExprMVar then
    if fastDisjointByteLists env l1 l2 then return false
    if !l1.hasFVar && !l2.hasFVar then
      return (← isDefEqClosedSafe l1 l2)
  let s ← saveState
  if (← isDefEqReducibleNoZetaDelta l1 l2) then return true
  restoreState s
  let lctx ← getLCtx
  let n1 := normOpenListHead lctx l1
  let n2 := normOpenListHead lctx l2
  if n1 == n2 then return true
  match asListAppendArgs? n1, asListAppendArgs? n2 with
  | some (a1, b1), some (a2, b2) =>
    let sA ← saveState
    if (← matchOpenListExpr a1 a2 allowMVar (fuel - 1) bucketMatched) then
      if (← matchOpenListExpr b1 b2 allowMVar (fuel - 1) bucketMatched) then
        return true
    restoreState sA
    if bucketMatched then
      return (← isDefEqBucketFallback n1 n2 allowMVar)
    return false
  | _, _ =>
    let c1 := n1.cleanupAnnotations
    let c2 := n2.cleanupAnnotations
    if c1.isAppOfArity ``List.cons 3 && c2.isAppOfArity ``List.cons 3 then
      let sC ← saveState
      let hd1 := c1.getArg! 1
      let hd2 := c2.getArg! 1
      let hdOk ←
        if hd1 == hd2 then Pure.pure true
        else if (← isDefEqReducibleNoZetaDelta hd1 hd2) then Pure.pure true
        else if !hd1.hasExprMVar && !hd2.hasExprMVar then
          if (← isDefEqOpenSafe hd1 hd2) then Pure.pure true
          else if bucketMatched then isDefEqBucketFallback hd1 hd2 false
          else Pure.pure false
        else isDefEq hd1 hd2
      if hdOk && (← matchOpenListExpr (c1.getArg! 2) (c2.getArg! 2) allowMVar (fuel - 1) bucketMatched) then
        return true
      restoreState sC
      return false
    if !n1.hasExprMVar && !n2.hasExprMVar then
      if (← isDefEqOpenSafe n1 n2) then return true
      if bucketMatched then return (← isDefEqBucketFallback n1 n2 false)
      return false
    if allowMVar && (isBareMVar n1 || isBareMVar n2) then
      return (← isDefEq n1 n2)
    if bucketMatched then
      return (← isDefEqBucketFallback n1 n2 allowMVar)
    return false

/-- Controlled definitional-equality check for spatial/resource predicate arguments (`Dfrac`,
    `List (BitVec 8)`, `Nat`, `BitVec 64`, `MachineRegs`, etc.) that fast-rejects distinct ground
    values and open `BitVec 64` offsets in `O(1)` and never unfolds recursive definitions on open terms
    unless narrowed to an `O(1)` bucket-matched candidate (`bucketMatched := true`). -/
partial def matchControlledArg (x y : Expr) (allowMVar : Bool) (fuel : Nat := 12)
    (bucketMatched : Bool := false) : MetaM Bool := do
  if fuel == 0 then return false
  let x ← instIfMVar x
  let y ← instIfMVar y
  if x == y then return true
  if !allowMVar && (x.hasExprMVar || y.hasExprMVar) then return false
  let env ← getEnv
  if !x.hasExprMVar && !y.hasExprMVar then
    if fastDisjointGround env x y || fastDisjointByteLists env x y then
      return false
    let (rx, kx, hadX) := splitBv64BaseOff x
    let (ry, ky, hadY) := splitBv64BaseOff y
    if (hadX || hadY) && rx == ry && kx != ky then
      return false
    if !x.hasFVar && !y.hasFVar then
      return (← isDefEqClosedSafe x y)
    let sR ← saveState
    if (← isDefEqReducibleNoZetaDelta x y) then return true
    restoreState sR
    let lctx ← getLCtx
    let nx := normOpenListHead lctx x
    let ny := normOpenListHead lctx y
    if nx == ny then return true
    if (asListAppendArgs? nx).isSome || (asListAppendArgs? ny).isSome ||
       nx.cleanupAnnotations.isAppOfArity ``List.cons 3 ||
       ny.cleanupAnnotations.isAppOfArity ``List.cons 3 then
      return (← matchOpenListExpr nx ny false 64 bucketMatched)
    if (← matchBv64AddrDefEq nx ny false) then return true
    if (← isDefEqOpenSafe nx ny) then return true
    if bucketMatched then return (← isDefEqBucketFallback nx ny false)
    return false
  else
    let sM ← saveState
    if (← isDefEqReducibleNoZetaDelta x y) then return true
    restoreState sM
    if isBareMVar x || isBareMVar y then
      let sB ← saveState
      if (← isDefEq x y) then return true
      restoreState sB
      return false
    let lctx ← getLCtx
    let nx := normOpenListHead lctx x
    let ny := normOpenListHead lctx y
    if (asListAppendArgs? nx).isSome || (asListAppendArgs? ny).isSome ||
       nx.cleanupAnnotations.isAppOfArity ``List.cons 3 ||
       ny.cleanupAnnotations.isAppOfArity ``List.cons 3 then
      return (← matchOpenListExpr nx ny true 64 bucketMatched)
    if (← matchBv64AddrDefEq nx ny true) then
      return true
    let cx := nx.cleanupAnnotations
    let cy := ny.cleanupAnnotations
    if let (.proj tX iX sX, .proj tY iY sY) := (cx, cy) then
      if tX == tY && iX == iY then
        let sP ← saveState
        if (← matchControlledArg sX sY true (fuel - 1) bucketMatched) then return true
        restoreState sP
    if cx.isApp && cy.isApp then
      let fnX := cx.getAppFn.cleanupAnnotations
      let fnY := cy.getAppFn.cleanupAnnotations
      let argsX := cx.getAppArgs
      let argsY := cy.getAppArgs
      if argsX.size == argsY.size && argsX.size > 0 then
        let sA ← saveState
        let fnOk ←
          if fnX == fnY then Pure.pure true
          else if (← isDefEqReducibleNoZetaDelta fnX fnY) then Pure.pure true
          else if !fnX.isMVar && !fnY.isMVar &&
                  (fnX.isProj || fnY.isProj || fnX.isFVar || fnY.isFVar) then
            matchControlledArg fnX fnY true (fuel - 1) bucketMatched
          else Pure.pure false
        if fnOk then
          let mut allOk := true
          for k in [0 : argsX.size] do
            if allOk && !(← matchControlledArg argsX[k]! argsY[k]! true (fuel - 1) bucketMatched) then
              allOk := false
          if allOk then return true
        restoreState sA
    if let some fid := cx.fvarId? then
      if let some val ← fvarNonPropLetValue? fid then
        return (← matchControlledArg val cy true (fuel - 1) bucketMatched)
    if let some fid := cy.fvarId? then
      if let some val ← fvarNonPropLetValue? fid then
        return (← matchControlledArg cx val true (fuel - 1) bucketMatched)
    let checkStructEtaMVar (ctorApp other : Expr) : MetaM Bool := do
      if isBareMVar other then return false
      let .const ctorNm _ := ctorApp.getAppFn.cleanupAnnotations | return false
      let some (.ctorInfo ci) := env.find? ctorNm | return false
      if ci.numFields == 0 || ci.numFields > 32 ||
         (Lean.getStructureInfo? env ci.induct).isNone || typeRetSortIsProp ci.type then
        return false
      let args := ctorApp.getAppArgs
      if args.size != ci.numParams + ci.numFields then return false
      let otherTy := (← withNoZetaDelta <| withReducible <| whnf (← inferType other)).cleanupAnnotations
      if !otherTy.getAppFn.cleanupAnnotations.isConstOf ci.induct then return false
      let sE ← saveState
      for i in [0 : ci.numFields] do
        if !(← matchControlledArg args[ci.numParams + i]! (Expr.proj ci.induct i other) true
            (fuel - 1) bucketMatched) then
          restoreState sE
          return false
      return true
    if cx.isApp && (← checkStructEtaMVar cx cy) then return true
    if cy.isApp && (← checkStructEtaMVar cy cx) then return true
    if bucketMatched then return (← isDefEqBucketFallback nx ny true)
    return false

def matchSpatialAddrPredArgs (p q : Expr) (allowMVar : Bool) : MetaM Bool := do
  let pc := p.cleanupAnnotations
  let qc := q.cleanupAnnotations
  let argsP := pc.getAppArgs
  let argsQ := qc.getAppArgs
  if argsP.size == 0 || argsP.size != argsQ.size then
    return false
  if !allowMVar && (p.hasExprMVar || q.hasExprMVar) then
    return false
  let s ← saveState
  if !(← matchBv64AddrDefEq argsP[0]! argsQ[0]! allowMVar) then
    restoreState s
    return false
  for k in [1 : argsP.size] do
    if !(← matchControlledArg argsP[k]! argsQ[k]! allowMVar (bucketMatched := true)) then
      restoreState s
      return false
  return true

/-- Fast `AtomId`-first guard for `ObjLink` `(atom, pl)` predicates so `CodeAtom` byte literals
    and `@[expose]` `codeAtomRealizesSlice` bodies are never unfolded on mismatched atoms. -/
def matchObjLinkAtomPredArgs (nm : Name) (p q : Expr) (allowMVar : Bool) : MetaM Bool := do
  let pc := p.cleanupAnnotations
  let qc := q.cleanupAnnotations
  let isRange := nm == `AtomSep.ObjLink.CodeAtomRangeLoaded
  let expectedArity := if isRange then 4 else 2
  if !pc.isAppOfArity nm expectedArity || !qc.isAppOfArity nm expectedArity then
    return false
  let atom1 ← instIfMVar (pc.getArg! 0)
  let pl1 ← instIfMVar (pc.getArg! 1)
  let atom2 ← instIfMVar (qc.getArg! 0)
  let pl2 ← instIfMVar (qc.getArg! 1)
  if !allowMVar && (p.hasExprMVar || q.hasExprMVar) then
    return false
  if atom1 != atom2 && !atom1.hasExprMVar && !atom2.hasExprMVar then
    let env ← getEnv
    let idProjName :=
      if nm == `AtomSep.ObjLink.CodeAtomLoaded || isRange then `AtomSep.ObjLink.CodeAtom.id
      else `AtomSep.ObjLink.ObjDataAtom.id
    if env.contains idProjName then
      let id1 := mkApp (mkConst idProjName) atom1
      let id2 := mkApp (mkConst idProjName) atom2
      if let (some k1, some k2) := (← decodeAtomIdMinimal? id1, ← decodeAtomIdMinimal? id2) then
        if k1 != k2 then
          return false
  let s ← saveState
  if isRange then
    let s1 := pc.getArg! 2
    let e1 := pc.getArg! 3
    let s2 := qc.getArg! 2
    let e2 := qc.getArg! 3
    if !(← matchControlledArg s1 s2 allowMVar (bucketMatched := true)) ||
       !(← matchControlledArg e1 e2 allowMVar (bucketMatched := true)) then
      restoreState s
      return false
  if !(← matchControlledArg pl1 pl2 allowMVar (bucketMatched := true)) then
    restoreState s
    return false
  if atom1 == atom2 then
    return true
  if !atom1.hasExprMVar && !atom2.hasExprMVar then
    let env ← getEnv
    let idProjName :=
      if nm == `AtomSep.ObjLink.CodeAtomLoaded || isRange then `AtomSep.ObjLink.CodeAtom.id
      else `AtomSep.ObjLink.ObjDataAtom.id
    if env.contains idProjName then
      let id1 := mkApp (mkConst idProjName) atom1
      let id2 := mkApp (mkConst idProjName) atom2
      if !(← isDefEqOpenSafe id1 id2) then
        restoreState s
        return false
    if (← withReducibleAndInstances <| isDefEq atom1 atom2) then
      return true
    if !atom1.hasFVar && !atom2.hasFVar then
      if (← isDefEqClosedSafe atom1 atom2) then
        return true
    else if (← isDefEqOpenSafe atom1 atom2) then
      return true
  else
    if (← withReducibleAndInstances <| isDefEq atom1 atom2) then
      return true
    if isBareMVar atom1 || isBareMVar atom2 then
      if (← isDefEq atom1 atom2) then
        return true
  restoreState s
  return false

def matchSubexprControlled (a b : Expr) (bucketMatched : Bool := false) : MetaM Bool := do
  let a ← instIfMVar a
  let b ← instIfMVar b
  if a == b then
    return true
  if isBareMVar a || isBareMVar b then
    return false
  matchControlledArg a b true (bucketMatched := bucketMatched)

partial def matchPurePropControlled (p1 p2 : Expr) (allowMVar : Bool) (fuel : Nat := 12) : MetaM Bool := do
  let p1 ← instantiateMVars p1
  let p2 ← instantiateMVars p2
  if p1 == p2 then return true
  if !allowMVar && (p1.hasExprMVar || p2.hasExprMVar) then return false
  let s0 ← saveState
  if (← withReducibleAndInstances <| isDefEq p1 p2) then return true
  restoreState s0
  if fuel > 0 then
    let c1 := p1.cleanupAnnotations
    let c2 := p2.cleanupAnnotations
    for conn in #[``And, ``Or, ``Iff] do
      if c1.isAppOfArity conn 2 && c2.isAppOfArity conn 2 then
        let sc ← saveState
        if (← matchPurePropControlled (c1.getArg! 0) (c2.getArg! 0) allowMVar (fuel - 1)) &&
           (← matchPurePropControlled (c1.getArg! 1) (c2.getArg! 1) allowMVar (fuel - 1)) then
          return true
        restoreState sc
        return false
    if c1.isAppOfArity ``Not 1 && c2.isAppOfArity ``Not 1 then
      return (← matchPurePropControlled (c1.getArg! 0) (c2.getArg! 0) allowMVar (fuel - 1))
    if c1.isAppOfArity ``Exists 2 && c2.isAppOfArity ``Exists 2 then
      let sc ← saveState
      let ty1 := c1.getArg! 0
      let ty2 := c2.getArg! 0
      if ty1 == ty2 || (← withReducibleAndInstances <| isDefEq ty1 ty2) || (← isDefEq ty1 ty2) then
        let ok ← withLocalDeclD `_ex ty1 fun fv =>
          matchPurePropControlled ((c1.getArg! 1).beta #[fv]) ((c2.getArg! 1).beta #[fv]) allowMVar (fuel - 1)
        if ok then return true
      restoreState sc
      return false
    if c1.isAppOfArity ``Eq 3 && c2.isAppOfArity ``Eq 3 then
      let ty1 := (c1.getArg! 0).cleanupAnnotations
      let ty2 := (c2.getArg! 0).cleanupAnnotations
      if (p1.hasFVar || p2.hasFVar) && (ty1.isAppOfArity ``List 1 || ty2.isAppOfArity ``List 1) then
        let sc ← saveState
        if ty1 == ty2 || (← withReducibleAndInstances <| isDefEq ty1 ty2) || (← isDefEq ty1 ty2) then
          if (← matchOpenListExpr (c1.getArg! 1) (c2.getArg! 1) allowMVar) &&
             (← matchOpenListExpr (c1.getArg! 2) (c2.getArg! 2) allowMVar) then
            return true
        restoreState sc
        return false
  if !p1.hasExprMVar && !p2.hasExprMVar then
    return (← isDefEqOpenSafe p1 p2)
  return (← isDefEqCapped p1 p2 1500)

/-- Ensure deep `MachineRegs` / multi-atom `SepProp` framing never hits default `maxRecDepth = 512`. -/
@[inline] def withSepRecDepth {α : Type} (k : MetaM α) : MetaM α :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) k

/-- Unfold a top-level local `let`-binding (`ldecl`) or projection-of-constructor on a `SepProp` atom. -/
def unfoldTopLetSepAtom? (e : Expr) : MetaM (Option Expr) := do
  let c := e.cleanupAnnotations
  if c.isHeadBetaTarget then
    return some c.headBeta
  let env ← getEnv
  let fn := c.getAppFn.cleanupAnnotations
  match fn with
  | .fvar fid =>
    if let some val ← fvarNonPropLetValue? fid then
      return some ((mkAppN val c.getAppArgs).headBeta)
    return none
  | .proj tyNm idx s =>
    let mut sub := s.cleanupAnnotations
    if let some fid := sub.fvarId? then
      if let some val ← fvarNonPropLetValue? fid then
        sub := val.cleanupAnnotations
    if let .const cNm _ := sub.getAppFn.cleanupAnnotations then
      if let some (.ctorInfo ci) := env.find? cNm then
        if ci.induct == tyNm && sub.getAppNumArgs == ci.numParams + ci.numFields && idx < ci.numFields then
          return some ((mkAppN sub.getAppArgs[ci.numParams + idx]! c.getAppArgs).headBeta)
    if sub != s.cleanupAnnotations then
      let p' ← whnfCore (.proj tyNm idx sub)
      return some ((mkAppN p' c.getAppArgs).headBeta)
    return none
  | .const nm _ =>
    if let some pInfo := env.getProjectionFnInfo? nm then
      let args := c.getAppArgs
      if !pInfo.fromClass && args.size > pInfo.numParams then
        let mut maj := args[pInfo.numParams]!.cleanupAnnotations
        if let some fid := maj.fvarId? then
          if let some val ← fvarNonPropLetValue? fid then
            maj := val.cleanupAnnotations
        if let .const cNm _ := maj.getAppFn.cleanupAnnotations then
          if let some (.ctorInfo ci) := env.find? cNm then
            if cNm == pInfo.ctorName && maj.getAppNumArgs == ci.numParams + ci.numFields &&
               pInfo.i < ci.numFields then
              let rem := args.extract (pInfo.numParams + 1) args.size
              return some ((mkAppN maj.getAppArgs[ci.numParams + pInfo.i]! rem).headBeta)
    return none
  | _ => return none

def isStructCtorApp (env : Environment) (e : Expr) : MetaM Bool := do
  let c0 := e.cleanupAnnotations
  let c ←
    match c0.fvarId? with
    | some fid => Pure.pure (((← fvarNonPropLetValue? fid).getD c0).cleanupAnnotations)
    | none => Pure.pure c0
  match c.getAppFn.cleanupAnnotations with
  | .const ctorNm _ =>
    match env.find? ctorNm with
    | some (.ctorInfo ci) => return (Lean.getStructureInfo? env ci.induct).isSome
    | _ => return false
  | _ => return false

/-- Pure kernel delta+beta unfolding of a non-recursive user-defined `SepProp` wrapper. -/
def unfoldUserSepDef? (env : Environment) (e : Expr) (ops : SepOpsNames) : Option Expr :=
  let c := e.cleanupAnnotations
  match c.getAppFn.cleanupAnnotations with
  | .const nm lvls =>
    if (knownHeadFamily? ops nm).isSome || env.isConstructor nm ||
       env.isProjectionFn nm || defBodyHasRecursor env nm then
      none
    else
      match env.find? nm with
      | some (.defnInfo di) =>
        let body := di.value.instantiateLevelParams di.levelParams lvls
        some (body.beta c.getAppArgs)
      | _ => none
  | _ => none

/-- Normalize non-class structure projection-function heads (`Struct.field params major args`) to
    their raw `.proj` form (`(Expr.proj Struct idx major) args`) and reduce constructor-headed
    projections (`{ ... }.field args`) so `dsimp`-reduced `.proj` atoms match unreduced
    projection-function atoms with identical arity. -/
partial def normStructProjHead (env : Environment) (e : Expr) (fuel : Nat := 4) : Expr :=
  if fuel == 0 then e.cleanupAnnotations else
  let c := e.cleanupAnnotations
  if c.isHeadBetaTarget then
    normStructProjHead env c.headBeta (fuel - 1)
  else
    let fn := c.getAppFn.cleanupAnnotations
    match fn with
    | .const nm _ =>
      match env.getProjectionFnInfo? nm with
      | some pInfo =>
        let args := c.getAppArgs
        if !pInfo.fromClass && args.size > pInfo.numParams then
          match env.find? pInfo.ctorName with
          | some (.ctorInfo ci) =>
            let maj := args[pInfo.numParams]!.cleanupAnnotations
            let rem := args.extract (pInfo.numParams + 1) args.size
            if let .const cNm _ := maj.getAppFn.cleanupAnnotations then
              if cNm == pInfo.ctorName && maj.getAppNumArgs == ci.numParams + ci.numFields &&
                 pInfo.i < ci.numFields then
                normStructProjHead env
                  ((mkAppN maj.getAppArgs[ci.numParams + pInfo.i]! rem).headBeta) (fuel - 1)
              else
                mkAppN (.proj ci.induct pInfo.i maj) rem
            else
              mkAppN (.proj ci.induct pInfo.i maj) rem
          | _ => c
        else c
      | none => c
    | .proj structNm fldIdx sub =>
      let subC := sub.cleanupAnnotations
      if let .const cNm _ := subC.getAppFn.cleanupAnnotations then
        match env.find? cNm with
        | some (.ctorInfo ci) =>
          if ci.induct == structNm && subC.getAppNumArgs == ci.numParams + ci.numFields &&
             fldIdx < ci.numFields then
            normStructProjHead env
              ((mkAppN subC.getAppArgs[ci.numParams + fldIdx]! c.getAppArgs).headBeta) (fuel - 1)
          else c
        | _ => c
      else c
    | _ => c

/-- Match two `SepProp` atoms without assigning metavariables. -/
partial def matchAtomsNoMVarOps (p q : Expr) (fuel : Nat := 36)
    (allowFallback : Bool := true) (unfoldFuel : Nat := 1)
    (ops : SepOpsNames) : MetaM Bool := do
  if fuel == 0 then return false
  let p ← instIfMVar p
  let q ← instIfMVar q
  if p == q then
    return true
  if p.hasExprMVar || q.hasExprMVar then
    return false
  if let (some fp, some fq) := (atomFamilyOps? p ops, atomFamilyOps? q ops) then
    if fp != fq then
      return false
  let envTop ← getEnv
  let pe := normStructProjHead envTop (expandExposedAtomOps p ops)
  let qe := normStructProjHead envTop (expandExposedAtomOps q ops)
  if pe == qe then
    return true
  if let (some np, some nq) := (pe.getAppFn.constName?, qe.getAppFn.constName?) then
    if np == nq && (ops.sepExists? == some np || ops.sepForall? == some np) &&
       pe.getAppNumArgs == 2 && qe.getAppNumArgs == 2 then
      let tyP := pe.getArg! 0
      let tyQ := qe.getArg! 0
      if !(tyP == tyQ || (← isDefEqReducibleNoZetaDelta tyP tyQ) || (← isDefEqOpenSafe tyP tyQ)) then
        return false
      return (← withLocalDeclD `_sx tyP fun fv =>
        matchAtomsNoMVarOps ((pe.getArg! 1).beta #[fv]) ((qe.getArg! 1).beta #[fv])
          (fuel - 1) allowFallback unfoldFuel ops)
    if np == nq && np == ops.pure && pe.getAppNumArgs == 1 && qe.getAppNumArgs == 1 then
      return (← matchPurePropControlled (pe.getArg! 0) (qe.getArg! 0) false)
    if np == nq && np == ``ite && pe.getAppNumArgs == 5 && qe.getAppNumArgs == 5 then
      if (← matchPurePropControlled (pe.getArg! 1) (qe.getArg! 1) false) &&
         (← matchAtomsNoMVarOps (pe.getArg! 3) (qe.getArg! 3) (fuel - 1) allowFallback unfoldFuel ops) &&
         (← matchAtomsNoMVarOps (pe.getArg! 4) (qe.getArg! 4) (fuel - 1) allowFallback unfoldFuel ops) then
        return true
    if np == nq && isCompoundSepConn np ops then
      let argsP := pe.getAppArgs
      let argsQ := qe.getAppArgs
      if argsP.size != argsQ.size then
        return false
      if np == ops.sepConj && argsP.size == 2 && argsP[0]!.cleanupAnnotations.isAppOfArity ops.pure 1 &&
         !argsP[1]!.cleanupAnnotations.isAppOfArity ops.pure 1 then
        return (← matchAtomsNoMVarOps argsP[1]! argsQ[1]! (fuel - 1) allowFallback unfoldFuel ops) &&
               (← matchAtomsNoMVarOps argsP[0]! argsQ[0]! (fuel - 1) allowFallback unfoldFuel ops)
      for idx in [0 : argsP.size] do
        if !(← matchAtomsNoMVarOps argsP[idx]! argsQ[idx]! (fuel - 1) allowFallback unfoldFuel ops) then
          return false
      return true
    if np == nq && isObjLinkAtomPred np then
      return (← matchObjLinkAtomPredArgs np pe qe false)
    if np == nq && isSpatialAddrPred np ops then
      return (← matchSpatialAddrPredArgs pe qe false)
    if np == nq then
      let useFb := allowFallback || np == `AtomSep.regsOwn || np == `AtomSep.tpidrOwn ||
        (match np with | .str _ "regsOwn" => true | _ => false)
      let argsP := pe.getAppArgs
      let argsQ := qe.getAppArgs
      if argsP.size == argsQ.size && argsP.size > 0 then
        let fnP := pe.getAppFn
        let fnQ := qe.getAppFn
        let sF ← saveState
        let fnOk ←
          if fnP == fnQ then Pure.pure true
          else isDefEqReducibleNoZetaDelta fnP fnQ
        if fnOk then
          let env ← getEnv
          let mut k := argsP.size
          let mut allOk := true
          let mut canUnfoldStruct := allowFallback && unfoldFuel > 0
          while k > 0 && (allOk || canUnfoldStruct) do
            k := k - 1
            if !(← matchControlledArg argsP[k]! argsQ[k]! false (bucketMatched := useFb)) then
              allOk := false
              if !(← isStructCtorApp env argsP[k]!) && !(← isStructCtorApp env argsQ[k]!) then
                canUnfoldStruct := false
          if allOk then return true
          restoreState sF
          if canUnfoldStruct then
            if let (some uP, some uQ) := (unfoldUserSepDef? env pe ops, unfoldUserSepDef? env qe ops) then
              if (← withSepRecDepth <| matchAtomsNoMVarOps uP uQ (fuel - 1) allowFallback (unfoldFuel - 1) ops) then
                return true
        else
          restoreState sF
  else if pe.isApp && qe.isApp then
    let fnP := pe.getAppFn.cleanupAnnotations
    let fnQ := qe.getAppFn.cleanupAnnotations
    let argsP := pe.getAppArgs
    let argsQ := qe.getAppArgs
    if argsP.size == argsQ.size && argsP.size > 0 then
      let sF ← saveState
      let fnOk ←
        if fnP == fnQ then Pure.pure true
        else if (← isDefEqReducibleNoZetaDelta fnP fnQ) then Pure.pure true
        else if fnP.isProj || fnQ.isProj || fnP.isFVar || fnQ.isFVar then
          matchControlledArg fnP fnQ false (bucketMatched := allowFallback)
        else Pure.pure false
      if fnOk then
        let mut k := argsP.size
        let mut allOk := true
        while k > 0 && allOk do
          k := k - 1
          if !(← matchControlledArg argsP[k]! argsQ[k]! false (bucketMatched := allowFallback)) then
            allOk := false
        if allOk then return true
      restoreState sF
  else if let (.proj tP iP sP, .proj tQ iQ sQ) := (pe, qe) then
    if tP == tQ && iP == iQ then
      let sP0 ← saveState
      if (← matchControlledArg sP sQ false (bucketMatched := allowFallback)) then
        return true
      restoreState sP0
  let sR ← saveState
  if (← isDefEqReducibleNoZetaDelta pe qe) then
    return true
  restoreState sR
  if unfoldFuel > 0 then
    if let some uP ← unfoldTopLetSepAtom? pe then
      return (← matchAtomsNoMVarOps uP qe (fuel - 1) allowFallback (unfoldFuel - 1) ops)
    if let some uQ ← unfoldTopLetSepAtom? qe then
      return (← matchAtomsNoMVarOps pe uQ (fuel - 1) allowFallback (unfoldFuel - 1) ops)
  return false

/-- Try unifying structured (non-bare-mvar) atoms `p` and `q`, modifying state on success. -/
partial def tryUnifyStructuredAtomsOps (p q : Expr) (fuel : Nat := 36)
    (allowFallback : Bool := true) (unfoldFuel : Nat := 1)
    (ops : SepOpsNames) : MetaM Bool := do
  if fuel == 0 then return false
  let p ← instantiateMVars p
  let q ← instantiateMVars q
  if isBareMVar p || isBareMVar q then
    return false
  if p == q then
    return true
  if let (some fp, some fq) := (atomFamilyOps? p ops, atomFamilyOps? q ops) then
    if fp != fq then
      return false
  let envTop ← getEnv
  let pe := normStructProjHead envTop (expandExposedAtomOps p ops)
  let qe := normStructProjHead envTop (expandExposedAtomOps q ops)
  if pe == qe then
    return true
  if let (some np, some nq) := (pe.getAppFn.constName?, qe.getAppFn.constName?) then
    if np == nq && (ops.sepExists? == some np || ops.sepForall? == some np) &&
       pe.getAppNumArgs == 2 && qe.getAppNumArgs == 2 then
      let sc ← saveState
      let tyP := pe.getArg! 0
      let tyQ := qe.getArg! 0
      if tyP == tyQ || (← isDefEqReducibleNoZetaDelta tyP tyQ) || (← isDefEq tyP tyQ) then
        let res? ← withLocalDeclD `_sx tyP fun fv => do
          let bP := (pe.getArg! 1).beta #[fv]
          let bQ := (qe.getArg! 1).beta #[fv]
          if isBareMVar bP || isBareMVar bQ then
            return none
          return some (← tryUnifyStructuredAtomsOps bP bQ (fuel - 1) allowFallback unfoldFuel ops)
        match res? with
        | some true => return true
        | some false =>
          restoreState sc
          return false
        | none =>
          restoreState sc
      else
        restoreState sc
        return false
    if np == nq && np == ops.pure && pe.getAppNumArgs == 1 && qe.getAppNumArgs == 1 then
      return (← matchPurePropControlled (pe.getArg! 0) (qe.getArg! 0) true)
    if np == nq && np == ``ite && pe.getAppNumArgs == 5 && qe.getAppNumArgs == 5 then
      let sc ← saveState
      if (← matchPurePropControlled (pe.getArg! 1) (qe.getArg! 1) true) &&
         (← tryUnifyStructuredAtomsOps (pe.getArg! 3) (qe.getArg! 3) (fuel - 1) allowFallback unfoldFuel ops) &&
         (← tryUnifyStructuredAtomsOps (pe.getArg! 4) (qe.getArg! 4) (fuel - 1) allowFallback unfoldFuel ops) then
        return true
      restoreState sc
    if np == nq && isCompoundSepConn np ops then
      let argsP := pe.getAppArgs
      let argsQ := qe.getAppArgs
      if argsP.size != argsQ.size then
        return false
      let sc ← saveState
      if np == ops.sepConj && argsP.size == 2 && argsP[0]!.cleanupAnnotations.isAppOfArity ops.pure 1 &&
         !argsP[1]!.cleanupAnnotations.isAppOfArity ops.pure 1 then
        if (← tryUnifyStructuredAtomsOps argsP[1]! argsQ[1]! (fuel - 1) allowFallback unfoldFuel ops) &&
           (← tryUnifyStructuredAtomsOps argsP[0]! argsQ[0]! (fuel - 1) allowFallback unfoldFuel ops) then
          return true
        restoreState sc
        return false
      for idx in [0 : argsP.size] do
        if !(← tryUnifyStructuredAtomsOps argsP[idx]! argsQ[idx]! (fuel - 1) allowFallback unfoldFuel ops) then
          restoreState sc
          return false
      return true
    if np == nq && isObjLinkAtomPred np then
      return (← matchObjLinkAtomPredArgs np pe qe true)
    if np == nq && isSpatialAddrPred np ops then
      return (← matchSpatialAddrPredArgs pe qe true)
    if np == nq then
      let useFb := allowFallback || np == `AtomSep.regsOwn || np == `AtomSep.tpidrOwn ||
        (match np with | .str _ "regsOwn" => true | _ => false)
      let argsP := pe.getAppArgs
      let argsQ := qe.getAppArgs
      if argsP.size == argsQ.size && argsP.size > 0 then
        let s2 ← saveState
        let fnP := pe.getAppFn
        let fnQ := qe.getAppFn
        let fnOk ←
          if fnP == fnQ then Pure.pure true
          else isDefEqReducibleNoZetaDelta fnP fnQ
        if fnOk then
          let env ← getEnv
          let mut allOk := true
          let mut canUnfoldStruct := allowFallback && unfoldFuel > 0
          for k in [0 : argsP.size] do
            if allOk || canUnfoldStruct then
              if !(← matchControlledArg argsP[k]! argsQ[k]! true (bucketMatched := useFb)) then
                allOk := false
                if !(← isStructCtorApp env argsP[k]!) && !(← isStructCtorApp env argsQ[k]!) then
                  canUnfoldStruct := false
          if allOk then return true
          restoreState s2
          if canUnfoldStruct then
            if let (some uP, some uQ) := (unfoldUserSepDef? env pe ops, unfoldUserSepDef? env qe ops) then
              let sU ← saveState
              if (← withSepRecDepth <| tryUnifyStructuredAtomsOps uP uQ (fuel - 1) allowFallback (unfoldFuel - 1) ops) then
                return true
              restoreState sU
        else
          restoreState s2
  else if pe.isApp && qe.isApp then
    let fnP := pe.getAppFn.cleanupAnnotations
    let fnQ := qe.getAppFn.cleanupAnnotations
    let argsP := pe.getAppArgs
    let argsQ := qe.getAppArgs
    if argsP.size == argsQ.size && argsP.size > 0 then
      let sF ← saveState
      let fnOk ←
        if fnP == fnQ then Pure.pure true
        else if (← isDefEqReducibleNoZetaDelta fnP fnQ) then Pure.pure true
        else if !fnP.isMVar && !fnQ.isMVar &&
                (fnP.isProj || fnQ.isProj || fnP.isFVar || fnQ.isFVar) then
          matchControlledArg fnP fnQ true (bucketMatched := allowFallback)
        else Pure.pure false
      if fnOk then
        let mut allOk := true
        for k in [0 : argsP.size] do
          if allOk && !(← matchControlledArg argsP[k]! argsQ[k]! true (bucketMatched := allowFallback)) then
            allOk := false
        if allOk then return true
      restoreState sF
  else if let (.proj tP iP sP, .proj tQ iQ sQ) := (pe, qe) then
    if tP == tQ && iP == iQ then
      let sP0 ← saveState
      if (← matchControlledArg sP sQ true (bucketMatched := allowFallback)) then
        return true
      restoreState sP0
  let s ← saveState
  if (← isDefEqReducibleNoZetaDelta pe qe) then
    return true
  restoreState s
  if unfoldFuel > 0 then
    if let some uP ← unfoldTopLetSepAtom? pe then
      return (← tryUnifyStructuredAtomsOps uP qe (fuel - 1) allowFallback (unfoldFuel - 1) ops)
    if let some uQ ← unfoldTopLetSepAtom? qe then
      return (← tryUnifyStructuredAtomsOps pe uQ (fuel - 1) allowFallback (unfoldFuel - 1) ops)
  return false

partial def asBv64LitVal? (e : Expr) (fuel : Nat := 4) : Option (BitVec 64) :=
  if fuel == 0 then none else
  let c := e.cleanupAnnotations
  if let some nExpr := asBv64OfNatArg? c then
    (asNatLitVal? nExpr).map (BitVec.ofNat 64)
  else if let some (x, y) := asBv64Add? c then
    match asBv64LitVal? x (fuel - 1), asBv64LitVal? y (fuel - 1) with
    | some vx, some vy => some (vx + vy)
    | _, _ => none
  else if let some (x, y) := asBv64Sub? c then
    match asBv64LitVal? x (fuel - 1), asBv64LitVal? y (fuel - 1) with
    | some vx, some vy => some (vx - vy)
    | _, _ => none
  else if c.isAppOfArity ``Neg.neg 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && asNatLitVal? (ty.getArg! 0) == some 64 then
      (asBv64LitVal? (c.getArg! 2) (fuel - 1)).map (- ·)
    else none
  else none

def mkBv64AddExpr (a b : Expr) : Expr :=
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let instAdd := mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64)
  mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
    bv64 bv64 bv64
    (mkApp2 (mkConst ``instHAdd [Level.zero]) bv64 instAdd) a b

partial def proveBv64ConstOffsetEq (e : Expr) (fuel : Nat := 8) :
    MetaM (Expr × BitVec 64 × Bool × Expr) := do
  let e ← instantiateMVars e
  let c := e.cleanupAnnotations
  if fuel > 0 then
    if let some (lhs, rhs) := asBv64Add? c then
      if let some k := asBv64LitVal? rhs then
        let (root, k0, _, h1) ← proveBv64ConstOffsetEq lhs (fuel - 1)
        let kSum := k0 + k
        let kSumLit := mkNatLit kSum.toNat
        let hsum := mkApp (mkConst ``bv64_rfl) (mkBv64OfNat kSumLit)
        let prf := mkApp7 (mkConst ``bv64_canon_add)
          lhs root (mkNatLit k0.toNat) rhs kSumLit h1 hsum
        return (root, kSum, true, prf)
    if let some (lhs, rhs) := asBv64Sub? c then
      if let some k := asBv64LitVal? rhs then
        let (root, k0, _, h1) ← proveBv64ConstOffsetEq lhs (fuel - 1)
        let kDiff := k0 - k
        let kDiffLit := mkNatLit kDiff.toNat
        let hdiff := mkApp (mkConst ``bv64_rfl) (mkBv64OfNat kDiffLit)
        let prf := mkApp7 (mkConst ``bv64_canon_sub)
          lhs root (mkNatLit k0.toNat) rhs kDiffLit h1 hdiff
        return (root, kDiff, true, prf)
    if let some fid := c.fvarId? then
      if let some val ← fvarNonPropLetValue? fid then
        let (root, k0, had, hVal) ← proveBv64ConstOffsetEq val (fuel - 1)
        if had then
          let eqTy ← mkEq e (mkBv64AddExpr root (mkBv64OfNat (mkNatLit k0.toNat)))
          return (root, k0, true, ← mkExpectedTypeHint hVal eqTy)
  return (e, 0#64, false, mkApp (mkConst ``bv64_canon_zero) e)

def matchOrCanonAtom (p q : Expr) (allowMVar : Bool) (allowFallback : Bool := true)
    (ops : SepOpsNames) :
    MetaM Bool := do
  if allowMVar then
    if (← tryUnifyStructuredAtomsOps p q 36 allowFallback 1 ops) then return true
  else
    if (← matchAtomsNoMVarOps p q 36 allowFallback 1 ops) then return true
  let p ← instIfMVar p
  let q ← instIfMVar q
  if isBareMVar p || isBareMVar q then return false
  if !allowMVar && (p.hasExprMVar || q.hasExprMVar) then return false
  let pe := expandExposedAtomOps p ops
  let qe := expandExposedAtomOps q ops
  let (some np, some nq) := (pe.getAppFn.constName?, qe.getAppFn.constName?) | return false
  if np != nq || !isSpatialAddrPred np ops then return false
  let argsP := pe.getAppArgs
  let argsQ := qe.getAppArgs
  if argsP.size == 0 || argsP.size != argsQ.size then return false
  let lctx ← getLCtx
  let (fastRootP, fastKP, fastHadP) := splitBv64BaseOff argsP[0]!
  let (fastRootQ, fastKQ, fastHadQ) := splitBv64BaseOff argsQ[0]!
  let pMayBeLet :=
    match fastRootP.fvarId? with
    | some fid => match lctx.find? fid with | some d => d.hasValue (allowNondep := true) | none => false
    | none => false
  let qMayBeLet :=
    match fastRootQ.fvarId? with
    | some fid => match lctx.find? fid with | some d => d.hasValue (allowNondep := true) | none => false
    | none => false
  if !pMayBeLet && !qMayBeLet then
    if (!fastHadP && !fastHadQ) || fastKP != fastKQ then
      return false
  let (rootP, kP, hadP, _) ← proveBv64ConstOffsetEq argsP[0]!
  let (rootQ, kQ, hadQ, _) ← proveBv64ConstOffsetEq argsQ[0]!
  if (!hadP && !hadQ) || kP != kQ then return false
  let s ← saveState
  if !(← matchBv64AddrDefEq rootP rootQ allowMVar) then
    restoreState s
    return false
  for k in [1 : argsP.size] do
    if !(← matchControlledArg argsP[k]! argsQ[k]! allowMVar (bucketMatched := true)) then
      restoreState s
      return false
  return true

def mkMatchedAtomEqProof (p q : Expr) (ops : SepOpsNames) : MetaM Expr := do
  let p ← instIfMVar p
  let q ← instIfMVar q
  if p == q then
    return mkApp (ops.mkComb ops.propRfl) q
  let pe := expandExposedAtomOps p ops
  let qe := expandExposedAtomOps q ops
  let (some np, some nq) := (pe.getAppFn.constName?, qe.getAppFn.constName?)
    | return mkApp (ops.mkComb ops.propRfl) q
  if np != nq || !isSpatialAddrPred np ops then
    return mkApp (ops.mkComb ops.propRfl) q
  let argsP := pe.getAppArgs
  let argsQ := qe.getAppArgs
  if argsP.size == 0 || argsP.size != argsQ.size then
    return mkApp (ops.mkComb ops.propRfl) q
  let addrP := argsP[0]!
  let addrQ := argsQ[0]!
  let s0 ← saveState
  if (← matchBv64AddrDefEq addrP addrQ false) then
    return mkApp (ops.mkComb ops.propRfl) q
  restoreState s0
  let (rootP, kP, _, hP) ← proveBv64ConstOffsetEq addrP
  let (rootQ, _, _, hQ) ← proveBv64ConstOffsetEq addrQ
  let hr := mkApp (mkConst ``bv64_rfl) rootQ
  let hAddr := mkApp8 (mkConst ``bv64_canon_eq)
    addrP addrQ rootP rootQ (mkNatLit kP.toNat) hP hQ hr
  let bv64Ty := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let body := mkAppN pe.getAppFn (#[Expr.bvar 0] ++ argsP.extract 1 argsP.size)
  let fLam := Expr.lam `_addr bv64Ty body .default
  let rawEq ← mkCongrArg fLam hAddr
  mkExpectedTypeHint rawEq (← mkEq p q)

partial def exprRetBody : Expr → Expr
  | .forallE _ _ b _ => exprRetBody b
  | e => e

def fieldRetSortIsPropOrSubstruct (env : Environment) (ciType : Expr) : Bool × Option Name :=
  let rb := (exprRetBody ciType).cleanupAnnotations
  if rb == .sort .zero then
    (true, none)
  else
    match rb.getAppFn.cleanupAnnotations with
    | .const headNm _ =>
      if isStructure env headNm && headNm != ``And then
        (false, some headNm)
      else
        match env.find? headNm with
        | some hci => ((exprRetBody hci.type).cleanupAnnotations == .sort .zero, none)
        | none => (false, none)
    | _ => (false, none)

partial def structHasPropOrSubstruct (env : Environment) (structNm : Name) (depth : Nat) : Bool :=
  if depth == 0 || structNm == ``And then false else
  match getStructureInfo? env structNm with
  | none => false
  | some info =>
    if info.fieldNames.size == 0 || info.fieldNames.size > 32 then false else
    info.fieldNames.any fun fldNm =>
      match env.find? (structNm ++ fldNm) with
      | some ci =>
        let (isP, sub?) := fieldRetSortIsPropOrSubstruct env ci.type
        isP || (match sub? with
          | some subNm => structHasPropOrSubstruct env subNm (depth - 1)
          | none => false)
      | none => false

partial def collectStructPropFields (env : Environment) (e : Expr) (ty : Expr)
    (depth : Nat := 2) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return #[]
  let tyClean := (← instantiateMVars ty).cleanupAnnotations
  if tyClean.hasExprMVar then return #[]
  let .const structNm _ := tyClean.getAppFn.cleanupAnnotations | return #[]
  if !structHasPropOrSubstruct env structNm depth then return #[]
  let some info := getStructureInfo? env structNm | return #[]
  let mut out : Array (Expr × Expr) := #[]
  for fldNm in info.fieldNames do
    if let some ci := env.find? (structNm ++ fldNm) then
      let (isP, sub?) := fieldRetSortIsPropOrSubstruct env ci.type
      if let some subNm := sub? then
        if structHasPropOrSubstruct env subNm (depth - 1) then
          try
            let projE ← mkProjection e fldNm
            let projTy ← inferType projE
            let nested ← collectStructPropFields env projE projTy (depth - 1)
            out := out ++ nested
          catch _ => Pure.pure ()
      else if isP then
        try
          let projE ← mkProjection e fldNm
          let projTy := (← instantiateMVars (← inferType projE)).cleanupAnnotations
          if !projTy.hasExprMVar then
            if projTy.isAppOfArity ``And 2 then
              let a := projTy.getArg! 0
              let b := projTy.getArg! 1
              out := out.push (mkApp3 (mkConst ``And.left) a b projE, a.cleanupAnnotations)
              out := out.push (mkApp3 (mkConst ``And.right) a b projE, b.cleanupAnnotations)
            else
              out := out.push (projE, projTy)
        catch _ => Pure.pure ()
  return out

partial def tryClosePureBasicAux (g : MVarId) (depth : Nat) : MetaM Bool := do
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if tgt.hasExprMVar then
      return false
    if tgt.isConstOf ``True then
      g.assign (mkConst ``True.intro)
      return true
    for decl in (← getLCtx) do
      if !decl.isImplementationDetail then
        let dty := (← instantiateMVars decl.type).cleanupAnnotations
        if dty.isConstOf ``False then
          g.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt decl.toExpr)
          return true
    let isOpenListEq :=
      tgt.isAppOfArity ``Eq 3 &&
      (tgt.getArg! 0).cleanupAnnotations.isAppOfArity ``List 1 &&
      ((tgt.getArg! 1).hasFVar || (tgt.getArg! 2).hasFVar)
    let foundHyp? ← (← getLCtx).findDeclRevM? fun decl => do
      if decl.isImplementationDetail then
        return none
      let dty := (← instantiateMVars decl.type).cleanupAnnotations
      if dty.hasExprMVar then
        return none
      if dty == tgt then
        return some decl.toExpr
      if dty.isAppOfArity ``Eq 3 && tgt.isAppOfArity ``Eq 3 &&
         dty.getArg! 1 == tgt.getArg! 2 && dty.getArg! 2 == tgt.getArg! 1 then
        return some (← mkEqSymm decl.toExpr)
      if (← isDefEqOpenSafe dty tgt) then
        return some decl.toExpr
      return none
    if let some prf := foundHyp? then
      g.assign prf
      return true
    let s2 ← saveState
    try
      if isOpenListEq then
        let eqTy := tgt.getArg! 0
        let lhs := tgt.getArg! 1
        let rhs := tgt.getArg! 2
        if lhs == rhs || (← withReducibleAndInstances <| isDefEq lhs rhs) then
          let u ← getLevel eqTy
          g.assign (mkApp2 (mkConst ``Eq.refl [u]) eqTy lhs)
          return true
      else if tgt.isAppOfArity ``Eq 3 &&
         (tgt.getArg! 0).cleanupAnnotations.isAppOfArity ``BitVec 1 &&
         ((tgt.getArg! 1).hasFVar || (tgt.getArg! 2).hasFVar) then
        let eqTy := tgt.getArg! 0
        let lhs := tgt.getArg! 1
        let rhs := tgt.getArg! 2
        if lhs == rhs || (← withReducibleAndInstances <| isDefEq lhs rhs) then
          g.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) eqTy lhs)
          return true
        let lhsU ← unfoldUserBitVecDefs lhs
        let rhsU ← unfoldUserBitVecDefs rhs
        if (lhsU != lhs || rhsU != rhs) &&
           (lhsU == rhsU || (← withReducibleAndInstances <| isDefEq lhsU rhsU)) then
          g.assign (mkApp2 (mkConst ``Eq.refl [Level.one]) eqTy lhs)
          return true
      else if tgt.isAppOfArity ``Eq 3 &&
         ((tgt.getArg! 1).hasFVar || (tgt.getArg! 2).hasFVar) then
        let eqTy := tgt.getArg! 0
        let lhs := tgt.getArg! 1
        let rhs := tgt.getArg! 2
        if (← isDefEqOpenSafe lhs rhs) then
          let u ← getLevel eqTy
          g.assign (mkApp2 (mkConst ``Eq.refl [u]) eqTy lhs)
          return true
      else if !tgt.hasFVar then
        g.refl
        return true
    catch _ =>
      restoreState s2
    let env ← getEnv
    let foundStructField? ← (← getLCtx).findDeclRevM? fun decl => do
      if decl.isImplementationDetail then
        return none
      let fields ← collectStructPropFields env decl.toExpr decl.type 2
      for (projE, projTy) in fields do
        if projTy == tgt then
          return some projE
        if projTy.isAppOfArity ``Eq 3 && tgt.isAppOfArity ``Eq 3 &&
           projTy.getArg! 1 == tgt.getArg! 2 && projTy.getArg! 2 == tgt.getArg! 1 then
          return some (← mkEqSymm projE)
        if (← isDefEqOpenSafe projTy tgt) then
          return some projE
      return none
    if let some prf := foundStructField? then
      g.assign prf
      return true
    if depth > 0 && tgt.isAppOfArity ``And 2 then
      let s3 ← saveState
      let a := tgt.getArg! 0
      let b := tgt.getArg! 1
      let ma ← mkFreshExprSyntheticOpaqueMVar a
      let mb ← mkFreshExprSyntheticOpaqueMVar b
      if (← tryClosePureBasicAux ma.mvarId! (depth - 1)) &&
         (← tryClosePureBasicAux mb.mvarId! (depth - 1)) then
        g.assign (mkApp4 (mkConst ``And.intro) a b ma mb)
        return true
      restoreState s3
    return false

def tryClosePureBasic (g : MVarId) : MetaM Bool :=
  tryClosePureBasicAux g 4

partial def normNatMaxMinExpr (e : Expr) : Expr :=
  e.replace fun sub =>
    let sc := sub.cleanupAnnotations
    if sc.isAppOfArity ``Nat.max 2 then
      some (mkApp4 (mkConst ``Max.max [Level.zero]) (mkConst ``Nat) (mkConst ``Nat.instMax)
        (normNatMaxMinExpr (sc.getArg! 0)) (normNatMaxMinExpr (sc.getArg! 1)))
    else if sc.isAppOfArity ``Nat.min 2 then
      some (mkApp4 (mkConst ``Min.min [Level.zero]) (mkConst ``Nat) (mkConst ``instMinNat)
        (normNatMaxMinExpr (sc.getArg! 0)) (normNatMaxMinExpr (sc.getArg! 1)))
    else
      none

/-- Strip leading lambda binders from a definition RHS (for parametric `abbrev` inspection). -/
partial def stripLamBinders (e : Expr) : Expr :=
  match e with
  | .lam _ _ b _ => stripLamBinders b
  | _ => e

/-- Fast syntactic check for scalar types handled natively by `omega`
    (`Nat`, `Int`, `BitVec`, `Fin`, fixed-width `UInt*`/`Int*`, `USize`/`ISize`, `Char`,
    and transparent `abbrev` aliases thereof). -/
partial def isOmegaScalarType (env : Environment) (ty : Expr) (fuel : Nat := 2) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let tc := ty.cleanupAnnotations
    match tc.getAppFn.constName? with
    | some ``Nat | some ``Int | some ``BitVec | some ``Fin
    | some ``USize | some ``ISize
    | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``UInt64
    | some ``Int8 | some ``Int16 | some ``Int32 | some ``Int64
    | some ``Char => true
    | some ``List | some ``Option | some ``Prod | some ``Array | some ``ByteArray
    | some ``String | some `AtomSep.SepProp | some ``Bool =>
      false
    | some nm =>
      if (match nm with | .str _ "SepProp" => true | _ => false) then false else
      match env.find? nm with
      | some (.defnInfo di) =>
        match di.hints with
        | .abbrev => isOmegaScalarType env (stripLamBinders di.value) fuel'
        | _ => false
      | _ => false
    | none => false

/-- True when a `Bool`-valued expression mentions a comparison or numeric operation that `omega`
    can reason about (e.g., `decide (a ≤ b)`, `BitVec.ult`, `Nat.ble`). -/
def exprHasOmegaBoolOp (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub.constName? with
    | some ``decide | some ``BEq.beq | some ``Nat.ble | some ``Nat.blt | some ``Nat.beq
    | some ``BitVec.ult | some ``BitVec.ule | some ``BitVec.slt | some ``BitVec.sle
    | some ``BitVec.getLsbD | some ``LE.le | some ``LT.lt | some ``GE.ge | some ``GT.gt
    | some ``Nat | some ``Int | some ``BitVec | some ``Fin => true
    | _ => false).isSome

/-- Fast syntactic predicate classifying whether a proposition (or all conjuncts of an `And`
    goal) is arithmetic-relevant for `omega`. Immediately rejects `List (BitVec 8)` equalities,
    opaque user predicates, and multi-conjunct bundles containing non-arithmetic clauses. -/
partial def isOmegaRelevantProp (env : Environment) (e : Expr) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let c := e.cleanupAnnotations
    if c.isConstOf ``False || c.isConstOf ``True then
      true
    else if c.isAppOfArity ``Not 1 then
      isOmegaRelevantProp env (c.getArg! 0) fuel'
    else if c.isAppOfArity ``And 2 then
      isOmegaRelevantProp env (c.getArg! 0) fuel' &&
      isOmegaRelevantProp env (c.getArg! 1) fuel'
    else if c.isAppOfArity ``Or 2 then
      isOmegaRelevantProp env (c.getArg! 0) fuel' ||
      isOmegaRelevantProp env (c.getArg! 1) fuel'
    else if c.isAppOfArity ``Iff 2 then
      isOmegaRelevantProp env (c.getArg! 0) fuel' &&
      isOmegaRelevantProp env (c.getArg! 1) fuel'
    else if c.isAppOfArity ``Eq 3 || c.isAppOfArity ``Ne 3 then
      let ty := c.getArg! 0
      if isOmegaScalarType env ty then
        true
      else if ty.cleanupAnnotations.isConstOf ``Bool then
        exprHasOmegaBoolOp (c.getArg! 1) || exprHasOmegaBoolOp (c.getArg! 2)
      else
        false
    else if c.isAppOfArity ``LE.le 4 || c.isAppOfArity ``LT.lt 4 ||
            c.isAppOfArity ``GE.ge 4 || c.isAppOfArity ``GT.gt 4 ||
            c.isAppOfArity ``Dvd.dvd 4 then
      isOmegaScalarType env (c.getArg! 0)
    else if c.isAppOfArity ``Nat.le 2 || c.isAppOfArity ``Nat.lt 2 ||
            c.isAppOfArity ``Int.le 2 || c.isAppOfArity ``Int.lt 2 then
      true
    else
      match c with
      | .forallE _ dom body _ =>
        if body.hasLooseBVars then false
        else isOmegaRelevantProp env dom fuel' || isOmegaRelevantProp env body fuel'
      | _ =>
        match c.getAppFn.constName? with
        | some nm =>
          match env.find? nm with
          | some (.defnInfo di) =>
            match di.hints with
            | .abbrev => isOmegaRelevantProp env (stripLamBinders di.value) fuel'
            | _ => false
          | _ => false
        | none => false

/-- Collect free variables occurring in `e` into `acc`, expanding local `let` values up to
    `letDepth` hops so arithmetic hypotheses referencing `let`-bound subterms stay reachable. -/
partial def collectFVarsWithLetsInto (lctx : LocalContext) (e : Expr) (acc : FVarIdSet)
    (letDepth : Nat := 3) : FVarIdSet :=
  let st := (Lean.collectFVars {} e).fvarSet
  st.foldl (init := acc) fun s fid =>
    if s.contains fid then s
    else
      let s := s.insert fid
      if letDepth == 0 then s
      else
        match lctx.find? fid with
        | some decl =>
          match decl.value? (allowNondep := true) with
          | some v => collectFVarsWithLetsInto lctx v s (letDepth - 1)
          | none => s
        | none => s

/-- Return `true` when `e` references at least one free variable in `s`. -/
def exprSharesFVar (e : Expr) (s : FVarIdSet) : Bool :=
  !s.isEmpty &&
  (e.find? fun sub =>
    match sub with
    | .fvar fid => s.contains fid
    | _ => false).isSome

partial def pushOmegaFactTyped (env : Environment) (keepUnfiltered : Bool)
    (e : Expr) (ty : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  let ty := (← instantiateMVars ty).cleanupAnnotations
  if ty.isAppOfArity ``And 2 then
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    let acc ← pushOmegaFactTyped env keepUnfiltered (mkApp3 (mkConst ``And.left) a b e) a acc
    pushOmegaFactTyped env keepUnfiltered (mkApp3 (mkConst ``And.right) a b e) b acc
  else if !keepUnfiltered && !isOmegaRelevantProp env ty then
    return acc
  else
    let hasNatMaxMin :=
      (ty.find? fun s => s.isConstOf ``Nat.max || s.isConstOf ``Nat.min).isSome
    if hasNatMaxMin then
      let ty' := normNatMaxMinExpr ty
      return acc.push (mkApp2 (mkConst ``id [Level.zero]) ty' e, ty')
    else
      return acc.push (e, ty)

partial def pushOmegaFact (e : Expr) (ty : Expr) (acc : Array Expr) :
    MetaM (Array Expr) := do
  let env ← getEnv
  let pairs ← pushOmegaFactTyped env true e ty #[]
  return acc ++ pairs.map (·.1)

/-- Run `act` under a tight per-call heartbeat cap (`maxOptHeartbeats` in `maxHeartbeats` option
    units), catching local `maxHeartbeat` runtime exceptions and ordinary exceptions, rolling back
    `MetaM` state and returning `none` on failure or local timeout. -/
def withCappedHeartbeats? {α : Type} (maxOptHeartbeats : Nat) (act : MetaM (Option α)) :
    MetaM (Option α) := do
  let s ← saveState
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Lean.Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return none
  let localLim := maxOptHeartbeats * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return none
  MonadRuntimeException.tryCatchRuntimeEx
    (do
      let res? ← withTheReader Lean.Core.Context
        (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } })
        (try act catch _ => return none)
      match res? with
      | some v => return some v
      | none =>
        restoreState s
        return none)
    (fun ex => do
      restoreState s
      if ex.isInterrupt then
        throw ex
      if ex.isMaxHeartbeat && !cappedLocally then
        throw ex
      return none)

def tryOmegaMeta (g : MVarId) : MetaM Bool := do
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    if tgt.hasExprMVar then
      return false
    let env ← getEnv
    if !isOmegaRelevantProp env tgt then
      return false
    let lctxBefore ← getLCtx
    let s ← saveState
    try
      match (← g.falseOrByContra) with
      | none => return true
      | some gFalse =>
        gFalse.withContext do
          let lctx ← getLCtx
          let mut negGoalFacts : Array (Expr × Expr) := #[]
          let mut candFacts : Array (Expr × Expr) := #[]
          for decl in lctx do
            if !decl.isImplementationDetail then
              let isNewNegGoal := !lctxBefore.contains decl.fvarId
              if isNewNegGoal then
                negGoalFacts ← pushOmegaFactTyped env true decl.toExpr decl.type negGoalFacts
              else
                let fields ← collectStructPropFields env decl.toExpr decl.type 2
                if !fields.isEmpty then
                  for (projE, projTy) in fields do
                    candFacts ← pushOmegaFactTyped env false projE projTy candFacts
                else if (← isProp decl.type) then
                  candFacts ← pushOmegaFactTyped env false decl.toExpr decl.type candFacts
          let isExplicitFalse := tgt.cleanupAnnotations.isConstOf ``False
          let negExprs : Array Expr := negGoalFacts.map (·.1)
          let mut prunedFacts : Array Expr := #[]
          if !isExplicitFalse then
            let seedFVars := collectFVarsWithLetsInto lctx tgt {}
            let mut hop1FVars := seedFVars
            if !seedFVars.isEmpty then
              for (_, ty) in candFacts do
                if exprSharesFVar ty seedFVars then
                  hop1FVars := collectFVarsWithLetsInto lctx ty hop1FVars 1
            if !hop1FVars.isEmpty then
              for (e, ty) in candFacts do
                if exprSharesFVar ty hop1FVars then
                  prunedFacts := prunedFacts.push e
            -- Preserve local-context order: feed hypotheses BEFORE the negated goal so `omega`
            -- learns equalities like `bs.length = 144` before case-splitting `min`/`max` in the goal.
            prunedFacts := prunedFacts ++ negExprs
            let sPreOmega ← saveState
            let okPruned? ← withCappedHeartbeats? 60000 do
              Lean.Elab.Tactic.Omega.omega prunedFacts.toList gFalse
              if (← gFalse.isAssigned) then return some () else return none
            if okPruned?.isSome then
              return true
            restoreState sPreOmega
          let allFacts : Array Expr := candFacts.map (·.1) ++ negExprs
          if isExplicitFalse || allFacts.size > prunedFacts.size then
            let okAll? ← withCappedHeartbeats? 30000 do
              Lean.Elab.Tactic.Omega.omega allFacts.toList gFalse
              if (← gFalse.isAssigned) then return some () else return none
            if okAll?.isSome then
              return true
          restoreState s
          return false
    catch _ =>
      restoreState s
      return false

/-- Count AST nodes in `e` up to `limit`, returning `limit + 1` as soon as `limit` is exceeded. -/
partial def exprSizeBounded (e : Expr) (limit : Nat) : Nat :=
  let rec go (e : Expr) (acc : Nat) : Nat :=
    if acc > limit then acc else
    let acc := acc + 1
    match e with
    | .app f a => go a (go f acc)
    | .lam _ t b _ => go b (go t acc)
    | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b => go b acc
    | .proj _ _ s => go s acc
    | _ => acc
  go e 0

def addConstIfPresent (env : Environment) (st : Lean.Meta.SimpTheorems) (nm : Name)
    (prio : Nat := eval_prio default) : MetaM Lean.Meta.SimpTheorems := do
  if !env.contains nm then
    return st
  try
    st.addConst nm (prio := prio)
  catch _ =>
    return st

partial def isBoundedArithSideProp (e : Expr) (depth : Nat := 2) : Bool :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``LE.le 4 && (ec.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    true
  else if ec.isAppOfArity ``LT.lt 4 && (ec.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    true
  else if ec.isAppOfArity ``Eq 3 && (ec.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    true
  else if depth > 0 && ec.isAppOfArity ``Or 2 then
    isBoundedArithSideProp (ec.getArg! 0) (depth - 1) &&
    isBoundedArithSideProp (ec.getArg! 1) (depth - 1)
  else
    false

def mkByteLenSimpContext : MetaM Lean.Meta.Simp.Context := do
  let env ← getEnv
  let mut st : Lean.Meta.SimpTheorems := {}
  for nm in #[
    ``List.length_append, ``List.length_take, ``List.length_drop,
    ``List.length_cons, ``List.length_nil, ``List.length_replicate,
    ``byteLen_leBytes16, ``byteLen_leBytes32, ``byteLen_leBytes64, ``byteLen_leBytes128,
    `AtomSep.Pure.leBytes16_length, `AtomSep.Pure.leBytes32_length,
    `AtomSep.Pure.leBytes64_length, `AtomSep.Pure.leBytes128_length,
    ``Nat.max_eq_max, ``Nat.min_eq_min
  ] do
    st ← addConstIfPresent env st nm
  let congrThms ← Lean.Meta.getSimpCongrTheorems
  let cfg : Lean.Meta.Simp.Config := {
    failIfUnchanged := false
    implicitDefEqProofs := false
    maxSteps := 1000
  }
  Lean.Meta.Simp.mkContext cfg #[st] congrThms

partial def tryCloseArithSideGoal (lenCtx : Lean.Meta.Simp.Context)
    (simprocs : Lean.Meta.Simp.Simprocs) (g : MVarId) (depth : Nat := 2) : MetaM Bool := do
  if (← tryClosePureBasic g) then
    return true
  if (← tryOmegaMeta g) then
    return true
  let tgt := (← g.withContext do instantiateMVars (← g.getType)).cleanupAnnotations
  if tgt.hasExprMVar then
    return false
  if depth > 0 && tgt.isAppOfArity ``Or 2 then
    let a := tgt.getArg! 0
    let b := tgt.getArg! 1
    let sL ← saveState
    let mL ← g.withContext do mkFreshExprSyntheticOpaqueMVar a
    if (← tryCloseArithSideGoal lenCtx simprocs mL.mvarId! (depth - 1)) then
      g.assign (mkApp3 (mkConst ``Or.inl) a b (← instantiateMVars mL))
      return true
    restoreState sL
    let sR ← saveState
    let mR ← g.withContext do mkFreshExprSyntheticOpaqueMVar b
    if (← tryCloseArithSideGoal lenCtx simprocs mR.mvarId! (depth - 1)) then
      g.assign (mkApp3 (mkConst ``Or.inr) a b (← instantiateMVars mR))
      return true
    restoreState sR
    return false
  let s ← saveState
  try
    let (res?, _) ← simpGoal g lenCtx (simprocs := #[simprocs])
    match res? with
    | none => return true
    | some (_, g') =>
      if (← tryClosePureBasic g') then
        return true
      if (← tryOmegaMeta g') then
        return true
      restoreState s
      return false
  catch _ =>
    restoreState s
    return false

def mkArithSideDischarger (lenCtx : Lean.Meta.Simp.Context)
    (simprocs : Lean.Meta.Simp.Simprocs) : Lean.Meta.Simp.Discharge := fun e => do
  let e ← instantiateMVars e
  if e.hasExprMVar || exprSizeBounded e 600 > 600 || !isBoundedArithSideProp e then
    return none
  withCappedHeartbeats? 4000 do
    let m ← mkFreshExprSyntheticOpaqueMVar e
    if (← tryCloseArithSideGoal lenCtx simprocs m.mvarId!) then
      return some (← instantiateMVars m)
    return none

/-- Strictly bounded fallback for `Eq (BitVec w) lhs rhs` side obligations:
    1. `BitVec.eq_of_toNat_eq` + curated `BitVec.toNat_*`/`Nat.*_mod_*` simp + `tryOmegaMeta`.
    2. For compact list-free goals, `bitvec_to_nat` preprocessing on the goal and compact
       `BitVec`-bearing local hypotheses + `tryOmegaMeta` (bounded `bv_omega`). -/
def tryCloseBitVecEqBounded (g : MVarId) : MetaM Bool := do
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if tgt.hasExprMVar || !tgt.isAppOfArity ``Eq 3 then
      return false
    let eqTy := (tgt.getArg! 0).cleanupAnnotations
    if !eqTy.isAppOfArity ``BitVec 1 then
      return false
    let lhs := tgt.getArg! 1
    let rhs := tgt.getArg! 2
    if hasLargeClosedListGen lhs || hasLargeClosedListGen rhs then
      return false
    if exprSizeBounded tgt 1200 > 1200 then
      return false
    -- Stage 1: `BitVec.eq_of_toNat_eq` + curated `BitVec.toNat_*` simp + `tryOmegaMeta`.
    let stage1? ← withCappedHeartbeats? 12000 do
      let subgoals ← g.apply (mkConst ``BitVec.eq_of_toNat_eq)
      let [gToNat] := subgoals | return none
      let env ← getEnv
      let mut st : Lean.Meta.SimpTheorems := {}
      for nm in #[
        ``BitVec.ofNat_eq_ofNat,
        ``BitVec.shiftLeft_eq', ``BitVec.ushiftRight_eq',
        ``BitVec.toNat_add, ``BitVec.toNat_sub', ``BitVec.toNat_neg,
        ``BitVec.toNat_ofNat, ``BitVec.toNat_ofNatLT,
        ``BitVec.toNat_mul, ``BitVec.toNat_shiftLeft, ``BitVec.toNat_ushiftRight,
        ``BitVec.toNat_setWidth, ``BitVec.toNat_setWidth', ``BitVec.toNat_cast,
        ``BitVec.toNat_udiv, ``BitVec.toNat_umod,
        ``BitVec.toNat_and, ``BitVec.toNat_or, ``BitVec.toNat_xor, ``BitVec.toNat_not,
        ``Nat.and_two_pow_sub_one_eq_mod,
        ``Nat.add_mod_mod, ``Nat.mod_add_mod,
        ``Nat.mul_mod_mod, ``Nat.mod_mul_mod, ``Nat.mod_mod,
        ``Nat.zero_add, ``Nat.add_zero, ``Nat.zero_mul, ``Nat.mul_zero,
        ``Nat.one_mul, ``Nat.mul_one
      ] do
        st ← addConstIfPresent env st nm
      let congrThms ← Lean.Meta.getSimpCongrTheorems
      let simprocs ← Lean.Meta.Simp.getSimprocs
      let cfg : Lean.Meta.Simp.Config := {
        failIfUnchanged := false
        implicitDefEqProofs := false
        maxSteps := 2000
      }
      let ctx ← Lean.Meta.Simp.mkContext cfg #[st] congrThms
      let (res?, _) ← simpGoal gToNat ctx (simprocs := #[simprocs])
      match res? with
      | none => return some ()
      | some (_, g1) =>
        if (← tryClosePureBasic g1) then
          return some ()
        if (← tryOmegaMeta g1) then
          return some ()
        return none
    if stage1?.isSome then
      return true
    -- Stage 2: bounded `bv_omega`-style `bitvec_to_nat` on compact list-free goals & BitVec hyps.
    if exprSizeBounded tgt 800 > 800 || (tgt.find? fun s => s.isConstOf ``List).isSome then
      return false
    let stage2? ← withCappedHeartbeats? 12000 do
      let env ← getEnv
      let some ext ← Lean.Meta.getSimpExtension? `bitvec_to_nat | return none
      let mut st ← ext.getTheorems
      for nm in #[
        ``BitVec.shiftLeft_eq', ``BitVec.ushiftRight_eq',
        ``Nat.and_two_pow_sub_one_eq_mod,
        ``Nat.add_mod_mod, ``Nat.mod_add_mod,
        ``Nat.mul_mod_mod, ``Nat.mod_mul_mod, ``Nat.mod_mod
      ] do
        st ← addConstIfPresent env st nm
      let mut bvHyps : Array FVarId := #[]
      for decl in (← getLCtx) do
        if bvHyps.size < 24 && !decl.isImplementationDetail then
          let dty ← instantiateMVars decl.type
          if !dty.hasExprMVar && (← isProp dty) &&
             (dty.find? fun s => s.isConstOf ``BitVec).isSome &&
             (dty.find? fun s => s.isConstOf ``List).isNone &&
             exprSizeBounded dty 800 ≤ 800 then
            bvHyps := bvHyps.push decl.fvarId
      let congrThms ← Lean.Meta.getSimpCongrTheorems
      let simprocs ← Lean.Meta.Simp.getSimprocs
      let cfg : Lean.Meta.Simp.Config := {
        failIfUnchanged := false
        implicitDefEqProofs := false
        maxSteps := 2000
      }
      let ctx ← Lean.Meta.Simp.mkContext cfg #[st] congrThms
      let (res?, _) ← simpGoal g ctx (simprocs := #[simprocs]) (fvarIdsToSimp := bvHyps)
      match res? with
      | none => return some ()
      | some (_, g2) =>
        if (← tryClosePureBasic g2) then
          return some ()
        if (← tryOmegaMeta g2) then
          return some ()
        return none
    return stage2?.isSome

def hasByteSliceTrigger (e : Expr) : Bool :=
  (e.find? fun s =>
    let sc := s.cleanupAnnotations
    sc.isConstOf `AtomSep.Pure.readSlice ||
    sc.isConstOf `AtomSep.Pure.writeSlice ||
    sc.isConstOf ``AsmCore.leBytes16 ||
    sc.isConstOf ``AsmCore.leBytes32 ||
    sc.isConstOf ``AsmCore.leBytes64 ||
    sc.isConstOf ``AsmCore.leBytes128 ||
    sc.isConstOf ``List.take ||
    sc.isConstOf ``List.drop).isSome

def hasReadOrWriteSliceConst (e : Expr) : Bool :=
  (e.find? fun s =>
    let sc := s.cleanupAnnotations
    sc.isConstOf `AtomSep.Pure.readSlice || sc.isConstOf `AtomSep.Pure.writeSlice).isSome

/-- Strictly guarded fallback for `Eq (List (BitVec 8)) lhs rhs` involving `readSlice` /
    `writeSlice` / `leBytes*` / `List.take` / `List.drop`. Never unfolds user definitions. -/
def tryCloseByteSliceEqBounded (g : MVarId) : MetaM Bool := do
  g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if tgt.hasExprMVar || !tgt.isAppOfArity ``Eq 3 then
      return false
    let eqTy := (tgt.getArg! 0).cleanupAnnotations
    if !eqTy.isAppOfArity ``List 1 then
      return false
    let elemTy := (eqTy.getArg! 0).cleanupAnnotations
    if !elemTy.isAppOfArity ``BitVec 1 || evalGroundNat? (elemTy.getArg! 0) != some 8 then
      return false
    let lhs := tgt.getArg! 1
    let rhs := tgt.getArg! 2
    if !hasByteSliceTrigger lhs && !hasByteSliceTrigger rhs then
      return false
    if hasLargeClosedListGen lhs || hasLargeClosedListGen rhs then
      return false
    if exprSizeBounded tgt 1200 > 1200 then
      return false
    let env ← getEnv
    if fastDisjointByteLists env lhs rhs then
      return false
    let closed? ← withCappedHeartbeats? 15000 do
      let mut st : Lean.Meta.SimpTheorems := {}
      -- Higher-priority conditional `append` take/drop rules before general `take_append`/`drop_append`.
      let hiPrio := eval_prio default + 10
      for nm in #[
        ``List.take_append_of_le_length, ``List.drop_append_of_le_length,
        ``List.take_append_length, ``List.drop_append_length,
        ``List.take_of_length_le, ``List.drop_eq_nil_of_le,
        `AtomSep.Pure.readSlice_writeSlice_same, `AtomSep.Pure.readSlice_writeSlice_disjoint,
        `AtomSep.Pure.writeSlice_writeSlice_same,
        `AtomSep.Pure.readSlice_append_left, `AtomSep.Pure.readSlice_append_right,
        `AtomSep.Pure.readSlice_zero_exact, `AtomSep.Pure.readSlice_zero_append_two,
        `AtomSep.Pure.writeSlice_append_left, `AtomSep.Pure.writeSlice_append_right,
        `AtomSep.Pure.writeSlice_zero_append_two
      ] do
        st ← addConstIfPresent env st nm (prio := hiPrio)
      for nm in #[
        ``List.append_assoc, ``List.nil_append, ``List.append_nil,
        ``List.take_zero, ``List.drop_zero, ``List.take_nil, ``List.drop_nil,
        ``List.take_take, ``List.drop_drop, ``List.drop_take,
        ``List.take_append, ``List.drop_append,
        ``List.take_append_drop, ``List.take_length, ``List.drop_length,
        ``List.length_append, ``List.length_take, ``List.length_drop,
        ``List.length_cons, ``List.length_nil, ``List.length_replicate,
        ``List.append_right_inj, ``List.append_left_inj,
        ``Nat.sub_eq_zero_of_le, ``Nat.max_eq_max, ``Nat.min_eq_min,
        ``byteLen_leBytes16, ``byteLen_leBytes32, ``byteLen_leBytes64, ``byteLen_leBytes128,
        `AtomSep.Pure.leBytes16_length, `AtomSep.Pure.leBytes32_length,
        `AtomSep.Pure.leBytes64_length, `AtomSep.Pure.leBytes128_length,
        `AtomSep.Pure.readSlice_length, `AtomSep.Pure.writeSlice_length,
        `AtomSep.Pure.readSlice_append_span,
        `AtomSep.Pure.leBytes128_append,
        `AtomSep.Pure.leBytes16_word16OfBytesLE, `AtomSep.Pure.leBytes32_word32OfBytesLE,
        `AtomSep.Pure.leBytes64_word64OfBytesLE, `AtomSep.Pure.leBytes128_word128OfBytesLE,
        `AtomSep.Pure.word16OfBytesLE_leBytes16, `AtomSep.Pure.word32OfBytesLE_leBytes32,
        `AtomSep.Pure.word64OfBytesLE_leBytes64, `AtomSep.Pure.word128OfBytesLE_leBytes128,
        `AtomSep.Pure.word128OfBytesLE_leBytes64_pair_exact,
        `AtomSep.Pure.word128OfBytesLE_leBytes64_pair_assoc,
        `AtomSep.Pure.word128OfBytesLE_leBytes64_pair,
        `AtomSep.Pure.word64OfBytesLE_leBytes128_lo, `AtomSep.Pure.word64OfBytesLE_leBytes128_hi,
        `AtomSep.Pure.word64OfBytesLE_leBytes128_append_lo,
        `AtomSep.Pure.word64OfBytesLE_leBytes128_append_hi
      ] do
        st ← addConstIfPresent env st nm
      let congrThms ← Lean.Meta.getSimpCongrTheorems
      let simprocs ← Lean.Meta.Simp.getSimprocs
      let lenCtx ← mkByteLenSimpContext
      let discharger := mkArithSideDischarger lenCtx simprocs
      let cfg : Lean.Meta.Simp.Config := {
        failIfUnchanged := false
        implicitDefEqProofs := false
        maxSteps := 2000
      }
      let ctx ← Lean.Meta.Simp.mkContext cfg #[st] congrThms
      let (res1?, _) ← simpGoal g ctx (simprocs := #[simprocs]) (discharge? := some discharger)
      match res1? with
      | none => return some ()
      | some (_, g1) =>
        if (← tryClosePureBasic g1) then
          return some ()
        let tgt1 ← g1.withContext do instantiateMVars (← g1.getType)
        if hasReadOrWriteSliceConst tgt1 then
          let mut st2 := st
          if env.contains `AtomSep.Pure.readSlice then
            try st2 ← st2.addDeclToUnfold `AtomSep.Pure.readSlice catch _ => Pure.pure ()
          if env.contains `AtomSep.Pure.writeSlice then
            try st2 ← st2.addDeclToUnfold `AtomSep.Pure.writeSlice catch _ => Pure.pure ()
          let ctx2 ← Lean.Meta.Simp.mkContext cfg #[st2] congrThms
          let (res2?, _) ← simpGoal g1 ctx2 (simprocs := #[simprocs])
            (discharge? := some discharger)
          match res2? with
          | none => return some ()
          | some (_, g2) =>
            if (← tryClosePureBasic g2) then
              return some ()
        return none
    if closed?.isSome then
      return true
    -- Bounded `slice_smt` fallback for symbolic/nested `readSlice`/`writeSlice` equalities.
    if AtomSep.SpatialPlanner.proofLib.sep.useSpatialPlanner.get (← getOptions) then
      let s ← saveState
      let msgs ← Core.getMessageLog
      let ok ← tryCatchRuntimeEx (do
        let res? ← withCappedHeartbeats? 150000 do
          ProofLib.BV.SliceSmt.sliceSmtGoal g (timeoutMsOverride? := some 1000)
          return some ()
        return res?.isSome) fun _ => return false
      if ok then
        return true
      restoreState s
      Core.setMessageLog msgs
    return false

/-- All-or-nothing bounded fallback for side obligations left open by the primary pipeline. -/
def tryCloseSideObligationFallback (g : MVarId) : MetaM Bool := do
  if (← tryCloseBitVecEqBounded g) then
    return true
  if (← tryCloseByteSliceEqBounded g) then
    return true
  if (← AtomSep.SpatialPlanner.tryCloseSpatialArithGoal g) then
    return true
  return false

/-- Try closing a side condition (`need ≤ cap`, `bs.length = len`, etc.) via basic/simp/omega,
    with a strictly bounded fallback for `BitVec` and byte-slice (`readSlice`/`writeSlice`)
    equalities when `useFallback` or `atomsep.sep.autoCloseResiduals` is enabled.
    Skips `omega` on non-arithmetic goals (before and after `simp`) and reuses the cached
    `Nat.max_eq_max`/`Nat.min_eq_min` simp table. -/
def tryCloseSideObligation (g : MVarId) (useFallback : Bool := false) : MetaM (Option MVarId) := do
  let opts ← getOptions
  let allowFallback := useFallback || opts.getBool `atomsep.sep.autoCloseResiduals false
  if (← tryClosePureBasic g) then
    return none
  let tgt ← g.withContext do instantiateMVars (← g.getType)
  let env ← getEnv
  if isOmegaRelevantProp env tgt then
    if (← tryOmegaMeta g) then
      return none
  if tgt.hasExprMVar then
    return some g
  let (ctx, simprocs) ← AtomSep.SpatialPlanner.getCachedSideObligSimp
  let s ← saveState
  try
    let (res?, _) ← simpGoal g ctx (simprocs := #[simprocs])
    match res? with
    | none => return none
    | some (_, g') =>
      if (← tryClosePureBasic g') then
        return none
      let tgt' ← g'.withContext do instantiateMVars (← g'.getType)
      if isOmegaRelevantProp env tgt' then
        if (← tryOmegaMeta g') then
          return none
      if allowFallback then
        if (← tryCloseSideObligationFallback g') then
          return none
      return some g'
  catch _ =>
    restoreState s
    if allowFallback then
      if (← tryCloseSideObligationFallback g) then
        return none
    return some g

/-- Non-destructively attempt to prove `propTy` via `tryCloseSideObligation`, returning `some prf`
    when closed completely and rolling back state otherwise. -/
def tryProveSideProp? (propTy : Expr) (useFallback : Bool := false) : MetaM (Option Expr) := do
  let propTy ← instantiateMVars propTy
  if propTy.hasExprMVar then
    return none
  let s ← saveState
  let m ← mkFreshExprSyntheticOpaqueMVar propTy
  if (← tryCloseSideObligation m.mvarId! useFallback).isNone then
    return some (← instantiateMVars m)
  restoreState s
  return none

inductive RhsAction where
  | dropTrue (q : Expr) (tExpr : Expr)
  | matched (p : Expr) (q : Expr) (inTree : Expr) (outTree : Expr) (hpull : Expr)
  | matchedEq (p : Expr) (q : Expr) (inTree : Expr) (outTree : Expr) (hpull : Expr) (heq : Expr)
  | pureGoal (q : Expr) (psi : Expr) (tExpr : Expr)
  | frameStack (spL spR cap need p q inTree outTree hpull : Expr)
  | framePtsToPersist (addrL addrR dq bsL bsR p q inTree outTree hpull : Expr)
  | framePtsToUninit (addrL addrR bs len p q inTree outTree hpull : Expr)
  | carveSlice (p q : Expr) (leftovers : Array Expr)
      (inTree linTree outTree hpull hins hcarve : Expr)
  deriving Inhabited

inductive SepRwKind where
  | eq (a b : Expr)
  | entails (a b : Expr)
  | bupd (a b : Expr)
  deriving Inhabited

def isFullDfrac (dq : Expr) : MetaM Bool := do
  let dq ← instantiateMVars dq
  if isBareMVar dq then
    return false
  let fullConst := mkConst ``Dfrac.full
  if dq == fullConst then
    return true
  if !dq.hasExprMVar then
    return (← withReducibleAndInstances <| isDefEq dq fullConst)
  return false

def isDiscardedDfrac (dq : Expr) : MetaM Bool := do
  let dq ← instantiateMVars dq
  if isBareMVar dq then
    return false
  let discConst := mkConst ``Dfrac.discarded
  if dq == discConst then
    return true
  if !dq.hasExprMVar then
    return (← withReducibleAndInstances <| isDefEq dq discConst)
  return false

end SepTacImpl

/-- Build a literal `List PropTy` expression `[P_0, ..., P_{n-1}]` in `O(n)`. -/
def mkSepListExprOps (atoms : Array Expr) (ops : SepOpsNames) : Expr := Id.run do
  let mut acc := SepTacImpl.mkSepNil ops
  let mut i := atoms.size
  while i > 0 do
    i := i - 1
    acc := SepTacImpl.mkSepCons atoms[i]! acc ops
  return acc

/-- Flatten a spatial expression `e` into `atoms` and prove `e = sepBig listExpr` in `O(n)`. -/
def flattenSepConjOps (e : Expr) (ops : SepOpsNames) : MetaM FlatSepConj := do
  let e ← instantiateMVars e
  let nilExpr := SepTacImpl.mkSepNil ops
  let (revAtoms, outList, hAux) := SepTacImpl.flattenAux e #[] nilExpr ops
  let prf := mkApp3 (ops.mkComb ops.flattenTop) e outList hAux
  return { atoms := revAtoms.reverse, listExpr := outList, eqProof := prf }

/-- Convert `atoms` back to a right-associated `∗`-conjunction `R` with proof `sepBig list = R`. -/
def unflattenSepBigOps (atoms : Array Expr) (ops : SepOpsNames) : Expr × Expr := Id.run do
  if atoms.isEmpty then
    return (mkConst ops.emp, ops.mkComb ops.sepBigNil)
  let last := atoms[atoms.size - 1]!
  let mut curConj := last
  let mut curList := SepTacImpl.mkSepCons last (SepTacImpl.mkSepNil ops) ops
  let mut curPrf := mkApp (ops.mkComb ops.sepBigSingleton) last
  let mut i := atoms.size - 1
  while i > 0 do
    i := i - 1
    let p := atoms[i]!
    let nextConj := mkApp2 (mkConst ops.sepConj) p curConj
    curPrf := mkApp4 (ops.mkComb ops.unflattenCons) p curList curConj curPrf
    curList := SepTacImpl.mkSepCons p curList ops
    curConj := nextConj
  return (curConj, curPrf)

/-- Synthesize persistence typeclass `ops.persistentClass atom` if `atom` is persistent. -/
def isSepPersistentOps (atom : Expr) (ops : SepOpsNames) : MetaM (Option Expr) := do
  let atom ← instantiateMVars atom
  if SepTacImpl.isBareMVar atom then
    return none
  synthInstance? (mkApp (mkConst ops.persistentClass) atom)

/-- Pull atom `idx` to the front of `sepBig`, optionally duplicating if persistent. -/
def pullAtomToFrontProofOps (atoms : Array Expr) (idx : Nat) (dupPersistent : Bool := false)
    (ops : SepOpsNames) :
    MetaM PullAtomResult :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
  if idx >= atoms.size then
    throwError "pullAtomToFrontProofOps: index {idx} out of bounds (size {atoms.size})"
  let atom := atoms[idx]!
  let (linRest, linList, linPrf) := SepTacImpl.pullLinearAt atoms idx ops
  if dupPersistent then
    if let some inst ← isSepPersistentOps atom ops then
      let fullList := mkSepListExprOps atoms ops
      let dupPrf := mkApp5 (ops.mkComb ops.sepBigDupOfPull) fullList linList atom inst linPrf
      return {
        atom := atom
        restAtoms := atoms
        restListExpr := fullList
        eqProof := dupPrf
        wasDuplicated := true
      }
  return {
    atom := atom
    restAtoms := linRest
    restListExpr := linList
    eqProof := linPrf
    wasDuplicated := false
  }

namespace SepTacImpl

/-- Divide-and-conquer `O(log m)` binary fold over `(inT, outT, prf, qTree)` steps (`lo < hi`),
    using `compConst` (`sepTree_comp_eq`, `sepTree_comp_plain`, or `sepTree_comp_bupd`). -/
partial def foldStepRange
    (compConst : Name)
    (steps : Array (Expr × Expr × Expr × MetaSepTree))
    (lo hi : Nat) (ops : SepOpsNames) : Expr × Expr × Expr × MetaSepTree :=
  let len := hi - lo
  if len ≤ 1 then
    steps[lo]!
  else
    let mid := lo + len / 2
    let (t0, t1, hL, qL) := foldStepRange compConst steps lo mid ops
    let (_, t2, hR, qR) := foldStepRange compConst steps mid hi ops
    let qNode := mkSepTreeNode qL qR ops
    let prf := mkApp7 (ops.mkComb compConst) t0 t1 t2 (qL.expr ops) (qR.expr ops) hL hR
    (t0, t2, prf, qNode)

partial def searchPullTargetsIdx
    (targetAtoms : Array Expr) (j : Nat)
    (idx : AtomIndex) (usedSlots : Array Nat)
    (dupPersistent : Bool) (budget : IO.Ref Nat)
    (ops : SepOpsNames) :
    MetaM (Option (Array (Nat × Bool × Option Expr))) := do
  if j >= targetAtoms.size then
    return some #[]
  let aj ← instIfMVar targetAtoms[j]!
  if isBareMVar aj then
    return none
  let expFn := fun e => expandExposedAtomOps e ops
  let famFn := knownHeadFamily? ops
  let addrFn := fun nm => isSpatialAddrPred nm ops
  let idxCur ← idx.instantiateIfMVar expFn famFn addrFn isObjLinkAtomPred
  let rawCands ← idxCur.candidatesFor aj true expFn famFn addrFn isObjLinkAtomPred
  let mut pass1 : Array Nat := #[]
  let mut pass2 : Array Nat := #[]
  for sId in rawCands do
    if usedSlots.contains sId then
      if dupPersistent then
        pass2 := pass2.push sId
    else
      pass1 := pass1.push sId
  let candidates := pass1 ++ pass2
  let allowFb := rawCands.size ≤ 4
  for sId in candidates do
    let remBudget ← budget.get
    if remBudget == 0 then
      return none
    budget.set (remBudget - 1)
    let saved ← saveState
    let p := idxCur.slots[sId]!.atom
    if (← matchOrCanonAtom p aj true allowFb ops) then
      let pInst ← instIfMVar p
      let persInst? ← if dupPersistent then isSepPersistentOps pInst ops else Pure.pure none
      let wasDup : Bool := persInst?.isSome
      let nextIdx := if wasDup then idxCur else idxCur.consumeSlot sId
      let nextUsed := usedSlots.push sId
      if let some restSteps ← searchPullTargetsIdx targetAtoms (j + 1)
          nextIdx nextUsed dupPersistent budget ops then
        return some (#[(sId, wasDup, persInst?)] ++ restSteps)
    restoreState saved
  return none

/-- Prove `rhsCore = reordTree.eval` for a known `(actOrigIdxs, unmOrigIdxs)` partition of
    `0 .. rhsAtomsInst.size - 1` in `O(m log m)` size and `O(log m)` depth. -/
def buildBalancedRhsPermEq
    (rhsCore : Expr)
    (actOrigIdxs unmOrigIdxs : Array Nat)
    (ops : SepOpsNames) : Expr × MetaSepTree × MetaSepTree := Id.run do
  let sepTy := sepPropConstOps ops
  let (rhsBalTree, rhsAtomsInst, rhsPaths, hCoreEqBal) := buildDirectSepTree rhsCore ops
  let K := actOrigIdxs.size
  let U := unmOrigIdxs.size
  if K == 0 && U == 0 then
    let hEmp := proveAllEmptySepTree rhsBalTree ops
    let hEq := mkApp6 (mkConst ``Eq.trans [Level.one]) sepTy
      rhsCore (rhsBalTree.evalExpr ops) (mkConst ops.emp) hCoreEqBal hEmp
    return (hEq, .empty, .empty)
  let mut curTree := rhsBalTree
  let mut actSteps : Array (Expr × Expr × Expr × MetaSepTree) := #[]
  for idx in [0 : K] do
    let orig := actOrigIdxs[idx]!
    let q := rhsAtomsInst[orig]!
    let (_, holeTree, hpull) := pullMetaSepTreeAt curTree rhsPaths[orig]! ops
    let stepPrf := mkApp6 (ops.mkComb ops.sepTreeStepEq)
      q q (curTree.expr ops) (holeTree.expr ops) hpull (mkApp (ops.mkComb ops.propRfl) q)
    actSteps := actSteps.push (curTree.expr ops, holeTree.expr ops, stepPrf, mkSepTreeLeaf q ops)
    curTree := holeTree
  let mut unmSteps : Array (Expr × Expr × Expr × MetaSepTree) := #[]
  for idx in [0 : U] do
    let orig := unmOrigIdxs[idx]!
    let q := rhsAtomsInst[orig]!
    let (_, holeTree, hpull) := pullMetaSepTreeAt curTree rhsPaths[orig]! ops
    let stepPrf := mkApp6 (ops.mkComb ops.sepTreeStepEq)
      q q (curTree.expr ops) (holeTree.expr ops) hpull (mkApp (ops.mkComb ops.propRfl) q)
    unmSteps := unmSteps.push (curTree.expr ops, holeTree.expr ops, stepPrf, mkSepTreeLeaf q ops)
    curTree := holeTree
  let hAllEmp := proveAllEmptySepTree curTree ops
  if K > 0 && U == 0 then
    let (t0, tEnd, hAct, qAct) := foldStepRange ops.sepTreeCompEq actSteps 0 K ops
    let hPerm := mkApp5 (ops.mkComb ops.sepTreeClosePermEq) t0 tEnd (qAct.expr ops) hAct hAllEmp
    let hFull := mkApp6 (mkConst ``Eq.trans [Level.one]) sepTy
      rhsCore (rhsBalTree.evalExpr ops) (qAct.evalExpr ops) hCoreEqBal hPerm
    return (hFull, qAct, .empty)
  else if K == 0 && U > 0 then
    let (t0, tEnd, hUnm, qUnm) := foldStepRange ops.sepTreeCompEq unmSteps 0 U ops
    let hPerm := mkApp5 (ops.mkComb ops.sepTreeClosePermEq) t0 tEnd (qUnm.expr ops) hUnm hAllEmp
    let hFull := mkApp6 (mkConst ``Eq.trans [Level.one]) sepTy
      rhsCore (rhsBalTree.evalExpr ops) (qUnm.evalExpr ops) hCoreEqBal hPerm
    return (hFull, .empty, qUnm)
  else
    let (t0, tMid, hAct, qAct) := foldStepRange ops.sepTreeCompEq actSteps 0 K ops
    let (_, tEnd, hUnm, qUnm) := foldStepRange ops.sepTreeCompEq unmSteps 0 U ops
    let qBoth := mkSepTreeNode qAct qUnm ops
    let hComb := mkApp7 (ops.mkComb ops.sepTreeCompEq)
      t0 tMid tEnd (qAct.expr ops) (qUnm.expr ops) hAct hUnm
    let hPerm := mkApp5 (ops.mkComb ops.sepTreeClosePermEq) t0 tEnd (qBoth.expr ops) hComb hAllEmp
    let hFull := mkApp6 (mkConst ``Eq.trans [Level.one]) sepTy
      rhsCore (rhsBalTree.evalExpr ops) (qBoth.evalExpr ops) hCoreEqBal hPerm
    return (hFull, qAct, qUnm)

partial def proveSepPermEntailsOps (lhs rhs : Expr) (ops : SepOpsNames) :
    MetaM (Option Expr) :=
  withSepRecDepth do
  let lhs ← instIfMVar lhs
  let rhs ← instIfMVar rhs
  if !lhs.hasExprMVar && !rhs.hasExprMVar && lhs.cleanupAnnotations == rhs.cleanupAnnotations then
    return some (mkApp (ops.mkComb ops.entailsRefl) lhs)
  let expFn := fun e => expandExposedAtomOps e ops
  let famFn := knownHeadFamily? ops
  let addrFn := fun nm => isSpatialAddrPred nm ops
  let (t0, lhsAtoms, paths0, hLhsEq) := buildDirectSepTree lhs ops
  let (rhsBal, rhsAtoms, _, hRhsEq) := buildDirectSepTree rhs ops
  if !lhs.hasExprMVar && rhsAtoms.size ≥ 1 then
    let lastAtom ← instIfMVar rhsAtoms.back!
    if lastAtom.isMVar then
      let prefixLen := rhsAtoms.size - 1
      let mut curTree := t0
      let mut idx ← buildAtomIndex lhsAtoms paths0 expFn famFn addrFn isObjLinkAtomPred
      let mut ok := true
      for j in [0 : prefixLen] do
        let q := rhsAtoms[j]!
        let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
        let allowFb := cands.size ≤ 4
        let mut found? : Option Nat := none
        for sId in cands do
          if (← matchOrCanonAtom idx.slots[sId]!.atom q false allowFb ops) then
            found? := some sId
            break
        match found? with
        | some sId =>
          let p := idx.slots[sId]!.atom
          if (← isSepPersistentOps p ops).isNone then
            let (_, holeT, _) := pullMetaSepTreeAt curTree idx.slots[sId]!.path ops
            curTree := holeT
            idx := idx.consumeSlot sId
        | none => ok := false; break
      if ok then
        let (remConj, _) := unflattenMetaSepTree curTree ops
        lastAtom.mvarId!.assign remConj
        let rhsInst ← instantiateMVars rhs
        return (← proveSepPermEntailsOps lhs rhsInst ops)
  if rhsAtoms.isEmpty then
    let hRhsEmp := mkApp6 (mkConst ``Eq.trans [Level.one]) (sepPropConstOps ops)
      rhs (rhsBal.evalExpr ops) (mkConst ops.emp) hRhsEq (proveAllEmptySepTree rhsBal ops)
    let h0 := mkApp3 (ops.mkComb ops.sepTreeFinish00Plain) (t0.expr ops) rhs hRhsEmp
    return some (mkApp5 (ops.mkComb ops.entailsLhsEq) lhs (t0.evalExpr ops) rhs hLhsEq h0)
  let mut curTree := t0
  let mut idx ← buildAtomIndex lhsAtoms paths0 expFn famFn addrFn isObjLinkAtomPred
  let mut steps : Array (Expr × Expr × Expr × MetaSepTree) := #[]
  for j in [0 : rhsAtoms.size] do
    let q := rhsAtoms[j]!
    let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
    let allowFb := cands.size ≤ 4
    let mut found? : Option Nat := none
    for sId in cands do
      if (← matchOrCanonAtom idx.slots[sId]!.atom q false allowFb ops) then
        found? := some sId
        break
    let some sId := found?
      | return none
    let (p, holeTree, hpull) := pullMetaSepTreeAt curTree idx.slots[sId]!.path ops
    let heq ← mkMatchedAtomEqProof p q ops
    if let some inst ← isSepPersistentOps p ops then
      let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
        (curTree.expr ops) (holeTree.expr ops) p inst hpull
      let st := mkApp6 (ops.mkComb ops.sepTreeStepMatchPlain)
        p q (curTree.expr ops) (curTree.expr ops) dupPrf heq
      steps := steps.push (curTree.expr ops, curTree.expr ops, st, mkSepTreeLeaf q ops)
    else
      let st := mkApp6 (ops.mkComb ops.sepTreeStepMatchPlain)
        p q (curTree.expr ops) (holeTree.expr ops) hpull heq
      steps := steps.push (curTree.expr ops, holeTree.expr ops, st, mkSepTreeLeaf q ops)
      curTree := holeTree
      idx := idx.consumeSlot sId
  let (_, tEnd, hAct, qTree) := foldStepRange ops.sepTreeCompPlain steps 0 steps.size ops
  let hFin := mkApp6 (ops.mkComb ops.sepTreeFinishK0Plain)
    (t0.expr ops) (qTree.expr ops) tEnd rhs hRhsEq hAct
  return some (mkApp5 (ops.mkComb ops.entailsLhsEq) lhs (t0.evalExpr ops) rhs hLhsEq hFin)

partial def proveSepPermEqOps (lhs rhs : Expr) (ops : SepOpsNames) :
    MetaM (Option Expr) :=
  withSepRecDepth do
  let lhs ← instIfMVar lhs
  let rhs ← instIfMVar rhs
  if !lhs.hasExprMVar && !rhs.hasExprMVar && lhs.cleanupAnnotations == rhs.cleanupAnnotations then
    return some (mkApp (ops.mkComb ops.propRfl) lhs)
  let expFn := fun e => expandExposedAtomOps e ops
  let famFn := knownHeadFamily? ops
  let addrFn := fun nm => isSpatialAddrPred nm ops
  let (t0, lhsAtoms, paths0, hLhsEq) := buildDirectSepTree lhs ops
  let (rhsBal, rhsAtoms, _, hRhsEq) := buildDirectSepTree rhs ops
  if !lhs.hasExprMVar && rhsAtoms.size ≥ 1 then
    let lastAtom ← instIfMVar rhsAtoms.back!
    if lastAtom.isMVar then
      let prefixLen := rhsAtoms.size - 1
      let mut curTree := t0
      let mut idx ← buildAtomIndex lhsAtoms paths0 expFn famFn addrFn isObjLinkAtomPred
      let mut ok := true
      for j in [0 : prefixLen] do
        let q := rhsAtoms[j]!
        let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
        let allowFb := cands.size ≤ 4
        let mut found? : Option Nat := none
        for sId in cands do
          if (← matchOrCanonAtom idx.slots[sId]!.atom q false allowFb ops) then
            found? := some sId
            break
        match found? with
        | some sId =>
          let (_, holeT, _) := pullMetaSepTreeAt curTree idx.slots[sId]!.path ops
          curTree := holeT
          idx := idx.consumeSlot sId
        | none => ok := false; break
      if ok then
        let (remConj, _) := unflattenMetaSepTree curTree ops
        lastAtom.mvarId!.assign remConj
        let rhsInst ← instantiateMVars rhs
        return (← proveSepPermEqOps lhs rhsInst ops)
  if lhsAtoms.size == rhsAtoms.size then
    if lhsAtoms.isEmpty then
      let eqPrf := mkApp7 (ops.mkComb ops.sepTreeFinishPermEq)
        lhs rhs (t0.expr ops) (rhsBal.expr ops) hLhsEq hRhsEq
        (mkApp (ops.mkComb ops.propRfl) (mkConst ops.emp))
      return some eqPrf
    let mut curTree := t0
    let mut idx ← buildAtomIndex lhsAtoms paths0 expFn famFn addrFn isObjLinkAtomPred
    let mut steps : Array (Expr × Expr × Expr × MetaSepTree) := #[]
    let mut allMatched := true
    for j in [0 : rhsAtoms.size] do
      let q := rhsAtoms[j]!
      let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
      let allowFb := cands.size ≤ 4
      let mut found? : Option Nat := none
      for sId in cands do
        if (← matchOrCanonAtom idx.slots[sId]!.atom q false allowFb ops) then
          found? := some sId
          break
      match found? with
      | some sId =>
        let (p, holeTree, hpull) := pullMetaSepTreeAt curTree idx.slots[sId]!.path ops
        let heq ← mkMatchedAtomEqProof p q ops
        let st := mkApp6 (ops.mkComb ops.sepTreeStepEq)
          p q (curTree.expr ops) (holeTree.expr ops) hpull heq
        steps := steps.push (curTree.expr ops, holeTree.expr ops, st, mkSepTreeLeaf q ops)
        curTree := holeTree
        idx := idx.consumeSlot sId
      | none =>
        allMatched := false
        break
    if allMatched then
      let (_, tEnd, hAct, qTree) := foldStepRange ops.sepTreeCompEq steps 0 steps.size ops
      let hEmpty := proveAllEmptySepTree curTree ops
      let hTreeEq := mkApp5 (ops.mkComb ops.sepTreeClosePermEq)
        (t0.expr ops) tEnd (qTree.expr ops) hAct hEmpty
      let eqPrf := mkApp7 (ops.mkComb ops.sepTreeFinishPermEq)
        lhs rhs (t0.expr ops) (rhsBal.expr ops) hLhsEq hRhsEq hTreeEq
      return some eqPrf
  if let some hLR ← proveSepPermEntailsOps lhs rhs ops then
    if let some hRL ← proveSepPermEntailsOps rhs lhs ops then
      return some (mkApp4 (ops.mkComb ops.entailsAntisymm) lhs rhs hLR hRL)
  return none

def mkNatAddExpr (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
    (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkConst ``instHAdd [Level.zero] |>.app (mkConst ``Nat) |>.app (mkConst ``instAddNat)) a b

def mkNatSubExpr (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HSub.hSub [Level.zero, Level.zero, Level.zero])
    (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
    (mkConst ``instHSub [Level.zero] |>.app (mkConst ``Nat) |>.app (mkConst ``instSubNat)) a b

def mkNatAddFold (a b : Expr) : Expr × Expr :=
  match asNatLitVal? a, asNatLitVal? b with
  | some na, some nb =>
    let s := mkNatLit (na + nb)
    (s, mkApp (mkConst ``nat_rfl) s)
  | _, _ =>
    let s := mkNatAddExpr a b
    (s, mkApp (mkConst ``nat_rfl) s)

def mkNatSubFold (a b : Expr) : Expr × Expr :=
  match asNatLitVal? a, asNatLitVal? b with
  | some na, some nb =>
    let d := mkNatLit (na - nb)
    (d, mkApp (mkConst ``nat_rfl) d)
  | _, _ =>
    let d := mkNatSubExpr a b
    (d, mkApp (mkConst ``nat_rfl) d)

def mkSufAddrProof (baseL offExpr : Expr) : Expr × Expr :=
  if let some (rootL, kLExpr) := asBv64Add? baseL then
    if let (some kArg, some nOff) := (asBv64OfNatArg? kLExpr, asNatLitVal? offExpr) then
      if let some nK := asNatLitVal? kArg then
        let sufAddr := mkBv64AddExpr rootL (mkBv64OfNat (mkNatLit (nK + nOff)))
        let hsuf := mkApp3 (mkConst ``bv64_add_ofNat_add) rootL (mkNatLit nK) (mkNatLit nOff)
        (sufAddr, hsuf)
      else
        let s := mkBv64AddExpr baseL (mkBv64OfNat offExpr)
        (s, mkApp (mkConst ``bv64_rfl) s)
    else
      let s := mkBv64AddExpr baseL (mkBv64OfNat offExpr)
      (s, mkApp (mkConst ``bv64_rfl) s)
  else
    let s := mkBv64AddExpr baseL (mkBv64OfNat offExpr)
    (s, mkApp (mkConst ``bv64_rfl) s)

partial def decomposeRelOffsetAux? (fuel : Nat) (baseL addrR : Expr) :
    MetaM (Option (Expr × Bool × Expr)) := do
  let baseL ← instantiateMVars baseL
  let addrR ← instantiateMVars addrR
  if isBareMVar baseL || isBareMVar addrR then
    return none
  if baseL == addrR ||
     (!baseL.hasExprMVar && !addrR.hasExprMVar &&
      ((← isDefEqReducibleNoZetaDelta baseL addrR) || (← isDefEqOpenSafe baseL addrR 12))) then
    return some (mkNatLit 0, true, mkApp (mkConst ``bv64_rfl) baseL)
  if fuel == 0 then
    return none
  let some (lhs, rhs) := asBv64Add? addrR | return none
  let mkRhsStep (base hb : Expr) : Expr × Expr :=
    if let some kArg := asBv64OfNatArg? rhs then
      (kArg, mkApp6 (mkConst ``bv64_add_ofNat_congr) base lhs addrR kArg hb
        (mkApp (mkConst ``bv64_rfl) addrR))
    else
      let off := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) rhs
      (off, mkApp4 (mkConst ``bv64_add_ofNat_toNat) base lhs rhs hb)
  if lhs == baseL ||
     (!baseL.hasExprMVar && !lhs.hasExprMVar &&
      ((← isDefEqReducibleNoZetaDelta baseL lhs) || (← isDefEqOpenSafe baseL lhs 12))) then
    let (off, hOff) := mkRhsStep baseL (mkApp (mkConst ``bv64_rfl) baseL)
    if asNatLitVal? off == some 0 then
      return some (mkNatLit 0, true, mkApp3 (mkConst ``bv64_eq_add_zero) baseL addrR hOff)
    else
      return some (off, false, hOff)
  if let some (off1, isZ1, h1) ← decomposeRelOffsetAux? (fuel - 1) baseL lhs then
    let (off2, h2) := mkRhsStep lhs (mkApp (mkConst ``bv64_rfl) lhs)
    if isZ1 then
      let hComb := mkApp6 (mkConst ``bv64_add_ofNat_congr) baseL lhs addrR off2 h1 h2
      if asNatLitVal? off2 == some 0 then
        return some (mkNatLit 0, true, mkApp3 (mkConst ``bv64_eq_add_zero) baseL addrR hComb)
      else
        return some (off2, false, hComb)
    else
      let (sumOff, hSum) := mkNatAddFold off1 off2
      let hComb := mkApp9 (mkConst ``bv64_add_ofNat_trans)
        baseL lhs addrR off1 off2 sumOff h1 h2 hSum
      if asNatLitVal? sumOff == some 0 then
        return some (mkNatLit 0, true, mkApp3 (mkConst ``bv64_eq_add_zero) baseL addrR hComb)
      else
        return some (sumOff, false, hComb)
  if let some (rootL, kLExpr) := asBv64Add? baseL then
    if let (some kLArg, some kRArg) := (asBv64OfNatArg? kLExpr, asBv64OfNatArg? rhs) then
      if let (some kL, some kR) := (asNatLitVal? kLArg, asNatLitVal? kRArg) then
        if kL < kR &&
           (rootL == lhs ||
            (!rootL.hasExprMVar && !lhs.hasExprMVar &&
             (← withReducibleAndInstances <| isDefEq rootL lhs))) then
          let diff := mkNatLit (kR - kL)
          let hEq := mkApp3 (mkConst ``bv64_add_ofNat_add) rootL (mkNatLit kL) diff
          return some (diff, false, hEq)
  return none

/-- Decompose `addrR` relative to `baseL` as `off = 0` (`h : baseL = addrR`) or
    `off > 0` (`h : baseL + BitVec.ofNat 64 off = addrR`). -/
def decomposeRelOffset? (baseL addrR : Expr) : MetaM (Option (Expr × Bool × Expr)) :=
  decomposeRelOffsetAux? 4 baseL addrR

def bv8TypeExpr : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
def byteListTypeExpr : Expr := mkApp (mkConst ``List [Level.zero]) bv8TypeExpr

def mkByteListTake (n bs : Expr) : Expr :=
  mkApp3 (mkConst ``List.take [Level.zero]) bv8TypeExpr n bs

def mkByteListDrop (n bs : Expr) : Expr :=
  mkApp3 (mkConst ``List.drop [Level.zero]) bv8TypeExpr n bs

def mkByteListLen (bs : Expr) : Expr :=
  mkApp2 (mkConst ``List.length [Level.zero]) bv8TypeExpr bs

def mkNatLeExpr (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat) (mkConst ``instLENat) a b

def mkNatEqExpr (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) a b

def mkByteListEqExpr (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.one]) byteListTypeExpr a b

def candidateSliceLengthsOps (q bsR : Expr) (ops : SepOpsNames) : Array Expr :=
  let qc := q.cleanupAnnotations
  let bc := bsR.cleanupAnnotations
  if ops.ptsToU8?.any (fun nm => qc.isAppOfArity nm 3) then #[mkNatLit 1]
  else if ops.ptsToU16?.any (fun nm => qc.isAppOfArity nm 3) then #[mkNatLit 2]
  else if ops.ptsToU32?.any (fun nm => qc.isAppOfArity nm 3) then #[mkNatLit 4]
  else if ops.ptsToU64?.any (fun nm => qc.isAppOfArity nm 3) then #[mkNatLit 8]
  else if ops.ptsToU128?.any (fun nm => qc.isAppOfArity nm 3) then #[mkNatLit 16]
  else if bc.isAppOfArity ``List.take 3 then
    let arg := bc.getArg! 1
    if isBareMVar arg then #[mkByteListLen bsR] else #[arg, mkByteListLen bsR]
  else if let some staticN := estByteListLen? bsR then
    #[mkNatLit staticN, mkByteListLen bsR]
  else #[mkByteListLen bsR]

def tryProveNatEqFast? (a b : Expr) : MetaM (Option Expr) := do
  if a == b then
    return some (mkApp (mkConst ``nat_rfl) a)
  if let (some na, some nb) := (evalGroundNat? a, evalGroundNat? b) then
    if na != nb then return none
    if !a.hasFVar && !b.hasFVar && !a.hasExprMVar && !b.hasExprMVar then
      return some (mkApp (mkConst ``nat_rfl) a)
  tryProveSideProp? (mkNatEqExpr a b)

def tryProveNatLeFast? (a b : Expr) : MetaM (Option Expr) := do
  if let (some na, some nb) := (evalGroundNat? a, evalGroundNat? b) then
    if na > nb then return none
    if !a.hasFVar && !b.hasFVar && !a.hasExprMVar && !b.hasExprMVar then
      let hble := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      return some (mkApp3 (mkConst ``nat_le_of_ble_eq_true) a b hble)
  tryProveSideProp? (mkNatLeExpr a b)

def tryProveNatLeByteLenFast? (lhsNat bsL : Expr) : MetaM (Option Expr) := do
  if let some prf := proveStaticNatLeByteLen? lhsNat bsL then
    return some prf
  if let (some k, some m) := (evalGroundNat? lhsNat, estByteListLen? bsL) then
    if k > m then return none
  tryProveSideProp? (mkNatLeExpr lhsNat (mkByteListLen bsL))

def tryProveNatEqByteLenFast? (lhsNat bsL : Expr) : MetaM (Option Expr) := do
  if let some (m, prfLen) := proveStaticByteListLen? bsL then
    if let some k := evalGroundNat? lhsNat then
      if k != m then return none
      if !lhsNat.hasFVar && !lhsNat.hasExprMVar then
        let mLit := mkNatLit m
        let h1 := mkApp (mkConst ``nat_rfl) lhsNat
        let hSym := mkApp4 (mkConst ``Eq.symm [Level.one]) (mkConst ``Nat) (mkByteListLen bsL) mLit prfLen
        return some (mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat)
          lhsNat mLit (mkByteListLen bsL) h1 hSym)
  if let (some k, some m) := (evalGroundNat? lhsNat, estByteListLen? bsL) then
    if k != m then return none
  tryProveSideProp? (mkNatEqExpr lhsNat (mkByteListLen bsL))

def tryProveByteLenEqNatFast? (bsL rhsNat : Expr) : MetaM (Option Expr) := do
  if let some (m, prfLen) := proveStaticByteListLen? bsL then
    if let some k := evalGroundNat? rhsNat then
      if k != m then return none
      if !rhsNat.hasFVar && !rhsNat.hasExprMVar then
        let mLit := mkNatLit m
        let h2 := mkApp (mkConst ``nat_rfl) rhsNat
        return some (mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat)
          (mkByteListLen bsL) mLit rhsNat prfLen h2)
  if let (some k, some m) := (evalGroundNat? rhsNat, estByteListLen? bsL) then
    if k != m then return none
  tryProveSideProp? (mkNatEqExpr (mkByteListLen bsL) rhsNat)

def tryProveByteElemEqFast? (x y : Expr) : MetaM (Option Expr) := do
  if x == y then
    return some (mkApp2 (mkConst ``Eq.refl [Level.one]) bv8TypeExpr x)
  if !x.hasExprMVar && !y.hasExprMVar then
    let s ← saveState
    if (← withReducibleAndInstances <| isDefEq x y) then
      return some (mkApp2 (mkConst ``Eq.refl [Level.one]) bv8TypeExpr x)
    restoreState s
    if (← isDefEqOpenSafe x y) then
      return some (mkApp2 (mkConst ``Eq.refl [Level.one]) bv8TypeExpr x)
  return none

def tryProveByteListEqFast? (lhsBs rhsBs : Expr) : MetaM (Option Expr) := do
  let lhsBs ← instIfMVar lhsBs
  let rhsBs ← instIfMVar rhsBs
  if lhsBs == rhsBs then
    return some (mkApp (mkConst ``byteList_rfl) rhsBs)
  let env ← getEnv
  if fastDisjointByteLists env lhsBs rhsBs then
    return none
  let isBv8Ty (t : Expr) : Bool :=
    let tc := t.cleanupAnnotations
    tc.isAppOfArity ``BitVec 1 && evalGroundNat? (tc.getArg! 0) == some 8
  let lc := lhsBs.cleanupAnnotations
  let rc := rhsBs.cleanupAnnotations
  if rc.isAppOfArity ``List.replicate 3 && isBv8Ty (rc.getArg! 0) then
    let mRExpr := rc.getArg! 1
    let yExpr := rc.getArg! 2
    if let some mRNat := evalGroundNat? mRExpr then
      let trueRefl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      if lc.isAppOfArity ``List.take 3 && isBv8Ty (lc.getArg! 0) then
        let mExpr := lc.getArg! 1
        let inner := (lc.getArg! 2).cleanupAnnotations
        if inner.isAppOfArity ``List.replicate 3 && isBv8Ty (inner.getArg! 0) then
          let nExpr := inner.getArg! 1
          let xExpr := inner.getArg! 2
          if let some nNat := evalGroundNat? nExpr then
            if mRNat ≤ nNat && !nExpr.hasFVar && !nExpr.hasExprMVar &&
               !mRExpr.hasFVar && !mRExpr.hasExprMVar then
              if let some hm ← tryProveNatEqFast? mExpr mRExpr then
                if let some hx ← tryProveByteElemEqFast? xExpr yExpr then
                  return some (mkAppN (mkConst ``byteReplicate_take_eq)
                    #[nExpr, mExpr, mRExpr, xExpr, yExpr, hm, hx, trueRefl])
        else if inner.isAppOfArity ``List.drop 3 && isBv8Ty (inner.getArg! 0) then
          let kExpr := inner.getArg! 1
          let rep := (inner.getArg! 2).cleanupAnnotations
          if rep.isAppOfArity ``List.replicate 3 && isBv8Ty (rep.getArg! 0) then
            let nExpr := rep.getArg! 1
            let xExpr := rep.getArg! 2
            if let (some kNat, some nNat) := (evalGroundNat? kExpr, evalGroundNat? nExpr) then
              if kNat + mRNat ≤ nNat && !kExpr.hasFVar && !kExpr.hasExprMVar &&
                 !nExpr.hasFVar && !nExpr.hasExprMVar && !mRExpr.hasFVar && !mRExpr.hasExprMVar then
                if let some hm ← tryProveNatEqFast? mExpr mRExpr then
                  if let some hx ← tryProveByteElemEqFast? xExpr yExpr then
                    return some (mkAppN (mkConst ``byteReplicate_drop_take_eq)
                      #[nExpr, kExpr, mExpr, mRExpr, xExpr, yExpr, hm, hx, trueRefl])
      else if lc.isAppOfArity ``List.drop 3 && isBv8Ty (lc.getArg! 0) then
        let kExpr := lc.getArg! 1
        let inner := (lc.getArg! 2).cleanupAnnotations
        if inner.isAppOfArity ``List.replicate 3 && isBv8Ty (inner.getArg! 0) then
          let nExpr := inner.getArg! 1
          let xExpr := inner.getArg! 2
          if let (some kNat, some nNat) := (evalGroundNat? kExpr, evalGroundNat? nExpr) then
            if nNat - kNat == mRNat && !kExpr.hasFVar && !kExpr.hasExprMVar &&
               !nExpr.hasFVar && !nExpr.hasExprMVar && !mRExpr.hasFVar && !mRExpr.hasExprMVar then
              if let some hx ← tryProveByteElemEqFast? xExpr yExpr then
                let hm := mkApp (mkConst ``nat_rfl) mRExpr
                return some (mkAppN (mkConst ``byteReplicate_drop_eq)
                  #[nExpr, kExpr, mRExpr, xExpr, yExpr, hm, hx])
  if !lhsBs.hasExprMVar && !rhsBs.hasExprMVar then
    let s ← saveState
    if (← withReducibleAndInstances <| isDefEq lhsBs rhsBs) then
      return some (mkApp (mkConst ``byteList_rfl) rhsBs)
    restoreState s
    if (← isDefEqOpenSafe lhsBs rhsBs) then
      return some (mkApp (mkConst ``byteList_rfl) rhsBs)
    if (← isDefEqBucketFallback lhsBs rhsBs false) then
      return some (mkApp (mkConst ``byteList_rfl) rhsBs)
    let eqTy := mkByteListEqExpr lhsBs rhsBs
    let sBasic ← saveState
    let mBasic ← mkFreshExprSyntheticOpaqueMVar eqTy
    if (← tryClosePureBasic mBasic.mvarId!) then
      return some (← instantiateMVars mBasic)
    restoreState sBasic
    let lctx ← getLCtx
    if (isRigidCDeclFVar? lctx lhsBs).isSome && (isRigidCDeclFVar? lctx rhsBs).isSome then
      return none
    return (← withCappedHeartbeats? 15000 (tryProveSideProp? eqTy))
  return none

def tryCarvePtsToAtomOps? (isBupd : Bool) (p q : Expr) (ops : SepOpsNames) :
    MetaM (Option (Expr × Array Expr × Expr × Bool)) := do
  let some ptsNm := ops.ptsTo? | return none
  let some wholeNm := ops.ptsToWholeEq? | return none
  let some preNm := ops.ptsToCarvePrefix? | return none
  let some sufNm := ops.ptsToCarveSuffix? | return none
  let some midNm := ops.ptsToCarveMid? | return none
  let some cmhNm := ops.carveMatchHead? | return none
  let some cmh1Nm := ops.carveMatchHead1? | return none
  let some cmh2Nm := ops.carveMatchHead2? | return none
  let some cdr1Nm := ops.carveDropRem1? | return none
  let some cdr2Nm := ops.carveDropRem2? | return none
  let some (baseL, dqL, bsL) := asPtsToOps? p ops | return none
  let some (addrR0, dqR0, bsR0) := asPtsToOps? q ops | return none
  let sTop ← saveState
  let sPerm ← saveState
  let mut persistMid := false
  let dqLInst ← instIfMVar dqL
  let dqRInst ← instIfMVar dqR0
  let dqMatched ←
    if !isBareMVar dqLInst && isBareMVar dqRInst then
      isDefEq dqLInst dqRInst
    else
      matchSubexprControlled dqLInst dqRInst
  if !dqMatched then
    restoreState sPerm
    if isBupd && ops.carvePersist0?.isSome && ops.carvePersistRem?.isSome &&
       (← isDiscardedDfrac dqR0) then
      persistMid := true
    else
      restoreState sTop
      return none
  let dqL ← instIfMVar dqL
  let dqMid ← if persistMid then Pure.pure dqL else instIfMVar dqR0
  let addrR ← instIfMVar addrR0
  let bsR ← instIfMVar bsR0
  let some (offExpr, offIsZero, hAddrEq) ← decomposeRelOffset? baseL addrR | do
    restoreState sTop
    return none
  if let (some offN, some lenL) := (evalGroundNat? offExpr, estByteListLen? bsL) then
    if offN > lenL then
      restoreState sTop
      return none
    if !isBareMVar bsR then
      if let some lenR := estByteListLen? bsR then
        if offN + lenR > lenL then
          restoreState sTop
          return none
  let heqP := mkApp (ops.mkComb ops.propRfl) (mkApp3 (mkConst ptsNm) baseL dqL bsL)
  let hdq := mkApp (mkConst ``dfrac_rfl) dqL
  let mut carved? : Option (Expr × Array Expr × Expr) := none
  if isBareMVar bsR then
    if !offIsZero then
      if let some hle ← tryProveNatLeByteLenFast? offExpr bsL then
        let dropBs := mkByteListDrop offExpr bsL
        if (← isDefEq bsR dropBs) then
          let hbs := mkApp (mkConst ``byteList_rfl) dropBs
          let r1 := mkApp3 (mkConst ptsNm) baseL dqL (mkByteListTake offExpr bsL)
          let prf := mkAppN (mkConst sufNm)
            #[baseL, addrR, dqL, dqMid, bsL, dropBs, offExpr, p, heqP, hAddrEq, hdq, hle, hbs]
          carved? := some (dropBs, #[r1], prf)
  else if offIsZero then
    if let some hbs ← tryProveByteListEqFast? bsL bsR then
      let prf := mkAppN (mkConst wholeNm)
        #[baseL, addrR, dqL, dqMid, bsL, bsR, p, heqP, hAddrEq, hdq, hbs]
      carved? := some (bsR, #[], prf)
    else
      for lenExpr in candidateSliceLengthsOps q bsR ops do
        if carved?.isNone then
          if let some hle ← tryProveNatLeByteLenFast? lenExpr bsL then
            if let some hbs ← tryProveByteListEqFast? (mkByteListTake lenExpr bsL) bsR then
              let (sufAddr, hsuf) := mkSufAddrProof baseL lenExpr
              let r1 := mkApp3 (mkConst ptsNm) sufAddr dqL (mkByteListDrop lenExpr bsL)
              let prf := mkAppN (mkConst preNm)
                #[baseL, addrR, sufAddr, dqL, dqMid, bsL, bsR, lenExpr, p, heqP, hAddrEq, hdq, hsuf, hle, hbs]
              carved? := some (bsR, #[r1], prf)
  else
    if let some hle ← tryProveNatLeByteLenFast? offExpr bsL then
      if let some hbs ← tryProveByteListEqFast? (mkByteListDrop offExpr bsL) bsR then
        let r1 := mkApp3 (mkConst ptsNm) baseL dqL (mkByteListTake offExpr bsL)
        let prf := mkAppN (mkConst sufNm)
          #[baseL, addrR, dqL, dqMid, bsL, bsR, offExpr, p, heqP, hAddrEq, hdq, hle, hbs]
        carved? := some (bsR, #[r1], prf)
    if carved?.isNone then
      for lenExpr in candidateSliceLengthsOps q bsR ops do
        if carved?.isNone then
          let (sufOff, hsufOff) := mkNatAddFold offExpr lenExpr
          if let some hle ← tryProveNatLeByteLenFast? sufOff bsL then
            let sliceBs := mkByteListTake lenExpr (mkByteListDrop offExpr bsL)
            if let some hbs ← tryProveByteListEqFast? sliceBs bsR then
              if let some heqEnd ← tryProveNatEqByteLenFast? (mkNatAddExpr offExpr lenExpr) bsL then
                if let some hleOff ← tryProveNatLeByteLenFast? offExpr bsL then
                  let hbsDrop := mkApp7 (mkConst ``drop_eq_drop_take_of_eq [Level.zero])
                    bv8TypeExpr bsL bsR offExpr lenExpr heqEnd hbs
                  let r1 := mkApp3 (mkConst ptsNm) baseL dqL (mkByteListTake offExpr bsL)
                  let prf := mkAppN (mkConst sufNm)
                    #[baseL, addrR, dqL, dqMid, bsL, bsR, offExpr, p, heqP, hAddrEq, hdq, hleOff, hbsDrop]
                  carved? := some (bsR, #[r1], prf)
              if carved?.isNone then
                let (sufAddr, hsuf) := mkSufAddrProof baseL sufOff
                let r1 := mkApp3 (mkConst ptsNm) baseL dqL (mkByteListTake offExpr bsL)
                let r2 := mkApp3 (mkConst ptsNm) sufAddr dqL (mkByteListDrop sufOff bsL)
                let prf := mkAppN (mkConst midNm)
                  #[baseL, addrR, sufAddr, dqL, dqMid, bsL, bsR, offExpr, lenExpr, sufOff, p,
                    heqP, hAddrEq, hdq, hsufOff, hsuf, hle, hbs]
                carved? := some (bsR, #[r1, r2], prf)
  let some (bsRI, leftovers0, plainPrf) := carved? | do
    restoreState sTop
    return none
  let qInst ← instantiateMVars q
  let persP := (← isSepPersistentOps p ops).isSome
  let heqQ := mkApp (ops.mkComb ops.propRfl) qInst
  let midRaw := mkApp3 (mkConst ptsNm) addrR dqMid bsRI
  if persistMid then
    let some cp0Nm := ops.carvePersist0? | do restoreState sTop; return none
    let some cpRNm := ops.carvePersistRem? | do restoreState sTop; return none
    if persP then
      let p0 :=
        if leftovers0.size == 1 then
          mkApp4 (mkConst cdr1Nm) p midRaw leftovers0[0]! plainPrf
        else if leftovers0.size == 2 then
          mkApp5 (mkConst cdr2Nm) p midRaw leftovers0[0]! leftovers0[1]! plainPrf
        else plainPrf
      let bprf := mkApp7 (mkConst cp0Nm) p qInst addrR dqMid bsRI p0 heqQ
      return some (qInst, #[], bprf, true)
    else if leftovers0.isEmpty then
      let bprf := mkApp7 (mkConst cp0Nm) p qInst addrR dqMid bsRI plainPrf heqQ
      return some (qInst, #[], bprf, false)
    else
      let remExpr :=
        if leftovers0.size == 1 then leftovers0[0]!
        else mkApp2 (mkConst ops.sepConj) leftovers0[0]! leftovers0[1]!
      let bprf := mkApp8 (mkConst cpRNm) p qInst remExpr addrR dqMid bsRI plainPrf heqQ
      return some (qInst, leftovers0, bprf, false)
  else
    let (matchedPrf, leftovers) :=
      if leftovers0.isEmpty then
        (mkApp5 (mkConst cmhNm) p midRaw qInst plainPrf heqQ, #[])
      else if leftovers0.size == 1 then
        let m1 := mkApp6 (mkConst cmh1Nm) p midRaw qInst leftovers0[0]! plainPrf heqQ
        if persP then (mkApp4 (mkConst cdr1Nm) p qInst leftovers0[0]! m1, #[])
        else (m1, leftovers0)
      else
        let m2 := mkApp7 (mkConst cmh2Nm)
          p midRaw qInst leftovers0[0]! leftovers0[1]! plainPrf heqQ
        if persP then
          (mkApp5 (mkConst cdr2Nm) p qInst leftovers0[0]! leftovers0[1]! m2, #[])
        else (m2, leftovers0)
    let finalPrf :=
      if isBupd then
        let outExpr :=
          if leftovers.isEmpty then qInst
          else if leftovers.size == 1 then mkApp2 (mkConst ops.sepConj) qInst leftovers[0]!
          else mkApp2 (mkConst ops.sepConj) qInst
            (mkApp2 (mkConst ops.sepConj) leftovers[0]! leftovers[1]!)
        mkApp3 (ops.mkComb ops.bupdOfPlain) p outExpr matchedPrf
      else matchedPrf
    return some (qInst, leftovers, finalPrf, persP)

def tryCarvePtsToUninitAtomOps? (isBupd : Bool) (p q : Expr) (ops : SepOpsNames) :
    MetaM (Option (Expr × Array Expr × Expr × Bool)) := do
  let some uninitNm := ops.ptsToUninit? | return none
  let qc := q.cleanupAnnotations
  if !qc.isAppOfArity uninitNm 2 then
    return none
  let addrR ← instIfMVar (qc.getArg! 0)
  let lenR ← instIfMVar (qc.getArg! 1)
  if isBareMVar lenR then
    return none
  let pc := p.cleanupAnnotations
  if pc.isAppOfArity uninitNm 2 then
    let some uWholeNm := ops.ptsToUninitWholeEq? | return none
    let some uPreNm := ops.ptsToUninitCarvePrefix? | return none
    let some uSufNm := ops.ptsToUninitCarveSuffix? | return none
    let some uMidNm := ops.ptsToUninitCarveMid? | return none
    let baseL ← instIfMVar (pc.getArg! 0)
    let capL ← instIfMVar (pc.getArg! 1)
    if isBareMVar capL then
      return none
    let some (offExpr, offIsZero, hAddrEq) ← decomposeRelOffset? baseL addrR | return none
    if let (some offN, some capN) := (evalGroundNat? offExpr, evalGroundNat? capL) then
      if offN > capN then return none
      if let some lenN := evalGroundNat? lenR then
        if offN + lenN > capN then return none
    let heqP := mkApp (ops.mkComb ops.propRfl) p
    let mut carved? : Option (Array Expr × Expr) := none
    if offIsZero then
      if let some hlen ← tryProveNatEqFast? capL lenR then
        let prf := mkAppN (mkConst uWholeNm)
          #[baseL, addrR, capL, lenR, p, heqP, hAddrEq, hlen]
        carved? := some (#[], prf)
      else if let some hle ← tryProveNatLeFast? lenR capL then
        let (sufAddr, hsuf) := mkSufAddrProof baseL lenR
        let (remCap, hrem) := mkNatSubFold capL lenR
        let r1 := mkApp2 (mkConst uninitNm) sufAddr remCap
        let prf := mkAppN (mkConst uPreNm)
          #[baseL, addrR, sufAddr, capL, lenR, remCap, p, heqP, hAddrEq, hsuf, hle, hrem]
        carved? := some (#[r1], prf)
    else
      if let some heq ← tryProveNatEqFast? (mkNatAddExpr offExpr lenR) capL then
        let r1 := mkApp2 (mkConst uninitNm) baseL offExpr
        let prf := mkAppN (mkConst uSufNm)
          #[baseL, addrR, capL, offExpr, lenR, p, heqP, hAddrEq, heq]
        carved? := some (#[r1], prf)
      else
        let (sufOff, hsufOff) := mkNatAddFold offExpr lenR
        if let some hle ← tryProveNatLeFast? sufOff capL then
          let (sufAddr, hsuf) := mkSufAddrProof baseL sufOff
          let (remCap, hrem) := mkNatSubFold capL sufOff
          let r1 := mkApp2 (mkConst uninitNm) baseL offExpr
          let r2 := mkApp2 (mkConst uninitNm) sufAddr remCap
          let prf := mkAppN (mkConst uMidNm)
            #[baseL, addrR, sufAddr, capL, offExpr, lenR, sufOff, remCap, p,
              heqP, hAddrEq, hsufOff, hsuf, hle, hrem]
          carved? := some (#[r1, r2], prf)
    let some (leftovers, plainPrf) := carved? | return none
    let qInst ← instIfMVar q
    let finalPrf :=
      if isBupd then
        let outExpr :=
          if leftovers.isEmpty then qInst
          else if leftovers.size == 1 then mkApp2 (mkConst ops.sepConj) qInst leftovers[0]!
          else mkApp2 (mkConst ops.sepConj) qInst
            (mkApp2 (mkConst ops.sepConj) leftovers[0]! leftovers[1]!)
        mkApp3 (ops.mkComb ops.bupdOfPlain) p outExpr plainPrf
      else plainPrf
    return some (qInst, leftovers, finalPrf, false)
  else if isBupd then
    let some ptsNm := ops.ptsTo? | return none
    let some wholeNm := ops.ptsToWholeEq? | return none
    let some preNm := ops.ptsToCarvePrefix? | return none
    let some sufNm := ops.ptsToCarveSuffix? | return none
    let some midNm := ops.ptsToCarveMid? | return none
    let some cu0Nm := ops.carveUninit0? | return none
    let some cuRNm := ops.carveUninitRem? | return none
    let some (baseL, dqL, bsL) := asPtsToOps? p ops | return none
    if !(← isFullDfrac dqL) then
      return none
    let some (offExpr, offIsZero, hAddrEq) ← decomposeRelOffset? baseL addrR | return none
    if let (some offN, some lenL) := (evalGroundNat? offExpr, estByteListLen? bsL) then
      if offN > lenL then return none
      if let some lenN := evalGroundNat? lenR then
        if offN + lenN > lenL then return none
    let fullConst := mkConst ``Dfrac.full
    let heqP := mkApp (ops.mkComb ops.propRfl) (mkApp3 (mkConst ptsNm) baseL fullConst bsL)
    let hdq := mkApp (mkConst ``dfrac_rfl) fullConst
    let qInst ← instIfMVar q
    let heqQ := mkApp (ops.mkComb ops.propRfl) qInst
    if offIsZero then
      if let some hlen ← tryProveByteLenEqNatFast? bsL lenR then
        let h0 := mkAppN (mkConst wholeNm)
          #[baseL, addrR, dqL, fullConst, bsL, bsL, p, heqP, hAddrEq, hdq, mkApp (mkConst ``byteList_rfl) bsL]
        let bprf := mkApp8 (mkConst cu0Nm) p qInst addrR bsL lenR h0 hlen heqQ
        return some (qInst, #[], bprf, false)
      else if let some hle ← tryProveNatLeByteLenFast? lenR bsL then
        let midBs := mkByteListTake lenR bsL
        let (sufAddr, hsuf) := mkSufAddrProof baseL lenR
        let r1 := mkApp3 (mkConst ptsNm) sufAddr dqL (mkByteListDrop lenR bsL)
        let h0 := mkAppN (mkConst preNm)
          #[baseL, addrR, sufAddr, dqL, fullConst, bsL, midBs, lenR, p,
            heqP, hAddrEq, hdq, hsuf, hle, mkApp (mkConst ``byteList_rfl) midBs]
        let hlen := mkApp4 (mkConst ``length_take_eq_of_le [Level.zero]) bv8TypeExpr bsL lenR hle
        let bprf := mkApp9 (mkConst cuRNm) p qInst r1 addrR midBs lenR h0 hlen heqQ
        return some (qInst, #[r1], bprf, false)
    else
      if let some heq ← tryProveNatEqByteLenFast? (mkNatAddExpr offExpr lenR) bsL then
        if let some hleOff ← tryProveNatLeByteLenFast? offExpr bsL then
          let midBs := mkByteListDrop offExpr bsL
          let r1 := mkApp3 (mkConst ptsNm) baseL dqL (mkByteListTake offExpr bsL)
          let h0 := mkAppN (mkConst sufNm)
            #[baseL, addrR, dqL, fullConst, bsL, midBs, offExpr, p,
              heqP, hAddrEq, hdq, hleOff, mkApp (mkConst ``byteList_rfl) midBs]
          let hlen := mkApp5 (mkConst ``length_drop_eq_of_add_eq [Level.zero])
            bv8TypeExpr bsL offExpr lenR heq
          let bprf := mkApp9 (mkConst cuRNm) p qInst r1 addrR midBs lenR h0 hlen heqQ
          return some (qInst, #[r1], bprf, false)
      let (sufOff, hsufOff) := mkNatAddFold offExpr lenR
      if let some hle ← tryProveNatLeByteLenFast? sufOff bsL then
        if let some hleRaw ← tryProveNatLeByteLenFast? (mkNatAddExpr offExpr lenR) bsL then
          let midBs := mkByteListTake lenR (mkByteListDrop offExpr bsL)
          let (sufAddr, hsuf) := mkSufAddrProof baseL sufOff
          let r1 := mkApp3 (mkConst ptsNm) baseL dqL (mkByteListTake offExpr bsL)
          let r2 := mkApp3 (mkConst ptsNm) sufAddr dqL (mkByteListDrop sufOff bsL)
          let h0 := mkAppN (mkConst midNm)
            #[baseL, addrR, sufAddr, dqL, fullConst, bsL, midBs, offExpr, lenR, sufOff, p,
              heqP, hAddrEq, hdq, hsufOff, hsuf, hle, mkApp (mkConst ``byteList_rfl) midBs]
          let hlen := mkApp5 (mkConst ``length_drop_take_of_le [Level.zero])
            bv8TypeExpr bsL offExpr lenR hleRaw
          let bprf := mkApp9 (mkConst cuRNm)
            p qInst (mkApp2 (mkConst ops.sepConj) r1 r2) addrR midBs lenR h0 hlen heqQ
          return some (qInst, #[r1, r2], bprf, false)
    return none
  else
    return none

def evalSingleRhsAction
    (isBupd allowFrameRules : Bool) (act : RhsAction)
    (ops : SepOpsNames) :
    MetaM (Expr × Expr × Expr × MetaSepTree × Option (Bool × MVarId)) := do
  match act with
  | .dropTrue q tE =>
    let qI ← instIfMVar q
    let tI ← instIfMVar tE
    let heqQ := mkApp (ops.mkComb ops.propRfl) qI
    let pPlain := mkApp3 (ops.mkComb ops.sepTreeStepDropTruePlain) tI qI heqQ
    let prf :=
      if isBupd then
        mkApp3 (ops.mkComb ops.sepTreeBupdOfPlain)
          (ops.mkTreeEval tI)
          (mkApp2 (mkConst ops.sepConj) qI (ops.mkTreeEval tI))
          pPlain
      else pPlain
    return (tI, tI, prf, mkSepTreeLeaf qI ops, none)
  | .matched p q inT outT hpull =>
    let pI ← instIfMVar p
    let qI ← instIfMVar q
    let inTI ← instIfMVar inT
    let outTI ← instIfMVar outT
    let hpullI ← instIfMVar hpull
    let heq ← mkMatchedAtomEqProof pI qI ops
    let pPlain := mkApp6 (ops.mkComb ops.sepTreeStepMatchPlain) pI qI inTI outTI hpullI heq
    let prf :=
      if isBupd then
        mkApp3 (ops.mkComb ops.sepTreeBupdOfPlain)
          (ops.mkTreeEval inTI)
          (mkApp2 (mkConst ops.sepConj) qI (ops.mkTreeEval outTI))
          pPlain
      else pPlain
    return (inTI, outTI, prf, mkSepTreeLeaf qI ops, none)
  | .matchedEq p q inT outT hpull heq =>
    let pI ← instIfMVar p
    let qI ← instIfMVar q
    let inTI ← instIfMVar inT
    let outTI ← instIfMVar outT
    let hpullI ← instIfMVar hpull
    let heqI ← instIfMVar heq
    let pPlain := mkApp6 (ops.mkComb ops.sepTreeStepMatchPlain) pI qI inTI outTI hpullI heqI
    let prf :=
      if isBupd then
        mkApp3 (ops.mkComb ops.sepTreeBupdOfPlain)
          (ops.mkTreeEval inTI)
          (mkApp2 (mkConst ops.sepConj) qI (ops.mkTreeEval outTI))
          pPlain
      else pPlain
    return (inTI, outTI, prf, mkSepTreeLeaf qI ops, none)
  | .pureGoal q psi tE =>
    let qI ← instIfMVar q
    let psiI ← instIfMVar psi
    let tI ← instIfMVar tE
    let mPsi ← mkFreshExprSyntheticOpaqueMVar psiI
    let heqQ := mkApp (ops.mkComb ops.propRfl) qI
    let pPlain := mkApp5 (ops.mkComb ops.sepTreeStepPurePlain) tI qI psiI heqQ mPsi
    let prf :=
      if isBupd then
        mkApp3 (ops.mkComb ops.sepTreeBupdOfPlain)
          (ops.mkTreeEval tI)
          (mkApp2 (mkConst ops.sepConj) qI (ops.mkTreeEval tI))
          pPlain
      else pPlain
    return (tI, tI, prf, mkSepTreeLeaf qI ops, some (allowFrameRules, mPsi.mvarId!))
  | .frameStack spL spR cap need p q inT outT hpull =>
    let some stackStepNm := ops.sepTreeStepStackPlain?
      | throwError "sep_frame: StackBelow step lemma not configured for {ops.propTy}"
    let spLI ← instIfMVar spL
    let spRI ← instIfMVar spR
    let capI ← instIfMVar cap
    let needI ← instIfMVar need
    let pI ← instIfMVar p
    let qI ← instIfMVar q
    let inTI ← instIfMVar inT
    let outTI ← instIfMVar outT
    let hpullI ← instIfMVar hpull
    let leTy := mkApp4 (mkConst ``LE.le [Level.zero])
      (mkConst ``Nat) (mkConst ``instLENat) needI capI
    let mLe ← mkFreshExprSyntheticOpaqueMVar leTy
    let heqP := mkApp (ops.mkComb ops.propRfl) pI
    let heqQ := mkApp (ops.mkComb ops.propRfl) qI
    let hsp := mkApp (mkConst ``bv64_rfl) spLI
    let pPlain := mkAppN (mkConst stackStepNm)
      #[spLI, spRI, capI, needI, pI, qI, inTI, outTI, hpullI, heqP, heqQ, hsp, mLe]
    let prf :=
      if isBupd then
        mkApp3 (ops.mkComb ops.sepTreeBupdOfPlain)
          (ops.mkTreeEval inTI)
          (mkApp2 (mkConst ops.sepConj) qI (ops.mkTreeEval outTI))
          pPlain
      else pPlain
    return (inTI, outTI, prf, mkSepTreeLeaf qI ops, some (true, mLe.mvarId!))
  | .framePtsToPersist addrL addrR dq bsL bsR p q inT outT hpull =>
    let some persStepNm := ops.sepTreeStepPersistBupd?
      | throwError "sep_frame: ptsTo persist step lemma not configured for {ops.propTy}"
    let addrLI ← instIfMVar addrL
    let addrRI ← instIfMVar addrR
    let dqI ← instIfMVar dq
    let bsLI ← instIfMVar bsL
    let bsRI ← instIfMVar bsR
    let pI ← instIfMVar p
    let qI ← instIfMVar q
    let inTI ← instIfMVar inT
    let outTI ← instIfMVar outT
    let hpullI ← instIfMVar hpull
    let heqP := mkApp (ops.mkComb ops.propRfl) pI
    let heqQ := mkApp (ops.mkComb ops.propRfl) qI
    let haddr := mkApp (mkConst ``bv64_rfl) addrLI
    let hbs := mkApp (mkConst ``byteList_rfl) bsLI
    let prf := mkAppN (mkConst persStepNm)
      #[addrLI, addrRI, dqI, bsLI, bsRI, pI, qI, inTI, outTI, hpullI, heqP, heqQ, haddr, hbs]
    return (inTI, outTI, prf, mkSepTreeLeaf qI ops, none)
  | .framePtsToUninit addrL addrR bs len p q inT outT hpull =>
    let some uninitStepNm := ops.sepTreeStepUninitBupd?
      | throwError "sep_frame: ptsTo uninit step lemma not configured for {ops.propTy}"
    let addrLI ← instIfMVar addrL
    let addrRI ← instIfMVar addrR
    let bsI ← instIfMVar bs
    let lenI ← instIfMVar len
    let pI ← instIfMVar p
    let qI ← instIfMVar q
    let inTI ← instIfMVar inT
    let outTI ← instIfMVar outT
    let hpullI ← instIfMVar hpull
    let bsLenExpr := mkApp2 (mkConst ``List.length [Level.zero])
      (mkApp (mkConst ``BitVec) (mkNatLit 8)) bsI
    let lenEqTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) bsLenExpr lenI
    let mLen ← mkFreshExprSyntheticOpaqueMVar lenEqTy
    let heqP := mkApp (ops.mkComb ops.propRfl) pI
    let heqQ := mkApp (ops.mkComb ops.propRfl) qI
    let haddr := mkApp (mkConst ``bv64_rfl) addrLI
    let prf := mkAppN (mkConst uninitStepNm)
      #[addrLI, addrRI, bsI, lenI, pI, qI, inTI, outTI, hpullI, heqP, heqQ, haddr, mLen]
    return (inTI, outTI, prf, mkSepTreeLeaf qI ops, some (true, mLen.mvarId!))
  | .carveSlice p q leftovers inT linT outT hpull hins hcarve =>
    let pI ← instIfMVar p
    let qI ← instIfMVar q
    let inTI ← instIfMVar inT
    let linTI ← instIfMVar linT
    let outTI ← instIfMVar outT
    let hpullI ← instIfMVar hpull
    let hinsI ← instIfMVar hins
    let hcarveI ← instIfMVar hcarve
    let leftI ← leftovers.mapM instIfMVar
    let prf ←
      if leftI.isEmpty then
        let some c := if isBupd then ops.sepTreeStepCarve0Bupd? else ops.sepTreeStepCarve0Plain?
          | throwError "sep_frame: carve0 step lemma not configured for {ops.propTy}"
        Pure.pure (mkAppN (ops.mkComb c) #[pI, qI, inTI, outTI, hpullI, hcarveI])
      else if leftI.size == 1 then
        let some c := if isBupd then ops.sepTreeStepCarve1Bupd? else ops.sepTreeStepCarve1Plain?
          | throwError "sep_frame: carve1 step lemma not configured for {ops.propTy}"
        Pure.pure (mkAppN (ops.mkComb c) #[pI, qI, leftI[0]!, inTI, linTI, outTI, hpullI, hinsI, hcarveI])
      else
        let some c := if isBupd then ops.sepTreeStepCarve2Bupd? else ops.sepTreeStepCarve2Plain?
          | throwError "sep_frame: carve2 step lemma not configured for {ops.propTy}"
        Pure.pure (mkAppN (ops.mkComb c)
          #[pI, qI, leftI[0]!, leftI[1]!, inTI, linTI, outTI, hpullI, hinsI, hcarveI])
    return (inTI, outTI, prf, mkSepTreeLeaf qI ops, none)

/-- Bounded same-head congruence proof builder for Pass C.5: given `p` and `q` sharing an exact
    head constant and arity (after optional `expandExposedAtomOps`), prove `p = q` argument-by-argument
    via reducible defEq, `isDefEqOpenSafe`, or capped `tryProveSideProp?` + `mkCongrArg`/`mkCongr`.
    Rolls back cleanly and returns `none` if any argument fails. -/
def tryProveSameHeadCongrEq? (p q : Expr) (expanded : Bool := false)
    (ops : SepOpsNames) : MetaM (Option Expr) := do
  let p ← instIfMVar p
  let q ← instIfMVar q
  if p.hasExprMVar || q.hasExprMVar then
    return none
  let pe := if expanded then expandExposedAtomOps p ops else p.cleanupAnnotations
  let qe := if expanded then expandExposedAtomOps q ops else q.cleanupAnnotations
  let fnP := pe.getAppFn.cleanupAnnotations
  let fnQ := qe.getAppFn.cleanupAnnotations
  if !fnP.isConst || fnP != fnQ then
    return none
  let argsP := pe.getAppArgs
  let argsQ := qe.getAppArgs
  if argsP.isEmpty || argsP.size != argsQ.size then
    return none
  withCappedHeartbeats? 20000 do
    let env ← getEnv
    let mut curPrf? : Option Expr := none
    for i in [0 : argsP.size] do
      let a := argsP[i]!
      let b := argsQ[i]!
      let isFastDefEq ←
        if a == b then
          Pure.pure true
        else
          isDefEqReducibleNoZetaDelta a b
      if isFastDefEq then
        if let some hCur := curPrf? then
          curPrf? := some (← mkCongrFun hCur a)
      else
        if a.hasExprMVar || b.hasExprMVar then
          return none
        if fastDisjointGround env a b || fastDisjointByteLists env a b then
          return none
        if hasLargeClosedListGen a || hasLargeClosedListGen b then
          return none
        let (rA, kA, hadA) := splitBv64BaseOff a
        let (rB, kB, hadB) := splitBv64BaseOff b
        if (hadA || hadB) && rA == rB && kA != kB then
          return none
        let fP := mkAppN fnP (argsP.extract 0 i)
        let fTy ← withReducible <| whnf (← inferType fP)
        let .forallE _ _ body _ := fTy | return none
        if body.hasLooseBVars then
          return none
        let tyA ← inferType a
        let tyB ← inferType b
        if tyA.hasExprMVar || tyB.hasExprMVar then
          return none
        if !(tyA == tyB || (← isDefEqReducibleNoZetaDelta tyA tyB)) then
          return none
        if (← isDefEqOpenSafe a b) then
          if let some hCur := curPrf? then
            curPrf? := some (← mkCongrFun hCur a)
        else
          let eqArgTy ← mkEq a b
          let some hArg ← withCappedHeartbeats? 15000 (tryProveSideProp? eqArgTy) | return none
          match curPrf? with
          | none => curPrf? := some (← mkCongrArg fP hArg)
          | some hCur => curPrf? := some (← mkCongr hCur hArg)
    let eqTy ← mkEq p q
    let hRaw := match curPrf? with
      | some h => h
      | none => mkApp (ops.mkComb ops.propRfl) q
    if !(← isDefEqCapped (← inferType hRaw) eqTy 1000) then
      return none
    return some (← mkExpectedTypeHint hRaw eqTy)

def sepCancelOrFrameCore (mvarId : MVarId) (allowFrameRules : Bool) :
    MetaM (List MVarId) :=
  withSepRecDepth do
  mvarId.withContext do
    let tgtRaw := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let some ops ← detectSepOpsForGoal? tgtRaw
      | throwError "sep tactic: goal is not a registered separation-logic judgment:\n  {tgtRaw}"
    let tgt ←
      if tgtRaw.isAppOfArity ops.entails 2 then
        Pure.pure tgtRaw
      else
        let tw ← withReducible <| whnf tgtRaw
        Pure.pure tw.cleanupAnnotations
    if !tgt.isAppOfArity ops.entails 2 then
      let tacName := if allowFrameRules then "sep_frame" else "sep_cancel"
      throwError "{tacName}: expected goal of shape 'LHS ⊢ RHS' or 'LHS ⊢ |==> RHS', got:\n  {tgtRaw}"
    let expFn := fun e => expandExposedAtomOps e ops
    let famFn := knownHeadFamily? ops
    let addrFn := fun nm => isSpatialAddrPred nm ops
    let lhs0 := tgt.getArg! 0
    let fullRhs0 := tgt.getArg! 1
    -- Phase 1: Flatten `LHS` into a balanced `SepTree` and extract pure `⌜φ⌝` atoms in `O(n log n)`.
    let (tInit, lhsAtoms0, pathsInit, hLhsEq0) := buildDirectSepTree lhs0 ops
    let m1 ← mkFreshExprSyntheticOpaqueMVar
      (mkApp2 (mkConst ops.entails) (tInit.evalExpr ops) fullRhs0)
    mvarId.assign (mkApp5 (ops.mkComb ops.entailsLhsEq)
      lhs0 (tInit.evalExpr ops) fullRhs0 hLhsEq0 m1)
    let mut curMVar := m1.mvarId!
    let mut curTree := tInit
    let mut pureConsumed := Array.replicate lhsAtoms0.size false
    for i in [0 : lhsAtoms0.size] do
      let a := (← curMVar.withContext do instIfMVar lhsAtoms0[i]!).cleanupAnnotations
      if a.isAppOfArity ops.pure 1 then
        let phi := a.getArg! 0
        pureConsumed := pureConsumed.set! i true
        let (_, nextTree, hpull) := pullMetaSepTreeAt curTree pathsInit[i]! ops
        let phiClean := phi.cleanupAnnotations
        if phiClean.isConstOf ``False then
          curMVar.assign (mkApp4 (ops.mkComb ops.sepTreeExtractFalse)
            (curTree.expr ops) (nextTree.expr ops) fullRhs0 hpull)
          return []
        else if phiClean.isConstOf ``True then
          let mNext ← curMVar.withContext do
            mkFreshExprSyntheticOpaqueMVar
              (mkApp2 (mkConst ops.entails) (nextTree.evalExpr ops) fullRhs0)
          curMVar.assign (mkApp5 (ops.mkComb ops.sepTreeDropTrue)
            (curTree.expr ops) (nextTree.expr ops) fullRhs0 hpull mNext)
          curMVar := mNext.mvarId!
          curTree := nextTree
        else
          let nextGoalTy := mkApp2 (mkConst ops.entails) (nextTree.evalExpr ops) fullRhs0
          let impTy := Lean.mkForall `hpure BinderInfo.default phi nextGoalTy
          let mImp ← curMVar.withContext do
            mkFreshExprSyntheticOpaqueMVar impTy
          curMVar.assign (mkApp6 (ops.mkComb ops.sepTreeExtractPure)
            (curTree.expr ops) (nextTree.expr ops) phi fullRhs0 hpull mImp)
          let hName ← curMVar.withContext do
            return (← getLCtx).getUnusedName `hpure
          let (_, mNext) ← mImp.mvarId!.intro hName
          curMVar := mNext
          curTree := nextTree
    -- Phase 2: Enter the enriched local context (containing all extracted pure facts).
    curMVar.withContext do
      let fullRhs := (← instIfMVar fullRhs0).cleanupAnnotations
      let (isBupd, rhsCore) :=
        if fullRhs.isAppOfArity ops.bupd 1 then
          (true, fullRhs.getArg! 0)
        else
          (false, fullRhs)
      let mut p2Tree ← instantiateMetaSepTree curTree ops
      let mut spatialLhsAtoms : Array Expr := #[]
      let mut spatialLhsPaths : Array (Array Bool) := #[]
      for i in [0 : lhsAtoms0.size] do
        if !pureConsumed[i]! then
          spatialLhsAtoms := spatialLhsAtoms.push (← instIfMVar lhsAtoms0[i]!)
          spatialLhsPaths := spatialLhsPaths.push pathsInit[i]!
      let mut idx ← buildAtomIndex spatialLhsAtoms spatialLhsPaths expFn famFn addrFn isObjLinkAtomPred
      let treeBeforeA := p2Tree.expr ops
      let (_, rhsAtoms, _, _) := buildDirectSepTree rhsCore ops
      let mut trueBucket : Array Nat := #[]
      let mut pureBucket : Array (Nat × Expr) := #[]
      let mut spatialCandidates : Array Nat := #[]
      for j in [0 : rhsAtoms.size] do
        let q ← instIfMVar rhsAtoms[j]!
        let qc := q.cleanupAnnotations
        if qc.isAppOfArity ops.pure 1 then
          let psi := qc.getArg! 0
          if psi.cleanupAnnotations.isConstOf ``True then
            trueBucket := trueBucket.push j
          else
            pureBucket := pureBucket.push (j, psi)
        else
          spatialCandidates := spatialCandidates.push j
      -- Spatial Pass A: indexed exact match without assigning metavariables.
      let mut matchedBucket : Array (Nat × RhsAction) := #[]
      let mut afterPassA : Array Nat := #[]
      for j in spatialCandidates do
        let q ← instIfMVar rhsAtoms[j]!
        if isBareMVar q then
          afterPassA := afterPassA.push j
        else
          let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
          let allowFb := cands.size ≤ 4
          let mut hit? : Option Nat := none
          for sId in cands do
            if (← matchOrCanonAtom idx.slots[sId]!.atom q false allowFb ops) then
              hit? := some sId
              break
          match hit? with
          | none => afterPassA := afterPassA.push j
          | some sId =>
            let (p, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
            if let some inst ← isSepPersistentOps p ops then
              let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
                (p2Tree.expr ops) (holeTree.expr ops) p inst hpull
              matchedBucket := matchedBucket.push
                (j, .matched p q (p2Tree.expr ops) (p2Tree.expr ops) dupPrf)
            else
              matchedBucket := matchedBucket.push
                (j, .matched p q (p2Tree.expr ops) (holeTree.expr ops) hpull)
              p2Tree := holeTree
              idx := idx.consumeSlot sId
      -- Spatial Pass B: structured atoms with metavariables when uniquely matching one LHS atom,
      -- iterating whenever an MVar assignment specializes sibling RHS/LHS atoms.
      let mut pendingB := afterPassA
      let mut anyMVarAssigned := false
      let mut roundProgress := true
      while roundProgress do
        roundProgress := false
        let mut nextPending : Array Nat := #[]
        for j in pendingB do
          let q ← instIfMVar rhsAtoms[j]!
          if isBareMVar q then
            nextPending := nextPending.push j
          else if !q.hasExprMVar && !idx.hasAnyMVar then
            if !anyMVarAssigned then
              nextPending := nextPending.push j
            else
              let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
              let allowFb := cands.size ≤ 4
              let mut hit? : Option Nat := none
              for sId in cands do
                if (← matchOrCanonAtom idx.slots[sId]!.atom q false allowFb ops) then
                  hit? := some sId
                  break
              match hit? with
              | none => nextPending := nextPending.push j
              | some sId =>
                let (p, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
                if let some inst ← isSepPersistentOps p ops then
                  let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
                    (p2Tree.expr ops) (holeTree.expr ops) p inst hpull
                  matchedBucket := matchedBucket.push
                    (j, .matched p q (p2Tree.expr ops) (p2Tree.expr ops) dupPrf)
                else
                  matchedBucket := matchedBucket.push
                    (j, .matched p q (p2Tree.expr ops) (holeTree.expr ops) hpull)
                  p2Tree := holeTree
                  idx := idx.consumeSlot sId
          else
            let cands ← idx.candidatesFor q true expFn famFn addrFn isObjLinkAtomPred
            let allowFb := cands.size ≤ 4
            let mut viable : Array Nat := #[]
            for sId in cands do
              let s ← saveState
              let ok ← matchOrCanonAtom idx.slots[sId]!.atom q true allowFb ops
              restoreState s
              if ok then
                viable := viable.push sId
            if viable.size == 1 then
              let sId := viable[0]!
              let ok ← matchOrCanonAtom idx.slots[sId]!.atom q true allowFb ops
              if ok then
                anyMVarAssigned := true
                roundProgress := true
                idx ← idx.instantiateIfMVar expFn famFn addrFn isObjLinkAtomPred
                p2Tree ← instantiateMetaSepTree p2Tree ops
                let qInst ← instIfMVar q
                let (p, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
                if let some inst ← isSepPersistentOps p ops then
                  let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
                    (p2Tree.expr ops) (holeTree.expr ops) p inst hpull
                  matchedBucket := matchedBucket.push
                    (j, .matched p qInst (p2Tree.expr ops) (p2Tree.expr ops) dupPrf)
                else
                  matchedBucket := matchedBucket.push
                    (j, .matched p qInst (p2Tree.expr ops) (holeTree.expr ops) hpull)
                  p2Tree := holeTree
                  idx := idx.consumeSlot sId
              else
                nextPending := nextPending.push j
            else
              nextPending := nextPending.push j
        pendingB := nextPending
      let afterPassB := pendingB
      let treeAfterB := p2Tree.expr ops
      -- Spatial Pass C (`sep_frame` rules on remaining unmatched spatial atoms):
      let mut framedBucket : Array (Nat × RhsAction) := #[]
      let mut unmatchedIdxs : Array Nat := #[]
      let mut hadCarveLeftovers := false
      if allowFrameRules then
        for j in afterPassB do
          let q ← instIfMVar rhsAtoms[j]!
          let qc := q.cleanupAnnotations
          if isBareMVar qc then
            unmatchedIdxs := unmatchedIdxs.push j
          else
            let mut exactHit? : Option Nat := none
            if hadCarveLeftovers then
              let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
              let allowFb := cands.size ≤ 4
              for sId in cands do
                if (← matchOrCanonAtom idx.slots[sId]!.atom q false allowFb ops) then
                  exactHit? := some sId
                  break
            if let some sId := exactHit? then
              let (p, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
              if let some inst ← isSepPersistentOps p ops then
                let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
                  (p2Tree.expr ops) (holeTree.expr ops) p inst hpull
                framedBucket := framedBucket.push
                  (j, .matched p q (p2Tree.expr ops) (p2Tree.expr ops) dupPrf)
              else
                framedBucket := framedBucket.push
                  (j, .matched p q (p2Tree.expr ops) (holeTree.expr ops) hpull)
                p2Tree := holeTree
                idx := idx.consumeSlot sId
            else if ops.stackBelow?.any (fun nm => qc.isAppOfArity nm 2) &&
                    ops.sepTreeStepStackPlain?.isSome then
              let sbNm := ops.stackBelow?.get!
              let spR := qc.getArg! 0
              let need := qc.getArg! 1
              let mut hitSlot? : Option Nat := none
              for sId in idx.liveInFamily sbNm do
                let pc := idx.slots[sId]!.atom.cleanupAnnotations
                if pc.isAppOfArity sbNm 2 then
                  if (← matchSubexprControlled (pc.getArg! 0) spR) then
                    hitSlot? := some sId
                    break
              match hitSlot? with
              | none => unmatchedIdxs := unmatchedIdxs.push j
              | some sId =>
                let (pRaw, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
                let p ← instIfMVar pRaw
                let pc := p.cleanupAnnotations
                let spL := pc.getArg! 0
                let cap := pc.getArg! 1
                let qInst ← instIfMVar q
                framedBucket := framedBucket.push
                  (j, .frameStack spL spR cap need p qInst (p2Tree.expr ops) (holeTree.expr ops) hpull)
                p2Tree := holeTree
                idx := idx.consumeSlot sId
            else if (asPtsToOps? qc ops).isSome then
              let ptsNm := ops.ptsTo?.get!
              let (addrR, dqR, bsR) := (asPtsToOps? qc ops).get!
              let mut handled := false
              if isBupd && ops.sepTreeStepPersistBupd?.isSome && (← isDiscardedDfrac dqR) then
                let cands ← idx.candidatesFor q false expFn famFn addrFn isObjLinkAtomPred
                let mut hitSlot? : Option Nat := none
                for sId in cands do
                  if let some (addrL, _, bsL) := asPtsToOps? idx.slots[sId]!.atom ops then
                    let s ← saveState
                    if (← matchSubexprControlled addrL addrR) &&
                       (← matchSubexprControlled bsL bsR (bucketMatched := true)) then
                      hitSlot? := some sId
                      break
                    restoreState s
                if let some sId := hitSlot? then
                  let (pRaw, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
                  let p ← instIfMVar pRaw
                  let (addrL, dqL, bsL) := (asPtsToOps? p ops).get!
                  let qInst ← instIfMVar q
                  let (addrRInst, _, bsRInst) := (asPtsToOps? qInst ops).get!
                  framedBucket := framedBucket.push
                    (j, .framePtsToPersist addrL addrRInst dqL bsL bsRInst p qInst
                      (p2Tree.expr ops) (holeTree.expr ops) hpull)
                  p2Tree := holeTree
                  idx := idx.consumeSlot sId
                  handled := true
              if !handled then
                let mut carvedHit? : Option (Nat × Expr × Array Expr × Expr × Bool) := none
                for sId in idx.liveInFamily ptsNm do
                  if carvedHit?.isNone then
                    if let some (qInst, leftovers, hcarve, wasDup) ←
                        tryCarvePtsToAtomOps? isBupd idx.slots[sId]!.atom q ops then
                      carvedHit? := some (sId, qInst, leftovers, hcarve, wasDup)
                match carvedHit? with
                | none => unmatchedIdxs := unmatchedIdxs.push j
                | some (sId, qInst, leftovers, hcarve, wasDup) =>
                  idx ← idx.instantiateIfMVar expFn famFn addrFn isObjLinkAtomPred
                  p2Tree ← instantiateMetaSepTree p2Tree ops
                  let slotPath := idx.slots[sId]!.path
                  let (p, holeTree, hpull) := pullMetaSepTreeAt p2Tree slotPath ops
                  if wasDup then
                    if let some inst ← isSepPersistentOps p ops then
                      let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
                        (p2Tree.expr ops) (holeTree.expr ops) p inst hpull
                      framedBucket := framedBucket.push
                        (j, .carveSlice p qInst #[] (p2Tree.expr ops) (p2Tree.expr ops) (p2Tree.expr ops)
                          dupPrf (mkConst ops.emp) hcarve)
                    else
                      idx := idx.consumeSlot sId
                      if leftovers.isEmpty then
                        framedBucket := framedBucket.push
                          (j, .carveSlice p qInst #[] (p2Tree.expr ops) (holeTree.expr ops) (holeTree.expr ops)
                            hpull (mkConst ops.emp) hcarve)
                        p2Tree := holeTree
                      else if leftovers.size == 1 then
                        let r1 ← instIfMVar leftovers[0]!
                        let (outTree, hins) := putSingleLeftoverAt holeTree slotPath r1 ops
                        framedBucket := framedBucket.push
                          (j, .carveSlice p qInst #[r1] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                            hpull hins hcarve)
                        p2Tree := outTree
                        let (f1, k1) ← classifyAtomForIndex (← getEnv) (← getLCtx)
                          expFn famFn addrFn isObjLinkAtomPred r1
                        idx := idx.pushSlot r1 slotPath f1 k1
                        hadCarveLeftovers := true
                      else
                        let r1 ← instIfMVar leftovers[0]!
                        let r2 ← instIfMVar leftovers[1]!
                        let (outTree, hins) := putPairLeftoverAt holeTree slotPath r1 r2 ops
                        framedBucket := framedBucket.push
                          (j, .carveSlice p qInst #[r1, r2] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                            hpull hins hcarve)
                        p2Tree := outTree
                        let envC ← getEnv
                        let lctxC ← getLCtx
                        let (f1, k1) ← classifyAtomForIndex envC lctxC
                          expFn famFn addrFn isObjLinkAtomPred r1
                        let (f2, k2) ← classifyAtomForIndex envC lctxC
                          expFn famFn addrFn isObjLinkAtomPred r2
                        idx := idx.pushSlot r1 (slotPath.push false) f1 k1
                        idx := idx.pushSlot r2 (slotPath.push true) f2 k2
                        hadCarveLeftovers := true
                  else
                    idx := idx.consumeSlot sId
                    if leftovers.isEmpty then
                      framedBucket := framedBucket.push
                        (j, .carveSlice p qInst #[] (p2Tree.expr ops) (holeTree.expr ops) (holeTree.expr ops)
                          hpull (mkConst ops.emp) hcarve)
                      p2Tree := holeTree
                    else if leftovers.size == 1 then
                      let r1 ← instIfMVar leftovers[0]!
                      let (outTree, hins) := putSingleLeftoverAt holeTree slotPath r1 ops
                      framedBucket := framedBucket.push
                        (j, .carveSlice p qInst #[r1] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                          hpull hins hcarve)
                      p2Tree := outTree
                      let (f1, k1) ← classifyAtomForIndex (← getEnv) (← getLCtx)
                        expFn famFn addrFn isObjLinkAtomPred r1
                      idx := idx.pushSlot r1 slotPath f1 k1
                      hadCarveLeftovers := true
                    else
                      let r1 ← instIfMVar leftovers[0]!
                      let r2 ← instIfMVar leftovers[1]!
                      let (outTree, hins) := putPairLeftoverAt holeTree slotPath r1 r2 ops
                      framedBucket := framedBucket.push
                        (j, .carveSlice p qInst #[r1, r2] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                          hpull hins hcarve)
                      p2Tree := outTree
                      let envC ← getEnv
                      let lctxC ← getLCtx
                      let (f1, k1) ← classifyAtomForIndex envC lctxC
                        expFn famFn addrFn isObjLinkAtomPred r1
                      let (f2, k2) ← classifyAtomForIndex envC lctxC
                        expFn famFn addrFn isObjLinkAtomPred r2
                      idx := idx.pushSlot r1 (slotPath.push false) f1 k1
                      idx := idx.pushSlot r2 (slotPath.push true) f2 k2
                      hadCarveLeftovers := true
            else if ops.ptsToUninit?.any (fun nm => qc.isAppOfArity nm 2) then
              let uninitNm := ops.ptsToUninit?.get!
              let mut uninitCands := idx.liveInFamily uninitNm
              if isBupd then
                if let some ptsNm := ops.ptsTo? then
                  let ptsSlots := idx.liveInFamily ptsNm
                  if !ptsSlots.isEmpty then
                    let merged := (uninitCands ++ ptsSlots).qsort (· < ·)
                    let mut dedup : Array Nat := #[]
                    for sId in merged do
                      if dedup.isEmpty || dedup.back! != sId then
                        dedup := dedup.push sId
                    uninitCands := dedup
              let mut carvedHit? : Option (Nat × Expr × Array Expr × Expr) := none
              for sId in uninitCands do
                if carvedHit?.isNone then
                  if let some (qInst, leftovers, hcarve, _) ←
                      tryCarvePtsToUninitAtomOps? isBupd idx.slots[sId]!.atom q ops then
                    carvedHit? := some (sId, qInst, leftovers, hcarve)
              match carvedHit? with
              | some (sId, qInst, leftovers, hcarve) =>
                idx ← idx.instantiateIfMVar expFn famFn addrFn isObjLinkAtomPred
                p2Tree ← instantiateMetaSepTree p2Tree ops
                let slotPath := idx.slots[sId]!.path
                let (p, holeTree, hpull) := pullMetaSepTreeAt p2Tree slotPath ops
                idx := idx.consumeSlot sId
                if leftovers.isEmpty then
                  framedBucket := framedBucket.push
                    (j, .carveSlice p qInst #[] (p2Tree.expr ops) (holeTree.expr ops) (holeTree.expr ops)
                      hpull (mkConst ops.emp) hcarve)
                  p2Tree := holeTree
                else if leftovers.size == 1 then
                  let r1 ← instIfMVar leftovers[0]!
                  let (outTree, hins) := putSingleLeftoverAt holeTree slotPath r1 ops
                  framedBucket := framedBucket.push
                    (j, .carveSlice p qInst #[r1] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                      hpull hins hcarve)
                  p2Tree := outTree
                  let (f1, k1) ← classifyAtomForIndex (← getEnv) (← getLCtx)
                    expFn famFn addrFn isObjLinkAtomPred r1
                  idx := idx.pushSlot r1 slotPath f1 k1
                  hadCarveLeftovers := true
                else
                  let r1 ← instIfMVar leftovers[0]!
                  let r2 ← instIfMVar leftovers[1]!
                  let (outTree, hins) := putPairLeftoverAt holeTree slotPath r1 r2 ops
                  framedBucket := framedBucket.push
                    (j, .carveSlice p qInst #[r1, r2] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                      hpull hins hcarve)
                  p2Tree := outTree
                  let envC ← getEnv
                  let lctxC ← getLCtx
                  let (f1, k1) ← classifyAtomForIndex envC lctxC
                    expFn famFn addrFn isObjLinkAtomPred r1
                  let (f2, k2) ← classifyAtomForIndex envC lctxC
                    expFn famFn addrFn isObjLinkAtomPred r2
                  idx := idx.pushSlot r1 (slotPath.push false) f1 k1
                  idx := idx.pushSlot r2 (slotPath.push true) f2 k2
                  hadCarveLeftovers := true
              | none =>
                if isBupd && ops.ptsTo?.isSome && ops.sepTreeStepUninitBupd?.isSome then
                  let ptsNm := ops.ptsTo?.get!
                  let addrR := qc.getArg! 0
                  let dummyPts := mkApp3 (mkConst ptsNm) addrR (mkConst ``Dfrac.full)
                    (mkApp (mkConst ``List.nil [Level.zero]) bv8TypeExpr)
                  let ptsCands ← idx.candidatesFor dummyPts false expFn famFn addrFn isObjLinkAtomPred
                  let mut hitSlot? : Option Nat := none
                  for sId in ptsCands do
                    if let some (addrL, dqL, _) := asPtsToOps? idx.slots[sId]!.atom ops then
                      if (← isFullDfrac dqL) then
                        let s ← saveState
                        if (← matchSubexprControlled addrL addrR) then
                          hitSlot? := some sId
                          break
                        restoreState s
                  match hitSlot? with
                  | none => unmatchedIdxs := unmatchedIdxs.push j
                  | some sId =>
                    let (pRaw, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
                    let p ← instIfMVar pRaw
                    let (addrL, _, bsL) := (asPtsToOps? p ops).get!
                    let qInst ← instIfMVar q
                    let addrRInst := qInst.cleanupAnnotations.getArg! 0
                    let lenRInst := qInst.cleanupAnnotations.getArg! 1
                    framedBucket := framedBucket.push
                      (j, .framePtsToUninit addrL addrRInst bsL lenRInst p qInst
                        (p2Tree.expr ops) (holeTree.expr ops) hpull)
                    p2Tree := holeTree
                    idx := idx.consumeSlot sId
                else
                  unmatchedIdxs := unmatchedIdxs.push j
            else
              unmatchedIdxs := unmatchedIdxs.push j
        -- Spatial Pass C.25: Rust spatial-carving & multi-chunk coalescing planner fallback
        -- (invoked for any logic with `ops.useSpatialPlanner = true` and registered `SpatialOpsNames`
        -- when syntactic Passes A–C leave unmatched `ptsTo`/`ptsToUninit` atoms).
        if ops.useSpatialPlanner && !unmatchedIdxs.isEmpty &&
            AtomSep.SpatialPlanner.proofLib.sep.useSpatialPlanner.get (← getOptions) then
          if let some sops ← AtomSep.SpatialPlanner.findSpatialOps? ops then
            let mut round := 0
            let mut madeProgress := true
            while madeProgress && !unmatchedIdxs.isEmpty && round < 4 do
              round := round + 1
              madeProgress := false
              let customTags ← IO.mkRef (#[] : Array (Expr × String))
              let mut lhsChunks : Array AtomSep.SpatialPlanner.SpatialChunk := #[]
              if let some ptsNm := ops.ptsTo? then
                for sId in idx.liveInFamily ptsNm do
                  let a ← instIfMVar idx.slots[sId]!.atom
                  if let some (baseL, dqL, bsL) := asPtsToOps? a ops then
                    if !baseL.hasExprMVar then
                      let fTag ← AtomSep.SpatialPlanner.assignFracTag dqL customTags
                      lhsChunks := lhsChunks.push {
                        slot := sId
                        base := baseL
                        len := mkByteListLen bsL
                        kind := .ptsTo
                        fracTag := fTag
                      }
              if let some uninitNm := ops.ptsToUninit? then
                for sId in idx.liveInFamily uninitNm do
                  let a ← instIfMVar idx.slots[sId]!.atom
                  let ac := a.cleanupAnnotations
                  if ac.isAppOfArity uninitNm 2 then
                    let baseL := ac.getArg! 0
                    let lenL := ac.getArg! 1
                    if !baseL.hasExprMVar && !lenL.hasExprMVar then
                      lhsChunks := lhsChunks.push {
                        slot := sId
                        base := baseL
                        len := lenL
                        kind := .ptsToUninit
                        fracTag := "full"
                      }
              let mut tgtChunks : Array AtomSep.SpatialPlanner.SpatialChunk := #[]
              for j in unmatchedIdxs do
                let q ← instIfMVar rhsAtoms[j]!
                let qc := q.cleanupAnnotations
                if !isBareMVar qc then
                  if let some (addrR, dqR, bsR) := asPtsToOps? q ops then
                    if !addrR.hasExprMVar && !isBareMVar bsR then
                      let fTag ← AtomSep.SpatialPlanner.assignFracTag dqR customTags
                      let cLens := candidateSliceLengthsOps q bsR ops
                      let lenR := cLens.getD 0 (mkByteListLen bsR)
                      if !lenR.hasExprMVar then
                        tgtChunks := tgtChunks.push {
                          slot := j
                          base := addrR
                          len := lenR
                          kind := .ptsTo
                          fracTag := fTag
                        }
                  else if ops.ptsToUninit?.any (fun nm => qc.isAppOfArity nm 2) then
                    let addrR := qc.getArg! 0
                    let lenR := qc.getArg! 1
                    if !addrR.hasExprMVar && !lenR.hasExprMVar then
                      tgtChunks := tgtChunks.push {
                        slot := j
                        base := addrR
                        len := lenR
                        kind := .ptsToUninit
                        fracTag := "full"
                      }
              if !lhsChunks.isEmpty && !tgtChunks.isEmpty then
                let mut plans ← AtomSep.SpatialPlanner.planSpatialChunks lhsChunks tgtChunks
                -- Under `|==>`, unmatched `Dfrac.discarded` targets can also be persisted from
                -- non-discarded LHS `ptsTo` chunks (`.full` or `.own q`) via `ptsTo_persist`.
                if isBupd then
                  let coveredJs := plans.map (·.targetIdx)
                  let uncovDisc := tgtChunks.filter fun t =>
                    t.kind == .ptsTo && t.fracTag == "discarded" && !coveredJs.contains t.slot
                  if !uncovDisc.isEmpty then
                    let mut lhsTags : Array String := #[]
                    for lc in lhsChunks do
                      if lc.kind == .ptsTo && lc.fracTag != "discarded" && !lhsTags.contains lc.fracTag then
                        lhsTags := lhsTags.push lc.fracTag
                    let mut stillUncov := uncovDisc
                    for candTag in lhsTags do
                      if !stillUncov.isEmpty then
                        let persistTgts := stillUncov.map fun t => { t with fracTag := candTag }
                        let extraPlans ← AtomSep.SpatialPlanner.planSpatialChunks lhsChunks persistTgts
                        if !extraPlans.isEmpty then
                          plans := plans ++ extraPlans
                          let extraJs := extraPlans.map (·.targetIdx)
                          stillUncov := stillUncov.filter fun t => !extraJs.contains t.slot
                let mut matchedJs : Array Nat := #[]
                for plan in plans do
                  let j := plan.targetIdx
                  if !plan.srcSlots.isEmpty && unmatchedIdxs.contains j && !matchedJs.contains j then
                    -- Verify all referenced source slots are distinct and still alive.
                    let mut allAlive := true
                    let mut seen : Array Nat := #[]
                    for sId in plan.srcSlots do
                      if sId ≥ idx.slots.size || !idx.slots[sId]!.alive || seen.contains sId then
                        allAlive := false
                      seen := seen.push sId
                    if allAlive then
                      let q ← instIfMVar rhsAtoms[j]!
                      let qc := q.cleanupAnnotations
                      let firstAtom ← instIfMVar idx.slots[plan.srcSlots[0]!]!.atom
                      let firstIsPtsTo := (asPtsToOps? firstAtom ops).isSome
                      let firstIsUninit := ops.ptsToUninit?.any fun nm =>
                        firstAtom.cleanupAnnotations.isAppOfArity nm 2
                      let carvedRes? ← withCappedHeartbeats? 95000 do
                        if let some (addrR, dqR, bsR) := asPtsToOps? q ops then
                          if firstIsPtsTo then
                            let mut chunks : Array (Expr × Expr × Expr × Expr) := #[]
                            let mut ok := true
                            for sId in plan.srcSlots do
                              let a ← instIfMVar idx.slots[sId]!.atom
                              match asPtsToOps? a ops with
                              | some (bL, dL, bsL) => chunks := chunks.push (a, bL, dL, bsL)
                              | none => ok := false
                            if ok then
                              if let some (pChain, base0, dq0, mergedBs, hCoal) ←
                                  AtomSep.SpatialPlanner.coalescePtsToChainOps? chunks sops then
                                let cLens := candidateSliceLengthsOps q bsR ops
                                if let some (qInst, leftovers, hCarve) ←
                                    AtomSep.SpatialPlanner.carvePtsToWithPlanOps? isBupd
                                      pChain base0 dq0 mergedBs hCoal q addrR dqR bsR cLens plan
                                      (sops := sops) then
                                  Pure.pure (some (qInst, leftovers, hCarve))
                                else Pure.pure none
                              else Pure.pure none
                            else Pure.pure none
                          else Pure.pure none
                        else if ops.ptsToUninit?.any (fun nm => qc.isAppOfArity nm 2) then
                          let addrR := qc.getArg! 0
                          let lenR := qc.getArg! 1
                          if firstIsUninit then
                            let mut chunks : Array (Expr × Expr × Expr) := #[]
                            let mut ok := true
                            for sId in plan.srcSlots do
                              let a ← instIfMVar idx.slots[sId]!.atom
                              let ac := a.cleanupAnnotations
                              if ops.ptsToUninit?.any (fun nm => ac.isAppOfArity nm 2) then
                                chunks := chunks.push (a, ac.getArg! 0, ac.getArg! 1)
                              else ok := false
                            if ok then
                              if let some (pChain, base0, totalLen, hCoal) ←
                                  AtomSep.SpatialPlanner.coalescePtsToUninitChainOps? chunks sops then
                                AtomSep.SpatialPlanner.carvePtsToUninitWithPlanOps? isBupd
                                  pChain base0 totalLen hCoal q addrR lenR plan sops
                              else Pure.pure none
                            else Pure.pure none
                          else if isBupd && firstIsPtsTo then
                            let mut chunks : Array (Expr × Expr × Expr × Expr) := #[]
                            let mut ok := true
                            for sId in plan.srcSlots do
                              let a ← instIfMVar idx.slots[sId]!.atom
                              match asPtsToOps? a ops with
                              | some (bL, dL, bsL) =>
                                if (← isFullDfrac dL) then
                                  chunks := chunks.push (a, bL, mkConst ``Dfrac.full, bsL)
                                else ok := false
                              | none => ok := false
                            if ok then
                              if let some (pChain, base0, _, mergedBs, hCoal) ←
                                  AtomSep.SpatialPlanner.coalescePtsToChainOps? chunks sops then
                                AtomSep.SpatialPlanner.carvePtsToUninitFromFullWithPlanOps?
                                  pChain base0 mergedBs hCoal q addrR lenR plan sops
                              else Pure.pure none
                            else Pure.pure none
                          else Pure.pure none
                        else Pure.pure none
                      if let some (qInst, leftovers, hCarve) := carvedRes? then
                        idx ← idx.instantiateIfMVar expFn famFn addrFn isObjLinkAtomPred
                        p2Tree ← instantiateMetaSepTree p2Tree ops
                        let s0 := plan.srcSlots[0]!
                        let slot0Path := idx.slots[s0]!.path
                        let (p0, t1, hpull0) := pullMetaSepTreeAt p2Tree slot0Path ops
                        let mut curP := p0
                        let mut holeTree := t1
                        let mut hpull := hpull0
                        for kIdx in [1 : plan.srcSlots.size] do
                          let sk := plan.srcSlots[kIdx]!
                          let (pk, tNext, hpullk) := pullMetaSepTreeAt holeTree idx.slots[sk]!.path ops
                          hpull := mkApp7 (ops.mkComb ops.sepTreePullCons)
                            curP pk (p2Tree.expr ops) (holeTree.expr ops) (tNext.expr ops) hpull hpullk
                          curP := mkApp2 (mkConst ops.sepConj) curP pk
                          holeTree := tNext
                        let mut handledPers := false
                        if plan.srcSlots.size == 1 then
                          if let some inst ← isSepPersistentOps curP ops then
                            let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
                              (p2Tree.expr ops) (holeTree.expr ops) curP inst hpull
                            let hCarveDrop :=
                              if leftovers.isEmpty then hCarve
                              else
                                let remExpr :=
                                  if leftovers.size == 1 then leftovers[0]!
                                  else mkApp2 (mkConst ops.sepConj) leftovers[0]! leftovers[1]!
                                let dropNm :=
                                  if isBupd then sops.carveDropRemBupd else sops.carveDropRemPlain
                                mkApp4 (sops.mkSpatialComb dropNm) curP qInst remExpr hCarve
                            framedBucket := framedBucket.push
                              (j, .carveSlice curP qInst #[] (p2Tree.expr ops) (p2Tree.expr ops) (p2Tree.expr ops)
                                dupPrf (mkConst ops.emp) hCarveDrop)
                            handledPers := true
                        if !handledPers then
                          for sId in plan.srcSlots do
                            idx := idx.consumeSlot sId
                          if leftovers.isEmpty then
                            framedBucket := framedBucket.push
                              (j, .carveSlice curP qInst #[] (p2Tree.expr ops) (holeTree.expr ops) (holeTree.expr ops)
                                hpull (mkConst ops.emp) hCarve)
                            p2Tree := holeTree
                          else if leftovers.size == 1 then
                            let r1 ← instIfMVar leftovers[0]!
                            let (outTree, hins) := putSingleLeftoverAt holeTree slot0Path r1 ops
                            framedBucket := framedBucket.push
                              (j, .carveSlice curP qInst #[r1] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                                hpull hins hCarve)
                            p2Tree := outTree
                            let (f1, k1) ← classifyAtomForIndex (← getEnv) (← getLCtx)
                              expFn famFn addrFn isObjLinkAtomPred r1
                            idx := idx.pushSlot r1 slot0Path f1 k1
                            hadCarveLeftovers := true
                          else
                            let r1 ← instIfMVar leftovers[0]!
                            let r2 ← instIfMVar leftovers[1]!
                            let (outTree, hins) := putPairLeftoverAt holeTree slot0Path r1 r2 ops
                            framedBucket := framedBucket.push
                              (j, .carveSlice curP qInst #[r1, r2] (p2Tree.expr ops) (holeTree.expr ops) (outTree.expr ops)
                                hpull hins hCarve)
                            p2Tree := outTree
                            let envP ← getEnv
                            let lctxP ← getLCtx
                            let (f1, k1) ← classifyAtomForIndex envP lctxP
                              expFn famFn addrFn isObjLinkAtomPred r1
                            let (f2, k2) ← classifyAtomForIndex envP lctxP
                              expFn famFn addrFn isObjLinkAtomPred r2
                            idx := idx.pushSlot r1 (slot0Path.push false) f1 k1
                            idx := idx.pushSlot r2 (slot0Path.push true) f2 k2
                            hadCarveLeftovers := true
                        matchedJs := matchedJs.push j
                        madeProgress := true
                if !matchedJs.isEmpty then
                  unmatchedIdxs := unmatchedIdxs.filter fun j => !matchedJs.contains j
        -- Spatial Pass C.5: same-head congruence matching on remaining unmatched atoms
        -- (enabled by `sep_frame!`, `sym_ret!`, or `set_option atomsep.sep.autoCloseResiduals true`).
        if !unmatchedIdxs.isEmpty &&
            (← getOptions).getBool `atomsep.sep.autoCloseResiduals false then
          let envC5 ← getEnv
          let lctxC5 ← getLCtx
          let mut remainingAfterC5 : Array Nat := #[]
          for j in unmatchedIdxs do
            let q ← instIfMVar rhsAtoms[j]!
            let qc := q.cleanupAnnotations
            let mut matchedC5 := false
            if !isBareMVar qc && !qc.hasExprMVar && qc.getAppNumArgs > 0 then
              if let .const headNm _ := qc.getAppFn.cleanupAnnotations then
                if headNm != ops.pure && ops.sepExists? != some headNm &&
                   ops.sepForall? != some headNm &&
                   headNm != ops.emp && !isCompoundSepConn headNm ops then
                  let (qFam?, _) ← classifyAtomForIndex envC5 lctxC5
                    expFn famFn addrFn isObjLinkAtomPred q
                  let pool : Array Nat :=
                    match qFam? with
                    | some fam => idx.liveInFamily fam
                    | none => idx.wildcards.filter fun sId => idx.slots[sId]!.alive
                  let ptsQ? := asPtsToOps? qc ops
                  let mut rawCands : Array Nat := #[]
                  for sId in pool do
                    let pc := idx.slots[sId]!.atom.cleanupAnnotations
                    if !pc.hasExprMVar &&
                       pc.getAppFn.cleanupAnnotations == qc.getAppFn.cleanupAnnotations &&
                       pc.getAppNumArgs == qc.getAppNumArgs then
                      let dqOk ←
                        match ptsQ?, asPtsToOps? pc ops with
                        | some (_, dqQ, _), some (_, dqP, _) =>
                          if dqP == dqQ then Pure.pure true
                          else isDefEqReducibleNoZetaDelta dqP dqQ
                        | none, _ => Pure.pure true
                        | some _, none => Pure.pure false
                      if dqOk then
                        rawCands := rawCands.push sId
                  let pickUniqueByAddr (cands : Array Nat) (useExp : Bool) :
                      MetaM (Option Nat) := do
                    if cands.size == 1 then
                      return some cands[0]!
                    if cands.size > 1 && cands.size ≤ 32 &&
                       (isSpatialAddrPred headNm ops || ptsQ?.isSome) then
                      let addrQ :=
                        if useExp then (expandExposedAtomOps qc ops).getArg! 0 else qc.getArg! 0
                      let mut addrCands : Array Nat := #[]
                      for sId in cands do
                        let pc := idx.slots[sId]!.atom.cleanupAnnotations
                        let addrP :=
                          if useExp then (expandExposedAtomOps pc ops).getArg! 0 else pc.getArg! 0
                        if addrP == addrQ || (← isDefEqReducibleNoZetaDelta addrP addrQ) then
                          addrCands := addrCands.push sId
                      if addrCands.size == 1 then
                        return some addrCands[0]!
                    return none
                  let (chosen?, useExpanded) ← do
                    if !rawCands.isEmpty then
                      Pure.pure (← pickUniqueByAddr rawCands false, false)
                    else if let some (_, dqQ, _) := ptsQ? then
                      let mut expCands : Array Nat := #[]
                      for sId in pool do
                        let pc := idx.slots[sId]!.atom.cleanupAnnotations
                        if !pc.hasExprMVar then
                          if let some (_, dqP, _) := asPtsToOps? pc ops then
                            let dqOk ←
                              if dqP == dqQ then Pure.pure true
                              else isDefEqReducibleNoZetaDelta dqP dqQ
                            if dqOk then
                              expCands := expCands.push sId
                      Pure.pure (← pickUniqueByAddr expCands true, true)
                    else
                      Pure.pure (none, false)
                  if let some sId := chosen? then
                    let pSlot := idx.slots[sId]!.atom
                    if let some heq ← tryProveSameHeadCongrEq? pSlot q (expanded := useExpanded) ops then
                      let (p, holeTree, hpull) := pullMetaSepTreeAt p2Tree idx.slots[sId]!.path ops
                      if let some inst ← isSepPersistentOps p ops then
                        let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
                          (p2Tree.expr ops) (holeTree.expr ops) p inst hpull
                        framedBucket := framedBucket.push
                          (j, .matchedEq p q (p2Tree.expr ops) (p2Tree.expr ops) dupPrf heq)
                      else
                        framedBucket := framedBucket.push
                          (j, .matchedEq p q (p2Tree.expr ops) (holeTree.expr ops) hpull heq)
                        p2Tree := holeTree
                        idx := idx.consumeSlot sId
                      matchedC5 := true
            if !matchedC5 then
              remainingAfterC5 := remainingAfterC5.push j
          unmatchedIdxs := remainingAfterC5
      else
        unmatchedIdxs := afterPassB

      let rhsAtomsInst ← rhsAtoms.mapM instIfMVar
      let rhsCoreInst ← instIfMVar rhsCore
      let tBeforeAI ← instIfMVar treeBeforeA
      let tAfterBI ← instIfMVar treeAfterB
      p2Tree ← instantiateMetaSepTree p2Tree ops

      let mut orderedActions : Array (Nat × RhsAction) := #[]
      for j in trueBucket do
        orderedActions := orderedActions.push (j, .dropTrue rhsAtomsInst[j]! tBeforeAI)
      for (j, act) in matchedBucket do
        match act with
        | .matched p _ inT outT hp =>
          orderedActions := orderedActions.push (j, .matched p rhsAtomsInst[j]! inT outT hp)
        | _ => Pure.pure ()
      for (j, psi) in pureBucket do
        orderedActions := orderedActions.push (j, .pureGoal rhsAtomsInst[j]! psi tAfterBI)
      for (j, act) in framedBucket do
        orderedActions := orderedActions.push (j, act)

      let mut actOrigIdxs : Array Nat := #[]
      for (j, _) in orderedActions do
        actOrigIdxs := actOrigIdxs.push j

      let (hRhsEq, qActTree, qUnmTree) :=
        buildBalancedRhsPermEq rhsCoreInst actOrigIdxs unmatchedIdxs ops

      let mut stepArr : Array (Expr × Expr × Expr × MetaSepTree) := #[]
      let mut sideGoals : Array (Bool × MVarId) := #[]
      for (_, act) in orderedActions do
        let (inTI, outTI, prf, qLeaf, sg?) ← evalSingleRhsAction isBupd allowFrameRules act ops
        stepArr := stepArr.push (inTI, outTI, prf, qLeaf)
        if let some sg := sg? then
          sideGoals := sideGoals.push sg

      let K := stepArr.size
      let U := unmatchedIdxs.size
      let mut residualMVar? : Option MVarId := none
      let finalPrf ←
        if K == 0 && U == 0 then
          let p0 := mkApp3 (ops.mkComb ops.sepTreeFinish00Plain) tBeforeAI rhsCoreInst hRhsEq
          if isBupd then
            Pure.pure (mkApp3 (ops.mkComb ops.sepTreeBupdOfPlain)
              (ops.mkTreeEval tBeforeAI) rhsCoreInst p0)
          else
            Pure.pure p0
        else if K > 0 && U == 0 then
          let compConst := if isBupd then ops.sepTreeCompBupd else ops.sepTreeCompPlain
          let (t0, tEnd, hAct, _) := foldStepRange compConst stepArr 0 K ops
          let finConst := if isBupd then ops.sepTreeFinishK0Bupd else ops.sepTreeFinishK0Plain
          Pure.pure (mkApp6 (ops.mkComb finConst) t0 (qActTree.expr ops) tEnd rhsCoreInst hRhsEq hAct)
        else if K == 0 && U > 0 then
          let (lhsRemExpr, hUnL) := unflattenMetaSepTree p2Tree ops
          let (rhsRemExpr, hUnR) := unflattenMetaSepTree qUnmTree ops
          let resGoalTy :=
            if isBupd then
              mkApp2 (mkConst ops.entails) lhsRemExpr (mkApp (mkConst ops.bupd) rhsRemExpr)
            else
              mkApp2 (mkConst ops.entails) lhsRemExpr rhsRemExpr
          let mRes ← mkFreshExprSyntheticOpaqueMVar resGoalTy
          residualMVar? := some mRes.mvarId!
          let finConst := if isBupd then ops.sepTreeFinish0uBupd else ops.sepTreeFinish0uPlain
          Pure.pure (mkAppN (ops.mkComb finConst)
            #[p2Tree.expr ops, qUnmTree.expr ops, lhsRemExpr, rhsRemExpr, rhsCoreInst,
              hRhsEq, hUnL, hUnR, mRes])
        else
          let compConst := if isBupd then ops.sepTreeCompBupd else ops.sepTreeCompPlain
          let (t0, tRem, hAct, _) := foldStepRange compConst stepArr 0 K ops
          let (lhsRemExpr, hUnL) := unflattenMetaSepTree p2Tree ops
          let (rhsRemExpr, hUnR) := unflattenMetaSepTree qUnmTree ops
          let resGoalTy :=
            if isBupd then
              mkApp2 (mkConst ops.entails) lhsRemExpr (mkApp (mkConst ops.bupd) rhsRemExpr)
            else
              mkApp2 (mkConst ops.entails) lhsRemExpr rhsRemExpr
          let mRes ← mkFreshExprSyntheticOpaqueMVar resGoalTy
          residualMVar? := some mRes.mvarId!
          let finConst := if isBupd then ops.sepTreeFinishKuBupd else ops.sepTreeFinishKuPlain
          Pure.pure (mkAppN (ops.mkComb finConst)
            #[t0, qActTree.expr ops, tRem, qUnmTree.expr ops, lhsRemExpr, rhsRemExpr, rhsCoreInst,
              hRhsEq, hAct, hUnL, hUnR, mRes])

      curMVar.assign finalPrf
      let mut openSubgoals : Array MVarId := #[]
      for (useArith, sg) in sideGoals do
        if useArith then
          if let some remSg ← tryCloseSideObligation sg then
            openSubgoals := openSubgoals.push remSg
        else
          if !(← tryClosePureBasic sg) then
            openSubgoals := openSubgoals.push sg
      if let some resMVar := residualMVar? then
        openSubgoals := openSubgoals.push resMVar
      return openSubgoals.toList

end SepTacImpl

/--
Pull all atoms of `target` to the front of `lhs`, returning `lhs = (target ∗ frameExpr)`.
When `dupPersistent` is `true`, persistent atoms matched in `lhs` are duplicated rather than
consumed, while preferring distinct unused atoms when `target` contains multiple atoms.
-/
def pullAtomsToFrontOps (lhs : Expr) (target : Expr) (dupPersistent : Bool := true)
    (ops : SepOpsNames) :
    MetaM PullFrontResult :=
  SepTacImpl.withSepRecDepth do
  let expFn := fun e => SepTacImpl.expandExposedAtomOps e ops
  let famFn := SepTacImpl.knownHeadFamily? ops
  let addrFn := fun nm => SepTacImpl.isSpatialAddrPred nm ops
  let lhs0 ← instantiateMVars lhs
  let target0 ← instantiateMVars target
  let (_, lhsPreAtoms, dummyPaths, _) := SepTacImpl.buildDirectSepTree lhs0 ops
  let (_, targetPreAtoms, _, _) := SepTacImpl.buildDirectSepTree target0 ops
  let initIdx ← SepTacImpl.buildAtomIndex lhsPreAtoms dummyPaths
    expFn famFn addrFn SepTacImpl.isObjLinkAtomPred
  let budget ← IO.mkRef 512
  let some steps ← SepTacImpl.searchPullTargetsIdx targetPreAtoms 0
      initIdx #[] dupPersistent budget ops
    | throwError "pullAtomsToFrontOps: could not match target\n  {target}\nin spatial context\n  {lhs}"
  let lhsInst ← SepTacImpl.instIfMVar lhs0
  let targetInst ← SepTacImpl.instIfMVar target0
  let (t0, lhsAtomsInst, paths0, hLhsEq) := SepTacImpl.buildDirectSepTree lhsInst ops
  let (tBal, targetAtomsInst, _, hTargetEq) := SepTacImpl.buildDirectSepTree targetInst ops
  if steps.isEmpty then
    let hTEmp := mkApp6 (mkConst ``Eq.trans [Level.one]) (SepTacImpl.sepPropConstOps ops)
      targetInst (tBal.evalExpr ops) (mkConst ops.emp) hTargetEq
      (SepTacImpl.proveAllEmptySepTree tBal ops)
    let (frameExpr, hFrame) := SepTacImpl.unflattenMetaSepTree t0 ops
    let fullEq := mkApp7 (ops.mkComb ops.sepTreePullMultiEmpty)
      lhsInst targetInst frameExpr (t0.expr ops) hLhsEq hTEmp hFrame
    return {
      target := targetInst
      frameAtoms := lhsAtomsInst
      frameExpr := frameExpr
      eqProof := fullEq
    }
  let mut curTree := t0
  let mut alive := Array.replicate lhsAtomsInst.size true
  let mut eqSteps : Array (Expr × Expr × Expr × SepTacImpl.MetaSepTree) := #[]
  for idx in [0 : steps.size] do
    let (sId, wasDup, persInst?) := steps[idx]!
    let aAtom := targetAtomsInst[idx]!
    let (pAtom, holeTree, hpull) := SepTacImpl.pullMetaSepTreeAt curTree paths0[sId]! ops
    let heq ← SepTacImpl.mkMatchedAtomEqProof pAtom aAtom ops
    if wasDup then
      let inst ← match persInst? with
        | some i => SepTacImpl.instIfMVar i
        | none =>
          match (← isSepPersistentOps pAtom ops) with
          | some i => Pure.pure i
          | none => throwError "pullAtomsToFrontOps: internal persistence mismatch on {pAtom}"
      let dupPrf := mkApp5 (ops.mkComb ops.sepTreeDupOfPull)
        (curTree.expr ops) (holeTree.expr ops) pAtom inst hpull
      let st := mkApp6 (ops.mkComb ops.sepTreeStepEq)
        pAtom aAtom (curTree.expr ops) (curTree.expr ops) dupPrf heq
      eqSteps := eqSteps.push (curTree.expr ops, curTree.expr ops, st, SepTacImpl.mkSepTreeLeaf aAtom ops)
    else
      let st := mkApp6 (ops.mkComb ops.sepTreeStepEq)
        pAtom aAtom (curTree.expr ops) (holeTree.expr ops) hpull heq
      eqSteps := eqSteps.push (curTree.expr ops, holeTree.expr ops, st, SepTacImpl.mkSepTreeLeaf aAtom ops)
      curTree := holeTree
      alive := alive.set! sId false
  let (_, _, hPullAll, qTargetTree) :=
    SepTacImpl.foldStepRange ops.sepTreeCompEq eqSteps 0 eqSteps.size ops
  let (frameExpr, hFrame) := SepTacImpl.unflattenMetaSepTree curTree ops
  let mut remAtoms : Array Expr := #[]
  for i in [0 : lhsAtomsInst.size] do
    if alive[i]! then
      remAtoms := remAtoms.push lhsAtomsInst[i]!
  let fullEq := mkApp10 (ops.mkComb ops.sepTreePullMultiFinish)
    lhsInst targetInst frameExpr (t0.expr ops) (qTargetTree.expr ops) (curTree.expr ops)
    hLhsEq hTargetEq hFrame hPullAll
  return {
    target := targetInst
    frameAtoms := remAtoms
    frameExpr := frameExpr
    eqProof := fullEq
  }

/--
Close `⊢ LHS = RHS` (by multiset permutation / persistent idempotence) or `⊢ LHS ⊢ RHS`
(consuming linear atoms 1-for-1, duplicating persistent atoms as needed, and dropping
unused affine `LHS` atoms). Automatically dispatches via registered `SepOpsNames`.
-/
def sepPermCore (mvarId : MVarId) : MetaM Unit := do
  mvarId.withContext do
    let tgtRaw := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let some ops ← detectSepOpsForGoal? tgtRaw
      | throwError "sep tactic: goal is not a registered separation-logic judgment:\n  {tgtRaw}"
    let tgt ←
      if (tgtRaw.isAppOfArity ``Eq 3 && (tgtRaw.getArg! 0).cleanupAnnotations.isConstOf ops.propTy) ||
         tgtRaw.isAppOfArity ops.entails 2 then
        Pure.pure tgtRaw
      else
        let tw ← withReducible <| whnf tgtRaw
        Pure.pure tw.cleanupAnnotations
    if tgt.isAppOfArity ``Eq 3 && (tgt.getArg! 0).cleanupAnnotations.isConstOf ops.propTy then
      let lhs := tgt.getArg! 1
      let rhs := tgt.getArg! 2
      if let some prf ← SepTacImpl.proveSepPermEqOps lhs rhs ops then
        mvarId.assign prf
      else
        throwError "sep_perm: spatial expressions are not equal permutations:\n  LHS: {lhs}\n  RHS: {rhs}"
    else if tgt.isAppOfArity ops.entails 2 then
      let lhs := tgt.getArg! 0
      let rhs := tgt.getArg! 1
      if let some prf ← SepTacImpl.proveSepPermEntailsOps lhs rhs ops then
        mvarId.assign prf
      else
        throwError "sep_perm: could not derive RHS from LHS:\n  LHS: {lhs}\n  RHS: {rhs}"
    else
      throwError "sep_perm: expected goal of shape 'LHS = RHS' or 'LHS ⊢ RHS' on a registered separation logic, got:\n  {tgtRaw}"

/--
Simplify or close `⊢ LHS ⊢ RHS` and `⊢ LHS ⊢ |==> RHS`:
1. Extracts pure `⌜φ⌝` atoms from `LHS` into the local context.
2. Cancels matching spatial atoms (duplicating persistent atoms in `LHS`).
3. Splits pure `⌜ψ⌝` atoms on `RHS` into standalone Lean subgoals (auto-closing via
   `trivial` / `rfl` / `assumption`).
4. Closes completely if `RHS` has no remaining spatial atoms, or returns the simplified residual goal.
-/
def sepCancelCore (mvarId : MVarId) : MetaM (List MVarId) :=
  SepTacImpl.sepCancelOrFrameCore mvarId false

/--
Run `sepCancelCore` together with resource-framing rules (`StackBelow` shrinking via
`stackBelow_shrink`, `ptsTo` freezing via `ptsTo_persist` under `|==>`, and `ptsTo`-to-uninitialized
forgetting via `ptsTo_uninit_of_full` under `|==>`), discharging arithmetic/length obligations
automatically via `simp`/`omega` when possible.
-/
def sepFrameCore (mvarId : MVarId) : MetaM (List MVarId) :=
  SepTacImpl.sepCancelOrFrameCore mvarId true

/--
Apply a spatial equality (`A = B`), entailment (`A ⊢ B`), or basic update (`A ⊢ |==> B`) proof
term `prf` to the spatial precondition of `mvarId` (`LHS ⊢ RHS`, `LHS ⊢ |==> RHS`, `LHS = RHS`,
or `Reaches onExit pc LHS post`), pulling `A`'s atoms to the front via `pullAtomsToFrontOps`
(duplicating persistent atoms of `A` for one-way entailments/updates) and re-flattening.
Returns `(updatedMainGoal :: openSideConditionGoals)`.
-/
def sepRwStepCore (mvarId : MVarId) (prf : Expr) (symm : Bool := false) :
    MetaM (List MVarId) :=
  SepTacImpl.withSepRecDepth do
  mvarId.withContext do
    let prfType ← inferType prf
    let (xs0, bis0, conclRaw0) ← forallMetaTelescope prfType
    let concl0 := (← instantiateMVars conclRaw0).cleanupAnnotations
    let (xs, bis, conclRaw) ←
      if (← detectSepOpsForGoal? concl0).isSome then
        Pure.pure (xs0, bis0, conclRaw0)
      else
        forallMetaTelescopeReducing prfType
    let appliedPrf := mkAppN prf xs
    let concl := (← instantiateMVars conclRaw).cleanupAnnotations
    let goalTyRaw := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let ops ← do
      match (← detectSepOpsForGoal? goalTyRaw) with
      | some o => Pure.pure o
      | none =>
        match (← detectSepOpsForGoal? concl) with
        | some o => Pure.pure o
        | none => throwError "sep_rw: neither goal nor rule uses a registered separation logic:\n  {goalTyRaw}"
    let goalTy ← do
      let isMatched :=
        (goalTyRaw.isAppOfArity ``Eq 3 && (goalTyRaw.getArg! 0).cleanupAnnotations.isConstOf ops.propTy) ||
        goalTyRaw.isAppOfArity ops.entails 2 ||
        ops.reaches?.any (fun nm => goalTyRaw.isAppOfArity nm 4)
      if isMatched then Pure.pure goalTyRaw
      else
        let gw ← withReducible <| whnf goalTyRaw
        Pure.pure gw.cleanupAnnotations
    let (kind, rulePrf0) : SepTacImpl.SepRwKind × Expr ← do
      if concl.isAppOfArity ``Eq 3 && (concl.getArg! 0).cleanupAnnotations.isConstOf ops.propTy then
        let a := concl.getArg! 1
        let b := concl.getArg! 2
        if symm then
          Pure.pure (.eq b a, mkApp3 (ops.mkComb ops.propSymm) a b appliedPrf)
        else
          Pure.pure (.eq a b, appliedPrf)
      else if concl.isAppOfArity ops.entails 2 then
        if symm then
          throwError "sep_rw: '←' requires a spatial equality 'A = B', got:\n  {concl}"
        let a := concl.getArg! 0
        let rhsC := (concl.getArg! 1).cleanupAnnotations
        if rhsC.isAppOfArity ops.bupd 1 then
          Pure.pure (.bupd a (rhsC.getArg! 0), appliedPrf)
        else
          Pure.pure (.entails a rhsC, appliedPrf)
      else
        throwError "sep_rw: expected lemma concluding 'A = B', 'A ⊢ B', or 'A ⊢ |==> B' on {ops.propTy}, got:\n  {concl}"

    let resolveBinders : MetaM (Array MVarId) := do
      let mut sideGoals : Array MVarId := #[]
      for idx in [0 : xs.size] do
        let xMVar := xs[idx]!.mvarId!
        if !(← xMVar.isAssigned) then
          let bi := bis[idx]!
          let xTy ← instantiateMVars (← xMVar.getType)
          if bi.isInstImplicit then
            if let some inst ← synthInstance? xTy then
              xMVar.assign inst
            else
              throwError "sep_rw: failed to synthesize typeclass instance:\n  {xTy}"
          else if (← isProp xTy) then
            if let some sg ← SepTacImpl.tryCloseSideObligation xMVar then
              sideGoals := sideGoals.push sg
          else
            throwError "sep_rw: could not infer parameter of type:\n  {xTy}"
      return sideGoals

    let runStep (srcExpr aPat bPat : Expr) (dupPers : Bool) (stepConst : Name) :
        MetaM (Expr × Expr × Expr × Array MVarId) := do
      let pull ← pullAtomsToFrontOps srcExpr aPat dupPers ops
      let sideGoals ← resolveBinders
      let aInst ← instantiateMVars aPat
      let bInst ← instantiateMVars bPat
      let rulePrf ← instantiateMVars rulePrf0
      let frameExprI ← instantiateMVars pull.frameExpr
      let pullPrfI ← instantiateMVars pull.eqProof
      let newFlat ← flattenSepConjOps (mkApp2 (mkConst ops.sepConj) bInst frameExprI) ops
      let (dstExpr, hUn) := unflattenSepBigOps newFlat.atoms ops
      let newBig := ops.mkSepBig newFlat.listExpr
      let srcI ← instantiateMVars srcExpr
      let hStep := mkApp10 (ops.mkComb stepConst)
        srcI aInst bInst frameExprI newBig dstExpr pullPrfI rulePrf newFlat.eqProof hUn
      return (srcI, dstExpr, hStep, sideGoals)

    match kind with
    | .eq aPat bPat =>
      if goalTy.isAppOfArity ``Eq 3 && (goalTy.getArg! 0).cleanupAnnotations.isConstOf ops.propTy then
        let gLhs := goalTy.getArg! 1
        let gRhs := goalTy.getArg! 2
        let sTry ← saveState
        let lhsRes? ← try
            let r ← runStep gLhs aPat bPat false ops.rwEqStep
            Pure.pure (some r)
          catch _ =>
            restoreState sTry
            Pure.pure none
        match lhsRes? with
        | some (gLhsI, lhs', hEqStep, sideGoals) =>
          let gRhsI ← instantiateMVars gRhs
          let mNew ← mkFreshExprSyntheticOpaqueMVar
            (mkApp3 (mkConst ``Eq [Level.one]) (SepTacImpl.sepPropConstOps ops) lhs' gRhsI)
          mvarId.assign (mkApp5 (ops.mkComb ops.goalLhsEqOfEq) gLhsI lhs' gRhsI hEqStep mNew)
          return mNew.mvarId! :: sideGoals.toList
        | none =>
          let (gRhsI, rhs', hEqStep, sideGoals) ← runStep gRhs aPat bPat false ops.rwEqStep
          let gLhsI ← instantiateMVars gLhs
          let mNew ← mkFreshExprSyntheticOpaqueMVar
            (mkApp3 (mkConst ``Eq [Level.one]) (SepTacImpl.sepPropConstOps ops) gLhsI rhs')
          mvarId.assign (mkApp5 (ops.mkComb ops.goalRhsEqOfEq) gLhsI gRhsI rhs' hEqStep mNew)
          return mNew.mvarId! :: sideGoals.toList
      else if goalTy.isAppOfArity ops.entails 2 then
        let (gLhsI, lhs', hEqStep, sideGoals) ← runStep (goalTy.getArg! 0) aPat bPat false ops.rwEqStep
        let gRhsI ← instantiateMVars (goalTy.getArg! 1)
        let mNew ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ops.entails) lhs' gRhsI)
        mvarId.assign (mkApp5 (ops.mkComb ops.entailsLhsEq) gLhsI lhs' gRhsI hEqStep mNew)
        return mNew.mvarId! :: sideGoals.toList
      else if let (some rNm, some monoNm) := (ops.reaches?, ops.reachesMonoPre?) then
        if goalTy.isAppOfArity rNm 4 then
          let onExit := goalTy.getArg! 0
          let pc := goalTy.getArg! 1
          let post := goalTy.getArg! 3
          let (gLhsI, lhs', hEqStep, sideGoals) ← runStep (goalTy.getArg! 2) aPat bPat false ops.rwEqStep
          let hImp := mkApp3 (ops.mkComb ops.entailsOfEq) gLhsI lhs' hEqStep
          let mNew ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst rNm) onExit pc lhs' post)
          mvarId.assign (mkApp7 (mkConst monoNm) onExit pc gLhsI lhs' post hImp mNew)
          return mNew.mvarId! :: sideGoals.toList
        else
          throwError "sep_rw: unsupported goal shape:\n  {goalTy}"
      else
        throwError "sep_rw: unsupported goal shape:\n  {goalTy}"

    | .entails aPat bPat =>
      if goalTy.isAppOfArity ops.entails 2 then
        let (gLhsI, lhs', hStep, sideGoals) ← runStep (goalTy.getArg! 0) aPat bPat true ops.rwEntailsStep
        let gRhsI ← instantiateMVars (goalTy.getArg! 1)
        let mNew ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ops.entails) lhs' gRhsI)
        mvarId.assign (mkApp5 (ops.mkComb ops.entailsTrans) gLhsI lhs' gRhsI hStep mNew)
        return mNew.mvarId! :: sideGoals.toList
      else if let (some rNm, some monoNm) := (ops.reaches?, ops.reachesMonoPre?) then
        if goalTy.isAppOfArity rNm 4 then
          let onExit := goalTy.getArg! 0
          let pc := goalTy.getArg! 1
          let post := goalTy.getArg! 3
          let (gLhsI, lhs', hStep, sideGoals) ← runStep (goalTy.getArg! 2) aPat bPat true ops.rwEntailsStep
          let mNew ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst rNm) onExit pc lhs' post)
          mvarId.assign (mkApp7 (mkConst monoNm) onExit pc gLhsI lhs' post hStep mNew)
          return mNew.mvarId! :: sideGoals.toList
        else
          throwError "sep_rw: one-way entailment 'A ⊢ B' requires an 'Entails' or 'Reaches' goal, got:\n  {goalTy}"
      else
        throwError "sep_rw: one-way entailment 'A ⊢ B' requires an 'Entails' or 'Reaches' goal, got:\n  {goalTy}"

    | .bupd aPat bPat =>
      if goalTy.isAppOfArity ops.entails 2 then
        let gLhs := goalTy.getArg! 0
        let gRhs := (goalTy.getArg! 1).cleanupAnnotations
        if gRhs.isAppOfArity ops.bupd 1 then
          let (gLhsI, lhs', hBupdStep, sideGoals) ← runStep gLhs aPat bPat true ops.rwBupdStep
          let rhsCoreI ← instantiateMVars (gRhs.getArg! 0)
          let mNew ← mkFreshExprSyntheticOpaqueMVar
            (mkApp2 (mkConst ops.entails) lhs' (mkApp (mkConst ops.bupd) rhsCoreI))
          mvarId.assign (mkApp5 (ops.mkComb ops.goalBupdTrans) gLhsI lhs' rhsCoreI hBupdStep mNew)
          return mNew.mvarId! :: sideGoals.toList
        else if let (some execNm, some execBupdNm) := (ops.execAt?, ops.execAtBupdLeft?) then
          if gRhs.isAppOfArity execNm 2 then
            let onExit := gRhs.getArg! 0
            let pc := gRhs.getArg! 1
            let (gLhsI, lhs', hBupdStep, sideGoals) ← runStep gLhs aPat bPat true ops.rwBupdStep
            let mNew ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ops.entails) lhs' gRhs)
            mvarId.assign (mkApp6 (mkConst execBupdNm) onExit pc gLhsI lhs' hBupdStep mNew)
            return mNew.mvarId! :: sideGoals.toList
          else
            throwError "sep_rw: basic update lemma 'A ⊢ |==> B' requires a '|==>', 'ExecAt', or 'Reaches' goal, got:\n  {goalTy}"
        else
          throwError "sep_rw: basic update lemma 'A ⊢ |==> B' requires a '|==>', 'ExecAt', or 'Reaches' goal, got:\n  {goalTy}"
      else if let (some rNm, some bupdNm) := (ops.reaches?, ops.reachesBupdLeft?) then
        if goalTy.isAppOfArity rNm 4 then
          let onExit := goalTy.getArg! 0
          let pc := goalTy.getArg! 1
          let post := goalTy.getArg! 3
          let (gLhsI, lhs', hBupdStep, sideGoals) ← runStep (goalTy.getArg! 2) aPat bPat true ops.rwBupdStep
          let mNew ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst rNm) onExit pc lhs' post)
          mvarId.assign (mkApp7 (mkConst bupdNm) onExit pc gLhsI lhs' post hBupdStep mNew)
          return mNew.mvarId! :: sideGoals.toList
        else
          throwError "sep_rw: basic update lemma 'A ⊢ |==> B' requires a '|==>' or 'Reaches' goal, got:\n  {goalTy}"
      else
        throwError "sep_rw: basic update lemma 'A ⊢ |==> B' requires a '|==>' or 'Reaches' goal, got:\n  {goalTy}"

/-! ### Tactic Syntax & Elaborators -/

/-- `sep_perm` closes `LHS = RHS` or `LHS ⊢ RHS` via reflected `sepBig` AC permutation (dropping
    affine extras and duplicating `[SepPersistent]` atoms in `⊢` mode).

    - **Performance:** ~40x faster than `ac_rfl` on `SepProp` and avoids default-transparency
      `isDefEq` `Nat.succ` blowups on symbolic offsets — always prefer `by sep_perm` over `ac_rfl`.
    - **Trailing frame `?R`:** Supports a single trailing bare frame metavariable on the RHS
      (`LHS = target ∗ ?R` or `LHS ⊢ target ∗ ?R`), binding `?R` to the unmatched LHS atoms.
    - **Pitfall:** Inner metavariables inside non-frame atoms (such as `regsOwn ?m` on the RHS)
      are **not** unified by `sep_perm`; instantiate inner argument MVars first or use `sep_frame`. -/
syntax (name := sepPermTac) "sep_perm" : tactic

@[tactic sepPermTac]
def evalSepPerm : Tactic := fun _ =>
  withMainContext do
    let g ← getMainGoal
    sepPermCore g
    replaceMainGoal []

/-- `sep_cancel` simplifies `LHS ⊢ RHS` or `LHS ⊢ |==> RHS` by extracting pure `⌜φ⌝` facts on the
    LHS, cancelling matching spatial atoms on both sides (duplicating `[SepPersistent]` atoms and
    canonicalizing `ptsToU8..U128` ↔ `ptsTo`), and splitting pure `⌜ψ⌝` obligations on the RHS. -/
syntax (name := sepCancelTac) "sep_cancel" : tactic

@[tactic sepCancelTac]
def evalSepCancel : Tactic := fun _ =>
  withMainContext do
    liftMetaTactic sepCancelCore

/-- `sep_frame` runs `sep_cancel` plus `?frame` metavariable instantiation, `StackBelow` shrinking,
    automatic sub-slice carving on `ptsTo` / `ptsToUninit`, `ptsTo_persist` (under `|==>`),
    `ptsTo_uninit_of_full` (under `|==>`), and `omega` pure side-condition discharge. -/
syntax (name := sepFrameTac) "sep_frame" : tactic

@[tactic sepFrameTac]
def evalSepFrame : Tactic := fun _ =>
  withMainContext do
    liftMetaTactic sepFrameCore

/-- `sep_frame!` runs `sep_frame` with `atomsep.sep.autoCloseResiduals := true`, additionally
    auto-closing residual `BitVec` and byte-slice (`readSlice`/`writeSlice`/`leBytes*`) side
    obligations and matching remaining same-head spatial atoms via bounded congruence. -/
syntax (name := sepFrameBangTac) "sep_frame!" : tactic

@[tactic sepFrameBangTac]
def evalSepFrameBang : Tactic := fun _ =>
  withMainContext do
    withOptions (fun opts => opts.setBool `atomsep.sep.autoCloseResiduals true) do
      liftMetaTactic sepFrameCore

/-- `sep_rw [h1, ← h2, ...]` rewrites or transitively applies `SepProp` lemmas inside the spatial
    precondition of `Reaches onExit pc P post`, `ReachesAt`, `LHS ⊢ RHS`, `LHS ⊢ |==> RHS`, or
    `LHS = RHS` (pulling multi-atom patterns to the front up to `∗` AC permutation and duplicating
    `[SepPersistent]` atoms automatically).

    - **Prefer over `rw` on `Reaches`:** Plain `rw` rewrites occurrences in **both** `P` and `post`
      and requires exact syntactic `∗` associativity; `sep_rw` rewrites only the precondition up to AC.
    - **Pitfalls:**
      1. Every rule must have a **`SepProp` conclusion** (`A = B`, `A ⊢ B`, or `A ⊢ |==> B`) —
         do **not** pass pure `BitVec` or `Nat` equalities (such as `a + 24#64 = b`) to `sep_rw`.
      2. Basic-update rules `A ⊢ |==> B` require a `Reaches`, `ExecAt`, or `LHS ⊢ |==> RHS` goal
         and fail on plain `LHS ⊢ RHS` (without `|==>`) or pure `Prop` goals. -/
syntax (name := sepRwTac) "sep_rw " Lean.Parser.Tactic.rwRuleSeq : tactic

@[tactic sepRwTac]
def evalSepRw : Tactic := fun stx => do
  let rulesStx := stx[1][1].getSepArgs
  let mut curGoal ← getMainGoal
  let mut extraGoals : Array MVarId := #[]
  for rule in rulesStx do
    let symm := !rule[0].isNone
    let termStx := rule[1]
    setGoals [curGoal]
    let (prf, holes) ← withMainContext do
      elabTermWithHoles termStx none `sep_rw (allowNaturalHoles := true)
    let goals ← sepRwStepCore curGoal prf symm
    match goals with
    | [] => throwError "sep_rw: internal empty goal list"
    | mainNext :: sideNext =>
      curGoal := mainNext
      for sg in sideNext do
        extraGoals := extraGoals.push sg
      for h in holes do
        if !(← h.isAssigned) then
          if let some sg ← SepTacImpl.tryCloseSideObligation h then
            extraGoals := extraGoals.push sg
  setGoals (curGoal :: extraGoals.toList)

/-- `sep_apply <lem>` specializes and applies a single `SepProp` entailment (`A ⊢ B`), equality
    (`A = B`), or inline view-shift (`A ⊢ |==> B`) against the spatial precondition of a `Reaches`,
    `ReachesAt`, `LHS ⊢ RHS`, or `LHS ⊢ |==> RHS` goal, returning any unresolved pure hypotheses of
    `<lem>` as subgoals.

    Use `sep_apply` to fire inline `|==>` view-shifts (`ptsTo_persist`, `ptsTo_uninit_of_full`, or
    ghost-state updates) directly inside a `Reaches` proof without manually applying `Reaches.bupd_left`. -/
syntax (name := sepApplyTac) "sep_apply " term : tactic

@[tactic sepApplyTac]
def evalSepApply : Tactic := fun stx =>
  withMainContext do
    let termStx := stx[1]
    let curGoal ← getMainGoal
    let (prf, holes) ← elabTermWithHoles termStx none `sep_apply (allowNaturalHoles := true)
    let goals ← sepRwStepCore curGoal prf false
    let mut extraGoals : Array MVarId := #[]
    match goals with
    | [] => throwError "sep_apply: internal empty goal list"
    | mainNext :: sideNext =>
      for sg in sideNext do
        extraGoals := extraGoals.push sg
      for h in holes do
        if !(← h.isAssigned) then
          if let some sg ← SepTacImpl.tryCloseSideObligation h then
            extraGoals := extraGoals.push sg
      setGoals (mainNext :: extraGoals.toList)

end AtomSep

end

