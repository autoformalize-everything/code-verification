/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
meta import GeneratedLean.CryptoAtoms

/-!
# O(log N) `WordTree` Fast Stepper for `generateKeypairAtom` (`FromSeedKpStep`)

Precomputes and kernel-verifies a binary `WordTree` over all `7,716` instruction words (`30,864` B)
of `generateKeypairAtom`, providing `kp_step`, `kp_steps`, and `kp_sub_steps` (`O(log N)` lookup
including `ADRP + ADD :lo12:` relocation pairs and `O(1)` symbolic-safe address canonicalization)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep

open Lean Meta Elab Tactic
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (generateKeypairAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (generateKeypairAtom_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves (
  WordTree checkWordTree checkWordTree_lookup decode_of_checkWordTree
  evalMemReadAddr_ldrQ128_addr evalMemReadFinish_ldrQ128_leBytes128
  evalMemWrite_strQ128_addr leBytes128_len_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (
  CachedAtomFacts buildCachedAtomFacts? evalFastNtt768Simd? tryStepNtt768Simd? stepSingleNtt768Instr
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (
  step_ldpQ128_twoSlots step_stpQ128_twoSlots step_stpQ128_twoUninit
  step_strQ128_uninit step_sturQ128_uninit step_strD64_uninit step_strX64_uninit
)
open AtomSep.SymExecImpl (
  parseAtomPc? resolveCodeAtomAndCtx normGoalRegsInPlace evalClosedBitVecNat? evalClosedNat?
  mkCheckedDecideProof? proveCheckMemSPAligned proveSpMod16Zero?
  preReduceConcreteRegs findRegsOwnInAtoms mkBv64OfNat
  applyStepLemma finishStepCont bv64Type
  withStepperRecDepth withDeepSliceMode
)
open AtomSep.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded)

/-! ## 1. Kernel-Verified `WordTree`, `ADRP + ADD` Helper, & Address Lemmas -/

meta partial def buildKpWordTreeExpr (words : Array Expr) : Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    mkApp (mkConst ``WordTree.leaf) w
  else Id.run do
    let mut evens : Array Expr := Array.mkEmpty ((words.size + 1) / 2)
    let mut odds : Array Expr := Array.mkEmpty (words.size / 2)
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]!
      else odds := odds.push words[i]!
    return mkApp2 (mkConst ``WordTree.node)
      (buildKpWordTreeExpr evens) (buildKpWordTreeExpr odds)

meta def extractByteLit? (e : Expr) : MetaM Nat := do
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 || c.isAppOfArity ``OfNat.ofNat 3 then
    if let .lit (.natVal n) := (c.getArg! 1).cleanupAnnotations then
      return n % 256
  if let some bv ← evalClosedBitVecNat? 8 e then
    return bv.toNat
  throwError "build_atom_word_tree%: non-literal byte `{e}`"

elab "build_atom_word_tree%" ppSpace atomId:ident : term => do
  let nm ← resolveGlobalConstNoOverload atomId
  let info ← getConstInfo nm
  let some val := info.value? | throwError "build_atom_word_tree%: `{nm}` has no value"
  let mut cur := val.getArg! 3
  let mut byteVals : Array Nat := Array.mkEmpty 30864
  while true do
    if cur.isConstOf ``List.nil || cur.isAppOfArity ``List.nil 1 then break
    unless cur.isAppOfArity ``List.cons 3 do cur ← whnf cur
    if cur.isConstOf ``List.nil || cur.isAppOfArity ``List.nil 1 then break
    unless cur.isAppOfArity ``List.cons 3 do throwError "build_atom_word_tree%: unexpected list spine"
    byteVals := byteVals.push (← extractByteLit? (cur.getArg! 1))
    cur := cur.getArg! 2
  let nWords := byteVals.size / 4
  let mut wordLits : Array Expr := Array.mkEmpty nWords
  for k in [0 : nWords] do
    let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
      (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
    wordLits := wordLits.push (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wNat))
  return buildKpWordTreeExpr wordLits

@[expose] def kpWordTree : WordTree :=
  build_atom_word_tree% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom

private theorem bv_append4_eq_iff (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    ((b3 ++ b2 ++ b1 ++ b0) == w) =
      Nat.beq (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) w.toNat := by
  have hbv : (b3 ++ b2 ++ b1 ++ b0) =
      b0.setWidth 32 + 256#32 * (b1.setWidth 32 + 256#32 * (b2.setWidth 32 + 256#32 * b3.setWidth 32)) := by
    bv_solve
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    rw [hbv]
    have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
    omega
  rw [← hval]
  cases h : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
  · have hne : (b3 ++ b2 ++ b1 ++ b0).toNat ≠ w.toNat := Nat.ne_of_beq_eq_false h
    rw [beq_eq_false_iff_ne]
    intro heq; exact hne (congrArg BitVec.toNat heq)
  · have heq : (b3 ++ b2 ++ b1 ++ b0).toNat = w.toNat := Nat.eq_of_beq_eq_true h
    rw [BitVec.eq_of_toNat_eq heq, beq_self_eq_true]

private def fastLookup : WordTree → Nat → Nat
  | .leaf w, _ => w.toNat
  | .node even odd, idx =>
    match Nat.beq (idx % 2) 0 with
    | true => fastLookup even (idx / 2)
    | false => fastLookup odd (idx / 2)

private theorem fastLookup_eq : ∀ (t : WordTree) (idx : Nat),
    fastLookup t idx = (t.lookup idx).toNat
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    dsimp only [fastLookup, WordTree.lookup]
    cases h : Nat.beq (idx % 2) 0
    · have : (idx % 2 == 0) = false := h
      rw [this]; exact fastLookup_eq odd (idx / 2)
    · have : (idx % 2 == 0) = true := h
      rw [this]; exact fastLookup_eq even (idx / 2)

private def fastCheckWordTree : List (BitVec 8) → Nat → WordTree → Bool
  | b0 :: b1 :: b2 :: b3 :: rest, base, t =>
    match Nat.beq (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) (fastLookup t base) with
    | true => fastCheckWordTree rest (base + 1) t
    | false => false
  | _, _, _ => true

private theorem fastCheckWordTree_eq : ∀ (bs : List (BitVec 8)) (base : Nat) (t : WordTree),
    fastCheckWordTree bs base t = checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base, t => by
    dsimp only [fastCheckWordTree, checkWordTree]
    rw [bv_append4_eq_iff, ← fastLookup_eq]
    cases Nat.beq (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) (fastLookup t base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckWordTree_eq rest (base + 1) t
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ => rfl

theorem kpWordTree_ok : checkWordTree generateKeypairAtom.bytes 0 kpWordTree = true := by
  rw [← fastCheckWordTree_eq]; rfl
theorem kpLen_symm : 30864 = generateKeypairAtom.bytes.length := generateKeypairAtom_len.symm
theorem kpAlign_ok : Nat.max generateKeypairAtom.align 4 % 4 = 0 := by decide +kernel

@[expose] def fastRelaxableAdrpAddAtKp (relocs : List AtomSep.ObjLink.RelocSite) (off : Nat)
    (w0 w1 : BitVec 32) : Option (BitVec 32 × AtomSep.ObjLink.RelocSite) :=
  match AtomSep.ObjLink.relocSiteAt relocs off with
  | none => none
  | some r1 =>
    if r1.kind != .adrpHi21 then none
    else match AtomSep.ObjLink.relocSiteAt relocs (off + 4) with
      | none => none
      | some r2 =>
        let rd := w0 &&& 0x1f#32
        if r2.kind == .addLo12 && r1.target == r2.target && r1.addend == r2.addend &&
           AtomSep.ObjLink.isAdrpWord w0 && AtomSep.ObjLink.isAdrpWord (0x90000000#32 ||| rd) &&
           AtomSep.ObjLink.isAddImm64Word w1 && rd == (w1 &&& 0x1f#32) &&
           rd == ((w1 >>> 5) &&& 0x1f#32) && rd != 0x1f#32 then some (rd, r1) else none

theorem relaxableAdrpAddAt_of_checkWordTree {atom : AtomSep.ObjLink.CodeAtom} {t : WordTree}
    {k off : Nat} {w0 w1 : BitVec 32} {res : Option (BitVec 32 × AtomSep.ObjLink.RelocSite)}
    (hchk : checkWordTree atom.bytes 0 t = true) (hoff0 : 4 * k = off) (hoff1 : 4 * (k + 1) = off + 4)
    (hbnd : off + 8 ≤ atom.bytes.length) (hw0 : t.lookup k = w0) (hw1 : t.lookup (k + 1) = w1)
    (hres : fastRelaxableAdrpAddAtKp atom.relocs off w0 w1 = res) :
    AtomSep.ObjLink.relaxableAdrpAddAt atom off = res := by
  unfold AtomSep.ObjLink.relaxableAdrpAddAt fastRelaxableAdrpAddAtKp at *
  have hl0 : Arm64.word32OfBytesLE atom.bytes off = w0 := by
    rw [← hoff0, checkWordTree_lookup 0 k hchk (by omega), Nat.zero_add, hw0]
  have hl1 : Arm64.word32OfBytesLE atom.bytes (off + 4) = w1 := by
    rw [← hoff1, checkWordTree_lookup 0 (k + 1) hchk (by omega), Nat.zero_add, hw1]
  rw [hl0, hl1]; exact hres

theorem add_zero_canon_64 (rawBase tgt : BitVec 64) (hb : rawBase = tgt) :
    rawBase + 0#64 = tgt := by rw [hb, BitVec.add_zero]
theorem add0_canon_64 (rawBase b imm cOut : BitVec 64) (hb : rawBase = b) (hc : imm = cOut) :
    rawBase + imm = b + cOut := by rw [hb, hc]
theorem add1_canon_64 (rawBase b c1 imm cOut : BitVec 64) (hb : rawBase = b + c1) (hc : c1 + imm = cOut) :
    rawBase + imm = b + cOut := by rw [hb, BitVec.add_assoc, hc]
theorem add2_canon_64_eq (rawBase b c1 c2 imm cOut : BitVec 64)
    (hb : rawBase = (b + c1) + c2) (hc : (c1 + c2) + imm = cOut) :
    rawBase + imm = b + cOut := by rw [hb]; simp only [BitVec.add_assoc] at hc ⊢; rw [hc]
theorem add3_canon_64_eq (rawBase b c1 c2 c3 imm cOut : BitVec 64)
    (hb : rawBase = ((b + c1) + c2) + c3) (hc : ((c1 + c2) + c3) + imm = cOut) :
    rawBase + imm = b + cOut := by rw [hb]; simp only [BitVec.add_assoc] at hc ⊢; rw [hc]

theorem kp_s_assoc (P Q R : AtomSep.SepProp) : (P ∗ Q) ∗ R ⊢ P ∗ (Q ∗ R) := by
  rw [AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _
theorem kp_s_swap_head (A B R : AtomSep.SepProp) : A ∗ (B ∗ R) ⊢ B ∗ (A ∗ R) := by
  rw [← AtomSep.sepConj_assoc, AtomSep.sepConj_comm A B, AtomSep.sepConj_assoc]; exact AtomSep.Entails.refl _
theorem kp_s_swap_pair (A B : AtomSep.SepProp) : A ∗ B ⊢ B ∗ A := by
  rw [AtomSep.sepConj_comm]; exact AtomSep.Entails.refl _
theorem kp_s_emp_r (P : AtomSep.SepProp) : P ⊢ P ∗ AtomSep.emp := by
  rw [AtomSep.sepConj_emp]; exact AtomSep.Entails.refl _

/-! ## 2. `MetaM` Fast Address Canonicalization & Extra Memory Rules -/

meta def bv128Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)
meta def getExprAt (xs : Array Expr) (i : Nat) : Expr := xs[i]?.getD (mkConst ``AtomSep.emp)

meta def mkSepChainKpS (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then mkConst ``AtomSep.emp
  else (List.range (atoms.size - 1)).foldr
    (fun i acc => mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt atoms i) acc) (getExprAt atoms (atoms.size - 1))

meta partial def appendRightFwdKpS (xs : Array Expr) (py : Expr) : Expr × Expr :=
  if xs.size <= 1 then
    let out := mkApp2 (mkConst ``AtomSep.sepConj) (getExprAt xs 0) py
    (out, mkApp (mkConst ``AtomSep.Entails.refl) out)
  else
    let (a, xsTail) := (getExprAt xs 0, xs.extract 1 xs.size)
    let pxTail := mkSepChainKpS xsTail
    let (tailOut, hRec) := appendRightFwdKpS xsTail py
    let out := mkApp2 (mkConst ``AtomSep.sepConj) a tailOut
    let mid := mkApp2 (mkConst ``AtomSep.sepConj) pxTail py
    (out, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[mkApp2 (mkConst ``AtomSep.sepConj) (mkApp2 (mkConst ``AtomSep.sepConj) a pxTail) py,
        mkApp2 (mkConst ``AtomSep.sepConj) a mid, out,
        mkApp3 (mkConst ``kp_s_assoc) a pxTail py,
        mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[a, mid, tailOut, hRec]])

meta partial def reassocToRightKpS (e : Expr) : Array Expr × Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let (p, q) := (ec.getArg! 0, ec.getArg! 1)
    let (xs, hp) := reassocToRightKpS p
    let (ys, hq) := reassocToRightKpS q
    let (px, py) := (mkSepChainKpS xs, mkSepChainKpS ys)
    let (out, hApp) := appendRightFwdKpS xs py
    (xs ++ ys, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[e, mkApp2 (mkConst ``AtomSep.sepConj) px py, out,
        mkAppN (mkConst ``AtomSep.sepConj_mono) #[p, px, q, py, hp, hq], hApp])
  else (#[e], mkApp (mkConst ``AtomSep.Entails.refl) e)

meta partial def pullIdxFrontKpS (xs : Array Expr) (idx : Nat) : Array Expr × Expr :=
  if idx == 0 || xs.size <= 1 then (xs, mkApp (mkConst ``AtomSep.Entails.refl) (mkSepChainKpS xs))
  else
    let (head, tail) := (getExprAt xs 0, xs.extract 1 xs.size)
    let (pulledTail, hTail) := pullIdxFrontKpS tail (idx - 1)
    let (pulled, rest) := (getExprAt pulledTail 0, pulledTail.extract 1 pulledTail.size)
    let (tailOrig, tailNew) := (mkSepChainKpS tail, mkSepChainKpS pulledTail)
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[head, tailOrig, tailNew, hTail]
    if rest.isEmpty then
      (#[pulled, head], mkAppN (mkConst ``AtomSep.Entails.trans)
        #[mkApp2 (mkConst ``AtomSep.sepConj) head tailOrig, mkApp2 (mkConst ``AtomSep.sepConj) head pulled,
          mkApp2 (mkConst ``AtomSep.sepConj) pulled head, hMono, mkApp2 (mkConst ``kp_s_swap_pair) head pulled])
    else
      let outArr := #[pulled, head] ++ rest
      (outArr, mkAppN (mkConst ``AtomSep.Entails.trans)
        #[mkApp2 (mkConst ``AtomSep.sepConj) head tailOrig, mkApp2 (mkConst ``AtomSep.sepConj) head tailNew,
          mkSepChainKpS outArr, hMono, mkApp3 (mkConst ``kp_s_swap_head) head pulled (mkSepChainKpS rest)])

meta partial def pullSeqKpS (frontIdxs : Array Nat) (k : Nat) (origIdxs : Array Nat) (xs : Array Expr) :
    Array Expr × Expr :=
  if k >= frontIdxs.size then (xs, mkApp (mkConst ``AtomSep.Entails.refl) (mkSepChainKpS xs))
  else
    let want := frontIdxs[k]?.getD 0
    let pos := (origIdxs.idxOf? want).getD 0
    let (pulledArr, hPull) := pullIdxFrontKpS xs pos
    let origRest := origIdxs.extract 0 pos ++ origIdxs.extract (pos + 1) origIdxs.size
    let (head, xsRest) := (getExprAt pulledArr 0, pulledArr.extract 1 pulledArr.size)
    let (outRest, hRest) := pullSeqKpS frontIdxs (k + 1) origRest xsRest
    let hMono := mkAppN (mkConst ``AtomSep.sepConj_mono_right) #[head, mkSepChainKpS xsRest, mkSepChainKpS outRest, hRest]
    let outArr := #[head] ++ outRest
    (outArr, mkAppN (mkConst ``AtomSep.Entails.trans)
      #[mkSepChainKpS xs, mkSepChainKpS pulledArr, mkSepChainKpS outArr, hPull, hMono])

meta def rearrangeKpFast (mvarId : MVarId) (onExit pcOrig targetPc : Expr) (hPcEq? : Option Expr)
    (P post : Expr) (atoms0 : Array Expr) (hRight0 : Expr) (frontIdxs : Array Nat) : MetaM MVarId := do
  let (atoms1, hRight1) :=
    if frontIdxs.size < atoms0.size then (atoms0, hRight0)
    else
      let (c0, empE) := (mkSepChainKpS atoms0, mkConst ``AtomSep.emp)
      let (cEmp, hFwd) := appendRightFwdKpS atoms0 empE
      (atoms0.push empE, mkAppN (mkConst ``AtomSep.Entails.trans) #[P, c0, cEmp, hRight0,
        mkAppN (mkConst ``AtomSep.Entails.trans) #[c0, mkApp2 (mkConst ``AtomSep.sepConj) c0 empE, cEmp,
          mkApp (mkConst ``kp_s_emp_r) c0, hFwd]])
  let (outAtoms, hPullSeq) := pullSeqKpS frontIdxs 0 (Array.range atoms1.size) atoms1
  let targetPre := mkSepChainKpS outAtoms
  let hEntails := mkAppN (mkConst ``AtomSep.Entails.trans) #[P, mkSepChainKpS atoms1, targetPre, hRight1, hPullSeq]
  let mut curGoal := mvarId
  if let some hPc := hPcEq? then
    let mPc ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit targetPc P post)
    curGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc) #[onExit, pcOrig, targetPc, P, post, hPc, mPc])
    curGoal := mPc.mvarId!
  let mPre ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit targetPc targetPre post)
  curGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onExit, targetPc, P, targetPre, post, hEntails, mPre])
  return mPre.mvarId!

meta partial def extractKpTreeWords (e : Expr) : Array Expr :=
  if e.isAppOfArity ``WordTree.leaf 1 then #[e.getArg! 0]
  else if e.isAppOfArity ``WordTree.node 2 then Id.run do
    let (ev, od) := (extractKpTreeWords (e.getArg! 0), extractKpTreeWords (e.getArg! 1))
    let mut out : Array Expr := Array.mkEmpty (ev.size + od.size)
    for j in [0 : Nat.max ev.size od.size] do
      if j < ev.size then out := out.push ev[j]!
      if j < od.size then out := out.push od[j]!
    return out
  else #[]

meta def getKpCachedFacts (mvarId : MVarId) : MetaM CachedAtomFacts :=
  mvarId.withContext do
    let some treeVal := (← getConstInfo ``kpWordTree).value? | throwError "kp_step: `kpWordTree` missing"
    let mut atomE := mkConst ``generateKeypairAtom
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    if goalTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (plExpr, atomIdExpr, _, _) ← parseAtomPc? (goalTy.getArg! 1) then
        let (atoms, _) := reassocToRightKpS (goalTy.getArg! 2)
        if let some (resolvedAtom, _, _, _, _) ←
          (try some <$> resolveCodeAtomAndCtx atoms plExpr atomIdExpr none catch _ => Pure.pure none) then
          atomE := resolvedAtom
    return { atomExpr := atomE, bytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomE,
             atomLen := 30864, hAtomLenSymm := mkConst ``kpLen_symm, hAlignAtom := mkConst ``kpAlign_ok,
             wordTree? := some (mkConst ``kpWordTree, mkConst ``kpWordTree_ok, extractKpTreeWords treeVal) }

meta def getKpSubCachedFacts? (mvarId : MVarId) : MetaM (Option CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    if goalTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (plExpr, atomIdExpr, _, _) ← parseAtomPc? (goalTy.getArg! 1) then
        let (atoms, _) := reassocToRightKpS (goalTy.getArg! 2)
        if let some (resolvedAtom, _, _, _, _) ←
          (try some <$> resolveCodeAtomAndCtx atoms plExpr atomIdExpr none catch _ => Pure.pure none) then
          let rc := resolvedAtom.cleanupAnnotations
          if rc.isConstOf ``generateKeypairAtom ||
             rc.isConstOf ``rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom then
            return some (← getKpCachedFacts mvarId)
    buildCachedAtomFacts? mvarId

meta def gprNames32 : Array Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4, ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7,
  ``Arm64.Reg.x8, ``Arm64.Reg.x9, ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14, ``Arm64.Reg.x15,
  ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19, ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23,
  ``Arm64.Reg.x24, ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29, ``Arm64.Reg.x30, ``Arm64.Reg.sp]

meta def readReg64FastKp (rbExpr regExpr : Expr) : MetaM Expr := do
  let r := regExpr.cleanupAnnotations
  if r.isConstOf ``Arm64.Reg.xzr then return mkBv64OfNat 0
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if r.isConstOf ``Arm64.Reg.sp then return rbC.getArg! 31
    if r.isAppOfArity ``Arm64.Reg.gpr 1 then
      if let some kv ← evalClosedBitVecNat? 5 (r.getArg! 0) then
        if kv.toNat < 31 then return rbC.getArg! kv.toNat
    if let some idx := r.constName?.bind gprNames32.idxOf? then return rbC.getArg! idx
  let raw := mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr regExpr
  return (← withReducible (some <$> whnf raw)).getD raw

meta def fastProveSpAlignKp (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint (mkApp2 (mkConst ``AtomSep.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

meta def readVRegFastKp (rbExpr vt : Expr) : MetaM (Expr × Expr) := do
  let rawVtVal := mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt
  let rbC := rbExpr.cleanupAnnotations
  let vtVal ← if let some vtBv ← evalClosedBitVecNat? 5 vt then
      if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 &&
         (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 && vtBv.toNat < 32 then
        Pure.pure ((rbC.getArg! 34).cleanupAnnotations.getArg! vtBv.toNat)
      else Pure.pure ((← withReducible (some <$> whnf rawVtVal)).getD rawVtVal)
    else Pure.pure ((← withReducible (some <$> whnf rawVtVal)).getD rawVtVal)
  return (vtVal, ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Ty vtVal) (← mkEq rawVtVal vtVal))

meta def evalBv64LitKp? (e : Expr) : MetaM (Option (BitVec 64)) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if let some n ← evalClosedNat? (ec.getArg! 1) then return some (BitVec.ofNat 64 n)
  evalClosedBitVecNat? 64 e

meta def asBv64AddPairKp? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 then some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``Add.add 4 then some (c.getArg! 2, c.getArg! 3)
  else none

meta partial def decompAddr64 (e : Expr) (fuel : Nat := 6) : MetaM (Expr × BitVec 64) := do
  if fuel == 0 then return (e.cleanupAnnotations, 0#64)
  if let some (lhs, rhs) := asBv64AddPairKp? e then
    if let some k ← evalBv64LitKp? rhs then
      let (root, k0) ← decompAddr64 lhs (fuel - 1); return (root, k0 + k)
  return (e.cleanupAnnotations, 0#64)

meta def sameAddr64Fast (a1 a2 : Expr) : MetaM Bool := do
  if a1 == a2 then return true
  let (r1, o1) ← decompAddr64 a1; let (r2, o2) ← decompAddr64 a2
  if r1 == r2 then return o1 == o2
  if r1.isFVar && r2.isFVar then return false
  if (← withReducible (isDefEq r1 r2)) then return o1 == o2
  withReducible (isDefEq a1 a2)

/-- Symbolic-safe address canonicalizer: proves `rawBase + imm = tgt` without ever unfolding
    `HAdd.hAdd` on symbolic `sp` (`0` `Nat.rec` / `Nat.ble` reductions). -/
meta def canonAddr64Fast (raw rawBase baseVal imm : Expr) : MetaM (Expr × (Expr → MetaM Expr)) := do
  let mkBvRefl (v lhs : Expr) : MetaM Expr := do
    mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type v) (← mkEq lhs v)
  if let some immBv ← evalBv64LitKp? imm then
    if let some (mid2, c3) := asBv64AddPairKp? baseVal then
      if let some c3Bv ← evalBv64LitKp? c3 then
        if let some (mid1, c2) := asBv64AddPairKp? mid2 then
          if let some c2Bv ← evalBv64LitKp? c2 then
            if let some (b, c1) := asBv64AddPairKp? mid1 then
              if let some c1Bv ← evalBv64LitKp? c1 then
                let cOut := mkBv64OfNat (((c1Bv + c2Bv + c3Bv) + immBv).toNat)
                return (← mkAppM ``HAdd.hAdd #[b, cOut], fun tgt => do
                  let tc := tgt.cleanupAnnotations
                  let (bTgt, cTgt) := if tc.isAppOfArity ``HAdd.hAdd 6 then (tc.getArg! 4, tc.getArg! 5) else (b, cOut)
                  let hBase ← mkBvRefl (← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[bTgt, c1], c2], c3]) rawBase
                  let hLit ← mkBvRefl cTgt (← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[c1, c2], c3], imm])
                  mkExpectedTypeHint (mkAppN (mkConst ``add3_canon_64_eq) #[rawBase, bTgt, c1, c2, c3, imm, cTgt, hBase, hLit]) (← mkEq raw tgt))
            let cOut := mkBv64OfNat (((c2Bv + c3Bv) + immBv).toNat)
            return (← mkAppM ``HAdd.hAdd #[mid1, cOut], fun tgt => do
              let tc := tgt.cleanupAnnotations
              let (bTgt, cTgt) := if tc.isAppOfArity ``HAdd.hAdd 6 then (tc.getArg! 4, tc.getArg! 5) else (mid1, cOut)
              let hBase ← mkBvRefl (← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[bTgt, c2], c3]) rawBase
              let hLit ← mkBvRefl cTgt (← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[c2, c3], imm])
              mkExpectedTypeHint (mkAppN (mkConst ``add2_canon_64_eq) #[rawBase, bTgt, c2, c3, imm, cTgt, hBase, hLit]) (← mkEq raw tgt))
        let cOut := mkBv64OfNat ((c3Bv + immBv).toNat)
        return (← mkAppM ``HAdd.hAdd #[mid2, cOut], fun tgt => do
          let tc := tgt.cleanupAnnotations
          let (bTgt, cTgt) := if tc.isAppOfArity ``HAdd.hAdd 6 then (tc.getArg! 4, tc.getArg! 5) else (mid2, cOut)
          let hBase ← mkBvRefl (← mkAppM ``HAdd.hAdd #[bTgt, c3]) rawBase
          let hLit ← mkBvRefl cTgt (← mkAppM ``HAdd.hAdd #[c3, imm])
          mkExpectedTypeHint (mkAppN (mkConst ``add1_canon_64) #[rawBase, bTgt, c3, imm, cTgt, hBase, hLit]) (← mkEq raw tgt))
    if immBv == 0#64 then
      return (baseVal, fun tgt => do
        mkExpectedTypeHint (mkAppN (mkConst ``add_zero_canon_64) #[rawBase, tgt, ← mkBvRefl tgt rawBase]) (← mkEq raw tgt))
    return (← mkAppM ``HAdd.hAdd #[baseVal, imm], fun tgt => do
      let tc := tgt.cleanupAnnotations
      if tc.isAppOfArity ``HAdd.hAdd 6 then
        let (bTgt, cTgt) := (tc.getArg! 4, tc.getArg! 5)
        return ← mkExpectedTypeHint (mkAppN (mkConst ``add0_canon_64) #[rawBase, bTgt, imm, cTgt, ← mkBvRefl bTgt rawBase, ← mkBvRefl cTgt imm]) (← mkEq raw tgt)
      mkBvRefl tgt raw)
  return (← mkAppM ``HAdd.hAdd #[baseVal, imm], fun tgt => mkBvRefl tgt raw)

meta def findUninitSlotFast? (atoms : Array Expr) (regsIdx : Nat) (ctxIdxs : Array Nat)
    (ea : Expr) (needLen : Nat) : MetaM (Option (Nat × Expr)) := do
  for i in [0 : atoms.size] do
    if i != regsIdx && !ctxIdxs.contains i then
      let a := (getExprAt atoms i).cleanupAnnotations
      if a.isAppOfArity ``AtomSep.ptsToUninit 2 && (← evalClosedNat? (a.getArg! 1)) == some needLen then
        let pAddr := a.getArg! 0
        if (← sameAddr64Fast pAddr ea) then
          return some (i, pAddr)
  return none

meta def tryStepKpExtraFast? (mvarId : MVarId)
    (cached? : Option CachedAtomFacts := none) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 then return none
    let (atoms, hRight0) := reassocToRightKpS P
    let some (atomExpr, _, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return none
    let relocsExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomExpr
    let relocW ← whnf (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt) relocsExpr (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let kWord := curOff / 4
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let wLit ← match cached?.bind fun c => c.wordTree?.bind fun (_, _, ws) =>
        if c.atomExpr == atomExpr && kWord < ws.size then ws[kWord]? else none with
      | some w => Pure.pure w
      | none =>
        let some wBv ← evalClosedBitVecNat? 32 w0 | return none
        Pure.pure (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat))
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let instC := instExpr.cleanupAnnotations
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms atoms ctxIdxs0
    let atomIdCanon := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr atomIdCanon
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]

    let mkAtomSideArgs? : MetaM (Option (Array (Name × Expr))) := do
      let noneVal := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``AtomSep.ObjLink.RelocSite)
      let hNone ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one])
          (mkApp (mkConst ``Option [Level.zero]) (mkConst ``AtomSep.ObjLink.RelocSite)) noneVal)
        (← mkEq (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt) relocsExpr (mkNatLit curOff)) noneVal)
      let hOffAlign ← mkExpectedTypeHint
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
        (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
      if let some c := cached? then
        if c.atomExpr == atomExpr && curOff + 4 ≤ c.atomLen then
          let some hLeLit ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen])
            | return none
          let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
          if let some (treeE, hChk, wLits) := c.wordTree? then
            if kWord < wLits.size then
              let some hDecLit ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) wLit)
                (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
              let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
                (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
              let hLookup ← mkExpectedTypeHint
                (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
                (← mkEq (mkApp2 (mkConst ``WordTree.lookup) treeE (mkNatLit kWord)) wLit)
              let hDec := mkAppN (mkConst ``decode_of_checkWordTree)
                #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr,
                  hChk, hMul4, hBnd, hLookup, hDecLit]
              return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
                (`hoff_bound, hBnd), (`hnone, hNone), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
      let some hBnd ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4),
        mkApp2 (mkConst ``List.length [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
          (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr)]) | return none
      let some hAl ← mkCheckedDecideProof? (← mkEq (← mkAppM ``HMod.hMod
        #[← mkAppM ``Nat.max #[mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, mkNatLit 4], mkNatLit 4])
        (mkNatLit 0)) | return none
      let some hDec ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) w0)
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
      return some #[(`hctx, hCode0), (`hoff_align, hOffAlign),
        (`hoff_bound, hBnd), (`hnone, hNone), (`halign_atom, hAl), (`hdec, hDec)]

    let finishFast (contGoal : MVarId) : MetaM MVarId :=
      finishStepCont contGoal baseExpr curOff (normPcAndRegs := true) (reassocPre := false)

    let evalEa (baseReg imm : Expr) : MetaM (Expr × (Expr → MetaM Expr)) := do
      let rawBase := mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg
      canonAddr64Fast (← mkAppM ``HAdd.hAdd #[rawBase, imm]) rawBase (← readReg64FastKp rbExpr baseReg) imm

    let isLdpQ := instC.isAppOfArity ``Arm64.Instr.ldpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStpQ := instC.isAppOfArity ``Arm64.Instr.stpSimd 4 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 3).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdpQ || isStpQ then
      let (vt1, vt2, am) := (instC.getArg! 1, instC.getArg! 2, (instC.getArg! 3).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let (ea1, mkHa1) ← evalEa baseReg imm
      let (ea2, _) ← canonAddr64Fast (← mkAppM ``HAdd.hAdd #[ea1, mkBv64OfNat 16]) ea1 ea1 (mkBv64OfNat 16)
      let mut hit1? : Option (Nat × Expr × Expr) := none
      let mut hit2? : Option (Nat × Expr × Expr) := none
      for i in [0 : atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := (getExprAt atoms i).cleanupAnnotations
          if a.isAppOfArity ``AtomSep.ptsTo 3 && (a.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
            let (pAddr, pDq) := (a.getArg! 0, a.getArg! 1)
            if hit1?.isNone && (!isStpQ || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) &&
               (← sameAddr64Fast pAddr ea1) then hit1? := some (i, pAddr, pDq)
            else if hit2?.isNone && (!isStpQ || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) &&
               (← sameAddr64Fast pAddr ea2) then hit2? := some (i, pAddr, pDq)
      if let (some (idx1, a1, dq1), some (idx2, a2, dq2)) := (hit1?, hit2?) then
        if idx1 != idx2 && (dq1 == dq2 || (← withReducible (isDefEq dq1 dq2))) then
          let some extraArgs ← mkAtomSideArgs? | return none
          let hSp ← fastProveSpAlignKp instExpr baseReg rbExpr
          let ha1 ← mkHa1 a1
          let (_, mkHa2) ← canonAddr64Fast (← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]) a1 a1 (mkBv64OfNat 16)
          let ha2 ← mkHa2 a2
          let arrGoal ← rearrangeKpFast mvarId onExit pcOrig targetPc hPcEq? P post atoms hRight0 (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
          if isLdpQ then
            return some (← finishFast (← applyStepLemma arrGoal ``step_ldpQ128_twoSlots (extraArgs ++ #[(`hsp, hSp), (`ha1, ha1), (`ha2, ha2)])))
          else
            let (_, hw1) ← readVRegFastKp rbExpr vt1; let (_, hw2) ← readVRegFastKp rbExpr vt2
            return some (← finishFast (← applyStepLemma arrGoal ``step_stpQ128_twoSlots (extraArgs ++ #[(`hsp, hSp), (`ha1, ha1), (`ha2, ha2), (`hw1, hw1), (`hw2, hw2)])))
      if isStpQ then
        if let (some (idx1, a1), some (idx2, a2)) :=
            (← findUninitSlotFast? atoms regsIdx ctxIdxs0 ea1 16, ← findUninitSlotFast? atoms regsIdx ctxIdxs0 ea2 16) then
          if idx1 != idx2 then
            let some extraArgs ← mkAtomSideArgs? | return none
            let hSp ← fastProveSpAlignKp instExpr baseReg rbExpr; let ha1 ← mkHa1 a1
            let (_, mkHa2) ← canonAddr64Fast (← mkAppM ``HAdd.hAdd #[a1, mkBv64OfNat 16]) a1 a1 (mkBv64OfNat 16)
            let ha2 ← mkHa2 a2; let (_, hw1) ← readVRegFastKp rbExpr vt1; let (_, hw2) ← readVRegFastKp rbExpr vt2
            let arrGoal ← rearrangeKpFast mvarId onExit pcOrig targetPc hPcEq? P post atoms hRight0 (ctxIdxs0 ++ #[regsIdx, idx1, idx2])
            return some (← finishFast (← applyStepLemma arrGoal ``step_stpQ128_twoUninit (extraArgs ++ #[(`hsp, hSp), (`ha1, ha1), (`ha2, ha2), (`hw1, hw1), (`hw2, hw2)])))

    let isLdrQ := instC.isAppOfArity ``Arm64.Instr.ldrSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStrQFull := instC.isAppOfArity ``Arm64.Instr.strSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdrQ || isStrQFull then
      let (vt, am) := (instC.getArg! 1, (instC.getArg! 2).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let (ea, mkHAddr) ← evalEa baseReg imm
      let mut ptsHit? : Option (Nat × Expr × Expr) := none
      for i in [0 : atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          let a := (getExprAt atoms i).cleanupAnnotations
          if a.isAppOfArity ``AtomSep.ptsTo 3 && (a.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
            let (pAddr, pDq, oldVal) := (a.getArg! 0, a.getArg! 1, (a.getArg! 2).cleanupAnnotations.getArg! 0)
            if (!isStrQFull || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) && (← sameAddr64Fast pAddr ea) then
              ptsHit? := some (i, pAddr, oldVal); break
      if let some (ptsIdx, pAddr, oldVal) := ptsHit? then
        let some extraArgs ← mkAtomSideArgs? | return none
        let hSp ← fastProveSpAlignKp instExpr baseReg rbExpr; let hAddr ← mkHAddr pAddr
        let arrGoal ← rearrangeKpFast mvarId onExit pcOrig targetPc hPcEq? P post atoms hRight0 (ctxIdxs0 ++ #[regsIdx, ptsIdx])
        if isLdrQ then
          let hAd := mkAppN (mkConst ``evalMemReadAddr_ldrQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, hAddr]
          let hFin := mkAppN (mkConst ``evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, vt, baseReg, imm, rbExpr, oldVal]
          return some (← finishFast (← applyStepLemma arrGoal ``AtomSep.step_atom_memRead_noReloc
            (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``AtomSep.length_leBytes128) oldVal), (`hfin, hFin)])))
        else
          let (vtVal, hVal) ← readVRegFastKp rbExpr vt
          let hEval := mkAppN (mkConst ``evalMemWrite_strQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, vtVal, hAddr, hVal]
          return some (← finishFast (← applyStepLemma arrGoal ``AtomSep.step_atom_memWrite_ptsTo_noReloc
            (extraArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, mkApp2 (mkConst ``leBytes128_len_eq) oldVal vtVal)])))

    if instC.isAppOfArity ``Arm64.Instr.strSimd 3 then
      let am := (instC.getArg! 2).cleanupAnnotations
      let (isOff, isUnsc) := (am.isAppOfArity ``Arm64.AddrMode.Offset 2, am.isAppOfArity ``Arm64.AddrMode.UnscaledOffset 2)
      let sz := (instC.getArg! 0).cleanupAnnotations
      let (isQ, isD) := (sz.isConstOf ``Arm64.SimdMemSize.Q128, sz.isConstOf ``Arm64.SimdMemSize.D64 && isOff)
      if (isOff || isUnsc) && (isQ || isD) then
        let (vt, baseReg, imm) := (instC.getArg! 1, am.getArg! 0, am.getArg! 1)
        let (ea, mkHAddr) ← evalEa baseReg imm
        if let some (uIdx, pAddr) ← findUninitSlotFast? atoms regsIdx ctxIdxs0 ea (if isQ then 16 else 8) then
          let some extraArgs ← mkAtomSideArgs? | return none
          let hSp ← fastProveSpAlignKp instExpr baseReg rbExpr; let hAddr ← mkHAddr pAddr; let (_, hVal) ← readVRegFastKp rbExpr vt
          let arrGoal ← rearrangeKpFast mvarId onExit pcOrig targetPc hPcEq? P post atoms hRight0 (ctxIdxs0 ++ #[regsIdx, uIdx])
          let lem := if isUnsc then ``step_sturQ128_uninit else if isQ then ``step_strQ128_uninit else ``step_strD64_uninit
          return some (← finishFast (← applyStepLemma arrGoal lem (extraArgs ++ #[(`hsp, hSp), (`haddr, hAddr), (`hval, hVal)])))

    if instC.isAppOfArity ``Arm64.Instr.str 3 &&
       (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.MemWidth.X64 &&
       (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2 then
      let (rt, am) := (instC.getArg! 1, (instC.getArg! 2).cleanupAnnotations)
      let (baseReg, imm) := (am.getArg! 0, am.getArg! 1)
      let (ea, mkHAddr) ← evalEa baseReg imm
      if let some (uIdx, pAddr) ← findUninitSlotFast? atoms regsIdx ctxIdxs0 ea 8 then
        let some extraArgs ← mkAtomSideArgs? | return none
        let hSp ← fastProveSpAlignKp instExpr baseReg rbExpr; let hAddr ← mkHAddr pAddr
        let rawRt := mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr rt; let rtVal ← readReg64FastKp rbExpr rt
        let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type rtVal) (← mkEq rawRt rtVal)
        let arrGoal ← rearrangeKpFast mvarId onExit pcOrig targetPc hPcEq? P post atoms hRight0 (ctxIdxs0 ++ #[regsIdx, uIdx])
        return some (← finishFast (← applyStepLemma arrGoal ``step_strX64_uninit (extraArgs ++ #[(`hsp, hSp), (`haddr, hAddr), (`hval, hVal)])))

    return none

/-- `O(log N)` `ADRP + ADD :lo12:` 2-word relocation stepper via `WordTree`. -/
meta def tryStepKpAdrpAddWordTree? (mvarId : MVarId) (c : CachedAtomFacts) : MetaM (Option MVarId) :=
  mvarId.withContext do
    let some (treeE, hChk, wLits) := c.wordTree? | return none
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 || curOff + 8 > c.atomLen then return none
    let kWord := curOff / 4
    if kWord + 1 ≥ wLits.size then return none
    let (atoms, hRight0) := reassocToRightKpS P
    let some (atomExpr, _, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx atoms plExpr atomIdExpr none catch _ => Pure.pure none) | return none
    if c.atomExpr != atomExpr then return none
    let relocsExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomExpr
    let relocW ← whnf (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt) relocsExpr (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.some 2 do return none
    let rKind ← whnf (mkApp (mkConst ``AtomSep.ObjLink.RelocSite.kind) (relocW.getArg! 1))
    unless rKind.isConstOf ``Arm64.Obj.RelocKind.adrpHi21 do return none
    let (w0Lit, w1Lit) := (wLits[kWord]!, wLits[kWord + 1]!)
    let fastExpr := mkApp4 (mkConst ``fastRelaxableAdrpAddAtKp) relocsExpr (mkNatLit curOff) w0Lit w1Lit
    let fastW ← whnf fastExpr
    unless fastW.isAppOfArity ``Option.some 2 do return none
    let hRes ← mkExpectedTypeHint (← mkEqRefl fastW) (← mkEq fastExpr fastW)
    let some hLeLit ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 8), mkNatLit c.atomLen]) | return none
    let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 8)]) c.hAtomLenSymm, hLeLit]
    let hOff0 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
      (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
    let hOff1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit (curOff + 4)))
      (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, ← mkAppM ``HAdd.hAdd #[mkNatLit kWord, mkNatLit 1]]) (mkNatLit (curOff + 4)))
    let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
    let hW0 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty w0Lit)
      (← mkEq (mkApp2 (mkConst ``WordTree.lookup) treeE (mkNatLit kWord)) w0Lit)
    let hW1 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty w1Lit)
      (← mkEq (mkApp2 (mkConst ``WordTree.lookup) treeE (← mkAppM ``HAdd.hAdd #[mkNatLit kWord, mkNatLit 1])) w1Lit)
    let hPair := mkAppN (mkConst ``relaxableAdrpAddAt_of_checkWordTree)
      #[atomExpr, treeE, mkNatLit kWord, mkNatLit curOff, w0Lit, w1Lit, fastW, hChk, hOff0, hOff1, hBnd, hW0, hW1, hRes]
    let (regsIdx, _) ← findRegsOwnInAtoms atoms ctxIdxs0
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let arrGoal ← rearrangeKpFast mvarId onExit pcOrig targetPc hPcEq? P post atoms hRight0 (ctxIdxs0 ++ #[regsIdx])
    let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_adrpAdd
      #[(`hctx, hCode0), (`hpair, hPair), (`halign_atom, c.hAlignAtom)]
    return some (← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true))

/-- `O(log N)` pure AdvSIMD/FP/GPR stepper via `WordTree` + `rearrangeKpFast`. -/
meta def tryStepKpPureWordTree? (mvarId : MVarId) (c : CachedAtomFacts) : MetaM (Option MVarId) :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 || curOff + 4 > c.atomLen then return none
    let (atoms, hRight0) := reassocToRightKpS P
    let some (atomExpr, _, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx atoms plExpr atomIdExpr none catch _ => Pure.pure none) | return none
    if c.atomExpr != atomExpr then return none
    let relocW ← whnf (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let some (treeE, hChk, wLits) := c.wordTree? | return none
    let kWord := curOff / 4
    if kWord ≥ wLits.size then return none
    let wLit := wLits[kWord]!
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms atoms ctxIdxs0
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr)
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let hEval ← match ← evalFastNtt768Simd? targetPc instExpr rbExpr with
      | some h => Pure.pure h
      | none =>
        let evalRaw := mkApp3 (mkConst ``AtomSep.evalPureInstr?) targetPc instExpr rbExpr
        let evalW ← whnf evalRaw
        unless evalW.isAppOfArity ``Option.some 2 do return none
        mkExpectedTypeHint (← mkEqRefl evalW) (← mkEq evalRaw evalW)
    let some hLeLit ← mkCheckedDecideProof? (← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen]) | return none
    let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
    let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
      (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
    let some hDecLit ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) wLit)
      (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
    let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
      (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
    let hLookup ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
      (← mkEq (mkApp2 (mkConst ``WordTree.lookup) treeE (mkNatLit kWord)) wLit)
    let hDec := mkAppN (mkConst ``decode_of_checkWordTree)
      #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, hChk, hMul4, hBnd, hLookup, hDecLit]
    let arrGoal ← rearrangeKpFast mvarId onExit pcOrig targetPc hPcEq? P post atoms hRight0 (ctxIdxs0 ++ #[regsIdx])
    let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc
      #[(`hctx, hCode0), (`hoff_align, hOffAlign), (`hoff_bound, hBnd),
        (`halign_atom, c.hAlignAtom), (`hdec, hDec), (`heval, hEval)]
    return some (← finishStepCont contGoal baseExpr curOff (normPcAndRegs := true))

meta def stepSingleKpSubInstr (mvarId : MVarId) (cached? : Option CachedAtomFacts) : MetaM MVarId := do
  let mvarId ← normGoalRegsInPlace mvarId (etaBareFVar := false)
  let saved0 ← saveState
  try
    if let some g' ← tryStepKpExtraFast? mvarId cached? then return g'
  catch _ => restoreState saved0
  if let some c := cached? then
    let saved1 ← saveState
    try
      if let some g' ← tryStepKpAdrpAddWordTree? mvarId c then return g'
    catch _ => restoreState saved1
    let saved2 ← saveState
    try
      if let some g' ← tryStepKpPureWordTree? mvarId c then return g'
    catch _ => restoreState saved2
  let saved3 ← saveState
  try
    if let some g' ← tryStepNtt768Simd? mvarId cached? then return g'
  catch _ => restoreState saved3
  stepSingleNtt768Instr mvarId cached?

meta def stepSingleKpInstr (mvarId : MVarId) (cached : CachedAtomFacts) : MetaM MVarId :=
  stepSingleKpSubInstr mvarId (some cached)

elab "kp_step" : tactic => withMainContext do
  let g0 ← normGoalRegsInPlace (← getMainGoal) (etaBareFVar := false)
  replaceMainGoal [← withStepperRecDepth (withDeepSliceMode (stepSingleKpInstr g0 (← getKpCachedFacts g0)))]

elab "kp_steps" ppSpace nStx:num : tactic => withMainContext do
  let mut g ← normGoalRegsInPlace (← getMainGoal) (etaBareFVar := false)
  let cached ← getKpCachedFacts g
  for _ in [0 : nStx.getNat] do
    g ← withStepperRecDepth (withDeepSliceMode (stepSingleKpInstr g cached))
  replaceMainGoal [g]

meta def runKpSubChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode)
    (cached? : Option CachedAtomFacts := none) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do throwError "kp_sub_steps: expected `Reaches` goal"
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let mPcNext ← mkFreshExprMVar bv64Type
    let mPNext ← mkFreshExprMVar (mkConst ``AtomSep.SepProp)
    let midPost := Expr.lam `pc' bv64Type
      (mkApp2 (mkConst ``AtomSep.sepConj)
        (mkApp (mkConst ``AtomSep.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext))
        mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
    let savedBeforeChunk ← saveState
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0; let mut reachedStop := false; let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true; break
      let savedStep ← saveState
      try subGoal ← stepSingleKpSubInstr subGoal cached?; stepsDone := stepsDone + 1
      catch err => restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then restoreState savedBeforeChunk; return (curGoal, 0, false, lastErr?)
    subGoal ← subGoal.withContext do
      let gTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      if gTy.isAppOfArity ``AtomSep.Reaches 4 then
        let (onEx, pcE0, pE0, postE0) := (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3)
        let (rAtoms, hToR) := reassocToRightKpS pE0
        let pERight := mkSepChainKpS rAtoms
        if pERight != pE0 then
          let mR ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onEx pcE0 pERight postE0)
          subGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.mono_pre) #[onEx, pcE0, pE0, pERight, postE0, hToR, mR])
          return mR.mvarId!
      return subGoal
    subGoal ← normGoalRegsInPlace subGoal (etaBareFVar := false)
    if let some stopOff := stopOff? then
      if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true
    let some (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "kp_sub_steps: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
      Pure.pure (some (← instantiateMVars pcE, ← instantiateMVars pE))
      | throwError "kp_sub_steps: unreachable"
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk (← instantiateMVars rawChunkTy) cutBody .default) (← instantiateMVars mChunk))
    return (← latchGoalRegsIfNeeded mNext.mvarId! latchMode, stepsDone, reachedStop, lastErr?)

syntax (name := kpSubStepsTac)
  "kp_sub_steps" (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic kpSubStepsTac]
meta def evalKpSubSteps : Tactic := fun stx => withRef stx <| withMainContext do
  let stopOff? ← match stx with
    | `(tactic| kp_sub_steps to $off:num) => Pure.pure (some off.getNat)
    | `(tactic| kp_sub_steps) => Pure.pure none
    | _ => throwUnsupportedSyntax
  let mvarId0 ← getMainGoal
  let g' ← withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let cached? ← getKpSubCachedFacts? curGoal
    let some initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1) | throwError "kp_sub_steps: bad PC"
      Pure.pure (some (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId))
      | throwError "kp_sub_steps: unreachable"
    let mut chunksDone := 0; let mut totalSteps := 0; let mut lastErr? : Option Exception := none
    while chunksDone < 256 do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then break
      let stillOnAtom ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        if gTy.isAppOfArity ``AtomSep.Reaches 4 then Pure.pure (← parseAtomPc? (gTy.getArg! 1)).isSome else Pure.pure false
      if !stillOnAtom && totalSteps > 0 then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ← runKpSubChunkCut curGoal initBaseExpr stopOff? 64 .auto cached?
      curGoal := nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk; chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < 64 then break
    if let some stopOff := stopOff? then
      unless (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) do
        if let some err := lastErr? then throwError "kp_sub_steps: stopped early before {stopOff}: {err.toMessageData}"
        throwError "kp_sub_steps: stopped after {totalSteps} steps before {stopOff}"
    return curGoal
  replaceMainGoal [g']

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
