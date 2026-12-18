/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdMem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
import LibsignalBinary.Proofs.Crypto.MlKem.AutoDotEngine
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Unified Kyber-1024 NEON Dot Products (`Ntt1024Dot`)

Unified `AutoDotEngine` proofs for all 5 Kyber-1024 NEON dot-product loops:
`dot_enc_u_v16_v18_ok`, `kyber_decaps_dot_u_full_ok`, `kyber_encaps_dot_v_ok`,
`kyber_decaps_dot_v_ok`, and `kyber_decaps_dot_stu_ok` (`LibsignalBinary`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot

private meta def evalDotNat? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  match ec with
  | .lit (.natVal n) => some n
  | _ =>
    if ec.isAppOfArity ``OfNat.ofNat 3 then
      match (ec.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none

private meta def evalDotBv32? (e : Lean.Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    if evalDotNat? (ec.getArg! 0) == some 32 then evalDotNat? (ec.getArg! 1) else none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then
    evalDotNat? (ec.getArg! 1)
  else none

private meta def mkDotWord32FromTreeProof (atomExpr treeConst treeOkConst : Lean.Expr)
    (nWords : Nat) (offExpr wExpr : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let bv32Ty := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)
  let optBv32 := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) bv32Ty
  let modExpr ← Lean.Meta.mkAppM ``HMod.hMod #[offExpr, Lean.mkNatLit 4]
  let hAlign ← Lean.Meta.mkExpectedTypeHint
    (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0))
    (← Lean.Meta.mkEq modExpr (Lean.mkNatLit 0))
  let divExpr ← Lean.Meta.mkAppM ``HDiv.hDiv #[offExpr, Lean.mkNatLit 4]
  let lkpExpr := Lean.mkApp2 (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst divExpr
  let someW := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) bv32Ty wExpr
  let hLookup ← Lean.Meta.mkExpectedTypeHint
    (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optBv32 someW)
    (← Lean.Meta.mkEq lkpExpr someW)
  return Lean.mkAppN (Lean.mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw)
    #[atomExpr, treeConst, Lean.mkNatLit nWords, offExpr, wExpr, treeOkConst, hAlign, hLookup]

private meta partial def rewriteDotProof (atomNm : Lean.Name) (atomExpr : Lean.Expr)
    (wtInfo? : Option (Lean.Expr × Lean.Expr × Nat)) (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (eqTy, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``AsmCore.word32OfBytesLE 2 then
          if let some (treeConst, treeOkConst, nWords) := wtInfo? then
            let bsArg := (lhsC.getArg! 0).cleanupAnnotations
            let offExpr := lhsC.getArg! 1
            if bsArg.isAppOfArity ``AtomSep.ObjLink.CodeAtom.bytes 1 &&
               (bsArg.getArg! 0).cleanupAnnotations.isConstOf atomNm then
              if let some offVal := evalDotNat? offExpr then
                if offVal % 4 == 0 && offVal / 4 < nWords then
                  return ← mkDotWord32FromTreeProof atomExpr treeConst treeOkConst nWords offExpr rhs
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some wNat := evalDotBv32? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof wNat.toUInt32 wArg instExpr then
                return prf
        else if eqTy.cleanupAnnotations.isConstOf ``AtomSep.MachineRegs then
          if !lhs.hasLooseBVars && !rhs.hasLooseBVars then
            if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastWriteRbEq? lhs rhs then
              return prf
    match e with
    | .app f a =>
      let f' ← rewriteDotProof atomNm atomExpr wtInfo? f
      let a' ← rewriteDotProof atomNm atomExpr wtInfo? a
      return e.updateApp! f' a'
    | .lam _ t b _ =>
      let b' ← rewriteDotProof atomNm atomExpr wtInfo? b
      return e.updateLambdaE! t b'
    | .letE _ t v b _ =>
      let v' ← rewriteDotProof atomNm atomExpr wtInfo? v
      let b' ← rewriteDotProof atomNm atomExpr wtInfo? b
      return e.updateLetE! t v' b'
    | .mdata _ b =>
      let b' ← rewriteDotProof atomNm atomExpr wtInfo? b
      return e.updateMData! b'
    | _ => return e

local syntax (name := dotNttSegTac)
  "dot_ntt_seg " ident ppSpace ident ppSpace ident ppSpace ident " to " num : tactic

@[local tactic dotNttSegTac]
private meta def elabDotNttSeg : Lean.Elab.Tactic.Tactic
  | `(tactic| dot_ntt_seg $atomId:ident $lenId:ident $norelId:ident $alignId:ident to $stopTok:num) => do
    let atomNm ← Lean.resolveGlobalConstNoOverload atomId
    let atomExpr := Lean.mkConst atomNm
    let wtInfo? ← Lean.withExporting (isExporting := false) do
      if let some (wtAtomNm, _, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomExpr then
        let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomExpr tExpr nWords
        pure (some (Lean.mkConst defNm, Lean.mkConst okNm, nWords))
      else pure none
    let g ← Lean.Elab.Tactic.getMainGoal
    let mSeg ← g.withContext do
      Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
    Lean.Elab.Tactic.setGoals [mSeg.mvarId!]
    Lean.Elab.Tactic.evalTactic (← `(tactic| sym_ntt_seg $atomId $lenId $norelId $alignId to $stopTok))
    let remaining ← Lean.Elab.Tactic.getGoals
    g.withContext do
      let prf ← Lean.instantiateMVars mSeg
      let prfFast ← (rewriteDotProof atomNm atomExpr wtInfo? prf).run
      g.assign prfFast
    Lean.Elab.Tactic.setGoals remaining
  | _ => Lean.Elab.throwUnsupportedSyntax

public section

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsToUninit subPState
  sepConj_elim_right bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly polyAdd polyNttMul neonPolyNttMul16 vecDotNtt bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len zetaAtom subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes polyVec128_polyAdd16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  SubLink reaches_enter_named_subAtom reaches_exit_named_subAtom
  ptsTo_polyQ0_slots ptsTo_polyQ1_slots ptsTo_polyQ2_slots ptsTo_polyQ3_slots
  ptsTo_poly32_slots ptsTo_poly32_slots_tail ptsTo_fold_poly32_tail
  ptsTo_spill13_slots ptsTo_fold_spill13_slots
  ptsTo_zetaQ0_slots ptsTo_zetaQ1_slots ptsTo_zetaQ2_slots ptsTo_zetaQ3_slots finish_mul_q
  nttMulPair_step nttMulPair_swap_step
  polyQ0Bytes_eq polyQ1Bytes_eq polyQ2Bytes_eq polyQ3Bytes_eq
  poly32Bytes_add_eq spill13Bytes_add_eq neonDot4Poly16
  HybridAccRegs HybridZeroRegs HybridSimdPres HybridAccRegs.mono
  spill13Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoDotEngine (
  step_dot_mul_4quarters step_dot4_mem_full step_dot4_hybrid_full
)

/-! ## 1. Commutativity & Shared Stepping Macros -/

theorem polyNttMul_comm (f g : Poly) : polyNttMul f g = polyNttMul g f := by
  unfold polyNttMul; apply Array.ext
  · simp
  · intro idx h1 _h2; simp only [Array.getElem_ofFn]
    by_cases hev : (idx % 2 == 0) = true
    · simp only [hev, ↓reduceIte, Nat.mul_comm (f.getD _ 0) (g.getD _ 0)]
    · simp only [Bool.not_eq_true] at hev
      simp only [hev, Bool.false_eq_true, ↓reduceIte, Nat.mul_comm (f.getD _ 0) (g.getD _ 0), Nat.add_comm]

theorem vecDotNtt_comm (k : Nat) (fa fb : Array Poly) : vecDotNtt k fa fb = vecDotNtt k fb fa := by
  unfold vecDotNtt
  have hf : (fun acc j => polyAdd acc (polyNttMul (fa.getD j zeroPoly) (fb.getD j zeroPoly))) =
      (fun acc j => polyAdd acc (polyNttMul (fb.getD j zeroPoly) (fa.getD j zeroPoly))) := by
    funext acc j; rw [polyNttMul_comm]
  rw [hf]

theorem vecDotNtt_4_comm (fa fb : Array Poly) : vecDotNtt 4 fa fb = vecDotNtt 4 fb fa :=
  vecDotNtt_comm 4 fa fb

private theorem hybridSimdPres_trans {rb rb1 rb2 : MachineRegs}
    (h1 : HybridSimdPres rb rb1) (h2 : HybridSimdPres rb1 rb2) : HybridSimdPres rb rb2 := by
  unfold HybridSimdPres at *; mlkem_regs_trans h1 h2

private def qZetaOff : Nat → BitVec 64
  | 0 => 134#64 | 1 => 166#64 | 2 => 198#64 | _ => 230#64

private def qIdxOff : Nat → BitVec 64
  | 0 => 0#64 | 1 => 0x80#64 | 2 => 0x100#64 | _ => 0x180#64

private def checkPrefix : List (BitVec 8) → List (BitVec 8) → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => (x == y) && checkPrefix xs ys

private theorem checkPrefix_eq_take : ∀ (xs target : List (BitVec 8)),
    checkPrefix xs target = true → target = xs.take target.length
  | _, [], _ => by simp
  | [], _ :: _, h => by simp [checkPrefix] at h
  | x :: xs, y :: ys, h => by
    simp only [checkPrefix, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons, List.take_succ_cons, h.1, ← checkPrefix_eq_take xs ys h.2]

private def checkSlices (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := xs.drop (start - pos)
    checkPrefix xs' target && checkSlices xs' start rest

private def SlicesMatch (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatch orig rest

private def slicesSorted (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSorted start rest

private theorem checkSlices_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSorted pos slices = true →
      checkSlices (orig.drop pos) pos slices = true →
      SlicesMatch orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlices, Bool.and_eq_true] at hchk
    have hdrop : (orig.drop pos).drop (start - pos) = orig.drop start := by
      rw [List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h := checkPrefix_eq_take _ _ hchk.1
      rwa [hdrop] at h
    · exact checkSlices_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length) (hl : target.length = len) :
    target = (orig.drop start).take len := hl ▸ hm

local macro "dot_step_q" mulAtom:ident mulLen:ident mulNoRel:ident mulAlign:ident
    zSlots:ident pSlots:ident qEq:ident pairFn:ident c0:num c1:num c2:num c3:num
    segEnd:num : tactic =>
  `(tactic| (
    rw [$zSlots:ident, $pSlots:ident, $pSlots:ident, $pSlots:ident]
    iterate 4 (dot_ntt_seg $mulAtom $mulLen $mulNoRel $mulAlign to $segEnd)
    rw [← $zSlots:ident, ← $pSlots:ident, ← $pSlots:ident]
    refine finish_mul_q ($qEq (PolyVec128 (neonPolyNttMul16 _ _))
      ($pairFn (c := $c0) (by decide) ?_ ?_ _ _) ($pairFn (c := $c1) (by decide) ?_ ?_ _ _)
      ($pairFn (c := $c2) (by decide) ?_ ?_ _ _) ($pairFn (c := $c3) (by decide) ?_ ?_ _ _)) ?_
    any_goals decide +kernel))

local macro "dot_step_q3" mulAtom:ident mulLen:ident mulNoRel:ident mulAlign:ident
    pairFn:ident segEnd:num : tactic =>
  `(tactic| (
    rw [ptsTo_zetaQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots]
    iterate 3 (dot_ntt_seg $mulAtom $mulLen $mulNoRel $mulAlign to 0x0)
    dot_ntt_seg $mulAtom $mulLen $mulNoRel $mulAlign to $segEnd
    rw [← ptsTo_zetaQ3_slots, ← ptsTo_polyQ3_slots, ← ptsTo_polyQ3_slots]
    refine finish_mul_q (polyQ3Bytes_eq (PolyVec128 (neonPolyNttMul16 _ _))
      ($pairFn (c := 12) (by decide) ?_ ?_ _ _) ($pairFn (c := 13) (by decide) ?_ ?_ _ _)
      ($pairFn (c := 14) (by decide) ?_ ?_ _ _) ($pairFn (c := 15) (by decide) ?_ ?_ _ _)) ?_
    any_goals decide +kernel))

local macro "dot_step_4q" pl:ident mulAtom:ident mulLen:ident mulNoRel:ident mulAlign:ident
    pairFn:ident segEnd:num stepWit:term : tactic =>
  `(tactic| (
    · intro plMul r R'' hQ hC
      rcases hQ with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      generalize ($pl).atomAddr zetaAtom.id = zetaBase at h7 hC ⊢
      rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
      cases simd
      simp only [qZetaOff, qIdxOff] at h0 h1 h2 h3 h4 h5 h6 h7 hC ⊢; subst h0 h1 h2 h3 h4 h5 h6 h7
      dot_step_q $mulAtom $mulLen $mulNoRel $mulAlign ptsTo_zetaQ0_slots ptsTo_polyQ0_slots polyQ0Bytes_eq $pairFn 0 1 2 3 0x0
      exact hC _ $stepWit ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro plMul r R'' _ hQ hC
      rcases hQ with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      generalize ($pl).atomAddr zetaAtom.id = zetaBase at h7 hC ⊢
      rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
      cases simd
      simp only [qZetaOff, qIdxOff] at h0 h1 h2 h3 h4 h5 h6 h7 hC ⊢; subst h0 h1 h2 h3 h4 h5 h6 h7
      dot_step_q $mulAtom $mulLen $mulNoRel $mulAlign ptsTo_zetaQ1_slots ptsTo_polyQ1_slots polyQ1Bytes_eq $pairFn 4 5 6 7 0x0
      exact hC _ $stepWit ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro plMul r R'' _ hQ hC
      rcases hQ with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      generalize ($pl).atomAddr zetaAtom.id = zetaBase at h7 hC ⊢
      rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
      cases simd
      simp only [qZetaOff, qIdxOff] at h0 h1 h2 h3 h4 h5 h6 h7 hC ⊢; subst h0 h1 h2 h3 h4 h5 h6 h7
      dot_step_q $mulAtom $mulLen $mulNoRel $mulAlign ptsTo_zetaQ2_slots ptsTo_polyQ2_slots polyQ2Bytes_eq $pairFn 8 9 10 11 0x0
      exact hC _ $stepWit ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro plMul r R'' _ hQ hC
      rcases hQ with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
      generalize ($pl).atomAddr zetaAtom.id = zetaBase at h7 hC ⊢
      rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
      cases simd
      simp only [qZetaOff, qIdxOff] at h0 h1 h2 h3 h4 h5 h6 h7 hC ⊢; subst h0 h1 h2 h3 h4 h5 h6 h7
      dot_step_q3 $mulAtom $mulLen $mulNoRel $mulAlign $pairFn $segEnd
      exact hC _ $stepWit))

local macro "close_hybrid_acc" : tactic =>
  `(tactic| (
    unfold HybridAccRegs; dsimp only
    exact ⟨(polyVec128_polyAdd16 _ _ 13).symm, (polyVec128_polyAdd16 _ _ 14).symm,
      (polyVec128_polyAdd16 _ _ 15).symm, (polyVec128_polyAdd16 _ _ 16).symm,
      (polyVec128_polyAdd16 _ _ 17).symm, (polyVec128_polyAdd16 _ _ 18).symm,
      (polyVec128_polyAdd16 _ _ 19).symm, (polyVec128_polyAdd16 _ _ 20).symm,
      (polyVec128_polyAdd16 _ _ 21).symm, (polyVec128_polyAdd16 _ _ 22).symm,
      (polyVec128_polyAdd16 _ _ 23).symm, (polyVec128_polyAdd16 _ _ 24).symm,
      (polyVec128_polyAdd16 _ _ 25).symm, (polyVec128_polyAdd16 _ _ 26).symm,
      (polyVec128_polyAdd16 _ _ 27).symm, (polyVec128_polyAdd16 _ _ 28).symm,
      (polyVec128_polyAdd16 _ _ 29).symm, (polyVec128_polyAdd16 _ _ 30).symm,
      (polyVec128_polyAdd16 _ _ 31).symm⟩))

local macro "dot_br_back" brAtom:ident backOff:num targetOff:num : tactic =>
  `(tactic| (
    intro plBr _ rbI P hlink hpst hne hcont
    rw [hlink.pc_zero $brAtom]
    have hstep := hlink.pc_sub $brAtom (back := BitVec.ofNat 64 $backOff) (target := BitVec.ofNat 64 $targetOff)
    cases rbI; rename_i simd; cases simd; dsimp only at hpst ⊢; subst hpst
    rcases hne with hm | hm | hm <;> (subst hm; mlkem_step; rw [hstep]; exact hcont)))

local macro "dot_br_exit" brAtom:ident endOff:num : tactic =>
  `(tactic| (
    intro plBr rbI P hlink hpst hcont
    rw [hlink.pc_zero $brAtom]
    have hstep := hlink.pc_step $brAtom (delta := 4#64) (target := BitVec.ofNat 64 $endOff)
    cases rbI; rename_i simd; cases simd; dsimp only at hpst ⊢; subst hpst
    mlkem_step; rw [hstep]
    exact Reaches.mono_pre (sepConj_elim_right _ _) hcont))

/-! ## 2. Sub-Atoms & Postcondition Predicates -/

@[expose] def dotEncUZeroAtom : AtomSep.ObjLink.CodeAtom := subAtom 3000 (slice_atom_bytes% kyberEncapsNeonAtom 0x686c 0x90)
theorem dotEncUZeroAtom_len : dotEncUZeroAtom.bytes.length = 0x90 := by decide +kernel
theorem dotEncUZeroAtom_norel : dotEncUZeroAtom.relocs = [] := rfl
theorem dotEncUZeroAtom_align : Nat.max dotEncUZeroAtom.align 4 % 4 = 0 := rfl

@[expose] def dotEncUMulAtom : AtomSep.ObjLink.CodeAtom := subAtom 3001 (slice_atom_bytes% kyberEncapsNeonAtom 0x68fc 0x130)
theorem dotEncUMulAtom_len : dotEncUMulAtom.bytes.length = 0x130 := by decide +kernel
theorem dotEncUMulAtom_norel : dotEncUMulAtom.relocs = [] := rfl
theorem dotEncUMulAtom_align : Nat.max dotEncUMulAtom.align 4 % 4 = 0 := rfl

@[expose] def dotEncUAddAtom : AtomSep.ObjLink.CodeAtom := subAtom 3002 (slice_atom_bytes% kyberEncapsNeonAtom 0x6a2c 0x188)
theorem dotEncUAddAtom_len : dotEncUAddAtom.bytes.length = 0x188 := by decide +kernel
theorem dotEncUAddAtom_norel : dotEncUAddAtom.relocs = [] := rfl
theorem dotEncUAddAtom_align : Nat.max dotEncUAddAtom.align 4 % 4 = 0 := rfl

@[expose] def dotEncUBrAtom : AtomSep.ObjLink.CodeAtom := subAtom 3003 (slice_atom_bytes% kyberEncapsNeonAtom 0x6bb4 4)

@[expose] def dotDecUZeroAtom : AtomSep.ObjLink.CodeAtom := subAtom 3004 (slice_atom_bytes% kyberDecapsNeonAtom 0xa1dc 0x90)
theorem dotDecUZeroAtom_len : dotDecUZeroAtom.bytes.length = 0x90 := by decide +kernel
theorem dotDecUZeroAtom_norel : dotDecUZeroAtom.relocs = [] := rfl
theorem dotDecUZeroAtom_align : Nat.max dotDecUZeroAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecUMulAtom : AtomSep.ObjLink.CodeAtom := subAtom 3005 (slice_atom_bytes% kyberDecapsNeonAtom 0xa26c 0x130)
theorem dotDecUMulAtom_len : dotDecUMulAtom.bytes.length = 0x130 := by decide +kernel
theorem dotDecUMulAtom_norel : dotDecUMulAtom.relocs = [] := rfl
theorem dotDecUMulAtom_align : Nat.max dotDecUMulAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecUAddAtom : AtomSep.ObjLink.CodeAtom := subAtom 3006 (slice_atom_bytes% kyberDecapsNeonAtom 0xa39c 0x188)
theorem dotDecUAddAtom_len : dotDecUAddAtom.bytes.length = 0x188 := by decide +kernel
theorem dotDecUAddAtom_norel : dotDecUAddAtom.relocs = [] := rfl
theorem dotDecUAddAtom_align : Nat.max dotDecUAddAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecUBrAtom : AtomSep.ObjLink.CodeAtom := subAtom 3007 (slice_atom_bytes% kyberDecapsNeonAtom 0xa524 4)

@[expose] def dotEncVZeroAtom : AtomSep.ObjLink.CodeAtom := subAtom 3010 (slice_atom_bytes% kyberEncapsNeonAtom 0x8c4c 0x8c)
theorem dotEncVZeroAtom_len : dotEncVZeroAtom.bytes.length = 0x8c := by decide +kernel
theorem dotEncVZeroAtom_norel : dotEncVZeroAtom.relocs = [] := rfl
theorem dotEncVZeroAtom_align : Nat.max dotEncVZeroAtom.align 4 % 4 = 0 := rfl

@[expose] def dotEncVMulAtom : AtomSep.ObjLink.CodeAtom := subAtom 3011 (slice_atom_bytes% kyberEncapsNeonAtom 0x8cd8 0x12c)
theorem dotEncVMulAtom_len : dotEncVMulAtom.bytes.length = 0x12c := by decide +kernel
theorem dotEncVMulAtom_norel : dotEncVMulAtom.relocs = [] := rfl
theorem dotEncVMulAtom_align : Nat.max dotEncVMulAtom.align 4 % 4 = 0 := rfl

@[expose] def dotEncVAddAtom : AtomSep.ObjLink.CodeAtom := subAtom 3012 (slice_atom_bytes% kyberEncapsNeonAtom 0x8e04 0x1f4)
theorem dotEncVAddAtom_len : dotEncVAddAtom.bytes.length = 0x1f4 := by decide +kernel
theorem dotEncVAddAtom_norel : dotEncVAddAtom.relocs = [] := rfl
theorem dotEncVAddAtom_align : Nat.max dotEncVAddAtom.align 4 % 4 = 0 := rfl

@[expose] def dotEncVBrAtom : AtomSep.ObjLink.CodeAtom := subAtom 3013 (slice_atom_bytes% kyberEncapsNeonAtom 0x8ff8 4)

@[expose] def dotDecStuZeroAtom : AtomSep.ObjLink.CodeAtom := subAtom 3014 (slice_atom_bytes% kyberDecapsNeonAtom 0x1abc 0x8c)
theorem dotDecStuZeroAtom_len : dotDecStuZeroAtom.bytes.length = 0x8c := by decide +kernel
theorem dotDecStuZeroAtom_norel : dotDecStuZeroAtom.relocs = [] := rfl
theorem dotDecStuZeroAtom_align : Nat.max dotDecStuZeroAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecStuMulAtom : AtomSep.ObjLink.CodeAtom := subAtom 3015 (slice_atom_bytes% kyberDecapsNeonAtom 0x1b48 0x12c)
theorem dotDecStuMulAtom_len : dotDecStuMulAtom.bytes.length = 0x12c := by decide +kernel
theorem dotDecStuMulAtom_norel : dotDecStuMulAtom.relocs = [] := rfl
theorem dotDecStuMulAtom_align : Nat.max dotDecStuMulAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecStuAddAtom : AtomSep.ObjLink.CodeAtom := subAtom 3016 (slice_atom_bytes% kyberDecapsNeonAtom 0x1c74 0x1f4)
theorem dotDecStuAddAtom_len : dotDecStuAddAtom.bytes.length = 0x1f4 := by decide +kernel
theorem dotDecStuAddAtom_norel : dotDecStuAddAtom.relocs = [] := rfl
theorem dotDecStuAddAtom_align : Nat.max dotDecStuAddAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecStuBrAtom : AtomSep.ObjLink.CodeAtom := subAtom 3017 (slice_atom_bytes% kyberDecapsNeonAtom 0x1e68 4)

@[expose] def dotDecVZeroAtom : AtomSep.ObjLink.CodeAtom := subAtom 3018 (slice_atom_bytes% kyberDecapsNeonAtom 0xc5a8 0x8c)
theorem dotDecVZeroAtom_len : dotDecVZeroAtom.bytes.length = 0x8c := by decide +kernel
theorem dotDecVZeroAtom_norel : dotDecVZeroAtom.relocs = [] := rfl
theorem dotDecVZeroAtom_align : Nat.max dotDecVZeroAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecVMulAtom : AtomSep.ObjLink.CodeAtom := subAtom 3019 (slice_atom_bytes% kyberDecapsNeonAtom 0xc634 0x12c)
theorem dotDecVMulAtom_len : dotDecVMulAtom.bytes.length = 0x12c := by decide +kernel
theorem dotDecVMulAtom_norel : dotDecVMulAtom.relocs = [] := rfl
theorem dotDecVMulAtom_align : Nat.max dotDecVMulAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecVAddAtom : AtomSep.ObjLink.CodeAtom := subAtom 3020 (slice_atom_bytes% kyberDecapsNeonAtom 0xc760 0x1f4)
theorem dotDecVAddAtom_len : dotDecVAddAtom.bytes.length = 0x1f4 := by decide +kernel
theorem dotDecVAddAtom_norel : dotDecVAddAtom.relocs = [] := rfl
theorem dotDecVAddAtom_align : Nat.max dotDecVAddAtom.align 4 % 4 = 0 := rfl

@[expose] def dotDecVBrAtom : AtomSep.ObjLink.CodeAtom := subAtom 3021 (slice_atom_bytes% kyberDecapsNeonAtom 0xc954 4)

private theorem hEncSlices : SlicesMatch kyberEncapsNeonAtom.bytes
    [(0x686c, dotEncUZeroAtom.bytes), (0x68fc, dotEncUMulAtom.bytes),
     (0x6a2c, dotEncUAddAtom.bytes), (0x6bb4, dotEncUBrAtom.bytes),
     (0x8c4c, dotEncVZeroAtom.bytes), (0x8cd8, dotEncVMulAtom.bytes),
     (0x8e04, dotEncVAddAtom.bytes), (0x8ff8, dotEncVBrAtom.bytes)] :=
  checkSlices_sound kyberEncapsNeonAtom.bytes 0 _ (by decide) (by decide +kernel)

private theorem hDecSlices : SlicesMatch kyberDecapsNeonAtom.bytes
    [(0x1abc, dotDecStuZeroAtom.bytes), (0x1b48, dotDecStuMulAtom.bytes),
     (0x1c74, dotDecStuAddAtom.bytes), (0x1e68, dotDecStuBrAtom.bytes),
     (0xa1dc, dotDecUZeroAtom.bytes), (0xa26c, dotDecUMulAtom.bytes),
     (0xa39c, dotDecUAddAtom.bytes), (0xa524, dotDecUBrAtom.bytes),
     (0xc5a8, dotDecVZeroAtom.bytes), (0xc634, dotDecVMulAtom.bytes),
     (0xc760, dotDecVAddAtom.bytes), (0xc954, dotDecVBrAtom.bytes)] :=
  checkSlices_sound kyberDecapsNeonAtom.bytes 0 _ (by decide) (by decide +kernel)

private theorem dotEncUZeroAtom_bs : dotEncUZeroAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x686c).take 0x90 := slice_eq_of_len hEncSlices.1 dotEncUZeroAtom_len
private theorem dotEncUMulAtom_bs : dotEncUMulAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x68fc).take 0x130 := slice_eq_of_len hEncSlices.2.1 dotEncUMulAtom_len
private theorem dotEncUAddAtom_bs : dotEncUAddAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x6a2c).take 0x188 := slice_eq_of_len hEncSlices.2.2.1 dotEncUAddAtom_len
private theorem dotEncUBrAtom_bs : dotEncUBrAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x6bb4).take 4 := slice_eq_of_len hEncSlices.2.2.2.1 rfl
private theorem dotEncVZeroAtom_bs : dotEncVZeroAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x8c4c).take 0x8c := slice_eq_of_len hEncSlices.2.2.2.2.1 dotEncVZeroAtom_len
private theorem dotEncVMulAtom_bs : dotEncVMulAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x8cd8).take 0x12c := slice_eq_of_len hEncSlices.2.2.2.2.2.1 dotEncVMulAtom_len
private theorem dotEncVAddAtom_bs : dotEncVAddAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x8e04).take 0x1f4 := slice_eq_of_len hEncSlices.2.2.2.2.2.2.1 dotEncVAddAtom_len
private theorem dotEncVBrAtom_bs : dotEncVBrAtom.bytes = (kyberEncapsNeonAtom.bytes.drop 0x8ff8).take 4 := slice_eq_of_len hEncSlices.2.2.2.2.2.2.2.1 rfl

private theorem dotDecStuZeroAtom_bs : dotDecStuZeroAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x1abc).take 0x8c := slice_eq_of_len hDecSlices.1 dotDecStuZeroAtom_len
private theorem dotDecStuMulAtom_bs : dotDecStuMulAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x1b48).take 0x12c := slice_eq_of_len hDecSlices.2.1 dotDecStuMulAtom_len
private theorem dotDecStuAddAtom_bs : dotDecStuAddAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x1c74).take 0x1f4 := slice_eq_of_len hDecSlices.2.2.1 dotDecStuAddAtom_len
private theorem dotDecStuBrAtom_bs : dotDecStuBrAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0x1e68).take 4 := slice_eq_of_len hDecSlices.2.2.2.1 rfl
private theorem dotDecUZeroAtom_bs : dotDecUZeroAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xa1dc).take 0x90 := slice_eq_of_len hDecSlices.2.2.2.2.1 dotDecUZeroAtom_len
private theorem dotDecUMulAtom_bs : dotDecUMulAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xa26c).take 0x130 := slice_eq_of_len hDecSlices.2.2.2.2.2.1 dotDecUMulAtom_len
private theorem dotDecUAddAtom_bs : dotDecUAddAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xa39c).take 0x188 := slice_eq_of_len hDecSlices.2.2.2.2.2.2.1 dotDecUAddAtom_len
private theorem dotDecUBrAtom_bs : dotDecUBrAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xa524).take 4 := slice_eq_of_len hDecSlices.2.2.2.2.2.2.2.1 rfl
private theorem dotDecVZeroAtom_bs : dotDecVZeroAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xc5a8).take 0x8c := slice_eq_of_len hDecSlices.2.2.2.2.2.2.2.2.1 dotDecVZeroAtom_len
private theorem dotDecVMulAtom_bs : dotDecVMulAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xc634).take 0x12c := slice_eq_of_len hDecSlices.2.2.2.2.2.2.2.2.2.1 dotDecVMulAtom_len
private theorem dotDecVAddAtom_bs : dotDecVAddAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xc760).take 0x1f4 := slice_eq_of_len hDecSlices.2.2.2.2.2.2.2.2.2.2.1 dotDecVAddAtom_len
private theorem dotDecVBrAtom_bs : dotDecVBrAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xc954).take 4 := slice_eq_of_len hDecSlices.2.2.2.2.2.2.2.2.2.2.2.1 rfl

@[expose] def DotEncUPost (rb : MachineRegs) (bEnd mEnd : BitVec 64) (rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x9 = bEnd ∧
  rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
  rb'.x25 = mEnd ∧ rb'.x26 = rb.x26 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.simd.v0 = rb.simd.v0 ∧
  rb'.simd.v8 = rb.simd.v8 ∧ rb'.simd.v9 = rb.simd.v9 ∧ rb'.simd.v10 = rb.simd.v10 ∧
  rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v12 = rb.simd.v12 ∧ rb'.simd.v13 = rb.simd.v13 ∧
  rb'.simd.v14 = rb.simd.v14 ∧ rb'.simd.v15 = rb.simd.v15 ∧
  rb'.simd.v22 = rb.simd.v22 ∧ rb'.simd.v23 = rb.simd.v23 ∧ rb'.simd.v24 = rb.simd.v24 ∧
  rb'.simd.v25 = rb.simd.v25 ∧ rb'.simd.v26 = rb.simd.v26 ∧ rb'.simd.v27 = rb.simd.v27 ∧
  rb'.simd.v28 = rb.simd.v28 ∧ rb'.simd.v29 = rb.simd.v29 ∧ rb'.simd.v30 = rb.simd.v30 ∧
  rb'.simd.v31 = rb.simd.v31

theorem DotEncUPost.trans {rb rb1 rb2 : MachineRegs} {b1 m1 b2 m2 : BitVec 64}
    (h1 : DotEncUPost rb b1 m1 rb1) (h2 : DotEncUPost rb1 b2 m2 rb2) :
    DotEncUPost rb b2 m2 rb2 := by
  unfold DotEncUPost at h1 h2 ⊢; mlkem_regs_trans h1 h2

private theorem DotEncUPost.proj {rb rb' : MachineRegs} {bE mE : BitVec 64}
    (h : DotEncUPost rb bE mE rb') :
    rb'.sp = rb.sp ∧ rb'.x25 = mE ∧ rb'.x30 = rb.x30 ∧ rb'.x9 = bE ∧ rb'.x14 = rb.x14 ∧
    rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x24 = rb.x24 ∧ rb'.simd.v0 = rb.simd.v0 := by
  unfold DotEncUPost at h
  rcases h with ⟨_, _, _, h9, _, _, _, _, h14, h16, h17, h18, _, _, _, _, _, h24, h25, _, _, h30, hsp, hv0, _⟩
  exact ⟨hsp, h25, h30, h9, h14, h16, h17, h18, h24, hv0⟩

@[expose] def DotDecUPost (rb : MachineRegs) (bEnd mEnd : BitVec 64) (rb' : MachineRegs) : Prop :=
  rb'.x0 = rb.x0 ∧ rb'.x1 = mEnd ∧ rb'.x2 = rb.x2 ∧
  rb'.x5 = rb.x5 ∧ rb'.x8 = rb.x8 ∧ rb'.x9 = bEnd ∧
  rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
  rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧
  rb'.simd.v0 = rb.simd.v0 ∧
  rb'.simd.v8 = rb.simd.v8 ∧ rb'.simd.v9 = rb.simd.v9 ∧ rb'.simd.v10 = rb.simd.v10 ∧
  rb'.simd.v11 = rb.simd.v11 ∧ rb'.simd.v12 = rb.simd.v12 ∧ rb'.simd.v13 = rb.simd.v13 ∧
  rb'.simd.v14 = rb.simd.v14 ∧ rb'.simd.v15 = rb.simd.v15 ∧
  rb'.simd.v22 = rb.simd.v22 ∧ rb'.simd.v23 = rb.simd.v23 ∧ rb'.simd.v24 = rb.simd.v24 ∧
  rb'.simd.v25 = rb.simd.v25 ∧ rb'.simd.v26 = rb.simd.v26 ∧ rb'.simd.v27 = rb.simd.v27 ∧
  rb'.simd.v28 = rb.simd.v28 ∧ rb'.simd.v29 = rb.simd.v29 ∧ rb'.simd.v30 = rb.simd.v30 ∧
  rb'.simd.v31 = rb.simd.v31

theorem DotDecUPost.trans {rb rb1 rb2 : MachineRegs} {b1 m1 b2 m2 : BitVec 64}
    (h1 : DotDecUPost rb b1 m1 rb1) (h2 : DotDecUPost rb1 b2 m2 rb2) :
    DotDecUPost rb b2 m2 rb2 := by
  unfold DotDecUPost at h1 h2 ⊢; mlkem_regs_trans h1 h2

private theorem DotDecUPost.proj {rb rb' : MachineRegs} {bE mE : BitVec 64}
    (h : DotDecUPost rb bE mE rb') :
    rb'.sp = rb.sp ∧ rb'.x1 = mE ∧ rb'.x5 = rb.x5 ∧ rb'.x9 = bE ∧ rb'.x14 = rb.x14 ∧
    rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x30 = rb.x30 ∧ rb'.simd.v0 = rb.simd.v0 := by
  unfold DotDecUPost at h
  rcases h with ⟨_, h1, _, h5, _, h9, _, _, _, _, h14, h16, h17, h18, _, _, _, _, _, _, _, h30, hsp, hv0, _⟩
  exact ⟨hsp, h1, h5, h9, h14, h16, h17, h18, h30, hv0⟩

@[expose] def DotDecVPost (rb : MachineRegs) (kEnd aEnd bEnd : BitVec 64) (rb' : MachineRegs) : Prop :=
  rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧
  rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = kEnd ∧
  rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧
  rb'.x19 = aEnd ∧ rb'.x20 = bEnd ∧
  rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧
  rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧
  rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.sp = rb.sp ∧ rb'.simd.v0 = rb.simd.v0

theorem DotDecVPost.trans {rb rb1 rb2 : MachineRegs} {k1 a1 b1 k2 a2 b2 : BitVec 64}
    (h1 : DotDecVPost rb k1 a1 b1 rb1) (h2 : DotDecVPost rb1 k2 a2 b2 rb2) :
    DotDecVPost rb k2 a2 b2 rb2 := by
  unfold DotDecVPost at h1 h2 ⊢; mlkem_regs_trans h1 h2

private theorem DotDecVPost.proj {rb rb' : MachineRegs} {kE aE bE : BitVec 64}
    (h : DotDecVPost rb kE aE bE rb') :
    rb'.sp = rb.sp ∧ rb'.x8 = kE ∧ rb'.x9 = rb.x9 ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = rb.x11 ∧
    rb'.x12 = rb.x12 ∧ rb'.x19 = aE ∧ rb'.x20 = bE ∧ rb'.simd.v0 = rb.simd.v0 := by
  unfold DotDecVPost at h
  rcases h with ⟨_, _, _, _, _, _, h8, h9, h10, h11, h12, h19, h20, _, _, _, _, _, _, _, _, _, _, hsp, hv0⟩
  exact ⟨hsp, h8, h9, h10, h11, h12, h19, h20, hv0⟩

abbrev DotEncVPost := DotDecVPost

@[expose] def DotDecStuPost (rb : MachineRegs) (kEnd aEnd bEnd : BitVec 64) (rb' : MachineRegs) : Prop :=
  rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧
  rb'.x8 = kEnd ∧ rb'.x9 = aEnd ∧ rb'.x10 = rb.x10 ∧ rb'.x11 = bEnd ∧
  rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧ rb'.x14 = rb.x14 ∧
  rb'.x19 = rb.x19 ∧ rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧
  rb'.x23 = rb.x23 ∧ rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧
  rb'.x27 = rb.x27 ∧ rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧
  rb'.sp = rb.sp ∧ rb'.simd.v0 = rb.simd.v0

theorem DotDecStuPost.trans {rb rb1 rb2 : MachineRegs} {k1 a1 b1 k2 a2 b2 : BitVec 64}
    (h1 : DotDecStuPost rb k1 a1 b1 rb1) (h2 : DotDecStuPost rb1 k2 a2 b2 rb2) :
    DotDecStuPost rb k2 a2 b2 rb2 := by
  unfold DotDecStuPost at h1 h2 ⊢; mlkem_regs_trans h1 h2

private theorem DotDecStuPost.proj {rb rb' : MachineRegs} {kE aE bE : BitVec 64}
    (h : DotDecStuPost rb kE aE bE rb') :
    rb'.sp = rb.sp ∧ rb'.x8 = kE ∧ rb'.x10 = rb.x10 ∧ rb'.x12 = rb.x12 ∧ rb'.x13 = rb.x13 ∧
    rb'.x14 = rb.x14 ∧ rb'.x9 = aE ∧ rb'.x11 = bE ∧ rb'.simd.v0 = rb.simd.v0 := by
  unfold DotDecStuPost at h
  rcases h with ⟨_, _, _, _, h8, h9, h10, h11, h12, h13, h14, _, _, _, _, _, _, _, _, _, _, _, _, hsp, hv0⟩
  exact ⟨hsp, h8, h10, h12, h13, h14, h9, h11, hv0⟩

/-! ## 3. Shared Mem-Acc & Hybrid-Acc Dot Proof Macros -/

local macro "prove_dot_mem" parentAtom:ident parentLen:ident
    zAtom:ident zLen:ident zNoRel:ident zAl:ident zBs:ident
    mAtom:ident mLen:ident mNoRel:ident mAl:ident mBs:ident
    aAtom:ident aLen:ident aNoRel:ident aAl:ident aBs:ident brAtom:ident brBs:ident
    startOff:num mulOff:num addOff:num brOff:num endOff:num scratchOff:term:max
    PostTy:ident projFn:ident rM:ident rZ:ident rAcc:ident rIdx:ident rAPtr:ident
    pl:ident onExit:ident post:ident aBase:ident accPtr:ident dA:ident dB:ident fa:ident fb:ident
    hsp:ident hInitM:ident hInitZ:ident hInitB:ident hInitA:ident h16:ident h17:ident h18:ident hInitAcc:ident hv0:ident
    ha0:ident ha1:ident ha2:ident ha3:ident hb0:ident hb1:ident hb2:ident hb3:ident
    ha0_b:ident ha1_b:ident ha2_b:ident ha3_b:ident hb0_b:ident hb1_b:ident hb2_b:ident hb3_b:ident
    ha0_r:ident ha1_r:ident ha2_r:ident ha3_r:ident hb0_r:ident hb1_r:ident hb2_r:ident hb3_r:ident
    hpost:ident : tactic =>
  `(tactic| (
    let Inv : MachineRegs → BitVec 64 → BitVec 64 → Prop := fun rbI bCur mOff =>
      rbI.sp.toNat % 16 = 0 ∧ rbI.$rM = mOff ∧ rbI.$rZ = ($pl).atomAddr zetaAtom.id + 134#64 ∧
      rbI.x9 = bCur ∧ rbI.x14 = $aBase ∧ rbI.x16 = 0xf301#64 ∧ rbI.x17 = 0x0d01#64 ∧
      rbI.x18 = rbI.sp + $scratchOff ∧ rbI.$rAcc = $accPtr ∧ rbI.simd.v0 = 0#128
    let Post : MachineRegs → BitVec 64 → BitVec 64 → MachineRegs → Prop := fun r0 bE mE r1 =>
      $PostTy r0 bE mE r1 ∧ r1.simd.v16 = dup8x16 3329#16 ∧ r1.simd.v18 = dup8x16 62209#16
    refine step_dot4_mem_full (parentAtom := $parentAtom) (brAtom := $brAtom)
      (start := $startOff) (brOff := $brOff) (endOff := $endOff) (scratchOff := $scratchOff)
      Post Inv rfl $parentLen $brBs
      (fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩)
      ⟨$hsp, $hInitM, $hInitZ, $hInitB, $hInitA, $h16, $h17, $h18, $hInitAcc, $hv0⟩
      (fun hI hP => by
        rcases hI with ⟨hspI, _, hz, _, h14, h16, h17, h18, hacc, hv0I⟩
        rcases $projFn hP.1 with ⟨hsp', hm', hz', hb', h14', h16', h17', h18', hacc', hv0'⟩
        exact ⟨hsp' ▸ hspI, hm', hz'.trans hz, hb', h14'.trans h14, h16'.trans h16, h17'.trans h17,
          (h18'.trans h18).trans (by rw [hsp']), hacc'.trans hacc, hv0'.trans hv0I⟩)
      ?_ ?_ ?_ $ha0 $ha1 $ha2 $ha3 $hb0 $hb1 $hb2 $hb3 $ha0_b $ha1_b $ha2_b $ha3_b $hb0_b $hb1_b $hb2_b $hb3_b
      $ha0_r $ha1_r $ha2_r $ha3_r $hb0_r $hb1_r $hb2_r $hb3_r
      (fun rb' outBs hP hlen _ hbnd hrep =>
        $hpost rb' outBs hP.1 hP.2.1 hP.2.2 hlen hbnd (vecDotNtt_4_comm $fa $fb ▸ hrep))
    · intro bCur mOff a b acc sInit rbI R' hInv hIterCont
      rcases hInv with ⟨hspI, hmI, hzI, hx9I, hx14I, hx16I, hx17I, hx18I, haccI, hv0I⟩
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded $parentAtom $pl ∗ regsOwn rbI ∗
          ptsTo (rbI.sp + $scratchOff) .full (poly32Bytes sInit) ∗
          (RODataAtomLoaded zetaAtom $pl ∗ ptsTo ($aBase + mOff) $dA (poly32Bytes (PolyVec128 a)) ∗
           ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗ ptsTo $accPtr .full (poly32Bytes (PolyVec128 acc)) ∗ R'))
        (by sep_perm) ?_
      refine reaches_enter_named_subAtom $zAtom rfl (start := $startOff) (len := 0x90)
        $parentLen $zBs fun plZ hlinkZ => ?_
      have hsp_al : ((rbI.sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 rbI.sp).mpr hspI
      have hZ : ∀ rb0 : MachineRegs, $PostTy rbI bCur (mOff + 0x200#64) rb0 →
          rb0.$rIdx = 0#64 → rb0.$rAPtr = $aBase + mOff → rb0.x15 = ($pl).atomAddr zetaAtom.id + 134#64 →
          Reaches $onExit (($pl).atomAddr ($parentAtom).id + BitVec.ofNat 64 $mulOff)
            (CodeAtomLoaded $parentAtom $pl ∗ regsOwn rb0 ∗
             ptsTo (rb0.sp + $scratchOff) .full (poly32Bytes (fun _ => 0#128)) ∗
             (RODataAtomLoaded zetaAtom $pl ∗ ptsTo ($aBase + mOff) $dA (poly32Bytes (PolyVec128 a)) ∗
              ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗ ptsTo $accPtr .full (poly32Bytes (PolyVec128 acc)) ∗ R')) $post := by
        intro rb0 h0 hIdx0 hAPtr0 hx15_0
        rcases $projFn h0 with ⟨hsp0, hm0, _, hb0, _, h16_0, h17_0, h18_0, _, _⟩
        let sBase := rb0.sp + $scratchOff
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded $parentAtom $pl ∗ RODataAtomLoaded zetaAtom $pl ∗ regsOwn rb0 ∗
            (ptsTo ($aBase + mOff) $dA (poly32Bytes (PolyVec128 a)) ∗
             ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗
             ptsTo sBase .full (poly32Bytes (fun _ => 0#128)) ∗
             (ptsTo $accPtr .full (poly32Bytes (PolyVec128 acc)) ∗ R')))
          (by dsimp only [sBase]; sep_perm) ?_
        refine step_dot_mul_4quarters (parentAtom := $parentAtom) (mulAtom := $mAtom)
          (start := $mulOff) (len := 0x130) (endOff := $addOff)
          (Step := fun x y => $PostTy x bCur (mOff + 0x200#64) y ∧ y.simd.v16 = dup8x16 3329#16 ∧ y.simd.v18 = dup8x16 62209#16)
          (QState := fun q r => r.$rM = mOff + 0x200#64 ∧ r.x9 = bCur ∧ r.x16 = 0xf301#64 ∧ r.x17 = 0x0d01#64 ∧ r.x18 = sBase ∧ r.$rAPtr = $aBase + mOff ∧ r.$rIdx = qIdxOff q ∧ r.x15 = ($pl).atomAddr zetaAtom.id + qZetaOff q)
          rfl $parentLen $mBs rfl
          (fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.1, h2.2.2⟩)
          ⟨hm0, hb0, h16_0.trans hx16I, h17_0.trans hx17I, (h18_0.trans hx18I).trans (by rw [← hsp0]), hAPtr0, hIdx0, hx15_0⟩
          ?_ ?_ ?_ ?_ ?_
        dot_step_4q $pl $mAtom $mLen $mNoRel $mAl nttMulPair_step 0x130 ⟨by unfold $PostTy; mlkem_regs_refl, rfl, rfl⟩
        · intro rb4 h04
          have h04P := h0.trans h04.1
          rcases $projFn h04P with ⟨hsp4, hm4, _, hx9_4, _, _, _, _, hacc4', _⟩
          have hacc4 : rb4.$rAcc = $accPtr := hacc4'.trans haccI
          have hsp_al4 : ((rb4.sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 rb4.sp).mpr (hsp4 ▸ hspI)
          refine Reaches.mono_pre
            (P' := CodeAtomLoaded $parentAtom $pl ∗ regsOwn rb4 ∗
              ptsTo $accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
              ptsTo (rb4.sp + $scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
              (RODataAtomLoaded zetaAtom $pl ∗ ptsTo ($aBase + mOff) $dA (poly32Bytes (PolyVec128 a)) ∗
               ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗ R'))
            (by dsimp only [sBase]; rw [hsp0, ← hsp4]; sep_perm) ?_
          refine reaches_enter_named_subAtom $aAtom rfl (start := $addOff) (len := 0x188)
            $parentLen $aBs fun plA hlinkA => ?_
          have hA : ∀ rbA : MachineRegs, $PostTy rb4 (bCur + 0x200#64) (mOff + 0x200#64) rbA →
              rbA.simd.v16 = rb4.simd.v16 → rbA.simd.v18 = rb4.simd.v18 →
              rbA.pstate = subPState (mOff + 0x200#64) 0x800#64 →
              Reaches $onExit (($pl).atomAddr ($parentAtom).id + BitVec.ofNat 64 $brOff)
                (CodeAtomLoaded $parentAtom $pl ∗ regsOwn rbA ∗
                 ptsTo $accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
                 ptsTo (rbA.sp + $scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
                 (RODataAtomLoaded zetaAtom $pl ∗ ptsTo ($aBase + mOff) $dA (poly32Bytes (PolyVec128 a)) ∗
                  ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗ R')) $post :=
            fun rbA hA hv16A hv18A hpstA => Reaches.mono_pre (by sep_perm)
              (hIterCont rbA ⟨h04P.trans hA, hv16A.trans h04.2.1, hv18A.trans h04.2.2⟩ hpstA)
          rcases rb4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
          cases simd; dsimp only at hsp_al4 hm4 hx9_4 hacc4 ⊢
          subst hm4 hx9_4 hacc4
          rw [ptsTo_poly32_slots, ptsTo_poly32_slots]
          dot_ntt_seg $aAtom $aLen $aNoRel $aAl to 0x08
          generalize hpst : subPState (mOff + 0x200#64) 0x800#64 = savedPst
          dot_ntt_seg $aAtom $aLen $aNoRel $aAl to 0x188
          subst hpst
          rw [ptsTo_fold_poly32_tail, ptsTo_poly32_slots_tail, poly32Bytes_add_eq (neonPolyNttMul16 a b) acc]
          exact reaches_exit_named_subAtom $aAtom rfl hlinkA (endOff := $brOff) (by decide)
            (hA _ (by unfold $PostTy; mlkem_regs_refl) rfl rfl rfl)
      rcases rbI with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
      cases simd; dsimp only at hsp_al hmI hzI hx9I hx14I hv0I ⊢
      subst hmI hzI hx9I hx14I hv0I
      rw [ptsTo_poly32_slots]
      dot_ntt_seg $zAtom $zLen $zNoRel $zAl to 0x90
      rw [ptsTo_poly32_slots_tail (f := fun _ => 0#128)]
      exact reaches_exit_named_subAtom $zAtom rfl hlinkZ (endOff := $mulOff) (by decide)
        (hZ _ (by unfold $PostTy; mlkem_regs_refl) rfl rfl rfl)
    · dot_br_back $brAtom 0x348 $startOff
    · dot_br_exit $brAtom $endOff))

local macro "prove_dot_hybrid" parentAtom:ident parentLen:ident
    zAtom:ident zLen:ident zNoRel:ident zAl:ident zBs:ident
    mAtom:ident mLen:ident mNoRel:ident mAl:ident mBs:ident
    aAtom:ident aLen:ident aNoRel:ident aAl:ident aBs:ident brAtom:ident brBs:ident
    startOff:num mulOff:num addOff:num brOff:num endOff:num
    spillOff:term:max outOff:term:max scratchOff:term:max
    PostTy:ident projFn:ident rZ:ident rF3:ident rD0:ident rScr:ident rA:ident rB:ident rIdx:ident rZCur:ident
    pl:ident onExit:ident post:ident dA:ident dB:ident hzRegs:ident
    hsp:ident hx8:ident hZ0:ident hF30:ident hD00:ident hScr0:ident hA0:ident hB0:ident hv0:ident
    ha0:ident ha1:ident ha2:ident ha3:ident hb0:ident hb1:ident hb2:ident hb3:ident
    ha0_b:ident ha1_b:ident ha2_b:ident ha3_b:ident hb0_b:ident hb1_b:ident hb2_b:ident hb3_b:ident
    ha0_r:ident ha1_r:ident ha2_r:ident ha3_r:ident hb0_r:ident hb1_r:ident hb2_r:ident hb3_r:ident
    hpost:ident : tactic =>
  `(tactic| (
    let Inv : MachineRegs → BitVec 64 → BitVec 64 → BitVec 64 → Prop := fun rbI kCur aCur bCur =>
      rbI.sp.toNat % 16 = 0 ∧ rbI.x8 = kCur ∧ rbI.$rZ = ($pl).atomAddr zetaAtom.id + 134#64 ∧
      rbI.$rF3 = 0xf301#64 ∧ rbI.$rD0 = 0x0d01#64 ∧ rbI.$rScr = rbI.sp + $scratchOff ∧
      rbI.$rA = aCur ∧ rbI.$rB = bCur ∧ rbI.simd.v0 = 0#128
    refine step_dot4_hybrid_full (parentAtom := $parentAtom) (brAtom := $brAtom)
      (start := $startOff) (brOff := $brOff) (endOff := $endOff)
      (spillOff := $spillOff) (outOff := $outOff) (scratchOff := $scratchOff)
      $PostTy Inv rfl $parentLen $brBs
      (fun h1 h2 => h1.trans h2) $hzRegs
      ⟨$hsp, $hx8, $hZ0, $hF30, $hD00, $hScr0, $hA0, $hB0, $hv0⟩
      (fun hI hP => by
        rcases hI with ⟨hspI, _, hz, hf3, hd0, hscr, _, _, hv0I⟩
        rcases $projFn hP with ⟨hsp', hk', hz', hf3', hd0', hscr', ha', hb', hv0'⟩
        exact ⟨hsp' ▸ hspI, hk', hz'.trans hz, hf3'.trans hf3, hd0'.trans hd0,
          (hscr'.trans hscr).trans (by rw [hsp']), ha', hb', hv0'.trans hv0I⟩)
      ?_ ?_ ?_ $ha0 $ha1 $ha2 $ha3 $hb0 $hb1 $hb2 $hb3 $ha0_b $ha1_b $ha2_b $ha3_b $hb0_b $hb1_b $hb2_b $hb3_b
      $ha0_r $ha1_r $ha2_r $ha3_r $hb0_r $hb1_r $hb2_r $hb3_r $hpost
    · intro kCur aCur bCur a b acc outOld sInit rbI R' hInv hacc hIterCont
      rcases hInv with ⟨hspI, hx8I, hzI, hf3I, hd0I, hscrI, haI, hbI, hv0I⟩
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded $parentAtom $pl ∗ regsOwn rbI ∗
          ptsTo (rbI.sp + $scratchOff) .full (poly32Bytes sInit) ∗
          (RODataAtomLoaded zetaAtom $pl ∗ ptsTo aCur $dA (poly32Bytes (PolyVec128 a)) ∗
           ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗
           ptsTo (rbI.sp + $spillOff) .full (spill13Bytes (PolyVec128 acc)) ∗
           ptsTo (rbI.sp + $outOff) .full (poly32Bytes outOld) ∗ R'))
        (by sep_perm) ?_
      refine reaches_enter_named_subAtom $zAtom rfl (start := $startOff) (len := 0x8c)
        $parentLen $zBs fun plZ hlinkZ => ?_
      have hsp_al : ((rbI.sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 rbI.sp).mpr hspI
      have hZ : ∀ rb0 : MachineRegs, $PostTy rbI (kCur + 1#64) aCur bCur rb0 →
          HybridSimdPres rbI rb0 → rb0.$rIdx = 0#64 → rb0.$rZCur = ($pl).atomAddr zetaAtom.id + 134#64 →
          Reaches $onExit (($pl).atomAddr ($parentAtom).id + BitVec.ofNat 64 $mulOff)
            (CodeAtomLoaded $parentAtom $pl ∗ regsOwn rb0 ∗
             ptsTo (rb0.sp + $scratchOff) .full (poly32Bytes (fun _ => 0#128)) ∗
             (RODataAtomLoaded zetaAtom $pl ∗ ptsTo aCur $dA (poly32Bytes (PolyVec128 a)) ∗
              ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗
              ptsTo (rbI.sp + $spillOff) .full (spill13Bytes (PolyVec128 acc)) ∗
              ptsTo (rbI.sp + $outOff) .full (poly32Bytes outOld) ∗ R')) $post := by
        intro rb0 h0 hs0 hIdx0 hZCur0
        rcases $projFn h0 with ⟨hsp0, hk0, _, hf3_0, hd0_0, hscr0, ha0', hb0', _⟩
        let sBase := rb0.sp + $scratchOff
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded $parentAtom $pl ∗ RODataAtomLoaded zetaAtom $pl ∗ regsOwn rb0 ∗
            (ptsTo aCur $dA (poly32Bytes (PolyVec128 a)) ∗
             ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗
             ptsTo sBase .full (poly32Bytes (fun _ => 0#128)) ∗
             (ptsTo (rbI.sp + $spillOff) .full (spill13Bytes (PolyVec128 acc)) ∗
              ptsTo (rbI.sp + $outOff) .full (poly32Bytes outOld) ∗ R')))
          (by dsimp only [sBase]; sep_perm) ?_
        refine step_dot_mul_4quarters (parentAtom := $parentAtom) (mulAtom := $mAtom)
          (start := $mulOff) (len := 0x12c) (endOff := $addOff)
          (Step := fun x y => $PostTy x (kCur + 1#64) aCur bCur y ∧ HybridSimdPres x y)
          (QState := fun q r => r.x8 = kCur + 1#64 ∧ r.$rF3 = 0xf301#64 ∧ r.$rD0 = 0x0d01#64 ∧ r.$rScr = sBase ∧ r.$rA = aCur ∧ r.$rB = bCur ∧ r.$rIdx = qIdxOff q ∧ r.$rZCur = ($pl).atomAddr zetaAtom.id + qZetaOff q)
          rfl $parentLen $mBs rfl
          (fun h1 h2 => ⟨h1.1.trans h2.1, hybridSimdPres_trans h1.2 h2.2⟩)
          ⟨hk0, hf3_0.trans hf3I, hd0_0.trans hd0I, (hscr0.trans hscrI).trans (by rw [← hsp0]), ha0', hb0', hIdx0, hZCur0⟩
          ?_ ?_ ?_ ?_ ?_
        dot_step_4q $pl $mAtom $mLen $mNoRel $mAl nttMulPair_swap_step 0x12c
          ⟨by unfold $PostTy; mlkem_regs_refl, by unfold HybridSimdPres; mlkem_regs_refl⟩
        · intro rb4 h04
          have h04P := h0.trans h04.1
          have hacc4 : HybridAccRegs acc rb4 := hacc.mono (hybridSimdPres_trans hs0 h04.2)
          rcases $projFn h04P with ⟨hsp4, hx8_4, _, _, _, _, ha4, hb4, _⟩
          have hsp_al4 : ((rb4.sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 rb4.sp).mpr (hsp4 ▸ hspI)
          refine Reaches.mono_pre
            (P' := CodeAtomLoaded $parentAtom $pl ∗ regsOwn rb4 ∗
              ptsTo (rb4.sp + $spillOff) .full (spill13Bytes (PolyVec128 acc)) ∗
              ptsTo (rb4.sp + $outOff) .full (poly32Bytes outOld) ∗
              ptsTo (rb4.sp + $scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
              (RODataAtomLoaded zetaAtom $pl ∗ ptsTo aCur $dA (poly32Bytes (PolyVec128 a)) ∗
               ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗ R'))
            (by dsimp only [sBase]; rw [hsp0, ← hsp4]; sep_perm) ?_
          refine reaches_enter_named_subAtom $aAtom rfl (start := $addOff) (len := 0x1f4)
            $parentLen $aBs fun plA hlinkA => ?_
          have hA : ∀ rbA : MachineRegs, $PostTy rb4 (kCur + 1#64) (aCur + 0x200#64) (bCur + 0x200#64) rbA →
              HybridAccRegs (polyAdd16 (neonPolyNttMul16 a b) acc) rbA →
              rbA.pstate = subPState (kCur + 1#64) 4#64 →
              Reaches $onExit (($pl).atomAddr ($parentAtom).id + BitVec.ofNat 64 $brOff)
                (CodeAtomLoaded $parentAtom $pl ∗ regsOwn rbA ∗
                 ptsTo (rbA.sp + $spillOff) .full (spill13Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
                 ptsTo (rbA.sp + $outOff) .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
                 ptsTo (rbA.sp + $scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
                 (RODataAtomLoaded zetaAtom $pl ∗ ptsTo aCur $dA (poly32Bytes (PolyVec128 a)) ∗
                  ptsTo bCur $dB (poly32Bytes (PolyVec128 b)) ∗ R')) $post :=
            fun rbA hA haccA hpstA => Reaches.mono_pre (by sep_perm)
              (hIterCont rbA (h04P.trans hA) haccA hpstA)
          unfold HybridAccRegs at hacc4
          rcases hacc4 with ⟨hv22, hv23, hv24, hv25, hv26, hv27, hv28, hv29, hv30, hv31, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15, hv1⟩
          rcases rb4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
          cases simd
          dsimp only at hsp_al4 hx8_4 ha4 hb4 hv22 hv23 hv24 hv25 hv26 hv27 hv28 hv29 hv30 hv31 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv1 ⊢
          subst hx8_4 ha4 hb4 hv22 hv23 hv24 hv25 hv26 hv27 hv28 hv29 hv30 hv31 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv1
          rw [ptsTo_spill13_slots, ptsTo_poly32_slots, ptsTo_poly32_slots]
          dot_ntt_seg $aAtom $aLen $aNoRel $aAl to 0x0c
          generalize hpst : subPState (kCur + 1#64) 4#64 = savedPst
          dot_ntt_seg $aAtom $aLen $aNoRel $aAl to 0x1f4
          subst hpst
          rw [ptsTo_fold_spill13_slots, ptsTo_fold_poly32_tail, ptsTo_poly32_slots_tail,
              spill13Bytes_add_eq (neonPolyNttMul16 a b) acc, poly32Bytes_add_eq (neonPolyNttMul16 a b) acc]
          refine reaches_exit_named_subAtom $aAtom rfl hlinkA (endOff := $brOff) (by decide)
            (hA _ (by unfold $PostTy; mlkem_regs_refl) ?_ rfl)
          close_hybrid_acc
      rcases rbI with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
      cases simd; dsimp only at hsp_al hx8I hzI haI hbI hv0I ⊢
      subst hx8I hzI haI hbI hv0I
      rw [ptsTo_poly32_slots]
      dot_ntt_seg $zAtom $zLen $zNoRel $zAl to 0x8c
      rw [ptsTo_poly32_slots_tail (f := fun _ => 0#128)]
      exact reaches_exit_named_subAtom $zAtom rfl hlinkZ (endOff := $mulOff) (by decide)
        (hZ _ (by unfold $PostTy; mlkem_regs_refl) (by unfold HybridSimdPres; mlkem_regs_refl) rfl rfl)
    · dot_br_back $brAtom 0x3ac $startOff
    · dot_br_exit $brAtom $endOff))

/-! ## 4. All 5 Kyber-1024 NEON Dot-Product Theorems -/

set_option maxHeartbeats 400000 in
theorem dot_enc_u_v16_v18_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bBase accPtr : BitVec 64}
    {dA dB : Dfrac} {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx9 : rb.x9 = bBase) (hx14 : rb.x14 = aBase)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64)
    (hx18 : rb.x18 = rb.sp + 0x3250#64) (hx24 : rb.x24 = accPtr) (hx25 : rb.x25 = 0#64)
    (hx30 : rb.x30 = pl.atomAddr zetaAtom.id + 134#64) (hv0 : rb.simd.v0 = 0#128)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512) (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512) (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs)) (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs)) (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs)) (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs)) (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly)) (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly)) (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly)) (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly)) (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DotEncUPost rb (bBase + 0x800#64) 0x800#64 rb' →
      rb'.simd.v16 = dup8x16 3329#16 → rb'.simd.v18 = dup8x16 62209#16 →
      outBs.length = 512 → PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fb fa) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6bb8#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo accPtr .full outBs ∗ ptsToUninit (rb'.sp + 0x3250#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo accPtr .full (List.replicate 512 0#8) ∗ ptsToUninit (rb.sp + 0x3250#64) 512 ∗ R) post := by
  prove_dot_mem kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    dotEncUZeroAtom dotEncUZeroAtom_len dotEncUZeroAtom_norel dotEncUZeroAtom_align dotEncUZeroAtom_bs
    dotEncUMulAtom dotEncUMulAtom_len dotEncUMulAtom_norel dotEncUMulAtom_align dotEncUMulAtom_bs
    dotEncUAddAtom dotEncUAddAtom_len dotEncUAddAtom_norel dotEncUAddAtom_align dotEncUAddAtom_bs dotEncUBrAtom dotEncUBrAtom_bs
    0x686c 0x68fc 0x6a2c 0x6bb4 0x6bb8 0x3250#64 DotEncUPost DotEncUPost.proj x25 x30 x24 x27 x28
    pl onExit post aBase accPtr dA dB fa fb hsp hx25 hx30 hx9 hx14 hx16 hx17 hx18 hx24 hv0
    ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r hpost

set_option maxHeartbeats 400000 in
theorem kyber_decaps_dot_u_full_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bBase accPtr : BitVec 64}
    {dA dB : Dfrac} {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx1 : rb.x1 = 0#64) (hx5 : rb.x5 = pl.atomAddr zetaAtom.id + 134#64)
    (hx9 : rb.x9 = bBase) (hx14 : rb.x14 = aBase)
    (hx16 : rb.x16 = 0xf301#64) (hx17 : rb.x17 = 0x0d01#64)
    (hx18 : rb.x18 = rb.sp + 0x38e0#64) (hx30 : rb.x30 = accPtr) (hv0 : rb.simd.v0 = 0#128)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512) (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512) (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs)) (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs)) (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs)) (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs)) (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly)) (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly)) (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly)) (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly)) (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DotDecUPost rb (bBase + 0x800#64) 0x800#64 rb' →
      rb'.simd.v16 = dup8x16 3329#16 → rb'.simd.v18 = dup8x16 62209#16 →
      outBs.length = 512 → PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fb fa) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa528#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo accPtr .full outBs ∗ ptsToUninit (rb'.sp + 0x38e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo accPtr .full (List.replicate 512 0#8) ∗ ptsToUninit (rb.sp + 0x38e0#64) 512 ∗ R) post := by
  prove_dot_mem kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    dotDecUZeroAtom dotDecUZeroAtom_len dotDecUZeroAtom_norel dotDecUZeroAtom_align dotDecUZeroAtom_bs
    dotDecUMulAtom dotDecUMulAtom_len dotDecUMulAtom_norel dotDecUMulAtom_align dotDecUMulAtom_bs
    dotDecUAddAtom dotDecUAddAtom_len dotDecUAddAtom_norel dotDecUAddAtom_align dotDecUAddAtom_bs dotDecUBrAtom dotDecUBrAtom_bs
    0xa1dc 0xa26c 0xa39c 0xa524 0xa528 0x38e0#64 DotDecUPost DotDecUPost.proj x1 x5 x30 x3 x4
    pl onExit post aBase accPtr dA dB fa fb hsp hx1 hx5 hx9 hx14 hx16 hx17 hx18 hx30 hv0
    ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r hpost

set_option maxHeartbeats 400000 in
theorem kyber_decaps_dot_v_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bBase : BitVec 64}
    {dA dB : Dfrac} {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = rb.sp + 0x7770#64) (hx19 : rb.x19 = aBase) (hx20 : rb.x20 = bBase)
    (hv0 : rb.simd.v0 = 0#128) (hzRegs : HybridZeroRegs rb)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512) (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512) (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs)) (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs)) (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs)) (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs)) (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly)) (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly)) (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly)) (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly)) (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DotDecVPost rb 4#64 (aBase + 0x800#64) (bBase + 0x800#64) rb' → outBs.length = 512 →
      bytesToPoly16 outBs = neonDot4Poly16 (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs)
        (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs) (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs)
        (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs) →
      PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fa fb) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc958#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo (rb'.sp + 0x6f50#64) .full outBs ∗ ptsToUninit (rb'.sp + 0x930#64) 208 ∗
         ptsToUninit (rb'.sp + 0x7770#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo (rb.sp + 0x930#64) .full (List.replicate 208 0#8) ∗
       ptsToUninit (rb.sp + 0x6f50#64) 512 ∗ ptsToUninit (rb.sp + 0x7770#64) 512 ∗ R) post := by
  prove_dot_hybrid kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    dotDecVZeroAtom dotDecVZeroAtom_len dotDecVZeroAtom_norel dotDecVZeroAtom_align dotDecVZeroAtom_bs
    dotDecVMulAtom dotDecVMulAtom_len dotDecVMulAtom_norel dotDecVMulAtom_align dotDecVMulAtom_bs
    dotDecVAddAtom dotDecVAddAtom_len dotDecVAddAtom_norel dotDecVAddAtom_align dotDecVAddAtom_bs dotDecVBrAtom dotDecVBrAtom_bs
    0xc5a8 0xc634 0xc760 0xc954 0xc958 0x930#64 0x6f50#64 0x7770#64
    DotDecVPost DotDecVPost.proj x9 x10 x11 x12 x19 x20 x13 x14
    pl onExit post dA dB hzRegs hsp hx8 hx9 hx10 hx11 hx12 hx19 hx20 hv0
    ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r hpost

set_option maxHeartbeats 400000 in
theorem kyber_encaps_dot_v_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bBase : BitVec 64}
    {dA dB : Dfrac} {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = pl.atomAddr zetaAtom.id + 134#64)
    (hx10 : rb.x10 = 0xf301#64) (hx11 : rb.x11 = 0x0d01#64)
    (hx12 : rb.x12 = rb.sp + 0x70e0#64) (hx19 : rb.x19 = aBase) (hx20 : rb.x20 = bBase)
    (hv0 : rb.simd.v0 = 0#128) (hzRegs : HybridZeroRegs rb)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512) (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512) (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs)) (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs)) (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs)) (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs)) (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly)) (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly)) (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly)) (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly)) (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DotEncVPost rb 4#64 (aBase + 0x800#64) (bBase + 0x800#64) rb' → outBs.length = 512 →
      bytesToPoly16 outBs = neonDot4Poly16 (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs)
        (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs) (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs)
        (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs) →
      PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fa fb) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8ffc#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo (rb'.sp + 0x68c0#64) .full outBs ∗ ptsToUninit (rb'.sp + 0x8e0#64) 208 ∗
         ptsToUninit (rb'.sp + 0x70e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8c4c#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo (rb.sp + 0x8e0#64) .full (List.replicate 208 0#8) ∗
       ptsToUninit (rb.sp + 0x68c0#64) 512 ∗ ptsToUninit (rb.sp + 0x70e0#64) 512 ∗ R) post := by
  prove_dot_hybrid kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    dotEncVZeroAtom dotEncVZeroAtom_len dotEncVZeroAtom_norel dotEncVZeroAtom_align dotEncVZeroAtom_bs
    dotEncVMulAtom dotEncVMulAtom_len dotEncVMulAtom_norel dotEncVMulAtom_align dotEncVMulAtom_bs
    dotEncVAddAtom dotEncVAddAtom_len dotEncVAddAtom_norel dotEncVAddAtom_align dotEncVAddAtom_bs dotEncVBrAtom dotEncVBrAtom_bs
    0x8c4c 0x8cd8 0x8e04 0x8ff8 0x8ffc 0x8e0#64 0x68c0#64 0x70e0#64
    DotDecVPost DotDecVPost.proj x9 x10 x11 x12 x19 x20 x13 x14
    pl onExit post dA dB hzRegs hsp hx8 hx9 hx10 hx11 hx12 hx19 hx20 hv0
    ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r hpost

set_option maxHeartbeats 400000 in
theorem kyber_decaps_dot_stu_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {aBase bBase : BitVec 64}
    {dA dB : Dfrac} {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = aBase)
    (hx10 : rb.x10 = pl.atomAddr zetaAtom.id + 134#64) (hx11 : rb.x11 = bBase)
    (hx12 : rb.x12 = 0xf301#64) (hx13 : rb.x13 = 0x0d01#64)
    (hx14 : rb.x14 = rb.sp + 0x38e0#64) (hv0 : rb.simd.v0 = 0#128) (hzRegs : HybridZeroRegs rb)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512) (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512) (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs)) (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs)) (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs)) (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs)) (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly)) (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly)) (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly)) (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly)) (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DotDecStuPost rb 4#64 (aBase + 0x800#64) (bBase + 0x800#64) rb' → outBs.length = 512 →
      bytesToPoly16 outBs = neonDot4Poly16 (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs)
        (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs) (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs)
        (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs) →
      PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fa fb) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1e6c#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo (rb'.sp + 0x6f50#64) .full outBs ∗ ptsToUninit (rb'.sp + 0x930#64) 208 ∗
         ptsToUninit (rb'.sp + 0x38e0#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1abc#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo (rb.sp + 0x930#64) .full (List.replicate 208 0#8) ∗
       ptsToUninit (rb.sp + 0x6f50#64) 512 ∗ ptsToUninit (rb.sp + 0x38e0#64) 512 ∗ R) post := by
  prove_dot_hybrid kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    dotDecStuZeroAtom dotDecStuZeroAtom_len dotDecStuZeroAtom_norel dotDecStuZeroAtom_align dotDecStuZeroAtom_bs
    dotDecStuMulAtom dotDecStuMulAtom_len dotDecStuMulAtom_norel dotDecStuMulAtom_align dotDecStuMulAtom_bs
    dotDecStuAddAtom dotDecStuAddAtom_len dotDecStuAddAtom_norel dotDecStuAddAtom_align dotDecStuAddAtom_bs dotDecStuBrAtom dotDecStuBrAtom_bs
    0x1abc 0x1b48 0x1c74 0x1e68 0x1e6c 0x930#64 0x6f50#64 0x38e0#64
    DotDecStuPost DotDecStuPost.proj x10 x12 x13 x14 x9 x11 x15 x16
    pl onExit post dA dB hzRegs hsp hx8 hx10 hx12 hx13 hx14 hx9 hx11 hv0
    ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3 ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r hpost

end

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot
