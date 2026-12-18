/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac

/-!
# Matrix-Vector Multiply-Accumulate `tHat = A ◦ sHat + eHat` (`KyberKeyGenDot`)

Proves `kg_trackC_dot_ok : TrackCDotSpec` (`+0x69a4 .. +0x6e3c`, `294` instructions of
`kyberKeyGenNeonAtom`): rolled outer `i = 0..3` × inner `j = 0..3` × 16-chunk NEON `ntt_multiply`
+ `to_standard_domain (1353#16)` + add `eHat[i]` + Barrett reduction.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDot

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

private meta def isFastDotDecodeWord (w : UInt32) : Bool :=
  (w &&& 0x1f800000) == 0x11000000 || (w &&& 0x1f800000) == 0x12800000 ||
  (w &&& 0x1f000000) == 0x0a000000 || (w &&& 0x1f200000) == 0x0b000000 ||
  ((w &&& 0x3f000000) == 0x39000000 && (w &&& 0xffc00000) != 0xf9800000) ||
  ((w &&& 0x3e000000) == 0x2c000000 && (w &&& 0x3f800000) != 0x2c000000) ||
  (w &&& 0x3f000000) == 0x3d000000 || (w &&& 0xbfdfd000) == 0x0d40c000 ||
  (w &&& 0x7f20fc00) == 0x1e200000 || (w &&& 0x9f800400) == 0x0f000400 ||
  (w &&& 0xbfe08c00) == 0x0e000000 || (w &&& 0xffe0fc00) == 0x5e000400 ||
  (w &&& 0x9fe08400) == 0x0e000400 || (w &&& 0x9f200400) == 0x0e200400 ||
  (w &&& 0x9f3e0c00) == 0x0e200800 || (w &&& 0x9f3e0c00) == 0x0e300800 ||
  (w &&& 0xbf208c00) == 0x0e000800 || (w &&& 0xbfe08400) == 0x2e000000 ||
  ((w &&& 0x9f200c00) == 0x0e200000 && (w &&& 0xbf20fc00) != 0x0e20e000)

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
            let wU32 := wNat.toUInt32
            if isFastDotDecodeWord wU32 then
              let rhsC := rhs.cleanupAnnotations
              if rhsC.isAppOfArity ``Option.some 2 then
                let instExpr := rhsC.getArg! 1
                if let some prf ← LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step.mkFastDecodeProof wU32 wArg instExpr then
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

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit ptsTo_append
  ptsToUninit_add subPState sepConj_elim_right sepConj_mono_left sepConj_mono_right
  bupd_frame_l bupd_frame_r bupd_mono bupd_trans bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly polyAdd vecDotNtt neonPolyNttMul16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon ctx_zeta
  kgHeaderSep aMat16Sep polyVec4Sep polyVec4Sep_to_uninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenTrackSpecs (TrackCDotSpec)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom dup_ctx_roData polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes_zero)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  neonToStdAddBarrett16 vecToStdAddBarrett vecToStdAddBarrett_eq polyAdd_comm_poly
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedThatMul01 (
  bv64_add_eq mono_ptsTo_bytes with_goal_regs
  readReg64_zr16 readReg64_zr17 readReg64_zr18
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (
  reaches_with_scratch512 reaches_restore_scratch512
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  SubLink reaches_enter_named_subAtom reaches_exit_named_subAtom
  reaches_enter_named_subAtom_zetaQ reaches_exit_named_subAtom_zetaQ
  polyQ0Bytes polyQ1Bytes polyQ2Bytes polyQ3Bytes ptsTo_poly32Bytes_quarters
  zetaQ0Bytes zetaQ1Bytes zetaQ2Bytes zetaQ3Bytes zetaQuartersSep
  ptsTo_polyQ0_slots ptsTo_polyQ1_slots ptsTo_polyQ2_slots ptsTo_polyQ3_slots
  ptsTo_poly32_slots ptsTo_poly32_slots_tail ptsTo_fold_poly32_tail
  ptsTo_zetaQ0_slots ptsTo_zetaQ1_slots ptsTo_zetaQ2_slots ptsTo_zetaQ3_slots finish_mul_q
  nttMulPair_swap_step polyQ0Bytes_eq polyQ1Bytes_eq polyQ2Bytes_eq polyQ3Bytes_eq
  poly32Bytes_add_eq neonDot4Poly16 zeroPoly16 replicate512_eq_poly32Bytes_zeroPoly16
  dot4_accum_from_zero
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents polyAdd16 polyAdd16_spec
  neonVecDotNtt4_spec polyToStandardDomain_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonBarrettReducePoly16_spec)

private theorem readReg64_gpr0 (r : MachineRegs) : r.readReg64 (.gpr 0#5) = r.x0 := rfl
private theorem readReg64_gpr1 (r : MachineRegs) : r.readReg64 (.gpr 1#5) = r.x1 := rfl
private theorem readReg64_gpr3 (r : MachineRegs) : r.readReg64 (.gpr 3#5) = r.x3 := rfl
private theorem readReg64_gpr8 (r : MachineRegs) : r.readReg64 (.gpr 8#5) = r.x8 := rfl
private theorem readReg64_gpr9 (r : MachineRegs) : r.readReg64 (.gpr 9#5) = r.x9 := rfl
private theorem readReg64_gpr10 (r : MachineRegs) : r.readReg64 (.gpr 10#5) = r.x10 := rfl
private theorem readReg64_gpr11 (r : MachineRegs) : r.readReg64 (.gpr 11#5) = r.x11 := rfl
private theorem trunc16_0549 : (0x0549#64).truncate 16 = 0x0549#16 := rfl
private theorem trunc16_5049 : (0x5049#64).truncate 16 = 0x5049#16 := rfl
private theorem trunc16_4ebf : (0x4ebf#64).truncate 16 = 0x4ebf#16 := rfl
private theorem fromSeed_poly32Bytes_eq (f : Fin 32 → BitVec 128) :
    FromSeedSubBase.poly32Bytes f = poly32Bytes f := rfl

attribute [local simp] readReg64_gpr0 readReg64_gpr1 readReg64_gpr3 readReg64_gpr8
  readReg64_gpr9 readReg64_gpr10 readReg64_gpr11 bv64_add_eq

/-! ## 1. Sub-Atoms, Relocation Checks, & Pure Algebraic Bridges -/

private theorem kgNeon_len : kyberKeyGenNeonAtom.bytes.length = 29396 :=
  (AtomSep.Process.fastLenBytes_eq_length kyberKeyGenNeonAtom.bytes).symm.trans rfl
private theorem kgNeon_align : Nat.max kyberKeyGenNeonAtom.align 4 % 4 = 0 := by decide +kernel

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def winKgDot : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x69a4 0x498

private theorem winKgDot_eq :
    winKgDot = (kyberKeyGenNeonAtom.bytes.drop 0x69a4).take 0x498 :=
  fast_slice_eq rfl rfl

private theorem kgDot_slice_eq (sub : List (BitVec 8)) {off len : Nat}
    (hbound : off + len ≤ 0x498)
    (hsub : sub = (winKgDot.drop off).take len) :
    sub = (kyberKeyGenNeonAtom.bytes.drop (0x69a4 + off)).take len := by
  rw [hsub, winKgDot_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem kgDot_word32_eq {off : Nat} {w : BitVec 32}
    (hbound : off + 4 ≤ 0x498)
    (hw : Arm64.word32OfBytesLE winKgDot off = w) :
    Arm64.word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x69a4 + off) = w := by
  have hget : ∀ k, k < 4 → kyberKeyGenNeonAtom.bytes[0x69a4 + off + k]? = winKgDot[off + k]? := by
    intro k hk
    rw [winKgDot_eq, List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  have h0 := by simpa only [Nat.add_zero] using hget 0 (by decide)
  have h1 := hget 1 (by decide)
  have h2 := hget 2 (by decide)
  have h3 := hget 3 (by decide)
  rw [← hw]; unfold Arm64.word32OfBytesLE; simp only [List.getD_eq_getElem?_getD, h0, h1, h2, h3]

private def kgSetupPreAtom : CodeAtom :=
  subAtom 5100 (slice_atom_bytes% kyberKeyGenNeonAtom 0x69a4 0x30)
private def kgSetupPostAtom : CodeAtom :=
  subAtom 5101 (slice_atom_bytes% kyberKeyGenNeonAtom 0x69dc 0x1c)
private def kgBodyAtom : CodeAtom :=
  subAtom 5102 (slice_atom_bytes% kyberKeyGenNeonAtom 0x69f8 0x444)
private theorem kgBodyAtom_len : kgBodyAtom.bytes.length = 0x444 := by decide +kernel
#derive_code_word_tree kgBodyAtom

private def kgScratchZeroAtom : CodeAtom :=
  subAtom 5103 (slice_atom_bytes% kyberKeyGenNeonAtom 0x6a54 0x8c)
private theorem kgScratchZeroAtom_len : kgScratchZeroAtom.bytes.length = 0x8c := by decide +kernel
private theorem kgScratchZeroAtom_norel : kgScratchZeroAtom.relocs = [] := rfl
private theorem kgScratchZeroAtom_align : Nat.max kgScratchZeroAtom.align 4 % 4 = 0 := rfl
#derive_code_word_tree kgScratchZeroAtom

private def kgMulAtom : CodeAtom :=
  subAtom 5104 (slice_atom_bytes% kyberKeyGenNeonAtom 0x6ae0 0x12c)
private theorem kgMulAtom_len : kgMulAtom.bytes.length = 0x12c := by decide +kernel
private theorem kgMulAtom_norel : kgMulAtom.relocs = [] := rfl
private theorem kgMulAtom_align : Nat.max kgMulAtom.align 4 % 4 = 0 := rfl
#derive_code_word_tree kgMulAtom

private def kgAddAtom : CodeAtom :=
  subAtom 5105 (slice_atom_bytes% kyberKeyGenNeonAtom 0x6c0c 0x18c)
private theorem kgAddAtom_len : kgAddAtom.bytes.length = 0x18c := by decide +kernel
private theorem kgAddAtom_norel : kgAddAtom.relocs = [] := rfl
private theorem kgAddAtom_align : Nat.max kgAddAtom.align 4 % 4 = 0 := rfl
#derive_code_word_tree kgAddAtom

private def kgPostAtom : CodeAtom :=
  subAtom 5106 (slice_atom_bytes% kyberKeyGenNeonAtom 0x6da8 0x80)
private def kgRowZeroAtom : CodeAtom :=
  subAtom 5107 (slice_atom_bytes% kyberKeyGenNeonAtom 0x69f8 0x5c)

private theorem kg_adrp_zeta_reloc :
    AtomSep.ObjLink.relaxableAdrpAddAt kyberKeyGenNeonAtom 0x69d4 =
      some (12#32, { offset := 0x69d4, kind := .adrpHi21, target := .atom zetaAtom.id 0, addend := 134 }) := by
  have hw0 : Arm64.word32OfBytesLE kyberKeyGenNeonAtom.bytes 0x69d4 =
      Arm64.word32OfBytesLE winKgDot 0x30 := kgDot_word32_eq (off := 0x30) (by decide) rfl
  have hw1 : Arm64.word32OfBytesLE kyberKeyGenNeonAtom.bytes (0x69d4 + 4) =
      Arm64.word32OfBytesLE winKgDot 0x34 := kgDot_word32_eq (off := 0x34) (by decide) rfl
  unfold AtomSep.ObjLink.relaxableAdrpAddAt
  rw [hw0, hw1]; decide +kernel

/-- Constant register bundle preserved across the entire `4 × 4` dot-product loop (`+0x69f8 .. +0x6e3c`). -/
private def KgDotConsts (sp zetaBase : BitVec 64) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x29 = sp + 0x63a0#64 ∧ rb.x24 = sp + 0x49d0#64 ∧
  rb.x12 = zetaBase + 134#64 ∧ rb.x13 = 0xf301#64 ∧ rb.x14 = 0x0d01#64 ∧
  rb.x15 = sp + 0x5250#64 ∧ rb.x16 = 0x0549#64 ∧ rb.x17 = 0x5049#64 ∧ rb.x18 = 0x4ebf#64 ∧
  rb.simd.v0 = 0#128 ∧ rb.simd.v1 = dup8x16 0x0400#16 ∧ rb.simd.v2 = dup8x16 0xf2ff#16

private theorem neonThat4Row_spec {a0 a1 a2 a3 s0 s1 s2 s3 e : Poly16}
    {fa fs : Array Poly} {fe : Poly}
    (ha0_b : PolyBounded16 4095 a0) (ha1_b : PolyBounded16 4095 a1)
    (ha2_b : PolyBounded16 4095 a2) (ha3_b : PolyBounded16 4095 a3)
    (hs0_b : PolyBounded16 4095 s0) (hs1_b : PolyBounded16 4095 s1)
    (hs2_b : PolyBounded16 4095 s2) (hs3_b : PolyBounded16 4095 s3)
    (he_b : PolyBounded16 1664 e)
    (ha0_r : PolyRepresents a0 (fa.getD 0 zeroPoly))
    (ha1_r : PolyRepresents a1 (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents a2 (fa.getD 2 zeroPoly))
    (ha3_r : PolyRepresents a3 (fa.getD 3 zeroPoly))
    (hs0_r : PolyRepresents s0 (fs.getD 0 zeroPoly))
    (hs1_r : PolyRepresents s1 (fs.getD 1 zeroPoly))
    (hs2_r : PolyRepresents s2 (fs.getD 2 zeroPoly))
    (hs3_r : PolyRepresents s3 (fs.getD 3 zeroPoly))
    (he_r : PolyRepresents e fe) :
    let out := neonToStdAddBarrett16 (neonDot4Poly16 a0 a1 a2 a3 s0 s1 s2 s3) e
    PolyBounded16 1664 out ∧ PolyRepresents out (polyAdd (vecDotNtt 4 fa fs) fe) := by
  dsimp only [neonToStdAddBarrett16, neonDot4Poly16]
  obtain ⟨_, hdot_r⟩ := neonVecDotNtt4_spec ha0_b ha1_b ha2_b ha3_b hs0_b hs1_b hs2_b hs3_b
    ha0_r ha1_r ha2_r ha3_r hs0_r hs1_r hs2_r hs3_r
  obtain ⟨hstd_b, hstd_r⟩ := polyToStandardDomain_spec hdot_r
  obtain ⟨_, hsum_r⟩ := polyAdd16_spec he_b hstd_b (by omega) he_r hstd_r
  rw [polyAdd_comm_poly fe (vecDotNtt 4 fa fs)] at hsum_r
  exact neonBarrettReducePoly16_spec hsum_r

private theorem dot4_size_256 (a0 a1 a2 a3 s0 s1 s2 s3 : Poly16) :
    (neonDot4Poly16 a0 a1 a2 a3 s0 s1 s2 s3).size = 256 := by
  simp [neonDot4Poly16, polyAdd16]

private theorem ptsTo_pairs8 (addr : BitVec 64) (dq : Dfrac)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 128) :
    ptsTo addr dq
      (((leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) ++
       ((leBytes128 v4 ++ leBytes128 v5) ++ (leBytes128 v6 ++ leBytes128 v7))) =
    (ptsTo addr dq (leBytes128 v0 ++ leBytes128 v1) ∗
     ptsTo (addr + 0x20#64) dq (leBytes128 v2 ++ leBytes128 v3) ∗
     ptsTo (addr + 0x40#64) dq (leBytes128 v4 ++ leBytes128 v5) ∗
     ptsTo (addr + 0x60#64) dq (leBytes128 v6 ++ leBytes128 v7)) := by
  have hp : ∀ a b : BitVec 128, (leBytes128 a ++ leBytes128 b).length = 0x20 := by intro a b; simp
  have hh : ∀ a b c d : BitVec 128,
      ((leBytes128 a ++ leBytes128 b) ++ (leBytes128 c ++ leBytes128 d)).length = 0x40 := by
    intro a b c d; simp
  rw [ptsTo_append (bs1 := (leBytes128 v0 ++ leBytes128 v1) ++ (leBytes128 v2 ++ leBytes128 v3)) (by simp), hh,
      ptsTo_append (bs1 := leBytes128 v0 ++ leBytes128 v1) (by simp), hp,
      ptsTo_append (bs1 := leBytes128 v4 ++ leBytes128 v5) (by simp), hp]
  rw [show (addr + 0x40#64) + 0x20#64 = addr + 0x60#64 by rw [BitVec.add_assoc]; rfl]; sep_perm

private def polyPairsFrom (base : BitVec 64) (f : Fin 32 → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => AtomSep.emp
  | c, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (32 * c)) .full
      (leBytes128 (f ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
       leBytes128 (f ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    polyPairsFrom base f (c + 1) n

private theorem polyPairsFrom_append1 (base : BitVec 64) (f : Fin 32 → BitVec 128) (c : Nat) :
    (polyPairsFrom base f 0 c ∗
     ptsTo (base + BitVec.ofNat 64 (32 * c)) .full
       (leBytes128 (f ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
        leBytes128 (f ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩))) =
    polyPairsFrom base f 0 (c + 1) := by
  suffices ∀ s n,
      (polyPairsFrom base f s n ∗
       ptsTo (base + BitVec.ofNat 64 (32 * (s + n))) .full
         (leBytes128 (f ⟨(2 * (s + n)) % 32, Nat.mod_lt _ (by decide)⟩) ++
          leBytes128 (f ⟨(2 * (s + n) + 1) % 32, Nat.mod_lt _ (by decide)⟩))) =
      polyPairsFrom base f s (n + 1) by
    simpa only [Nat.zero_add] using this 0 c
  intro s n
  induction n generalizing s with
  | zero => dsimp only [polyPairsFrom]; simp only [Nat.add_zero, AtomSep.emp_sepConj, AtomSep.sepConj_emp]
  | succ m ih =>
    have h1 : polyPairsFrom base f s (m + 1) =
        ptsTo (base + BitVec.ofNat 64 (32 * s)) .full
          (leBytes128 (f ⟨(2 * s) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (f ⟨(2 * s + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        polyPairsFrom base f (s + 1) m := rfl
    have h2 : polyPairsFrom base f s (m + 2) =
        ptsTo (base + BitVec.ofNat 64 (32 * s)) .full
          (leBytes128 (f ⟨(2 * s) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (f ⟨(2 * s + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        polyPairsFrom base f (s + 1) (m + 1) := rfl
    rw [h1, h2, AtomSep.sepConj_assoc, show s + (m + 1) = (s + 1) + m by omega, ih (s + 1)]

private theorem ptsTo_poly32Bytes_eq_pairs16 (addr : BitVec 64) (f : Fin 32 → BitVec 128) :
    ptsTo addr .full (poly32Bytes f) = polyPairsFrom addr f 0 16 := by
  rw [ptsTo_poly32Bytes_quarters addr .full f]
  dsimp only [polyQ0Bytes, polyQ1Bytes, polyQ2Bytes, polyQ3Bytes, polyPairsFrom]
  rw [ptsTo_pairs8 addr .full, ptsTo_pairs8 (addr + 0x80#64) .full,
      ptsTo_pairs8 (addr + 0x100#64) .full, ptsTo_pairs8 (addr + 0x180#64) .full]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_emp]
  apply Entails.antisymm <;> sep_perm

private theorem split_zero_2048 (dst : BitVec 64) :
    ptsTo dst .full (List.replicate 0x0800 0#8) =
      (ptsTo dst .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗
       ptsTo (dst + 0x0200#64) .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗
       ptsTo (dst + 0x0400#64) .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗
       ptsTo (dst + 0x0600#64) .full (poly32Bytes (PolyVec128 zeroPoly16))) := by
  have hsplit : List.replicate 0x0800 (0#8) =
      List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++
        (List.replicate 512 0#8 ++ List.replicate 512 0#8)) := by
    rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
  rw [hsplit, ptsTo_append (by simp only [List.length_append, List.length_replicate]; omega), List.length_replicate,
      ptsTo_append (by simp only [List.length_append, List.length_replicate]; omega), List.length_replicate,
      ptsTo_append (by simp only [List.length_replicate]; omega), List.length_replicate,
      replicate512_eq_poly32Bytes_zeroPoly16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem aMat16Sep_to_uninit (sp : BitVec 64) (aMat16 : Fin 4 → Fin 4 → Poly16) :
    aMat16Sep sp .full aMat16 ⊢ |==> ptsToUninit (sp + 0x29d0#64) 0x2000 := by
  have hrows : aMat16Sep sp .full aMat16 =
      (polyVec4Sep (sp + 0x29d0#64) .full (aMat16 0) ∗ polyVec4Sep (sp + 0x31d0#64) .full (aMat16 1) ∗
       polyVec4Sep (sp + 0x39d0#64) .full (aMat16 2) ∗ polyVec4Sep (sp + 0x41d0#64) .full (aMat16 3)) := by
    unfold aMat16Sep polyVec4Sep; simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  rw [hrows]
  have h23 := (AtomSep.sepConj_mono (polyVec4Sep_to_uninit (sp + 0x39d0#64) (aMat16 2))
    (polyVec4Sep_to_uninit (sp + 0x41d0#64) (aMat16 3))).trans (AtomSep.bupd_sepConj _ _)
  have h123 := (AtomSep.sepConj_mono (polyVec4Sep_to_uninit (sp + 0x31d0#64) (aMat16 1)) h23).trans (AtomSep.bupd_sepConj _ _)
  have h0123 := (AtomSep.sepConj_mono (polyVec4Sep_to_uninit (sp + 0x29d0#64) (aMat16 0)) h123).trans (AtomSep.bupd_sepConj _ _)
  rw [show (0x2000 : Nat) = 0x0800 + (0x0800 + (0x0800 + 0x0800)) from rfl,
      ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact h0123

private theorem dup_kgDot_ctx (pl : LinkPlacement) :
    KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      KyberKeyGenLoadedCtx pl := by
  refine (dup_ctx_roData (ctx_kyberKeyGenNeon pl)).trans ?_
  refine (sepConj_mono_left _ (dup_ctx_roData (ctx_zeta pl))).trans ?_
  sep_perm

/-! ## 2. Inner 16-Iteration `ntt_multiply` Loop (`+0x6ae0 .. +0x6c0c`) -/

private def zetaQAt : Fin 4 → List (BitVec 8)
  | 0 => zetaQ0Bytes | 1 => zetaQ1Bytes | 2 => zetaQ2Bytes | 3 => zetaQ3Bytes

private def polyQAt (f : Fin 32 → BitVec 128) : Fin 4 → List (BitVec 8)
  | 0 => polyQ0Bytes f | 1 => polyQ1Bytes f | 2 => polyQ2Bytes f | 3 => polyQ3Bytes f

set_option maxHeartbeats 800000 in
set_option maxRecDepth 200000 in
private theorem kg_mul_q_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x0v x1v x2v x8v x9v x10v x11v : BitVec 64} {a b : Poly16}
    (q : Fin 4) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v)
    (hx3 : rb.x3 = bCur) (hx4 : rb.x4 = aCur)
    (hx5 : rb.x5 = BitVec.ofNat 64 (0x80 * q.val))
    (hx6 : rb.x6 = zetaBase + BitVec.ofNat 64 (134 + 32 * q.val))
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v)
    (hcont : ∀ rb' : MachineRegs,
      KgDotConsts sp zetaBase rb' →
      rb'.x0 = x0v → rb'.x1 = x1v → rb'.x2 = x2v →
      rb'.x3 = bCur → rb'.x4 = aCur →
      (q.val < 3 → rb'.x5 = BitVec.ofNat 64 (0x80 * (q.val + 1)) ∧
                   rb'.x6 = zetaBase + BitVec.ofNat 64 (134 + 32 * (q.val + 1))) →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr kgMulAtom.id + if q.val < 3 then 0#64 else 0x12c#64)
        (CodeAtomLoaded kgMulAtom pl' ∗ regsOwn rb' ∗
         ptsTo (zetaBase + BitVec.ofNat 64 (0x80 + 0x20 * q.val)) .discarded (zetaQAt q) ∗
         ptsTo (aCur + BitVec.ofNat 64 (0x80 * q.val)) .full (polyQAt (PolyVec128 a) q) ∗
         ptsTo (bCur + BitVec.ofNat 64 (0x80 * q.val)) .full (polyQAt (PolyVec128 b) q) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x5250 + 0x80 * q.val)) .full
           (polyQAt (PolyVec128 (neonPolyNttMul16 a b)) q) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgMulAtom.id + 0#64)
      (CodeAtomLoaded kgMulAtom pl' ∗ regsOwn rb ∗
       ptsTo (zetaBase + BitVec.ofNat 64 (0x80 + 0x20 * q.val)) .discarded (zetaQAt q) ∗
       ptsTo (aCur + BitVec.ofNat 64 (0x80 * q.val)) .full (polyQAt (PolyVec128 a) q) ∗
       ptsTo (bCur + BitVec.ofNat 64 (0x80 * q.val)) .full (polyQAt (PolyVec128 b) q) ∗
       ptsTo (sp + BitVec.ofNat 64 (0x5250 + 0x80 * q.val)) .full
         (polyQAt (fun _ => 0#128) q) ∗ R) post := by
  rcases q with ⟨qv, hqv⟩
  rcases hc with ⟨hsp, hfp, hx24, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 hx9 hx10 hx11
  dsimp only at hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx0.symm; cases hx1.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
  cases hx8.symm; cases hx9.symm; cases hx10.symm; cases hx11.symm
  subst hfp hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2
  rcases (by omega : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3) with rfl | rfl | rfl | rfl
  · dsimp only [zetaQAt, polyQAt, Nat.mul_zero, Nat.add_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hx5 hx6 hcont ⊢
    subst hx5 hx6
    rw [ptsTo_zetaQ0_slots, ptsTo_polyQ0_slots, ptsTo_polyQ0_slots, ptsTo_polyQ0_slots]
    iterate 4 (dot_ntt_seg kgMulAtom kgMulAtom_len kgMulAtom_norel kgMulAtom_align to 0x0)
    rw [← ptsTo_zetaQ0_slots, ← ptsTo_polyQ0_slots, ← ptsTo_polyQ0_slots]
    refine finish_mul_q (polyQ0Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 0) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 1) (by decide) ?_ ?_ a b)
      (nttMulPair_swap_step (c := 2) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 3) (by decide) ?_ ?_ a b)) ?_
    any_goals decide +kernel
    exact hcont _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl
  · dsimp only [zetaQAt, polyQAt, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hx5 hx6 hcont ⊢
    subst hx5 hx6
    rw [ptsTo_zetaQ1_slots, ptsTo_polyQ1_slots, ptsTo_polyQ1_slots, ptsTo_polyQ1_slots]
    iterate 4 (dot_ntt_seg kgMulAtom kgMulAtom_len kgMulAtom_norel kgMulAtom_align to 0x0)
    rw [← ptsTo_zetaQ1_slots, ← ptsTo_polyQ1_slots, ← ptsTo_polyQ1_slots]
    refine finish_mul_q (polyQ1Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 4) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 5) (by decide) ?_ ?_ a b)
      (nttMulPair_swap_step (c := 6) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 7) (by decide) ?_ ?_ a b)) ?_
    any_goals decide +kernel
    exact hcont _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl
  · dsimp only [zetaQAt, polyQAt, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hx5 hx6 hcont ⊢
    subst hx5 hx6
    rw [ptsTo_zetaQ2_slots, ptsTo_polyQ2_slots, ptsTo_polyQ2_slots, ptsTo_polyQ2_slots]
    iterate 4 (dot_ntt_seg kgMulAtom kgMulAtom_len kgMulAtom_norel kgMulAtom_align to 0x0)
    rw [← ptsTo_zetaQ2_slots, ← ptsTo_polyQ2_slots, ← ptsTo_polyQ2_slots]
    refine finish_mul_q (polyQ2Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 8) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 9) (by decide) ?_ ?_ a b)
      (nttMulPair_swap_step (c := 10) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 11) (by decide) ?_ ?_ a b)) ?_
    any_goals decide +kernel
    exact hcont _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl rfl
  · dsimp only [zetaQAt, polyQAt, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hx5 hx6 hcont ⊢
    subst hx5 hx6
    rw [ptsTo_zetaQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots, ptsTo_polyQ3_slots]
    dot_ntt_seg kgMulAtom kgMulAtom_len kgMulAtom_norel kgMulAtom_align to 0x12c
    rw [← ptsTo_zetaQ3_slots, ← ptsTo_polyQ3_slots, ← ptsTo_polyQ3_slots]
    refine finish_mul_q (polyQ3Bytes_eq (PolyVec128 (neonPolyNttMul16 a b))
      (nttMulPair_swap_step (c := 12) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 13) (by decide) ?_ ?_ a b)
      (nttMulPair_swap_step (c := 14) (by decide) ?_ ?_ a b) (nttMulPair_swap_step (c := 15) (by decide) ?_ ?_ a b)) ?_
    any_goals decide +kernel
    exact hcont _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl (fun h => absurd h (by decide)) rfl rfl rfl rfl rfl

private theorem kg_mul_all_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x0v x1v x2v x8v x9v x10v x11v : BitVec 64} {a b : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v)
    (hx3 : rb.x3 = bCur) (hx4 : rb.x4 = aCur)
    (hx5 : rb.x5 = 0#64) (hx6 : rb.x6 = zetaBase + 134#64)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v)
    (hcont : ∀ rb' : MachineRegs,
      KgDotConsts sp zetaBase rb' →
      rb'.x0 = x0v → rb'.x1 = x1v → rb'.x2 = x2v →
      rb'.x3 = bCur → rb'.x4 = aCur →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr kgMulAtom.id + 0x12c#64)
        (CodeAtomLoaded kgMulAtom pl' ∗ regsOwn rb' ∗
         zetaQuartersSep zetaBase ∗
         ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
         ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgMulAtom.id + 0#64)
      (CodeAtomLoaded kgMulAtom pl' ∗ regsOwn rb ∗
       zetaQuartersSep zetaBase ∗
       ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes (fun _ => 0#128)) ∗ R) post := by
  unfold zetaQuartersSep
  rw [ptsTo_poly32Bytes_quarters aCur .full (PolyVec128 a),
      ptsTo_poly32Bytes_quarters bCur .full (PolyVec128 b),
      ptsTo_poly32Bytes_quarters (sp + 0x5250#64) .full (fun _ => 0#128)]
  have hs : ∀ o : BitVec 64, (sp + 0x5250#64) + o = sp + (0x5250#64 + o) := fun _ => BitVec.add_assoc ..
  simp only [hs, BitVec.reduceAdd]
  refine Reaches.mono_pre (by dsimp only [zetaQAt, polyQAt, Fin.val_zero, Nat.mul_zero, BitVec.add_zero]; sep_cancel; exact Entails.refl _)
    (kg_mul_q_ok (a := a) (b := b) 0 hc hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx8 hx9 hx10 hx11
      fun r1 c1 x0_1 x1_1 x2_1 x3_1 x4_1 h56_1 x8_1 x9_1 x10_1 x11_1 _ => ?_)
  refine Reaches.mono_pre (by dsimp only [zetaQAt, polyQAt]; sep_cancel; exact Entails.refl _)
    (kg_mul_q_ok (a := a) (b := b) 1 c1 x0_1 x1_1 x2_1 x3_1 x4_1 (h56_1 (by decide)).1 (h56_1 (by decide)).2
      x8_1 x9_1 x10_1 x11_1 fun r2 c2 x0_2 x1_2 x2_2 x3_2 x4_2 h56_2 x8_2 x9_2 x10_2 x11_2 _ => ?_)
  refine Reaches.mono_pre (by dsimp only [zetaQAt, polyQAt]; sep_cancel; exact Entails.refl _)
    (kg_mul_q_ok (a := a) (b := b) 2 c2 x0_2 x1_2 x2_2 x3_2 x4_2 (h56_2 (by decide)).1 (h56_2 (by decide)).2
      x8_2 x9_2 x10_2 x11_2 fun r3 c3 x0_3 x1_3 x2_3 x3_3 x4_3 h56_3 x8_3 x9_3 x10_3 x11_3 _ => ?_)
  refine Reaches.mono_pre (by dsimp only [zetaQAt, polyQAt]; sep_cancel; exact Entails.refl _)
    (kg_mul_q_ok (a := a) (b := b) 3 c3 x0_3 x1_3 x2_3 x3_3 x4_3 (h56_3 (by decide)).1 (h56_3 (by decide)).2
      x8_3 x9_3 x10_3 x11_3 fun r4 c4 x0_4 x1_4 x2_4 x3_4 x4_4 _ x8_4 x9_4 x10_4 x11_4 v3_4 => ?_)
  have hgoal := hcont r4 c4 x0_4 x1_4 x2_4 x3_4 x4_4 x8_4 x9_4 x10_4 x11_4 v3_4
  unfold zetaQuartersSep at hgoal
  rw [ptsTo_poly32Bytes_quarters aCur .full (PolyVec128 a),
      ptsTo_poly32Bytes_quarters bCur .full (PolyVec128 b),
      ptsTo_poly32Bytes_quarters (sp + 0x5250#64) .full (PolyVec128 (neonPolyNttMul16 a b))] at hgoal
  simp only [hs, BitVec.reduceAdd] at hgoal
  simp only [zetaQAt, polyQAt, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero]
  exact Reaches.mono_pre (by sep_cancel) hgoal

/-! ## 3. Inner Column Driver (`+0x6a54 .. +0x6d9c`: Scratch Zero + `ntt_multiply` + Accumulate) -/

set_option maxHeartbeats 400000 in
private theorem kg_scratch_zero_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase aCur bCur : BitVec 64}
    {x0v x1v x2v x8v x9v x10v x11v : BitVec 64} (sInit : Fin 32 → BitVec 128)
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = x2v)
    (hx3 : rb.x3 = bCur) (hx4 : rb.x4 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v)
    (hcont : ∀ rb' : MachineRegs,
      KgDotConsts sp zetaBase rb' →
      rb'.x0 = x0v → rb'.x1 = x1v + 0x200#64 → rb'.x2 = x2v →
      rb'.x3 = bCur → rb'.x4 = aCur →
      rb'.x5 = 0#64 → rb'.x6 = zetaBase + 134#64 →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
      Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x0e8#64)
        (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes (fun _ => 0#128)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x05c#64)
      (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes sInit) ∗ R) post := by
  refine reaches_enter_named_subAtom kgScratchZeroAtom rfl kgBodyAtom_len
    (start := 0x05c) (len := 0x8c) (by decide +kernel) fun plZ hlinkZ => ?_
  have hsp_al : ((sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 sp).mpr hsp16
  rcases hc with ⟨hsp, hfp, hx24, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10 hx11
  dsimp only at hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx0.symm; cases hx1.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
  cases hx8.symm; cases hx9.symm; cases hx10.symm; cases hx11.symm
  subst hfp hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2
  rw [ptsTo_poly32_slots]
  dot_ntt_seg kgScratchZeroAtom kgScratchZeroAtom_len kgScratchZeroAtom_norel
    kgScratchZeroAtom_align to 0x8c
  rw [ptsTo_poly32_slots_tail (f := fun _ => 0#128)]
  refine reaches_exit_named_subAtom kgScratchZeroAtom rfl hlinkZ (endOff := 0x0e8) (by decide)
    (hcont _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem kg_col_add_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr aCur bCur : BitVec 64}
    {x0v x1v x8v x9v x10v x11v : BitVec 64} {prod acc : Poly16}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx1 : rb.x1 = x1v + 0x200#64) (hx2 : rb.x2 = accPtr)
    (hx3 : rb.x3 = bCur) (hx4 : rb.x4 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hj_case :
      (x1v = 0#64 ∨ x1v = 0x200#64 ∨ x1v = 0x400#64) ∧
        (∀ rb' : MachineRegs,
          KgDotConsts sp zetaBase rb' →
          rb'.x0 = x0v → rb'.x1 = x1v + 0x200#64 → rb'.x2 = accPtr →
          rb'.x3 = bCur + 0x200#64 → rb'.x4 = aCur + 0x200#64 →
          rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x05c#64)
            (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
             ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post)
      ∨
      x1v = 0x600#64 ∧
        (∀ rb' : MachineRegs,
          KgDotConsts sp zetaBase rb' →
          rb'.x0 = x0v → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x3a4#64)
            (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
             ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post)) :
    Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x214#64)
      (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post := by
  have hadd_body : ∀ (hnext : ∀ rb1 : MachineRegs,
      KgDotConsts sp zetaBase rb1 →
      rb1.x0 = x0v → rb1.x1 = x1v + 0x200#64 → rb1.x2 = accPtr →
      rb1.x3 = bCur + 0x200#64 → rb1.x4 = aCur + 0x200#64 →
      rb1.x8 = x8v → rb1.x9 = x9v → rb1.x10 = x10v → rb1.x11 = x11v →
      rb1.simd.v3 = dup8x16 0x0d01#16 →
      rb1.pstate = subPState (x1v + 0x200#64) 0x800#64 →
      Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x3a0#64)
        (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb1 ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 prod acc))) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post),
      Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x214#64)
        (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 prod)) ∗ R) post := by
    intro hnext
    refine reaches_enter_named_subAtom kgAddAtom rfl kgBodyAtom_len
      (start := 0x214) (len := 0x18c) (by decide +kernel) fun plA hlinkA => ?_
    have hsp_al : ((sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 sp).mpr hsp16
    rcases hc with ⟨hsp, hfp, hx24, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
    cases rb; rename_i simd; cases simd
    dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10 hx11
    dsimp only at hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3 ⊢
    cases hsp.symm; cases hx0.symm; cases hx2.symm; cases hx3.symm; cases hx4.symm
    cases hx8.symm; cases hx9.symm; cases hx10.symm; cases hx11.symm
    subst hfp hx1 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3
    rw [ptsTo_poly32_slots, ptsTo_poly32_slots]
    dot_ntt_seg kgAddAtom kgAddAtom_len kgAddAtom_norel kgAddAtom_align to 0x08
    generalize hpst : Arm64.PState.mk _ _ _ _ = pst
    dot_ntt_seg kgAddAtom kgAddAtom_len kgAddAtom_norel kgAddAtom_align to 0x18c
    subst hpst
    rw [ptsTo_fold_poly32_tail, ptsTo_poly32_slots_tail, poly32Bytes_add_eq prod acc]
    refine reaches_exit_named_subAtom kgAddAtom rfl hlinkA (endOff := 0x3a0) (by decide)
      (hnext _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  refine hadd_body fun rb1 hc1 h0_1 h1_1 h2_1 h3_1 h4_1 h8_1 h9_1 h10_1 h11_1 hv3_1 hpst => ?_
  rcases hc1 with ⟨hsp, hfp, hx24, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb1; rename_i simd1; cases simd1
  dsimp only at hsp hfp h0_1 h1_1 h2_1 h3_1 h4_1 h8_1 h9_1 h10_1 h11_1
  dsimp only at hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3_1 hpst ⊢
  cases hsp.symm; cases h0_1.symm; cases h2_1.symm; cases h8_1.symm; cases h9_1.symm; cases h10_1.symm; cases h11_1.symm
  subst hfp h1_1 h3_1 h4_1 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3_1 hpst
  rcases hj_case with ⟨hx1_lt, hcont_lt⟩ | ⟨rfl, hcont_eq⟩
  · have _hne : (x1v + 0x200#64 != 0x800#64) = true := by
      rcases hx1_lt with rfl | rfl | rfl <;> decide
    sym_branch _hbr; refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm)
      (hcont_lt rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · sym_branch _hbr; refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm)
      (hcont_eq rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl rfl rfl rfl rfl rfl)

private theorem kg_col_iter_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr aCur bCur : BitVec 64}
    {x0v x1v x8v x9v x10v x11v : BitVec 64} {a b acc : Poly16} {sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx1 : rb.x1 = x1v) (hx2 : rb.x2 = accPtr)
    (hx3 : rb.x3 = bCur) (hx4 : rb.x4 = aCur)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v)
    (hj_case :
      (x1v = 0#64 ∨ x1v = 0x200#64 ∨ x1v = 0x400#64) ∧
        (∀ rb' : MachineRegs,
          KgDotConsts sp zetaBase rb' →
          rb'.x0 = x0v → rb'.x1 = x1v + 0x200#64 → rb'.x2 = accPtr →
          rb'.x3 = bCur + 0x200#64 → rb'.x4 = aCur + 0x200#64 →
          rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x05c#64)
            (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗ zetaQuartersSep zetaBase ∗
             ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
             ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
             ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post)
      ∨
      x1v = 0x600#64 ∧
        (∀ rb' : MachineRegs,
          KgDotConsts sp zetaBase rb' →
          rb'.x0 = x0v → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
          rb'.simd.v3 = dup8x16 0x0d01#16 →
          Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x3a4#64)
            (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗ zetaQuartersSep zetaBase ∗
             ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
             ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
             ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
             ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R) post)) :
    Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x05c#64)
      (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb ∗ zetaQuartersSep zetaBase ∗
       ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes sInit) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (kg_scratch_zero_ok sInit
      (R := zetaQuartersSep zetaBase ∗ ptsTo aCur .full (poly32Bytes (PolyVec128 a)) ∗
        ptsTo bCur .full (poly32Bytes (PolyVec128 b)) ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗ R)
      hsp16 hc hx0 hx1 hx2 hx3 hx4 hx8 hx9 hx10 hx11
      fun rbZ hcZ h0Z h1Z h2Z h3Z h4Z h5Z h6Z h8Z h9Z h10Z h11Z => ?_)
  refine reaches_enter_named_subAtom kgMulAtom rfl kgBodyAtom_len
    (start := 0x0e8) (len := 0x12c) (by decide +kernel) fun plM hlinkM => ?_
  refine Reaches.mono_pre (by sep_perm)
    (kg_mul_all_ok (R := CodeAtomLoaded kgBodyAtom pl' ∗
        ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗ R)
      (aCur := aCur) (bCur := bCur) (a := a) (b := b)
      hcZ h0Z h1Z h2Z h3Z h4Z h5Z h6Z h8Z h9Z h10Z h11Z
      fun rbM hcM h0M h1M h2M h3M h4M h8M h9M h10M h11M hv3M => ?_)
  refine reaches_exit_named_subAtom kgMulAtom rfl hlinkM (endOff := 0x214) (by decide) ?_ (by sep_perm)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (kg_col_add_ok (prod := neonPolyNttMul16 a b) (acc := acc)
      hsp16 hcM h0M h1M h2M h3M h4M h8M h9M h10M h11M hv3M ?_)
  rcases hj_case with ⟨hx1_lt, hcont_lt⟩ | ⟨hx1_eq, hcont_eq⟩
  · exact Or.inl ⟨hx1_lt, fun rb' hc' h0' h1' h2' h3' h4' h8' h9' h10' h11' hv3' =>
      Reaches.mono_pre (by sep_perm) (hcont_lt rb' hc' h0' h1' h2' h3' h4' h8' h9' h10' h11' hv3')⟩
  · exact Or.inr ⟨hx1_eq, fun rb' hc' h0' h8' h9' h10' h11' hv3' =>
      Reaches.mono_pre (by sep_perm) (hcont_eq rb' hc' h0' h8' h9' h10' h11' hv3')⟩

/-! ## 4. Post-Dot 16-Iteration `to_standard_domain + add eHat + Barrett` Loop (`+0x6da8 .. +0x6e28`) -/

set_option maxHeartbeats 400000 in
private theorem kg_post_body_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase curAcc curE cnt : BitVec 64}
    {x0v x8v x9v x10v x11v : BitVec 64} {vDot0 vDot1 vE0 vE1 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx1 : rb.x1 = curAcc + 0x10#64) (hx2 : rb.x2 = curE + 0x10#64)
    (hx3 : rb.x3 = cnt) (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v)
    (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgDotConsts sp zetaBase rb' →
      rb'.x0 = x0v → rb'.x1 = curAcc + 0x30#64 → rb'.x2 = curE + 0x30#64 →
      rb'.x3 = cnt - 1#64 → rb'.pstate = subPState cnt 1#64 →
      rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
      rb'.simd.v3 = dup8x16 0x0d01#16 →
      Reaches onExit (pl'.atomAddr kgPostAtom.id + 0x07c#64)
        (CodeAtomLoaded kgPostAtom pl' ∗ regsOwn rb' ∗
         ptsTo curAcc .full
           (leBytes128 (vecToStdAddBarrett vDot0 vE0) ++
            leBytes128 (vecToStdAddBarrett vDot1 vE1)) ∗
         ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgPostAtom.id + 0#64)
      (CodeAtomLoaded kgPostAtom pl' ∗ regsOwn rb ∗
       ptsTo curAcc .full (leBytes128 vDot0 ++ leBytes128 vDot1) ∗
       ptsTo curE .full (leBytes128 vE0 ++ leBytes128 vE1) ∗ R) post := by
  rcases hc with ⟨hsp, hfp, hx24, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx1 hx2 hx3 hx8 hx9 hx10 hx11
  dsimp only at hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3 ⊢
  cases hsp.symm; cases hx0.symm; cases hx3.symm; cases hx8.symm; cases hx9.symm
  cases hx10.symm; cases hx11.symm
  subst hfp hx1 hx2 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x00c
  simp +zetaDelta only [readReg64_zr16, readReg64_zr17, trunc16_0549, trunc16_5049]
  ntt768_chunk_steps (chunk := 16, latch := false) to 0x024
  simp only [readReg64_zr18, trunc16_4ebf]
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x074
  detach_let_vals
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x07c
  refine mono_ptsTo_bytes (ptr := curAcc) (dq := .full)
    (bs2 := leBytes128 (vecToStdAddBarrett vDot0 vE0) ++
            leBytes128 (vecToStdAddBarrett vDot1 vE1)) ?_ ?_
  · subst_detached_lets; rfl
  · refine with_goal_regs ?_; intro rb'
    exact Reaches.mono_pre (by sep_perm)
      (hcont rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl (by change (curAcc + 0x10#64) + 0x20#64 = _; rw [BitVec.add_assoc]; rfl)
        (by change (curE + 0x10#64) + 0x20#64 = _; rw [BitVec.add_assoc]; rfl)
        rfl rfl rfl rfl rfl rfl rfl)

attribute [local irreducible] vecToStdAddBarrett

private theorem kg_post_from {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr ePtr x0v x8v x9v x10v x11v : BitVec 64}
    {fDot fE : Fin 32 → BitVec 128} {R : SepProp} {post : BitVec 64 → SepProp}
    (k : Nat) (hk_pos : 0 < k) (hk : k ≤ 16) (rb : MachineRegs)
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v)
    (hx1 : rb.x1 = accPtr + BitVec.ofNat 64 (32 * (16 - k)) + 0x10#64)
    (hx2 : rb.x2 = ePtr + BitVec.ofNat 64 (32 * (16 - k)) + 0x10#64)
    (hx3 : rb.x3 = BitVec.ofNat 64 k)
    (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v) (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v)
    (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgDotConsts sp zetaBase rb' →
      rb'.x0 = x0v → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
      Reaches onExit (pl'.atomAddr kgPostAtom.id + 0x080#64)
        (CodeAtomLoaded kgPostAtom pl' ∗ regsOwn rb' ∗
         polyPairsFrom accPtr (fun i => vecToStdAddBarrett (fDot i) (fE i)) 0 16 ∗
         polyPairsFrom ePtr fE 0 16 ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgPostAtom.id + 0#64)
      (CodeAtomLoaded kgPostAtom pl' ∗ regsOwn rb ∗
       polyPairsFrom accPtr (fun i => vecToStdAddBarrett (fDot i) (fE i)) 0 (16 - k) ∗
       polyPairsFrom accPtr fDot (16 - k) k ∗
       polyPairsFrom ePtr fE 0 (16 - k) ∗
       polyPairsFrom ePtr fE (16 - k) k ∗ R) post := by
  induction k generalizing rb with
  | zero => omega
  | succ k' ih =>
    dsimp only [polyPairsFrom]
    refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
      (kg_post_body_ok (curAcc := accPtr + BitVec.ofNat 64 (32 * (16 - (k' + 1))))
        (curE := ePtr + BitVec.ofNat 64 (32 * (16 - (k' + 1))))
        (cnt := BitVec.ofNat 64 (k' + 1)) hc hx0 hx1 hx2 hx3 hx8 hx9 hx10 hx11 hv3
        fun rb1 hc1 h0 h1 h2 h3 hps h8 h9 h10 h11 hv3_1 => ?_)
    rcases hc1 with ⟨hsp, hfp, hx24, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
    cases rb1; rename_i simd1; cases simd1
    dsimp only at hsp hfp h0 h1 h2 h3 hps h8 h9 h10 h11
    dsimp only at hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3_1 ⊢
    cases hsp.symm; cases h0.symm; cases h8.symm; cases h9.symm; cases h10.symm; cases h11.symm
    subst hfp h1 h2 h3 hps hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 hv3_1
    have hstep : 16 - (k' + 1) + 1 = 16 - k' := by omega
    by_cases hk0 : k' = 0
    · subst hk0
      sym_branch _hbr; refine with_goal_regs ?_; intro rb'
      refine Reaches.mono_pre ?_
        (hcont rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl rfl)
      have ha := polyPairsFrom_append1 accPtr (fun i => vecToStdAddBarrett (fDot i) (fE i)) 15
      have he := polyPairsFrom_append1 ePtr fE 15
      rw [show (16 - (0 + 1) : Nat) = 15 from rfl] at *
      rw [← ha, ← he]; sep_perm
    · have hnz : (BitVec.ofNat 64 (k' + 1) != 1#64) = true := by
        simp only [bne, beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
        intro heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this
        have h1 : (k' + 1) % 2 ^ 64 = k' + 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1] at this; omega
      sym_branch _hbr
      refine with_goal_regs ?_; intro rb'
      have hadv : ∀ base : BitVec 64,
          base + BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 0x30#64 =
          base + BitVec.ofNat 64 (32 * (16 - k')) + 0x10#64 := fun base => by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 0x30#64 =
            BitVec.ofNat 64 (32 * (16 - k')) + 0x10#64 by
          rw [show (0x30#64 : BitVec 64) = BitVec.ofNat 64 32 + 0x10#64 from rfl,
              ← BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * (16 - (k' + 1)) + 32 = 32 * (16 - k') by omega],
            ← BitVec.add_assoc]
      have hcnt : BitVec.ofNat 64 (k' + 1) - 1#64 = BitVec.ofNat 64 k' := by
        rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      refine Reaches.mono_pre ?_
        (ih (by omega) (by omega) rb'
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rfl (hadv accPtr) (hadv ePtr) hcnt rfl rfl rfl rfl rfl)
      rw [← hstep,
          ← polyPairsFrom_append1 accPtr (fun i => vecToStdAddBarrett (fDot i) (fE i)) (16 - (k' + 1)),
          ← polyPairsFrom_append1 ePtr fE (16 - (k' + 1))]
      sep_perm

private theorem kg_post_all_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr ePtr x0v x8v x9v x10v x11v : BitVec 64}
    {dot e : Poly16} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hd : dot.size = 256)
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx1 : rb.x1 = accPtr + 0x10#64) (hx2 : rb.x2 = ePtr + 0x10#64)
    (hx3 : rb.x3 = 0x10#64) (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = x9v)
    (hx10 : rb.x10 = x10v) (hx11 : rb.x11 = x11v) (hv3 : rb.simd.v3 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      KgDotConsts sp zetaBase rb' →
      rb'.x0 = x0v → rb'.x8 = x8v → rb'.x9 = x9v → rb'.x10 = x10v → rb'.x11 = x11v →
      Reaches onExit (pl'.atomAddr kgPostAtom.id + 0x080#64)
        (CodeAtomLoaded kgPostAtom pl' ∗ regsOwn rb' ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 dot e))) ∗
         ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgPostAtom.id + 0#64)
      (CodeAtomLoaded kgPostAtom pl' ∗ regsOwn rb ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 dot)) ∗
       ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post := by
  rw [ptsTo_poly32Bytes_eq_pairs16 accPtr (PolyVec128 dot),
      ptsTo_poly32Bytes_eq_pairs16 ePtr (PolyVec128 e)]
  have h0 : ∀ b f, polyPairsFrom b f 0 0 = AtomSep.emp := fun _ _ => rfl
  refine Reaches.mono_pre (by rw [Nat.sub_self, h0 accPtr, h0 ePtr]; simp only [AtomSep.emp_sepConj]; sep_perm)
    (kg_post_from (fDot := PolyVec128 dot) (fE := PolyVec128 e) 16 (by decide) (by decide) rb hc
      hx0 (by simpa using hx1) (by simpa using hx2) hx3 hx8 hx9 hx10 hx11 hv3
      fun rb' hc' h0' h8' h9' h10' h11' => ?_)
  have hfn : (fun i => vecToStdAddBarrett (PolyVec128 dot i) (PolyVec128 e i)) =
      PolyVec128 (neonToStdAddBarrett16 dot e) := funext fun i => vecToStdAddBarrett_eq dot e hd i
  rw [hfn, ← ptsTo_poly32Bytes_eq_pairs16 accPtr, ← ptsTo_poly32Bytes_eq_pairs16 ePtr]
  exact Reaches.mono_pre (by sep_cancel) (hcont rb' hc' h0' h8' h9' h10' h11')

/-! ## 5. Outer Row Driver (`+0x69f8 .. +0x6e3c`) & Setup (`+0x69a4 .. +0x69f8`) -/

set_option maxHeartbeats 400000 in
private theorem kg_row_zero_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr aRowPtr ePtr x0v x8v : BitVec 64}
    {accInit : Fin 32 → BitVec 128} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = aRowPtr)
    (hx10 : rb.x10 = ePtr + 0x10#64) (hx11 : rb.x11 = accPtr + 0x10#64)
    (hacc_ptr : sp + 0x49d0#64 + (x0v <<< 9) = accPtr)
    (hcont : ∀ rb' : MachineRegs,
      KgDotConsts sp zetaBase rb' →
      rb'.x0 = x0v + 1#64 → rb'.x1 = 0#64 → rb'.x2 = accPtr →
      rb'.x3 = sp + 0x21d0#64 → rb'.x4 = aRowPtr →
      rb'.x8 = x8v + 0x800#64 → rb'.x9 = aRowPtr →
      rb'.x10 = ePtr + 0x10#64 → rb'.x11 = accPtr + 0x10#64 →
      Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x05c#64)
        (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0#64)
      (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb ∗
       ptsTo accPtr .full (poly32Bytes accInit) ∗ R) post := by
  refine reaches_enter_named_subAtom kgRowZeroAtom rfl kgBodyAtom_len
    (start := 0x000) (len := 0x5c) (by decide +kernel) fun plR hlinkR => ?_
  rcases hc with ⟨hsp, hfp, hx24, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hv0, hv1, hv2⟩
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp hx0 hx8 hx9 hx10 hx11
  dsimp only at hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2 ⊢
  cases hsp.symm; cases hx0.symm; cases hx8.symm; cases hx9.symm
  subst hfp hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx17 hx18 hx24 hv0 hv1 hv2
  rw [ptsTo_poly32Bytes_eq_pairs16 accPtr accInit]; dsimp only [polyPairsFrom]
  simp only [Nat.reduceMul, BitVec.add_zero, AtomSep.sepConj_emp]
  ntt768_chunk_steps (latch := false) to 0x01c
  simp only [bv64_add_eq, hacc_ptr]
  ntt768_chunk_steps (latch := false) to 0x05c
  refine with_goal_regs ?_; intro rb'
  have hgoal := hcont rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by simp +zetaDelta) rfl rfl (by simp +zetaDelta [BitVec.add_assoc]) rfl (by simp +zetaDelta) rfl rfl rfl
  have hexit : Reaches onExit (plR.atomAddr kgRowZeroAtom.id + 0x05c#64)
      (CodeAtomLoaded kgRowZeroAtom plR ∗ regsOwn rb' ∗ CodeAtomLoaded kgBodyAtom pl' ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 zeroPoly16)) ∗ R) post :=
    reaches_exit_named_subAtom kgRowZeroAtom rfl hlinkR (rb' := rb') (stopOff := 0x05c)
      (endOff := 0x05c) (by decide) hgoal rfl
  rw [← replicate512_eq_poly32Bytes_zeroPoly16, ← poly32Bytes_zero, fromSeed_poly32Bytes_eq,
      ptsTo_poly32Bytes_eq_pairs16 accPtr (fun _ => 0#128)] at hexit
  dsimp only [polyPairsFrom] at hexit
  simp only [Nat.reduceMul, BitVec.add_zero, AtomSep.sepConj_emp] at hexit
  exact Reaches.mono_pre (by sep_perm) hexit

set_option maxHeartbeats 400000 in
private theorem kg_row_iter_ok {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp zetaBase accPtr aRowPtr ePtr x0v x8v : BitVec 64}
    {a0 a1 a2 a3 s0 s1 s2 s3 e : Poly16} {accInit sInit : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hc : KgDotConsts sp zetaBase rb)
    (hx0 : rb.x0 = x0v) (hx8 : rb.x8 = x8v) (hx9 : rb.x9 = aRowPtr)
    (hx10 : rb.x10 = ePtr + 0x10#64) (hx11 : rb.x11 = accPtr + 0x10#64)
    (hacc_ptr : sp + 0x49d0#64 + (x0v <<< 9) = accPtr)
    (hrow_case :
      (x8v = 0#64 ∨ x8v = 0x800#64 ∨ x8v = 0x1000#64) ∧
        (∀ rb' : MachineRegs,
          KgDotConsts sp zetaBase rb' →
          rb'.x0 = x0v + 1#64 → rb'.x8 = x8v + 0x800#64 →
          rb'.x9 = aRowPtr + 0x800#64 → rb'.x10 = ePtr + 0x210#64 → rb'.x11 = accPtr + 0x210#64 →
          Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0#64)
            (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗ zetaQuartersSep zetaBase ∗
             ptsTo accPtr .full
               (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 (neonDot4Poly16 a0 a1 a2 a3 s0 s1 s2 s3) e))) ∗
             ptsTo aRowPtr .full (poly32Bytes (PolyVec128 a0)) ∗
             ptsTo (aRowPtr + 0x200#64) .full (poly32Bytes (PolyVec128 a1)) ∗
             ptsTo (aRowPtr + 0x400#64) .full (poly32Bytes (PolyVec128 a2)) ∗
             ptsTo (aRowPtr + 0x600#64) .full (poly32Bytes (PolyVec128 a3)) ∗
             polyVec4Sep (sp + 0x21d0#64) .full (fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3) ∗
             ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a3 s3))) ∗
             ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post)
      ∨
      x8v = 0x1800#64 ∧
        (∀ rb' : MachineRegs,
          rb'.sp = sp → rb'.x29 = sp + 0x63a0#64 →
          Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0x444#64)
            (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb' ∗ zetaQuartersSep zetaBase ∗
             ptsTo accPtr .full
               (poly32Bytes (PolyVec128 (neonToStdAddBarrett16 (neonDot4Poly16 a0 a1 a2 a3 s0 s1 s2 s3) e))) ∗
             ptsTo aRowPtr .full (poly32Bytes (PolyVec128 a0)) ∗
             ptsTo (aRowPtr + 0x200#64) .full (poly32Bytes (PolyVec128 a1)) ∗
             ptsTo (aRowPtr + 0x400#64) .full (poly32Bytes (PolyVec128 a2)) ∗
             ptsTo (aRowPtr + 0x600#64) .full (poly32Bytes (PolyVec128 a3)) ∗
             polyVec4Sep (sp + 0x21d0#64) .full (fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3) ∗
             ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a3 s3))) ∗
             ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post)) :
    Reaches onExit (pl'.atomAddr kgBodyAtom.id + 0#64)
      (CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rb ∗ zetaQuartersSep zetaBase ∗
       ptsTo accPtr .full (poly32Bytes accInit) ∗
       ptsTo aRowPtr .full (poly32Bytes (PolyVec128 a0)) ∗
       ptsTo (aRowPtr + 0x200#64) .full (poly32Bytes (PolyVec128 a1)) ∗
       ptsTo (aRowPtr + 0x400#64) .full (poly32Bytes (PolyVec128 a2)) ∗
       ptsTo (aRowPtr + 0x600#64) .full (poly32Bytes (PolyVec128 a3)) ∗
       polyVec4Sep (sp + 0x21d0#64) .full (fun j => match j with | 0 => s0 | 1 => s1 | 2 => s2 | 3 => s3) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes sInit) ∗
       ptsTo ePtr .full (poly32Bytes (PolyVec128 e)) ∗ R) post := by
  unfold polyVec4Sep; dsimp only
  simp only [fromSeed_poly32Bytes_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (kg_row_zero_ok hc hx0 hx8 hx9 hx10 hx11 hacc_ptr
      fun rbZ hcZ h0Z h1Z h2Z h3Z h4Z h8Z h9Z h10Z h11Z => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (kg_col_iter_ok (accPtr := accPtr) (aCur := aRowPtr) (bCur := sp + 0x21d0#64)
      (a := a0) (b := s0) (acc := zeroPoly16) (sInit := sInit) hsp16
      hcZ h0Z h1Z h2Z h3Z h4Z h8Z h9Z h10Z h11Z
      (Or.inl ⟨Or.inl rfl, fun r1 c1 x0_1 x1_1 x2_1 x3_1 x4_1 x8_1 x9_1 x10_1 x11_1 _ => ?_⟩))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at x3_1
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (kg_col_iter_ok (accPtr := accPtr) (aCur := aRowPtr + 0x200#64) (bCur := sp + 0x23d0#64)
      (a := a1) (b := s1) (acc := polyAdd16 (neonPolyNttMul16 a0 s0) zeroPoly16)
      (sInit := PolyVec128 (neonPolyNttMul16 a0 s0)) hsp16
      c1 x0_1 x1_1 x2_1 x3_1 x4_1 x8_1 x9_1 x10_1 x11_1
      (Or.inl ⟨Or.inr (Or.inl rfl), fun r2 c2 x0_2 x1_2 x2_2 x3_2 x4_2 x8_2 x9_2 x10_2 x11_2 _ => ?_⟩))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at x3_2 x4_2
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (kg_col_iter_ok (accPtr := accPtr) (aCur := aRowPtr + 0x400#64) (bCur := sp + 0x25d0#64)
      (a := a2) (b := s2)
      (acc := polyAdd16 (neonPolyNttMul16 a1 s1) (polyAdd16 (neonPolyNttMul16 a0 s0) zeroPoly16))
      (sInit := PolyVec128 (neonPolyNttMul16 a1 s1)) hsp16
      c2 x0_2 x1_2 x2_2 x3_2 x4_2 x8_2 x9_2 x10_2 x11_2
      (Or.inl ⟨Or.inr (Or.inr rfl), fun r3 c3 x0_3 x1_3 x2_3 x3_3 x4_3 x8_3 x9_3 x10_3 x11_3 _ => ?_⟩))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at x3_3 x4_3
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (kg_col_iter_ok (accPtr := accPtr) (aCur := aRowPtr + 0x600#64) (bCur := sp + 0x27d0#64)
      (a := a3) (b := s3)
      (acc := polyAdd16 (neonPolyNttMul16 a2 s2)
        (polyAdd16 (neonPolyNttMul16 a1 s1) (polyAdd16 (neonPolyNttMul16 a0 s0) zeroPoly16)))
      (sInit := PolyVec128 (neonPolyNttMul16 a2 s2)) hsp16
      c3 x0_3 x1_3 x2_3 x3_3 x4_3 x8_3 x9_3 x10_3 x11_3
      (Or.inr ⟨rfl, fun rbPost hcP h0P h8P h9P h10P h11P hv3P => ?_⟩))
  rw [dot4_accum_from_zero a0 a1 a2 a3 s0 s1 s2 s3]
  let dot := neonDot4Poly16 a0 a1 a2 a3 s0 s1 s2 s3
  rcases hcP with ⟨hspP, hfpP, hx24P, hx12P, hx13P, hx14P, hx15P, hx16P, hx17P, hx18P, hv0P, hv1P, hv2P⟩
  cases rbPost; rename_i simdP; cases simdP
  dsimp only at hspP hfpP h0P h8P h9P h10P h11P hx12P hx13P hx14P hx15P hx16P hx17P hx18P hx24P hv0P hv1P hv2P hv3P ⊢
  cases hspP.symm; cases h9P.symm
  subst hfpP h0P h8P h10P h11P hx12P hx13P hx14P hx15P hx16P hx17P hx18P hx24P hv0P hv1P hv2P hv3P
  ntt768_chunk_steps (latch := false) to 0x3b0
  refine with_goal_regs ?_; intro rbPrePost
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_named_subAtom (atom := kgBodyAtom) (pl := pl') (rb := rbPrePost)
      kgPostAtom rfl kgBodyAtom_len (start := 0x3b0) (len := 0x080) (by decide +kernel)
      fun plPost hlinkPost => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (kg_post_all_ok (pl' := plPost) (sp := sp) (zetaBase := zetaBase)
      (accPtr := accPtr) (ePtr := ePtr) (x0v := x0v + 1#64) (x8v := x8v + 0x800#64)
      (x9v := aRowPtr) (x10v := ePtr + 0x10#64) (x11v := accPtr + 0x10#64)
      (rb := rbPrePost) (dot := dot) (e := e) (dot4_size_256 a0 a1 a2 a3 s0 s1 s2 s3)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rfl (by simp +zetaDelta) (by simp +zetaDelta) (by simp +zetaDelta) rfl rfl rfl rfl rfl
      fun rbEnd hcE h0E h8E h9E h10E h11E => ?_)
  refine reaches_exit_named_subAtom (atom := kgBodyAtom) (pl := pl') kgPostAtom rfl hlinkPost
    (endOff := 0x430) (by decide) ?_ (by sep_perm)
  rcases hcE with ⟨hspE, hfpE, hx24E, hx12E, hx13E, hx14E, hx15E, hx16E, hx17E, hx18E, hv0E, hv1E, hv2E⟩
  cases rbEnd; rename_i simdE; cases simdE
  dsimp only at hspE hfpE h0E h8E h9E h10E h11E hx12E hx13E hx14E hx15E hx16E hx17E hx18E hx24E hv0E hv1E hv2E ⊢
  cases hspE.symm; cases h9E.symm
  subst hfpE h0E h8E h10E h11E hx12E hx13E hx14E hx15E hx16E hx17E hx18E hx24E hv0E hv1E hv2E
  rcases hrow_case with ⟨hx8_lt, hcont_row⟩ | ⟨rfl, hcont_done⟩
  · have he10 : Add.add (ePtr + 0x10#64) 0x200#64 = ePtr + 0x210#64 := by
      simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
    have ht10 : Add.add (accPtr + 0x10#64) 0x200#64 = accPtr + 0x210#64 := by
      simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
    rcases hx8_lt with rfl | rfl | rfl <;> (
      ntt768_chunk_steps (latch := false) to 0x440
      sym_branch _hbr; refine with_goal_regs ?_; intro rb'
      have hgoal := hcont_row rb' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        rfl rfl (by simp +zetaDelta) he10 ht10
      unfold polyVec4Sep at hgoal; dsimp only at hgoal
      simp only [fromSeed_poly32Bytes_eq, BitVec.add_assoc, BitVec.reduceAdd] at hgoal
      exact Reaches.mono_pre (by sep_perm) hgoal)
  · ntt768_chunk_steps (latch := false) to 0x440
    sym_branch _hbr; refine with_goal_regs ?_; intro rb'
    have hgoal := hcont_done rb' rfl rfl
    unfold polyVec4Sep at hgoal; dsimp only at hgoal
    simp only [fromSeed_poly32Bytes_eq, BitVec.add_assoc, BitVec.reduceAdd] at hgoal
    exact Reaches.mono_pre (by sep_perm) hgoal

set_option maxHeartbeats 400000 in
private theorem kg_setup_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp seedPtr outPtr : BitVec 64} {rho : List (BitVec 8)}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_fp : rb.x29 = sp + 0x63a0#64)
    (hcont : ∀ rb1 : MachineRegs,
      KgDotConsts sp (pl.atomAddr zetaAtom.id) rb1 →
      rb1.x0 = 0#64 → rb1.x8 = 0#64 → rb1.x9 = sp + 0x29d0#64 →
      rb1.x10 = sp + 0x0960#64 → rb1.x11 = sp + 0x49e0#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69f8#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb1 ∗
         kgHeaderSep sp seedPtr outPtr rho ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       kgHeaderSep sp seedPtr outPtr rho ∗ R) post := by
  have _hsp_al : ((sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 sp).mpr hsp16
  refine reaches_enter_named_subAtom kgSetupPreAtom rfl kgNeon_len
    (kgDot_slice_eq _ (off := 0) (len := 0x30) (by decide) (fast_slice_eq rfl rfl))
    (start := 0x69a4) (len := 0x30) (fun plPre hlinkPre => ?_)
    (by decide) (by decide) kgNeon_align (by decide) (by decide +kernel)
  unfold kgHeaderSep; cases rb; rename_i simd; cases simd
  dsimp only at hrb_sp hrb_fp ⊢; cases hrb_sp.symm; subst hrb_fp
  ntt768_chunk_steps (latch := false) to 0x30
  refine with_goal_regs ?_; intro rbMid1
  refine Reaches.mono_pre (by unfold kgHeaderSep; sep_perm)
    (reaches_exit_named_subAtom kgSetupPreAtom rfl hlinkPre (rb' := rbMid1) (stopOff := 0x30)
      (endOff := 0x69d4) (by decide) (P' := kgHeaderSep sp seedPtr outPtr rho ∗ R) ?_ rfl)
  refine AtomSep.ObjLink.step_atom_adrpAdd (Entails.refl _) kg_adrp_zeta_reloc kgNeon_align ?_
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69d4#64) + 8#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x69dc#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_enter_named_subAtom kgSetupPostAtom rfl kgNeon_len
    (kgDot_slice_eq _ (off := 0x38) (len := 0x1c) (by decide) (fast_slice_eq rfl rfl))
    (start := 0x69dc) (len := 0x1c) (fun plPost hlinkPost => ?_)
    (by decide) (by decide) kgNeon_align (by decide) (by decide +kernel)
  ntt768_chunk_steps (latch := false) to 0x1c
  refine with_goal_regs ?_; intro rbSetup
  refine Reaches.mono_pre (by sep_perm)
    (reaches_exit_named_subAtom kgSetupPostAtom rfl hlinkPost (rb' := rbSetup) (stopOff := 0x1c)
      (endOff := 0x69f8) (by decide) (P' := kgHeaderSep sp seedPtr outPtr rho ∗ R) ?_ rfl)
  exact hcont rbSetup
    ⟨rfl, rfl, rfl,
     by dsimp only [rbSetup, rbMid1]; simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
          AtomSep.ObjLink.LinkPlacement.targetBase, BitVec.add_zero]; rfl,
     rfl, rfl, by dsimp only [rbSetup, rbMid1]; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd],
     rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl
    (by dsimp only [rbSetup, rbMid1]; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by dsimp only [rbSetup, rbMid1]; simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])
    (by dsimp only [rbSetup, rbMid1]
        rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0x2010#64) = 0x2010#64 from rfl]
        simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd])

/-! ## 6. Top-Level `TrackCDotSpec` Proof -/

set_option maxHeartbeats 400000 in
/-- Discharges `TrackCDotSpec` (`+0x69a4 → +0x6e3c`). -/
theorem kg_trackC_dot_ok : TrackCDotSpec := by
  refine ⟨?_⟩
  intro onExit pl _hpl sp seedPtr outPtr rho aMat sHat eHat aMat16 sHat16 eHat16 rb3 R post
    hsp16 _hsp_bnd hrb_sp hrb_fp haMat hsHat heHat hcont
  refine Reaches.mono_pre (sepConj_mono_left _ (dup_kgDot_ctx pl)) ?_
  refine Reaches.mono_pre (by sep_perm)
    (kg_setup_ok (sp := sp) (seedPtr := seedPtr) (outPtr := outPtr) (rho := rho) hsp16
      hrb_sp hrb_fp
      (R := RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl ∗
        ptsToUninit (sp + 0x0040#64) 0x0910 ∗ polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗
        ptsToUninit (sp + 0x1150#64) 0x1080 ∗ polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
        aMat16Sep sp .full aMat16 ∗ ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
        ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R)
      fun rbSetup hcSetup h0S h8S h9S h10S h11S => ?_)
  have hscr_split : ptsToUninit (sp + 0x51d0#64) 0x1190 =
      (ptsToUninit (sp + 0x51d0#64) 0x0080 ∗ ptsToUninit (sp + 0x5250#64) 0x0200 ∗
       ptsToUninit (sp + 0x5450#64) 0x0f10) := by
    rw [show (0x1190 : Nat) = 0x0080 + (0x0200 + 0x0f10) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hscr_split]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_with_scratch512 (scratchPtr := sp + 0x5250#64) fun sInit => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_enter_named_subAtom_zetaQ (atom := kyberKeyGenNeonAtom) (pl := pl) (rb := rbSetup)
      (start := 0x69f8) (len := 0x444) kgBodyAtom rfl kgNeon_len
      (kgDot_slice_eq _ (off := 0x54) (len := 0x444) (by decide) (fast_slice_eq rfl rfl))
      (fun pl' hlink => ?_) (by decide) (by decide) kgNeon_align (by decide) (by decide +kernel))
  rw [split_zero_2048 (sp + 0x49d0#64)]
  unfold aMat16Sep polyVec4Sep
  simp only [fromSeed_poly32Bytes_eq, BitVec.add_assoc, BitVec.reduceAdd]
  have hsHat_fn :
      (fun j : Fin 4 => match j with | 0 => sHat16 0 | 1 => sHat16 1 | 2 => sHat16 2 | 3 => sHat16 3) =
      sHat16 := by funext ⟨j, hj⟩; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  refine Reaches.mono_pre
    (by unfold polyVec4Sep; rw [hsHat_fn]; simp only [fromSeed_poly32Bytes_eq, BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (kg_row_iter_ok (pl' := pl') (sp := sp) (zetaBase := pl.atomAddr zetaAtom.id)
      (accPtr := sp + 0x49d0#64) (aRowPtr := sp + 0x29d0#64) (ePtr := sp + 0x0950#64)
      (x0v := 0#64) (x8v := 0#64)
      (a0 := aMat16 0 0) (a1 := aMat16 0 1) (a2 := aMat16 0 2) (a3 := aMat16 0 3)
      (s0 := sHat16 0) (s1 := sHat16 1) (s2 := sHat16 2) (s3 := sHat16 3) (e := eHat16 0)
      (accInit := PolyVec128 zeroPoly16) (sInit := sInit) hsp16 hcSetup h0S h8S h9S
      (by rw [h10S]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [h11S]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by simp only [show (0#64 : BitVec 64) <<< 9 = 0#64 from rfl, BitVec.add_zero])
      (Or.inl ⟨Or.inl rfl, fun r1 c1 x0_1 x8_1 x9_1 x10_1 x11_1 => ?_⟩))
  refine Reaches.mono_pre
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (kg_row_iter_ok (pl' := pl')
      (accPtr := sp + 0x4bd0#64) (aRowPtr := sp + 0x31d0#64) (ePtr := sp + 0x0b50#64)
      (a0 := aMat16 1 0) (a1 := aMat16 1 1) (a2 := aMat16 1 2) (a3 := aMat16 1 3)
      (s0 := sHat16 0) (s1 := sHat16 1) (s2 := sHat16 2) (s3 := sHat16 3) (e := eHat16 1)
      (accInit := PolyVec128 zeroPoly16)
      (sInit := PolyVec128 (neonPolyNttMul16 (aMat16 0 3) (sHat16 3))) hsp16 c1 x0_1 x8_1
      (by rw [x9_1]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [x10_1]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [x11_1]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [show (0#64 + 1#64 : BitVec 64) <<< 9 = 0x200#64 from rfl]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (Or.inl ⟨Or.inr (Or.inl rfl), fun r2 c2 x0_2 x8_2 x9_2 x10_2 x11_2 => ?_⟩))
  refine Reaches.mono_pre
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (kg_row_iter_ok (pl' := pl')
      (accPtr := sp + 0x4dd0#64) (aRowPtr := sp + 0x39d0#64) (ePtr := sp + 0x0d50#64)
      (a0 := aMat16 2 0) (a1 := aMat16 2 1) (a2 := aMat16 2 2) (a3 := aMat16 2 3)
      (s0 := sHat16 0) (s1 := sHat16 1) (s2 := sHat16 2) (s3 := sHat16 3) (e := eHat16 2)
      (accInit := PolyVec128 zeroPoly16)
      (sInit := PolyVec128 (neonPolyNttMul16 (aMat16 1 3) (sHat16 3))) hsp16 c2 x0_2 x8_2
      (by rw [x9_2]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [x10_2]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [x11_2]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [show (0#64 + 1#64 + 1#64 : BitVec 64) <<< 9 = 0x400#64 from rfl]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (Or.inl ⟨Or.inr (Or.inr rfl), fun r3 c3 x0_3 x8_3 x9_3 x10_3 x11_3 => ?_⟩))
  refine Reaches.mono_pre
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel; exact Entails.refl _)
    (kg_row_iter_ok (pl' := pl')
      (accPtr := sp + 0x4fd0#64) (aRowPtr := sp + 0x41d0#64) (ePtr := sp + 0x0f50#64)
      (a0 := aMat16 3 0) (a1 := aMat16 3 1) (a2 := aMat16 3 2) (a3 := aMat16 3 3)
      (s0 := sHat16 0) (s1 := sHat16 1) (s2 := sHat16 2) (s3 := sHat16 3) (e := eHat16 3)
      (accInit := PolyVec128 zeroPoly16)
      (sInit := PolyVec128 (neonPolyNttMul16 (aMat16 2 3) (sHat16 3))) hsp16 c3 x0_3 x8_3
      (by rw [x9_3]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [x10_3]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [x11_3]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (by rw [show (0#64 + 1#64 + 1#64 + 1#64 : BitVec 64) <<< 9 = 0x600#64 from rfl]; simp only [BitVec.add_assoc, BitVec.reduceAdd])
      (Or.inr ⟨rfl, fun rbDone hspD hfpD => ?_⟩))
  rw [hsHat_fn]
  let tHat16 : Fin 4 → Poly16 := fun i =>
    neonToStdAddBarrett16 (neonDot4Poly16 (aMat16 i 0) (aMat16 i 1) (aMat16 i 2) (aMat16 i 3)
      (sHat16 0) (sHat16 1) (sHat16 2) (sHat16 3)) (eHat16 i)
  let Pfinal : SepProp :=
    KyberKeyGenLoadedCtx pl ∗ kgHeaderSep sp seedPtr outPtr rho ∗
    ptsToUninit (sp + 0x0040#64) 0x0910 ∗ polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗
    ptsToUninit (sp + 0x1150#64) 0x1080 ∗ polyVec4Sep (sp + 0x21d0#64) .full sHat16 ∗
    aMat16Sep sp .full aMat16 ∗ polyVec4Sep (sp + 0x49d0#64) .full tHat16 ∗
    ptsToUninit (sp + 0x51d0#64) 0x0080 ∗
    ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 (aMat16 3 3) (sHat16 3)))) ∗
    ptsToUninit (sp + 0x5450#64) 0x0f10 ∗ R
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kgBodyAtom pl' ∗ regsOwn rbDone ∗
      zetaQuartersSep (pl.atomAddr zetaAtom.id) ∗
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded Ntt1024Base.zetaAtom pl ∗ Pfinal)
    (by unfold Pfinal aMat16Sep polyVec4Sep; dsimp only [tHat16]
        simp only [fromSeed_poly32Bytes_eq, BitVec.add_assoc, BitVec.reduceAdd]
        sep_cancel)
    (reaches_exit_named_subAtom_zetaQ (atom := kyberKeyGenNeonAtom) (pl := pl)
      kgBodyAtom rfl hlink (endOff := 0x6e3c) (by decide) (P' := Pfinal) ?_ (by sep_perm))
  unfold Pfinal
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_restore_scratch512 (scratchPtr := sp + 0x5250#64)
      (f := PolyVec128 (neonPolyNttMul16 (aMat16 3 3) (sHat16 3))) ?_)
  refine Reaches.bupd_in_pre_left (A := polyVec4Sep (sp + 0x0950#64) .full eHat16)
    (B := ptsToUninit (sp + 0x0950#64) 0x0800)
    (by sep_cancel; exact Entails.refl _) (polyVec4Sep_to_uninit (sp + 0x0950#64) eHat16) ?_
  refine Reaches.bupd_in_pre_left (A := aMat16Sep sp .full aMat16)
    (B := ptsToUninit (sp + 0x29d0#64) 0x2000)
    (by sep_cancel; exact Entails.refl _) (aMat16Sep_to_uninit sp aMat16) ?_
  have he_merge :
      (ptsToUninit (sp + 0x0040#64) 0x0910 ∗ ptsToUninit (sp + 0x0950#64) 0x0800 ∗
       ptsToUninit (sp + 0x1150#64) 0x1080) = ptsToUninit (sp + 0x0040#64) 0x2190 := by
    rw [show (0x2190 : Nat) = 0x0910 + (0x0800 + 0x1080) from rfl,
        ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hgoal := hcont rbDone tHat16 hspD hfpD ?_
  · rw [hscr_split, ← he_merge] at hgoal
    exact Reaches.mono_pre (by sep_cancel) hgoal
  · intro i
    have hs_b := fun j : Fin 4 => polyBounded16_mono (by decide : (1664 : Int) ≤ 4095) (hsHat j).1
    have ha_b := fun j : Fin 4 => polyBounded16_mono (by decide : (3328 : Int) ≤ 4095) (haMat i j).1
    have hr := neonThat4Row_spec (ha_b 0) (ha_b 1) (ha_b 2) (ha_b 3)
      (hs_b 0) (hs_b 1) (hs_b 2) (hs_b 3) (heHat i).1
      (haMat i 0).2 (haMat i 1).2 (haMat i 2).2 (haMat i 3).2
      (hsHat 0).2 (hsHat 1).2 (hsHat 2).2 (hsHat 3).2 (heHat i).2
    rcases i with ⟨iv, hiv⟩
    rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3) with rfl | rfl | rfl | rfl <;>
      simpa [tHat16, Array.getD] using hr

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDot
