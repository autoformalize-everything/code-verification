/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import ProofLib.VDec.V2
import GeneratedLean.VDec.MontProjAsAffineDecomp
import GeneratedLean.VDec.MontDiffAddDoubleDecomp

/-!
# Verification of `ProjectivePoint::as_affine` & `differential_add_and_double` (`MontgomeryStep`)

Proves `0-sorry` `AbiCallOk` contracts via `ProofLib.VDec.V2` for:
1. `montgomery::ProjectivePoint::as_affine` (`mont_projective_as_affine_atom_ok`), and
2. `montgomery::differential_add_and_double` (`mont_diff_add_and_double_atom_ok`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToUninit_add sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt abiCallOk_of_fnSpecAt_conseq)
open VerifiedLibraries.Common (fpAdd fpSub fpMul fpSq fpInv natToLeBytes)
open GeneratedLean.VDec.MontProjAsAffineDecomp (
  montProjAsAffineMachCFG montProjAsAffineHints montProjAsAffineIR
  montProjAsAffine_decompiled montProjAsAffine_ir_0 montProjAsAffine_ir_1
  montProjAsAffine_ir_2 montProjAsAffine_ir_3 montProjAsAffine_ir_4
)
open GeneratedLean.VDec.MontDiffAddDoubleDecomp (
  montDiffAddDoubleMachCFG montDiffAddDoubleHints montDiffAddDoubleIR
  montDiffAddDouble_decompiled montDiffAddDouble_ir_0 montDiffAddDouble_ir_1
  montDiffAddDouble_ir_2 montDiffAddDouble_ir_3 montDiffAddDouble_ir_4
  montDiffAddDouble_ir_5 montDiffAddDouble_ir_6 montDiffAddDouble_ir_7
)
open LibsignalBinary.Generated.Crypto (
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes
  fe51ToFp Fe51Tight Fe51Wide
  fe51WeakReduce fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props
  fe51Quot fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  iterFpSq fpInv_of_pow22501 fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
  a24 montDiffAddAndDoublePure
  MontProj51 montProj51Bytes MontProj51Wide MontProj51Valid
  ptsTo_montProj51Bytes_split
  fe51A24Plus1 fe51A24Plus1_tight fe51ToFp_a24Plus1 roData_fe51A24Plus1
  asAffineCallOffsets diffAddAndDoubleCallOffsets
  montProjectiveAsAffineSpec montDiffAddAndDoubleSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.CurveV2Defs (
  ab_slot_bnd fe51Bytes_eq_ptsToQ fe51Bytes_split_q fe51Bytes_eq_u64x5 fe51Uninit40_pair64
  atomVeneersLoaded_of_offsets sret1_readArgs c3_readArgs
  wpOps_call_fe51Mul wpOps_call_fe51Pow2k wpOps_call_fe51Pow22501
  fe51_split_off fe51_join_off fe51_reclaim bupd_ptsTo_uninit
  uninit32_split_q4 uninit8_split_bytes uninit8_split_bytes_off
  ptsTo_join8 ptsTo_join8_off ptsTo_join_q4 pack32_plain_eq fe51_pack_eq_natToLeBytes
  lit_mask51 lit_bias16_k zext64_19 zext64_trunc32_19 sub_add_eq_add_sub
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (umaddl_ushr51_19)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  fpSub_mod_p fpSq_mod_p fpAdd_mod_right
  fpAdd_comm fpAdd_assoc fpSub_fpAdd_cancel
  fpMul_comm one_fpMul fpAdd_fpMul
)

/-! ## 1. Shared V2 Memory, Call-Dispatch, & Arithmetic Helpers -/

local elab "subst_dag" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let fvars ← g.withContext do
    let mut acc : Array Lean.FVarId := #[]
    for decl in ← Lean.getLCtx do
      let s := decl.userName.toString
      if !decl.isImplementationDetail && s.startsWith "hd" && s.length > 2 &&
          (s.drop 2).all Char.isDigit then
        acc := acc.push decl.fvarId
    return acc.reverse
  let mut curG := g
  for fv in fvars do
    if let some g' ← try Lean.Meta.subst? curG fv catch _ => pure none then curG := g'
  Lean.Elab.Tactic.replaceMainGoal [curG]

local macro "v2_call_pre" ctxH:ident "," callT:term "," bndT:term : tactic =>
  `(tactic| (
    iApply ($callT)
    dsimp only [VDec.IR.envGet, VDec.V2.abiValOfVal, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL []
    focus (iPureIntro; exact $bndT)
    iSplitL []
    focus iExact $ctxH))

theorem fe51_u128_split_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) ⊢
      ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) := by
  have h := Entails.of_eq (fe51Bytes_eq_ptsToQ (p + BitVec.ofNat 64 off) dq fe)
  simpa only [CurveV2Defs.fe51PtsToQ, BitVec.add_assoc, ← BitVec.ofNat_add] using h

theorem fe51_u128_join_off (p : BitVec 64) (off : Nat) (dq : Dfrac) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) dq (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) dq (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) dq (Arm64.leBytes64 fe.l4) ⊢
    ptsTo (p + BitVec.ofNat 64 off) dq (fe51Bytes fe) := by
  have h := Entails.of_eq (fe51Bytes_eq_ptsToQ (p + BitVec.ofNat 64 off) dq fe).symm
  simpa only [CurveV2Defs.fe51PtsToQ, BitVec.add_assoc, ← BitVec.ofNat_add] using h

theorem fe51_u128_reclaim_off (p : BitVec 64) (off : Nat) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) .full (Arm64.leBytes128 (fe.l1 ++ fe.l0)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (Arm64.leBytes128 (fe.l3 ++ fe.l2)) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) .full (Arm64.leBytes64 fe.l4) ⊢
    |==> ptsToUninit (p + BitVec.ofNat 64 off) 40 :=
  Entails.trans (fe51_u128_join_off p off .full fe) (fe51_reclaim (p + BitVec.ofNat 64 off) fe)

theorem fe51_u64_reclaim_off (p : BitVec 64) (off : Nat) (fe : Fe51) :
    ptsTo (p + BitVec.ofNat 64 off) .full (Arm64.leBytes64 fe.l0) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 8)) .full (Arm64.leBytes64 fe.l1) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 16)) .full (Arm64.leBytes64 fe.l2) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 24)) .full (Arm64.leBytes64 fe.l3) ∗
      ptsTo (p + BitVec.ofNat 64 (off + 32)) .full (Arm64.leBytes64 fe.l4) ⊢
    |==> ptsToUninit (p + BitVec.ofNat 64 off) 40 :=
  Entails.trans (fe51_join_off p off fe) (fe51_reclaim (p + BitVec.ofNat 64 off) fe)

private theorem uninit40_split_16_16_8 (p : BitVec 64) (off : Nat) :
    ptsToUninit (p + BitVec.ofNat 64 off) 40 ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) 16 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 16)) 16 ∗
      ptsToUninit (p + BitVec.ofNat 64 (off + 32)) 8 := by
  have h := Entails.of_eq (fe51Uninit40_pair64 (p + BitVec.ofNat 64 off))
  simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using h

private theorem iterFpSq_mont_eq (k x : Nat) :
    EdwardsModelsDefs.iterFpSq k x = iterFpSq k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (fpSq x)

private theorem mont_pow2kSpec_eq (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat) :
    fe51Pow2kSpec dst src dq fe k = EdwardsModelsDefs.fe51Pow2kSpec dst src dq fe k := by
  dsimp only [fe51Pow2kSpec, EdwardsModelsDefs.fe51Pow2kSpec]
  congr 1; funext _ _; congr 2; funext out; rw [iterFpSq_mont_eq]

private theorem w2_inner_eq (AA BB : Nat) :
    fpAdd (fpMul 121666 (fpSub AA BB)) BB = fpAdd AA (fpMul a24 (fpSub AA BB)) := by
  have hc : (121666 : Nat) = fpAdd a24 1 := by decide
  rw [hc, fpAdd_fpMul, one_fpMul, fpSub_mod_p, fpAdd_assoc, fpSub_fpAdd_cancel,
      fpAdd_mod_right, fpAdd_comm]

private theorem roData_a24Plus1_ent (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id)
        .discarded (fe51Bytes fe51A24Plus1) := by
  refine Entails.trans (roData_fe51A24Plus1 pl) ?_
  iStart as [%hp hpts]
  iSplitL []; · iPureIntro; exact Nat.le_trans hp.2 (by decide)
  iExact hpts

/-! ## 2. `ProjectivePoint::as_affine` (`mont_projective_as_affine_atom_ok`) -/

private abbrev asAffineAtom :=
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
private abbrev pow22501Atom :=
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
private abbrev asAffineCfg (pl : LinkPlacement) :=
  VDec.V2.CallCfg.ofFn pl montProjAsAffineMachCFG montProjAsAffineHints 1040 .sysv

private abbrev asAffineCallSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : MontProj51) :
    CallSpec :=
  CallSpec.sret1 (stackNeed := 1312)
    (pre := fun sret x0 =>
      ⌜sret = outPtr ∧ x0 = selfPtr ∧ MontProj51Wide pt ∧
        outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (montProj51Bytes pt))
    (post := fun _ _ =>
      ptsTo outPtr .full (natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)))) ∗
      ptsTo selfPtr dqSelf (montProj51Bytes pt))

private theorem asAffine_relocs_mem :
    ∀ r ∈ asAffineAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ asAffineCallOffsets := by decide

private theorem asAffine_chkShape :
    VDec.V2.checkFnCallSpecShape montProjAsAffineMachCFG montProjAsAffineHints montProjAsAffineIR
      (CallSig.sret 1 1312 .sysv).argLocs (CallSig.sret 1 1312 .sysv).retLocs = true := by decide

private theorem asAffine_alloca_split (b : BitVec 64) :
    ptsToUninit b 216 ⊢
      ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 32 ∗ ptsToUninit (b + 72#64) 8 ∗
      ptsToUninit (b + 80#64) 8 ∗ ptsToUninit (b + 88#64) 32 ∗ ptsToUninit (b + 120#64) 8 ∗
      ptsToUninit (b + 128#64) 8 ∗ ptsToUninit (b + 136#64) 80 := by
  refine Entails.of_eq ?_
  rw [show (216 : Nat) = 40 + (32 + (8 + (8 + (32 + (8 + (8 + 80)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem asAffine_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 40 ∗ ptsToUninit (b + 40#64) 40 ∗ ptsToUninit (b + 80#64) 8 ∗
      ptsToUninit (b + 88#64) 40 ∗ ptsToUninit (b + 128#64) 8 ∗ ptsToUninit (b + 136#64) 40 ∗
      ptsToUninit (b + 176#64) 40 ⊢
    ptsToUninit b 216 := by
  refine Entails.of_eq ?_
  rw [show (216 : Nat) = 40 + (40 + (8 + (40 + (8 + (40 + 40))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

theorem mont_projective_as_affine_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : MontProj51)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom pl)
    (hven : ∀ off ∈ asAffineCallOffsets,
      pl.veneerAt rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_ok : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id)
      ctx
      (montProjectiveAsAffineSpec outPtr selfPtr dqSelf pt) := by
  have hvenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded asAffineAtom pl :=
    atomVeneersLoaded_of_offsets asAffineCallOffsets asAffine_relocs_mem hven
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr asAffineAtom.id)
      (asAffineCallSpec outPtr selfPtr dqSelf pt) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack asAffineAtom
      montProjAsAffineMachCFG montProjAsAffineHints montProjAsAffineIR
      (asAffineCallSpec outPtr selfPtr dqSelf pt) 1040 hcode hvenL montProjAsAffine_decompiled ?_
      (hstack := by dsimp only [asAffineCallSpec, CallSpec.sret1, CallSig.sret, montProjAsAffineHints])
      (hnonnull := by decide) (hchkShape := asAffine_chkShape)
    dsimp only [asAffineCallSpec]
    v2_start as [#hctx [[%hp [hOut hSelf]] halloca]]
    rcases hp with ⟨rfl, rfl, ⟨hwide_u, hwide_w⟩, hout_bnd, hself_bnd⟩
    have hab216 : (allocaBase 0).toNat + 216 ≤ Arm64.USER_VA_LIMIT := (hab 0 216 rfl).2
    have hself0 : a1.toNat + 40 ≤ 2 ^ 64 := by omega
    have hself40 : (a1 + 40#64).toNat + 40 ≤ 2 ^ 64 := by
      have := a1.isLt; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hchk22501 : (asAffineCfg pl).checkCall (some 2) 2 0 (CallSig.c 2 0 1040 .sysv) false ((asAffineCfg pl).symSimdSig 2).1 0 = true := rfl
    have hchkPow : (asAffineCfg pl).checkCall (some 0) 3 0 (CallSig.sret 2 96 .sysv) false ((asAffineCfg pl).symSimdSig 0).1 0 = true := rfl
    have hchkMul : (asAffineCfg pl).checkCall (some 1) 3 0 (CallSig.sret 2 224 .sysv) false ((asAffineCfg pl).symSimdSig 1).1 0 = true := rfl
    have haddrPow : (asAffineCfg pl).symAddr 0 = pl.symAddr fe51Pow2kSym := rfl
    have haddrMul : (asAffineCfg pl).symAddr 1 = pl.symAddr fe51MulSym := rfl
    have haddr22501 : (asAffineCfg pl).symAddr 2 = pl.atomAddr pow22501Atom.id := BitVec.add_zero _
    iDestruct (Entails.of_eq (ptsTo_montProj51Bytes_split a1 dqSelf pt)) with [hSelf] as [hU hW]
    iDestruct (asAffine_alloca_split (allocaBase 0)) with [halloca] as
      [ha0 [ha40 [ha72 [ha80 [ha88 [ha120 [ha128 ha136]]]]]]]
    -- B0: pow22501, SIMD copy, pow2k, mul, mul
    v2_enter_blk montProjAsAffine_ir_0; v2_steps_flat
    v2_call_pre hctx, wpOps_call_fe51Pow22501 dqSelf haddr22501 hchk22501 hpow22501_ok hwide_w,
      ⟨ab_slot_bnd hab216 (off := 136) (sz := 80), hself40⟩
    iFrame [ha136 hW]
    iIntros t19 t3 %hp1 ht19 ht3 hW
    rcases hp1 with ⟨ht19_t, ht3_t, ht19_fp, ht3_fp⟩
    have hab176 : allocaBase 0 + 136#64 + 40#64 = allocaBase 0 + 176#64 := by rw [BitVec.add_assoc]; rfl
    iDestruct (Entails.of_eq (congrArg (fun a => ptsTo a .full (fe51Bytes t3)) hab176)) with [ht3] as ht3
    iDestruct (fe51_u128_split_off (allocaBase 0) 136 .full t19) with [ht19] as [ht19q0 [ht19q1 ht19l4]]
    iDestruct (fe51_u128_split_off (allocaBase 0) 176 .full t3) with [ht3] as [ht3q0 [ht3q1 ht3l4]]
    v2_steps_flat
    iDestruct (fe51_u128_join_off (allocaBase 0) 40 .full t19) with [ha40_0 ha40_1 ha72] as ht19_40
    iDestruct (fe51_u128_join_off (allocaBase 0) 88 .full t3) with [ha88_0 ha88_1 ha120] as ht3_88
    iMod (fe51_u128_reclaim_off (allocaBase 0) 136 t19) with [ht19q0 ht19q1 ht19l4] as hu136
    iMod (fe51_u128_reclaim_off (allocaBase 0) 176 t3) with [ht3q0 ht3q1 ht3l4] as hu176
    let hpow2k' := fun dst src dIn fe k => (mont_pow2kSpec_eq dst src dIn fe k) ▸ hpow2k_ok dst src dIn fe k
    v2_call_pre hctx, wpOps_call_fe51Pow2k .full 5 haddrPow hchkPow hpow2k' ht19_t.toWide,
      ⟨rfl, ab_slot_bnd hab216 (off := 136) (sz := 40), ab_slot_bnd hab216 (off := 40) (sz := 40)⟩
    iFrame [hu136 ht19_40]
    iIntros t20 %hp2 ht20 ht19_40
    rcases hp2 with ⟨ht20_t, ht20_fp⟩
    v2_steps_flat
    v2_call_pre hctx, wpOps_call_fe51Mul .full .full haddrMul hchkMul hmul_ok ht20_t.toWide ht3_t.toWide,
      ⟨by simpa using ab_slot_bnd hab216 (off := 0) (sz := 40),
       ab_slot_bnd hab216 (off := 136) (sz := 40), ab_slot_bnd hab216 (off := 88) (sz := 40)⟩
    iFrame [ha0 ht20 ht3_88]
    iIntros invW %hp3 hinvW ht20 ht3_88
    rcases hp3 with ⟨hinvW_t, hinvW_fp⟩
    v2_steps_flat
    iMod (fe51_reclaim (allocaBase 0 + 136#64) t20) with [ht20] as hu136
    v2_call_pre hctx, wpOps_call_fe51Mul dqSelf .full haddrMul hchkMul hmul_ok hwide_u hinvW_t.toWide,
      ⟨ab_slot_bnd hab216 (off := 136) (sz := 40), hself0,
       by simpa using ab_slot_bnd hab216 (off := 0) (sz := 40)⟩
    iFrame [hu136 hU hinvW]
    iIntros resFe %hp4 hresFe hU hinvW
    rcases hp4 with ⟨hres_t, hres_fp⟩
    v2_steps_flat; v2_jump_fast
    -- B1..B4: inlined FieldElement51::to_bytes(a0, ab+136)
    iDestruct (fe51_split_off (allocaBase 0) 136 resFe) with [hresFe] as [hr0 [hr1 [hr2 [hr3 hr4]]]]
    iDestruct (uninit32_split_q4 a0) with [hOut] as [hq0 [hq8 [hq16 hq24]]]
    iDestruct (uninit8_split_bytes a0) with [hq0] as [hb0 [hb1 [hb2 [hb3 [hb4 [hb5 [hb6 hb7]]]]]]]
    iDestruct (uninit8_split_bytes_off a0 8) with [hq8] as [hb8 [hb9 [hb10 [hb11 [hb12 [hb13 [hb14 hb15]]]]]]]
    iDestruct (uninit8_split_bytes_off a0 16) with [hq16] as [hb16 [hb17 [hb18 [hb19 [hb20 [hb21 [hb22 hb23]]]]]]]
    iDestruct (uninit8_split_bytes_off a0 24) with [hq24] as [hb24 [hb25 [hb26 [hb27 [hb28 [hb29 [hb30 hb31]]]]]]]
    v2_enter_blk montProjAsAffine_ir_1; v2_steps_flat; v2_jump_fast
    v2_enter_blk montProjAsAffine_ir_2; v2_steps_flat; v2_jump_fast
    v2_enter_blk montProjAsAffine_ir_3; v2_steps_flat; v2_jump_fast
    v2_enter_blk montProjAsAffine_ir_4; v2_steps_flat
    iDestruct (ptsTo_join8 a0 _ _ _ _ _ _ _ _) with [hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7] as hq0
    iDestruct (ptsTo_join8_off a0 8 _ _ _ _ _ _ _ _) with [hb8 hb9 hb10 hb11 hb12 hb13 hb14 hb15] as hq8
    iDestruct (ptsTo_join8_off a0 16 _ _ _ _ _ _ _ _) with [hb16 hb17 hb18 hb19 hb20 hb21 hb22 hb23] as hq16
    iDestruct (ptsTo_join8_off a0 24 _ _ _ _ _ _ _ _) with [hb24 hb25 hb26 hb27 hb28 hb29 hb30 hb31] as hq24
    iDestruct (ptsTo_join_q4 a0 _ _ _ _ rfl rfl rfl rfl) with [hq0 hq8 hq16 hq24] as hOut
    iDestruct (Entails.of_eq (ptsTo_montProj51Bytes_split a1 dqSelf pt).symm) with [hU hW] as hSelf
    iMod (fe51_reclaim (allocaBase 0) invW) with [hinvW] as hu0
    iMod (fe51_reclaim (allocaBase 0 + 40#64) t19) with [ht19_40] as hu40
    iMod (fe51_reclaim (allocaBase 0 + 88#64) t3) with [ht3_88] as hu88
    iMod (fe51_u64_reclaim_off (allocaBase 0) 136 resFe) with [hr0 hr1 hr2 hr3 hr4] as hu136
    iDestruct (asAffine_alloca_rejoin (allocaBase 0)) with [hu0 hu40 ha80 hu88 ha128 hu136 hu176] as hAlloca
    have hres_val : fe51ToFp resFe = fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)) := by
      rw [hres_fp, hinvW_fp, ht20_fp, iterFpSq_mont_eq, ht19_fp, ht3_fp, fpInv_of_pow22501]
    wp_ret
    subst_dag
    let w := fe51WeakReduce resFe.l0 resFe.l1 resFe.l2 resFe.l3 resFe.l4
    let q := fe51Quot w
    let u0 := w.l0 + q * 19#64; let u1 := w.l1 + (u0 >>> 51)
    let u2 := w.l2 + (u1 >>> 51); let u3 := w.l3 + (u2 >>> 51); let u4 := w.l4 + (u3 >>> 51)
    have hpack := Entails.of_eq (congrArg (ptsTo a0 .full)
      ((pack32_plain_eq u0 u1 u2 u3 u4).trans (fe51_pack_eq_natToLeBytes resFe hres_t.toWide)))
    dsimp only [u0, u1, u2, u3, u4, q, w, fe51WeakReduce, fe51Quot] at hpack
    simp only [lit_mask51, zext64_19, umaddl_ushr51_19]
    iDestruct (hpack) with [hOut] as hOut
    rw [hres_val]
    iExact hOut
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [montProjectiveAsAffineSpec, asAffineCallSpec, CallSpec.sret1]
  rw [sret1_readArgs]
  exact Entails.rfl

/-! ## 3. `differential_add_and_double` (`mont_diff_add_and_double_atom_ok`) -/

private abbrev dadAtom :=
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
private abbrev dadCfg (pl : LinkPlacement) :=
  VDec.V2.CallCfg.ofFn pl montDiffAddDoubleMachCFG montDiffAddDoubleHints 224 .sysv

private abbrev dadCallSpec (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51) : CallSpec :=
  CallSpec.fn3_void (stackNeed := 1056)
    (pre := fun x0 x1 x2 =>
      ⌜x0 = pPtr ∧ x1 = qPtr ∧ x2 = u1Ptr ∧
        MontProj51Valid ptP P ∧ MontProj51Valid ptQ Q ∧ Fe51Wide u1 ∧
        pPtr.toNat + 80 ≤ 2 ^ 64 ∧ qPtr.toNat + 80 ≤ 2 ^ 64 ∧ u1Ptr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsTo pPtr .full (montProj51Bytes ptP) ∗
      ptsTo qPtr .full (montProj51Bytes ptQ) ∗
      ptsTo u1Ptr dqU1 (fe51Bytes u1))
    (post := fun _ _ _ =>
      (sepExists fun ptP' : MontProj51 => sepExists fun ptQ' : MontProj51 =>
        ⌜MontProj51Valid ptP' (montDiffAddAndDoublePure (fe51ToFp u1) P Q).1 ∧
          MontProj51Valid ptQ' (montDiffAddAndDoublePure (fe51ToFp u1) P Q).2⌝ ∗
        ptsTo pPtr .full (montProj51Bytes ptP') ∗
        ptsTo qPtr .full (montProj51Bytes ptQ')) ∗
      ptsTo u1Ptr dqU1 (fe51Bytes u1))

private theorem dad_relocs_mem :
    ∀ r ∈ dadAtom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ diffAddAndDoubleCallOffsets := by decide

private theorem dad_chkShape :
    VDec.V2.checkFnCallSpecShape montDiffAddDoubleMachCFG montDiffAddDoubleHints montDiffAddDoubleIR
      (CallSig.c 3 0 1056 .sysv).argLocs (CallSig.c 3 0 1056 .sysv).retLocs = true := by decide

private theorem dad_alloca_split_top (b : BitVec 64) :
    ptsToUninit b 736 ⊢
      ptsToUninit b 168 ∗ ptsToUninit (b + 168#64) 40 ∗ ptsToUninit (b + 208#64) 40 ∗
      ptsToUninit (b + 248#64) 40 ∗ ptsToUninit (b + 288#64) 40 ∗ ptsToUninit (b + 328#64) 40 ∗
      ptsToUninit (b + 368#64) 40 ∗ ptsToUninit (b + 408#64) 40 ∗ ptsToUninit (b + 448#64) 40 ∗
      ptsToUninit (b + 488#64) 40 ∗ ptsToUninit (b + 528#64) 40 ∗ ptsToUninit (b + 568#64) 40 ∗
      ptsToUninit (b + 608#64) 40 ∗ ptsToUninit (b + 648#64) 40 ∗ ptsToUninit (b + 688#64) 40 ∗
      ptsToUninit (b + 728#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (736 : Nat) = 168 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 +
    (40 + (40 + (40 + (40 + (40 + (40 + 8)))))))))))))) from rfl]
  iterate 15 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem dad_alloca_split_168 (b : BitVec 64) :
    ptsToUninit b 168 ⊢
      ptsToUninit b 16 ∗ ptsToUninit (b + 16#64) 16 ∗ ptsToUninit (b + 32#64) 16 ∗
      ptsToUninit (b + 48#64) 16 ∗ ptsToUninit (b + 64#64) 16 ∗ ptsToUninit (b + 80#64) 8 ∗
      ptsToUninit (b + 88#64) 16 ∗ ptsToUninit (b + 104#64) 16 ∗ ptsToUninit (b + 120#64) 8 ∗
      ptsToUninit (b + 128#64) 16 ∗ ptsToUninit (b + 144#64) 16 ∗ ptsToUninit (b + 160#64) 8 := by
  refine Entails.of_eq ?_
  rw [show (168 : Nat) = 16 + (16 + (16 + (16 + (16 + (8 + (16 + (16 + (8 + (16 + (16 + 8)))))))))) from rfl]
  iterate 11 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private theorem dad_alloca_rejoin (b : BitVec 64) :
    ptsToUninit b 8 ∗ ptsToUninit (b + 8#64) 40 ∗ ptsToUninit (b + 48#64) 40 ∗
      ptsToUninit (b + 88#64) 40 ∗ ptsToUninit (b + 128#64) 40 ∗ ptsToUninit (b + 168#64) 40 ∗
      ptsToUninit (b + 208#64) 40 ∗ ptsToUninit (b + 248#64) 40 ∗ ptsToUninit (b + 288#64) 40 ∗
      ptsToUninit (b + 328#64) 40 ∗ ptsToUninit (b + 368#64) 40 ∗ ptsToUninit (b + 408#64) 40 ∗
      ptsToUninit (b + 448#64) 40 ∗ ptsToUninit (b + 488#64) 40 ∗ ptsToUninit (b + 528#64) 40 ∗
      ptsToUninit (b + 568#64) 40 ∗ ptsToUninit (b + 608#64) 40 ∗ ptsToUninit (b + 648#64) 40 ∗
      ptsToUninit (b + 688#64) 40 ∗ ptsToUninit (b + 728#64) 8 ⊢
    ptsToUninit b 736 := by
  refine Entails.of_eq ?_
  rw [show (736 : Nat) = 8 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 +
    (40 + (40 + (40 + (40 + (40 + (40 + (40 + (40 + 8)))))))))))))))))) from rfl]
  iterate 19 (rw [ptsToUninit_add (by decide)])
  simp only [BitVec.add_assoc]; rfl

private abbrev dadRetPost (a0 a1 a2 : BitVec 64) (dqU1 : Dfrac) (P Q : Nat × Nat) (u1 : Fe51)
    (ab : VDec.IR.AllocaId → BitVec 64) : List VDec.IR.Val → SepProp :=
  fun _ =>
    ((sepExists fun ptP' : MontProj51 => sepExists fun ptQ' : MontProj51 =>
        ⌜MontProj51Valid ptP' (montDiffAddAndDoublePure (fe51ToFp u1) P Q).1 ∧
          MontProj51Valid ptQ' (montDiffAddAndDoublePure (fe51ToFp u1) P Q).2⌝ ∗
        ptsTo a0 .full (montProj51Bytes ptP') ∗ ptsTo a1 .full (montProj51Bytes ptQ')) ∗
      ptsTo a2 dqU1 (fe51Bytes u1)) ∗
    ptsToUninit (ab 0) 736 ∗ emp

private abbrev dadInputs (a0 a1 a2 : BitVec 64) (dqU1 : Dfrac) (ptP ptQ : MontProj51) (u1 : Fe51) :
    SepProp :=
  ptsTo a0 .full (fe51Bytes ptP.u) ∗ ptsTo (a0 + 40#64) .full (fe51Bytes ptP.w) ∗
  ptsTo a1 .full (fe51Bytes ptQ.u) ∗ ptsTo (a1 + 40#64) .full (fe51Bytes ptQ.w) ∗
  ptsTo a2 dqU1 (fe51Bytes u1)

private theorem dad_chkPow (pl : LinkPlacement) :
    (dadCfg pl).checkCall (some 0) 3 0 (CallSig.sret 2 96 .sysv) false ((dadCfg pl).symSimdSig 0).1 0 = true := rfl
private theorem dad_chkMul (pl : LinkPlacement) :
    (dadCfg pl).checkCall (some 1) 3 0 (CallSig.sret 2 224 .sysv) false ((dadCfg pl).symSimdSig 1).1 0 = true := rfl

private theorem dad_b6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {allocaBase : VDec.IR.AllocaId → BitVec 64}
    (a0 a1 a2 : BitVec 64) (dqU1 : Dfrac) (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51)
    (feBB feE feU3 feDiffSq feA24E feU2 : Fe51)
    (hab736 : (allocaBase 0).toNat + 736 ≤ Arm64.USER_VA_LIMIT)
    (hu1_w : Fe51Wide u1) (hu1_bnd : a2.toNat + 40 ≤ 2 ^ 64)
    (hBB_t : Fe51Tight feBB) (hE_t : Fe51Tight feE)
    (hDiffSq_t : Fe51Tight feDiffSq) (hA24E_t : Fe51Tight feA24E)
    (hvalid_fn : ∀ feW2 feW3, Fe51Tight feW2 → Fe51Tight feW3 →
      fe51ToFp feW2 = fpMul (fe51ToFp feE) (fpAdd (fe51ToFp feA24E) (fe51ToFp feBB)) →
      fe51ToFp feW3 = fpMul (fe51ToFp u1) (fe51ToFp feDiffSq) →
      MontProj51Valid ⟨feU2, feW2⟩ (montDiffAddAndDoublePure (fe51ToFp u1) P Q).1 ∧
      MontProj51Valid ⟨feU3, feW3⟩ (montDiffAddAndDoublePure (fe51ToFp u1) P Q).2)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (tailPost : List VDec.IR.Val → SepProp) :
    (ctx ∗
     ((ptsTo (allocaBase 0) .full (Arm64.leBytes64 a2) ∗
       ptsToUninit (allocaBase 0 + 8#64) 40 ∗ ptsToUninit (allocaBase 0 + 48#64) 40 ∗
       ptsToUninit (allocaBase 0 + 88#64) 40 ∗ ptsToUninit (allocaBase 0 + 128#64) 40) ∗
      (ptsToUninit (allocaBase 0 + 168#64) 40 ∗ ptsToUninit (allocaBase 0 + 208#64) 40 ∗
       ptsTo (allocaBase 0 + 248#64) .full (fe51Bytes feE) ∗
       ptsToUninit (allocaBase 0 + 288#64) 40 ∗ ptsToUninit (allocaBase 0 + 328#64) 40)) ∗
     ((ptsToUninit (allocaBase 0 + 368#64) 40 ∗ ptsToUninit (allocaBase 0 + 408#64) 40 ∗
       ptsTo (allocaBase 0 + 448#64) .full (fe51Bytes feU3) ∗
       ptsTo (allocaBase 0 + 488#64) .full (fe51Bytes feDiffSq) ∗
       ptsTo (allocaBase 0 + 528#64) .full (fe51Bytes feA24E)) ∗
      (ptsTo (allocaBase 0 + 568#64) .full (fe51Bytes feU2) ∗
       ptsToUninit (allocaBase 0 + 608#64) 40 ∗ ptsToUninit (allocaBase 0 + 648#64) 40 ∗
       ptsToUninit (allocaBase 0 + 688#64) 40 ∗ ptsToUninit (allocaBase 0 + 728#64) 8)) ∗
     dadInputs a0 a1 a2 dqU1 ptP ptQ u1) ⊢
    VDec.V2.wpBlock onExit (dadCfg pl) montDiffAddDoubleIR allocaBase
      (dadRetPost a0 a1 a2 dqU1 P Q u1 allocaBase) 6
      [.i64 feA24E.l1, .i64 feBB.l1, .i64 (feA24E.l0 + feBB.l0), .i64 feA24E.l2, .i64 feBB.l2,
       .i64 feA24E.l3, .i64 feBB.l3, .i64 feBB.l4, .i64 a0, .i64 a1]
      tailPost := by
  have haddrMul : (dadCfg pl).symAddr 1 = pl.symAddr fe51MulSym := rfl
  dsimp only [dadInputs]
  iStart as [#hctx [[hG1 hG2] [[hG3 hG4] hG5]]]
  iDestruct hG1 as [hs0_0 [hu8 [hu48 [hu88 hu128]]]]
  iDestruct hG2 as [hu168 [hu208 [hE [hu288 hu328]]]]
  iDestruct hG3 as [hu368 [hu408 [hU3 [hDiffSq hA24E]]]]
  iDestruct hG4 as [hU2 [ha608 [ha648 [ha688 ha728]]]]
  iDestruct hG5 as [hPu [hPw [hQu [hQw hU1]]]]
  iDestruct (fe51_split_off (allocaBase 0) 528 feA24E) with [hA24E] as [ha24_0 [ha24_1 [ha24_2 [ha24_3 ha24_4]]]]
  iDestruct (uninit40_split_16_16_8 (allocaBase 0) 608) with [ha608] as [hin0 [hin16 hin32]]
  simp only [Nat.reduceAdd]
  v2_enter_blk montDiffAddDouble_ir_6; v2_steps_flat
  let feInner := fe51Add feA24E feBB
  have ⟨hInner_w, hInner_fp⟩ := fe51Add_wide_of_tight hA24E_t hBB_t
  have hInner_ent := fe51_join_off (allocaBase 0) 608 feInner
  conv at hInner_ent => arg 1; dsimp only [feInner, fe51Add]
  simp only [Nat.reduceAdd] at hInner_ent
  subst_dag
  iDestruct (hInner_ent) with [hin0_0 hin0_1 hin16_0 hin16_1 hin32] as hInner
  have hA24E_rec := fe51_u64_reclaim_off (allocaBase 0) 528 feA24E
  simp only [Nat.reduceAdd] at hA24E_rec
  iMod (hA24E_rec) with [ha24_0 ha24_1 ha24_2 ha24_3 ha24_4] as hu528
  v2_call_pre hctx, wpOps_call_fe51Mul .full .full haddrMul (dad_chkMul pl) hmul_ok hE_t.toWide hInner_w,
    ⟨ab_slot_bnd hab736 (off := 648) (sz := 40), ab_slot_bnd hab736 (off := 248) (sz := 40),
     ab_slot_bnd hab736 (off := 608) (sz := 40)⟩
  iFrame [ha648 hE hInner]
  iIntros feW2 %hpW2 hW2 hE hInner; rcases hpW2 with ⟨hW2_t, hW2_fp⟩
  v2_steps_flat
  v2_call_pre hctx, wpOps_call_fe51Mul dqU1 .full haddrMul (dad_chkMul pl) hmul_ok hu1_w hDiffSq_t.toWide,
    ⟨ab_slot_bnd hab736 (off := 688) (sz := 40), hu1_bnd, ab_slot_bnd hab736 (off := 488) (sz := 40)⟩
  iFrame [ha688 hU1 hDiffSq]
  iIntros feW3 %hpW3 hW3 hU1 hDiffSq; rcases hpW3 with ⟨hW3_t, hW3_fp⟩
  iDestruct (fe51_u128_split_off (allocaBase 0) 568 .full feU2) with [hU2] as [hu2q0 [hu2q1 hu2l4]]
  iDestruct (fe51_u128_split_off (allocaBase 0) 648 .full feW2) with [hW2] as [hw2q0 [hw2q1 hw2l4]]
  iDestruct (fe51_u128_split_off (allocaBase 0) 448 .full feU3) with [hU3] as [hu3q0 [hu3q1 hu3l4]]
  iDestruct (fe51_u128_split_off (allocaBase 0) 688 .full feW3) with [hW3] as [hw3q0 [hw3q1 hw3l4]]
  iDestruct (fe51Bytes_split_q a0 .full ptP.u) with [hPu] as [hpuq0 [hpuq1 hpul4]]
  iDestruct (fe51_u128_split_off a0 40 .full ptP.w) with [hPw] as [hpwq0 [hpwq1 hpwl4]]
  iDestruct (fe51Bytes_split_q a1 .full ptQ.u) with [hQu] as [hquq0 [hquq1 hqul4]]
  iDestruct (fe51_u128_split_off a1 40 .full ptQ.w) with [hQw] as [hqwq0 [hqwq1 hqwl4]]
  simp only [Nat.reduceAdd]
  v2_steps_flat; v2_jump_fast
  v2_enter_blk montDiffAddDouble_ir_7; v2_steps_flat
  let ptP' : MontProj51 := ⟨feU2, feW2⟩; let ptQ' : MontProj51 := ⟨feU3, feW3⟩
  iDestruct (Entails.of_eq (fe51Bytes_eq_ptsToQ a0 .full feU2).symm) with [hpuq0 hpuq1 hpul4] as hPu'
  iDestruct (fe51_u128_join_off a0 40 .full feW2) with [hpwq0 hpwq1 hpwl4] as hPw'
  iDestruct (Entails.of_eq (ptsTo_montProj51Bytes_split a0 .full ptP').symm) with [hPu' hPw'] as hP'
  iDestruct (Entails.of_eq (fe51Bytes_eq_ptsToQ a1 .full feU3).symm) with [hquq0 hquq1 hqul4] as hQu'
  iDestruct (fe51_u128_join_off a1 40 .full feW3) with [hqwq0 hqwq1 hqwl4] as hQw'
  iDestruct (Entails.of_eq (ptsTo_montProj51Bytes_split a1 .full ptQ').symm) with [hQu' hQw'] as hQ'
  have hU2_r := fe51_u128_reclaim_off (allocaBase 0) 568 feU2
  have hW2_r := fe51_u128_reclaim_off (allocaBase 0) 648 feW2
  have hU3_r := fe51_u128_reclaim_off (allocaBase 0) 448 feU3
  have hW3_r := fe51_u128_reclaim_off (allocaBase 0) 688 feW3
  simp only [Nat.reduceAdd] at hU2_r hW2_r hU3_r hW3_r
  iMod (bupd_ptsTo_uninit (allocaBase 0) (Arm64.leBytes64 a2) 8 rfl) with [hs0_0] as hu0
  iMod (fe51_reclaim (allocaBase 0 + 248#64) feE) with [hE] as hu248
  iMod (hU3_r) with [hu3q0 hu3q1 hu3l4] as hu448
  iMod (fe51_reclaim (allocaBase 0 + 488#64) feDiffSq) with [hDiffSq] as hu488
  iMod (hU2_r) with [hu2q0 hu2q1 hu2l4] as hu568
  iMod (fe51_reclaim (allocaBase 0 + 608#64) feInner) with [hInner] as hu608
  iMod (hW2_r) with [hw2q0 hw2q1 hw2l4] as hu648
  iMod (hW3_r) with [hw3q0 hw3q1 hw3l4] as hu688
  iDestruct (dad_alloca_rejoin (allocaBase 0)) with
    [hu0 hu8 hu48 hu88 hu128 hu168 hu208 hu248 hu288 hu328 hu368 hu408 hu448 hu488 hu528 hu568 hu608 hu648 hu688 ha728] as hAlloca
  wp_ret
  dsimp only [dadRetPost]
  iSplitL [hP' hQ' hU1]
  · iSplitL [hP' hQ']
    · iExists ptP'; iExists ptQ'
      iSplitL []; · iPureIntro; exact hvalid_fn feW2 feW3 hW2_t hW3_t (by rw [hW2_fp, hInner_fp]) hW3_fp
      iFrame [hP' hQ']
    · iExact hU1
  · iFrame [hAlloca]

private theorem dad_b3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {allocaBase : VDec.IR.AllocaId → BitVec 64}
    (a0 a1 a2 : BitVec 64) (dqU1 : Dfrac) (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51)
    (feA feB feC feD feAA feBB : Fe51)
    (hab736 : (allocaBase 0).toNat + 736 ≤ Arm64.USER_VA_LIMIT)
    (hP_eq : MontgomeryDefs.montProj51ToPure ptP = P) (hQ_eq : MontgomeryDefs.montProj51ToPure ptQ = Q)
    (hu1_w : Fe51Wide u1) (hu1_bnd : a2.toNat + 40 ≤ 2 ^ 64)
    (hA_w : Fe51Wide feA) (hA_fp : fe51ToFp feA = fpAdd (fe51ToFp ptP.w) (fe51ToFp ptP.u))
    (hB_t : Fe51Tight feB) (hB_fp : fe51ToFp feB = fpSub (fe51ToFp ptP.u) (fe51ToFp ptP.w))
    (hC_w : Fe51Wide feC) (hC_fp : fe51ToFp feC = fpAdd (fe51ToFp ptQ.w) (fe51ToFp ptQ.u))
    (hD_t : Fe51Tight feD) (hD_fp : fe51ToFp feD = fpSub (fe51ToFp ptQ.u) (fe51ToFp ptQ.w))
    (hAA_t : Fe51Tight feAA) (hAA_fp : fe51ToFp feAA = EdwardsModelsDefs.iterFpSq 1 (fe51ToFp feA))
    (hBB_t : Fe51Tight feBB) (hBB_fp : fe51ToFp feBB = EdwardsModelsDefs.iterFpSq 1 (fe51ToFp feB))
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (tailPost : List VDec.IR.Val → SepProp) :
    (ctx ∗
     ((ptsTo (allocaBase 0) .full (Arm64.leBytes64 a2) ∗
       ptsTo (allocaBase 0 + 8#64) .full (fe51Bytes feA) ∗
       ptsTo (allocaBase 0 + 48#64) .full (fe51Bytes feB) ∗
       ptsTo (allocaBase 0 + 88#64) .full (fe51Bytes feC) ∗
       ptsTo (allocaBase 0 + 128#64) .full (fe51Bytes feD)) ∗
      (ptsTo (allocaBase 0 + 168#64) .full (fe51Bytes feAA) ∗
       ptsTo (allocaBase 0 + 208#64) .full (fe51Bytes feBB) ∗
       ptsToUninit (allocaBase 0 + 248#64) 40 ∗ ptsToUninit (allocaBase 0 + 288#64) 40 ∗
       ptsToUninit (allocaBase 0 + 328#64) 40)) ∗
     ((ptsToUninit (allocaBase 0 + 368#64) 40 ∗ ptsToUninit (allocaBase 0 + 408#64) 40 ∗
       ptsToUninit (allocaBase 0 + 448#64) 40 ∗ ptsToUninit (allocaBase 0 + 488#64) 40 ∗
       ptsToUninit (allocaBase 0 + 528#64) 40) ∗
      (ptsToUninit (allocaBase 0 + 568#64) 40 ∗ ptsToUninit (allocaBase 0 + 608#64) 40 ∗
       ptsToUninit (allocaBase 0 + 648#64) 40 ∗ ptsToUninit (allocaBase 0 + 688#64) 40 ∗
       ptsToUninit (allocaBase 0 + 728#64) 8)) ∗
     dadInputs a0 a1 a2 dqU1 ptP ptQ u1) ⊢
    VDec.V2.wpBlock onExit (dadCfg pl) montDiffAddDoubleIR allocaBase
      (dadRetPost a0 a1 a2 dqU1 P Q u1 allocaBase) 3
      [.i64 0x007ffffffffffff0#64, .i64 bias16_0, .i64 19#64, .i64 a0, .i64 a1]
      tailPost := by
  have haddrPow : (dadCfg pl).symAddr 0 = pl.symAddr fe51Pow2kSym := rfl
  have haddrMul : (dadCfg pl).symAddr 1 = pl.symAddr fe51MulSym := rfl
  have haddrRo : (dadCfg pl).symAddr 2 =
      pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id := BitVec.add_zero _
  let hpow2k' := fun dst src dIn fe k => (mont_pow2kSpec_eq dst src dIn fe k) ▸ hpow2k_ok dst src dIn fe k
  dsimp only [dadInputs]
  iStart as [#hctx [[hG1 hG2] [[hG3 hG4] hG5]]]
  iDestruct hG1 as [hs0_0 [hA [hB [hC hD]]]]
  iDestruct hG2 as [hAA [hBB [ha248 [ha288 ha328]]]]
  iDestruct hG3 as [ha368 [ha408 [ha448 [ha488 ha528]]]]
  iDestruct hG4 as [ha568 [ha608 [ha648 [ha688 ha728]]]]
  iDestruct hG5 as [hPu [hPw [hQu [hQw hU1]]]]
  iDestruct (Entails.trans hro (roData_a24Plus1_ent pl)) with [#hctx] as [%hro_bnd #hRoA24]
  -- B3: E = AA - BB -> ab+248
  iDestruct (fe51_split_off (allocaBase 0) 168 feAA) with [hAA] as [haa0 [haa1 [haa2 [haa3 haa4]]]]
  iDestruct (fe51_split_off (allocaBase 0) 208 feBB) with [hBB] as [hbb0 [hbb1 [hbb2 [hbb3 hbb4]]]]
  iDestruct (uninit40_split_16_16_8 (allocaBase 0) 248) with [ha248] as [he0 [he16 he32]]
  v2_enter_blk montDiffAddDouble_ir_3; v2_steps_flat; v2_jump_fast
  let feE := fe51Sub feAA feBB
  have ⟨hE_t, hE_fp⟩ := fe51Sub_props hAA_t.toWide hBB_t.toWide
  have hE_ent := fe51_join_off (allocaBase 0) 248 feE
  conv at hE_ent => arg 1; dsimp only [feE, fe51Sub, fe51WeakReduce]
  subst_dag
  simp only [lit_mask51, lit_bias16_k, sub_add_eq_add_sub, zext64_trunc32_19, umaddl_ushr51_19]
  iDestruct (hE_ent) with [he0_0 he0_1 he16_0 he16_1 he32] as hE
  iDestruct (fe51_join_off (allocaBase 0) 168 feAA) with [haa0 haa1 haa2 haa3 haa4] as hAA
  iDestruct (fe51_join_off (allocaBase 0) 208 feBB) with [hbb0 hbb1 hbb2 hbb3 hbb4] as hBB
  -- B4: DA = A * D, CB = B * C
  v2_enter_blk montDiffAddDouble_ir_4; v2_steps_flat
  v2_call_pre hctx, wpOps_call_fe51Mul .full .full haddrMul (dad_chkMul pl) hmul_ok hA_w hD_t.toWide,
    ⟨ab_slot_bnd hab736 (off := 288) (sz := 40), ab_slot_bnd hab736 (off := 8) (sz := 40),
     ab_slot_bnd hab736 (off := 128) (sz := 40)⟩
  iFrame [ha288 hA hD]
  iIntros feDA %hpDA hDA hA hD; rcases hpDA with ⟨hDA_t, hDA_fp⟩
  iMod (fe51_reclaim (allocaBase 0 + 8#64) feA) with [hA] as hu8
  iMod (fe51_reclaim (allocaBase 0 + 128#64) feD) with [hD] as hu128
  v2_steps_flat
  v2_call_pre hctx, wpOps_call_fe51Mul .full .full haddrMul (dad_chkMul pl) hmul_ok hB_t.toWide hC_w,
    ⟨ab_slot_bnd hab736 (off := 328) (sz := 40), ab_slot_bnd hab736 (off := 48) (sz := 40),
     ab_slot_bnd hab736 (off := 88) (sz := 40)⟩
  iFrame [ha328 hB hC]
  iIntros feCB %hpCB hCB hB hC; rcases hpCB with ⟨hCB_t, hCB_fp⟩
  iMod (fe51_reclaim (allocaBase 0 + 48#64) feB) with [hB] as hu48
  iMod (fe51_reclaim (allocaBase 0 + 88#64) feC) with [hC] as hu88
  iDestruct (fe51_split_off (allocaBase 0) 288 feDA) with [hDA] as [hda0 [hda1 [hda2 [hda3 hda4]]]]
  iDestruct (fe51_split_off (allocaBase 0) 328 feCB) with [hCB] as [hcb0 [hcb1 [hcb2 [hcb3 hcb4]]]]
  iDestruct (uninit40_split_16_16_8 (allocaBase 0) 368) with [ha368] as [hsum0 [hsum16 hsum32]]
  iDestruct (uninit40_split_16_16_8 (allocaBase 0) 408) with [ha408] as [hdif0 [hdif16 hdif32]]
  v2_steps_flat; v2_jump_fast
  -- B5: SumDC, DiffDC, U3, DiffSq, A24E, U2
  v2_enter_blk montDiffAddDouble_ir_5; v2_steps_flat
  let feSumDC := fe51Add feCB feDA; let feDiffDC := fe51Sub feDA feCB
  have ⟨hSumDC_w, hSumDC_fp⟩ := fe51Add_wide_of_tight hCB_t hDA_t
  have ⟨hDiffDC_t, hDiffDC_fp⟩ := fe51Sub_props hDA_t.toWide hCB_t.toWide
  have hSumDC_ent := fe51_join_off (allocaBase 0) 368 feSumDC
  have hDiffDC_ent := fe51_join_off (allocaBase 0) 408 feDiffDC
  conv at hSumDC_ent => arg 1; dsimp only [feSumDC, fe51Add]
  conv at hDiffDC_ent => arg 1; dsimp only [feDiffDC, fe51Sub, fe51WeakReduce]
  subst_dag
  simp only [lit_mask51, sub_add_eq_add_sub, zext64_trunc32_19, umaddl_ushr51_19]
  iDestruct (hSumDC_ent) with [hsum0_0 hsum0_1 hsum16_0 hsum16_1 hsum32] as hSumDC
  iDestruct (hDiffDC_ent) with [hdif0_0 hdif0_1 hdif16_0 hdif16_1 hdif32] as hDiffDC
  iMod (fe51_u64_reclaim_off (allocaBase 0) 288 feDA) with [hda0 hda1 hda2 hda3 hda4] as hu288
  iMod (fe51_u64_reclaim_off (allocaBase 0) 328 feCB) with [hcb0 hcb1 hcb2 hcb3 hcb4] as hu328
  v2_call_pre hctx, wpOps_call_fe51Pow2k .full 1 haddrPow (dad_chkPow pl) hpow2k' hSumDC_w,
    ⟨rfl, ab_slot_bnd hab736 (off := 448) (sz := 40), ab_slot_bnd hab736 (off := 368) (sz := 40)⟩
  iFrame [ha448 hSumDC]
  iIntros feU3 %hpU3 hU3 hSumDC; rcases hpU3 with ⟨hU3_t, hU3_fp⟩
  iMod (fe51_reclaim (allocaBase 0 + 368#64) feSumDC) with [hSumDC] as hu368
  v2_steps_flat
  v2_call_pre hctx, wpOps_call_fe51Pow2k .full 1 haddrPow (dad_chkPow pl) hpow2k' hDiffDC_t.toWide,
    ⟨rfl, ab_slot_bnd hab736 (off := 488) (sz := 40), ab_slot_bnd hab736 (off := 408) (sz := 40)⟩
  iFrame [ha488 hDiffDC]
  iIntros feDiffSq %hpDiffSq hDiffSq hDiffDC; rcases hpDiffSq with ⟨hDiffSq_t, hDiffSq_fp⟩
  iMod (fe51_reclaim (allocaBase 0 + 408#64) feDiffDC) with [hDiffDC] as hu408
  v2_steps_flat
  rw [haddrRo, show (BitVec.ofInt 64 0 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  v2_call_pre hctx, wpOps_call_fe51Mul .discarded .full haddrMul (dad_chkMul pl) hmul_ok
      fe51A24Plus1_tight.toWide hE_t.toWide,
    ⟨ab_slot_bnd hab736 (off := 528) (sz := 40), hro_bnd, ab_slot_bnd hab736 (off := 248) (sz := 40)⟩
  iFrame [ha528 hE]; iSplitL []; · iExact hRoA24
  iIntros feA24E %hpA24E hA24E _hRoDrop hE; rcases hpA24E with ⟨hA24E_t, hA24E_fp⟩
  v2_steps_flat
  v2_call_pre hctx, wpOps_call_fe51Mul .full .full haddrMul (dad_chkMul pl) hmul_ok hAA_t.toWide hBB_t.toWide,
    ⟨ab_slot_bnd hab736 (off := 568) (sz := 40), ab_slot_bnd hab736 (off := 168) (sz := 40),
     ab_slot_bnd hab736 (off := 208) (sz := 40)⟩
  iFrame [ha568 hAA hBB]
  iIntros feU2 %hpU2 hU2 hAA hBB; rcases hpU2 with ⟨hU2_t, hU2_fp⟩
  iMod (fe51_reclaim (allocaBase 0 + 168#64) feAA) with [hAA] as hu168
  iMod (fe51_reclaim (allocaBase 0 + 208#64) feBB) with [hBB] as hu208
  iDestruct (fe51_split_off (allocaBase 0) 528 feA24E) with [hA24E] as [ha24_0 [ha24_1 [ha24_2 [ha24_3 ha24_4]]]]
  v2_steps_flat; v2_jump_fast
  subst_dag
  iDestruct (fe51_join_off (allocaBase 0) 528 feA24E) with [ha24_0 ha24_1 ha24_2 ha24_3 ha24_4] as hA24E
  have hvalid_fn : ∀ feW2 feW3, Fe51Tight feW2 → Fe51Tight feW3 →
      fe51ToFp feW2 = fpMul (fe51ToFp feE) (fpAdd (fe51ToFp feA24E) (fe51ToFp feBB)) →
      fe51ToFp feW3 = fpMul (fe51ToFp u1) (fe51ToFp feDiffSq) →
      MontProj51Valid ⟨feU2, feW2⟩ (montDiffAddAndDoublePure (fe51ToFp u1) P Q).1 ∧
      MontProj51Valid ⟨feU3, feW3⟩ (montDiffAddAndDoublePure (fe51ToFp u1) P Q).2 := by
    intro feW2 feW3 hW2_t hW3_t hW2_fp hW3_fp
    rcases P with ⟨p1, p2⟩; rcases Q with ⟨q1, q2⟩
    dsimp only [MontgomeryDefs.montProj51ToPure] at hP_eq hQ_eq
    injection hP_eq with hp1 hp2; injection hQ_eq with hq1 hq2; subst hp1 hp2 hq1 hq2
    have h1 (x : Nat) : iterFpSq 1 x = fpSq x := fpSq_mod_p x
    refine ⟨⟨⟨hU2_t, hW2_t⟩, ?_⟩, ⟨⟨hU3_t, hW3_t⟩, ?_⟩⟩
    · dsimp only [MontgomeryDefs.montProj51ToPure, montDiffAddAndDoublePure]
      rw [hU2_fp, hW2_fp, hA24E_fp, fe51ToFp_a24Plus1, hE_fp, hAA_fp, hBB_fp,
          iterFpSq_mont_eq, iterFpSq_mont_eq, h1, h1, hA_fp, hB_fp, fpAdd_comm (fe51ToFp ptP.w), w2_inner_eq]
    · dsimp only [MontgomeryDefs.montProj51ToPure, montDiffAddAndDoublePure]
      rw [hU3_fp, hW3_fp, iterFpSq_mont_eq, h1, hSumDC_fp,
          fpAdd_comm (fe51ToFp feCB), hDiffSq_fp, iterFpSq_mont_eq, h1, hDiffDC_fp,
          hDA_fp, hCB_fp, hA_fp, hB_fp, hC_fp, hD_fp,
          fpAdd_comm (fe51ToFp ptP.w), fpAdd_comm (fe51ToFp ptQ.w),
          fpMul_comm (fpAdd (fe51ToFp ptP.u) _), fpMul_comm (fpSub (fe51ToFp ptP.u) _)]
  iApply (dad_b6_ok a0 a1 a2 dqU1 ptP ptQ P Q u1 feBB feE feU3 feDiffSq feA24E feU2
    hab736 hu1_w hu1_bnd hBB_t hE_t hDiffSq_t hA24E_t hvalid_fn hmul_ok tailPost)
  dsimp only [dadInputs]; iSplitL []; · iExact hctx
  iFrame

theorem mont_diff_add_and_double_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl)
    (hven : ∀ off ∈ diffAddAndDoubleCallOffsets,
      pl.veneerAt rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id off = none)
    (hmul_ok : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_ok : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id)
      ctx
      (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1) := by
  have hvenL : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded dadAtom pl :=
    atomVeneersLoaded_of_offsets diffAddAndDoubleCallOffsets dad_relocs_mem hven
  have hv2 : ctx ⊢ FnSpecAt onExit (pl.atomAddr dadAtom.id)
      (dadCallSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1) := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack dadAtom
      montDiffAddDoubleMachCFG montDiffAddDoubleHints montDiffAddDoubleIR
      (dadCallSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1) 224 hcode hvenL montDiffAddDouble_decompiled ?_
      (hstack := by dsimp only [dadCallSpec, CallSpec.fn3_void, CallSig.c, montDiffAddDoubleHints])
      (hnonnull := by decide) (hchkShape := dad_chkShape)
    dsimp only [dadCallSpec]
    v2_start as [#hctx [[%hp [hP [hQ hU1]]] halloca]]
    rcases hp with ⟨rfl, rfl, rfl, ⟨⟨hPu_t, hPw_t⟩, hP_eq⟩, ⟨⟨hQu_t, hQw_t⟩, hQ_eq⟩, hu1_w, hp_bnd, hq_bnd, hu1_bnd⟩
    have hab736 : (allocaBase 0).toNat + 736 ≤ Arm64.USER_VA_LIMIT := (hab 0 736 rfl).2
    have haddrPow : (dadCfg pl).symAddr 0 = pl.symAddr fe51Pow2kSym := rfl
    let hpow2k' := fun dst src dIn fe k => (mont_pow2kSpec_eq dst src dIn fe k) ▸ hpow2k_ok dst src dIn fe k
    iDestruct (Entails.of_eq (ptsTo_montProj51Bytes_split a0 .full ptP)) with [hP] as [hPu hPw]
    iDestruct (Entails.of_eq (ptsTo_montProj51Bytes_split a1 .full ptQ)) with [hQ] as [hQu hQw]
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 a0 .full ptP.u)) with [hPu] as [hpu0 [hpu1 [hpu2 [hpu3 hpu4]]]]
    iDestruct (fe51_split_off a0 40 ptP.w) with [hPw] as [hpw0 [hpw1 [hpw2 [hpw3 hpw4]]]]
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 a1 .full ptQ.u)) with [hQu] as [hqu0 [hqu1 [hqu2 [hqu3 hqu4]]]]
    iDestruct (fe51_split_off a1 40 ptQ.w) with [hQw] as [hqw0 [hqw1 [hqw2 [hqw3 hqw4]]]]
    iDestruct (dad_alloca_split_top (allocaBase 0)) with [halloca] as
      [ha168 [ha168_40 [ha208 [ha248 [ha288 [ha328 [ha368 [ha408 [ha448 [ha488 [ha528 [ha568 [ha608 [ha648 [ha688 ha728]]]]]]]]]]]]]]]
    iDestruct (dad_alloca_split_168 (allocaBase 0)) with [ha168] as
      [hs0 [hs16 [hs32 [hs48 [hs64 [hs80 [hs88 [hs104 [hs120 [hs128 [hs144 hs160]]]]]]]]]]]
    -- B0..B2: A, B, C, D -> ab+8..128; AA, BB -> ab+168, 208
    v2_enter_blk montDiffAddDouble_ir_0; v2_steps_flat; v2_jump_fast
    v2_enter_blk montDiffAddDouble_ir_1; v2_steps_flat; v2_jump_fast
    v2_enter_blk montDiffAddDouble_ir_2; v2_steps_flat
    let feA := fe51Add ptP.w ptP.u; let feB := fe51Sub ptP.u ptP.w
    let feC := fe51Add ptQ.w ptQ.u; let feD := fe51Sub ptQ.u ptQ.w
    have ⟨hA_w, hA_fp⟩ := fe51Add_wide_of_tight hPw_t hPu_t
    have ⟨hB_t, hB_fp⟩ := fe51Sub_props hPu_t.toWide hPw_t.toWide
    have ⟨hC_w, hC_fp⟩ := fe51Add_wide_of_tight hQw_t hQu_t
    have ⟨hD_t, hD_fp⟩ := fe51Sub_props hQu_t.toWide hQw_t.toWide
    have hA_ent := fe51_join_off (allocaBase 0) 8 feA
    have hB_ent := fe51_join_off (allocaBase 0) 48 feB
    have hC_ent := fe51_join_off (allocaBase 0) 88 feC
    have hD_ent := fe51_join_off (allocaBase 0) 128 feD
    conv at hA_ent => arg 1; dsimp only [feA, fe51Add]
    conv at hB_ent => arg 1; dsimp only [feB, fe51Sub, fe51WeakReduce]
    conv at hC_ent => arg 1; dsimp only [feC, fe51Add]
    conv at hD_ent => arg 1; dsimp only [feD, fe51Sub, fe51WeakReduce]
    subst_dag
    simp only [lit_mask51, lit_bias16_k, sub_add_eq_add_sub, zext64_19, zext64_trunc32_19, umaddl_ushr51_19]
    iDestruct (hA_ent) with [hs0_1 hs16_0 hs16_1 hs32_0 hs32_1] as hA
    iDestruct (hB_ent) with [hs48_0 hs48_1 hs64_0 hs64_1 hs80] as hB
    iDestruct (hC_ent) with [hs88_0 hs88_1 hs104_0 hs104_1 hs120] as hC
    iDestruct (hD_ent) with [hs128_0 hs128_1 hs144_0 hs144_1 hs160] as hD
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 a0 .full ptP.u).symm) with [hpu0 hpu1 hpu2 hpu3 hpu4] as hPu
    iDestruct (fe51_join_off a0 40 ptP.w) with [hpw0 hpw1 hpw2 hpw3 hpw4] as hPw
    iDestruct (Entails.of_eq (fe51Bytes_eq_u64x5 a1 .full ptQ.u).symm) with [hqu0 hqu1 hqu2 hqu3 hqu4] as hQu
    iDestruct (fe51_join_off a1 40 ptQ.w) with [hqw0 hqw1 hqw2 hqw3 hqw4] as hQw
    v2_call_pre hctx, wpOps_call_fe51Pow2k .full 1 haddrPow (dad_chkPow pl) hpow2k' hA_w,
      ⟨rfl, ab_slot_bnd hab736 (off := 168) (sz := 40), ab_slot_bnd hab736 (off := 8) (sz := 40)⟩
    iFrame [ha168_40 hA]
    iIntros feAA %hpAA hAA hA; rcases hpAA with ⟨hAA_t, hAA_fp⟩
    v2_steps_flat
    v2_call_pre hctx, wpOps_call_fe51Pow2k .full 1 haddrPow (dad_chkPow pl) hpow2k' hB_t.toWide,
      ⟨rfl, ab_slot_bnd hab736 (off := 208) (sz := 40), ab_slot_bnd hab736 (off := 48) (sz := 40)⟩
    iFrame [ha208 hB]
    iIntros feBB %hpBB hBB hB; rcases hpBB with ⟨hBB_t, hBB_fp⟩
    v2_steps_flat; v2_jump_fast
    iApply (dad_b3_ok a0 a1 a2 dqU1 ptP ptQ P Q u1 feA feB feC feD feAA feBB
      hab736 hP_eq hQ_eq hu1_w hu1_bnd hA_w hA_fp hB_t hB_fp hC_w hC_fp hD_t hD_fp hAA_t hAA_fp hBB_t hBB_fp
      hro hmul_ok hpow2k_ok _)
    dsimp only [dadInputs]; iSplitL []; · iExact hctx
    iFrame
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun _ _ _ => Entails.rfl) hv2
  dsimp only [montDiffAddAndDoubleSpec, dadCallSpec, CallSpec.fn3_void]
  rw [c3_readArgs]
  exact Entails.rfl

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep
