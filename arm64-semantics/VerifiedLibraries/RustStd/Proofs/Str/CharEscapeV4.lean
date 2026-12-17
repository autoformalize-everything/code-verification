/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.Str.CharEscapeV4
public import VerifiedLibraries.RustStd.Proofs.Pure.CharEscapePure
import ProofLib.Core.V4.L2

/-!
# ProofLib V4 Lowering Certificates for `white_space::lookup`, `<char>::is_assigned`, & `<char>::escape_debug_ext`

Placement-generic `NoTpidr` lowering certificates (Cert 1 `checkArm64Atom` L0 → L1 + Cert 2
`checkRaise .erased` L1 → L2) for:
- `core::unicode::unicode_data::white_space::lookup` (`whiteSpaceLookup_lower_l2`),
- `core::char::methods::<impl char>::is_assigned` (`charIsAssigned_lower_l2`),
- `core::char::methods::<impl char>::escape_debug_ext` (`charEscapeDebugExt_lower_l2`).
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.StrV4

namespace VerifiedLibraries.RustStd.StrV4

public section

private theorem whiteSpaceLookup_noTls : fnUsesTlsBase whiteSpaceLookup_l1 = false := by decide
private theorem charIsAssigned_noTls : fnUsesTlsBase charIsAssigned_l1 = false := by decide
private theorem charEscapeDebugExt_noTls : fnUsesTlsBase charEscapeDebugExt_l1 = false := by decide

/-- Placement-generic `NoTpidr` V4 lowering theorem (L0 → L1 → L2) for
    `core::unicode::unicode_data::white_space::lookup`. -/
theorem whiteSpaceLookup_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" false))
    (hGotSym : envCtx.symAddr 0 = pl.gotSlot
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space14WHITESPACE_MAP" false)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr
        rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom.id)
      ctx envCtx cc1_1 0 .sysv whiteSpaceLookup_l2 := by
  have hVen : ctx ⊢ AtomVeneersLoaded
      rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noCallRelocs (by decide))
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidr_noTls onExit
    rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtom
    pl ctx rustStdCallConvTable cc1_1 whiteSpaceLookup_hints whiteSpaceLookup_l1 envCtx
    rfl (fun _ h => h) whiteSpaceLookup_noTls hCode hVen whiteSpaceLookup_cert1
    (by intro _ _ _ _ h; cases h)
    (hGotPairs := by
      intro d hd
      simp only [whiteSpaceLookup_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact ⟨by simpa using hGotSym, hGot⟩)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      whiteSpaceLookup_l2 whiteSpaceLookup_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      whiteSpaceLookup_l1 whiteSpaceLookup_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) whiteSpaceLookup_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := whiteSpaceLookup_l1) rfl
    (affine_elim ctx) hRef hL1

/-- Placement-generic `NoTpidr` V4 lowering theorem (L0 → L1 → L2) for
    `core::char::methods::<impl char>::is_assigned`. -/
theorem charIsAssigned_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (cnStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded
      rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom pl)
    (hCn : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_1 cnStack .sysv = some sig →
      envCtx.calls 0 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget
        (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" false) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget
          (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data13cn_planes_0_311lookup_slow" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom.id)
      ctx envCtx cc1_1 (16 + cnStack) .sysv charIsAssigned_l2 := by
  have hL1 := (arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit
    rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtom
    pl ctx rustStdCallConvTable cc1_1 charIsAssigned_hints charIsAssigned_l1 envCtx
    cnStack (fun _ => cnStack) rfl (fun _ h => h) charIsAssigned_noTls hCode hVen
    charIsAssigned_cert1
    (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [charIsAssigned_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      have hcc : calleeCc = cc1_1 := by
        simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
      subst hcc
      exact hCn sig spec hSig hCall)).forget
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      charIsAssigned_l2 charIsAssigned_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      charIsAssigned_l1 charIsAssigned_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) charIsAssigned_cert2
  exact Arm64AbiLowerSoundTermNoTpidr.of_refines (fnLo := charIsAssigned_l1) rfl
    (affine_elim ctx) hRef hL1

/-- Placement-generic `NoTpidrWith` V4 lowering theorem (L0 → L1 → L2) for
    `core::char::methods::<impl char>::escape_debug_ext`. -/
theorem charEscapeDebugExt_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded
      rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom pl)
    (hCst0 : envCtx.symAddr 0 = pl.atomAddr cst16_off0AtomId)
    (hCst10 : envCtx.symAddr 1 = pl.atomAddr cst16_off10AtomId)
    (hCst80 : envCtx.symAddr 2 = pl.atomAddr cst16_off80AtomId)
    (hIsAssigned : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_1 16 .sysv = some sig →
      envCtx.calls 3 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtomId)
        (V4CallSpec.toCallSpec sig spec))
    (hWhiteSpace : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_1 0 .sysv = some sig →
      envCtx.calls 4 (ccId_gpr 1 1) spec →
      ctx ⊢ FnSpecAt onExit
        (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtomId)
        (V4CallSpec.toCallSpec sig spec))
    (hGrapheme : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_1 0 .sysv = some sig →
      envCtx.calls 5 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget
        (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget
          (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data15grapheme_extend11lookup_slow" false) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hDefIgn : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_1 0 .sysv = some sig →
      envCtx.calls 6 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget
        (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget
          (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data28default_ignorable_code_point11lookup_slow" false) 0)
        (V4CallSpec.toCallSpec sig spec)))
    (hCf : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_1 0 .sysv = some sig →
      envCtx.calls 7 (ccId_gpr 1 1) spec →
      pl.isUndefWeakTarget
        (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) = false ∧
      (ctx ⊢ FnSpecAt onExit
        (pl.resolveTarget
          (.sym "_RNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data2cf11lookup_slow" false) 0)
        (V4CallSpec.toCallSpec sig spec))) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit
      (pl.atomAddr rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom.id)
      ctx envCtx cc3_0 80 .sysv
      (FrameChunksAbLayout 64 charEscapeDebugExt_hints.chunks)
      charEscapeDebugExt_l2 := by
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit
    rNvMNtNtCs2kXltWtc1W_4core4char7methodsc16escape_debug_extAtom
    pl ctx rustStdCallConvTable cc3_0 charEscapeDebugExt_hints charEscapeDebugExt_l1 envCtx
    16 (fun d => d.stackNeed) rfl (fun _ h => h) charEscapeDebugExt_noTls hCode hVen
    charEscapeDebugExt_cert1
    (by
      intro d hd
      simp only [charEscapeDebugExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [charEscapeDebugExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl
      · have hcc : calleeCc = cc1_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          rNvMNtNtCs2kXltWtc1W_4core4char7methodsc11is_assignedAtomId] using hIsAssigned sig spec hSig hCall⟩
      · have hcc : calleeCc = cc1_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact ⟨rfl, by simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
          rNvNtNtNtCs2kXltWtc1W_4core7unicode12unicode_data11white_space6lookupAtomId] using hWhiteSpace sig spec hSig hCall⟩
      · have hcc : calleeCc = cc1_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hGrapheme sig spec hSig hCall
      · have hcc : calleeCc = cc1_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hDefIgn sig spec hSig hCall
      · have hcc : calleeCc = cc1_1 := by simpa [rustStdCallConvTable, ccId_gpr] using hCc.symm
        subst hcc
        exact hCf sig spec hSig hCall)
    (hDataRefs := fun desc hMem => by
      simp only [charEscapeDebugExt_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, cst16_off0AtomId] using hCst0
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, cst16_off10AtomId] using hCst10
      · simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, cst16_off80AtomId] using hCst80)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      charEscapeDebugExt_l2 charEscapeDebugExt_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp (pers_emp_persistent arm64V4Arch.logic)
      charEscapeDebugExt_l1 charEscapeDebugExt_l2 L2Hints.default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) charEscapeDebugExt_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines (fnLo := charEscapeDebugExt_l1) rfl
    (affine_elim ctx) hRef hL1

/-! ## SIMD Raw-Op Evaluators for `escape_debug_ext` Block 15 -/

theorem decodeLE_w128_cst16_off0 :
    Val.decodeLE .w128 escapeDebugCst16Off0Bytes = .v128 escapeDebugCst16Off0Vec := by
  decide +kernel

theorem decodeLE_w128_cst16_off10 :
    Val.decodeLE .w128 escapeDebugCst16Off10Bytes = .v128 escapeDebugCst16Off10Vec := by
  decide +kernel

private theorem forIn_range4_eq {α : Type} (init : α) (f : Nat → α → α) :
    Id.run (forIn [:4] init fun i s => pure (ForInStep.yield (f i s))) =
      f 3 (f 2 (f 1 (f 0 init))) := by
  have h : (Id.run (forIn [:4] init fun i s => pure (ForInStep.yield (f i s)))) =
      Id.run (forIn (List.range' 0 4) init fun i s => pure (ForInStep.yield (f i s))) := by
    simp [Id.run]
  rw [h]; rfl

private theorem lane32_zext (v : BitVec 128) (i : Nat) :
    (v >>> (i * 32)) &&& 0xffffffff#128 = (lane32 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [lane32, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    hj, decide_true, Bool.true_and, Nat.mul_comm i 32]
  by_cases h32 : j < 32
  · have hmask : (0xffffffff#128 : BitVec 128).getLsbD j = true := by
      have : ∀ k : Fin 32, (0xffffffff#128 : BitVec 128).getLsbD k.val = true := by decide
      exact this ⟨j, h32⟩
    simp [h32, hmask]
  · have hmask : (0xffffffff#128 : BitVec 128).getLsbD j = false := by
      change Nat.testBit (0xffffffff : Nat) j = false
      exact Nat.testBit_lt_two_pow (by
        have h1 : (0xffffffff : Nat) < 2 ^ 32 := by decide
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h32, hmask]

private theorem pack4_eq_or_shl (w3 w2 w1 w0 : BitVec 32) :
    ((((0#128 ||| w0.zeroExtend 128 <<< 0) ||| w1.zeroExtend 128 <<< 32) |||
       w2.zeroExtend 128 <<< 64) ||| w3.zeroExtend 128 <<< 96) =
      w3 ++ w2 ++ w1 ++ w0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero,
    BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, Bool.false_or, Nat.sub_zero]
  by_cases h0 : j < 32
  · rw [BitVec.getLsbD_append]
    simp [h0, show j < 64 by omega, show j < 96 by omega]
  · have hge0 : w0.getLsbD j = false := BitVec.getLsbD_of_ge w0 j (by omega)
    by_cases h1 : j < 64
    · rw [BitVec.getLsbD_append]
      simp only [h0, ↓reduceIte]
      rw [BitVec.getLsbD_append]
      simp [h1, hge0, show j - 32 < 32 by omega, show j - 32 < 128 by omega,
        show j < 96 by omega]
    · have hge1 : w1.getLsbD (j - 32) = false := BitVec.getLsbD_of_ge w1 (j - 32) (by omega)
      by_cases h2 : j < 96
      · rw [BitVec.getLsbD_append]
        simp only [h0, ↓reduceIte]
        rw [BitVec.getLsbD_append]
        simp only [show ¬(j - 32 < 32) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]
        have heq : j - 32 - 32 = j - 64 := by omega
        simp [h1, h2, hge0, hge1, heq, show j - 64 < 32 by omega, show j - 64 < 128 by omega]
      · have hge2 : w2.getLsbD (j - 64) = false := BitVec.getLsbD_of_ge w2 (j - 64) (by omega)
        rw [BitVec.getLsbD_append]
        simp only [h0, ↓reduceIte]
        rw [BitVec.getLsbD_append]
        simp only [show ¬(j - 32 < 32) by omega, ↓reduceIte]
        rw [BitVec.getLsbD_append]
        simp only [show ¬(j - 32 - 32 < 32) by omega, ↓reduceIte]
        have heq : j - 32 - 32 - 32 = j - 96 := by omega
        simp [h1, h2, hge0, hge1, hge2, heq, show j - 96 < 128 by omega]

private theorem zext128_add_mask32 (x y : BitVec 32) :
    (x.zeroExtend 128 + y.zeroExtend 128) &&& 0xffffffff#128 = (x + y).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_add]
  have hx := x.isLt; have hy := y.isLt
  have hmask : (0xffffffff#128 : BitVec 128).toNat = 2 ^ 32 - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : x.toNat + y.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : (x.toNat + y.toNat) % 2 ^ 32 < 2 ^ 128)]

private theorem zext128_ult_iff (x y : BitVec 32) :
    BitVec.ult (x.zeroExtend 128) (y.zeroExtend 128) = BitVec.ult x y := by
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_setWidth]
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 128)]

private theorem zipSimdLanes_4s (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 32 vn vm f =
      (((0#128
        ||| (f ((lane32 vn 0).zeroExtend 128) ((lane32 vm 0).zeroExtend 128) &&& 0xffffffff#128) <<< 0)
        ||| (f ((lane32 vn 1).zeroExtend 128) ((lane32 vm 1).zeroExtend 128) &&& 0xffffffff#128) <<< 32)
        ||| (f ((lane32 vn 2).zeroExtend 128) ((lane32 vm 2).zeroExtend 128) &&& 0xffffffff#128) <<< 64)
        ||| (f ((lane32 vn 3).zeroExtend 128) ((lane32 vm 3).zeroExtend 128) &&& 0xffffffff#128) <<< 96 := by
  have h1 : zipSimdLanes true 32 vn vm f =
      Id.run (forIn [:4] 0#128 fun i acc =>
        pure (ForInStep.yield (acc |||
          (f ((vn >>> (i * 32)) &&& 0xffffffff#128)
             ((vm >>> (i * 32)) &&& 0xffffffff#128) &&& 0xffffffff#128) <<< (i * 32)))) := rfl
  rw [h1, forIn_range4_eq]
  rw [lane32_zext vn 0, lane32_zext vm 0, lane32_zext vn 1, lane32_zext vm 1,
      lane32_zext vn 2, lane32_zext vm 2, lane32_zext vn 3, lane32_zext vm 3]

theorem simdEval_dup4s (a1 : BitVec 64) :
    arm64RawSimdEval 5185 [.int .w64 a1] = some [.v128 (dup4s (a1.truncate 32))] := by
  have hraw : (5185 : RawId) = (SimdRawKey.insDup true false 4#5 1#4).toRawId := by decide
  rw [hraw, ← arm64RawSimdRel_iff_eval _ _ _ (by decide),
    arm64RawSimdRel_insDup_dupGpr_iff (by decide)]
  have hLoop :
      mapSimdLanes true (simdInsDupEsize 4#5) 0#128
        (fun _ => BitVec.zeroExtend 128 a1 &&& (1#128 <<< simdInsDupEsize 4#5 - 1#128)) =
      let lane := (BitVec.zeroExtend 128 a1 &&& 0xffffffff#128) &&& 0xffffffff#128
      ((((0#128 ||| lane <<< 0) ||| lane <<< 32) ||| lane <<< 64) ||| lane <<< 96) :=
    forIn_range4_eq 0#128 (fun i acc => acc ||| ((BitVec.zeroExtend 128 a1 &&& 0xffffffff#128) &&& 0xffffffff#128) <<< (i * 32))
  have hLane : ((BitVec.zeroExtend 128 a1 &&& 0xffffffff#128) &&& 0xffffffff#128) =
      (a1.truncate 32).zeroExtend 128 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_setWidth]
    have hmask : (0xffffffff#128 : BitVec 128).toNat = 2 ^ 32 - 1 := by decide
    have ha := a1.isLt
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega : a1.toNat < 2 ^ 128), Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : a1.toNat % 2 ^ 32 < 2 ^ 128)]
  rw [hLoop]
  dsimp only
  rw [hLane]
  unfold dup4s
  exact congrArg (fun v => [Val.v128 v]) (pack4_eq_or_shl _ _ _ _).symm

theorem simdEval_add4s (a b : BitVec 128) :
    arm64RawSimdEval 848 [.v128 a, .v128 b] = some [.v128 (add4s a b)] := by
  have hkey : SimdRawKey.ofRawId? 848 = some (.threeSame true false 2#2 0x10#5) := by decide
  have h1 : evalSimdThreeSameVal true false 2#2 0x10#5 0#128 a b =
      some (zipSimdLanes true 32 a b (fun x y => x + y)) := by
    simp [evalSimdThreeSameVal]
  unfold arm64RawSimdEval
  rw [hkey]
  dsimp only
  rw [show simdThreeSameValid true false 2#2 0x10#5 = true by decide,
      show simdThreeSameReadsRd false 2#2 0x10#5 = false by decide,
      show (0x10#5 == 5#5) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, h1, zipSimdLanes_4s, Option.map,
    zext128_add_mask32, add4s]
  exact congrArg (fun v => some [Val.v128 v]) (pack4_eq_or_shl _ _ _ _)

theorem simdEval_cmhi4s (hi lo : BitVec 128) :
    arm64RawSimdEval 966 [.v128 hi, .v128 lo] = some [.v128 (cmhi4s hi lo)] := by
  have hkey : SimdRawKey.ofRawId? 966 = some (.threeSame true true 2#2 0x06#5) := by decide
  have h1 : evalSimdThreeSameVal true true 2#2 0x06#5 0#128 hi lo =
      some (zipSimdLanes true 32 hi lo (fun x y => if BitVec.ult y x then 0xffffffff#128 else 0#128)) := by
    simp [evalSimdThreeSameVal]
  have hm : ∀ b : Bool,
      (if b = true then 0xffffffff#128 else 0#128) &&& 0xffffffff#128 =
      (if b = true then 0xffffffff#32 else 0#32).zeroExtend 128 := by
    intro b; cases b <;> decide
  unfold arm64RawSimdEval
  rw [hkey]
  dsimp only
  rw [show simdThreeSameValid true true 2#2 0x06#5 = true by decide,
      show simdThreeSameReadsRd true 2#2 0x06#5 = false by decide,
      show (0x06#5 == 5#5) = false by decide]
  simp only [Bool.false_eq_true, ↓reduceIte, h1, zipSimdLanes_4s, Option.map,
    zext128_ult_iff, hm, cmhi4s]
  exact congrArg (fun v => some [Val.v128 v]) (pack4_eq_or_shl _ _ _ _)

theorem simdEval_umaxv4s (v : BitVec 128) :
    arm64RawSimdEval 1994 [.v128 v] = some [.v128 ((umaxv4s v).zeroExtend 128)] := by
  have hkey : SimdRawKey.ofRawId? 1994 = some (.acrossLanes true true 2#2 0x0a#5) := by decide
  have h1 : evalSimdAcrossLanesVal true true 2#2 0x0a#5 v =
      some (Id.run (forIn [:4] 0#128 fun i cur =>
        let lane := (v >>> (i * 32)) &&& 0xffffffff#128
        if BitVec.ult cur lane then pure (ForInStep.yield lane) else pure (ForInStep.yield cur))) := rfl
  have h2 : Id.run (forIn [:4] 0#128 fun i cur =>
        let lane := (v >>> (i * 32)) &&& 0xffffffff#128
        if BitVec.ult cur lane then pure (ForInStep.yield lane) else pure (ForInStep.yield cur)) =
      Id.run (forIn (List.range' 0 4) 0#128 fun i cur =>
        let lane := (v >>> (i * 32)) &&& 0xffffffff#128
        if BitVec.ult cur lane then pure (ForInStep.yield lane) else pure (ForInStep.yield cur)) := by
    simp [Id.run]
  have h3 : ∀ (xs : List Nat) (init : BitVec 128),
      Id.run (forIn xs init fun i cur =>
        let lane := (v >>> (i * 32)) &&& 0xffffffff#128
        if BitVec.ult cur lane then pure (ForInStep.yield lane) else pure (ForInStep.yield cur)) =
      xs.foldl (fun cur i =>
        let lane := (v >>> (i * 32)) &&& 0xffffffff#128
        if BitVec.ult cur lane then lane else cur) init := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
      intro init
      cases h : BitVec.ult init ((v >>> (x * 32)) &&& 0xffffffff#128) <;> simp [h, ih]
  have hr4 : List.range' 0 4 = [0, 1, 2, 3] := rfl
  unfold arm64RawSimdEval
  rw [hkey]
  simp only [show simdAcrossLanesValid true true 2#2 0x0a#5 = true by decide, ↓reduceIte,
    h1, h2, hr4, h3 [0, 1, 2, 3] 0#128, List.foldl, Option.map]
  rw [lane32_zext v 0, lane32_zext v 1, lane32_zext v 2, lane32_zext v 3]
  congr 1; congr 1; congr 1
  have h0 : (if BitVec.ult 0#128 ((lane32 v 0).zeroExtend 128) = true then (lane32 v 0).zeroExtend 128 else 0#128) =
      (lane32 v 0).zeroExtend 128 := by
    by_cases hz : (lane32 v 0).toNat = 0
    · have hze : (lane32 v 0).zeroExtend 128 = 0#128 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, hz]
      rw [hze]; simp
    · have hlt : BitVec.ult 0#128 ((lane32 v 0).zeroExtend 128) = true := by
        simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
        have := (lane32 v 0).isLt; omega
      simp [hlt]
  rw [h0]
  have hmax : ∀ (a b c d : BitVec 32),
      let step := fun (cur x : BitVec 32) => if BitVec.ult cur x then x else cur
      (if BitVec.ult (if BitVec.ult (if BitVec.ult (a.zeroExtend 128) (b.zeroExtend 128) then b.zeroExtend 128 else a.zeroExtend 128) (c.zeroExtend 128) then c.zeroExtend 128 else if BitVec.ult (a.zeroExtend 128) (b.zeroExtend 128) then b.zeroExtend 128 else a.zeroExtend 128) (d.zeroExtend 128) then d.zeroExtend 128 else if BitVec.ult (if BitVec.ult (a.zeroExtend 128) (b.zeroExtend 128) then b.zeroExtend 128 else a.zeroExtend 128) (c.zeroExtend 128) then c.zeroExtend 128 else if BitVec.ult (a.zeroExtend 128) (b.zeroExtend 128) then b.zeroExtend 128 else a.zeroExtend 128) =
      (step (step a b) (step c d)).zeroExtend 128 := by
    intro a b c d
    have hite : ∀ (p : Bool) (x y : BitVec 32),
        (if p = true then x.zeroExtend 128 else y.zeroExtend 128) = (if p = true then x else y).zeroExtend 128 := by
      intro p x y; cases p <;> rfl
    simp only [zext128_ult_iff, hite]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.ult, decide_eq_true_eq]
    repeat (split <;> try omega)
  unfold umaxv4s
  exact hmax (lane32 v 0) (lane32 v 1) (lane32 v 2) (lane32 v 3)

theorem simdEval_fmovWFromS (v : BitVec 128) :
    arm64RawSimdEval 272 [.v128 v] = some [.int .w64 ((v.truncate 32).zeroExtend 64)] := rfl

end

end VerifiedLibraries.RustStd.StrV4
