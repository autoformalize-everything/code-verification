/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeNestedFinalize
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-! # Stride Check, Head Activation & Post-Unlink Step Helpers (`NontrivialFreeNestedUnlinkStep`) -/

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust ProofLib.V4 ProofLib.Arm64.V4

/-! ## 1. Sub-Word Exposure, `.rodata` Stride Check & `usage_by_class[sc]` Decrement -/

theorem ptsToU64_lo8_lo16_eq (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w =
      (ptsTo addr .full [BitVec.truncate 8 w] ∗
       ptsTo (addr + 1#64) .full ((leBytes64 w).drop 1)) ∧
    ptsToU64 addr .full w =
      (ptsToU16 addr .full (BitVec.truncate 16 w) ∗
       ptsTo (addr + 2#64) .full ((leBytes64 w).drop 2)) := by
  have hb0 : w.extractLsb' 0 8 = BitVec.truncate 8 w := by ext i hi; simp
  have hb01 : [w.extractLsb' 0 8, w.extractLsb' 8 8] = leBytes16 (BitVec.truncate 16 w) := by
    unfold leBytes16; congr 1
    · ext i hi; simp [show i < 16 by omega]
    · congr 1; ext i hi; simp; omega
  refine ⟨?_, ?_⟩
  · unfold ptsToU64
    have htk : leBytes64 w = [BitVec.truncate 8 w] ++ (leBytes64 w).drop 1 := by
      unfold leBytes64; simp [hb0]
    conv => lhs; rw [htk]
    exact ptsTo_append (by simp [leBytes64])
  · unfold ptsToU64 ptsToU16
    have htk : leBytes64 w = leBytes16 (BitVec.truncate 16 w) ++ (leBytes64 w).drop 2 := by
      rw [← hb01]; unfold leBytes64; rfl
    conv => lhs; rw [htk]
    rw [ptsTo_append (by simp [leBytes16, leBytes64])]
    unfold leBytes16; rfl

/-- V4 `blk 8` (`+0x94 .. +0xb4`): `.rodata` load of `malloc_size_classesAtom[sc]`, branching to
    `blk 13` with `Pure.sizeClassStride sc ≤ mapPages * 4096 - 16`, or `blk 9`. -/
theorem nf_v4_rodata_sc_blk8 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} {sc mapPages : Nat} {x1 x3 x4 flags x6 x19 : BitVec 64}
    (henv : NfEnvOk pl envCtx) (hsc : sc < 48)
    (hmp_pos : 0 < mapPages) (hmp_lim : mapPages * 4096 ≤ USER_VA_LIMIT)
    (hflags_hi : flags &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 (mapPages * 4096))
    (h_blk13 : Pure.sizeClassStride sc ≤ mapPages * 4096 - 16 →
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 13
          [.int .w64 (BitVec.ofNat 64 sc), .int .w64 x1, .int .w64 x3, .int .w64 x4,
           .int .w64 x6, .int .w64 (BitVec.ofNat 64 sc), .int .w64 x19])
    (h_blk9 :
      (RODataAtomLoaded malloc_size_classesAtom pl ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 9
          [.int .w64 (BitVec.ofNat 64 sc), .int .w64 x4, .int .w64 x6,
           .int .w64 (BitVec.ofNat 64 sc), .int .w64 x19]) :
    (RODataAtomLoaded malloc_size_classesAtom pl ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 8
        [.int .w64 (BitVec.ofNat 64 sc), .int .w64 x1, .int .w64 x3, .int .w64 x4,
         .int .w64 flags, .int .w64 x6, .int .w64 x19] := by
  let scAddr := pl.atomAddr malloc_size_classesAtom.id
  have hdup : (RODataAtomLoaded malloc_size_classesAtom pl ∗ F) ⊢
      (ptsToU16 (scAddr + BitVec.ofNat 64 (2 * sc)) .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) ∗
        (RODataAtomLoaded malloc_size_classesAtom pl ∗ F)) :=
    extract_pers (Entails.trans (sepConj_elim_left _ F) (roData_sizeClass_u16 hsc))
  refine Entails.trans hdup ?_
  have hsym2 : envCtx.symAddr 2 = scAddr := henv.sc_addr
  have hsext_sc : BitVec.signExtend 64 (BitVec.ofNat 32 sc) <<< 1 = BitVec.ofNat 64 (2 * sc) :=
    (show ∀ k : Fin 48, BitVec.signExtend 64 (BitVec.ofNat 32 k.val) <<< 1 = BitVec.ofNat 64 (2 * k.val) by decide) ⟨sc, hsc⟩
  have hash_sc : (BitVec.ofNat 64 sc <<< 32).sshiftRight 32 = BitVec.ofNat 64 sc :=
    (show ∀ k : Fin 48, (BitVec.ofNat 64 k.val <<< 32).sshiftRight 32 = BitVec.ofNat 64 k.val by decide) ⟨sc, hsc⟩
  have hstride_val : ((BitVec.setWidth 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) &&& 0xffff#64) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride sc) :=
    (show ∀ k : Fin 48, ((BitVec.setWidth 64 (BitVec.ofNat 16 (Pure.sizeClassUnits k.val)) &&& 0xffff#64) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride k.val) by decide) ⟨sc, hsc⟩
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hx2_val : BitVec.ofNat 64 (mapPages * 4096) - 16#64 = BitVec.ofNat 64 (mapPages * 4096 - 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show mapPages * 4096 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show mapPages * 4096 - 16 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]
    · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show mapPages * 4096 < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64)]; omega
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[8] rfl _ ?_
  nf_pure
  refine ShallowHelpers.wpOps_load_u16_erased (addr := scAddr + BitVec.ofNat 64 (2 * sc))
    (by simp [envGet, hsym2, hsext_sc]) ?_
  nf_pure
  by_cases hle : Pure.sizeClassStride sc ≤ mapPages * 4096 - 16
  · have hsc_bnd := (Pure.sizeClassStride_bounds hsc).2
    have huge_t : (BitVec.ofNat 64 (Pure.sizeClassStride sc)).ule (BitVec.ofNat 64 (mapPages * 4096 - 16)) = true := by
      rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hle
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
      (args' := [.int .w64 (BitVec.ofNat 64 sc), .int .w64 x1, .int .w64 x3, .int .w64 x4,
        .int .w64 x6, .int .w64 (BitVec.ofNat 64 sc), .int .w64 x19])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
          rw [show (4#64).toNat % 64 = 4 by decide, hflags_hi, hx2_val, show BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) = BitVec.setWidth 64 _ from rfl, hstride_val]; exact huge_t)
      (by simp [envGetList, envGet, hash_sc]) ?_)
    exact Entails.trans (sepConj_elim_right _ _) (h_blk13 hle)
  · have hsc_bnd := (Pure.sizeClassStride_bounds hsc).2
    have huge_f : (BitVec.ofNat 64 (Pure.sizeClassStride sc)).ule (BitVec.ofNat 64 (mapPages * 4096 - 16)) = false := by
      rw [Bool.eq_false_iff]; intro h
      rw [BitVec.ule_iff_le, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact hle h
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (BitVec.ofNat 64 sc), .int .w64 x4, .int .w64 x6,
        .int .w64 (BitVec.ofNat 64 sc), .int .w64 x19])
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
          rw [show (4#64).toNat % 64 = 4 by decide, hflags_hi, hx2_val, show BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) = BitVec.setWidth 64 _ from rfl, hstride_val]; exact huge_f)
      (by simp [envGetList, envGet, hash_sc]) ?_)
    exact Entails.trans (sepConj_elim_right _ _) h_blk9

@[expose] def usageFrameSepAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState) (sc physBudget slotsBudget : Nat) : SepProp :=
  let c := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep c st ∗ ptsToU32 (c + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep c st ∗
  mallocCtxActiveSep c st ∗ mallocCtxUsageRestSep c st sc ∗ mallocCtxUnmapSep c st ∗ mallocCtxBouncesSep c st ∗
  ptsTo (c + 0x390#64) .full [st.seq] ∗ mallocCtxTailSepAt vg c st physBudget slotsBudget

abbrev usageFrameSep (pl : LinkPlacement) (st : Pure.MallocngState) (sc physBudget slotsBudget : Nat) : SepProp :=
  usageFrameSepAt .gib64 pl st sc physBudget slotsBudget

theorem allocMetaStateSep_eq_usage {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full (st.usageByClass.getD sc 0#64) ∗
        usageFrameSepAt vg pl st sc physBudget slotsBudget) := by
  rw [allocMetaStateSep_eq_slotFields, mallocCtxUsageSep_extract _ st hsc]; unfold usageFrameSepAt; dsimp only; generalize pl.atomAddr malloc_contextAtom.id = c; sep_perm

private theorem usageFrameSep_set {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState) {sc : Nat} (_hlen : st.usageByClass.length = 48)
    (v : BitVec 64) (physBudget slotsBudget : Nat) :
    usageFrameSepAt vg pl { st with usageByClass := st.usageByClass.set sc v } sc physBudget slotsBudget = usageFrameSepAt vg pl st sc physBudget slotsBudget := by
  let stNew : Pure.MallocngState := { st with usageByClass := st.usageByClass.set sc v }; unfold usageFrameSepAt; dsimp only
  rw [mallocCtxHeadSep_congr _ (st := stNew) (st' := st) rfl rfl, mallocCtxMidSep_congr _ (st := stNew) (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl,
      mallocCtxActiveSep_congr _ (st := stNew) (st' := st) rfl rfl,
      mallocCtxUsageRestSep_congr _ (st := stNew) (st' := st) (fun i hne => by simp [stNew, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]),
      mallocCtxUnmapSep_congr _ (st := stNew) (st' := st) rfl, mallocCtxBouncesSep_congr _ (st := stNew) (st' := st) rfl,
      mallocCtxTailSep_congr _ (st := stNew) (st' := st) rfl rfl rfl rfl rfl rfl rfl rfl]
attribute [irreducible] usageFrameSepAt

/-- V4 `blk 10` (`+0xbc -> blk 28`): decrements `ctx.usage_by_class[sc]` by `lastIdx + 1`. -/
theorem nf_v4_usage_dec_blk10 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} {st : Pure.MallocngState} {sc lastIdx physBudget slotsBudget : Nat}
    {x0 x19 : BitVec 64}
    (henv : NfEnvOk pl envCtx) (hsc : sc < 48) (hlast : lastIdx < 32) (hul : st.usageByClass.length = 48)
    (hcont :
      let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
      (allocMetaStateSepAt vg pl { st with usageByClass := uDec } physBudget slotsBudget ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 28 [.int .w64 x0, .int .w64 x19]) :
    (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 10
        [.int .w64 x0, .int .w64 (BitVec.ofNat 64 lastIdx), .int .w64 (BitVec.ofNat 64 sc), .int .w64 x19] := by
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have hsym1 : envCtx.symAddr 1 = ctxAddr := henv.ctx_addr
  have hu_addr : ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc) := by
    rw [(show ∀ k : Fin 48, (BitVec.ofNat 64 k.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * k.val) by decide) ⟨sc, hsc⟩]
  have hsub_eq : BitVec.signExtend 64 (BitVec.ofNat 32 lastIdx + 1#32) = BitVec.ofNat 64 (lastIdx + 1) :=
    (show ∀ k : Fin 32, BitVec.signExtend 64 (BitVec.ofNat 32 k.val + 1#32) = BitVec.ofNat 64 (k.val + 1) by decide) ⟨lastIdx, hlast⟩
  rw [allocMetaStateSep_eq_usage pl st hsc, ← hu_addr]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[10] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3)
    (by simp [envGet, hsym1]) ?_
  nf_pure
  refine ShallowHelpers.wpOps_store_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3)
    (newV := st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
    (by simp [envGet, hsym1]) (by simp [envGet, hsub_eq, List.getD_eq_getElem?_getD, Option.getD]) ?_
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (ErasedSteps.wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_)
  refine Entails.trans ?_ hcont
  let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
  have hsc_u : sc < st.usageByClass.length := by omega
  rw [allocMetaStateSep_eq_usage pl { st with usageByClass := uDec } hsc, usageFrameSep_set pl st hul, hu_addr,
      show uDec.getD sc 0#64 = st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1) by
        simp [uDec, List.getD_eq_getElem?_getD, List.getElem?_set_self hsc_u]]
  sep_perm

/-- V4 `blk 11` (`+0xc0 -> blk 28`): asserts `x20 == ctxPage` and decrements `ctx.usage_by_class[sc]`. -/
theorem nf_v4_usage_dec_blk11 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} {st : Pure.MallocngState} {sc lastIdx physBudget slotsBudget : Nat}
    {x0 x19 : BitVec 64}
    (henv : NfEnvOk pl envCtx) (hsc : sc < 48) (hlast : lastIdx < 32) (hul : st.usageByClass.length = 48)
    (hcont :
      let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
      (allocMetaStateSepAt vg pl { st with usageByClass := uDec } physBudget slotsBudget ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 28 [.int .w64 x0, .int .w64 x19]) :
    (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 11
        [.int .w64 x0, .int .w64 (BitVec.ofNat 64 lastIdx), .int .w64 (BitVec.ofNat 64 sc), .int .w64 x19,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)] := by
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  have hsym1 : envCtx.symAddr 1 = ctxAddr := henv.ctx_addr
  have hu_addr : ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc) := by
    rw [(show ∀ k : Fin 48, (BitVec.ofNat 64 k.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * k.val) by decide) ⟨sc, hsc⟩]
  have hsub_eq : BitVec.signExtend 64 (BitVec.ofNat 32 lastIdx + 1#32) = BitVec.ofNat 64 (lastIdx + 1) :=
    (show ∀ k : Fin 32, BitVec.signExtend 64 (BitVec.ofNat 32 k.val + 1#32) = BitVec.ofNat 64 (k.val + 1) by decide) ⟨lastIdx, hlast⟩
  rw [allocMetaStateSep_eq_usage pl st hsc, ← hu_addr]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks0[11] rfl _ ?_
  nf_pure
  refine ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _ (by simp [envGet, Val.asBool, hsym1, ctxAddr]) ?_
  nf_pure
  nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3)
    (by simp [envGet, hsym1]) ?_
  nf_pure
  refine ShallowHelpers.wpOps_store_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 sc + 0x3a#64) <<< 3)
    (newV := st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
    (by simp [envGet, hsym1]) (by simp [envGet, hsub_eq, List.getD_eq_getElem?_getD, Option.getD]) ?_
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (ErasedSteps.wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_)
  refine Entails.trans ?_ hcont
  let uDec := st.usageByClass.set sc (st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1))
  have hsc_u : sc < st.usageByClass.length := by omega
  rw [allocMetaStateSep_eq_usage pl { st with usageByClass := uDec } hsc, usageFrameSep_set pl st hul, hu_addr,
      show uDec.getD sc 0#64 = st.usageByClass.getD sc 0#64 - BitVec.ofNat 64 (lastIdx + 1) by
        simp [uDec, List.getD_eq_getElem?_getD, List.getElem?_set_self hsc_u]]
  sep_perm

/-! ## 2. Head Activation (`blk 37..44`) & Post-Unlink Finalization (`blk 27, 45, 28`) -/

private theorem nf_v4_act_llsc_blk42 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {mAddr x5 x6 x19 x20 : BitVec 64} {fm fmNew : BitVec 32}
    (hm28_al : (mAddr + 28#64).toNat % 4 = 0) :
    ∀ (fuel : Nat),
      ((ptsToU32 (mAddr + 28#64) .full fmNew ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 44
          [.int .w64 (fm.zeroExtend 64), .int .w64 mAddr, .int .w64 x6, .int .w64 x19, .int .w64 x20]) →
      (exclFuel fuel ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 42
          [.int .w64 (fmNew.zeroExtend 64), .int .w64 (mAddr + 28#64), .int .w64 (fm.zeroExtend 64),
           .int .w64 mAddr, .int .w64 x5, .int .w64 x6, .int .w64 x19, .int .w64 x20] := by
  intro fuel hcont
  have hand3 := bv64_and3_eq_zero_of_mod4 hm28_al
  induction fuel with
  | zero =>
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[6] rfl _ ?_
    nf_pure
    refine ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _ (by simp [envGet, Val.asBool, hand3]) ?_
    nf_pull (ptsToU32 (mAddr + 28#64) _ _)
    refine ShallowHelpers.wpOps_cons_loadAtm_w32_erased (addr := mAddr + 28#64) rfl ?_
    nf_pure
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (fmNew.zeroExtend 64), .int .w64 (mAddr + 28#64), .int .w64 (fm.zeroExtend 64),
        .int .w64 mAddr, .int .w64 x5, .int .w64 x6, .int .w64 x19, .int .w64 x20])
      (by simp [envGet, Val.asBool]) rfl ?_)
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[7] rfl _ ?_
    nf_pure
    refine ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _ (by simp [envGet, Val.asBool, hand3]) ?_
    nf_pure
    refine Entails.trans (by sep_perm : _ ⊢ exclFuel 0 ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F) ?_
    refine ShallowHelpers.wpOps_cons_storeExcl_w32_erased (addr := mAddr + 28#64) (newV := fmNew) rfl (by simp [envGet, Val.encodeLE]) ?_ (fun h0 => by omega)
    nf_pure
    refine wpOps_pure_select_true rfl rfl rfl ?_
    nf_pure
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (fm.zeroExtend 64), .int .w64 mAddr, .int .w64 x6, .int .w64 x19, .int .w64 x20])
      (by simp [envGet, Val.asBool]) rfl ?_)
    exact hcont
  | succ k ih =>
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[6] rfl _ ?_
    nf_pure
    refine ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _ (by simp [envGet, Val.asBool, hand3]) ?_
    nf_pull (ptsToU32 (mAddr + 28#64) _ _)
    refine ShallowHelpers.wpOps_cons_loadAtm_w32_erased (addr := mAddr + 28#64) rfl ?_
    nf_pure
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (fmNew.zeroExtend 64), .int .w64 (mAddr + 28#64), .int .w64 (fm.zeroExtend 64),
        .int .w64 mAddr, .int .w64 x5, .int .w64 x6, .int .w64 x19, .int .w64 x20])
      (by simp [envGet, Val.asBool]) rfl ?_)
    refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[7] rfl _ ?_
    nf_pure
    refine ErasedSteps.wpOps_cons_assert_erased _ _ _ _ _ _ _ _ _ (by simp [envGet, Val.asBool, hand3]) ?_
    nf_pure
    refine Entails.trans (by sep_perm : _ ⊢ exclFuel (k + 1) ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ F) ?_
    refine ShallowHelpers.wpOps_cons_storeExcl_w32_erased (addr := mAddr + 28#64) (newV := fmNew) rfl (by simp [envGet, Val.encodeLE]) ?_ ?_
    · nf_pure
      refine wpOps_pure_select_true rfl rfl rfl ?_
      nf_pure
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
        (args' := [.int .w64 (fm.zeroExtend 64), .int .w64 mAddr, .int .w64 x6, .int .w64 x19, .int .w64 x20])
        (by simp [envGet, Val.asBool]) rfl ?_)
      exact hcont
    · intro _
      nf_pure
      refine wpOps_pure_select_false rfl rfl rfl ?_
      nf_pure
      refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
        (args' := [.int .w64 (fmNew.zeroExtend 64), .int .w64 (mAddr + 28#64), .int .w64 (fm.zeroExtend 64),
          .int .w64 mAddr, .int .w64 x5, .int .w64 x6, .int .w64 x19, .int .w64 x20])
        (by simp [envGet, Val.asBool]) rfl ?_)
      rw [Nat.add_sub_cancel]
      exact ih

/-- V4 `blk 37..44 -> blk 27`: activates the new head of `ctx.active[sc]` when non-null. -/
theorem nf_v4_activate_blk37 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post : List Val → SepProp} {F : SepProp}
    {pl : LinkPlacement} {stUnl : Pure.MallocngState} {sc hPos physBudget slotsBudget fuel : Nat}
    {x19 : BitVec 64}
    (henv : NfEnvOk pl envCtx) (hsc : sc < 48) (hhPos : hPos < stUnl.groups.length)
    (hact_eq : activeHeadMetaAddr stUnl sc = (stUnl.groups[hPos]'hhPos).metaAddr)
    (hav0 : (stUnl.groups[hPos]'hhPos).availMask = 0#32) (hna : (stUnl.groups[hPos]'hhPos).activeIdx < 32)
    (hm_ne : (stUnl.groups[hPos]'hhPos).metaAddr ≠ 0#64) (hm_al : (stUnl.groups[hPos]'hhPos).metaAddr.toNat % 8 = 0)
    (hm_lim : (stUnl.groups[hPos]'hhPos).metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hcont :
      let stAct := Pure.activateHeadGroupState stUnl hPos (stUnl.groups[hPos]'hhPos).activeIdx
      (allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗ sepList (groupSepAt vg) stAct.groups ∗ F) ⊢
        nfBlk envCtx cfg ab onExit post 27
          [.int .w64 x19, .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)]) :
    (exclFuel fuel ∗ allocMetaStateSepAt vg pl stUnl physBudget slotsBudget ∗ sepList (groupSepAt vg) stUnl.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit post 37
        [.int .w64 (BitVec.ofNat 64 sc), .int .w64 x19,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)] := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let ctxPage := pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64
  have hsym1 : envCtx.symAddr 1 = ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact henv.ctx_addr
  have hctx_eq : (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64) + (envCtx.symAddr 1 &&& 0xfff#64) = ctxAddr := by
    dsimp only [ctxAddr]; rw [hsym1, ← hmca]; exact bv64_hi52_add_lo12 _
  have hctx_pre : allocMetaStateSepAt vg pl stUnl physBudget slotsBudget =
      (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full (activeHeadMetaAddr stUnl sc) ∗
        mallocCtxNonActiveSepAt vg ctxAddr stUnl sc physBudget slotsBudget) := by
    rw [allocMetaStateSepAt_eq_active_split pl stUnl hsc physBudget slotsBudget, ← active_addr_lsl3 ctxAddr hsc]
  let hg := stUnl.groups[hPos]'hhPos
  change activeHeadMetaAddr stUnl sc = hg.metaAddr at hact_eq
  change hg.availMask = 0#32 at hav0; change hg.activeIdx < 32 at hna
  change hg.metaAddr ≠ 0#64 at hm_ne; change hg.metaAddr.toNat % 8 = 0 at hm_al
  change hg.metaAddr.toNat + 40 ≤ USER_VA_LIMIT at hm_lim
  obtain ⟨_, _, _, _, hm28_al, _⟩ := metaAddr_off_bounds hm_al hm_lim
  let fmNew := hg.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx))
  let avNew := Pure.fullSlotMask32 hg.activeIdx &&& hg.freedMask
  let hgNew : Pure.GroupDesc := { hg with activeIdx := hg.activeIdx, availMask := avNew, freedMask := fmNew }
  obtain ⟨hsp_get, hsp_set⟩ := sepList_pos_split (groupSepAt vg) stUnl.groups hhPos hgNew
  rw [hctx_pre, hact_eq, hsp_get]; dsimp only [hg]
  -- blk 37 (+0x264): load head = hg.metaAddr ≠ 0 -> blk 38
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[1] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3)
    (by simp [envGet, hctx_eq]) ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 hg.metaAddr, .int .w64 x19, .int .w64 ctxPage])
    (by simp [envGet, Val.asBool, show stUnl.groups[hPos].metaAddr ≠ 0#64 from hm_ne]) rfl ?_)
  -- blk 38 (+0x274): load availMask = 0 -> blk 39
  rw [groupSepAt_eq_act hg, hav0]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[2] rfl _ ?_
  nf_pure
  nf_pull (ptsToU32 (hg.metaAddr + 24#64) _ _)
  refine ShallowHelpers.wpOps_load_u32_erased (addr := hg.metaAddr + 24#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
    (args' := [.int .w64 hg.metaAddr, .int .w64 x19, .int .w64 ctxPage])
    (by simp [envGet, Val.asBool]) rfl ?_)
  -- Unpack activeByte existential before blk 39
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ activeByte : BitVec 8,
      ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗ ptsTo (hg.groupAddr + 8#64) .full [activeByte]) ∗ _) ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun activeByte => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hab => ?_
  -- blk 39 (+0x27c): load groupAddr, load activeByte, compute masks -> blk 41
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[3] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (hg.metaAddr + 16#64) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := hg.metaAddr + 16#64) rfl ?_
  nf_pure
  nf_pull (ptsTo (hg.groupAddr + 8#64) _ _)
  refine ShallowHelpers.wpOps_load_u8_erased (addr := hg.groupAddr + 8#64) rfl ?_
  nf_pure
  have hact_byte : (BitVec.setWidth 64 activeByte) &&& 0x1f#64 = BitVec.ofNat 64 hg.activeIdx :=
    activeByte_ubfx5_eq hna hab
  have hfull_eq : (2#32 <<< hg.activeIdx) - 1#32 = Pure.fullSlotMask32 hg.activeIdx :=
    (show ∀ k : Fin 32, (2#32 <<< k.val) - 1#32 = Pure.fullSlotMask32 k.val by decide) ⟨hg.activeIdx, hna⟩
  let negMask32 : BitVec 32 := 0#32 - (2#32 <<< BitVec.ofNat 32 hg.activeIdx)
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_br_eq
    (args' := [.int .w64 (hg.metaAddr + 28#64), .int .w64 hg.metaAddr, .int .w64 (negMask32.zeroExtend 64),
      .int .w64 ((Pure.fullSlotMask32 hg.activeIdx).zeroExtend 64), .int .w64 x19, .int .w64 ctxPage])
    (by simp [envGetList, envGet, hact_byte, negMask32, BitVec.zeroExtend,
          Nat.mod_eq_of_lt hna, Nat.mod_eq_of_lt (by omega : hg.activeIdx < 4294967296), hfull_eq]) ?_)
  -- blk 41 (+0x2a4): load freedMask, compute fmNew -> blk 42
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[5] rfl _ ?_
  nf_pure
  nf_pull (ptsToU32 (hg.metaAddr + 28#64) _ _)
  refine ShallowHelpers.wpOps_load_u32_erased (addr := hg.metaAddr + 28#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_br_eq
    (args' := [.int .w64 (fmNew.zeroExtend 64), .int .w64 (hg.metaAddr + 28#64), .int .w64 (hg.freedMask.zeroExtend 64),
      .int .w64 hg.metaAddr, .int .w64 (negMask32.zeroExtend 64),
      .int .w64 ((Pure.fullSlotMask32 hg.activeIdx).zeroExtend 64), .int .w64 x19, .int .w64 ctxPage])
    (by simp [envGetList, envGet, fmNew, negMask32, BitVec.zeroExtend]) ?_)
  -- blk 42..43 LL/SC loop -> blk 44
  refine Entails.trans (by sep_perm : _ ⊢ exclFuel fuel ∗ ptsToU32 (hg.metaAddr + 28#64) .full hg.freedMask ∗ _)
    (nf_v4_act_llsc_blk42 (fm := hg.freedMask) (fmNew := fmNew) hm28_al fuel ?_)
  -- blk 44 (+0x2c0): store avNew to [hg.metaAddr + 24] -> blk 27
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[8] rfl _ ?_
  nf_pure
  nf_pull (ptsToU32 (hg.metaAddr + 24#64) _ _)
  refine ShallowHelpers.wpOps_store_u32_erased (addr := hg.metaAddr + 24#64) (newV := avNew) rfl
    (by simp [envGet, avNew, BitVec.zeroExtend]) ?_
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (ErasedSteps.wpTerm_br_erased _ _ _ _ _ _ _ _ _ ?_)
  refine Entails.trans ?_ hcont
  have hst1_eq : Pure.activateHeadGroupState stUnl hPos hg.activeIdx = { stUnl with groups := stUnl.groups.set hPos hgNew } := by
    simp [Pure.activateHeadGroupState, List.getElem?_eq_getElem hhPos, hg, hgNew, avNew, fmNew]
  rw [hst1_eq, ← allocMetaStateSepAt_set_group pl stUnl hPos hgNew hhPos rfl rfl physBudget slotsBudget, hctx_pre, hact_eq, ← hsp_set,
      groupSepAt_eq_act hgNew, groupSepActRestAt_activate hg hg.activeIdx avNew fmNew]
  dsimp only [hgNew]
  have h_ex : ptsTo (hg.groupAddr + 8#64) .full [activeByte] ⊢
      ∃ₛ b, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗ ptsTo (hg.groupAddr + 8#64) .full [b] :=
    Entails.trans (pure_sepConj_intro_left hab Entails.rfl)
      (sepExists_intro (fun b => ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (hg.activeIdx % 32)⌝ ∗ ptsTo (hg.groupAddr + 8#64) .full [b]) activeByte)
  exact Entails.trans (by sep_perm : _ ⊢ ptsTo (hg.groupAddr + 8#64) .full [activeByte] ∗ _)
    (Entails.trans (sepConj_mono h_ex Entails.rfl) (by sep_perm))

/-- V4 `blk 28` (`+0x1d4`): reads `flags` at `[x19 + 0x20]`, branches to `h_nested_blk49`
    when `g.mapPages = 0`, or collapses the `mmap` group via `nf_v4_mmap_collapse_blk29`. -/
theorem nf_v4_finish_blk28 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st stMid : Pure.MallocngState} {g : Pure.GroupDesc}
    {physBudget slotsBudget : Nat} {F : SepProp}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hg_mem : g ∈ st.groups) (hsc48 : g.sc < 48)
    (hmp_lim_raw : g.mapPages * 4096 < 2 ^ 64)
    (hmmap_post : 0 < g.mapPages →
      Pure.MallocngStateInv stMid ∧ stMid.initDone = 1 ∧
      (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvWithInFlight stMid (k + 1)) ∧
      UserAllocCountsEq stMid st ∧
      stMid.nextGroupId = st.nextGroupId ∧ stMid.availMetaCount = st.availMetaCount ∧
      stMid.groups.length + 1 = st.groups.length ∧ stMid.freeMetaRing = st.freeMetaRing ∧
      GroupsSubPreserved stMid.groups st.groups ∧
      (∀ g' ∈ stMid.groups, g'.groupId ≠ g.groupId) ∧
      g.metaAddr ≠ 0#64 ∧
      (∃ ma ∈ stMid.metaAreas, ∃ k < ma.carvedSlots, g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
      g.metaAddr ∉ stMid.freeMetaRing ∧ g.metaAddr ∉ stMid.groups.map Pure.GroupDesc.metaAddr ∧
      16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 ∧ 4 ≤ g.stride ∧
      g.groupAddr ≠ 0#64 ∧ g.groupAddr.toNat % 4096 = 0 ∧ g.groupAddr.toNat + g.mapPages * 4096 ≤ USER_VA_LIMIT ∧
      g.slots.length = g.lastIdx + 1 ∧ (∀ (j : Nat) (hj : j < g.slots.length), ∃ h3, g.slots[j]'hj = .free h3) ∧
      stMid.allocTable = st.allocTable ∧ stMid.metaAreas = st.metaAreas ∧
      (∀ gx ∈ stMid.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1))) ∧
      (stMid.groups.map Pure.GroupDesc.physBytes).sum + g.mapPages * 4096 = (st.groups.map Pure.GroupDesc.physBytes).sum)
    (hnested_post : g.mapPages = 0 → Nonempty (NestedCollapseCtx st stMid g))
    (h_nested_blk49 : ∀ (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 g →
      (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups ∗ F) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 49 [.int .w64 g.metaAddr]) :
    (groupSepAt vg { g with prevMeta := 0#64, nextMeta := 0#64 } ∗
      allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st g physBudget slotsBudget) 28
        [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr] := by
  let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  have hgZ_sep : groupSepAt vg gZero = (ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      (ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
       ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep gZero ∗
       sepList (slotSep gZero) gZero.slots.zipIdx ∗ groupTailSepAt vg gZero)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupMetaOnlySep; dsimp only [gZero]; sep_perm
  rw [show ({ g with prevMeta := 0#64, nextMeta := 0#64 } : Pure.GroupDesc) = gZero from rfl, hgZ_sep]
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[10] rfl _ ?_
  nf_pure
  nf_pull (ptsToU64 (g.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_load_u64_erased (addr := g.metaAddr + 32#64) rfl ?_
  nf_pure
  have hmask := packMetaFlags_mask_hi52 g.lastIdx g.freeable g.sc g.mapPages hmp_lim_raw
  by_cases hmp0 : g.mapPages = 0
  · obtain ⟨ctx_nest⟩ := hnested_post hmp0
    have hz : Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages &&& 0xfffffffffffff000#64 = 0#64 := by
      rw [hmask, hmp0]
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq (args' := [.int .w64 g.metaAddr])
      (by simp [envGet, Val.asBool, hz]) rfl ?_)
    refine Entails.trans ?_ (h_nested_blk49 stMid ctx_nest)
    rw [show ({ g with prevMeta := 0#64, nextMeta := 0#64 } : Pure.GroupDesc) = gZero from rfl, hgZ_sep]; sep_perm
  · have hmp_pos : 0 < g.mapPages := Nat.pos_of_ne_zero hmp0
    obtain ⟨hinvM, hinitM, hpoolM, huacM, hngidM, hamcM, hglenM, hfmrM, hsubM, hnot_gidM,
      hm_ne, hmaM, hnot_fmrM, hnot_grpM, hfitM, h4M, hg_neM, hg_alM, hg_limM, hslM, hfreeM,
      htblM, hma_eqM, hlast0M, hphysM⟩ := hmmap_post hmp_pos
    have hnz_mp : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmp_lim_raw] at ht
      change g.mapPages * 4096 = 0 at ht; omega
    refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_false_eq
      (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr])
      (by simp [envGet, Val.asBool, hmask, hnz_mp]) rfl ?_)
    refine Entails.trans (by rw [hgZ_sep]; sep_perm : _ ⊢ groupSepAt vg gZero ∗
        allocMetaStateSepAt vg pl stMid physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid.groups ∗ F) ?_
    exact nf_v4_mmap_collapse_blk29 (vg := vg) (g := gZero) (F := F) hpl henv hinvM hinitM
      hm_ne hmaM hnot_fmrM hnot_grpM hmp_pos hfitM h4M hg_neM hg_alM hg_limM hslM hfreeM
      (Or.inl hsc48)
      fun stOut hinvOut htblOut hmaOut hgrpOut hfmrOut hngidOut hamcOut hpoolOut hphysOut =>
        nfV4RecPostAt_intro hinvOut
          (fun k hpk => hpoolOut k (hpoolM k hpk))
          (htblOut.trans htblM) (hmaOut.trans hma_eqM)
          (UserAllocCountsEq.trans (UserAllocCountsEq_of_groups_eq hgrpOut) huacM)
          ⟨hngidOut.trans hngidM, hamcOut.trans hamcM,
            by rw [hgrpOut, hfmrOut, List.length_append, List.length_singleton, hfmrM]; omega⟩
          (by rw [hgrpOut]; exact hlast0M) (by rw [hgrpOut]; exact hsubM)
          (by rw [hphysOut]; exact hphysM)
          (fun _ => ⟨rfl, by rw [hgrpOut]; exact hnot_gidM⟩) (fun _ => rfl) (fun _ _ => rfl)
          (fun _ => ⟨g, hg_mem, hmp_pos, rfl, by rw [hgrpOut]; exact hnot_gidM⟩)

/-- V4 cut-point `blk 27 -> blk 45 -> blk 11 -> blk 28` (`nf_v4_finish_blk28`) for `g.sc < 48`. -/
theorem nf_v4_post_unlink_blk27 {vg : VaGranularity}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pl : LinkPlacement} {st stAct : Pure.MallocngState}
    {gPos idx physBudget slotsBudget : Nat} {optRIdx : Option Nat} {F : SepProp}
    (hpl : MallocngPlacement pl) (henv : NfEnvOk pl envCtx)
    (hvac : Pure.VacatedSlotState st gPos idx)
    (hall : (1#32 <<< idx) + ((st.groups[gPos]'hvac.1).freedMask ||| (st.groups[gPos]'hvac.1).availMask) =
      Pure.fullSlotMask32 (st.groups[gPos]'hvac.1).lastIdx)
    (hsc48 : (st.groups[gPos]'hvac.1).sc < 48)
    (hsc0_st : ∀ gx ∈ st.groups, gx.sc = 0 → gx.activeIdx = gx.lastIdx)
    (hlast0_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.lastIdx = 0 → 0 < gx.mapPages → (28 ≤ gx.sc ∨ (gx.sc = 27 ∧ gx.mapPages = 1)))
    (hsc48_stride_st : ∀ gx ∈ st.groups, gx.sc < 48 → gx.stride < 2 ^ 31)
    (hmp_lim_raw : (st.groups[gPos]'hvac.1).mapPages * 4096 < 2 ^ 64)
    (hg_freeable : (st.groups[gPos]'hvac.1).freeable = true)
    (hopt : match optRIdx with
      | none => ∀ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length),
          (st.groups[gPos]'hvac.1).groupId ∉ st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc
      | some rIdx =>
          (st.groups[gPos]'hvac.1).sc < 48 ∧
          ∃ (hsc : (st.groups[gPos]'hvac.1).sc < st.activeRings.length)
            (hrIdx : rIdx < (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc).length),
            (st.activeRings[(st.groups[gPos]'hvac.1).sc]'hsc)[rIdx]'hrIdx = (st.groups[gPos]'hvac.1).groupId)
    (hact : stAct = Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass ∨
      ∃ (hPos : Nat) (hhPos : hPos < (Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass).groups.length)
        (gid_h : Nat) (rest_h : List Nat),
        let stUnl := Pure.unlinkAndEraseMmapGroupState st gPos optRIdx st.usageByClass
        let hg := stUnl.groups[hPos]'hhPos
        stUnl.activeRings[(st.groups[gPos]'hvac.1).sc]? = some (gid_h :: rest_h) ∧
        hg.groupId = gid_h ∧ hg.sc = (st.groups[gPos]'hvac.1).sc ∧ hg.availMask = 0#32 ∧ hg.activeIdx ≤ hg.lastIdx ∧
        stAct = Pure.activateHeadGroupState stUnl hPos hg.activeIdx)
    (h_nested_blk49 : ∀ (stMid1 : Pure.MallocngState),
      NestedCollapseCtx st stMid1 (st.groups[gPos]'hvac.1) →
      (groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
        allocMetaStateSepAt vg pl stMid1 physBudget slotsBudget ∗ sepList (groupSepAt vg) stMid1.groups ∗ F) ⊢
        nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 49
          [.int .w64 (st.groups[gPos]'hvac.1).metaAddr]) :
    (groupSepAt vg { (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } ∗
      allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗ sepList (groupSepAt vg) stAct.groups ∗ F) ⊢
      nfBlk envCtx cfg ab onExit (nfV4RecPostAt vg pl st (st.groups[gPos]'hvac.1) physBudget slotsBudget) 27
        [.int .w64 (st.groups[gPos]'hvac.1).metaAddr,
         .int .w64 (pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64)] := by
  let g := st.groups[gPos]'hvac.1
  let gZero : Pure.GroupDesc := { g with prevMeta := 0#64, nextMeta := 0#64 }
  let ctxPage := pl.atomAddr malloc_contextAtom.id &&& 0xfffffffffffff000#64
  obtain ⟨_, _, _, _, _, _, _, hlast32, _, _, _, _⟩ := Pure.VacatedSlotState.groupWf_wit hvac
  change g.lastIdx < 32 at hlast32; change g.sc < 48 at hsc48
  change g.mapPages * 4096 < 2 ^ 64 at hmp_lim_raw; change g.freeable = true at hg_freeable
  obtain ⟨hul_act, hmmap_post, hnested_post⟩ :=
    unlink_finalize_post hvac hall hsc48 hsc0_st hlast0_st hsc48_stride_st
      (optRIdx := optRIdx) (by cases optRIdx <;> exact hopt) hact
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  obtain ⟨hfl8, hfl16⟩ := ptsToU64_lo8_lo16_eq (g.metaAddr + 32#64) flags
  have hgZ_sep16 : groupSepAt vg gZero = (ptsToU16 (g.metaAddr + 32#64) .full (BitVec.truncate 16 flags) ∗
      (ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags).drop 2) ∗
       ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
       ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep gZero ∗
       sepList (slotSep gZero) gZero.slots.zipIdx ∗ groupTailSepAt vg gZero)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupMetaOnlySep; dsimp only [gZero]
    change (ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags) ∗ _ = _
    rw [hfl16]; sep_perm
  have hgZ_sep8 : groupSepAt vg gZero = (ptsTo (g.metaAddr + 32#64) .full [BitVec.truncate 8 flags] ∗
      (ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags).drop 1) ∗
       ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
       ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
       ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupHdrOnlySep gZero ∗
       sepList (slotSep gZero) gZero.slots.zipIdx ∗ groupTailSepAt vg gZero)) := by
    rw [groupSepAt_eq_parts gZero]; unfold groupMetaOnlySep; dsimp only [gZero]
    change (ptsToU64 g.metaAddr .full 0#64 ∗ ptsToU64 (g.metaAddr + 8#64) .full 0#64 ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ ptsToU64 (g.metaAddr + 32#64) .full flags) ∗ _ = _
    rw [hfl8]; sep_perm
  have hsc_ubfx : ((BitVec.setWidth 64 (BitVec.truncate 16 flags)) >>> 6) &&& 0x3f#64 = BitVec.ofNat 64 g.sc := by
    dsimp only [flags]; rw [hg_freeable]; exact packMetaFlags_lo16_sc hlast32 (by omega)
  have hlast_and : BitVec.setWidth 64 ((BitVec.setWidth 32 (BitVec.truncate 8 flags)) &&& 0x1f#32) =
      BitVec.ofNat 64 g.lastIdx := by
    have h8 : (BitVec.zeroExtend 64 (BitVec.truncate 8 flags)) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx := by
      dsimp only [flags]; rw [hg_freeable]; exact (packMetaFlags_lo8_bits hlast32 (by omega)).1
    have htr : ∀ b8 : BitVec 8,
        BitVec.setWidth 64 ((BitVec.setWidth 32 b8) &&& 0x1f#32) =
        (BitVec.zeroExtend 64 b8) &&& 0x1f#64 := by decide
    exact (htr (BitVec.truncate 8 flags)).trans h8
  have hash_sc : (BitVec.ofNat 64 g.sc <<< 32).sshiftRight 32 = BitVec.ofNat 64 g.sc :=
    (show ∀ k : Fin 48, (BitVec.ofNat 64 k.val <<< 32).sshiftRight 32 = BitVec.ofNat 64 k.val by decide) ⟨g.sc, hsc48⟩
  have hbr_le47 : ∀ k : Fin 48,
      (!((!(BitVec.ofNat 32 k.val - 47#32 == 0#32)) &&
        !((BitVec.ofNat 32 k.val - 47#32).slt 0#32 !=
          decide ((BitVec.ofNat 32 k.val).toInt - (47#32).toInt < -↑(2 ^ (32 - 1)) ∨
            ↑(2 ^ (32 - 1)) ≤ (BitVec.ofNat 32 k.val).toInt - (47#32).toInt)))) = true := by decide
  rw [show ({ (st.groups[gPos]'hvac.1) with prevMeta := 0#64, nextMeta := 0#64 } : Pure.GroupDesc) = gZero from rfl, hgZ_sep16]
  -- blk 27 (+0x1c4): load lo16 of flags, extract sc ≤ 47 -> blk 45
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks1[9] rfl _ ?_
  nf_pure
  nf_pull (ptsToU16 (g.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_load_u16_erased (addr := g.metaAddr + 32#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_condBr_true_eq
    (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
    (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD, Val.asBool]
        rw [show (6#64).toNat % 64 = 6 by decide, show BitVec.zeroExtend 64 (BitVec.truncate 16 flags) = BitVec.setWidth 64 _ from rfl, hsc_ubfx,
            show BitVec.truncate 32 (BitVec.ofNat 64 g.sc) = BitVec.ofNat 32 g.sc by bv_omega]
        exact hbr_le47 ⟨g.sc, hsc48⟩)
    (by simp [envGetList, envGet, hsc_ubfx, g, ctxPage]) ?_)
  -- Re-expose lo8 of flags for blk 45
  refine Entails.trans (by rw [hgZ_sep16]; sep_perm : _ ⊢ groupSepAt vg gZero ∗ allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗ sepList (groupSepAt vg) stAct.groups ∗ F) ?_
  rw [hgZ_sep8]
  -- blk 45 (+0x2cc): load lo8, extract lastIdx -> blk 11
  refine ErasedSteps.wpBlockTerm_step_erased _ _ _ _ _ _ _ _ _ V4.nfFnBlocks2[9] rfl _ ?_
  nf_pure
  nf_pull (ptsTo (g.metaAddr + 32#64) _ _)
  refine ShallowHelpers.wpOps_load_u8_erased (addr := g.metaAddr + 32#64) rfl ?_
  nf_pure
  refine ErasedSteps.wpOps_nil_erased _ _ _ _ _ _ _ (wpTerm_br_eq
    (args' := [.int .w64 (BitVec.ofNat 64 g.sc), .int .w64 (BitVec.ofNat 64 g.lastIdx),
      .int .w64 (BitVec.ofNat 64 g.sc), .int .w64 g.metaAddr, .int .w64 ctxPage])
    (by simp [envGetList, envGet, hash_sc, hlast_and, g, ctxPage]) ?_)
  refine Entails.trans (by rw [hgZ_sep8]; sep_perm : _ ⊢ allocMetaStateSepAt vg pl stAct physBudget slotsBudget ∗
      (groupSepAt vg gZero ∗ sepList (groupSepAt vg) stAct.groups ∗ F)) ?_
  exact nf_v4_usage_dec_blk11 (vg := vg) (st := stAct) henv hsc48 hlast32 hul_act
    (Entails.trans (by sep_perm)
      (nf_v4_finish_blk28 hpl henv (List.getElem_mem hvac.1) hsc48 hmp_lim_raw hmmap_post hnested_post h_nested_blk49))

end VerifiedLibraries.Mallocng
end
