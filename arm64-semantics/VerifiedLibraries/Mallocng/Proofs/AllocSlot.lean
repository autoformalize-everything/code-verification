/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotFast
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedBase
import VerifiedLibraries.Mallocng.Proofs.CcTable
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import VerifiedLibraries.Mallocng.Proofs.V4.AllocSlotV4
import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
import VerifiedLibraries.Mallocng.Proofs.AllocSlotRing
import VerifiedLibraries.Mallocng.Proofs.AllocSlotActivate
import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewCnt
import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmap
import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNested
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Top-Level `alloc_slot` Verification (`AllocSlot`)

Composes all fast-path, ring-dequeue, group-activation, slot-count selection, root `mmap`, and
nested parent-slot carving branches in ProofLib V4 (`allocSlotV4_lower` +
`ShallowHelpers.abiCallOk_of_v4_noTpidrWith_exclFuel_ctx`) into:
1. `alloc_slot_step_atom_ok` / `alloc_slot_step_ok`: single-step `AbiCallOk` for `allocSlotSpec`
   under a strictly larger size-class recursion hypothesis `sc < psc < 48`, and
2. `alloc_slot_mono_sym_ok` / `alloc_slot_sym_ok` / `alloc_slot_ctx_ok`: full `48 - sc` fuel
   induction closing the recursive `alloc_slot` loop across all `sc`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 VerifiedLibraries.MuslRust

/-! ## 1. Prologue BitVec, Callee-Lifting, & Empty-Ring (`blk 35`) Helpers -/

private theorem bv64_add_ofInt0_as (a : BitVec 64) :
    a + BitVec.ofInt 64 0 = a := BitVec.add_zero a

private theorem blk0_sxtw_x0 {x0 : BitVec 64} {sc : Nat}
    (hsc : sc < 48) (hx0 : x0.truncate 32 = BitVec.ofNat 32 sc) :
    BitVec.sshiftRight (x0 <<< 32) 32 =
      BitVec.ofNat 64 sc := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hmsb : x0.getLsbD 31 = false := by
    have htr : (x0.truncate 32).getLsbD 31 = x0.getLsbD 31 := by simp
    rw [← htr, hx0]
    exact (by decide : ∀ s : Fin 48, (BitVec.ofNat 32 s.val).getLsbD 31 = false) ⟨sc, hsc⟩
  have hget32 : ∀ j, j < 32 → x0.getLsbD j = (BitVec.ofNat 32 sc).getLsbD j := fun j hj => by
    have htr : (x0.truncate 32).getLsbD j = x0.getLsbD j := by simp [hj]
    rw [← htr, hx0]
  by_cases h32 : i < 32
  · have h32' : 32 + i < 64 := by omega
    simp only [h32', ↓reduceIte, BitVec.getLsbD_shiftLeft, decide_true, Bool.true_and,
      Nat.add_sub_cancel_left, hget32 i h32, BitVec.getLsbD_ofNat, hi, h32,
      show ¬ (64 ≤ i) by omega, show ¬ (32 + i < 32) by omega, decide_false, Bool.not_false]
  · have h32' : ¬ (32 + i < 64) := by omega
    have hpow : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    have hsc32 : sc < 2 ^ 32 := by omega
    simp only [h32', ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
      show (64 - 1 : Nat) = 63 from rfl, show 63 < 64 by decide, decide_true, Bool.true_and,
      show 63 - 32 = 31 from rfl, hmsb, BitVec.getLsbD_ofNat, hi,
      show ¬ (64 ≤ i) by omega, show ¬ (63 < 32) by decide, decide_false, Bool.not_false,
      Bool.and_false]
    exact (Nat.testBit_lt_two_pow (by omega : sc < 2 ^ i)).symm

private theorem group_stride_ge_of_avail {st : Pure.MallocngState} {g : Pure.GroupDesc} {sc : Nat}
    (hinv : Pure.MallocngStateInv st) (hmem : g ∈ st.groups)
    (hsc48 : sc < 48) (hg_sc : g.sc = sc) (hav : g.availMask ≠ 0#32) :
    Pure.sizeClassStride sc ≤ g.stride := by
  have hwf := inv_groups_wf hinv g hmem
  unfold Pure.GroupWf at hwf
  rcases hwf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstr, _⟩
  rw [← hg_sc]
  exact hstr (hg_sc ▸ hsc48) (Or.inl hav)

private theorem malloc_alloc_meta_mode_sym_ok {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (useFast : Bool)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget useFast) := by
  cases useFast
  · exact malloc_alloc_meta_core_sym_ok_at deps auxvPtr pairs randPtr rand16 secureByte st physBudget slotsBudget hpl
  · exact malloc_alloc_meta_fast_core_sym_ok_at deps auxvPtr pairs randPtr rand16 secureByte st physBudget slotsBudget hpl

/-- Composes `allocSlot_new_cnt_v4` at `blk 35` (`alloc_slot+0x280`) with `allocSlot_new_nested_v4`
    (`blk 89`) and `allocSlot_new_root_v4` (`blk 50`) in ProofLib V4. -/
private theorem allocSlot_empty_v4 {vg : VaGranularity} {fastSmall : Bool}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {sc req : Nat} {st0 st1 : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hSym : AllocSlotEnvSymOk envCtx pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hro_sc : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hro_sm : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl)
    (hro_med : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl)
    (hlibc_pg : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64)
    (hAllocMetaCall : ∀ (useFast : Bool),
      envCtx.calls asSymAllocMeta ccId0_1 (allocMetaV4Spec vg pl st1 physBudget slotsBudget useFast))
    (hMmapCall : envCtx.calls asSymMmap ccId6_1 (mmapAnonRwZeroVmaV4Spec vg))
    (hRecCall : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      Pure.allocSlotMaxDepth psc < Pure.allocSlotMaxDepth sc →
      envCtx.calls asSymSelf ccId2_1
        (allocSlotV4CallSpec vg pl psc preq pst ppb psb fastSmall))
    (hsc : sc < 48) (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hinv0 : Pure.MallocngStateInv st0) (hrel1 : AllocSlotEmptyRingRel st0 st1)
    (hinv1 : Pure.MallocngStateInv st1) (hring1 : st1.activeRings[sc]? = some [])
    (hring_lt1 : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl1 : st1.allocTable = st0.allocTable) (hmono1 : Pure.AllocSlotMetaMono st0 st1)
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
        Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
        metaShiftGuardAt vg st0 (if sc ≤ 23 then 25 - sc else 1))
    (hphys_cap1 : 4096 * st1.metaAreas.length + (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    (ctx ∗ allocaRes allocSlotFn.allocas ab ∗
      allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗ sepList (groupSepAt vg) st1.groups ∗ F) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg allocSlotFn ab
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        (allocSlotWpPostAt vg pl sc req st0 physBudget slotsBudget fastSmall ab)
        onExit 35
        [.int .w64 (BitVec.ofNat 64 sc),
          .int .w64 (Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId)),
          .int .w64 (BitVec.ofNat 64 sc), .int .w64 (BitVec.ofNat 64 req)] := by
  have hmode_pre_base : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget := by
    cases hfs : fastSmall
    · simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hmode_pre ⊢
      exact ⟨hmode_pre.1, hmode_pre.2.1⟩
    · simpa [hfs] using hmode_pre
  have hmguard0 : fastSmall = false → metaShiftGuardAt vg st0 (if sc ≤ 23 then 25 - sc else 1) := by
    intro hfs; simp only [hfs, Bool.false_eq_true, ↓reduceIte] at hmode_pre; exact hmode_pre.2.2
  have ham_budget : if fastSmall then st1.freeMetaRing ≠ [] ∨ 0 < st1.availMetaCount
      else 16384 ≤ physBudget ∧ 4 ≤ slotsBudget ∧ metaShiftGuardAt vg st1 0 := by
    cases hfs : fastSmall
    · obtain ⟨hphys_need, hslots_need, hmguard_st0⟩ :
          Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
          Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
          metaShiftGuardAt vg st0 (if sc ≤ 23 then 25 - sc else 1) := by
        simpa [hfs] using hmode_pre
      have hma10 : st1.metaAreas.length = st0.metaAreas.length := hrel1.1.2.2.2.1
      have hmguard_st1 : metaShiftGuardAt vg st1 0 :=
        metaShiftGuardAt_mono hmguard_st0 (by omega)
      exact ⟨Nat.le_trans (Pure.allocSlotPhysNeed_ge_16384 sc req) hphys_need,
        by unfold Pure.allocSlotSlotsNeed at hslots_need; omega, hmguard_st1⟩
    · obtain ⟨_, hmeta0, _⟩ : AllocSlotFastSmallPre sc req st0 physBudget slotsBudget := by
        simpa [hfs] using hmode_pre
      have hcnt10 := hrel1.1.2.2.2.2.1
      have hpos1 : 1 ≤ st1.freeMetaRing.length + st1.availMetaCount := by omega
      simp only [↓reduceIte]
      rcases hr : st1.freeMetaRing with _ | ⟨mh, mt⟩
      · rw [hr] at hpos1; exact Or.inr (by simp at hpos1; omega)
      · exact Or.inl (List.cons_ne_nil mh mt)
  refine Entails.trans
    (Q := ctx ∗ allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      sepList (groupSepAt vg) st1.groups ∗ (allocaRes allocSlotFn.allocas ab ∗ F))
    (by sep_frame) ?_
  refine allocSlot_new_cnt_v4 (vg := vg) (fastOnly := fastSmall)
    (F := allocaRes allocSlotFn.allocas ab ∗ F)
    hSym hro_sc hro_sm hro_med hlibc_pg hAllocMetaCall hsc
    hinv1 hring1 hring_lt1 htbl1 hmono1 ham_budget hphys_cap1
    (fun st2 m cnt pb2 sb2 hinv2 hcarved2 ham2 hstep2 _hgrps2 hring2 hring_lt2 htbl2 hmono2
      hplo2 hphi2 hslo2 hshi2 hcap2 hrcnt hcnt2 hcnt31 hfit2048 =>
      Entails.trans (by sep_frame)
        (allocSlot_new_nested_v4 (vg := vg) (fastSmall := fastSmall) (ctx := ctx) (F := F)
          hSym hdeb hro_sc hRecCall hsc hreq_lt hreq_sc hinv0 hrel1 hinv2 hcarved2 ham2 hstep2
          hring2 hring_lt2 htbl2 hmono2 hmode_pre_base hmguard0 hplo2 hphi2 hslo2 hshi2 hcap2
          hrcnt hcnt2 hcnt31 hfit2048))
    (fun st2 m cnt pb2 sb2 hinv2 hcarved2 ham2 hstep2 _hgrps2 hring2 hring_lt2 htbl2 hmono2
      hplo2 hphi2 hslo2 hshi2 hcap2 hrcnt hgt2048 hsc7 hcnt1 hcnt32 hprod hc1_27 =>
      Entails.trans (by sep_frame)
        (allocSlot_new_root_v4 (vg := vg) (fastSmall := fastSmall) (ctx := ctx) (F := F)
          hSym hMmapCall hsc7 hsc hreq_lt hreq_sc hinv0 hrel1.1 hrel1.2.1 hrel1.2.2 hinv2
          hcarved2 ham2 hstep2 hring2 hring_lt2 htbl2 hmono2 hmode_pre_base hplo2 hphi2 hslo2
          hshi2 hcap2 hrcnt hgt2048 hcnt1 hcnt32 hprod hc1_27))

/-! ## 2. Single-Step `alloc_slot` Verification (`alloc_slot_step_atom_ok_at`, `alloc_slot_step_ok_at`) -/

/-- Granularity-parameterized persistent-context single-step `AbiCallOk` proof for
    `alloc_slotAtom` (`2260` B) via ProofLib V4 (`allocSlotV4_lower`), parameterized over any
    `ctx ⊢ MallocngCoreCodeRodataCtx ...`. -/
private theorem alloc_slot_step_ctx_atom_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  have hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hsm_ro : ctx ⊢ RODataAtomLoaded small_cnt_tabAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hmed_ro : ctx ⊢ RODataAtomLoaded med_cnt_tabAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hlibc_pg : ctx ⊢ ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  let maxCalleeStack : Nat := allocSlotStackNeed sc - 96
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s =>
      if s = asSymMallocContext then pl.atomAddr malloc_contextAtomId
      else if s = asSymSizeClasses then pl.atomAddr malloc_size_classesAtomId
      else if s = asSymDebruijn4681 then pl.atomAddr debruijn32_4681AtomId
      else if s = asSymSmallCntTab then pl.atomAddr small_cnt_tabAtomId
      else if s = asSymMedCntTab then pl.atomAddr med_cnt_tabAtomId
      else if s = asSymLibc then pl.symAddr "__libc"
      else 0#64
    calls := fun sym ccId spec =>
      (sym = asSymAllocMeta ∧ ccId = ccId0_1 ∧
        ∃ st1 pb1 sb1 useFast, spec = allocMetaV4Spec vg pl st1 pb1 sb1 useFast) ∨
      (sym = asSymMmap ∧ ccId = ccId6_1 ∧ spec = mmapAnonRwZeroVmaV4Spec vg) ∨
      (sym = asSymSelf ∧ ccId = ccId2_1 ∧
        ∃ psc preq pst ppb psb, sc < psc ∧ psc < 48 ∧
          Pure.allocSlotMaxDepth psc < Pure.allocSlotMaxDepth sc ∧
          spec = allocSlotV4CallSpec vg pl psc preq pst ppb psb fastSmall)
    callsInd := fun _ _ _ => False
  }
  have hSym : AllocSlotEnvSymOk envCtx pl :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hLower := allocSlotV4_lower onExit pl ctx envCtx maxCalleeStack (fun _ => maxCalleeStack)
    hpl hcode (fun _ _ => Nat.le_refl _) (by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [asCallees, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · -- `__malloc_alloc_meta` (`ccId0_1`)
        have hcc_eq : calleeCc = cc0_1 := by
          simp only [mallocngCallConvs, ccId0_1] at hcc
          exact Option.some.inj hcc.symm
        subst hcc_eq
        have hsig_eq : sig = ABI.V2.CallSig.c 0 1 maxCalleeStack .sysv := by
          rw [callConvToCallSig?_cc0_1] at hsig
          exact Option.some.inj hsig.symm
        subst hsig_eq
        rcases hcall with ⟨_, _, st1, pb1, sb1, useFast, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · refine ⟨rfl, ?_⟩
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_add_ofInt0_as]
          refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc0_1 maxCalleeStack) rfl
            (by change 144 ≤ maxCalleeStack; dsimp only [maxCalleeStack]; unfold allocSlotStackNeed; omega)
            (fun rb => by
              dsimp only [allocMetaV4Spec, readCallConvArgs, cc0_1, aapcs64CallConv, List.map,
                Arm64Loc.readMachineRegs]
              exact sepConj_elim_right _ _)
            (fun rb rb' => by
              dsimp only [allocMetaV4Spec, readCallConvRets, cc0_1, aapcs64CallConv, List.map,
                Arm64Loc.readMachineRegs, allocMetaSpecAt]
              exact Entails.rfl)
            (AbiCallOk.mono_ctx hctx (malloc_alloc_meta_mode_sym_ok deps auxvPtr pairs randPtr
              rand16 secureByte st1 pb1 sb1 useFast hpl))
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · -- `__mmap` (`ccId6_1`)
        have hcc_eq : calleeCc = cc6_1 := by
          simp only [mallocngCallConvs, ccId6_1] at hcc
          exact Option.some.inj hcc.symm
        subst hcc_eq
        have hsig_eq : sig = ABI.V2.CallSig.c 6 1 maxCalleeStack .sysv := by
          rw [callConvToCallSig?_cc6_1] at hsig
          exact Option.some.inj hsig.symm
        subst hsig_eq
        rcases hcall with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · refine ⟨rfl, ?_⟩
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_add_ofInt0_as]
          rw [hpl.sym_mmap_alias]
          refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc6_1 maxCalleeStack) rfl
            (by dsimp only [maxCalleeStack, VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt,
                  allocSlotStackNeed]; omega)
            (fun rb => by
              dsimp only [mmapAnonRwZeroVmaV4Spec, readCallConvArgs, cc6_1, aapcs64CallConv,
                List.map, Arm64Loc.readMachineRegs, VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt]
              exact Entails.rfl)
            (fun rb rb' => by
              dsimp only [mmapAnonRwZeroVmaV4Spec, readCallConvArgs, readCallConvRets, cc6_1,
                aapcs64CallConv, List.map, Arm64Loc.readMachineRegs,
                VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt]
              exact Entails.rfl)
            (AbiCallOk.mono_ctx hdeps_ctx deps.mmap_anon_rw_zero_vma_ok)
        · exact absurd h (by decide)
      · -- self-recursive `alloc_slot` (`ccId2_1`)
        have hcc_eq : calleeCc = cc2_1 := by
          simp only [mallocngCallConvs, ccId2_1] at hcc
          exact Option.some.inj hcc.symm
        subst hcc_eq
        have hsig_eq : sig = ABI.V2.CallSig.c 2 1 maxCalleeStack .sysv := by
          rw [callConvToCallSig?_cc2_1] at hsig
          exact Option.some.inj hsig.symm
        subst hsig_eq
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, psc, preq, pst, ppb, psb, hlt, hp48, hdepth, rfl⟩
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · refine ⟨rfl, ?_⟩
          simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, bv64_add_ofInt0_as, BitVec.add_zero]
          rw [← hpl.sym_alloc_slot]
          refine ShallowHelpers.fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc2_1 maxCalleeStack) rfl
            (by change allocSlotStackNeed psc ≤ maxCalleeStack
                dsimp only [maxCalleeStack]; unfold allocSlotStackNeed; omega)
            (fun rb => by
              dsimp only [allocSlotV4CallSpec, readCallConvArgs, cc2_1, aapcs64CallConv,
                List.map, Arm64Loc.readMachineRegs, allocSlotSpecMonoAt, allocSlotSpecAt]
              exact Entails.rfl)
            (fun rb rb' => by
              dsimp only [allocSlotV4CallSpec, readCallConvRets, cc2_1, aapcs64CallConv,
                List.map, Arm64Loc.readMachineRegs, allocSlotSpecMonoAt, allocSlotSpecAt]
              exact Entails.rfl)
            (hrec psc preq pst ppb psb hlt hp48))
    hSym.symCtx hSym.symSc hSym.symDeb hSym.symSm hSym.symMed hSym.symLibc
  refine ShallowHelpers.abiCallOk_of_v4_noTpidrWith_exclFuel_ctx
    (post := fun _rb rets => allocSlotV4PostAt vg pl sc req st physBudget slotsBudget fastSmall rets)
    (by dsimp only [maxCalleeStack, allocSlotSpecAt]; unfold allocSlotStackNeed; omega)
    (fun rb rb' _hcs => by
      dsimp only [allocSlotV4PostAt, readCallConvRets, cc2_1, aapcs64CallConv, List.map,
        Arm64Loc.readMachineRegs]
      refine sepExists_elim fun rv => pure_sepConj_elim_left fun hrv => ?_
      have hrv_eq : rv = rb'.x0 := by
        injection hrv with h1 _
        injection h1 with _ h2
        exact h2.symm
      subst hrv_eq
      exact Entails.rfl)
    hLower
    fun fuel rb ab _hab => ?_
  -- Step `blk 0`: unpack preconditions and load `ctx.active[sc]`
  dsimp only [allocSlotSpecAt, allocSlotStateSepAt, readCallConvArgs, cc2_1, aapcs64CallConv,
    List.map, Arm64Loc.readMachineRegs]
  have hperm0 : ∀ A B C D E F : SepProp,
      (A ∗ B ∗ (C ∗ D ∗ E) ∗ F) = (C ∗ A ∗ B ∗ D ∗ E ∗ F) := fun _ _ _ _ _ _ => by sep_perm
  rw [hperm0]
  refine pure_sepConj_elim_left ?_
  rintro ⟨hsc, hreq_lt, hreq_sc, hx0_in, hx1_in, hinv, hmode_pre, hphys_cap⟩
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } allocSlotFn ab
    (allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab)
    (allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab)
    (fun out _ => onExit out) 0 [.int .w64 rb.x0, .int .w64 rb.x1]
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hsymCtx : arm64V4Arch.symAddr envCtx 10 = ctxAddr := hSym.symCtx
  have hsc_len : sc < st.activeRings.length := by rw [(inv_activeRings_wf hinv).1]; exact hsc
  have hring_eq : st.activeRings[sc]? = some (st.activeRings[sc]'hsc_len) :=
    List.getElem?_eq_getElem hsc_len
  rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
    ← active_addr_lsl3 ctxAddr hsc]
  wp_erased_enter
  wp_erased_pure
  rw [hsymCtx, bv64_pageOf_add_lo12, bv64_pageOf_eq, blk0_sxtw_x0 hsc hx0_in, hx1_in,
    BitVec.zero_or, BitVec.zero_or]
  wp_erased_load
  wp_erased_pure
  wp_erased_term
  rcases hr0 : st.activeRings[sc]'hsc_len with _ | ⟨gid0, rest0⟩
  · -- Empty `active[sc]` (`0#64`) -> `blk 34` -> `blk 35` (`allocSlot_empty_v4`)
    have hring0 : st.activeRings[sc]? = some [] := hr0 ▸ hring_eq
    rw [activeHeadMetaAddr_of_nil hring0]
    simp only [beq_self_eq_true, ↓reduceIte]
    wp_erased_enter
    wp_erased_term
    refine Entails.trans ?_
      (allocSlot_empty_v4 (vg := vg) (fastSmall := fastSmall) (F := exclFuel fuel)
        hSym hdeb hsc_ro hsm_ro hmed_ro hlibc_pg
        (fun useFast => Or.inl ⟨rfl, rfl, st, physBudget, slotsBudget, useFast, rfl⟩)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (fun psc preq pst ppb psb hlt hp48 hdepth =>
          Or.inr (Or.inr ⟨rfl, rfl, psc, preq, pst, ppb, psb, hlt, hp48, hdepth, rfl⟩))
        hsc hreq_lt hreq_sc hinv (AllocSlotEmptyRingRel_refl st) hinv hring0 (fun _ _ => rfl) rfl
        (Pure.AllocSlotMetaMono.refl st) hmode_pre hphys_cap)
    rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
      activeHeadMetaAddr_of_nil hring0, ← active_addr_lsl3 ctxAddr hsc]
    sep_frame
  · -- Non-empty `active[sc] = gid0 :: rest0` (`g0.metaAddr ≠ 0`) -> `blk 1`
    have hring0 : st.activeRings[sc]? = some (gid0 :: rest0) := hr0 ▸ hring_eq
    obtain ⟨_, hmem_ring, _⟩ := (inv_activeRings_wf hinv).2 sc hsc_len
    obtain ⟨g0, hg0_mem, hg0_gid, hg0_sc⟩ :=
      hmem_ring gid0 (by rw [hr0]; exact List.Mem.head _)
    obtain ⟨g0Pos, hg0Pos, hg0_eq⟩ := List.getElem_of_mem hg0_mem
    obtain ⟨hm0_nz, _, _⟩ := metaAddr_props_of_inv hinv hg0_mem
    rw [activeHeadMetaAddr_of_head hinv hring0 hg0_mem hg0_gid]
    have hnz_f : (g0.metaAddr == 0#64) = false := beq_eq_false_iff_ne.mpr hm0_nz
    simp only [hnz_f, Bool.false_eq_true, ↓reduceIte]
    -- `blk 1`: load `g0.availMask` (`[g0.metaAddr + 0x18]`), branch on `!= 0`
    rw [sepList_extract (groupSepAt vg) st.groups g0Pos hg0Pos, hg0_eq, groupSepAt_eq_avail g0]
    wp_erased_enter
    wp_erased_pure
    wp_erased_load
    wp_erased_pure
    wp_erased_term
    have htz : BitVec.truncate 32 (BitVec.zeroExtend 64 g0.availMask) = g0.availMask := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
    rw [htz]
    by_cases hav_ne : g0.availMask ≠ 0#32
    · -- `g0.availMask ≠ 0` -> `blk 29` (`allocSlot_fast_pop_v4`)
      have hcond : (g0.availMask != 0#32) = true := bne_iff_ne.mpr hav_ne
      simp only [hcond, ↓reduceIte]
      have hstr_ge : Pure.sizeClassStride sc ≤ g0.stride :=
        group_stride_ge_of_avail hinv hg0_mem hsc hg0_sc hav_ne
      have hok0 : Pure.AllocSlotPostOk sc req st g0Pos :=
        Pure.AllocSlotPostOk.of_inv hinv hg0Pos
          (by rw [hg0_eq]; exact hg0_sc)
          (by rw [hg0_eq]; exact hav_ne)
          (by rw [hg0_eq]; exact Nat.le_trans hreq_sc hstr_ge)
      have hring0_pos : st.activeRings[sc]? = some ((st.groups[g0Pos]'hg0Pos).groupId :: rest0) := by
        rw [hg0_eq, hg0_gid]; exact hring0
      have hfast := allocSlot_fast_pop_v4 (vg := vg) (fastSmall := fastSmall)
        (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun out _ => onExit out)
        (F := exclFuel fuel ∗ allocaRes allocSlotFn.allocas ab)
        (st := st) (st' := st) (gPos := g0Pos) (rest := rest0)
        (physBudget' := physBudget) (slotsBudget' := slotsBudget)
        (x21 := BitVec.ofNat 64 sc) (x22 := Arm64.Obj.pageOf ctxAddr)
        (x23 := BitVec.ofNat 64 sc) (x25 := BitVec.ofNat 64 req)
        hSym hdeb hg0Pos hinv hok0 (Pure.AllocSlotMetaMono.refl st) hring0_pos
        (fun _ _ => rfl) rfl (by rw [hg0_eq]; exact hav_ne)
        (AllocSlotExtraPost_refl fastSmall sc req st g0Pos physBudget slotsBudget)
        (Nat.le_refl _) (Nat.le_refl _) hphys_cap
      rw [hg0_eq] at hfast
      refine Entails.trans ?_ hfast
      rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
        activeHeadMetaAddr_of_head hinv hring0 hg0_mem hg0_gid, ← active_addr_lsl3 ctxAddr hsc,
        sepList_extract (groupSepAt vg) st.groups g0Pos hg0Pos, hg0_eq, groupSepAt_eq_avail g0]
      sep_frame
    · -- `g0.availMask = 0` -> `blk 2` (`allocSlot_dequeue_v4`)
      have hav_eq : g0.availMask = 0#32 := Classical.not_not.mp hav_ne
      have hcond : (g0.availMask != 0#32) = false := by simp [hav_eq]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hx1_add : BitVec.ofNat 64 sc + 10#64 = BitVec.ofNat 64 (sc + 10) := by
        rw [show (10#64 : BitVec 64) = BitVec.ofNat 64 10 from rfl, BitVec.ofNat_add]
      rw [hx1_add]
      have hring0_pos : st.activeRings[sc]? = some ((st.groups[g0Pos]'hg0Pos).groupId :: rest0) := by
        rw [hg0_eq, hg0_gid]; exact hring0
      have hdeq := allocSlot_dequeue_v4 (vg := vg)
        (cfg := { tlsBase := 0#64 }) (ab := ab) (onExit := fun out _ => onExit out)
        (rPost := allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab)
        (ePost := allocSlotWpPostAt vg pl sc req st physBudget slotsBudget fastSmall ab)
        (R := ctx ∗ exclFuel fuel ∗ allocaRes allocSlotFn.allocas ab)
        (req := req) (st := st) (st0 := st) (g0Pos := g0Pos) (rest0 := rest0)
        (physBudget' := physBudget) (slotsBudget' := slotsBudget)
        hSym hsc hg0Pos hinv hring0_pos (fun _ _ => rfl) rfl
        (Pure.AllocSlotMetaMono.refl st) (by rw [hg0_eq]; exact hav_eq) hphys_cap
        (fun st1 g1Pos hg1Pos rest1 hinv1 hring1 hring_lt1 htbl1 hmono1 hav1 hfm1 hcap1 hst1 => by
          have hrel1 : AllocSlotPreActRel st st1 :=
            hst1.elim
              (fun hrot => hrot ▸
                AllocSlotPreActRel_rotate (AllocSlotPreActRel_refl st) hsc_len hring0_pos)
              (fun ⟨hfm0, hdeq⟩ => hdeq ▸
                (AllocSlotEmptyRingRel_dequeueEmptyHead hinv hsc hg0Pos hring0_pos
                  (hg0_eq ▸ hav_eq) hfm0).1)
          exact Entails.trans (by sep_frame)
            (allocSlot_activate_v4 (vg := vg) (fastSmall := fastSmall)
              (F := allocaRes allocSlotFn.allocas ab) (fuel := fuel)
              (x21 := BitVec.ofNat 64 sc) (x25 := BitVec.ofNat 64 req)
              hSym hdeb hsc_ro hsc hreq_sc hg1Pos hinv1 hring1 hring_lt1 htbl1 hmono1
              hrel1 hav1 hfm1 hcap1))
        (fun st1 hinv1 hring1 hring_lt1 htbl1 hmono1 hcap1 hst1 => by
          have hrel1 : AllocSlotEmptyRingRel st st1 := by
            rcases hst1 with ⟨hfm0, rfl, rfl⟩
            exact AllocSlotEmptyRingRel_dequeueEmptyHead hinv hsc hg0Pos hring0_pos
              (hg0_eq ▸ hav_eq) hfm0
          exact Entails.trans (by sep_frame)
            (allocSlot_empty_v4 (vg := vg) (fastSmall := fastSmall) (F := exclFuel fuel)
              hSym hdeb hsc_ro hsm_ro hmed_ro hlibc_pg
              (fun useFast => Or.inl ⟨rfl, rfl, st1, physBudget, slotsBudget, useFast, rfl⟩)
              (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
              (fun psc preq pst ppb psb hlt hp48 hdepth =>
                Or.inr (Or.inr ⟨rfl, rfl, psc, preq, pst, ppb, psb, hlt, hp48, hdepth, rfl⟩))
              hsc hreq_lt hreq_sc hinv hrel1 hinv1 hring1 hring_lt1 htbl1 hmono1
              hmode_pre hcap1))
      rw [hg0_eq] at hdeq
      refine Entails.trans ?_ hdeq
      rw [allocMetaStateSepAt_eq_active_split pl st hsc physBudget slotsBudget,
        activeHeadMetaAddr_of_head hinv hring0 hg0_mem hg0_gid, ← active_addr_lsl3 ctxAddr hsc,
        hx1_add, sepList_extract (groupSepAt vg) st.groups g0Pos hg0Pos, hg0_eq, groupSepAt_eq_avail g0]
      sep_frame

/-- Granularity-parameterized core single-step `AbiCallOk` proof for `alloc_slotAtom`. -/
theorem alloc_slot_step_core_atom_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_ctx_atom_ok_at hpl deps Entails.rfl hrec

/-- Granularity-parameterized single-step `AbiCallOk` proof for `alloc_slotAtom` (`2260` B),
    assuming `allocSlotSpecMonoAt vg` holds for recursive parent calls at `sc < psc < 48`. -/
theorem alloc_slot_step_atom_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_ctx_atom_ok_at hpl deps.toCore
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) hrec

/-- Single-step `AbiCallOk` proof for `alloc_slotAtom` (`2260` B) at `.gib64`. -/
theorem alloc_slot_step_atom_ok {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMono pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_atom_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte hrec

/-- Granularity-parameterized core symbol-level single-step `AbiCallOk` for `alloc_slot(sc, req)`. -/
theorem alloc_slot_step_core_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [hpl.sym_alloc_slot]
  exact alloc_slot_step_core_atom_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte hrec

/-- Granularity-parameterized symbol-level single-step `AbiCallOk` for `alloc_slot(sc, req)`. -/
theorem alloc_slot_step_ok_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [hpl.sym_alloc_slot]
  exact alloc_slot_step_atom_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte hrec

/-- Symbol-level single-step `AbiCallOk` for `alloc_slot(sc, req)` (`allocSlotSpec`). -/
theorem alloc_slot_step_ok {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    {sc req : Nat} {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hrec : ∀ psc preq pst ppb psb, sc < psc → psc < 48 →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMono pl psc preq pst ppb psb fastSmall)) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_step_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte hrec

/-! ## 3. Full `48 - sc` Fuel Induction (`alloc_slot_sym_ok_at`, `alloc_slot_ctx_ok_at`) -/

private theorem allocSlotSpecMono_vacuous_ge48 {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sc req : Nat} {st : Pure.MallocngState}
    {physBudget slotsBudget : Nat} (hge : 48 ≤ sc) :
    AbiCallOk onExit entry ctx (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp0
  dsimp only [allocSlotSpecMonoAt, allocSlotSpecAt]
  apply Reaches.assert_pure
    (φ := sc < 48 ∧ req < Pure.MMAP_THRESHOLD ∧ req + 4 ≤ Pure.sizeClassStride sc ∧
      rb0.x0.truncate 32 = BitVec.ofNat 32 sc ∧ rb0.x1 = BitVec.ofNat 64 req ∧
      Pure.MallocngStateInv st ∧
      (if fastSmall then AllocSlotFastSmallPre sc req st physBudget slotsBudget
       else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
         Pure.allocSlotSlotsNeed sc ≤ slotsBudget ∧
         metaShiftGuardAt vg st (if sc ≤ 23 then 25 - sc else 1)) ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget ≤ maxHeapPhysInit vg)
    (by sep_frame)
  rintro ⟨hlt, _⟩
  omega

private theorem alloc_slot_mono_core_fuel_at {vg : VaGranularity} {fastSmall : Bool}
    {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) :
    ∀ (fuel sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat),
      sc < 48 → 48 - sc ≤ fuel →
      AbiCallOk onExit (pl.symAddr "alloc_slot")
        (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
        (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall)
  | 0, sc, _req, _st, _pb, _sb, hsc, hfuel => by omega
  | fuel + 1, sc, req, st, pb, sb, _hsc, hfuel =>
      alloc_slot_step_core_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
        fun psc preq pst ppb psb hlt hp48 =>
          alloc_slot_mono_core_fuel_at hpl deps auxvPtr pairs randPtr rand16 secureByte
            fuel psc preq pst ppb psb hp48 (by omega)

/-- Granularity-parameterized core `48 - sc` induction proving `allocSlotSpecMonoAt vg` across all `sc`. -/
theorem alloc_slot_mono_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rcases Nat.lt_or_ge sc 48 with hsc | hge
  · exact alloc_slot_mono_core_fuel_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      (48 - sc) sc req st physBudget slotsBudget hsc (Nat.le_refl _)
  · exact allocSlotSpecMono_vacuous_ge48 hge

/-- Granularity-parameterized `48 - sc` induction proving `allocSlotSpecMonoAt vg` across all `sc`. -/
theorem alloc_slot_mono_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  AbiCallOk.mono_ctx
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (alloc_slot_mono_core_sym_ok_at hpl deps.toCore auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Full `48 - sc` induction proving `allocSlotSpecMono` for `alloc_slot(sc, req)` across all `sc`. -/
theorem alloc_slot_mono_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecMono pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_mono_sym_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized core symbol-level `AbiCallOk` for `alloc_slot(sc, req)`. -/
theorem alloc_slot_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  abiCallOk_allocSlotSpec_of_mono
    (alloc_slot_mono_core_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Granularity-parameterized symbol-level `AbiCallOk` for `alloc_slot(sc, req)` (`allocSlotSpecAt vg`). -/
theorem alloc_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  abiCallOk_allocSlotSpec_of_mono
    (alloc_slot_mono_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Full symbol-level `@[fn_spec "alloc_slot"]` theorem for `alloc_slot(sc, req)` (`allocSlotSpec`) across all `sc`. -/
@[fn_spec "alloc_slot"]
theorem alloc_slot_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_sym_ok_at (vg := .gib64) hpl deps.toAtGib64
    auxvPtr pairs randPtr rand16 secureByte sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized core atom-level `AbiCallOk` for `alloc_slotAtom`. -/
theorem alloc_slot_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [← hpl.sym_alloc_slot]
  exact alloc_slot_core_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
    sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized atom-level `AbiCallOk` for `alloc_slotAtom` (`allocSlotSpecAt vg`). -/
theorem alloc_slot_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) := by
  rw [← hpl.sym_alloc_slot]
  exact alloc_slot_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
    sc req st physBudget slotsBudget fastSmall

/-- Atom-level `AbiCallOk` for `alloc_slotAtom` (`allocSlotSpec`) across all `sc`. -/
theorem alloc_slot_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) := by
  rw [← hpl.sym_alloc_slot]
  exact alloc_slot_sym_ok hpl deps auxvPtr pairs randPtr rand16 secureByte
    sc req st physBudget slotsBudget fastSmall

/-- Granularity-parameterized core persistent-context monotonic wrapper around
    `alloc_slot_core_sym_ok_at`. -/
theorem alloc_slot_core_ctx_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  AbiCallOk.mono_ctx hctx
    (alloc_slot_core_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Granularity-parameterized persistent-context monotonic wrapper around `alloc_slot_sym_ok_at`
    matching `Malloc.lean`'s `h_alloc_slot` callback signature directly. -/
theorem alloc_slot_ctx_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
      (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  AbiCallOk.mono_ctx hctx
    (alloc_slot_sym_ok_at hpl deps auxvPtr pairs randPtr rand16 secureByte
      sc req st physBudget slotsBudget fastSmall)

/-- Persistent-context monotonic wrapper around `alloc_slot_sym_ok` matching `Malloc.lean`'s
    `h_alloc_slot` callback signature directly. -/
theorem alloc_slot_ctx_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (sc req : Nat) (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (fastSmall : Bool := false) :
    AbiCallOk onExit (pl.symAddr "alloc_slot") ctx
      (allocSlotSpec pl sc req st physBudget slotsBudget fastSmall) :=
  alloc_slot_ctx_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx
    sc req st physBudget slotsBudget fastSmall

end VerifiedLibraries.Mallocng

end
