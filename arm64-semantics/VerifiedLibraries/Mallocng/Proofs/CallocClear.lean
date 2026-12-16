/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Allzerop
public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import VerifiedLibraries.Mallocng.Generated.CallocDecomp
import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Upper
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 `calloc` Driver & Multi-Page `mal0_clear` Loop (`VerifiedLibraries.Mallocng.Proofs.CallocClear`)

Verifies `callocAtom` (`⟨"mallocng_calloc", 4⟩`, 16 L2 blocks in `CallocV4.calloc_l2`) over
ProofLib V4, providing:
1. `memset_spec_of_uninit_ok` and the flexible `memsetFlexV4Spec` (`ptsToUninit dst k ∗ ptsTo (dst + k) .full bs`),
2. `abi1ToV4Spec` / `fnSpecAt_abi1ToV4Spec` for lifting 1-argument `AbiSpec`s (`malloc`, `__malloc_allzerop`),
3. `calloc_clear_v4` (Blocks 4–15: fast tail-call `memset` for `1 ≤ req ≤ 4095`, and the multi-page
   `mal0_clear` backward 16-byte scan + `memset` loop for `4096 ≤ req`),
4. `calloc_v4_driver` (Blocks 0–2: overflow-checked `nmemb * sz` via `UMULH`, `malloc` call, and
   non-null handoff to Block 3) plus `calloc_after_malloc_{zero,one,either}_v4` (Blocks 3 → 12 → 4/13).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.Mallocng.Generated.CallocDecomp

/-! ## 1. `memset` Lifting & Flexible V4 `memset` Contract -/

public section

/-- Lifts `memsetUninitSpec` to `memsetSpec oldBs` over any persistent context `ctx` via
    `ptsTo_uninit_of_full` and `Reaches.bupd_left`. -/
theorem memset_spec_of_uninit_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {addr : BitVec 64}
    (hmemset : AbiCallOk onExit addr ctx memsetUninitSpec)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit addr ctx (memsetSpec oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetSpec]
  have hpre :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full oldBs)) =
      (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x0 .full oldBs)) := by
    ac_rfl
  rw [hpre]
  refine Reaches.pure_left fun ⟨hlen, _hbound⟩ => ?_
  have hupd :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo rb.x0 .full oldBs) ⊢
      |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) := by
    rw [← hlen]
    sep_frame
  exact Reaches.bupd_left hupd (hmemset rb cap hsp hcap)

/-- Flexible V4 `memset(dst, val, len)` specification accepting a split buffer
    `ptsToUninit dst k ∗ ptsTo (dst + k) .full bs` with `k + bs.length = len.toNat`,
    matching both pure-uninit clears (`bs = []`) and partially scanned `mal0_clear` pages. -/
@[expose] def memsetFlexV4Spec : V4CallSpec SepProp where
  cc := ccId3_1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _val, .int .w64 len] =>
      ⌜dst.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
      ∃ₛ (k : Nat) (bs : List (BitVec 8)),
        ⌜k + bs.length = len.toNat⌝ ∗
        ptsToUninit dst k ∗
        ptsTo (dst + BitVec.ofNat 64 k) .full bs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 val, .int .w64 len], [.int .w64 rv] =>
      ⌜rv = dst⌝ ∗ ptsTo dst .full (List.replicate len.toNat (val.truncate 8))
    | _, _ => ⌜False⌝

/-- Lift `AbiCallOk ... memsetUninitSpec` to a V4 `FnSpecAt` for `memsetFlexV4Spec`. -/
theorem memsetFlexV4Spec_fnSpecAt {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {addr : BitVec 64}
    (hmemset : AbiCallOk onExit addr ctx memsetUninitSpec) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) memsetFlexV4Spec) := by
  let flexAbi : AbiSpec :=
    { stackNeed := 0
      pre := fun rb =>
        ⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ∃ₛ (k : Nat) (bs : List (BitVec 8)),
          ⌜k + bs.length = rb.x2.toNat⌝ ∗
          ptsToUninit rb.x0 k ∗
          ptsTo (rb.x0 + BitVec.ofNat 64 k) .full bs
      post := fun rb rb' =>
        ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full (List.replicate rb.x2.toNat (rb.x1.truncate 8)) }
  have hflex : AbiCallOk onExit addr ctx flexAbi := by
    intro rb cap hsp hcap
    dsimp only [flexAbi]
    refine Reaches.assert_pure (φ := rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64)
      (by sep_frame) fun hbound => ?_
    have hpull :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
            ∃ₛ (k : Nat) (bs : List (BitVec 8)),
              ⌜k + bs.length = rb.x2.toNat⌝ ∗
              ptsToUninit rb.x0 k ∗ ptsTo (rb.x0 + BitVec.ofNat 64 k) .full bs)) ⊢
        ∃ₛ (k : Nat) (bs : List (BitVec 8)),
          ⌜k + bs.length = rb.x2.toNat⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
            ptsToUninit rb.x0 k ∗ ptsTo (rb.x0 + BitVec.ofNat 64 k) .full bs) := by
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_elim_left fun _ => Entails.rfl)))) ?_
      simp only [sepExists_sepConj_right]
      refine sepExists_mono fun k => sepExists_mono fun bs => ?_
      sep_frame
    refine Reaches.mono_pre hpull
      (Reaches.exists_left fun k => Reaches.exists_left fun bs =>
        Reaches.pure_left fun hlen => ?_)
    have hupd :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToUninit rb.x0 k ∗ ptsTo (rb.x0 + BitVec.ofNat 64 k) .full bs) ⊢
        |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ memsetUninitSpec.pre rb) := by
      dsimp only [memsetUninitSpec]
      have hdem : ptsTo (rb.x0 + BitVec.ofNat 64 k) .full bs ⊢
          |==> ptsToUninit (rb.x0 + BitVec.ofNat 64 k) bs.length :=
        ptsTo_uninit_of_full _ bs
      have hmerge : (ptsToUninit rb.x0 k ∗ ptsToUninit (rb.x0 + BitVec.ofNat 64 k) bs.length) =
          ptsToUninit rb.x0 rb.x2.toNat := by
        rw [← hlen]
        exact (ptsToUninit_add (addr := rb.x0) (m := k) (n := bs.length)
          (by have := rb.x2.isLt; omega)).symm
      have h1 :
          (ptsToUninit rb.x0 k ∗ ptsTo (rb.x0 + BitVec.ofNat 64 k) .full bs) ⊢
          |==> (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat) := by
        refine Entails.trans (sepConj_mono_right _ hdem)
          (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
        rw [hmerge]
        exact pure_sepConj_intro_left hbound Entails.rfl
      refine Entails.trans (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗
        (ptsToUninit rb.x0 k ∗ ptsTo (rb.x0 + BitVec.ofNat 64 k) .full bs)) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono_right _ h1)
        (Entails.trans (bupd_frame_l _ _) (bupd_mono (by sep_perm)))
    refine Reaches.bupd_left hupd (Reaches.mono_post ?_ (hmemset rb cap hsp hcap))
    intro retPc
    dsimp only [memsetUninitSpec]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (by sep_perm))))
  exact fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl 0)
    (fun rb => Entails.rfl)
    (fun rb rb' => Entails.rfl)
    hflex

/-- Canonical `V4CallSpec` view of a 1-arg 1-ret `AbiSpec` whose `pre`/`post` depend only on `x0`. -/
@[expose] def abi1ToV4Spec (s : AbiSpec) : V4CallSpec SepProp where
  cc := ccId1_1
  pre := fun args =>
    match args with
    | [.int .w64 x0] => s.pre { ({} : MachineRegs) with x0 := x0 }
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 x0], [.int .w64 r0] =>
      s.post { ({} : MachineRegs) with x0 := x0 } { ({} : MachineRegs) with x0 := r0 }
    | _, _ => ⌜False⌝

/-- Lift a 1-arg 1-ret `AbiCallOk` to `FnSpecAt` for `abi1ToV4Spec`. -/
theorem fnSpecAt_abi1ToV4Spec {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {stackNeed : Nat} {s : AbiSpec}
    (hStack : s.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, s.pre { ({} : MachineRegs) with x0 := rb.x0 } ⊢ s.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      s.post rb rb' ⊢ s.post { ({} : MachineRegs) with x0 := rb.x0 } { ({} : MachineRegs) with x0 := rb'.x0 })
    (hOk : AbiCallOk onExit entry ctx s) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c 1 1 stackNeed .sysv) (abi1ToV4Spec s)) :=
  fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc1_1 stackNeed) rfl hStack
    (fun rb => hPre rb) (fun rb rb' => hPost rb rb') hOk

end

/-! ## 2. Private V4 Stepping Macros & BitVec / Byte-Slice Helpers -/

private theorem bv64_or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) :
    a = 0#64 ∧ b = 0#64 := by
  constructor <;> ext i hi <;>
    have hbit := congrArg (fun v : BitVec 64 => v[i]'hi) h <;>
    simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at hbit <;>
    rw [BitVec.getElem_zero]
  · exact hbit.1
  · exact hbit.2

private theorem leBytes64_zero_pair_eq_replicate :
    Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64 = List.replicate 16 (0#8) := by
  decide

private theorem replicate_append_eq {α : Type} (m n : Nat) (x : α) :
    List.replicate m x ++ List.replicate n x = List.replicate (m + n) x := by
  induction m with
  | zero => simp
  | succ m ih => simp only [List.replicate_succ, List.cons_append, Nat.succ_add, ih]

private theorem mul_comm_ofNat_of_lt {a b : BitVec 64} (hlt : a.toNat * b.toNat < 2 ^ 64) :
    b * a = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  rw [BitVec.mul_comm]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem and_0xfff_toNat (v : BitVec 64) :
    (v &&& 0xfff#64).toNat = v.toNat % 4096 := by
  rw [BitVec.toNat_and, show (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv64_page_add_lo12_c (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hlo : (a &&& 0xfff#64).toNat = a.toNat % 4096 := and_0xfff_toNat a
  have hhi : (a &&& 0xfffffffffffff000#64).toNat = a.toNat - a.toNat % 4096 := by
    have hdisj : ∀ i (hi : i < 64),
        ((a &&& 0xfffffffffffff000#64)[i]'hi) = (if 12 ≤ i then a[i]'hi else false) := by
      intro i hi
      simp only [BitVec.getElem_and]
      have hmask : ((0xfffffffffffff000#64 : BitVec 64)[i]'hi) = decide (12 ≤ i) := by
        revert i hi; decide
      rw [hmask]; by_cases h : 12 ≤ i <;> simp [h]
    have hsh : (a &&& 0xfffffffffffff000#64) = (a >>> 12) <<< 12 := by
      ext i hi; rw [hdisj i hi]
      simp only [BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
      by_cases h12 : i < 12
      · simp [h12, show ¬(12 ≤ i) by omega]
      · have hge : 12 ≤ i := by omega
        simp [h12, hge, hi]
    rw [hsh, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have hlt := a.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, hhi, hlo]
  have hlt := a.isLt
  rw [Nat.sub_add_cancel (Nat.mod_le _ _), Nat.mod_eq_of_lt hlt]

private def callocMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    symAddr := fun name =>
      if name == "___errno_location" then
        pl.callTarget callocAtom.id 0x98 (.sym "___errno_location" false)
      else pl.symAddr name
    veneerAt := fun aid off =>
      if aid == callocAtom.id && off == 0x98 then none else pl.veneerAt aid off }

private theorem singleRelocRealizesWord_calloc_maskPl (pl : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf0 : BitVec 32) {r : RelocSite}
    (hr : r ∈ callocAtom.relocs) (hoff : r.offset = off) :
    singleRelocRealizesWord callocAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord callocAtom.id (callocMaskPl pl) pc off w0 wElf0 r := by
  subst hoff
  simp only [callocAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [singleRelocRealizesWord, callocMaskPl, LinkPlacement.callTarget,
      LinkPlacement.resolveTarget, LinkPlacement.targetBase, LinkPlacement.isUndefWeakTarget]

private theorem codeAtomRealizesWords_calloc_maskPl (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (ar sr : List (BitVec 8)),
      codeAtomRealizesWords callocAtom pl base n off ar sr =
        codeAtomRealizesWords callocAtom (callocMaskPl pl) base n off ar sr
  | 0, _, _, _ => rfl
  | 1, off, ar, sr => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt callocAtom.relocs off with
    | none => rfl
    | some r =>
      have hmem := relocSiteAt_some_mem_off hrel
      exact singleRelocRealizesWord_calloc_maskPl pl _ off _ _ hmem.1 hmem.2
  | k + 2, off, ar, sr => by
    have hadrp : relaxableAdrpAddAt callocAtom off = none := by
      unfold relaxableAdrpAddAt
      cases hrel : relocSiteAt callocAtom.relocs off with
      | none => rfl
      | some r =>
        have ⟨hm, ho⟩ := relocSiteAt_some_mem_off hrel
        simp only [callocAtom, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [← ho, relocSiteAt, callocAtom]
    have hgot : relaxableGotPairAt callocAtom off = none := by
      unfold relaxableGotPairAt
      cases hrel : relocSiteAt callocAtom.relocs off with
      | none => rfl
      | some r =>
        have ⟨hm, _⟩ := relocSiteAt_some_mem_off hrel
        simp only [callocAtom, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have htls : relaxableTlsIePairAt callocAtom off = none := by
      unfold relaxableTlsIePairAt
      cases hrel : relocSiteAt callocAtom.relocs off with
      | none => rfl
      | some r =>
        have ⟨hm, _⟩ := relocSiteAt_some_mem_off hrel
        simp only [callocAtom, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [codeAtomRealizesWords, hadrp, hgot, htls]
    congr 1
    · cases hrel : relocSiteAt callocAtom.relocs off with
      | none => rfl
      | some r =>
        have hmem := relocSiteAt_some_mem_off hrel
        exact singleRelocRealizesWord_calloc_maskPl pl _ off _ _ hmem.1 hmem.2
    · exact codeAtomRealizesWords_calloc_maskPl pl base (k + 1) (off + 4) (ar.drop 4) (sr.drop 4)

private theorem codeAtomLoaded_calloc_maskPl (pl : LinkPlacement) :
    CodeAtomLoaded callocAtom pl = CodeAtomLoaded callocAtom (callocMaskPl pl) := by
  refine CodeAtomLoadedG.eq_of_realizes (Prop_ := SepProp) (arch := arm64RelocArch) rfl fun slice => ?_
  unfold codeAtomRealizesSlice
  have haddr : (callocMaskPl pl).atomAddr callocAtom.id = pl.atomAddr callocAtom.id := rfl
  rw [haddr]
  dsimp only
  rw [codeAtomRealizesWords_calloc_maskPl]

private theorem calloc_lower_l2
    {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (hRepAddr : envCtx.symAddr 1 = pl.symAddr "__malloc_replaced")
    (hCallMalloc : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls 0 1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 4880 .sysv) spec))
    (hCallAllzerop : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls 3 1 spec →
      pl.undefWeak "__malloc_allzerop" = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "__malloc_allzerop")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec)))
    (hCallMemset : ∀ (spec : V4CallSpec SepProp),
      envCtx.calls 2 2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr callocAtom.id)
      ctx envCtx calloc_cc 4928 .sysv
      (FrameChunksAbLayout calloc_hints.frameSize calloc_hints.chunks)
      calloc_l2 := by
  let pl' := callocMaskPl pl
  have hCode' : ctx ⊢ CodeAtomLoaded callocAtom pl' := by
    rwa [← codeAtomLoaded_calloc_maskPl pl]
  have hVen' : ctx ⊢ AtomVeneersLoaded callocAtom pl' := by
    refine Entails.trans (by sep_cancel)
      (atomVeneersLoaded_of_relocs (atom := callocAtom) (pl := pl') ?_)
    intro r hr hkind
    simp only [callocAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [pl', callocMaskPl] using hven_malloc
    · cases hkind with | inl h => cases h | inr h => cases h
    · cases hkind with | inl h => cases h | inr h => cases h
    · simpa [pl', callocMaskPl] using hven_memset1
    · simp [pl', callocMaskPl]
    · simpa [pl', callocMaskPl] using hven_allzerop
    · simpa [pl', callocMaskPl] using hven_memset2
  let cStack : Arm64AtomCalleeDesc → Nat := fun d => if d.sym == 0 then 4880 else 0
  have hLower := calloc_lowerSoundWith onExit pl' ctx envCtx 4880 cStack hCode' hVen'
    (by
      intro d hd
      simp only [calloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide)
    (by
      intro desc calleeCc sig spec hd hcc hsig hcall
      simp only [calloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · have hcc_eq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hcc_eq
        have hsig_eq : sig = CallSig.c 1 1 4880 .sysv := Option.some.inj (hsig.symm.trans rfl)
        subst hsig_eq
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simpa [pl', callocMaskPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          hCallMalloc spec hcall
      · have hcc_eq : calleeCc = cc3_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hcc_eq
        have hsig_eq : sig = CallSig.c 3 1 0 .sysv := Option.some.inj (hsig.symm.trans rfl)
        subst hsig_eq
        refine ⟨by simp [LinkPlacement.isUndefWeakTarget], ?_⟩
        simpa [pl', callocMaskPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using
          hCallMemset spec hcall
      · have hcc_eq : calleeCc = cc1_1 := Option.some.inj (hcc.symm.trans rfl)
        subst hcc_eq
        have hsig_eq : sig = CallSig.c 1 1 0 .sysv := Option.some.inj (hsig.symm.trans rfl)
        subst hsig_eq
        obtain ⟨hndef, hfn⟩ := hCallAllzerop spec hcall
        refine ⟨by simpa [pl', callocMaskPl, LinkPlacement.isUndefWeakTarget] using hndef, ?_⟩
        simpa [pl', callocMaskPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hfn)
    (by
      intro desc hd
      simp only [calloc_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl
      simp [pl', callocMaskPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase, hRepAddr])
  exact hLower

/-! ## 3. V4 Zero-Fill & Multi-Page `mal0_clear` Proof (Blocks 4–15) -/

private theorem memsetFlexV4Spec_post_other (args rets : List Val)
    (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    memsetFlexV4Spec.post args rets ⊢ ⌜False⌝ := by
  dsimp only [memsetFlexV4Spec]
  split
  · next rv => exact absurd rfl (hne rv)
  · exact Entails.rfl

private theorem wpTerm_tailCall_1 {envCtx : Arm64EnvCtx} {bid : BlockId}
    {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {spec : V4CallSpec SepProp} {P F : SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : P ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      spec.post (envGetList env argVars) rets ⊢ ⌜False⌝)
    (hCont : ∀ rv : BitVec 64,
      (F ∗ spec.post (envGetList env argVars) [.int .w64 rv]) ⊢ tailPost [.int .w64 rv]) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (.tailCall sym cc argVars) env := by
  refine Entails.trans hPre (ProofLib.Arm64.V4.wpTerm_tailCall_erased envCtx bid jump post tailPost sym cc argVars env spec F hCall fun retVals => ?_)
  by_cases h1 : ∃ rv : BitVec 64, retVals = [.int .w64 rv]
  · rcases h1 with ⟨rv, rfl⟩
    exact hCont rv
  · have hne : ∀ rv : BitVec 64, retVals ≠ [.int .w64 rv] := fun rv h => h1 ⟨rv, h⟩
    refine Entails.trans (sepConj_mono_right F (hPostOther retVals hne)) ?_
    exact pure_sepConj_elim_right False.elim

private theorem calloc_blk15_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {ptr : BitVec 64} {total rem : Nat} {R : SepProp}
    (hMs : envCtx.calls 2 2 memsetFlexV4Spec)
    (hlt64 : total < 2 ^ 64)
    (hptr_64 : ptr.toNat + total ≤ 2 ^ 64)
    (hrem_le : rem ≤ total)
    (hTail : (ptsTo ptr .full (List.replicate total 0#8) ∗ R) ⊢ tailPost [.int .w64 ptr]) :
    (ptsToUninit ptr rem ∗
      ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8) ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
        15 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 rem)] := by
  wp_erased_enter_l2
  wp_erased_pure
  simp only [BitVec.zero_or]
  apply ProofLib.Arm64.V4.wpOps_nil_erased
  have hrem_lt : rem < 2 ^ 64 := by omega
  have hrem_nat : (BitVec.ofNat 64 rem).toNat = rem := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_lt]
  refine wpTerm_tailCall_1 (F := ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8) ∗ R)
    hMs
    (by
      simp only [memsetFlexV4Spec, envGetList, List.map, envGet, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
      rw [hrem_nat]
      refine sepConj_mono_left _ ?_
      refine pure_sepConj_intro_left (by omega : ptr.toNat + rem ≤ 2 ^ 64) ?_
      refine Entails.trans ?_ (sepExists_intro _ rem)
      refine Entails.trans ?_ (sepExists_intro _ ([] : List (BitVec 8)))
      refine pure_sepConj_intro_left (by simp) ?_
      rw [ptsTo_nil, sepConj_emp]
      exact Entails.rfl)
    (memsetFlexV4Spec_post_other _)
    fun rv => ?_
  simp only [memsetFlexV4Spec, envGetList, List.map, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
  rw [hrem_nat]
  refine Entails.trans
    (Q := ⌜rv = ptr⌝ ∗
      (ptsTo ptr .full (List.replicate rem 0#8) ∗
        ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8) ∗ R))
    (by sep_perm) (pure_sepConj_elim_left fun hrv => ?_)
  rw [hrv]
  have hmerge :
      (ptsTo ptr .full (List.replicate rem 0#8) ∗
        ptsTo (ptr + BitVec.ofNat 64 rem) .full (List.replicate (total - rem) 0#8)) =
      ptsTo ptr .full (List.replicate total 0#8) := by
    have hlen : (List.replicate rem (0#8)).length + (List.replicate (total - rem) (0#8)).length ≤ 2 ^ 64 := by
      simp; omega
    have h := (ptsTo_append (addr := ptr) (dq := .full)
      (bs1 := List.replicate rem 0#8) (bs2 := List.replicate (total - rem) 0#8) hlen).symm
    rw [List.length_replicate, replicate_append_eq, Nat.add_sub_of_le hrem_le] at h
    exact h
  refine Entails.trans ?_ hTail
  rw [← sepConj_assoc, hmerge]
  exact Entails.rfl

set_option maxRecDepth 1024 in
private theorem calloc_blk8_scan_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {ptr : BitVec 64} {total nextRem : Nat} {R : SepProp}
    (hlt64 : total < 2 ^ 64)
    (hnext_le : nextRem ≤ total)
    (hge4096 : 4096 ≤ nextRem)
    (hBlk6Page : ∀ (k : Nat) (bs : List (BitVec 8)),
      (nextRem - 4096) + (k + bs.length) ≤ total →
      let len := k + bs.length
      (ptsToUninit ptr (nextRem - 4096) ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (nextRem - 4096)) k ∗
        ptsTo ((ptr + BitVec.ofNat 64 (nextRem - 4096)) + BitVec.ofNat 64 k) .full bs ∗
        ptsTo (ptr + BitVec.ofNat 64 ((nextRem - 4096) + len)) .full
          (List.replicate (total - ((nextRem - 4096) + len)) 0#8) ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
        6 [.int .w64 ptr,
           .int .w64 (ptr + BitVec.ofNat 64 ((nextRem - 4096) + len)),
           .int .w64 (BitVec.ofNat 64 len),
           .int .w64 0x1000#64]) :
    let dst := ptr + BitVec.ofNat 64 nextRem
    let pageRem := nextRem - 4096
    let pageStart := ptr + BitVec.ofNat 64 pageRem
    ∀ (m : Nat), 1 ≤ m → m ≤ 256 →
      (ptsToUninit ptr pageRem ∗
        ptsToUninit pageStart (16 * m) ∗
        ptsTo (pageStart + BitVec.ofNat 64 (16 * m)) .full
          (List.replicate (total - (pageRem + 16 * m)) 0#8) ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
        8 [.int .w64 pageStart,
           .int .w64 ptr,
           .int .w64 (pageStart + BitVec.ofNat 64 (16 * m)),
           .int .w64 0x1000#64,
           .int .w64 (0x1000#64 - dst)] := by
  intro dst pageRem pageStart m
  have hpage_sub : dst - 0x1000#64 = pageStart := by
    dsimp only [dst, pageStart, pageRem]
    have h1 : BitVec.ofNat 64 nextRem = BitVec.ofNat 64 (nextRem - 4096) + 0x1000#64 := by
      rw [show (0x1000#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
        ← BitVec.ofNat_add, Nat.sub_add_cancel hge4096]
    rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  induction m with
  | zero => intro h0; omega
  | succ m' ihm =>
    intro _ hm_le
    let cur := pageStart + BitVec.ofNat 64 (16 * (m' + 1))
    let prev := pageStart + BitVec.ofNat 64 (16 * m')
    have hcur_m16 : cur + 0xfffffffffffffff0#64 = prev := by
      dsimp only [cur, prev]
      have h16 : (16 * (m' + 1) : Nat) = 16 * m' + 16 := by omega
      rw [h16, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc]
      have h0 : BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat]
      rw [h0, BitVec.add_zero]
    have hcur_sub16 : cur - 16#64 = prev := by
      dsimp only [cur, prev]
      have h16 : (16 * (m' + 1) : Nat) = 16 * m' + 16 := by omega
      rw [h16, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have hcur_len : cur + (0x1000#64 - dst) = BitVec.ofNat 64 (16 * (m' + 1)) := by
      dsimp only [cur]
      rw [← hpage_sub]
      bv_omega
    have hsplit_u16 :
        ptsToUninit pageStart (16 * (m' + 1)) =
          (ptsToUninit pageStart (16 * m') ∗
            ptsToUninit prev 8 ∗ ptsToUninit (prev + 8#64) 8) := by
      have h1 : 16 * (m' + 1) = 16 * m' + 16 := by omega
      rw [h1, ptsToUninit_add (by omega : 16 * m' + 16 ≤ 2 ^ 64)]
      have h2 : (16 : Nat) = 8 + 8 := rfl
      rw [h2, ptsToUninit_add (by omega : 8 + 8 ≤ 2 ^ 64)]
    wp_erased_enter_l2
    wp_erased_pure
    refine Entails.trans
      (Q := ptsToUninit prev 8 ∗
        (ptsToUninit (prev + 8#64) 8 ∗ ptsToUninit pageStart (16 * m') ∗
          ptsToUninit ptr pageRem ∗
          ptsTo cur .full (List.replicate (total - (pageRem + 16 * (m' + 1))) 0#8) ∗ R))
      (by rw [hsplit_u16]; sep_perm) ?_
    refine wpOps_cons_load_uninit_w64_erased (addr := prev) hcur_m16 fun w0 => ?_
    wp_erased_pure
    refine Entails.trans
      (Q := ptsToUninit (prev + 8#64) 8 ∗
        (ptsToU64 prev .full w0 ∗ ptsToUninit pageStart (16 * m') ∗
          ptsToUninit ptr pageRem ∗
          ptsTo cur .full (List.replicate (total - (pageRem + 16 * (m' + 1))) 0#8) ∗ R))
      (by sep_perm) ?_
    refine wpOps_cons_load_uninit_w64_erased (addr := prev + 8#64)
      (by change (cur + 0xfffffffffffffff0#64) + 8#64 = prev + 8#64; rw [hcur_m16])
      fun w1 => ?_
    wp_erased_pure
    wp_erased_term
    by_cases hnz : (w1 ||| w0) = 0#64
    · rw [hnz]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have ⟨hw0, hw1⟩ := bv64_or_eq_zero hnz
      rw [hw0, hw1]
      have hpair16 :
          (ptsToU64 prev .full 0#64 ∗ ptsToU64 (prev + 8#64) .full 0#64) =
            ptsTo prev .full (List.replicate 16 0#8) := by
        unfold ptsToU64
        have h := (ptsTo_append (addr := prev) (dq := .full)
          (bs1 := Arm64.leBytes64 0#64) (bs2 := Arm64.leBytes64 0#64)
          (by simp [AtomSep.Pure.leBytes64_length])).symm
        rw [AtomSep.Pure.leBytes64_length] at h
        change (ptsTo prev .full (Arm64.leBytes64 0#64) ∗
          ptsTo (prev + BitVec.ofNat 64 8) .full (Arm64.leBytes64 0#64)) = _
        rw [h, leBytes64_zero_pair_eq_replicate]
      have hmerge16 :
          (ptsTo prev .full (List.replicate 16 0#8) ∗
            ptsTo cur .full (List.replicate (total - (pageRem + 16 * (m' + 1))) 0#8)) =
          ptsTo prev .full (List.replicate (total - (pageRem + 16 * m')) 0#8) := by
        have hprev16 : prev + BitVec.ofNat 64 16 = cur := by
          dsimp only [prev, cur]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * m' + 16 = 16 * (m' + 1) by omega]
        have hlen_ap : (List.replicate 16 (0#8)).length +
            (List.replicate (total - (pageRem + 16 * (m' + 1))) (0#8)).length ≤ 2 ^ 64 := by
          simp; omega
        have h := (ptsTo_append (addr := prev) (dq := .full)
          (bs1 := List.replicate 16 0#8)
          (bs2 := List.replicate (total - (pageRem + 16 * (m' + 1))) 0#8) hlen_ap).symm
        rw [List.length_replicate, hprev16, replicate_append_eq,
          show 16 + (total - (pageRem + 16 * (m' + 1))) = total - (pageRem + 16 * m') by omega] at h
        exact h
      refine Entails.trans
        (Q := ptsToUninit ptr pageRem ∗
          ptsToUninit pageStart (16 * m') ∗
          ptsTo prev .full (List.replicate (total - (pageRem + 16 * m')) 0#8) ∗ R)
        (by rw [← hmerge16, ← hpair16]; sep_perm) ?_
      wp_erased_enter_l2
      wp_erased_pure
      rw [hcur_sub16]
      cases m' with
      | zero =>
        have hprev_eq : prev = pageStart := by dsimp only [prev]; simp
        rw [hprev_eq, bne_self_eq_false]
        wp_erased_term
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        have hcall := hBlk6Page 0 [] (by simp; omega)
        simp only [List.length_nil, Nat.add_zero] at hcall
        refine Entails.trans ?_ hcall
        rw [ptsToUninit_zero, ptsTo_nil]
        sep_frame
      | succ m'' =>
        have hne_true : (pageStart != prev) = true := by
          rw [bne_iff_ne]
          intro heq
          have h0 : BitVec.ofNat 64 (16 * (m'' + 1)) = 0#64 := by
            dsimp only [prev] at heq
            have hsub := congrArg (fun x => x - pageStart) heq
            rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at hsub
            exact hsub.symm
          have htn := congrArg BitVec.toNat h0
          simp [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 * (m'' + 1) < 2 ^ 64)] at htn
        rw [hne_true]
        wp_erased_term
        exact ihm (by omega) (by omega)
    · have hne_true : (w1 ||| w0 != 0#64) = true := by
        rw [bne_iff_ne]; exact hnz
      rw [hne_true]; simp only [↓reduceIte]
      rw [hcur_len]
      have hpair :
          (ptsToU64 prev .full w0 ∗ ptsToU64 (prev + 8#64) .full w1) =
            ptsTo prev .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) := by
        unfold ptsToU64
        have h := (ptsTo_append (addr := prev) (dq := .full)
          (bs1 := Arm64.leBytes64 w0) (bs2 := Arm64.leBytes64 w1)
          (by simp [AtomSep.Pure.leBytes64_length])).symm
        rw [AtomSep.Pure.leBytes64_length] at h
        exact h
      have hcall := hBlk6Page (16 * m') (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1)
        (by rw [List.length_append, AtomSep.Pure.leBytes64_length,
              AtomSep.Pure.leBytes64_length]; omega)
      have hlen16 : 16 * m' + (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1).length =
          16 * (m' + 1) := by
        rw [List.length_append, AtomSep.Pure.leBytes64_length,
          AtomSep.Pure.leBytes64_length]; omega
      have hcur_eq : ptr + BitVec.ofNat 64 ((nextRem - 4096) + 16 * (m' + 1)) = cur := by
        dsimp only [cur, pageStart, pageRem]
        rw [BitVec.ofNat_add, BitVec.add_assoc]
      have hsub_eq : total - ((nextRem - 4096) + 16 * (m' + 1)) = total - (pageRem + 16 * (m' + 1)) := rfl
      simp only [hlen16, hcur_eq] at hcall
      refine Entails.trans ?_ hcall
      dsimp only [pageStart, pageRem]
      rw [← hpair]
      sep_perm

public section

/-- V4 WP proof for Blocks 4–15 of `calloc_l2`: clears `ptsToUninit ptr total` (`1 ≤ total < 2^64`,
    `ptr ≠ 0#64`, `ptr.toNat + total ≤ 2^64`) to `ptsTo ptr .full (List.replicate total 0#8)`,
    handling both the `total ≤ 4095` tail-call fast path and the `4096 ≤ total` multi-page
    `mal0_clear` loop via `memsetFlexV4Spec`. -/
theorem calloc_clear_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {ptr : BitVec 64} {total : Nat} {R : SepProp}
    (hMs : envCtx.calls 2 2 memsetFlexV4Spec)
    (h1 : 1 ≤ total)
    (hlt64 : total < 2 ^ 64)
    (hptr_nz : ptr ≠ 0#64)
    (hptr_64 : ptr.toNat + total ≤ 2 ^ 64)
    (hTail : (ptsTo ptr .full (List.replicate total 0#8) ∗ R) ⊢ tailPost [.int .w64 ptr]) :
    (ptsToUninit ptr total ∗ R) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
        4 [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 total)] := by
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
  -- Outer `mal0_clear` loop at Block 6 (proved by strong induction on `nextRem`):
  have hBlk6 : ∀ (nextRem : Nat), nextRem ≤ total →
      ∀ (k : Nat) (bs : List (BitVec 8)),
        nextRem + (k + bs.length) ≤ total →
        let len := k + bs.length
        (ptsToUninit ptr nextRem ∗
          ptsToUninit (ptr + BitVec.ofNat 64 nextRem) k ∗
          ptsTo ((ptr + BitVec.ofNat 64 nextRem) + BitVec.ofNat 64 k) .full bs ∗
          ptsTo (ptr + BitVec.ofNat 64 (nextRem + len)) .full (List.replicate (total - (nextRem + len)) 0#8) ∗
          R) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
          6 [.int .w64 ptr,
             .int .w64 (ptr + BitVec.ofNat 64 (nextRem + len)),
             .int .w64 (BitVec.ofNat 64 len),
             .int .w64 0x1000#64] := by
    intro nextRem
    induction nextRem using Nat.strongRecOn with
    | ind nextRem ih =>
      intro hnext_le k bs hsum_le len
      have hlen_lt : len < 2 ^ 64 := by omega
      have hnext_lt : nextRem < 2 ^ 64 := by omega
      have hlen_nat : (BitVec.ofNat 64 len).toNat = len := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt]
      let dst := ptr + BitVec.ofNat 64 nextRem
      have hdst_eq : (ptr + BitVec.ofNat 64 (nextRem + len)) - BitVec.ofNat 64 len = dst := by
        dsimp only [dst]
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      have hdst_bound : dst.toNat + len ≤ 2 ^ 64 := by
        rcases Nat.eq_zero_or_pos len with hlen0 | hlen_pos
        · rw [hlen0]; have := dst.isLt; omega
        · have hdst_tn : dst.toNat = ptr.toNat + nextRem := by
            dsimp only [dst]
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt,
              Nat.mod_eq_of_lt (by omega : ptr.toNat + nextRem < 2 ^ 64)]
          omega
      wp_erased_enter_l2
      wp_erased_pure
      rw [hdst_eq]
      refine Entails.trans ?_
        (wpOps_cons_call_1_erased
          (P := ptsToUninit ptr nextRem ∗
            ptsTo (ptr + BitVec.ofNat 64 (nextRem + len)) .full (List.replicate (total - (nextRem + len)) 0#8) ∗ R)
          (QPost := fun rv => ⌜rv = dst⌝ ∗ ptsTo dst .full (List.replicate len 0#8))
          hMs
          (fun rv => by
            simp only [memsetFlexV4Spec, envGetList, List.map, envGet, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
            rw [hlen_nat]
            exact Entails.rfl)
          (memsetFlexV4Spec_post_other _)
          fun rv => ?_)
      · simp only [memsetFlexV4Spec, envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        dsimp only [dst]
        rw [hlen_nat]
        refine Entails.trans
          (Q := (ptsToUninit (ptr + BitVec.ofNat 64 nextRem) k ∗
            ptsTo ((ptr + BitVec.ofNat 64 nextRem) + BitVec.ofNat 64 k) .full bs) ∗
            (ptsToUninit ptr nextRem ∗
              ptsTo (ptr + BitVec.ofNat 64 (nextRem + len)) .full (List.replicate (total - (nextRem + len)) 0#8) ∗ R))
          (by sep_perm) ?_
        refine sepConj_mono_left _ ?_
        refine pure_sepConj_intro_left hdst_bound ?_
        refine Entails.trans ?_ (sepExists_intro _ k)
        refine Entails.trans ?_ (sepExists_intro _ bs)
        exact pure_sepConj_intro_left rfl Entails.rfl
      refine Entails.trans
        (Q := ⌜rv = dst⌝ ∗
          (ptsToUninit ptr nextRem ∗
            ptsTo dst .full (List.replicate len 0#8) ∗
            ptsTo (ptr + BitVec.ofNat 64 (nextRem + len)) .full (List.replicate (total - (nextRem + len)) 0#8) ∗ R))
        (by sep_perm) (pure_sepConj_elim_left fun hrv => ?_)
      rw [hrv]
      have hmerge_z :
          (ptsTo dst .full (List.replicate len 0#8) ∗
            ptsTo (ptr + BitVec.ofNat 64 (nextRem + len)) .full (List.replicate (total - (nextRem + len)) 0#8)) =
          ptsTo dst .full (List.replicate (total - nextRem) 0#8) := by
        have haddr : dst + BitVec.ofNat 64 len = ptr + BitVec.ofNat 64 (nextRem + len) := by
          dsimp only [dst]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hlen_ap : (List.replicate len (0#8)).length +
            (List.replicate (total - (nextRem + len)) (0#8)).length ≤ 2 ^ 64 := by
          simp; omega
        have h := (ptsTo_append (addr := dst) (dq := .full)
          (bs1 := List.replicate len 0#8)
          (bs2 := List.replicate (total - (nextRem + len)) 0#8) hlen_ap).symm
        rw [List.length_replicate, haddr, replicate_append_eq,
          show len + (total - (nextRem + len)) = total - nextRem by omega] at h
        exact h
      have hsub_rem : dst - ptr = BitVec.ofNat 64 nextRem := by
        dsimp only [dst]; rw [BitVec.add_comm, BitVec.add_sub_cancel]
      wp_erased_pure
      wp_erased_term
      rw [hsub_rem]
      refine Entails.trans
        (Q := ptsToUninit ptr nextRem ∗
          ptsTo dst .full (List.replicate (total - nextRem) 0#8) ∗ R)
        (by rw [← hmerge_z]; sep_perm) ?_
      by_cases hle4095 : nextRem ≤ 4095
      · have hule_true : (BitVec.ofNat 64 nextRem).ule 0xfff#64 = true := by
          rw [BitVec.ule_eq_decide, decide_eq_true_eq]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt]; omega
        rw [hule_true]; simp only [↓reduceIte]
        wp_erased_enter_l2
        wp_erased_term
        exact calloc_blk15_v4 hMs hlt64 hptr_64 hnext_le hTail
      · have hge4096 : 4096 ≤ nextRem := by omega
        have hule_false : (BitVec.ofNat 64 nextRem).ule 0xfff#64 = false := by
          rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnext_lt]; omega
        rw [hule_false]; simp only [Bool.false_eq_true, ↓reduceIte]
        let pageRem := nextRem - 4096
        let pageStart := ptr + BitVec.ofNat 64 pageRem
        have hpage_sub : dst - 0x1000#64 = pageStart := by
          dsimp only [dst, pageStart, pageRem]
          have h1 : BitVec.ofNat 64 nextRem = BitVec.ofNat 64 (nextRem - 4096) + 0x1000#64 := by
            rw [show (0x1000#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
              ← BitVec.ofNat_add, Nat.sub_add_cancel hge4096]
          rw [h1, ← BitVec.add_assoc, BitVec.add_sub_cancel]
        have hsplit_page :
            ptsToUninit ptr nextRem =
              (ptsToUninit ptr pageRem ∗ ptsToUninit pageStart 4096) := by
          have h1 := ptsToUninit_add (addr := ptr) (m := pageRem) (n := 4096)
            (by omega : pageRem + 4096 ≤ 2 ^ 64)
          rw [Nat.sub_add_cancel hge4096] at h1
          exact h1
        wp_erased_enter_l2
        wp_erased_pure
        wp_erased_term
        simp only [BitVec.zero_or]
        rw [hpage_sub]
        have hdst_page : pageStart + BitVec.ofNat 64 (16 * 256) = dst := by
          dsimp only [pageStart, dst, pageRem]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2; omega
        have hsub_rem4096 : pageRem + 16 * 256 = nextRem := by omega
        have hStart := calloc_blk8_scan_v4 hlt64 hnext_le hge4096
          (ih pageRem (by omega) (by omega)) 256 (by omega) (by omega)
        rw [hdst_page, hsub_rem4096] at hStart
        refine Entails.trans ?_ hStart
        rw [hsplit_page, show (4096 : Nat) = 16 * 256 by omega]
        sep_perm
  -- Block 4 entry (`total ≤ 4095` → Block 15; `4096 ≤ total` → Block 5 → Block 6):
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  by_cases hle4095 : total ≤ 4095
  · have hule_true : (BitVec.ofNat 64 total).ule 0xfff#64 = true := by
      rw [BitVec.ule_eq_decide, decide_eq_true_eq]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
    rw [hule_true]; simp only [↓reduceIte]
    refine Entails.trans ?_ (calloc_blk15_v4 (rem := total) hMs hlt64 hptr_64 (Nat.le_refl total) hTail)
    rw [Nat.sub_self, List.replicate_zero, ptsTo_nil, emp_sepConj]
    exact Entails.rfl
  · have hge4096 : 4096 ≤ total := by omega
    have hule_false : (BitVec.ofNat 64 total).ule 0xfff#64 = false := by
      rw [BitVec.ule_eq_decide, decide_eq_false_iff_not]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
    rw [hule_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    -- Block 5 (`endPtr := ptr + total`, `tailLen := endPtr &&& 0xfff` → Block 6):
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    let endPtr := ptr + BitVec.ofNat 64 total
    let tailLen := (endPtr &&& 0xfff#64).toNat
    have htail_lt : tailLen < 4096 := by
      dsimp only [tailLen]; rw [and_0xfff_toNat]; exact Nat.mod_lt _ (by omega)
    let nextRem := total - tailLen
    have htail_bv : endPtr &&& 0xfff#64 = BitVec.ofNat 64 tailLen :=
      bv64_eq_ofNat_toNat (endPtr &&& 0xfff#64)
    have hsum_eq : nextRem + tailLen = total := Nat.sub_add_cancel (by omega)
    have hcall := hBlk6 nextRem (by omega) tailLen [] (by simp; omega)
    simp only [List.length_nil, Nat.add_zero, hsum_eq, Nat.sub_self, List.replicate_zero, ptsTo_nil] at hcall
    rw [htail_bv]
    refine Entails.trans ?_ hcall
    have hsplit_u : ptsToUninit ptr total =
        (ptsToUninit ptr nextRem ∗ ptsToUninit (ptr + BitVec.ofNat 64 nextRem) tailLen) := by
      have h := ptsToUninit_add (addr := ptr) (m := nextRem) (n := tailLen) (by omega)
      rw [hsum_eq] at h
      exact h
    rw [hsplit_u]
    sep_frame

/-! ## 4. Unified V4 `calloc` Entry Driver (Blocks 0–2) & Post-`malloc` Helpers (Blocks 3, 12, 13) -/

/-- Helper discharging non-singleton return lists for `abi1ToV4Spec`. -/
theorem abi1ToV4Spec_post_other (s : AbiSpec) (args rets : List Val)
    (hne : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) :
    (abi1ToV4Spec s).post args rets ⊢ ⌜False⌝ := by
  dsimp only [abi1ToV4Spec]
  split
  · next rv => exact absurd rfl (hne rv)
  · exact Entails.rfl

/-- Steps Blocks 3 → 12 → 4 → 15 of `calloc_l2` when `__malloc_replaced = 0#32`,
    `__malloc_allzerop(ptr)` returns `0#64`, and the buffer is uninitialized (`ptsToUninit ptr total`). -/
theorem calloc_after_malloc_zero_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {pl : LinkPlacement} {ptr : BitVec 64} {total : Nat}
    {R_mid F_az R_out : SepProp} {azSpec : V4CallSpec SepProp}
    (hRepAddr : envCtx.symAddr 1 = pl.atomAddr malloc_replacedAtom.id)
    (hAz : envCtx.calls 3 1 azSpec)
    (hMs : envCtx.calls 2 2 memsetFlexV4Spec)
    (h1 : 1 ≤ total) (hlt64 : total < 2 ^ 64)
    (hptr_nz : ptr ≠ 0#64) (hptr_64 : ptr.toNat + total ≤ 2 ^ 64)
    (hAzPre : (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
      (azSpec.pre [.int .w64 ptr] ∗ F_az))
    (hAzPost : ∀ rv : BitVec 64,
      (azSpec.post [.int .w64 ptr] [.int .w64 rv] ∗ F_az) ⊢ (⌜rv = 0#64⌝ ∗ R_out))
    (hAzOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      azSpec.post [.int .w64 ptr] rets ⊢ ⌜False⌝)
    (hTail : (ptsTo ptr .full (List.replicate total 0#8) ∗ R_out) ⊢ tailPost [.int .w64 ptr]) :
    (ptsToUninit ptr total ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
        3 [.int .w64 ptr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 total)] := by
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans
    (Q := ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ (ptsToUninit ptr total ∗ R_mid))
    (by sep_perm) ?_
  refine wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id) (by
    change ((envCtx.symAddr 1 &&& 0xfffffffffffff000#64) +
      (envCtx.symAddr 1 &&& 0xfff#64)) = _
    rw [hRepAddr, bv64_page_add_lo12_c]) ?_
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  refine Entails.trans ?_
    (wpOps_cons_call_1_erased
      (P := ptsToUninit ptr total ∗ F_az)
      (QPost := fun rv => azSpec.post [.int .w64 ptr] [.int .w64 rv])
      hAz
      (fun _ => by
        simp only [envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact Entails.rfl)
      (by
        simp only [envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact hAzOther)
      fun rv => ?_)
  · refine Entails.trans
      (Q := (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ∗ ptsToUninit ptr total)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hAzPre) ?_
    simp only [envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    sep_perm
  refine Entails.trans
    (Q := (azSpec.post [.int .w64 ptr] [.int .w64 rv] ∗ F_az) ∗ ptsToUninit ptr total)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (hAzPost rv)) ?_
  refine Entails.trans (Q := ⌜rv = 0#64⌝ ∗ (ptsToUninit ptr total ∗ R_out)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hrv => ?_
  rw [hrv]
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.truncate, BitVec.setWidth_zero, beq_self_eq_true, ↓reduceIte]
  exact calloc_clear_v4 hMs h1 hlt64 hptr_nz hptr_64 hTail

/-- Steps Blocks 3 → 12 → 13 of `calloc_l2` when `__malloc_replaced = 0#32` and
    `__malloc_allzerop(ptr)` returns `1#64` (fast return without calling `memset`). -/
theorem calloc_after_malloc_one_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {pl : LinkPlacement} {ptr : BitVec 64} {total : Nat}
    {Buf R_mid F_az R_out : SepProp} {azSpec : V4CallSpec SepProp}
    (hRepAddr : envCtx.symAddr 1 = pl.atomAddr malloc_replacedAtom.id)
    (hAz : envCtx.calls 3 1 azSpec)
    (hAzPre : (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
      (azSpec.pre [.int .w64 ptr] ∗ F_az))
    (hAzPost : ∀ rv : BitVec 64,
      (azSpec.post [.int .w64 ptr] [.int .w64 rv] ∗ F_az) ⊢ (⌜rv = 1#64⌝ ∗ R_out))
    (hAzOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      azSpec.post [.int .w64 ptr] rets ⊢ ⌜False⌝)
    (hRet : (Buf ∗ R_out) ⊢ post [.int .w64 ptr]) :
    (Buf ∗ ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
        3 [.int .w64 ptr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 total)] := by
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans
    (Q := ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ (Buf ∗ R_mid))
    (by sep_perm) ?_
  refine wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id) (by
    change ((envCtx.symAddr 1 &&& 0xfffffffffffff000#64) +
      (envCtx.symAddr 1 &&& 0xfff#64)) = _
    rw [hRepAddr, bv64_page_add_lo12_c]) ?_
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  refine Entails.trans ?_
    (wpOps_cons_call_1_erased
      (P := Buf ∗ F_az)
      (QPost := fun rv => azSpec.post [.int .w64 ptr] [.int .w64 rv])
      hAz
      (fun _ => by
        simp only [envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact Entails.rfl)
      (by
        simp only [envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact hAzOther)
      fun rv => ?_)
  · refine Entails.trans
      (Q := (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ∗ Buf)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hAzPre) ?_
    simp only [envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    sep_perm
  refine Entails.trans
    (Q := (azSpec.post [.int .w64 ptr] [.int .w64 rv] ∗ F_az) ∗ Buf)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (hAzPost rv)) ?_
  refine Entails.trans (Q := ⌜rv = 1#64⌝ ∗ (Buf ∗ R_out)) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hrv => ?_
  rw [hrv]
  wp_erased_pure
  wp_erased_term
  have h1ne0 : ((1#64 : BitVec 64).truncate 32 == 0#32) = false := by decide
  rw [h1ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
  -- Block 13: `ret [0 ||| ptr]`:
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  simp only [BitVec.zero_or]
  exact hRet

/-- Steps Blocks 3 → 12 → (4/15 if `rv = 0#64`, or 13 if `rv = 1#64`) of `calloc_l2` when
    `__malloc_allzerop(ptr)` may return either `0#64` or `1#64` (used by `SlabPoolLive` where
    uninit ownership suffices on both branches). -/
theorem calloc_after_malloc_either_v4 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {post tailPost : List Val → SepProp}
    {pl : LinkPlacement} {ptr : BitVec 64} {total : Nat}
    {R_mid F_az R_out : SepProp} {azSpec : V4CallSpec SepProp}
    (hRepAddr : envCtx.symAddr 1 = pl.atomAddr malloc_replacedAtom.id)
    (hAz : envCtx.calls 3 1 azSpec)
    (hMs : envCtx.calls 2 2 memsetFlexV4Spec)
    (h1 : 1 ≤ total) (hlt64 : total < 2 ^ 64)
    (hptr_nz : ptr ≠ 0#64) (hptr_64 : ptr.toNat + total ≤ 2 ^ 64)
    (hAzPre : (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
      (azSpec.pre [.int .w64 ptr] ∗ F_az))
    (hAzPost : ∀ rv : BitVec 64,
      (azSpec.post [.int .w64 ptr] [.int .w64 rv] ∗ F_az) ⊢
        (⌜rv = 0#64 ∨ rv = 1#64⌝ ∗ R_out))
    (hAzOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      azSpec.post [.int .w64 ptr] rets ⊢ ⌜False⌝)
    (hZero : (ptsTo ptr .full (List.replicate total 0#8) ∗ R_out) ⊢ tailPost [.int .w64 ptr])
    (hOne : (ptsToUninit ptr total ∗ R_out) ⊢ post [.int .w64 ptr]) :
    (ptsToUninit ptr total ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg calloc_l2 ab post tailPost onExit
        3 [.int .w64 ptr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 total)] := by
  wp_erased_enter_l2
  wp_erased_pure
  refine Entails.trans
    (Q := ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ (ptsToUninit ptr total ∗ R_mid))
    (by sep_perm) ?_
  refine wpOps_load_u32_erased (addr := pl.atomAddr malloc_replacedAtom.id) (by
    change ((envCtx.symAddr 1 &&& 0xfffffffffffff000#64) +
      (envCtx.symAddr 1 &&& 0xfff#64)) = _
    rw [hRepAddr, bv64_page_add_lo12_c]) ?_
  wp_erased_pure
  wp_erased_term
  simp only [beq_self_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  refine Entails.trans ?_
    (wpOps_cons_call_1_erased
      (P := ptsToUninit ptr total ∗ F_az)
      (QPost := fun rv => azSpec.post [.int .w64 ptr] [.int .w64 rv])
      hAz
      (fun _ => by
        simp only [envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact Entails.rfl)
      (by
        simp only [envGetList, List.map, envGet, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
        exact hAzOther)
      fun rv => ?_)
  · refine Entails.trans
      (Q := (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ R_mid) ∗ ptsToUninit ptr total)
      (by sep_perm) ?_
    refine Entails.trans (sepConj_mono_left _ hAzPre) ?_
    simp only [envGetList, List.map, envGet, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD]
    sep_perm
  refine Entails.trans
    (Q := (azSpec.post [.int .w64 ptr] [.int .w64 rv] ∗ F_az) ∗ ptsToUninit ptr total)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (hAzPost rv)) ?_
  refine Entails.trans (Q := ⌜rv = 0#64 ∨ rv = 1#64⌝ ∗ (ptsToUninit ptr total ∗ R_out))
    (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hrv => ?_
  rcases hrv with rfl | rfl
  · wp_erased_pure
    wp_erased_term
    simp only [BitVec.truncate, BitVec.setWidth_zero, beq_self_eq_true, ↓reduceIte]
    exact calloc_clear_v4 hMs h1 hlt64 hptr_nz hptr_64 hZero
  · wp_erased_pure
    wp_erased_term
    have h1ne0 : ((1#64 : BitVec 64).truncate 32 == 0#32) = false := by decide
    rw [h1ne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2
    wp_erased_pure
    wp_erased_term
    simp only [BitVec.zero_or]
    exact hOne

/-- Framed ProofLib V4 entry driver for `callocAtom` (Blocks 0 → 1 → 2 → `malloc` → Block 3),
    preserving an arbitrary caller frame `F_m rb0` across the `malloc` call. -/
theorem calloc_v4_driver_framed {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hrep_sym : pl.symAddr "__malloc_replaced" = pl.atomAddr malloc_replacedAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (abiSpec : AbiSpec)
    (hStack : 4928 ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPostExt : ∀ rb rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → abiSpec.post rb rb1 ⊢ abiSpec.post rb rb2)
    (mSpec : V4CallSpec SepProp)
    (hCallMalloc : ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 4880 .sysv) mSpec))
    (hMallocOther : ∀ (total : BitVec 64) (rets : List Val),
      (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) → mSpec.post [.int .w64 total] rets ⊢ ⌜False⌝)
    (azCalls : V4CallSpec SepProp → Prop)
    (hCallAllzerop : ∀ spec : V4CallSpec SepProp, azCalls spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__malloc_allzerop")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))
    (msCalls : V4CallSpec SepProp → Prop)
    (hCallMemset : ∀ spec : V4CallSpec SepProp, msCalls spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (F_m : MachineRegs → SepProp)
    (hPreToMalloc : ∀ rb0 : MachineRegs,
      abiSpec.pre rb0 ⊢
        ⌜1 ≤ rb0.x0.toNat * rb0.x1.toNat ∧ rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64⌝ ∗
        mSpec.pre [.int .w64 (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat))] ∗ F_m rb0)
    (hAfterMalloc :
      let envCtx : Arm64EnvCtx :=
        { symAddr := fun sym => if sym == 1 then pl.atomAddr malloc_replacedAtom.id else 0#64
          calls := fun sym cc spec =>
            (sym = 0 ∧ cc = 1 ∧ spec = mSpec) ∨
            (sym = 3 ∧ cc = 1 ∧ azCalls spec) ∨
            (sym = 2 ∧ cc = 2 ∧ msCalls spec)
          callsInd := fun _ _ _ => False
          callConvs := calloc_ccTable }
      let postV4 : MachineRegs → List Val → SepProp := fun rb0 rets =>
        match rets with
        | [.int .w64 rv] => abiSpec.post rb0 { ({} : MachineRegs) with x0 := rv }
        | _ => ⌜False⌝
      ∀ (tp : BitVec 64) (rb0 : MachineRegs) (ab : AllocaId → BitVec 64) (ptr : BitVec 64),
        let total := rb0.x0.toNat * rb0.x1.toNat
        1 ≤ total → total < 2 ^ 64 →
        (mSpec.post [.int .w64 (BitVec.ofNat 64 total)] [.int .w64 ptr] ∗ F_m rb0) ⊢
          ⌜ptr ≠ 0#64⌝ ∗
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } calloc_l2 ab
            (fun rets => |==> (emp ∗ postV4 rb0 rets))
            (fun rets => |==> (emp ∗ postV4 rb0 rets))
            (fun out _ => onExit out)
            3 [.int .w64 ptr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 total)]) :
    AbiCallOk onExit (pl.atomAddr callocAtom.id) ctx abiSpec := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym => if sym == 1 then pl.atomAddr malloc_replacedAtom.id else 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = 1 ∧ spec = mSpec) ∨
        (sym = 3 ∧ cc = 1 ∧ azCalls spec) ∨
        (sym = 2 ∧ cc = 2 ∧ msCalls spec)
      callsInd := fun _ _ _ => False
      callConvs := calloc_ccTable }
  let postV4 : MachineRegs → List Val → SepProp := fun rb0 rets =>
    match rets with
    | [.int .w64 rv] => abiSpec.post rb0 { ({} : MachineRegs) with x0 := rv }
    | _ => ⌜False⌝
  have hLower := calloc_lower_l2 pl ctx envCtx hcode
    hven_malloc hven_memset1 hven_allzerop hven_memset2
    (by dsimp only [envCtx]; rw [hrep_sym]; rfl)
    (fun spec h => by
      dsimp only [envCtx] at h
      rcases h with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩
      · exact hCallMalloc
      · cases h0
      · cases h0)
    (fun spec h => by
      dsimp only [envCtx] at h
      rcases h with ⟨h0, _, _⟩ | ⟨_, _, haz⟩ | ⟨h0, _, _⟩
      · cases h0
      · exact ⟨hndef_allzerop, hCallAllzerop spec haz⟩
      · cases h0)
    (fun spec h => by
      dsimp only [envCtx] at h
      rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, hms⟩
      · cases h0
      · cases h0
      · exact hCallMemset spec hms)
  let _ := hPreSplit
  refine abiCallOk_of_v4_noTpidrWith_rb (post := postV4) hStack
    (fun rb rb' _hcs => by
      change abiSpec.post rb { ({} : MachineRegs) with x0 := rb'.x0 } ⊢ abiSpec.post rb rb'
      exact hPostExt rb _ rb' rfl)
    hLower
    fun rb0 ab _hab => ?_
  change (abiSpec.pre rb0 ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } calloc_l2 ab
      (fun rets => |==> (emp ∗ postV4 rb0 rets))
      (fun rets => |==> (emp ∗ postV4 rb0 rets))
      (fun out _ => onExit out)
      0 [.int .w64 rb0.x0, .int .w64 rb0.x1]
  rw [sepConj_emp]
  let total := rb0.x0.toNat * rb0.x1.toNat
  refine Entails.trans (hPreToMalloc rb0) (pure_sepConj_elim_left fun ⟨h1, hlt64⟩ => ?_)
  have hx1_ne0 : (rb0.x1 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0; rw [h0] at h1; simp at h1
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  wp_erased_enter_l2
  wp_erased_pure
  wp_erased_term
  have hmulh : evalBinOp BinOp.mulhU W.w64 rb0.x0 rb0.x1 = 0#64 := by
    dsimp only [evalBinOp]
    rw [Nat.div_eq_of_lt hlt64]
  rw [hmulh]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2
  wp_erased_pure
  have hmul_raw : rb0.x1 * rb0.x0 = BitVec.ofNat 64 total := mul_comm_ofNat_of_lt hlt64
  simp only [BitVec.zero_or, hmul_raw]
  have hCallM : envCtx.calls 0 1 mSpec := Or.inl ⟨rfl, rfl, rfl⟩
  refine Entails.trans ?_
    (wpOps_cons_call_1_erased (P := F_m rb0) (spec := mSpec)
      (QPost := fun ptr => mSpec.post [.int .w64 (BitVec.ofNat 64 total)] [.int .w64 ptr])
      hCallM ?_ ?_ fun ptr => ?_)
  · exact Entails.rfl
  · intro _; exact Entails.rfl
  · exact hMallocOther (BitVec.ofNat 64 total)
  refine Entails.trans (hAfterMalloc 0#64 rb0 ab ptr h1 hlt64) ?_
  refine pure_sepConj_elim_left fun hptr_nz => ?_
  wp_erased_pure
  wp_erased_term
  have hptr_eq0 : (ptr == 0#64) = false := beq_eq_false_iff_ne.mpr hptr_nz
  simp only [BitVec.zero_or, hptr_eq0, Bool.false_eq_true, ↓reduceIte]
  exact Entails.rfl

/-- Unified ProofLib V4 entry driver for `callocAtom` (Blocks 0 → 1 → 2 → `malloc` → Block 3). -/
theorem calloc_v4_driver {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (hcode : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hrep_sym : pl.symAddr "__malloc_replaced" = pl.atomAddr malloc_replacedAtom.id)
    (hndef_allzerop : pl.undefWeak "__malloc_allzerop" = false)
    (hven_malloc : pl.veneerAt callocAtom.id 0x20 = none)
    (hven_memset1 : pl.veneerAt callocAtom.id 0x58 = none)
    (hven_allzerop : pl.veneerAt callocAtom.id 0xac = none)
    (hven_memset2 : pl.veneerAt callocAtom.id 0xdc = none)
    (abiSpec : AbiSpec)
    (hStack : 4928 ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPostExt : ∀ rb rb1 rb2 : MachineRegs, rb1.x0 = rb2.x0 → abiSpec.post rb rb1 ⊢ abiSpec.post rb rb2)
    (mSpec : V4CallSpec SepProp)
    (hCallMalloc : ctx ⊢ FnSpecAt onExit (pl.symAddr "malloc")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 4880 .sysv) mSpec))
    (hMallocOther : ∀ (total : BitVec 64) (rets : List Val),
      (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) → mSpec.post [.int .w64 total] rets ⊢ ⌜False⌝)
    (azCalls : V4CallSpec SepProp → Prop)
    (hCallAllzerop : ∀ spec : V4CallSpec SepProp, azCalls spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__malloc_allzerop")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) spec))
    (msCalls : V4CallSpec SepProp → Prop)
    (hCallMemset : ∀ spec : V4CallSpec SepProp, msCalls spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "memset")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hPreToMalloc : ∀ rb0 : MachineRegs,
      abiSpec.pre rb0 ⊢
        ⌜1 ≤ rb0.x0.toNat * rb0.x1.toNat ∧ rb0.x0.toNat * rb0.x1.toNat < 2 ^ 64⌝ ∗
        mSpec.pre [.int .w64 (BitVec.ofNat 64 (rb0.x0.toNat * rb0.x1.toNat))])
    (hAfterMalloc :
      let envCtx : Arm64EnvCtx :=
        { symAddr := fun sym => if sym == 1 then pl.atomAddr malloc_replacedAtom.id else 0#64
          calls := fun sym cc spec =>
            (sym = 0 ∧ cc = 1 ∧ spec = mSpec) ∨
            (sym = 3 ∧ cc = 1 ∧ azCalls spec) ∨
            (sym = 2 ∧ cc = 2 ∧ msCalls spec)
          callsInd := fun _ _ _ => False
          callConvs := calloc_ccTable }
      let postV4 : MachineRegs → List Val → SepProp := fun rb0 rets =>
        match rets with
        | [.int .w64 rv] => abiSpec.post rb0 { ({} : MachineRegs) with x0 := rv }
        | _ => ⌜False⌝
      ∀ (tp : BitVec 64) (rb0 : MachineRegs) (ab : AllocaId → BitVec 64) (ptr : BitVec 64),
        let total := rb0.x0.toNat * rb0.x1.toNat
        1 ≤ total → total < 2 ^ 64 →
        mSpec.post [.int .w64 (BitVec.ofNat 64 total)] [.int .w64 ptr] ⊢
          ⌜ptr ≠ 0#64⌝ ∗
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } calloc_l2 ab
            (fun rets => |==> (emp ∗ postV4 rb0 rets))
            (fun rets => |==> (emp ∗ postV4 rb0 rets))
            (fun out _ => onExit out)
            3 [.int .w64 ptr, .int .w64 ptr, .int .w64 (BitVec.ofNat 64 total)]) :
    AbiCallOk onExit (pl.atomAddr callocAtom.id) ctx abiSpec :=
  calloc_v4_driver_framed hcode hrep_sym hndef_allzerop
    hven_malloc hven_memset1 hven_allzerop hven_memset2
    abiSpec hStack hPreSplit hPostExt mSpec hCallMalloc hMallocOther
    azCalls hCallAllzerop msCalls hCallMemset (fun _ => emp)
    (fun rb0 => by
      refine Entails.trans (hPreToMalloc rb0) (sepConj_mono_right _ ?_)
      rw [sepConj_emp]; exact Entails.rfl)
    (fun tp rb0 ab ptr h1 hlt64 => by
      rw [sepConj_emp]; exact hAfterMalloc tp rb0 ab ptr h1 hlt64)

end

end VerifiedLibraries.Mallocng
