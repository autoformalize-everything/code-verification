/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Deps
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocMetaPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv
public import VerifiedLibraries.Mallocng.Proofs.V4.AllocMetaV4
public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import ProofLib.Arm64.V4.Upper

import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Arm64.V4.Arm64ErasedSteps
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics

/-!
# Open-State Specification & ProofLib V4 Fast Paths of `__malloc_alloc_meta` (`AllocMetaFast`)

Defines `allocMetaSpecAt`/`allocMetaSpec`, `allocMetaStateSepAt`/`allocMetaStateSep`, shared
`__malloc_context` framing helpers, the V4 environment `allocMetaEnvCtx`, and V4 WP proofs for:
1. Block 31 (`0x278`): epilogue (`stp xzr, xzr, [m]; ret m`) & 8B alloca reclamation,
2. Block 30 (`0x26c`): shared `avail_meta` tail store,
3. Block 29 (`0x264`): `avail_meta` fast carve,
4. Blocks 2, 3, 4, 12 (`0x28 .. 0x58`, `0xdc`): `free_meta_head` circular-ring pop.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4

/-! ## 1. Open-State Specification (`allocMetaSpecAt`, `allocMetaSpec`) & Shared Helpers -/

/-- Postcondition relation between pre-state `st` and post-state `st'` of `__malloc_alloc_meta`,
    together with the freshly carved `40`-byte `struct meta` slot `m`. -/
abbrev AllocMetaPostPure := Pure.AllocMetaPostPure

theorem AllocMetaPostPure_allocTable_eq {st st' : Pure.MallocngState} {m : BitVec 64}
    (h : AllocMetaPostPure st st' m) :
    st'.allocTable = st.allocTable := by
  funext aid
  unfold Pure.MallocngState.allocTable
  rw [h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1]

/-- Granularity-parameterized spatial core of `MallocngState` touched by `__malloc_alloc_meta`. -/
@[expose] def allocMetaStateSepAt (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem physBudget ∗
  vaSlotsAt vg slotsBudget

/-- Spatial core of `MallocngState` touched by `__malloc_alloc_meta` (excluding `ghostNatMapAuth`,
    `malloc_lock`, `malloc_replaced`, and live `groupSep`s, which frame out untouched!). -/
@[expose] def allocMetaStateSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem physBudget ∗
  vaSlots slotsBudget

@[simp] theorem allocMetaStateSepAt_gib64 : allocMetaStateSepAt .gib64 = allocMetaStateSep := by
  funext pl st pb sb; unfold allocMetaStateSepAt allocMetaStateSep; simp [vaSlotsAt_gib64]

theorem maxHeapPhysInit_le_max (vg : VaGranularity) :
    maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by
  cases vg <;> decide

/-- Exact Fast-vs-Slow step outcome of `__malloc_alloc_meta`. -/
@[expose] def AllocMetaStepOutcome (fastOnly : Bool) (st st' : Pure.MallocngState)
    (physB slotsB physB' slotsB' : Nat) : Prop :=
  ((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
    st'.metaAreas.length = st.metaAreas.length ∧
    st'.freeMetaRing.length + st'.availMetaCount + 1 = st.freeMetaRing.length + st.availMetaCount ∧
    physB' = physB ∧
    slotsB' = slotsB) ∨
  (fastOnly = false ∧
    st'.metaAreas.length = st.metaAreas.length + 1 ∧
    st'.freeMetaRing = st.freeMetaRing ∧
    st'.availMetaCount = 100 ∧
    physB - 4096 ≤ physB' ∧
    physB' ≤ physB ∧
    slotsB - 2 ≤ slotsB' ∧
    slotsB' ≤ slotsB ∧
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    4096 + physB' = physB)

theorem AllocMetaPostPure_poolStructInvWithInFlight {st st' : Pure.MallocngState}
    {m : BitVec 64} {k : Nat}
    (hp : Pure.PoolStructInvWithInFlight st k)
    (ham : AllocMetaPostPure st st' m)
    (hstep :
      (st'.metaAreas.length = st.metaAreas.length ∧
        st'.freeMetaRing.length + st'.availMetaCount + 1 =
          st.freeMetaRing.length + st.availMetaCount) ∨
      (st.availMetaCount = 0 ∧
        st'.metaAreas.length = st.metaAreas.length + 1 ∧
        st'.freeMetaRing.length = st.freeMetaRing.length ∧
        st'.availMetaCount = 100)) :
    Pure.PoolStructInvWithInFlight st' (k + 1) ∧
    Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
    Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
    (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) := by
  have hgrps : st'.groups = st.groups := ham.2.2.1
  have hrings : st'.activeRings = st.activeRings := ham.2.2.2.1
  have husg : st'.usageByClass = st.usageByClass := ham.2.2.2.2.1
  have hlen_g : st'.groups.length = st.groups.length := congrArg List.length hgrps
  have hp' : Pure.PoolStructInvWithInFlight st' (k + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro sc hsc; rw [husg, hgrps]; exact hp.usage_sum sc hsc
    · intro g hg hall; rw [hgrps] at hg; rw [hrings, hgrps]; exact hp.all_free_ring g hg hall
    · intro g hg hmp0; rw [hgrps] at hg; exact hp.nested_sc_bound g hg hmp0
    · have hms := hp.meta_supply
      rcases hstep with ⟨hma, hfm⟩ | ⟨hav0, hma, hfm, hav'⟩ <;> omega
    · intro g hg pg hpg idx hpar; rw [hgrps] at hg hpg; exact hp.nested_gid_lt g hg pg hpg idx hpar
  refine ⟨hp', ?_, ?_, ?_⟩
  · unfold Pure.slottedUserAllocCount; rw [hgrps]
  · unfold Pure.mmap63UserAllocCount; rw [hgrps]
  · intro gidLo; unfold Pure.slottedUserAllocCountAfter; rw [hgrps]

/-- Granularity-parameterized open-state `AbiSpec` for `__malloc_alloc_meta(void)`. -/
@[expose] def allocMetaSpecAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := 144
  pre := fun _rb =>
    (match fastOnly with
     | false =>
       ⌜Pure.MallocngStateInv st ∧
         16384 ≤ physBudget ∧
         4 ≤ slotsBudget ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg ∧
         metaShiftGuardAt vg st 0⌝
     | true =>
       ⌜Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ maxHeapPhysInit vg⌝) ∗
    allocMetaStateSepAt vg pl st physBudget slotsBudget
  post := fun _rb rb' =>
    let m := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (physBudget' slotsBudget' : Nat),
      ⌜AllocMetaPostPure st st' m ∧
        physBudget - 4096 ≤ physBudget' ∧
        physBudget' ≤ physBudget ∧
        slotsBudget - 2 ≤ slotsBudget' ∧
        slotsBudget' ≤ slotsBudget ∧
        4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ maxHeapPhysInit vg⌝ ∗
      ⌜AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget'⌝ ∗
      ptsToU64 m .full 0#64 ∗
      ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget'

abbrev allocMetaFastSpecAt (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : AbiSpec :=
  allocMetaSpecAt vg pl st physBudget slotsBudget true

#derive_abi_frames allocMetaSpecAt

/-- Open-state `AbiSpec` for `__malloc_alloc_meta(void)` (`stackNeed := 144`). -/
@[expose] def allocMetaSpec (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastOnly : Bool := false) : AbiSpec where
  stackNeed := 144
  pre := fun _rb =>
    (match fastOnly with
     | false =>
       ⌜Pure.MallocngStateInv st ∧
         16384 ≤ physBudget ∧
         4 ≤ slotsBudget ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝
     | true =>
       ⌜Pure.MallocngStateInv st ∧
         (st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
         4096 * st.metaAreas.length +
           (st.groups.map Pure.GroupDesc.physBytes).sum +
           physBudget ≤ Pure.MAX_HEAP_PHYS_INIT⌝) ∗
    allocMetaStateSep pl st physBudget slotsBudget
  post := fun _rb rb' =>
    let m := rb'.x0
    ∃ₛ (st' : Pure.MallocngState) (physBudget' slotsBudget' : Nat),
      ⌜AllocMetaPostPure st st' m ∧
        physBudget - 4096 ≤ physBudget' ∧
        physBudget' ≤ physBudget ∧
        slotsBudget - 2 ≤ slotsBudget' ∧
        slotsBudget' ≤ slotsBudget ∧
        4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget' ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
      ⌜AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget'⌝ ∗
      ptsToU64 m .full 0#64 ∗
      ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSep pl st' physBudget' slotsBudget'

@[simp] theorem allocMetaSpecAt_gib64 (pl : LinkPlacement) (st : Pure.MallocngState)
    (pb sb : Nat) (fo : Bool) :
    allocMetaSpecAt .gib64 pl st pb sb fo = allocMetaSpec pl st pb sb fo := by
  unfold allocMetaSpecAt allocMetaSpec; simp [allocMetaStateSepAt_gib64]

abbrev allocMetaFastSpec (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : AbiSpec :=
  allocMetaSpec pl st physBudget slotsBudget true

#derive_abi_frames allocMetaSpec

/-- Full eta-expanded `MachineRegs` (retained for downstream `Mallocng` callers). -/
@[expose] def etaRegs (rb : MachineRegs) : MachineRegs :=
  MachineRegs.mk
    rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
    rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15
    rb.x16 rb.x17 rb.x18 rb.x19 rb.x20 rb.x21 rb.x22 rb.x23
    rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 rb.x30
    rb.sp rb.pstate rb.fpsr
    (SimdRegs.mk
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5 rb.simd.v6 rb.simd.v7
      rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12 rb.simd.v13 rb.simd.v14 rb.simd.v15
      rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19 rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23
      rb.simd.v24 rb.simd.v25 rb.simd.v26 rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)

theorem etaRegs_eq (rb : MachineRegs) : rb = etaRegs rb := by
  unfold etaRegs
  rw [← AtomSep.SimdRegs.eta_eq rb.simd, ← AtomSep.MachineRegs.eta_eq rb]

theorem sp_sub80_aligned16 {sp0 : BitVec 64}
    (h16 : sp0.toNat % 16 = 0) (hbound : 0x50 ≤ sp0.toNat) :
    (sp0 - 0x50#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hbound))]
  change (sp0.toNat - 80) % 16 = 0
  omega

/-- Bundles the array/byte elements of `mallocCtxSep` (`+0x50 .. +0x397`) untouched by
    `__malloc_alloc_meta`. -/
def mallocCtxArraysSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
    (activeHeadMetaAddr st sc)) (List.range 48) ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
    (st.usageByClass.getD sc 0#64)) (List.range 48) ∗
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
    [st.unmapSeq.getD i 0#8]) (List.range 32) ∗
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
    [st.bounces.getD i 0#8]) (List.range 32) ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8)

theorem mallocCtxSep_eq_arrays (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    mallocCtxSep ctxAddr st =
      (ptsToU64 ctxAddr .full st.secret ∗
        ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
        ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
        ptsTo (ctxAddr + 0x18#64) .full
          (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
        ptsTo (ctxAddr + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
        ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
        ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
        ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
        mallocCtxArraysSep ctxAddr st ∗
        ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk) := by
  unfold mallocCtxSep mallocCtxArraysSep
  simp only [sepConj_assoc]

theorem mallocCtxArraysSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (hg : st'.groups = st.groups)
    (ha : st'.activeRings = st.activeRings)
    (hu : st'.usageByClass = st.usageByClass)
    (hunm : st'.unmapSeq = st.unmapSeq)
    (hb : st'.bounces = st.bounces)
    (hseq : st'.seq = st.seq) :
    mallocCtxArraysSep ctxAddr st' = mallocCtxArraysSep ctxAddr st := by
  unfold mallocCtxArraysSep
  have hact : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr st' sc)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr st sc)) := by
    funext sc; unfold activeHeadMetaAddr; rw [ha, hg]
  rw [hact, hu, hunm, hb, hseq]

attribute [irreducible] mallocCtxArraysSep

@[simp] theorem add_pageOf_lo12Of (x : BitVec 64) :
    Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x :=
  AtomSep.Pure.pageOf_add_lo12Of x

theorem bv64_page_add_lo12 (x : BitVec 64) :
    (x &&& 0xfffffffffffff000#64) + (x &&& 0x0000000000000fff#64) = x := by
  exact AtomSep.Pure.pageOf_add_lo12Of x

theorem ctxAddr_off_toNat {ctxAddr : BitVec 64} (off : Nat)
    (hbnd : ctxAddr.toNat + 928 ≤ USER_VA_LIMIT) (hoff : off ≤ 928) :
    (ctxAddr + BitVec.ofNat 64 off).toNat = ctxAddr.toNat + off := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : ctxAddr.toNat + off < 2 ^ 64)]

theorem ctxAddr_off_align8 {ctxAddr : BitVec 64} (off : Nat)
    (hal : ctxAddr.toNat % 8 = 0) (hbnd : ctxAddr.toNat + 928 ≤ USER_VA_LIMIT)
    (hoff : off ≤ 928) (hal_off : off % 8 = 0) :
    (ctxAddr + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [ctxAddr_off_toNat off hbnd hoff]; omega

theorem ctxAddr_off_bound {ctxAddr : BitVec 64} (off sz : Nat)
    (hbnd : ctxAddr.toNat + 928 ≤ USER_VA_LIMIT) (hoff : off + sz ≤ 928) :
    (ctxAddr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [ctxAddr_off_toNat off hbnd (by omega)]; omega

theorem ptsTo_pair64_split (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  have hl1 : (leBytes64 a).length = 8 := length_leBytes64 a
  have hl2 : (leBytes64 b).length = 8 := length_leBytes64 b
  rw [ptsTo_append (by rw [hl1, hl2]; decide), hl1]
  rfl

theorem ptsTo_pair64_split_off (base off a b : BitVec 64) :
    ptsTo (base + off) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (base + off) .full a ∗ ptsToU64 (base + (off + 8#64)) .full b) := by
  rw [ptsTo_pair64_split, BitVec.add_assoc]

/-! ## 2. ProofLib V4 Environment & Lowering for `__malloc_alloc_meta` -/

/-- Lift a 1-return (`x0`) V1 `AbiSpec` into a V4 `V4CallSpec` whose postcondition restricts
    return lists to `[.int .w64 rv]`, making `wpOps_call_erased_1` discharge in one line. -/
@[expose] def ofAbiSpec1 (ccId : CallConvId) (cc : CallConv Arm64Loc) (abi : AbiSpec) :
    V4CallSpec SepProp where
  cc := ccId
  pre := fun args => abi.pre (writeCallConvLocs {} cc.argLocs args)
  post := fun args rets =>
    match rets with
    | [.int .w64 rv] => abi.post (writeCallConvLocs {} cc.argLocs args) { ({} : MachineRegs) with x0 := rv }
    | _ => ⌜False⌝

theorem ofAbiSpec1_postOther {ccId : CallConvId} {cc : CallConv Arm64Loc} {abi : AbiSpec}
    {args : List Val} :
    ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      (ofAbiSpec1 ccId cc abi).post args rets ⊢ ⌜False⌝ := by
  intro rets hne
  unfold ofAbiSpec1; dsimp only
  cases rets with
  | nil => exact Entails.refl _
  | cons r rs =>
    cases rs with
    | nil =>
      cases r with
      | int w v =>
        cases w with
        | w64 => exact False.elim (hne v rfl)
        | w8 | w16 | w32 => exact Entails.refl _
      | v128 _ | bool _ => exact Entails.refl _
    | cons _ _ =>
      cases r with
      | int w _ => cases w <;> exact Entails.refl _
      | _ => exact Entails.refl _

/-- V4 execution environment for `malloc_alloc_metaAtom`:
    - `sym 10` = `pl.atomAddr malloc_contextAtomId`
    - `sym 11` = `pl.symAddr "__libc"`
    - `sym 0` (`memcpy`, `ccId3_1`): `memcpySpec`
    - `sym 1` (`__mmap`, `ccId6_1`): `mmapAnonProtNoneSpecAt vg` and `mmapFixedProtNoneSpec`
    - `sym 2` (`mprotect`, `ccId3_1`): `mprotectProtNoneToUninitSpec`. -/
@[expose] def allocMetaEnvCtx (vg : VaGranularity) (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr
    | 10 => pl.atomAddr malloc_contextAtomId
    | 11 => pl.symAddr "__libc"
    | _ => 0#64
  calls sym ccId spec :=
    (sym = 0 ∧ ccId = ccId3_1 ∧
      ∃ (dq : Dfrac) (dstBs srcBs : List (BitVec 8)),
        spec = ofAbiSpec1 ccId3_1 cc3_1 (memcpySpec dq dstBs srcBs)) ∨
    (sym = 1 ∧ ccId = ccId6_1 ∧
      (spec = ofAbiSpec1 ccId6_1 cc6_1 (mmapAnonProtNoneSpecAt vg) ∨
       (vg = .gib64 ∧ ∃ extraSlots : Nat,
         spec = ofAbiSpec1 ccId6_1 cc6_1 (mmapAnonProtNoneFlexSpec extraSlots)) ∨
       ∃ (P : SepProp) (refund : Nat),
         spec = ofAbiSpec1 ccId6_1 cc6_1 (mmapFixedProtNoneSpec P refund))) ∨
    (sym = 2 ∧ ccId = ccId3_1 ∧
      ∃ (dqLibc : Dfrac),
        spec = ofAbiSpec1 ccId3_1 cc3_1
          (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc))
  callsInd _ _ _ := False

@[simp] theorem allocMetaEnvCtx_sym10 (vg : VaGranularity) (pl : LinkPlacement) :
    (allocMetaEnvCtx vg pl).symAddr 10 = pl.atomAddr malloc_contextAtomId := rfl

@[simp] theorem allocMetaEnvCtx_sym11 (vg : VaGranularity) (pl : LinkPlacement) :
    (allocMetaEnvCtx vg pl).symAddr 11 = pl.symAddr "__libc" := rfl

@[simp] theorem arm64V4Arch_symAddr_allocMeta10 (vg : VaGranularity) (pl : LinkPlacement) :
    arm64V4Arch.symAddr (allocMetaEnvCtx vg pl) 10 = pl.atomAddr malloc_contextAtomId := rfl

@[simp] theorem arm64V4Arch_symAddr_allocMeta11 (vg : VaGranularity) (pl : LinkPlacement) :
    arm64V4Arch.symAddr (allocMetaEnvCtx vg pl) 11 = pl.symAddr "__libc" := rfl

theorem writeCallConvLocs_cc3_1 (v0 v1 v2 : BitVec 64) :
    writeCallConvLocs {} cc3_1.argLocs [.int .w64 v0, .int .w64 v1, .int .w64 v2] =
      { ({} : MachineRegs) with x0 := v0, x1 := v1, x2 := v2 } := by
  have w0 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨0, by decide⟩) (.int .w64 v) = { r with x0 := v } := rfl
  have w1 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨1, by decide⟩) (.int .w64 v) = { r with x1 := v } := rfl
  have w2 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨2, by decide⟩) (.int .w64 v) = { r with x2 := v } := rfl
  change writeCallConvLocs {} [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩, .x ⟨2, by decide⟩] _ = _
  rw [writeCallConvLocs_cons, w0, writeCallConvLocs_cons, w1, writeCallConvLocs_cons, w2, writeCallConvLocs_nil_left]

theorem writeCallConvLocs_cc6_1 (v0 v1 v2 v3 v4 v5 : BitVec 64) :
    writeCallConvLocs {} cc6_1.argLocs
      [.int .w64 v0, .int .w64 v1, .int .w64 v2, .int .w64 v3, .int .w64 v4, .int .w64 v5] =
      { ({} : MachineRegs) with x0 := v0, x1 := v1, x2 := v2, x3 := v3, x4 := v4, x5 := v5 } := by
  have w0 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨0, by decide⟩) (.int .w64 v) = { r with x0 := v } := rfl
  have w1 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨1, by decide⟩) (.int .w64 v) = { r with x1 := v } := rfl
  have w2 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨2, by decide⟩) (.int .w64 v) = { r with x2 := v } := rfl
  have w3 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨3, by decide⟩) (.int .w64 v) = { r with x3 := v } := rfl
  have w4 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨4, by decide⟩) (.int .w64 v) = { r with x4 := v } := rfl
  have w5 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨5, by decide⟩) (.int .w64 v) = { r with x5 := v } := rfl
  change writeCallConvLocs {}
    [.x ⟨0, by decide⟩, .x ⟨1, by decide⟩, .x ⟨2, by decide⟩,
     .x ⟨3, by decide⟩, .x ⟨4, by decide⟩, .x ⟨5, by decide⟩] _ = _
  rw [writeCallConvLocs_cons, w0, writeCallConvLocs_cons, w1, writeCallConvLocs_cons, w2,
    writeCallConvLocs_cons, w3, writeCallConvLocs_cons, w4, writeCallConvLocs_cons, w5,
    writeCallConvLocs_nil_left]

theorem writeCallConvLocs_ret1 (cc : CallConv Arm64Loc) (h : cc.retLocs = [.x ⟨0, by decide⟩]) (rv : BitVec 64) :
    writeCallConvLocs {} cc.retLocs [.int .w64 rv] = { ({} : MachineRegs) with x0 := rv } := by
  have w0 (r : MachineRegs) (v : BitVec 64) : writeMachineRegsLoc r (.x ⟨0, by decide⟩) (.int .w64 v) = { r with x0 := v } := rfl
  rw [h, writeCallConvLocs_cons, w0, writeCallConvLocs_nil_left]

private theorem cc3_1_args_rw (rb : MachineRegs) :
    let rb' := writeCallConvLocs {} cc3_1.argLocs (readCallConvArgs cc3_1 rb)
    rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 := by
  have hr : readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
  dsimp only; rw [hr, writeCallConvLocs_cc3_1]; exact ⟨rfl, rfl, rfl⟩

private theorem cc6_1_args_rw (rb : MachineRegs) :
    let rb' := writeCallConvLocs {} cc6_1.argLocs (readCallConvArgs cc6_1 rb)
    rb'.x0 = rb.x0 ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧
    rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧ rb'.x5 = rb.x5 := by
  have hr : readCallConvArgs cc6_1 rb =
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2,
       .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5] := rfl
  dsimp only; rw [hr, writeCallConvLocs_cc6_1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cc3_1_ret_rw (rb' : MachineRegs) :
    (writeCallConvLocs {} cc3_1.retLocs (readCallConvRets cc3_1 rb')).x0 = rb'.x0 := by
  have hr : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
  rw [hr, writeCallConvLocs_ret1 cc3_1 rfl]

private theorem cc6_1_ret_rw (rb' : MachineRegs) :
    (writeCallConvLocs {} cc6_1.retLocs (readCallConvRets cc6_1 rb')).x0 = rb'.x0 := by
  have hr : readCallConvRets cc6_1 rb' = [.int .w64 rb'.x0] := rfl
  rw [hr, writeCallConvLocs_ret1 cc6_1 rfl]

theorem am_bv64_add_ofInt0 (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := BitVec.add_zero x

theorem bv64_add_ofInt48 (x : BitVec 64) : x + BitVec.ofInt 64 48 = x + 48#64 := rfl

/-- Reduce pure V4 IR evaluation in `wpOps` / `wpTerm` goals without unfolding `allocMetaEnvCtx`. -/
macro "v4_eval" : tactic =>
  `(tactic| simp only [evalCorePureOp, envGetList, envGet, argAt, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.asInt_int, Val.as64, Val.asBool, evalBinOp, evalUnOp, evalCmpPred,
      allocMetaEnvCtx_sym10, allocMetaEnvCtx_sym11,
      arm64V4Arch_symAddr_allocMeta10, arm64V4Arch_symAddr_allocMeta11,
      am_bv64_add_ofInt0, bv64_add_ofInt48])

/-- Step all leading `.pure` ops in `wpOps` and reduce their SSA expressions. -/
local macro "v4_pures" : tactic =>
  `(tactic| (wp_erased_pure; try v4_eval))

/-- V4 return postcondition payload (value-indexed, before alloca reclamation). -/
@[expose] def allocMetaV4PostVal (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastOnly : Bool)
    (rets : List Val) : SepProp :=
  match rets with
  | [.int .w64 m] =>
      ∃ₛ (st' : Pure.MallocngState) (physBudget' slotsBudget' : Nat),
        ⌜AllocMetaPostPure st st' m ∧
          physBudget - 4096 ≤ physBudget' ∧
          physBudget' ≤ physBudget ∧
          slotsBudget - 2 ≤ slotsBudget' ∧
          slotsBudget' ≤ slotsBudget ∧
          4096 * st'.metaAreas.length +
            (st'.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget' ≤ maxHeapPhysInit vg⌝ ∗
        ⌜AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget'⌝ ∗
        ptsToU64 m .full 0#64 ∗
        ptsToU64 (m + 8#64) .full 0#64 ∗
        ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st' physBudget' slotsBudget'
  | _ => ⌜False⌝

/-- Full V4 return postcondition including `allocaRes` reclamation under `|==>`. -/
@[expose] def allocMetaV4Post (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (fastOnly : Bool)
    (ab : AllocaId → BitVec 64) (rets : List Val) : SepProp :=
  |==> (allocaRes allocMetaV4L2.allocas ab ∗
    allocMetaV4PostVal vg pl st physBudget slotsBudget fastOnly rets)

theorem allocMetaV4_lower_core {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (hpl : MallocngPlacement pl) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaEnvCtx vg pl) cc0_1 144 .sysv
      (FrameChunksAbLayout 80 allocMetaV4Chunks) allocMetaV4L2 := by
  have hCode : MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
      CodeAtomLoaded malloc_alloc_metaAtom pl := by
    unfold MallocngCoreCodeRodataCtx; sep_frame
  have hDeps : MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
      deps.Ctx := by
    unfold MallocngCoreCodeRodataCtx; sep_frame
  refine allocMetaV4_lower_l2 onExit pl _ (allocMetaEnvCtx vg pl) hpl hCode ?_ rfl rfl
  intro desc calleeCc sig spec hDesc hLookup hSig hCall
  simp only [allocMetaV4Callees, List.mem_cons, List.not_mem_nil, or_false] at hDesc
  rcases hDesc with rfl | rfl | rfl
  · -- `memcpy` (`sym := 0`, `ccId3_1`, `stackNeed := 0`)
    have hcc : calleeCc = cc3_1 := Option.some.inj hLookup.symm
    subst hcc
    have hsig : sig = ABI.V2.CallSig.c 3 1 0 .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_cc3_1 0))
    subst hsig
    rcases hCall with ⟨_, _, dq, dstBs, srcBs, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
    · refine ⟨rfl, Entails.trans hDeps ?_⟩
      simpa [LinkPlacement.resolveTarget] using
        fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc3_1 0) rfl (Nat.le_refl 0)
          (v4Spec := ofAbiSpec1 ccId3_1 cc3_1 (memcpySpec dq dstBs srcBs))
          (fun rb => by
            rcases cc3_1_args_rw rb with ⟨h0, h1, h2⟩
            unfold ofAbiSpec1 memcpySpec; dsimp only; rw [h0, h1, h2]
            exact Entails.refl _)
          (fun rb rb' => by
            rcases cc3_1_args_rw rb with ⟨h0, h1, _⟩
            have hr : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
            unfold ofAbiSpec1 memcpySpec; dsimp only; rw [hr]; dsimp only; rw [h0, h1]
            exact Entails.refl _)
          (deps.memcpy_ok dq dstBs srcBs)
    · cases h0
    · cases h0
  · -- `__mmap` (`sym := 1`, `ccId6_1`, `stackNeed := 64`)
    have hcc : calleeCc = cc6_1 := Option.some.inj hLookup.symm
    subst hcc
    have hsig : sig = ABI.V2.CallSig.c 6 1 64 .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_cc6_1 64))
    subst hsig
    rcases hCall with ⟨h0, _⟩ | ⟨_, _, rfl | ⟨hvg, extraSlots, rfl⟩ | ⟨P, refund, rfl⟩⟩ | ⟨h0, _⟩
    · cases h0
    · refine ⟨rfl, Entails.trans hDeps ?_⟩
      have hmmap : AbiCallOk onExit (pl.symAddr "__mmap") deps.Ctx (mmapAnonProtNoneSpecAt vg) := by
        rw [hpl.sym_mmap_alias]; exact deps.mmap_anon_protNone_ok
      simpa [LinkPlacement.resolveTarget] using
        fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc6_1 64) rfl (Nat.le_refl 64)
          (v4Spec := ofAbiSpec1 ccId6_1 cc6_1 (mmapAnonProtNoneSpecAt vg))
          (fun rb => by
            rcases cc6_1_args_rw rb with ⟨h0, h1, h2, h3, h4, h5⟩
            unfold ofAbiSpec1 mmapAnonProtNoneSpecAt; dsimp only; rw [h0, h1, h2, h3, h4, h5]
            exact Entails.refl _)
          (fun rb rb' => by
            rcases cc6_1_args_rw rb with ⟨_, h1, _, _, _, _⟩
            have hr : readCallConvRets cc6_1 rb' = [.int .w64 rb'.x0] := rfl
            unfold ofAbiSpec1 mmapAnonProtNoneSpecAt; dsimp only; rw [hr]; dsimp only; rw [h1]
            exact Entails.refl _)
          hmmap
    · refine ⟨rfl, Entails.trans hDeps ?_⟩
      have hmmap : AbiCallOk onExit (pl.symAddr "__mmap") deps.Ctx
          (mmapAnonProtNoneFlexSpec extraSlots) := by
        rw [hpl.sym_mmap_alias]; exact deps.mmap_anon_protNone_flex_ok hvg extraSlots
      simpa [LinkPlacement.resolveTarget] using
        fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc6_1 64) rfl (Nat.le_refl 64)
          (v4Spec := ofAbiSpec1 ccId6_1 cc6_1 (mmapAnonProtNoneFlexSpec extraSlots))
          (fun rb => by
            rcases cc6_1_args_rw rb with ⟨h0, h1, h2, h3, h4, h5⟩
            unfold ofAbiSpec1 mmapAnonProtNoneFlexSpec; dsimp only; rw [h0, h1, h2, h3, h4, h5]
            exact Entails.refl _)
          (fun rb rb' => by
            rcases cc6_1_args_rw rb with ⟨_, h1, _, _, _, _⟩
            have hr : readCallConvRets cc6_1 rb' = [.int .w64 rb'.x0] := rfl
            unfold ofAbiSpec1 mmapAnonProtNoneFlexSpec; dsimp only; rw [hr]; dsimp only; rw [h1]
            exact Entails.refl _)
          hmmap
    · refine ⟨rfl, Entails.trans hDeps ?_⟩
      have hmmap : AbiCallOk onExit (pl.symAddr "__mmap") deps.Ctx (mmapFixedProtNoneSpec P refund) := by
        rw [hpl.sym_mmap_alias]; exact deps.mmap_fixed_protNone_ok P refund
      simpa [LinkPlacement.resolveTarget] using
        fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc6_1 64) rfl (Nat.le_refl 64)
          (v4Spec := ofAbiSpec1 ccId6_1 cc6_1 (mmapFixedProtNoneSpec P refund))
          (fun rb => by
            rcases cc6_1_args_rw rb with ⟨h0, h1, h2, h3, h4, h5⟩
            unfold ofAbiSpec1 mmapFixedProtNoneSpec; dsimp only; rw [h0, h1, h2, h3, h4, h5]
            exact Entails.refl _)
          (fun rb rb' => by
            rcases cc6_1_args_rw rb with ⟨h0, h1, _, _, _, _⟩
            have hr : readCallConvRets cc6_1 rb' = [.int .w64 rb'.x0] := rfl
            unfold ofAbiSpec1 mmapFixedProtNoneSpec; dsimp only; rw [hr]; dsimp only; rw [h0, h1]
            exact Entails.refl _)
          hmmap
    · cases h0
  · -- `mprotect` (`sym := 2`, `ccId3_1`, `stackNeed := 48`)
    have hcc : calleeCc = cc3_1 := Option.some.inj hLookup.symm
    subst hcc
    have hsig : sig = ABI.V2.CallSig.c 3 1 48 .sysv :=
      Option.some.inj (hSig.symm.trans (callConvToCallSig?_cc3_1 48))
    subst hsig
    rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, dqLibc, rfl⟩
    · cases h0
    · cases h0
    · refine ⟨rfl, Entails.trans hDeps ?_⟩
      simpa [LinkPlacement.resolveTarget] using
        fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc3_1 48) rfl (Nat.le_refl 48)
          (v4Spec := ofAbiSpec1 ccId3_1 cc3_1 (mprotectProtNoneToUninitSpec (pl.symAddr "__libc") dqLibc))
          (fun rb => by
            rcases cc3_1_args_rw rb with ⟨h0, h1, h2⟩
            unfold ofAbiSpec1 mprotectProtNoneToUninitSpec; dsimp only; rw [h0, h1, h2]
            exact Entails.refl _)
          (fun rb rb' => by
            rcases cc3_1_args_rw rb with ⟨h0, h1, _⟩
            have hr : readCallConvRets cc3_1 rb' = [.int .w64 rb'.x0] := rfl
            unfold ofAbiSpec1 mprotectProtNoneToUninitSpec; dsimp only; rw [hr]; dsimp only; rw [h0, h1]
            exact Entails.refl _)
          (deps.mprotect_protNone_to_uninit_ok dqLibc)

/-! ## 3. V4 Block 31 (`0x278`): Epilogue & Block 30 (`0x26c`): Shared Carve Tail -/

private theorem encodeLE_w128_zero :
    Val.encodeLE .w128 (.v128 0#128) = leBytes64 0#64 ++ leBytes64 0#64 := by
  decide

private theorem allocMetaV4_epilogue_finish_post
    {vg : VaGranularity} {pl : LinkPlacement}
    {st st' : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastOnly : Bool} {ab : AllocaId → BitVec 64} {m : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hpost : AllocMetaPostPure st st' m)
    (hphys_lo : physBudget - 4096 ≤ physBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hstep : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget') :
    (ptsTo m .full (Val.encodeLE .w128 (.v128 0#128)) ∗
      ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      A) ⊢
      allocMetaV4Post vg pl st physBudget slotsBudget fastOnly ab [.int .w64 m] := by
  unfold allocMetaV4Post allocMetaV4PostVal
  rw [encodeLE_w128_zero, ptsTo_pair64_split]
  have hpure :
      AllocMetaPostPure st st' m ∧
      physBudget - 4096 ≤ physBudget' ∧
      physBudget' ≤ physBudget ∧
      slotsBudget - 2 ≤ slotsBudget' ∧
      slotsBudget' ≤ slotsBudget ∧
      4096 * st'.metaAreas.length +
        (st'.groups.map Pure.GroupDesc.physBytes).sum +
        physBudget' ≤ maxHeapPhysInit vg :=
    ⟨hpost, hphys_lo, hphys_hi, hslots_lo, hslots_hi, hphys_cap⟩
  have hPayload :
      (ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
        ptsToUninit (m + 16#64) 24 ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget') ⊢
      ∃ₛ (s : Pure.MallocngState) (pb sb : Nat),
        ⌜AllocMetaPostPure st s m ∧
          physBudget - 4096 ≤ pb ∧ pb ≤ physBudget ∧
          slotsBudget - 2 ≤ sb ∧ sb ≤ slotsBudget ∧
          4096 * s.metaAreas.length +
            (s.groups.map Pure.GroupDesc.physBytes).sum +
            pb ≤ maxHeapPhysInit vg⌝ ∗
        ⌜AllocMetaStepOutcome fastOnly st s physBudget slotsBudget pb sb⌝ ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
        ptsToUninit (m + 16#64) 24 ∗ allocMetaStateSepAt vg pl s pb sb := by
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ physBudget')
    refine Entails.trans ?_ (sepExists_intro _ slotsBudget')
    have _ := hpure; have _ := hstep; sep_frame
  refine Entails.trans (Q := A ∗ (ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
      ptsToUninit (m + 16#64) 24 ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget'))
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono hA hPayload) ?_
  exact bupd_frame_r _ _

/-- Block 31 (`0x278`) from `ptsToUninit m 16`: zeroes `[m..m+16)` and returns `m`. -/
theorem allocMetaV4_blk31_uninit
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st st' : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastOnly : Bool} {m : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hpost : AllocMetaPostPure st st' m)
    (hphys_lo : physBudget - 4096 ≤ physBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hstep : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget') :
    let post := allocMetaV4Post vg pl st physBudget slotsBudget fastOnly ab
    (ptsToUninit m 16 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 31 [.int .w64 m] := by
  intro post
  wp_erased_enter
  v4_pures
  rw [BitVec.zero_or]
  refine wpOps_cons_store_uninit_w128_erased (addr := m) rfl rfl ?_
  wp_erased_term
  exact allocMetaV4_epilogue_finish_post hA hpost hphys_lo hphys_hi hslots_lo hslots_hi hphys_cap hstep

/-- Block 31 (`0x278`) from `ptsToU64 m .full v0 ∗ ptsToU64 (m + 8) .full v1`. -/
theorem allocMetaV4_blk31_u64pair
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st st' : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastOnly : Bool} {m v0 v1 : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hpost : AllocMetaPostPure st st' m)
    (hphys_lo : physBudget - 4096 ≤ physBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hstep : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget') :
    let post := allocMetaV4Post vg pl st physBudget slotsBudget fastOnly ab
    (ptsToU64 m .full v0 ∗ ptsToU64 (m + 8#64) .full v1 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 31 [.int .w64 m] := by
  intro post
  wp_erased_enter
  v4_pures
  rw [BitVec.zero_or]
  have hmerge : (ptsToU64 m .full v0 ∗ ptsToU64 (m + 8#64) .full v1) =
      ptsTo m .full (leBytes64 v0 ++ leBytes64 v1) := (ptsTo_pair64_split m v0 v1).symm
  refine Entails.trans (Q := ptsTo m .full (leBytes64 v0 ++ leBytes64 v1) ∗
      (ptsToUninit (m + 16#64) 24 ∗ allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗ A))
    (by rw [← hmerge]; sep_perm) ?_
  refine ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_store_full_erased
    (allocMetaEnvCtx vg pl) cfg ab onExit .w128 _ _ _ _ _ _ m (leBytes64 v0 ++ leBytes64 v1) rfl
    (by rw [List.length_append, length_leBytes64, length_leBytes64]) ?_
  wp_erased_term
  exact Entails.trans (by sep_perm)
    (allocMetaV4_epilogue_finish_post hA hpost hphys_lo hphys_hi hslots_lo hslots_hi hphys_cap hstep)

/-- Block 30 (`0x26c`): stores `ctx.avail_meta := m + 40`, `ctx.avail_meta_count := cnt'`
    and branches to Block 31 (`0x278`). Shared by fast `avail_meta` carve and slow new `meta_area`. -/
theorem allocMetaV4_blk30
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st st' : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastOnly : Bool} {m oldAvailMeta oldAvailCount : BitVec 64} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hav_meta : st'.availMeta = m + 40#64)
    (hpost : AllocMetaPostPure st st' m)
    (hphys_lo : physBudget - 4096 ≤ physBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hstep : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget' slotsBudget') :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget fastOnly ab
    (ptsToUninit m 16 ∗ ptsToUninit (m + 16#64) 24 ∗
      ptsToU64 ctxAddr .full st'.secret ∗
      ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st'.initDone) ∗
      ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st'.mmapCounter) ∗
      ptsToU64 (ctxAddr + 0x10#64) .full (st'.freeMetaRing.headD 0#64) ∗
      ptsToU64 (ctxAddr + 0x18#64) .full oldAvailMeta ∗
      ptsToU64 (ctxAddr + 0x20#64) .full oldAvailCount ∗
      ptsTo (ctxAddr + 0x28#64) .full
        (leBytes64 (BitVec.ofNat 64 st'.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st'.metaAllocShift)) ∗
      ptsToU64 (ctxAddr + 0x38#64) .full st'.metaAreaHead ∗
      ptsToU64 (ctxAddr + 0x40#64) .full st'.metaAreaTail ∗
      ptsToU64 (ctxAddr + 0x48#64) .full st'.availMetaAreaBrk ∗
      mallocCtxArraysSep ctxAddr st' ∗
      ptsToU64 (ctxAddr + 0x398#64) .full st'.ctxBrk ∗
      brkOwn st'.brkStart st'.brkCur ∗
      ErrnoOwn ∗
      protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
      sepList (metaAreaSep st'.secret) st'.metaAreas ∗
      sepList (freeMetaNodeSep st'.freeMetaRing) st'.freeMetaRing.zipIdx ∗
      physMem physBudget' ∗
      vaSlotsAt vg slotsBudget' ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 30
        [.int .w64 (BitVec.ofNat 64 st'.availMetaCount), .int .w64 m, .int .w64 ctxPage] := by
  intro ctxAddr ctxPage post
  wp_erased_enter
  -- 8 pure ops: ctxAddr := ctxPage + lo12(ctxAddr), m + 0x28, ctxAddr + 0x18
  v4_pures
  have hpage : ctxPage + (pl.atomAddr malloc_contextAtomId &&& 0x0000000000000fff#64) = ctxAddr :=
    bv64_page_add_lo12 ctxAddr
  rw [hpage]
  -- Store `m + 0x28` to `[ctxAddr + 0x18]`
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x18#64) .full oldAvailMeta ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x18#64) (newV := m + 0x28#64) rfl rfl ?_
  -- 2 pure ops: (ctxAddr + 0x18) + 8 = ctxAddr + 0x20
  v4_pures
  have h20 : (ctxAddr + 0x18#64) + 0x08#64 = ctxAddr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  rw [h20]
  -- Store `st'.availMetaCount` to `[ctxAddr + 0x20]`
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x20#64) .full oldAvailCount ∗ _) (by sep_perm) ?_
  refine wpOps_store_u64_erased (addr := ctxAddr + 0x20#64) (newV := BitVec.ofNat 64 st'.availMetaCount) rfl rfl ?_
  wp_erased_term
  refine Entails.trans ?_
    (allocMetaV4_blk31_uninit (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      hA hpost hphys_lo hphys_hi hslots_lo hslots_hi hphys_cap hstep)
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt
  rw [hmca, mallocCtxSep_eq_arrays, ptsTo_pair64_split_off (off := 0x18#64), hav_meta]
  have h20' : (0x18#64 : BitVec 64) + 8#64 = 0x20#64 := rfl
  rw [h20']
  sep_perm

/-! ## 4. V4 Block 29 (`0x264`): Fast `avail_meta` Carve -/

private theorem metaAreaSep_carve_one (sec : BitVec 64) (ma : Pure.MetaAreaDesc)
    (hcs : ma.carvedSlots < Pure.META_AREA_NSLOTS) :
    let m := ma.base + BitVec.ofNat 64 (24 + 40 * ma.carvedSlots)
    let ma' : Pure.MetaAreaDesc := { ma with carvedSlots := ma.carvedSlots + 1 }
    metaAreaSep sec ma =
      (ptsToUninit m 16 ∗ ptsToUninit (m + 16#64) 24 ∗ metaAreaSep sec ma') := by
  intro m ma'
  have hns : Pure.META_AREA_NSLOTS = 101 := rfl
  have hrem : 40 * (Pure.META_AREA_NSLOTS - ma.carvedSlots) =
      16 + (24 + 40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1))) := by omega
  have hbnd1 : 16 + (24 + 40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1))) ≤ 2 ^ 64 := by
    have hpow : 4040 ≤ 2 ^ 64 := by decide
    omega
  have hbnd2 : 24 + 40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1)) ≤ 2 ^ 64 := by omega
  have hnum : 24 + 40 * ma.carvedSlots + 16 + 24 = 24 + 40 * (ma.carvedSlots + 1) := by omega
  have hadj : (m + BitVec.ofNat 64 16) + BitVec.ofNat 64 24 =
      ma.base + BitVec.ofNat 64 (24 + 40 * (ma.carvedSlots + 1)) := by
    dsimp only [m]
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      ← Nat.add_assoc, hnum]
  unfold metaAreaSep; dsimp only [ma']
  rw [hrem, ptsToUninit_add (addr := m) hbnd1, ptsToUninit_add (addr := m + BitVec.ofNat 64 16) hbnd2, hadj]
  change (ptsToU64 ma.base .full sec ∗
      (if ma.next == 0#64 then ptsToUninit (ma.base + 8#64) 8 else ptsToU64 (ma.base + 8#64) .full ma.next) ∗
      ptsToU32 (ma.base + 16#64) .full 101#32 ∗
      ptsToUninit (ma.base + 20#64) 4 ∗
      (ptsToUninit m 16 ∗ (ptsToUninit (m + 16#64) 24 ∗
        ptsToUninit (ma.base + BitVec.ofNat 64 (24 + 40 * (ma.carvedSlots + 1)))
          (40 * (Pure.META_AREA_NSLOTS - (ma.carvedSlots + 1))))) ∗
      ptsToUninit (ma.base + 4064#64) 32 ∗
      (if ma.fromMmap then vaSlotsAt (metaAreaVg ma.vgTag) 2 else emp)) = _
  apply Entails.antisymm <;> sep_perm

/-- Block 29 (`0x264`): carves one 40B `struct meta` from `ctx.avail_meta` when `0 < availMetaCount`. -/
theorem allocMetaV4_blk29
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {fastOnly : Bool} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (hav : 0 < st.availMetaCount)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let ctxPage := ctxAddr &&& 0xfffffffffffff000#64
    let post := allocMetaV4Post vg pl st physBudget slotsBudget fastOnly ab
    (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 29
        [.int .w64 (BitVec.ofNat 64 st.availMetaCount), .int .w64 ctxAddr, .int .w64 ctxPage] := by
  intro ctxAddr ctxPage post
  rcases Pure.carveAvailMeta_exists hinv hinit hring hav with
    ⟨idx, hidx, hav_eq, hcs_lt, _, hpost⟩
  let ma := st.metaAreas[idx]'hidx
  let ma' : Pure.MetaAreaDesc := { ma with carvedSlots := ma.carvedSlots + 1 }
  let st' := Pure.carveAvailMetaState st idx ma'
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hsub : BitVec.ofNat 64 st.availMetaCount - 1#64 = BitVec.ofNat 64 (st.availMetaCount - 1) := by
    have hle101 : st.availMetaCount ≤ 101 := hinv.2.2.1
    apply BitVec.eq_of_toNat_eq
    have h1 : (BitVec.ofNat 64 st.availMetaCount).toNat = st.availMetaCount := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (BitVec.ofNat 64 (st.availMetaCount - 1)).toNat = st.availMetaCount - 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h1]; exact hav)), h1, h2]; rfl
  wp_erased_enter
  v4_pures
  have h20' : (0x18#64 : BitVec 64) + 8#64 = 0x20#64 := rfl
  unfold allocMetaStateSepAt
  rw [hmca, mallocCtxSep_eq_arrays, ptsTo_pair64_split_off, h20',
    sepList_extract (metaAreaSep st.secret) st.metaAreas idx hidx]
  have hcarve : metaAreaSep st.secret (st.metaAreas[idx]'hidx) =
      (ptsToUninit st.availMeta 16 ∗ ptsToUninit (st.availMeta + 16#64) 24 ∗ metaAreaSep st.secret ma') := by
    rw [hav_eq]; exact metaAreaSep_carve_one st.secret ma hcs_lt
  rw [hcarve]
  refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x18#64) .full st.availMeta ∗ _) (by sep_perm) ?_
  refine wpOps_load_u64_erased (addr := ctxAddr + 0x18#64) rfl ?_
  v4_pures
  wp_erased_term
  rw [hsub]
  have hphys_cap' : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg := by
    dsimp only [st', Pure.carveAvailMetaState]; rw [List.length_set]; exact hphys_cap
  have hstep_avail : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget slotsBudget := by
    left; refine ⟨Or.inr hav, ?_, ?_, rfl, rfl⟩
    · dsimp only [st', Pure.carveAvailMetaState]; exact List.length_set
    · dsimp only [st', Pure.carveAvailMetaState]; omega
  refine Entails.trans ?_
    (allocMetaV4_blk30 (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
      (st' := st') (physBudget' := physBudget) (slotsBudget' := slotsBudget)
      (oldAvailMeta := st.availMeta) (oldAvailCount := BitVec.ofNat 64 st.availMetaCount)
      hA rfl hpost (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _) hphys_cap' hstep_avail)
  have harr_eq : mallocCtxArraysSep ctxAddr st = mallocCtxArraysSep ctxAddr st' :=
    (mallocCtxArraysSep_congr _ (st := st) (st' := st') rfl rfl rfl rfl rfl rfl).symm
  have hset := sepList_set (metaAreaSep st.secret) st.metaAreas idx hidx ma'
  dsimp only [st', Pure.carveAvailMetaState]
  rw [harr_eq, ← hset]
  sep_perm

/-! ## 5. V4 Blocks 2, 3, 4, 12 (`0x28 .. 0x58`, `0xdc`): `free_meta_head` Ring Pop -/

private theorem sepList_mid_reindex (m m1 : BitVec 64) (mid : List (BitVec 64)) (mLast : BitVec 64) :
    ∀ (sfx : List (BitVec 64)) (k : Nat),
      k + sfx.length = mid.length →
      (∀ (j : Nat) (hj : j < sfx.length), ∃ hjm : k + j < mid.length, sfx[j]'hj = mid[k + j]'hjm) →
      sepList (freeMetaNodeSep (m :: m1 :: (mid ++ [mLast]))) (sfx.zipIdx (k + 2)) =
        sepList (freeMetaNodeSep (m1 :: (mid ++ [mLast]))) (sfx.zipIdx (k + 1)) := by
  intro sfx
  induction sfx with
  | nil => intro k _ _; rw [List.zipIdx_nil, List.zipIdx_nil, sepList_nil, sepList_nil]
  | cons x xs ih =>
    intro k hlen hget
    rw [List.zipIdx_cons, List.zipIdx_cons, sepList_cons, sepList_cons]
    rcases hget 0 (by simp) with ⟨hk0, _⟩
    have hk : k < mid.length := by omega
    have hnode : freeMetaNodeSep (m :: m1 :: (mid ++ [mLast])) (x, k + 2) =
        freeMetaNodeSep (m1 :: (mid ++ [mLast])) (x, k + 1) := by
      simp only [freeMetaNodeSep, Pure.ringPrev_three_mid m m1 mid mLast hk,
        Pure.ringNext_three_mid m m1 mid mLast hk]
    have htail : sepList (freeMetaNodeSep (m :: m1 :: (mid ++ [mLast]))) (xs.zipIdx (k + 2 + 1)) =
        sepList (freeMetaNodeSep (m1 :: (mid ++ [mLast]))) (xs.zipIdx (k + 1 + 1)) := by
      have h1 : k + 2 + 1 = (k + 1) + 2 := by omega
      have h2 : k + 1 + 1 = (k + 1) + 1 := by omega
      rw [h1, h2]
      refine ih (k + 1) (by simp at hlen; omega) fun j hj => ?_
      rcases hget (j + 1) (by simp [hj]) with ⟨hjm, heq⟩
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using heq⟩
    rw [hnode, htail]

private theorem sepList_freeMeta_three_pre (m m1 : BitVec 64) (mid : List (BitVec 64))
    (mLast : BitVec 64) :
    let ring := m :: m1 :: (mid ++ [mLast])
    let rest := m1 :: (mid ++ [mLast])
    sepList (freeMetaNodeSep ring) ring.zipIdx =
      (ptsToU64 m .full mLast ∗
        ptsToU64 (m + 8#64) .full m1 ∗
        ptsToUninit (m + 16#64) 24 ∗
        ptsToU64 m1 .full m ∗
        ptsToU64 (m1 + 8#64) .full (Pure.ringNext rest 0) ∗
        ptsToUninit (m1 + 16#64) 24 ∗
        sepList (freeMetaNodeSep rest) (mid.zipIdx 1) ∗
        ptsToU64 mLast .full (Pure.ringPrev rest (mid.length + 1)) ∗
        ptsToU64 (mLast + 8#64) .full m ∗
        ptsToUninit (mLast + 16#64) 24) := by
  intro ring rest
  have hz : ring.zipIdx = (m, 0) :: (m1, 1) :: (mid.zipIdx 2 ++ [(mLast, mid.length + 2)]) := by
    dsimp only [ring]; rw [List.zipIdx_cons, List.zipIdx_cons, List.zipIdx_append]; simp [Nat.add_comm]
  rw [hz, sepList_cons, sepList_cons, sepList_append, sepList_cons, sepList_nil, sepConj_emp]
  rw [sepList_mid_reindex m m1 mid mLast mid 0 (by simp) fun j hj => ⟨by simpa using hj, by simp⟩]
  unfold freeMetaNodeSep; dsimp only [ring, rest]
  rw [Pure.ringPrev_three_0, Pure.ringNext_three_0, Pure.ringPrev_three_1, Pure.ringNext_three_1,
    Pure.ringPrev_three_last, Pure.ringNext_three_last_old]
  simp only [sepConj_assoc]

private theorem sepList_freeMeta_three_post (m1 : BitVec 64) (mid : List (BitVec 64))
    (mLast : BitVec 64) :
    let rest := m1 :: (mid ++ [mLast])
    (ptsToU64 m1 .full mLast ∗
      ptsToU64 (m1 + 8#64) .full (Pure.ringNext rest 0) ∗
      ptsToUninit (m1 + 16#64) 24 ∗
      sepList (freeMetaNodeSep rest) (mid.zipIdx 1) ∗
      ptsToU64 mLast .full (Pure.ringPrev rest (mid.length + 1)) ∗
      ptsToU64 (mLast + 8#64) .full m1 ∗
      ptsToUninit (mLast + 16#64) 24) =
      sepList (freeMetaNodeSep rest) rest.zipIdx := by
  intro rest
  have hz : rest.zipIdx = (m1, 0) :: (mid.zipIdx 1 ++ [(mLast, mid.length + 1)]) := by
    dsimp only [rest]; rw [List.zipIdx_cons, List.zipIdx_append]; simp [Nat.add_comm]
  rw [hz, sepList_cons, sepList_append, sepList_cons, sepList_nil, sepConj_emp]
  unfold freeMetaNodeSep; dsimp only [rest]
  rw [Pure.ringPrev_three_head_rest, Pure.ringNext_three_last_new]
  simp only [sepConj_assoc]

private theorem exists_append_singleton {α : Type} (x : α) (xs : List α) :
    ∃ (mid : List α) (last : α), x :: xs = mid ++ [last] := by
  induction xs generalizing x with
  | nil => exact ⟨[], x, rfl⟩
  | cons y ys ih =>
    rcases ih y with ⟨mid, last, h⟩
    exact ⟨x :: mid, last, by rw [h]; rfl⟩

private def allocMetaPopFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  ptsToU64 ctxAddr .full st.secret ∗
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
  mallocCtxArraysSep ctxAddr st ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (metaAreaSep st.secret) st.metaAreas ∗
  physMem physBudget ∗
  vaSlotsAt vg slotsBudget

private theorem allocMetaStateSep_eq_popFrame (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        allocMetaPopFrameSep vg pl st physBudget slotsBudget) := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt allocMetaPopFrameSep
  rw [mallocCtxSep_eq_arrays, hmca]; dsimp only; sep_perm

private theorem allocMetaPopFrameSep_freeMetaRing (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (rest : List (BitVec 64)) (physBudget slotsBudget : Nat) :
    allocMetaPopFrameSep vg pl { st with freeMetaRing := rest } physBudget slotsBudget =
      allocMetaPopFrameSep vg pl st physBudget slotsBudget := by
  unfold allocMetaPopFrameSep; dsimp only
  rw [mallocCtxArraysSep_congr _ (st := st) (st' := { st with freeMetaRing := rest })
    rfl rfl rfl rfl rfl rfl]

attribute [irreducible] allocMetaPopFrameSep

/-- Block 2 (`0x28`) through Blocks 3, 4, 12, 31: pops head `m` from `st.freeMetaRing = m :: rest`. -/
theorem allocMetaV4_blk2
    {vg : VaGranularity} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pl : LinkPlacement} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat} {fastOnly : Bool}
    {m : BitVec 64} {rest : List (BitVec 64)} {A : SepProp}
    (hA : A ⊢ |==> allocaRes allocMetaV4L2.allocas ab)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = m :: rest)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    let post := allocMetaV4Post vg pl st physBudget slotsBudget fastOnly ab
    (allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ A) ⊢
      wpBlockTerm arm64V4Arch .erased (allocMetaEnvCtx vg pl) cfg allocMetaV4L2 ab
        post post onExit 2 [.int .w64 ctxAddr, .int .w64 m] := by
  intro ctxAddr post
  let st' : Pure.MallocngState := { st with freeMetaRing := rest }
  have hpost : AllocMetaPostPure st st' m := Pure.popFreeMeta_post hinv hinit hring
  have hstep_pop : AllocMetaStepOutcome fastOnly st st' physBudget slotsBudget physBudget slotsBudget := by
    left; refine ⟨Or.inl (by rw [hring]; exact List.cons_ne_nil _ _), rfl, ?_, rfl, rfl⟩
    dsimp only [st']; rw [hring, List.length_cons]; omega
  have hframe_eq : allocMetaPopFrameSep vg pl st' physBudget slotsBudget =
      allocMetaPopFrameSep vg pl st physBudget slotsBudget :=
    allocMetaPopFrameSep_freeMetaRing vg pl st rest physBudget slotsBudget
  have hnodup : (m :: rest).Nodup := by
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfm_nd, _⟩
    rw [← hring]; exact hfm_nd
  rcases rest with _ | ⟨m1, tail⟩
  · -- Singleton ring `[m]`: Block 2 -> Block 12 -> Block 31
    rw [allocMetaStateSep_eq_popFrame, hring]
    dsimp only [List.headD, List.zipIdx, sepList, freeMetaNodeSep]
    rw [Pure.ringPrev_singleton, Pure.ringNext_singleton]
    wp_erased_enter
    v4_pures
    refine Entails.trans (Q := ptsToU64 (m + 8#64) .full m ∗ _) (by sep_perm) ?_
    refine wpOps_load_u64_erased (addr := m + 8#64) rfl ?_
    v4_pures
    wp_erased_term
    simp only [beq_self_eq_true, ↓reduceIte]
    -- Block 12 (`0xdc`): store 0 to `[ctxAddr + 0x10]`
    wp_erased_enter
    v4_pures
    refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x10#64) .full m ∗ _) (by sep_perm) ?_
    refine wpOps_store_u64_erased (addr := ctxAddr + 0x10#64) (newV := 0#64) rfl rfl ?_
    wp_erased_term
    refine Entails.trans ?_
      (allocMetaV4_blk31_u64pair (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
        (st' := st') (v0 := m) (v1 := m) hA hpost (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _)
        hphys_cap hstep_pop)
    rw [allocMetaStateSep_eq_popFrame, hframe_eq]
    dsimp only [st', List.headD, List.zipIdx, sepList]; simp only [emp_sepConj]; sep_perm
  · -- Multi-node ring `m :: m1 :: tail`: Block 2 -> Block 3 -> Block 4 -> Block 31
    have hm_ne_m1 : m ≠ m1 := fun h => by subst h; exact (List.nodup_cons.mp hnodup).1 (.head _)
    have hm_beq_m1 : (m == m1) = false := beq_false_of_ne hm_ne_m1
    rcases tail with _ | ⟨m2, tail'⟩
    · -- 2-element ring `[m, m1]`
      rw [allocMetaStateSep_eq_popFrame, hring]
      change (ptsToU64 (ctxAddr + 0x10#64) .full m ∗
        (freeMetaNodeSep [m, m1] (m, 0) ∗ freeMetaNodeSep [m, m1] (m1, 1) ∗ emp) ∗
        allocMetaPopFrameSep vg pl st physBudget slotsBudget) ∗ A ⊢ _
      unfold freeMetaNodeSep; dsimp only
      rw [Pure.ringPrev_pair_0, Pure.ringNext_pair_0, Pure.ringPrev_pair_1, Pure.ringNext_pair_1]
      wp_erased_enter
      v4_pures
      refine Entails.trans (Q := ptsToU64 (m + 8#64) .full m1 ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m + 8#64) rfl ?_
      v4_pures
      wp_erased_term
      -- Block 3 (`0x34`)
      wp_erased_enter
      refine Entails.trans (Q := ptsToU64 m .full m1 ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m) rfl ?_
      v4_pures
      refine Entails.trans (Q := ptsToU64 (m1 + 8#64) .full m ∗ _) (by sep_perm) ?_
      refine wpOps_store_u64_erased (addr := m1 + 8#64) (newV := m1) rfl rfl ?_
      refine Entails.trans (Q := ptsToU64 m .full m1 ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m) rfl ?_
      refine Entails.trans (Q := ptsToU64 m1 .full m ∗ _) (by sep_perm) ?_
      refine wpOps_store_u64_erased (addr := m1) (newV := m1) rfl rfl ?_
      v4_pures
      refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x10#64) .full m ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := ctxAddr + 0x10#64) rfl ?_
      v4_pures
      wp_erased_term
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 4 (`0x50`)
      wp_erased_enter
      v4_pures
      refine Entails.trans (Q := ptsToU64 (m + 8#64) .full m1 ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m + 8#64) rfl ?_
      v4_pures
      refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x10#64) .full m ∗ _) (by sep_perm) ?_
      refine wpOps_store_u64_erased (addr := ctxAddr + 0x10#64) (newV := m1) rfl rfl ?_
      wp_erased_term
      refine Entails.trans ?_
        (allocMetaV4_blk31_u64pair (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
          (st' := st') (v0 := m1) (v1 := m1) hA hpost (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _)
          hphys_cap hstep_pop)
      rw [allocMetaStateSep_eq_popFrame, hframe_eq]
      dsimp only [st', List.headD, List.zipIdx, sepList, freeMetaNodeSep]
      rw [Pure.ringPrev_singleton, Pure.ringNext_singleton]; sep_perm
    · -- ≥3-element ring `m :: m1 :: (mid ++ [mLast])`
      rcases exists_append_singleton m2 tail' with ⟨mid, mLast, htail_eq⟩
      rw [allocMetaStateSep_eq_popFrame, hring, htail_eq, sepList_freeMeta_three_pre]
      dsimp only [List.headD]
      wp_erased_enter
      v4_pures
      refine Entails.trans (Q := ptsToU64 (m + 8#64) .full m1 ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m + 8#64) rfl ?_
      v4_pures
      wp_erased_term
      -- Block 3 (`0x34`)
      wp_erased_enter
      refine Entails.trans (Q := ptsToU64 m .full mLast ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m) rfl ?_
      v4_pures
      refine Entails.trans (Q := ptsToU64 (mLast + 8#64) .full m ∗ _) (by sep_perm) ?_
      refine wpOps_store_u64_erased (addr := mLast + 8#64) (newV := m1) rfl rfl ?_
      refine Entails.trans (Q := ptsToU64 m .full mLast ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m) rfl ?_
      refine Entails.trans (Q := ptsToU64 m1 .full m ∗ _) (by sep_perm) ?_
      refine wpOps_store_u64_erased (addr := m1) (newV := mLast) rfl rfl ?_
      v4_pures
      refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x10#64) .full m ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := ctxAddr + 0x10#64) rfl ?_
      v4_pures
      wp_erased_term
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 4 (`0x50`)
      wp_erased_enter
      v4_pures
      refine Entails.trans (Q := ptsToU64 (m + 8#64) .full m1 ∗ _) (by sep_perm) ?_
      refine wpOps_load_u64_erased (addr := m + 8#64) rfl ?_
      v4_pures
      refine Entails.trans (Q := ptsToU64 (ctxAddr + 0x10#64) .full m ∗ _) (by sep_perm) ?_
      refine wpOps_store_u64_erased (addr := ctxAddr + 0x10#64) (newV := m1) rfl rfl ?_
      wp_erased_term
      refine Entails.trans ?_
        (allocMetaV4_blk31_u64pair (vg := vg) (onExit := onExit) (pl := pl) (cfg := cfg) (ab := ab)
          (st' := st') (v0 := mLast) (v1 := m1) hA hpost (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _)
          hphys_cap hstep_pop)
      rw [allocMetaStateSep_eq_popFrame, hframe_eq]
      dsimp only [st']; rw [htail_eq, ← sepList_freeMeta_three_post]
      dsimp only [List.headD]; sep_perm

end VerifiedLibraries.Mallocng
end
