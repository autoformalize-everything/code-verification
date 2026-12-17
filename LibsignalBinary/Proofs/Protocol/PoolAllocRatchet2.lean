/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2e -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2g -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.PoolPotentialCore
import ProofLib.ABI.FrameAuto

/-!
# Spatial `RatchetPoolHeap`, `mkRatchetPoolIface`, & Prepend/Trim Bridge (`Protocol.PoolAllocRatchet2`)

Part of [LibsignalBinary](../../../README.md).
Constructs `RatchetPoolHeap`, `mkRatchetPoolIface`, `rust_alloc_seed32_ratchetPool_ok`, and
`mk_vec_prepend_and_trim_ratchet_3cc` (`+0x3cc .. +0x4a4` unified over `mkCap = 0` and `mkCap ≥ 1`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac GName AbiSpec AbiCallOk Reaches ReachesAt
  MachineRegs StackBelow ptsTo ptsToUninit regsOwn sepExists_intro sepExists_elim sepExists_mono
  pure_sepConj_elim_left pure_sepConj_intro_left emp_sepConj sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memmoveInBufSpec)
open VerifiedLibraries.Mallocng (Gib2IfacePred MallocngPlacement MallocngDepsIfaceAt MallocngIface
  MallocngBlock MallocngHeapPAt MallocngHeapPAt_imp maxHeapPhysInit maxMallocReqAt
  MallocngCodeRodataCtx mkMallocngIfaceGib2 mallocOpenPoolStepSpecAt)
open VerifiedLibraries.Mallocng.Pure (GroupDesc mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustAllocSym)
open CryptoGames.LibsignalSession (MessageKeyGenerator ReceiverChain maxMessageKeys)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoMessageKeyData)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (SimdCsEq)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ratchetConsumeMessageKeyAtom)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (growCredits)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2e (mk_vec_prepend_3cc mk_vec_prepend_zero_3cc)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2f (VecProtoMessageKeyCapOwn)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2g (TrimPost mk_vec_trim_2000_428)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (mallocngHeapP_rebudget
  mkGib2PoolIface rust_alloc_of_malloc_open_ok)
open LibsignalBinary.Proofs.Common.PoolPotentialCoreRatchet (RatchetPoolPred
  ratchetPoolPred_pe_se_floor ratchetPoolPred_init_gen ratchetPoolPred_laws
  malloc_ratchet_seed32_sym_ok)

/-! ## 1. `RatchetPoolHeap` Entry, Monotonicity, Exit, & `mkRatchetPoolIface` -/

@[expose] def RatchetPoolHeap (γ : GName) (pl : LinkPlacement)
    (gid0 paFloor saFloor remSeeds : Nat) : Nat → Nat → SepProp :=
  MallocngHeapPAt .gib2 (RatchetPoolPred gid0 paFloor saFloor remSeeds) γ pl

theorem enter_ratchetPoolHeap (γ : GName) (pl : LinkPlacement)
    {physAvail slotsAvail paFloor saFloor growPhys growSlots : Nat}
    (hp : paFloor + growPhys + 55556000 ≤ physAvail)
    (hs : saFloor + growSlots + 28313 ≤ slotsAvail) :
    MallocngHeapPAt .gib2 Gib2IfacePred γ pl physAvail slotsAvail ⊢
      ∃ₛ gid0 : Nat, RatchetPoolHeap γ pl gid0 paFloor saFloor 25000 growPhys growSlots := by
  unfold RatchetPoolHeap MallocngHeapPAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds =>
      pure_sepConj_elim_left fun ⟨hinv, hcap, hgib⟩ => ?_
  let pe2 := pe + (physAvail - growPhys)
  let se2 := se + (slotsAvail - growSlots)
  have hgib2 : Gib2IfacePred st growPhys pe2 growSlots se2 := by
    unfold Gib2IfacePred at hgib ⊢; omega
  have hP : RatchetPoolPred st.nextGroupId paFloor saFloor 25000 st growPhys pe2 growSlots se2 :=
    ratchetPoolPred_init_gen (remSeeds := 25000) hinv (by omega) (by omega) hgib2
  refine Entails.trans ?_ (sepExists_intro _ st.nextGroupId)
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe2)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hcap' : 4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum +
      growPhys + pe2 ≤ maxHeapPhysInit .gib2 := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap', hP⟩ ?_
  rw [show growPhys + pe2 = physAvail + pe by omega,
      show growSlots + se2 = slotsAvail + se by omega]
  exact Entails.rfl

theorem ratchetPoolHeap_seed_mono (γ : GName) (pl : LinkPlacement)
    {gid0 paFloor saFloor remSeeds remSeeds' pa sa : Nat} (hrem : remSeeds' ≤ remSeeds) :
    RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa ⊢
      RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds' pa sa :=
  MallocngHeapPAt_imp fun _ _ _ _ ⟨hgid, hwf, hgib, c15, c19, c23, hc, hp, hs⟩ =>
    ⟨hgid, hwf, hgib, c15, c19, c23, hc,
      Nat.le_trans (by have := Nat.mul_le_mul_left 2212 hrem; omega) hp,
      Nat.le_trans (by have := Nat.mul_le_mul_left 36 hrem; omega) hs⟩

theorem exit_ratchetPoolHeap (γ : GName) (pl : LinkPlacement)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) :
    RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa ⊢
      MallocngHeapPAt .gib2 Gib2IfacePred γ pl (paFloor + pa) (saFloor + sa) := by
  refine mallocngHeapP_rebudget (Q := Gib2IfacePred) fun _ pe1 se1 _ hpred => ?_
  obtain ⟨hpe, hse⟩ := ratchetPoolPred_pe_se_floor hpred
  have hgib := hpred.2.2.1
  exact ⟨pe1 - paFloor, se1 - saFloor, by omega, by omega,
    by unfold Gib2IfacePred at hgib ⊢; omega⟩

abbrev ratchetPoolCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl) (auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) : SepProp :=
  MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps).Ctx
    auxvPtr pairs randPtr rand16 secureByte

section RatchetPoolIface

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
  (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
  (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
  (gid0 paFloor saFloor remSeeds : Nat)

/-- Full `MallocngIface onExit pl` backed by `RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds`
(`Block = MallocngBlock γ` by `rfl`, stack needs `4880 / 4960 / 1680` by `rfl`). -/
@[expose] def mkRatchetPoolIface : MallocngIface onExit pl :=
  mkGib2PoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    (RatchetPoolPred gid0 paFloor saFloor remSeeds)
    (ratchetPoolPred_laws gid0 paFloor saFloor remSeeds)

@[simp] theorem mkRatchetPoolIface_block :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 paFloor saFloor remSeeds).Block = MallocngBlock γ := rfl

@[simp] theorem mkRatchetPoolIface_heap :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 paFloor saFloor remSeeds).Heap =
      RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds := rfl

@[simp] theorem mkRatchetPoolIface_mallocStackNeed :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 paFloor saFloor remSeeds).mallocStackNeed = 4880 := rfl

@[simp] theorem mkRatchetPoolIface_reallocStackNeed :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 paFloor saFloor remSeeds).reallocStackNeed = 4960 := rfl

@[simp] theorem mkRatchetPoolIface_freeStackNeed :
    (mkRatchetPoolIface hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 paFloor saFloor remSeeds).freeStackNeed = 1680 := rfl

end RatchetPoolIface

/-! ## 2. Amortized `32`-Byte Seed `rust_alloc` (`remSeeds + 1 → remSeeds`) -/

/-- Amortized `rust_alloc(32, 1)` specification stepping `remSeeds + 1 → remSeeds` while keeping
`pa` and `sa` unchanged in `RatchetPoolHeap`. -/
@[expose] def rdlAllocSeed32Spec (γ : GName) (pl : LinkPlacement)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x0 = 32#64 ∧ rb.x1 = 1#64⌝ ∗
    RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + 32 ≤ USER_VA_LIMIT ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr 32 ∗ MallocngBlock γ ptr 32 ∗
    RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa

#derive_abi_frames rdlAllocSeed32Spec

theorem rust_alloc_seed32_ratchetPool_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 paFloor saFloor remSeeds pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSeed32Spec γ pl gid0 paFloor saFloor remSeeds pa sa) := by
  have hm1 := malloc_ratchet_seed32_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ hm
    gid0 paFloor saFloor remSeeds pa sa
  have hcore := rust_alloc_of_malloc_open_ok hplR hrt (· = 32)
    (fun r hr => hr ▸ ⟨by decide, (by decide : (32 : Nat) ≤ maxMallocReqAt .gib2)⟩)
    (RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa)
    (fun _ => RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa)
    (MallocngBlock γ) 4880
    fun _ _ => AbiCallOk.conseq
      (spec := mallocOpenPoolStepSpecAt .gib2 (fun req => 1 ≤ req ∧ req ≤ 64)
        (RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa)
        (RatchetPoolHeap γ pl gid0 paFloor saFloor remSeeds pa sa) (MallocngBlock γ) 4880)
      (Nat.le_refl 4880)
      (fun _ => by
        dsimp only [mallocOpenPoolStepSpecAt]
        exact pure_sepConj_elim_left fun ⟨h1, h2, _, h32⟩ =>
          pure_sepConj_intro_left ⟨h1, h2, h32 ▸ ⟨by decide, by decide⟩⟩ Entails.rfl)
      (fun _ _ => Entails.rfl) hm1
  intro rb cap hsp hle
  dsimp only [rdlAllocSeed32Spec]
  refine Reaches.mono_pre (P' := ⌜rb.x0 = 32#64 ∧ rb.x1 = 1#64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        RatchetPoolHeap γ pl gid0 paFloor saFloor (remSeeds + 1) pa sa))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  refine Reaches.conseq ?_ (fun _ => ?_) (hcore rb cap hsp hle)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact pure_sepConj_intro_left ⟨by rw [hx1]; decide, by rw [hx0, hx1]; decide, by rw [hx0]; rfl⟩ Entails.rfl
  · refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only; rw [hx0]; exact Entails.rfl

/-! ## 3. Tight `Vec<MessageKey>` Growth Budget & Unified `+0x3cc .. +0x4a4` Bridge -/

/-- Exact remaining `Vec<MessageKey>` growth physical budget (`≤ 10,813,440` B for all `cap`). -/
@[expose] def ratchetGrowPhys (cap : Nat) : Nat :=
  if cap = 0 then mallocPhysCost 416 + 9 * 1081344 else growCredits cap * 1081344

/-- Exact remaining `Vec<MessageKey>` growth slot budget (`≤ 360` slots for all `cap`). -/
@[expose] def ratchetGrowSlots (cap : Nat) : Nat :=
  if cap = 0 then mallocSlotsCost 416 + 9 * 36 else growCredits cap * 36

private theorem mallocPhysCost_416_le : mallocPhysCost 416 ≤ 262144 := by decide
private theorem mallocSlotsCost_416_le : mallocSlotsCost 416 ≤ 32 := by decide

private theorem growCredits_le_10_of_ne_zero {cap : Nat} (h0 : cap ≠ 0) : growCredits cap ≤ 10 := by
  unfold growCredits; have h1 : 1 ≤ cap := by omega
  repeat (split <;> try omega)

theorem ratchetGrowPhys_le (cap : Nat) : ratchetGrowPhys cap ≤ 10813440 := by
  unfold ratchetGrowPhys
  by_cases h0 : cap = 0
  · simp only [h0, ↓reduceIte]
    exact Nat.le_trans (Nat.add_le_add_right mallocPhysCost_416_le _) (by decide)
  · simp only [h0, ↓reduceIte]
    exact Nat.mul_le_mul_right 1081344 (growCredits_le_10_of_ne_zero h0)

theorem ratchetGrowSlots_le (cap : Nat) : ratchetGrowSlots cap ≤ 360 := by
  unfold ratchetGrowSlots
  by_cases h0 : cap = 0
  · simp only [h0, ↓reduceIte]
    exact Nat.le_trans (Nat.add_le_add_right mallocSlotsCost_416_le _) (by decide)
  · simp only [h0, ↓reduceIte]
    exact Nat.mul_le_mul_right 36 (growCredits_le_10_of_ne_zero h0)

private theorem growCredits_4_eq : growCredits 4 = 9 := by decide

attribute [local irreducible] mallocPhysCost mallocSlotsCost growCredits

private theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P A Q Frame : SepProp} {post : BitVec 64 → SepProp} (hperm : P ⊢ A ∗ Frame)
    (hstep : ReachesAt onExit pc nextPc A Q) (hcont : Reaches onExit nextPc (Q ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (ReachesAt.to_reaches (ReachesAt.frame Frame hstep) hcont)

private theorem vecProtoMessageKeyCapOwn_len_le (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (dq : Dfrac) (cap : Nat) (mks : List ProtoMessageKeyData) :
    VecProtoMessageKeyCapOwn block hdrPtr dq cap mks ⊢
      ⌜mks.length ≤ cap⌝ ∗ VecProtoMessageKeyCapOwn block hdrPtr dq cap mks := by
  dsimp only [VecProtoMessageKeyCapOwn]
  refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h.2.1 ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left h Entails.rfl

/-- Postcondition at `+0x4a4` with unified `ratchetGrowPhys` / `ratchetGrowSlots` budget preservation. -/
@[expose] def RatchetTrimPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (stackRem : Nat) : SepProp :=
  ∃ₛ rOut : MachineRegs, ∃ₛ mkCap' pa' sa' : Nat,
    ⌜rOut.sp = spF ∧ rOut.x29 = spF + 384#64 ∧ rOut.x19 = 1#64 ∧
      rOut.x21 = rIn.x21 ∧ rOut.x22 = rIn.x22 ∧ rOut.x23 = rIn.x23 ∧
      rOut.x27 = spF + 256#64 ∧ SimdCsEq rb0 rOut ∧
      ratchetGrowPhys mkCap' ≤ pa' ∧ ratchetGrowSlots mkCap' ≤ sa'⌝ ∗
    regsOwn rOut ∗ StackBelow spF stackRem ∗
    ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
    VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap'
      (((kNew :: ch.messageKeys).take maxMessageKeys).map .ofGenerator) ∗
    m.Heap pa' sa'

private theorem mul_sub_bound {a b c pa pa' : Nat}
    (hab : a ≤ b) (hp : b * c ≤ pa) (hpa' : pa - (b - a) * c ≤ pa') : a * c ≤ pa' := by
  have hsum : (b - a) * c + a * c = b * c := by rw [← Nat.add_mul, Nat.sub_add_cancel hab]
  omega

private theorem trimPost_to_ratchetTrimPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap pa sa stackRem : Nat)
    (hp : growCredits mkCap * 1081344 ≤ pa) (hs : growCredits mkCap * 36 ≤ sa) :
    TrimPost m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem ⊢
      RatchetTrimPost m rb0 rIn spF elemPtr ch kNew stackRem := by
  dsimp only [TrimPost, RatchetTrimPost]
  refine sepExists_mono fun rOut => sepExists_mono fun mkCap' =>
    sepExists_mono fun pa' => sepExists_mono fun sa' =>
      pure_sepConj_elim_left fun ⟨e1, e2, e3, e4, e5, e6, e7, e8, hcred, hpa', hsa'⟩ => ?_
  have hlen_pos : 1 ≤ (((kNew :: ch.messageKeys).take maxMessageKeys).map
      ProtoMessageKeyData.ofGenerator).length := by
    change 1 ≤ (((kNew :: ch.messageKeys).take 2000).map ProtoMessageKeyData.ofGenerator).length
    simp
  sep_rw [vecProtoMessageKeyCapOwn_len_le]
  refine pure_sepConj_elim_left fun hcap_ge => ?_
  have hmk_ne0 : mkCap' ≠ 0 := by omega
  have hgp : ratchetGrowPhys mkCap' ≤ pa' := by
    simp only [ratchetGrowPhys, hmk_ne0, ↓reduceIte]; exact mul_sub_bound hcred hp hpa'
  have hgs : ratchetGrowSlots mkCap' ≤ sa' := by
    simp only [ratchetGrowSlots, hmk_ne0, ↓reduceIte]; exact mul_sub_bound hcred hs hsa'
  exact pure_sepConj_intro_left ⟨e1, e2, e3, e4, e5, e6, e7, e8, hgp, hgs⟩ (by sep_perm)

/-- Unified `+0x3cc .. +0x4a4` prepend + `MAX_MESSAGE_KEYS` trim under `ratchetGrowPhys` / `ratchetGrowSlots`. -/
theorem mk_vec_prepend_and_trim_ratchet_3cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (rb0 rIn : MachineRegs)
    (spF elemPtr seedBuf : BitVec 64) (ch : ReceiverChain) (kNew : MessageKeyGenerator)
    (mkCap pa sa stackRem : Nat) (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hmemmove : ∀ base bufBs dstOff srcOff,
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 0x180 ≤ 2 ^ 64)
    (hstack_grow : 112 + Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) ≤ stackRem)
    (hstack_free : m.freeStackNeed ≤ stackRem)
    (helem104 : elemPtr.toNat + 104 ≤ 2 ^ 64) (hlen2000 : ch.messageKeys.length ≤ maxMessageKeys)
    (hpa_grow : ratchetGrowPhys mkCap ≤ pa) (hsa_grow : ratchetGrowSlots mkCap ≤ sa)
    (hsLen : kNew.seed.length = 32) (hsNe : seedBuf ≠ 0#64) (hsBnd : seedBuf.toNat + 32 ≤ 2 ^ 64)
    (hsp : rIn.sp = spF) (hfp : rIn.x29 = spF + 384#64)
    (hx19 : rIn.x19 = 1#64) (hx20 : rIn.x20 = seedBuf)
    (hx25 : rIn.x25 = elemPtr) (hx27 : rIn.x27 = spF + 256#64)
    (hw28 : rIn.x28.truncate 32 = kNew.counter) (hsimd : SimdCsEq rb0 rIn) :
    ReachesAt onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x3cc#64)
      (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x4a4#64)
      (ctx ∗ regsOwn rIn ∗ StackBelow spF stackRem ∗
        ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
        VecProtoMessageKeyCapOwn m.Block (elemPtr + 48#64) .full mkCap (ch.messageKeys.map .ofGenerator) ∗
        ptsTo seedBuf .full kNew.seed ∗ m.Block seedBuf 32 ∗ m.Heap pa sa)
      (RatchetTrimPost m rb0 rIn spF elemPtr ch kNew stackRem) := by
  unfold ReachesAt; dsimp only [VecProtoMessageKeyCapOwn]
  sym_open_inv as ⟨mkBuf, _, hmkLe, hmk63, hmk104_63, hmkNz, hmkAl, hmkBnd⟩
  rw [List.length_map] at hmkLe ⊢
  have ho56 : (elemPtr + 48#64) + 8#64 = elemPtr + 56#64 := by bv_omega
  have ho64 : (elemPtr + 48#64) + 16#64 = elemPtr + 64#64 := by bv_omega
  have hst_m : m.mallocStackNeed ≤ Nat.max m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) :=
    Nat.le_max_left _ _
  rw [ho56, ho64]; simp only [↓reduceIte]
  by_cases hmk0 : mkCap = 0
  · subst hmk0; simp only [↓reduceIte, emp_sepConj]
    have hlen0 : ch.messageKeys.length = 0 := by clear hpa_grow hsa_grow; omega
    have hp0 : mallocPhysCost 416 + 9 * 1081344 ≤ pa := by simpa [ratchetGrowPhys] using hpa_grow
    have hs0 : mallocSlotsCost 416 + 9 * 36 ≤ sa := by simpa [ratchetGrowSlots] using hsa_grow
    have hrem_p : growCredits 4 * 1081344 ≤ pa - mallocPhysCost 416 := by
      rw [growCredits_4_eq]; exact Nat.le_sub_of_add_le' hp0
    have hrem_s : growCredits 4 * 36 ≤ sa - mallocSlotsCost 416 := by
      rw [growCredits_4_eq]; exact Nat.le_sub_of_add_le' hs0
    refine reaches_bind_framed (Frame := ctx) (by sep_frame)
      (mk_vec_prepend_zero_3cc m rb0 rIn spF elemPtr seedBuf mkBuf ch kNew pa sa stackRem
        hpl halloc hcode hrt hm hsp_al hf_bnd (Nat.le_trans (Nat.add_le_add_left hst_m 112) hstack_grow)
        helem104 hlen0 (Nat.le_trans (Nat.le_add_right _ _) hp0) (Nat.le_trans (Nat.le_add_right _ _) hs0)
        hsLen hsNe hsBnd hsp hfp hx19 hx20 hx25 hw28 hsimd) ?_
    exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post
      (fun _ => sepConj_mono_right _ (trimPost_to_ratchetTrimPost m rb0 rIn spF elemPtr ch kNew
        4 (pa - mallocPhysCost 416) (sa - mallocSlotsCost 416) stackRem hrem_p hrem_s))
      (mk_vec_trim_2000_428 m rb0 rIn spF elemPtr ch kNew 4
        (pa - mallocPhysCost 416) (sa - mallocSlotsCost 416) stackRem
        hpl hcode hrt hm hsp_al hstack_free helem104 hlen2000 hx27))
  · have hp1 : growCredits mkCap * 1081344 ≤ pa := by simpa [ratchetGrowPhys, hmk0] using hpa_grow
    have hs1 : growCredits mkCap * 36 ≤ sa := by simpa [ratchetGrowSlots, hmk0] using hsa_grow
    refine reaches_bind_framed (Frame := ctx) (by sep_frame)
      (mk_vec_prepend_3cc m rb0 rIn spF elemPtr seedBuf ch kNew mkCap mkBuf pa sa stackRem
        hpl halloc hcode hrt hm hmemmove hsp_al hf_bnd hstack_grow helem104 hlen2000
        hmkLe hmk63 hmk104_63 hmkNz hmkAl hmkBnd hp1 hs1
        hsLen hsNe hsBnd hsp hfp hx19 hx20 hx25 hw28 hsimd) ?_
    exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post
      (fun _ => sepConj_mono_right _ (trimPost_to_ratchetTrimPost m rb0 rIn spF elemPtr ch kNew
        mkCap pa sa stackRem hp1 hs1))
      (mk_vec_trim_2000_428 m rb0 rIn spF elemPtr ch kNew mkCap pa sa stackRem
        hpl hcode hrt hm hsp_al hstack_free helem104 hlen2000 hx27))

end LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2
