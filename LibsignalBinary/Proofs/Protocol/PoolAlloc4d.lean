/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.BytesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 -- proof-setup: allow-public-import
import GeneratedLean.RuntimeAtoms
import GeneratedLean.WireAtoms
import LibsignalBinary.Proofs.Common.PoolPotentialCore
import LibsignalBinary.Proofs.Common.PoolPotentialCoreWire

/-!
# Spatial `DeserPoolHeap` Allocator & Paired Drop Contracts (`Protocol.PoolAlloc4d`)

Part of [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc4d

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec MachineRegs Reaches GName SepProp SepPersistent Entails
  ptsToUninit StackBelow regsOwn pure_intro sepExists_mono
  sepExists_sepConj_right pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_right sepConj_elim_left sepConj_elim_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngIface MallocngDepsIfaceAt
  mkMallocngIfaceGib2 MallocngBlock MallocngHeapPAt MallocngHeapPAt_mono maxMallocReqAt
  mallocOpenPoolStepSpecAt freeBlockStepSpec freeBlockStepSpec_frameX16 freeBlockStepSpec_frameX30
  malloc_open_pool_step_sym_ok_at free_block_pq_sym_ok_at)
open VerifiedLibraries.Mallocng.Pure (MallocngState MMAP_THRESHOLD
  mallocPhysCost mallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (rustAllocSym rustDeallocSym rdlAllocSym rdlDeallocSym
  rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom
  rust_alloc_shim_tail_jump26_sym_ok)
open LibsignalBinary.Generated.Runtime (rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom
  rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom)
open LibsignalBinary.Generated.Wire (rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Wire.BytesDefs (WireBytesPlacement WireBytesLoadedCtx promotableEvenDropSym)
open LibsignalBinary.Proofs.Spqr.Varint (decodeVarintSlowAtom spqrDecodeVarintSlowSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Common.PoolPotentialCore (gib2Pool_ctx_atoms)
open LibsignalBinary.Proofs.Common.PoolPotentialCoreWire (decodeVarintSlow_reheap)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4a (slotReqWeight slotReqCnt)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4b1 (DeserPoolPred deserPoolPred_shiftMono
  deserPoolPred_pe_se_floor deserPoolPred_slotted_grow deserPoolPred_mmap_step
  deserPoolPred_free_step)
open LibsignalBinary.Proofs.Protocol.PoolAlloc4c1 (DeserPoolHeap)

/-! ## 1. External `Wire` & `Spqr` Lifting to Arbitrary `MallocngIface` -/

theorem protocolExtWire_reheap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m m' : MallocngIface onExit pl}
    (hwire : ProtocolExtWire onExit pl ctx m)
    (hwireMod : WireSatisfiesModule pl) (hwireCtx : ctx ⊢ WireLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm' : ctx ⊢ m'.Ctx) (h64 : 64 ≤ m'.reallocStackNeed) :
    ProtocolExtWire onExit pl ctx m' :=
  LibsignalBinary.Proofs.Common.PoolPotentialCoreWire.protocolExtWire_reheap
    hwire hwireMod hwireCtx hplR hrt hm' h64

theorem decodeVarintSlowOk_of_atom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m' : MallocngIface onExit pl}
    (hwire' : ProtocolExtWire onExit pl ctx m')
    (hcode : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl)
    (hsym : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id := by decide)
    (hven : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none := by decide) :
    DecodeVarintSlowOk onExit pl ctx m' :=
  decodeVarintSlow_reheap hwire' hcode hsym hven

/-! ## 2. Spatial `rust_alloc`, `rust_dealloc`, & Paired Slotted `alloc + drop` -/

@[expose] def allocRemW (remW req : Nat) : Nat :=
  if req < MMAP_THRESHOLD then remW - slotReqWeight req else remW

@[expose] def allocRemCnt (remCnt req : Nat) : Nat :=
  if req < MMAP_THRESHOLD then remCnt - slotReqCnt req else remCnt

@[expose] def allocLiveMp (liveMp req : Nat) : Nat :=
  if req < MMAP_THRESHOLD then liveMp else liveMp + freePhysRefund req

@[expose] def allocRemMp (remMp req : Nat) : Nat :=
  if req < MMAP_THRESHOLD then remMp else remMp - freePhysRefund req

@[expose] def allocLiveMc (liveMc req : Nat) : Nat :=
  if req < MMAP_THRESHOLD then liveMc else liveMc + 1

@[expose] def allocRemMc (remMc req : Nat) : Nat :=
  if req < MMAP_THRESHOLD then remMc else remMc - 1

@[expose] def freeLiveMp (liveMp req : Nat) : Nat :=
  if MMAP_THRESHOLD ≤ req then liveMp - freePhysRefund req else liveMp

@[expose] def freeRemMp (remMp req : Nat) : Nat :=
  if MMAP_THRESHOLD ≤ req then remMp + freePhysRefund req else remMp

@[expose] def freeLiveMc (liveMc req : Nat) : Nat :=
  if MMAP_THRESHOLD ≤ req then liveMc - 1 else liveMc

@[expose] def freeRemMc (remMc req : Nat) : Nat :=
  if MMAP_THRESHOLD ≤ req then remMc + 1 else remMc

@[expose] def DeserAllocBudgetOk (req paFloor saFloor remW remCnt remMp remMc : Nat) : Prop :=
  1 ≤ req ∧ req ≤ 4194304 ∧ 1085440 ≤ paFloor ∧ 64 ≤ saFloor ∧
  (req < MMAP_THRESHOLD → slotReqWeight req ≤ remW ∧ slotReqCnt req ≤ remCnt) ∧
  (MMAP_THRESHOLD ≤ req → freePhysRefund req ≤ remMp ∧ 1 ≤ remMc)

@[expose] def rdlAllocDeserSpec (γ : GName) (pl : LinkPlacement) (req : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) : AbiSpec where
  stackNeed := 4880
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req ∧
      DeserAllocBudgetOk req paFloor saFloor remW remCnt remMp remMc⌝ ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      (allocRemW remW req) (allocRemCnt remCnt req) remSlack
      (allocLiveMp liveMp req) (allocRemMp remMp req)
      (allocLiveMc liveMc req) (allocRemMc remMc req) 0 0

#derive_abi_frames rdlAllocDeserSpec

attribute [local simp] freeBlockStepSpec_frameX16 freeBlockStepSpec_frameX30

theorem abiCallOk_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec}
    (hok : AbiCallOk onExit entry ctx spec)
    (hstack : spec.stackNeed ≤ spec'.stackNeed)
    (hpre : ∀ rb, spec'.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ spec'.post rb rb') :
    AbiCallOk onExit entry ctx spec' :=
  AbiCallOk.conseq hstack hpre hpost hok

theorem abiCallOk_conseq_with_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec spec' : AbiSpec} {φ : MachineRegs → Prop}
    (hok : AbiCallOk onExit entry ctx spec)
    (hstack : spec.stackNeed ≤ spec'.stackNeed)
    (hφ : ∀ rb, spec'.pre rb ⊢ ⌜φ rb⌝)
    (hpre : ∀ rb, φ rb → (spec'.pre rb ⊢ spec.pre rb))
    (hpost : ∀ rb rb', φ rb → (spec.post rb rb' ⊢ spec'.post rb rb')) :
    AbiCallOk onExit entry ctx spec' := by
  intro rb cap hsp hcap
  refine Reaches.assert_pure (φ := φ rb)
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (hφ rb)))) fun hrb => ?_
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ (hpre rb hrb)))) ?_
  refine Reaches.mono_post (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hrb))))) ?_
  exact hok rb cap hsp (Nat.le_trans hstack hcap)

theorem abiCallOk_sepExists_pre {α : Type} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {need : Nat}
    {preF : α → MachineRegs → SepProp} {post : MachineRegs → MachineRegs → SepProp}
    (h : ∀ a, AbiCallOk onExit entry ctx { stackNeed := need, pre := preF a, post := post }) :
    AbiCallOk onExit entry ctx { stackNeed := need, pre := fun rb => ∃ₛ a, preF a rb, post := post } := by
  intro rb cap hsp hcap; dsimp only
  rw [sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left fun a => h a rb cap hsp hcap

private theorem deser_alloc_pe_se_ok {gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc req : Nat}
    {st : MallocngState} {pe se : Nat}
    (hb : DeserAllocBudgetOk req paFloor saFloor remW remCnt remMp remMc)
    (hP : DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc st 0 pe 0 se) :
    mallocPhysCost req ≤ pe ∧ mallocSlotsCost req ≤ se := by
  obtain ⟨_, _, hpfl, hsfl, _, hmmap⟩ := hb
  obtain ⟨hpe, hse⟩ := deserPoolPred_pe_se_floor hP
  by_cases hlt : req < MMAP_THRESHOLD
  · have hmp : mallocPhysCost req ≤ 1081344 := by
      unfold mallocPhysCost; simp only [hlt, ↓reduceIte, Nat.min_def]; split <;> omega
    have hms : mallocSlotsCost req = 32 := by unfold mallocSlotsCost; simp [hlt]
    exact ⟨by omega, by omega⟩
  · obtain ⟨hf_le, _⟩ := hmmap (by omega)
    have hmp : mallocPhysCost req = freePhysRefund req + 16384 := by unfold mallocPhysCost freePhysRefund; simp [hlt]
    have hms : mallocSlotsCost req ≤ 32 := by unfold mallocSlotsCost; split <;> omega
    rw [hmp]; exact ⟨by omega, by omega⟩

@[expose] def mallocPtrOutSpec (φ : Nat → Prop) (heapIn : SepProp)
    (postPtr : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := 4880
  pre := fun rb => ⌜φ rb.x0.toNat⌝ ∗ heapIn
  post := fun _ rb' => postPtr rb'.x0

#derive_abi_frames mallocPtrOutSpec

theorem rust_alloc_of_malloc_ptr_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {φ : Nat → Prop} {heapIn : SepProp} {postPtr : BitVec 64 → SepProp}
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hφ_bnd : ∀ r, φ r → 1 ≤ r ∧ r ≤ 4194304)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx (mallocPtrOutSpec φ heapIn postPtr)) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      { stackNeed := 4880
        pre := fun rb => ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧ φ rb.x0.toNat⌝ ∗ heapIn
        post := fun _ rb' => postPtr rb'.x0 } := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlAllocSym)
    hplR.sym_rust_alloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_alloc ?_
  rw [hplR.sym_rdl_alloc]; have hven := hplR.ven_rdl_alloc
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only
  refine Reaches.mono_pre (P' :=
      ⌜rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧ φ rb.x0.toNat⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 4880 ∗ heapIn))
    (by sep_perm) (Reaches.pure_left fun ⟨hal16, halReq, hpure_m⟩ => ?_)
  obtain ⟨h1, h4m⟩ := hφ_bnd rb.x0.toNat hpure_m
  sym_steps; sym_branch hbr1
  · exfalso; simp [BitVec.lt_def] at hbr1; omega
  · sym_steps; sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps; sym_call hmalloc

theorem rust_alloc_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (req gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocDeserSpec γ pl req gid0 uCap wCap maxExtra paFloor saFloor
        remW remCnt remSlack liveMp remMp liveMc remMc) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps
  let φ (r : Nat) : Prop := r = req ∧ DeserAllocBudgetOk req paFloor saFloor remW remCnt remMp remMc
  let heapIn := DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
    remW remCnt remSlack liveMp remMp liveMc remMc 0 0
  let postPtr (ptr : BitVec 64) : SepProp :=
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ MallocngBlock γ ptr req ∗
    DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
      (allocRemW remW req) (allocRemCnt remCnt req) remSlack
      (allocLiveMp liveMp req) (allocRemMp remMp req)
      (allocLiveMc liveMc req) (allocRemMc remMc req) 0 0
  have hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx (mallocPtrOutSpec φ heapIn postPtr) := by
    have hmalloc0 := malloc_open_pool_step_sym_ok_at (vg := .gib2)
      (P := DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc)
      (Q := DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
        (allocRemW remW req) (allocRemCnt remCnt req) remSlack
        (allocLiveMp liveMp req) (allocRemMp remMp req) (allocLiveMc liveMc req) (allocRemMc remMc req))
      (reqCond := φ) (γ := γ) hplM deps hm
      (fun _ _ _ r _ _ ⟨hr_eq, hb⟩ _ hP => hr_eq ▸ deser_alloc_pe_se_ok hb hP)
      (fun _ _ _ _ r _ _ hr1 hr_lt ⟨hr_eq, hb⟩ hinv _ hP hstep => by
        subst hr_eq; obtain ⟨hw, hc⟩ := hb.2.2.2.2.1 hr_lt
        simp only [allocRemW, allocRemCnt, allocLiveMp, allocRemMp, allocLiveMc, allocRemMc, hr_lt, ↓reduceIte]
        exact deserPoolPred_slotted_grow hr1 hr_lt hw hc hinv hP (by rwa [Nat.zero_add, Nat.zero_add]))
      (fun _ _ _ _ _ r _ _ hge _ ⟨hr_eq, hb⟩ _ _ hP hstep => by
        subst hr_eq; have hnlt : ¬ r < MMAP_THRESHOLD := by omega
        obtain ⟨hmp, hmc⟩ := hb.2.2.2.2.2 hge
        simp only [allocRemW, allocRemCnt, allocLiveMp, allocRemMp, allocLiveMc, allocRemMc, hnlt, ↓reduceIte]
        exact deserPoolPred_mmap_step hge hmp hmc hP (by rwa [Nat.zero_add, Nat.zero_add]))
      (hmeta_guard := by intros; simp [VerifiedLibraries.Mallocng.metaShiftGuardAt_gib2])
      (hva_guard := by intros; trivial)
    exact abiCallOk_conseq_with_pre hmalloc0 (φ := fun r => φ r.x0.toNat) (Nat.le_refl _)
      (fun _ => Entails.trans (sepConj_elim_left _ _) (AtomSep.pure_elim pure_intro))
      (fun _ ⟨_, hb⟩ => by
        dsimp only [mallocPtrOutSpec, mallocOpenPoolStepSpecAt, heapIn, DeserPoolHeap]
        have := hb.1; have := hb.2.1; have : 4194304 ≤ maxMallocReqAt .gib2 := by decide
        exact pure_sepConj_elim_left fun hφ => pure_sepConj_intro_left ⟨by omega, by omega, hφ⟩ Entails.rfl)
      (fun _ _ ⟨hr, _⟩ => by dsimp only [mallocOpenPoolStepSpecAt, postPtr, DeserPoolHeap]; rw [hr]; exact Entails.rfl)
  refine abiCallOk_conseq (rust_alloc_of_malloc_ptr_ok hplR hrt (fun r ⟨hr, hb⟩ => ⟨hr ▸ hb.1, hr ▸ hb.2.1⟩) hmalloc)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
  dsimp only [rdlAllocDeserSpec, φ]
  exact pure_sepConj_elim_left fun ⟨hx0, hal16, halReq, hb⟩ =>
    pure_sepConj_intro_left ⟨hal16, hx0.symm ▸ halReq, hx0, hb⟩ Entails.rfl

@[expose] def evenDropStepSpec (heapIn heapOut : SepProp) (block : BitVec 64 → Nat → SepProp)
    (dataVal slicePtr : BitVec 64) (off len : Nat) : AbiSpec where
  stackNeed := 48 + 1680
  pre := fun rb =>
    let origPtr := dataVal &&& 0xfffffffffffffffe#64
    let cap := off + len
    ⌜rb.x0 = dataVal ∧ rb.x1 = slicePtr ∧ rb.x2 = BitVec.ofNat 64 len ∧
      dataVal.getLsbD 0 = true ∧ origPtr ≠ 0#64 ∧
      slicePtr = origPtr + BitVec.ofNat 64 off ∧
      1 ≤ cap ∧ cap < 2 ^ 63 ∧ origPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    ptsToUninit origPtr cap ∗ block origPtr cap ∗ heapIn
  post := fun _ _ => heapOut

#derive_abi_frames evenDropStepSpec

private theorem rust_dealloc_of_free_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx spec := by
  have hshim : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  refine rust_alloc_shim_tail_jump26_sym_ok (targetSym := rdlDeallocSym)
    hplR.sym_rust_dealloc hshim (by decide) (by decide) (by decide) hplR.ven_rust_dealloc ?_
  exact rust_alloc_shim_tail_jump26_sym_ok (targetSym := "free")
    hplR.sym_rdl_dealloc hrdl (by decide) (by decide) (by decide) hplR.ven_rdl_dealloc hfree

theorem promotable_even_drop_of_free_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heapIn heapOut : SepProp} {block : BitVec 64 → Nat → SepProp}
    (dataVal slicePtr : BitVec 64) (off len : Nat)
    (hplB : WireBytesPlacement pl) (hbCtx : ctx ⊢ WireBytesLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockStepSpec (fun _ _ => heapIn) (fun _ _ => heapOut) block
        (dataVal &&& 0xfffffffffffffffe#64) (off + len) 0 0 1680)) :
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (evenDropStepSpec heapIn heapOut block dataVal slicePtr off len) := by
  rw [hplB.sym_promotable_even_drop]
  have hcode : ctx ⊢ CodeAtomLoaded rNvNtCs4UbzI4zCyis_5bytes5bytes20promotable_even_dropAtom pl :=
    Entails.trans hbCtx (by unfold WireBytesLoadedCtx; sep_cancel)
  have hven := hplB.ven_even_drop_dealloc3
  have hdealloc := rust_dealloc_of_free_sym_ok hplR hrt hfree
  apply AbiCallOk.of_exact_stack; intro rb _hsp; dsimp only [evenDropStepSpec]
  sym_open_inv as ⟨hx0, hx1, hx2, hbit0, hnz, hsl, hcap1, hcap63, horig_bnd⟩
  subst hsl hx0
  have hcap_b63 : (BitVec.ofNat 64 (off + len)).getLsbD 63 = false := by
    rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hcap63]
  sym_stack_alloc 48; sym_steps
  rw [hx1, hx2, show ((rb.x0 &&& 0xfffffffffffffffe#64) + BitVec.ofNat 64 off) -
      (rb.x0 &&& 0xfffffffffffffffe#64) = BitVec.ofNat 64 off by rw [BitVec.add_comm, BitVec.add_sub_cancel]]
  have hnc : ¬ ((BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 len).toNat ≥ 2 ^ 64) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hsum : BitVec.ofNat 64 off + BitVec.ofNat 64 len = BitVec.ofNat 64 (off + len) := (BitVec.ofNat_add off len).symm
  sym_branch hbr_ovf
  · exfalso; simp only [decide_eq_true_eq] at hbr_ovf; omega
  · rw [hsum]; sym_steps; sym_stack_free
    have hpure_f : (rb.x0 &&& 0xfffffffffffffffe#64) ≠ 0#64 := hnz
    sym_call hdealloc

theorem promotable_even_drop_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplB : WireBytesPlacement pl) (hbCtx : ctx ⊢ WireBytesLoadedCtx pl)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (dataVal slicePtr : BitVec 64) (off len : Nat)
    (gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack liveMp remMp liveMc remMc : Nat)
    (hlive : MMAP_THRESHOLD ≤ off + len → freePhysRefund (off + len) ≤ liveMp ∧ 1 ≤ liveMc) :
    AbiCallOk onExit (pl.symAddr promotableEvenDropSym) ctx
      (evenDropStepSpec
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0)
        (DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack (freeLiveMp liveMp (off + len)) (freeRemMp remMp (off + len))
          (freeLiveMc liveMc (off + len)) (freeRemMc remMc (off + len)) 0 0)
        (MallocngBlock γ) dataVal slicePtr off len) := by
  obtain ⟨_, _, hwf, hlf, hnf, hsc, _, hdc, hnl⟩ :=
    gib2Pool_ctx_atoms muslDeps auxvPtr pairs randPtr rand16 secureByte
  refine promotable_even_drop_of_free_ok dataVal slicePtr off len hplB hbCtx hplR hrt ?_
  have hfb := free_block_pq_sym_ok_at (vg := .gib2)
    (P := DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor remW remCnt remSlack liveMp remMp liveMc remMc)
    (Q := DeserPoolPred gid0 uCap wCap maxExtra paFloor saFloor
      remW remCnt remSlack (freeLiveMp liveMp (off + len)) (freeRemMp remMp (off + len))
      (freeLiveMc liveMc (off + len)) (freeRemMc remMc (off + len)))
    (γ := γ) hplM (MallocngDepsIfaceAt.ofMuslAllocVmaDeps muslDeps)
    (Entails.trans hm hwf) (Entails.trans hm hlf) (Entails.trans hm hnf)
    (Entails.trans hm hsc) (Entails.trans hm hnl) (Entails.trans hm hdc)
    (dataVal &&& 0xfffffffffffffffe#64) (off + len) 0 0
    (fun _ _ _ _ _ _ _ _ _ hgPos hidx hinv _ hP hsl _ hpost => by
      have hf := deserPoolPred_free_step hgPos hidx hinv hP hsl hpost; dsimp only at hf
      by_cases hge : MMAP_THRESHOLD ≤ off + len
      · obtain ⟨hmp, hmc⟩ := hlive hge
        simp only [freeLiveMp, freeRemMp, freeLiveMc, freeRemMc, hge, ↓reduceIte,
          Nat.min_eq_right hmp, Nat.min_eq_right hmc] at hf ⊢; exact hf
      · simp only [freeLiveMp, freeRemMp, freeLiveMc, freeRemMc, hge, ↓reduceIte] at hf ⊢; exact hf)
  refine AbiCallOk.conseq ?_ (fun rb => ?_) (fun _ _ => ?_) hfb
  · exact Nat.le_refl 1680
  · exact @Entails.rfl
      (⌜rb.x0 = (dataVal &&& 0xfffffffffffffffe#64) ∧ (dataVal &&& 0xfffffffffffffffe#64) ≠ 0#64⌝ ∗
        ptsToUninit (dataVal &&& 0xfffffffffffffffe#64) (off + len) ∗
        MallocngBlock γ (dataVal &&& 0xfffffffffffffffe#64) (off + len) ∗
        DeserPoolHeap γ pl gid0 uCap wCap maxExtra paFloor saFloor
          remW remCnt remSlack liveMp remMp liveMc remMc 0 0)
  · dsimp only [freeBlockStepSpec, DeserPoolHeap]
    exact MallocngHeapPAt_mono (deserPoolPred_shiftMono _ _ _ _ _ _ _ _ _ _ _ _ _) (Nat.zero_le _) (Nat.zero_le _)

end LibsignalBinary.Proofs.Protocol.PoolAlloc4d
