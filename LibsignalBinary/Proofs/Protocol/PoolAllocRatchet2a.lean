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
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHmac -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.ConsumeMessageKey.ModelProofs.AdvanceAndFrame

/-!
# Pooled `+0x360 .. +0x50c` `advance_chain` Loop on `RatchetPoolHeap` (`Protocol.PoolAllocRatchet2a`)

Part of [LibsignalBinary](../../../README.md).

Instantiates `DoubleRatchet2h.store_skipped_and_step_gen_360`, `advance_chain_iter_gen_360`,
and `advance_chain_loop_some_gen_360` to `RatchetPoolHeap` (`64 MiB` / `32,768` VMA slots
under `rs.maxForwardJumps ≤ 25000`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac GName MachineRegs StackBelow SepProp SepPersistent Entails
  Reaches ReachesAt regsOwn emp ptsTo ptsToU32 ptsToUninit sepExists_mono sepExists_sepConj_left
  sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memmoveInBufSpec)
open VerifiedLibraries.Mallocng (MallocngIface MallocngPlacement MallocngBlock mkMallocngIfaceGib2
  mallocNonOomSpec reallocNullNonOomSpec reallocGrowSpec freeBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.RustStd (divergeSpec)
open CryptoGames.LibsignalSession (ShaCompress PublicKey ChainKey ReceiverChain RatchetState
  MessageType maxMessageKeys)
open CryptoVerification.SessionModel (ChainsOk chainStepN skippedKeys)
open CryptoVerification.SessionModel.AdvanceAndFrame (index_toNat_add_sub_eq
  consumeMessageKey_panic_iff_thm)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym optionExpectFailedSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (PublicKeyAt ChainKeyAt RatchetStateOwn)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmacSha256Atom hmacSha256Spec)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (findRecvChainIdxAtom
  ratchetConsumeMessageKeyAtom findReceiverChainIndexSpec findIdx_lt_length)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (ratchetConsumeMkPhysNeed
  ratchetConsumeMkSlotsNeed)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h (reallocPhysCost_20000_eq
  reallocSlotsCost_20000_eq optionExpectAtSpec optionExpectAt_of_hook
  advance_chain_panic_none_at_360 StepIterRegs StepIterStateGen seed32AllocSpec
  store_skipped_and_step_gen_360 advance_chain_iter_gen_360 advance_chain_loop_some_gen_360)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 (RatchetPoolHeap enter_ratchetPoolHeap
  ratchetPoolHeap_seed_mono exit_ratchetPoolHeap ratchetPoolCtx mkRatchetPoolIface
  mkRatchetPoolIface_block mkRatchetPoolIface_heap mkRatchetPoolIface_mallocStackNeed
  mkRatchetPoolIface_reallocStackNeed mkRatchetPoolIface_freeStackNeed
  rust_alloc_seed32_ratchetPool_ok ratchetGrowPhys ratchetGrowSlots
  ratchetGrowPhys_le ratchetGrowSlots_le RatchetTrimPost mk_vec_prepend_and_trim_ratchet_3cc)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom)

/-! ## 1. Cost Constants & Local Framing Helpers -/

private theorem mp32_eq : mallocPhysCost 32 = 132608 := by decide
private theorem ms32_eq : mallocSlotsCost 32 = 32 := by decide
private theorem mp36_le : mallocPhysCost 36 ≤ 262144 := by decide
private theorem ms36_le : mallocSlotsCost 36 ≤ 32 := by decide

attribute [local irreducible]
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost

/-- Frames an invariant resource `R : SepProp` onto `spec₀` and weakens into `spec₁`. -/
theorem abiCallOk_frame_conseq {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec₀ spec₁ : AbiSpec} (R : SepProp)
    (hok : AbiCallOk onExit entry ctx spec₀)
    (hstack : spec₀.stackNeed ≤ spec₁.stackNeed)
    (hpre : ∀ rb, spec₁.pre rb ⊢ spec₀.pre rb ∗ R)
    (hpost : ∀ rb rb', spec₀.post rb rb' ∗ R ⊢ spec₁.post rb rb') :
    AbiCallOk onExit entry ctx spec₁ :=
  AbiCallOk.conseq (spec := spec₀.frame R) hstack hpre hpost (AbiCallOk.frame R hok)

/-- Attaches an invariant frame `R : SepProp` onto `m.Heap` and `m.HeapCore` while preserving
`Ctx`, `Block`, and all stack-need fields by `rfl`. -/
@[expose] def mallocngWithFrame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (R : SepProp) : MallocngIface onExit pl where
  Ctx := m.Ctx
  isPers := m.isPers
  Heap := fun pa sa => m.Heap pa sa ∗ R
  HeapCore := fun pa sa => m.HeapCore pa sa ∗ R
  Block := m.Block
  heap_eq_errno_sep := fun pa sa => by
    rw [m.heap_eq_errno_sep pa sa, sepConj_assoc]
  Heap_mono := fun hp hs => sepConj_mono_left R (m.Heap_mono hp hs)
  HeapCore_mono := fun hp hs => sepConj_mono_left R (m.HeapCore_mono hp hs)
  mallocStackNeed := m.mallocStackNeed
  reallocStackNeed := m.reallocStackNeed
  freeStackNeed := m.freeStackNeed
  mallocStackNeed_le := m.mallocStackNeed_le
  reallocStackNeed_le := m.reallocStackNeed_le
  freeStackNeed_le := m.freeStackNeed_le
  malloc_ok := fun pa sa => abiCallOk_frame_conseq R (m.malloc_ok pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [mallocNonOomSpec]; sep_perm))
    (fun _ _ => Entails.of_eq (by dsimp only [mallocNonOomSpec]; sep_perm))
  libc_malloc_impl_ok := fun pa sa => abiCallOk_frame_conseq R (m.libc_malloc_impl_ok pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [mallocNonOomSpec]; sep_perm))
    (fun _ _ => Entails.of_eq (by dsimp only [mallocNonOomSpec]; sep_perm))
  realloc_null_ok := fun pa sa => abiCallOk_frame_conseq R (m.realloc_null_ok pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [reallocNullNonOomSpec]; sep_perm))
    (fun _ _ => Entails.of_eq (by dsimp only [reallocNullNonOomSpec]; sep_perm))
  libc_realloc_null_ok := fun pa sa => abiCallOk_frame_conseq R (m.libc_realloc_null_ok pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [reallocNullNonOomSpec]; sep_perm))
    (fun _ _ => Entails.of_eq (by dsimp only [reallocNullNonOomSpec]; sep_perm))
  realloc_ok := fun ptr bs oldReq pa sa => abiCallOk_frame_conseq R (m.realloc_ok ptr bs oldReq pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [reallocGrowSpec]; sep_perm))
    (fun _ _ => Entails.of_eq (by dsimp only [reallocGrowSpec]; sep_perm))
  libc_realloc_ok := fun ptr bs oldReq pa sa => abiCallOk_frame_conseq R (m.libc_realloc_ok ptr bs oldReq pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [reallocGrowSpec]; sep_perm))
    (fun _ _ => Entails.of_eq (by dsimp only [reallocGrowSpec]; sep_perm))
  free_ok := fun refund pa sa => abiCallOk_frame_conseq R (m.free_ok refund pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [freeBudgetSpec]; sep_perm)) (fun _ _ => Entails.rfl)
  libc_free_ok := fun refund pa sa => abiCallOk_frame_conseq R (m.libc_free_ok refund pa sa) (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [freeBudgetSpec]; sep_perm)) (fun _ _ => Entails.rfl)

section FrameSimp
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl) (R : SepProp)
@[simp] theorem mallocngWithFrame_ctx : (mallocngWithFrame m R).Ctx = m.Ctx := rfl
@[simp] theorem mallocngWithFrame_heap (pa sa : Nat) : (mallocngWithFrame m R).Heap pa sa = (m.Heap pa sa ∗ R) := rfl
@[simp] theorem mallocngWithFrame_heapCore (pa sa : Nat) : (mallocngWithFrame m R).HeapCore pa sa = (m.HeapCore pa sa ∗ R) := rfl
@[simp] theorem mallocngWithFrame_block : (mallocngWithFrame m R).Block = m.Block := rfl
@[simp] theorem mallocngWithFrame_mallocStackNeed : (mallocngWithFrame m R).mallocStackNeed = m.mallocStackNeed := rfl
@[simp] theorem mallocngWithFrame_reallocStackNeed : (mallocngWithFrame m R).reallocStackNeed = m.reallocStackNeed := rfl
@[simp] theorem mallocngWithFrame_freeStackNeed : (mallocngWithFrame m R).freeStackNeed = m.freeStackNeed := rfl
end FrameSimp

theorem hmacSha256_frame_left {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {F : ShaCompress} {shaInv extra : SepProp}
    {sretPtr keyPtr dataPtr : BitVec 64} {dqKey dqData : Dfrac} {key data : List (BitVec 8)}
    (hok : AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
      (hmacSha256Spec F shaInv sretPtr keyPtr dataPtr dqKey dqData key data)) :
    AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
      (hmacSha256Spec F (extra ∗ shaInv) sretPtr keyPtr dataPtr dqKey dqData key data) :=
  abiCallOk_frame_conseq extra hok (Nat.le_refl _)
    (fun _ => Entails.of_eq (by dsimp only [hmacSha256Spec]; sep_perm))
    (fun _ _ => Entails.of_eq (by dsimp only [hmacSha256Spec]; sep_perm))

theorem non_loop_budget_le_pool (rs : RatchetState) (ck : ChainKey) (counter : BitVec 32)
    (hnloop : ¬ (ck.index < counter ∧ (counter - ck.index).toNat ≤ rs.maxForwardJumps)) :
    ratchetConsumeMkPhysNeed rs ck counter ≤ 67108864 ∧
    ratchetConsumeMkSlotsNeed rs ck counter ≤ 32768 := by
  by_cases hlt : counter < ck.index
  · simp only [ratchetConsumeMkPhysNeed, ratchetConsumeMkSlotsNeed, hlt, ↓reduceIte]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · by_cases hjmp : rs.maxForwardJumps < (counter - ck.index).toNat
    · simp only [ratchetConsumeMkPhysNeed, ratchetConsumeMkSlotsNeed, hlt, hjmp, ↓reduceIte]
      exact ⟨Nat.le_trans mp36_le (by decide), Nat.le_trans ms36_le (by decide)⟩
    · have hjle : (counter - ck.index).toNat ≤ rs.maxForwardJumps := Nat.le_of_not_lt hjmp
      have hnl2 : ¬ (ck.index < counter) := fun h => hnloop ⟨h, hjle⟩
      have heq : counter = ck.index := by bv_omega
      have hj0 : (counter - ck.index).toNat = 0 := by subst heq; simp
      simp only [ratchetConsumeMkPhysNeed, ratchetConsumeMkSlotsNeed, hlt, hj0, Nat.not_lt_zero, ↓reduceIte]
      exact ⟨by rw [mp32_eq, reallocPhysCost_20000_eq]; decide,
             by rw [ms32_eq, reallocSlotsCost_20000_eq]; decide⟩

private theorem floor_add_le {avail pool c1 c2 : Nat}
    (hpool : pool ≤ avail) (hcost : c1 + c2 ≤ pool) :
    ((avail - pool) + c1) + c2 ≤ avail := by omega

private theorem hm_to_ratchetPool {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 paFloor saFloor rem : Nat) :
    ctx ⊢ (mkRatchetPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ gid0 paFloor saFloor rem).Ctx :=
  hm

/-! ## 2. Pooled `advance_chain` Loop via `DoubleRatchet2h` Generic Combinators -/

set_option hygiene false in
local macro "gib2Raw" : term =>
  `(mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)

set_option hygiene false in
local macro "loop_360_thm" name:ident pan:bracketedBinder " := " body:term : command =>
  `(theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx]
      (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
      (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
      (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
      (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
      (rb0 rL : MachineRegs) (spF rsPtr theirEkPtr ckPtr : BitVec 64)
      (dqEk : Dfrac) (rs : RatchetState) (theirEk : PublicKey)
      (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType)
      (physAvail slotsAvail panicStack stackRem : Nat) (Frame : SepProp) (post : BitVec 64 → SepProp)
      (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
      (hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl)
      (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ (gib2Raw).Ctx)
      (hhmac : ∀ sretPtr keyPtr dataPtr dqKey dqData key data,
        AbiCallOk onExit (pl.atomAddr hmacSha256Atom.id) ctx
          (hmacSha256Spec F heapFrame sretPtr keyPtr dataPtr dqKey dqData key data))
      (hfindIdx : ∀ bufPtr dqRs rcs,
        AbiCallOk onExit (pl.atomAddr findRecvChainIdxAtom.id) ctx
          (findReceiverChainIndexSpec (gib2Raw).Block bufPtr theirEkPtr dqRs dqEk rcs theirEk))
      (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
      $pan
      (hsp_al : spF.toNat % 16 = 0) (hf_bnd : spF.toNat + 384 ≤ 2 ^ 64)
      (hstack_hmac : 5120 ≤ stackRem)
      (hstack_grow : 112 + Nat.max 4880 (Nat.max 64 4960) ≤ stackRem)
      (hstack_free : 1680 ≤ stackRem) (hstack_panic : 240 + panicStack ≤ stackRem)
      (hlt : ck.index < counter) (hjump_le : (counter - ck.index).toNat ≤ rs.maxForwardJumps)
      (hmaxJumps : rs.maxForwardJumps ≤ 25000) (hchains : ChainsOk rs)
      (hpa_pool : 67108864 ≤ physAvail) (hsa_pool : 32768 ≤ slotsAvail)
      (hregs : StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr ck.index rL)
      (hcont : ∀ (ci : Nat) (ch0 : ReceiverChain) (r50c : MachineRegs),
        rs.findReceiverChainIndex theirEk = some ci → rs.receiverChains[ci]? = some ch0 →
        StepIterRegs rb0 spF rsPtr theirEkPtr ckPtr counter r50c →
        let m := mallocngWithFrame gib2Raw heapFrame
        Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x50c#64)
          (ctx ∗ regsOwn r50c ∗ StackBelow spF stackRem ∗
            ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
            ptsToU32 (spF + 124#64) .full counter ∗
            ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
            RatchetStateOwn m.Block rsPtr .full
              { rs with receiverChains := (rs.receiverChains.set ci
                  { ch0 with messageKeys := (skippedKeys F (counter - ck.index).toNat ck ++ ch0.messageKeys).take maxMessageKeys }) } ∗
            PublicKeyAt theirEkPtr dqEk theirEk ∗
            ChainKeyAt ckPtr .full (chainStepN F (counter - ck.index).toNat ck) ∗
            m.Heap ((physAvail - 67108864) + 2 * mallocPhysCost 32)
              ((slotsAvail - 32768) + 2 * mallocSlotsCost 32) ∗
            (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
               abortPre else emp) ∗ Frame) post) :
      let m := mallocngWithFrame gib2Raw heapFrame
      Reaches onExit (pl.atomAddr ratchetConsumeMessageKeyAtom.id + 0x360#64)
        (ctx ∗ regsOwn rL ∗ StackBelow spF stackRem ∗
          ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
          ptsToU32 (spF + 124#64) .full counter ∗
          ptsToUninit (spF + 160#64) 32 ∗ ptsToUninit (spF + 256#64) 32 ∗
          RatchetStateOwn m.Block rsPtr .full rs ∗ PublicKeyAt theirEkPtr dqEk theirEk ∗
          ChainKeyAt ckPtr .full ck ∗ m.Heap physAvail slotsAvail ∗
          (if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
             abortPre else emp) ∗ Frame) post := $body)

loop_360_thm pooled_advance_chain_loop_at_360
    (hexpect : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
        (optionExpectAtSpec (mallocngWithFrame gib2Raw heapFrame).Heap (240 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id) 47
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
          (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) abortPre)) := by
  intro m
  set jump := (counter - ck.index).toNat
  have hle : ck.index ≤ counter := BitVec.le_of_lt hlt
  have hjump_pos : 1 ≤ jump := by
    dsimp only [jump]; rw [BitVec.lt_def] at hlt
    have hadd := index_toNat_add_sub_eq ck counter hle; omega
  cases hci_opt : rs.findReceiverChainIndex theirEk with
  | none =>
    have hp_iff : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic :=
      (consumeMessageKey_panic_iff_thm F rs theirEk ck counter msgType).mpr ⟨hle, hjump_le, Or.inr hci_opt⟩
    have hexp := hexpect hp_iff; simp only [hp_iff, ↓reduceIte]
    have hpa32 : mallocPhysCost 32 ≤ physAvail :=
      Nat.le_trans (by rw [mp32_eq]; decide : mallocPhysCost 32 ≤ 67108864) hpa_pool
    have hsa32 : mallocSlotsCost 32 ≤ slotsAvail :=
      Nat.le_trans (by rw [ms32_eq]; decide : mallocSlotsCost 32 ≤ 32768) hsa_pool
    have hst_m : m.mallocStackNeed ≤ stackRem :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left 4880 _) (Nat.le_add_left _ 112)) hstack_grow
    obtain ⟨hsp, hfp, hx19, hx21, hx23, hx26, hx27, _, _⟩ := hregs
    exact Reaches.mono_pre (by sep_frame)
      (advance_chain_panic_none_at_360 m F abortPre rL spF rsPtr theirEkPtr ckPtr dqEk rs theirEk ck
        physAvail slotsAvail panicStack stackRem
        (ptsTo (spF + 96#64) .full (leBytes64 0#64 ++ leBytes64 32#64) ∗
          ptsToU32 (spF + 124#64) .full counter ∗ Frame)
        post hpl hcode hrt hm
        (fun _ _ sret k d dqK dqD key data => hmacSha256_frame_left (hhmac sret k d dqK dqD key data))
        hfindIdx hexp hsp_al hf_bnd hstack_hmac hst_m hstack_panic hpa32 hsa32 hci_opt
        hsp hfp hx19 hx21 hx23 hx26 hx27)
  | some ci =>
    let mGib2 := gib2Raw
    set paFloor := (physAvail - 67108864) + 2 * mallocPhysCost 32
    set saFloor := (slotsAvail - 32768) + 2 * mallocSlotsCost 32
    have hst_alloc : 4880 ≤ stackRem :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left 4880 _) (Nat.le_add_left _ 112)) hstack_grow
    have hent_p : paFloor + 10813440 + 55556000 ≤ physAvail := by
      rw [Nat.add_assoc paFloor]; exact floor_add_le hpa_pool (by rw [mp32_eq]; decide)
    have hent_s : saFloor + 360 + 28313 ≤ slotsAvail := by
      rw [Nat.add_assoc saFloor]; exact floor_add_le hsa_pool (by rw [ms32_eq]; decide)
    have hent : m.Heap physAvail slotsAvail ⊢
        ∃ₛ gid0 : Nat, RatchetPoolHeap γ pl gid0 paFloor saFloor 25000 10813440 360 ∗ heapFrame :=
      Entails.trans (sepConj_mono_left heapFrame (enter_ratchetPoolHeap γ pl hent_p hent_s))
        (Entails.of_eq (sepExists_sepConj_left _ heapFrame))
    sep_rw [hent]; sym_open_inv as ⟨gid0⟩
    have hjump_eq : (jump - 1) + 1 = jump := Nat.sub_add_cancel hjump_pos
    sep_rw [ratchetPoolHeap_seed_mono γ pl (remSeeds' := jump) (Nat.le_trans hjump_le hmaxJumps)]
    refine Reaches.mono_pre ?_ (advance_chain_loop_some_gen_360 (ctx := ctx) m.Block
      (RatchetPoolHeap γ pl gid0 paFloor saFloor jump 10813440 360 ∗ heapFrame)
      (fun _ _ => m.Heap paFloor saFloor) (fun _ _ => True)
      F rb0 rL spF rsPtr theirEkPtr ckPtr dqEk rs theirEk ck counter ci stackRem
      ((if (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic then
          abortPre else emp) ∗ Frame) post hlt hchains hci_opt ?_ ?_)
    · sep_frame
    swap
    · intro ch0 r50c _ _ hch0 hregsF _
      exact Reaches.mono_pre (by sep_frame) (hcont ci ch0 r50c hci_opt hch0 hregsF)
    intro ch0 rcBuf mkCap0 hch0 hmks2000 hrc104 hrcB
    have hrem0 : ck.index.toNat + ((jump - 1) + 1) = counter.toNat := by
      rw [hjump_eq]; exact index_toNat_add_sub_eq ck counter hle
    let heapAt : Nat → Nat → Nat → SepProp := fun r pa' sa' =>
      RatchetPoolHeap γ pl gid0 paFloor saFloor r pa' sa' ∗ heapFrame
    let GrowInv : Nat → Nat → Nat → Prop := fun mkCap pa' sa' =>
      ratchetGrowPhys mkCap ≤ pa' ∧ ratchetGrowSlots mkCap ≤ sa'
    have hiter := advance_chain_iter_gen_360 m.Block heapAt
      (fun _ mkCap pa' sa' => GrowInv mkCap pa' sa')
      (fun _ _ _ mkCap' pa2 sa2 => GrowInv mkCap' pa2 sa2)
      (fun _ _ _ _ mkCap' pa2 sa2 => GrowInv mkCap' pa2 sa2)
      F rb0 spF rsPtr rcBuf theirEkPtr ckPtr dqEk rs.receiverChains theirEk ch0 counter ci stackRem
      (fun _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ h => h)
      (fun rem rCur ckCur mkCap mksCur paCur saCur hmksCur hremCur ⟨hgpCur, hgsCur⟩ hregsCur => by
        have helem104 : (rcBuf + BitVec.ofNat 64 (104 * ci)).toNat + 104 ≤ 2 ^ 64 := by
          have hci_lt : ci < rs.receiverChains.length := findIdx_lt_length hci_opt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : 104 * ci < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : rcBuf.toNat + 104 * ci < 2 ^ 64)]; omega
        have halloc32 : AbiCallOk onExit (pl.symAddr VerifiedLibraries.RustStd.rustAllocSym) ctx
            (seed32AllocSpec (heapAt (rem + 1) paCur saCur) (heapAt rem paCur saCur) m.Block 4880) :=
          abiCallOk_frame_conseq heapFrame
            (rust_alloc_seed32_ratchetPool_ok hplM muslDeps auxvPtr pairs randPtr rand16
              secureByte γ hpl.runtime hrt hm gid0 paFloor saFloor rem paCur saCur)
            (Nat.le_refl _)
            (fun _ => Entails.of_eq (by dsimp only [seed32AllocSpec, PoolAllocRatchet2.rdlAllocSeed32Spec, heapAt]; sep_perm))
            (fun _ _ => Entails.of_eq (by dsimp only [seed32AllocSpec, PoolAllocRatchet2.rdlAllocSeed32Spec, heapAt]; rw [show m.Block = MallocngBlock γ from rfl]; sep_perm))
        exact store_skipped_and_step_gen_360 m.Block
          (heapAt (rem + 1) paCur saCur) (heapAt rem paCur saCur) (heapAt rem) 4880 GrowInv
          F rb0 rCur spF rsPtr rcBuf theirEkPtr ckPtr dqEk rs.receiverChains theirEk ch0 ckCur
          counter ci rem mkCap mksCur stackRem hpl hcode hrt
          (fun sret k d dqK dqD bsK bsD => hmacSha256_frame_left (hhmac sret k d dqK dqD bsK bsD))
          (fun _ _ sret k d dqK dqD bsK bsD => hmacSha256_frame_left (hhmac sret k d dqK dqD bsK bsD))
          halloc32 hfindIdx
          (fun r3cc seedBuf hsLen hsNe hsBnd e1 e2 e3 e4 e5 e6 e7 e8 => by
            let mP := mkRatchetPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
              gid0 paFloor saFloor rem
            have hm_p := hm_to_ratchetPool hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
              hm gid0 paFloor saFloor rem
            have hpt := ReachesAt.frame heapFrame
              (mk_vec_prepend_and_trim_ratchet_3cc mP rb0 r3cc spF
                (rcBuf + BitVec.ofNat 64 (104 * ci)) seedBuf { ch0 with messageKeys := mksCur }
                (ckCur.messageKeys F) mkCap paCur saCur stackRem hpl halloc hcode hrt hm_p hmemmove
                hsp_al hf_bnd
                (by rw [mkRatchetPoolIface_mallocStackNeed, mkRatchetPoolIface_reallocStackNeed]; exact hstack_grow)
                (by rw [mkRatchetPoolIface_freeStackNeed]; exact hstack_free)
                helem104 hmksCur hgpCur hgsCur hsLen hsNe hsBnd e1 e2 e3 e4 e5 e6 e7 e8)
            refine Reaches.conseq (by dsimp only [heapAt, mP]; rw [show m.Block = MallocngBlock γ from rfl, mkRatchetPoolIface_block, mkRatchetPoolIface_heap]; sep_frame) (fun _ => ?_) hpt
            dsimp only [RatchetTrimPost, heapAt, mP]
            rw [sepExists_sepConj_left]; refine sepConj_mono_right _ (sepExists_mono fun r4 => ?_)
            rw [sepExists_sepConj_left]; refine sepExists_mono fun mc => ?_
            rw [sepExists_sepConj_left]; refine sepExists_mono fun p2 => ?_
            rw [sepExists_sepConj_left]; refine sepExists_mono fun s2 => ?_
            rw [show m.Block = MallocngBlock γ from rfl, mkRatchetPoolIface_block, mkRatchetPoolIface_heap]; sep_frame)
          hsp_al hf_bnd hstack_hmac hst_alloc hci_opt hch0 hrc104 hrcB hremCur hregsCur)
      (jump - 1) rL ck mkCap0 ch0.messageKeys 10813440 360 hmks2000 hrem0
      ⟨ratchetGrowPhys_le mkCap0, ratchetGrowSlots_le mkCap0⟩ hregs
    rw [hjump_eq] at hiter
    refine Reaches.mono_post ?_ hiter
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun r50c => sepExists_mono fun mkCapF =>
      sepExists_mono fun pa1 => sepExists_mono fun sa1 => ?_)
    refine AtomSep.pure_sepConj_elim_left fun ⟨hregsF, _⟩ => ?_
    refine AtomSep.pure_sepConj_intro_left ⟨hregsF, trivial⟩ ?_
    dsimp only [StepIterStateGen, heapAt]
    have hexit : (RatchetPoolHeap γ pl gid0 paFloor saFloor 0 pa1 sa1 ∗ heapFrame) ⊢ m.Heap paFloor saFloor :=
      sepConj_mono_left heapFrame
        (Entails.trans (exit_ratchetPoolHeap γ pl gid0 paFloor saFloor 0 pa1 sa1)
          (mGib2.Heap_mono (Nat.le_add_right paFloor pa1) (Nat.le_add_right saFloor sa1)))
    sep_rw [hexit]; sep_frame

loop_360_thm pooled_advance_chain_loop_360
    (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre)) :=
  pooled_advance_chain_loop_at_360 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    heapFrame F abortPre rb0 rL spF rsPtr theirEkPtr ckPtr dqEk rs theirEk ck counter msgType
    physAvail slotsAvail panicStack stackRem Frame post hpl halloc hcode hrt hm hhmac hfindIdx hmemmove
    (fun hp => optionExpectAt_of_hook _ panicStack _ 47 _ _ _ abortPre hpl hrt (hpanic hp))
    hsp_al hf_bnd hstack_hmac hstack_grow hstack_free hstack_panic hlt hjump_le hmaxJumps
    hchains hpa_pool hsa_pool hregs hcont

end LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a
