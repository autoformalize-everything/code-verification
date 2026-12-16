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
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CoreCurve -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2i -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DoubleRatchet2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.ConsumeMessageKey.ModelDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.DoubleRatchet2h

/-!
# Pooled `RatchetState::consume_message_key` (`P109`) in `64 MiB / 32,768 Slots` (`Protocol.PoolAllocRatchet`)

Part of [LibsignalBinary](../../../README.md).

Closes `RatchetState::consume_message_key` (`P109`) under `rs.maxForwardJumps ≤ 25000` in
`CONSUME_MK_POOL_PHYS = 67,108,864` B (`64 MiB`) and `CONSUME_MK_POOL_SLOTS = 32,768` VMA slots.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAllocRatchet

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk Dfrac GName SepProp SepPersistent Entails emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt memmoveInBufSpec memsetUninitSpec)
open VerifiedLibraries.Mallocng (MallocngPlacement mkMallocngIfaceGib2)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (divergeSpec)
open CryptoGames.LibsignalSession (ShaCompress PublicKey ChainKey RatchetState MessageType)
open CryptoVerification.SessionModel (ChainsOk)
open CryptoVerification.SignalSession (cliAbortStderrBanners)
open LibsignalBinary.Proofs.Runtime.Defs (panicWithHookSym optionExpectFailedSym panicConstAddSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK PANIC_HOOK_HEAP_PHYS
  PANIC_HOOK_HEAP_SLOTS CliPanicLocContracts PanicLocationAt panicBannerBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolCoreCtx ProtocolCryptoCtx ProtocolSessionCoreCtx
  ProtocolMergedRoCtx maxLogLevelFilterSym subtleBlackBoxDalekSym)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolFindRecvChainCtx ProtocolConsumeMkCtx
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto sha256CompressBlocksCallSpec sha512CompressBlocksCallSpec
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Protocol.CoreCurve (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (hmac_sha256_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet1a (ratchetConsumeMessageKeyAtom
  ratchetConsumeMessageKeySym find_receiver_chain_index_atom_ok)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2a (ratchetConsumeMessageKeySpec
  ratchetConsumeMkStackNeed)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2h (optionExpectAtSpec optionExpectAt_of_hook)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2i (ProtocolRatchetPanicPlacement
  ProtocolRatchetPanicRoCtx ProtocolRatchetPanicCoreRoCtx panicConstAtSpec
  panicConstAddAt_of_hook optionExpectAt_of_loc panicConstAddAt_of_loc
  protocolRatchetPanic_contexts protocolRatchetPanicCore_contexts
  protocolRatchetPanicRoCtx_to_core)
open LibsignalBinary.Proofs.Protocol.DoubleRatchet2 (ratchetConsumeMessageKeyAbortSpec
  ratchet_consume_message_key_abort_at_gen_ok ratchet_consume_message_key_spec_of_abort)
open LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
  mallocngWithFrame_ctx mallocngWithFrame_heap mallocngWithFrame_heapCore mallocngWithFrame_block
  mallocngWithFrame_mallocStackNeed mallocngWithFrame_reallocStackNeed mallocngWithFrame_freeStackNeed
  non_loop_budget_le_pool pooled_advance_chain_loop_at_360
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom
  str1_1_off4dAtom)

export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 (RatchetPoolHeap enter_ratchetPoolHeap
  ratchetPoolHeap_seed_mono exit_ratchetPoolHeap mkRatchetPoolIface)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2 (ratchetGrowPhys ratchetGrowSlots
  ratchetGrowPhys_le ratchetGrowSlots_le)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  abiCallOk_frame_conseq mallocngWithFrame
  mallocngWithFrame_ctx mallocngWithFrame_heap mallocngWithFrame_heapCore
)
export LibsignalBinary.Proofs.Protocol.PoolAllocRatchet2a (
  mallocngWithFrame_block mallocngWithFrame_mallocStackNeed
  mallocngWithFrame_reallocStackNeed mallocngWithFrame_freeStackNeed
)

private theorem ph_phys_le_pool_sub32 : PANIC_HOOK_HEAP_PHYS ≤ 67108864 - mallocPhysCost 32 := by decide
private theorem ph_slots_le_pool_sub32 : PANIC_HOOK_HEAP_SLOTS ≤ 32768 - mallocSlotsCost 32 := by decide

/-! ## 1. Pooled `P109` Budget Constants (`64 MiB` / `32,768` VMA Slots) -/

/-- Pooled per-call physical-memory budget (`64 MiB` = `67,108,864` B) for `consume_message_key`. -/
@[expose] def CONSUME_MK_POOL_PHYS : Nat := 67108864

/-- Pooled per-call VMA-slot budget (`32,768` slots) for `consume_message_key`. -/
@[expose] def CONSUME_MK_POOL_SLOTS : Nat := 32768

/-- Lifts `ProtocolExtCrypto` on `fun _ _ => heapFrame` to `fun pa sa => heap0 pa sa ∗ heapFrame`. -/
theorem protocolExtCrypto_frame_left {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {heap0 : Nat → Nat → SepProp} {heapFrame : SepProp}
    {F : ShaCompress} {Rep : EdPointRep}
    {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (h : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps) :
    ProtocolExtCrypto onExit pl ctx (fun pa sa => heap0 pa sa ∗ heapFrame) F Rep kyberDecaps where
  decaps_len := h.decaps_len
  sha256_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
    abiCallOk_frame_conseq (heap0 pa sa) (h.sha256_compress_ok pa sa stPtr blkPtr dqBlk st n bs)
      (Nat.le_refl _)
      (fun _ => Entails.of_eq (by dsimp only [sha256CompressBlocksCallSpec]; sep_perm))
      (fun _ _ => Entails.of_eq (by dsimp only [sha256CompressBlocksCallSpec]; sep_perm))
  sha512_compress_ok := fun pa sa stPtr blkPtr dqBlk st n bs =>
    abiCallOk_frame_conseq (heap0 pa sa) (h.sha512_compress_ok pa sa stPtr blkPtr dqBlk st n bs)
      (Nat.le_refl _)
      (fun _ => Entails.of_eq (by dsimp only [sha512CompressBlocksCallSpec]; sep_perm))
      (fun _ _ => Entails.of_eq (by dsimp only [sha512CompressBlocksCallSpec]; sep_perm))
  x25519_dh_ok := h.x25519_dh_ok
  x25519_pub_from_static_ok := h.x25519_pub_from_static_ok
  x25519_shared_drop_ok := h.x25519_shared_drop_ok
  x25519_static_drop_ok := h.x25519_static_drop_ok
  mont_to_ed_ok := h.mont_to_ed_ok
  ed_torsion_free_ok := h.ed_torsion_free_ok
  ed_compress_ok := h.ed_compress_ok
  ed_neg_ok := h.ed_neg_ok
  ed_dsmb_ok := h.ed_dsmb_ok
  scalar_mod_ok := h.scalar_mod_ok
  scalar_wide_ok := h.scalar_wide_ok

/-! ## 2. Top-Level Pooled `AbiCallOk` Contracts (`P109`, `64 MiB` / `32,768` Slots) -/

set_option hygiene false in
local macro "gib2Raw" : term =>
  `(mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ)

set_option hygiene false in
local macro "gib2Framed" : term =>
  `(mallocngWithFrame gib2Raw heapFrame)

set_option hygiene false in
local macro "ratchet_pool_thm" name:ident
    " aPre " aPre:bracketedBinder* " pStk " pStk:bracketedBinder*
    " bnd " bnd:bracketedBinder* " plP " plP:bracketedBinder*
    " roP " roP:bracketedBinder* " pan " pan:bracketedBinder*
    " : " ret:term " := " body:term : command =>
  `(theorem $name {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {ctx : SepProp} [SepPersistent ctx] {Rep : EdPointRep}
      {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
      (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
      (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
      (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
      (heapFrame : SepProp) (F : ShaCompress) $aPre*
      (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
      (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey) (counter : BitVec 32)
      (msgType : MessageType) (addrStr : List (BitVec 8))
      (physAvail slotsAvail physNeed slotsNeed : Nat) $pStk* (stackNeed : Nat) $bnd*
      (hpl : ProtocolPlacementCore pl) $plP*
      (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hcore : ctx ⊢ ProtocolCoreCtx pl)
      (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
      (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl) (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
      (hro : ctx ⊢ ProtocolMergedRoCtx pl) $roP* (hrt : ctx ⊢ RuntimeLoadedCtx pl)
      (hm : ctx ⊢ (gib2Raw).Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
      (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
      (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
      (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
      (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
      $pan*
      (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
      (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
      let m := gib2Framed
      AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx $ret := $body)

private theorem ratchet_consume_message_key_abort_at_pool_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (heapFrame : SepProp) (F : ShaCompress) (abortPre : SepProp)
    (sretPtr rsPtr theirEkPtr ckPtr addrStrPtr : BitVec 64) (dqEk dqCk dqAddr : Dfrac)
    (rs : RatchetState) (theirEk : PublicKey) (ck : ChainKey)
    (counter : BitVec 32) (msgType : MessageType) (addrStr : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed panicStack stackNeed : Nat)
    (hmaxJumps : rs.maxForwardJumps ≤ 25000)
    (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
    (hstack : ratchetConsumeMkStackNeed gib2Raw panicStack ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcore : ctx ⊢ ProtocolCoreCtx pl) (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl) (hfind : ctx ⊢ ProtocolFindRecvChainCtx pl)
    (hcmk : ctx ⊢ ProtocolConsumeMkCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (gib2Raw).Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx (fun _ _ => heapFrame) F Rep kyberDecaps)
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxDalekSym) ctx subtleBlackBoxU8Spec)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hmemmove : ∀ b bs d s, AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec b bs d s))
    (hexpect_loop : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      PANIC_HOOK_HEAP_PHYS ≤ physAvail - mallocPhysCost 32 →
      PANIC_HOOK_HEAP_SLOTS ≤ slotsAvail - mallocSlotsCost 32 →
      AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
        (optionExpectAtSpec (gib2Framed).Heap (240 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.id) 47
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
          (physAvail - mallocPhysCost 32) (slotsAvail - mallocSlotsCost 32) abortPre))
    (hexpect_post : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      ∀ paP saP, PANIC_HOOK_HEAP_PHYS ≤ paP → PANIC_HOOK_HEAP_SLOTS ≤ saP →
        AbiCallOk onExit (pl.symAddr optionExpectFailedSym) ctx
          (optionExpectAtSpec (gib2Framed).Heap (240 + panicStack)
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.id) 52
            (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id) paP saP abortPre))
    (hadd_ovf : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
      AbiCallOk onExit (pl.symAddr panicConstAddSym) ctx
        (panicConstAtSpec (208 + panicStack)
          (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_321Atom.id) abortPre))
    (hlog_align : (pl.symAddr maxLogLevelFilterSym).toNat % 8 = 0 := by decide)
    (hlog_bnd : (pl.symAddr maxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by decide) :
    let m := gib2Framed
    AbiCallOk onExit (pl.symAddr ratchetConsumeMessageKeySym) ctx
      (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr
        ckPtr addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
        physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m; unfold ratchetConsumeMessageKeySym; rw [hpl.sym_05]
  refine ratchet_consume_message_key_abort_at_gen_ok m F abortPre sretPtr rsPtr theirEkPtr ckPtr
    addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed
    slotsNeed panicStack stackNeed
    (fun hnl => Nat.le_trans (non_loop_budget_le_pool rs ck counter hnl).1 hphys)
    (fun hnl => Nat.le_trans (non_loop_budget_le_pool rs ck counter hnl).2 hslots)
    hstack hpl hcore hcrypto hsess hfind hcmk hro hrt hm hlog
    (protocolExtCrypto_frame_left hextCrypto) hbb hmemset hmemmove hexpect_post hadd_ovf
    (fun rb0 r360 Frame post hlt_ctr hjump_le hchains hpn_le hsln_le hsp_al hf_bnd hregs360 hcont => ?_)
    hlog_align hlog_bnd
  have hcode : ctx ⊢ CodeAtomLoaded ratchetConsumeMessageKeyAtom pl :=
    Entails.trans hcmk (by unfold ProtocolConsumeMkCtx; sep_cancel)
  have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
  have hhmac0 := fun outPtr keyPtr dataPtr dqK dqD key data =>
    hmac_sha256_atom_ok F heapFrame outPtr keyPtr dataPtr dqK dqD key data
      hcrypto hpl.no_veneers (hextCrypto.sha256_compress_ok 0 0) hmemcpy hmemset
  have hfindIdx := fun bufPtr dqRs rcs =>
    find_receiver_chain_index_atom_ok m.Block bufPtr theirEkPtr dqRs dqEk rcs theirEk
      hpl hcore hfind hro hlog hbb hlog_align hlog_bnd
  have hpa_pool : 67108864 ≤ physAvail := Nat.le_trans hphys hpn_le
  have hsa_pool : 32768 ≤ slotsAvail := Nat.le_trans hslots hsln_le
  refine pooled_advance_chain_loop_at_360 hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ heapFrame F abortPre rb0 r360 (rb0.sp - 480#64) rsPtr theirEkPtr ckPtr dqEk
    rs theirEk ck counter msgType physAvail slotsAvail panicStack _ Frame post
    hpl halloc hcode hrt hm hhmac0 hfindIdx hmemmove
    (fun hp => hexpect_loop hp
      (Nat.le_trans ph_phys_le_pool_sub32 (Nat.sub_le_sub_right hpa_pool _))
      (Nat.le_trans ph_slots_le_pool_sub32 (Nat.sub_le_sub_right hsa_pool _)))
    hsp_al hf_bnd (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    hlt_ctr hjump_le hmaxJumps hchains hpa_pool hsa_pool hregs360 ?_
  intro ci ch0 r50c hci hch0 hregs50c
  exact hcont ci ch0 r50c ((physAvail - 67108864) + 2 * mallocPhysCost 32)
    ((slotsAvail - 32768) + 2 * mallocSlotsCost 32) hci hch0 hregs50c
    (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    (by rw [Nat.add_sub_cancel]; exact Nat.sub_le_sub_left hphys physAvail)
    (by rw [Nat.add_sub_cancel]; exact Nat.sub_le_sub_left hslots slotsAvail)

ratchet_pool_thm ratchet_consume_message_key_abort_loc_pool_core_sym_ok
  aPre (abortPre : SepProp) pStk (panicStack : Nat)
  bnd (hmaxJumps : rs.maxForwardJumps ≤ 25000)
      (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
      (hstack : ratchetConsumeMkStackNeed gib2Raw panicStack ≤ stackNeed)
      (hstk_ph : PANIC_HOOK_STACK ≤ panicStack)
  plP (hplP : ProtocolRatchetPanicPlacement pl)
  roP (hroC : ctx ⊢ ProtocolRatchetPanicCoreRoCtx pl)
  pan (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        CliPanicLocContracts onExit pl ctx (gib2Framed).Heap abortPre)
      (hloc288 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_288Atom.id)
          (str1_1_off4dAtom.bytes.take 52) l c) ∧
          panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
            lanon_c518ed943afc4d1f65a73b0e5cb56628_287Atom.bytes ∈ cliAbortStderrBanners)
      (hloc294 : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        ∃ l c, (ctx ⊢ PanicLocationAt (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_294Atom.id)
          (str1_1_off4dAtom.bytes.take 52) l c) ∧
          panicBannerBytes (str1_1_off4dAtom.bytes.take 52) l c
            lanon_c518ed943afc4d1f65a73b0e5cb56628_293Atom.bytes ∈ cliAbortStderrBanners) :
  (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
    addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  obtain ⟨hs287, hs293, hl321⟩ := protocolRatchetPanicCore_contexts hplP hroC
  exact ratchet_consume_message_key_abort_at_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr rs
    theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack stackNeed
    hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm hlog
    hextCrypto hbb hmemset hmemmove
    (fun hp hpa hsa => let ⟨_, _, hl288, hban⟩ := hloc288 hp
      optionExpectAt_of_loc hs287 hl288 hstk_ph hpa hsa (hpanic hp) (hban := hban))
    (fun hp _ _ hpa hsa => let ⟨_, _, hl294, hban⟩ := hloc294 hp
      optionExpectAt_of_loc hs293 hl294 hstk_ph hpa hsa (hpanic hp) (hban := hban))
    (fun hp => panicConstAddAt_of_loc hl321 hstk_ph (hpanic hp)) hlog_align hlog_bnd

ratchet_pool_thm ratchet_consume_message_key_abort_loc_pool_sym_ok
  aPre (abortPre : SepProp) pStk (panicStack : Nat)
  bnd (hmaxJumps : rs.maxForwardJumps ≤ 25000)
      (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
      (hstack : ratchetConsumeMkStackNeed gib2Raw panicStack ≤ stackNeed)
      (hstk_ph : PANIC_HOOK_STACK ≤ panicStack)
  plP (hplP : ProtocolRatchetPanicPlacement pl)
  roP (hroP : ctx ⊢ ProtocolRatchetPanicRoCtx pl)
  pan (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        CliPanicLocContracts onExit pl ctx (gib2Framed).Heap abortPre) :
  (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
    addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  intro m
  obtain ⟨_, hl288, _, hl294, _⟩ := protocolRatchetPanic_contexts hplP hroP
  exact ratchet_consume_message_key_abort_loc_pool_core_sym_ok hplM muslDeps auxvPtr pairs randPtr
    rand16 secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk
    dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hmaxJumps hphys hslots hstack hstk_ph hpl hplP halloc hcore hcrypto hsess hfind hcmk
    hro (Entails.trans hroP protocolRatchetPanicRoCtx_to_core) hrt hm hlog hextCrypto hbb hmemset
    hmemmove hpanic
    (fun _ => ⟨0x15d#32, 0xe#32, hl288,
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)⟩)
    (fun _ => ⟨0x16e#32, 0xe#32, hl294,
      LibsignalBinary.Proofs.Protocol.DoubleRatchet2i.panicBannerBytes_mem_cliAbort_of_parts (by decide)⟩)
    hlog_align hlog_bnd

ratchet_pool_thm ratchet_consume_message_key_abort_pool_sym_ok
  aPre (abortPre : SepProp) pStk (panicStack : Nat)
  bnd (hmaxJumps : rs.maxForwardJumps ≤ 25000)
      (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
      (hstack : ratchetConsumeMkStackNeed gib2Raw panicStack ≤ stackNeed)
  plP roP
  pan (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack abortPre)) :
  (ratchetConsumeMessageKeyAbortSpec F m.Heap m.Block abortPre sretPtr rsPtr theirEkPtr ckPtr
    addrStrPtr dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  ratchet_consume_message_key_abort_at_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ heapFrame F abortPre sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
    rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed panicStack
    stackNeed hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk hro hrt hm hlog
    hextCrypto hbb hmemset hmemmove
    (fun hp _ _ => optionExpectAt_of_hook _ panicStack _ 47 _ _ _ abortPre hpl hrt (hpanic hp))
    (fun hp paP saP _ _ => optionExpectAt_of_hook _ panicStack _ 52 _ paP saP abortPre hpl hrt (hpanic hp))
    (fun hp => panicConstAddAt_of_hook panicStack _ abortPre hpl hrt (hpanic hp))
    hlog_align hlog_bnd

ratchet_pool_thm ratchet_consume_message_key_pool_sym_ok
  aPre pStk (panicStack : Nat)
  bnd (hdqCk : dqCk = .full := by rfl) (hchains : ChainsOk rs)
      (hmaxJumps : rs.maxForwardJumps ≤ 25000)
      (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
      (hstack : ratchetConsumeMkStackNeed gib2Raw panicStack ≤ stackNeed)
  plP roP
  pan (hpanic : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 = .error .panic →
        AbiCallOk onExit (pl.symAddr panicWithHookSym) ctx (divergeSpec panicStack emp)) :
  (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
    dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  ratchet_consume_message_key_spec_of_abort hdqCk hchains
    (Nat.lt_of_le_of_lt hmaxJumps (by decide : 25000 < 2 ^ 64))
    (ratchet_consume_message_key_abort_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr
      rand16 secureByte γ heapFrame F emp sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk
      dqAddr rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed
      panicStack stackNeed hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk
      hro hrt hm hlog hextCrypto hbb hmemset hmemmove hpanic hlog_align hlog_bnd)

ratchet_pool_thm ratchet_consume_message_key_valid_pool_sym_ok
  aPre pStk
  bnd (hdqCk : dqCk = .full := by rfl) (hchains : ChainsOk rs)
      (hmaxJumps : rs.maxForwardJumps ≤ 25000)
      (hvalid : (RatchetState.consumeMessageKey F theirEk ck counter msgType rs).1 ≠ .error .panic)
      (hphys : CONSUME_MK_POOL_PHYS ≤ physNeed) (hslots : CONSUME_MK_POOL_SLOTS ≤ slotsNeed)
      (hstack : ratchetConsumeMkStackNeed gib2Raw 0 ≤ stackNeed)
  plP roP pan :
  (ratchetConsumeMessageKeySpec F m.Heap m.Block sretPtr rsPtr theirEkPtr ckPtr addrStrPtr
    dqEk dqCk dqAddr rs theirEk ck counter msgType addrStr
    physAvail slotsAvail physNeed slotsNeed stackNeed) :=
  ratchet_consume_message_key_pool_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16
    secureByte γ heapFrame F sretPtr rsPtr theirEkPtr ckPtr addrStrPtr dqEk dqCk dqAddr
    rs theirEk ck counter msgType addrStr physAvail slotsAvail physNeed slotsNeed 0 stackNeed
    hdqCk hchains hmaxJumps hphys hslots hstack hpl halloc hcore hcrypto hsess hfind hcmk
    hro hrt hm hlog hextCrypto hbb hmemset hmemmove (fun hp => absurd hp hvalid) hlog_align hlog_bnd

end LibsignalBinary.Proofs.Protocol.PoolAllocRatchet
