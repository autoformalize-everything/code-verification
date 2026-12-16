/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import GeneratedLean.CliAtoms

/-!
# `message_decrypt_prekey` Stage B Store Tail Part 2a: `save_identity` (`Cli.HandshakeDecryptPrekey3b2a`)

Proves `mdp_save_id_from_3508` (`+0x3508 -> +0x0060 -> +0x02b0 -> +0x02fc`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs AbiCallOk
  Reaches StackBelow regsOwn emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_assoc sepConj_mono
  sepConj_elim_right pure_sepConj_intro_left sepExists_intro ptsTo_append)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word RustVecU8Own)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef CliAddressOwn
  PreKeySignalMessageOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  saveIdentityFutVtAtom dirUpsert DirValidRead identitiesDirBytes
  evalPeerIdentity PollReadyBoolResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  saveIdentitySpec boxed32Ptr3TraitSpec saveIdentityPollSpec
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (SimdV10To15Eq
  simdV10To15Eq_step boxedFut32Ptr3_to_raw vt_slot_save_id)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid simdV10To15Eq_upd
  reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt sepImp_mp_swap reaches_with_mdpSub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (MdpArgsBlock uninit_merge
  reaches_forget_at reaches_exit_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (mdpWin34a4Atom mdpWin34a4Atom_ok
  reaches_forget_stack_hdr)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (uninit_merge_off)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (mdpWin0060Atom mdpWin025cAtom
  mdpWin0060Atom_ok mdpWin025cAtom_ok regs_eq_of_fields split_vec24_4_16_4
  MdpFutDropSite mdp_fut_drop_025c)

attribute [local simp]
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. `save_identity` (`+0x3508 -> +0x0060 -> +0x02b0 -> +0x02fc`) -/

set_option maxHeartbeats 400000 in
/-- Steps `+0x3508 -> +0x0060 -> +0x02b0 -> +0x02fc`: materializes `RustVecU8Own` at
`a.futPtr + 0x280`, executes `save_identity` + synchronous `poll` + future drop, and coalesces all
`spF` stack scratch into `ptsToUninit spF 0xc80` entering `+0x02fc`. -/
theorem mdp_save_id_from_3508 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (a : MdpArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Rest : SepProp} (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqCt dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers : DirChanges} {pt vecBs24 pko20 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (ha : MdpArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hrn_len : rName.length ≤ 8180)
    (hch_cap : chIdPeers.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa : mallocPhysCost 32 + sops.pollPhys ≤ pa)
    (hsa : mallocSlotsCost 32 + sops.pollSlots ≤ sa)
    (hvec24 : vecBs24.length = 24)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx19 : rb.x19 = a.futPtr) (hx20 : rb.x20 = a.pollSretPtr)
    (hw22 : rb.x22.truncate 32 = word32OfBytesLE vecBs24 0)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64)
    (hx27 : rb.x27 = (rb0.sp - 0xcf0#64) + 0x220#64) (hx28 : rb.x28 = a.cxPtr)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hok : ∀ pa2 sa2 (rOut : MachineRegs),
      pa - mallocPhysCost 32 - sops.pollPhys ≤ pa2 →
      sa - mallocSlotsCost 32 - sops.pollSlots ≤ sa2 →
      rOut.sp = rb0.sp - 0xcf0#64 → rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr →
      rOut.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rOut.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 →
      rOut.x28 = a.cxPtr → SimdV10To15Eq rb0 rOut →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x02fc#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
          MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
          ptsTo (a.futPtr + 0x298#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
          ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
          ptsToUninit spF 0xc80 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
          DirOwn m.Block (a.identityStorePtr + 40#64)
            (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) ∗
          openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Rest) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3508#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        ptsToUninit (a.futPtr + 0x280#64) 24 ∗
        ptsTo (a.futPtr + 0x298#64) .full pko20 ∗ ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗ ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToUninit (spF + 0x70#64) 0x18 ∗ ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToUninit (spF + 0x90#64) 0x18 ∗ ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToU32 (spF + 0xb8#64) .full (pm.message.messageVersion.zeroExtend 32) ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToUninit (spF + 0xc8#64) 0x198 ∗
        ptsToU128 (spF + 0x260#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
        ptsToU32 (spF + 0x270#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
        ptsToUninit (spF + 0x274#64) 0x13c ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗ ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
        ptsToUninit (spF + 0x3d8#64) 0x8a8 ∗
        (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
          RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt) ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev ∗
        DirOwn m.Block (a.identityStorePtr + 40#64)
          (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Rest) post := by
  intro spF
  have hfut_bnd : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_bnd : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 0x3f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_48 : (spF + 0x3f0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  refine reaches_pers_extract (vt_slot_save_id hctx) ?_
  sep_rw [← uninit_merge_off a.futPtr 0x280 4 20 0x284 24,
    ← uninit_merge_off a.futPtr 0x284 16 4 0x294 20,
    ← uninit_merge_off a.futPtr 0x2c1 7 0x510 0x2c8 0x517,
    ← uninit_merge_off a.futPtr 0x2c8 8 0x508 0x2d0 0x510,
    ← uninit_merge_off a.futPtr 0x2d0 8 0x500 0x2d8 0x508,
    ← uninit_merge_off spF 0x274 0x4c 0xf0 0x2c0 0x13c,
    ← uninit_merge_off spF 0x2c0 32 0xd0 0x2e0 0xf0,
    ← uninit_merge_off spF 0x2e0 4 0xcc 0x2e4 0xd0,
    ← uninit_merge_off spF 0x3d8 0x18 0x890 0x3f0 0x8a8,
    ← uninit_merge_off spF 0x3f0 48 0x860 0x420 0x890]
  dsimp only [MdpArgsBlock]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_mdpSub mdpWin34a4Atom 0x34a4 0x64 hpl hctx mdpWin34a4Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr,
                           x26 := spF + 0x380#64, x27 := spF + 0x220#64, x28 := a.cxPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx26 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx26, hx27, hx28]
  rw [hr]; dsimp only [spF]; sym_steps 10; sym_step; sym_bind_regs rCallS
  have hpack_pt : (ptsToU32 (a.futPtr + 0x280#64) .full (rb.x22.truncate 32) ∗
      ptsToU128 (a.futPtr + 0x284#64) .full (word128OfBytesLE (vecBs24.drop 4) 0) ∗
      ptsToU32 (a.futPtr + 0x294#64) .full (word32OfBytesLE (vecBs24.drop 20) 0) ∗
      (ptsTo (a.futPtr + 0x280#64) .full vecBs24 -∗
        RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt)) ⊢
      RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt := by
    rw [hw22]
    have hv := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.of_eq hv) Entails.rfl) (sepImp_mp_swap _ _))
  refine reaches_apply_sub hpack_pt (by dsimp only [ptsToU32, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rCallS) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin34a4Atom.id 0x34a4).atomAddr mdpWin34a4Atom.id + 0x90#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa sa))
    hspF_al rfl (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
  dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with sp := rb0.sp - 0xcf0#64, x1 := pl.atomAddr saveIdentityFutVtAtom.id,
               x19 := a.futPtr, x20 := a.pollSretPtr, x26 := (rb0.sp - 0xcf0#64) + 0x380#64,
               x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq) (h20 := hcsS1.x20_eq)
    (h26 := hcsS1.x26_eq) (h27 := hcsS1.x27_eq) (h28 := hcsS1.x28_eq)]
  sym_steps 3; sym_bind_regs r0060
  refine reaches_exit_sub pl ctx 0x0060#64 ?_ (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega)
  refine reaches_with_fut_vt hs.vt_save_identity ?_
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248, hpad7Pm⟩
  have href_in : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗ ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev) ⊢
      CliAddressRef m.Block a.remoteAddrPtr dqR rName rDev := by
    unfold CliAddressRef; rw [pure_eq_emp hrem32, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin0060Atom 0x0060 0x00 hpl hctx mdpWin0060Atom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub2 _ => ?_
  have _ := hsub2
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdS1)
  refine reaches_blr_call (rb := rPollS) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0060Atom.id 0x0060).atomAddr mdpWin0060Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_save_identity_ok ((rb0.sp - 0xcf0#64) + 0x3f0#64) rS1.x0 a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers rName rDev pm.identityKey
        (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32)))
    hspF_al rfl (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_48, hid_80, hrn_len, hch_cap, hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec, CliAddressRef]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, _⟩
  rcases hpeer_some with ⟨peerOpt, hpeer_eq⟩
  rw [hpeer_eq]
  dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40 : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40 : bs40.length = 40 := by simp [bs40, hl39]
  have hjoin40 : (ptsToU8 (((rb0.sp - 0xcf0#64) + 0x3f0#64) + 8#64) .full (if replaced then 1#8 else 0#8) ∗
      ptsTo (((rb0.sp - 0xcf0#64) + 0x3f0#64) + 9#64) .full tail39) =
      ptsTo ((rb0.sp - 0xcf0#64) + 0x3f8#64) .full bs40 := by
    dsimp only [ptsToU8, bs40]
    have h := ptsTo_append (addr := (rb0.sp - 0xcf0#64) + 0x3f8#64) (dq := .full)
      (bs1 := [if replaced then 1#8 else 0#8]) (bs2 := tail39) (by simp [hl39])
    rw [List.singleton_append,
        show BitVec.ofNat 64 ([if replaced then 1#8 else 0#8] : List (BitVec 8)).length = 1#64 from rfl] at h
    rw [show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 8#64 = (rb0.sp - 0xcf0#64) + 0x3f8#64 by bv_omega,
        show ((rb0.sp - 0xcf0#64) + 0x3f0#64) + 9#64 = ((rb0.sp - 0xcf0#64) + 0x3f8#64) + 1#64 by bv_omega]
    exact h.symm
  dsimp only [replaced] at hjoin40; sep_rw [hjoin40]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rS1.x0 a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  rw [regs_eq_of_fields rS2
    { rS2 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
               x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h20 := hcsS2.x20_eq)
    (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq) (h28 := hcsS2.x28_eq)]
  dsimp only [resultOkNeg2Word]; sym_steps 3; sym_bind_regs r02b0
  refine reaches_exit_sub pl ctx 0x02b0#64 ?_
  have hrepack_env : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
      ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
      ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
      LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
      ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
      ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
      ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
      ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm ∗
      RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
      ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
      ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev) := by
    have hpm : (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt pm.message innerAddrs ∗
        ExtDepsTypes.OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
        ExtDepsTypes.OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
        ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
        ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
        ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
      dsimp only [PreKeySignalMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
      exact pure_sepConj_intro_left ⟨hct248, hpad7Pm⟩ Entails.rfl
    have hadr : (RustVecU8Own m.Block a.remoteAddrPtr dqR rName ∗
        ptsToU8 (a.remoteAddrPtr + 24#64) dqR rDev ∗
        ptsTo (a.remoteAddrPtr + 25#64) dqR pad7R) ⊢
        CliAddressOwn m.Block a.remoteAddrPtr dqR rName rDev := by
      dsimp only [CliAddressOwn]
      refine Entails.trans ?_ (sepExists_intro _ pad7R)
      exact pure_sepConj_intro_left ⟨hrem32, hl7R⟩ Entails.rfl
    exact Entails.trans (by sep_perm) (sepConj_mono hpm hadr)
  refine reaches_apply_sub hrepack_env (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre
    (by dsimp only [MdpFutDropSite.dstOff, MdpFutDropSite.futSz, MdpFutDropSite.vtAtom, ptsToU64]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl)
    (mdp_fut_drop_025c .saveId m a hs (rb0 := rb0) (rb := r02b0) (rem := rem) (pa := pa2) (sa := sa2)
      (futPtr := rS1.x0) (w23 := -2#64) (tail40 := bs40)
      hpl hctx hm ha hsp0 hf_le (by omega) hbs40 rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdS2) fun r02f4 f_sp f_19 f_20 _ f_23 f_26 f_27 f_28 f_simd => ?_)
  dsimp only [MdpFutDropSite.exitOff, MdpFutDropSite.dstOff]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_mdpSub mdpWin025cAtom 0x25c 0x98 hpl hctx mdpWin025cAtom_ok rfl
    (by sep_frame; exact Entails.rfl) fun hsub3 _ => ?_
  have _ := hsub3
  rw [regs_eq_of_fields r02f4
    { r02f4 with sp := rb0.sp - 0xcf0#64, x19 := a.futPtr, x20 := a.pollSretPtr,
                 x23 := -2#64, x26 := (rb0.sp - 0xcf0#64) + 0x380#64, x27 := (rb0.sp - 0xcf0#64) + 0x220#64, x28 := a.cxPtr }
    (hsp := f_sp) (h19 := f_19) (h20 := f_20) (h23 := f_23) (h26 := f_26) (h27 := f_27) (h28 := f_28)]
  sym_steps 2; sym_bind_regs r02fc; refine reaches_exit_sub pl ctx 0x02fc#64 ?_
  refine reaches_forget_stack_hdr (rb0.sp - 0xcf0#64) a (pm.message.messageVersion.zeroExtend 32) hsp_bnd
    (by dsimp only [ptsToU8, ptsToU32, ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x260#64) 16 ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x270#64) 4 ?_
  refine reaches_forget_ptsTo_len ((rb0.sp - 0xcf0#64) + 0x2c0#64)
    (bs := leBytes128 (word128OfBytesLE (bs40.drop 4) 0) ++ leBytes128 (word128OfBytesLE (bs40.drop 20) 0))
    32 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_at ((rb0.sp - 0xcf0#64) + 0x2e0#64) 4 ?_
  sep_rw [uninit_merge_off a.futPtr 0x2c1 7 16 0x2c8 23,
    uninit_merge_off a.futPtr 0x2c1 23 0x500 0x2d8 0x517,
    uninit_merge (rb0.sp - 0xcf0#64) 0xc8 0x198 0x260,
    uninit_merge (rb0.sp - 0xcf0#64) 0x260 16 0x270,
    uninit_merge (rb0.sp - 0xcf0#64) 0x270 4 0x274,
    uninit_merge (rb0.sp - 0xcf0#64) 0x274 0x4c 0x2c0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x2c0 32 0x2e0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x2e0 4 0x2e4,
    uninit_merge (rb0.sp - 0xcf0#64) 0x2e4 0xcc 0x3b0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3b0 0x28 0x3d8,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3d8 0x18 0x3f0,
    uninit_merge (rb0.sp - 0xcf0#64) 0x3f0 48 0x420,
    uninit_merge (rb0.sp - 0xcf0#64) 0x420 0x860 0xc80]
  exact Reaches.mono_pre
    (by dsimp only [MdpArgsBlock, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok pa2 sa2 r02fc (by omega) (by omega) rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd f_simd))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b2a
