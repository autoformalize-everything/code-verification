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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
public import LibsignalBinary.Proofs.Cli.StoresDropSpe
public import LibsignalBinary.Proofs.Cli.RatchetClone0
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.RatchetDrop1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
public import BugInjection.Proofs.Computational.Tier1a.MdpCommon
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1

/-!
# `Natural/Bug33` `message_decrypt_prekey` Stage A Part 2 (`Bug33DecryptPrekey2`)

Verifies `Bug33`'s `message_decrypt_prekey<Coins>` closure on the OPK happy path
from `+0x0ddc` (`get_signed_pre_key`) through `get_kyber_pre_key`, eager 21B
error alloc+drop, `MAX_LOG_LEVEL_FILTER = 0`, and `get_pre_key` (`some opkId`)
to `+0x35d0` (`get_identity_key_pair`).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey2

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng hiding mallocPhysCost_le_linear
open VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.RustStd hiding ptsToU64_pair_eq
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairHeapAfter kemKeyPairOpt curveKeyPairSerdeFromPubPrivSpec_frameX16
  curveKeyPairSerdeFromPubPrivSpec_frameX30 kemKeyPairFromPubPrivSpec_frameX16
  kemKeyPairFromPubPrivSpec_frameX30 preKeyRecordKeyPairSpec_frameX16
  preKeyRecordKeyPairSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom pack_rustVecU8Own_full_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpFrontArgsValid neg1_add1_ne_zero neg2_add2_ne_zero
  reaches_bupd_sub reaches_pers_extract reaches_with_fut_vt sepImp_mp_swap
  simdV10To15Eq_upd
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_bind_framed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  getPreKeyPollSpec_frameX16 getPreKeyPollSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  preKeyRecordKeyPairSpec_frameX16 preKeyRecordKeyPairSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32
  trunc8_zext64 orr_wzr_trunc32

/-! ## 1. Shared Stack Frame & Step 4: `get_signed_pre_key` -> `get_kyber_pre_key` (`+0x0ddc -> +0x0850`) -/

abbrev Bug33Step45Stack (a : MdpFrontArgs) (spF : BitVec 64) : SepProp :=
  ptsToUninit spF 0xb0 ∗
  ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
  ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
  ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
  ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
  ptsToUninit (spF + 0xd0#64) 8 ∗
  ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
  ptsToUninit (spF + 0xe0#64) 0xb80

abbrev Bug33KpkDirs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (dqKpkOt dqKpkLr dqFs : Dfrac)
    (entries : FsPath → Option FsEntry) (chKpkOt chKpkLr : DirChanges) : SepProp :=
  DirOwn m.Block a.kyberPreKeyStorePtr
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
  DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
    (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
  openatCap ∗ fsEntries dqFs entries

private theorem bug33_copy_spk_1260 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded bug33MdpWin_1260
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_1260.id 0x1260) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs)
    (spF : BitVec 64) (ourSpkKp : KeyPair)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr)
    (hr_26 : r.x26 = a.futPtr + 0x378#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_1260.id 0x1260
    Reaches onExit (plS.atomAddr bug33MdpWin_1260.id + 0#64)
      ((CodeAtomLoaded bug33MdpWin_1260 plS ∗ ctx) ∗ regsOwn r ∗
       CurveKeyPairSerdeResultOwn m.Block (spF + 0xa80#64) .full (.ok ourSpkKp) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 1 ∗
       ptsToUninit (spF + 0x920#64) 7 ∗ ptsToUninit (a.futPtr + 0x378#64) 64)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_1260.id + 0x78#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x21 = a.futPtr + 0x370#64 ∧
          r'.x22 = r.x22 ∧ r'.x24 = a.cxPtr ∧ r'.x26 = a.futPtr + 0x378#64 ∧
          r'.x27 = r.x27 ∧ r'.x28 = r.x28 ∧ r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
        ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
        ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 1 ∗
        ptsToUninit (spF + 0x920#64) 7 ∗ ptsToUninit (spF + 0xa80#64) 72) := by
  dsimp only
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hsp_lt; have _ := hspF_al
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0xa80#64) (a.futPtr + 0x378#64) ourSpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  sym_uninit_split a.futPtr + 0x378#64, [7, 16, 8, 8, 16, 8, 1]
  refine reaches_materialize_uninit (spF + 0x920#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x378#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_regs
  sym_steps to 0x78
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_kp
    (by dsimp only [ptsToU8, ptsToU64, ptsToU128]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  sym_reclaim spF + 0x3d0#64, 8
  sym_reclaim spF + 0x3d8#64, 1
  sym_reclaim spF + 0x920#64, 7
  sym_reclaim spF + 0xa80#64, 72
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))

theorem bug33_step4_get_spk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r3 : MachineRegs} {rem pa3 sa3 : Nat} {wD0 : BitVec 64}
    {dqCt dqSpk dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chSpk : DirChanges} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {ourSpkKp : KeyPair} {kp : KyberPayload}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa3 : 300000 + sops.spkPollPhys ≤ pa3) (hsa3 : 64 + sops.spkPollSlots ≤ sa3)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_dec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp_eq : pm.kyberPayload = some kp)
    (hsp3 : r3.sp = rb0.sp - 0xcd0#64) (hx8 : r3.x8 = a.ctPtr)
    (hx19 : r3.x19 = a.futPtr) (hx20 : r3.x20 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hx22 : r3.x22 = a.signedPreKeyStorePtr) (hx24 : r3.x24 = a.futPtr + 0x4d2#64)
    (hx26 : r3.x26 = a.futPtr + 0x378#64) (hx29 : r3.x29 = rb0.sp - 0x60#64)
    (hsimd3 : SimdV10To15Eq rb0 r3)
    (hk : ∀ (kpkFut : BitVec 64) pa4 sa4 (r4 : MachineRegs),
      pa3 - (300000 + sops.spkPollPhys) ≤ pa4 →
      sa3 - (64 + sops.spkPollSlots) ≤ sa4 →
      r4.sp = rb0.sp - 0xcd0#64 → r4.x0 = kpkFut →
      r4.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id →
      r4.x19 = a.futPtr → r4.x21 = a.futPtr + 0x370#64 →
      r4.x24 = a.cxPtr → r4.x26 = a.futPtr + 0x378#64 →
      r4.x27 = a.pollSretPtr → r4.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r4 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0850#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ Bug33PpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
         ptsToU64 (a.futPtr + 0x4d8#64) .full kpkFut ∗
         ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
         BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         DirOwn m.Block a.signedPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
         openatCap ∗ fsEntries dqFs entries ∗
         Bug33Step45Stack a spF ∗ m.Heap pa4 sa4 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ddc#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ Bug33PpiEnv pl a ∗
       ptsToUninit (a.futPtr + 0x378#64) 0x60 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.signedPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
       openatCap ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb0 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xc0#64) 8 ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToU64 (spF + 0xd0#64) .full wD0 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_88 : (spF + 0x3d0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by decide
  sym_uninit_split a.futPtr + 0x378#64, [64, 0x20]
  sym_uninit_split a.futPtr + 0x4d3#64, [5, 8, 8, 0x2d0]
  sym_uninit_split spF, [0x98, 8, 8, 8]
  sym_uninit_split spF + 0xe0#64, [8, 0x2e8, 88, 0x4f8, 7, 0x159, 72, 0x198]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm := mdp_repack_pm_top (block := m.Block) (ctPtr := a.ctPtr)
    (dqCt := dqCt) (pm := pm) (innerAddrs := innerAddrs) hct_248 hpad7Pm
  refine reaches_pers_extract (vt_slot_get_spk_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_get_spk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0ddc 0xddc 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven1 => ?_
  have _ := hven1 bug33MdpWin_0ddc.id 0xa8; have _ := hven1 bug33MdpWin_0ddc.id 0xcc
  sym_regs
  sym_steps to 0x10; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd3
  refine reaches_mdp_blr rCallSpk rem
    (hs.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa3 sa3)
    hspF_al (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by rw [show rCallSpk.sp = spF from rfl]
        dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp [rCallSpk], by omega, by omega⟩, emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rS1 hcsS1 => ?_
  rw [show rCallSpk.sp = spF from rfl]
  dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  sym_regs
  sym_steps to 0x34; sym_step; sym_bind_regs rPollSpk
  have hsimdPS : SimdV10To15Eq rb0 rPollSpk := simdV10To15Eq_upd hsimdS1
  refine reaches_mdp_blr rPollSpk rem
    (hs.poll_get_spk_ok (spF + 0x3d0#64) rS1.x0 a.signedPreKeyStorePtr
        pm.signedPreKeyId dqSpk dqFs entries chSpk
        (pa3 - mallocPhysCost 16) (sa3 - mallocSlotsCost 16))
    hspF_al (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by rw [show rPollSpk.sp = spF from rfl]
        dsimp only [getSignedPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_88, hv_spk, hb_spk, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rS2 hcsS2 => ?_
  rw [show rPollSpk.sp = spF from rfl]
  dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  sym_regs
  sym_reclaim spF + 0xd8#64, 16
  rw [hspk]
  mdp_unpack_spk_vecs m.Block (spF + 0x3d0#64) spkRec
  sym_steps; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  · sym_steps to 0x8c; mdp_bind_upd rb0 hsimdS2 rPreD hsimdPD
    mdp_fut_drop_and_free pl ctx bug33MdpWin_0ddc 0xddc m rb0 rPreD hsimdPD spF rem
      hspF_al 0x94 0x98#64 hs.fut_drop_noop_ok rS1.x0 16 paS saS hpl hrt hm
      rD hcsD rF hcsF hsimdF
    sym_steps; sym_branch hbr1
    · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
    · have hpub63 : spkRec.publicKey.length < 2 ^ 63 := by omega
      have hpriv63 : spkRec.privateKey.length < 2 ^ 63 := by omega
      have hpub_lt : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
      have hpriv_lt : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
      have ha80_72 : (spF + 0xa80#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
      have hst_serde : 304 ≤ rem := by omega
      sym_steps
      sym_call (liftMdpSymOk bug33MdpWin_0ddc 0xddc
        (hp.curve_kp_serde_ok (spF + 0xa80#64) pubPtr privPtr .full .full
          spkRec.publicKey spkRec.privateKey))
      mdp_bind_call rb0 hsimdF rKp hcsKp hsimdKp
      refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub
        hpub_le hpub_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv
        hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig
        hsig_le hsig_bnd (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
        (a.futPtr + 0x370#64) (BitVec.ofNat 64 capPriv)).symm]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_reclaim spF + 0x3d0#64, 88
      sym_uninit_split spF + 0x3d0#64, [8, 1, 79]
      rw [hspk_dec]
      dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, hkp72, hl7K⟩
      sym_steps; sym_bind_regs rTo1260
      exit_mdp_to ctx 0x1260#64
      refine reaches_apply_sub (mdp_repack_curveKp_ok (block := m.Block) hkp72 hl7K)
        (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
      refine reaches_pers_extract (vt_slot_get_kpk_of_vt hvt) (hk := ?_)
      refine reaches_with_bug33Mdp bug33MdpWin_1260 0x1260 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] _ hven2 => ?_
      have _ := hven2 bug33MdpWin_1260.id 0x88; have _ := hven2 bug33MdpWin_1260.id 0x9c
      have _ := hven2 bug33MdpWin_1260.id 0xb0
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (bug33_copy_spk_1260 ctx m a rb0 rTo1260 spF ourSpkKp ha hsp_lt hspF_al
          rfl rfl rfl (simdV10To15Eq_upd hsimdKp)) fun pc' => ?_
      sym_open_inv as ⟨rK1P, hpc', hspK, h19K, h21K, h22K, h24K, h26K, h27K, h28K, h29K, hsimdK1P⟩
      rw [hpc']
      sym_regs
      sym_bind_regs rK1P'
      refine reaches_cond_dealloc_sub ctx bug33MdpWin_1260 0x1260 m rK1P' spF
        pubPtr capPub paS saS rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_1260.id 0x1260).atomAddr bug33MdpWin_1260.id + 0x8c#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_1260 0x1260
          capPub hcapPub63 pubPtr paS saS) fun rK1 hcsK1 => ?_
      have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdK1P hcsK1
      sym_regs
      sym_steps to 0x90; mdp_bind_upd rb0 hsimdK1 rK2P hsimdK2P
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_1260 0x1260 m rK2P spF
        (spF + 0xd0#64) privPtr capPriv paS saS rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_1260.id 0x1260).atomAddr bug33MdpWin_1260.id + 0xa0#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_1260 0x1260
          capPriv hcapPriv63 privPtr paS saS) fun rK2 hcsK2 => ?_
      have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdK2P hcsK2
      sym_regs
      sym_steps to 0xa4; mdp_bind_upd rb0 hsimdK2 rK3P hsimdK3P
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_1260 0x1260 m rK3P spF
        (spF + 0x98#64) sigPtr capSig paS saS rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_1260.id 0x1260).atomAddr bug33MdpWin_1260.id + 0xb4#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_1260 0x1260
          capSig hcapSig63 sigPtr paS saS) fun rK3 hcsK3 => ?_
      have hsimdK3 : SimdV10To15Eq rb0 rK3 := simdV10To15Eq_step hsimdK3P hcsK3
      sym_regs
      dsimp only [Bug33PpiEnv]
      rw [hkp_eq]; dsimp only [OptKyberPayloadOwn]
      sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
      refine reaches_apply_sub
        (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨ctBoxPtr, hct_ne⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps; sym_branch hbr_kpz
      · exact False.elim (hct_ne (by simpa using hbr_kpz))
      · sym_steps to 0xd0; sym_step; sym_bind_regs rCallKpk
        have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdK3
        refine reaches_mdp_blr rCallKpk rem
          (hs.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS)
          hspF_al (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
          (by rw [show rCallKpk.sp = spF from rfl]
              dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]
              rw [pure_eq_emp ⟨rfl, by simp [rCallKpk], by omega, by omega⟩, emp_sepConj]
              sep_frame; try exact Entails.rfl) fun rK4 hcsK4 => ?_
        rw [show rCallKpk.sp = spF from rfl]
        dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_k4⟩
        have hsimdK4 : SimdV10To15Eq rb0 rK4 := simdV10To15Eq_step hsimdCK hcsK4
        sym_regs
        sym_steps; sym_bind_regs rOut
        exit_mdp_to ctx 0x0850#64
        refine reaches_apply_sub
          (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
            (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
          (by sep_frame; exact Entails.rfl) ?_
        have hrepack_kp_opt := mdp_repack_optKp (block := m.Block) (p := a.ctPtr + 0x90#64)
          (dq := dqCt) (kp := kp) hkp24 hl4Kp
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrepack_kp_opt
        rw [← hkp_eq] at hrepack_kp_opt
        refine reaches_apply_sub hrepack_kp_opt (by sep_frame; exact Entails.rfl) ?_
        refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
        sym_reclaim spF, 0xb0
        sym_reclaim spF + 0xd0#64, 8
        sym_reclaim spF + 0xe0#64, 0xb80
        exact Reaches.mono_pre
          (by dsimp only [Bug33Step45Stack, Bug33PpiEnv, ptsToU64, spF]; sep_cancel)
          (hk rK4.x0 (paS - mallocPhysCost 16) (saS - mallocSlotsCost 16) rOut
            (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (simdV10To15Eq_upd hsimdK4))

/-! ## 2. Step 5a: `get_kyber_pre_key` -> `get_pre_key` (`+0x0850 -> +0x0880`) -/

private theorem bug33_kpk_eager_spe_09f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded bug33MdpWin_09f4
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs)
    (spF ctBoxPtr : BitVec 64) (dqCt : Dfrac) (pa sa rem : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrts : RuntimeSatisfiesModule pl)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa)
    (hct_ne : ctBoxPtr ≠ 0#64)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_24 : r.x24 = a.cxPtr)
    (hr_26 : r.x26 = a.futPtr + 0x378#64) (hr_27 : r.x27 = a.pollSretPtr)
    (hr_28 : r.x28 = spF + 0x360#64) (hr_29 : r.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4
    Reaches onExit (plS.atomAddr bug33MdpWin_09f4.id + 0x1f4#64)
      ((CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToU64 (a.futPtr + 0x448#64) .full a.ctPtr ∗
       ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
       ptsToUninit (spF + 0x3d0#64) 48 ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_09f4.id + 0x254#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.ctPtr + 0x90#64 ∧
          r'.x24 = a.cxPtr ∧ r'.x26 = a.futPtr + 0x378#64 ∧ r'.x27 = a.pollSretPtr ∧
          r'.x28 = spF + 0x360#64 ∧ r'.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x448#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToUninit (spF + 0x3d0#64) 48 ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) := by
  dsimp only
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := by dsimp only [MdpFrontArgsValid] at ha; omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hro89 : CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx ⊢
      ptsTo (plS.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id) .discarded
        lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id
      lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0x9f4 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _) (bug33_ctx_lanon_89 hctx)
  have hroc30 : CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx ⊢
      ptsTo (plS.atomAddr libsignal_cli_handshake_cst16_off30Atom.id) .discarded
        libsignal_cli_handshake_cst16_off30Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id
      libsignal_cli_handshake_cst16_off30Atom.id 0x9f4 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _) (bug33_ctx_cst16_30 hctx)
  refine reaches_pers_extract hro89 (hk := ?_)
  refine reaches_pers_extract hroc30 (hk := ?_)
  sym_uninit_split spF + 0x3d0#64, [16, 8, 8, 1, 15]
  refine reaches_materialize_uninit (spF + 0x3f1#64) 15 (by sep_frame; exact Entails.rfl)
    fun pad15 hl15 => ?_
  have _ : CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx ⊢
      CodeAtomLoaded bug33MdpWin_09f4 plS := sepConj_elim_left _ _
  have _ := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := bug33MdpWin_09f4.id) (startOff := 0x9f4) hven bug33MdpWin_09f4.id 0x1fc
  have _ := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := bug33MdpWin_09f4.id) (startOff := 0x9f4) hven bug33MdpWin_09f4.id 0x208
  have _ := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := bug33MdpWin_09f4.id) (startOff := 0x9f4) hven bug33MdpWin_09f4.id 0x250
  sym_regs
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftMdpSymOk bug33MdpWin_09f4 0x9f4 (hrts.rust_no_alloc_shim_ok hrt))
  mdp_bind_call rb0 hsimd rSh hcsSh hsimdSh
  sym_steps
  have hpure_alloc := mdp_alloc21_pure hpa21 hsa21
  sym_call (liftMdpSymOk bug33MdpWin_09f4 0x9f4 (hrts.rust_alloc_ok m pa sa hrt hm))
  mdp_bind_call rb0 hsimdSh rAl hcsAl hsimdAl
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 from rfl]
  refine Reaches.assert_pure
    (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧
      rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧ rAl.x0.toNat + 21 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  · refine reaches_materialize_uninit rAl.x0 21 (by sep_frame; exact Entails.rfl)
      fun u21 hu21 => ?_
    dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
    sym_steps to 0x238
    have hw1_len : (AtomSep.Pure.writeSlice u21 0
        (leBytes128 (word128OfBytesLE
          (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0 16) 0))).length = 21 := by
      rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
    sym_steps to 0x248; sym_branch hbr_ctz
    · exact False.elim (hct_ne (by simpa using hbr_ctz))
    · sym_step; sym_bind_regs rPreDrop
      let str21 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice u21 0
        (leBytes128 (word128OfBytesLE
          (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0 16) 0))) 13
        (leBytes64 (word64OfBytesLE
          (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 13 8) 0))
      have hstr21 : str21.length = 21 := by
        dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
      have hspe_pack := mdp_pack_eager_spe21 (block := m.Block) (p := spF + 0x3d0#64)
        (bufPtr := rAl.x0) (pad15 := pad15) (str21 := str21) h3d0_48 hl15 hstr21 hbuf_nz hbuf_bnd
        (show leBytes128 (word128OfBytesLE libsignal_cli_handshake_cst16_off30Atom.bytes 0) =
          leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hspe_pack
      refine reaches_apply_sub hspe_pack (by sep_frame; exact Entails.rfl) ?_
      sym_call (liftMdpAtomOk bug33MdpWin_09f4 0x9f4 (by decide)
        (bug33_drop_glue_spe_val_ok m (spF + 0x3d0#64) (.withString 24 str21 (3#8 :: pad15))
          (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) hpl hven hctx hrt hm))
      mdp_bind_call rb0 (simdV10To15Eq_upd hsimdAl) rOut hcsOut hsimdOut
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdOut⟩
        (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
          (sepConj_elim_left _ _))

theorem bug33_step5a_get_kpk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r4 : MachineRegs} {rem pa4 sa4 : Nat} {kpkFut : BitVec 64}
    {dqCt dqKpkOt dqKpkLr dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chKpkOt chKpkLr : DirChanges} {pm : PreKeySignalMessage}
    {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)} {opkId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa4 : 4500000 + sops.kpkPollPhys ≤ pa4) (hsa4 : 256 + sops.kpkPollSlots ≤ sa4)
    (hkp_eq : pm.kyberPayload = some kp) (hopk_id : pm.preKeyId = some opkId)
    (hv_kpk_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_kpk_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_ot : SpkFileBounded entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_lr : SpkFileBounded entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hsp4 : r4.sp = rb0.sp - 0xcd0#64) (hx0 : r4.x0 = kpkFut)
    (hx1 : r4.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id)
    (hx19 : r4.x19 = a.futPtr) (hx21 : r4.x21 = a.futPtr + 0x370#64)
    (hx24 : r4.x24 = a.cxPtr) (hx26 : r4.x26 = a.futPtr + 0x378#64)
    (hx27 : r4.x27 = a.pollSretPtr) (hx29 : r4.x29 = rb0.sp - 0x60#64)
    (hsimd4 : SimdV10To15Eq rb0 r4)
    (hk : ∀ (opkFut : BitVec 64) pa5 sa5 (r5 : MachineRegs),
      pa4 - (4500000 + sops.kpkPollPhys) ≤ pa5 →
      sa4 - (256 + sops.kpkPollSlots) ≤ sa5 →
      r5.sp = rb0.sp - 0xcd0#64 → r5.x0 = opkFut →
      r5.x1 = pl.atomAddr getPreKeyFutVtAtom.id →
      r5.x19 = a.futPtr → r5.x21 = a.futPtr + 0x370#64 →
      r5.x24 = a.cxPtr → r5.x26 = a.futPtr + 0x378#64 →
      r5.x27 = a.pollSretPtr → r5.x28 = (rb0.sp - 0xcd0#64) + 0x360#64 →
      r5.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r5 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0880#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ Bug33PpiEnv pl a ∗
         KemKeyPairOwn m.Block (a.futPtr + 0x3b8#64) .full kpkPub kpkSec ∗
         ptsToU64 (a.futPtr + 0x468#64) .full (a.ctPtr + 0x90#64) ∗
         ptsToUninit (a.futPtr + 0x470#64) 0x61 ∗
         ptsToU8 (a.futPtr + 0x4d1#64) .full 1#8 ∗
         ptsToU64 (a.futPtr + 0x4d8#64) .full opkFut ∗
         ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
         BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         Bug33KpkDirs m a dqKpkOt dqKpkLr dqFs entries chKpkOt chKpkLr ∗
         Bug33Step45Stack a spF ∗ m.Heap pa5 sa5 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0850#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ Bug33PpiEnv pl a ∗
       ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
       ptsToU64 (a.futPtr + 0x4d8#64) .full kpkFut ∗
       ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
       BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       Bug33KpkDirs m a dqKpkOt dqKpkLr dqFs entries chKpkOt chKpkLr ∗
       Bug33Step45Stack a spF ∗ m.Heap pa4 sa4 ∗ Keep) post := by
  dsimp only [Bug33KpkDirs, Bug33Step45Stack]; set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    dsimp only [MdpFrontArgsValid] at ha; tauto
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_88 : (spF + 0x3d0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by decide
  have hmc21 : mallocPhysCost 21 ≤ 133000 ∧ mallocSlotsCost 21 ≤ 64 := by decide
  sym_uninit_split a.futPtr + 0x3b8#64, [8, 8, 8, 8]
  sym_uninit_split a.futPtr + 0x468#64, [8, 0x61]
  sym_uninit_split spF, [0x98, 8, 8, 8]
  sym_uninit_split spF + 0xe0#64, [8, 0x2e8, 88, 0x658, 48, 0x1b0]
  refine reaches_with_fut_vt hs.vt_get_kpk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0850 0x850 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd4
  refine reaches_mdp_blr rPollK rem
    (hs.poll_get_kpk_ok (spF + 0x3d0#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
        dqKpkOt dqKpkLr dqFs entries chKpkOt chKpkLr pa4 sa4)
    hspF_al (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by rw [show rPollK.sp = spF from rfl]
        dsimp only [getKyberPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_88, hkpk_80, hv_kpk_ot, hv_kpk_lr,
          hb_kpk_ot, hb_kpk_lr, by omega, by omega⟩, emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rK2 hcsK2 => ?_
  rw [show rPollK.sp = spF from rfl]
  dsimp only [getKyberPreKeyPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  sym_regs
  rw [hkpk]
  mdp_unpack_spk_vecs m.Block (spF + 0x3d0#64) kpkRec
  sym_steps; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  · sym_bind_regs rToAe8
    exit_mdp_to ctx 0x0ae8#64
    sym_reclaim spF + 0xb0#64, 16
    sym_reclaim spF + 0xd8#64, 16
    refine reaches_with_fut_vt hs.vt_get_kpk (hk := ?_); dsimp only
    refine reaches_with_bug33Mdp bug33MdpWin_09f4 0x9f4 0xf4 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] _ hvenB => ?_
    have _ := hvenB bug33MdpWin_09f4.id 0x148; have _ := hvenB bug33MdpWin_09f4.id 0x170
    have _ := hvenB bug33MdpWin_09f4.id 0x1bc; have _ := hvenB bug33MdpWin_09f4.id 0x1d8
    have _ := hvenB bug33MdpWin_09f4.id 0x1f0
    sym_steps to 0x12c; mdp_bind_upd rb0 (simdV10To15Eq_upd hsimdK2) rPreD hsimdPD
    mdp_fut_drop_and_free pl ctx bug33MdpWin_09f4 0x9f4 m rb0 rPreD hsimdPD spF rem
      hspF_al 0x134 0x138#64 hs.fut_drop_noop_ok kpkFut 16 paK saK hpl hrt hm
      rD hcsD rF hcsF hsimdF
    sym_steps; sym_branch hbr1
    · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
    · have hpub63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
      have hpriv63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
      have hpub_lt : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
      have hpriv_lt : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
      have ha80_48 : (spF + 0xa80#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
      have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by bv_omega
      have _ := mallocPhysCost_le_linear 1568; have _ := mallocPhysCost_le_linear 3168
      have _ := mallocPhysCost_le_linear 21; have _ := mallocPhysCost_le_linear 16
      have _ := mallocSlotsCost_le_const 1568; have _ := mallocSlotsCost_le_const 3168
      have _ := mallocSlotsCost_le_const 21; have _ := mallocSlotsCost_le_const 16
      have hpa_kem : mallocPhysCost 1568 + mallocPhysCost 3168 ≤ paK := by omega
      have hsa_kem : mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ saK := by omega
      have hst_kem : 64 + m.mallocStackNeed ≤ rem := by omega
      sym_steps
      sym_call (liftMdpSymOk bug33MdpWin_09f4 0x9f4
        (hp.kem_kp_serde_ok (spF + 0xa80#64) pubPtr privPtr .full .full
          kpkRec.publicKey kpkRec.privateKey paK saK))
      mdp_bind_call rb0 hsimdF rKm hcsKm hsimdKm
      rw [hkem, mdp_kem_heap_after_eq m hkem]
      obtain ⟨paK2, hpaK2⟩ : ∃ n, paK - mallocPhysCost 1568 - mallocPhysCost 3168 = n := ⟨_, rfl⟩
      obtain ⟨saK2, hsaK2⟩ : ∃ n, saK - mallocSlotsCost 1568 - mallocSlotsCost 3168 = n := ⟨_, rfl⟩
      rw [hpaK2, hsaK2]
      refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub
        hpub_le hpub_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv
        hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig
        hsig_le hsig_bnd (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64)
        (a.futPtr + 0x378#64) a.cxPtr).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
        (a.futPtr + 0x370#64) (BitVec.ofNat 64 capPriv)).symm]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_reclaim spF + 0x3d0#64, 88
      sym_uninit_split spF + 0x3d0#64, [48, 40]
      dsimp only [ResultNeg2AnyErrOwn, KemKeyPairOwn, RustBoxSliceOwn]
      sym_open_inv as ⟨pad8K, ekPtr, dkPtr, _, _, hl8K, _, hek1568, hdk3168,
        _, hek_63, hek_ne, hek_bnd, _, hdk_63, hdk_ne, hdk_bnd⟩
      simp only [hek1568, hdk3168, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide,
        ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x1ac; mdp_bind_upd rb0 hsimdKm rC1P hsimdC1P
      have hpack_kem := mdp_pack_kem (block := m.Block) (p := a.futPtr + 0x3b8#64)
        (ekPtr := ekPtr) (dkPtr := dkPtr) (by bv_omega) hek1568 hdk3168
        hek_63 hek_ne hek_bnd hdk_63 hdk_ne hdk_bnd
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_kem
      refine reaches_apply_sub hpack_kem (by sep_frame; exact Entails.rfl) ?_
      refine reaches_cond_dealloc_sub ctx bug33MdpWin_09f4 0x9f4 m rC1P spF
        pubPtr capPub paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x1c0#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_09f4 0x9f4
          capPub hcapPub63 pubPtr paK2 saK2) fun rC1 hcsC1 => ?_
      have hsimdC1 : SimdV10To15Eq rb0 rC1 := simdV10To15Eq_step hsimdC1P hcsC1
      sym_regs
      sym_steps to 0x1cc; mdp_bind_upd rb0 hsimdC1 rC2P hsimdC2P
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_09f4 0x9f4 m rC2P spF
        (spF + 0xd0#64) privPtr capPriv paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x1dc#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_09f4 0x9f4
          capPriv hcapPriv63 privPtr paK2 saK2) fun rC2 hcsC2 => ?_
      have hsimdC2 : SimdV10To15Eq rb0 rC2 := simdV10To15Eq_step hsimdC2P hcsC2
      sym_regs
      sym_steps to 0x1e0; mdp_bind_upd rb0 hsimdC2 rC3P hsimdC3P
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_09f4 0x9f4 m rC3P spF
        (spF + 0x98#64) sigPtr capSig paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x1f4#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_09f4 0x9f4
          capSig hcapSig63 sigPtr paK2 saK2) fun rC3 hcsC3 => ?_
      have hsimdC3 : SimdV10To15Eq rb0 rC3 := simdV10To15Eq_step hsimdC3P hcsC3
      dsimp only [Bug33PpiEnv, PreKeySignalMessageOwn]
      sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
      rw [hkp_eq]; dsimp only [OptKyberPayloadOwn]
      sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
      refine reaches_apply_sub
        (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨ctBoxPtr, hct_ne⟩
      have hdupB :
          CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx ⊢
          (CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx) ∗
          (CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx) :=
        Entails.of_eq (AtomSep.pers_dup _)
      refine reaches_apply_sub hdupB (by sep_frame; exact Entails.rfl) ?_
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (bug33_kpk_eager_spe_09f4 ctx m a rb0 rC3 spF ctBoxPtr dqCt paK2 saK2 rem
          hpl hven hctx hrt hm hrts ha hsp_lt hspF_al (by omega) (by omega) (by omega)
          hct_ne hcsC3.sp_eq hcsC3.x19_eq hcsC3.x24_eq hcsC3.x26_eq hcsC3.x27_eq
          hcsC3.x28_eq hcsC3.x29_eq hsimdC3) fun pcE => ?_
      sym_open_inv as ⟨rE, hpcE, hEsp, hE19, hE20, hE24, hE26, hE27, hE28, hE29, hsimdE⟩
      rw [hpcE]
      rw [hopk_id]; dsimp only [OptPreKeyIdAt]; sym_open_inv as ⟨hopk8⟩
      have hopk_pair :
          (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗
           ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId) =
          ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) := by
        have hp := (ptsTo_append (addr := a.ctPtr + 0x78#64) (dq := dqCt)
          (bs1 := leBytes32 1#32) (bs2 := leBytes32 opkId) (by simp)).symm
        dsimp only [ptsToU32]
        simpa only [show (leBytes32 1#32).length = 4 from rfl] using hp
      sep_rw [Entails.of_eq hopk_pair]
      have hlog_ex :
          CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx ⊢
          ptsToU64 ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_09f4.id 0x9f4).symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER")
            .discarded 0#64 := Entails.trans (sepConj_elim_right _ _) hlog
      refine reaches_pers_extract hlog_ex (hk := ?_)
      sym_regs
      sym_steps; sym_bind_regs rToCc0
      exit_mdp_to ctx 0x0cc0#64
      sep_rw [Entails.of_eq hopk_pair.symm]
      refine reaches_apply_sub
        (sepImp_mp_swap (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
          (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
        (by sep_frame; exact Entails.rfl) ?_
      have hopk_pk : (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗
          ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId) ⊢
          OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId := by
        rw [hopk_id]; dsimp only [OptPreKeyIdAt]; rw [pure_eq_emp hopk8, emp_sepConj]; exact Entails.rfl
      refine reaches_apply_sub hopk_pk (by sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub
        (hkp_eq ▸ mdp_repack_optKp (block := m.Block) (p := a.ctPtr + 0x90#64)
          (dq := dqCt) (kp := kp) hkp24 hl4Kp)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub
        (mdp_repack_pm_top (block := m.Block) (ctPtr := a.ctPtr) (dqCt := dqCt)
          (pm := pm) (innerAddrs := innerAddrs) hct_248 hpad7Pm)
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_pers_extract (vt_slot_get_opk_of_vt hvt) (hk := ?_)
      refine reaches_with_bug33Mdp bug33MdpWin_0cc0 0xcc0 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
      sym_steps to 0x10; sym_step; sym_bind_regs rCallOpk
      have hsimdCO : SimdV10To15Eq rb0 rCallOpk := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdE)
      refine reaches_mdp_blr rCallOpk rem
        (hs.get_opk_ok a.preKeyStorePtr opkId
            (paK2 - mallocPhysCost 21) (saK2 - mallocSlotsCost 21))
        hspF_al (by dsimp [getPreKeySpec, boxed16IdTraitSpec]; omega)
        (by rw [show rCallOpk.sp = spF from rfl]
            dsimp only [getPreKeySpec, boxed16IdTraitSpec]
            rw [pure_eq_emp ⟨rfl, by simp [rCallOpk], by omega, by omega⟩, emp_sepConj]
            sep_frame; try exact Entails.rfl) fun rO1 hcsO1 => ?_
      rw [show rCallOpk.sp = spF from rfl]
      dsimp only [getPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_o1⟩
      have hsimdO1 : SimdV10To15Eq rb0 rO1 := simdV10To15Eq_step hsimdCO hcsO1
      sym_regs
      sym_steps; sym_bind_regs rOut
      exit_mdp_to ctx 0x0880#64
      sym_reclaim spF, 0xb0
      sym_reclaim spF + 0xd0#64, 8
      sym_reclaim spF + 0xe0#64, 0xb80
      exact Reaches.mono_pre
        (by dsimp only [Bug33KpkDirs, Bug33Step45Stack, Bug33PpiEnv, ptsToU8, ptsToU64, spF]
            sep_cancel)
        (hk rO1.x0 (paK2 - mallocPhysCost 21 - mallocPhysCost 16)
          (saK2 - mallocSlotsCost 21 - mallocSlotsCost 16) rOut
          (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd hsimdO1))

/-! ## 3. Step 5b: `get_pre_key` Poll & `PreKeyRecord::key_pair` (`+0x0880 -> +0x35d0`) -/

private theorem bug33_copy_opk_13dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded bug33MdpWin_13dc
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_13dc.id 0x13dc) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs)
    (spF : BitVec 64) (ourOpkKp : KeyPair)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr)
    (hr_28 : r.x28 = spF + 0x360#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_13dc.id 0x13dc
    Reaches onExit (plS.atomAddr bug33MdpWin_13dc.id + 0#64)
      ((CodeAtomLoaded bug33MdpWin_13dc plS ∗ ctx) ∗ regsOwn r ∗
       CurveKeyPairSerdeResultOwn m.Block (spF + 0x3d0#64) .full (.ok ourOpkKp) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0x290#64) 8 ∗ ptsToUninit (spF + 0x298#64) 1 ∗
       ptsToUninit (spF + 0x3a0#64) 7 ∗ ptsToUninit (a.futPtr + 0x490#64) 65)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_13dc.id + 0x78#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧
          r'.x21 = a.futPtr + 0x370#64 ∧ r'.x22 = r.x22 ∧ r'.x24 = a.cxPtr ∧
          r'.x26 = r.x26 ∧ r'.x27 = r.x27 ∧ r'.x28 = spF + 0x360#64 ∧
          r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ OptKeyPairAt (a.futPtr + 0x490#64) .full (some ourOpkKp) ∗
        ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
        ptsToUninit (spF + 0x290#64) 8 ∗ ptsToUninit (spF + 0x298#64) 1 ∗
        ptsToUninit (spF + 0x3a0#64) 7 ∗ ptsToUninit (spF + 0x3d0#64) 72) := by
  dsimp only
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hsp_lt; have _ := hspF_al
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0x3d0#64) (a.futPtr + 0x491#64) ourOpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  sym_uninit_split a.futPtr + 0x490#64, [1, 7, 16, 8, 8, 16, 8, 1]
  refine reaches_materialize_uninit (spF + 0x3a0#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x491#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_regs
  sym_steps to 0x78
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  have hfold_opt :
      (ptsTo (a.futPtr + 0x490#64) .full [BitVec.truncate 8 1#64] ∗
       ptsTo (a.futPtr + 0x491#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
       ptsToU128 (a.futPtr + 0x498#64) .full qMid0 ∗
       ptsToU64 (a.futPtr + 0x4a8#64) .full wMid2 ∗
       ptsToU64 (a.futPtr + 0x4b0#64) .full wMid3 ∗
       ptsToU128 (a.futPtr + 0x4b8#64) .full qMid4 ∗
       ptsToU64 (a.futPtr + 0x4c8#64) .full w55 ∗
       ptsTo (a.futPtr + 0x4d0#64) .full [a63]) ⊢
      OptKeyPairAt (a.futPtr + 0x490#64) .full (some ourOpkKp) := by
    dsimp only [OptKeyPairAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    dsimp only [ptsToU8, ptsToU64, ptsToU128] at hfold_kp ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_kp ⊢
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ hfold_kp)
  refine reaches_apply_sub hfold_opt (by dsimp only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  sym_reclaim spF + 0x290#64, 8
  sym_reclaim spF + 0x298#64, 1
  sym_reclaim spF + 0x3a0#64, 7
  sym_reclaim spF + 0x3d0#64, 72
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))

theorem bug33_step5b_get_opk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r5 : MachineRegs} {rem pa5 sa5 : Nat} {opkFut : BitVec 64}
    {dqOpk dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chOpk : DirChanges} {opkId : BitVec 32}
    {opkRec : CryptoVerification.RecordCodecs.PreKeyRecord} {ourOpkKp : KeyPair}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa5 : 200000 + sops.keyPollPhys ≤ pa5) (hsa5 : 64 + sops.keyPollSlots ≤ sa5)
    (hv_opk : DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_dec : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp)
    (hsp5 : r5.sp = rb0.sp - 0xcd0#64) (hx0 : r5.x0 = opkFut)
    (hx1 : r5.x1 = pl.atomAddr getPreKeyFutVtAtom.id)
    (hx19 : r5.x19 = a.futPtr) (hx21 : r5.x21 = a.futPtr + 0x370#64)
    (hx24 : r5.x24 = a.cxPtr) (hx26 : r5.x26 = a.futPtr + 0x378#64)
    (hx27 : r5.x27 = a.pollSretPtr) (hx28 : r5.x28 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hx29 : r5.x29 = rb0.sp - 0x60#64) (hsimd5 : SimdV10To15Eq rb0 r5)
    (hk : ∀ pa6 sa6 (r6 : MachineRegs),
      pa5 - sops.keyPollPhys ≤ pa6 → sa5 - sops.keyPollSlots ≤ sa6 →
      r6.sp = rb0.sp - 0xcd0#64 → r6.x19 = a.futPtr →
      r6.x21 = a.futPtr + 0x370#64 → r6.x24 = a.cxPtr →
      r6.x26 = a.futPtr + 0x378#64 → r6.x27 = a.pollSretPtr →
      r6.x28 = (rb0.sp - 0xcd0#64) + 0x360#64 → r6.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r6 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35d0#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗
         ptsToUninit (a.futPtr + 0x470#64) 0x20 ∗
         OptKeyPairAt (a.futPtr + 0x490#64) .full (some ourOpkKp) ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
         DirOwn m.Block a.preKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
         openatCap ∗ fsEntries dqFs entries ∗
         Bug33Step45Stack a spF ∗ m.Heap pa6 sa6 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0880#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗
       ptsToUninit (a.futPtr + 0x470#64) 0x61 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
       ptsToU64 (a.futPtr + 0x4d8#64) .full opkFut ∗
       ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
       BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
       DirOwn m.Block a.preKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
       openatCap ∗ fsEntries dqFs entries ∗
       Bug33Step45Stack a spF ∗ m.Heap pa5 sa5 ∗ Keep) post := by
  dsimp only [Bug33Step45Stack]; set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have ha80_56 : (spF + 0xa80#64).toNat + 56 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  sym_uninit_split a.futPtr + 0x470#64, [0x20, 65]
  sym_uninit_split spF, [0xa0, 8, 8]
  sym_uninit_split spF + 0xe0#64,
    [8, 0x1a8, 8, 1, 0x107, 7, 0x29, 72, 0x508, 56, 0x128, 56, 0x1a8]
  refine reaches_with_fut_vt hs.vt_get_opk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0850 0x850 0x30 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs
  sym_steps to 0x3c; sym_step; sym_bind_regs rPollO
  have hsimdPO : SimdV10To15Eq rb0 rPollO := simdV10To15Eq_upd hsimd5
  refine reaches_mdp_blr rPollO rem
    (hs.poll_get_opk_ok (spF + 0xa80#64) opkFut a.preKeyStorePtr opkId
        dqOpk dqFs entries chOpk pa5 sa5)
    hspF_al (by dsimp [getPreKeyPollSpec]; omega)
    (by rw [show rPollO.sp = spF from rfl]
        dsimp only [getPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, ha80_al, ha80_56, hv_opk, by omega, by omega⟩, emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rO2 hcsO2 => ?_
  rw [show rPollO.sp = spF from rfl]
  dsimp only [getPreKeyPollSpec]; sym_open_inv as ⟨paO, saO, hpaO, hsaO⟩
  have hsimdO2 : SimdV10To15Eq rb0 rO2 := simdV10To15Eq_step hsimdPO hcsO2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block opkFut a.preKeyStorePtr opkId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  sym_regs
  rw [hopk]
  dsimp only [PollReadyPreKeyResultOwn, PreKeyRecordOwn]; sym_open_inv as ⟨pad4Opk, _, hl4Opk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0xa80#64) opkRec.preKey.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub
    (unpack_vecU8_full m.Block ((spF + 0xa80#64) + 24#64) opkRec.preKey.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  let idBs8 := leBytes32 opkRec.preKey.id ++ pad4Opk
  let wId8 := word64OfBytesLE idBs8 0
  have hid8_eq : leBytes64 wId8 = idBs8 := by
    dsimp only [wId8]
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := idBs8) (off := 0) (by simp [idBs8, hl4Opk])]
    simp [idBs8, hl4Opk]
  have hid8_jn :
      (ptsToU32 ((spF + 0xa80#64) + 48#64) .full opkRec.preKey.id ∗
       ptsTo ((spF + 0xa80#64) + 52#64) .full pad4Opk) =
      ptsToU64 (spF + 0xab0#64) .full wId8 := by
    have hp := (ptsTo_append (addr := (spF + 0xa80#64) + 48#64) (dq := .full)
      (bs1 := leBytes32 opkRec.preKey.id) (bs2 := pad4Opk) (by simp [hl4Opk])).symm
    dsimp only [ptsToU32, ptsToU64]; rw [hid8_eq]
    simpa only [show (leBytes32 opkRec.preKey.id).length = 4 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] using hp
  sep_rw [Entails.of_eq hid8_jn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  sym_steps; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  · sym_bind_regs rToCe4
    exit_mdp_to ctx 0x0ce4#64
    sym_reclaim spF + 0xb0#64, 16
    sym_reclaim spF + 0xd8#64, 16
    refine reaches_with_fut_vt hs.vt_get_opk (hk := ?_); dsimp only
    refine reaches_with_bug33Mdp bug33MdpWin_0cc0 0xcc0 0x24 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] _ hvenD => ?_
    have _ := hvenD bug33MdpWin_0cc0.id 0x74; have _ := hvenD bug33MdpWin_0cc0.id 0xb0
    sym_steps to 0x58; mdp_bind_upd rb0 (simdV10To15Eq_upd hsimdO2) rPreD hsimdPD
    mdp_fut_drop_and_free pl ctx bug33MdpWin_0cc0 0xcc0 m rb0 rPreD hsimdPD spF rem
      hspF_al 0x60 0x64#64 hs.fut_drop_noop_ok opkFut 16 paO saO hpl hrt hm
      rD hcsD rF hcsF hsimdF
    sym_steps; sym_branch hbr1
    · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
    · sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64)
        (a.futPtr + 0x378#64) a.cxPtr).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
        (a.futPtr + 0x370#64) (BitVec.ofNat 64 capPriv)).symm]
      sym_uninit_split spF + 0x920#64, [8, 8, 8, 8, 8, 8, 8]
      sym_steps to 0xb0
      have hwId8_rw : ptsTo (spF + 0x950#64) .full (leBytes64 wId8) =
          ptsTo ((spF + 0x920#64) + 48#64) .full (leBytes32 opkRec.preKey.id ++ pad4Opk) := by
        rw [hid8_eq]; dsimp only [idBs8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hwId8_rw]
      refine reaches_apply_sub
        (preKeyRecord_borrow_half m.Block (spF + 0x920#64) (by bv_omega) hl4Opk
          hpub_le hcapPub63 hpub_ne hpub_bnd hpriv_le hcapPriv63 hpriv_ne hpriv_bnd)
        (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_frame; exact Entails.rfl) ?_
      have h3d0_72 : (spF + 0x3d0#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
      have hst_pkr : pops.callStack ≤ rem := by omega
      sym_call (liftMdpSymOk bug33MdpWin_0cc0 0xcc0
        (hp.pre_key_record_kp_ok (spF + 0x3d0#64) (spF + 0x920#64) (.own Qp.half)
          opkRec.preKey.publicKey opkRec.preKey.privateKey opkRec.preKey.id))
      mdp_bind_call rb0 (simdV10To15Eq_upd hsimdF) rKp hcsKp hsimdKp
      refine reaches_preKeyRecord_unborrow m.Block (spF + 0x920#64) hl4Opk
        hpub_le hpub_bnd hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
      sym_reclaim spF + 0xa80#64, 56
      rw [hopk_dec]
      dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7Ok, h3d0_b, hl7Ok⟩
      sym_steps; sym_bind_regs rTo13dc
      exit_mdp_to ctx 0x13dc#64
      refine reaches_apply_sub (mdp_repack_curveKp_ok (block := m.Block) h3d0_b hl7Ok)
        (by dsimp only [ptsToU8, spF]; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_bug33Mdp bug33MdpWin_13dc 0x13dc 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] _ hven2 => ?_
      have _ := hven2 bug33MdpWin_13dc.id 0x88; have _ := hven2 bug33MdpWin_13dc.id 0x9c
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (bug33_copy_opk_13dc ctx m a rb0 rTo13dc spF ourOpkKp ha hsp_lt hspF_al
          rfl rfl rfl (simdV10To15Eq_upd hsimdKp)) fun pc' => ?_
      sym_open_inv as ⟨rD1P, hpc', hspD, h19D, h20D, h21D, h22D, h24D, h26D, h27D, h28D, h29D, hsimdD1P⟩
      rw [hpc']
      sym_regs
      sym_bind_regs rD1P'
      refine reaches_cond_dealloc_sub ctx bug33MdpWin_13dc 0x13dc m rD1P' spF
        pubPtr capPub paO saO rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_13dc.id 0x13dc).atomAddr bug33MdpWin_13dc.id + 0x8c#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_13dc 0x13dc
          capPub hcapPub63 pubPtr paO saO) fun rD1 hcsD1 => ?_
      have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
      sym_regs
      sym_bind_regs rD2P
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_13dc 0x13dc m rD2P spF
        (spF + 0xd0#64) privPtr capPriv paO saO rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_13dc.id 0x13dc).atomAddr bug33MdpWin_13dc.id + 0xa0#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by mdp_cond_dealloc m hpl hrt hm bug33MdpWin_13dc 0x13dc
          capPriv hcapPriv63 privPtr paO saO) fun rD2 hcsD2 => ?_
      have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD1 hcsD2
      sym_regs
      sym_steps; sym_bind_regs rOut
      exit_mdp_to ctx 0x35d0#64
      sym_reclaim a.futPtr + 0x4d3#64, 0x2e5
      sym_reclaim spF, 0xb0
      sym_reclaim spF + 0xd0#64, 8
      sym_reclaim spF + 0xe0#64, 0xb80
      exact Reaches.mono_pre (by dsimp only [Bug33Step45Stack, ptsToU64, spF]; sep_cancel)
        (hk paO saO rOut (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd hsimdD2))

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey2
