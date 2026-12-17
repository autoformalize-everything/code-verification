/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
/-!
# `message_decrypt_prekey` Stage A Part 2f (`Cli.HandshakeDecryptPrekeyFront2f`)
Proves the second half of `RecipientParameters` staging (`+0x1194 -> +0x121c`), the
`initialize_bob_session` call + `SampleNttExcuseCtx` discharge (`+0x121c -> +0x0994` / `+0x3558`),
and `get_identity_key_pair` polling + `idKpFut` drop (`+0x0748 -> +0x0994` / `+0x3558`) for
`messageDecryptPrekeyClosureAtom` in
[LibsignalBinary](../../../README.md).
-/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f
open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiCallOk StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_assoc sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right sepExists_intro sepExists_sepConj_left pure_sepConj_intro_left pers_dup ptsTo_append)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey IdentityKey KeyPair SignalProtocolError)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word SignalProtocolErrorAnyOwn RustBoxSliceOwn PublicKeyAt IdentityKeyAt IdentityKeyPairAt KeyPairAt KemKeyPairOwn ProtoSessionData SessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx SampleNttExcuseCtx reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptKeyPairAt PreKeySignalMessageOwn RecipientParamsOwn PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (getIdentityKeyPairFutVtAtom getLocalRegistrationIdFutVtAtom noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair PollReadyIdentityKeyPairResultOwn BoxedFuture16SelfOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30 getIdentityKeyPairPollSpec getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (initializeBobSessionSym SessionStructureResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (initializeBobSessionSpec initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomAddr shiftAtomPl_symAddr_apply shiftAtomPl_no_veneers)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (step_atom_call26_enter)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq reaches_forget_reloc)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reloc_keyPair relocHead_speAny relocHead_sessionStructure split_ptsTo_word64 reaches_materialize_uninit reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs SimdV10To15Eq simdV10To15Eq_step BoxedFutRawOwn boxedFut16Self_to_raw)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv MdpErr3558Pre MdpPpiFutErrOwn MdpPpiStackErrOwn regs_eq_of_fields simdV10To15Eq_upd sepImp_mp_swap reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt liftMdpSymOk reaches_with_mdpSub exit_mdpSub neg1_add1_ne_zero split_tail40_words5 split_uninit mdp_ppi_err_drop_kem_15b0)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (reaches_bind_framed)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4 writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32 obtain_bytes7 spe_err_to_any reaches_step_sub)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e (mdpWin0748Atom mdpWin0748Atom_ok mdpWin0a28Atom mdpWin0a28Atom_ok mdpWin1090Atom mdpWin1090Atom_ok leBytes128_pair32_eq leBytes128_drop16_eq readSlice_0_32 reloc_kemKeyPair reloc_optKeyPair split_id_kp_sret_1 split_ptsTo65_qwords4_u8 pksm_lens_bob reaches_forget_recipientParams_keep_kem mdp_bob_err_1558 mdp_bob_ok_1244 pack_recipientParams mdp_stage_bob_pre_1090)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64 orr_wzr_trunc32

macro "exit_mdp2f_to " c:term:max targetOff:term : tactic =>
  `(tactic| (apply exit_mdpSub $c $targetOff; on_goal 1 => (dsimp only [shiftAtomPl, shiftAtomAddr]; simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceAdd]; try rfl)))

/-! ## 1. Second Half of Bob Staging (`+0x1194 -> +0x121c`) & Full `mdp_stage_bob_1090` -/

set_option maxHeartbeats 400000 in
/-- Second half of Bob staging (`mdpWin1090Atom` `+0x104 -> +0x18c`): copies staged stack buffers
into `a.futPtr + 0x658`, packs `RecipientParamsOwn`, and forgets stack staging slots. -/
theorem mdp_stage_bob_post_1194 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded mdpWin1090Atom (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (rb0 rSa : MachineRegs) (spF : BitVec 64)
    (lName rName : List (BitVec 8))
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (ourOpkKp : Option KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (ha : MdpFrontArgsValid a) (_hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : rSa.sp = spF)
    (hr_0 : rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64))
    (hr_19 : rSa.x19 = a.futPtr) (hr_21 : rSa.x21 = a.ctPtr + 0x90#64)
    (hr_22 : rSa.x22 = spF + 2720#64) (hr_23 : rSa.x23 = spF + 2368#64)
    (hr_24 : rSa.x24 = a.futPtr + 0x398#64) (hr_26 : rSa.x26 = spF + 0x380#64)
    (hr_28 : rSa.x28 = a.cxPtr) (hr_29 : rSa.x29 = spF + 0xc90#64) (hsimd : SimdV10To15Eq rb0 rSa) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090
    Reaches onExit (plS.atomAddr mdpWin1090Atom.id + 0x104#64)
      ((CodeAtomLoaded mdpWin1090Atom plS ∗ ctx) ∗ regsOwn rSa ∗
        ptsToUninit (a.futPtr + 0x658#64) 0x130 ∗
        (ptsTo (a.futPtr + 0x718#64) .full kemBs -∗ KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec) ∗
        (ptsTo (a.futPtr + 0x740#64) .full opkBs -∗ OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp) ∗
        ptsToU128 (spF + 1008#64) .full (word128OfBytesLE opkBs 0) ∗
        ptsTo (spF + 1024#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++ leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
        ptsToU128 (spF + 1056#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
        ptsToU8 (spF + 1072#64) .full (opkBs.getD 64 0#8) ∗
        ptsTo (spF + 1392#64) .full kemBs ∗
        ptsTo (spF + 1712#64) .full pm.identityKey.publicKey.bytes.toList ∗
        ptsToU128 (spF + 2032#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
        ptsToU128 (spF + 2048#64) .full (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
        ptsTo (spF + 2368#64) .full ourIk.publicKey.bytes.toList ∗
        ptsTo (spF + 2400#64) .full ourIdSk.bytes.toList ∗
        ptsTo (spF + 2720#64) .full ourSpkKp.publicKey.bytes.toList ∗
        ptsTo (spF + 2752#64) .full ourSpkKp.privateKey.bytes.toList)
      (fun pc' => ⌜pc' = plS.atomAddr mdpWin1090Atom.id + 0x18c#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x0 = a.futPtr + 0x658#64 ∧ r'.x1 = a.futPtr + 0x398#64 ∧
          r'.x8 = spF + 0x3f0#64 ∧ r'.x19 = a.futPtr ∧ r'.x26 = spF + 0x380#64 ∧
          r'.x28 = a.cxPtr ∧ r'.x29 = spF + 0xc90#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (spF + 0x3f0#64) 65 ∗ ptsToUninit (spF + 0x570#64) 32 ∗
        ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x7f0#64) 32 ∗
        ptsToUninit (spF + 0x940#64) 64 ∗ ptsToUninit (spF + 0xaa0#64) 64) := by
  dsimp only; let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  have hcode : CodeAtomLoaded mdpWin1090Atom plS ∗ ctx ⊢ CodeAtomLoaded mdpWin1090Atom plS := sepConj_elim_left _ _
  have _ := hcode
  have h658_sp : ptsToUninit (a.futPtr + 0x658#64) 0x130 =
      (ptsToUninit (a.futPtr + 1624#64) 32 ∗ ptsToUninit (a.futPtr + 1656#64) 32 ∗ ptsToUninit (a.futPtr + 1688#64) 32 ∗ ptsToUninit (a.futPtr + 1720#64) 32 ∗ ptsToUninit (a.futPtr + 1752#64) 32 ∗ ptsToUninit (a.futPtr + 1784#64) 32 ∗ ptsToUninit (a.futPtr + 1816#64) 32 ∗ ptsToUninit (a.futPtr + 1848#64) 8 ∗ ptsToUninit (a.futPtr + 1856#64) 16 ∗ ptsToUninit (a.futPtr + 1872#64) 16 ∗ ptsToUninit (a.futPtr + 1888#64) 16 ∗ ptsToUninit (a.futPtr + 1904#64) 16 ∗ ptsToUninit (a.futPtr + 1920#64) 1 ∗ ptsToUninit (a.futPtr + 1921#64) 1 ∗ ptsToUninit (a.futPtr + 1922#64) 6) := by
    rw [show a.futPtr + 0x658#64 = a.futPtr + 1624#64 from rfl, split_uninit (a.futPtr + 1624#64) 32 272 0x130, show (a.futPtr + 1624#64) + 32#64 = a.futPtr + 1656#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1656#64) 32 240 272, show (a.futPtr + 1656#64) + 32#64 = a.futPtr + 1688#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1688#64) 32 208 240, show (a.futPtr + 1688#64) + 32#64 = a.futPtr + 1720#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1720#64) 32 176 208, show (a.futPtr + 1720#64) + 32#64 = a.futPtr + 1752#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1752#64) 32 144 176, show (a.futPtr + 1752#64) + 32#64 = a.futPtr + 1784#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1784#64) 32 112 144, show (a.futPtr + 1784#64) + 32#64 = a.futPtr + 1816#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1816#64) 32 80 112, show (a.futPtr + 1816#64) + 32#64 = a.futPtr + 1848#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (a.futPtr + 1848#64) 8 72 80, show (a.futPtr + 1848#64) + 8#64 = a.futPtr + 1856#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1856#64) 16 56 72, show (a.futPtr + 1856#64) + 16#64 = a.futPtr + 1872#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1872#64) 16 40 56, show (a.futPtr + 1872#64) + 16#64 = a.futPtr + 1888#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1888#64) 16 24 40, show (a.futPtr + 1888#64) + 16#64 = a.futPtr + 1904#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1904#64) 16 8 24, show (a.futPtr + 1904#64) + 16#64 = a.futPtr + 1920#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1920#64) 1 7 8, show (a.futPtr + 1920#64) + 1#64 = a.futPtr + 1921#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (a.futPtr + 1921#64) 1 6 7, show (a.futPtr + 1921#64) + 1#64 = a.futPtr + 1922#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq h658_sp]
  refine reaches_materialize_uninit (a.futPtr + 1922#64) 6 (by sep_frame; exact Entails.rfl) fun pad6 hl6 => ?_
  rw [regs_eq_of_fields rSa { rSa with sp := spF, x0 := if isSameAccountBool ourIk lName pm.identityKey rName then 1#64 else 0#64, x19 := a.futPtr, x21 := a.ctPtr + 0x90#64, x22 := spF + 2720#64, x23 := spF + 2368#64, x24 := a.futPtr + 0x398#64, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 } (hsp := hr_sp) (h0 := hr_0) (h19 := hr_19) (h21 := hr_21) (h22 := hr_22) (h23 := hr_23) (h24 := hr_24) (h26 := hr_26) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x18c; sym_bind_regs rOut
  rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
  rw [readSlice_0_32 (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
  rw [leBytes128_pair32_eq (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_drop16_eq (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2]
  simp only [trunc8_zext64]
  have hopk_d := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x740#64) hlOpk).symm
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_d
  dsimp only [ptsToU128, ptsToU8] at hopk_d
  sep_rw [Entails.of_eq hopk_d]
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x718#64) .full kemBs) (KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (sepImp_mp_swap (ptsTo (a.futPtr + 0x740#64) .full opkBs) (OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (pack_recipientParams m.Block a.futPtr a.ctPtr ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) pad6 hfut_lt hl6) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 1008#64) (bs := leBytes128 (word128OfBytesLE opkBs 0)) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1024#64) (bs := leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++ leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) 32 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1056#64) (bs := leBytes128 (word128OfBytesLE (opkBs.drop 48) 0)) 16 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (spF + 1072#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3f0#64) 16 32 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x3f0#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 1392#64) (bs := kemBs) 32 hlKem (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 1712#64) (bs := pm.identityKey.publicKey.bytes.toList) 32 pm.identityKey.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 2032#64) (bs := leBytes128 (word128OfBytesLE pm.baseKey.bytes.toList 0)) 16 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2048#64) (bs := leBytes128 (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0)) 16 rfl (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x7f0#64) 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 2368#64) (bs := ourIk.publicKey.bytes.toList) 32 ourIk.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2400#64) (bs := ourIdSk.bytes.toList) 32 ourIdSk.bytes.2 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x940#64) 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 2720#64) (bs := ourSpkKp.publicKey.bytes.toList) 32 ourSpkKp.publicKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 2752#64) (bs := ourSpkKp.privateKey.bytes.toList) 32 ourSpkKp.privateKey.bytes.2 (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xaa0#64) 32 32 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by simp only [Nat.reduceAdd]; sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))


/-! ## 2. `initialize_bob_session` Call + `SampleNttExcuseCtx` Discharge (`+0x121c -> +0x0994` / `+0x3558`) -/

private theorem reaches_step_call26_bob {onExit : ProcessOutcome → Prop}
    {ctx P R : SepProp} [SepPersistent ctx]
    {plS : LinkPlacement} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ctx ∗ regsOwn rb) ∗ R)
    (hctx : ctx ⊢ CodeAtomLoaded mdpWin1090Atom plS)
    (hven : plS.veneerAt mdpWin1090Atom.id 0x18c = none)
    (hcont : Reaches onExit (plS.symAddr initializeBobSessionSym)
      (ctx ∗ regsOwn { rb with x30 := (plS.atomAddr mdpWin1090Atom.id + BitVec.ofNat 64 0x18c) + 4#64 } ∗ R) post) :
    Reaches onExit (plS.atomAddr mdpWin1090Atom.id + BitVec.ofNat 64 0x18c) P post := by
  refine Reaches.mono_pre (Entails.trans hperm (Entails.of_eq (sepConj_assoc _ _ _))) ?_
  exact step_atom_call26_enter (atom := mdpWin1090Atom) (pl := plS) (off := 0x18c)
    (r := { offset := 0x18c, kind := .call26, target := .sym initializeBobSessionSym false, addend := 0 })
    hctx rfl rfl rfl rfl hven (by decide) rfl hcont

set_option maxHeartbeats 400000 in
/-- Calls `initialize_bob_session` at `+0x121c` (`mdpWin1090Atom + 0x18c`), discharges the
`¬ Kyber1024DecapsTerminates kpkSec` branch via `hp.initialize_bob_session_stuck` +
`reaches_of_sampleNttStuck`, and routes `.error` to `mdp_bob_err_1558` (`+0x1558 -> +0x3558`)
and `.ok bobSd0` via `relocHead_sessionStructure` to `mdp_bob_ok_1244` (`+0x1244 -> +0x0994`). -/
theorem mdp_bob_call_121c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {dqCt : Dfrac}
    {lName rName : List (BitVec 8)}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 48 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem)
    (hpa : 200000 + pops.callPhys ≤ pa) (hsa : 64 + pops.callSlots ≤ sa)
    (hkp : pm.kyberPayload = some kp)
    (hdec_ok : pops.allowSampleNttExcuse ∨ Kyber1024DecapsTerminates kpkSec)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx0 : rb.x0 = a.futPtr + 0x658#64) (hx1 : rb.x1 = a.futPtr + 0x398#64)
    (hx8 : rb.x8 = (rb0.sp - 0xcf0#64) + 0x3f0#64) (hx19 : rb.x19 = a.futPtr)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : (∃ err, pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .error err) →
      ∀ paE saE wSpe bs40 rErr, pa - pops.callPhys ≤ paE → sa - pops.callSlots ≤ saE → bs40.length = 40 →
        rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
        rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = wSpe →
        rErr.x22.truncate 32 = word32OfBytesLE bs40 0 → SimdV10To15Eq rb0 rErr →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
          (MdpErr3558Pre m a rb0 rErr rem paE saE wSpe bs40 [] curr' ctx
            (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame)) post)
    (hok : ∀ bobSd0 localRegFut paL saL rLr,
      pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0 →
      pa - (200000 + pops.callPhys) ≤ paL → sa - (64 + pops.callSlots) ≤ saL →
      rLr.sp = rb0.sp - 0xcf0#64 → rLr.x0 = localRegFut →
      rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id →
      rLr.x19 = a.futPtr → rLr.x20 = a.pollSretPtr → rLr.x21 = a.futPtr + 0x390#64 →
      rLr.x25 = a.futPtr + 0x4f2#64 → rLr.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      rLr.x27 = a.futPtr + 0x398#64 → rLr.x28 = a.cxPtr → rLr.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
        (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
          ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
          ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
          ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
          ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Frame) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x121c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x165 ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (a.futPtr + 0x788#64) 0x50 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  let selfSess := isSameAccountBool ourIk lName pm.identityKey rName
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 1008#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_344 : (spF + 1008#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by
    unfold mallocPhysCost mallocSlotsCost VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD
    simp only [show 16 < 131052 by omega, ↓reduceIte]; exact ⟨Nat.le_trans (Nat.min_le_right _ _) (by omega), by omega⟩
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 =
      (ptsToUninit (spF + 0xd8#64) 0x318 ∗ ptsToUninit (spF + 1008#64) 344 ∗ ptsToUninit (spF + 0x548#64) 0x558 ∗ ptsToUninit (spF + 0xaa0#64) 288 ∗ ptsToUninit (spF + 0xbc0#64) 0xc0) := by
    rw [split_uninit (spF + 0xd8#64) 0x318 0x890 0xba8, show (spF + 0xd8#64) + 0x318#64 = spF + 1008#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 1008#64) 344 0x738 0x890, show (spF + 1008#64) + 0x158#64 = spF + 0x548#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0x548#64) 0x558 0x1e0 0x738, show (spF + 0x548#64) + 0x558#64 = spF + 0xaa0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd], split_uninit (spF + 0xaa0#64) 288 0xc0 0x1e0, show (spF + 0xaa0#64) + 0x120#64 = spF + 0xbc0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq hd8_sp]
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp) (by sep_frame; exact Entails.rfl) ?_
  by_cases hterm : (pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp = true → Kyber1024DecapsTerminates kpkSec)
  · refine reaches_with_mdpSub mdpWin1090Atom 0x1090 0x18c hpl hctx mdpWin1090Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
    have _ := hcode; have hv18c := hven mdpWin1090Atom.id 0x18c; have _ := hv18c
    rw [regs_eq_of_fields rb { rb with sp := spF, x0 := a.futPtr + 0x658#64, x1 := a.futPtr + 0x398#64, x8 := spF + 1008#64, x19 := a.futPtr, x26 := spF + 0x380#64, x28 := a.cxPtr, x29 := rb0.sp - 0x60#64 } (hsp := hsp) (h0 := hx0) (h1 := hx1) (h8 := hx8) (h19 := hx19) (h26 := hx26) (h28 := hx28) (h29 := hx29)]
    have hst_bob : pops.callStack ≤ rem := by omega
    have hpa_bob : pops.callPhys ≤ pa := by omega
    have hsa_bob : pops.callSlots ≤ sa := by omega
    sym_call (liftMdpSymOk mdpWin1090Atom 0x1090 (hp.initialize_bob_session_ok hmlkem (spF + 1008#64) (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) (a.futPtr + 0x398#64) .full dqCt .full ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp selfSess ourSpkKp pa sa))
    sym_bind_regs rBob; have hcsBob := ‹CalleeSavedPreserved _ _›
    have hsimdBob : SimdV10To15Eq rb0 rBob := simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsBob)
    sym_open_inv as ⟨paB, saB, hpaB, hsaB⟩
    refine reaches_apply_sub (sepImp_mp_swap (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp selfSess (by sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    cases hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp selfSess ourSpkKp with
    | error err =>
      dsimp only [SessionStructureResultOwn]; sym_open_inv as ⟨tail288, _, hl288⟩
      refine reaches_apply_sub (spe_err_to_any m.Block ((spF + 1008#64) + 8#64) err) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 1008#64) + 8#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
      have h40_sp := split_tail40_words5 (((spF + 1008#64) + 8#64) + 8#64) hl40
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp; sep_rw [Entails.of_eq h40_sp]
      sym_steps; sym_bind_regs rErrB; exit_mdp2f_to ctx 0x1558#64
      sep_rw [Entails.of_eq h40_sp.symm]
      refine reaches_forget_u64 (spF + 1008#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1024#64) (bs := bs40) 40 hl40 (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1064#64) (bs := tail288) 288 hl288 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 1008#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 16 40 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 56 288 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq hd8_sp.symm]
      have hsp_lo : ptsToUninit spF 0x90 = (ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 8) := by
        rw [split_uninit spF 0x70 0x20 0x90, split_uninit (spF + 0x70#64) 8 0x18 0x20, show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega, split_uninit (spF + 0x78#64) 0x10 8 0x18, show (spF + 0x78#64) + 0x10#64 = spF + 0x88#64 by bv_omega]
      sep_rw [Entails.of_eq hsp_lo]
      refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 0x165 0xc0 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (a.futPtr + 0x738#64) 0x50 0x50 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre (by dsimp only [PollReadyVecResultOwn, spF]; simp only [Nat.reduceAdd]; sep_perm)
        (mdp_bob_err_1558 (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ Frame) (rb := rErrB) (pa := paB) (sa := saB) (wSpe := wSpe) (bs40 := bs40) (curr' := curr') (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdBob)
          (fun rErr => hcont_err ⟨err, hbob⟩ paB saB wSpe bs40 rErr hpaB hsaB hl40))
    | ok bobSd0 =>
      dsimp only [SessionStructureResultOwn]
      refine reaches_apply_sub (relocHead_sessionStructure m.Block bobSd0 (spF + 1008#64) (a.futPtr + 0x4f8#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨w0, bs336, hw0, hl336⟩
      have h336_6 : ptsTo ((spF + 1008#64) + 8#64) .full bs336 =
          (ptsToU64 (spF + 1016#64) .full (word64OfBytesLE bs336 0) ∗ ptsToU64 (spF + 1024#64) .full (word64OfBytesLE (bs336.drop 8) 0) ∗ ptsToU64 (spF + 1032#64) .full (word64OfBytesLE (bs336.drop 16) 0) ∗ ptsToU64 (spF + 1040#64) .full (word64OfBytesLE (bs336.drop 24) 0) ∗ ptsToU64 (spF + 1048#64) .full (word64OfBytesLE (bs336.drop 32) 0) ∗ ptsToU64 (spF + 1056#64) .full (word64OfBytesLE (bs336.drop 40) 0) ∗ ptsTo (spF + 1064#64) .full (bs336.drop 48)) := by
        rw [show (spF + 1008#64) + 8#64 = spF + 1016#64 by bv_omega, split_ptsTo_word64 (spF + 1016#64) (n := 328) hl336, split_ptsTo_word64 ((spF + 1016#64) + 8#64) (n := 320) (by simp [hl336]), split_ptsTo_word64 (((spF + 1016#64) + 8#64) + 8#64) (n := 312) (by simp [hl336]), split_ptsTo_word64 ((((spF + 1016#64) + 8#64) + 8#64) + 8#64) (n := 304) (by simp [hl336]), split_ptsTo_word64 (((((spF + 1016#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 296) (by simp [hl336]), split_ptsTo_word64 ((((((spF + 1016#64) + 8#64) + 8#64) + 8#64) + 8#64) + 8#64) (n := 288) (by simp [hl336])]
        simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq h336_6]
      sym_steps; sym_branch hbr_ok
      · exact False.elim (neg1_add1_ne_zero hw0.1 (by simpa using hbr_ok))
      · sym_bind_regs rOkB; exit_mdp2f_to ctx 0x1244#64
        sep_rw [Entails.of_eq h336_6.symm]
        have h4f3_sp : ptsToUninit (a.futPtr + 0x4f3#64) 0x165 = (ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToUninit (a.futPtr + 0x4f8#64) 0x158 ∗ ptsToUninit (a.futPtr + 0x650#64) 8) := by
          rw [split_uninit (a.futPtr + 0x4f3#64) 5 0x160 0x165, show (a.futPtr + 0x4f3#64) + 5#64 = a.futPtr + 0x4f8#64 by bv_omega, split_uninit (a.futPtr + 0x4f8#64) 0x158 8 0x160, show (a.futPtr + 0x4f8#64) + 0x158#64 = a.futPtr + 0x650#64 by bv_omega]
        have h788_sp : ptsToUninit (a.futPtr + 0x788#64) 0x50 = (ptsToUninit (a.futPtr + 0x788#64) 8 ∗ ptsToUninit (a.futPtr + 0x790#64) 8 ∗ ptsToUninit (a.futPtr + 0x798#64) 0x40) := by
          rw [split_uninit (a.futPtr + 0x788#64) 8 0x48 0x50, show (a.futPtr + 0x788#64) + 8#64 = a.futPtr + 0x790#64 by bv_omega, split_uninit (a.futPtr + 0x790#64) 8 0x40 0x48, show (a.futPtr + 0x790#64) + 8#64 = a.futPtr + 0x798#64 by bv_omega]
        sep_rw [Entails.of_eq h4f3_sp]; sep_rw [Entails.of_eq h788_sp]
        exact Reaches.mono_pre (by dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (mdp_bob_ok_1244 (rb := rOkB) (paB := paB) (saB := saB) (w0 := w0) (bs336 := bs336) (bobSd0 := bobSd0) (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hs ha hsp0 hf_le (by omega) (by omega) (by omega) hl336 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdBob)
            fun localRegFut rLr a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
              dsimp only; sep_rw [Entails.of_eq hd8_sp.symm]
              exact Reaches.mono_pre (by dsimp only [spF]; sep_perm)
                (hok bobSd0 localRegFut (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16) rLr hbob (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
  · have ⟨hpre_ok, hnot_term⟩ : pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp = true ∧ ¬ Kyber1024DecapsTerminates kpkSec := Classical.not_imp.mp hterm
    have hexc : pops.allowSampleNttExcuse := hdec_ok.resolve_right hnot_term
    refine reaches_with_mdpSub mdpWin1090Atom 0x1090 0x18c hpl hctx mdpWin1090Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode hven => ?_
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090
    refine reaches_step_call26_bob (by sep_frame; exact Entails.rfl) hcode (hven mdpWin1090Atom.id 0x18c) ?_
    let rbS := { rb with x30 := (plS.atomAddr mdpWin1090Atom.id + BitVec.ofNat 64 0x18c) + 4#64 }
    have hspS : rbS.sp.toNat % 16 = 0 := by dsimp [rbS]; rw [hsp]; exact hspF_al
    have hcall := hp.initialize_bob_session_stuck hexc rbS (spF + 1008#64) (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) (a.futPtr + 0x398#64) .full dqCt .full ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp selfSess ourSpkKp pa sa rem hspS (by omega) hx8 hx0 hx1 h3f0_al h3f0_344 hpre_ok hnot_term (by omega) (by omega)
    rw [shiftAtomPl_symAddr_apply]
    rw [show rbS.sp = spF from hsp] at hcall
    refine reaches_pers_extract (hp.excuseCtx hexc) (by sep_frame; exact Entails.rfl) ?_
    exact reaches_bind_framed (by dsimp only [spF]; sep_frame; exact Entails.rfl) hcall
      fun _ => reaches_of_sampleNttStuck (pl := pl) (by sep_frame; exact Entails.rfl)

/-! ## 3. `get_identity_key_pair` Poll, `idKpFut` Drop, & Bob Session Init (`+0x0748 -> +0x0994` / `+0x3558`) -/

set_option maxHeartbeats 400000 in
private theorem mdp_ppi_bob_from_1090 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rTo1090 : MachineRegs} {rem paI saI : Nat} {dqCt dqLoc dqRem : Dfrac} {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    {a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8} {skHead7 : List (BitVec 8)} {wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64}
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢ ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗ ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢ ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem) (hpa : 200000 + pops.callPhys ≤ paI) (hsa : 64 + pops.callSlots ≤ saI) (hkp : pm.kyberPayload = some kp)
    (hdec_ok : pops.allowSampleNttExcuse ∨ Kyber1024DecapsTerminates kpkSec)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hmlkem : pops.allowMlKem)
    (hr_sp : rTo1090.sp = rb0.sp - 0xcf0#64) (hr_19 : rTo1090.x19 = a.futPtr) (hr_20 : rTo1090.x20 = a.pollSretPtr) (hr_23 : rTo1090.x23 = wMid1)
    (hr_24 : rTo1090.x24 = a.futPtr + 0x2c8#64) (hr_26 : rTo1090.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_27 : rTo1090.x27 = wMid4) (hr_28 : rTo1090.x28 = a.cxPtr) (hr_29 : rTo1090.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64) (hsimd : SimdV10To15Eq rb0 rTo1090)
    (hcont_err : (∃ err, pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .error err) → ∀ paE saE wSpe bs40 rErr, paI - pops.callPhys ≤ paE → saI - pops.callSlots ≤ saE → bs40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = wSpe → rErr.x22.truncate 32 = word32OfBytesLE bs40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE wSpe bs40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ Frame)) post)
    (hok : ∀ bobSd0 localRegFut paL saL rLr, pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0 → paI - (200000 + pops.callPhys) ≤ paL → saI - (64 + pops.callSlots) ≤ saL → rLr.sp = rb0.sp - 0xcf0#64 → rLr.x0 = localRegFut → rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id → rLr.x19 = a.futPtr → rLr.x20 = a.pollSretPtr → rLr.x21 = a.futPtr + 0x390#64 → rLr.x25 = a.futPtr + 0x4f2#64 → rLr.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rLr.x27 = a.futPtr + 0x398#64 → rLr.x28 = a.cxPtr → rLr.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64) (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗ ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗ ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗ KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗ ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗ ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗ ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗ BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1090#64)
      (ctx ∗ regsOwn rTo1090 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ ptsToUninit spF 0x70 ∗ ptsToU64 (spF + 0x70#64) .full wMid0 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToU64 (spF + 0x88#64) .full wMid2 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToU64 (spF + 0xb0#64) .full wMid5 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToU64 (spF + 0xd0#64) .full wMid3 ∗ ptsToUninit (spF + 0xd8#64) 0x300 ∗ ptsTo (spF + 0x3d8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToUninit (spF + 0x3df#64) 17 ∗ ptsToUninit (spF + 1008#64) 65 ∗ ptsToUninit (spF + 1073#64) 7 ∗ ptsToUninit (spF + 0x438#64) 0x7c8 ∗ ptsToU64 (spF + 0xc00#64) .full w55 ∗ ptsToU8 (spF + 0xc08#64) .full a63 ∗ ptsToUninit (spF + 0xc09#64) 0x77 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paI saI ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc90#64 := by dsimp only [spF]; bv_omega
  have h4f3_sp : ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 =
      (ptsToUninit (a.futPtr + 0x4f3#64) 0x165 ∗ ptsToUninit (a.futPtr + 0x658#64) 0x130 ∗
        ptsToUninit (a.futPtr + 0x788#64) 0x10 ∗ ptsToUninit (a.futPtr + 0x798#64) 0x40) := by
    rw [split_uninit (a.futPtr + 0x4f3#64) 0x165 0x180 0x2e5, show (a.futPtr + 0x4f3#64) + 0x165#64 = a.futPtr + 0x658#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (a.futPtr + 0x658#64) 0x130 0x50 0x180, show (a.futPtr + 0x658#64) + 0x130#64 = a.futPtr + 0x788#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (a.futPtr + 0x788#64) 0x10 0x40 0x50, show (a.futPtr + 0x788#64) + 0x10#64 = a.futPtr + 0x798#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have h438_sp : ptsToUninit (spF + 0x438#64) 0x7c8 =
      (ptsToUninit (spF + 0x438#64) 0x138 ∗ ptsToUninit (spF + 0x570#64) 32 ∗
        ptsToUninit (spF + 0x590#64) 0x120 ∗ ptsToUninit (spF + 0x6b0#64) 32 ∗ ptsToUninit (spF + 0x6d0#64) 0x120 ∗
        ptsToUninit (spF + 0x7f0#64) 32 ∗ ptsToUninit (spF + 0x810#64) 0x130 ∗ ptsToUninit (spF + 0x940#64) 64 ∗
        ptsToUninit (spF + 0x980#64) 0x120 ∗ ptsToUninit (spF + 0xaa0#64) 64 ∗ ptsToUninit (spF + 0xae0#64) 0x120) := by
    rw [split_uninit (spF + 0x438#64) 0x138 0x690 0x7c8, show (spF + 0x438#64) + 0x138#64 = spF + 0x570#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x570#64) 32 0x670 0x690, show (spF + 0x570#64) + 32#64 = spF + 0x590#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x590#64) 0x120 0x550 0x670, show (spF + 0x590#64) + 0x120#64 = spF + 0x6b0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x6b0#64) 32 0x530 0x550, show (spF + 0x6b0#64) + 32#64 = spF + 0x6d0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x6d0#64) 0x120 0x410 0x530, show (spF + 0x6d0#64) + 0x120#64 = spF + 0x7f0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x7f0#64) 32 0x3f0 0x410, show (spF + 0x7f0#64) + 32#64 = spF + 0x810#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x810#64) 0x130 0x2c0 0x3f0, show (spF + 0x810#64) + 0x130#64 = spF + 0x940#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x940#64) 64 0x280 0x2c0, show (spF + 0x940#64) + 64#64 = spF + 0x980#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x980#64) 0x120 0x160 0x280, show (spF + 0x980#64) + 0x120#64 = spF + 0xaa0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0xaa0#64) 64 0x120 0x160, show (spF + 0xaa0#64) + 64#64 = spF + 0xae0#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq h4f3_sp]; sep_rw [Entails.of_eq h438_sp]
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec (a.futPtr + 0x3d8#64) (a.futPtr + 0x718#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair ourOpkKp (a.futPtr + 0x4b0#64) (a.futPtr + 0x740#64) (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_mdpSub mdpWin1090Atom 0x1090 0 hpl hctx mdpWin1090Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeB _ => ?_
  have _ := hcodeB
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin1090Atom.id 0x1090
  have hdup1 : CodeAtomLoaded mdpWin1090Atom plS ∗ ctx ⊢ (CodeAtomLoaded mdpWin1090Atom plS ∗ ctx) ∗ (CodeAtomLoaded mdpWin1090Atom plS ∗ ctx) := Entails.of_eq (pers_dup _)
  refine reaches_apply_sub hdup1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_stage_bob_pre_1090 ctx m a hp rb0 rTo1090 spF rem dqCt dqLoc dqRem lName rName lDev rDev pm ourIk ourIdSk ourSpkKp kemBs opkBs hlKem hlOpk a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 hfold_ik hfold_sk hpl ha hsp_lt hspF_al (by omega) hr_sp hr_19 hr_20 hr_23 hr_24 hr_26 hr_27 hr_28 hr_29 hsimd)
    fun pc1 => ?_
  sym_open_inv as ⟨rSa, hpc1, hSa_sp, hSa_0, hSa_19, hSa_21, hSa_22, hSa_23, hSa_24, hSa_26, hSa_28, hSa_29, hsimdSa⟩; rw [hpc1]
  refine reaches_apply_sub hdup1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (mdp_stage_bob_post_1194 ctx m a rb0 rSa spF lName rName pm ourIk ourIdSk ourSpkKp ourOpkKp kpkPub kpkSec kemBs opkBs hlKem hlOpk ha hsp_lt hspF_al hSa_sp hSa_0 hSa_19 hSa_21 hSa_22 hSa_23 hSa_24 hSa_26 hSa_28 hSa_29 hsimdSa)
    fun pc2 => ?_
  sym_open_inv as ⟨rPost, hpc2, hP_sp, hP_0, hP_1, hP_8, hP_19, hP_26, hP_28, hP_29, hsimdP⟩; rw [hpc2]
  exit_mdp2f_to ctx 0x121c#64
  refine reaches_apply_sub (sepImp_mp_swap (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗ PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗ IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x488#64) 8 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x28 65 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x788#64) 0x10 0x40 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit spF 0x70 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x78 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit spF 0x88 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 1008#64) 65 7 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h438_sp.symm]
  refine reaches_merge_uninit (spF + 0xd8#64) 0x300 7 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x307 17 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x318 72 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0x360 0x7c8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0xb28 9 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xd8#64) 0xb31 0x77 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
    (mdp_bob_call_121c (Frame := CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ Frame) (rb := rPost) (rem := rem) (pa := paI) (sa := saI) (dqCt := dqCt) (lName := lName) (rName := rName) (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourIk := ourIk) (ourIdSk := ourIdSk) (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr') m a hpl hctx hrt_ctx hm hlog hp hs ha hsp0 hf_le (by omega) hpa hsa hkp hdec_ok hbobPre hP_sp hP_0 hP_1 hP_8 hP_19 hP_26 hP_28 (hP_29.trans hx29_spF.symm) hsimdP
      (fun ⟨err, hbob⟩ paE saE wSpe bs40 rErr hpE hsE hl40 a1 a2 a3 a4 a5 a6 a7 =>
        Reaches.mono_pre (by dsimp only [MdpErr3558Pre]; sep_perm)
          (hcont_err ⟨err, hbob⟩ paE saE wSpe bs40 rErr hpE hsE hl40 a1 a2 a3 a4 a5 a6 a7))
      (fun bobSd0 localRegFut paL saL rLr hbob hpL hsL a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
        Reaches.mono_pre (by sep_perm)
          (hok bobSd0 localRegFut paL saL rLr hbob hpL hsL a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12))
      hmlkem)

set_option maxHeartbeats 400000 in
private theorem mdp_ppi_id_kp_some_0a28 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rToA28 : MachineRegs} {rem paI saI : Nat} {idKpFut : BitVec 64} {dqCt dqLoc dqRem : Dfrac} {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)} {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    {u0 u1 u2 u3 u4 u5 u6 a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8} {skHead7 pad7K : List (BitVec 8)} {wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64}
    (hl7K : pad7K.length = 7) (hfut_ne : idKpFut ≠ 0#64)
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢ ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗ ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗ ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢ ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack ≤ rem) (hpa : 200000 + pops.callPhys ≤ paI) (hsa : 64 + pops.callSlots ≤ saI) (hkp : pm.kyberPayload = some kp)
    (hdec_ok : pops.allowSampleNttExcuse ∨ Kyber1024DecapsTerminates kpkSec)
    (hbobPre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hmlkem : pops.allowMlKem)
    (hr_sp : rToA28.sp = rb0.sp - 0xcf0#64) (hr_19 : rToA28.x19 = a.futPtr) (hr_20 : rToA28.x20 = a.pollSretPtr) (hr_21 : rToA28.x21 = a.futPtr + 0x390#64) (hr_22 : rToA28.x22 = 0#64)
    (hr_24 : rToA28.x24 = a.futPtr + 0x2c8#64) (hr_25 : rToA28.x25 = a.futPtr + 0x4f2#64) (hr_26 : rToA28.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hr_27 : rToA28.x27 = a.futPtr + 0x398#64) (hr_28 : rToA28.x28 = a.cxPtr) (hr_29 : rToA28.x29 = (rb0.sp - 0xcf0#64) + 0xc90#64) (hsimd : SimdV10To15Eq rb0 rToA28)
    (hcont_err : (∃ err, pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .error err) → ∀ paE saE wSpe bs40 rErr, paI - pops.callPhys ≤ paE → saI - pops.callSlots ≤ saE → bs40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr → rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = wSpe → rErr.x22.truncate 32 = word32OfBytesLE bs40 0 → SimdV10To15Eq rb0 rErr → Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64) (MdpErr3558Pre m a rb0 rErr rem paE saE wSpe bs40 [] curr' ctx (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ Frame)) post)
    (hok : ∀ bobSd0 localRegFut paL saL rLr, pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0 → paI - (200000 + pops.callPhys) ≤ paL → saI - (64 + pops.callSlots) ≤ saL → rLr.sp = rb0.sp - 0xcf0#64 → rLr.x0 = localRegFut → rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id → rLr.x19 = a.futPtr → rLr.x20 = a.pollSretPtr → rLr.x21 = a.futPtr + 0x390#64 → rLr.x25 = a.futPtr + 0x4f2#64 → rLr.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 → rLr.x27 = a.futPtr + 0x398#64 → rLr.x28 = a.cxPtr → rLr.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64) (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗ ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗ ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗ KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗ ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗ ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗ ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗ BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗ ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Frame) post) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0a28#64)
      (ctx ∗ regsOwn rToA28 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗ SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗ ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗ MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗ ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗ OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗ ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗ ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗ ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗ ptsToUninit idKpFut 16 ∗ m.Block idKpFut 16 ∗ PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToUninit (spF + 0xb0#64) 16 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗ ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0x300 ∗ ptsTo (spF + 0x3d8#64) .full [u0, u1, u2, u3, u4, u5, u6] ∗ ptsToUninit (spF + 0x3df#64) 17 ∗ ptsTo (spF + 1008#64) .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗ ptsToU64 (spF + 1016#64) .full wMid0 ∗ ptsToU64 (spF + 1024#64) .full wMid1 ∗ ptsToU64 (spF + 1032#64) .full wMid2 ∗ ptsToU64 (spF + 1040#64) .full wMid3 ∗ ptsToU64 (spF + 1048#64) .full wMid4 ∗ ptsToU64 (spF + 1056#64) .full wMid5 ∗ ptsToU64 (spF + 1064#64) .full w55 ∗ ptsToU8 (spF + 1072#64) .full a63 ∗ ptsTo (spF + 1073#64) .full pad7K ∗ ptsToUninit (spF + 0x438#64) 0x7c8 ∗ ptsToUninit (spF + 0xc00#64) 8 ∗ ptsToUninit (spF + 0xc08#64) 1 ∗ ptsToUninit (spF + 0xc09#64) 0x77 ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paI saI ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_mdpSub mdpWin0a28Atom 0x0a28 0 hpl hctx mdpWin0a28Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeA hvenA => ?_
  have _ := hcodeA; have hv74 := hvenA mdpWin0a28Atom.id 0x74; have _ := hv74
  rw [regs_eq_of_fields rToA28 { rToA28 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x22 := 0#64, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 } (hsp := hr_sp) (h19 := hr_19) (h20 := hr_20) (h21 := hr_21) (h22 := hr_22) (h24 := hr_24) (h25 := hr_25) (h26 := hr_26) (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  sym_steps to 0x58; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimd
  refine reaches_step_sub ctx mdpWin0a28Atom 0x0a28 rPreD spF rem
    (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0a28Atom.id 0x0a28).atomAddr mdpWin0a28Atom.id + 0x64#64)
    (by sep_frame; exact Entails.rfl)
    (fun [_] => by
      sym_branch hdz
      · sym_pack_post
      · sym_steps to 0x60; sym_step; sym_bind_regs rCD
        refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0a28Atom.id 0x0a28).atomAddr mdpWin0a28Atom.id + 0x64#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
        rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
    fun rD hcsD => ?_
  have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
  rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := idKpFut, x22 := 0#64, x23 := wMid1, x24 := a.futPtr + 0x2c8#64, x25 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x26 := spF + 0x380#64, x27 := wMid4, x28 := a.cxPtr, x29 := spF + 0xc90#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  sym_steps; sym_call (liftMdpSymOk mdpWin0a28Atom 0x0a28 (dealloc_no_refund_in_hrm_ctx m idKpFut 16 paI saI hpl hrt_ctx hm))
  sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
  sym_steps; sym_bind_regs rTo1090; exit_mdp2f_to ctx 0x1090#64
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x88#64) wMid2 (a.futPtr + 0x398#64)).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64) wMid5 (a.futPtr + 0x390#64)).symm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, readSlice_7_0_4, writeSlice_7_0, writeSlice_7_3, leBytes32_word32_4, trunc8_zext64]
  refine reaches_forget_ptsTo_len (spF + 1008#64) (bs := [0#8, a0, a1, a2, a3, a4, a5, a6]) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1024#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1032#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1040#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1048#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1056#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 1064#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u8 (spF + 1072#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_ptsTo_len (spF + 1073#64) (bs := pad7K) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 1008#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU8, spF]; simp only [Nat.reduceAdd]; sep_perm)
    (mdp_ppi_bob_from_1090 (Frame := Frame) (rTo1090 := rTo1090) (rem := rem) (paI := paI) (saI := saI) (dqCt := dqCt) (dqLoc := dqLoc) (dqRem := dqRem) (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev) (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourIk := ourIk) (ourIdSk := ourIdSk) (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr') m a hfold_ik hfold_sk hpl hctx hrt_ctx hm hlog hp hs ha hsp0 hf_le hrem hpa hsa hkp hdec_ok hbobPre hmlkem rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF) hcont_err hok)

set_option maxHeartbeats 400000 in
/-- Verifies `get_identity_key_pair` polling at `+0x0748`, `idKpFut` drop + deallocation at `+0x0a28`,
`none -> +0x15b0 -> +0x3558` via `mdp_ppi_err_drop_kem_15b0`, and `some (ourIk, ourIdSk) -> +0x1090 -> +0x121c -> +0x0994`
via `mdp_stage_bob_pre_1090` + `mdp_stage_bob_post_1194` + `mdp_bob_call_121c`. -/
theorem mdp_ppi_id_kp_and_bob_0748 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre Frame : SepProp}
    {rb0 rb : MachineRegs} {rem pa sa : Nat} {idKpFut wB0 wD0 : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair} {ourOpkKp : Option KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {curr' : Option ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa : 200000 + pops.callPhys + sops.keyPollPhys ≤ pa) (hsa : 64 + pops.callSlots + sops.keyPollSlots ≤ sa)
    (hkp : pm.kyberPayload = some kp)
    (hdec_ok : pops.allowSampleNttExcuse ∨ Kyber1024DecapsTerminates kpkSec)
    (hbobPre : ∀ ourIk ourIdSk, evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
      pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext ourOpkKp)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hsp : rb.sp = rb0.sp - 0xcf0#64) (hx0 : rb.x0 = idKpFut)
    (hx1 : rb.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id) (hx19 : rb.x19 = a.futPtr)
    (hx20 : rb.x20 = a.pollSretPtr) (hx21 : rb.x21 = a.futPtr + 0x390#64)
    (hx24 : rb.x24 = a.futPtr + 0x2c8#64) (hx25 : rb.x25 = a.futPtr + 0x4f2#64)
    (hx26 : rb.x26 = (rb0.sp - 0xcf0#64) + 0x380#64) (hx27 : rb.x27 = a.futPtr + 0x398#64)
    (hx28 : rb.x28 = a.cxPtr) (hx29 : rb.x29 = rb0.sp - 0x60#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hcont_err : (evalGetIdentityKeyPair entries chIdOwn = none ∨
        ∃ ourIk ourIdSk err, evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) ∧
          pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp
            (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .error err) →
      ∀ paE saE w0 tail40 rErr, pa - (pops.callPhys + sops.keyPollPhys) ≤ paE → sa - (pops.callSlots + sops.keyPollSlots) ≤ saE →
        tail40.length = 40 → rErr.sp = rb0.sp - 0xcf0#64 → rErr.x19 = a.futPtr → rErr.x20 = a.pollSretPtr →
        rErr.x27 = (rb0.sp - 0xcf0#64) + 0x220#64 → rErr.x23 = w0 →
        rErr.x22.truncate 32 = word32OfBytesLE tail40 0 → SimdV10To15Eq rb0 rErr →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x3558#64)
          (MdpErr3558Pre m a rb0 rErr rem paE saE w0 tail40 [] curr' ctx
            (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
              CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
              CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
              DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
              openatCap ∗ fsEntries dqFs entries ∗ Frame)) post)
    (hok : ∀ ourIk ourIdSk bobSd0 localRegFut paL saL rLr,
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
      pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec kp.ciphertext ourOpkKp
        (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0 →
      pa - (200000 + pops.callPhys + sops.keyPollPhys) ≤ paL →
      sa - (64 + pops.callSlots + sops.keyPollSlots) ≤ saL →
      rLr.sp = rb0.sp - 0xcf0#64 → rLr.x0 = localRegFut →
      rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id →
      rLr.x19 = a.futPtr → rLr.x20 = a.pollSretPtr → rLr.x21 = a.futPtr + 0x390#64 →
      rLr.x25 = a.futPtr + 0x4f2#64 → rLr.x26 = (rb0.sp - 0xcf0#64) + 0x380#64 →
      rLr.x27 = a.futPtr + 0x398#64 → rLr.x28 = a.cxPtr → rLr.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xcf0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
        (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
          ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
          SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
          ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
          MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗ ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
          ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗ ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
          ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗ ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
          SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
          ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
          ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
          KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
          ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
          ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
          ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
          ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
          BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8 ∗
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
          CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
          CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
          DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
          openatCap ∗ fsEntries dqFs entries ∗
          ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
          ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
          ptsToUninit (spF + 0xb0#64) 8 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
          ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
          ptsToUninit (spF + 0xd0#64) 8 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
          MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paL saL ∗ Frame) post)
    (hmlkem : pops.allowMlKem := by trivial) :
    let spF := rb0.sp - 0xcf0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0748#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
        ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] curr' ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x70 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 7 ∗
        MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗ ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
        OptKeyPairAt (a.futPtr + 0x4b0#64) .full ourOpkKp ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗ ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
        ptsToU64 (a.futPtr + 0x4f8#64) .full idKpFut ∗
        ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
        ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
        BoxedFuture16SelfOwn m.Block idKpFut a.identityStorePtr 0#8 ∗
        PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
        openatCap ∗ fsEntries dqFs entries ∗
        ptsToUninit spF 0x90 ∗ ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0x98#64) 0x10 ∗ ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x4f2#64) ∗
        ptsToU64 (spF + 0xb0#64) .full wB0 ∗ ptsToU64 (spF + 0xb8#64) .full (a.futPtr + 0x390#64) ∗
        ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗ ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
        ptsToU64 (spF + 0xd0#64) .full wD0 ∗ ptsToUninit (spF + 0xd8#64) 0xba8 ∗
        MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only; set spF := rb0.sp - 0xcf0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1; have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc90 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_al : (spF + 1008#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3f0_72 : (spF + 1008#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc90#64 := by dsimp only [spF]; bv_omega
  have hsp_lo : ptsToUninit spF 0x90 = (ptsToUninit spF 0x70 ∗ ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x78#64) 0x10 ∗ ptsToUninit (spF + 0x88#64) 8) := by
    rw [split_uninit spF 0x70 0x20 0x90, split_uninit (spF + 0x70#64) 8 0x18 0x20, show (spF + 0x70#64) + 8#64 = spF + 0x78#64 by bv_omega, split_uninit (spF + 0x78#64) 0x10 8 0x18, show (spF + 0x78#64) + 0x10#64 = spF + 0x88#64 by bv_omega]
  have hd8_sp : ptsToUninit (spF + 0xd8#64) 0xba8 =
      (ptsToUninit (spF + 0xd8#64) 0x300 ∗ ptsToUninit (spF + 0x3d8#64) 7 ∗ ptsToUninit (spF + 0x3df#64) 17 ∗
        ptsToUninit (spF + 1008#64) 72 ∗ ptsToUninit (spF + 0x438#64) 0x7c8 ∗
        ptsToUninit (spF + 0xc00#64) 8 ∗ ptsToUninit (spF + 0xc08#64) 1 ∗ ptsToUninit (spF + 0xc09#64) 0x77) := by
    rw [split_uninit (spF + 0xd8#64) 0x300 0x8a8 0xba8, show (spF + 0xd8#64) + 0x300#64 = spF + 0x3d8#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x3d8#64) 7 0x8a1 0x8a8, show (spF + 0x3d8#64) + 7#64 = spF + 0x3df#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x3df#64) 17 0x890 0x8a1, show (spF + 0x3df#64) + 17#64 = spF + 1008#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 1008#64) 72 0x848 0x890, show (spF + 1008#64) + 72#64 = spF + 0x438#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0x438#64) 0x7c8 0x80 0x848, show (spF + 0x438#64) + 0x7c8#64 = spF + 0xc00#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0xc00#64) 8 0x78 0x80, show (spF + 0xc00#64) + 8#64 = spF + 0xc08#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd],
      split_uninit (spF + 0xc08#64) 1 0x77 0x78, show (spF + 0xc08#64) + 1#64 = spF + 0xc09#64 by simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq hd8_sp]
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_mdpSub mdpWin0748Atom 0x0748 0 hpl hctx mdpWin0748Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields rb { rb with sp := spF, x0 := idKpFut, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 } (hsp := hsp) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h20 := hx20) (h21 := hx21) (h24 := hx24) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29.trans hx29_spF)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollI
  have hsimdPI : SimdV10To15Eq rb0 rPollI := simdV10To15Eq_upd hsimd
  refine reaches_blr_call (rb := rPollI) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0748Atom.id 0x0748).atomAddr mdpWin0748Atom.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _) (hs.poll_get_id_kp_ok (spF + 1008#64) idKpFut a.identityStorePtr dqIdOwn dqFs entries chIdOwn pa sa)) hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by rw [show rPollI.sp = spF from rfl]; dsimp only [getIdentityKeyPairPollSpec]; rw [pure_eq_emp ⟨rfl, rfl, h3f0_al, h3f0_72, hv_id, by omega, by omega⟩, emp_sepConj]; sep_frame; try exact Entails.rfl) fun rI2 hcsI2 => ?_
  rw [show rPollI.sp = spF from rfl]; dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  have hsimdI2 : SimdV10To15Eq rb0 rI2 := simdV10To15Eq_step hsimdPI hcsI2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block idKpFut a.identityStorePtr 1#8) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rI2 { rI2 with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := a.futPtr + 0x390#64, x24 := a.futPtr + 0x2c8#64, x25 := a.futPtr + 0x4f2#64, x26 := spF + 0x380#64, x27 := a.futPtr + 0x398#64, x28 := a.cxPtr, x29 := spF + 0xc90#64 } (hsp := hcsI2.sp_eq) (h19 := hcsI2.x19_eq) (h20 := hcsI2.x20_eq) (h21 := hcsI2.x21_eq) (h24 := hcsI2.x24_eq) (h25 := hcsI2.x25_eq) (h26 := hcsI2.x26_eq) (h27 := hcsI2.x27_eq) (h28 := hcsI2.x28_eq) (h29 := hcsI2.x29_eq)]
  refine reaches_forget_u64 (spF + 0x90#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x88#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xa8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0xd0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit (spF + 0x3d8#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  cases hid : evalGetIdentityKeyPair entries chIdOwn with
  | none =>
    dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7E, tail16, _, hl7E, hl16⟩
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, rfl⟩ := obtain_bytes7 hl7E
    have h8_err : (ptsToU8 (spF + 1008#64) .full 1#8 ∗ ptsTo ((spF + 1008#64) + 1#64) .full [p0, p1, p2, p3, p4, p5, p6]) = ptsTo (spF + 1008#64) .full [1#8, p0, p1, p2, p3, p4, p5, p6] := by
      dsimp only [ptsToU8]; exact (ptsTo_append (addr := spF + 1008#64) (dq := .full) (bs1 := [1#8]) (bs2 := [p0, p1, p2, p3, p4, p5, p6]) (by simp)).symm
    sep_rw [Entails.of_eq h8_err]
    refine reaches_apply_sub (relocHead_speAny m.Block ((spF + 1008#64) + 8#64) a.pollSretPtr hsret_48) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    have h40_sp := split_tail40_words5 (((spF + 1008#64) + 8#64) + 8#64) hl40
    have ht16_8 := split_ptsTo_word64 ((spF + 1008#64) + 56#64) (bs := tail16) (n := 8) hl16
    rcases ht8 : tail16.drop 8 with _ | ⟨tb8, tail7E⟩; · exfalso; simpa [hl16] using congrArg List.length ht8
    have htl7E : tail7E.length = 7 := by simpa [hl16] using congrArg List.length ht8
    have ht8_sp : ptsTo (((spF + 1008#64) + 56#64) + 8#64) .full (tail16.drop 8) = (ptsToU8 (spF + 1072#64) .full tb8 ∗ ptsTo (spF + 1073#64) .full tail7E) := by
      rw [ht8, show tb8 :: tail7E = [tb8] ++ tail7E from rfl, ptsTo_append (by simp [htl7E]), show BitVec.ofNat 64 ([tb8] : List (BitVec 8)).length = 1#64 from rfl]
      dsimp only [ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_sp ht16_8
    sep_rw [Entails.of_eq h40_sp]; sep_rw [Entails.of_eq ht16_8]; sep_rw [Entails.of_eq ht8_sp]
    sym_steps; sym_bind_regs rToA28; exit_mdp2f_to ctx 0x0a28#64
    refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
    refine reaches_with_mdpSub mdpWin0a28Atom 0x0a28 0 hpl hctx mdpWin0a28Atom_ok rfl (by sep_frame; exact Entails.rfl) fun [_] hcodeA hvenA => ?_
    have _ := hcodeA; have hv74 := hvenA mdpWin0a28Atom.id 0x74; have _ := hv74
    sym_steps to 0x58; sym_bind_regs rPreD; have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdI2)
    refine reaches_step_sub ctx mdpWin0a28Atom 0x0a28 rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0a28Atom.id 0x0a28).atomAddr mdpWin0a28Atom.id + 0x64#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x60; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem) (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id mdpWin0a28Atom.id 0x0a28).atomAddr mdpWin0a28Atom.id + 0x64#64) (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok) hspF_al rfl (by dsimp [noopRetSpec]; omega) (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD { rD with sp := spF, x19 := a.futPtr, x20 := a.pollSretPtr, x21 := idKpFut, x22 := 1#64, x23 := word64OfBytesLE bs40 0, x24 := a.futPtr + 0x2c8#64, x25 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x26 := spF + 0x380#64, x27 := word64OfBytesLE (bs40.drop 24) 0, x28 := a.cxPtr, x29 := spF + 0xc90#64 } (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps; sym_call (liftMdpSymOk mdpWin0a28Atom 0x0a28 (dealloc_no_refund_in_hrm_ctx m idKpFut 16 paI saI hpl hrt_ctx hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›; have hsimdF : SimdV10To15Eq rb0 rF := simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_bind_regs rTo15b0; exit_mdp2f_to ctx 0x15b0#64
    sep_rw [Entails.of_eq h40_sp.symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x88#64) (word64OfBytesLE (bs40.drop 8) 0) (a.futPtr + 0x398#64)).symm]
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64) (word64OfBytesLE (bs40.drop 32) 0) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, leBytes32_word32_4, trunc8_zext64]
    refine reaches_forget_ptsTo_len (spF + 0x3d8#64) (bs := [p0, p1, p2, p3, p4, p5, p6]) 7 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 1008#64) (bs := [1#8, p0, p1, p2, p3, p4, p5, p6]) 8 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 1016#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 1024#64) (bs := bs40) 40 hl40 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 1064#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (spF + 1072#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (spF + 1073#64) (bs := tail7E) 7 htl7E (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 1008#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 16 40 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 1008#64) 65 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 3072#64) _ (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (spF + 3080#64) _ (by (try dsimp only [ptsToU8]); sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq hd8_sp.symm]
    refine reaches_forget_u64 (spF + 0x70#64) _ (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0x88#64) _ (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq hsp_lo.symm]
    refine reaches_forget_u64 (spF + 0xa8#64) _ (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0x98#64) 0x10 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc0#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (spF + 0xc8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (spF + 0xb8#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x488#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_reloc (reloc_optKeyPair ourOpkKp) (a.futPtr + 0x4b0#64) (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x488#64) 8 0x20 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x488#64) 0x28 65 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u8 (a.futPtr + 0x4f2#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (a.futPtr + 0x4f8#64) _ (by sep_frame; exact Entails.rfl) ?_; refine reaches_forget_u64 (a.futPtr + 0x500#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_; refine reaches_merge_uninit (a.futPtr + 0x4f3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [MdpPpiStackErrOwn, PollReadyVecResultOwn, ptsToU64, spF]; simp only [Nat.reduceAdd]; sep_perm)
      (mdp_ppi_err_drop_kem_15b0 (Frame := PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗ CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗ CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗ DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (rb := rTo15b0) (pa := paI) (sa := saI) (w0 := wSpe) (tail40 := bs40) (prev := []) (curr := curr') (ourSpkKp := ourSpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) m a hpl hctx hrt_ctx hm hlog ha hsp0 hf_le (by omega) hwSpe hl40 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF)
        (fun rErr => hcont_err (Or.inl hid) paI saI wSpe bs40 rErr (by omega) (by omega) hl40))
  | some idPair =>
    rcases idPair with ⟨ourIk, ourIdSk⟩
    dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4, wMid5, w55, a63, hsp_id, hfold_ik, hfold_sk⟩ :=
      split_id_kp_sret_1 (spF + 1008#64) (a.futPtr + 0x798#64) ourIk ourIdSk
    refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps; sym_bind_regs rToA28; exit_mdp2f_to ctx 0x0a28#64
    exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU8, spF]; simp only [Nat.reduceAdd]; sep_perm)
      (mdp_ppi_id_kp_some_0a28 (Frame := DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗ openatCap ∗ fsEntries dqFs entries ∗ Frame) (rToA28 := rToA28) (rem := rem) (paI := paI) (saI := saI) (idKpFut := idKpFut) (dqCt := dqCt) (dqLoc := dqLoc) (dqRem := dqRem) (lName := lName) (rName := rName) (lDev := lDev) (rDev := rDev) (pm := pm) (kp := kp) (innerAddrs := innerAddrs) (ourIk := ourIk) (ourIdSk := ourIdSk) (ourSpkKp := ourSpkKp) (ourOpkKp := ourOpkKp) (kpkPub := kpkPub) (kpkSec := kpkSec) (curr' := curr') (u0 := u0) (u1 := u1) (u2 := u2) (u3 := u3) (u4 := u4) (u5 := u5) (u6 := u6) (a0 := a0) (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6) (a63 := a63) (skHead7 := skHead7) (pad7K := pad7K) (wMid0 := wMid0) (wMid1 := wMid1) (wMid2 := wMid2) (wMid3 := wMid3) (wMid4 := wMid4) (wMid5 := wMid5) (w55 := w55) m a hl7K hfut_ne hfold_ik hfold_sk hpl hctx hrt_ctx hm hlog hp hs ha hsp0 hf_le (by omega) (by omega) (by omega) hkp hdec_ok (hbobPre ourIk ourIdSk hid) hmlkem rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdI2)
        (fun ⟨err, hbob⟩ paE saE wSpe bs40 rErr hpE hsE hl40 a1 a2 a3 a4 a5 a6 a7 =>
          Reaches.mono_pre (by dsimp only [MdpErr3558Pre]; sep_perm)
            (hcont_err (Or.inr ⟨ourIk, ourIdSk, err, hid, hbob⟩) paE saE wSpe bs40 rErr (by omega) (by omega) hl40 a1 a2 a3 a4 a5 a6 a7))
        (fun bobSd0 localRegFut paL saL rLr hbob hpL hsL a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
          Reaches.mono_pre (by sep_perm)
            (hok ourIk ourIdSk bobSd0 localRegFut paL saL rLr hid hbob (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)))

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2f
