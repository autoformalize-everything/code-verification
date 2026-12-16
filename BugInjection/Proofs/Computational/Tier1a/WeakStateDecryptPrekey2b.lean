/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2a
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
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
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e

/-!
# `Historical/WeakState` `message_decrypt_prekey` Stage A Part 2b (`WeakStateDecryptPrekey2b`)

Verifies Steps 6a (`0x075c -> 0x0a28 -> 0x1064 -> 0x0994`: poll `idkp`,
`is_same_account`, `RecipientParamsOwn` at `a.futPtr + 0x658`,
`initialize_bob_session`, stage `bobSd0` to `a.futPtr + 0x4f8`,
`get_local_registration_id`) and 6b (`0x0994 -> 0x0ac0 -> 0x15a8`: poll
`localRegId`, `SessionRecord::promote_state`, drop `KemKeyPairOwn`, branch to
Stage B `+0x15a8`).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open CryptoGames.MLKEM (Kyber1024DecapsTerminates)
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool identityKeyIsSameAccountSpec_frameX16
  identityKeyIsSameAccountSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (
  pure_eq_emp ptsToU64_pair_eq reloc_sessionStructure reaches_forget_reloc
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpFrontArgs MdpFrontArgsValid MdpArgsBlock MdpPpiEnv simdV10To15Eq_upd
  sepImp_mp_swap reaches_pers_extract reaches_bupd_sub reaches_with_fut_vt
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_bind_framed
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2e
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey1

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  getIdentityKeyPairPollSpec_frameX16 getIdentityKeyPairPollSpec_frameX30
  getLocalRegistrationIdPollSpec_frameX16 getLocalRegistrationIdPollSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  initializeBobSessionSpec_frameX16 initializeBobSessionSpec_frameX30
  sessionRecordPromoteStateSpec_frameX16 sessionRecordPromoteStateSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32 trunc8_zext64
  orr_wzr_trunc32 word128_leBytes128_pair_0 word128_leBytes128_pair_16

/-! ## 1. Local `OptPreKeyIdAt` Unpacker -/

private theorem ws_optPreKeyId_none_join (p : BitVec 64) (dq : Dfrac) :
    OptPreKeyIdAt p dq none ⊢
      ∃ₛ pad4 : List (BitVec 8), ⌜pad4.length = 4⌝ ∗
        ptsTo p dq (leBytes32 0#32 ++ pad4) ∗
        (ptsTo p dq (leBytes32 0#32 ++ pad4) -∗ OptPreKeyIdAt p dq none) := by
  dsimp only [OptPreKeyIdAt]
  refine sepExists_elim fun pad4 => pure_sepConj_elim_left fun ⟨h8, hl4⟩ => ?_
  have hj : (ptsToU32 p dq 0#32 ∗ ptsTo (p + 4#64) dq pad4) =
      ptsTo p dq (leBytes32 0#32 ++ pad4) := by
    have hp := (ptsTo_append (addr := p) (dq := dq) (bs1 := leBytes32 0#32)
      (bs2 := pad4) (by simp [hl4])).symm
    dsimp only [ptsToU32]; simpa only [show (leBytes32 0#32).length = 4 from rfl] using hp
  rw [hj]; refine Entails.trans ?_ (sepExists_intro _ pad4)
  refine pure_sepConj_intro_left hl4 (Entails.trans (Entails.of_eq (AtomSep.sepConj_emp _).symm)
    (sepConj_mono_right _ (sepImp_intro ?_)))
  rw [emp_sepConj, ← hj]; refine Entails.trans ?_ (sepExists_intro _ pad4)
  rw [pure_eq_emp ⟨h8, hl4⟩, emp_sepConj]; exact Entails.rfl

private abbrev WsStagedBobKeys (spF : BitVec 64) (pm : PreKeySignalMessage)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (ourSpkKp : KeyPair)
    (kemBs opkBs : List (BitVec 8)) : SepProp :=
  ptsToU128 (spF + 0x3e0#64) .full (word128OfBytesLE opkBs 0) ∗
  ptsTo (spF + 0x3f0#64) .full
    (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0) ++
     leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
  ptsToU128 (spF + 0x410#64) .full (word128OfBytesLE (opkBs.drop 48) 0) ∗
  ptsToU8 (spF + 0x420#64) .full (opkBs.getD 64 0#8) ∗
  ptsTo (spF + 0x560#64) .full kemBs ∗
  ptsTo (spF + 0x6a0#64) .full pm.identityKey.publicKey.bytes.toList ∗
  ptsToU128 (spF + 0x7e0#64) .full (word128OfBytesLE pm.baseKey.bytes.toList 0) ∗
  ptsToU128 (spF + 0x7f0#64) .full
    (word128OfBytesLE (pm.baseKey.bytes.toList.drop 16) 0) ∗
  ptsTo (spF + 0x930#64) .full ourIk.publicKey.bytes.toList ∗
  ptsTo (spF + 0x950#64) .full ourIdSk.bytes.toList ∗
  ptsTo (spF + 0xa90#64) .full ourSpkKp.publicKey.bytes.toList ∗
  ptsTo (spF + 0xab0#64) .full ourSpkKp.privateKey.bytes.toList

abbrev WsStep6BobPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (bobSd0 : ProtoSessionData) (kpkPub kpkSec : List (BitVec 8))
    (localRegFut : BitVec 64) : SepProp :=
  SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0 ∗
  ptsToU64 (a.futPtr + 0x650#64) .full (a.futPtr + 0x4f8#64) ∗
  ptsToUninit (a.futPtr + 0x658#64) 0xc0 ∗
  KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec ∗
  ptsToUninit (a.futPtr + 0x738#64) 0x50 ∗
  ptsToU64 (a.futPtr + 0x788#64) .full localRegFut ∗
  ptsToU64 (a.futPtr + 0x790#64) .full (pl.atomAddr getLocalRegistrationIdFutVtAtom.id) ∗
  BoxedFuture16SelfOwn m.Block localRegFut a.identityStorePtr 0#8

/-! ## 2. Bob Staging Pre (`0x1064 -> 0x1164`) & Post (`0x1164 -> 0x11ec`) -/

private theorem ws_stage_bob_pre_1064 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded wsMdpWin_1064
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 r : MachineRegs) (spF : BitVec 64) (rem : Nat)
    (dqCt dqLoc dqRem : Dfrac) (lName rName : List (BitVec 8)) (lDev rDev : BitVec 8)
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (kemBs opkBs : List (BitVec 8))
    (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (skHead7 : List (BitVec 8))
    (wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55 : BitVec 64)
    (hfold_ik : (ptsTo (a.futPtr + 0x798#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 7#64) .full wMid0 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 15#64) .full wMid1 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 23#64) .full wMid2 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 31#64) .full wMid3) ⊢
      ptsTo (a.futPtr + 0x798#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7)
    (hfold_sk : (ptsTo ((a.futPtr + 0x798#64) + 32#64) .full skHead7 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 39#64) .full wMid4 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 47#64) .full wMid5 ∗
      ptsToU64 ((a.futPtr + 0x798#64) + 55#64) .full w55 ∗
      ptsToU8 ((a.futPtr + 0x798#64) + 63#64) .full a63) ⊢
      ptsTo ((a.futPtr + 0x798#64) + 32#64) .full ourIdSk.bytes.toList)
    (hven : ∀ id off, pl.veneerAt id off = none)
    (ha : MdpFrontArgsValid a)
    (_hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 1184 ≤ rem)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr)
    (hr_23 : r.x23 = wMid1) (hr_24 : r.x24 = wMid2)
    (hr_26 : r.x26 = spF + 0x370#64) (hr_27 : r.x27 = wMid5)
    (hr_28 : r.x28 = a.cxPtr) (hr_29 : r.x29 = spF + 0xc80#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
    Reaches onExit (plS.atomAddr wsMdpWin_1064.id + 0#64)
      ((CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsTo (a.futPtr + 0x3d8#64) .full kemBs ∗
       ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
       ptsTo (a.futPtr + 0x4b0#64) .full opkBs ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ptsToU64 (spF + 0x70#64) .full wMid4 ∗
       ptsToU64 (spF + 0x80#64) .full wMid0 ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsToU64 (spF + 0xb8#64) .full wMid3 ∗
       ptsTo (spF + 0x3c8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
       ptsToUninit (spF + 0x3e0#64) 65 ∗ ptsToUninit (spF + 0x560#64) 32 ∗
       ptsToUninit (spF + 0x6a0#64) 32 ∗ ptsToUninit (spF + 0x7e0#64) 32 ∗
       ptsToUninit (spF + 0x930#64) 64 ∗ ptsToUninit (spF + 0xa90#64) 64 ∗
       ptsToU64 (spF + 0xbf0#64) .full w55 ∗ ptsToU8 (spF + 0xbf8#64) .full a63)
      (fun pc' => ⌜pc' = plS.atomAddr wsMdpWin_1064.id + 0x100#64⌝ ∗
        ∃ₛ rSa, ⌜rSa.sp = spF ∧
          rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName
            then 1#64 else 0#64) ∧
          rSa.x19 = a.futPtr ∧ rSa.x21 = a.ctPtr + 0x90#64 ∧
          rSa.x22 = spF + 0x930#64 ∧ rSa.x23 = spF + 0xa90#64 ∧
          rSa.x24 = a.futPtr + 0x398#64 ∧ rSa.x26 = spF + 0x370#64 ∧
          rSa.x28 = a.cxPtr ∧ rSa.x29 = spF + 0xc80#64 ∧
          SimdV10To15Eq rb0 rSa⌝ ∗
        regsOwn rSa ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
        KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
        ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
        ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
        ptsToUninit (a.futPtr + 0x4b0#64) 65 ∗
        ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
        ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
        CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
        CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
        PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
        IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
        ptsToUninit (spF + 0x70#64) 8 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
        ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
        ptsToUninit (spF + 0xb8#64) 8 ∗ ptsToUninit (spF + 0x3c8#64) 7 ∗
        WsStagedBobKeys spF pm ourIk ourIdSk ourSpkKp kemBs opkBs ∗
        ptsToUninit (spF + 0xbf0#64) 9) := by
  dsimp only
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hspF_al; have _ := hrem
  have hcode : CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx ⊢
      CodeAtomLoaded wsMdpWin_1064 plS := sepConj_elim_left _ _
  have hvfc := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := wsMdpWin_1064.id) (startOff := 0x1064) hven wsMdpWin_1064.id 0xfc
  have _ := hcode; have _ := hvfc
  (conv => arg 3; dsimp only [MdpPpiEnv, KeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt])
  sym_open_inv as ⟨_, _, _, hb_bk, hb_ik⟩
  refine reaches_apply_sub
    (cliAddressOwn_to_protocolAddressOwn m.Block a.localAddrPtr dqLoc lName lDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨lDev32, hlDev⟩
  refine reaches_apply_sub
    (cliAddressOwn_to_protocolAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨rDev32, hrDev⟩
  sym_uninit_split a.futPtr + 0x798#64, [7, 8, 8, 8, 8, 8, 8, 8, 1]
  sym_uninit_split spF + 0x3e0#64, [16, 32, 16, 1]
  sym_uninit_split spF + 0x7e0#64, [16, 16]
  sym_uninit_split spF + 0x930#64, [32, 32]
  sym_uninit_split spF + 0xa90#64, [32, 32]
  have hopk_s := split_ptsTo65_qwords4_u8 (a.futPtr + 0x4b0#64) hlOpk
  have hbk_s := split_ptsTo32_dq (a.ctPtr + 0xa8#64) dqCt
    (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2
  have hik_s := split_ptsTo32_dq (a.ctPtr + 0xc8#64) dqCt
    (bs := pm.identityKey.publicKey.bytes.toList) pm.identityKey.publicKey.bytes.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_ik hfold_sk hopk_s hbk_s hik_s
  sep_rw [Entails.of_eq hopk_s]; sep_rw [Entails.of_eq hbk_s]; sep_rw [Entails.of_eq hik_s]
  refine reaches_materialize_uninit (a.futPtr + 0x798#64) 7
    (by sep_frame; exact Entails.rfl) fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_regs
  sym_steps to 0x58
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, leBytes32_word32_4,
    List.take, List.drop]
  refine reaches_apply_sub hfold_ik
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0x84
  refine reaches_apply_sub hfold_sk
    (by dsimp only [ptsToU64, ptsToU8]; sep_frame; exact Entails.rfl) ?_
  sym_steps to 0xfc
  sep_rw [Entails.of_eq hik_s.symm]; sep_rw [Entails.of_eq hbk_s.symm]
  refine reaches_apply_sub (mdp_pack_idKeyAt (p := a.futPtr + 0x798#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (mdp_pack_idKeyAt hb_ik) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (mdp_pack_keyPairAt (by bv_omega))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (mdp_pack_pubKeyAt hb_bk) (by sep_frame; exact Entails.rfl) ?_
  sym_call (liftMdpSymOk wsMdpWin_1064 0x1064
    (hp.identity_key_same_account_ok (a.futPtr + 0x798#64) a.localAddrPtr
      (a.ctPtr + 0xc8#64) a.remoteAddrPtr .full dqLoc dqCt dqRem
      ourIk lName lDev32 pm.identityKey rName rDev32))
  sym_bind_regs rSa; have hcsSa := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hx0_sa⟩
  have hsimdSa : SimdV10To15Eq rb0 rSa :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSa)
  refine reaches_apply_sub
    (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.localAddrPtr dqLoc
      lName lDev32) (by rw [hlDev]; exact Entails.rfl))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block a.remoteAddrPtr dqRem
      rName rDev32) (by rw [hrDev]; exact Entails.rfl))
    (by sep_frame; exact Entails.rfl) ?_
  sym_reclaim a.futPtr + 0x3d8#64, 0x20
  sym_reclaim a.futPtr + 0x4b0#64, 65
  refine reaches_forget_reloc (reloc_idKey .full ourIk) (a.futPtr + 0x798#64)
    (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  sym_reclaim a.futPtr + 0x798#64, 0x40
  sym_reclaim spF + 0x70#64, 8
  sym_reclaim spF + 0x80#64, 8
  sym_reclaim spF + 0xb8#64, 8
  sym_reclaim spF + 0x3c8#64, 7
  sym_reclaim spF + 0xbf0#64, 9
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rSa)
  exact pure_sepConj_intro_left
    ⟨rfl, by dsimp only [rSa]; exact hx0_sa,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdSa⟩
    (Entails.trans (by
      dsimp only [WsStagedBobKeys, MdpPpiEnv, ptsToU64, ptsToU8, ptsToU128]
      try rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList)
        ourSpkKp.publicKey.bytes.2]
      try rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList)
        ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList)
        ourIk.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList)
        ourSpkKp.publicKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList)
        ourSpkKp.privateKey.bytes.2]
      try rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
      try rw [leBytes128_drop16_eq (bs := pm.identityKey.publicKey.bytes.toList)
        pm.identityKey.publicKey.bytes.2]
      simp only [trunc8_zext64, show BitVec.truncate 8 0#64 = 0#8 from rfl]
      sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

private theorem ws_stage_bob_post_1164 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded wsMdpWin_1064
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    (rb0 rSa : MachineRegs) (spF : BitVec 64)
    (lName rName : List (BitVec 8))
    (pm : PreKeySignalMessage) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (ourSpkKp : KeyPair) (ourOpkKp : Option KeyPair) (kpkPub kpkSec : List (BitVec 8))
    (kemBs opkBs : List (BitVec 8)) (hlKem : kemBs.length = 32) (hlOpk : opkBs.length = 65)
    (ha : MdpFrontArgsValid a) (_hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : rSa.sp = spF)
    (hr_0 : rSa.x0 = (if isSameAccountBool ourIk lName pm.identityKey rName
      then 1#64 else 0#64))
    (hr_19 : rSa.x19 = a.futPtr) (hr_21 : rSa.x21 = a.ctPtr + 0x90#64)
    (hr_22 : rSa.x22 = spF + 0x930#64) (hr_23 : rSa.x23 = spF + 0xa90#64)
    (hr_24 : rSa.x24 = a.futPtr + 0x398#64) (hr_26 : rSa.x26 = spF + 0x370#64)
    (hr_28 : rSa.x28 = a.cxPtr) (hr_29 : rSa.x29 = spF + 0xc80#64)
    (hsimd : SimdV10To15Eq rb0 rSa) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
    Reaches onExit (plS.atomAddr wsMdpWin_1064.id + 0x100#64)
      ((CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx) ∗ regsOwn rSa ∗
       ptsToUninit (a.futPtr + 0x658#64) 0x130 ∗
       (ptsTo (a.futPtr + 0x718#64) .full kemBs -∗
         KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec) ∗
       (ptsTo (a.futPtr + 0x740#64) .full opkBs -∗
         OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp) ∗
       WsStagedBobKeys spF pm ourIk ourIdSk ourSpkKp kemBs opkBs)
      (fun pc' => ⌜pc' = plS.atomAddr wsMdpWin_1064.id + 0x188#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x0 = a.futPtr + 0x658#64 ∧
          r'.x1 = a.futPtr + 0x398#64 ∧ r'.x8 = spF + 0x3e0#64 ∧
          r'.x19 = a.futPtr ∧ r'.x26 = spF + 0x370#64 ∧
          r'.x28 = a.cxPtr ∧ r'.x29 = spF + 0xc80#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗
        RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
          ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
          (isSameAccountBool ourIk lName pm.identityKey rName) ∗
        ptsToUninit (spF + 0x3e0#64) 65 ∗ ptsToUninit (spF + 0x560#64) 32 ∗
        ptsToUninit (spF + 0x6a0#64) 32 ∗ ptsToUninit (spF + 0x7e0#64) 32 ∗
        ptsToUninit (spF + 0x930#64) 64 ∗ ptsToUninit (spF + 0xa90#64) 64) := by
  dsimp only [WsStagedBobKeys]
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1; have _ := hspF_al
  have hcode : CodeAtomLoaded wsMdpWin_1064 plS ∗ ctx ⊢
      CodeAtomLoaded wsMdpWin_1064 plS := sepConj_elim_left _ _
  have _ := hcode
  sym_uninit_split a.futPtr + 0x658#64,
    [32, 32, 32, 32, 32, 32, 32, 8, 16, 16, 16, 16, 1, 1, 6]
  refine reaches_materialize_uninit (a.futPtr + 0x782#64) 6
    (by sep_frame; exact Entails.rfl) fun pad6 hl6 => ?_
  sym_regs
  sym_steps to 0x188; sym_bind_regs rOut
  rw [readSlice_0_32 (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.publicKey.bytes.toList) ourSpkKp.publicKey.bytes.2]
  rw [readSlice_0_32 (bs := ourSpkKp.privateKey.bytes.toList) ourSpkKp.privateKey.bytes.2]
  rw [readSlice_0_32 (bs := pm.identityKey.publicKey.bytes.toList)
    pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIk.publicKey.bytes.toList) ourIk.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourIdSk.bytes.toList) ourIdSk.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.publicKey.bytes.toList)
    ourSpkKp.publicKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := ourSpkKp.privateKey.bytes.toList)
    ourSpkKp.privateKey.bytes.2]
  rw [leBytes128_pair32_eq (bs := kemBs) hlKem]
  rw [leBytes128_pair32_eq (bs := pm.identityKey.publicKey.bytes.toList)
    pm.identityKey.publicKey.bytes.2]
  rw [leBytes128_drop16_eq (bs := pm.baseKey.bytes.toList) pm.baseKey.bytes.2]
  have hopk_jn :
      (ptsTo (a.futPtr + 0x740#64) .full (leBytes128 (word128OfBytesLE opkBs 0)) ∗
       ptsTo (a.futPtr + 0x750#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 16) 0)) ∗
       ptsTo (a.futPtr + 0x760#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 32) 0)) ∗
       ptsTo (a.futPtr + 0x770#64) .full (leBytes128 (word128OfBytesLE (opkBs.drop 48) 0)) ∗
       ptsTo (a.futPtr + 0x780#64) .full [opkBs.getD 64 0#8]) =
      ptsTo (a.futPtr + 0x740#64) .full opkBs := by
    have hs := (split_ptsTo65_qwords4_u8 (a.futPtr + 0x740#64) hlOpk).symm
    dsimp only [ptsToU128, ptsToU8] at hs
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs
    exact hs
  simp only [trunc8_zext64]
  sep_rw [Entails.of_eq hopk_jn]
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.futPtr + 0x718#64) .full kemBs)
      (KemKeyPairOwn m.Block (a.futPtr + 0x718#64) .full kpkPub kpkSec))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.futPtr + 0x740#64) .full opkBs)
      (OptKeyPairAt (a.futPtr + 0x740#64) .full ourOpkKp))
    (by sep_frame; exact Entails.rfl) ?_
  have hpack_rp := mdp_pack_recipientParams m.Block (a.futPtr + 0x658#64) a.ctPtr
    ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec ourOpkKp
    (isSameAccountBool ourIk lName pm.identityKey rName) pad6 (by bv_omega) hl6
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rp
  refine reaches_apply_sub hpack_rp
    (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_reclaim spF + 0x3e0#64, 65
  sym_reclaim spF + 0x560#64, 32
  sym_reclaim spF + 0x6a0#64, 32
  sym_reclaim spF + 0x7e0#64, 32
  sym_reclaim spF + 0x930#64, 64
  sym_reclaim spF + 0xa90#64, 64
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_elim_left _ _))

/-! ## 3. Step 6a: `get_identity_key_pair` + `initialize_bob_session` -> `+0x0994` -/

private theorem ws_step6a_bob_tail {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rBobIn : MachineRegs} {spF : BitVec 64} {rem paI saI : Nat}
    {dqCt : Dfrac} {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {selfSess : Bool} {bobSd0 : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hrtPl : RuntimePlacement pl)
    (hven3 : ∀ id off, (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064).veneerAt id off = none)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp_def : spF = rb0.sp - 0xce0#64)
    (hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0) (h3e0_344 : (spF + 0x3e0#64).toNat + 344 ≤ 2 ^ 64)
    (hx29_spF : rb0.sp - 0x60#64 = spF + 0xc80#64)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpaI : pops.callPhys + mallocPhysCost 16 ≤ paI)
    (hsaI : pops.callSlots + mallocSlotsCost 16 ≤ saI)
    (hdec_ok : Kyber1024DecapsTerminates kpkSec)
    (hbob_pre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kp.ciphertext none)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none selfSess ourSpkKp = .ok bobSd0)
    (hmlkem : pops.allowMlKem)
    (hB_sp : rBobIn.sp = spF) (hB_0 : rBobIn.x0 = a.futPtr + 0x658#64)
    (hB_1 : rBobIn.x1 = a.futPtr + 0x398#64) (hB_8 : rBobIn.x8 = spF + 0x3e0#64)
    (hB_19 : rBobIn.x19 = a.futPtr) (hB_26 : rBobIn.x26 = spF + 0x370#64)
    (hB_28 : rBobIn.x28 = a.cxPtr) (hB_29 : rBobIn.x29 = spF + 0xc80#64)
    (hsimdBIn : SimdV10To15Eq rb0 rBobIn)
    (hk : ∀ localRegFut paL saL (rOut : MachineRegs),
      paI - pops.callPhys - mallocPhysCost 16 ≤ paL →
      saI - pops.callSlots - mallocSlotsCost 16 ≤ saL →
      rOut.sp = spF → rOut.x0 = localRegFut →
      rOut.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id →
      rOut.x19 = a.futPtr → rOut.x21 = a.futPtr + 0x390#64 →
      rOut.x23 = a.futPtr + 0x398#64 → rOut.x26 = spF + 0x370#64 →
      rOut.x27 = a.futPtr + 0x4f2#64 → rOut.x28 = a.cxPtr →
      rOut.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ MdpPpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
         WsStep6BobPost m a bobSd0 kpkPub kpkSec localRegFut ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToUninit (spF + 0x3e0#64) 344 ∗ ptsToUninit (spF + 0xa90#64) 288 ∗
         m.Heap paL saL ∗ Keep) post) :
    let plS3 := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
    Reaches onExit (plS3.atomAddr wsMdpWin_1064.id + 0x188#64)
      ((CodeAtomLoaded wsMdpWin_1064 plS3 ∗ ctx) ∗ regsOwn rBobIn ∗ StackBelow spF rem ∗
       MdpPpiEnv pl a ∗ KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x4f8#64) 8 ∗ ptsToUninit (a.futPtr + 0x500#64) 8 ∗
       ptsToUninit (a.futPtr + 0x508#64) 0x148 ∗ ptsToUninit (a.futPtr + 0x650#64) 8 ∗
       RecipientParamsOwn m.Block (a.futPtr + 0x658#64) (a.ctPtr + 0x90#64) .full
         ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec none selfSess ∗
       ptsToUninit (a.futPtr + 0x788#64) 8 ∗ ptsToUninit (a.futPtr + 0x790#64) 8 ∗
       RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey ∗
       ((RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
         PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
         IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey) -∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs) ∗
       ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
       ptsTo (spF + 0xa0#64) .full
         (leBytes64 (a.futPtr + 0x4f2#64) ++ leBytes64 (a.futPtr + 0x390#64)) ∗
       ptsToUninit (spF + 0x3e0#64) 344 ∗ ptsToUninit (spF + 0xa90#64) 288 ∗
       m.Heap paI saI ∗ Keep) post := by
  dsimp only
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hven3 wsMdpWin_1064.id 0x188; have _ := hven3 wsMdpWin_1064.id 0x1c0
  have _ := hven3 wsMdpWin_1064.id 0x1ec; have _ := hsp_def
  sym_regs
  have hst_bob : pops.callStack ≤ rem := by omega
  have hpa_bob : pops.callPhys ≤ paI := by omega
  have hsa_bob : pops.callSlots ≤ saI := by omega
  have hterm : (pops.bobPreDecapsOk ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext none = true → Kyber1024DecapsTerminates kpkSec) := fun _ => hdec_ok
  sym_call (liftMdpSymOk wsMdpWin_1064 0x1064
    (hp.initialize_bob_session_ok hmlkem (spF + 0x3e0#64) (a.futPtr + 0x658#64)
      (a.ctPtr + 0x90#64) (a.futPtr + 0x398#64) .full dqCt .full
      ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey kpkPub kpkSec
      kp.ciphertext none selfSess ourSpkKp paI saI))
  mdp_bind_call rb0 hsimdBIn rBob hcsBob hsimdBob
  sym_open_inv as ⟨paB, saB, hpaB, hsaB⟩
  refine reaches_apply_sub
    (sepImp_mp_swap
      (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
       PublicKeyAt (a.ctPtr + 0xa8#64) dqCt pm.baseKey ∗
       IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt pm.identityKey)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_recipientParams_keep_kem m.Block (a.futPtr + 0x658#64)
    (a.ctPtr + 0x90#64) ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
    kpkPub kpkSec none selfSess (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hbob]; dsimp only [SessionStructureResultOwn]
  refine reaches_apply_sub
    (relocHead_sessionStructure m.Block bobSd0 (spF + 0x3e0#64)
      (a.futPtr + 0x4f8#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs336, hw0_ne, hl336⟩
  have hs_sp := mdp_split_ptsTo_336 hl336 (spF + 0x3e8#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hs_sp
  sep_rw [Entails.of_eq hs_sp]
  sym_uninit_split a.futPtr + 0x508#64, [8, 8, 8, 8, 8, 288]
  have hmc_len : (bs336.drop 48).length =
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat := by simp [hl336]
  have hmc_a90 : (spF + 0xa90#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by bv_omega
  have hmc_418 : (spF + 0x418#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by bv_omega
  have hmc_530 : (a.futPtr + 0x530#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 288#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_steps; sym_branch hbr1
  · exact False.elim (hw0_ne.1 (by
      have h : w0 + 1#64 = 0#64 := by simpa using hbr1
      dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.vecNoneNicheWord]; bv_omega))
  · sym_steps
    sym_call (liftMdpSymOk wsMdpWin_1064 0x1064
      (mdp_memcpy_uninit_ok .full (bs336.drop 48) hrtPl hrt))
    mdp_bind_call rb0 (simdV10To15Eq_upd hsimdBob) rM1 hcs_rM1 hsimdM1
    sym_steps
    sym_call (liftMdpSymOk wsMdpWin_1064 0x1064
      (mdp_memcpy_uninit_ok .full (bs336.drop 48) hrtPl hrt))
    mdp_bind_call rb0 hsimdM1 rM2 hcs_rM2 hsimdM2
    have hd_jn := (mdp_split_ptsTo_336 hl336 (a.futPtr + 0x500#64)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hd_jn
    sep_rw [Entails.of_eq hd_jn]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0x4f8#64) .full w0 ∗
        ptsTo (a.futPtr + 0x500#64) .full bs336)
        (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd0))
      (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
    refine reaches_pers_extract (ctx := ctx) (vt_slot_get_local_reg_of_vt hvt) (hk := ?_)
    (conv => arg 3; dsimp only [MdpPpiEnv])
    sym_steps to 0x204; sym_step; sym_bind_regs rCallLr
    have hsimdCL : SimdV10To15Eq rb0 rCallLr := simdV10To15Eq_upd hsimdM2
    refine reaches_mdp_blr rCallLr rem
      (hs.get_local_reg_ok a.identityStorePtr paB saB)
      hspF_al (by dsimp [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]; omega)
      (by rw [show rCallLr.sp = spF from rfl]
          dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
          rw [pure_eq_emp ⟨rfl, by omega, by omega⟩, emp_sepConj]
          sep_frame; try exact Entails.rfl) fun rLr1 hcsLr1 => ?_
    rw [show rCallLr.sp = spF from rfl]
    dsimp only [getLocalRegistrationIdSpec, boxed16SelfTraitSpec]
    sym_open_inv as ⟨hvt_lr⟩
    have hsimdLr1 : SimdV10To15Eq rb0 rLr1 := simdV10To15Eq_step hsimdCL hcsLr1
    sym_regs
    sym_steps; sym_bind_regs rOut
    exit_mdp_to ctx 0x0994#64
    sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xa0#64)
      (a.futPtr + 0x4f2#64) (a.futPtr + 0x390#64)).symm]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq hs_sp.symm]
    sym_reclaim spF + 0x3e0#64, 344
    sym_reclaim spF + 0xa90#64, 288
    exact Reaches.mono_pre (by dsimp only [WsStep6BobPost, MdpPpiEnv, ptsToU64]; sep_cancel)
      (hk rLr1.x0 (paB - mallocPhysCost 16) (saB - mallocSlotsCost 16) rOut
        (by omega) (by omega) rfl rfl rfl rfl (by simp [rOut]) rfl rfl
        (by simp [rOut]) rfl (by dsimp only [rOut]; exact hx29_spF.symm)
        (simdV10To15Eq_upd hsimdLr1))

theorem ws_step6a_idkp_and_bob {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r5 : MachineRegs} {rem pa5 sa5 : Nat} {idFut : BitVec 64}
    {dqCt dqLoc dqRem dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {lName rName : List (BitVec 8)} {lDev rDev : BitVec 8}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {curr : Option ProtoSessionData}
    {ourIk : IdentityKey} {ourIdSk : PrivateKey} {ourSpkKp : KeyPair}
    {kpkPub kpkSec : List (BitVec 8)} {bobSd0 : ProtoSessionData}
    {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 1184 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpa5 : 300000 + pops.callPhys + sops.keyPollPhys ≤ pa5)
    (hsa5 : 64 + pops.callSlots + sops.keyPollSlots ≤ sa5)
    (hkp : pm.kyberPayload = some kp)
    (hv_id : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hid : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdec_ok : Kyber1024DecapsTerminates kpkSec)
    (hbob_pre : pops.bobPre ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kp.ciphertext none)
    (hbob : pops.bobEval ourIk ourIdSk ourSpkKp pm.identityKey pm.baseKey
      kpkPub kpkSec kp.ciphertext none
      (isSameAccountBool ourIk lName pm.identityKey rName) ourSpkKp = .ok bobSd0)
    (hsp5 : r5.sp = rb0.sp - 0xce0#64) (hx0 : r5.x0 = idFut)
    (hx1 : r5.x1 = pl.atomAddr getIdentityKeyPairFutVtAtom.id)
    (hx19 : r5.x19 = a.futPtr) (hx21 : r5.x21 = a.futPtr + 0x390#64)
    (hx23 : r5.x23 = a.futPtr + 0x398#64)
    (hx26 : r5.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx27 : r5.x27 = a.futPtr + 0x4f2#64) (hx28 : r5.x28 = a.cxPtr)
    (hx29 : r5.x29 = rb0.sp - 0x60#64) (hsimd5 : SimdV10To15Eq rb0 r5)
    (hmlkem : pops.allowMlKem)
    (hk : ∀ (localRegFut : BitVec 64) paL saL (rLr : MachineRegs),
      pa5 - (300000 + pops.callPhys + sops.keyPollPhys) ≤ paL →
      sa5 - (64 + pops.callSlots + sops.keyPollSlots) ≤ saL →
      rLr.sp = rb0.sp - 0xce0#64 → rLr.x0 = localRegFut →
      rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id →
      rLr.x19 = a.futPtr → rLr.x21 = a.futPtr + 0x390#64 →
      rLr.x23 = a.futPtr + 0x398#64 →
      rLr.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      rLr.x27 = a.futPtr + 0x4f2#64 → rLr.x28 = a.cxPtr →
      rLr.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 rLr →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
        (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ WsStageAOuter m a rb0 [] curr ∗
         MdpPpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
         WsStep6BobPost m a bobSd0 kpkPub kpkSec localRegFut ∗
         ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
         CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
         openatCap ∗ fsEntries dqFs entries ∗
         WsStageAStack a spF ∗ m.Heap paL saL ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x075c#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ WsStageAOuter m a rb0 [] curr ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x3d8#64) .full kpkPub kpkSec ∗
       ptsToU64 (a.futPtr + 0x488#64) .full (a.ctPtr + 0x90#64) ∗
       ptsToUninit (a.futPtr + 0x490#64) 0x20 ∗
       OptKeyPairAt (a.futPtr + 0x4b0#64) .full none ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 1#8 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
       ptsToU64 (a.futPtr + 0x4f8#64) .full idFut ∗
       ptsToU64 (a.futPtr + 0x500#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x508#64) 0x2d0 ∗
       BoxedFuture16SelfOwn m.Block idFut a.identityStorePtr 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       CliAddressOwn m.Block a.localAddrPtr dqLoc lName lDev ∗
       CliAddressOwn m.Block a.remoteAddrPtr dqRem rName rDev ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       openatCap ∗ fsEntries dqFs entries ∗
       WsStageAStack a spF ∗ m.Heap pa5 sa5 ∗ Keep) post := by
  dsimp only [WsStageAStack]; set spF := rb0.sp - 0xce0#64
  let selfSess : Bool := isSameAccountBool ourIk lName pm.identityKey rName
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc80 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hx29_spF : rb0.sp - 0x60#64 = spF + 0xc80#64 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_72 : (spF + 0x3e0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3e0_344 : (spF + 0x3e0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by decide
  sym_uninit_split spF, [0x70, 8, 8, 8, 8]
  sym_uninit_split spF + 0xb8#64, [8, 16]
  sym_uninit_split spF + 0xd8#64, [0x2f0, 7, 0x11, 72, 0x7c8, 8, 1, 0x77]
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_075c 0x75c 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  sym_regs [hx29.trans hx29_spF]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollI
  have hsimdPI : SimdV10To15Eq rb0 rPollI := simdV10To15Eq_upd hsimd5
  refine reaches_mdp_blr rPollI rem
    (hs.poll_get_id_kp_ok (spF + 0x3e0#64) idFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn pa5 sa5)
    hspF_al (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by rw [show rPollI.sp = spF from rfl]
        dsimp only [getIdentityKeyPairPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_72, hv_id, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rI2 hcsI2 => ?_
  rw [show rPollI.sp = spF from rfl]
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paI, saI, hpaI, hsaI⟩
  have hsimdI2 : SimdV10To15Eq rb0 rI2 := simdV10To15Eq_step hsimdPI hcsI2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block idFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  sym_regs
  rw [hid]
  dsimp only [PollReadyIdentityKeyPairResultOwn]
  sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, skHead7, wMid0, wMid1, wMid2, wMid3, wMid4,
    wMid5, w55, a63, hsp_id, hfold_ik, hfold_sk⟩ :=
    split_id_kp_sret_1 (spF + 0x3e0#64) (a.futPtr + 0x798#64) ourIk ourIdSk
  refine reaches_apply_sub hsp_id (by sep_frame; exact Entails.rfl) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps; sym_bind_regs rToA28
  exit_mdp_to ctx 0x0a28#64
  sym_reclaim spF + 0x90#64, 8
  sym_reclaim spF + 0xa0#64, 16
  refine reaches_materialize_uninit (spF + 0x3c8#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_with_fut_vt hs.vt_get_id_kp (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0a28 0xa28 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
  have _ := hcode2
  have hv74 := hven2 wsMdpWin_0a28.id 0x74; have _ := hv74
  sym_steps to 0x58; mdp_bind_upd rb0 (simdV10To15Eq_upd hsimdI2) rPreD hsimdPD
  mdp_fut_drop_and_free pl ctx wsMdpWin_0a28 0xa28 m rb0 rPreD hsimdPD spF rem
    hspF_al 0x60 0x64#64 hs.fut_drop_noop_ok idFut 16 paI saI hrtPl hrt hm
    rD hcsD rF hcsF hsimdF
  sym_steps; sym_bind_regs rTo1064
  exit_mdp_to ctx 0x1064#64
  simp only [readSlice_7_0_4, writeSlice_7_0,
    writeSlice_7_3, leBytes32_word32_4, trunc8_zext64]
  sym_reclaim spF + 0x3e0#64, 65
  sym_reclaim spF + 0x421#64, 7
  sym_reclaim a.futPtr + 0x4f8#64, 8
  sym_reclaim a.futPtr + 0x500#64, 8
  sym_uninit_split a.futPtr + 0x508#64, [0x148, 8, 0x130, 8, 8, 0x40]
  sym_uninit_split spF + 0x428#64,
    [0x110, 0x28, 32, 0x120, 32, 0x120, 32, 0x130, 64, 0x120, 64, 224, 0x40]
  refine reaches_apply_sub (pksm_lens_bob m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (reloc_kemKeyPair m.Block kpkPub kpkSec
      (a.futPtr + 0x3d8#64) (a.futPtr + 0x718#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kemBs, hlKem⟩
  refine reaches_apply_sub (reloc_optKeyPair none
      (a.futPtr + 0x4b0#64) (a.futPtr + 0x740#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨opkBs, hlOpk⟩
  refine reaches_with_wsMdp wsMdpWin_1064 0x1064 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 hven3 => ?_
  have _ := hcode3
  have hv188 := hven3 wsMdpWin_1064.id 0x188
  have hv1c0 := hven3 wsMdpWin_1064.id 0x1c0
  have hv1ec := hven3 wsMdpWin_1064.id 0x1ec
  have _ := hv188; have _ := hv1c0; have _ := hv1ec
  let plS3 := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id wsMdpWin_1064.id 0x1064
  have hdup3 : CodeAtomLoaded wsMdpWin_1064 plS3 ∗ ctx ⊢
      (CodeAtomLoaded wsMdpWin_1064 plS3 ∗ ctx) ∗
      (CodeAtomLoaded wsMdpWin_1064 plS3 ∗ ctx) := Entails.of_eq (pers_dup _)
  refine reaches_apply_sub hdup3 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed
    (by dsimp only [MdpPpiEnv, ptsToU64, ptsToU8, spF]; sep_frame; exact Entails.rfl)
    (ws_stage_bob_pre_1064 ctx m a hp rb0 rTo1064 spF rem dqCt dqLoc dqRem
      lName rName lDev rDev pm ourIk ourIdSk ourSpkKp kemBs opkBs hlKem hlOpk
      a0 a1 a2 a3 a4 a5 a6 a63 skHead7 wMid0 wMid1 wMid2 wMid3 wMid4 wMid5 w55
      hfold_ik hfold_sk hven ha hsp_lt hspF_al (by omega)
      rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsimdF))
    fun pc1 => ?_
  sym_open_inv as ⟨rSa, hpc1, hSa_sp, hSa_0, hSa_19, hSa_21, hSa_22, hSa_23,
    hSa_24, hSa_26, hSa_28, hSa_29, hsimdSa⟩
  rw [hpc1]
  refine reaches_apply_sub hdup3 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (ws_stage_bob_post_1164 ctx m a rb0 rSa spF lName rName pm ourIk ourIdSk
      ourSpkKp none kpkPub kpkSec kemBs opkBs hlKem hlOpk ha hsp_lt hspF_al
      hSa_sp hSa_0 hSa_19 hSa_21 hSa_22 hSa_23 hSa_24 hSa_26 hSa_28 hSa_29 hsimdSa)
    fun pc2 => ?_
  sym_open_inv as ⟨rBobIn, hpc2, hB_sp, hB_0, hB_1, hB_8, hB_19, hB_26,
    hB_28, hB_29, hsimdBIn⟩
  rw [hpc2]
  sym_reclaim spF + 0x3e0#64, 344
  sym_reclaim spF + 0xa90#64, 288
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (ws_step6a_bob_tail m a hrtPl hven3 hvt hrt hp hs ha rfl hsp_lt hspF_al
      h3e0_al h3e0_344 hx29_spF hrem (by omega) (by omega) hdec_ok hbob_pre hbob
      hmlkem hB_sp hB_0 hB_1 hB_8 hB_19 hB_26 hB_28 hB_29 hsimdBIn
      fun localRegFut paL saL rOut hpaL hsaL hspO hx0O hx1O hx19O hx21O hx23O
        hx26O hx27O hx28O hx29O hsimdO => ?_)
  sym_reclaim a.futPtr + 0x488#64, 0x69
  sym_reclaim spF, 0x90
  sym_reclaim spF + 0xb8#64, 0x18
  sym_reclaim spF + 0xd8#64, 0xb98
  exact Reaches.mono_pre (by dsimp only [WsStageAOuter, WsStageAStack, spF]; sep_cancel)
    (hk localRegFut paL saL rOut (by omega) (by omega) hspO hx0O hx1O hx19O
      hx21O hx23O hx26O hx27O hx28O hx29O hsimdO)

/-! ## 4. Step 6b: Poll `local_reg_id` + `promote_state` -> `+0x15a8` -/

theorem ws_step6b_local_reg_promote {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rLr : MachineRegs} {rem paL saL : Nat} {localRegFut : BitVec 64}
    {dqCt dqIdOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chIdOwn : DirChanges} {localRegId : BitVec 32}
    {pm : PreKeySignalMessage} {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {curr : Option ProtoSessionData}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {bobSd0 : ProtoSessionData} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 64 + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hpaL : pops.callPhys + sops.pollPhys ≤ paL)
    (hsaL : pops.callSlots + sops.pollSlots ≤ saL)
    (hacb : pops.archiveCurrBounded curr)
    (hkp : pm.kyberPayload = some kp) (hopk_none : pm.preKeyId = none)
    (hv_reg : DirValidRead entries [] chIdOwn regIdFileBytes)
    (hlr : evalGetLocalRegId entries chIdOwn = some localRegId)
    (hspL : rLr.sp = rb0.sp - 0xce0#64) (hx0 : rLr.x0 = localRegFut)
    (hx1 : rLr.x1 = pl.atomAddr getLocalRegistrationIdFutVtAtom.id)
    (hx19 : rLr.x19 = a.futPtr) (hx21 : rLr.x21 = a.futPtr + 0x390#64)
    (hx23 : rLr.x23 = a.futPtr + 0x398#64)
    (hx26 : rLr.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx27 : rLr.x27 = a.futPtr + 0x4f2#64) (hx28 : rLr.x28 = a.cxPtr)
    (hx29 : rLr.x29 = rb0.sp - 0x60#64) (hsimdL : SimdV10To15Eq rb0 rLr)
    (hk : ∀ paP saP (rB : MachineRegs),
      let bobSd : ProtoSessionData :=
        { bobSd0 with
          remoteRegistrationId := pm.registrationId,
          localRegistrationId := localRegId }
      paL - (pops.callPhys + sops.pollPhys) ≤ paP →
      saL - (pops.callSlots + sops.pollSlots) ≤ saP →
      rB.sp = rb0.sp - 0xce0#64 → rB.x10 = resultOkNeg2Word →
      rB.x19 = a.futPtr → rB.x21 = 0#64 → rB.x23 = 0#64 →
      rB.x24 = kp.preKeyId.zeroExtend 64 → rB.x25 = 0#64 →
      rB.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      rB.x28 = a.cxPtr → rB.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rB →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x15a8#64)
        (ctx ∗ regsOwn rB ∗ StackBelow spF rem ∗
         WsStageAOuter m a rb0 (pops.promotePrev [] curr) (some bobSd) ∗
         MdpPpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4f3#64) 0x2e5 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
         openatCap ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0x90 ∗
         ptsToU64 (spF + 0x90#64) .full (a.futPtr + 0x398#64) ∗
         ptsToUninit (spF + 0x98#64) 8 ∗
         ptsToU64 (spF + 0xa0#64) .full (a.futPtr + 0x4f2#64) ∗
         ptsToU64 (spF + 0xa8#64) .full (a.futPtr + 0x390#64) ∗
         ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xb8#64) .full (pm.signedPreKeyId.zeroExtend 64) ∗
         ptsToU64 (spF + 0xc0#64) .full 1#64 ∗
         ptsToUninit (spF + 0xc8#64) 8 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗ m.Heap paP saP ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0994#64)
      (ctx ∗ regsOwn rLr ∗ StackBelow spF rem ∗ WsStageAOuter m a rb0 [] curr ∗
       MdpPpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x398#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3d8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x488#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4f1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4f2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4f3#64) 5 ∗
       WsStep6BobPost m a bobSd0 kpkPub kpkSec localRegFut ∗
       ptsToUninit (a.futPtr + 0x798#64) 0x40 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.identityStorePtr 1#64 0 dqIdOwn chIdOwn ∗
       openatCap ∗ fsEntries dqFs entries ∗
       WsStageAStack a spF ∗ m.Heap paL saL ∗ Keep) post := by
  dsimp only [WsStageAOuter, WsStep6BobPost, WsStageAStack]; set spF := rb0.sp - 0xce0#64
  let bobSd : ProtoSessionData :=
    { bobSd0 with
      remoteRegistrationId := pm.registrationId,
      localRegistrationId := localRegId }
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_48 : (spF + 0x3e0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h3e0_344 : (spF + 0x3e0#64).toNat + 344 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  sym_uninit_split spF, [0x80, 8, 8]
  sym_uninit_split spF + 0xb8#64, [16, 8]
  sym_uninit_split spF + 0xd8#64, [0x308, 48, 296, 0x738]
  refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0994 0x994 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  sym_regs
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollL
  have hsimdPL : SimdV10To15Eq rb0 rPollL := simdV10To15Eq_upd hsimdL
  refine reaches_mdp_blr rPollL rem
    (hs.poll_get_local_reg_ok (spF + 0x3e0#64) localRegFut a.identityStorePtr
        dqIdOwn dqFs entries chIdOwn paL saL)
    hspF_al (by dsimp [getLocalRegistrationIdPollSpec]; omega)
    (by rw [show rPollL.sp = spF from rfl]
        dsimp only [getLocalRegistrationIdPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hv_reg, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rL2 hcsL2 => ?_
  rw [show rPollL.sp = spF from rfl]
  dsimp only [getLocalRegistrationIdPollSpec]; sym_open_inv as ⟨paM, saM, hpaM, hsaM⟩
  have hsimdL2 : SimdV10To15Eq rb0 rL2 := simdV10To15Eq_step hsimdPL hcsL2
  refine reaches_bupd_sub (boxedFut16Self_to_raw m.Block localRegFut a.identityStorePtr 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  sym_regs
  rw [hlr]
  dsimp only [PollReadyU32ResultOwn]; sym_open_inv as ⟨tail36, _, hl36⟩
  have h36_sp := split_tail36_u32_qwords4 ((spF + 0x3e0#64) + 12#64) hl36
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h36_sp
  sep_rw [Entails.of_eq h36_sp]
  sym_steps; sym_bind_regs rToAc0
  exit_mdp_to ctx 0x0ac0#64
  sym_reclaim spF + 0x90#64, 8
  sym_reclaim spF + 0xa0#64, 16
  refine reaches_with_fut_vt hs.vt_get_local_reg (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0ac0 0xac0 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hv50 := hven1 wsMdpWin_0ac0.id 0x50
  have hv84 := hven1 wsMdpWin_0ac0.id 0x84
  have hv90 := hven1 wsMdpWin_0ac0.id 0x90
  have hvc4 := hven1 wsMdpWin_0ac0.id 0xc4
  have hvdc := hven1 wsMdpWin_0ac0.id 0xdc
  have _ := hv50; have _ := hv84; have _ := hv90; have _ := hvc4; have _ := hvdc
  sym_steps to 0x34; mdp_bind_upd rb0 (simdV10To15Eq_upd hsimdL2) rPreD hsimdPD
  mdp_fut_drop_and_free pl ctx wsMdpWin_0ac0 0xac0 m rb0 rPreD hsimdPD spF rem
    hspF_al 0x3c 0x40#64 hs.fut_drop_noop_ok localRegFut 16 paM saM hrtPl hrt hm
    rD hcsD rF hcsF hsimdF
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xa0#64)
    (a.futPtr + 0x4f2#64) (a.futPtr + 0x390#64)).symm]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb8#64)
    (word64OfBytesLE (tail36.drop 12) 0) (word64OfBytesLE (tail36.drop 4) 0)).symm]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_reclaim spF + 0xb8#64, 8
  sym_reclaim spF + 0xc0#64, 8
  sym_reclaim spF + 0x3e0#64, 344
  (conv => arg 3; dsimp only [MdpPpiEnv, KemKeyPairOwn, RustBoxSliceOwn])
  sym_open_inv as ⟨ekPtr, dkPtr, _, hek_len, hdk_len, _, _, hek_ne, _, _, _, hdk_ne, _⟩
  simp only [hek_len, hdk_len, show ¬(1568 = 0) by decide,
    show ¬(3168 = 0) by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_ptsTo_len ekPtr (bs := kpkPub) 1568 hek_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len dkPtr (bs := kpkSec) 3168 hdk_len
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sessionStructure_regIds_lens m.Block (a.futPtr + 0x4f8#64) bobSd0
      pm.registrationId localRegId)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (mdp_pksm_pko_lens m.Block a.ctPtr dqCt pm kp innerAddrs hkp)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpCtPtr, hne⟩
  rw [hopk_none]
  refine reaches_apply_sub (ws_optPreKeyId_none_join (a.ctPtr + 0x78#64) dqCt)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨pad4Opk, hl4Opk⟩
  sym_steps
  refine reaches_apply_sub
    (sepImp_mp_swap
      (ptsToU32 ((a.futPtr + 0x4f8#64) + 0x150#64) .full pm.registrationId ∗
       ptsToU32 ((a.futPtr + 0x4f8#64) + 0x154#64) .full localRegId)
      (SessionStructureOwn m.Block (a.futPtr + 0x4f8#64) .full bobSd))
    (by dsimp only [ptsToU32]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (reloc_sessionStructure m.Block .full bobSd (a.futPtr + 0x4f8#64)
      (spF + 0x3e0#64) h3e0_344)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs344, hl344⟩
  have hmc_len : bs344.length =
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := by simp [hl344]
  have hmc_dst : (spF + 0x3e0#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hmc_src : (a.futPtr + 0x4f8#64).toNat +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by bv_omega
  sym_call (liftMdpSymOk wsMdpWin_0ac0 0xac0
    (mdp_memcpy_uninit_ok .full bs344 hrtPl hrt))
  mdp_bind_call rb0 hsimdF rMc hcs_rMc hsimdMc
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (spF + 0x3e0#64) .full bs344)
      (SessionStructureOwn m.Block (spF + 0x3e0#64) .full bobSd))
    (by sep_frame; exact Entails.rfl) ?_
  sym_reclaim a.futPtr + 0x4f8#64, 344
  have hrec_ne : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
  have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by
    have := ha.2.2.2.2.1; bv_omega
  have hcall_rem : pops.callStack ≤ rem := by omega
  have hpa_pr : pops.callPhys ≤ paM := by omega
  have hsa_pr : pops.callSlots ≤ saM := by omega
  sym_steps
  sym_call (liftMdpSymOk wsMdpWin_0ac0 0xac0
    (hp.session_record_promote_state_ok (a.futPtr + 0xe0#64) (spF + 0x3e0#64)
      [] curr bobSd paM saM))
  mdp_bind_call rb0 hsimdMc rPr hcs_rPr hsimdPr
  sym_open_inv as ⟨paP, saP, hpaP, hsaP⟩
  sym_steps
  sym_call (liftMdpSymOk wsMdpWin_0ac0 0xac0
    (ptsTo_drop_future_dealloc m ekPtr 1568 paP saP hrtPl hrt hm))
  mdp_bind_call rb0 hsimdPr rF1 hcs_rF1 hsimdF1
  sym_steps
  sym_call (liftMdpSymOk wsMdpWin_0ac0 0xac0
    (ptsTo_drop_future_dealloc m dkPtr 3168 paP saP hrtPl hrt hm))
  mdp_bind_call rb0 hsimdF1 rF2 hcs_rF2 hsimdF2
  sym_steps; sym_bind_regs r15a8
  exit_mdp_to ctx 0x15a8#64
  have hcset1 :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (if (kpCtPtr == 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
           else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := by
    simp [beq_false_of_ne hne]
  have hw23_0 :
      (word32OfBytesLE (AtomSep.Pure.readSlice (leBytes32 0#32 ++ pad4Opk) 0 8) 0).zeroExtend 64 =
        0#64 := by
    have hread8 : AtomSep.Pure.readSlice (leBytes32 0#32 ++ pad4Opk) 0 8 =
        leBytes32 0#32 ++ pad4Opk := by
      unfold AtomSep.Pure.readSlice
      rw [List.drop_zero, List.take_of_length_le (by simp [hl4Opk])]
    rw [hread8]
    have h0 : word32OfBytesLE (leBytes32 0#32 ++ pad4Opk) 0 = 0#32 := by simp
    rw [h0]; rfl
  refine reaches_apply_sub
    (sepImp_mp_swap (ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 0#32 ++ pad4Opk))
      (OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt none))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (sepImp_mp_swap
      (OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt none ∗
       ptsToU64 (a.ctPtr + 0x90#64) dqCt kpCtPtr ∗
       ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId)
      (PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs))
    (by dsimp only [ptsToU64, ptsToU32]; sep_frame; exact Entails.rfl) ?_
  sym_reclaim a.futPtr + 0x4f3#64, 0x2e5
  sym_reclaim spF, 0x90
  sym_reclaim spF + 0xd8#64, 0xb98
  exact Reaches.mono_pre
    (by dsimp only [WsStageAOuter, MdpPpiEnv, ptsToU8, ptsToU64, spF]; simp only [hcset1]; sep_cancel)
    (hk paP saP r15a8 (by omega) (by omega) rfl rfl rfl rfl
      (by dsimp only [r15a8]; rfl) rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdF2))

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey2b
