/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Coins
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.SmallClonePool1
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev
import GeneratedLean.CliAtoms

/-!
# Top-Level `libsignal_cli_handshake::decrypt_prekey` Proof (`Cli.HandshakeDecryptPrekey`)

Composes Stage A (`HandshakeDecryptPrekeyFront.mdp_closure_front_ok`), Stage B
(`HandshakeDecryptPrekey3.mdp_stage_b_from_16b4_gen` + `HandshakeDecryptPrekeyPrev.mdp_prev_loop_1e38_to_2cd4` +
`HandshakeTryDecrypt.try_decrypt_with_state_of_sdeps`), and the outer stack-future wrapper
(`HandshakeDecryptPrekeyOuter.handshake_decrypt_prekey_of_closure_ok`) to establish
`handshake_decrypt_prekey_ok` and `handshake_decrypt_prekey_of_dom_ok` against
`HrmSpecs.handshakeDecryptPrekeySpec`.
-/

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails AbiCallOk emp ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepExists_intro pure_sepConj_elim_left
  pure_sepConj_intro_left Reaches)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (cst8Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges CliHrmModelOps handshakeDecryptPrekeySpec)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx
  CliTryDecryptCodeCtx handshakeDecryptPrekeySym)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn PreKeySignalMessageOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.SmallClonePool1 (SMALL_POOL_ENTRY_PHYS SMALL_POOL_ENTRY_SLOTS)
open LibsignalBinary.Proofs.Cli.RatchetDefs (amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost
  mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.HandshakeBase (messageDecryptPrekeyClosureAtom
  tryDecryptWithStateAtom reaches_pure_4th)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt (try_decrypt_with_state_of_sdeps)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (MdpSavedRegs
  handshakeDecPrekeyDom handshakeDecPrekeyEval handshakeDecPrekeyPhys
  handshakeDecPrekeySlots handshakeDecPrekeyStack)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1 (MdpArgs MdpArgsValid)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a (HandshakeSmallPool MdpArgsBlock)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a1 (SpeSliceOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3a2 (mdp_ver_mismatch_2cd4)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3 (MdpStageBPre MdpPrevLoop1e38Pre
  mdpStageBEval mdpStageBStack mdpStageBPhys_le mdpStageBSlots_le
  handshakeDecPrekeyEval_eq_mdpStageBEval mdp_stage_b_from_16b4_gen)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyOuter (MdpWakerCtxOwn MdpEnvOwn MdpClosureReadyPost
  messageDecryptPrekeyClosureStack messageDecryptPrekeyClosureSpec handshake_decrypt_prekey_of_closure_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront (mdp_closure_front_ok)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0 (
  encodeSessionStructure sessionDecodePhys sessionDecodeSlots
  sessionDecode_bounds_of_archiveBounded)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c (chainMergeSubStack chainMergeSubStack_le)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2e (PrevSpeSliceOwn)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev (mdp_prev_loop_1e38_to_2cd4)

attribute [local irreducible] mallocPhysCost mallocSlotsCost sessionDecodePhys sessionDecodeSlots CliHwStorageInv
  amortizedSessionClonePhysCost amortizedSessionCloneSlotsCost RuntimeLoadedCtx CliHrmLoadedCtx

/-! ## 1. `message_decrypt_prekey<Coins>` Closure & Outer `decrypt_prekey` Contracts -/

private theorem mdp_prev_budget_phys
    (callP cmP srP spP skP kpP kP pP serLen physAvail paOk pa1 clP decP m17P : Nat)
    (hpa_in : max 151000000 (54000000 + cmP + srP + serLen) + 11 * callP +
      2 * spP + skP + kpP + 3 * kP + 4 * pP ≤ physAvail)
    (hpaOk : physAvail - (8000000 + 3 * callP + spP + skP + kpP + 2 * kP + 2 * pP) ≤ paOk)
    (hpa1 : paOk - SMALL_POOL_ENTRY_PHYS - clP - callP ≤ pa1)
    (hcl : clP ≤ 33554432) (hdec : decP ≤ 108000000 + 5 * callP) (hm17 : m17P ≤ 1081344 + 17) :
    decP + callP ≤ pa1 ∧
    ∀ pa2, pa1 - decP - callP ≤ pa2 →
      m17P ≤ pa2 ∧
      ∀ pa'', pa2 - m17P ≤ pa'' →
        physAvail - (max 151000000 (54000000 + cmP + srP + serLen) + 11 * callP +
          2 * spP + skP + kpP + 3 * kP + 4 * pP) ≤ pa'' := by
  rw [show SMALL_POOL_ENTRY_PHYS = 295168 from rfl] at hpa1
  refine ⟨by omega, fun pa2 hp2 => ⟨by omega, fun pa'' hp'' => by omega⟩⟩

private theorem mdp_prev_budget_slots
    (callS cmS srS spS skS kpS kS pS slotsAvail saOk sa1 clS decS m17S : Nat)
    (hsa_in : max 61000 (18400 + cmS + srS) + 11 * callS +
      2 * spS + skS + kpS + 3 * kS + 4 * pS ≤ slotsAvail)
    (hsaOk : slotsAvail - (640 + 3 * callS + spS + skS + kpS + 2 * kS + 2 * pS) ≤ saOk)
    (hsa1 : saOk - SMALL_POOL_ENTRY_SLOTS - clS - callS ≤ sa1)
    (hcl : clS ≤ 16384) (hdec : decS ≤ 43800 + 5 * callS) (hm17 : m17S ≤ 64) :
    decS + callS ≤ sa1 ∧
    ∀ sa2, sa1 - decS - callS ≤ sa2 →
      m17S ≤ sa2 ∧
      ∀ sa'', sa2 - m17S ≤ sa'' →
        slotsAvail - (max 61000 (18400 + cmS + srS) + 11 * callS +
          2 * spS + skS + kpS + 3 * kS + 4 * pS) ≤ sa'' := by
  rw [show SMALL_POOL_ENTRY_SLOTS = 112 from rfl] at hsa1
  refine ⟨by omega, fun sa2 hs2 => ⟨by omega, fun sa'' hs'' => by omega⟩⟩

set_option maxHeartbeats 400000 in
/-- Verifies the `message_decrypt_prekey<Coins>` poll closure (`messageDecryptPrekeyClosureAtom`)
end-to-end parameterized over any `try_decrypt_with_state<Coins>` contract `htry`. -/
theorem message_decrypt_prekey_closure_of_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp) {abortPre : SepProp}
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (habort : ∃ R, abortEnv ∗ fsEntries .full entries ⊢ abortPre ∗ R := by
      first | exact ⟨fsEntries .full entries, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  let rem := messageDecryptPrekeyClosureStack m pops sops - 3312
  have hrem_eq : (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
      pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
      rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
      physAvail slotsAvail).stackNeed = rem + 3312 := by
    dsimp only [messageDecryptPrekeyClosureSpec, messageDecryptPrekeyClosureStack, rem]; omega
  rw [hrem_eq]; dsimp only [messageDecryptPrekeyClosureSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2,
    hsret_ne, hsret_al, hsret_48, hfut_ne, hfut_al, hfut_bnd,
    hcx_ne, hcx_al, hcx_24, hct_ne, hct_al, hct_248,
    hrem_ne, hrem_al, hloc_ne, hloc_al,
    hsess_ne, hsess_al, hid_ne, hid_al, hid_80,
    hopk_ne, hopk_al, hspk_ne, hspk_al,
    hkpk_ne, hkpk_al, hkpk_80, hcsprng_ne, _hwaker_eq,
    hinner_addrs, hdqFs_panic, hdom_ok, hpa_in, hsa_in⟩ => ?_
  let a : MdpArgs :=
    { pollSretPtr := pollSretPtr, futPtr := futPtr, cxPtr := cxPtr, ctPtr := ctPtr,
      remoteAddrPtr := remotePtr, localAddrPtr := localPtr, sessionStorePtr := sessPtr,
      identityStorePtr := idPtr, preKeyStorePtr := opkPtr, signedPreKeyStorePtr := spkPtr,
      kyberPreKeyStorePtr := kpkPtr, csprngPtr := csprngPtr, wakerVt := wakerVt }
  have ha : MdpArgsValid a :=
    ⟨hsret_ne, hsret_al, hsret_48, hfut_ne, hfut_al, hfut_bnd, hcx_ne, hcx_al, hcx_24,
     hct_ne, hct_al, hct_248, hrem_ne, hrem_al, hloc_ne, hloc_al, hsess_ne, hsess_al,
     hid_ne, hid_al, hopk_ne, hopk_al, hspk_ne, hspk_al, hkpk_ne, hkpk_al, hcsprng_ne⟩
  have hct_ser : pm.message.ciphertext.length ≤ pm.serialized.length + 4096 :=
    hdom_ok.2.2.2.2.2.2.2.2.2.2.1
  refine mdp_closure_front_ok m a hpl hctx hs.runtimeCtx hm hs.runtime hproto.maxLogOff hproto hs
    ha hid_80 hkpk_80 hsp0 hx0 hx1 hx2
    (by dsimp only [rem, messageDecryptPrekeyClosureStack]; omega)
    (by unfold handshakeDecPrekeyPhys at hpa_in; omega)
    (by unfold handshakeDecPrekeySlots at hsa_in; omega)
    hdom_ok
    (fun hf_le loadOpt curr prevFinal sd kyberUsedOpt opkUsedOpt paOk saOk pko20 rOut
      hload hcurr hpp_some _hdom_pm hready hser_bnd hprev_arch hbdom hpaOk hsaOk
      d1 d2 d3 d4 d5 d6 d7 hsimdOut => ?_)
    hmlkem
  have hev_eq := handshakeDecPrekeyEval_eq_mdpStageBEval F K pops sops entries pm rName rDev
    lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape hload
    (by subst hcurr; cases loadOpt <;> exact hpp_some)
  have hsb_phys := mdpStageBPhys_le pops sops sd hready.2.2.1 hct_ser
  have hsb_slots := mdpStageBSlots_le pops sops sd pm.message.ciphertext.length hready.2.2.2.1
  let OutPost := (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
    pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
    csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
    rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    physAvail slotsAvail).post rb0 rb0
  refine Reaches.mono_pre
    (by dsimp only [MdpStageBPre]; rw [hev_eq, sepConj_emp]; exact Entails.rfl)
    (mdp_stage_b_from_16b4_gen m a hpool (abortEnv := abortEnv) (Extra := emp) (Out := OutPost) hproto hs
      htry
      hpl hctx hs.runtimeCtx hm hproto.maxLogOff hbdom hinner_addrs hser_bnd hsp0 hf_le
      (by dsimp only [mdpStageBStack, rem, messageDecryptPrekeyClosureStack]; omega)
      (by unfold handshakeDecPrekeyPhys at hpa_in; omega)
      (by unfold handshakeDecPrekeySlots at hsa_in; omega)
      d1 d2 d3 d4 d5 d6 d7 hsimdOut
      (fun hres_err pa' sa' c1 c2 c4 c5 c6 c7 np' tp' hpa' hsa' => ?_)
      (fun pt c1 c2 c4 c5 c6 c7 pa' sa' np' tp' hres_ok hpa' hsa' => ?_)
      (fun hver hp_ne errCap pa1 sa1 errBuf rLoop hc1 hc2 hb1 hb2 hb3 hpa1 hsa1
        l_sp l_x8 l_19 l_20 _l_27 l_29 l_simd => ?_)
      (fun hpan => by rw [hdqFs_panic (hev_eq.symm ▸ hpan)]; exact habort))
  · dsimp only [OutPost, messageDecryptPrekeyClosureSpec]; rw [hev_eq, hres_err, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ c1); refine Entails.trans ?_ (sepExists_intro _ c2)
    refine Entails.trans ?_ (sepExists_intro _ c4); refine Entails.trans ?_ (sepExists_intro _ c5)
    refine Entails.trans ?_ (sepExists_intro _ c6); refine Entails.trans ?_ (sepExists_intro _ c7)
    refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
    exact pure_sepConj_intro_left
      ⟨by unfold handshakeDecPrekeyPhys at hpa_in ⊢; omega,
       by unfold handshakeDecPrekeySlots at hsa_in ⊢; omega⟩ Entails.rfl
  · dsimp only [OutPost, messageDecryptPrekeyClosureSpec]; rw [hev_eq, hres_ok, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
    refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
    exact pure_sepConj_intro_left
      ⟨by unfold handshakeDecPrekeyPhys at hpa_in ⊢; omega,
       by unfold handshakeDecPrekeySlots at hsa_in ⊢; omega⟩ Entails.rfl
  · rcases hprev_arch with rfl | ⟨oldSd, rfl, hsd4, hold4, harch⟩
    · exact False.elim (hp_ne rfl)
    · have hmsg_ne4 : pm.message.messageVersion.zeroExtend 32 ≠ 4#32 := by
        intro hm4; rw [hsd4, hm4] at hver; simp at hver
      have ⟨hd_phys, hd_slots⟩ := sessionDecode_bounds_of_archiveBounded pops harch
      have ⟨hdec_pa1, hdec_p_tail⟩ := mdp_prev_budget_phys
        pops.callPhys pops.consumeMkPhys pops.spqrRecvPhys
        sops.sessPollPhys sops.spkPollPhys sops.kpkPollPhys sops.keyPollPhys sops.pollPhys
        pm.serialized.length physAvail paOk pa1
        (amortizedSessionClonePhysCost sd) (sessionDecodePhys pops oldSd) (mallocPhysCost 17)
        hpa_in hpaOk hpa1 hready.2.2.1 hd_phys (mallocPhysCost_le_linear 17)
      have ⟨hdec_sa1, hdec_s_tail⟩ := mdp_prev_budget_slots
        pops.callSlots pops.consumeMkSlots pops.spqrRecvSlots
        sops.sessPollSlots sops.spkPollSlots sops.kpkPollSlots sops.keyPollSlots sops.pollSlots
        slotsAvail saOk sa1
        (amortizedSessionCloneSlotsCost sd) (sessionDecodeSlots pops oldSd) (mallocSlotsCost 17)
        hsa_in hsaOk hsa1 hready.2.2.2.1 hd_slots (mallocSlotsCost_le_const 17)
      have hpko_len : pko20.length = 20 := hbdom.2.2.2.2.2.2.2.2.2.2.2.2.1.1
      have hcm_le := chainMergeSubStack_le m pops
      have hrem_prev : max (240 + chainMergeSubStack m pops) (432 + m.freeStackNeed) ≤ rem :=
        Nat.max_le.mpr ⟨by dsimp only [rem, messageDecryptPrekeyClosureStack]; omega,
          by dsimp only [rem, messageDecryptPrekeyClosureStack]; omega⟩
      have hrem_2cd4 : 208 + m.mallocStackNeed + m.freeStackNeed ≤ rem := by
        dsimp only [rem, messageDecryptPrekeyClosureStack]; omega
      let EnvRest :=
        PreKeySignalMessageOwn m.Block ctPtr dqCt pm innerAddrs ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block spkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
        DirOwn m.Block kpkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 .full chKpkOt ∗
        DirOwn m.Block (kpkPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 .full chKpkLr ∗
        DirOwn m.Block opkPtr (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 .full chOpk ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ openatCap ∗ fsEntries dqFs entries
      let spF := rb0.sp - 0xcf0#64
      let LoopFrame : SepProp :=
        ptsToUninit a.pollSretPtr 48 ∗ ptsToUninit a.futPtr 0x70 ∗
        MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
        ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗ ptsTo (a.futPtr + 0x298#64) .full pko20 ∗
        ptsToUninit (a.futPtr + 0x2ac#64) 20 ∗
        ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗ ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
        ptsToUninit spF 0x58 ∗ ptsToU64 (spF + 0x58#64) .full (a.futPtr + 0xf8#64) ∗
        ptsToU64 (spF + 0x60#64) .full a.remoteAddrPtr ∗
        ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
        ptsToU64 (spF + 0x88#64) .full a.localAddrPtr ∗
        ptsToU64 (spF + 0xa8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0xb0#64) .full (a.ctPtr + 0xc8#64) ∗
        ptsToUninit (spF + 0xbc#64) 4 ∗ ptsToU64 (spF + 0xc0#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0x3b0#64) .full a.remoteAddrPtr ∗ ptsToUninit (spF + 0x3b8#64) 4 ∗
        ptsToU8 (spF + 0x3bc#64) .full 3#8 ∗ ptsToUninit (spF + 0x3bd#64) 3 ∗
        ptsToU64 (spF + 0x3c0#64) .full (spF + 0x3bc#64) ∗
        ptsToU64 (spF + 0x3c8#64) .full a.ctPtr ∗
        ptsToU64 (spF + 0x3d0#64) .full (spF + 0x3b0#64) ∗
        ptsToU64 (spF + 0x3f0#64) .full vecNoneNicheWord ∗
        MdpWakerCtxOwn cxPtr wakerVt ∗ EnvRest ∗ MdpSavedRegs (rb0.sp - 0x70#64) rb0
      have hspe1 : SpeSliceOwn m.Block errBuf 1 = PrevSpeSliceOwn m.Block errBuf 1 := rfl
      refine Reaches.mono_pre
        (by dsimp only [MdpPrevLoop1e38Pre, MdpEnvOwn, LoopFrame, EnvRest, spF, a]
            simp only [hspe1, emp_sepConj]; sep_perm) <|
        mdp_prev_loop_1e38_to_2cd4 m hpool pops a oldSd (some sd) (pm.message.messageVersion.zeroExtend 32)
          errBuf errCap rem pa1 sa1 rb0 rLoop LoopFrame _
          hsp0 hf_le hrem_prev hold4 harch hmsg_ne4 hc1 hc2 hb1 hb2 hb3
          hdec_pa1 hdec_sa1
          hpl hctx hs.runtimeCtx hm hs.runtime hproto.maxLogOff hproto.wire hproto hs.decode_varint_slow_ok
          l_sp l_x8 l_19 l_20 l_29 l_simd
          fun r2cd4 errCap' pa2 sa2 errBuf' hecap2 hecap48' hebuf_nz' _hebuf_al' hebuf_bd'
              hpa2 hsa2 c2_sp c2_19 c2_20 c2_simd => ?_
      have ⟨h17_pa2, hdec_p_end⟩ := hdec_p_tail pa2 hpa2
      have ⟨h17_sa2, hdec_s_end⟩ := hdec_s_tail sa2 hsa2
      have hc_ne : errCap' ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hecap2)
      have hspe2 : PrevSpeSliceOwn m.Block errBuf' 2 = SpeSliceOwn m.Block errBuf' 2 := rfl
      have h96 : errBuf' + 96#64 = errBuf' + BitVec.ofNat 64 (48 * 2) := rfl
      refine Reaches.mono_pre
        (by dsimp only [LoopFrame, spF]; rw [hspe2, h96]; simp only [hc_ne, ↓reduceIte]; sep_perm) <|
        mdp_ver_mismatch_2cd4 m a (rem := rem) (prev := [encodeSessionStructure oldSd]) (sd := sd)
          (errCap := errCap') (errLen := 2) (errBuf := errBuf') (pko20 := pko20)
          (msgVer32 := pm.message.messageVersion.zeroExtend 32) (rb := r2cd4) (pa := pa2) (sa := sa2)
          (Frame := MdpWakerCtxOwn cxPtr wakerVt ∗ EnvRest) (Out := OutPost)
          hpl hctx hs.runtimeCtx hm hproto.maxLogOff ha hsp0 hf_le
          hrem_2cd4 h17_pa2 h17_sa2
          hecap2 hecap48' (fun _ => hebuf_nz') (fun _ => hebuf_bd') hpko_len
          c2_sp c2_19 c2_20 c2_simd fun pa'' sa'' hpa'' hsa'' => ?_
      have hev_err : handshakeDecPrekeyEval F K pops sops entries pm rName rDev lName lDev
          chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape = .err := by
        rw [hev_eq]; unfold mdpStageBEval; dsimp only
        have hne : ((if sd.sessionVersion == 0#32 then 2#32 else sd.sessionVersion) !=
            pm.message.messageVersion.zeroExtend 32) = true := by simpa [bne] using hver
        rw [hne]; rfl
      dsimp only [OutPost, messageDecryptPrekeyClosureSpec]; rw [hev_err]
      refine Entails.trans ?_ (sepExists_intro _ pa''); refine Entails.trans ?_ (sepExists_intro _ sa'')
      refine Entails.trans ?_ (sepExists_intro _ chIdOwn); refine Entails.trans ?_ (sepExists_intro _ chIdPeers)
      refine Entails.trans ?_ (sepExists_intro _ chKpkOt); refine Entails.trans ?_ (sepExists_intro _ chKpkLr)
      refine Entails.trans ?_ (sepExists_intro _ chOpk); refine Entails.trans ?_ (sepExists_intro _ chSess)
      refine Entails.trans ?_ (sepExists_intro _ nextPtr); refine Entails.trans ?_ (sepExists_intro _ tape)
      refine pure_sepConj_intro_left ⟨hdec_p_end pa'' hpa'', hdec_s_end sa'' hsa''⟩ ?_
      dsimp only [MdpClosureReadyPost, MdpEnvOwn, EnvRest, a]; sep_perm

/-- Verifies the `message_decrypt_prekey<Coins>` poll closure (`messageDecryptPrekeyClosureAtom`)
end-to-end by composing `message_decrypt_prekey_closure_of_try_ok` with
`try_decrypt_with_state_of_sdeps` (or an explicit `htry` override). -/
theorem message_decrypt_prekey_closure_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (abortEnv : SepProp) {abortPre : SepProp}
    (pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
      csprngPtr wakerVt nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (habort : ∃ R, abortEnv ∗ fsEntries .full entries ⊢ abortPre ∗ R := by
      first | exact ⟨fsEntries .full entries, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        try_decrypt_with_state_of_sdeps m F K pops sops abortPre hpl hndef_mc hctx htryCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id) ctx
      (messageDecryptPrekeyClosureSpec m F K pops sops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail) :=
  message_decrypt_prekey_closure_of_try_ok m hpool F K pops sops abortEnv
    pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
    csprngPtr wakerVt nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
    rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
    physAvail slotsAvail hpl hctx hm hproto hs htry habort hmlkem

/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::decrypt_prekey` at
`handshakeDecPrekeyDom`, parameterized over `htry` (no `CliTryDecryptCodeCtx` required). -/
theorem handshake_decrypt_prekey_of_try_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (hdom : hops.decPrekeyDom = handshakeDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsEntries .full entries ⊢ abortPre ∗ R := by
      first | exact ⟨fsEntries .full entries, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  handshake_decrypt_prekey_of_closure_ok m F K pops sops hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx
    (fun pollSretPtr futPtr cxPtr csprngPtr =>
      message_decrypt_prekey_closure_of_try_ok m hpool F K pops sops abortEnv
        pollSretPtr futPtr cxPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr
        csprngPtr _ nextPtr dqCt dqR dqL dqSpk dqFs dqTape entries pm innerAddrs
        rName rDev lName lDev chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape
        physAvail slotsAvail hpl hctx hm hproto hs htry habort hmlkem)
    hdom heval hphys hslots hstack

/-- Domain-monotonicity wrapper for `libsignal_cli_handshake::decrypt_prekey` over any
`hops.decPrekeyDom` refining `handshakeDecPrekeyDom`, parameterized over `htry`. -/
theorem handshake_decrypt_prekey_of_try_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA))
    (hdom : ∀ ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      hops.decPrekeyDom ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp →
      handshakeDecPrekeyDom F K pops sops ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsEntries .full entries ⊢ abortPre ∗ R := by
      first | exact ⟨fsEntries .full entries, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hmlkem : pops.allowMlKem := by trivial) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) := by
  let hops' : CliHrmModelOps := { hops with decPrekeyDom := handshakeDecPrekeyDom F K pops sops }
  have hok := handshake_decrypt_prekey_of_try_ok m hpool F K pops sops hops' abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs htry rfl heval hphys hslots hstack habort hmlkem
  refine AbiCallOk.conseq (by dsimp only [handshakeDecryptPrekeySpec, hops']; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => by dsimp only [handshakeDecryptPrekeySpec, hops']; exact Entails.rfl) hok
  dsimp only [handshakeDecryptPrekeySpec, hops']
  refine pure_sepConj_elim_left fun h => ?_
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
    h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
    hdom_in, hpa_in, hsa_in⟩
  exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32,
    hdom _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdom_in, hpa_in, hsa_in⟩ Entails.rfl

/-- End-to-end AAPCS64 contract for `libsignal_cli_handshake::decrypt_prekey` at `handshakeDecPrekeyDom`. -/
theorem handshake_decrypt_prekey_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hdom : hops.decPrekeyDom = handshakeDecPrekeyDom F K pops sops := by rfl)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsEntries .full entries ⊢ abortPre ∗ R := by
      first | exact ⟨fsEntries .full entries, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        try_decrypt_with_state_of_sdeps m F K pops sops abortPre hpl hndef_mc hctx htryCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  handshake_decrypt_prekey_of_try_ok m hpool F K pops sops hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs htry hdom heval hphys hslots hstack habort hmlkem

/-- Domain-monotonicity wrapper for `libsignal_cli_handshake::decrypt_prekey` over any
`hops.decPrekeyDom` refining `handshakeDecPrekeyDom`. -/
theorem handshake_decrypt_prekey_of_dom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m)
    (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps) (hops : CliHrmModelOps) (abortEnv : SepProp) {abortPre : SepProp}
    (sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr : BitVec 64)
    (dqCt dqR dqL dqSpk dqFs dqTape dqSp : Dfrac) (entries : FsPath → Option FsEntry)
    (pm : PreKeySignalMessage) (innerAddrs : Option (List (BitVec 8)))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess : DirChanges)
    (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : CliHrmPlacement pl) (hndef_mc : pl.undefWeak "memcpy" = false := by rfl)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (htryCtx : ctx ⊢ CliTryDecryptCodeCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hdom : ∀ ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp,
      hops.decPrekeyDom ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp →
      handshakeDecPrekeyDom F K pops sops ent pm0 rn rd ln ld c1 c2 c3 c4 c5 c6 c7 tp)
    (heval : hops.decPrekeyEval = handshakeDecPrekeyEval F K pops sops := by rfl)
    (hphys : handshakeDecPrekeyPhys pops sops pm.serialized.length ≤ hops.hrmPhys pm.serialized.length := by omega)
    (hslots : handshakeDecPrekeySlots pops sops pm.serialized.length ≤ hops.hrmSlots pm.serialized.length := by omega)
    (hstack : handshakeDecPrekeyStack m pops sops ≤ hops.hrmStack := by omega)
    (habort : ∃ R, abortEnv ∗ fsEntries .full entries ⊢ abortPre ∗ R := by
      first | exact ⟨fsEntries .full entries, Entails.rfl⟩ | exact ⟨emp, by sep_perm⟩)
    (hevict : pops.dhRatchetEvict = true := by rfl)
    (hcommit : pops.commitSpqrState = true := by rfl)
    (hmlkem : pops.allowMlKem := by trivial)
    (htry : ∀ sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
        mT sT sNm sDv rNm rDv tp pA sA,
      AbiCallOk onExit (pl.atomAddr tryDecryptWithStateAtom.id) ctx
        (tryDecryptWithStateSpec m F K pops abortPre sretP stateP senderP receiverP
          smP nextP dS dR dSm dTp sd0 sm0 smA mT sT sNm sDv rNm rDv tp pA sA) :=
      fun sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA =>
        try_decrypt_with_state_of_sdeps m F K pops sops abortPre hpl hndef_mc hctx htryCtx hm hproto hs
          sretP stateP senderP receiverP smP nextP dS dR dSm dTp sd0 sm0 smA
          mT sT sNm sDv rNm rDv tp pA sA hevict hcommit hmlkem) :
    AbiCallOk onExit (pl.symAddr handshakeDecryptPrekeySym) ctx
      (handshakeDecryptPrekeySpec m hops abortEnv
        sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
        dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
        chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail) :=
  handshake_decrypt_prekey_of_try_dom_ok m hpool F K pops sops hops abortEnv
    sretPtr ctPtr remotePtr localPtr sessPtr idPtr opkPtr spkPtr kpkPtr nextPtr
    dqCt dqR dqL dqSpk dqFs dqTape dqSp entries pm innerAddrs rName rDev lName lDev
    chIdOwn chIdPeers chSpk chKpkOt chKpkLr chOpk chSess tape physAvail slotsAvail
    hpl hctx hm hproto hs htry hdom heval hphys hslots hstack habort hmlkem

end LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey
