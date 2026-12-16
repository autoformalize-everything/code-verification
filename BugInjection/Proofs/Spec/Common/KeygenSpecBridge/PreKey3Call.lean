/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.Literal

/-!
# Block 4 Turnkey 3-Call PreKey Lift (`PreKey3Call`)

Constructs the canonical 2-step clean `keygen` prefix witness `(cleanGhost38Kg ks, ssClean38,
visClean38)` directly on `setupTraceN ks` (`nA = nB = 0`) and provides `cleanPrefix38Kg_explains`,
`not_bobStartCollidesKeygen_clean38_of_encWire`, `specHalfKeygen_of_preKey3Call`, and
`specHalfKeygen_of_preKey3Call_forgedMac`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call

open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH
  (agree encodeEC encodeKEM pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement
  (PreKeyFields kyberDecapsSymbol parsePreKeyWire preKeyBundleByteLength
   preKeySpqrIndex preKeyWire)
open DY.Libsignal.PQXDH.Refinement.BundleBlob
  (hasOpkByte kpkId kpkPub kpkSig opkId spkId spkPub spkSig)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg TRState computeMac consumeMessageKey createChain hkdfBlock1
   hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte messageVersion parseTrSignalMsg
   trHonestWireMsg trMsgKeys)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics VisEntry ecKey eventIdx gamma gamma' isAliceDone
   kyberCoinEntries kyberKey litOf node opaqueNode randTerm rngEntry spqrKeyNode
   stepView)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot RealPrimsMatch aliceUuid bobUuid realCliHooks
   serializeAddresses)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen CliEventKg ExplainsKeygen
   ExternContractsHoldKeygen KeygenBoot KeygenPublicMatches KeygenSetup
   KeygenSetupWF MatchesEventsAtKeygen MatchesEventsKeygen MemoCollisionOnKeygen
   NextEventCollidesKeygen OutputsMatchKeygen PreKeyRepKg ReadCollisionKeygen
   RealPrimsMatchKg RunMatchesKeygen activeBobBaseKeyKg bobPqskTerm?
   bobTrialsKeygen honestSaltsOfKeygen keygenIkSec keygenLrKyberNonce
   keygenLrKyberSeed keygenRegId keygenSpkNonce keygenSpkSec plaintextTermsKg
   preKeyRepresentationsOnKeygen realKemDecap realOpaqueSem realXeddsaSignSym
   runTraceN runWrappedKg setupRandomsAtN setupTraceN spqrHeadedKg
   storedStatesN trialTermsKg)
open Symbolic.BugInjection
  (KeygenFitsPinned PQXDHSpqrSetup cliCompShapeKeygen cliCompShapeRealSpec)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  (toByteVec_toList_of_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_trWireMsg gamma_agree_dhPk_real gamma_concat gamma_dhPk_real
   gamma_hmac_real gamma_litOf_eq gamma_randTerm_nz gamma_symEnc_real
   hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast
   x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry ListCovers gamma_hkdfBlock3_real gamma_literalToBytes_eq
   listCovers_mono noCandCollisionHsBool)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrInit_real gamma'_spqrSendMsg_real
   spqrSendFuelOk spqrSendMsgFast)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (RealCoins38 SameSetupAsHB allDagCands38 anchorSfxs38 anchors_mem_anchorSfxs38
   b0Bytes buildDagAndAnchor38Fast buildDagAndAnchor38Fast_eq cBBytes
   canonicalOut canonicalStA dhsBytes encCipFast fresh16_64
   gamma'_kemEncap_row0_snd gamma_o_ek_ct_real hbAliceId hbBobId hbSpk
   inDag_concat inDag_core38 inDag_litOf inDag_mono listCovers_bobTerms14
   listCovers_flatMap_of_forall listCovers_proxyRoots38 ofByteArray_toUTF8_eq
   pk10Fast pk5Fast pkDhsFast pqxdhLabelBytes pqr0Fast proxyRoots38 ptBytes
   sentWireInnerBytes shapeFn38 spqr0Fast spqr0_cB_fuelOk spqrA2BBytes
   spqrIdx1Bytes trStateProxyRoots_sub_proxyRoots38 whisperMsgKeysBytes
   whisperRatchetBytes zeroSaltBytes)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (iniAliceStartState)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encSt encWire)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (agree_dhPk_comm encCiphertext encMsgKeys encPqMsg
   encSalt_iniAliceStartState_eq_spqrChainKey spqrSend_spqrInit_key
   symDec_zeroKey_encCiphertext_eq_none)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (trunc8Length_eq_8)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (ExtractedBobPub KeygenCompatLegacy checkEventsCompat cmdEq cmdEq_eq_true_iff
   extractBobPub_of_partyPublicMatches kyber1024KeyPair_snd_length
   setupRandomsAtN_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
  (not_nextEventCollidesKeygen_init)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.CleanLift
  (NoBareRand16 extraLeavesDisjointBool extraSetupLeavesKg gamma_swap16_eq
   noBareRand16_agree_dhPk noBareRand16_bool_mem noBareRand16_computeMac
   noBareRand16_concatPrefixes noBareRand16_kdfCk noBareRand16_kdfRk
   noBareRand16_litOf noBareRand16_pqxdhIkm noBareRand16_pqxdhKdf
   noBareRand16_serializedIk noBareRand16_slowNat_mem noBareRand16_trMsgKeys
   not_kyberMismatchOnKeygen_compKyberRow0
   not_macTagForgeryOrCollisionKg_of_singleton_ownSalts_sub
   not_memoCollisionOnKeygen_of_candHsBool_swap16 realSpqrSemantics_swap16Sem
   swap16Ghost swap16Sem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallCerts
  (b0Bytes_len32 cBBytes_len64 cliCoins0Pieces cliCoins0Pieces_flatten
   cliCoins0Pieces_nonempty cliCoins0_drop160_eq cliCoins0_kyberSlice
   cliCoins0_take32_eq compKyberE0_len32 dhsBytes_len32 encOutVal38
   encOutVal38_eq hbAliceId_len32 hbBobId_len32 hbSpk_len32 pk0Val38
   pk0Val38_eq pk10Val38 pk10Val38_eq pkEkVal38 pkEkVal38_eq ptBytes_lt32
   sentWireFast_inner_eq trWireBytes_clean38_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
  (attackerKnows_clean38 honestSaltsOfKeygen_clean38 modelRunWFN_clean38
   pqxdhState_clean38_cases setupTraceN_length_34 ssClean38 step0Clean38
   step0Clean38_ok_and_next step1Clean38 step1Clean38_ok_and_next
   stepView_step0Clean38 stepView_step1Clean38 storedStatesN_clean38 visClean38)

/-- Canonical clean ghost for the 2-step 3-call PreKey `keygen` prefix (`nA = nB = 0`). -/
@[expose] def cleanGhost38Kg (ks : KeygenSetup) : Ghost where
  σ ts sz :=
    if ts = 34 ∧ sz = 32 then b0Bytes
    else if ts = 35 ∧ sz = 32 then compKyberE0
    else if ts = 36 ∧ sz = 32 then dhsBytes
    else if ts = 43 ∧ sz = 32 then ptBytes
    else if ts = 44 ∧ sz = 64 then cBBytes
    else ks.fresh ts sz
  addr _ := serializeAddresses ks.aliceAddr ks.bobAddr

/-! ## 3. `RealCoins38`, `NoBareRand16`, and `cleanPrefix38Kg_explains` -/

/-- Exact event-level predicate for the canonical 2-call `[.run evInitKg, .run evSendKg]` prefix
of a 3-call PreKey `keygen` witness (`nA = nB = 0`, `SameSetupAsHB w`). -/
@[expose] def CleanPrefix38EventsKg (ks : KeygenSetup) (w : PQXDHSpqrSetup)
    (evInitKg evSendKg : RunEvent) : Prop :=
  evInitKg.party = "alice" ∧
  evInitKg.cmd = .init ⟨bobUuid, 1⟩ "bundle" ∧
  evInitKg.coins = cliCoins0 ∧
  evInitKg.exit = some (0, []) ∧
  evInitKg.input.length = preKeyBundleByteLength ∧
  hasOpkByte evInitKg.input = some 0#8 ∧
  opkId evInitKg.input = none ∧
  spkId evInitKg.input = 1#32 ∧
  kpkId evInitKg.input = 1#32 ∧
  spkPub evInitKg.input = ecKey pk10Val38 ∧
  spkSig evInitKg.input = w.spkSig ∧
  kpkPub evInitKg.input = kyberKey compKyberPk ∧
  kpkSig evInitKg.input = w.kyberPkSig ∧
  evSendKg.party = "alice" ∧
  evSendKg.cmd = .send ⟨bobUuid, 1⟩ ∧
  evSendKg.input = ptBytes ∧
  evSendKg.coins = cBBytes ∧
  evSendKg.exit = some (0, preKeyWire none 1#32 1#32 (keygenRegId ks.coinsA)
    (ecKey pk0Val38) pkEkVal38 compKyberCt0 encOutVal38)

/-- Zero-crypto computable checker for `CleanPrefix38EventsKg` (`< 2ms` in `decide +kernel`). -/
@[expose] def checkCleanPrefix38EventsKg (ks : KeygenSetup) (w : PQXDHSpqrSetup)
    (evInitKg evSendKg : RunEvent) : Bool :=
  (evInitKg.party == "alice") &&
  cmdEq evInitKg.cmd (.init ⟨bobUuid, 1⟩ "bundle") &&
  (evInitKg.coins == cliCoins0) &&
  (evInitKg.exit == some (0, [])) &&
  (evInitKg.input.length == preKeyBundleByteLength) &&
  (hasOpkByte evInitKg.input == some 0#8) &&
  (opkId evInitKg.input == none) &&
  (spkId evInitKg.input == 1#32) &&
  (kpkId evInitKg.input == 1#32) &&
  (spkPub evInitKg.input == ecKey pk10Val38) &&
  (spkSig evInitKg.input == w.spkSig) &&
  (kpkPub evInitKg.input == kyberKey compKyberPk) &&
  (kpkSig evInitKg.input == w.kyberPkSig) &&
  (evSendKg.party == "alice") &&
  cmdEq evSendKg.cmd (.send ⟨bobUuid, 1⟩) &&
  (evSendKg.input == ptBytes) &&
  (evSendKg.coins == cBBytes) &&
  (evSendKg.exit == some (0, preKeyWire none 1#32 1#32 (keygenRegId ks.coinsA)
    (ecKey pk0Val38) pkEkVal38 compKyberCt0 encOutVal38))

theorem cleanPrefix38EventsKg_of_check {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {evInitKg evSendKg : RunEvent}
    (h : checkCleanPrefix38EventsKg ks w evInitKg evSendKg = true) :
    CleanPrefix38EventsKg ks w evInitKg evSendKg := by
  unfold checkCleanPrefix38EventsKg at h
  simp only [Bool.and_eq_true, beq_iff_eq, cmdEq_eq_true_iff] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq]
  exact Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase.length_hmacWith_32 _ _ _

private theorem hkdfBlock3Fast_len_ge16 (prk info : HwBytes) :
    16 ≤ (hkdfBlock3Fast prk info).length := by
  unfold hkdfBlock3Fast; rw [forceListBV8_eq]
  have := hmacSha256Fast_length prk (hkdfBlock2Fast prk info ++ (info ++ [3#8]))
  omega

private theorem pubBytes_eq_x25519PubBytesFast {interp : ExternInterpretation}
    {sk : HwBytes} (hreal : RealPrimsMatch interp) (hlen : sk.length = 32) :
    DY.Libsignal.Composed.Refinement.pubBytes interp sk = x25519PubBytesFast sk :=
  Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Pub_real hreal hlen

private theorem pubBytes_keygenIkSec_eq_pk0Val38 {interp : ExternInterpretation}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w) :
    DY.Libsignal.Composed.Refinement.pubBytes interp (keygenIkSec ks.coinsA) = pk0Val38 := by
  have hikA : keygenIkSec ks.coinsA = hbAliceId :=
    hcompat.2.2.2.2.2.2.2.2.1.trans hw.haliceId
  rw [hikA, pubBytes_eq_x25519PubBytesFast hreal hbAliceId_len32]
  exact pk0Val38_eq.symm

private theorem gamma_encPqMsg_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr₁ tr₂ : ExecTrace}
    (hSpqr : RealSpqrSemantics S)
    (hspqr0 : gamma interp S g (canonicalStA tr₁).spqr = spqr0Fast)
    (hcoins : gamma interp S g (randTerm (tr₂.length + 1) 64) = cBBytes) :
    gamma interp S g
        (DY.Spqr.spqrSend (canonicalStA tr₁).spqr (randTerm (tr₂.length + 1) 64)).2.2 =
      spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes := by
  have hfuel : spqrSendFuelOk defaultKyberFuel (gamma interp S g (canonicalStA tr₁).spqr)
      (gamma interp S g (randTerm (tr₂.length + 1) 64)) = true := by
    rw [hspqr0, hcoins]; exact spqr0_cB_fuelOk
  have hsm := congrArg (·.bytes) (gamma'_spqrSendMsg_real interp g hSpqr hfuel)
  dsimp only [opaqueNode] at hsm
  rw [← gamma, ← gamma, ← gamma, hspqr0, hcoins] at hsm
  exact hsm

/-- `RealCoins38` holds on `(swap16Sem interp ks, swap16Ghost (cleanGhost38Kg ks))` for `tr₁ =
setupTraceN ks`, `tr₂ = step0Clean38.next tr₁`, and `cl = 64`. -/
theorem realCoins38_swap16_clean38 {interp : ExternInterpretation}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {rawDirA rawDirB : DirectorySnapshot}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w)
    (hBob : ExtractedBobPub interp ks w) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
      tr₁ tr₂ 64 := by
  intro tr₁ tr₂
  have hA := hcompat.1
  have hB := hcompat.2.1
  have hnA := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hlen1 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have hikA : keygenIkSec ks.coinsA = hbAliceId :=
    hcompat.2.2.2.2.2.2.2.2.1.trans hw.haliceId
  have hikB : keygenIkSec ks.coinsB = hbBobId :=
    hcompat.2.2.2.2.2.2.2.2.2.2.1.trans hw.hbobId
  have hspk : keygenSpkSec ks.coinsB = hbSpk :=
    hcompat.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hw.hspk
  let S := swap16Sem interp ks
  let g := swap16Ghost (cleanGhost38Kg ks)
  have h0 : gamma interp S g (randTerm 0 32) = hbAliceId := by
    rw [gamma_randTerm_nz interp S g (by decide)]
    simpa [g, swap16Ghost, cleanGhost38Kg, KeygenSetup.fresh] using hikA
  have h5 : gamma interp S g (randTerm 5 32) = hbBobId := by
    rw [gamma_randTerm_nz interp S g (by decide)]
    simpa [g, swap16Ghost, cleanGhost38Kg, KeygenSetup.fresh] using hikB
  have h10 : gamma interp S g (randTerm 10 32) = hbSpk := by
    rw [gamma_randTerm_nz interp S g (by decide)]
    simpa [g, swap16Ghost, cleanGhost38Kg, KeygenSetup.fresh] using hspk
  have h16 : gamma interp S g (randTerm 16 64) = fresh16_64 := by
    rw [gamma_randTerm_nz interp S g (by decide)]
    simp [g, swap16Ghost, fresh16_64]
  have hek : gamma interp S g (randTerm tr₁.length 32) = b0Bytes := by
    rw [hlen1, gamma_randTerm_nz interp S g (by decide)]
    simp [g, swap16Ghost, cleanGhost38Kg]
  have he0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 := by
    rw [hlen1, gamma_randTerm_nz interp S g (by decide)]
    simp [g, swap16Ghost, cleanGhost38Kg]
  have hdhs : gamma interp S g (randTerm (tr₁.length + 2) 32) = dhsBytes := by
    rw [hlen1, gamma_randTerm_nz interp S g (by decide)]
    simp [g, swap16Ghost, cleanGhost38Kg]
  have hpt : gamma interp S g (randTerm tr₂.length 32) = ptBytes := by
    rw [hlen2, gamma_randTerm_nz interp S g (by decide)]
    simp [g, swap16Ghost, cleanGhost38Kg]
  have hcoins : gamma interp S g (randTerm (tr₂.length + 1) 64) = cBBytes := by
    rw [hlen2, gamma_randTerm_nz interp S g (by decide)]
    simp [g, swap16Ghost, cleanGhost38Kg]
  have hkpk : gamma interp S g (DY.PQKem.kemPk (randTerm 16 64)) = compKyberPk := by
    unfold gamma
    rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_kemPk]
    change S.kemPk (gamma interp S g (randTerm 16 64)) = _
    rw [h16]; dsimp only [S, swap16Sem]; simp only [fresh16_64, ↓reduceIte]
    exact hBob.hkemPk.trans hw.hkyberPk
  have hSpqr := realSpqrSemantics_swap16Sem interp ks
  have hdh1 : gamma interp S g
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32)) =
      x25519DhBytesFast hbAliceId pk10Fast := by
    rw [gamma_agree_dhPk_real S g hc hreal (h0 ▸ hbAliceId_len32) (h10 ▸ hbSpk_len32), h0, h10]; rfl
  have hdh2 : gamma interp S g
      (agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32)) =
      x25519DhBytesFast b0Bytes pk5Fast := by
    rw [gamma_agree_dhPk_real S g hc hreal (hek ▸ b0Bytes_len32) (h5 ▸ hbBobId_len32), hek, h5]; rfl
  have hdh3 : gamma interp S g
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32)) =
      x25519DhBytesFast b0Bytes pk10Fast := by
    rw [gamma_agree_dhPk_real S g hc hreal (hek ▸ b0Bytes_len32) (h10 ▸ hbSpk_len32), hek, h10]; rfl
  have hdh4 : gamma interp S g
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32)) =
      x25519DhBytesFast dhsBytes pk10Fast := by
    rw [gamma_agree_dhPk_real S g hc hreal (hdhs ▸ dhsBytes_len32) (h10 ▸ hbSpk_len32), hdhs, h10]; rfl
  have hkss : gamma interp S g
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2 =
      compKyberSs0 := by
    unfold gamma; rw [gamma'_kemEncap_row0_snd hreal hkpk he0]; rfl
  have hz : gamma interp S g DY.Libsignal.TripleRatchet.zeroSalt = zeroSaltBytes := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _; rw [gamma_literalToBytes_eq]; decide
  have hff : gamma interp S g DY.Libsignal.PQXDH.discontinuity =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.ff32Bytes := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _; rw [gamma_literalToBytes_eq]; decide
  have hlbl : gamma interp S g DY.Libsignal.PQXDH.pqxdhLabel = pqxdhLabelBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwr : gamma interp S g (lit "WhisperRatchet") = whisperRatchetBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwmk : gamma interp S g (lit "WhisperMessageKeys") = whisperMsgKeysBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hlb1 : gamma interp S g (litByte 1) = [0x01#8] := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _; rw [gamma_literalToBytes_eq]; decide
  have hlb2 : gamma interp S g (litByte 2) = [0x02#8] := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _; rw [gamma_literalToBytes_eq]; decide
  have ha2b : gamma interp S g DY.Libsignal.TripleRatchet.spqrA2B = spqrA2BBytes := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _; rw [gamma_literalToBytes_eq]; decide
  have hidx1 : gamma interp S g (DY.Spqr.spqrIdx 1) = spqrIdx1Bytes := by
    change gamma interp S g (DY.Literal.literalToBytes _) = _; rw [gamma_literalToBytes_eq]; decide
  let ikm := pqxdhIkm
    (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
    (agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32))
    (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32))
    none
    (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2
  have hpqPrk : gamma interp S g (hmac DY.Libsignal.TripleRatchet.zeroSalt ikm) =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.pqPrkFast := by
    rw [gamma_hmac_real S g hreal]
    dsimp only [ikm, pqxdhIkm, Option.getD]
    rw [gamma_concat, gamma_concat, gamma_concat, gamma_concat, hff, hdh1, hdh2, hdh3, hkss, hz]
    rfl
  have hrk0 : gamma interp S g (canonicalOut tr₁).keys.rk =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.rk0Fast := by
    change gamma interp S g (hkdfBlock1 (hmac DY.Libsignal.TripleRatchet.zeroSalt ikm)
      DY.Libsignal.PQXDH.pqxdhLabel) = _
    unfold hkdfBlock1; rw [gamma_hmac_real S g hreal, gamma_concat, hpqPrk, hlbl, hlb1]; rfl
  have hpqr0 : gamma interp S g (canonicalOut tr₁).keys.pqr = pqr0Fast := by
    change gamma interp S g (hkdfBlock3 (hmac DY.Libsignal.TripleRatchet.zeroSalt ikm)
      DY.Libsignal.PQXDH.pqxdhLabel) = _
    rw [gamma_hkdfBlock3_real S g hreal, hpqPrk, hlbl]; rfl
  have hcks0 : gamma interp S g (canonicalStA tr₁).cks =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.cks0Fast := by
    change gamma interp S g (hkdfBlock2 (hmac (canonicalOut tr₁).keys.rk
      (agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32))) _) = _
    unfold hkdfBlock2 hkdfBlock1
    simp only [gamma_hmac_real S g hreal, gamma_concat, hrk0, hdh4, hwr, hlb1, hlb2]
    unfold Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.cks0Fast
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.chPrkFast
      hkdfBlock2Fast hkdfBlock1Fast
    simp only [forceListBV8_eq]; rfl
  have hseed0 : gamma interp S g (kdfCk (canonicalStA tr₁).cks).2 =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.seed0Fast := by
    change gamma interp S g (hmac (canonicalStA tr₁).cks (litByte 1)) = _
    rw [gamma_hmac_real S g hreal, hcks0, hlb1]; rfl
  have hspqr0 : gamma interp S g (canonicalStA tr₁).spqr = spqr0Fast := by
    change (gamma' interp S g (DY.Spqr.spqrInit (canonicalOut tr₁).keys.pqr
      DY.Libsignal.TripleRatchet.spqrA2B)).bytes = _
    rw [gamma'_spqrInit_real interp g hSpqr]
    dsimp only [opaqueNode]; rw [← gamma, ← gamma, hpqr0, ha2b]; rfl
  have hsendsalt : gamma interp S g
      (encSalt tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)) =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encSaltFast := by
    rw [encSalt_self]
    change gamma interp S g (DY.Spqr.spqrSend (DY.Spqr.spqrInit (canonicalOut tr₁).keys.pqr
      DY.Libsignal.TripleRatchet.spqrA2B) _).2.1 = _
    rw [spqrSend_spqrInit_key]; unfold gamma
    rw [Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.gamma'_spqrChainKey_real interp g hSpqr]
    dsimp only [spqrKeyNode, opaqueNode]
    rw [← gamma, ← gamma, ← gamma, hpqr0, ha2b, hidx1]; rfl
  have hencPrk : gamma interp S g
      (hmac (encSalt tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2))
        (kdfCk (canonicalStA tr₁).cks).2) =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.encPrkFast := by
    rw [gamma_hmac_real S g hreal, hsendsalt, hseed0]; rfl
  have hakCk : gamma interp S g
      (encMsgKeys tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)).cipherKey =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.akCkFast := by
    change gamma interp S g (hkdfBlock1 _ _) = _
    unfold hkdfBlock1; rw [gamma_hmac_real S g hreal, gamma_concat, hencPrk, hwmk, hlb1]; rfl
  have hakIv : gamma interp S g
      (encMsgKeys tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)).iv =
      Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.akIvFast := by
    change gamma interp S g (hkdfBlock3 _ _) = _
    rw [gamma_hkdfBlock3_real S g hreal, hencPrk, hwmk]; rfl
  have hencCip : gamma interp S g
      (DY.SymEnc.symEnc
        (encMsgKeys tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)).cipherKey
        (encMsgKeys tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)).iv
        (randTerm tr₂.length 32)) = encCipFast := by
    rw [gamma_symEnc_real S g hreal (hakCk ▸ hmacSha256Fast_length _ _)
        (hakIv ▸ hkdfBlock3Fast_len_ge16 _ _), hakCk, hakIv, hpt]
    rfl
  have hpkDhs : gamma interp S g (DY.DiffieHellman.dhPk (canonicalStA tr₁).dhs) = pkDhsFast := by
    change gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) = _
    rw [gamma_dhPk_real S g hreal (hdhs ▸ dhsBytes_len32), hdhs]; rfl
  have hencWire : gamma interp S g
      (encWire tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)) = sentWireInnerBytes := by
    unfold encWire trHonestWireMsg; dsimp only; unfold gamma; rw [gamma'_trWireMsg]
    dsimp only [node]; unfold encMsgKeys at hencCip
    rw [← gamma, ← gamma, ← gamma, hpkDhs, hencCip,
      gamma_encPqMsg_real hSpqr hspqr0 hcoins]
    have haddr : ∀ x, g.addr x = serializeAddresses ⟨aliceUuid, 1⟩ ⟨bobUuid, 1⟩ := fun _ => by
      simp [g, swap16Ghost, cleanGhost38Kg, hcompat.2.2.1, hcompat.2.2.2.1]
    rw [haddr]; exact trWireBytes_clean38_eq
  exact ⟨by decide, h0, h5, h10, h16, hek, he0, hdhs, hpt, hcoins, hkpk, hencWire⟩

/-! ### `NoBareRand16` Closure on Clean 38 Terms -/

private structure Clean38NB (interp : ExternInterpretation) (ks : KeygenSetup)
    (g : Ghost) (tr₁ tr₂ : ExecTrace) : Prop where
  ek : NoBareRand16 interp ks g (canonicalOut tr₁).ek
  ct : NoBareRand16 interp ks g (canonicalOut tr₁).ct
  rk0 : NoBareRand16 interp ks g (canonicalOut tr₁).keys.rk
  ck0 : NoBareRand16 interp ks g (canonicalOut tr₁).keys.ck
  pqr0 : NoBareRand16 interp ks g (canonicalOut tr₁).keys.pqr
  myIk : NoBareRand16 interp ks g (canonicalStA tr₁).myIk
  peerIk : NoBareRand16 interp ks g (canonicalStA tr₁).peerIk
  stARk : NoBareRand16 interp ks g (canonicalStA tr₁).rk
  dhs : NoBareRand16 interp ks g (canonicalStA tr₁).dhs
  cks0 : NoBareRand16 interp ks g (canonicalStA tr₁).cks
  sid : NoBareRand16 interp ks g (canonicalStA tr₁).sid
  spqr0 : NoBareRand16 interp ks g (canonicalStA tr₁).spqr
  cks1 : NoBareRand16 interp ks g (encSt tr₂ (canonicalStA tr₁) 64).cks
  spqr1 : NoBareRand16 interp ks g (encSt tr₂ (canonicalStA tr₁) 64).spqr
  salt : NoBareRand16 interp ks g (encSalt tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2))
  seed0 : NoBareRand16 interp ks g (kdfCk (canonicalStA tr₁).cks).2
  akCk : NoBareRand16 interp ks g (encMsgKeys tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)).cipherKey
  akMk : NoBareRand16 interp ks g (encMsgKeys tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)).macKey
  akIv : NoBareRand16 interp ks g (encMsgKeys tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)).iv
  wire : NoBareRand16 interp ks g (encWire tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2))
  mac : NoBareRand16 interp ks g (encMac tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2))
  out : NoBareRand16 interp ks g (encOut tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2))
  pt : NoBareRand16 interp ks g (randTerm tr₂.length 32)
  coins : NoBareRand16 interp ks g (randTerm (tr₂.length + 1) 64)

private theorem noBareRand16_clean38_core {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    Clean38NB interp ks g (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) := by
  let tr₁ := setupTraceN ks
  let tr₂ := step0Clean38.next tr₁
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have nr0 : NoBareRand16 interp ks g (randTerm 0 32) := .rand 0 32 (by omega)
  have nr5 : NoBareRand16 interp ks g (randTerm 5 32) := .rand 5 32 (by omega)
  have nr10 : NoBareRand16 interp ks g (randTerm 10 32) := .rand 10 32 (by omega)
  have nrEk : NoBareRand16 interp ks g (randTerm tr₁.length 32) := .rand _ 32 (by omega)
  have nrE0 : NoBareRand16 interp ks g (randTerm (tr₁.length + 1) 32) := .rand _ 32 (by omega)
  have nrDhs : NoBareRand16 interp ks g (randTerm (tr₁.length + 2) 32) := .rand _ 32 (by omega)
  have nrPt : NoBareRand16 interp ks g (randTerm tr₂.length 32) := .rand _ 32 (by omega)
  have nrC : NoBareRand16 interp ks g (randTerm (tr₂.length + 1) 64) := .rand _ 64 (by omega)
  have nIkm := noBareRand16_pqxdhIkm (d4 := none) (noBareRand16_agree_dhPk nr10 nr0)
    (noBareRand16_agree_dhPk nr5 nrEk) (noBareRand16_agree_dhPk nr10 nrEk)
    (fun _ h => nomatch h) (NoBareRand16.kemSS .kemPk_rand16 nrE0)
  obtain ⟨nRk0, nCk0, nPqr0⟩ := noBareRand16_pqxdhKdf nIkm
  obtain ⟨nStARk, nCks0⟩ := noBareRand16_kdfRk nRk0 (noBareRand16_agree_dhPk nr10 nrDhs)
  have nSpqr0 : NoBareRand16 interp ks g (canonicalStA tr₁).spqr := .spqrInit nPqr0 (.lit _)
  have nSalt : NoBareRand16 interp ks g
      (encSalt tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)) := by
    rw [encSalt_self]
    change NoBareRand16 interp ks g
      (DY.Spqr.spqrSend (DY.Spqr.spqrInit (canonicalOut tr₁).keys.pqr _) _).2.1
    rw [spqrSend_spqrInit_key]; exact .spqrChainKey nPqr0 (.lit _) (.lit _)
  obtain ⟨nCks1, nSeed0⟩ := noBareRand16_kdfCk nCks0
  obtain ⟨nAkCk, nAkMk, nAkIv⟩ := noBareRand16_trMsgKeys nSalt nSeed0
  have nMyIk : NoBareRand16 interp ks g (canonicalStA tr₁).myIk :=
    noBareRand16_serializedIk (.dhPk nr0)
  have nPeerIk : NoBareRand16 interp ks g (canonicalStA tr₁).peerIk :=
    noBareRand16_serializedIk (.dhPk nr5)
  have nWire : NoBareRand16 interp ks g (encWire tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)) :=
    .trWire _ _ _ _ (.dhPk nrDhs) (.sym nAkCk nAkIv nrPt) (.spqrSendMsg nSpqr0 nrC)
  have nMac : NoBareRand16 interp ks g (encMac tr₂ (canonicalStA tr₁) 64 (tr₂.length + 2)) :=
    noBareRand16_computeMac nAkMk nMyIk nPeerIk nWire
  exact ⟨.dhPk nrEk, .kemEncap .kemPk_rand16 nrE0, nRk0, nCk0, nPqr0, nMyIk, nPeerIk,
    nStARk, nrDhs, nCks0, .concat (.dhPk nrDhs) nRk0, nSpqr0, nCks1,
    .spqrSendState nSpqr0 nrC, nSalt, nSeed0, nAkCk, nAkMk, nAkIv, nWire, nMac,
    .concat nWire nMac, nrPt, nrC⟩

private theorem noBareRand16_trStateProxyRoots_clean38 {interp : ExternInterpretation}
    {ks : KeygenSetup} {g : Ghost}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let sts : List (DY.PersistentLocalState.LocalState TRState) :=
      [⟨"alice", canonicalStA tr₁⟩, ⟨"alice", encSt tr₂ (canonicalStA tr₁) 64⟩]
    (∀ ls ∈ sts, ∀ p ∈ trStateProxyRoots ls, NoBareRand16 interp ks g p) ∧
    (∀ ls ∈ sts,
      NoBareRand16 interp ks g (stateAnchorPair ls).1 ∧
      NoBareRand16 interp ks g (stateAnchorPair ls).2) := by
  intro tr₁ tr₂ sts
  have hnb := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  have hu32 : ∀ u : UInt32, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32
      (Bytes := DY.Bytes)).serialize u, NoBareRand16 interp ks g p := by
    intro u p hp
    obtain ⟨ba, _, hser⟩ :=
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton u
    rw [hser, List.mem_singleton] at hp; subst hp; exact .lit ba
  have nEmpty : NoBareRand16 interp ks g (_root_.Comparse.BytesLike.empty (Bytes := DY.Bytes)) :=
    .lit ByteArray.empty
  have nPk10 : NoBareRand16 interp ks g (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
    .dhPk (.rand 10 32 (by omega))
  have nTail : NoBareRand16 interp ks g
      (recvTailTerm (Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec.recvChain1 tr₁)) := by
    unfold recvTailTerm
    refine noBareRand16_concatPrefixes (fun p hp => ?_) nEmpty
    exact (List.mem_append.mp hp).elim (hu32 _ p) (noBareRand16_slowNat_mem _ )
  have nStr : ∀ s : String, ∀ p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString
      (Bytes := DY.Bytes)).serialize s, NoBareRand16 interp ks g p := by
    intro s p hp
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    exact hp.elim (noBareRand16_slowNat_mem _) (fun h => h ▸ .lit _)
  have hOne : ∀ (cks spqr : DY.Bytes) (ns : UInt32),
      NoBareRand16 interp ks g cks → NoBareRand16 interp ks g spqr →
      ∀ p ∈ trStateProxyRoots ⟨"alice", { canonicalStA tr₁ with cks := cks, spqr := spqr, ns := ns }⟩,
        NoBareRand16 interp ks g p := by
    intro cks spqr ns hcks hspqr p hp
    unfold trStateProxyRoots at hp
    dsimp only [stateAnchorPair, canonicalStA, iniAliceStartState, List.getLast?] at hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, or_assoc] at hp
    rcases hp with h | h | h | h | rfl | rfl | rfl | rfl | rfl | h | h | rfl | h |
      rfl | rfl | rfl | rfl | rfl | rfl | h | h
    · exact noBareRand16_bool_mem true h
    · exact noBareRand16_bool_mem false h
    · exact nStr _ _ h
    · exact nStr _ _ h
    · exact hnb.myIk
    · exact hnb.peerIk
    · exact hnb.stARk
    · exact hnb.dhs
    · exact hcks
    · exact hu32 _ _ h
    · exact hu32 _ _ h
    · exact hnb.sid
    · exact noBareRand16_slowNat_mem _ h
    · exact hspqr
    · exact nEmpty
    · exact hnb.ck0
    · exact nTail
    · exact nPk10
    · exact hnb.ck0
    · exact hu32 _ _ h
    · exact noBareRand16_slowNat_mem _ h
  constructor
  · intro ls hls p hp
    simp only [sts, List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · exact hOne _ _ _ hnb.cks0 hnb.spqr0 p hp
    · exact hOne _ _ _ hnb.cks1 hnb.spqr1 p hp
  · intro ls hls
    simp only [sts, List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl <;> exact ⟨hnb.ck0, nTail⟩

private theorem randTerm_eq_inj {ts1 n1 ts2 n2 : Nat}
    (h : randTerm ts1 n1 = randTerm ts2 n2) : ts1 = ts2 ∧ n1 = n2 := by
  have hp := congrArg (fun b : DY.Bytes => b.view? DY.Random.Random) h
  simp only [randTerm, DY.BytesView.view_pack, Option.some.injEq,
    DY.Random.Random.mk.injEq] at hp
  exact hp

/-- **Clean 2-Step `keygen` Prefix Explanation:** `(cleanGhost38Kg ks, ssClean38, visClean38 tr₁)`
explains `[.run evInitKg, .run evSendKg]` under `realOpaqueSem interp` with zero `ReadCollisionKeygen`. -/
theorem cleanPrefix38Kg_explains {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {kb : KeygenBoot Rel ks}
    {w : PQXDHSpqrSetup} {evInitKg evSendKg : RunEvent}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hwf : KeygenSetupWF ks)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hw : SameSetupAsHB w)
    (hpre : CleanPrefix38EventsKg ks w evInitKg evSendKg) :
    let tr₁ := setupTraceN ks
    ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) (cleanGhost38Kg ks) ssClean38 (visClean38 tr₁)
      [.run evInitKg, .run evSendKg] ∧
    ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
      (realOpaqueSem interp) (cleanGhost38Kg ks) ssClean38
      [.run evInitKg, .run evSendKg] := by
  intro tr₁
  have hA := hcompat.1
  have hB := hcompat.2.1
  have hnA := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hBob := extractBobPub_of_partyPublicMatches hc hcompat hPub.2
  have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat hw hBob
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp ks
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  have h16 : (cleanGhost38Kg ks).σ 16 64 = keygenLrKyberSeed ks.coinsB := by
    simp [cleanGhost38Kg, KeygenSetup.fresh]
  have hnb := noBareRand16_clean38_core (interp := interp) (ks := ks)
    (g := cleanGhost38Kg ks) hA hB hnA hnB
  have hok0 := (step0Clean38_ok_and_next hA hB hnA hnB).1
  obtain ⟨htr₂_len, hok1, _⟩ := step1Clean38_ok_and_next hA hB hnA hnB
  let tr₂ := step0Clean38.next tr₁
  let g := cleanGhost38Kg ks
  let S := realOpaqueSem interp
  have hv0 := stepView_step0Clean38 hA hB hnA hnB
  have hv1 := stepView_step1Clean38 hA hB hnA hnB
  obtain ⟨hi_p, hi_cmd, hi_coins, hi_exit, hi_len, hi_hopk, hi_opkId, hi_spkId, hi_kpkId,
    hi_spkPub, hi_spkSig, hi_kpkPub, hi_kpkSig,
    hs_p, hs_cmd, hs_inp, hs_coins, hs_exit⟩ := hpre
  constructor
  · refine ⟨hPub, ?_, ?_, modelRunWFN_clean38 hwf hA hB hnA hnB, ?_⟩
    · refine ⟨fun p hp => ?_, fun seed _ => ⟨rfl, fun ct hct => ?_⟩⟩
      · have hR := setupRandomsAtN_eq ks (withOpk := false) (by rw [hA, hB]; decide)
          hnA (by simpa using hnB)
        rw [hR] at hp
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [cleanGhost38Kg]
      · have hskLen := kyber1024KeyPair_snd_length seed
        have hdec := hreal.2.2.2.2.2.2 ⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩
          ⟨ct, hct⟩
        change interp kyberDecapsSymbol [(CryptoGames.MLKEM.kyber1024KeyPair seed).2, ct] =
          some (CryptoGames.MLKEM.kyber1024DecapsVec
            ⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ ⟨ct, hct⟩).toList at hdec
        rw [hdec, Option.getD_some]
        dsimp only [S, realOpaqueSem, realKemDecap]
        simp only [hct, ↓reduceIte]
        have hv1' : CryptoGames.MLKEM.toByteVec 3168 (CryptoGames.MLKEM.kyber1024KeyPair seed).2 =
            ⟨(CryptoGames.MLKEM.kyber1024KeyPair seed).2, hskLen⟩ :=
          Subtype.ext (toByteVec_toList_of_length hskLen)
        have hv2' : CryptoGames.MLKEM.toByteVec 1568 ct = ⟨ct, hct⟩ :=
          Subtype.ext (toByteVec_toList_of_length hct)
        rw [hv1', hv2']; rfl
    · refine ⟨fun v hv hvk ts n hn hmem => ?_, fun _ => Or.inr rfl,
        fun v hv hvk => ⟨fun _ _ _ _ _ _ _ => rfl, fun hwh => ?_⟩⟩
      · unfold visClean38 at hv; rw [hv0, hv1] at hv
        simp only [List.cons_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          kyberCoinEntries, List.mem_map, or_assoc] at hv
        rcases hv with rfl | rfl | ⟨j, _, rfl⟩ | rfl | rfl | rfl | rfl
        · cases hvk
        · simp only [rngEntry, List.mem_singleton] at hmem
          obtain ⟨rfl, rfl⟩ := randTerm_eq_inj hmem
          simpa [g, cleanGhost38Kg] using b0Bytes_len32
        · simp only [List.mem_singleton] at hmem
          obtain ⟨rfl, rfl⟩ := randTerm_eq_inj hmem
          simpa [g, cleanGhost38Kg] using compKyberE0_len32
        · simp only [rngEntry, List.mem_singleton] at hmem
          obtain ⟨rfl, rfl⟩ := randTerm_eq_inj hmem
          simpa [g, cleanGhost38Kg] using dhsBytes_len32
        · cases hvk
        · simp only [rngEntry, List.mem_singleton] at hmem
          obtain ⟨rfl, rfl⟩ := randTerm_eq_inj hmem
          simpa [g, cleanGhost38Kg] using cBBytes_len64
        · cases hvk
      · unfold visClean38 at hv; rw [hv0, hv1] at hv
        simp only [List.cons_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          kyberCoinEntries, List.mem_map, or_assoc] at hv
        rcases hv with rfl | rfl | ⟨j, _, rfl⟩ | rfl | rfl | rfl | rfl <;>
          (cases hvk <;> cases hwh)
    · have hgamma_sign : ∀ (sk nonce msg : DY.Bytes),
          gamma interp S g (DY.Signature.sign sk nonce msg) =
            realXeddsaSignSym (gamma interp S g sk) (gamma interp S g nonce)
              (gamma interp S g msg) := fun sk nonce msg => by
        unfold gamma; rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.gamma'_sign]; rfl
      have hgamma_kemPk16 : gamma interp S g (DY.PQKem.kemPk (randTerm 16 64)) = compKyberPk :=
        (gamma_swap16_eq h16 .kemPk_rand16).trans hPinsSwap.hkpk
      have hgamma_r5 : gamma interp S g (randTerm 5 32) = w.bobId := by
        rw [gamma_randTerm_nz interp S g (by decide)]
        simpa [g, cleanGhost38Kg, KeygenSetup.fresh] using hcompat.2.2.2.2.2.2.2.2.2.2.1
      have hgamma_r11 : gamma interp S g (randTerm 11 64) = keygenSpkNonce ks.coinsB := by
        rw [gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg, KeygenSetup.fresh]
      have hgamma_r17 : gamma interp S g (randTerm 17 64) = keygenLrKyberNonce ks.coinsB := by
        rw [gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg, KeygenSetup.fresh]
      have hgamma_dhPk10_fast :
          gamma interp S g (DY.DiffieHellman.dhPk (randTerm 10 32)) = pk10Fast :=
        (gamma_swap16_eq h16 (.dhPk (.rand 10 32 (by omega)))).trans
          hCoreSwap.2.2.2.2.2.2.2.2.2.1.1
      have hgamma_encEC :
          gamma interp S g (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) =
            ecKey (DY.Libsignal.Composed.Refinement.pubBytes interp w.spk) := by
        unfold encodeEC
        rw [gamma_concat, hgamma_dhPk10_fast,
          pubBytes_eq_x25519PubBytesFast hreal (hw.hspk ▸ hbSpk_len32), hw.hspk]
        have h05 : gamma interp S g (litByte DY.Libsignal.PQXDH.ecKeyType) = [0x05#8] := by
          change gamma interp S g (DY.Literal.literalToBytes _) = _
          rw [gamma_literalToBytes_eq]; decide
        rw [h05]; rfl
      have hgamma_encKEM :
          gamma interp S g (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) =
            kyberKey w.kyberPk := by
        unfold encodeKEM; rw [gamma_concat, hgamma_kemPk16, ← hw.hkyberPk]
        have h08 : gamma interp S g (litByte DY.Libsignal.PQXDH.kemKeyType) = [0x08#8] := by
          change gamma interp S g (DY.Literal.literalToBytes _) = _
          rw [gamma_literalToBytes_eq]; decide
        rw [h08]; rfl
      let vRecv0 : VisEntry :=
        { kind := .recv
          terms := [DY.DiffieHellman.dhPk (randTerm 10 32),
            DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
              (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
            DY.PQKem.kemPk (randTerm 16 64),
            DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
              (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))]
          layout := .bundle, anchor := none }
      let draws0 : List VisEntry :=
        rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
          [{ rngEntry (randTerm 36 32) with anchor := eventIdx isAliceDone tr₁ tr₂ }]
      have hrm0 : RunMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g tr₁
          step0Clean38 evInitKg (stepView step0Clean38 tr₁ false) none none := by
        refine ⟨rfl, by rw [hi_p]; rfl, by rw [hi_cmd]; trivial, hB.symm, hok0, ⟨[], hi_exit⟩,
          rfl, vRecv0, draws0, [], by rw [hv0, List.append_nil], ?_, ?_,
          by unfold OutputsMatchKeygen; rw [hi_exit, hi_cmd]; trivial, trivial, fun _ _ => trivial⟩
        · refine ⟨by unfold DY.Libsignal.Composed.Refinement.Keygen.inputKindKg; rw [hi_cmd],
            ⟨hi_len, by rw [hi_spkPub, pk10Val38_eq, hgamma_dhPk10_fast],
             by rw [hi_spkSig, hgamma_sign, hgamma_r5, hgamma_r11, hgamma_encEC, hBob.hspkSig],
             by rw [hi_kpkPub, hgamma_kemPk16],
             by rw [hi_kpkSig, hgamma_sign, hgamma_r5, hgamma_r17, hgamma_encKEM, hBob.hkpkSig]⟩,
            hi_hopk⟩
        · refine ⟨cliCoins0Pieces, cliCoins0Pieces_nonempty,
            by rw [cliCoins0Pieces_flatten, hi_coins], ?_⟩
          have h34 : gamma interp S g (randTerm 34 32) = b0Bytes := by
            rw [gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
          have h35 : gamma interp S g (randTerm 35 32) = compKyberE0 := by
            rw [gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
          have h36 : gamma interp S g (randTerm 36 32) = dhsBytes := by
            rw [gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
          have hForall2App : ∀ {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β},
              List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ → List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
            intro _ _ _ _ _ _ _ h1 h2
            induction h1 with
            | nil => exact h2
            | cons hx _ ih => exact .cons hx ih
          unfold cliCoins0Pieces; simp only [List.cons_append]
          refine .cons ⟨rfl, by simp [rngEntry, h34, cliCoins0_take32_eq]⟩ ?_
          refine hForall2App ?_ (.cons
            ⟨rfl, by simp [rngEntry, h36, cliCoins0_drop160_eq]⟩ .nil)
          unfold kyberCoinEntries
          rw [List.nil_append, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
          refine List.forall₂_same.mpr fun j hj => ?_
          obtain ⟨hl4, hhd⟩ := cliCoins0_kyberSlice j (List.mem_range.mp hj)
          exact ⟨rfl, hl4, randTerm 35 32, rfl, h35 ▸ compKyberE0_len32, h35.symm ▸ hhd⟩
      have hids0 : DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg none evInitKg =
          some (none, 1#32, 1#32) := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg
          DY.Libsignal.Composed.Refinement.Keygen.bundlePreKeyIdsKg
        rw [hi_cmd, hi_opkId, hi_spkId, hi_kpkId]
      have hbk0 : DY.Libsignal.Composed.Refinement.Keygen.nextBobBaseKeyKg ks none (.run evInitKg) =
          none := by
        unfold DY.Libsignal.Composed.Refinement.Keygen.nextBobBaseKeyKg
        dsimp only; rw [hi_exit, hi_cmd]; rfl
      have hrm1 : RunMatchesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g tr₂
          step1Clean38 evSendKg (stepView step1Clean38 tr₂ true) (some (none, 1#32, 1#32)) none := by
        have h43 : gamma interp S g (randTerm 43 32) = ptBytes := by
          rw [gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
        have h44 : gamma interp S g (randTerm 44 64) = cBBytes := by
          rw [gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
        obtain ⟨hγ_ek_sw, hγ_ct_sw⟩ := gamma_o_ek_ct_real hreal hPinsSwap
        have hγ_ek : gamma interp S g (canonicalOut tr₁).ek = pkEkVal38 := by
          rw [gamma_swap16_eq h16 hnb.ek, hγ_ek_sw, pkEkVal38_eq]
        have hγ_ct : gamma interp S g (canonicalOut tr₁).ct = compKyberCt0 := by
          rw [gamma_swap16_eq h16 hnb.ct, hγ_ct_sw]
        have hγ_out : gamma interp S g (encOut tr₂ (canonicalStA tr₁) 64 45) = encOutVal38 := by
          have h45 : (45 : Nat) = tr₂.length + 2 := by dsimp only [tr₂, tr₁]; omega
          rw [h45, gamma_swap16_eq h16 hnb.out,
            hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1,
            encOutVal38_eq]
        have hpubA := pubBytes_keygenIkSec_eq_pk0Val38 hreal hcompat hw
        let vPt1 : VisEntry := ⟨.pt, [randTerm 43 32], .single, none⟩
        let vSend1 : VisEntry :=
          ⟨.send, [(canonicalOut tr₁).ek, (canonicalOut tr₁).ct,
            encOut tr₂ (canonicalStA tr₁) 64 45], .preKeySend, none⟩
        refine ⟨rfl, by rw [hs_p]; rfl, by rw [hs_cmd]; trivial, trivial, hok1, ⟨_, hs_exit⟩,
          by unfold runWrappedKg; rw [hs_cmd, hs_exit]; rfl,
          vPt1, [rngEntry (randTerm 44 64)], [vSend1], by rw [hv1]; rfl,
          ⟨by unfold DY.Libsignal.Composed.Refinement.Keygen.inputKindKg; rw [hs_cmd],
           by simp [vPt1, h43, hs_inp]⟩,
          ?_, ?_, trivial, fun _ _ => trivial⟩
        · refine ⟨[cBBytes], fun p hp => ?_, by simp [hs_coins],
            .cons ⟨rfl, by simp [rngEntry, h44]⟩ .nil⟩
          rw [List.mem_singleton] at hp; subst hp
          intro hnil; have := cBBytes_len64; rw [hnil] at this; cases this
        · unfold OutputsMatchKeygen; rw [hs_exit, hs_cmd]
          exact ⟨_, rfl, rfl, none, 1#32, 1#32, rfl, by rw [hpubA, hγ_ek, hγ_ct, hγ_out]⟩
      have hvis_nil : stepView step0Clean38 tr₁ false ++ (stepView step1Clean38 tr₂ true ++ []) =
          visClean38 tr₁ := by simp [visClean38, tr₂]
      unfold MatchesEventsKeygen; rw [← hvis_nil]
      change MatchesEventsAtKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks S g none none
        tr₁ ([] ++ step0Clean38 :: ([] ++ step1Clean38 :: [])) [.run evInitKg, .run evSendKg]
        (stepView step0Clean38 tr₁ false ++ (stepView step1Clean38 tr₂ true ++ []))
      refine MatchesEventsAtKeygen.run1 (fun _ h => nomatch h) hrm0 ?_
      rw [hids0, hbk0]
      exact MatchesEventsAtKeygen.run1 (fun _ h => nomatch h) hrm1
        (MatchesEventsAtKeygen.nil (fun _ h => nomatch h))
  · rintro ⟨evs₁, ev, evs₂, _, _, _, _, out, heq, _, ⟨peer, hcmd⟩, _, _, _⟩
    have hmem : CliEventKg.run ev ∈ [CliEventKg.run evInitKg, .run evSendKg] := by
      rw [heq]; simp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> (injection h with h'; subst h')
    · rw [hi_cmd] at hcmd; cases hcmd
    · rw [hs_cmd] at hcmd; cases hcmd

/-! ## 4. Call-2 Collision Refutation & Turnkey 3-Call `SpecHalf` Lifts -/

/-- Single-pass combined `noCandCollisionHsBool` + `extraLeavesDisjointBool` checker over
`buildDagAndAnchor38Fast` (`< 0.2s` in `decide +kernel`). -/
@[expose] def checkNoCollision38Kg (extraCs : List CandEntry) (ks : KeygenSetup) : Bool :=
  let p := buildDagAndAnchor38Fast
  noCandCollisionHsBool (p.1 ++ extraCs) p.1 p.2 &&
    extraLeavesDisjointBool (p.1 ++ extraCs) p.2 (extraSetupLeavesKg ks)

private theorem extraLeavesDisjointBool_dup_left {cs extraCs : List CandEntry}
    {anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (h : extraLeavesDisjointBool (cs ++ extraCs) anchorSfxs extraLeaves = true) :
    extraLeavesDisjointBool (cs ++ (cs ++ extraCs)) anchorSfxs extraLeaves = true := by
  unfold extraLeavesDisjointBool at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨⟨⟨⟨fun e he c hc => ?_, h2⟩, h3⟩, h4⟩, fun c hc => ?_⟩
  · exact (List.mem_append.mp hc).elim (fun h' => h1 e he c (List.mem_append_left _ h')) (h1 e he c)
  · exact (List.mem_append.mp hc).elim (fun h' => h5 c (List.mem_append_left _ h')) (h5 c)

private theorem checkNoCollision38Kg_elim {extraCs : List CandEntry} {ks : KeygenSetup}
    (h : checkNoCollision38Kg extraCs ks = true) :
    noCandCollisionHsBool (allDagCands38 ++ extraCs) allDagCands38 anchorSfxs38 = true ∧
    extraLeavesDisjointBool (allDagCands38 ++ (allDagCands38 ++ extraCs))
      anchorSfxs38 (extraSetupLeavesKg ks) = true := by
  unfold checkNoCollision38Kg at h
  rw [buildDagAndAnchor38Fast_eq] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, extraLeavesDisjointBool_dup_left h.2⟩

private theorem spqrRecv_initB2A_mem_salts {pqr pqRatchet : DY.Bytes} {idx : UInt32}
    (hidx : idx = 0 ∨ idx = 1) :
    ∀ k ∈ ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit pqr DY.Libsignal.TripleRatchet.spqrB2A)
        pqRatchet idx).map (·.2)).toList,
      k ∈ [DY.Spqr.zeroKey,
           DY.Spqr.spqrChainKey pqr DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1)] := by
  intro k hk
  unfold DY.Spqr.spqrRecv at hk
  cases hempty : DY.Spqr.spqrEmptyMsg pqRatchet with
  | true => simp [hempty] at hk
  | false =>
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hk
    have hv : (DY.Spqr.spqrInit pqr DY.Libsignal.TripleRatchet.spqrB2A).view?
        DY.Spqr.InitState.SubF = some ⟨pqr, DY.Libsignal.TripleRatchet.spqrB2A⟩ :=
      DY.BytesView.view_pack _
    have hdir : DY.Spqr.spqrParamsDir? DY.Libsignal.TripleRatchet.spqrB2A = some .b2a := by
      dsimp only [DY.Spqr.spqrParamsDir?, DY.Libsignal.TripleRatchet.spqrB2A,
        DY.Spqr.encodeSpqrDirectionParams, DY.Literal.bytesToLiteral,
        DY.Literal.CanMkLiteral.bytesToLiteral, DY.Literal.literalToBytes,
        DY.Literal.CanMkLiteral.literalToBytes]
      rw [DY.BytesView.view_pack]; rfl
    rw [hv] at hk; dsimp only at hk; rw [hdir] at hk
    rcases hidx with rfl | rfl
    · simp only [↓reduceIte, Option.map_some, Option.toList_some, List.mem_singleton] at hk
      subst hk; exact List.mem_cons_self
    · simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte, DY.Spqr.Direction.flip,
        Option.map_some, Option.toList_some, List.mem_singleton] at hk
      subst hk; exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **One-Shot Call-2 Collision Refutation on the Clean 2-Step `keygen` Prefix:**
Refutes `BobSessionStartCollidesOrImplicitRejectsOnKeygen` for any representation `x = ⟨o.ek, o.ct,
xMsg⟩` whose parsed `TRSignalMsg` shares `encWire`, `encCiphertext`, `ratchetKey = dhPk stA.dhs`,
`counter = 0`, `version = messageVersion`, and whose `xMsg` memo under `swap16` is covered by
`allDagCands38 ++ extraCs`. -/
theorem not_bobStartCollidesKeygen_clean38_of_encWire
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {p : PreKeyFields}
    {xMsg : DY.Bytes} {msg : TRSignalMsg} {extraCs : List CandEntry}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w)
    (hBob : ExtractedBobPub interp ks w)
    (hopk : p.preKeyId = none) (hkid : p.kyberPreKeyId = some 1#32)
    (hspqrIdx : preKeySpqrIndex p = 0 ∨ preKeySpqrIndex p = 1)
    (hparse : parseTrSignalMsg xMsg = some msg)
    (hrk : msg.ratchetKey = DY.DiffieHellman.dhPk (canonicalStA (setupTraceN ks)).dhs)
    (hctr : msg.counter = 0)
    (hwire : msg.wire = encWire (step0Clean38.next (setupTraceN ks))
      (canonicalStA (setupTraceN ks)) 64 45)
    (hcip : msg.ciphertext = encCiphertext (step0Clean38.next (setupTraceN ks))
      (canonicalStA (setupTraceN ks)) 64 45)
    (hNB_xMsg : NoBareRand16 interp ks (cleanGhost38Kg ks) xMsg)
    (hCov_xMsg : ListCovers [randTerm (step0Clean38.next (setupTraceN ks)).length 32]
      (shapeFn38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
        (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64)
      (allDagCands38 ++ extraCs)
      (gamma' interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks)) xMsg).memo)
    (hcheck : checkNoCollision38Kg extraCs ks = true) :
    let tr₁ := setupTraceN ks
    let x : PreKeyRepKg := ⟨(canonicalOut tr₁).ek, (canonicalOut tr₁).ct, xMsg⟩
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp) (cleanGhost38Kg ks) (runTraceN ks ssClean38) (visClean38 tr₁)
        (honestSaltsOfKeygen ks ssClean38) p x := by
  intro tr₁ x
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg ks
  let S := realOpaqueSem interp
  let Ssw := swap16Sem interp ks
  let gsw := swap16Ghost g
  have hA := hcompat.1
  have hB := hcompat.2.1
  have hnA := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB := by simp [g, cleanGhost38Kg, KeygenSetup.fresh]
  have h16_in : (16, 64, keygenLrKyberSeed ks.coinsB) ∈ extraSetupLeavesKg ks := by
    simp [extraSetupLeavesKg, hnB]
  have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat hw hBob
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp ks
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  have hnb := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hnb_roots, hnb_anc⟩ :=
    noBareRand16_trStateProxyRoots_clean38 (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  obtain ⟨hb_nc, hextra⟩ := checkNoCollision38Kg_elim hcheck
  have hsalts_eq := honestSaltsOfKeygen_clean38 hA hB hnA hnB
  have hNoMemo : ∀ (newTerms : List DY.Bytes),
      (∀ t ∈ newTerms, NoBareRand16 interp ks g t) →
      (∀ t ∈ newTerms, ListCovers [randTerm tr₂.length 32]
        (shapeFn38 interp Ssw gsw tr₁ tr₂ 64) (allDagCands38 ++ extraCs)
        (gamma' interp Ssw gsw t).memo) →
      ¬ MemoCollisionOnKeygen interp ks S g (fun u => u.AttackerKnows (runTraceN ks ssClean38))
          (runTraceN ks ssClean38) (visClean38 tr₁) newTerms [] := by
    intro newTerms hNB_new hCov_new
    have hv0 := stepView_step0Clean38 hA hB hnA hnB
    have hv1 := stepView_step1Clean38 hA hB hnA hnB
    have hstep0_filt : ∀ k, k ≠ .recv → k ≠ .rng →
        (stepView step0Clean38 tr₁ false).filter (·.kind == k) = [] := by
      intro k hk1 hk2
      rw [hv0, List.filter_eq_nil_iff]; intro v hv
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
        kyberCoinEntries, List.mem_map] at hv
      rcases hv with rfl | (rfl | ⟨j, _, rfl⟩) | rfl
      · simp [Ne.symm hk1]
      · simp [rngEntry, Ne.symm hk2]
      · simp [Ne.symm hk2]
      · simp [rngEntry, Ne.symm hk2]
    have hsends_eq : ((visClean38 tr₁).filter (·.kind == .send)).flatMap (·.terms) =
        [o.ek, o.ct, encOut tr₂ stA 64 45] := by
      unfold visClean38
      rw [List.filter_append, hstep0_filt .send (by decide) (by decide), List.nil_append, hv1]
      rfl
    have hpts_eq : plaintextTermsKg (visClean38 tr₁) = [randTerm tr₂.length 32] := by
      unfold plaintextTermsKg visClean38
      rw [List.filter_append, hstep0_filt .pt (by decide) (by decide), List.nil_append, hv1, hlen2]
      rfl
    have hProxyAll := listCovers_proxyRoots38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
    have hProxySub : ListCovers ([randTerm tr₂.length 32] ++ [])
        (shapeFn38 interp Ssw gsw tr₁ tr₂ 64) allDagCands38
        (([o.ek, o.ct, encOut tr₂ stA 64 45] ++
          ([⟨"alice", stA⟩, ⟨"alice", encSt tr₂ stA 64⟩] :
            List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
          [randTerm tr₂.length 32]).flatMap fun t => (gamma' interp Ssw gsw t).memo) := by
      intro entry hentry
      obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.mp hentry
      refine hProxyAll entry (List.mem_flatMap.mpr ⟨t, ?_, hmt⟩)
      rcases List.mem_append.mp ht with ht12 | ht3
      · rcases List.mem_append.mp ht12 with ht1 | ht2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht1
          rcases ht1 with rfl | rfl | rfl
          · dsimp only [proxyRoots38, o, tr₁]; simp
          · dsimp only [proxyRoots38, o, tr₁]; simp
          · rw [h45]; dsimp only [proxyRoots38, stA, tr₁, tr₂]; simp
        · obtain ⟨ls, hls, hpls⟩ := List.mem_flatMap.mp ht2
          exact trStateProxyRoots_sub_proxyRoots38 tr₁ tr₂ 64 hls t hpls
      · rw [List.mem_singleton] at ht3; subst ht3; dsimp only [proxyRoots38, tr₁, tr₂]; simp
    refine not_memoCollisionOnKeygen_of_candHsBool_swap16 (newPts := [])
      h16 h16_in (storedStatesN_clean38 hA hB hnA hnB) hsends_eq hpts_eq
      hNB_new (by simpa using listCovers_flatMap_of_forall hCov_new)
      (fun t ht => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact hnb.ek
        · exact hnb.ct
        · rw [h45]; exact hnb.out)
      (fun t ht => by rw [List.mem_singleton] at ht; subst ht; exact hnb.pt)
      hnb_roots hnb_anc ?_ hProxySub
      (anchors_mem_anchorSfxs38 hc hreal hSpqrSwap hPinsSwap) hb_nc hextra
    intro i ls hget
    rcases pqxdhState_clean38_cases hA hB hnA hnB i ls hget with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨.rand 0 32 (by omega), fun _ h =>
        hProxyAll _ (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, h⟩)⟩
    · exact Or.inl ⟨.rand 5 32 (by omega), fun _ h =>
        hProxyAll _ (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, h⟩)⟩
    · exact Or.inl ⟨.rand 10 32 (by omega), fun _ h =>
        hProxyAll _ (List.mem_flatMap.mpr ⟨_, by dsimp only [proxyRoots38]; simp, h⟩)⟩
    · exact Or.inr ⟨Or.inr rfl, 16, 64, by decide, rfl, h16 ▸ h16_in⟩
    · exact Or.inr ⟨Or.inl rfl, 22, 32, by decide, rfl, by
        simp [g, cleanGhost38Kg, KeygenSetup.fresh, extraSetupLeavesKg, hnB]⟩
    · exact Or.inr ⟨Or.inl rfl, 28, 64, by decide, rfl, by
        simp [g, cleanGhost38Kg, KeygenSetup.fresh, extraSetupLeavesKg, hnB]⟩
  rintro (hkm | hbody)
  · have hge0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 := by
      rw [hlen1, gamma_randTerm_nz interp S g (by decide)]; simp [g, cleanGhost38Kg]
    exact not_kyberMismatchOnKeygen_compKyberRow0 hreal hkid rfl
      (hBob.hkemPk.trans hw.hkyberPk) (hBob.hkyberSk.trans hw.hkyberSk) hge0 hkm
  · dsimp only [x] at hbody; rw [hparse] at hbody; dsimp only at hbody
    unfold bobTrialsKeygen at hbody; rw [hopk, hkid] at hbody
    have hpqsk1 : bobPqskTerm? ks 1#32 = some (randTerm 16 64) := by unfold bobPqskTerm?; simp
    dsimp only [Option.bind] at hbody; rw [hpqsk1] at hbody; dsimp only at hbody
    have hsub : allDagCands38 ⊆ allDagCands38 ++ extraCs := List.subset_append_left _ _
    have hCov_ek := listCovers_mono hsub hCoreSwap.2.2.2.2.2.2.2.2.2.2.1.2
    have hCov_ct := listCovers_mono hsub hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.1.2
    split_ifs at hbody with hguard
    · rcases hbody with hmemo | hmac
      · simp only [List.flatMap_nil, List.append_nil] at hmemo
        refine hNoMemo [o.ek, o.ct, xMsg] ?_ ?_ hmemo <;>
          (intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht;
           rcases ht with rfl | rfl | rfl)
        exacts [hnb.ek, hnb.ct, hNB_xMsg, hCov_ek, hCov_ct, hCov_xMsg]
      · rcases hmac with ⟨_, hc, _⟩ | ⟨_, hc, _⟩ <;> cases hc
    · have hss_eq : (DY.Libsignal.PQXDH.errToOption
          (DY.PQKem.kemDecap (randTerm 16 64) o.ct)).getD
          (DY.PQKem.kemRejKey (randTerm 16 64) o.ct) =
          (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2 := by
        change (DY.Libsignal.PQXDH.errToOption
          (DY.PQKem.kemDecap (randTerm 16 64)
            (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).1)).getD _ = _
        rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.kemDecap_kemEncap]; rfl
      have hkeys_eq : pqxdhKdf (pqxdhIkm
            (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
            (agree o.ek (randTerm 5 32)) (agree o.ek (randTerm 10 32))
            (Option.map (agree o.ek) none)
            ((DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (randTerm 16 64) o.ct)).getD
              (DY.PQKem.kemRejKey (randTerm 16 64) o.ct))) = o.keys := by
        rw [hss_eq]
        change pqxdhKdf (pqxdhIkm
          (agree (DY.DiffieHellman.dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) (randTerm 5 32))
          (agree (DY.DiffieHellman.dhPk (randTerm tr₁.length 32)) (randTerm 10 32))
          none _) = _
        rw [agree_dhPk_comm (randTerm 0 32) (randTerm 10 32),
          agree_dhPk_comm (randTerm tr₁.length 32) (randTerm 5 32),
          agree_dhPk_comm (randTerm tr₁.length 32) (randTerm 10 32)]
        rfl
      have hck_eq : (createChain o.keys.rk msg.ratchetKey (randTerm 10 32)).2 = stA.cks := by
        rw [hrk, Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]; rfl
      have hcons : consumeMessageKey
          { ratchetKey := msg.ratchetKey, chainKey := stA.cks, index := 0, rIdx := 2 } msg.counter =
          some ((kdfCk stA.cks).2,
            { ratchetKey := msg.ratchetKey, chainKey := (kdfCk stA.cks).1, index := 1, rIdx := 2 }) := by
        rw [hctr]; rfl
      have hskip : DY.Libsignal.TripleRatchet.skippedSeeds
          { ratchetKey := msg.ratchetKey, chainKey := stA.cks, index := 0, rIdx := 2 }
          msg.counter = [] := by rw [hctr]; rfl
      rw [hkeys_eq, hck_eq, hcons, hskip] at hbody; dsimp only at hbody
      rcases hbody with hmemo | hmac
      · rw [hsalts_eq] at hmemo
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trialTermsKg,
          List.cons_append, List.nil_append] at hmemo
        have hwire' : msg.wire = encWire tr₂ stA 64 (tr₂.length + 2) := h45 ▸ hwire
        have hcip' : msg.ciphertext = encCiphertext tr₂ stA 64 (tr₂.length + 2) := h45 ▸ hcip
        have hdec_z : DY.SymEnc.symDec
            (trMsgKeys DY.Spqr.zeroKey (kdfCk stA.cks).2).cipherKey
            (trMsgKeys DY.Spqr.zeroKey (kdfCk stA.cks).2).iv msg.ciphertext = none :=
          hcip' ▸ symDec_zeroKey_encCiphertext_eq_none tr₁ tr₂ "bob" o 64
        have hdec_a : DY.SymEnc.symDec
            (trMsgKeys (DY.Spqr.spqrChainKey o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
              (DY.Spqr.spqrIdx 1)) (kdfCk stA.cks).2).cipherKey
            (trMsgKeys (DY.Spqr.spqrChainKey o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
              (DY.Spqr.spqrIdx 1)) (kdfCk stA.cks).2).iv msg.ciphertext =
            some (randTerm tr₂.length 32) := by
          rw [hcip']; unfold encCiphertext encMsgKeys; dsimp only [stA, canonicalStA]
          rw [encSalt_iniAliceStartState_eq_spqrChainKey]; exact DY.SymEnc.symDec_symEnc _ _ _
        have hEncSaltEq : DY.Spqr.spqrChainKey o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
            (DY.Spqr.spqrIdx 1) = encSalt tr₂ stA 64 (tr₂.length + 2) :=
          (encSalt_iniAliceStartState_eq_spqrChainKey tr₁ tr₂ "bob" o 64).symm
        let seed := (kdfCk stA.cks).2
        let akeys := encMsgKeys tr₂ stA 64 (tr₂.length + 2)
        let zkeys := trMsgKeys DY.Spqr.zeroKey seed
        have ha_eq : trMsgKeys (DY.Spqr.spqrChainKey o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
            (DY.Spqr.spqrIdx 1)) seed = akeys := by
          dsimp only [akeys, encMsgKeys, seed]; rw [hEncSaltEq]
        have hmyIk : serializedIk (DY.DiffieHellman.dhPk (randTerm 0 32)) = stA.myIk := rfl
        have hpeerIk : serializedIk (DY.DiffieHellman.dhPk (randTerm 5 32)) = stA.peerIk := rfl
        have hmac_a_eq : computeMac akeys.macKey stA.myIk stA.peerIk
            (encWire tr₂ stA 64 (tr₂.length + 2)) =
            encMac tr₂ stA 64 (tr₂.length + 2) := rfl
        have hcks1_eq : (kdfCk stA.cks).1 = (encSt tr₂ stA 64).cks := rfl
        rw [hdec_z, hdec_a, hwire', hmyIk, hpeerIk] at hmemo
        simp only [Option.toList_none, Option.toList_some, List.nil_append] at hmemo
        rw [ha_eq, hmac_a_eq, hcks1_eq] at hmemo
        obtain ⟨hNB_zkCk, hNB_zkMk, hNB_zkIv⟩ := noBareRand16_trMsgKeys (.lit _) hnb.seed0
        have hNB_zMac := noBareRand16_computeMac hNB_zkMk hnb.myIk hnb.peerIk hnb.wire
        refine hNoMemo _ ?_ ?_ hmemo
        · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl
          exacts [hnb.ek, hnb.ct, hNB_xMsg, hnb.rk0, hnb.ck0, hnb.pqr0, hnb.cks0, hnb.cks1,
            hNB_zkCk, hNB_zkMk, hNB_zkIv, hNB_zMac, hnb.akCk, hnb.akMk, hnb.akIv, hnb.mac, hnb.pt]
        · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | hrest
          · exact hCov_ek
          · exact hCov_ct
          · exact hCov_xMsg
          · refine listCovers_mono hsub
              (listCovers_bobTerms14 (newPts := []) hc hreal hSpqrSwap hPinsSwap ?_)
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl <;> simp [o, stA, akeys, tr₁, tr₂]
      · refine not_macTagForgeryOrCollisionKg_of_singleton_ownSalts_sub (fun k hk => ?_) hmac
        rw [hsalts_eq]; exact spqrRecv_initB2A_mem_salts hspqrIdx k hk

private theorem list_eq_three_splits_kg {α : Type} {a b c x : α} {xs ys : List α}
    (h : [a, b, c] = xs ++ x :: ys) :
    (xs = [] ∧ x = a ∧ ys = [b, c]) ∨
    (xs = [a] ∧ x = b ∧ ys = [c]) ∨
    (xs = [a, b] ∧ x = c ∧ ys = []) := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · simp at h

/-- **General 3-Call PreKey `SpecHalf` Lift (`specHalfKeygen_of_preKey3Call`):**
Lifts any legacy 3-call `SpecHalf` proof to `cliCompShapeKeygen`. -/
theorem specHalfKeygen_of_preKey3Call {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {evInitKg evSendKg evRecvKg : RunEvent} {evs0 : List CliEvent} {p : PreKeyFields}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w)
    (hevs : checkEventsCompat ks w [.run evInitKg, .run evSendKg, .run evRecvKg] evs0 = true)
    (hpre : CleanPrefix38EventsKg ks w evInitKg evSendKg)
    (hRecvCmd : evRecvKg.cmd = .recv ⟨aliceUuid, 1⟩)
    (hRecvHead : evRecvKg.input.head? ≠ some wireWhisperTag)
    (hp : parsePreKeyWire evRecvKg.input = some p)
    (hlegacy : cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0)
    (hCall2 : ∀ (interp : ExternInterpretation),
      ExternContractsHoldKeygen interp →
      RealPrimsMatchKg interp →
      ExtractedBobPub interp ks w →
      RealCoins38 interp (swap16Sem interp ks) (swap16Ghost (cleanGhost38Kg ks))
        (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) 64 →
      ∃ x ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) (cleanGhost38Kg ks)
          (runTraceN ks ssClean38) evRecvKg.input,
        ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
            ks (realOpaqueSem interp) (cleanGhost38Kg ks) (runTraceN ks ssClean38)
            (visClean38 (setupTraceN ks)) (honestSaltsOfKeygen ks ssClean38) p x) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf)
      [.run evInitKg, .run evSendKg, .run evRecvKg] := by
  intro interp r hfit
  dsimp only [cliCompShapeKeygen] at interp r hfit
  obtain ⟨hwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hdirA hdirB hexpOrCol; subst hks
  have hcompat' : KeygenCompatLegacy ks' w kb.rawDirA kb.rawDirB := by
    rw [hdirA, hdirB]; exact hcompat
  have hnA := hcompat'.2.2.2.2.1
  have hnB : ks'.nB = 0 := by rw [hcompat'.2.2.2.2.2.1, hw.hopk]; rfl
  rcases hexpOrCol with ⟨gN, ssN, visN, hexp⟩ | hcol
  · refine not_explainsKeygen_of_legacy hc hreal hcompat' hevs ?_ gN ssN visN hexp
    intro interp' r0 S g0 ss0 vis0 hpinned hspqr hexp0
    exact (hlegacy (interp', realCliHooks) r0 hpinned).2 S hspqr (Or.inl ⟨g0, ss0, vis0, hexp0⟩)
  · rcases hcol with ⟨evs₁, ev, evs₂, gN, ssN, visN, heq, hexp, hnext⟩
    rcases list_eq_three_splits_kg heq with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst ev
      exact not_nextEventCollidesKeygen_init hpre.2.1 hnext
    · injection hev with hev'; subst ev
      have hnoSR : BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift.checkNoExit0SendRecv
          [CliEventKg.run evInitKg] = true := by
        unfold BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift.checkNoExit0SendRecv
        rw [hpre.2.1]; rfl
      have hpt : evSendKg.input.length < 32 := by
        rw [hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact ptBytes_lt32
      exact not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hwf hnA (Or.inl hnB)
        hnoSR hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpt hexp hnext
    · injection hev with hev'; subst ev
      have hPub := hexp.1
      have hBob := extractBobPub_of_partyPublicMatches hc hcompat' hPub.2
      have hPinsSwap := realCoins38_swap16_clean38 hc hreal hcompat' hw hBob
      obtain ⟨hCleanExp, hCleanNoRC⟩ := cleanPrefix38Kg_explains hc hreal hwf hPub hcompat' hw hpre
      obtain ⟨x, hx_mem, hx_nobsc⟩ := hCall2 interp hc hreal hBob hPinsSwap
      have hbobBk : activeBobBaseKeyKg ks' [.run evInitKg, .run evSendKg] = none := by
        unfold activeBobBaseKeyKg DY.Libsignal.Composed.Refinement.Keygen.nextBobBaseKeyKg
        simp only [List.foldl_cons, List.foldl_nil]
        rw [hpre.2.2.2.1, hpre.2.1,
          hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        rfl
      have hnext' : NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks' kb
          (realOpaqueSem interp) gN ssN visN [.run evInitKg, .run evSendKg] evRecvKg := hnext
      unfold NextEventCollidesKeygen at hnext'; dsimp only at hnext'
      rw [hRecvCmd, hbobBk] at hnext'
      obtain ⟨_, hcases⟩ := hnext'
      rcases hinp : evRecvKg.input with _ | ⟨tag, body⟩
      · rw [hinp] at hp; cases hp
      · rw [hinp] at hcases hRecvHead hp
        rcases hcases with ⟨htag, _⟩ | ⟨p', hp', hbranch⟩
        · exact hRecvHead (by simp [htag])
        · rw [hp] at hp'; injection hp' with hp_eq; subst hp_eq
          rcases hbranch with ⟨hact, _⟩ | ⟨_, _, _, hall⟩
          · cases hact.1
          · exact hx_nobsc (hall (cleanGhost38Kg ks') ssClean38 (visClean38 (setupTraceN ks'))
              hCleanExp hCleanNoRC x (hinp ▸ hx_mem))

/-! ### Forged-MAC 3-Call Turnkey Lift (Pilot `VerifyMacSkip` & Siblings) -/

/-- The 2 extra candidate entries for a forged-MAC representation `concat encWire (litOf macBytes)`. -/
@[expose] def forgedMacExtraCs (macBytes : HwBytes) : List CandEntry :=
  [ { shapeTag := 0, ai := false, isPt := false, bytes := macBytes }
  , { shapeTag := 0, ai := false, isPt := false, bytes := sentWireInnerBytes ++ macBytes } ]

/-- Zero-crypto computable checker verifying that `evRecvKg` is a version-4 `PreKeySignalMessage`
with `spkId = 1, kpkId = 1, opkId = none`, honest `ek`/`ct`/`inner` matching `sentWireFast`,
`p.message = sentWireInnerBytes ++ macBytes` (`macBytes.length = 8`), and `preKeySpqrIndex ∈ {0, 1}`. -/
@[expose] def checkForgedMacRecv38Kg (evRecvKg : RunEvent) (macBytes : HwBytes) : Bool :=
  cmdEq evRecvKg.cmd (.recv ⟨aliceUuid, 1⟩) &&
  (macBytes.length == 8) &&
  (evRecvKg.input.head? != some wireWhisperTag) &&
  match parsePreKeyWire evRecvKg.input,
      parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with
  | some p, some q₀ =>
    (p.version == 4) &&
    (p.signedPreKeyId == 1#32) &&
    (p.kyberPreKeyId == some 1#32) &&
    (p.preKeyId == none) &&
    (p.identityKey.take 33 == ecKey pk0Val38) &&
    (p.baseKey.take 33 == ecKey pkEkVal38) &&
    (p.kyberCiphertext == some (kyberKey compKyberCt0)) &&
    (p.inner.ciphertext == q₀.inner.ciphertext) &&
    (p.inner.senderRatchetKey == q₀.inner.senderRatchetKey) &&
    (p.inner.counter == q₀.inner.counter) &&
    (p.inner.messageVersion == q₀.inner.messageVersion) &&
    (p.inner.pqRatchet == q₀.inner.pqRatchet) &&
    (p.message == sentWireInnerBytes ++ macBytes) &&
    ((preKeySpqrIndex p == 0) || (preKeySpqrIndex p == 1))
  | _, _ => false

private theorem spqrHeadedKg_litOf (bs : HwBytes) : spqrHeadedKg (litOf bs) = false := by
  unfold spqrHeadedKg litOf
  simp (disch := decide) only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none,
    Option.isSome_none, Bool.or_self]

/-- **Turnkey Forged-MAC 3-Call `SpecHalf` Lift:** directly lifts any legacy forged-MAC 3-call
`SpecHalf` proof to `cliCompShapeKeygen`. -/
theorem specHalfKeygen_of_preKey3Call_forgedMac {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {evInitKg evSendKg evRecvKg : RunEvent} {evs0 : List CliEvent} {macBytes : HwBytes}
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) (hw : SameSetupAsHB w)
    (hevs : checkEventsCompat ks w [.run evInitKg, .run evSendKg, .run evRecvKg] evs0 = true)
    (hpre : checkCleanPrefix38EventsKg ks w evInitKg evSendKg = true)
    (hrecv : checkForgedMacRecv38Kg evRecvKg macBytes = true)
    (hcol : checkNoCollision38Kg (forgedMacExtraCs macBytes) ks = true)
    (hlegacy : cliCompShapeRealSpec.SpecHalf (CliSetupMatchesRealPinned w) evs0) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks rawDirA rawDirB elf)
      [.run evInitKg, .run evSendKg, .run evRecvKg] := by
  unfold checkForgedMacRecv38Kg at hrecv
  simp only [Bool.and_eq_true, cmdEq_eq_true_iff, beq_iff_eq, bne_iff_ne] at hrecv
  obtain ⟨⟨⟨hRecvCmd, hMacLen⟩, hRecvHead⟩, hmatch⟩ := hrecv
  rcases hp : parsePreKeyWire evRecvKg.input with _ | p
  · rw [hp] at hmatch; cases hmatch
  rcases hq₀ : parsePreKeyWire Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.sentWireFast with _ | q₀
  · rw [hp, hq₀] at hmatch; cases hmatch
  rw [hp, hq₀] at hmatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hmatch
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hver, hspkId⟩, hkpkId⟩, hopk⟩, hik⟩, hbk⟩, hkc⟩, hct_i⟩, hrk_i⟩, hcnt_i⟩,
    hver_i⟩, hpq_i⟩, hpm⟩, hspqrIdx⟩ := hmatch
  obtain ⟨hq_ct, hq_rk, hq_cnt, hq_ver, hq_pq⟩ := sentWireFast_inner_eq hq₀
  refine specHalfKeygen_of_preKey3Call hcompat hw hevs (cleanPrefix38EventsKg_of_check hpre)
    hRecvCmd hRecvHead hp hlegacy ?_
  intro interp hc hreal hBob hPinsSwap
  let tr₁ := setupTraceN ks
  let tr₂ := step0Clean38.next tr₁
  let o := canonicalOut tr₁
  let stA := canonicalStA tr₁
  let g := cleanGhost38Kg ks
  let S := realOpaqueSem interp
  let Ssw := swap16Sem interp ks
  let gsw := swap16Ghost g
  have hA := hcompat.1
  have hB := hcompat.2.1
  have hnA := hcompat.2.2.2.2.1
  have hnB : ks.nB = 0 := by rw [hcompat.2.2.2.2.2.1, hw.hopk]; rfl
  have hlen2 : tr₂.length = 43 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have h45 : (45 : Nat) = tr₂.length + 2 := by omega
  have h16 : g.σ 16 64 = keygenLrKyberSeed ks.coinsB := by simp [g, cleanGhost38Kg, KeygenSetup.fresh]
  have hnb := noBareRand16_clean38_core (interp := interp) (ks := ks) (g := g) hA hB hnA hnB
  have hSpqrSwap := realSpqrSemantics_swap16Sem interp ks
  have hCoreSwap := inDag_core38 (newPts := []) hc hreal hSpqrSwap hPinsSwap
  let xMsg := DY.Concat.concat (encWire tr₂ stA 64 45) (litOf macBytes)
  let msg : TRSignalMsg :=
    { wire := encWire tr₂ stA 64 45, mac := litOf macBytes, version := messageVersion
      ratchetKey := DY.DiffieHellman.dhPk stA.dhs, counter := 0
      ciphertext := encCiphertext tr₂ stA 64 45, pqRatchet := encPqMsg tr₂ stA 64 }
  have hparse_xMsg : parseTrSignalMsg xMsg = some msg := by
    have hl : xMsg.length - DY.Trunc.trunc8Length = (encWire tr₂ stA 64 45).length := by
      dsimp only [xMsg]
      rw [DY.Concat.length_concat, Symbolic.Swarm.CREF.TR.RecvRep.length_litOf,
        hMacLen, trunc8Length_eq_8, Nat.add_sub_cancel]
    simp only [parseTrSignalMsg, xMsg, hl, DY.Concat.split_concat]
    simp only [encWire, trHonestWireMsg, bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]
    rfl
  have hNB_wire : NoBareRand16 interp ks g (encWire tr₂ stA 64 45) := h45 ▸ hnb.wire
  have hNB_xMsg : NoBareRand16 interp ks g xMsg := .concat hNB_wire (noBareRand16_litOf macBytes)
  have hsub : allDagCands38 ⊆ allDagCands38 ++ forgedMacExtraCs macBytes :=
    List.subset_append_left _ _
  have dEncWire := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have dMac := inDag_litOf (interp := interp) (S := Ssw) (g := gsw)
    (pts := [randTerm tr₂.length 32]) (shapeFn := shapeFn38 interp Ssw gsw tr₁ tr₂ 64)
    (cs := allDagCands38 ++ forgedMacExtraCs macBytes) (bs := macBytes)
    (List.mem_append_right _ List.mem_cons_self)
  have dXMsg := inDag_concat (inDag_mono hsub (h45.symm ▸ dEncWire)) dMac rfl
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨⟨o.ek, o.ct, xMsg⟩, ?_,
    not_bobStartCollidesKeygen_clean38_of_encWire hc hreal hcompat hw hBob hopk hkpkId hspqrIdx
      hparse_xMsg rfl rfl rfl rfl hNB_xMsg dXMsg.2 hcol⟩
  obtain ⟨hk_ek, hk_ct, hk_encOut⟩ := attackerKnows_clean38 hA hB hnA hnB
  have hk_xMsg : xMsg.AttackerKnows (runTraceN ks ssClean38) := by
    have hsp := DY.Concat.attacker_knows_split (encOut tr₂ stA 64 45)
      (encWire tr₂ stA 64 45).length (runTraceN ks ssClean38) hk_encOut
    rw [encOut, DY.Concat.split_concat] at hsp
    exact DY.Concat.attacker_knows_concat _ _ _ hsp.1 (DY.Literal.attacker_knows_literalToBytes _ _)
  obtain ⟨hγ_ek_sw, hγ_ct_sw⟩ := gamma_o_ek_ct_real hreal hPinsSwap
  have hγ_ek : gamma interp S g o.ek = pkEkVal38 := by
    rw [gamma_swap16_eq h16 hnb.ek, hγ_ek_sw, pkEkVal38_eq]
  have hγ_ct : gamma interp S g o.ct = compKyberCt0 := by
    rw [gamma_swap16_eq h16 hnb.ct, hγ_ct_sw]
  have hγ_wire : gamma interp S g (encWire tr₂ stA 64 45) = sentWireInnerBytes := by
    rw [gamma_swap16_eq h16 hNB_wire, h45]; exact hPinsSwap.hencWire
  have hγ_xMsg : gamma interp S g xMsg = sentWireInnerBytes ++ macBytes := by
    dsimp only [xMsg]; rw [gamma_concat, hγ_wire, gamma_litOf_eq]
  have hpubA := pubBytes_keygenIkSec_eq_pk0Val38 hreal hcompat hw
  have hγ_cip : gamma interp S g msg.ciphertext = encCipFast := by
    have hNB_cip : NoBareRand16 interp ks g msg.ciphertext := by
      dsimp only [msg, encCiphertext]; rw [h45]; exact .sym hnb.akCk hnb.akIv hnb.pt
    rw [gamma_swap16_eq h16 hNB_cip]; dsimp only [msg, encCiphertext]; rw [h45]
    have dAkCk := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have dAkIv := hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [gamma_symEnc_real Ssw gsw hreal (dAkCk.1 ▸ hmacSha256Fast_length _ _)
        (dAkIv.1 ▸ hkdfBlock3Fast_len_ge16 _ _), dAkCk.1, dAkIv.1, hPinsSwap.hpt]
    rfl
  have hγ_rk : gamma interp S g msg.ratchetKey = pkDhsFast :=
    (gamma_swap16_eq h16 (.dhPk hnb.dhs)).trans hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hγ_pq : gamma interp S g msg.pqRatchet =
      spqrSendMsgFast defaultKyberFuel spqr0Fast cBBytes :=
    (gamma_swap16_eq h16 (.spqrSendMsg hnb.spqr0 hnb.coins)).trans
      (gamma_encPqMsg_real hSpqrSwap
        hCoreSwap.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 hPinsSwap.hcoins)
  refine ⟨hk_ek, hk_ct, hk_xMsg, ?_, p, hp, msg, hparse_xMsg, ?_, ?_, spqrHeadedKg_litOf macBytes,
    by rw [hγ_cip, hct_i, hq_ct], by rw [hγ_rk, hrk_i, hq_rk], by rw [hγ_pq, hpq_i, hq_pq],
    by rw [hcnt_i, hq_cnt]; rfl, by rw [hver_i, hq_ver]; rfl⟩
  · exact ⟨p, hp, hbk.trans (congrArg ecKey hγ_ek.symm),
      hkc.trans (congrArg (fun b => some (kyberKey b)) hγ_ct.symm),
      hpm.trans hγ_xMsg.symm, hver, hspkId,
      ⟨1#32, hkpkId, by decide, by change 1 ≤ ks.nB + 1; omega⟩,
      hik.trans (congrArg ecKey hpubA.symm), ⟨false, p, hp, hopk⟩⟩
  · rw [hpm, List.length_append, hMacLen, Nat.add_sub_cancel, List.take_left' rfl]
    exact hγ_wire
  · rw [hpm, List.length_append, hMacLen, Nat.add_sub_cancel, List.drop_left' rfl]
    exact gamma_litOf_eq interp S g macBytes

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3Call
