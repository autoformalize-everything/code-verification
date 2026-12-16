/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
public import BugInjection.Proofs.Spec.RealPrims.CryptoEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.NoCollision -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
public import BugInjection.Proofs.Spec.Common443.CliCoinSplit -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompMemoInjGt
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common443.CompPrefixInvStruct
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.Common443.CompRX0Gamma
public import BugInjection.Proofs.Spec.Common443.CompRX0SS38 -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common443.CompSmallSubgroupTrace
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.UA.ClassicalBridge
import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Shared `(setup_seed = 23209, rng_seed = 41)` 2-Call `[init, send]` Real-Primitive Disproof Helper

Factors the common `[alice init, alice send]` real-primitive `Explains` refutation,
`CollisionAfterExplainedPrefix` refutation, `SpecHalf`, and direct-ELF `ImplHalf` across
`Natural02`, `Natural18`, `Natural19`, `Natural25`, `Natural31` (`withOpk = true`), and
`SyntheticPqxdhKemSsOmitted` (`ptFast = pqC1Pt`) under `CliSetupMatchesRealPinned` and
`RealSpqrMatch`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real

open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliElfAddrs CliHooks Inputs Outcome cliRunElf filesOf)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent MachineEvent RunEvent)
open DY.Libsignal.PQXDH
  (agree discontinuity encodeEC ecKeyType pqxdhIkm pqxdhLabel serializedIk)
open DY.Libsignal.TripleRatchet
  (hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte spqrA2B trHonestWireMsg trMsgKeys
   zeroSalt)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement
  (canonicalVariation encodeField honestTrItems trFields trItemEncode trWireBytes)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost GhostWF MatchesEventsAt OpaqueSymbolSemantics PreKeyFields ProtocolSetup
   ProtocolSetupWF RunRejected Step StepsStateFaithful StepsWF VisEntry aliceVis concretizeAll
   concretizeKemSS gamma gamma' node ofByteArray parsePreKeyWire randTerm received rngEntry
   runMoves secretBytes setupPublic setupSecret setupTrace spqrKeyBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliCall CliTraces CliTurn ExternContractsHoldCli FilesBounded HonestBundleDir
   InputsFor NextEventCollides RealPrimsMatch RealSpqrMatch StdinBounded ValidCall bundleBlob
   commonFiles elfRel initDirs realCliHooks runEventOf runInput)
open Symbolic.BugInjection
  (PQXDHSpqrSetup cliCompShapeReal cliCompShapeSpqr)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned RealPubKeysMatchTable ValidRealCall0Files after_alice_mkTurn_real
   cliSetupMatchesRealPinned_of_plausible commonFiles_alice_real_eq compRecordsReal
   compRecordsReal_wf_of_plausible honestPublicBundle_real_eq initTurn_real_eq_ssMkTurn
   realAliceBaseFiles_eq_ssAliceBaseFiles realBundle_eq_ssBundle realPubKeysMatchTable_hb
   ssInp0_eq_mkInp ssInp1_eq_mkInp validRealCall0Files_alice_records_ne_none
   validRealCall0Files_cliFilePath validRealCall0Files_scrub_bounded
   validRealCall0Files_scrub_cliFilePath)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443
  (bundleBytes call0RngEvents call0RngEvents_drop_33_eq call0RngEvents_take_1_eq
   rngDhsBytes rngEkBytes trace_take_35_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (cB_eq_ssC1Coins cliCoins0_eq_ssC0Coins invertsGuarded_of_noInverts mkTurn ptB_eq_ssC1Pt
   scrubList scrub_filesOf_eq_filesOf_scrubList ssAliceBaseFiles ssBobBaseFiles ssBundle
   ssC0Coins ssC1Coins ssC1Pt ssCall0 ssCall1 ssInp0 ssInp1 ssOut0)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplit
  (encVis_of_coinSplit_send explainsCli_init_send_decomp
   matchedPrefix_ini_send_bundle_legacy_split sendMatches_of_encVis_split)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0 cliCoins0_length init_draws_cliCoins0_eq_hb initiateDrawsOfCoins_cliCoins0_eq)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
  (breakFree_cons_run not_readCollisionCliClassical_of_no_recv xlate_inv_with_noBrk)
open Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt
  (setupPublic_2 setupPublic_4 setupSecret_0 setupSecret_1)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (aliceVis_iniAliceStartTr at?_trSt_iniAliceStartTr_of_noTRState iniAliceOut iniAliceStartState
   iniAliceStartTr netMsgAt_ct_iniAliceStartTr netMsgAt_ek_iniAliceStartTr)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encMac encOut encSalt encSalt_self encWire pia_enc_inv)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
  (noTRState_of_movesFrom_invisibleNoEffect noTRState_setupTrace)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.Common443.CompRX0Gamma (aliceVis_rng_coins)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38
  (b0Bytes bunBytes bunBytes_eq bunBytes_eq_hex bunBytes_getElem4_ne rsT rsT_coinHeads_eq rsT_kind
   rsT_len)
open Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace (bundleFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSs0)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_trWireMsg gamma_agree_dhPk_real gamma_concat gamma_dhPk_real
   gamma_hmac_real gamma_randTerm_nz gamma_symEnc_real hkdfBlock1Fast
   hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast interp_x25519Dh_real x25519DhBytesFast
   x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (computeTrMacFast gamma_computeMac_trMsgKeys_real gamma_hkdfBlock1_real gamma_hkdfBlock2_real
   gamma_hkdfBlock3_real gamma_litByte_eq gamma_literalToBytes_eq)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (gamma_spqrChainKey_real spqrChainKeyFast)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (breakFree_nil explainsClassical_of)
open Symbolic.Proofs.Swarm.UA.Defs (SchedFits callsOf flatEvents)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bundleFiles_cliFilePath commonFiles_alice_bounded commonFiles_alice_cliFilePath
   filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle
   honestBundleDir_to_flat_and_honest initDirs_alice_no_session inputsFor_of_cliFilePaths
   parseBundleFiles_of_honestBundleDir)

/-- Shared `(setup_seed = 23209)` witness setup. -/
abbrev hbSetup : PQXDHSpqrSetup :=
  Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli.setup

/-- Shared 9-byte `"hello bob"` Call 1 plaintext in constructor WHNF. -/
@[expose] def c1PtFast : HwBytes :=
  [0x68#8, 0x65#8, 0x6c#8, 0x6c#8, 0x6f#8, 0x20#8, 0x62#8, 0x6f#8, 0x62#8]

theorem c1PtFast_eq_hex : c1PtFast = Symbolic.BugInjection.hexBytes "68656c6c6f20626f62" := by
  decide +kernel

theorem ssC1Pt_eq_c1PtFast : ssC1Pt = c1PtFast := by
  decide +kernel

/-- Canonical fields 1–4 prefix of a v4 `SignalMessage` protobuf body before `honestTrItems`. -/
@[expose] def canonicalPrefix4 (rk ct : HwBytes) : HwBytes :=
  0x44#8 ::
    (encodeField 1 0 0 (.bytes (0x05#8 :: rk)) ++
     encodeField 2 0 0 (.varint 0) ++
     encodeField 3 0 0 (.varint 0) ++
     encodeField 4 0 0 (.bytes ct))

@[expose] def utf8HwBytes (s : String) : HwBytes :=
  (s.toList.flatMap String.utf8EncodeChar).map UInt8.toBitVec

theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

@[expose] def pqxdhLabelBytes : HwBytes :=
  utf8HwBytes "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"

@[expose] def whisperRatchetBytes : HwBytes :=
  utf8HwBytes "WhisperRatchet"

@[expose] def localWhisperMessageKeysBytes : HwBytes :=
  utf8HwBytes "WhisperMessageKeys"

@[expose] def discontinuityBytes : HwBytes :=
  ofByteArray ⟨Array.replicate 32 0xFF⟩

@[expose] def zeroSaltBytes : HwBytes :=
  ofByteArray ⟨Array.replicate 32 0⟩

@[expose] def spqrA2BBytes : HwBytes :=
  ofByteArray ⟨#[0]⟩

@[expose] def spqrIdx1Bytes : HwBytes :=
  ofByteArray ⟨#[1, 0, 0, 0]⟩

@[expose] def rngEkFast : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexDigit
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkChars

@[expose] def rngDhsFast : HwBytes :=
  Symbolic.BugInjection.hexBytes.go
    Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexDigit
    Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsChars

theorem rngEkBytes_eq_fast : rngEkBytes = rngEkFast := by
  unfold rngEkFast
  rw [Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkBytes_eq_hex,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkStr_eq,
      Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexBytes_ofList]

theorem rngDhsBytes_eq_fast : rngDhsBytes = rngDhsFast := by
  unfold rngDhsFast
  rw [Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsBytes_eq_hex,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsStr_eq,
      Symbolic.BugInjection.Proofs.Common443.CompSmallSubgroupTrace.hexBytes_ofList]

theorem gamma_kemEncap_snd_row0 {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (hReal : RealPrimsMatch interp)
    {pk e : DY.Bytes}
    (hpk : gamma interp S g pk = compKyberPk)
    (he : gamma interp S g e = compKyberE0) :
    gamma interp S g (DY.PQKem.kemEncap pk e).2 = compKyberSs0 := by
  have hpk_len : compKyberPk.length = 1568 := by decide +kernel
  have he_len : compKyberE0.length = 32 := by decide +kernel
  have hct_len : compKyberCt0.length = 1568 := by decide +kernel
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, hpk_len⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, he_len⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have h1 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.fst compKyberRow0_encaps_decaps.1
  have h2 : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 := by
    unfold CryptoGames.MLKEM.kyber1024EncapsVec
    exact congrArg Prod.snd compKyberRow0_encaps_decaps.1
  rw [h1, h2] at henc
  unfold gamma gamma'
  change ((({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemSS interp S) (concretizeAll interp S g)]
  dsimp only [concretizeKemSS]
  have he32 : (gamma interp S g e).length = 32 := he ▸ he_len
  change DY.Libsignal.Composed.Refinement.ConcretizedTerm.bytes
    (if (gamma interp S g e).length = 32 then _ else _) = _
  simp only [he32, ↓reduceIte, node]
  change ((interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
    [gamma interp S g pk, gamma interp S g e]).getD []).drop 1568 = _
  rw [hpk, he, henc, Option.getD_some, List.drop_left' hct_len]

/-- Parameterized real-primitive PQXDH `prk` supporting optional one-time EC pre-key `opkPub`. -/
@[expose] def candPrk0Gen (bobId spk : HwBytes) (opkPub : Option HwBytes) (ikABytes : HwBytes) :
    HwBytes :=
  let bobPub := x25519PubBytesFast bobId
  let spkPub := x25519PubBytesFast spk
  let dh1 := x25519DhBytesFast ikABytes spkPub
  let dh2 := x25519DhBytesFast rngEkFast bobPub
  let dh3 := x25519DhBytesFast rngEkFast spkPub
  let tail := match opkPub with
    | none => compKyberSs0
    | some opkB => x25519DhBytesFast rngEkFast opkB ++ compKyberSs0
  hmacSha256Fast zeroSaltBytes (discontinuityBytes ++ (dh1 ++ (dh2 ++ (dh3 ++ tail))))

@[expose] def candSeedGen (bobId spk : HwBytes) (opkPub : Option HwBytes) (ikABytes : HwBytes) :
    HwBytes :=
  let spkPub := x25519PubBytesFast spk
  let rk0 := hkdfBlock1Fast (candPrk0Gen bobId spk opkPub ikABytes) pqxdhLabelBytes
  let dhRatchet := x25519DhBytesFast rngDhsFast spkPub
  let cks := hkdfBlock2Fast (hmacSha256Fast rk0 dhRatchet) whisperRatchetBytes
  hmacSha256Fast cks [0x01#8]

@[expose] def candSaltGen (bobId spk : HwBytes) (opkPub : Option HwBytes) (ikABytes : HwBytes) :
    HwBytes :=
  let pqr := hkdfBlock3Fast (candPrk0Gen bobId spk opkPub ikABytes) pqxdhLabelBytes
  spqrKeyBytes (spqrChainKeyFast pqr spqrA2BBytes spqrIdx1Bytes)

@[expose] def candPrkMsgGen (bobId spk : HwBytes) (opkPub : Option HwBytes) (ikABytes : HwBytes) :
    HwBytes :=
  hmacSha256Fast (candSaltGen bobId spk opkPub ikABytes) (candSeedGen bobId spk opkPub ikABytes)

@[expose] def candCipherKeyGen (bobId spk : HwBytes) (opkPub : Option HwBytes)
    (ikABytes : HwBytes) : HwBytes :=
  hkdfBlock1Fast (candPrkMsgGen bobId spk opkPub ikABytes) localWhisperMessageKeysBytes

@[expose] def candIvGen (bobId spk : HwBytes) (opkPub : Option HwBytes) (ikABytes : HwBytes) :
    HwBytes :=
  hkdfBlock3Fast (candPrkMsgGen bobId spk opkPub ikABytes) localWhisperMessageKeysBytes

@[expose] def candPrefix4Gen (bobId spk ptFast : HwBytes) (opkPub : Option HwBytes)
    (ikABytes : HwBytes) : HwBytes :=
  let rkBytes := x25519PubBytesFast rngDhsFast
  let ctBytes := aesCbcEncryptFast (candCipherKeyGen bobId spk opkPub ikABytes)
    (candIvGen bobId spk opkPub ikABytes) ptFast
  canonicalPrefix4 rkBytes ctBytes

@[expose] def candMatchesInnerMsgGen (bobId spk ptFast : HwBytes) (opkPub : Option HwBytes)
    (ikABytes innerMsg : HwBytes) : Bool :=
  let pfx := candPrefix4Gen bobId spk ptFast opkPub ikABytes
  (innerMsg.take pfx.length == pfx) &&
  (innerMsg.drop (innerMsg.length - 8) ==
    computeTrMacFast (candSaltGen bobId spk opkPub ikABytes)
      (candSeedGen bobId spk opkPub ikABytes)
      (0x05#8 :: x25519PubBytesFast ikABytes)
      (0x05#8 :: x25519PubBytesFast bobId)
      (innerMsg.take (innerMsg.length - 8)))

@[expose] def candPrk0 (ikABytes : HwBytes) : HwBytes :=
  candPrk0Gen hbSetup.bobId hbSetup.spk none ikABytes

@[expose] def candSeed (ikABytes : HwBytes) : HwBytes :=
  candSeedGen hbSetup.bobId hbSetup.spk none ikABytes

@[expose] def candSalt (ikABytes : HwBytes) : HwBytes :=
  candSaltGen hbSetup.bobId hbSetup.spk none ikABytes

@[expose] def candPrkMsg (ikABytes : HwBytes) : HwBytes :=
  candPrkMsgGen hbSetup.bobId hbSetup.spk none ikABytes

@[expose] def candCipherKey (ikABytes : HwBytes) : HwBytes :=
  candCipherKeyGen hbSetup.bobId hbSetup.spk none ikABytes

@[expose] def candIv (ikABytes : HwBytes) : HwBytes :=
  candIvGen hbSetup.bobId hbSetup.spk none ikABytes

@[expose] def candPrefix4 (ikABytes : HwBytes) : HwBytes :=
  candPrefix4Gen hbSetup.bobId hbSetup.spk c1PtFast none ikABytes

@[expose] def candMatchesInnerMsg (ikABytes innerMsg : HwBytes) : Bool :=
  candMatchesInnerMsgGen hbSetup.bobId hbSetup.spk c1PtFast none ikABytes innerMsg

private theorem hmacSha256Fast_length (k m : HwBytes) :
    (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq]
  exact length_hmacWith_32 _ _ _

private theorem computeTrMacFast_length (salt seed senderIk receiverIk wire : HwBytes) :
    (computeTrMacFast salt seed senderIk receiverIk wire).length = 8 := by
  unfold computeTrMacFast
  simp only [forceListBV8_eq]
  rw [List.length_take, hmacSha256Fast_length]
  decide

private theorem candCipherKeyGen_len (bobId spk : HwBytes) (opkPub : Option HwBytes)
    (ikABytes : HwBytes) : (candCipherKeyGen bobId spk opkPub ikABytes).length = 32 :=
  hmacSha256Fast_length _ _

private theorem candIvGen_ge16 (bobId spk : HwBytes) (opkPub : Option HwBytes)
    (ikABytes : HwBytes) : 16 ≤ (candIvGen bobId spk opkPub ikABytes).length := by
  unfold candIvGen hkdfBlock3Fast
  simp only [forceListBV8_eq]
  rw [hmacSha256Fast_length]
  omega

private theorem w_aliceId_len : hbSetup.aliceId.length = 32 := by decide +kernel
private theorem w_bobId_len : hbSetup.bobId.length = 32 := by decide +kernel
private theorem w_spk_len : hbSetup.spk.length = 32 := by decide +kernel

private theorem w_kyberPk_eq_compKyberPk : hbSetup.kyberPk = compKyberPk := by
  decide +kernel

theorem interp0_compKyberE0_eq :
    Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.compKyberE0 = compKyberE0 := by
  decide +kernel

theorem b0Bytes_eq_rngEkBytes : b0Bytes = rngEkBytes := by
  have h1 : (.recv bundleBytes :: call0RngEvents).drop 1 = call0RngEvents := rfl
  have h2 := congrArg (List.drop 1) (init_draws_cliCoins0_eq_hb.trans trace_take_35_eq)
  rw [List.drop_succ_cons, List.drop_zero, initiateDrawsOfCoins_cliCoins0_eq, h1] at h2
  have h3 := congrArg (List.take 1) h2
  rw [call0RngEvents_take_1_eq, List.take_succ_cons, List.take_zero] at h3
  injection h3 with h4
  injection h4

theorem rsT_drop_32_eq_rngDhsBytes : rsT.drop 32 = [.rng rngDhsBytes] := by
  have h1 : (.recv bundleBytes :: call0RngEvents).drop 1 = call0RngEvents := rfl
  have h2 := congrArg (List.drop 1) (init_draws_cliCoins0_eq_hb.trans trace_take_35_eq)
  rw [List.drop_succ_cons, List.drop_zero, initiateDrawsOfCoins_cliCoins0_eq, h1] at h2
  have h3 := congrArg (List.drop 33) h2
  rw [List.drop_succ_cons, call0RngEvents_drop_33_eq] at h3
  exact h3

theorem stepsWF_append_left :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr
  | [], _, _, _ => trivial
  | _ :: ss₁, ss₂, _, ⟨hp, hl, hrest⟩ => ⟨hp, hl, stepsWF_append_left ss₁ ss₂ _ hrest⟩

theorem stepsStateFaithful_append_left {r : ProtocolSetup} {ss₁ ss₂ : List Step}
    (h : StepsStateFaithful r (ss₁ ++ ss₂)) : StepsStateFaithful r ss₁ := by
  intro i j si sj p k b hij hsi hsj hld₁ hok₁ hld₂
  obtain ⟨hi_lt, _⟩ := List.getElem?_eq_some_iff.mp hsi
  obtain ⟨hj_lt, _⟩ := List.getElem?_eq_some_iff.mp hsj
  have hsi' : (ss₁ ++ ss₂)[i]? = some si := (List.getElem?_append_left hi_lt).trans hsi
  have hsj' : (ss₁ ++ ss₂)[j]? = some sj := (List.getElem?_append_left hj_lt).trans hsj
  have htake : (ss₁ ++ ss₂).take i = ss₁.take i :=
    List.take_append_of_le_length (Nat.le_of_lt hi_lt)
  exact h i j si sj p k b hij hsi' hsj' hld₁ (by rwa [htake]) hld₂

theorem explains_prefix2_of_tail
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {ev0 ev1 : RunEvent} {c1Out : HwBytes} {tail : List CliEvent}
    (hex0 : ev0.exit = some (0, []))
    (hex1 : ev1.exit = some (0, c1Out))
    (hex : Explains interp r S g ss vis (.run ev0 :: .run ev1 :: tail)) :
    ∃ ss' vis', Explains interp r S g ss' vis' [.run ev0, .run ev1] := by
  have hnr0 : ¬ RunRejected ev0 := fun h => h [] hex0
  have hnr1 : ¬ RunRejected ev1 := fun h => h c1Out hex1
  obtain ⟨hgs, hgwf, ⟨hsr, hreach, hwf_ss, hsf_ss⟩, hme⟩ := hex
  cases hme with
  | run0 _ hrej _ => exact False.elim (hnr0 hrej)
  | @run1 _ _ pre₀ s₀ ss₁ _ _ v₀ vs₁ hinv₀ hrm₀ hme₁ =>
    cases hme₁ with
    | run0 _ hrej _ => exact False.elim (hnr1 hrej)
    | @run1 _ _ pre₁ s₁ ss₂ _ _ v₁ vs₂ hinv₁ hrm₁ _ =>
      let ss' : List Step := pre₀ ++ s₀ :: (pre₁ ++ [s₁])
      let vis' : List VisEntry := v₀ ++ (v₁ ++ [])
      have hss_eq : ss' ++ ss₂ = pre₀ ++ s₀ :: (pre₁ ++ s₁ :: ss₂) := by
        simp [ss', List.append_assoc]
      have hvis_sub : ∀ w ∈ vis', w ∈ v₀ ++ (v₁ ++ vs₂) := by
        intro w hw
        simp only [vis', List.append_nil, List.mem_append] at hw ⊢
        exact hw.imp id Or.inl
      have hgwf' : GhostWF g vis' :=
        ⟨fun v hv => hgwf.1 v (hvis_sub v hv),
         hgwf.2.1,
         fun v hv => hgwf.2.2 v (hvis_sub v hv)⟩
      have hwf_ss' : StepsWF ss' (setupTrace r) :=
        stepsWF_append_left ss' ss₂ (setupTrace r) (by rwa [hss_eq])
      have hsf_ss' : StepsStateFaithful r ss' :=
        stepsStateFaithful_append_left (ss₂ := ss₂) (by rwa [hss_eq])
      have hme' : MatchesEventsAt interp r S g none (setupTrace r) ss'
          [.run ev0, .run ev1] vis' :=
        MatchesEventsAt.run1 hinv₀ hrm₀
          (MatchesEventsAt.run1 hinv₁ hrm₁ (MatchesEventsAt.nil fun _ h => nomatch h))
      exact ⟨ss', vis', hgs, hgwf', ⟨hsr, hreach, hwf_ss', hsf_ss'⟩, hme'⟩

private theorem trWireBytes_canonical_prefix4 (addr rk ct pq : HwBytes) :
    ∃ rest,
      trWireBytes addr canonicalVariation
        { version := 4, ratchetKey := rk, counter := 0, previousCounter := 0, ciphertext := ct }
        pq =
      canonicalPrefix4 rk ct ++ rest := by
  refine ⟨(honestTrItems addr pq).flatMap
    (trItemEncode addr canonicalVariation
      { version := 4, ratchetKey := rk, counter := 0, previousCounter := 0, ciphertext := ct } pq),
    ?_⟩
  unfold trWireBytes trFields canonicalPrefix4
  simp only [↓reduceIte, List.flatMap_append]
  simp only [canonicalVariation, List.flatMap_cons, List.flatMap_nil, trItemEncode,
    DY.TrWire.FieldItem.encode, DY.Libsignal.Refinement.knownValue?, Option.map_some,
    Option.getD_some, Nat.add_zero, Nat.mul_zero, List.append_nil,
    List.cons_append, List.append_assoc]
  rfl

private theorem gamma_serializedIk_eq {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (pk : DY.Bytes) :
    gamma interp S g (serializedIk pk) = 0x05#8 :: gamma interp S g pk := by
  unfold serializedIk encodeEC ecKeyType
  rw [gamma_concat, gamma_litByte_eq]
  rfl

/-- Parameterized real-primitive evaluation proving `candMatchesInnerMsgGen` holds on Alice's Call 1
`encOut` for arbitrary `bobId`, `spk`, `ptFast`, and optional one-time EC pre-key `opkTerm`. -/
theorem gamma_encOut_candMatchesGen
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {r : ProtocolSetup} {tr₁ tr₂ : ExecTrace} {ikA : DY.Bytes} {cl : Nat}
    {bobId spk ptFast ikABytes : HwBytes}
    {opkTerm : Option DY.Bytes} {opkPub : Option HwBytes}
    (hc : ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrMatch S)
    (hNe : r.alice ≠ r.bob)
    (hikA : gamma interp S g ikA = ikABytes)
    (hikA_len : ikABytes.length = 32)
    (hsec1 : gamma interp S g (randTerm 5 32) = bobId)
    (hbob_len : bobId.length = 32)
    (hsec2 : gamma interp S g (randTerm 10 32) = spk)
    (hspk_len : spk.length = 32)
    (hopk : match opkTerm, opkPub with
      | none, none => True
      | some u, some ub => gamma interp S g u = ub ∧ ub.length = 32
      | _, _ => False)
    (hpqpk : gamma interp S g (setupPublic r 6) = compKyberPk)
    (hek : gamma interp S g (randTerm tr₁.length 32) = rngEkBytes)
    (he0 : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0)
    (hdhs : gamma interp S g (randTerm (tr₁.length + 2) 32) = rngDhsBytes)
    (hpt : gamma interp S g (randTerm tr₂.length 32) = ptFast) :
    let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) opkTerm
    let stA := iniAliceStartState tr₁ r.bob o
    candMatchesInnerMsgGen bobId spk ptFast opkPub ikABytes
      (gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2))) = true := by
  intro o stA
  have hikA_γlen : (gamma interp S g ikA).length = 32 := hikA ▸ hikA_len
  have hsec1_len : (gamma interp S g (randTerm 5 32)).length = 32 := hsec1 ▸ hbob_len
  have hsec2_len : (gamma interp S g (randTerm 10 32)).length = 32 := hsec2 ▸ hspk_len
  have hek_len : (gamma interp S g (randTerm tr₁.length 32)).length = 32 :=
    hek ▸ Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngEkBytes_length
  have hdhs_len : (gamma interp S g (randTerm (tr₁.length + 2) 32)).length = 32 :=
    hdhs ▸ Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.rngDhsBytes_length
  have hdh1 : gamma interp S g (agree (setupPublic r 4) ikA) =
      x25519DhBytesFast ikABytes (x25519PubBytesFast spk) := by
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hikA_γlen hsec2_len, hikA, hsec2]
  have hdh2 : gamma interp S g (agree (setupPublic r 2) (randTerm tr₁.length 32)) =
      x25519DhBytesFast rngEkBytes (x25519PubBytesFast bobId) := by
    rw [setupPublic_2 hNe, gamma_agree_dhPk_real S g hc hReal hek_len hsec1_len, hek, hsec1]
  have hdh3 : gamma interp S g (agree (setupPublic r 4) (randTerm tr₁.length 32)) =
      x25519DhBytesFast rngEkBytes (x25519PubBytesFast spk) := by
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hek_len hsec2_len, hek, hsec2]
  have hss : gamma interp S g (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2 =
      compKyberSs0 :=
    gamma_kemEncap_snd_row0 S g hReal hpqpk he0
  have hprk0 : gamma interp S g (hmac zeroSalt (pqxdhIkm (agree (setupPublic r 4) ikA)
        (agree (setupPublic r 2) (randTerm tr₁.length 32))
        (agree (setupPublic r 4) (randTerm tr₁.length 32))
        (opkTerm.map (fun pk => agree pk (randTerm tr₁.length 32)))
        (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).2)) =
      candPrk0Gen bobId spk opkPub ikABytes := by
    have hz : gamma interp S g zeroSalt = zeroSaltBytes := gamma_literalToBytes_eq interp S g _
    cases opkTerm with
    | none =>
      cases opkPub with
      | none =>
        unfold pqxdhIkm discontinuity candPrk0Gen
        dsimp only [Option.map]
        rw [gamma_hmac_real S g hReal, hz, gamma_concat, gamma_literalToBytes_eq,
          gamma_concat, hdh1, gamma_concat, hdh2, gamma_concat, hdh3, hss, rngEkBytes_eq_fast]
        rfl
      | some _ => exact False.elim hopk
    | some u =>
      cases opkPub with
      | none => exact False.elim hopk
      | some ub =>
        obtain ⟨hu_γ, hub_len⟩ := hopk
        have hu_len : (gamma interp S g u).length = 32 := hu_γ ▸ hub_len
        have hdh4 : gamma interp S g (agree u (randTerm tr₁.length 32)) =
            x25519DhBytesFast rngEkBytes ub := by
          rw [Symbolic.Swarm.CREF.TR.gamma_agree interp hc.1 S g u (randTerm tr₁.length 32),
            interp_x25519Dh_real hReal hek_len hu_len, hek, hu_γ]
        unfold pqxdhIkm discontinuity candPrk0Gen
        dsimp only [Option.map]
        rw [gamma_hmac_real S g hReal, hz, gamma_concat, gamma_literalToBytes_eq,
          gamma_concat, hdh1, gamma_concat, hdh2, gamma_concat, hdh3,
          gamma_concat, hdh4, hss, rngEkBytes_eq_fast]
        rfl
  have hlbl : gamma interp S g pqxdhLabel = pqxdhLabelBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwrat : gamma interp S g (lit "WhisperRatchet") = whisperRatchetBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hwmk : gamma interp S g (lit "WhisperMessageKeys") = localWhisperMessageKeysBytes :=
    (gamma_literalToBytes_eq interp S g _).trans (ofByteArray_toUTF8_eq _)
  have hrk0 : gamma interp S g o.keys.rk =
      hkdfBlock1Fast (candPrk0Gen bobId spk opkPub ikABytes) pqxdhLabelBytes := by
    change gamma interp S g (hkdfBlock1 _ pqxdhLabel) = _
    rw [gamma_hkdfBlock1_real S g hReal, hlbl]
    exact congrArg (fun x => hkdfBlock1Fast x pqxdhLabelBytes) hprk0
  have hpqr : gamma interp S g o.keys.pqr =
      hkdfBlock3Fast (candPrk0Gen bobId spk opkPub ikABytes) pqxdhLabelBytes := by
    change gamma interp S g (hkdfBlock3 _ pqxdhLabel) = _
    rw [gamma_hkdfBlock3_real S g hReal, hlbl]
    exact congrArg (fun x => hkdfBlock3Fast x pqxdhLabelBytes) hprk0
  have hdhR : gamma interp S g (agree o.spk (randTerm (tr₁.length + 2) 32)) =
      x25519DhBytesFast rngDhsFast (x25519PubBytesFast spk) := by
    change gamma interp S g (agree (setupPublic r 4) (randTerm (tr₁.length + 2) 32)) = _
    rw [setupPublic_4 hNe, gamma_agree_dhPk_real S g hc hReal hdhs_len hsec2_len, hdhs, hsec2,
      rngDhsBytes_eq_fast]
  have hcks : gamma interp S g stA.cks =
      hkdfBlock2Fast (hmacSha256Fast
        (hkdfBlock1Fast (candPrk0Gen bobId spk opkPub ikABytes) pqxdhLabelBytes)
        (x25519DhBytesFast rngDhsFast (x25519PubBytesFast spk))) whisperRatchetBytes := by
    change gamma interp S g (hkdfBlock2 (hmac o.keys.rk (agree o.spk (randTerm (tr₁.length + 2) 32)))
      (lit "WhisperRatchet")) = _
    rw [gamma_hkdfBlock2_real S g hReal, gamma_hmac_real S g hReal, hrk0, hdhR, hwrat]
  have hseed : gamma interp S g (kdfCk stA.cks).2 = candSeedGen bobId spk opkPub ikABytes := by
    change gamma interp S g (hmac stA.cks (litByte 0x01)) = _
    rw [gamma_hmac_real S g hReal, hcks, gamma_litByte_eq]; rfl
  have hsalt_eq : encSalt tr₂ stA cl (tr₂.length + 2) =
      DY.Spqr.spqrChainKey o.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    rw [encSalt_self]
    change (DY.Spqr.spqrSend (DY.Spqr.spqrInit o.keys.pqr spqrA2B) _).2.1 = _
    simp [DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.BytesView.view_pack]
  have ha2b : gamma interp S g spqrA2B = spqrA2BBytes := gamma_literalToBytes_eq interp S g _
  have hidx1 : gamma interp S g (DY.Spqr.encodeSpqrIndexTerm 1) = spqrIdx1Bytes :=
    gamma_literalToBytes_eq interp S g _
  have hsalt : gamma interp S g (encSalt tr₂ stA cl (tr₂.length + 2)) =
      candSaltGen bobId spk opkPub ikABytes := by
    rw [hsalt_eq, gamma_spqrChainKey_real interp g hSpqr, hpqr, ha2b, hidx1]; rfl
  have hprkMsg : gamma interp S g (hmac (encSalt tr₂ stA cl (tr₂.length + 2)) (kdfCk stA.cks).2) =
      candPrkMsgGen bobId spk opkPub ikABytes := by
    rw [gamma_hmac_real S g hReal, hsalt, hseed]; rfl
  let keys := trMsgKeys (encSalt tr₂ stA cl (tr₂.length + 2)) (kdfCk stA.cks).2
  have hck : gamma interp S g keys.cipherKey = candCipherKeyGen bobId spk opkPub ikABytes := by
    change gamma interp S g (hkdfBlock1 _ (lit "WhisperMessageKeys")) = _
    rw [gamma_hkdfBlock1_real S g hReal, hprkMsg, hwmk]; rfl
  have hiv : gamma interp S g keys.iv = candIvGen bobId spk opkPub ikABytes := by
    change gamma interp S g (hkdfBlock3 _ (lit "WhisperMessageKeys")) = _
    rw [gamma_hkdfBlock3_real S g hReal, hprkMsg, hwmk]; rfl
  have hct_enc : gamma interp S g (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₂.length 32)) =
      aesCbcEncryptFast (candCipherKeyGen bobId spk opkPub ikABytes)
        (candIvGen bobId spk opkPub ikABytes) ptFast := by
    rw [gamma_symEnc_real S g hReal (hck ▸ candCipherKeyGen_len bobId spk opkPub ikABytes)
      (hiv ▸ candIvGen_ge16 bobId spk opkPub ikABytes), hck, hiv, hpt]
  have hrk_pub : gamma interp S g (DY.DiffieHellman.dhPk stA.dhs) =
      x25519PubBytesFast rngDhsFast := by
    change gamma interp S g (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) = _
    rw [gamma_dhPk_real S g hReal hdhs_len, hdhs, rngDhsBytes_eq_fast]
  let wireT := encWire tr₂ stA cl (tr₂.length + 2)
  have hwire : ∃ restW, gamma interp S g wireT =
      candPrefix4Gen bobId spk ptFast opkPub ikABytes ++ restW := by
    unfold wireT encWire trHonestWireMsg; dsimp only; unfold gamma
    rw [gamma'_trWireMsg]; dsimp only [node]
    change ∃ restW,
      trWireBytes _ canonicalVariation
        { version := 4,
          ratchetKey := gamma interp S g (DY.DiffieHellman.dhPk stA.dhs),
          counter := 0,
          previousCounter := 0,
          ciphertext := gamma interp S g
            (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr₂.length 32)) } _ =
      candPrefix4Gen bobId spk ptFast opkPub ikABytes ++ restW
    rw [hrk_pub, hct_enc]
    exact trWireBytes_canonical_prefix4 _ _ _ _
  have hmyIk : gamma interp S g stA.myIk = 0x05#8 :: x25519PubBytesFast ikABytes := by
    change gamma interp S g (serializedIk (DY.DiffieHellman.dhPk ikA)) = _
    rw [gamma_serializedIk_eq, gamma_dhPk_real S g hReal hikA_γlen, hikA]
  have hpeerIk : gamma interp S g stA.peerIk = 0x05#8 :: x25519PubBytesFast bobId := by
    change gamma interp S g (serializedIk (setupPublic r 2)) = _
    rw [gamma_serializedIk_eq, setupPublic_2 hNe, gamma_dhPk_real S g hReal hsec1_len, hsec1]
  have hmac_eq : gamma interp S g (encMac tr₂ stA cl (tr₂.length + 2)) =
      computeTrMacFast (candSaltGen bobId spk opkPub ikABytes)
        (candSeedGen bobId spk opkPub ikABytes)
        (0x05#8 :: x25519PubBytesFast ikABytes)
        (0x05#8 :: x25519PubBytesFast bobId)
        (gamma interp S g wireT) := by
    unfold encMac; dsimp only
    rw [gamma_computeMac_trMsgKeys_real S g hReal, hsalt, hseed, hmyIk, hpeerIk]
  obtain ⟨restW, hwire_eq⟩ := hwire
  let wireBytes := gamma interp S g wireT
  let macBytes := computeTrMacFast (candSaltGen bobId spk opkPub ikABytes)
    (candSeedGen bobId spk opkPub ikABytes)
    (0x05#8 :: x25519PubBytesFast ikABytes)
    (0x05#8 :: x25519PubBytesFast bobId) wireBytes
  have hout_eq : gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2)) = wireBytes ++ macBytes := by
    unfold encOut; rw [gamma_concat, hmac_eq]
  have hmac_len : macBytes.length = 8 := computeTrMacFast_length _ _ _ _ _
  have hlen8 : (wireBytes ++ macBytes).length - 8 = wireBytes.length := by
    rw [List.length_append, hmac_len]; omega
  have htake_pfx : (wireBytes ++ macBytes).take
      (candPrefix4Gen bobId spk ptFast opkPub ikABytes).length =
      candPrefix4Gen bobId spk ptFast opkPub ikABytes := by
    change (gamma interp S g wireT ++ macBytes).take _ = _
    rw [hwire_eq, List.append_assoc, List.take_left]
  have htake_wire : (wireBytes ++ macBytes).take ((wireBytes ++ macBytes).length - 8) =
      wireBytes := by
    rw [hlen8, List.take_left]
  have hdrop_mac : (wireBytes ++ macBytes).drop ((wireBytes ++ macBytes).length - 8) =
      macBytes := by
    rw [hlen8, List.drop_left' rfl]
  rw [hout_eq]; unfold candMatchesInnerMsgGen; dsimp only
  rw [htake_pfx, htake_wire, hdrop_mac]
  simp only [Bool.and_eq_true, beq_self_eq_true, true_and, beq_iff_eq]; rfl

theorem setup_secret_gamma
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hwf : ProtocolSetupWF r)
    (hgs : DY.Libsignal.Composed.Refinement.GhostAndSemMatchSetup interp r S g) :
    gamma interp S g (randTerm 0 32) = secretBytes r 0 ∧
    gamma interp S g (randTerm 5 32) = secretBytes r 1 ∧
    gamma interp S g (randTerm 10 32) = secretBytes r 2 := by
  have hrat := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hwf.1
  have h0 : g.σ 0 32 = r.fresh 0 32 := hgs.1 (0, 32) (by rw [hrat]; simp)
  have h5 : g.σ 5 32 = r.fresh 5 32 := hgs.1 (5, 32) (by rw [hrat]; simp)
  have h10 : g.σ 10 32 = r.fresh 10 32 := hgs.1 (10, 32) (by rw [hrat]; simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [gamma_randTerm_nz interp S g (by decide), h0, secretBytes, hrat]; cases r.withOpk <;> rfl
  · rw [gamma_randTerm_nz interp S g (by decide), h5, secretBytes, hrat]; cases r.withOpk <;> rfl
  · rw [gamma_randTerm_nz interp S g (by decide), h10, secretBytes, hrat]; cases r.withOpk <;> rfl

/-- Shared extraction of Call-0/1 coin `gamma` bindings and Call-1 `encOut` inner-message equality
from a `matchedPrefix_ini_send_*_split` decomposition. -/
theorem extract_init_send_gamma_of_split
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ms pre mid post : List DY.Libsignal.Composed.Refinement.Move}
    {a me : DY.Participant} {idS sIdx cl pq e c' shown : Nat}
    {hb : DY.Libsignal.PQXDH.BundleHandles}
    {ikA : DY.Bytes} {opkTerm : Option DY.Bytes}
    {bun ptFast c1Coins c1Out : HwBytes} {blk₂ : List MachineEvent}
    (hcs₂ : DY.Libsignal.Composed.Refinement.Cli.CoinSplit
      [MachineEvent.pt ptFast, MachineEvent.rng c1Coins, MachineEvent.send c1Out] blk₂)
    (hms : ms = (pre ++ DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown ::
      mid) ++ DY.Libsignal.Composed.Refinement.Move.encrypt me sIdx cl pq (some (e, c')) :: post)
    (hpre : Symbolic.Swarm.CREF.MovesFrom Symbolic.Swarm.CREF.InvisibleNoEffect (setupTrace r) pre)
    (hmid : Symbolic.Swarm.CREF.MovesFrom Symbolic.Swarm.CREF.InvisibleNoEffect
      ((DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
        (runMoves pre (setupTrace r)).1) mid)
    (hpost : Symbolic.Swarm.CREF.MovesFrom Symbolic.Swarm.CREF.InvisibleNoEffect
      ((DY.Libsignal.Composed.Refinement.Move.encrypt me sIdx cl pq (some (e, c'))).next
        (runMoves mid ((DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hown : DY.Libsignal.Composed.Refinement.ownSaltsFrom (setupTrace r) ms = true)
    (hm₀ : (DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
        (runMoves pre (setupTrace r)).1 =
      iniAliceStartTr (runMoves pre (setupTrace r)).1 a r.bob
        (iniAliceOut (runMoves pre (setupTrace r)).1 ikA (setupPublic r 2) (setupPublic r 4)
          (setupPublic r 6) opkTerm))
    (hls : DY.Libsignal.Composed.Refinement.lastSent
        (runMoves mid ((DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1
        ((DY.Libsignal.Composed.Refinement.Move.encrypt me sIdx cl pq (some (e, c'))).next
          (runMoves mid ((DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1) ≠ none)
    (hvis₀ : List.Forall₂ (DY.Libsignal.Composed.Refinement.EventMatchesEntry interp r S g)
      (.recv bun :: .rng b0Bytes :: rsT)
      (aliceVis (runMoves pre (setupTrace r)).1
        ((DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
          (runMoves pre (setupTrace r)).1) hb))
    (hvis₁ : List.Forall₂ (DY.Libsignal.Composed.Refinement.EventMatchesEntry interp r S g) blk₂
      (DY.Libsignal.Composed.Refinement.encVis
        (runMoves mid ((DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1
        ((DY.Libsignal.Composed.Refinement.Move.encrypt me sIdx cl pq (some (e, c'))).next
          (runMoves mid ((DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1)
        (some (e, c')) true))
    (hlen : c1Out.length < 2 ^ 63)
    (hparse : (parsePreKeyWire c1Out).isSome = true) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let o := iniAliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) opkTerm
    let m₀ := DY.Libsignal.Composed.Refinement.Move.aliceStart a r.bob idS 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let stA := iniAliceStartState tr₁ r.bob o
    gamma interp S g (randTerm tr₁.length 32) = rngEkBytes ∧
    gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 ∧
    gamma interp S g (randTerm (tr₁.length + 2) 32) = rngDhsBytes ∧
    gamma interp S g (randTerm tr₂.length 32) = ptFast ∧
    ((parsePreKeyWire c1Out).map (·.message)).getD [] =
      gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2)) := by
  intro tr₁ o m₀ tr₂ stA
  have hntr := noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre
  have hek₁ : Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt o.ek (tr₁.length + 3) (m₀.next tr₁) := by
    rw [hm₀]; exact netMsgAt_ek_iniAliceStartTr _ _ _ _
  have hct₁ : Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt o.ct (tr₁.length + 4) (m₀.next tr₁) := by
    rw [hm₀]; exact netMsgAt_ct_iniAliceStartTr _ _ _ _
  have hst₁ : ∀ j : Nat,
      ((m₀.next tr₁).at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) =
      if j = tr₁.length + 8 then
        some (Symbolic.Swarm.COMPOSED.CompTrace.TRStE a stA)
      else none := by
    rw [hm₀]; exact at?_trSt_iniAliceStartTr_of_noTRState hntr _ _ _
  obtain ⟨_hE1, rfl, rfl, rfl, _hns, hnext, hlastSent, _⟩ :=
    pia_enc_inv (stA := stA) hms hpre hmid hpost hown hek₁ hct₁ hst₁ hls
  have hvis₀' : List.Forall₂ (DY.Libsignal.Composed.Refinement.EventMatchesEntry interp r S g)
      (.recv bun :: .rng b0Bytes :: rsT) (aliceVis tr₁ (iniAliceStartTr tr₁ me r.bob o) hb) := by
    rw [hm₀] at hvis₀; exact hvis₀
  obtain ⟨hek_singleton, he0_heads⟩ := aliceVis_rng_coins hvis₀'
  have hek_γ : gamma interp S g (randTerm tr₁.length 32) = rngEkBytes :=
    (List.cons.inj hek_singleton).1.trans b0Bytes_eq_rngEkBytes
  have he0_γ : gamma interp S g (randTerm (tr₁.length + 1) 32) = compKyberE0 :=
    he0_heads.trans (rsT_coinHeads_eq.trans interp0_compKyberE0_eq)
  have hdhs_drop := List.forall₂_drop 34 hvis₀'
  have hdhs_lhs : (MachineEvent.recv bun :: MachineEvent.rng b0Bytes :: rsT).drop 34 =
      [.rng rngDhsBytes] := by
    change rsT.drop 32 = _; exact rsT_drop_32_eq_rngDhsBytes
  have hdhs_rhs : (aliceVis tr₁ (iniAliceStartTr tr₁ me r.bob o) hb).drop 34 =
      [{ rngEntry (randTerm (tr₁.length + 2) 32) with anchor := some (tr₁.length + 5) }] := by
    rw [aliceVis_iniAliceStartTr]; simp [DY.Libsignal.Composed.Refinement.kyberCoinEntries]
  rw [hdhs_lhs, hdhs_rhs] at hdhs_drop
  cases hdhs_drop with
  | cons hdhs_em _ =>
    have hdhs_γ : gamma interp S g (randTerm (tr₁.length + 2) 32) = rngDhsBytes :=
      (List.cons.inj hdhs_em.2).1
    have hpt_match := (encVis_of_coinSplit_send hcs₂ (hnext ▸ hvis₁)).1
    have hpt_γ : gamma interp S g (randTerm tr₂.length 32) = ptFast :=
      (List.cons.inj hpt_match.2).1
    have hsm := sendMatches_of_encVis_split hcs₂ hlastSent hvis₁
    have hrec_len : (received tr₂ [e, c']).length ≤ 2 := by
      simpa [received] using List.length_filterMap_le (fun i => tr₂.getMessageSentAt i) [e, c']
    let c1InnerMsg : HwBytes := ((parsePreKeyWire c1Out).map (·.message)).getD []
    have hp1_some : ∃ p1 : PreKeyFields, parsePreKeyWire c1Out = some p1 ∧
        p1.message = c1InnerMsg := by
      rcases hp : parsePreKeyWire c1Out with _ | p1
      · rw [hp] at hparse; cases hparse
      · exact ⟨p1, rfl, by simp [c1InnerMsg, hp]⟩
    have hout_msg : c1InnerMsg = gamma interp S g (encOut tr₂ stA cl (tr₂.length + 2)) := by
      obtain ⟨ids, hsm'⟩ := hsm
      rcases hts : received tr₂ [e, c'] with _ | ⟨t0, _ | ⟨t1, _ | _⟩⟩ <;> rw [hts] at hsm' hrec_len
      · cases hsm'
      · cases hsm'
      · obtain ⟨_preKeyId, _spkId, _kpkId, _, hb_wire⟩ := hsm'
        obtain ⟨p1, hp1, hp1_msg⟩ := hp1_some
        exact hp1_msg.symm.trans (parsePreKeyWire_preKeyWire_inv hb_wire hlen hp1).2.2.2
      · simp at hrec_len
    exact ⟨hek_γ, he0_γ, hdhs_γ, hpt_γ, hout_msg⟩

/-- Generalized 2-call `[init, send]` real-primitive `Explains` refutation for arbitrary Call 1
plaintext `ptFast`. -/
theorem not_explains_init_send_23209_real_pt
    {w : PQXDHSpqrSetup} {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {ev0 ev1 : RunEvent} {ptFast c1Out : HwBytes} {tail : List CliEvent}
    (hw : w = hbSetup)
    (hev0 : ev0 = evInit)
    (hparty1 : ev1.party = "alice")
    (hcmd1 : ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    (hinp1 : ev1.input = ptFast)
    (hexit1 : ev1.exit = some (0, c1Out))
    (hhead : c1Out.head? ≠ some wireWhisperTag)
    (hlen : c1Out.length < 2 ^ 63)
    (hparse : (parsePreKeyWire c1Out).isSome = true)
    (hAlice : candMatchesInnerMsgGen hbSetup.bobId hbSetup.spk ptFast none hbSetup.aliceId
      (((parsePreKeyWire c1Out).map (·.message)).getD []) = false)
    (hBob : candMatchesInnerMsgGen hbSetup.bobId hbSetup.spk ptFast none hbSetup.bobId
      (((parsePreKeyWire c1Out).map (·.message)).getD []) = false)
    (hfit : CliSetupMatchesRealPinned w (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis (.run ev0 :: .run ev1 :: tail)) :
    False := by
  subst hw hev0
  have hexit0 : evInit.exit = some (0, []) := rfl
  have hc : ExternContractsHoldCli interp := hfit.1.2.1
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  obtain ⟨hwf, _hopk, _hregA, _hregB, _hspkId, _hkpkId,
    hsec0_eq, hsec1_eq, hsec2_eq, _hspkSig, hkyberPk_eq, _hkyberPkSig, _hkyberSec, _⟩ := hfit.1.1
  obtain ⟨ss', vis', hex2⟩ := explains_prefix2_of_tail hexit0 hexit1 hex
  have hgs := hex2.1
  obtain ⟨hγ0, hγ5, hγ10⟩ := setup_secret_gamma hwf hgs
  rw [hsec0_eq] at hγ0; rw [hsec1_eq] at hγ5; rw [hsec2_eq] at hγ10
  have hpqpk : gamma interp S g (setupPublic r 6) = compKyberPk :=
    (hgs.2.1 (setupPublic r 6) (by simp [ProtocolSetup.pqpkPubTerm])).trans
      (hkyberPk_eq.trans w_kyberPk_eq_compKyberPk)
  have hbf := breakFree_cons_run evInit (breakFree_cons_run ev1 breakFree_nil)
  have hex_cl := explainsClassical_of hex2 hbf
  have hnrc := not_readCollisionCliClassical_of_no_recv
    (interp := interp) (r := r) (S := S) (g := g) (ss := ss')
    (evs := [.run evInit, .run ev1]) (by
      intro ev' out' hev' ⟨p', hcmd'⟩ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
      rcases hev' with h1 | h2
      · injection h1 with h1'; subst h1'; cases hcmd'
      · injection h2 with h2'; subst h2'; rw [hcmd1] at hcmd'; cases hcmd')
  have hcalls : callsOf [.run evInit, .run ev1] = [("alice", true), ("alice", true)] := by
    simp only [callsOf, Symbolic.Proofs.Swarm.UA.Defs.failedSend,
      Symbolic.Proofs.Swarm.UA.Defs.runOk, evInit, hparty1, hexit1, hcmd1]
    decide
  have hsched : SchedFits (callsOf [.run evInit, .run ev1]) ["alice", "alice"] (fun _ => true) := by
    rw [hcalls]; refine ⟨by decide, fun k p b hget => ?_⟩
    rcases k with _ | _ | k <;> simp at hget <;> obtain ⟨rfl, rfl⟩ := hget <;> rfl
  have hflat : flatEvents [.run evInit, .run ev1] =
      [MachineEvent.recv bunBytes, MachineEvent.rng cliCoins0,
       MachineEvent.pt ptFast, MachineEvent.rng ev1.coins, MachineEvent.send c1Out] := by
    unfold flatEvents Symbolic.Proofs.Swarm.UA.Defs.flatEvent Symbolic.Proofs.Swarm.UA.Defs.failedSend
      Symbolic.Proofs.Swarm.UA.Defs.runOk Symbolic.Proofs.Swarm.UA.Defs.flatEntry
      Symbolic.Proofs.Swarm.UA.Defs.flatExit evInit
    simp only [List.flatMap_cons, List.flatMap_nil]
    rw [hexit1, hcmd1, hinp1]; rfl
  obtain ⟨τ, ms, hex_cli, _, hnb, _, _, _, _⟩ := xlate_inv_with_noBrk hwf hsched hex_cl hnrc
  rw [hflat] at hex_cli
  obtain ⟨blk₂, hτ, hcs₂, hex_moves⟩ :=
    explainsCli_init_send_decomp (rfl : (fun _ : Nat => true) 0 = true) cliCoins0_length hex_cli
  rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ
  have hmp' : Symbolic.Swarm.CREF.MatchedPrefix interp r S g ms
      ((.recv bunBytes :: .rng b0Bytes :: rsT) ++ blk₂) :=
    hτ ▸ Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex_moves.1
  have hrs_len : (MachineEvent.rng b0Bytes :: rsT).length = 34 := by simp [rsT_len]
  obtain ⟨pre, a, idS, hb, shown, mid, me, sIdx, cl, pq, wr, post, ikA, _spkSig, _pqpkSig,
    hms, hrest⟩ :=
    matchedPrefix_ini_send_bundle_legacy_split hwf.1 hnb hcs₂ hmp' hrs_len rsT_kind
      bunBytes_getElem4_ne hhead
  dsimp only at hrest
  obtain ⟨hpre, hmid, hpost, _hshown, _hopk, _hbun0, hdisj, _hspk, _hspkSig, _hpqpk, _hpqpkSig,
    _hcore, hm₀, hls, hvis₀, hvis₁⟩ := hrest
  rcases wr with ⟨e, c'⟩
  obtain ⟨hek_γ, he0_γ, hdhs_γ, hpt_γ, hout_msg⟩ :=
    extract_init_send_gamma_of_split hcs₂ hms hpre hmid hpost hmp'.2.1.2.2.2.2.1 hm₀ hls
      hvis₀ hvis₁ hlen hparse
  rcases hdisj with ⟨_, _, hikA_eq⟩ | ⟨_, _, hikA_eq⟩
  · have hikA_γ : gamma interp S g ikA = hbSetup.aliceId := by
      rw [hikA_eq, setupSecret_0 hwf.1, hγ0]
    have hmatch := gamma_encOut_candMatchesGen (opkTerm := none) (opkPub := none) (cl := cl)
      hc hReal hSpqr hwf.1 hikA_γ w_aliceId_len hγ5 w_bobId_len hγ10 w_spk_len trivial
      hpqpk hek_γ he0_γ hdhs_γ hpt_γ
    dsimp only at hmatch
    rw [← hout_msg] at hmatch
    exact Bool.noConfusion (hmatch.symm.trans hAlice)
  · have hikA_γ : gamma interp S g ikA = hbSetup.bobId := by
      rw [hikA_eq, setupSecret_1 hwf.1, hγ5]
    have hmatch := gamma_encOut_candMatchesGen (opkTerm := none) (opkPub := none) (cl := cl)
      hc hReal hSpqr hwf.1 hikA_γ w_bobId_len hγ5 w_bobId_len hγ10 w_spk_len trivial
      hpqpk hek_γ he0_γ hdhs_γ hpt_γ
    dsimp only at hmatch
    rw [← hout_msg] at hmatch
    exact Bool.noConfusion (hmatch.symm.trans hBob)

/-- Refutes `Explains` on `.run ev0 :: .run ev1 :: tail` under `CliSetupMatchesRealPinned` and
`RealSpqrMatch` whenever `candMatchesInnerMsg` is `false` on `c1Out`'s inner `SignalMessage` for
both `hbSetup.aliceId` and `hbSetup.bobId`. -/
theorem not_explains_init_send_23209_real
    {w : PQXDHSpqrSetup} {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {ev0 ev1 : RunEvent} {c1Out : HwBytes} {tail : List CliEvent}
    (hw : w = hbSetup)
    (hev0 : ev0 = evInit)
    (hparty1 : ev1.party = "alice")
    (hcmd1 : ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    (hinp1 : ev1.input = c1PtFast)
    (hexit1 : ev1.exit = some (0, c1Out))
    (hhead : c1Out.head? ≠ some wireWhisperTag)
    (hlen : c1Out.length < 2 ^ 63)
    (hparse : (parsePreKeyWire c1Out).isSome = true)
    (hAlice : candMatchesInnerMsg hbSetup.aliceId
      (((parsePreKeyWire c1Out).map (·.message)).getD []) = false)
    (hBob : candMatchesInnerMsg hbSetup.bobId
      (((parsePreKeyWire c1Out).map (·.message)).getD []) = false)
    (hfit : CliSetupMatchesRealPinned w (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis (.run ev0 :: .run ev1 :: tail)) :
    False :=
  not_explains_init_send_23209_real_pt hw hev0 hparty1 hcmd1 hinp1 hexit1 hhead hlen hparse
    hAlice hBob hfit hSpqr hex

/-- Generic 2-call real-primitive `SpecHalf` (`cliCompShapeSpqr.SpecHalf`) for any `(23209, 41)`
`[alice init, alice send "hello bob"]` witness whose Call 1 `PreKeySignalMessage` fails
`candMatchesInnerMsg` on both `hbSetup.aliceId` and `hbSetup.bobId`. -/
theorem spec_half_real_init_send_23209
    {w : PQXDHSpqrSetup} {ev0 ev1 : RunEvent} {c1Out : HwBytes} {trace : List CliEvent}
    (hw : w = hbSetup)
    (htrace : trace = [.run ev0, .run ev1])
    (hev0 : ev0 = evInit)
    (hparty1 : ev1.party = "alice")
    (hcmd1 : ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    (hinp1 : ev1.input = c1PtFast)
    (hexit1 : ev1.exit = some (0, c1Out))
    (hhead : c1Out.head? ≠ some wireWhisperTag)
    (hlen : c1Out.length < 2 ^ 63)
    (hparse : (parsePreKeyWire c1Out).isSome = true)
    (hAlice : candMatchesInnerMsg hbSetup.aliceId
      (((parsePreKeyWire c1Out).map (·.message)).getD []) = false)
    (hBob : candMatchesInnerMsg hbSetup.bobId
      (((parsePreKeyWire c1Out).map (·.message)).getD []) = false) :
    cliCompShapeSpqr.SpecHalf (CliSetupMatchesRealPinned w) trace := by
  intro ⟨interp, W⟩ r hfit
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  refine ⟨hwf, fun S hSpqr hor => ?_⟩
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · rw [htrace] at hex
    exact not_explains_init_send_23209_real hw hev0 hparty1 hcmd1 hinp1 hexit1
      hhead hlen hparse hAlice hBob hfit hSpqr hex
  · have hsp := htrace.symm.trans hsplit
    rcases evs₁ with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩
      have hcmd0 : ev0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := by
        rw [hev0]; rfl
      unfold NextEventCollides at hcol; rw [hcmd0] at hcol; exact hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, _⟩
      have hlt32 : ev1.input.length < 32 := by rw [hinp1]; decide +kernel
      exact not_collisionAfterExplainedPrefix_init_send_lt32_real hfit.1.2.1 hfit.1.2.2 hwf
        hev0 hcmd1 hlt32 ⟨[.run ev0], ev1, [], g, ss, vis, rfl, hex, hcol⟩
    · have hlen_sp := congrArg List.length hsp; simp at hlen_sp

/-- Generic Calls 0–1 real-primitive pinned `ImplHalf` prefix builder on `elfRel` for any Call 1
send command (`c1Call`, `c1Inp`, `c1Out`) and continuation `hTail` over `tailEvs`. -/
theorem impl_half_real_pinned_init_send_prefix2
    {w : PQXDHSpqrSetup} {ev0 ev1 : RunEvent} {c1Call : CliCall}
    {c1Inp : Inputs} {c1Out : HwBytes} {tailEvs trace : List CliEvent}
    (hw : w = hbSetup)
    (htrace : trace = .run ev0 :: .run ev1 :: tailEvs)
    (hev0 : ev0 = evInit)
    (hc1Party : c1Call.party = "alice")
    (hc1Cmd : c1Call.cmd = .send ⟨DY.Libsignal.Composed.Refinement.Cli.bobUuid, 1⟩)
    (hc1Bun : c1Call.bundle = [])
    (hc1CoinsLen : c1Call.coins.length = 64)
    (hc1PtLen : c1Call.stdin.length < 2 ^ 32)
    (hEv1 : runEventOf c1Call (some (0, c1Out)) = ev1)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hc1InpEq : c1Inp =
      Cheval26SmallSubgroupHighBitComp443.ImplTrace.mkInp c1Call (scrubList files0))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs c1Inp = some (.exited 0 c1Out (filesOf files1)))
    (hTail : ∀ interp, ExternContractsHoldCli interp → RealPrimsMatch interp →
      CliTraces (elfRel H) interp (compRecordsReal interp hbSetup)
        (mkTurn (DY.Libsignal.Composed.Refinement.Cli.scrub (filesOf files1))
          (filesOf (ssBobBaseFiles hbSetup))
          (DY.Libsignal.Composed.Refinement.sentBody c1Out).toList false)
        tailEvs)
    (hGuard : ∀ interp, DY.Libsignal.Composed.Refinement.Cli.InvertsGuarded interp
      (compRecordsReal interp hbSetup) trace) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) H trace := by
  subst hw hev0
  have hPlaus : hbSetup.Plausible := by decide +kernel
  have hPub : RealPubKeysMatchTable hbSetup := realPubKeysMatchTable_hb
  have hBun : bundleBlob (ssBundle hbSetup) = bundleFast := by decide +kernel
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp hbSetup
  have hFits := cliSetupMatchesRealPinned_of_plausible hbSetup hPlaus hc hReal
  have hwf := compRecordsReal_wf_of_plausible interp hbSetup hPlaus
  refine ⟨(interp, realCliHooks), r, hFits, ⟨hc, hReal⟩, ?_, hGuard interp⟩
  rw [htrace]
  have hHonBun : HonestBundleDir interp r (ssBundle hbSetup) := by
    rw [← realBundle_eq_ssBundle hPub, ← honestPublicBundle_real_eq hPlaus hReal]
    exact honestBundleDir_honestPublicBundle hc.1 hwf
  have hAliceEq : commonFiles interp r "alice" = ssAliceBaseFiles hbSetup :=
    (commonFiles_alice_real_eq hPlaus hReal).trans (realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
  have hAliceFp : ∀ x ∈ ssAliceBaseFiles hbSetup, CliFilePath x.1 := by
    rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
  have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles hbSetup)) := by
    rw [← hAliceEq]
    exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
      (commonFiles_alice_bounded hc.1 hwf)
  let t0 := mkTurn (filesOf (ssAliceBaseFiles hbSetup)) (filesOf (ssBobBaseFiles hbSetup)) [] false
  rw [initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
  have hVal0 : ValidCall interp r t0 (ssCall0 hbSetup) := by
    have hNoSess0 : t0.records r "alice" = none := by
      dsimp only [t0]
      rw [← initTurn_real_eq_ssMkTurn hPlaus hReal hPub rfl rfl rfl]
      exact initDirs_alice_no_session interp r
    have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
    exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
      rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
  have hInp0 : InputsFor (ssCall0 hbSetup) (t0.dirs "alice") (ssInp0 hbSetup) := by
    rw [ssInp0_eq_mkInp]
    exact inputsFor_of_cliFilePaths (ssCall0 hbSetup) (ssAliceBaseFiles hbSetup) hAliceFp
      (bundleFiles_cliFilePath (ssBundle hbSetup))
      (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
      (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
      (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
  have hEv0 : runEventOf (ssCall0 hbSetup) (some (0, [])) = evInit := by
    have hpbf := parseBundleFiles_of_honestBundleDir hHonBun
    have hbunEq : bunBytes = bundleFast := by rw [bunBytes_eq]; rfl
    unfold runEventOf runInput ssCall0 evInit; dsimp only
    rw [hpbf, Option.map_some, Option.getD_some, hBun, ← hbunEq, cliCoins0_eq_ssC0Coins]; rfl
  let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles hbSetup)) [] false
  have hAfter0 : t0.after r (ssCall0 hbSetup) 0 [] (filesOf files0) = t1 := by
    rw [after_alice_mkTurn_real (r := r) rfl rfl,
      scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hValid0)]; rfl
  have hVal1 : ValidCall interp r t1 c1Call := by
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, t1, mkTurn]
    rw [hc1Cmd, hc1Party, hc1Bun]
    exact ⟨hc1CoinsLen, hc1PtLen, validRealCall0Files_scrub_bounded hValid0, (fun h => nomatch h),
      Or.inl rfl, rfl, rfl, by decide,
      validRealCall0Files_alice_records_ne_none hValid0 rfl (filesOf (ssBobBaseFiles hbSetup))
        [] false⟩
  have hInp1 : InputsFor c1Call (t1.dirs c1Call.party) c1Inp := by
    rw [hc1Party, hc1InpEq]
    exact inputsFor_of_cliFilePaths c1Call (scrubList files0)
      (validRealCall0Files_scrub_cliFilePath hValid0) (by rw [hc1Bun]; intro _ h; nomatch h)
      (fun x hx => by
        have hv := hValid0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
        exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
      (by rw [hc1Bun]; intro _ h; nomatch h) (by omega)
  have hAfter1 : t1.after r c1Call 0 c1Out (filesOf files1) =
      mkTurn (DY.Libsignal.Composed.Refinement.Cli.scrub (filesOf files1))
        (filesOf (ssBobBaseFiles hbSetup))
        (DY.Libsignal.Composed.Refinement.sentBody c1Out).toList false := by
    rw [after_alice_mkTurn_real (r := r) rfl hc1Party, hc1Cmd]; rfl
  rw [← hEv0, ← hEv1]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal0 hInp0 hRun0 ?_
  rw [hAfter0]
  refine CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal1 hInp1 hRun1 ?_
  rw [hAfter1]
  exact hTail interp hc hReal

/-- Generic 2-call (`alice init` + `alice send "hello bob"`) real-primitive pinned `ImplHalf`
builder on `elfRel` with zero `RealHooksAgreeOnInput` obligations. -/
theorem impl_half_real_pinned_init_send_23209
    {w : PQXDHSpqrSetup} {ev0 ev1 : RunEvent} {c1Out : HwBytes} {trace : List CliEvent}
    (hw : w = hbSetup)
    (htrace : trace = [.run ev0, .run ev1])
    (hev0 : ev0 = evInit)
    (hEv1 : runEventOf ssCall1 (some (0, c1Out)) = ev1)
    (H : ElfImage) (addrs : CliElfAddrs)
    (files0 files1 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf H addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1 : cliRunElf H addrs (ssInp1 files0) = some (.exited 0 c1Out (filesOf files1))) :
    (cliCompShapeReal addrs).ImplHalf (CliSetupMatchesRealPinned w) H trace :=
  impl_half_real_pinned_init_send_prefix2 hw htrace hev0 rfl rfl rfl
    (by decide +kernel) (by decide +kernel) hEv1
    H addrs files0 files1 (ssInp1_eq_mkInp files0) hValid0 hRun0 hRun1
    (fun _ _ _ => CliTraces.done _)
    (fun _ => htrace ▸ invertsGuarded_of_noInverts rfl)

end Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
