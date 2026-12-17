/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.Common.RealSafeMemoKit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.NaturalRealCommon.Clean5Explain23209Real -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Actions.PersistentLocalState
import DY.EquationalTheory.Literal
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Specifications.Model.EquationalTheory.Trunc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Common443.CompRPlantWire
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.KyberEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003States
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import BugInjection.Proofs.Spec.Common443.CompRTag
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
import Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Real-Primitive Receive-Path Non-Collision on `(setup_seed = 23209, rng_seed = 41)`

Proves reusable real-primitive non-collision theorems for `(23209, 41)` shared across `#22` and
`#39`:
1. `not_nextEventCollides_ev1_23209_real`: Call 1 (`alice send "hello bob"`).
2. `not_readCollisionCli_ssClean2_23209_real` and `not_readCollisionCli_ssClean5_23209_real`.
3. `not_nextEventCollides_ev2_23209_real`: Call 2 (`bob recv` initial PreKey message).
4. `not_recvCollisionOn_tMut3_clean5_23209_real` and `not_reselectCollisionOn_tMut3_clean5_23209_real`
   (along with `tMut3_mem_recvReps_clean5_23209_real`) for `#39`'s forged `0x04` Call 3 `Whisper`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real

unseal DY.Bytes
attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instHasExecBytes

open scoped DY.Libsignal.Composed
open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.PQXDH (agree errToOption pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (RecvChain TREvent TRSignalMsg TRState computeMac consumeMessageKey createChain hkdfBlock1
   hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte messageVersion parseTrSignalMsg skippedSeeds
   spqrA2B spqrB2A trMsgKeys zeroSalt)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost MacTagForgeryOrCollision
   MemoCollisionOn OpaqueSymbolSemantics PreKeyFields ProtocolSetup ProtocolSetupWF RecvCollisionOn
   ReselectCollisionOn Step TrialCtx VisEntry assumedInjective availableStates bobTrials
   concretizeAll concretizeSpqrRecvState concretizeSpqrSendMsg concretizeSpqrSendState
   concretizeTrWire gamma gamma' getMessageSentAt_attackerKnows honestSaltsOf lastSent litOf node
   ofByteArray opaqueNode parsePreKeyWire plaintextTerms prefixTerms principalTerms randTerm
   recvRepresentationsOn runTrace setupPublic setupSecret spqrKeyBytes spqrKeyNode
   storedRatchetKeys storedSecrets storedStates trWireBytes trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli NextEventCollides ReadCollisionCli RealPrimsMatch StepReadsCollisionOn)
open Symbolic.BugInjection (fillFresh natBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evRecv evSend rngMsg39 rngMsg39_eq_hex)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSk compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (mlkemSeed0)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.Common443.CompRPlantWire (sentWireBytes sentWireBytes_eq sentWireFast)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Explain23209Real
  (explains_clean2_23209_real xClean_mem_23209_real)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.Clean5Trace23209Real
  (gClean23209 gamma_gClean23209_enc1 gamma_gClean23209_o1 gamma_gClean23209_rands
   ghostAndSemMatchSetup_gClean23209 honestSaltsOf_ssClean5 isVer4Wire_trWireMsg m3Leak m4Leak
   noSkippedKeys_t9Clean plaintextTerms_visClean5 runTrace_ssClean5 sendTerms_visClean5 ssClean5
   storedSecrets_t9Clean storedStates_t9Clean t7Clean_le_t8Clean t8Clean_le_t9Clean t9Clean
   visClean5)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.SpqrCert23209Real
  (CliSetupMatchesRealPinnedSpec c1PtFast cert_pSent23209_props cert_spqrRecvFuelOk_23209
   ct0_23209 dhsAPub_23209 dhsBPub_23209 discontinuityBytes hbSetup ikAPub_23209 ikBPub_23209
   localWhisperMessageKeysBytes mac1_23209 pSent23209 parse_sentWireBytes pqMsg1_23209 pqr_23209
   pqxdhLabelBytes ptB_eq_c1PtFast realSpqrSendMsg_23209 realSpqrSendState_23209 rngDhsFast
   rngEkFast salt1_23209 seed0_23209 spkBPub_23209 spqrA0_23209 spqrA1_23209 spqrA2BBytes
   spqrB0_23209 spqrB2ABytes spqrIdx1Bytes utf8HwBytes whisperRatchetBytes wire1_23209
   zeroSaltBytes)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_litOf
   gamma'_literalToBytes gamma'_randTerm_nz gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8
   gamma_agree_dhPk_real gamma_concat gamma_dhPk_real gamma_litOf_eq gamma_randTerm_nz
   gamma_symEnc_real gamma_trunc8 hmacSha256Fast x25519DhBytesFast x25519PubBytesFast
   x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (compKyberRow0_encaps_decaps defaultKyberFuel kyber1024EncapsBounded)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered assumedInjective_lit assumedInjective_litOf candPairSafe_sound
   assumedInjective_trWireMsg gamma_litByte_eq noCandCollisionHsBool
   not_kyberMismatchOn_compKyberRow0 not_stepReadsCollisionOn_bobStart_compKyberRow0)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrRecvState_real
   spqrChainKeyFast spqrInitFast spqrRecvFuelOk spqrRecvStateFast)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (eq_cons_tail_of_head? getMessageSentAt_le honestSaltsOf_ssClean2 lastSent_t5_t6Clean m1Clean
   m1Clean_props plaintextTerms_visClean2 runTrace_ssClean2 sendTerms_visClean2 setupPublic_eq_r0
   setupSecret_eq_r0 ssClean2 storedSecrets_t6Clean storedStates_t6Clean t5_sent_25_26 t6Clean
   visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003
  (m2Clean ssClean3 t6Clean_le_t7Clean t6Clean_length)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq dhsBPure encMsg1Pure encSig1Pure key0Pure o1Pure pqMsg1Pure
   stA0Pure stA1Pure stB1Pure stB1Pure_cks_eq stB1Pure_rk_eq stB1Pure_sid_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States
  (pqSecrets7003 symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (if_pos')
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003 (NoSkippedKeys)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq ai_lit_pack_eq ai_trWire_pack_eq alice_utf8_sizes bob_utf8_sizes
   bool_serialize_singleton concatPrefixes_append_eq concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge setupPublic_0_bridge setupPublic_2_bridge setupPublic_6_bridge
   slowNat_serialize_succ slowNat_serialize_zero slowString_serialize_eq
   spqrRecv_spqrInit_spqrB2A_eq_bridge uint32_serialize_singleton x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_nextEventCollides_accepted_prekey not_preKeyStartCollidesOrRejects_of_clean)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux (not_knownBaseKeyOn_of_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq trieBucket trieInsert withForcedList
   withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t5 t5_length)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (agree_comm aliceSt createChain_comm encSig encSt kemDecap_kemEncap parse_encMsg)

section HexElab
open Lean (Expr MetaM mkApp mkApp2 mkApp3 mkConst mkNatLit)

private meta def hexNib (b : UInt8) : MetaM Nat := do
  let n := b.toNat
  if '0'.toNat ≤ n && n ≤ '9'.toNat then return n - '0'.toNat
  else if 'a'.toNat ≤ n && n ≤ 'f'.toNat then return n - 'a'.toNat + 10
  else if 'A'.toNat ≤ n && n ≤ 'F'.toNat then return n - 'A'.toNat + 10
  else Lean.throwError "invalid ASCII hex byte 0x{String.ofList (Nat.toDigits 16 n)}"

private meta def mkBVExpr (w val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit val)

private meta def mkByteListFromHex (s : String) : MetaM Expr := do
  let arr := s.toByteArray
  if arr.size % 2 != 0 then
    Lean.throwError "hex string has odd byte length {arr.size}"
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut acc := mkApp (mkConst ``List.nil [0]) bv8
  let n := arr.size / 2
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let hi ← hexNib (arr.get! (2 * revIdx))
    let lo ← hexNib (arr.get! (2 * revIdx + 1))
    let v := 16 * hi + lo
    acc := mkApp3 (mkConst ``List.cons [0]) bv8 (mkBVExpr 8 v) acc
  return acc

end HexElab

local elab "fast_hex_chunks " "[" chunks:str,* "]" : term => do
  let strs := chunks.getElems.map (·.getString)
  mkByteListFromHex (String.join strs.toList)

/-! ## 1. `SafeEntryReal`, `SafeMemoReal`, `masterCandOk`, and `TRState` Comparse Coverage -/

abbrev SafeEntryReal := Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.SafeEntryReal
abbrev SafeMemoReal := Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.SafeMemoReal
abbrev forceCandList := @Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.forceCandList
abbrev masterCandOk := Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.masterCandOk

theorem not_memoCollisionOn_of_safeMemoReal
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hok : masterCandOk master = true)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.not_memoCollisionOn_of_safeMemoReal
    hok hPref hNew

private theorem ofByteArray_toUTF8_eq (s : String) :
    ofByteArray s.toUTF8 = utf8HwBytes s := by
  unfold ofByteArray utf8HwBytes
  conv_lhs => rw [← String.ofList_toList (s := s)]
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray]

private theorem bool_serialize_eq (b : Bool) :
    (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b =
      [DY.Literal.literalToBytes (if b then ⟨#[1]⟩ else ⟨#[0]⟩)] := by
  obtain ⟨_, _, rfl, hser⟩ := bool_serialize_singleton_head b
  exact hser

private theorem safeMemoReal_trState_of_dr {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant)
    (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoReal interp S g pts shapeFn master ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      SafeMemoReal interp S g pts shapeFn master u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      SafeMemoReal interp S g pts shapeFn master c.ratchetKey ∧
      SafeMemoReal interp S g pts shapeFn master c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast)
    (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemoReal interp S g pts shapeFn master (DY.Comparse.serialize ls) :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.memoP_trState_of_dr
    Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.safeEntryReal_short
    Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.safeEntryReal_sfx
    hpart hdr hp_party hp_peer hspqr hcore hrecv hlast hrIdx

/-! ## 2. Master Candidate Table `master23209` (`(23209, 41)` + `#39` Call 3 Bytes) -/

@[expose] def body3Fast_n39 : HwBytes := fast_hex_chunks [
  "040a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100118002210355a9936fcffb59d6e1d1205c70fa81c2a25010102010100c6ba080bbb7c7ddcbd6f1ebda308d7dfd35fc17cd9232bc2715b6dcef4c25ac42524bf6417f94a"
]

@[expose] def wire3Fast_n39 : HwBytes := fast_hex_chunks [
  "040a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100118002210355a9936fcffb59d6e1d1205c70fa81c2a25010102010100c6ba080bbb7c7ddcbd6f1ebda308d7dfd35fc17cd9232bc2715b6dcef4c25a"
]

@[expose] def mac3Fast_n39 : HwBytes := fast_hex_chunks ["c42524bf6417f94a"]
@[expose] def ct3Fast_n39 : HwBytes := fast_hex_chunks ["355a9936fcffb59d6e1d1205c70fa81c"]
@[expose] def pq3Fast_n39 : HwBytes := fast_hex_chunks [
  "010102010100c6ba080bbb7c7ddcbd6f1ebda308d7dfd35fc17cd9232bc2715b6dcef4c25a"
]

@[expose] def dhsBFast_23209 : HwBytes := fast_hex_chunks [
  "277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc"
]

theorem rngMsg39_eq_dhsBFast : rngMsg39 = dhsBFast_23209 := by
  have h1 : rngMsg39 =
      Symbolic.BugInjection.hexBytes
        (String.ofList
          ['2', '7', '7', 'e', '2', 'a', '7', 'f', '3', '5', '6', 'd', '9', '8', '7', '3',
           '2', '9', '9', '0', 'e', '6', 'c', '9', '6', '8', '4', '8', '1', '1', '4', '8',
           '1', '3', 'f', '7', '8', '2', 'd', '8', '6', 'b', '9', '3', '4', '9', 'f', 'b',
           'f', '7', '1', '4', 'a', 'f', '9', 'e', '9', '7', '8', '5', '7', 'f', 'd', 'c']) :=
    rngMsg39_eq_hex
  rw [h1, Symbolic.BugInjection.Proofs.Common443.CompRPlantWire.hexBytes_ofList]
  rfl

private abbrev mkAi (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := false, bytes := bs }

private abbrev mkPt (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := true, bytes := bs }

private abbrev mkNai (bs : HwBytes) : CandEntry :=
  { shapeTag := 0, ai := false, isPt := false, bytes := bs }

private def bs_b0 : HwBytes := [0x00#8]
private def bs_b1 : HwBytes := [0x01#8]
private def bs_b2 : HwBytes := [0x02#8]
private def bs_b3 : HwBytes := [0x03#8]
private def bs_b5 : HwBytes := [0x05#8]
private def aliceUtf8Fast : HwBytes := utf8HwBytes "alice"
private def bobUtf8Fast : HwBytes := utf8HwBytes "bob"

private def bs_ikASk : HwBytes :=
  natBytes 32 0x65385b1d0d73750ca8125bca3c7e3bf70682a12a5e17055929b1566240215318
private def bs_ikBSk : HwBytes :=
  natBytes 32 0x5e9c4282ed6763a8c28ebb7233e51d1950937b3041d5d4ac13ac2650f5f8df00
private def bs_spkBSk : HwBytes :=
  natBytes 32 0x6385622579df091d9039fcd19c5dd34f7a2af4f99132c5932ff0a06b4bd52080
private def bs_pqskB : HwBytes := fillFresh 16 64
private def bs_ekSk : HwBytes := rngEkFast
private def bs_kyberEnt : HwBytes := compKyberE0
private def bs_dhsASk : HwBytes := rngDhsFast
private def bs_coins1 : HwBytes := mlkemSeed0
private def bs_dhsBSk : HwBytes := dhsBFast_23209
private def bs_pt1 : HwBytes := c1PtFast

private def bs_ikAPk : HwBytes := x25519PubBytesFast bs_ikASk
private def bs_ikBPk : HwBytes := x25519PubBytesFast bs_ikBSk
private def bs_spkBPk : HwBytes := x25519PubBytesFast bs_spkBSk
private def bs_ekPk : HwBytes := x25519PubBytesFast bs_ekSk
private def bs_dhsAPk : HwBytes := x25519PubBytesFast bs_dhsASk
private def bs_dhsBPk : HwBytes := x25519PubBytesFast bs_dhsBSk
private def bs_serIkA : HwBytes := bs_b5 ++ bs_ikAPk
private def bs_serIkB : HwBytes := bs_b5 ++ bs_ikBPk

private def bs_dh1 : HwBytes := x25519DhBytesFast bs_ikASk bs_spkBPk
private def bs_dh2 : HwBytes := x25519DhBytesFast bs_ekSk bs_ikBPk
private def bs_dh3 : HwBytes := x25519DhBytesFast bs_ekSk bs_spkBPk
private def bs_dhInit : HwBytes := x25519DhBytesFast bs_dhsASk bs_spkBPk
private def bs_dhBob : HwBytes := x25519DhBytesFast bs_dhsBSk bs_dhsAPk

private def bs_pq1 : HwBytes := pqxdhLabelBytes ++ bs_b1
private def bs_pq2 : HwBytes := pqxdhLabelBytes ++ bs_b2
private def bs_pq3 : HwBytes := pqxdhLabelBytes ++ bs_b3
private def bs_wr1 : HwBytes := whisperRatchetBytes ++ bs_b1
private def bs_wr2 : HwBytes := whisperRatchetBytes ++ bs_b2
private def bs_wmk1 : HwBytes := localWhisperMessageKeysBytes ++ bs_b1
private def bs_wmk2 : HwBytes := localWhisperMessageKeysBytes ++ bs_b2
private def bs_wmk3 : HwBytes := localWhisperMessageKeysBytes ++ bs_b3

private def bs_pqIkm3 : HwBytes := bs_dh3 ++ compKyberSs0
private def bs_pqIkm2 : HwBytes := bs_dh2 ++ bs_pqIkm3
private def bs_pqIkm1 : HwBytes := bs_dh1 ++ bs_pqIkm2
private def bs_pqIkm : HwBytes := discontinuityBytes ++ bs_pqIkm1
private def bs_pqPrk : HwBytes := hmacSha256Fast zeroSaltBytes bs_pqIkm
private def bs_keysRk : HwBytes := hmacSha256Fast bs_pqPrk bs_pq1
private def bs_keysC2 : HwBytes := bs_keysRk ++ bs_pq2
private def bs_keysCk : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC2
private def bs_keysC3 : HwBytes := bs_keysCk ++ bs_pq3
private def bs_keysPqr : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC3

private def bs_stA0Prk : HwBytes := hmacSha256Fast bs_keysRk bs_dhInit
private def bs_stA0Rk : HwBytes := hmacSha256Fast bs_stA0Prk bs_wr1
private def bs_stA0C2 : HwBytes := bs_stA0Rk ++ bs_wr2
private def bs_stA0Cks : HwBytes := hmacSha256Fast bs_stA0Prk bs_stA0C2
private def bs_stA0Sid : HwBytes := bs_dhsAPk ++ bs_keysRk

private def bs_salt1 : HwBytes := spqrKeyBytes (spqrChainKeyFast bs_keysPqr spqrA2BBytes spqrIdx1Bytes)
private def bs_seed1 : HwBytes := hmacSha256Fast bs_stA0Cks bs_b1
private def bs_stA1Cks : HwBytes := hmacSha256Fast bs_stA0Cks bs_b2

private def trMsgKeysPrkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast bsSalt bsSeed

private def trMsgKeysCkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) bs_wmk1

private def trMsgKeysMkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2)

private def trMsgKeysIvBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3)

private def computeMacBs (bsMk bsA bsB bsW : HwBytes) : HwBytes :=
  (hmacSha256Fast bsMk (bsA ++ (bsB ++ bsW))).take 8

private def bs_ct1 : HwBytes :=
  aesCbcEncryptFast (trMsgKeysCkBs bs_salt1 bs_seed1) (trMsgKeysIvBs bs_salt1 bs_seed1) bs_pt1
private def bs_wire1 : HwBytes := wire1_23209
private def bs_m1 : HwBytes := wire1_23209 ++ mac1_23209

private def bs_stBPrk : HwBytes := hmacSha256Fast bs_stA0Rk bs_dhBob
private def bs_rkB1 : HwBytes := hmacSha256Fast bs_stBPrk bs_wr1
private def bs_stBC2 : HwBytes := bs_rkB1 ++ bs_wr2
private def bs_cksB1 : HwBytes := hmacSha256Fast bs_stBPrk bs_stBC2

private def concatPrefixesBs : List HwBytes → HwBytes → HwBytes
  | [], s => s
  | p :: ps, s => p ++ concatPrefixesBs ps s

private def concatPrefixesCands : List HwBytes → HwBytes → List CandEntry
  | [], _ => []
  | p :: ps, s => mkNai (p ++ concatPrefixesBs ps s) :: concatPrefixesCands ps s

private def secIkAPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b1, bs_b1, bs_b0, aliceUtf8Fast, bs_b0, bs_b0]
private def secIkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b0]
private def secSpkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b1]
private def secPqskBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b1, bs_b0]

private def trialGroupCands (base macBase : Nat) (bsSalt bsSeed bsA bsB bsW : HwBytes) :
    List CandEntry :=
  let prk := trMsgKeysPrkBs bsSalt bsSeed
  let ck := trMsgKeysCkBs bsSalt bsSeed
  let mk := trMsgKeysMkBs bsSalt bsSeed
  let iv := trMsgKeysIvBs bsSalt bsSeed
  let fmac := hmacSha256Fast mk (bsA ++ (bsB ++ bsW))
  [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
   mkAi macBase fmac, mkAi (macBase + 1) (fmac.take 8),
   mkNai (ck ++ bs_wmk2), mkNai (mk ++ bs_wmk3),
   mkNai (bsB ++ bsW), mkNai (bsA ++ (bsB ++ bsW))]

private def csLits : List CandEntry :=
  [mkNai zeroSaltBytes, mkNai discontinuityBytes, mkNai pqxdhLabelBytes,
   mkNai whisperRatchetBytes, mkNai localWhisperMessageKeysBytes,
   mkNai spqrA2BBytes, mkNai spqrB2ABytes, mkNai spqrIdx1Bytes,
   mkNai bs_pq1, mkNai bs_pq2, mkNai bs_pq3, mkNai bs_wr1, mkNai bs_wr2,
   mkNai bs_wmk1, mkNai bs_wmk2, mkNai bs_wmk3,
   mkNai body3Fast_n39, mkNai wire3Fast_n39, mkNai mac3Fast_n39,
   mkNai ct3Fast_n39, mkNai pq3Fast_n39]

private def csRands : List CandEntry :=
  [mkAi 1 bs_ikASk, mkAi 2 bs_ikBSk, mkAi 3 bs_spkBSk, mkAi 4 bs_pqskB,
   mkAi 5 bs_ekSk, mkAi 6 bs_kyberEnt, mkAi 7 bs_dhsASk,
   mkAi 8 bs_coins1, mkAi 9 bs_dhsBSk, mkPt 10 bs_pt1]

private def csPksAndKem : List CandEntry :=
  [mkAi 11 bs_ikAPk, mkAi 12 bs_ikBPk, mkAi 13 bs_spkBPk,
   mkAi 14 bs_ekPk, mkAi 15 bs_dhsAPk, mkAi 16 bs_dhsBPk,
   mkNai bs_serIkA, mkNai bs_serIkB,
   mkAi 17 compKyberCt0, mkAi 18 compKyberSs0,
   mkAi 19 bs_dh1, mkAi 20 bs_dh2, mkAi 21 bs_dh3,
   mkAi 22 bs_dhInit, mkAi 23 bs_dhBob]

private def csPqxdhAndChains : List CandEntry :=
  [mkNai bs_pqIkm3, mkNai bs_pqIkm2, mkNai bs_pqIkm1, mkNai bs_pqIkm,
   mkAi 24 bs_pqPrk, mkAi 25 bs_keysRk, mkNai bs_keysC2, mkAi 26 bs_keysCk,
   mkNai bs_keysC3, mkAi 27 bs_keysPqr,
   mkAi 28 bs_stA0Prk, mkAi 29 bs_stA0Rk, mkNai bs_stA0C2, mkAi 30 bs_stA0Cks, mkNai bs_stA0Sid,
   mkAi 31 bs_seed1, mkAi 32 bs_stA1Cks,
   mkAi 33 bs_ct1, mkNai bs_wire1, mkNai bs_m1,
   mkAi 34 bs_stBPrk, mkAi 35 bs_rkB1, mkNai bs_stBC2, mkAi 36 bs_cksB1]

private def csSecrets : List CandEntry :=
  concatPrefixesCands secIkAPrefixesBs bs_ikASk ++
  concatPrefixesCands secIkBPrefixesBs bs_ikBSk ++
  concatPrefixesCands secSpkBPrefixesBs bs_spkBSk ++
  concatPrefixesCands secPqskBPrefixesBs bs_pqskB

private def csTrials : List CandEntry :=
  trialGroupCands 40 44 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1 ++
  trialGroupCands 50 54 zeroSaltBytes bs_seed1 bs_serIkA bs_serIkB bs_wire1

private def trialGroupCandsFast (base macBase : Nat) (bsSalt bsSeed bsA bsB bsW : HwBytes)
    (k : List CandEntry → List CandEntry) : List CandEntry :=
  forceListBV8 (hmacSha256Fast bsSalt bsSeed) fun prk =>
  forceListBV8 (hmacSha256Fast prk bs_wmk1) fun ck =>
  forceListBV8 (ck ++ bs_wmk2) fun c2 =>
  forceListBV8 (hmacSha256Fast prk c2) fun mk =>
  forceListBV8 (mk ++ bs_wmk3) fun c3 =>
  forceListBV8 (hmacSha256Fast prk c3) fun iv =>
  forceListBV8 (bsB ++ bsW) fun bw =>
  forceListBV8 (bsA ++ bw) fun abw =>
  forceListBV8 (hmacSha256Fast mk abw) fun fmac =>
  forceListBV8 (fmac.take 8) fun tmac =>
  k [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
     mkAi macBase fmac, mkAi (macBase + 1) tmac,
     mkNai c2, mkNai c3, mkNai bw, mkNai abw]

private theorem trialGroupCandsFast_eq (base macBase : Nat)
    (bsSalt bsSeed bsA bsB bsW : HwBytes) (k : List CandEntry → List CandEntry) :
    trialGroupCandsFast base macBase bsSalt bsSeed bsA bsB bsW k =
      k (trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW) := by
  unfold trialGroupCandsFast trialGroupCands trMsgKeysIvBs trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs
  simp only [forceListBV8_eq]

private def lit_ikAPk : HwBytes :=
  fast_hex_chunks ["5af779b498d5843151f439cb89efff3ebd63f34cb8fd9ed756699f652d43013c"]
private def lit_ikBPk : HwBytes :=
  fast_hex_chunks ["f76d50f376882c6ffbadce584c2428aa82e885e515b532c0b04803ff8bac7f62"]
private def lit_spkBPk : HwBytes :=
  fast_hex_chunks ["b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe31418"]
private def lit_ekPk : HwBytes :=
  fast_hex_chunks ["abbb904f2c8f86f71332b8059313b1a1cbad7b332d85927b485e5b0e1049c34d"]
private def lit_dhsAPk : HwBytes :=
  fast_hex_chunks ["5bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f"]
private def lit_dhsBPk : HwBytes :=
  fast_hex_chunks ["2a06700acef3b864aeadbdeff8bcfa01d3003bec4a86abcfee1b6fdbcfb9f10d"]
private def lit_dh1 : HwBytes :=
  fast_hex_chunks ["3b373e681ed0df410c7eb26a60b0e57eea671b57d3a93d8af3d4e8f1ed07152b"]
private def lit_dh2 : HwBytes :=
  fast_hex_chunks ["f3cd3604ff7c36106fb26769fc647ed1ba066c9b254f358bf7d63dfa71121554"]
private def lit_dh3 : HwBytes :=
  fast_hex_chunks ["e390f3f2a4ef5b65af378d0867e17c019f5f13d88937ceb9036655b665c7776b"]
private def lit_dhInit : HwBytes :=
  fast_hex_chunks ["bf24d4245a79b5b3edee5a05c0db9dd2bcc03bef77d407a7ca38a5597d176308"]
private def lit_dhBob : HwBytes :=
  fast_hex_chunks ["66c79f88b6622a6b4a83e9063fa8a3141961f892ac6c28d6dc01328b428fdc1e"]
private def lit_pqPrk : HwBytes :=
  fast_hex_chunks ["df22c6d90579e0b6f64356e92e9b97e615f4c77c2db228a08086b084735919ec"]
private def lit_keysRk : HwBytes :=
  fast_hex_chunks ["c9867e503508b4317faa250aa37c459e313e499c98c85d1d2318627c4c11ee61"]
private def lit_keysCk : HwBytes :=
  fast_hex_chunks ["afe3ec712c7be76332a6ee0e121f627de6b02413755fbb4eb658890286734de4"]
private def lit_keysPqr : HwBytes :=
  fast_hex_chunks ["11fbe377121d346ca0aa42921730668ad439dab3714f4cddf20e3fcbd7c7b14d"]
private def lit_stA0Prk : HwBytes :=
  fast_hex_chunks ["6a39c68352a485dbfb9541f7981809ba81e505b1de78c7db829c799613542924"]
private def lit_stA0Rk : HwBytes :=
  fast_hex_chunks ["caae2ddc4d9aaf42a3cdf07bab027081abd97ad6d5eafc0e9583d65b489b1e18"]
private def lit_stA0Cks : HwBytes :=
  fast_hex_chunks ["9520ca1ed0f4bb300d42c4c4a0bf81322191cb060985aa1e598d52a73b06b7dc"]
private def lit_salt1 : HwBytes :=
  fast_hex_chunks ["b5399b213211f1887f0fc58535e076775aaff1299a418283e187a9a71ac6a7dc"]
private def lit_seed1 : HwBytes :=
  fast_hex_chunks ["647cea47b1c88e32f2318fb54476be410a8706b28f5bd283c56a3ead784f068f"]
private def lit_stA1Cks : HwBytes :=
  fast_hex_chunks ["83c22513f90874f63c938adb838fb9c1b94d83bdf5090dda0c683d2c241f6e2a"]
private def lit_ct1 : HwBytes :=
  fast_hex_chunks ["fca4e87c39d39d1f29f41085ec2a6c7c"]
private def lit_wire1 : HwBytes := fast_hex_chunks [
  "440a21055bfc85a3b08f59137240d42fa1308096a37310c86b3ae2bc820d6f0a37bfd33f100018002210",
  "fca4e87c39d39d1f29f41085ec2a6c7c2a250101010100a518128cbc63e038164b1444fc00f02030c1ecf9",
  "8b5280e74c1797e90fdd8c0b3224008a6f1c2e3b4d4e5f9a0b1c2d3e4f5a6b01005d3e2f107a8b4c9d8e0f",
  "a1b2c3d4e5f601"
]
private def lit_mac1 : HwBytes := fast_hex_chunks ["e92926fbc7cfaa39"]
private def lit_stBPrk : HwBytes :=
  fast_hex_chunks ["de7f64c00a2012b245ee1f512d25168a65365edbd8c548acc9baa9311d97b462"]
private def lit_rkB1 : HwBytes :=
  fast_hex_chunks ["5e9590021ee499ad8dad40d18fc249677828dc7ea38c4ced48356fdabb2f5ea8"]
private def lit_cksB1 : HwBytes :=
  fast_hex_chunks ["7a945503945368ee0d194e280148045e1e8f456d476f13fe33e21c90da885423"]
private def lit_tg40_prk : HwBytes :=
  fast_hex_chunks ["ec28fc9669c7c6802346d9bdd33f6fcf16817b4f3bccb85fb9834ec145287bfd"]
private def lit_tg40_ck : HwBytes :=
  fast_hex_chunks ["51aaae6665a2fd428bd89dc92b29916b03ad4f38199fab5a1691ad1f93d85c67"]
private def lit_tg40_mk : HwBytes :=
  fast_hex_chunks ["1403bc82778fd9489def4369b2b2a42e1ebab71399687b024763c897eb8606fa"]
private def lit_tg40_iv : HwBytes :=
  fast_hex_chunks ["26c36f73891a0a3f76eedbcb357acab7cc068a029ba94ca63b29bf0d6567b87a"]
private def lit_tg40_fmac : HwBytes :=
  fast_hex_chunks ["e92926fbc7cfaa3908dab8c124fc8f6edcc5d9bbf8d1aa9003979973c3281970"]
private def lit_tg50_prk : HwBytes :=
  fast_hex_chunks ["5689aaf4c76df715dffef0b25e6639a831a9018583b2fdc417d91dd57b3ae5b5"]
private def lit_tg50_ck : HwBytes :=
  fast_hex_chunks ["37d12f874e52cf3f7b8eb1497b6b4114ba41c789d83f296b17f530e3011741bc"]
private def lit_tg50_mk : HwBytes :=
  fast_hex_chunks ["289aa7932c60d15e306b814e31371b251dea276180f861ad271d6424c2d3abc9"]
private def lit_tg50_iv : HwBytes :=
  fast_hex_chunks ["f6f1ada55e61fb0a45de8cedcda13eec3c74b21c3b9f623081e047b8c37b48bf"]
private def lit_tg50_fmac : HwBytes :=
  fast_hex_chunks ["b6c59cb56e12b1416e674640b28093b2ec5510bcc3e9afe69af1105a578d9a6d"]

private theorem eq_ikAPk : bs_ikAPk = lit_ikAPk := eq_of_beq (by rfl_kernel)
private theorem eq_ikBPk : bs_ikBPk = lit_ikBPk := eq_of_beq (by rfl_kernel)
private theorem eq_spkBPk : bs_spkBPk = lit_spkBPk := eq_of_beq (by rfl_kernel)
private theorem eq_ekPk : bs_ekPk = lit_ekPk := eq_of_beq (by rfl_kernel)
private theorem eq_dhsAPk : bs_dhsAPk = lit_dhsAPk := eq_of_beq (by rfl_kernel)
private theorem eq_dhsBPk : bs_dhsBPk = lit_dhsBPk := eq_of_beq (by rfl_kernel)
private theorem eq_dh1 : bs_dh1 = lit_dh1 := by
  unfold bs_dh1; rw [eq_spkBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_dh2 : bs_dh2 = lit_dh2 := by
  unfold bs_dh2; rw [eq_ikBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_dh3 : bs_dh3 = lit_dh3 := by
  unfold bs_dh3; rw [eq_spkBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_dhInit : bs_dhInit = lit_dhInit := by
  unfold bs_dhInit; rw [eq_spkBPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_dhBob : bs_dhBob = lit_dhBob := by
  unfold bs_dhBob; rw [eq_dhsAPk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_pqPrk : bs_pqPrk = lit_pqPrk := by
  unfold bs_pqPrk bs_pqIkm bs_pqIkm1 bs_pqIkm2 bs_pqIkm3
  rw [eq_dh1, eq_dh2, eq_dh3]; exact eq_of_beq (by rfl_kernel)
private theorem eq_keysRk : bs_keysRk = lit_keysRk := by
  unfold bs_keysRk; rw [eq_pqPrk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_keysCk : bs_keysCk = lit_keysCk := by
  unfold bs_keysCk bs_keysC2; rw [eq_pqPrk, eq_keysRk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_keysPqr : bs_keysPqr = lit_keysPqr := by
  unfold bs_keysPqr bs_keysC3; rw [eq_pqPrk, eq_keysCk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA0Prk : bs_stA0Prk = lit_stA0Prk := by
  unfold bs_stA0Prk; rw [eq_keysRk, eq_dhInit]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA0Rk : bs_stA0Rk = lit_stA0Rk := by
  unfold bs_stA0Rk; rw [eq_stA0Prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA0Cks : bs_stA0Cks = lit_stA0Cks := by
  unfold bs_stA0Cks bs_stA0C2; rw [eq_stA0Prk, eq_stA0Rk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_salt1 : bs_salt1 = lit_salt1 := by
  unfold bs_salt1; rw [eq_keysPqr]; exact eq_of_beq (by rfl_kernel)
private theorem eq_seed1 : bs_seed1 = lit_seed1 := by
  unfold bs_seed1; rw [eq_stA0Cks]; exact eq_of_beq (by rfl_kernel)
private theorem eq_stA1Cks : bs_stA1Cks = lit_stA1Cks := by
  unfold bs_stA1Cks; rw [eq_stA0Cks]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_prk : trMsgKeysPrkBs bs_salt1 bs_seed1 = lit_tg40_prk := by
  unfold trMsgKeysPrkBs; rw [eq_salt1, eq_seed1]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_ck : trMsgKeysCkBs bs_salt1 bs_seed1 = lit_tg40_ck := by
  unfold trMsgKeysCkBs; rw [eq_tg40_prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_mk : trMsgKeysMkBs bs_salt1 bs_seed1 = lit_tg40_mk := by
  unfold trMsgKeysMkBs; rw [eq_tg40_prk, eq_tg40_ck]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_iv : trMsgKeysIvBs bs_salt1 bs_seed1 = lit_tg40_iv := by
  unfold trMsgKeysIvBs; rw [eq_tg40_prk, eq_tg40_mk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_ct1 : bs_ct1 = lit_ct1 := by
  unfold bs_ct1; rw [eq_tg40_ck, eq_tg40_iv]; exact eq_of_beq (by rfl_kernel)
private theorem eq_wire1 : bs_wire1 = lit_wire1 := eq_of_beq (by rfl_kernel)
private theorem eq_mac1 : mac1_23209 = lit_mac1 := eq_of_beq (by rfl_kernel)
private theorem eq_stBPrk : bs_stBPrk = lit_stBPrk := by
  unfold bs_stBPrk; rw [eq_stA0Rk, eq_dhBob]; exact eq_of_beq (by rfl_kernel)
private theorem eq_rkB1 : bs_rkB1 = lit_rkB1 := by
  unfold bs_rkB1; rw [eq_stBPrk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_cksB1 : bs_cksB1 = lit_cksB1 := by
  unfold bs_cksB1 bs_stBC2; rw [eq_stBPrk, eq_rkB1]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg40_fmac :
    hmacSha256Fast lit_tg40_mk ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1)) =
      lit_tg40_fmac :=
  eq_of_beq (by rfl_kernel)
private theorem eq_tg50_prk : trMsgKeysPrkBs zeroSaltBytes bs_seed1 = lit_tg50_prk := by
  unfold trMsgKeysPrkBs; rw [eq_seed1]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg50_ck : trMsgKeysCkBs zeroSaltBytes bs_seed1 = lit_tg50_ck := by
  unfold trMsgKeysCkBs; rw [eq_tg50_prk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg50_mk : trMsgKeysMkBs zeroSaltBytes bs_seed1 = lit_tg50_mk := by
  unfold trMsgKeysMkBs; rw [eq_tg50_prk, eq_tg50_ck]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg50_iv : trMsgKeysIvBs zeroSaltBytes bs_seed1 = lit_tg50_iv := by
  unfold trMsgKeysIvBs; rw [eq_tg50_prk, eq_tg50_mk]; exact eq_of_beq (by rfl_kernel)
private theorem eq_tg50_fmac :
    hmacSha256Fast lit_tg50_mk ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1)) =
      lit_tg50_fmac :=
  eq_of_beq (by rfl_kernel)

private def master23209Fast : List CandEntry :=
  let serIkA := bs_b5 ++ lit_ikAPk
  let serIkB := bs_b5 ++ lit_ikBPk
  let pqIkm3 := lit_dh3 ++ compKyberSs0
  let pqIkm2 := lit_dh2 ++ pqIkm3
  let pqIkm1 := lit_dh1 ++ pqIkm2
  csLits ++
  csRands ++
  [mkAi 11 lit_ikAPk, mkAi 12 lit_ikBPk, mkAi 13 lit_spkBPk,
   mkAi 14 lit_ekPk, mkAi 15 lit_dhsAPk, mkAi 16 lit_dhsBPk,
   mkNai serIkA, mkNai serIkB,
   mkAi 17 compKyberCt0, mkAi 18 compKyberSs0,
   mkAi 19 lit_dh1, mkAi 20 lit_dh2, mkAi 21 lit_dh3,
   mkAi 22 lit_dhInit, mkAi 23 lit_dhBob] ++
  [mkNai pqIkm3, mkNai pqIkm2, mkNai pqIkm1, mkNai (discontinuityBytes ++ pqIkm1),
   mkAi 24 lit_pqPrk, mkAi 25 lit_keysRk, mkNai (lit_keysRk ++ bs_pq2), mkAi 26 lit_keysCk,
   mkNai (lit_keysCk ++ bs_pq3), mkAi 27 lit_keysPqr,
   mkAi 28 lit_stA0Prk, mkAi 29 lit_stA0Rk, mkNai (lit_stA0Rk ++ bs_wr2),
   mkAi 30 lit_stA0Cks, mkNai (lit_dhsAPk ++ lit_keysRk),
   mkAi 31 lit_seed1, mkAi 32 lit_stA1Cks,
   mkAi 33 lit_ct1, mkNai lit_wire1, mkNai (lit_wire1 ++ lit_mac1),
   mkAi 34 lit_stBPrk, mkAi 35 lit_rkB1, mkNai (lit_rkB1 ++ bs_wr2), mkAi 36 lit_cksB1] ++
  csSecrets ++
  ([mkAi 40 lit_tg40_prk, mkAi 41 lit_tg40_ck, mkAi 42 lit_tg40_mk, mkAi 43 lit_tg40_iv,
    mkAi 44 lit_tg40_fmac, mkAi 45 (lit_tg40_fmac.take 8),
    mkNai (lit_tg40_ck ++ bs_wmk2), mkNai (lit_tg40_mk ++ bs_wmk3),
    mkNai (serIkB ++ lit_wire1), mkNai (serIkA ++ (serIkB ++ lit_wire1))] ++
   [mkAi 50 lit_tg50_prk, mkAi 51 lit_tg50_ck, mkAi 52 lit_tg50_mk, mkAi 53 lit_tg50_iv,
    mkAi 54 lit_tg50_fmac, mkAi 55 (lit_tg50_fmac.take 8),
    mkNai (lit_tg50_ck ++ bs_wmk2), mkNai (lit_tg50_mk ++ bs_wmk3),
    mkNai (serIkB ++ lit_wire1), mkNai (serIkA ++ (serIkB ++ lit_wire1))])

def master23209 : List CandEntry :=
  csLits ++ csRands ++ csPksAndKem ++ csPqxdhAndChains ++ csSecrets ++ csTrials

private theorem master23209Fast_eq : master23209Fast = master23209 := by
  have hserA : bs_serIkA = bs_b5 ++ lit_ikAPk := by unfold bs_serIkA; rw [eq_ikAPk]
  have hserB : bs_serIkB = bs_b5 ++ lit_ikBPk := by unfold bs_serIkB; rw [eq_ikBPk]
  have hikm3 : bs_pqIkm3 = lit_dh3 ++ compKyberSs0 := by unfold bs_pqIkm3; rw [eq_dh3]
  have hikm2 : bs_pqIkm2 = lit_dh2 ++ (lit_dh3 ++ compKyberSs0) := by
    unfold bs_pqIkm2; rw [eq_dh2, hikm3]
  have hikm1 : bs_pqIkm1 = lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ compKyberSs0)) := by
    unfold bs_pqIkm1; rw [eq_dh1, hikm2]
  have hikm : bs_pqIkm = discontinuityBytes ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ compKyberSs0))) := by
    unfold bs_pqIkm; rw [hikm1]
  have hkc2 : bs_keysC2 = lit_keysRk ++ bs_pq2 := by unfold bs_keysC2; rw [eq_keysRk]
  have hkc3 : bs_keysC3 = lit_keysCk ++ bs_pq3 := by unfold bs_keysC3; rw [eq_keysCk]
  have hac2 : bs_stA0C2 = lit_stA0Rk ++ bs_wr2 := by unfold bs_stA0C2; rw [eq_stA0Rk]
  have hasid : bs_stA0Sid = lit_dhsAPk ++ lit_keysRk := by unfold bs_stA0Sid; rw [eq_dhsAPk, eq_keysRk]
  have hm1 : bs_m1 = lit_wire1 ++ lit_mac1 := by
    unfold bs_m1; rw [show wire1_23209 = bs_wire1 from rfl, eq_wire1, eq_mac1]
  have hbc2 : bs_stBC2 = lit_rkB1 ++ bs_wr2 := by unfold bs_stBC2; rw [eq_rkB1]
  have htg40 : trialGroupCands 40 44 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1 =
      [mkAi 40 lit_tg40_prk, mkAi 41 lit_tg40_ck, mkAi 42 lit_tg40_mk, mkAi 43 lit_tg40_iv,
       mkAi 44 lit_tg40_fmac, mkAi 45 (lit_tg40_fmac.take 8),
       mkNai (lit_tg40_ck ++ bs_wmk2), mkNai (lit_tg40_mk ++ bs_wmk3),
       mkNai ((bs_b5 ++ lit_ikBPk) ++ lit_wire1),
       mkNai ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1))] := by
    dsimp only [trialGroupCands]
    rw [eq_tg40_prk, eq_tg40_ck, eq_tg40_mk, eq_tg40_iv, hserA, hserB, eq_wire1, eq_tg40_fmac]
  have htg50 : trialGroupCands 50 54 zeroSaltBytes bs_seed1 bs_serIkA bs_serIkB bs_wire1 =
      [mkAi 50 lit_tg50_prk, mkAi 51 lit_tg50_ck, mkAi 52 lit_tg50_mk, mkAi 53 lit_tg50_iv,
       mkAi 54 lit_tg50_fmac, mkAi 55 (lit_tg50_fmac.take 8),
       mkNai (lit_tg50_ck ++ bs_wmk2), mkNai (lit_tg50_mk ++ bs_wmk3),
       mkNai ((bs_b5 ++ lit_ikBPk) ++ lit_wire1),
       mkNai ((bs_b5 ++ lit_ikAPk) ++ ((bs_b5 ++ lit_ikBPk) ++ lit_wire1))] := by
    dsimp only [trialGroupCands]
    rw [eq_tg50_prk, eq_tg50_ck, eq_tg50_mk, eq_tg50_iv, hserA, hserB, eq_wire1, eq_tg50_fmac]
  unfold master23209Fast master23209 csPksAndKem csPqxdhAndChains csTrials
  rw [htg40, htg50,
      eq_ikAPk, eq_ikBPk, eq_spkBPk, eq_ekPk, eq_dhsAPk, eq_dhsBPk, hserA, hserB,
      eq_dh1, eq_dh2, eq_dh3, eq_dhInit, eq_dhBob, hikm3, hikm2, hikm1, hikm,
      eq_pqPrk, eq_keysRk, hkc2, eq_keysCk, hkc3, eq_keysPqr,
      eq_stA0Prk, eq_stA0Rk, hac2, eq_stA0Cks, hasid, eq_seed1, eq_stA1Cks,
      eq_ct1, eq_wire1, hm1, eq_stBPrk, eq_rkB1, hbc2, eq_cksB1]

private theorem cert_masterCandOkFast : masterCandOk master23209Fast = true := by
  rfl_kernel

theorem masterCandOk_master23209 : masterCandOk master23209 = true := by
  rw [← master23209Fast_eq]
  exact cert_masterCandOkFast

private theorem hmacSha256Fast_len32 (k m : HwBytes) : (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast ByteSpecs.hmacWith
  simp only [forceListBV8_eq, id_eq,
    Symbolic.BugInjection.Proofs.Common443.CompRTag.sha256With_length]

private theorem cert_lengths_23209 :
    (bs_ikASk.length == 32) && (bs_ikBSk.length == 32) && (bs_spkBSk.length == 32) &&
    (bs_ekSk.length == 32) && (bs_kyberEnt.length == 32) && (bs_dhsASk.length == 32) &&
    (bs_dhsBSk.length == 32) && (compKyberPk.length == 1568) &&
    (bs_dhsBPk != bs_dhsAPk) && (bs_spkBPk != bs_dhsAPk) = true := by
  rfl_kernel

attribute [local irreducible]
  x25519PubBytesFast x25519DhBytesFast hmacSha256Fast aesCbcEncryptFast
  spqrChainKeyFast spqrInitFast spqrRecvStateFast

/-! ## 3. Symbolic Shape Map `cleanShapeFn23209` & `SafeAndBytes` Bundle -/

noncomputable def trialGroupTagTerm (salt seed a b w : DY.Bytes) (off : Nat) : DY.Bytes :=
  let prk := DY.KdfExtract.kdfExtract salt seed
  let ck := DY.KdfExtract.kdfExtract prk (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))
  let mk := DY.KdfExtract.kdfExtract prk
    (DY.Concat.concat ck (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))
  let iv := DY.KdfExtract.kdfExtract prk
    (DY.Concat.concat mk (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)))
  let fmac := DY.KdfExtract.kdfExtract mk (DY.Concat.concat a (DY.Concat.concat b w))
  match off with
  | 0 => prk
  | 1 => ck
  | 2 => mk
  | 3 => iv
  | 4 => fmac
  | _ => DY.Trunc.trunc8 fmac

noncomputable def cleanTagTerm23209 (tag : Nat) : DY.Bytes :=
  let dh1 := DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 0 32)
  let dh2 := DY.X25519.agree (dhPk (tRnd 5 32)) (tRnd 22 32)
  let dh3 := DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 22 32)
  let kemSs := (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2
  let dhInit := DY.X25519.agree (dhPk (tRnd 10 32)) (tRnd 24 32)
  let stA0Prk := DY.KdfExtract.kdfExtract o1Pure.keys.rk dhInit
  let dhBob := DY.X25519.agree (dhPk (tRnd 24 32)) dhsBPure
  let stBPrk := DY.KdfExtract.kdfExtract stA0Pure.rk dhBob
  let seed1 := (kdfCk stA0Pure.cks).2
  if tag = 1 then tRnd 0 32
  else if tag = 2 then tRnd 5 32
  else if tag = 3 then tRnd 10 32
  else if tag = 4 then tRnd 16 64
  else if tag = 5 then tRnd 22 32
  else if tag = 6 then tRnd 23 32
  else if tag = 7 then tRnd 24 32
  else if tag = 8 then tRnd 32 64
  else if tag = 9 then tRnd 38 32
  else if tag = 10 then tRnd 31 32
  else if tag = 11 then dhPk (tRnd 0 32)
  else if tag = 12 then dhPk (tRnd 5 32)
  else if tag = 13 then dhPk (tRnd 10 32)
  else if tag = 14 then dhPk (tRnd 22 32)
  else if tag = 15 then dhPk (tRnd 24 32)
  else if tag = 16 then dhPk (tRnd 38 32)
  else if tag = 17 then o1Pure.ct
  else if tag = 18 then kemSs
  else if tag = 19 then dh1
  else if tag = 20 then dh2
  else if tag = 21 then dh3
  else if tag = 22 then dhInit
  else if tag = 23 then dhBob
  else if tag = 24 then hmac zeroSalt (pqxdhIkm dh1 dh2 dh3 none kemSs)
  else if tag = 25 then o1Pure.keys.rk
  else if tag = 26 then o1Pure.keys.ck
  else if tag = 27 then o1Pure.keys.pqr
  else if tag = 28 then stA0Prk
  else if tag = 29 then stA0Pure.rk
  else if tag = 30 then stA0Pure.cks
  else if tag = 31 then seed1
  else if tag = 32 then (stA1Pure 64).cks
  else if tag = 33 then (encSig1Pure 64).2.ciphertext
  else if tag = 34 then stBPrk
  else if tag = 35 then (stB1Pure 64).rk
  else if tag = 36 then (stB1Pure 64).cks
  else if 40 ≤ tag ∧ tag < 46 then
    trialGroupTagTerm key0Pure seed1 stA0Pure.myIk stA0Pure.peerIk
      (encSig1Pure 64).2.wire (tag - 40)
  else if 50 ≤ tag ∧ tag < 56 then
    trialGroupTagTerm DY.Spqr.zeroKey seed1 stA0Pure.myIk stA0Pure.peerIk
      (encSig1Pure 64).2.wire (tag - 50)
  else DY.Spqr.zeroKey

noncomputable def cleanShapeFn23209 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (tag : Nat) : DY.Bytes :=
  (gamma' interp S gClean23209 (cleanTagTerm23209 tag)).shape

private abbrev SafeAndBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (pts : List DY.Bytes) (bs : HwBytes) (t : DY.Bytes) : Prop :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.SafeAndBytes interp S gClean23209 pts
    (cleanShapeFn23209 interp S) master23209 bs t

open Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit
  (sab_agree sab_concat sab_concatPrefixes sab_congr_term sab_dhPk sab_kdf sab_kemEncap sab_kemPk
   sab_lit sab_litOf sab_lit_short sab_spqrChainKey sab_spqrInit sab_spqrRecvState
   sab_spqrSendMsg_direct sab_spqrSendState_direct sab_symEnc sab_trWire sab_trunc8)

private theorem sab_rand {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}
    (hsz : sz ≠ 0) (hγ : gamma interp S gClean23209 (randTerm ts sz) = bs)
    (hsh : tag ≠ 0 → cleanTagTerm23209 tag = randTerm ts sz)
    (hpt : isPt = true → randTerm ts sz ∈ pts)
    (hmem : ({ shapeTag := tag, ai := true, isPt := isPt, bytes := bs } : CandEntry) ∈ master23209) :
    SafeAndBytes interp S pts bs (randTerm ts sz) :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.sab_rand hsz hγ
    (fun hnz => by
      unfold cleanShapeFn23209
      rw [hsh hnz, gamma'_randTerm_nz interp S gClean23209 hsz]; rfl) hpt hmem

private theorem mem_csLits {c : CandEntry} (hc : c ∈ csLits) : c ∈ master23209 :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hc))))

private theorem mem_csRands {c : CandEntry} (hc : c ∈ csRands) : c ∈ master23209 :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ hc))))

private theorem mem_csPksAndKem {c : CandEntry} (hc : c ∈ csPksAndKem) : c ∈ master23209 :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ hc)))

private theorem mem_csPqxdhAndChains {c : CandEntry} (hc : c ∈ csPqxdhAndChains) :
    c ∈ master23209 :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))

private theorem mem_csSecrets {c : CandEntry} (hc : c ∈ csSecrets) : c ∈ master23209 :=
  List.mem_append_left _ (List.mem_append_right _ hc)

private theorem mem_csTrials {c : CandEntry} (hc : c ∈ csTrials) : c ∈ master23209 :=
  List.mem_append_right _ hc

private theorem sab_trMsgKeys {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {pts : List DY.Bytes}
    (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hsalt : SafeAndBytes interp S pts bsSalt salt)
    (hseed : SafeAndBytes interp S pts bsSeed seed)
    (ht0 : cleanTagTerm23209 base = trialGroupTagTerm salt seed a b w 0)
    (ht1 : cleanTagTerm23209 (base + 1) = trialGroupTagTerm salt seed a b w 1)
    (ht2 : cleanTagTerm23209 (base + 2) = trialGroupTagTerm salt seed a b w 2)
    (ht3 : cleanTagTerm23209 (base + 3) = trialGroupTagTerm salt seed a b w 3)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ master23209) :
    SafeAndBytes interp S pts (trMsgKeysCkBs bsSalt bsSeed) (trMsgKeys salt seed).cipherKey ∧
    SafeAndBytes interp S pts (trMsgKeysMkBs bsSalt bsSeed) (trMsgKeys salt seed).macKey ∧
    SafeAndBytes interp S pts (trMsgKeysIvBs bsSalt bsSeed) (trMsgKeys salt seed).iv := by
  have hLbl : SafeAndBytes interp S pts localWhisperMessageKeysBytes (lit "WhisperMessageKeys") :=
    sab_lit (ofByteArray_toUTF8_eq "WhisperMessageKeys")
      (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hb1 : SafeAndBytes interp S pts bs_b1 (litByte 1) := sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S pts bs_b2 (litByte 2) := sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S pts bs_b3 (litByte 3) := sab_lit_short (by decide) rfl
  have hw1 := sab_concat bs_wmk1 hLbl hb1
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hw2 := sab_concat bs_wmk2 hLbl hb2
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hw3 := sab_concat bs_wmk3 hLbl hb3
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac
  dsimp only
  have hprk := sab_kdf (trMsgKeysPrkBs bsSalt bsSeed) hReal (tag := base) hsalt hseed
    (fun _ => by unfold cleanShapeFn23209; rw [ht0]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hck := sab_kdf (trMsgKeysCkBs bsSalt bsSeed) hReal (tag := base + 1) hprk hw1
    (fun _ => by unfold cleanShapeFn23209; rw [ht1]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hcc2 := sab_concat (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2) hck hw2
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hmk := sab_kdf (trMsgKeysMkBs bsSalt bsSeed) hReal (tag := base + 2) hprk hcc2
    (fun _ => by unfold cleanShapeFn23209; rw [ht2]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hcc3 := sab_concat (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3) hmk hw3
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hiv := sab_kdf (trMsgKeysIvBs bsSalt bsSeed) hReal (tag := base + 3) hprk hcc3
    (fun _ => by unfold cleanShapeFn23209; rw [ht3]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  exact ⟨hck, hmk, hiv⟩

private theorem sab_trialMac {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {pts : List DY.Bytes}
    (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes}
    {salt seed a b w : DY.Bytes}
    (hmk : SafeAndBytes interp S pts (trMsgKeysMkBs bsSalt bsSeed) (trMsgKeys salt seed).macKey)
    (ha : SafeAndBytes interp S pts bsA a)
    (hb : SafeAndBytes interp S pts bsB b)
    (hw : SafeAndBytes interp S pts bsW w)
    (ht4 : cleanTagTerm23209 macBase = trialGroupTagTerm salt seed a b w 4)
    (ht5 : cleanTagTerm23209 (macBase + 1) = trialGroupTagTerm salt seed a b w 5)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ master23209) :
    SafeAndBytes interp S pts (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
      (computeMac (trMsgKeys salt seed).macKey a b w) := by
  unfold computeMac hmac
  have hbw := sab_concat (bsB ++ bsW) hb hw
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have habw := sab_concat (bsA ++ (bsB ++ bsW)) ha hbw
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  have hfmac := sab_kdf (hmacSha256Fast (trMsgKeysMkBs bsSalt bsSeed) (bsA ++ (bsB ++ bsW)))
    hReal (tag := macBase) hmk habw
    (fun _ => by unfold cleanShapeFn23209; rw [ht4]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [List.mem_cons, true_or, or_true]))
  exact sab_trunc8 (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
    (tag := macBase + 1) hfmac
    (fun _ => by unfold cleanShapeFn23209; rw [ht5]; rfl)
    (hsub _ (by unfold trialGroupCands; simp only [computeMacBs, List.mem_cons, true_or, or_true]))

private structure CleanBundle23209 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (pts : List DY.Bytes) : Prop where
  zero32 : SafeAndBytes interp S pts zeroSaltBytes DY.Spqr.zeroKey
  ikASk : SafeAndBytes interp S pts bs_ikASk (tRnd 0 32)
  ikBSk : SafeAndBytes interp S pts bs_ikBSk (tRnd 5 32)
  spkBSk : SafeAndBytes interp S pts bs_spkBSk (tRnd 10 32)
  pqskB : SafeAndBytes interp S pts bs_pqskB (tRnd 16 64)
  spkBPk : SafeAndBytes interp S pts bs_spkBPk o1Pure.spk
  serIkA : SafeAndBytes interp S pts bs_serIkA stA0Pure.myIk
  serIkB : SafeAndBytes interp S pts bs_serIkB stA0Pure.peerIk
  ek : SafeAndBytes interp S pts bs_ekPk o1Pure.ek
  ct : SafeAndBytes interp S pts compKyberCt0 o1Pure.ct
  keysRk : SafeAndBytes interp S pts bs_keysRk o1Pure.keys.rk
  keysCk : SafeAndBytes interp S pts bs_keysCk o1Pure.keys.ck
  keysPqr : SafeAndBytes interp S pts bs_keysPqr o1Pure.keys.pqr
  dhsASk : SafeAndBytes interp S pts bs_dhsASk stA0Pure.dhs
  dhsAPk : SafeAndBytes interp S pts bs_dhsAPk (dhPk (tRnd 24 32))
  dhsBSk : SafeAndBytes interp S pts bs_dhsBSk dhsBPure
  stA0Rk : SafeAndBytes interp S pts bs_stA0Rk stA0Pure.rk
  stA0Cks : SafeAndBytes interp S pts bs_stA0Cks stA0Pure.cks
  stA0Sid : SafeAndBytes interp S pts bs_stA0Sid stA0Pure.sid
  spqrA0 : SafeAndBytes interp S pts spqrA0_23209 stA0Pure.spqr
  spqrA1 : SafeAndBytes interp S pts spqrA1_23209 (stA1Pure 64).spqr
  spqrB1 : SafeAndBytes interp S pts (spqrRecvStateFast defaultKyberFuel spqrB0_23209 pqMsg1_23209)
    (stB1Pure 64).spqr
  salt1 : SafeAndBytes interp S pts bs_salt1 key0Pure
  seed1 : SafeAndBytes interp S pts bs_seed1 (kdfCk stA0Pure.cks).2
  stA1Cks : SafeAndBytes interp S pts bs_stA1Cks (stA1Pure 64).cks
  pt1 : SafeAndBytes interp S pts bs_pt1 (tRnd 31 32)
  ct1 : SafeAndBytes interp S pts bs_ct1 (encSig1Pure 64).2.ciphertext
  wire1 : SafeAndBytes interp S pts bs_wire1 (encSig1Pure 64).2.wire
  m1 : SafeAndBytes interp S pts bs_m1 (encMsg1Pure 64)
  rkB1 : SafeAndBytes interp S pts bs_rkB1 (stB1Pure 64).rk
  cksB1 : SafeAndBytes interp S pts bs_cksB1 (stB1Pure 64).cks
  tg40_ck : SafeAndBytes interp S pts (trMsgKeysCkBs bs_salt1 bs_seed1)
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey
  tg40_mk : SafeAndBytes interp S pts (trMsgKeysMkBs bs_salt1 bs_seed1)
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey
  tg40_iv : SafeAndBytes interp S pts (trMsgKeysIvBs bs_salt1 bs_seed1)
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv
  tg40_mac : SafeAndBytes interp S pts
    (computeMacBs (trMsgKeysMkBs bs_salt1 bs_seed1) bs_serIkA bs_serIkB bs_wire1)
    (computeMac (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey
      stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire)
  tg50_ck : SafeAndBytes interp S pts (trMsgKeysCkBs zeroSaltBytes bs_seed1)
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).cipherKey
  tg50_mk : SafeAndBytes interp S pts (trMsgKeysMkBs zeroSaltBytes bs_seed1)
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey
  tg50_iv : SafeAndBytes interp S pts (trMsgKeysIvBs zeroSaltBytes bs_seed1)
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).iv
  tg50_mac : SafeAndBytes interp S pts
    (computeMacBs (trMsgKeysMkBs zeroSaltBytes bs_seed1) bs_serIkA bs_serIkB bs_wire1)
    (computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey
      stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire)

private theorem mkCleanBundle23209 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk)
    (hpt1_mem : tRnd 31 32 ∈ pts) :
    CleanBundle23209 interp S pts := by
  have hl := cert_lengths_23209
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl5⟩, hl10⟩, hl22⟩, hl23⟩, hl24⟩, hl38⟩, hlPk⟩, _⟩, _⟩
  have hlCk1 : (trMsgKeysCkBs bs_salt1 bs_seed1).length = 32 := hmacSha256Fast_len32 _ _
  have hlIv1 : 16 ≤ (trMsgKeysIvBs bs_salt1 bs_seed1).length := by
    have h32 : (trMsgKeysIvBs bs_salt1 bs_seed1).length = 32 := hmacSha256Fast_len32 _ _
    omega
  obtain ⟨hr0, hr5, hr10, hr16, hr22, hr23, hr24, hr31, hr32, hr38⟩ := gamma_gClean23209_rands interp S
  obtain ⟨_, _, _, hpqr_gam⟩ := gamma_gClean23209_o1 hc hReal hkpk
  obtain ⟨_, _, _, _, _, _, _, _, hwire1_gam, hmac1_gam, _⟩ :=
    gamma_gClean23209_enc1 hc hReal hSpqr hkpk
  have hzero : SafeAndBytes interp S pts zeroSaltBytes DY.Spqr.zeroKey :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hdisc : SafeAndBytes interp S pts discontinuityBytes DY.Libsignal.PQXDH.discontinuity :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hpqlbl : SafeAndBytes interp S pts pqxdhLabelBytes DY.Libsignal.PQXDH.pqxdhLabel :=
    sab_lit (ofByteArray_toUTF8_eq "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024")
      (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hwrlbl : SafeAndBytes interp S pts whisperRatchetBytes (lit "WhisperRatchet") :=
    sab_lit (ofByteArray_toUTF8_eq "WhisperRatchet")
      (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have ha2b : SafeAndBytes interp S pts spqrA2BBytes spqrA2B :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hb2a : SafeAndBytes interp S pts spqrB2ABytes spqrB2A :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hidx1 : SafeAndBytes interp S pts spqrIdx1Bytes (DY.Spqr.encodeSpqrIndexTerm 1) :=
    sab_lit rfl (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hb1 : SafeAndBytes interp S pts bs_b1 (litByte 1) := sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S pts bs_b2 (litByte 2) := sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S pts bs_b3 (litByte 3) := sab_lit_short (by decide) rfl
  have hb5 : SafeAndBytes interp S pts bs_b5 (litByte 5) := sab_lit_short (by decide) rfl
  have hikASk : SafeAndBytes interp S pts bs_ikASk (tRnd 0 32) :=
    sab_rand (tag := 1) (isPt := false) (by decide) hr0
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hikBSk : SafeAndBytes interp S pts bs_ikBSk (tRnd 5 32) :=
    sab_rand (tag := 2) (isPt := false) (by decide) hr5
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hspkBSk : SafeAndBytes interp S pts bs_spkBSk (tRnd 10 32) :=
    sab_rand (tag := 3) (isPt := false) (by decide) hr10
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hpqskB : SafeAndBytes interp S pts bs_pqskB (tRnd 16 64) :=
    sab_rand (tag := 4) (isPt := false) (by decide) hr16
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hekSk : SafeAndBytes interp S pts bs_ekSk (tRnd 22 32) :=
    sab_rand (tag := 5) (isPt := false) (by decide) hr22
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hkybEnt : SafeAndBytes interp S pts bs_kyberEnt (tRnd 23 32) :=
    sab_rand (tag := 6) (isPt := false) (by decide) hr23
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hdhsASk : SafeAndBytes interp S pts bs_dhsASk (tRnd 24 32) :=
    sab_rand (tag := 7) (isPt := false) (by decide) hr24
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hcoins1 : SafeAndBytes interp S pts bs_coins1 (tRnd 32 64) :=
    sab_rand (tag := 8) (isPt := false) (by decide) hr32
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hdhsBSk : SafeAndBytes interp S pts bs_dhsBSk (tRnd 38 32) :=
    sab_rand (tag := 9) (isPt := false) (by decide) (hr38.trans rngMsg39_eq_dhsBFast)
      (fun _ => rfl) (fun h => Bool.noConfusion h)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hpt1 : SafeAndBytes interp S pts bs_pt1 (tRnd 31 32) :=
    sab_rand (tag := 10) (isPt := true) (by decide) hr31
      (fun _ => rfl) (fun _ => hpt1_mem)
      (mem_csRands (by simp only [csRands, List.mem_cons, true_or, or_true]))
  have hikAPk := sab_dhPk bs_ikAPk hReal (tag := 11) hikASk hl0 (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hikBPk := sab_dhPk bs_ikBPk hReal (tag := 12) hikBSk hl5 (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hspkBPk := sab_dhPk bs_spkBPk hReal (tag := 13) hspkBSk hl10 (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hekPk := sab_dhPk bs_ekPk hReal (tag := 14) hekSk hl22 (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhsAPk := sab_dhPk bs_dhsAPk hReal (tag := 15) hdhsASk hl24 (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhsBPk := sab_dhPk bs_dhsBPk hReal (tag := 16) hdhsBSk hl38 (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hserA : SafeAndBytes interp S pts bs_serIkA stA0Pure.myIk :=
    sab_concat bs_serIkA hb5 hikAPk
      (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hserB : SafeAndBytes interp S pts bs_serIkB stA0Pure.peerIk :=
    sab_concat bs_serIkB hb5 hikBPk
      (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hkemPk_gam : gamma interp S gClean23209 (DY.PQKem.kemPk (tRnd 16 64)) = compKyberPk := by
    unfold gamma; rw [gamma'_kemPk]; dsimp only [opaqueNode]; rw [← gamma, hr16]; exact hkpk
  have hkemPk := sab_kemPk hkemPk_gam hpqskB
  obtain ⟨hkemCt, hkemSs⟩ := sab_kemEncap hReal (tagCt := 17) (tagSs := 18) hkemPk hkybEnt
    hlPk hl23 compKyberRow0_encaps_decaps.1 (fun _ => rfl) (fun _ => rfl)
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
    (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdh1 := sab_agree bs_dh1 hc hReal (tag := 19) hikASk hspkBSk hikAPk hspkBPk hl0 hl10
    (fun _ => rfl) (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdh2 := sab_agree bs_dh2 hc hReal (tag := 20) hekSk hikBSk hekPk hikBPk hl22 hl5
    (fun _ => rfl) (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdh3 := sab_agree bs_dh3 hc hReal (tag := 21) hekSk hspkBSk hekPk hspkBPk hl22 hl10
    (fun _ => rfl) (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhInit := sab_agree bs_dhInit hc hReal (tag := 22) hdhsASk hspkBSk hdhsAPk hspkBPk hl24 hl10
    (fun _ => rfl) (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hdhBob := sab_agree bs_dhBob hc hReal (tag := 23) hdhsBSk hdhsASk hdhsBPk hdhsAPk hl38 hl24
    (fun _ => rfl) (mem_csPksAndKem (by simp only [csPksAndKem, List.mem_cons, true_or, or_true]))
  have hikm3 := sab_concat bs_pqIkm3 hdh3 hkemSs
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hikm2 := sab_concat bs_pqIkm2 hdh2 hikm3
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hikm1 := sab_concat bs_pqIkm1 hdh1 hikm2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hikm := sab_concat bs_pqIkm hdisc hikm1
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpqPrk := sab_kdf bs_pqPrk hReal (tag := 24) hzero hikm (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpq1 := sab_concat bs_pq1 hpqlbl hb1
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hpq2 := sab_concat bs_pq2 hpqlbl hb2
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hpq3 := sab_concat bs_pq3 hpqlbl hb3
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hkeysRk : SafeAndBytes interp S pts bs_keysRk o1Pure.keys.rk :=
    sab_kdf bs_keysRk hReal (tag := 25) hpqPrk hpq1 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysC2 := sab_concat bs_keysC2 hkeysRk hpq2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysCk : SafeAndBytes interp S pts bs_keysCk o1Pure.keys.ck :=
    sab_kdf bs_keysCk hReal (tag := 26) hpqPrk hkeysC2 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysC3 := sab_concat bs_keysC3 hkeysCk hpq3
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hkeysPqr : SafeAndBytes interp S pts bs_keysPqr o1Pure.keys.pqr :=
    sab_kdf bs_keysPqr hReal (tag := 27) hpqPrk hkeysC3 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hwr1 := sab_concat bs_wr1 hwrlbl hb1
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hwr2 := sab_concat bs_wr2 hwrlbl hb2
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hstA0Prk := sab_kdf bs_stA0Prk hReal (tag := 28) hkeysRk hdhInit (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0Rk : SafeAndBytes interp S pts bs_stA0Rk stA0Pure.rk :=
    sab_kdf bs_stA0Rk hReal (tag := 29) hstA0Prk hwr1 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0C2 := sab_concat bs_stA0C2 hstA0Rk hwr2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0Cks : SafeAndBytes interp S pts bs_stA0Cks stA0Pure.cks :=
    sab_kdf bs_stA0Cks hReal (tag := 30) hstA0Prk hstA0C2 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA0Sid : SafeAndBytes interp S pts bs_stA0Sid stA0Pure.sid :=
    sab_concat bs_stA0Sid hdhsAPk hkeysRk
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hpqr_eq : bs_keysPqr = pqr_23209 := hkeysPqr.1.symm.trans hpqr_gam
  have hkeysPqr_pqr : SafeAndBytes interp S pts pqr_23209 o1Pure.keys.pqr := hpqr_eq ▸ hkeysPqr
  have hspqrA0 : SafeAndBytes interp S pts spqrA0_23209 stA0Pure.spqr :=
    sab_spqrInit hSpqr hkeysPqr_pqr ha2b
  have hspqrB0 : SafeAndBytes interp S pts spqrB0_23209 (DY.Spqr.spqrInit o1Pure.keys.pqr spqrB2A) :=
    sab_spqrInit hSpqr hkeysPqr_pqr hb2a
  have hspqrA1 : SafeAndBytes interp S pts spqrA1_23209 (stA1Pure 64).spqr :=
    sab_spqrSendState_direct hSpqr hspqrA0 hcoins1 realSpqrSendState_23209
  have hpqMsg1 : SafeAndBytes interp S pts pqMsg1_23209 (pqMsg1Pure 64) :=
    sab_spqrSendMsg_direct hSpqr hspqrA0 hcoins1 realSpqrSendMsg_23209
  have hspqrB1 : SafeAndBytes interp S pts
      (spqrRecvStateFast defaultKyberFuel spqrB0_23209 pqMsg1_23209) (stB1Pure 64).spqr :=
    sab_spqrRecvState hSpqr hspqrB0 hpqMsg1 cert_spqrRecvFuelOk_23209
  have hsalt1 : SafeAndBytes interp S pts bs_salt1 key0Pure :=
    sab_spqrChainKey hSpqr hkeysPqr ha2b hidx1
  have hseed1 : SafeAndBytes interp S pts bs_seed1 (kdfCk stA0Pure.cks).2 :=
    sab_kdf bs_seed1 hReal (tag := 31) hstA0Cks hb1 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstA1Cks : SafeAndBytes interp S pts bs_stA1Cks (stA1Pure 64).cks :=
    sab_kdf bs_stA1Cks hReal (tag := 32) hstA0Cks hb2 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  obtain ⟨htg40_ck, htg40_mk, htg40_iv⟩ := sab_trMsgKeys hReal
    (base := 40) (macBase := 44) (bsA := bs_serIkA) (bsB := bs_serIkB) (bsW := bs_wire1)
    (a := stA0Pure.myIk) (b := stA0Pure.peerIk) (w := (encSig1Pure 64).2.wire)
    hsalt1 hseed1 rfl rfl rfl rfl (fun _ hc => mem_csTrials (List.mem_append_left _ hc))
  obtain ⟨htg50_ck, htg50_mk, htg50_iv⟩ := sab_trMsgKeys hReal
    (base := 50) (macBase := 54) (bsA := bs_serIkA) (bsB := bs_serIkB) (bsW := bs_wire1)
    (a := stA0Pure.myIk) (b := stA0Pure.peerIk) (w := (encSig1Pure 64).2.wire)
    hzero hseed1 rfl rfl rfl rfl (fun _ hc => mem_csTrials (List.mem_append_right _ hc))
  have hct1 : SafeAndBytes interp S pts bs_ct1 (encSig1Pure 64).2.ciphertext :=
    sab_symEnc bs_ct1 hReal (tag := 33) htg40_ck htg40_iv hpt1 hlCk1 hlIv1 (fun _ => rfl)
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hwire1 : SafeAndBytes interp S pts bs_wire1 (encSig1Pure 64).2.wire :=
    sab_trWire hwire1_gam hdhsAPk.2 hct1.2 hpqMsg1.2
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have htg40_mac := sab_trialMac hReal (base := 40) (macBase := 44)
    htg40_mk hserA hserB hwire1 rfl rfl
    (fun _ hc => mem_csTrials (List.mem_append_left _ hc))
  have htg50_mac := sab_trialMac hReal (base := 50) (macBase := 54)
    htg50_mk hserA hserB hwire1 rfl rfl
    (fun _ hc => mem_csTrials (List.mem_append_right _ hc))
  have hmac1_eq_bs : computeMacBs (trMsgKeysMkBs bs_salt1 bs_seed1) bs_serIkA bs_serIkB bs_wire1 =
      mac1_23209 := htg40_mac.1.symm.trans hmac1_gam
  have hm1 : SafeAndBytes interp S pts bs_m1 (encMsg1Pure 64) :=
    sab_concat bs_m1 hwire1 htg40_mac
      (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
      (congrArg (bs_wire1 ++ ·) hmac1_eq_bs)
  have hstBPrk := sab_kdf bs_stBPrk hReal (tag := 34) hstA0Rk hdhBob (fun _ => rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hrkB1_raw := sab_kdf bs_rkB1 hReal (tag := 35) hstBPrk hwr1
    (fun _ => by unfold cleanShapeFn23209 cleanTagTerm23209; rw [stB1Pure_rk_eq]; rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hstBC2 := sab_concat bs_stBC2 hrkB1_raw hwr2
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hcksB1_raw := sab_kdf bs_cksB1 hReal (tag := 36) hstBPrk hstBC2
    (fun _ => by unfold cleanShapeFn23209 cleanTagTerm23209; rw [stB1Pure_cks_eq]; rfl)
    (mem_csPqxdhAndChains (by simp only [csPqxdhAndChains, List.mem_cons, true_or, or_true]))
  have hrkB1 : SafeAndBytes interp S pts bs_rkB1 (stB1Pure 64).rk :=
    sab_congr_term hrkB1_raw (stB1Pure_rk_eq 64)
  have hcksB1 : SafeAndBytes interp S pts bs_cksB1 (stB1Pure 64).cks :=
    sab_congr_term hcksB1_raw (stB1Pure_cks_eq 64)
  exact
    { zero32 := hzero, ikASk := hikASk, ikBSk := hikBSk, spkBSk := hspkBSk, pqskB := hpqskB,
      spkBPk := hspkBPk, serIkA := hserA, serIkB := hserB, ek := hekPk, ct := hkemCt,
      keysRk := hkeysRk, keysCk := hkeysCk, keysPqr := hkeysPqr, dhsASk := hdhsASk,
      dhsAPk := hdhsAPk, dhsBSk := hdhsBSk, stA0Rk := hstA0Rk, stA0Cks := hstA0Cks,
      stA0Sid := hstA0Sid, spqrA0 := hspqrA0, spqrA1 := hspqrA1, spqrB1 := hspqrB1,
      salt1 := hsalt1, seed1 := hseed1, stA1Cks := hstA1Cks, pt1 := hpt1, ct1 := hct1,
      wire1 := hwire1, m1 := hm1, rkB1 := hrkB1, cksB1 := hcksB1,
      tg40_ck := htg40_ck, tg40_mk := htg40_mk, tg40_iv := htg40_iv, tg40_mac := htg40_mac,
      tg50_ck := htg50_ck, tg50_mk := htg50_mk, tg50_iv := htg50_iv, tg50_mac := htg50_mac }

private theorem safeMemoReal_pqSecrets_23209 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {pts : List DY.Bytes}
    (hb : CleanBundle23209 interp S pts) :
    ∀ u ∈ pqSecrets7003,
      SafeMemoReal interp S gClean23209 pts (cleanShapeFn23209 interp S) master23209 u := by
  have hb0 : SafeAndBytes interp S pts bs_b0 (DY.Literal.literalToBytes ⟨#[0]⟩) :=
    sab_lit_short (by decide) rfl
  have hb1 : SafeAndBytes interp S pts bs_b1 (DY.Literal.literalToBytes ⟨#[1]⟩) :=
    sab_lit_short (by decide) rfl
  have halice : SafeAndBytes interp S pts aliceUtf8Fast (DY.Literal.literalToBytes "alice".toUTF8) :=
    sab_lit_short (by rw [alice_utf8_sizes.2]; decide) (ofByteArray_toUTF8_eq "alice")
  have hbob : SafeAndBytes interp S pts bobUtf8Fast (DY.Literal.literalToBytes "bob".toUTF8) :=
    sab_lit_short (by rw [bob_utf8_sizes.2]; decide) (ofByteArray_toUTF8_eq "bob")
  have hserF : (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize false =
      [DY.Literal.literalToBytes ⟨#[0]⟩] := bool_serialize_eq false
  have hserT : (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize true =
      [DY.Literal.literalToBytes ⟨#[1]⟩] := bool_serialize_eq true
  have h1 : DY.Comparse.serialize (⟨"alice", { kind := .identity, sk := tRnd 0 32 }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "alice".toUTF8,
         DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
        (tRnd 0 32) := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "alice".utf8ByteSize = 5 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
  have h2 : DY.Comparse.serialize (⟨"bob", { kind := .identity, sk := tRnd 5 32 }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "bob".toUTF8,
         DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
        (tRnd 5 32) := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
  have h3 : DY.Comparse.serialize (⟨"bob", { kind := .signedPrekey, sk := tRnd 10 32 }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "bob".toUTF8,
         DY.Literal.literalToBytes ⟨#[0]⟩, DY.Literal.literalToBytes ⟨#[1]⟩]
        (tRnd 10 32) := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
  have h4 : DY.Comparse.serialize (⟨"bob", { kind := .pqPrekey, sk := tRnd 16 64 }⟩ :
      DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        [DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[1]⟩,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩,
         DY.Literal.literalToBytes "bob".toUTF8,
         DY.Literal.literalToBytes ⟨#[1]⟩, DY.Literal.literalToBytes ⟨#[0]⟩]
        (tRnd 16 64) := by
    rw [serialize_local_pqxdh_eq_bridge]
    dsimp only [DY.Libsignal.PQXDH.KeyKind.toBits]
    rw [slowString_serialize_eq, show "bob".utf8ByteSize = 3 by decide]
    simp only [slowNat_serialize_succ, slowNat_serialize_zero, hserF, hserT,
      List.cons_append, List.nil_append]
  intro u hu
  simp only [pqSecrets7003, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rw [h1]
    exact (sab_concatPrefixes (psBs := secIkAPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons halice (.cons hb0 (.cons hb0 .nil))))))))) hb.ikASk
      (fun _ hc => mem_csSecrets (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))).2
  · rw [h2]
    exact (sab_concatPrefixes (psBs := secIkBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons hbob (.cons hb0 (.cons hb0 .nil))))))) hb.ikBSk
      (fun _ hc => mem_csSecrets (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))))).2
  · rw [h3]
    exact (sab_concatPrefixes (psBs := secSpkBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons hbob (.cons hb0 (.cons hb1 .nil))))))) hb.spkBSk
      (fun _ hc => mem_csSecrets (List.mem_append_left _ (List.mem_append_right _ hc)))).2
  · rw [h4]
    exact (sab_concatPrefixes (psBs := secPqskBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1
        (.cons hb0 (.cons hbob (.cons hb1 (.cons hb0 .nil))))))) hb.pqskB
      (fun _ hc => mem_csSecrets (List.mem_append_right _ hc))).2

private theorem safeMemoReal_allStates_23209 {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {pts : List DY.Bytes}
    (hb : CleanBundle23209 interp S pts) :
    SafeMemoReal interp S gClean23209 pts (cleanShapeFn23209 interp S) master23209
      (DY.Comparse.serialize (⟨"alice", stA0Pure⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S gClean23209 pts (cleanShapeFn23209 interp S) master23209
      (DY.Comparse.serialize (⟨"alice", stA1Pure 64⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S gClean23209 pts (cleanShapeFn23209 interp S) master23209
      (DY.Comparse.serialize (⟨"bob", stB1Pure 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", stA0Pure⟩)
      (cLast := { ratchetKey := o1Pure.spk, chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hb.spqrA0.2 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hb.serIkA.2
      · exact hb.serIkB.2
      · exact hb.stA0Rk.2
      · exact hb.dhsASk.2
      · exact hb.stA0Cks.2
      · exact hb.stA0Sid.2
    · intro c hcm; simp only [stA0Pure, aliceSt, List.mem_singleton] at hcm
      subst hcm; exact ⟨hb.spkBPk.2, hb.keysCk.2⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", stA1Pure 64⟩)
      (cLast := { ratchetKey := o1Pure.spk, chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr rfl) hb.spqrA1.2 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hb.serIkA.2
      · exact hb.serIkB.2
      · exact hb.stA0Rk.2
      · exact hb.dhsASk.2
      · exact hb.stA1Cks.2
      · exact hb.stA0Sid.2
    · intro c hcm; simp only [stA1Pure, encSt, stA0Pure, aliceSt, List.mem_singleton] at hcm
      subst hcm; exact ⟨hb.spkBPk.2, hb.keysCk.2⟩
  · refine safeMemoReal_trState_of_dr (ls₀ := ⟨"bob", stB1Pure 64⟩)
      (cLast := cB'Pure 64)
      rfl rfl (Or.inr rfl) (Or.inl rfl) hb.spqrB1.2 ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hb.serIkB.2
      · exact hb.serIkA.2
      · exact hb.rkB1.2
      · exact hb.dhsBSk.2
      · exact hb.cksB1.2
      · rw [stB1Pure_sid_eq]; exact hb.stA0Sid.2
    · intro c hcm; simp only [stB1Pure, List.mem_singleton] at hcm
      subst hcm
      refine ⟨hb.dhsAPk.2, ?_⟩
      rw [cB'Pure_chainKey_eq]; exact hb.stA1Cks.2

/-! ## 4. Call 1, `ReadCollisionCli`, Call 2, and Call 3 (`#39`) Non-Collision Theorems -/

theorem not_nextEventCollides_ev1_23209_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run evInit]) :
    ¬ NextEventCollides interp r S g ss vis [.run evInit] evSend := by
  intro hN
  exact not_collisionAfterExplainedPrefix_init_send_lt32_real hc hReal hwf rfl rfl
    (by dsimp only [evSend]; rw [ptB_eq_c1PtFast]; decide)
    ⟨[.run evInit], evSend, [], g, ss, vis, rfl, hex, hN⟩

theorem not_readCollisionCli_ssClean2_23209_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {evs : List CliEvent} :
    ¬ ReadCollisionCli interp r S g (ssClean2 64) evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, hss, _, _, _, hscol⟩
  have hm : m ∈ ssClean2 64 := by rw [hss]; simp
  simp only [ssClean2, m0Of, m1Clean, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact hscol

private theorem kyberSec_drop1_eq_compKyberSk : hbSetup.kyberSec.drop 1 = compKyberSk := by
  decide +kernel

private theorem hbSetup_kyberPk_eq : hbSetup.kyberPk = compKyberPk := by
  decide +kernel

theorem not_readCollisionCli_ssClean5_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {evs : List CliEvent}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r) :
    ¬ ReadCollisionCli interp r S gClean23209 (ssClean5 64) evs := by
  have hwf := hf.1.1.1
  have hReal := hf.1.2.2
  have ha : r.alice = "alice" := hf.2.2.1
  have hb : r.bob = "bob" := hf.2.2.2
  have hopk : r.withOpk = false := hf.1.1.2.1
  have hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk :=
    hf.1.1.2.2.2.2.2.2.2.2.2.2.1.trans hbSetup_kyberPk_eq
  have hsk : r.kyberSecB.drop 1 = compKyberSk := by
    rw [hf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact kyberSec_drop1_eq_compKyberSk
  obtain ⟨_, _, _, _, _, hr23, _, _, _, _⟩ := gamma_gClean23209_rands interp S
  rintro ⟨_, ev, _, ss₁, ss₂, m, vis₁, _, _, hss, _, _, _, hscol⟩
  dsimp only [ssClean5, ssClean3] at hss
  rcases ss₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp only [List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨rfl, _⟩; exact hscol
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨_, rfl, _⟩; exact hscol
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨rfl, rfl, rfl, _⟩
    have hrt : runTrace r [m0Of false, m1Clean 64] = t6Clean 64 :=
      runTrace_ssClean2 ha hb hopk 64
    rw [hrt] at hscol
    dsimp only [m2Clean, StepReadsCollisionOn] at hscol
    have hs26 : (t6Clean 64).getMessageSentAt Symbolic.Proofs.Tests.Shared.Composed.HonestSession.mh1.ct =
        some o1Pure.ct :=
      getMessageSentAt_le (m1Clean_props 64).2.2.2.2.1 t5_sent_25_26.2
    have hct_eq_pq : o1Pure.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (tRnd 23 32)).1 := by
      dsimp only [o1Pure, DY.Libsignal.PQXDH.aliceAgreement,
        DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm]
      rw [setupPublic_6_bridge r hwf.1]; rfl
    exact not_stepReadsCollisionOn_bobStart_compKyberRow0 hReal
      (fun ct hget _ => by
        rw [hs26] at hget; injection hget with hct; exact hct.symm.trans hct_eq_pq)
      hpk hsk hr23 hscol
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨_, _, _, rfl, _⟩; exact hscol
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss
    rcases hss with ⟨_, _, _, _, rfl, _⟩; exact hscol
  · simp at hss

private theorem bobTrials_t6Clean_23209 {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    bobTrials r (t6Clean 64) pSent23209 (xClean 64) (encSig1Pure 64).2 = [] ∨
    ∃ own : List DY.Bytes,
      (∀ k ∈ own, k ∈ ([DY.Spqr.zeroKey, key0Pure] : List DY.Bytes)) ∧
      bobTrials r (t6Clean 64) pSent23209 (xClean 64) (encSig1Pure 64).2 =
        [{ peerIk := stA0Pure.myIk
           myIk := stA0Pure.peerIk
           extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr,
                     stA0Pure.cks, (stA1Pure 64).cks]
           ownSalts := own
           seed? := some (kdfCk stA0Pure.cks).2 }] := by
  have hp_opk : pSent23209.preKeyId = none := cert_pSent23209_props.2.1
  have hp_idx : DY.Libsignal.Composed.Refinement.preKeySpqrIndex pSent23209 = 1 := by
    have hbeq : (DY.Libsignal.Composed.Refinement.preKeySpqrIndex pSent23209 == 1) = true := by
      rfl_kernel
    exact beq_iff_eq.mp hbeq
  unfold bobTrials
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm
  rw [hp_opk, hp_idx,
      setupSecret_eq_r0 ha hb hopk 1, setupSecret_eq_r0 ha hb hopk 2,
      setupSecret_eq_r0 ha hb hopk 4,
      setupPublic_eq_r0 ha hb hopk 0, setupPublic_eq_r0 ha hb hopk 2]
  dsimp only
  split
  · exact Or.inl rfl
  · right
    have hp0 : setupPublic Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.r0 0 =
        dhPk (tRnd 0 32) := setupPublic_0_bridge _ (by show "alice" ≠ "bob"; decide)
    have hp2 : setupPublic Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.r0 2 =
        dhPk (tRnd 5 32) := setupPublic_2_bridge _ (by show "alice" ≠ "bob"; decide)
    have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq
      Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.r0
      (by show "alice" ≠ "bob"; decide)
    have hs1 : setupSecret Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.r0 1 =
        tRnd 5 32 := by unfold setupSecret; rw [hsr]; rfl
    have hs2 : setupSecret Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.r0 2 =
        tRnd 10 32 := by unfold setupSecret; rw [hsr]; rfl
    have hs4 : setupSecret Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.r0 4 =
        tRnd 16 64 := by unfold setupSecret; rw [hsr]; rfl
    rw [hp0, hp2, hs1, hs2, hs4]
    have hct : (xClean 64).ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).1 := rfl
    have hss : (errToOption (DY.PQKem.kemDecap (tRnd 16 64) (xClean 64).ct)).getD
        (DY.PQKem.kemRejKey (tRnd 16 64) (xClean 64).ct) =
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 := by
      rw [hct, kemDecap_kemEncap]; rfl
    rw [hss]
    have hkeys : pqxdhKdf (pqxdhIkm
        (agree (dhPk (tRnd 0 32)) (tRnd 10 32))
        (agree (xClean 64).ek (tRnd 5 32))
        (agree (xClean 64).ek (tRnd 10 32))
        (Option.map (agree (xClean 64).ek) none)
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2) = o1Pure.keys := by
      dsimp only [xClean, o1Pure, Option.map_none, DY.Libsignal.PQXDH.aliceAgreement]
      rw [agree_comm (tRnd 0 32) (tRnd 10 32),
          agree_comm (tRnd 22 32) (tRnd 5 32),
          agree_comm (tRnd 22 32) (tRnd 10 32)]
    rw [hkeys]
    have hc : (createChain o1Pure.keys.rk (encSig1Pure 64).2.ratchetKey (tRnd 10 32)).2 =
        stA0Pure.cks := by
      show (createChain o1Pure.keys.rk (dhPk (tRnd 24 32)) (tRnd 10 32)).2 =
        (createChain o1Pure.keys.rk (dhPk (tRnd 10 32)) (tRnd 24 32)).2
      rw [createChain_comm]
    rw [hc]
    have hcnt : (encSig1Pure 64).2.counter = 0 := rfl
    rw [hcnt]
    dsimp only [consumeMessageKey, skippedSeeds, List.append_nil]
    refine ⟨_, fun k hk => ?_, rfl⟩
    rcases hrec : DY.Spqr.spqrRecv (DY.Spqr.spqrInit o1Pure.keys.pqr spqrB2A)
        (encSig1Pure 64).2.pqRatchet 1 with _ | ⟨st', ownK⟩ <;> rw [hrec] at hk
    · cases hk
    · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hk
      subst hk
      have hown := spqrRecv_spqrInit_spqrB2A_eq_bridge hrec
      simp only [show (1 : UInt32) ≠ 0 by decide, ↓reduceIte] at hown
      rw [hown]; exact List.mem_cons_of_mem _ List.mem_cons_self

private theorem not_bobStartCollides_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S gClean23209
        (runTrace r (ssClean2 64)) (visClean2 64) (honestSaltsOf r (ssClean2 64))
        pSent23209 (xClean 64) := by
  have hwf := hf.1.1.1
  have hc : ExternContractsHoldCli interp := hf.1.2.1
  have hReal : RealPrimsMatch interp := hf.1.2.2
  have ha : r.alice = "alice" := hf.2.2.1
  have hb : r.bob = "bob" := hf.2.2.2
  have hopk : r.withOpk = false := hf.1.1.2.1
  have hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk :=
    hf.1.1.2.2.2.2.2.2.2.2.2.2.1.trans hbSetup_kyberPk_eq
  have hsk : r.kyberSecB.drop 1 = compKyberSk := by
    rw [hf.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact kyberSec_drop1_eq_compKyberSk
  obtain ⟨_, _, _, _, _, hr23, _, _, _, _⟩ := gamma_gClean23209_rands interp S
  have hct_eq_pq : (xClean 64).ct = (DY.PQKem.kemEncap r.pqpkPubTerm (tRnd 23 32)).1 := by
    dsimp only [xClean, o1Pure, DY.Libsignal.PQXDH.aliceAgreement,
      DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm]
    rw [setupPublic_6_bridge r hwf.1]; rfl
  let pts : List DY.Bytes := [tRnd 31 32]
  have hbun := mkCleanBundle23209 (pts := pts) hc hReal hSpqr hkpk List.mem_cons_self
  obtain ⟨hstA0_sm, hstA1_sm, _⟩ := safeMemoReal_allStates_23209 hbun
  have hsec_sm := safeMemoReal_pqSecrets_23209 hbun
  have hPref : ∀ t ∈ prefixTerms r (t6Clean 64) (visClean2 64),
      SafeMemoReal interp S gClean23209 (plaintextTerms (visClean2 64) ++ [])
        (cleanShapeFn23209 interp S) master23209 t := by
    rw [plaintextTerms_visClean2, List.append_nil]
    intro t ht
    dsimp only [prefixTerms, principalTerms] at ht
    rw [sendTerms_visClean2, storedStates_t6Clean ha hb hopk, storedSecrets_t6Clean,
        plaintextTerms_visClean2] at ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsec) | hpt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsnd
      rcases hsnd with rfl | rfl | rfl
      · exact hbun.ek.2
      · exact hbun.ct.2
      · exact hbun.m1.2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl
      · exact hstA0_sm
      · exact hstA1_sm
    · exact hsec_sm t hsec
    · simp only [List.mem_singleton] at hpt; subst hpt; exact hbun.pt1.2
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  have hparse : parseTrSignalMsg (xClean 64).msg = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  rw [hparse]; dsimp only
  rw [runTrace_ssClean2 ha hb hopk, honestSaltsOf_ssClean2 ha hb hopk]
  rintro (hkm | hmemo | hmac)
  · exact not_kyberMismatchOn_compKyberRow0 hReal hct_eq_pq hpk hsk hr23 hkm
  · rcases bobTrials_t6Clean_23209 ha hb hopk with hnil | ⟨own, _, hsingleton⟩
    · rw [hnil, List.flatMap_nil, List.append_nil] at hmemo
      refine not_memoCollisionOn_of_safeMemoReal masterCandOk_master23209 hPref ?_ hmemo
      rw [plaintextTerms_visClean2, List.append_nil]
      intro t ht
      simp only [xClean, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact hbun.ek.2
      · exact hbun.ct.2
      · exact hbun.m1.2
    · rw [hsingleton] at hmemo
      refine not_memoCollisionOn_of_safeMemoReal masterCandOk_master23209 hPref ?_ hmemo
      rw [plaintextTerms_visClean2, List.append_nil]
      intro t ht
      simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | hdec0 |
        rfl | rfl | rfl | rfl | hdec1
      · exact hbun.ek.2
      · exact hbun.ct.2
      · exact hbun.m1.2
      · exact hbun.keysRk.2
      · exact hbun.keysCk.2
      · exact hbun.keysPqr.2
      · exact hbun.stA0Cks.2
      · exact hbun.stA1Cks.2
      · exact hbun.tg50_ck.2
      · exact hbun.tg50_mk.2
      · exact hbun.tg50_iv.2
      · exact hbun.tg50_mac.2
      · rw [symDec_symEnc_mem_eq hdec0]; exact hbun.pt1.2
      · exact hbun.tg40_ck.2
      · exact hbun.tg40_mk.2
      · exact hbun.tg40_iv.2
      · exact hbun.tg40_mac.2
      · rw [symDec_symEnc_mem_eq hdec1]; exact hbun.pt1.2
  · rcases bobTrials_t6Clean_23209 ha hb hopk with hnil | ⟨own, hown_sub, hsingleton⟩
    · rw [hnil] at hmac
      rcases hmac with ⟨_, hctx, _⟩ | ⟨_, hctx, _⟩ <;> cases hctx
    · rw [hsingleton] at hmac
      rcases hmac with
        ⟨ctx, hctx, seed, hseed, k, hk, _, _, hne⟩ |
        ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hseedNe, _⟩
      · rcases List.mem_singleton.mp hctx with rfl
        exact hne k (hown_sub k hk) rfl
      · rcases List.mem_singleton.mp hctx with rfl
        rcases List.mem_singleton.mp hctx₀ with rfl
        cases hseed.symm.trans hseed₀
        exact hseedNe rfl

theorem not_nextEventCollides_ev2_23209_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinnedSpec hbSetup (interp, W) r)
    (hSpqr : RealSpqrSemantics S)
    (hex : Explains interp r S g ss vis [.run evInit, .run evSend]) :
    ¬ NextEventCollides interp r S g ss vis [.run evInit, .run evSend] (evRecv sentWireBytes) := by
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean23209 hf hex.1
  have hhd : sentWireFast.head? = some wirePrekeyTag := by rfl_kernel
  obtain ⟨body, hcons⟩ : ∃ body, sentWireFast = wirePrekeyTag :: body :=
    ⟨_, eq_cons_tail_of_head? hhd⟩
  have hin : (evRecv sentWireBytes).input = wirePrekeyTag :: body :=
    sentWireBytes_eq.trans hcons
  have hp : parsePreKeyWire (wirePrekeyTag :: body) = some pSent23209 := by
    rw [← hcons]; unfold sentWireFast; rw [← sentWireBytes_eq]; exact parse_sentWireBytes
  exact not_nextEventCollides_accepted_prekey rfl hin hp
    (not_knownBaseKeyOn_of_no_recv hf.1.1.1 hex rfl)
    (not_preKeyStartCollidesOrRejects_of_clean
      (explains_clean2_23209_real hf hSpqr hex.1)
      not_readCollisionCli_ssClean2_23209_real
      (by rw [← hcons]; unfold sentWireFast; rw [← sentWireBytes_eq, runTrace_ssClean2 hf.2.2.1 hf.2.2.2 hf.1.1.2.1]
          exact xClean_mem_23209_real hf hSpqr hkpk)
      (not_bobStartCollides_23209_real hf hSpqr hkpk))

/-! ## 5. Call 3 (`#39`) Forged `0x04` `Whisper` Representation & Non-Collision -/

@[expose] def wMut3_23209 : DY.Bytes :=
  DY.TrWire.trWireMsg 0 (dhPk (tRnd 24 32)) 1 0 (litOf ct3Fast_n39) (litOf pq3Fast_n39)
    DY.TrWire.canonicalVariation

@[expose] def tMut3_23209 : DY.Bytes := DY.Concat.concat wMut3_23209 (litOf mac3Fast_n39)

@[expose] def msgMut3_23209 : TRSignalMsg where
  wire := wMut3_23209
  mac := litOf mac3Fast_n39
  version := 0
  ratchetKey := dhPk (tRnd 24 32)
  counter := 1
  ciphertext := litOf ct3Fast_n39
  pqRatchet := litOf pq3Fast_n39

private theorem parseTrSignalMsg_tMut3_23209 : parseTrSignalMsg tMut3_23209 = some msgMut3_23209 := by
  have hm : (litOf mac3Fast_n39).length = DY.Trunc.trunc8Length := by
    rw [show litOf mac3Fast_n39 = DY.Literal.literalToBytes ⟨(mac3Fast_n39.map UInt8.ofBitVec).toArray⟩ from rfl,
        DY.Literal.length_literalToBytes]
    decide +kernel
  have hl : (DY.Concat.concat wMut3_23209 (litOf mac3Fast_n39)).length - DY.Trunc.trunc8Length =
      wMut3_23209.length := by simp [DY.Concat.length_concat, hm]
  unfold tMut3_23209 parseTrSignalMsg
  simp only [hl, DY.Concat.split_concat]
  unfold wMut3_23209
  simp only [bind, Option.bind, DY.TrWire.trWireMsgFields?_trWireMsg]
  rfl

private theorem cert_tMut3_wire_ok :
    (trWireBytes [] DY.TrWire.canonicalVariation
      { version := (0 : UInt8).toNat
        ratchetKey := bs_dhsAPk
        counter := (1 : UInt32).toNat
        previousCounter := (0 : UInt32).toNat
        ciphertext := ct3Fast_n39 }
      pq3Fast_n39 == wire3Fast_n39) &&
    (body3Fast_n39 == wire3Fast_n39 ++ mac3Fast_n39) &&
    (body3Fast_n39.take (body3Fast_n39.length - 8) == wire3Fast_n39) &&
    (body3Fast_n39.drop (body3Fast_n39.length - 8) == mac3Fast_n39) &&
    ((SignalMessage.tryFrom protoSignalCodec body3Fast_n39).isOk == false) = true := by
  rfl_kernel

private theorem sab_tMut3_23209 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes}
    (hdhsAPk : SafeAndBytes interp S pts bs_dhsAPk (dhPk (tRnd 24 32))) :
    SafeAndBytes interp S pts wire3Fast_n39 wMut3_23209 ∧
    SafeAndBytes interp S pts body3Fast_n39 tMut3_23209 := by
  have hcw := cert_tMut3_wire_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hcw
  rcases hcw with ⟨⟨⟨⟨htrw_eq, hbody_eq⟩, _⟩, _⟩, _⟩
  have hct3 : SafeAndBytes interp S pts ct3Fast_n39 (litOf ct3Fast_n39) :=
    sab_litOf (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hpq3 : SafeAndBytes interp S pts pq3Fast_n39 (litOf pq3Fast_n39) :=
    sab_litOf (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have hmac3 : SafeAndBytes interp S pts mac3Fast_n39 (litOf mac3Fast_n39) :=
    sab_litOf (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have haddr : gClean23209.addr wMut3_23209 = [] := by
    dsimp only [gClean23209, wMut3_23209]; rw [isVer4Wire_trWireMsg]; rfl
  have hγw : gamma interp S gClean23209 wMut3_23209 = wire3Fast_n39 := by
    unfold wMut3_23209 gamma
    rw [gamma'_trWireMsg interp S gClean23209]
    dsimp only [node]
    change trWireBytes (gClean23209.addr wMut3_23209) DY.TrWire.canonicalVariation
      { version := (0 : UInt8).toNat
        ratchetKey := gamma interp S gClean23209 (dhPk (tRnd 24 32))
        counter := (1 : UInt32).toNat
        previousCounter := (0 : UInt32).toNat
        ciphertext := gamma interp S gClean23209 (litOf ct3Fast_n39) }
      (gamma interp S gClean23209 (litOf pq3Fast_n39)) = wire3Fast_n39
    rw [haddr, hdhsAPk.1, hct3.1, hpq3.1]
    exact htrw_eq
  have hw := sab_trWire hγw hdhsAPk.2 hct3.2 hpq3.2
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true]))
  have ht := sab_concat body3Fast_n39 hw hmac3
    (mem_csLits (by simp only [csLits, List.mem_cons, true_or, or_true])) hbody_eq.symm
  exact ⟨hw, ht⟩

theorem tMut3_mem_recvReps_clean5_23209_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} (hc : ExternContractsHoldCli interp)
    (hReal : RealPrimsMatch interp) (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk) :
    tMut3_23209 ∈ recvRepresentationsOn interp S gClean23209 (t9Clean 64) body3Fast_n39 := by
  have hbun := mkCleanBundle23209 (pts := [tRnd 31 32]) hc hReal hSpqr hkpk List.mem_cons_self
  obtain ⟨hw3, ht3⟩ := sab_tMut3_23209 hbun.dhsAPk
  have hcw := cert_tMut3_wire_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hcw
  rcases hcw with ⟨⟨⟨⟨_, _⟩, htake3⟩, hdrop3⟩, hbad3⟩
  have hle69 : t6Clean 64 ≤ t9Clean 64 :=
    DY.Trace.le_trans _ _ _ (t6Clean_le_t7Clean 64)
      (DY.Trace.le_trans _ _ _ (t7Clean_le_t8Clean 64) (t8Clean_le_t9Clean 64))
  have h37 : (t6Clean 64).getMessageSentAt 37 = some (encMsg1Pure 64) := by
    have hls := lastSent_t5_t6Clean 64
    unfold lastSent at hls
    rw [t6Clean_length, if_pos' (by rw [t5_length]; omega)] at hls
    exact hls
  have hk1 : (encMsg1Pure 64).AttackerKnows (t9Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle69 h37)
  have hsp := DY.Concat.attacker_knows_split (encMsg1Pure 64)
    (encSig1Pure 64).2.wire.length (t9Clean 64) hk1
  rw [show encMsg1Pure 64 = DY.Concat.concat (encSig1Pure 64).2.wire (encSig1Pure 64).2.mac
      from rfl, DY.Concat.split_concat] at hsp
  have hargs := DY.TrWire.attacker_knows_trWireMsg_args messageVersion (dhPk (tRnd 24 32)) 0 0
    (encSig1Pure 64).2.ciphertext (pqMsg1Pure 64) DY.TrWire.canonicalVariation
    (t9Clean 64) hsp.1
  have hkw3 : wMut3_23209.AttackerKnows (t9Clean 64) :=
    DY.TrWire.attacker_knows_trWireMsg 0 (dhPk (tRnd 24 32)) 1 0
      (litOf ct3Fast_n39) (litOf pq3Fast_n39) DY.TrWire.canonicalVariation (t9Clean 64)
      hargs.1
      (DY.Literal.attacker_knows_literalToBytes ⟨(ct3Fast_n39.map UInt8.ofBitVec).toArray⟩ _)
      (DY.Literal.attacker_knows_literalToBytes ⟨(pq3Fast_n39.map UInt8.ofBitVec).toArray⟩ _)
  have hknow : tMut3_23209.AttackerKnows (t9Clean 64) :=
    DY.Concat.attacker_knows_concat _ _ _ hkw3
      (DY.Literal.attacker_knows_literalToBytes ⟨(mac3Fast_n39.map UInt8.ofBitVec).toArray⟩ _)
  refine ⟨hknow, ht3.1, by rw [parseTrSignalMsg_tMut3_23209]; rfl, ?_⟩
  intro msg hparse
  rw [parseTrSignalMsg_tMut3_23209] at hparse; injection hparse with hparse; subst hparse
  refine ⟨?_, ?_, ?_, ?_⟩
  · change gamma interp S gClean23209 wMut3_23209 = body3Fast_n39.take (body3Fast_n39.length - 8)
    rw [hw3.1, htake3]
  · change gamma interp S gClean23209 (litOf mac3Fast_n39) = body3Fast_n39.drop (body3Fast_n39.length - 8)
    rw [gamma_litOf_eq, hdrop3]
  · unfold DY.Libsignal.Composed.Refinement.spqrHeaded
    dsimp only [msgMut3_23209, litOf, DY.Literal.literalToBytes, DY.Literal.Literal.SubF.pack]
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none (F₁ := DY.Literal.Literal.SubF) (F₂ := DY.Spqr.InitState.SubF),
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none (F₁ := DY.Literal.Literal.SubF) (F₂ := DY.Spqr.SendState.SubF),
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none (F₁ := DY.Literal.Literal.SubF) (F₂ := DY.Spqr.SendKey.SubF),
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none (F₁ := DY.Literal.Literal.SubF) (F₂ := DY.Spqr.SendMsg.SubF),
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none (F₁ := DY.Literal.Literal.SubF) (F₂ := DY.Spqr.RecvState.SubF),
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none (F₁ := DY.Literal.Literal.SubF) (F₂ := DY.Spqr.RecvKey.SubF),
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none (F₁ := DY.Literal.Literal.SubF) (F₂ := DY.Spqr.ChainKey.SubF)]
    rfl
  · intro m hm; rw [hm] at hbad3; cases hbad3

theorem not_recvCollisionOn_tMut3_clean5_23209_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    ¬ RecvCollisionOn interp r S gClean23209 (t9Clean 64) (visClean5 64)
        [DY.Spqr.zeroKey, key0Pure] tMut3_23209 := by
  have hbun := mkCleanBundle23209 (pts := [tRnd 31 32]) hc hReal hSpqr hkpk List.mem_cons_self
  obtain ⟨hstA0_sm, hstA1_sm, hstB1_sm⟩ := safeMemoReal_allStates_23209 hbun
  have hsec_sm := safeMemoReal_pqSecrets_23209 hbun
  obtain ⟨_, ht3⟩ := sab_tMut3_23209 hbun.dhsAPk
  unfold RecvCollisionOn; dsimp only
  rw [parseTrSignalMsg_tMut3_23209]; dsimp only
  have hwt : whisperTrials interp r S gClean23209 (t9Clean 64) msgMut3_23209 = [] := rfl
  rw [hwt]
  rintro (hmemo | hmac)
  · refine not_memoCollisionOn_of_safeMemoReal
      (shapeFn := cleanShapeFn23209 interp S) masterCandOk_master23209 ?_ ?_ hmemo
    · rw [plaintextTerms_visClean5, List.append_nil]
      intro t ht
      dsimp only [prefixTerms, principalTerms] at ht
      rw [sendTerms_visClean5, storedStates_t9Clean ha hb hopk, storedSecrets_t9Clean,
          plaintextTerms_visClean5] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hsnd
        rcases hsnd with rfl | rfl | rfl
        · exact hbun.ek.2
        · exact hbun.ct.2
        · exact hbun.m1.2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl | rfl
        · exact hstA0_sm
        · exact hstA1_sm
        · exact hstB1_sm
      · exact hsec_sm t hsec
      · simp only [List.mem_singleton] at hpt; subst hpt; exact hbun.pt1.2
    · rw [plaintextTerms_visClean5, List.append_nil]
      intro t ht
      simp only [List.flatMap_nil, List.mem_singleton] at ht
      subst ht; exact ht3.2
  · rcases hmac with ⟨_, hmem, _⟩ | ⟨_, hmem, _⟩ <;> cases hmem

private theorem storedRatchetKeys_of_noSkippedKeys {r : ProtocolSetup} {tr : ExecTrace}
    (hno : NoSkippedKeys tr) (msg : TRSignalMsg) :
    storedRatchetKeys r tr msg =
      (availableStates r tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey) := by
  unfold storedRatchetKeys
  refine List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)
  rcases he : tr.getEventAt TREvent i with _ | e
  · rfl
  · cases e with
    | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
    | _ => rfl

theorem not_reselectCollisionOn_tMut3_clean5_23209_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hkpk : S.kemPk (fillFresh 16 64) = compKyberPk)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false) :
    ¬ ReselectCollisionOn interp r S gClean23209 (t9Clean 64) (visClean5 64)
        [DY.Spqr.zeroKey, key0Pure] tMut3_23209 := by
  have hl := cert_lengths_23209
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hl
  have hspk_ne : bs_spkBPk ≠ bs_dhsAPk := hl.2
  have hbun := mkCleanBundle23209 (pts := [tRnd 31 32]) hc hReal hSpqr hkpk List.mem_cons_self
  rintro ⟨msg, hparse, rk, hrk, hgamEq, hrkNe, _⟩
  rw [parseTrSignalMsg_tMut3_23209] at hparse; injection hparse with hparse; subst hparse
  rw [storedRatchetKeys_of_noSkippedKeys (noSkippedKeys_t9Clean 64)] at hrk
  have hav : availableStates r (t9Clean 64) = [stA0Pure, stA1Pure 64, stB1Pure 64] := by
    unfold availableStates; rw [storedStates_t9Clean ha hb hopk]; rfl
  rw [hav] at hrk
  simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, List.map,
    stA0Pure, stA1Pure, stB1Pure, cB'Pure, encSt,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ratchetState,
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.cBPure, aliceSt, o1Pure,
    List.mem_cons, List.not_mem_nil, or_false] at hrk
  have hmrk : msgMut3_23209.ratchetKey = dhPk (tRnd 24 32) := rfl
  have hspk10 : gamma interp S gClean23209 (dhPk (tRnd 10 32)) = bs_spkBPk := hbun.spkBPk.1
  rw [hmrk] at hgamEq hrkNe
  rcases hrk with rfl | rfl | rfl
  · rw [hspk10, hbun.dhsAPk.1] at hgamEq; exact hspk_ne hgamEq
  · rw [hspk10, hbun.dhsAPk.1] at hgamEq; exact hspk_ne hgamEq
  · exact hrkNe rfl

end Symbolic.BugInjection.Proofs.NaturalRealCommon.RecvNoCollision23209Real
