/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel -- proof-setup: allow-public-import
import Init.Data.Repr
import LibsignalBinary.UntrustedSpecs.SignalSession.PqClosure

/-!
# Flat CLI Model Step Equations and `PqxdhPartyInSpecDomain` for Calls 0..8

Provides closed-form `PqParty`, `PreKeyMessageFields`, and whisper message states across Calls 0..8
(reusing `HandshakeModel` for the shared `withOpk = false` initial/call-0/call-1 states), model
step equations with universal `UnreachedPqxdhPrimitives` independence, and `PqxdhPartyInSpecDomain`
well-formedness witnesses.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04

set_option maxRecDepth 200000

open DY.Libsignal (HwBytes)
open CryptoGames.LibsignalSession (GhostState SignalMessage SessionState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E
  (PreKeyBundleFields PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
   ReachablePqxdhSession pqxdhSpqrSession pqxdhSessionParams
   wirePrekey wireWhisper encodeRecordUnderExtras)
open CryptoVerification.SignalSession
  (PqParty pqSendModel pqRecvPrekeyModel pqRecvWhisperModel PqSessionMatches
   PqxdhPartyInSpecDomain fileCapBytes)
open Symbolic.Proofs.Tests.Refinement.Cli.NonVacuityHelpers (nvX)
open Symbolic.Proofs.Tests.CliNonvacuity.Witness (myParams pt0 pt1 ptReply0 pt2)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDefs
  (cSend0 cSend1 cSendReply0 cSend2 rc3Bytes rc4Bytes rc6Bytes rc8Bytes rc3 rc4 rc6 rc8)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeModel
  (pubVec32 privVec32 idPubA_vec idPubB_vec spkPubB_vec basePubA_vec
   ephPubA_vec ephPrivA_vec kyberCt0_vec pkAddrMid
   pqHdrA0 pqCore pqKey2 pqKey3 pqPairs pqEpochTail pqB1 ckrA1 cksA2
   pqRecvPrekeyModel_congr_extras acceptKeys_eq_fast eq_of_decReprOut
   sendStep_eq markKyberUsed_stB0 mkWfPq_some reachPq_of_pqSendModel
   reachPq_of_pqRecvPrekeyFresh reachPq_of_pqRecvWhisperModel
   encodeDir_stA0_le_cap encodeDir_stB1Base_le_cap reachPq_A2_ex)

/-! ## Shared Initial / Calls 0..1 States (Delegated to `HandshakeModel false`) -/

abbrev stA0_cli : PqParty := HandshakeModel.stA0_cli false
abbrev stA1_cli : PqParty := HandshakeModel.stA1_cli false
abbrev stA2_cli : PqParty := HandshakeModel.stA2_cli false
abbrev stB0_cli : PqParty := HandshakeModel.stB0_cli false
abbrev stB0Marked : PqParty := HandshakeModel.stB0Marked false
abbrev bE_cli : PreKeyBundleFields := HandshakeModel.bE_cli false
abbrev x_A : RecordExtras := HandshakeModel.x_A false
abbrev x_B : RecordExtras := HandshakeModel.x_B false
abbrev g_A1 : GhostState HwBytes := HandshakeModel.g_A1 false
abbrev g_A2 : GhostState HwBytes := HandshakeModel.g_A2 false
abbrev pkMsg0 : PreKeyMessageFields := HandshakeModel.pkMsg0 false
abbrev wire0 : HwBytes := HandshakeModel.wire0 false
abbrev rck_A0 : BitVec 256 := ckrA1 false

theorem keyToBytes32_rc3 : CryptoGames.HMAC.keyToBytes32 rc3 = rc3Bytes := by decide
theorem keyToBytes32_rc4 : CryptoGames.HMAC.keyToBytes32 rc4 = rc4Bytes := by decide
theorem keyToBytes32_rc6 : CryptoGames.HMAC.keyToBytes32 rc6 = rc6Bytes := by decide
theorem keyToBytes32_rc8 : CryptoGames.HMAC.keyToBytes32 rc8 = rc8Bytes := by decide

/-! ## Closed-Form States and Messages for Calls 2..8 -/

@[expose] def ephPubB1_vec : List.Vector (BitVec 8) 32 := pubVec32 51#8 46#8
@[expose] def ephPrivB1_vec : List.Vector (BitVec 8) 32 := privVec32 40#8 46#8 110#8
@[expose] def ephPubA2_vec : List.Vector (BitVec 8) 32 := pubVec32 75#8 66#8
@[expose] def ephPrivA2_vec : List.Vector (BitVec 8) 32 := privVec32 64#8 66#8 66#8
@[expose] def ephPubB2_vec : List.Vector (BitVec 8) 32 := pubVec32 91#8 84#8
@[expose] def ephPrivB2_vec : List.Vector (BitVec 8) 32 := privVec32 80#8 84#8 84#8

@[expose] def sck_A3 : BitVec 256 :=
  0x5dd0eddedcf675024cd6fde3750167619d982d98e7e4755f50140ab3c2b417a7#256
@[expose] def rk_B1 : BitVec 256 :=
  0x7fb71aa800bdaa0dbb37de6d53b37a3edc209417b90a792ae252c62e8e4e440f#256
@[expose] def sck_B1 : BitVec 256 :=
  0x7593dd6d4622b1c06b6670dd81c8a7202144992c94cc3a89c2d63acce143c6ed#256
@[expose] def sck_B3 : BitVec 256 :=
  0x95479db99239deb5bddd99408977f2b6ea42df0e7a8d8a7b1079a874086dd6c0#256
@[expose] def rk_A4 : BitVec 256 :=
  0x44e4f84ffd90d8800d4d8b91039632cfeb32725e578df3d666e2c8aabc0b62a9#256
@[expose] def sck_A4 : BitVec 256 :=
  0x47a3db2d8eb35182ee2398cdf1f9870ed17e882d61a17891db720fbde2e78fdd#256
@[expose] def sck_A5 : BitVec 256 :=
  0xe3309b6157cdf693be6f31b194088ba205d6552304496f6862589e074dbf4581#256
@[expose] def rk_B4 : BitVec 256 :=
  0xab54929c69403cc3b8675a5538b2710f5eb07988b97c8643cbc08881cb1f5566#256
@[expose] def sck_B4 : BitVec 256 :=
  0x715875eb60c2f2e5e8d58b6b9c49546aa54339febc75d388bd21c23fc7c8c901#256

@[expose] def k1_2 : HwBytes :=
  hex% "51cd34e9a0731541037c25003cbb7ee03e249f230ba986b6436f318e951a7ee9"
@[expose] def k2_1 : HwBytes :=
  hex% "f8a3cbfff3ff43c5cf132ee9fde3edf91059bf54c81a0681a29d78c3e2ecd88f"
@[expose] def k1_3 : HwBytes :=
  hex% "bc112fa972a6c40f6aa5e64f6b3b20628306d1a2e7da1d3c315056156c421d23"

@[expose] def pqB2Tail : HwBytes :=
  hex% "32001af40132f1010a48" ++ pqCore false ++ hex% "12a40108301010" ++
  (List.replicate 16 (hex% "1a080000000000010000")).flatten

@[expose] def pqA3_state : HwBytes :=
  pqHdrA0 false ++ hex% "12701a4a0a2408021220" ++ k1_2 ++
  hex% "12221220" ++ pqKey2 false ++ hex% "2220" ++ pqKey3 false ++
  hex% "3200" ++ pqEpochTail false 2#8

@[expose] def pqB2_state : HwBytes :=
  hex% "127208011a4a0a221220" ++ pqKey2 false ++ hex% "122408021220" ++ k1_2 ++
  hex% "2220" ++ pqKey3 false ++ pqB2Tail

@[expose] def pqB3_state : HwBytes :=
  hex% "127408011a4c0a2408011220" ++ k2_1 ++ hex% "122408021220" ++ k1_2 ++
  hex% "2220" ++ pqKey3 false ++ pqB2Tail

@[expose] def pqA4_state : HwBytes :=
  hex% "12721a4c0a2408021220" ++ k1_2 ++ hex% "122408011220" ++ k2_1 ++
  hex% "2220" ++ pqKey3 false ++ hex% "3200" ++ pqEpochTail false 2#8

@[expose] def pqA5_state : HwBytes :=
  hex% "12721a4c0a2408031220" ++ k1_3 ++ hex% "122408011220" ++ k2_1 ++
  hex% "2220" ++ pqKey3 false ++ hex% "3200" ++ pqEpochTail false 3#8

@[expose] def pqB4_state : HwBytes :=
  hex% "127408011a4c0a2408011220" ++ k2_1 ++ hex% "122408031220" ++ k1_3 ++
  hex% "2220" ++ pqKey3 false ++ hex% "32001ab7013ab4010a8a01" ++ pqCore false ++
  hex% "1a40" ++ List.replicate 64 0#8 ++ hex% "122508c0041010" ++
  (List.replicate 16 (hex% "1a00")).flatten

@[expose] def g_A3 : GhostState HwBytes :=
  ⟨.A, { g_A1.session with
    senderChain := some ⟨⟨⟨ephPubA_vec false⟩, ⟨ephPrivA_vec false⟩⟩, ⟨sck_A3, 2#32⟩⟩
    pqRatchetState := pqA3_state }, 0, [0]⟩

@[expose] def g_B1 : GhostState HwBytes :=
  ⟨.B,
    { sessionVersion := 4#32
      localIdentity := ⟨⟨idPubB_vec⟩⟩
      remoteIdentity := some ⟨⟨idPubA_vec⟩⟩
      rootKey := rk_B1
      previousCounter := 0#32
      senderChain := some ⟨⟨⟨ephPubB1_vec⟩, ⟨ephPrivB1_vec⟩⟩, ⟨sck_B1, 0#32⟩⟩
      receiverChains := [⟨⟨ephPubA_vec false⟩, some ⟨cksA2 false, 1#32⟩, []⟩]
      pendingPreKey := false
      pqRatchetState := pqB1 false },
    1, [1]⟩

@[expose] def g_B2 : GhostState HwBytes :=
  ⟨.B, { g_B1.session with
    receiverChains := [⟨⟨ephPubA_vec false⟩, some ⟨sck_A3, 2#32⟩, []⟩]
    pqRatchetState := pqB2_state }, 1, [1]⟩

@[expose] def g_B3 : GhostState HwBytes :=
  ⟨.B, { g_B2.session with
    senderChain := some ⟨⟨⟨ephPubB1_vec⟩, ⟨ephPrivB1_vec⟩⟩, ⟨sck_B3, 1#32⟩⟩
    pqRatchetState := pqB3_state }, 1, [1]⟩

@[expose] def g_A4 : GhostState HwBytes :=
  ⟨.A, { g_A1.session with
    rootKey := rk_A4
    previousCounter := 1#32
    senderChain := some ⟨⟨⟨ephPubA2_vec⟩, ⟨ephPrivA2_vec⟩⟩, ⟨sck_A4, 0#32⟩⟩
    receiverChains :=
      [⟨⟨spkPubB_vec⟩, some ⟨rck_A0, 0#32⟩, []⟩, ⟨⟨ephPubB1_vec⟩, some ⟨sck_B3, 1#32⟩, []⟩]
    pendingPreKey := false
    pqRatchetState := pqA4_state }, 0, [0]⟩

@[expose] def g_A5 : GhostState HwBytes :=
  ⟨.A, { g_A4.session with
    senderChain := some ⟨⟨⟨ephPubA2_vec⟩, ⟨ephPrivA2_vec⟩⟩, ⟨sck_A5, 1#32⟩⟩
    pqRatchetState := pqA5_state }, 0, [0]⟩

@[expose] def g_B4 : GhostState HwBytes :=
  ⟨.B, { g_B2.session with
    rootKey := rk_B4
    senderChain := some ⟨⟨⟨ephPubB2_vec⟩, ⟨ephPrivB2_vec⟩⟩, ⟨sck_B4, 0#32⟩⟩
    receiverChains :=
      [⟨⟨ephPubA_vec false⟩, some ⟨sck_A3, 2#32⟩, []⟩,
       ⟨⟨ephPubA2_vec⟩, some ⟨sck_A5, 1#32⟩, []⟩]
    pqRatchetState := pqB4_state }, 1, [1]⟩

@[expose] def stA3_cli : PqParty :=
  { stA0_cli with peerId := some ⟨⟨idPubB_vec⟩⟩, session := some (x_A, g_A3) }
@[expose] def stA4_cli : PqParty :=
  { stA0_cli with peerId := some ⟨⟨idPubB_vec⟩⟩, session := some (x_A, g_A4) }
@[expose] def stA5_cli : PqParty :=
  { stA0_cli with peerId := some ⟨⟨idPubB_vec⟩⟩, session := some (x_A, g_A5) }
@[expose] def stB1_cli : PqParty :=
  { stB0Marked with peerId := some ⟨⟨idPubA_vec⟩⟩, session := some (x_B, g_B1) }
@[expose] def stB2_cli : PqParty :=
  { stB0Marked with peerId := some ⟨⟨idPubA_vec⟩⟩, session := some (x_B, g_B2) }
@[expose] def stB3_cli : PqParty :=
  { stB0Marked with peerId := some ⟨⟨idPubA_vec⟩⟩, session := some (x_B, g_B3) }
@[expose] def stB4_cli : PqParty :=
  { stB0Marked with peerId := some ⟨⟨idPubA_vec⟩⟩, session := some (x_B, g_B4) }

@[expose] def pkMsg1 : PreKeyMessageFields where
  regId := 10#32
  opkId := none
  spkId := 1#32
  kpkId := 2#32
  kyberCt := kyberCt0_vec false
  baseKey := basePubA_vec false
  idPub := idPubA_vec
  inner :=
    hex% "440a2105" ++ (ephPubA_vec false).1 ++
    hex% "1001180022108ca663f5c2facf47c9ae2edd38839c252a250101020101" ++
    List.replicate 32 0#8 ++ pkAddrMid ++ hex% "0576ffaa110d610c"

@[expose] def wire1 : HwBytes := wirePrekey :: pkMsg1.bytes

@[expose] def bodyReply0 : HwBytes :=
  hex% "440a2105" ++ ephPubB1_vec.1 ++
  hex% "10001800221016b81221fe4018ff78acf079156aa8e32a040101010007468a1260429aaf"

@[expose] def wireReply0 : HwBytes := wireWhisper :: bodyReply0

@[expose] def body2 : HwBytes :=
  hex% "440a2105" ++ ephPubA2_vec.1 ++
  hex% "1000180122106e1577c58ef3b95cf9de251c2f5f671b2a250101030102" ++
  pqPairs false ++ hex% "fafbbb19fb0445ac"

@[expose] def wire2 : HwBytes := wireWhisper :: body2

theorem wire0_eq : wire0 = wirePrekey :: pkMsg0.bytes := rfl
theorem wire1_eq : wire1 = wirePrekey :: pkMsg1.bytes := rfl
theorem wireReply0_eq : wireReply0 = wireWhisper :: bodyReply0 := rfl
theorem wire2_eq : wire2 = wireWhisper :: body2 := rfl

/-! ## Model Step Proofs for Calls 0..8 -/

attribute [local semireducible] CryptoVerification.LibsignalSpqrV1.MlKem.fromSeed

theorem call1_model : pqSendModel myParams stA1_cli pt0 cSend0 = some (some (stA2_cli, wire0)) :=
  sendStep_eq false

theorem call2_model : pqSendModel myParams stA2_cli pt1 cSend1 = some (some (stA3_cli, wire1)) :=
  eq_of_decReprOut (by decide +kernel)

theorem call3_model : pqRecvPrekeyModel nvX myParams stB0_cli pkMsg0 rc3 =
    some (some (stB1_cli, pt0)) := by
  unfold pqRecvPrekeyModel CryptoVerification.E2E.recvPrekeyState
  simp only [acceptKeys_eq_fast (m := pkMsg0) (withOpk := false) rfl, markKyberUsed_stB0 false]
  exact eq_of_decReprOut (by decide +kernel)

theorem call3_model_X (X : UnreachedPqxdhPrimitives) :
    pqRecvPrekeyModel X myParams stB0_cli pkMsg0 rc3 = some (some (stB1_cli, pt0)) := by
  rw [pqRecvPrekeyModel_congr_extras X nvX]
  exact call3_model

theorem call4_sessionMatches :
    ∀ x g, stB1_cli.session = some (x, g) → PqSessionMatches x g pkMsg1 := by
  rintro x g ⟨⟩
  exact ⟨rfl, rfl⟩

theorem call4_model : pqRecvPrekeyModel nvX myParams stB1_cli pkMsg1 rc4 =
    some (some (stB2_cli, pt1)) :=
  eq_of_decReprOut (by decide +kernel)

theorem call4_model_X (X : UnreachedPqxdhPrimitives) :
    pqRecvPrekeyModel X myParams stB1_cli pkMsg1 rc4 = some (some (stB2_cli, pt1)) := by
  rw [pqRecvPrekeyModel_congr_extras X nvX]
  exact call4_model

theorem call5_model : pqSendModel myParams stB2_cli ptReply0 cSendReply0 =
    some (some (stB3_cli, wireReply0)) :=
  eq_of_decReprOut (by decide +kernel)

theorem call6_model : pqRecvWhisperModel myParams stA3_cli bodyReply0 rc6 =
    some (some (stA4_cli, ptReply0)) :=
  eq_of_decReprOut (by decide +kernel)

theorem call7_model : pqSendModel myParams stA4_cli pt2 cSend2 =
    some (some (stA5_cli, wire2)) :=
  eq_of_decReprOut (by decide +kernel)

theorem call8_model : pqRecvWhisperModel myParams stB3_cli body2 rc8 =
    some (some (stB4_cli, pt2)) :=
  eq_of_decReprOut (by decide +kernel)

/-! ## `PqxdhPartyInSpecDomain` Well-Formedness Witnesses -/

theorem wfPq_stA0 : PqxdhPartyInSpecDomain myParams stA0_cli := HandshakeModel.wfPq_stA0 false
theorem wfPq_stB0 : PqxdhPartyInSpecDomain myParams stB0_cli := HandshakeModel.wfPq_stB0 false
theorem wfPq_stA1 : PqxdhPartyInSpecDomain myParams stA1_cli := HandshakeModel.wfPq_stA1 false
theorem wfPq_stA2 : PqxdhPartyInSpecDomain myParams stA2_cli := HandshakeModel.wfPq_stA2 false

private theorem reachPq_A3_ex : ∃ g₀ : GhostState HwBytes,
    ReachablePqxdhSession myParams stA3_cli.me x_A g₀ ∧
    g₀.party = g_A3.party ∧ g₀.session = g_A3.session :=
  reachPq_of_pqSendModel rfl rfl (reachPq_A2_ex false) (by decide +kernel) call2_model

private theorem reachPq_B1_ex : ∃ g₀ : GhostState HwBytes,
    ReachablePqxdhSession myParams stB1_cli.me x_B g₀ ∧
    g₀.party = g_B1.party ∧ g₀.session = g_B1.session :=
  reachPq_of_pqRecvPrekeyFresh rfl rfl (markKyberUsed_stB0 false) rfl rfl call3_model

private theorem reachPq_B2_ex : ∃ g₀ : GhostState HwBytes,
    ReachablePqxdhSession myParams stB2_cli.me x_B g₀ ∧
    g₀.party = g_B2.party ∧ g₀.session = g_B2.session := by
  rcases reachPq_B1_ex with ⟨g₀, hR₀, hgp, hgs⟩
  have hlen₀ : (encodeRecordUnderExtras (fun _ => x_B) g₀).length < 2 ^ 31 := by
    simpa only [encodeRecordUnderExtras, hgs] using
      (by decide +kernel : (encodeRecordUnderExtras (fun _ => x_B) g_B1).length < 2 ^ 31)
  have h4 := call4_model; unfold pqRecvPrekeyModel at h4
  rcases hc : SignalMessage.tryFrom protoSignalCodec pkMsg1.inner with _ | inner
  · simp [hc] at h4
  · rw [hc] at h4; dsimp only at h4
    have htr : (!stB1_cli.trusts ⟨⟨pkMsg1.idPub⟩⟩) = false := rfl
    have hs1 : stB1_cli.session = some (x_B, g_B1) := rfl
    have hm : PqSessionMatches x_B g_B1 pkMsg1 := call4_sessionMatches x_B g_B1 rfl
    have hrem : ¬ (g_B1.session.remoteIdentity ≠ some ⟨⟨pkMsg1.idPub⟩⟩) := by decide
    rw [htr, hs1] at h4; simp only [Bool.false_eq_true, hm, hrem, ↓reduceIte] at h4
    rcases hd : SessionState.tryDecryptFromRecord myParams.C (pqxdhSpqrSession myParams)
        ((pqxdhSessionParams myParams).expectedAddrs g_B1.party) inner .preKey rc4 g_B1.session with
        ⟨err | pt_out, s⟩
    · cases err <;> simp [hd] at h4
    · rw [hd] at h4; dsimp only at h4
      have hg' : { g_B1 with session := s } = g_B2 :=
        (Prod.mk.inj (Option.some.inj (congrArg PqParty.session
          (Prod.mk.inj (Option.some.inj (Option.some.inj h4))).1))).2
      rcases LibsignalBinary.UntrustedSpecs.SignalSession.reachPq_promote_proof myParams stB1_cli.me
          x_B g₀ pkMsg1.inner inner rc4 pt_out s hR₀ hlen₀ hc (by simpa only [hgp, hgs] using hd) with
        ⟨g₁, hR₁, hp₁, hs₁⟩
      exact ⟨g₁, hR₁, by rw [hp₁, hgp, ← hg'], by rw [hs₁, ← hg']⟩

private theorem reachPq_B3_ex : ∃ g₀ : GhostState HwBytes,
    ReachablePqxdhSession myParams stB3_cli.me x_B g₀ ∧
    g₀.party = g_B3.party ∧ g₀.session = g_B3.session :=
  reachPq_of_pqSendModel rfl rfl reachPq_B2_ex (by decide +kernel) call5_model

private theorem reachPq_A4_ex : ∃ g₀ : GhostState HwBytes,
    ReachablePqxdhSession myParams stA4_cli.me x_A g₀ ∧
    g₀.party = g_A4.party ∧ g₀.session = g_A4.session :=
  reachPq_of_pqRecvWhisperModel rfl rfl reachPq_A3_ex (by decide +kernel) call6_model

theorem wfPq_stA3 : PqxdhPartyInSpecDomain myParams stA3_cli :=
  mkWfPq_some rfl reachPq_A3_ex rfl (by unfold fileCapBytes; decide +kernel)
    (encodeDir_stA0_le_cap false) (by decide)

theorem wfPq_stA4 : PqxdhPartyInSpecDomain myParams stA4_cli :=
  mkWfPq_some rfl reachPq_A4_ex rfl (by unfold fileCapBytes; decide +kernel)
    (encodeDir_stA0_le_cap false) (by decide)

theorem wfPq_stB1 : PqxdhPartyInSpecDomain myParams stB1_cli :=
  mkWfPq_some rfl reachPq_B1_ex rfl (by unfold fileCapBytes; decide +kernel)
    (encodeDir_stB1Base_le_cap false) (by decide)

theorem wfPq_stB2 : PqxdhPartyInSpecDomain myParams stB2_cli :=
  mkWfPq_some rfl reachPq_B2_ex rfl (by unfold fileCapBytes; decide +kernel)
    (encodeDir_stB1Base_le_cap false) (by decide)

theorem wfPq_stB3 : PqxdhPartyInSpecDomain myParams stB3_cli :=
  mkWfPq_some rfl reachPq_B3_ex rfl (by unfold fileCapBytes; decide +kernel)
    (encodeDir_stB1Base_le_cap false) (by decide)

end Symbolic.Proofs.Tests.CliNonvacuity.SessionCliModel04
