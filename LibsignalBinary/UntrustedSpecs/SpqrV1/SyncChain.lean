/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSizeDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCalibDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncSendDefs
public import LibsignalBinary.Specifications.CryptoGames.Party
import LibsignalBinary.Proofs.SpqrV1Sync.InSyncCalib
import LibsignalBinary.Proofs.SpqrV1Sync.InSyncEpoch
import LibsignalBinary.Proofs.SpqrV1Sync.InSyncParty
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSyncBase
import LibsignalBinary.Proofs.SpqrV1Sync.ChainSync
import LibsignalBinary.Proofs.SpqrV1Sync.CoinBridge
import LibsignalBinary.Proofs.SpqrV1Sync.RunTight
import LibsignalBinary.Proofs.SpqrV1Sync.TopInSync
import LibsignalBinary.Proofs.SpqrV1Sync.TopSize

/-!
# SPQR V1 Synchronization: Braid, Chain, Coin-Bridge, and Top-State Theorems

**Checked by Lean.** Public theorem facade for SPQR V1 braid synchronization, symmetric-chain
invariants, uniform coin bijections, tight honest runs, top-level `PartyTop` transitions, and
serialized top-state size bounds, delegating proofs privately to
`LibsignalBinary.Proofs.SpqrV1Sync.{InSyncCalib, InSyncEpoch, InSyncParty, ChainSyncBase,
ChainSync, CoinBridge, RunTight, TopInSync, TopSize}`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain

open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Top.StateSize (optRaw rawChain rawVN rawV1State)
open CryptoVerification.SpqrV1Sync.Erasure
open CryptoVerification.SpqrV1Sync.InSync
open CryptoVerification.SpqrV1Sync.Braid
open CryptoVerification.SpqrV1Sync.ChainSync
open CryptoVerification.SpqrV1Sync.TopSync

/-! ## Phase-1 Braid Lemmas (`InSyncCalib`) -/

theorem hdrMsg_length (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator) (s : Seed) :
    (hdrMsg F K e auth s).length = 96 :=
  CryptoVerification.SpqrV1Sync.InSync.hdrMsg_length F K e auth s

theorem decoderNew_eq (len : Nat) (heven : len % 2 = 0) :
    PolyDecoder.new len = .ok (.ok (freshDec len)) :=
  CryptoVerification.SpqrV1Sync.InSync.decoderNew_eq len heven

theorem hdrOf_length (K : MlKem) (s : Seed) : (hdrOf K s).length = 64 :=
  CryptoVerification.SpqrV1Sync.InSync.Codec.hdrOf_length K s

theorem ekOf_length (K : MlKem) (s : Seed) : (ekOf K s).length = 1152 :=
  CryptoVerification.SpqrV1Sync.InSync.Codec.ekOf_length K s

theorem dkOf_length (K : MlKem) (s : Seed) : (dkOf K s).length = 2400 :=
  CryptoVerification.SpqrV1Sync.InSync.Codec.dkOf_length K s

theorem freshDec_decInv (len : Nat) (heven : len % 2 = 0) :
    DecInv (List.replicate len 0#8) ∅ (freshDec len) :=
  CryptoVerification.SpqrV1Sync.InSync.Codec.freshDec_decInv len heven

/-! ## Full-Epoch Braid Lemmas (`InSyncEpoch`, `InSyncParty`) -/

theorem kemOk_of_honestFail (K : MlKem) (s : Seed) (r : EncRand)
    (h : K.honestExchangeFails s r = false) : KemOk K s r :=
  CryptoVerification.SpqrV1Sync.Braid.kemOk_of_honestFail K s r h

theorem ct1Of_length_le (K : MlKem) (s : Seed) (r : EncRand) : (ct1Of K s r).length ≤ 960 :=
  CryptoVerification.SpqrV1Sync.Braid.ct1Of_length_le K s r

theorem encaps2_ok_length {K : MlKem} {ek : EncapsulationKey} {es : EncapsulationState}
    {ct2 : Ciphertext2} (h : encaps2 K ek es = .ok ct2) : ct2.length = 128 :=
  CryptoVerification.SpqrV1Sync.Braid.encaps2_ok_length h

theorem inSync_of_a {F : ShaCompress} {K : MlKem} {e : Epoch} {auth : Authenticator} {c : Coins}
    {stA stB : St F} {toA toB : List Msg} (hs : ekSide e = .a) :
    InSync F K e auth c stA stB toA toB ↔ InSyncE F K e auth c stA stB toB toA :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_of_a hs

theorem inSync_of_b {F : ShaCompress} {K : MlKem} {e : Epoch} {auth : Authenticator} {c : Coins}
    {stA stB : St F} {toA toB : List Msg} (hs : ekSide e = .b) :
    InSync F K e auth c stA stB toA toB ↔ InSyncE F K e auth c stB stA toA toB :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_of_b hs

theorem inSync_recvA_stay (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (m : Msg) (hm : m ∈ toA) (hne : m ≠ noneMsg (e + 1#64)) :
    ∃ (key : Option EpochSecret) (stA' : St F), stA.recv K m = .ok { key := key, state := stA' } ∧
      RecvKey F K e c key ∧ InSync F K e auth c stA' stB toA toB :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_recvA_stay F K e auth c stA stB toA toB h m hm hne

theorem inSync_recvB_stay (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (m : Msg) (hm : m ∈ toB) (hne : m ≠ noneMsg (e + 1#64)) :
    ∃ (key : Option EpochSecret) (stB' : St F), stB.recv K m = .ok { key := key, state := stB' } ∧
      RecvKey F K e c key ∧ InSync F K e auth c stA stB' toA toB :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_recvB_stay F K e auth c stA stB toA toB h m hm hne

theorem inSync_advanceA (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (hm : noneMsg (e + 1#64) ∈ toA) (hnext : e.toNat + 2 < 2 ^ 64) :
    ∃ s r, c = .both s r ∧ ∃ stA' : St F,
      stA.recv K (noneMsg (e + 1#64)) = .ok { key := none, state := stA' } ∧
      InSync F K (e + 1#64) (authNext F K e auth s r) .init stA' stB toA toB :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_advanceA F K e auth c stA stB toA toB h hm hnext

theorem inSync_advanceB (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (hm : noneMsg (e + 1#64) ∈ toB) (hnext : e.toNat + 2 < 2 ^ 64) :
    ∃ s r, c = .both s r ∧ ∃ stB' : St F,
      stB.recv K (noneMsg (e + 1#64)) = .ok { key := none, state := stB' } ∧
      InSync F K (e + 1#64) (authNext F K e auth s r) .init stA stB' toA toB :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_advanceB F K e auth c stA stB toA toB h hm hnext

theorem inSync_codec (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB) :
    States.from_pb spqrPolyApi (spqrAuthApi F) stA.into_pb = .ok stA ∧
      States.from_pb spqrPolyApi (spqrAuthApi F) stB.into_pb = .ok stB :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_codec F K e auth c stA stB toA toB h

/-! ## Symmetric-Chain Lemmas (`ChainSyncBase`, `ChainSync`) -/

theorem dparams_maxOoo : dparams.maxOooKeysOrDefault = 2000#32 :=
  CryptoVerification.SpqrV1Sync.ChainSync.dparams_maxOoo

theorem dparams_maxJump : dparams.maxJumpOrDefault = 25000#32 :=
  CryptoVerification.SpqrV1Sync.ChainSync.dparams_maxJump

theorem dparams_trimSize : dparams.trimSize = 2201 :=
  CryptoVerification.SpqrV1Sync.ChainSync.dparams_trimSize

theorem length_nextAt (F : ShaCompress) (seed : Bytes) (hseed : seed.length = 32) :
    ∀ n, (nextAt F seed n).length = 32 :=
  CryptoVerification.SpqrV1Sync.ChainSync.length_nextAt F seed hseed

@[simp] theorem length_keyAt (F : ShaCompress) (seed : Bytes) (n : ℕ) :
    (keyAt F seed n).length = 32 :=
  CryptoVerification.SpqrV1Sync.ChainSync.length_keyAt F seed n

@[simp] theorem length_genAt (F : ShaCompress) (authKey : Bytes) (secret : ℕ → Bytes) (e : ℕ) :
    (genAt F authKey secret e).length = 96 :=
  CryptoVerification.SpqrV1Sync.ChainSync.length_genAt F authKey secret e

@[simp] theorem length_seedAt (F : ShaCompress) (authKey : Bytes) (secret : ℕ → Bytes)
    (dir : Direction) (e : ℕ) : (seedAt F authKey secret dir e).length = 32 :=
  CryptoVerification.SpqrV1Sync.ChainSync.length_seedAt F authKey secret dir e

theorem bytesLt_toBEBytes4 (a b : BitVec 32) :
    bytesLt (toBEBytes 4 a) (toBEBytes 4 b) = decide (a.toNat < b.toNat) :=
  CryptoVerification.SpqrV1Sync.ChainSync.bytesLt_toBEBytes4 a b

theorem toBEBytes4_injective : Function.Injective (fun x : BitVec 32 => toBEBytes 4 x) :=
  CryptoVerification.SpqrV1Sync.ChainSync.toBEBytes4_injective

theorem chainFromVN_ok (F : ShaCompress) (authKey : Bytes) (dir : Direction) (minVersion : BitVec 32)
    (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (hs : ∀ e, sendCtr e = 0) (hr : ∀ e, recvSet e = ∅) :
    ∃ ch, chainFromVersionNegotiation (spqrHkdfWith F)
        { authKey := authKey, direction := dir.toI32, minVersion := minVersion,
          chainParams := some dparams } = .ok ch ∧
      ChainOk F authKey dir secret sendCtr recvSet ch :=
  CryptoVerification.SpqrV1Sync.ChainSync.chainFromVN_ok F authKey dir minVersion secret sendCtr
    recvSet hs hr

theorem addEpoch_ok (F : ShaCompress) (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes)
    (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) (es : EpochSecret)
    (hep : es.epoch.toNat = ch.currentEpoch.toNat + 1)
    (hsec : es.secret = secret (ch.currentEpoch.toNat + 1)) :
    ∃ ch', ch.addEpoch (spqrHkdfWith F) es = .ok ch' ∧ ch'.currentEpoch = es.epoch ∧
      ch'.sendEpoch = ch.sendEpoch ∧ ChainOk F authKey dir secret sendCtr recvSet ch' :=
  CryptoVerification.SpqrV1Sync.ChainSync.addEpoch_ok F authKey dir secret sendCtr recvSet ch h es
    hep hsec

theorem chs_epochIdx_eq (ch : Chain) (e : Epoch)
    (hlen : ch.links.length = ch.currentEpoch.toNat - (ch.sendEpoch.toNat - 1) + 1)
    (hlo : ch.sendEpoch.toNat - 1 ≤ e.toNat) (hhi : e.toNat ≤ ch.currentEpoch.toNat) :
    ch.epochIdx e = .ok (e.toNat - (ch.sendEpoch.toNat - 1)) :=
  CryptoVerification.SpqrV1Sync.ChainSync.chs_epochIdx_eq ch e hlen hlo hhi

theorem chs_advance_sendEpoch_ok (F : ShaCompress) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) (e : Epoch)
    (hlt : ch.sendEpoch.toNat < e.toNat) (hhi : e.toNat ≤ ch.currentEpoch.toNat) :
    let epochIndex0 := e.toNat - (ch.sendEpoch.toNat - 1)
    let dropCount := epochIndex0 - EPOCHS_TO_KEEP_PRIOR_TO_SEND_EPOCH
    let epochIndex' := epochIndex0 - dropCount
    ChainOk F authKey dir secret sendCtr recvSet
      { ch with sendEpoch := e,
                links := Chain.clearSendNextPrefix epochIndex' (ch.links.drop dropCount) } :=
  CryptoVerification.SpqrV1Sync.ChainSync.chs_advance_sendEpoch_ok F authKey dir secret sendCtr
    recvSet ch h e hlt hhi

theorem sendKey_ok (F : ShaCompress) (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes)
    (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) (e : Epoch)
    (hlo : ch.sendEpoch.toNat ≤ e.toNat) (hhi : e.toNat ≤ ch.currentEpoch.toNat)
    (hn : sendCtr e.toNat + 1 < 2 ^ 32) :
    ∃ ch', ch.sendKey (spqrHkdfWith F) e =
        .ok (ch', (BitVec.ofNat 32 (sendCtr e.toNat + 1),
          keyAt F (seedAt F authKey secret dir e.toNat) (sendCtr e.toNat))) ∧
      ch'.currentEpoch = ch.currentEpoch ∧ ch'.sendEpoch = e ∧
      ChainOk F authKey dir secret (Function.update sendCtr e.toNat (sendCtr e.toNat + 1))
        recvSet ch' :=
  CryptoVerification.SpqrV1Sync.ChainSync.sendKey_ok F authKey dir secret sendCtr recvSet ch h e
    hlo hhi hn

theorem genAt_congr (F : ShaCompress) (authKey : Bytes) (secret secret' : ℕ → Bytes) :
    ∀ e, (∀ i, 1 ≤ i → i ≤ e → secret' i = secret i) →
      genAt F authKey secret' e = genAt F authKey secret e :=
  CryptoVerification.SpqrV1Sync.ChainSync.genAt_congr F authKey secret secret'

theorem chainOk_congr (F : ShaCompress) (authKey : Bytes) (dir : Direction)
    (secret secret' : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch)
    (hs : ∀ e, 1 ≤ e → e ≤ ch.currentEpoch.toNat → secret' e = secret e) :
    ChainOk F authKey dir secret' sendCtr recvSet ch :=
  CryptoVerification.SpqrV1Sync.ChainSync.chainOk_congr F authKey dir secret secret' sendCtr recvSet
    ch h hs

/-! ## Uniform Coin Bijection & Tight Honest-Run Lemmas (`CoinBridge`, `RunTight`) -/

theorem toLEBytes_injective (n : ℕ) :
    Function.Injective (fun x : BitVec (8 * n) => CryptoVerification.LibsignalAesCbc.toLEBytes n x) :=
  CryptoVerification.SpqrV1Sync.Braid.toLEBytes_injective n

theorem toLEBytes_length (n : ℕ) {w : ℕ} (x : BitVec w) :
    (CryptoVerification.LibsignalAesCbc.toLEBytes n x).length = n :=
  CryptoVerification.SpqrV1Sync.Braid.toLEBytes_length n x

theorem card_bitVec (n : ℕ) : Fintype.card (BitVec n) = 2 ^ n :=
  CryptoVerification.SpqrV1Sync.Braid.card_bitVec n

theorem coinEquiv_apply (r : BitVec 512) : (coinEquiv r).toList = coinBytes r :=
  CryptoVerification.SpqrV1Sync.Braid.coinEquiv_apply r

theorem nextCoins_init_coin (F : ShaCompress) (r : BitVec 512) (st : St F)
    (hst : ∃ ku, st = .keysUnsampled ku) :
    nextCoins F .init st (coinBytes r) = .seed (coinEquiv r) :=
  CryptoVerification.SpqrV1Sync.Braid.nextCoins_init_coin F r st hst

theorem nextCoins_seed_coin (F : ShaCompress) (s : Seed) (r : BitVec 512) (st : St F)
    (hst : ∃ hr, st = .headerReceived hr) :
    nextCoins F (.seed s) st (coinBytes r) = .both s (encRandOf r) :=
  CryptoVerification.SpqrV1Sync.Braid.nextCoins_seed_coin F s r st hst

theorem inSync_sendA_tight (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (tape : Bytes) (htape : 64 ≤ tape.length)
    (hkem : ekSide e = .b → ∀ (s : Seed) (r : EncRand), DrawsEnc F c stA s →
      r.toList = tape.take 32 → KemOk K s r) :
    ∃ (m : Msg) (key : Option EpochSecret) (stA' : St F) (tape' : Bytes),
      stA.send K tape = .ok ({ msg := m, key := key, state := stA' }, tape') ∧
      CoinStep F K e tape c (nextCoins F c stA tape) key ∧
      InSync F K e auth (nextCoins F c stA tape) stA' stB toA (toB ++ [m]) :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_sendA_tight F K e auth c stA stB toA toB h tape htape
    hkem

theorem inSync_sendB_tight (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (tape : Bytes) (htape : 64 ≤ tape.length)
    (hkem : ekSide e = .a → ∀ (s : Seed) (r : EncRand), DrawsEnc F c stB s →
      r.toList = tape.take 32 → KemOk K s r) :
    ∃ (m : Msg) (key : Option EpochSecret) (stB' : St F) (tape' : Bytes),
      stB.send K tape = .ok ({ msg := m, key := key, state := stB' }, tape') ∧
      CoinStep F K e tape c (nextCoins F c stB tape) key ∧
      InSync F K e auth (nextCoins F c stB tape) stA stB' (toA ++ [m]) toB :=
  CryptoVerification.SpqrV1Sync.Braid.inSync_sendB_tight F K e auth c stA stB toA toB h tape htape
    hkem

theorem runT_inSync (F : ShaCompress) (K : MlKem) (authKey : Bytes) {e : Epoch}
    {auth : Authenticator} {c : Coins} {stA stB : St F} {toA toB : List Msg}
    (hr : RunT F K authKey e auth c stA stB toA toB) : InSync F K e auth c stA stB toA toB :=
  CryptoVerification.SpqrV1Sync.Braid.runT_inSync F K authKey hr

/-! ## Top-Level Synchronized Party Transitions (`TopInSync`) -/

theorem decodeState_topBytes (F : ShaCompress) (K : MlKem) (st : St F)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain)
    (hsize : (topBytes F K st vn? ch?).length < 2 ^ 64) :
    CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps F K) (topBytes F K st vn? ch?) =
      .ok (topPb st vn? ch?) :=
  CryptoVerification.SpqrV1Sync.TopSync.decodeState_topBytes F K st vn? ch? hsize

theorem braidOf_topBytes (F : ShaCompress) (K : MlKem) (st : St F)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain)
    (hsize : (topBytes F K st vn? ch?).length < 2 ^ 64)
    (hcodec : States.from_pb spqrPolyApi (spqrAuthApi F) st.into_pb = .ok st) :
    braidOf F K (topBytes F K st vn? ch?) = some st :=
  CryptoVerification.SpqrV1Sync.TopSync.braidOf_topBytes F K st vn? ch? hsize hcodec

theorem chain_fromPb_intoPb (F : ShaCompress) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) :
    Chain.fromPb ch.intoPb = .ok ch :=
  CryptoVerification.SpqrV1Sync.TopSync.chain_fromPb_intoPb F authKey dir secret sendCtr recvSet ch h

theorem chainFromVN_fresh (F : ShaCompress) (dir : Direction) (authKey : Bytes) (ch : Chain)
    (h : chainFromVersionNegotiation (spqrHkdfWith F) (vnOf dir authKey) = .ok ch) :
    ch.currentEpoch = 0#64 ∧ ch.sendEpoch = 0#64 :=
  CryptoVerification.SpqrV1Sync.TopSync.chainFromVN_fresh F dir authKey ch h

theorem chainFromVN_sendPrevNil (F : ShaCompress) (dir : Direction) (authKey : Bytes) (ch : Chain)
    (h : chainFromVersionNegotiation (spqrHkdfWith F) (vnOf dir authKey) = .ok ch) :
    SendPrevNil ch :=
  CryptoVerification.SpqrV1Sync.TopSync.chainFromVN_sendPrevNil F dir authKey ch h

theorem addEpoch_sendPrevNil (hkdf : HkdfFn) (ch ch' : Chain) (es : EpochSecret)
    (hs : SendPrevNil ch) (h : ch.addEpoch hkdf es = .ok ch') : SendPrevNil ch' :=
  CryptoVerification.SpqrV1Sync.TopSync.addEpoch_sendPrevNil hkdf ch ch' es hs h

theorem sendKey_sendPrevNil (hkdf : HkdfFn) (ch ch' : Chain) (e : Epoch)
    (out : BitVec 32 × Bytes) (hs : SendPrevNil ch) (h : ch.sendKey hkdf e = .ok (ch', out)) :
    SendPrevNil ch' :=
  CryptoVerification.SpqrV1Sync.TopSync.sendKey_sendPrevNil hkdf ch ch' e out hs h

theorem recvKey_sendPrevNil (hkdf : HkdfFn) (ch ch' : Chain) (e : Epoch) (idx : BitVec 32)
    (out : Bytes) (hs : SendPrevNil ch) (h : ch.recvKey hkdf e idx = .ok (ch', out)) :
    SendPrevNil ch' :=
  CryptoVerification.SpqrV1Sync.TopSync.recvKey_sendPrevNil hkdf ch ch' e idx out hs h

theorem msg_roundtrip (F : ShaCompress) (K : MlKem) (m : Msg) (idx : BitVec 32)
    (he : m.epoch ≠ 0#64) (hp : m.payload ≠ .ct1Ack false) :
    ∃ rem, msgPreamble (Message.serialize m idx) =
        .ok { version := 1#8, epoch := m.epoch, index := idx, remaining := rem } ∧
      (spqrDeps F K).msgDeserialize m.epoch rem = .ok m :=
  CryptoVerification.SpqrV1Sync.TopSync.msg_roundtrip F K m idx he hp

theorem send_facts (F : ShaCompress) (K : MlKem) (st st' : St F) (tape tape' : Bytes) (m : Msg)
    (key : Option EpochSecret)
    (h : st.send K tape = .ok ({ msg := m, key := key, state := st' }, tape')) :
    m.epoch = st.epoch ∧ st'.epoch = st.epoch ∧ m.payload ≠ .ct1Ack false ∧
      ((key = none ∧ keyedB st' = keyedB st) ∨
        (∃ es, key = some es ∧ es.epoch = st.epoch ∧ keyedB st = false ∧ keyedB st' = true)) :=
  CryptoVerification.SpqrV1Sync.TopSync.send_facts F K st st' tape tape' m key h

theorem recv_facts (F : ShaCompress) (K : MlKem) (st st' : St F) (m : Msg)
    (key : Option EpochSecret) (h : st.recv K m = .ok { key := key, state := st' }) :
    m.epoch.toNat ≤ st'.epoch.toNat ∧
      ((key = none ∧
          ((st'.epoch = st.epoch ∧ keyedB st' = keyedB st) ∨
           (st'.epoch.toNat = st.epoch.toNat + 1 ∧ keyedB st = true ∧ keyedB st' = false))) ∨
        (∃ es, key = some es ∧ es.epoch = st.epoch ∧
          st'.epoch.toNat = st.epoch.toNat + 1 ∧ keyedB st = false ∧ keyedB st' = false)) :=
  CryptoVerification.SpqrV1Sync.TopSync.recv_facts F K st st' m key h

theorem rec_recv_epoch_causal (F : ShaCompress) (K : MlKem) (st st' : St F) (m : Msg)
    (key : Option EpochSecret) (h : st.recv K m = .ok { key := key, state := st' }) :
    st'.epoch.toNat ≤ max st.epoch.toNat (m.epoch.toNat + 1) :=
  CryptoVerification.SpqrV1Sync.TopSync.rec_recv_epoch_causal F K st st' m key h

theorem chainCur_send_key (F : ShaCompress) (K : MlKem) (st st' : St F) (tape tape' : Bytes)
    (m : Msg) (es : EpochSecret) (hep : 1 ≤ st.epoch.toNat)
    (h : st.send K tape = .ok ({ msg := m, key := some es, state := st' }, tape')) :
    es.epoch.toNat = chainCur st + 1 ∧ chainCur st' = chainCur st + 1 :=
  CryptoVerification.SpqrV1Sync.TopSync.chainCur_send_key F K st st' tape tape' m es hep h

theorem chainCur_recv_key (F : ShaCompress) (K : MlKem) (st st' : St F) (m : Msg)
    (es : EpochSecret) (hep : 1 ≤ st.epoch.toNat)
    (h : st.recv K m = .ok { key := some es, state := st' }) :
    es.epoch.toNat = chainCur st + 1 ∧ chainCur st' = chainCur st + 1 :=
  CryptoVerification.SpqrV1Sync.TopSync.chainCur_recv_key F K st st' m es hep h

theorem chainCur_recv_none (F : ShaCompress) (K : MlKem) (st st' : St F) (m : Msg)
    (hep : 1 ≤ st.epoch.toNat) (h : st.recv K m = .ok { key := none, state := st' }) :
    chainCur st' = chainCur st :=
  CryptoVerification.SpqrV1Sync.TopSync.chainCur_recv_none F K st st' m hep h

theorem epoch_sub_one_le_chainCur {F : ShaCompress} (st : St F) :
    st.epoch.toNat - 1 ≤ chainCur st :=
  CryptoVerification.SpqrV1Sync.TopSync.epoch_sub_one_le_chainCur st

theorem partyTop_epoch_pos {F : ShaCompress} {K : MlKem} {authKey : Bytes} {dir : Direction}
    {secret : ℕ → Bytes} {st : St F} {sendEp : ℕ} {sendCtr : ℕ → ℕ} {recvSet : ℕ → Finset ℕ}
    {bytes : Bytes} (h : PartyTop F K authKey dir secret st sendEp sendCtr recvSet bytes) :
    1 ≤ st.epoch.toNat :=
  CryptoVerification.SpqrV1Sync.TopSync.partyTop_epoch_pos h

theorem partyTop_congr {F : ShaCompress} {K : MlKem} {authKey : Bytes} {dir : Direction}
    {secret : ℕ → Bytes} (secret' : ℕ → Bytes) {st : St F} {sendEp : ℕ} {sendCtr : ℕ → ℕ}
    {recvSet : ℕ → Finset ℕ} {bytes : Bytes}
    (h : PartyTop F K authKey dir secret st sendEp sendCtr recvSet bytes)
    (hs : ∀ e, 1 ≤ e → e ≤ chainCur st → secret' e = secret e) :
    PartyTop F K authKey dir secret' st sendEp sendCtr recvSet bytes :=
  CryptoVerification.SpqrV1Sync.TopSync.partyTop_congr secret' h hs

theorem inSync_toA_chainCur (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (m : Msg) (hm : m ∈ toA) : m.epoch.toNat ≤ chainCur stA + 1 :=
  CryptoVerification.SpqrV1Sync.TopSync.inSync_toA_chainCur F K e auth c stA stB toA toB h m hm

theorem inSync_toB_chainCur (F : ShaCompress) (K : MlKem) (e : Epoch) (auth : Authenticator)
    (c : Coins) (stA stB : St F) (toA toB : List Msg) (h : InSync F K e auth c stA stB toA toB)
    (m : Msg) (hm : m ∈ toB) : m.epoch.toNat ≤ chainCur stB + 1 :=
  CryptoVerification.SpqrV1Sync.TopSync.inSync_toB_chainCur F K e auth c stA stB toA toB h m hm

theorem send_topBytes (F : ShaCompress) (K : MlKem) (st st' : St F)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain) (tape tape' : Bytes) (m : Msg)
    (key : Option EpochSecret)
    (hsize : (topBytes F K st vn? ch?).length < 2 ^ 64)
    (hcodec : States.from_pb spqrPolyApi (spqrAuthApi F) st.into_pb = .ok st)
    (h : st.send K tape = .ok ({ msg := m, key := key, state := st' }, tape')) :
    CryptoVerification.LibsignalSpqrV1.send (spqrDeps F K) (spqrHkdfWith F)
        (topBytes F K st vn? ch?) tape =
      (sendAfterStates (spqrDeps F K) (spqrHkdfWith F) (topPb st vn? ch?) m key st', tape') :=
  CryptoVerification.SpqrV1Sync.TopSync.send_topBytes F K st st' vn? ch? tape tape' m key hsize
    hcodec h

theorem recv_topBytes (F : ShaCompress) (K : MlKem) (authKey : Bytes) (dir : Direction) (st : St F)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain) (msgBytes : Bytes) (pre : MsgPreamble)
    (hsize : (topBytes F K st vn? ch?).length < 2 ^ 64)
    (hvn : vn? = none ∨ vn? = some (vnOf dir authKey))
    (hpre : msgPreamble msgBytes = .ok pre) (hver : pre.version = 1#8) :
    CryptoVerification.LibsignalSpqrV1.recv (spqrDeps F K) (spqrHkdfWith F)
        (topBytes F K st vn? ch?) msgBytes =
      recvEqual F K st vn? ch? pre :=
  CryptoVerification.SpqrV1Sync.TopSync.recv_topBytes F K authKey dir st vn? ch? msgBytes pre hsize
    hvn hpre hver

theorem top_init (F : ShaCompress) (K : MlKem) (spqrdir : SpqrDirection) (k : BitVec 256)
    (secret : ℕ → Bytes) (st : St F)
    (hst : initStates F (CryptoGames.HMAC.keyToBytes32 k) (Direction.ofSpqrDirection spqrdir) =
      .ok st) :
    PartyTop F K (CryptoGames.HMAC.keyToBytes32 k) (Direction.ofSpqrDirection spqrdir) secret st 0
      (fun _ => 0) (fun _ => ∅) (spqrV1Init F K spqrdir k) :=
  CryptoVerification.SpqrV1Sync.TopSync.top_init F K spqrdir k secret st hst

theorem top_send (F : ShaCompress) (K : MlKem) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (st st' : St F) (sendEp : ℕ) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (bytes : Bytes) (h : PartyTop F K authKey dir secret st sendEp sendCtr recvSet bytes)
    (hsize : bytes.length < 2 ^ 64)
    (hcodec : States.from_pb spqrPolyApi (spqrAuthApi F) st.into_pb = .ok st)
    (tape tape' : Bytes) (m : Msg) (key : Option EpochSecret)
    (hsendB : st.send K tape = .ok ({ msg := m, key := key, state := st' }, tape'))
    (hsec : ∀ es, key = some es → es.secret = secret es.epoch.toNat)
    (hctr : sendCtr (st.epoch.toNat - 1) + 1 < 2 ^ 32) :
    ∃ bytes',
      (spqrV1 F K).send bytes tape =
        some (bytes',
          some ⟨keyAt F (seedAt F authKey secret dir (st.epoch.toNat - 1))
              (sendCtr (st.epoch.toNat - 1)), length_keyAt _ _ _⟩,
          Message.serialize m (BitVec.ofNat 32 (sendCtr (st.epoch.toNat - 1) + 1))) ∧
      PartyTop F K authKey dir secret st' (st.epoch.toNat - 1)
        (Function.update sendCtr (st.epoch.toNat - 1) (sendCtr (st.epoch.toNat - 1) + 1))
        recvSet bytes' :=
  CryptoVerification.SpqrV1Sync.TopSync.top_send F K authKey dir secret st st' sendEp sendCtr
    recvSet bytes h hsize hcodec tape tape' m key hsendB hsec hctr

theorem top_recv (F : ShaCompress) (K : MlKem) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (st st' : St F) (sendEp : ℕ) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (bytes : Bytes) (h : PartyTop F K authKey dir secret st sendEp sendCtr recvSet bytes)
    (hsize : bytes.length < 2 ^ 64)
    (hcodec : States.from_pb spqrPolyApi (spqrAuthApi F) st.into_pb = .ok st)
    (m : Msg) (key : Option EpochSecret)
    (hrecvB : st.recv K m = .ok { key := key, state := st' })
    (hsec : ∀ es, key = some es → es.secret = secret es.epoch.toNat)
    (hpay : m.payload ≠ .ct1Ack false)
    (hE1 : 1 ≤ m.epoch.toNat) (hEcur : m.epoch.toNat ≤ chainCur st + 1)
    (hsendE : sendEp ≤ m.epoch.toNat)
    (idx : ℕ) (hidx : 1 ≤ idx) (hnew : idx ∉ recvSet (m.epoch.toNat - 1))
    (hjump : (recvSet (m.epoch.toNat - 1)).sup id < idx →
      idx - (recvSet (m.epoch.toNat - 1)).sup id ≤ 25000)
    (htrim : idx < (recvSet (m.epoch.toNat - 1)).sup id →
      (recvSet (m.epoch.toNat - 1)).sup id ≤ idx + 2000)
    (hb : idx + 2000 ≤ 2 ^ 32) (hR : (recvSet (m.epoch.toNat - 1)).sup id + 2000 ≤ 2 ^ 32) :
    ∃ bytes',
      (spqrV1 F K).recv bytes (Message.serialize m (BitVec.ofNat 32 idx)) =
        .ok (bytes',
          some ⟨keyAt F (seedAt F authKey secret dir.switch (m.epoch.toNat - 1)) (idx - 1),
            length_keyAt _ _ _⟩) ∧
      PartyTop F K authKey dir secret st' sendEp sendCtr
        (Function.update recvSet (m.epoch.toNat - 1) (insert idx (recvSet (m.epoch.toNat - 1))))
        bytes' :=
  CryptoVerification.SpqrV1Sync.TopSync.top_recv F K authKey dir secret st st' sendEp sendCtr
    recvSet bytes h hsize hcodec m key hrecvB hsec hpay hE1 hEcur hsendE idx hidx hnew hjump htrim
    hb hR

/-! ## Top-State Size Bounds (`TopSize`) -/

theorem topBytes_length_le (F : ShaCompress) (K : MlKem) (st : St F)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain) :
    (topBytes F K st vn? ch?).length ≤
      optRaw rawVN vn? + optRaw rawChain (ch?.map Chain.intoPb) + rawV1State st.into_pb + 752 :=
  CryptoVerification.SpqrV1Sync.TopSync.topBytes_length_le F K st vn? ch?

theorem chainOk_rawChain_le (F : ShaCompress) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain)
    (h : ChainOk F authKey dir secret sendCtr recvSet ch) (hsp : SendPrevNil ch) :
    rawChain ch.intoPb ≤
      32 + ∑ e ∈ Finset.range (ch.currentEpoch.toNat + 1),
        (264 + 36 * (recvSet e).sup id) :=
  CryptoVerification.SpqrV1Sync.TopSync.chainOk_rawChain_le F authKey dir secret sendCtr recvSet ch
    h hsp

theorem runT_rawV1State_le (F : ShaCompress) (K : MlKem) (authKey : Bytes) {e : Epoch}
    {auth : Authenticator} {c : Coins} {stA stB : St F} {toA toB : List Msg}
    (hr : RunT F K authKey e auth c stA stB toA toB) :
    rawV1State stA.into_pb ≤ 2 ^ 40 ∧ rawV1State stB.into_pb ≤ 2 ^ 40 :=
  CryptoVerification.SpqrV1Sync.TopSync.runT_rawV1State_le F K authKey hr

theorem partyTop_length_lt (F : ShaCompress) (K : MlKem) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (st : St F) (sendEp : ℕ) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (bytes : Bytes) (h : PartyTop F K authKey dir secret st sendEp sendCtr recvSet bytes)
    (hauth : authKey.length ≤ 2 ^ 40) (hcur : chainCur st ≤ 2 ^ 40)
    (hrecv : ∑ e ∈ Finset.range (chainCur st + 1), (recvSet e).sup id ≤ 2 ^ 40)
    (hbraid : rawV1State st.into_pb ≤ 2 ^ 40) :
    bytes.length < 2 ^ 64 :=
  CryptoVerification.SpqrV1Sync.TopSync.partyTop_length_lt F K authKey dir secret st sendEp sendCtr
    recvSet bytes h hauth hcur hrecv hbraid

end LibsignalBinary.UntrustedSpecs.SpqrV1.SyncChain
