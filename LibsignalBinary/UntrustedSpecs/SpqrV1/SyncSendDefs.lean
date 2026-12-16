/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.Encaps1TotalDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSizeDefs
public import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCalibDefs
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Top

/-!
# SPQR V1 Synchronization: Chain, Top-Level State, and Send-Totality Definitions

**Checked by Lean.** Pure specification definitions extracted from
`LibsignalBinary.Proofs.SpqrV1Sync.{ChainSyncBase, TopInSync, SendTotal.Defs,
SendTotal.SizeDefs, SendTotal.TightSize}`:
* Symmetric-chain ghost key schedule and invariants (`ChainSync.dparams`, `stepGen`, `nextAt`,
  `keyAt`, `genAt`, `seedOf`, `seedAt`, `SendDirOk`, `HistRepr`, `RecvDirOk`, `ChainOk`)
* Top-level serialized party state invariants (`TopSync.keyedB`, `chainCur`, `topPb`, `topBytes`,
  `vnOf`, `braidOf`, `initStates`, `SendPrevNil`, `PartyTopW`, `PartyTop`, `recvEqual`)
* Bounded send-totality and tight-size predicates (`SendTotal.BOk`, `phiB`, `RecvSmall`,
  `TopAdvW`, `TopAdv`, `TopStmts`, `BSizeStmt`, `RecvSmallTight`, `DecWFTight`, `BOkTight`).
-/

public section

set_option autoImplicit false

/-! ## Symmetric-Chain Definitions (`ChainSync`) -/

namespace CryptoVerification.SpqrV1Sync.ChainSync

open CryptoVerification.LibsignalSpqrV1
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)

/-- Default chain parameters serialized to protobuf (`max_jump = 25000`, `max_ooo_keys = 2000`). -/
abbrev dparams : ChainParamsPB := ChainParams.default.intoPb

/-- 32 zero bytes, used as the HKDF salt in `Chain.new` and `nextKeyInternal`. -/
abbrev zeros32 : Bytes := List.replicate 32 0#8

/-- 64-byte HKDF output derived when stepping the chain counter from `i` to `i + 1`. -/
@[expose] def stepGen (F : ShaCompress) (next : Bytes) (i : ℕ) : Bytes :=
  spqrHkdfWith F zeros32 next (toBEBytes 4 (BitVec.ofNat 32 (i + 1)) ++ chainNextInfo) 64

/-- Chain value `next` of a direction started at `seed` after `n` derived keys. -/
@[expose] def nextAt (F : ShaCompress) (seed : Bytes) : ℕ → Bytes
  | 0 => seed
  | n + 1 => (stepGen F (nextAt F seed n) n).take 32

/-- Message key at 1-based index `n + 1` of a direction started at `seed`. -/
@[expose] def keyAt (F : ShaCompress) (seed : Bytes) (n : ℕ) : Bytes :=
  ((stepGen F (nextAt F seed n) n).drop 32).take 32

/-- 96-byte epoch generator for chain epoch `e`, incorporating `secret (e + 1)` at each step. -/
@[expose] def genAt (F : ShaCompress) (authKey : Bytes) (secret : ℕ → Bytes) : ℕ → Bytes
  | 0 => spqrHkdfWith F zeros32 authKey chainStartInfo 96
  | e + 1 => spqrHkdfWith F ((genAt F authKey secret e).take 32) (secret (e + 1)) chainAddEpochInfo 96

/-- Directional 32-byte slice of a 96-byte epoch generator (`a2b` at `[32..64]`, `b2a` at `[64..96]`). -/
@[expose] def seedOf (dir : Direction) (g : Bytes) : Bytes :=
  match dir with
  | .a2b => (g.drop 32).take 32
  | .b2a => (g.drop 64).take 32

/-- Initial 32-byte directional seed for `dir` in chain epoch `e`. -/
abbrev seedAt (F : ShaCompress) (authKey : Bytes) (secret : ℕ → Bytes) (dir : Direction) (e : ℕ) :
    Bytes :=
  seedOf dir (genAt F authKey secret e)

/-- Invariant on a send direction that has derived `n` keys from `seed`. -/
structure SendDirOk (F : ShaCompress) (seed : Bytes) (n : ℕ) (d : ChainEpochDirection) : Prop where
  hctr : d.ctr.toNat = n
  hnext : d.next = nextAt F seed n

/-- 36-byte `KeyHistory` entry encoding 4-byte big-endian index `j` followed by 32-byte key `k`. -/
@[expose] def histEntry (j : ℕ) (k : Bytes) : Bytes :=
  toBEBytes 4 (BitVec.ofNat 32 j) ++ k

/-- `KeyHistory` representation invariant: `h` stores `keyAt F seed (j - 1)` for each `j ∈ S`
with no duplicate indices. -/
@[expose] def HistRepr (F : ShaCompress) (seed : Bytes) (S : Finset ℕ) (h : KeyHistory) : Prop :=
  ∃ L : List ℕ, L.Nodup ∧ L.toFinset = S ∧
    h.data = (L.map fun j => histEntry j (keyAt F seed (j - 1))).flatten

/-- Honest receive-direction invariant for accepted index set `R ⊆ [1, ∞)`: `ctr = R.sup id`,
`next = nextAt F seed ctr`, and `prev` represents a set `S` of skipped indices below `ctr`
containing every skipped index `j` with `ctr ≤ j + 2000`. -/
structure RecvDirOk (F : ShaCompress) (seed : Bytes) (R : Finset ℕ) (d : ChainEpochDirection) :
    Prop where
  hpos : ∀ j ∈ R, 1 ≤ j
  hctr : d.ctr.toNat = R.sup id
  hnext : d.next = nextAt F seed d.ctr.toNat
  hprev : ∃ S : Finset ℕ, HistRepr F seed S d.prev ∧
    (∀ j ∈ S, 1 ≤ j ∧ j < d.ctr.toNat ∧ j ∉ R) ∧
    (∀ j, 1 ≤ j → j < d.ctr.toNat → j ∉ R → d.ctr.toNat ≤ j + 2000 → j ∈ S)

/-- Honest symmetric-chain invariant over ghost epoch secrets `secret`, per-epoch send counts
`sendCtr`, and per-epoch received index sets `recvSet`. Links cover `[sendEpoch - 1, currentEpoch]`,
active send directions satisfy `SendDirOk`, and kept receive directions satisfy `RecvDirOk`. -/
structure ChainOk (F : ShaCompress) (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes)
    (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (ch : Chain) : Prop where
  hdir : ch.dir = dir
  hparams : ch.params = dparams
  hsend_le : ch.sendEpoch.toNat ≤ ch.currentEpoch.toNat
  hroot : ch.nextRoot = (genAt F authKey secret ch.currentEpoch.toNat).take 32
  hlen : ch.links.length = ch.currentEpoch.toNat - (ch.sendEpoch.toNat - 1) + 1
  hsendDir : ∀ e, ch.sendEpoch.toNat ≤ e → e ≤ ch.currentEpoch.toNat →
    ∃ l, ch.links[e - (ch.sendEpoch.toNat - 1)]? = some l ∧
      SendDirOk F (seedAt F authKey secret dir e) (sendCtr e) l.send
  hsendOld : ∀ l, 1 ≤ ch.sendEpoch.toNat → ch.links[0]? = some l → l.send.next = []
  hrecvDir : ∀ e, ch.sendEpoch.toNat - 1 ≤ e → e ≤ ch.currentEpoch.toNat →
    ∃ l, ch.links[e - (ch.sendEpoch.toNat - 1)]? = some l ∧
      RecvDirOk F (seedAt F authKey secret dir.switch e) (recvSet e) l.recv
  hfreshSend : ∀ e, ch.currentEpoch.toNat < e → sendCtr e = 0
  hfreshRecv : ∀ e, ch.currentEpoch.toNat < e → recvSet e = ∅

end CryptoVerification.SpqrV1Sync.ChainSync

/-! ## Top-Level Serialized Party State Definitions (`TopSync`) -/

namespace CryptoVerification.SpqrV1Sync.TopSync

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.InSync
open CryptoVerification.SpqrV1Sync.Braid
open CryptoVerification.SpqrV1Sync.ChainSync
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)

/-- Whether a braid state has already emitted the `EpochSecret` of its current braid epoch
(the four CT-side states after `.headerReceived`). -/
@[expose] def keyedB {F : ShaCompress} : St F → Bool
  | .ct1Sampled _ | .ekReceivedCt1Sampled _ | .ct1Acknowledged _ | .ct2Sampled _ => true
  | _ => false

/-- Chain epoch reached by an honest party in braid state `st`. -/
@[expose] def chainCur {F : ShaCompress} (st : St F) : ℕ :=
  st.epoch.toNat - 1 + (if keyedB st then 1 else 0)

/-- `PqRatchetStatePB` record assembled from braid state `st`, `vn?`, and optional `Chain`. -/
@[expose] def topPb {F : ShaCompress} (st : St F) (vn? : Option VersionNegotiationPB) (ch? : Option Chain) :
    PqRatchetStatePB V1State :=
  { inner := some st.into_pb, versionNegotiation := vn?, chain := ch?.map Chain.intoPb }

@[expose] def topBytes (F : ShaCompress) (K : MlKem) (st : St F) (vn? : Option VersionNegotiationPB)
    (ch? : Option Chain) : Bytes :=
  (spqrDeps F K).encodeState (topPb st vn? ch?)

/-- Initial `VersionNegotiationPB` stored by `Top.initialState` (`Version.v1`, `dparams`). -/
@[expose] def vnOf (dir : Direction) (authKey : Bytes) : VersionNegotiationPB :=
  { authKey := authKey, direction := dir.toI32, minVersion := Version.v1.toI32,
    chainParams := some dparams }

/-- Decodes the braid `States` component from serialized `PqRatchetState` bytes. -/
@[expose] def braidOf (F : ShaCompress) (K : MlKem) (bytes : Bytes) : Option (St F) :=
  match LibsignalSpqrV1.decodeState (spqrDeps F K) bytes with
  | .ok pb =>
    match pb.inner with
    | some v =>
      match States.from_pb spqrPolyApi (spqrAuthApi F) v with
      | .ok st => some st
      | .error _ => none
    | none => none
  | .error _ => none

/-- Initial braid state for direction `dir` (`init_a` for `.a2b`, `init_b` for `.b2a`). -/
@[expose] def initStates (F : ShaCompress) (authKey : Bytes) : Direction → Except StatesPanic (St F)
  | .a2b => States.init_a spqrPolyApi (spqrAuthApi F) authKey
  | .b2a => States.init_b spqrPolyApi (spqrAuthApi F) authKey

/-- Every link's send-direction `KeyHistory` is empty (`next_key` never records skipped keys). -/
@[expose] def SendPrevNil (ch : Chain) : Prop :=
  ∀ l ∈ ch.links, l.send.prev.data = []

/-- Witnessed top-level state invariant joining `topBytes`, `ChainOk`, `chainCur`, and
`SendPrevNil`. -/
structure PartyTopW (F : ShaCompress) (K : MlKem) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (st : St F) (sendEp : ℕ) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (bytes : Bytes) (vn? : Option VersionNegotiationPB) (ch? : Option Chain) (chE : Chain) :
    Prop where
  hbytes : bytes = topBytes F K st vn? ch?
  hvn : vn? = none ∨ vn? = some (vnOf dir authKey)
  hch : ch? = some chE ∨
    (ch? = none ∧ vn? = some (vnOf dir authKey) ∧
      chainFromVersionNegotiation (spqrHkdfWith F) (vnOf dir authKey) = .ok chE)
  hok : ChainOk F authKey dir secret sendCtr recvSet chE
  hcur : chE.currentEpoch.toNat = chainCur st
  hsendEp : chE.sendEpoch.toNat = sendEp
  /-- The chain's `sendEpoch` is strictly below the current braid epoch. -/
  hsendLe : sendEp + 1 ≤ st.epoch.toNat
  /-- Every link's send key history is empty (used by `TopSize.partyTop_length_lt`). -/
  hsendPrev : SendPrevNil chE

/-- Existentially quantified top-level honest-party state invariant. -/
@[expose] def PartyTop (F : ShaCompress) (K : MlKem) (authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (st : St F) (sendEp : ℕ) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (bytes : Bytes) : Prop :=
  ∃ vn? ch? chE, PartyTopW F K authKey dir secret st sendEp sendCtr recvSet bytes vn? ch? chE

/-- The `Ordering.equal` v1 message-handling branch of `Top.recv`. -/
@[expose] def recvEqual (F : ShaCompress) (K : MlKem) (st : St F) (vn? : Option VersionNegotiationPB)
    (ch? : Option Chain) (pre : MsgPreamble) : SpqrApiResult Recv := do
  let sckaMsg ← (spqrDeps F K).msgDeserialize pre.epoch pre.remaining
  let st0 ← (spqrDeps F K).statesFromPb st.into_pb
  let (key, st1) ← (spqrDeps F K).statesRecv st0 sckaMsg
  if pre.epoch == 0#64 then
    .error (.panic .recvEpochUnderflow)
  else do
    let chain0 ← SpqrApiResult.ofError
      (chainFrom (spqrHkdfWith F) (ch?.map Chain.intoPb) vn?)
    let chain1 ←
      match key with
      | some epochSecret => SpqrApiResult.ofChainPanic (chain0.addEpoch (spqrHkdfWith F) epochSecret)
      | none => pure chain0
    let (chain2, msgKey) ←
      SpqrApiResult.ofChainResult (chain1.recvKey (spqrHkdfWith F) (pre.epoch - 1#64) pre.index)
    let newStateBytes := (spqrDeps F K).encodeState
      { inner := some ((spqrDeps F K).statesIntoPb st1), versionNegotiation := none,
        chain := some chain2.intoPb }
    let outKey : MessageKey := if msgKey.isEmpty then none else some msgKey
    .ok { state := newStateBytes, key := outKey }

end CryptoVerification.SpqrV1Sync.TopSync

/-! ## Send-Totality and Tight-Size Definitions (`SendTotal`) -/

namespace CryptoVerification.SpqrV1Sync.SendTotal

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1Sync.InSync
open CryptoVerification.SpqrV1Sync.Braid
open CryptoVerification.SpqrV1Sync.ChainSync
open CryptoVerification.SpqrV1Sync.TopSync
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoGames.HKDF (Salt)

/-- Both authenticator keys (`rootKey` and `macKey`) have length `32`. -/
@[expose] def AuthOk (a : Authenticator) : Prop :=
  a.rootKey.length = 32 ∧ a.macKey.length = 32

/-- Polynomial encoder invariant `Erasure.EncInv` for some `len`-byte message. -/
@[expose] def EncWF (len : ℕ) (e : PolyEncoder) : Prop :=
  ∃ msg : Bytes, Erasure.EncInv msg e ∧ msg.length = len

/-- Well-formed polynomial decoder for a `2 * n`-byte message under arbitrary chunks: `16` point
sets, each strictly sorted by `x : GF16` (hence at most `2 ^ 16` points per set). -/
@[expose] def DecWF (n : ℕ) (d : PolyDecoder) : Prop :=
  d.ptsNeeded = n ∧ d.pts.length = 16 ∧
    ∀ j (h : j < d.pts.length), (d.pts[j].vec.map fun pt => pt.x.value.toNat).Pairwise (· < ·)

/-- Well-formed braid state reachable under own sends and adversarial receives: `AuthOk`
authenticators, valid unchunked key/ciphertext lengths (`Codec.UcOk.*`), `EncWF` encoders (`96`,
`1152`, `960`, or `160` bytes), and `DecWF` decoders (`48`, `576`, `480`, or `80` points). -/
@[expose] def BOk {F : ShaCompress} : St F → Prop
  | .keysUnsampled s => AuthOk s.uc.auth
  | .keysSampled s => AuthOk s.uc.auth ∧ Codec.UcOk.ekHeaderSent s.uc ∧ EncWF 96 s.sending_hdr
  | .headerSent s => AuthOk s.uc.auth ∧ Codec.UcOk.ekEkSent s.uc ∧ EncWF 1152 s.sending_ek ∧
      DecWF 480 s.receiving_ct1
  | .ct1Received s => AuthOk s.uc.auth ∧ Codec.UcOk.ekEkSentCt1Received s.uc ∧
      EncWF 1152 s.sending_ek
  | .ekSentCt1Received s => AuthOk s.uc.auth ∧ Codec.UcOk.ekEkSentCt1Received s.uc ∧
      DecWF 80 s.receiving_ct2
  | .noHeaderReceived s => AuthOk s.uc.auth ∧ DecWF 48 s.receiving_hdr
  | .headerReceived s => AuthOk s.uc.auth ∧ Codec.UcOk.ctHeaderReceived s.uc ∧
      DecWF 576 s.receiving_ek
  | .ct1Sampled s => AuthOk s.uc.auth ∧ Codec.UcOk.ctCt1Sent s.uc ∧ EncWF 960 s.sending_ct1 ∧
      DecWF 576 s.receiving_ek
  | .ekReceivedCt1Sampled s => AuthOk s.uc.auth ∧ Codec.UcOk.ctCt1SentEkReceived s.uc ∧
      EncWF 960 s.sending_ct1
  | .ct1Acknowledged s => AuthOk s.uc.auth ∧ Codec.UcOk.ctCt1Sent s.uc ∧
      DecWF 576 s.receiving_ek
  | .ct2Sampled s => AuthOk s.uc.auth ∧ EncWF 160 s.sending_ct2

/-- The three states that have not sent in their epoch yet (`keysUnsampled`: before `generate`;
`noHeaderReceived` / `headerReceived`: before `encaps1`). -/
@[expose] def freshB {F : ShaCompress} : St F → Bool
  | .keysUnsampled _ | .noHeaderReceived _ | .headerReceived _ => true
  | _ => false

/-- Braid send potential `epoch - 1 + (0 if freshB else 1)`, bounding `phiB st ≤ n` after `n` own
sends and arbitrary receives. -/
@[expose] def phiB {F : ShaCompress} (st : St F) : ℕ :=
  st.epoch.toNat - 1 + (if freshB st then 0 else 1)

/-- Every chain link's receive history `l.recv.prev.data` has fewer than `2 ^ 20` bytes. -/
@[expose] def RecvSmall (ch : Chain) : Prop :=
  ∀ l ∈ ch.links, l.recv.prev.data.length < 2 ^ 20

/-- Explicit-witness single-party state invariant after `n` own sends and arbitrary adversarial
receives: serialized `PartyTopW` state, 32-byte `authKey`, `BOk` braid state, `phiB` and send
counters bounded by `n`, and `RecvSmall` chain history. -/
structure TopAdvW (F : ShaCompress) (K : MlKem) (n : ℕ) (bytes authKey : Bytes) (dir : Direction)
    (secret : ℕ → Bytes) (st : St F) (sendEp : ℕ) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ)
    (vn? : Option VersionNegotiationPB) (ch? : Option Chain) (chE : Chain) : Prop where
  htop : PartyTopW F K authKey dir secret st sendEp sendCtr recvSet bytes vn? ch? chE
  hauth : authKey.length = 32
  hbok : BOk st
  hphi : phiB st ≤ n
  hctr : ∀ e, sendCtr e ≤ n
  hsmall : RecvSmall chE

/-- Existentially quantified single-party state invariant (`TopAdvW` for some witnesses). -/
@[expose] def TopAdv (F : ShaCompress) (K : MlKem) (n : ℕ) (bytes : Bytes) : Prop :=
  ∃ authKey dir secret st sendEp sendCtr recvSet vn? ch? chE,
    TopAdvW F K n bytes authKey dir secret st sendEp sendCtr recvSet vn? ch? chE

/-- `spqrV1Init` establishes `TopAdv` at `0` sends. -/
@[expose] def TopInitStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (spqrdir : SpqrDirection) (k : BitVec 256), TopAdv F K 0 (spqrV1Init F K spqrdir k)

/-- Below `2 ^ 32 - 1` sends and given `Encaps1Total` and a 64-byte RNG tape, `(spqrV1 F K).send`
succeeds on any `TopAdv` state. -/
@[expose] def TopTotalStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (n : ℕ) (bytes tape : Bytes), TopAdv F K n bytes → n + 1 < 2 ^ 32 → Encaps1Total K →
    64 ≤ tape.length → ((spqrV1 F K).send bytes tape).isSome

/-- `(spqrV1 F K).send` advances `TopAdv n` to `TopAdv (n + 1)` when `n + 1 < 2 ^ 32`. -/
@[expose] def TopSendClosedStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (n : ℕ) (bytes tape bytes' : Bytes) (salt : Salt) (msg : Bytes), TopAdv F K n bytes →
    n + 1 < 2 ^ 32 → (spqrV1 F K).send bytes tape = some (bytes', salt, msg) →
    TopAdv F K (n + 1) bytes'

/-- `(spqrV1 F K).recv` on any adversarial message preserves `TopAdv n` when `n < 2 ^ 32`. -/
@[expose] def TopRecvClosedStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (n : ℕ) (bytes msg bytes' : Bytes) (salt : Salt), TopAdv F K n bytes → n < 2 ^ 32 →
    (spqrV1 F K).recv bytes msg = .ok (bytes', salt) → TopAdv F K n bytes'

/-- Version-1 (`Ordering::Equal`) branch of `Top.recv`: `recvEqual` preserves `TopAdv n`. -/
@[expose] def TopRecvEqualStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (n : ℕ) (bytes authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes) (st : St F)
    (sendEp : ℕ) (sendCtr : ℕ → ℕ) (recvSet : ℕ → Finset ℕ) (vn? : Option VersionNegotiationPB)
    (ch? : Option Chain) (chE : Chain) (pre : MsgPreamble) (r : Recv),
    TopAdvW F K n bytes authKey dir secret st sendEp sendCtr recvSet vn? ch? chE → n < 2 ^ 32 →
    recvEqual F K st vn? ch? pre = .ok r → TopAdv F K n r.state

/-- Every `TopAdv n` state with `n < 2 ^ 32` has serialized length `< 2 ^ 64`. -/
@[expose] def TopSizeStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (n : ℕ) (bytes : Bytes), TopAdv F K n bytes → n < 2 ^ 32 → bytes.length < 2 ^ 64

/-- `initStates` produces a `BOk` braid state at potential `phiB = 0`. -/
@[expose] def BInitStmt (F : ShaCompress) : Prop :=
  ∀ (authKey : Bytes) (dir : Direction), authKey.length = 32 →
    ∃ st : St F, initStates F authKey dir = .ok st ∧ BOk st ∧ phiB st = 0

/-- `States.send` increases `phiB` by at most `1` and `States.recv` does not increase `phiB`. -/
@[expose] def BPhiStmt (F : ShaCompress) (K : MlKem) : Prop :=
  (∀ (st st' : St F) (tape tape' : Bytes) (m : Msg) (key : Option EpochSecret),
    st.send K tape = .ok ({ msg := m, key := key, state := st' }, tape') →
      phiB st' ≤ phiB st + 1) ∧
  (∀ (st st' : St F) (m : Msg) (key : Option EpochSecret),
    st.recv K m = .ok { key := key, state := st' } → phiB st' ≤ phiB st)

/-- On a 64-byte RNG tape under `Encaps1Total`, `States.send` succeeds on any `BOk` braid state. -/
@[expose] def BSendOkStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (st : St F) (tape : Bytes), BOk st → Encaps1Total K → 64 ≤ tape.length →
    ∃ (v : V1Send spqrPolyApi (spqrAuthApi F)) (tape' : Bytes), st.send K tape = .ok (v, tape')

/-- `States.send` preserves `BOk`. -/
@[expose] def BSendClosedStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (st st' : St F) (tape tape' : Bytes) (m : Msg) (key : Option EpochSecret), BOk st →
    st.send K tape = .ok ({ msg := m, key := key, state := st' }, tape') → BOk st'

/-- The EK-side arms of `States` (`Chunked.SendEk`). -/
@[expose] def isEkSide {F : ShaCompress} : St F → Bool
  | .keysUnsampled _ | .keysSampled _ | .headerSent _ | .ct1Received _
  | .ekSentCt1Received _ => true
  | _ => false

/-- `States.recv` preserves `BOk` on EK-side states. -/
@[expose] def BRecvEkStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (st st' : St F) (m : Msg) (key : Option EpochSecret), isEkSide st = true → BOk st →
    st.recv K m = .ok { key := key, state := st' } → BOk st'

/-- `States.recv` preserves `BOk` on CT-side states. -/
@[expose] def BRecvCtStmt (F : ShaCompress) (K : MlKem) : Prop :=
  ∀ (st st' : St F) (m : Msg) (key : Option EpochSecret), isEkSide st = false → BOk st →
    st.recv K m = .ok { key := key, state := st' } → BOk st'

/-- `States.from_pb` inverts `States.into_pb` on any `BOk` state. -/
@[expose] def BCodecStmt (F : ShaCompress) : Prop :=
  ∀ st : St F, BOk st → States.from_pb spqrPolyApi (spqrAuthApi F) st.into_pb = .ok st

/-- `PolyDecoder.new` on an even byte length produces a `DecWF (len / 2)` decoder. -/
@[expose] def DecFreshStmt : Prop :=
  ∀ len : ℕ, len % 2 = 0 → ∃ d, PolyDecoder.new len = .ok (.ok d) ∧ DecWF (len / 2) d

/-- `PolyDecoder.addChunk` preserves `DecWF n` for arbitrary chunks. -/
@[expose] def DecAddStmt : Prop :=
  ∀ (n : ℕ) (d d' : PolyDecoder) (c : Chunk), DecWF n d → d.addChunk c = .ok d' → DecWF n d'

/-- Any message decoded from a `DecWF n` decoder has length `2 * n`. -/
@[expose] def DecMsgStmt : Prop :=
  ∀ (n : ℕ) (d : PolyDecoder) (out : Bytes), DecWF n d → d.decodedMessage = .ok (some out) →
    out.length = 2 * n

/-- `PolyEncoder.nextChunk` succeeds and preserves `EncWF len` when `len ≤ 2 ^ 20`. -/
@[expose] def EncNextStmt : Prop :=
  ∀ (len : ℕ) (e : PolyEncoder), EncWF len e → len ≤ 2 ^ 20 →
    ∃ e' c, e.nextChunk = .ok (e', c) ∧ EncWF len e'

/-- `PolyEncoder.encodeBytes` succeeds and produces an `EncWF` encoder on even messages of length
`≤ 2 ^ 20`. -/
@[expose] def EncNewStmt : Prop :=
  ∀ msg : Bytes, msg.length % 2 = 0 → msg.length ≤ 2 ^ 20 →
    ∃ e, PolyEncoder.encodeBytes msg = .ok (.ok e) ∧ EncWF msg.length e

/-- Any successful `ChainEpochDirection.key` on a `RecvDirOk` direction yields a fresh index `≥ 1`,
returns the honest key, and preserves `RecvDirOk`. -/
@[expose] def RecvDirStmt (F : ShaCompress) : Prop :=
  ∀ (seed : Bytes) (R : Finset ℕ) (d d' : ChainEpochDirection) (idx : BitVec 32) (out : Bytes),
    seed.length = 32 → RecvDirOk F seed R d →
    d.key (spqrHkdfWith F) idx dparams = .ok (d', out) →
    idx.toNat ∉ R ∧ 1 ≤ idx.toNat ∧ out = keyAt F seed (idx.toNat - 1) ∧
      RecvDirOk F seed (insert idx.toNat R) d'

/-- Any successful `ChainEpochDirection.key` on a `RecvDirOk` direction preserves
`prev.data.length < 2 ^ 20`. -/
@[expose] def RecvPrevStmt (F : ShaCompress) : Prop :=
  ∀ (seed : Bytes) (R : Finset ℕ) (d d' : ChainEpochDirection) (idx : BitVec 32) (out : Bytes),
    seed.length = 32 → RecvDirOk F seed R d → d.prev.data.length < 2 ^ 20 →
    d.key (spqrHkdfWith F) idx dparams = .ok (d', out) → d'.prev.data.length < 2 ^ 20

/-- Any successful `Chain.recvKey` preserves `ChainOk` (for updated receive sets) and `RecvSmall`. -/
@[expose] def ChainRecvStmt (F : ShaCompress) : Prop :=
  ∀ (authKey : Bytes) (dir : Direction) (secret : ℕ → Bytes) (sendCtr : ℕ → ℕ)
    (recvSet : ℕ → Finset ℕ) (ch ch' : Chain) (e : Epoch) (idx : BitVec 32) (out : Bytes),
    ChainOk F authKey dir secret sendCtr recvSet ch → RecvSmall ch →
    ch.recvKey (spqrHkdfWith F) e idx = .ok (ch', out) →
    ∃ recvSet', ChainOk F authKey dir secret sendCtr recvSet' ch' ∧ RecvSmall ch' ∧
      ch'.currentEpoch = ch.currentEpoch ∧ ch'.sendEpoch = ch.sendEpoch

/-- `chainFromVersionNegotiation` produces a `RecvSmall` chain. -/
@[expose] def RecvSmallVNStmt (F : ShaCompress) : Prop :=
  ∀ (vn : VersionNegotiationPB) (ch : Chain),
    chainFromVersionNegotiation (spqrHkdfWith F) vn = .ok ch → RecvSmall ch

/-- `Chain.addEpoch` preserves `RecvSmall`. -/
@[expose] def RecvSmallAddStmt : Prop :=
  ∀ (hkdf : HkdfFn) (ch ch' : Chain) (es : EpochSecret), RecvSmall ch →
    ch.addEpoch hkdf es = .ok ch' → RecvSmall ch'

/-- `Chain.sendKey` preserves `RecvSmall`. -/
@[expose] def RecvSmallSendStmt : Prop :=
  ∀ (hkdf : HkdfFn) (ch ch' : Chain) (e : Epoch) (out : BitVec 32 × Bytes), RecvSmall ch →
    ch.sendKey hkdf e = .ok (ch', out) → RecvSmall ch'

/-- Bundle of the four top-level SPQR V1 send-totality obligations. -/
structure TopStmts (F : ShaCompress) (K : MlKem) : Prop where
  init : TopInitStmt F K
  total : TopTotalStmt F K
  sendClosed : TopSendClosedStmt F K
  recvClosed : TopRecvClosedStmt F K

/-- Every `BOk` braid state satisfies `rawV1State st.into_pb ≤ 2 ^ 40`. -/
@[expose] def BSizeStmt (F : ShaCompress) : Prop :=
  ∀ st : St F, BOk st → CryptoVerification.SpqrV1.Top.StateSize.rawV1State st.into_pb ≤ 2 ^ 40

/-- Every receive history of the chain has at most `2201 * 36 = 79236` bytes. -/
@[expose] def RecvSmallTight (ch : Chain) : Prop :=
  ∀ l ∈ ch.links, l.recv.prev.data.length ≤ 79236

/-- A `DecWF` polynomial decoder in which each polynomial `j`'s stored keys `≥ necessaryPoints j`
number at most `necessaryPoints j`, bounding total stored points per polynomial by
`2 * necessaryPoints j`. -/
@[expose] def DecWFTight (n : ℕ) (d : PolyDecoder) : Prop :=
  DecWF n d ∧
    ∀ j (hj : j < d.pts.length),
      (((d.pts[j]).vec.map fun pt => pt.x.value.toNat).toFinset.filter
        (d.necessaryPoints j ≤ ·)).card ≤ d.necessaryPoints j

/-- Arm-by-arm tight decoder conjunct supplementing `BOk`. -/
@[expose] def DecTightOnly {F : ShaCompress} : St F → Prop
  | .headerSent s => DecWFTight 480 s.receiving_ct1
  | .ekSentCt1Received s => DecWFTight 80 s.receiving_ct2
  | .noHeaderReceived s => DecWFTight 48 s.receiving_hdr
  | .headerReceived s => DecWFTight 576 s.receiving_ek
  | .ct1Sampled s => DecWFTight 576 s.receiving_ek
  | .ct1Acknowledged s => DecWFTight 576 s.receiving_ek
  | _ => True

/-- Tight well-formed braid state (`BOk` + `DecTightOnly`), bounding `rawV1State` by `46880` B. -/
@[expose] def BOkTight {F : ShaCompress} (st : St F) : Prop :=
  BOk st ∧ DecTightOnly st

end CryptoVerification.SpqrV1Sync.SendTotal
