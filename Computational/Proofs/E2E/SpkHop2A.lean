/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkLeakRedModel -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Relabel.GameEq -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Epoch0Events -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.GhostStep
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.SignalWireRoundTrip

/-!
# Proof Obligations for `spkLeakRed` in Hops 1 and 3

**Checked by Lean.**

Proves pure-PRF simulation of `initAOracle` and `receiveB0`, wire-header agreement with
`ratchetKeyAdmissible`, and preservation of the state invariant `SpkStateInv` for `spkLeakRed`.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CryptoGames.CKA CryptoGames.MACScheme CryptoGames.HKDF
  CryptoGames.HMAC CBC CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq

namespace SpkHop2

open CryptoGames.LibsignalSM.Proofs CryptoGames.LibsignalSM.Proofs.Refinement
open CryptoVerification.E2E.Relabel

set_option linter.unusedSectionVars false

variable {Pt : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC] {ℓ : ℕ}

/-! ## Pure PRF simulation -/

/-- Stateless query implementation for the real (`b = false`) branch of `extractPRF F encPt`. -/
@[expose] def purePrfImpl (F : ShaCompress) (encPt : Pt → Bytes) (rk0 : BitVec 256) :
    QueryImpl (unifSpec + prfSpec Pt (BitVec 256)) ProbComp
  | .inl u => QueryImpl.ofLift unifSpec ProbComp u
  | .inr T => pure ((extractPRF F encPt).tag rk0 T)

omit [Zero Pt] [SampleableType Pt] in
theorem simulateQ_prf_false_run' {α : Type} (F : ShaCompress) (encPt : Pt → Bytes)
    (rk0 : BitVec 256) (oa : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) α) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (PRFState (BitVec 256) Pt (BitVec 256)) ProbComp) +
        prfEval (extractPRF F encPt)) oa).run' { key := rk0, b := false } =
      simulateQ (purePrfImpl F encPt rk0) oa := by
  have hrun : (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (PRFState (BitVec 256) Pt (BitVec 256)) ProbComp) +
        prfEval (extractPRF F encPt)) oa).run { key := rk0, b := false } =
      (simulateQ (purePrfImpl F encPt rk0) oa >>= fun a => pure (a, { key := rk0, b := false })) := by
    induction oa using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind t _ ih =>
      rcases t with u | T
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply,
          QueryImpl.ofLift_apply, StateT.run_monadLift, monadLift_self, purePrfImpl,
          bind_assoc, pure_bind]
        exact bind_congr ih
      · exact ih ((extractPRF F encPt).tag rk0 T)
  rw [StateT.run'_eq, hrun, map_eq_bind_pure_comp]; simp

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
@[simp] theorem simulateQ_purePrfImpl_liftM {α : Type} (F : ShaCompress) (encPt : Pt → Bytes)
    (rk0 : BitVec 256) (oa : ProbComp α) :
    simulateQ (purePrfImpl F encPt rk0)
      (liftM oa : OracleComp (unifSpec + prfSpec Pt (BitVec 256)) α) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih => exact bind_congr ih

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
@[simp] theorem simulateQ_purePrfImpl_liftSpkGameM {α : Type}
    (F : ShaCompress) (encPt : Pt → Bytes) (rk0 : BitVec 256)
    (m : StateT (GameSt Bytes ℓ) ProbComp α) (st : GameSt Bytes ℓ) :
    simulateQ (purePrfImpl F encPt rk0) ((liftSpkGameM (Pt := Pt) (ℓ := ℓ) m).run st) = m.run st :=
  simulateQ_purePrfImpl_liftM F encPt rk0 (m.run st)

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
@[simp] theorem simulateQ_purePrfImpl_evalQuery (F : ShaCompress) (encPt : Pt → Bytes)
    (rk0 : BitVec 256) (T : Pt) :
    simulateQ (purePrfImpl F encPt rk0) (evalQuery (Input := Pt) (Tag := BitVec 256) T) =
      pure ((extractPRF F encPt).tag rk0 T) := by
  unfold evalQuery; rw [simulateQ_oracleSpec_query]; rfl

theorem simulateQ_run_stateT {ι₁ ι₂ : Type}
    {ospec₁ : OracleSpec.{0, 0} ι₁} {ospec₂ : OracleSpec.{0, 0} ι₂} {S α : Type}
    (impl : QueryImpl ospec₂ ProbComp)
    (oimpl : QueryImpl ospec₁ (StateT S (OracleComp ospec₂)))
    (oa : OracleComp ospec₁ α) (s : S) :
    simulateQ impl ((simulateQ oimpl oa).run s) =
      (simulateQ (fun t => StateT.mk fun st => simulateQ impl ((oimpl t).run st)) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => rfl
  | query_bind _ _ ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    exact bind_congr fun z => ih z.1 z.2

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem expand_extract_eq_rootPRNG (F : ShaCompress) (encPt : Pt → Bytes)
    (rk : BitVec 256) (T : Pt) :
    (expandPRG F).gen ((extractPRF F encPt).tag rk T) = (rootPRNG F encPt).up rk T := by
  unfold expandPRG extractPRF rootPRNG rootKdf rootExpand hkdf hkdfExtract; dsimp only
  rw [keyToBytes32_bytesToKey32 _ (length_hmacWith F _ _)]

/-- Under `purePrfImpl`, `initAOracle` evaluates to `P.initA ⟨rk0, ck0, s, alice, pqr⟩`. -/
theorem simulateQ_purePrfImpl_initAOracle (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (hX : X25519RealizesDh P.C Dh encPt encT)
    (rk0 ck0 s alice pqr : BitVec 256) :
    simulateQ (purePrfImpl P.C.F encPt rk0) (initAOracle P Dh ck0 s alice pqr) =
      pure (P.initA ⟨rk0, ck0, s, alice, pqr⟩) := by
  have hM := libX25519Rel_model hX
  have hrc := rootCreateChain_generate_honest P.C hM rk0 alice
    (hM.dh_ne_zero s Dh.base hM.base_ne_zero) (encT_bytes_toList hX (Dh.dh s Dh.base))
  unfold initAOracle Params.initA initializeInitiatorSession
  simp only [simulateQ_bind, simulateQ_purePrfImpl_evalQuery, simulateQ_pure, pure_bind,
    expand_extract_eq_rootPRNG, hDh s alice]
  rw [keyPair_generate_publicKey hX s, hrc]; rfl

/-! ## Wire admissibility -/

theorem parse_tryFrom_senderRatchetKey_eq
    (codec : SignalMessageProtoCodec) (w : Bytes) (msg : SignalMessage)
    (htry : SignalMessage.tryFrom codec w = .ok msg) :
    ¬ w.length < 9 ∧
      ((signalWireCodec codec).parse (w.take (w.length - 8))).map (fun p => p.1.senderRatchetKey) =
        some msg.senderRatchetKey := by
  rcases tryFrom_parse_eq codec w msg htry with ⟨hlen, hparse⟩
  exact ⟨hlen, by rw [hparse]; rfl⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem ratchetKeyOnCurve_of_tryFrom
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (c : Bytes) (msg : SignalMessage)
    (horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true)
    (htry : SignalMessage.tryFrom protoSignalCodec c = .ok msg) :
    ∃ T, decT msg.senderRatchetKey = some T ∧ encT T = msg.senderRatchetKey := by
  obtain ⟨hlen, hparse⟩ := parse_tryFrom_senderRatchetKey_eq protoSignalCodec c msg htry
  unfold ratchetKeyAdmissible at horc; simp only [hlen, ↓reduceIte] at horc
  rcases hp : (signalWireCodec protoSignalCodec).parse (c.take (c.length - 8)) with _ | ⟨hdr, ct⟩
  · simp [hp] at hparse
  · rw [hp] at hparse horc
    simp only [Option.map_some, Option.some.injEq] at hparse
    dsimp only at horc; rw [hparse] at horc
    rcases hd : decT msg.senderRatchetKey with _ | T
    · simp [hd] at horc
    · simp only [hd, Bool.and_eq_true, decide_eq_true_eq] at horc
      exact ⟨T, rfl, horc.2⟩

theorem Mut_exec_outgoingFromSessionState (s : SessionState Bytes) :
    ∀ o taken, Mut.exec OutgoingTripleRatchet.fromSessionState s = (.ok o, taken) →
      ∃ sc rem, s.senderChain = some sc ∧ s.remoteIdentity = some rem ∧
        o = ⟨sc.ratchetKey, sc.chainKey, s.previousCounter, s.pqRatchetState,
          BitVec.ofNat 8 s.version.toNat, s.localIdentity, rem⟩ ∧
        taken.sessionVersion = s.sessionVersion ∧
        taken.senderChain = s.senderChain := by
  unfold OutgoingTripleRatchet.fromSessionState
  rw [Mut_exec_bind, Mut_exec_get]; dsimp only
  cases hsc : s.senderChain with
  | none => intro _ _ h; cases h
  | some sc =>
    rw [Mut_exec_bind, Mut_exec_takePqRatchetState]; dsimp only
    rw [Mut_exec_bind, Mut_exec_get]; dsimp only
    split_ifs
    · intro _ _ h; cases h
    · cases hrem : s.remoteIdentity with
      | none => intro _ _ h; cases h
      | some rem =>
        dsimp only; rw [Mut_exec_pure]
        intro _ _ h; cases h; exact ⟨sc, rem, rfl, rfl, rfl, rfl, hsc⟩

theorem Mut_exec_outgoingEncrypt
    (C : Crypto) (codec : SignalMessageProtoCodec) (spqr : Spqr Bytes PQC)
    (ptext : Bytes) (addrs : Option Bytes) (coins : PQC) (o : OutgoingTripleRatchet Bytes) :
    ∀ msg o', Mut.exec (OutgoingTripleRatchet.encrypt C codec spqr ptext addrs coins) o =
        (.ok msg, o') →
      ∃ newPqrState pqrKey pqrMsg,
        spqr.send o.pqrState coins = some (newPqrState, pqrKey, pqrMsg) ∧
        let messageKeys := (o.senderChainKey.messageKeys C.F).generateKeys C.F pqrKey
        let ctext := aesCbcEncrypt C.E messageKeys.cipherKey messageKeys.iv ptext
        msg = SignalMessage.new C.F codec o.sessionVersion messageKeys.macKey addrs
          o.senderRatchetKey.publicKey o.senderChainKey.index o.previousCounter ctext
          o.localIdentityKey o.remoteIdentityKey pqrMsg := by
  unfold OutgoingTripleRatchet.encrypt
  simp only [Mut_exec_bind, Mut_exec_get]
  cases spqr.sendPanics o.pqrState coins
  case true => intro _ _ h; simp [Mut_exec_throw] at h
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hspqr : spqr.send o.pqrState coins with
  | none => intro _ _ h; cases h
  | some val =>
    rcases val with ⟨newPqrState, pqrKey, pqrMsg⟩
    simp only [Mut_exec_bind, Mut_exec_liftE]
    cases o.senderChainKey.nextChainKey C.F with
    | error _ => intro _ _ h; cases h
    | ok _ =>
      simp only [Mut_exec_pure, Mut_exec_set]
      intro _ _ h; cases h; exact ⟨newPqrState, pqrKey, pqrMsg, rfl, rfl⟩

theorem version_of_sessionVersion_current {s : SessionState Bytes}
    (hv : s.sessionVersion = BitVec.ofNat 32 currentVersion.toNat) :
    BitVec.ofNat 8 s.version.toNat = currentVersion := by
  unfold SessionState.version; rw [hv]; decide

theorem ratchetKeyOnCurve_send
    (P : Params Bytes PQC) (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (g : GhostState Bytes)
    (hver : g.session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat)
    (hsc : ∀ sc ∈ g.session.senderChain, ∃ x, sc.ratchetKey = KeyPair.generate P.C x)
    (m : CBC.Plain ℓ) (r : PQC) :
    ratchetKeyAdmissible protoSignalCodec decT encT ((sessionSchemeU P ℓ).send g m r).2 = true := by
  have hrt : RoundTrip.RtHyp P ℓ := ⟨hcodec ▸ signalRoundTripShort_proto, hL, hcodec ▸ signalEncodeFits32_proto⟩
  unfold sessionSchemeU Params.send SessionState.messageEncrypt; dsimp only
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨_ | session, taken⟩
  · rfl
  · dsimp only
    rcases henc : Mut.exec (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m.toList
      (g.session.encryptAddresses (P.sendAddrs g.party)) r) session with ⟨_ | msg, session'⟩
    · rfl
    · dsimp only
      obtain ⟨sc, rem, hsc_some, _, rfl, _, _⟩ :=
        Mut_exec_outgoingFromSessionState g.session session taken hfrom
      obtain ⟨_, pqrKey, pqrMsg, hspqr, hmsg⟩ :=
        Mut_exec_outgoingEncrypt P.C P.codec P.spqr m.toList _ r _ msg session' henc
      obtain ⟨x, hx⟩ := hsc sc (by simp [hsc_some])
      dsimp only at hmsg; rw [version_of_sessionVersion_current hver, hx] at hmsg; subst hmsg
      set mk := (sc.chainKey.messageKeys P.C.F).generateKeys P.C.F pqrKey
      set ctext := aesCbcEncrypt P.C.E mk.cipherKey mk.iv m.toList
      set hdr : SignalHeader := ⟨currentVersion, (KeyPair.generate P.C x).publicKey,
        sc.chainKey.index, g.session.previousCounter, pqrMsg,
        g.session.encryptAddresses (P.sendAddrs g.party)⟩
      set ser := (signalWireCodec P.codec).encode hdr ctext
      set mac := computeMac P.C.F g.session.localIdentity rem mk.macKey ser
      have hmac_len : mac.length = 8 := length_computeMac _ _ _ _ _
      have hsent := RoundTrip.sentAddrs_send P g.session.pendingPreKey g.party
      have hclen : ctext.length = 16 * nBlocks ℓ := by rw [RoundTrip.length_aesCbcEncrypt, m.toList_length]
      have htake : (ser ++ mac).take ((ser ++ mac).length - 8) = ser := by
        rw [List.length_append, hmac_len, Nat.add_sub_cancel,
          List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      have hparse : (signalWireCodec protoSignalCodec).parse ser = some (hdr, ctext) :=
        hcodec ▸ RoundTrip.RtHyp.parse hrt hdr ctext rfl (Or.inr ⟨_, _, _, _, hspqr⟩) hsent hclen
      have hfit32 : (ser ++ mac).length < 2 ^ 32 := by
        rw [List.length_append, hmac_len, show ser = (signalWireCodec protoSignalCodec).encode hdr ctext
          by rw [← hcodec]]
        exact signalEncodeFits32_proto hdr ctext (hL.2.1 _ _ _ _ _ hspqr)
          (fun a ha => RoundTrip.LengthsOk.addrs_lt29 hL hsent a ha)
          (hclen ▸ RoundTrip.LengthsOk.body_lt32 hL)
      change ratchetKeyAdmissible protoSignalCodec decT encT (ser ++ mac) = true
      unfold ratchetKeyAdmissible; split_ifs
      · rfl
      · rw [htake, hparse]; dsimp only [hdr]
        rw [keyPair_generate_publicKey hX x, hdec]; simpa using hfit32

/-! ## `receiveB0` simulation and `SpkStateInv` -/

abbrev spkRState {PQ : Type} (s : SessionState PQ) : RatchetState :=
  ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, maxForwardJumps⟩

theorem spk_ensureReceiverChain_of_none {C : Crypto} {their : PublicKey} {rc : BitVec 256}
    {rk : Ratchet.RootKey} {sc : SenderChain} {rcs : List ReceiverChain}
    {prev : BitVec 32} {mf : ℕ}
    (hnone : rcs.findIdx? (fun c => c.senderRatchetKey == their) = none) :
    Mut.exec (RatchetState.ensureReceiverChain C their rc) ⟨rk, some sc, rcs, prev, mf⟩ =
      match rootCreateChain C rk their sc.ratchetKey.privateKey with
      | .error e => (.error e, ⟨0, some sc, rcs, prev, mf⟩)
      | .ok (rk1, ck1) =>
        match rootCreateChain C rk1 their (KeyPair.generate C rc).privateKey with
        | .error e => (.error e, ⟨0, some sc, rcs, prev, mf⟩)
        | .ok (rk2, ck2) =>
          (.ok ck1, ⟨rk2, some ⟨KeyPair.generate C rc, ck2⟩,
            RatchetState.evictReceiverChains (rcs ++ [⟨their, some ck1, []⟩]),
            if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1, mf⟩) := by
  unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
    RatchetState.findReceiverChainIndex RatchetState.dhRatchetStep
  simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, Mut_exec_takeRootKey,
    Mut_exec_modify, Mut_exec_pure, hnone]
  cases rootCreateChain C rk their sc.ratchetKey.privateKey with
  | error _ => rfl
  | ok p1 => dsimp only; cases rootCreateChain C p1.1 their (KeyPair.generate C rc).privateKey <;> rfl

section SpkTryDec

variable {PQ : Type} [Inhabited PQ] {P : Params PQ PQC}
  {expected : Option Bytes} {msg : SignalMessage} {rc : BitVec 256}

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem tryDecryptFromRecord_err_of_ensure {s : SessionState PQ} {e : SignalProtocolError}
    (hens : (Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) (spkRState s)).1 = .error e) :
    ∃ e', (SessionState.tryDecryptFromRecord P.C P.spqr expected msg .whisper rc s).1 = .error e' := by
  have hdec := tryDecryptFromRecord_eq P.C P.spqr expected msg .whisper rc s
  split_ifs at hdec
  · exact ⟨_, congrArg Prod.fst hdec⟩
  · cases hrem : s.remoteIdentity with
    | none => rw [hrem] at hdec; exact ⟨_, congrArg Prod.fst hdec⟩
    | some _ =>
      rw [hrem] at hdec; dsimp only at hdec
      set step := ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc
      have hrat : (Mut.exec step (spkRState s)).1 = .error e := by
        unfold step ratchetDecryptStep; rw [Mut_exec_bind]
        rcases h : Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) _ with ⟨r, _⟩
        rw [h] at hens; subst hens; rfl
      rcases h : Mut.exec step _ with ⟨r, _⟩
      rw [h] at hrat hdec; dsimp only at hrat; subst hrat; exact ⟨_, congrArg Prod.fst hdec⟩

abbrev spkApplyRatchet {PQ : Type} (s : SessionState PQ) (r : RatchetState) (pqr : PQ) : SessionState PQ :=
  { s with
    previousCounter := r.previousCounter, rootKey := r.rootKey,
    receiverChains := r.receiverChains, senderChain := r.senderChain,
    pqRatchetState := pqr, pendingPreKey := false }

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem spk_tryDecrypt_ok_ratchet {s s_out : SessionState PQ} {m : Bytes}
    (htr : SessionState.tryDecryptFromRecord P.C P.spqr expected msg .whisper rc s = (.ok m, s_out)) :
    ∃ gen r' pqr', Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
        (spkRState s) = (.ok gen, r') ∧
      s_out = spkApplyRatchet s r' pqr' := by
  rw [tryDecryptFromRecord_eq] at htr; split_ifs at htr
  · cases htr
  · cases hrem : s.remoteIdentity with
    | none => rw [hrem] at htr; cases htr
    | some _ =>
      rw [hrem] at htr; dsimp only at htr
      rcases hstep : Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
        (spkRState s) with ⟨_ | gen, r'⟩
      · rw [hstep] at htr; cases htr
      · rw [hstep] at htr; dsimp only [postRatchetDecrypt] at htr; split_ifs at htr
        · cases htr
        cases hspqr : P.spqr.recv s.pqRatchetState msg.pqRatchet with
        | error b => rw [hspqr] at htr; cases b <;> cases htr
        | ok ps =>
          rw [hspqr] at htr; dsimp only at htr; split_ifs at htr
          · cases htr
          · cases haes : aesCbcDecrypt P.C.D ((gen.generateKeys P.C.F ps.2).cipherKey)
              ((gen.generateKeys P.C.F ps.2).iv) msg.ciphertext with
            | none => rw [haes] at htr; cases htr
            | some _ => rw [haes] at htr; injection htr with _ hs_out; subst hs_out; exact ⟨gen, r', ps.1, rfl, rfl⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem spk_tryDecrypt_of_ratchet_map {s : SessionState PQ} {prev : BitVec 32} {rk' : Ratchet.RootKey}
    {rc' : List ReceiverChain} {sc' : Option SenderChain}
    {f : RatchetState → RatchetState} {g : SessionState PQ → SessionState PQ}
    (hrat : match Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc) (spkRState s) with
      | (.ok gen, r_out) =>
        Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
          ⟨rk', sc', rc', prev, maxForwardJumps⟩ = (.ok gen, f r_out)
      | (.error e, _) =>
        (Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
          ⟨rk', sc', rc', prev, maxForwardJumps⟩).1 = .error e)
    (hg : ∀ r' pqr, spkApplyRatchet s (f r') pqr = g (spkApplyRatchet s r' pqr)) :
    let s' : SessionState PQ :=
      { s with previousCounter := prev, rootKey := rk', receiverChains := rc', senderChain := sc' }
    SessionState.tryDecryptFromRecord P.C P.spqr expected msg .whisper rc s' =
      match SessionState.tryDecryptFromRecord P.C P.spqr expected msg .whisper rc s with
      | (.ok m, s_out) => (.ok m, g s_out)
      | (.error err, _) => (.error err, s') := by
  intro s'
  have hdec1 := tryDecryptFromRecord_eq P.C P.spqr expected msg .whisper rc s'
  have hdec2 := tryDecryptFromRecord_eq P.C P.spqr expected msg .whisper rc s
  have hver : s'.version = s.version := rfl
  have hrem : s'.remoteIdentity = s.remoteIdentity := rfl
  rw [hver, hrem] at hdec1
  by_cases hv : s.version.toNat = msg.messageVersion.toNat
  · simp only [ne_eq, hv, not_true_eq_false, ↓reduceIte] at hdec1 hdec2
    cases hrem_opt : s.remoteIdentity with
    | none => rw [hrem_opt] at hdec1 hdec2; rw [hdec1, hdec2]
    | some _ =>
      rw [hrem_opt] at hdec1 hdec2; dsimp only at hdec1 hdec2
      set step := ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc
      rcases h_r : Mut.exec step (spkRState s) with ⟨r_res, r_out⟩
      change match Mut.exec step (spkRState s) with | _ => _ at hrat
      rw [h_r] at hrat hdec2
      cases r_res with
      | error e =>
        rcases h_r1 : Mut.exec step ⟨rk', sc', rc', prev, maxForwardJumps⟩ with ⟨r_res1, _⟩
        rw [h_r1] at hrat hdec1; dsimp only at hrat; subst hrat; rw [hdec1, hdec2]
      | ok gen =>
        rw [hrat] at hdec1
        rw [hdec1, hdec2]; unfold postRatchetDecrypt; dsimp only [s']
        cases P.spqr.recvPanics s.pqRatchetState msg.pqRatchet
        case true => rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases P.spqr.recv s.pqRatchetState msg.pqRatchet with
        | error b => cases b <;> rfl
        | ok ps =>
          dsimp only; split_ifs
          · rfl
          · cases aesCbcDecrypt P.C.D ((gen.generateKeys P.C.F ps.2).cipherKey)
              ((gen.generateKeys P.C.F ps.2).iv) msg.ciphertext with
            | none => rfl
            | some _ => exact congrArg (Prod.mk _) (hg r_out ps.1)
  · simp only [ne_eq, hv, not_false_eq_true, ↓reduceIte] at hdec1 hdec2; rw [hdec1, hdec2]

end SpkTryDec

private theorem receiveB0_purePrfImpl_eq {P : Params Bytes PQC} (hcodec : P.codec = protoSignalCodec)
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hz : ∀ x, Dh.dh x 0 = 0)
    (rk0 ck0 s alice pqr : BitVec 256) (c : Bytes)
    (horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true) (rc : BitVec 256) :
    simulateQ (purePrfImpl P.C.F encPt rk0)
      (receiveB0 P ℓ Dh encT decT s (P.initB ⟨0, ck0, s, alice, pqr⟩) c rc) =
      pure ((sessionSchemeU P ℓ).receive (P.initB ⟨rk0, ck0, s, alice, pqr⟩) c rc) := by
  have hM := libX25519Rel_model hX
  set g1 := P.initB ⟨rk0, ck0, s, alice, pqr⟩
  have hparty : g1.party = .B := rfl
  unfold receiveB0 sessionSchemeU Params.receive; dsimp only; rw [hparty]
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => rfl
  | ok msg =>
    dsimp only
    obtain ⟨T, hdecT, hencT⟩ := ratchetKeyOnCurve_of_tryFrom decT encT c msg horc (hcodec ▸ htry)
    have hpub : msg.senderRatchetKey.bytes.toList = encPt T := hencT ▸ encT_bytes_toList hX T
    have hens_g1 : Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) (spkRState g1.session) = _ :=
      spk_ensureReceiverChain_of_none (C := P.C) (their := msg.senderRatchetKey) (rc := rc)
        (rk := rk0) (sc := ⟨KeyPair.generate P.C s, ⟨ck0, 0⟩⟩) (rcs := []) (prev := 0) (mf := maxForwardJumps) rfl
    set dec := SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .B) msg .whisper rc
    have herr_tr {e : SignalProtocolError}
        (hens : (Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) (spkRState g1.session)).1 = .error e) :
        ∃ e' s', dec g1.session = (.error e', s') := by
      obtain ⟨e', herr⟩ := tryDecryptFromRecord_err_of_ensure (P := P) (expected := P.expectedAddrs .B) (s := g1.session) hens
      change (dec g1.session).1 = _ at herr
      rcases htr : dec g1.session with ⟨_, s'⟩
      rw [htr] at herr; dsimp only at herr; exact ⟨e', s', by rw [herr]⟩
    by_cases hT0 : T = 0
    · subst hT0; simp only [hdecT, true_or, ↓reduceIte, simulateQ_pure]
      have hcc1 := rootCreateChain_generate_zero P.C hM hz rk0 s hpub
      obtain ⟨_, _, htr⟩ := herr_tr (e := .invalidKeyAgreement) (by rw [hens_g1, hcc1])
      rw [htr]; rfl
    · have hnot : ¬ (T = 0 ∨ encT T ≠ msg.senderRatchetKey) := fun h => h.elim hT0 (· hencT)
      have hcc1 := rootCreateChain_generate_honest P.C hM rk0 s hT0 hpub
      simp only [hdecT, hnot, ↓reduceIte, simulateQ_bind, simulateQ_purePrfImpl_evalQuery,
        pure_bind, expand_extract_eq_rootPRNG]
      set up := (rootPRNG P.C.F encPt).up rk0 (Dh.dh s T)
      change rootCreateChain P.C rk0 msg.senderRatchetKey (KeyPair.generate P.C s).privateKey =
        .ok (up.1, ⟨up.2, 0⟩) at hcc1
      cases hcc2 : rootCreateChain P.C up.1 msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
      | error err =>
        dsimp only; rw [simulateQ_pure]
        obtain ⟨_, _, htr⟩ := herr_tr (e := err) (by rw [hens_g1, hcc1]; dsimp only; rw [hcc2])
        rw [htr]; rfl
      | ok pair2 =>
        rcases pair2 with ⟨rk2, ck2⟩; dsimp only
        set s_step : SessionState Bytes :=
          { (P.initB ⟨0, ck0, s, alice, pqr⟩).session with
            previousCounter := 0, rootKey := rk2,
            receiverChains := [⟨msg.senderRatchetKey, some ⟨up.2, 0⟩, []⟩],
            senderChain := some ⟨KeyPair.generate P.C rc, ck2⟩ }
        have hok := spk_tryDecrypt_of_ratchet_map (P := P) (expected := P.expectedAddrs .B)
          (msg := msg) (rc := rc) (s := g1.session) (prev := 0) (rk' := rk2)
          (rc' := [⟨msg.senderRatchetKey, some ⟨up.2, 0⟩, []⟩])
          (sc' := some ⟨KeyPair.generate P.C rc, ck2⟩) (f := id) (g := id)
          (by
            have heq : Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) (spkRState s_step) =
                Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) (spkRState g1.session) := by
              rw [hens_g1, hcc1]; dsimp only; rw [hcc2]
              unfold spkRState RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
                RatchetState.findReceiverChainIndex RatchetState.evictReceiverChains
              simp [s_step, Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, Mut_exec_pure]; rfl
            have hstep : Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc) (spkRState s_step) =
                Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc) (spkRState g1.session) := by
              unfold ratchetDecryptStep; rw [Mut_exec_bind, Mut_exec_bind, heq]
            rw [show (⟨rk2, some ⟨KeyPair.generate P.C rc, ck2⟩,
              [⟨msg.senderRatchetKey, some ⟨up.2, 0⟩, []⟩], 0, maxForwardJumps⟩ : RatchetState) = spkRState s_step from rfl, hstep]
            rcases Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc) (spkRState g1.session)
              with ⟨_ | _, _⟩ <;> rfl)
          (fun _ _ => rfl)
        change dec s_step = _ at hok
        change simulateQ _ (match dec s_step with | _ => _) = pure (Option.map _ (match dec g1.session with | _ => _))
        rw [hok]; dsimp only [dec]
        rcases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .B) msg .whisper rc g1.session
          with ⟨_ | _, _⟩ <;> (dsimp only; rw [simulateQ_pure]; rfl)

/-- Sender-side session invariant: current session version and generated sender ratchet key. -/
@[expose] def SessionSenderInv (P : Params Bytes PQC) (s : SessionState Bytes) : Prop :=
  s.sessionVersion = BitVec.ofNat 32 currentVersion.toNat ∧
  ∀ sc ∈ s.senderChain, ∃ x, sc.ratchetKey = KeyPair.generate P.C x

theorem sessionSenderInv_initA (P : Params Bytes PQC) (k : InitKeys) :
    SessionSenderInv P (P.initA k).session := by
  unfold Params.initA initializeInitiatorSession; dsimp only
  cases rootCreateChain P.C k.rootKey (KeyPair.generate P.C k.bobSpkCoins).publicKey
    (KeyPair.generate P.C k.aliceRatchetCoins).privateKey with
  | error _ => exact ⟨rfl, fun _ h => by cases h⟩
  | ok _ => exact ⟨rfl, fun _ h => by cases h; exact ⟨k.aliceRatchetCoins, rfl⟩⟩

theorem sessionSenderInv_initB (P : Params Bytes PQC) (k : InitKeys) :
    SessionSenderInv P (P.initB k).session :=
  ⟨rfl, fun _ h => by
    simp only [Params.initB, initializeRecipientSession, SessionState.setSenderChain,
      SessionState.new, Option.mem_def, Option.some.injEq] at h
    subst h; exact ⟨k.bobSpkCoins, rfl⟩⟩

theorem sessionSenderInv_send (P : Params Bytes PQC) (g : GhostState Bytes)
    (m : CBC.Plain ℓ) (r : PQC) (hs : SessionSenderInv P g.session) :
    SessionSenderInv P ((sessionSchemeU P ℓ).send g m r).1.session ∧
      ((sessionSchemeU P ℓ).send g m r).1.party = g.party ∧
      (((sessionSchemeU P ℓ).send g m r).1.epoch = g.epoch ∨
        ((sessionSchemeU P ℓ).send g m r).1.epoch = g.epoch + 1) := by
  unfold sessionSchemeU Params.send SessionState.messageEncrypt; dsimp only
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨r_from, taken⟩
  cases r_from with
  | error _ => exact ⟨hs, rfl, Or.inl rfl⟩
  | ok session =>
    dsimp only
    rcases Mut.exec (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m.toList
      (g.session.encryptAddresses (P.sendAddrs g.party)) r) session with ⟨r_enc, _⟩
    cases r_enc with
    | error _ => exact ⟨hs, rfl, Or.inl rfl⟩
    | ok _ =>
      obtain ⟨_, _, _, _, _, hver, hsc⟩ :=
        Mut_exec_outgoingFromSessionState g.session session taken hfrom
      refine ⟨⟨by simp [OutgoingTripleRatchet.applyToSessionState, hver, hs.1], fun sc' hsc' => ?_⟩,
        rfl, by split_ifs; exact Or.inl rfl; exact Or.inr rfl⟩
      simp only [OutgoingTripleRatchet.applyToSessionState, hsc, Option.mem_def,
        Option.map_eq_some_iff] at hsc'
      obtain ⟨sc, hsc_mem, rfl⟩ := hsc'
      exact hs.2 sc hsc_mem

theorem consumeMessageKey_senderChain (F : ShaCompress) (their : PublicKey)
    (ck : LibsignalSession.ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (r : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.senderChain =
      r.senderChain := by
  have h := exec_consumeMessageKey_withSender F their ck counter msgType r r.rootKey r.senderChain
  rw [withSender_self] at h
  simpa [withSender] using congrArg (fun p => p.2.senderChain) h

private theorem ensureReceiverChain_senderChain {C : Crypto} {their : PublicKey} {rc : BitVec 256}
    {ck : LibsignalSession.ChainKey} {r r' : RatchetState}
    (h : Mut.exec (RatchetState.ensureReceiverChain C their rc) r = (.ok ck, r')) :
    r'.senderChain = r.senderChain ∨
      ∃ sck, r'.senderChain = some ⟨KeyPair.generate C rc, sck⟩ := by
  cases r with
  | mk rk sc rcs prev mf =>
    cases hfind : rcs.findIdx? (fun c => c.senderRatchetKey == their) with
    | some idx =>
      unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
        RatchetState.findReceiverChainIndex at h
      simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, hfind] at h
      cases hget : rcs[idx]? with
      | none => rw [hget] at h; cases h
      | some c =>
        rw [hget] at h; dsimp only at h; cases hck : c.chainKey with
        | none => rw [hck] at h; cases h
        | some _ => rw [hck] at h; injection h with _ h2; exact Or.inl (congrArg RatchetState.senderChain h2.symm)
    | none =>
      cases sc with
      | none =>
        unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
          RatchetState.findReceiverChainIndex RatchetState.dhRatchetStep at h
        simp [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, Mut_exec_throw, hfind] at h
      | some sc0 =>
        rw [spk_ensureReceiverChain_of_none hfind] at h
        cases hcc1 : rootCreateChain C rk their sc0.ratchetKey.privateKey with
        | error _ => rw [hcc1] at h; cases h
        | ok p1 =>
          rw [hcc1] at h; dsimp only at h
          cases hcc2 : rootCreateChain C p1.1 their (KeyPair.generate C rc).privateKey with
          | error _ => rw [hcc2] at h; cases h
          | ok p2 => rw [hcc2] at h; injection h with _ h2; exact Or.inr ⟨p2.2, by rw [← h2]⟩

theorem tryDecryptFromRecord_preserve_sender (P : Params Bytes PQC)
    (expected : Option Bytes) (msg : SignalMessage) (rc : BitVec 256)
    (s s_out : SessionState Bytes) (m : Bytes)
    (hs : SessionSenderInv P s)
    (htr : SessionState.tryDecryptFromRecord P.C P.spqr expected msg .whisper rc s =
      (.ok m, s_out)) :
    SessionSenderInv P s_out := by
  obtain ⟨gen, r', pqr', hstep, rfl⟩ := spk_tryDecrypt_ok_ratchet (P := P) htr
  unfold ratchetDecryptStep at hstep; rw [Mut_exec_bind] at hstep
  rcases hens : Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) _
    with ⟨_ | ck, s_ens⟩
  · rw [hens] at hstep; cases hstep
  · rw [hens] at hstep; dsimp only at hstep
    have hcon_sc := consumeMessageKey_senderChain P.C.F msg.senderRatchetKey ck msg.counter .whisper s_ens
    rw [hstep] at hcon_sc
    refine ⟨hs.1, fun sc' hsc' => ?_⟩
    dsimp only [spkApplyRatchet] at hsc'
    rw [hcon_sc] at hsc'
    rcases ensureReceiverChain_senderChain hens with h_eq | ⟨_, h_new⟩
    · rw [h_eq] at hsc'; exact hs.2 sc' hsc'
    · rw [h_new] at hsc'; cases hsc'; exact ⟨rc, rfl⟩

theorem sessionSenderInv_receive (P : Params Bytes PQC) (g : GhostState Bytes)
    (c : Bytes) (rc : BitVec 256) (x : GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ)
    (hs : SessionSenderInv P g.session)
    (hrec : (sessionSchemeU P ℓ).receive g c rc = some x) :
    SessionSenderInv P x.1.session ∧ x.1.party = g.party ∧
      (x.1.epoch = g.epoch ∨ x.1.epoch = g.epoch + 1) ∧
      (g.session.receiverChains = [] → x.1.epoch = g.epoch + 1 ∧ x.2.1 = g.epoch + 1) := by
  unfold sessionSchemeU Params.receive at hrec
  simp only [Option.map_eq_some_iff] at hrec
  obtain ⟨y, hy, rfl⟩ := hrec
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp [htry] at hy
  | ok msg =>
    rw [htry] at hy; dsimp only at hy
    rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg
      .whisper rc g.session with ⟨r_tr, s_out⟩
    rw [htr] at hy
    cases r_tr with
    | error _ => cases hy
    | ok m =>
      dsimp only at hy; injection hy with hy'; subst hy'
      refine ⟨tryDecryptFromRecord_preserve_sender P (P.expectedAddrs g.party) msg rc
        g.session s_out m hs htr, rfl, ?_, fun hrc => by simp [hrc]⟩
      cases g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- Patch Bob's root key at epoch 0 to `rk0`, leaving all other party states unchanged. -/
@[expose] def patchPartySpk (rk0 : BitVec 256) (g : GhostState Bytes) : GhostState Bytes :=
  if g.party == .B && g.epoch == 0 then
    { g with session := { g.session with rootKey := rk0 } }
  else
    g

theorem patchPartySpk_of_not_B0 (rk0 : BitVec 256) (g : GhostState Bytes)
    (h : ¬ (g.party = .B ∧ g.epoch = 0)) :
    patchPartySpk rk0 g = g := by
  unfold patchPartySpk
  have hcond : (g.party == .B && g.epoch == 0) = false := by
    rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    exact Decidable.not_and_iff_or_not.mp h
  rw [hcond]; rfl

@[simp] theorem patchPartySpk_party (rk0 : BitVec 256) (g : GhostState Bytes) :
    (patchPartySpk rk0 g).party = g.party := by unfold patchPartySpk; split_ifs <;> rfl

@[simp] theorem patchPartySpk_epoch (rk0 : BitVec 256) (g : GhostState Bytes) :
    (patchPartySpk rk0 g).epoch = g.epoch := by unfold patchPartySpk; split_ifs <;> rfl

@[simp] theorem patchPartySpk_sessionSenderInv (P : Params Bytes PQC) (rk0 : BitVec 256)
    (g : GhostState Bytes) :
    SessionSenderInv P (patchPartySpk rk0 g).session ↔ SessionSenderInv P g.session := by
  unfold patchPartySpk SessionSenderInv; split_ifs <;> rfl

theorem patchPartySpk_initA (P : Params Bytes PQC) (rk0 ck0 s alice pqr : BitVec 256) :
    patchPartySpk rk0 (P.initA ⟨rk0, ck0, s, alice, pqr⟩) =
      P.initA ⟨rk0, ck0, s, alice, pqr⟩ := by
  apply patchPartySpk_of_not_B0; rintro ⟨hp, _⟩
  have hA : (P.initA ⟨rk0, ck0, s, alice, pqr⟩).party = .A := by
    unfold Params.initA; dsimp only; split <;> rfl
  rw [hA] at hp; cases hp

theorem patchPartySpk_initB (P : Params Bytes PQC) (rk0 ck0 s alice pqr : BitVec 256) :
    patchPartySpk rk0 (P.initB ⟨0, ck0, s, alice, pqr⟩) =
      P.initB ⟨rk0, ck0, s, alice, pqr⟩ := rfl

/-- Game-state invariant for `spkLeakRed`. -/
structure SpkStateInv (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ck0 s alice pqr : BitVec 256) (st : GameSt Bytes ℓ) : Prop where
  b_epoch_zero_iff : (st.st .B).epoch = 0 ↔ st.epoch .B = 0
  b_eq_initB : (st.st .B).epoch = 0 → st.st .B = P.initB ⟨0, ck0, s, alice, pqr⟩
  party_eq : ∀ Q, (st.st Q).party = Q
  sender_inv : ∀ Q, SessionSenderInv P (st.st Q).session
  trans_inv : ∀ r ∈ st.trans,
    0 < r.pos.epoch ∧ ratchetKeyAdmissible protoSignalCodec decT encT r.ct = true

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem spkStateInv_init (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (rk0 ck0 s alice pqr : BitVec 256) (b : Bool) :
    let stA := P.initA ⟨rk0, ck0, s, alice, pqr⟩
    let stB := P.initB ⟨0, ck0, s, alice, pqr⟩
    let initSt : GameSt Bytes ℓ := { st := fun Q => match Q with | .A => stA | .B => stB, b := b }
    SpkStateInv P decT encT ck0 s alice pqr initSt := by
  refine ⟨Iff.rfl, fun _ => rfl, fun Q => ?_, fun Q => ?_, fun _ h => by cases h⟩
  · cases Q; unfold Params.initA; dsimp only; split <;> rfl; rfl
  · cases Q; exact sessionSenderInv_initA P _; exact sessionSenderInv_initB P _

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem patchPartySpk_st_of_noBobEpoch0
    {P : Params Bytes PQC} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ck0 s alice pqr : BitVec 256} {st : GameSt Bytes ℓ}
    (hs : SpkStateInv P decT encT ck0 s alice pqr st)
    (rk0 : BitVec 256) (Q : Party) (hok : noBobSendInEpoch0 st Q = true) :
    patchPartySpk rk0 (st.st Q) = st.st Q ∧ ¬ (Q = .B ∧ (st.st .B).epoch = 0) := by
  have hne : ¬ (Q = .B ∧ (st.st .B).epoch = 0) := by
    rintro ⟨rfl, hb0⟩; simp [noBobSendInEpoch0, hs.b_epoch_zero_iff.mp hb0] at hok
  exact ⟨patchPartySpk_of_not_B0 rk0 (st.st Q) fun ⟨hp, he0⟩ =>
    hne ⟨(hs.party_eq Q).symm.trans hp, (hs.party_eq Q).symm.trans hp ▸ he0⟩, hne⟩

private theorem epMgmt_epoch {st st1 : GameSt Bytes ℓ} {qep : ℕ} {Q : Party} {bad : Bool}
    (hep : st.epMgmt 3 qep Q bad = some st1) (R : Party) :
    st1.epoch R = (if Q.sendsIn (st.epoch Q + 1) then
      Function.update st.epoch Q (st.epoch Q + 1) else st.epoch) R := by
  unfold SM.GameState.epMgmt SM.GameState.leak at hep
  split_ifs at hep <;> injection hep with hep <;> subst hep <;>
    simp only [*, ↓reduceIte, Bool.false_eq_true]

theorem epMgmt_epoch_pos_of_noBobEpoch0 {st st1 : GameSt Bytes ℓ} {qep : ℕ} {Q : Party} {bad : Bool}
    (hok : noBobSendInEpoch0 st Q = true) (hep : st.epMgmt 3 qep Q bad = some st1) :
    0 < st1.epoch Q ∧ (st1.epoch .B = 0 ↔ st.epoch .B = 0) := by
  cases Q with
  | A =>
    rw [epMgmt_epoch hep .A, epMgmt_epoch hep .B]
    by_cases hsend : Party.A.sendsIn (st.epoch .A + 1) = true
    · simp only [hsend, ↓reduceIte, Function.update_self,
        Function.update_of_ne (by decide : Party.B ≠ Party.A), iff_self, and_true]; omega
    · simp only [hsend, Bool.false_eq_true, ↓reduceIte, iff_self, and_true]
      by_cases he0 : st.epoch .A = 0
      · exact absurd (he0 ▸ hsend) (by decide)
      · omega
  | B =>
    rw [epMgmt_epoch hep .B]
    have hb_ne0 : st.epoch .B ≠ 0 := by simpa [noBobSendInEpoch0] using hok
    by_cases hsend : Party.B.sendsIn (st.epoch .B + 1) = true
    · simp only [hsend, ↓reduceIte, Function.update_self]; omega
    · simp only [hsend, Bool.false_eq_true, ↓reduceIte, iff_self, and_true]; omega

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem spkStateInv_epMgmt
    {P : Params Bytes PQC} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ck0 s alice pqr : BitVec 256} {st st1 : GameSt Bytes ℓ} {qep : ℕ} {Q : Party} {bad : Bool}
    (hs : SpkStateInv P decT encT ck0 s alice pqr st)
    (hok : noBobSendInEpoch0 st Q = true) (hep : st.epMgmt 3 qep Q bad = some st1) :
    SpkStateInv P decT encT ck0 s alice pqr st1 ∧ 0 < st1.epoch Q := by
  obtain ⟨hst, htr⟩ := epMgmt_st_trans hep
  obtain ⟨hpos, heB⟩ := epMgmt_epoch_pos_of_noBobEpoch0 hok hep
  exact ⟨⟨hst ▸ heB.trans hs.b_epoch_zero_iff.symm |>.symm, hst ▸ hs.b_eq_initB,
    fun R => hst ▸ hs.party_eq R, fun R => hst ▸ hs.sender_inv R,
    fun r hr => hs.trans_inv r (htr ▸ hr)⟩, hpos⟩

section SpkInvInternal

variable {P : Params Bytes PQC} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ck0 s alice pqr : BitVec 256} {st : GameSt Bytes ℓ}

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
private theorem spkStateInv_update_party {st_next : GameSt Bytes ℓ} {Q : Party} {st' : GhostState Bytes}
    (hs : SpkStateInv P decT encT ck0 s alice pqr st)
    (hst_eq : st_next.st = Function.update st.st Q st')
    (hparty : st'.party = Q) (hsinv : SessionSenderInv P st'.session)
    (hnotB0 : ¬ (st'.party = .B ∧ st'.epoch = 0))
    (hep_A : Q = .A → st_next.epoch .B = st.epoch .B)
    (hep_B : Q = .B → st_next.epoch .B ≠ 0)
    (htr : ∀ r ∈ st_next.trans, 0 < r.pos.epoch ∧ ratchetKeyAdmissible protoSignalCodec decT encT r.ct = true) :
    SpkStateInv P decT encT ck0 s alice pqr st_next := by
  refine ⟨?_, ?_, fun R => ?_, fun R => ?_, htr⟩
  · rw [hst_eq]; cases Q with
    | A => rw [Function.update_of_ne (by decide), hep_A rfl]; exact hs.b_epoch_zero_iff
    | B => rw [Function.update_self]; exact ⟨fun h => absurd ⟨hparty, h⟩ hnotB0, fun h => absurd h (hep_B rfl)⟩
  · rw [hst_eq]; cases Q with
    | A => rw [Function.update_of_ne (by decide)]; exact hs.b_eq_initB
    | B => rw [Function.update_self]; exact fun h => absurd ⟨hparty, h⟩ hnotB0
  · rw [hst_eq]; by_cases hR : R = Q
    · subst hR; simp [hparty]
    · simp [Function.update_of_ne hR, hs.party_eq R]
  · rw [hst_eq]; by_cases hR : R = Q
    · subst hR; simp [hsinv]
    · simp [Function.update_of_ne hR, hs.sender_inv R]

private theorem spkStateInv_record_send
    {hcodec : P.codec = protoSignalCodec} {hL : LengthsOk P ℓ}
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {hX : X25519RealizesDh P.C Dh encPt encT} {hdec : ∀ T, decT (encT T) = some T}
    (rk0 : BitVec 256) (hs1 : SpkStateInv P decT encT ck0 s alice pqr st)
    {Q : Party} (hneB0 : ¬ (Q = .B ∧ (st.st .B).epoch = 0))
    (hpos : 0 < st.epoch Q) (m : CBC.Plain ℓ) (coins : PQC)
    (rec : SM.Record (CBC.Plain ℓ) Bytes) (hrec_ep : rec.pos.epoch = st.epoch Q)
    (hrec_ct : rec.ct = ((sessionSchemeU P ℓ).send (st.st Q) m coins).2) (isChall : Bool) :
    let st' := ((sessionSchemeU P ℓ).send (st.st Q) m coins).1
    patchPartySpk rk0 st' = st' ∧
      SpkStateInv P decT encT ck0 s alice pqr (st.record 3 Q st' rec isChall) := by
  set st' := ((sessionSchemeU P ℓ).send (st.st Q) m coins).1
  obtain ⟨hsend_inv, hsend_party, hsend_ep⟩ :=
    sessionSenderInv_send P (st.st Q) m coins (hs1.sender_inv Q)
  have hst'_party : st'.party = Q := hsend_party.trans (hs1.party_eq Q)
  have hnot_B0 : ¬ (st'.party = .B ∧ st'.epoch = 0) := by
    rintro ⟨hp, he0⟩; rw [hst'_party] at hp; subst hp
    have hb_ne0 : (st.st .B).epoch ≠ 0 := fun h0 => hneB0 ⟨rfl, h0⟩
    change st'.epoch = (st.st .B).epoch ∨ st'.epoch = (st.st .B).epoch + 1 at hsend_ep
    rcases hsend_ep with h1 | h2 <;> omega
  have horc : ratchetKeyAdmissible protoSignalCodec decT encT rec.ct = true :=
    hrec_ct ▸ ratchetKeyOnCurve_send P hcodec hL Dh encPt encT decT hX hdec (st.st Q)
      (hs1.sender_inv Q).1 (hs1.sender_inv Q).2 m coins
  refine ⟨patchPartySpk_of_not_B0 rk0 st' hnot_B0,
    spkStateInv_update_party hs1 rfl hst'_party hsend_inv hnot_B0 (fun _ => rfl)
      (fun hQ h0 => hneB0 ⟨hQ, hs1.b_epoch_zero_iff.mpr h0⟩) fun r hr => ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr_old
  · exact ⟨hrec_ep ▸ hpos, horc⟩
  · exact hs1.trans_inv r hr_old

theorem simulateQ_purePrfImpl_receiveSpk (hcodec : P.codec = protoSignalCodec)
    {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hz : ∀ x, Dh.dh x 0 = 0) {rk0 : BitVec 256}
    (hs : SpkStateInv P decT encT ck0 s alice pqr st)
    (Q : Party) {c : Bytes} (horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true)
    (rc : BitVec 256) :
    simulateQ (purePrfImpl P.C.F encPt rk0) (receiveSpk P ℓ Dh encT decT s (st.st Q) c rc) =
      pure ((sessionSchemeU P ℓ).receive (patchPartySpk rk0 (st.st Q)) c rc) := by
  unfold receiveSpk patchPartySpk
  by_cases hcond : ((st.st Q).party == .B && (st.st Q).epoch == 0) = true
  · simp only [hcond, ↓reduceIte]
    have hcond' := hcond; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcond'
    have hQ : Q = .B := (hs.party_eq Q).symm.trans hcond'.1; subst hQ
    rw [hs.b_eq_initB hcond'.2]
    exact receiveB0_purePrfImpl_eq hcodec hX hz rk0 ck0 s alice pqr c horc rc
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, simulateQ_pure]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem spkStateInv_accept_receive {rk0 : BitVec 256}
    (hs : SpkStateInv P decT encT ck0 s alice pqr st)
    {Q : Party} {c : Bytes} {rc : BitVec 256} {st' : GhostState Bytes} {t' i' : ℕ} {m' : CBC.Plain ℓ}
    (hrec : (sessionSchemeU P ℓ).receive (patchPartySpk rk0 (st.st Q)) c rc = some (st', t', i', m'))
    (pos : SM.Pos) (hpos : Q = .B → (st.st .B).epoch = 0 → t' = 1 → 0 < pos.epoch) :
    patchPartySpk rk0 st' = st' ∧ (Q = .B → (st.st .B).epoch = 0 → 0 < t') ∧
      SpkStateInv P decT encT ck0 s alice pqr (st.accept Q st' pos) := by
  obtain ⟨hst'_inv, hst'_party, hst'_ep, hst'_init⟩ :=
    sessionSenderInv_receive P (patchPartySpk rk0 (st.st Q)) c rc (st', t', i', m')
      ((patchPartySpk_sessionSenderInv P rk0 (st.st Q)).mpr (hs.sender_inv Q)) hrec
  dsimp only at hst'_inv hst'_party hst'_ep hst'_init
  rw [patchPartySpk_party, hs.party_eq Q] at hst'_party
  rw [patchPartySpk_epoch] at hst'_ep hst'_init
  have hB_t' : Q = .B → (st.st .B).epoch = 0 → st'.epoch = 1 ∧ t' = 1 := fun hQ hb0 => by
    subst hQ; have h1 := hst'_init (by rw [hs.b_eq_initB hb0, patchPartySpk_initB]; rfl); omega
  have hnot_B0 : ¬ (st'.party = .B ∧ st'.epoch = 0) := by
    rintro ⟨hp, he0⟩; rw [hst'_party] at hp; subst hp
    by_cases hb0 : (st.st .B).epoch = 0
    · have := (hB_t' rfl hb0).1; omega
    · rcases hst'_ep with h1 | h2 <;> omega
  refine ⟨patchPartySpk_of_not_B0 rk0 st' hnot_B0, fun hQ hb0 => by have := (hB_t' hQ hb0).2; omega,
    spkStateInv_update_party hs rfl hst'_party hst'_inv hnot_B0
      (fun hQ => by subst hQ; simp [SM.GameState.accept, SM.GameState.delete])
      (fun hQ => by
        subst hQ; simp only [SM.GameState.accept, SM.GameState.delete, Function.update_self]
        by_cases hb0 : (st.st .B).epoch = 0
        · have := hpos rfl hb0 (hB_t' rfl hb0).2; omega
        · have : st.epoch .B ≠ 0 := fun h0 => hb0 (hs.b_epoch_zero_iff.mpr h0); omega)
      fun r hr => hs.trans_inv r (List.mem_of_mem_filter hr)⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem spkStateInv_afterCorr (hs : SpkStateInv P decT encT ck0 s alice pqr st) (Q : Party) :
    SpkStateInv P decT encT ck0 s alice pqr (st.afterCorr Q) :=
  ⟨hs.1, hs.2, hs.3, hs.4, hs.5⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem spkStateInv_with_win (hs : SpkStateInv P decT encT ck0 s alice pqr st) (w : Bool) :
    SpkStateInv P decT encT ck0 s alice pqr { st with win := w } :=
  ⟨hs.1, hs.2, hs.3, hs.4, hs.5⟩

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem inTransit_spkStateInv (hs : SpkStateInv P decT encT ck0 s alice pqr st)
    {Q : Party} {c : Bytes} {r : SM.Record (CBC.Plain ℓ) Bytes} (htr : st.inTransit Q c = some r) :
    0 < r.pos.epoch ∧ ratchetKeyAdmissible protoSignalCodec decT encT c = true := by
  have hpred := List.find?_some htr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  exact hpred.2 ▸ hs.trans_inv r (List.mem_of_find?_eq_some htr)

end SpkInvInternal

@[simp] theorem mapSt_noCorrB0 {St₁ St₂ Msg C : Type} (φ : St₁ → St₂)
    (s : SM.GameState St₁ Msg C) (P : Party) :
    noBobCorrInEpoch0 (mapSt φ s) P = noBobCorrInEpoch0 s P := rfl

@[simp] theorem mapSt_noCorrBWin {St₁ St₂ Msg C : Type} (φ : St₁ → St₂)
    (s : SM.GameState St₁ Msg C) (P : Party) :
    noBobCorrWhileAliceBelowEpoch10 (mapSt φ s) P = noBobCorrWhileAliceBelowEpoch10 s P := rfl

@[simp] theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

theorem send_patchPartySpk_eq
    {P : Params Bytes PQC} (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    {ck0 s alice pqr : BitVec 256} (rk0 : BitVec 256) {st1 : GameSt Bytes ℓ}
    (hs1 : SpkStateInv P decT encT ck0 s alice pqr st1)
    (Q : Party) (hneB0 : ¬ (Q = .B ∧ (st1.st .B).epoch = 0))
    (hpos : 0 < st1.epoch Q) (m : CBC.Plain ℓ) (coins : PQC) :
    ((sessionSchemeU P ℓ).send (patchPartySpk rk0 (st1.st Q)) m coins) =
      Prod.map (patchPartySpk rk0) id ((sessionSchemeU P ℓ).send (st1.st Q) m coins) := by
  have hpatch_in : patchPartySpk rk0 (st1.st Q) = st1.st Q :=
    patchPartySpk_of_not_B0 rk0 (st1.st Q) fun ⟨hp, he0⟩ =>
      hneB0 ⟨(hs1.party_eq Q).symm.trans hp, (hs1.party_eq Q).symm.trans hp ▸ he0⟩
  obtain ⟨hpatch_out, _⟩ := spkStateInv_record_send (hcodec := hcodec) (hL := hL) (hX := hX) (hdec := hdec)
    rk0 hs1 hneB0 hpos m coins
    ⟨⟨Q, st1.epoch Q, st1.idx Q + 1⟩, m, ((sessionSchemeU P ℓ).send (st1.st Q) m coins).2⟩
    rfl rfl false
  rw [hpatch_in]; exact Prod.ext hpatch_out.symm rfl

section SpkSendInternal

variable {P : Params Bytes PQC} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {qep : ℕ} {rk0 ck0 s alice pqr : BitVec 256} {st : GameSt Bytes ℓ}

private def spkSendRun (P : Params Bytes PQC) (ℓ qep : ℕ) (Q : Party) (r : Option PQC)
    (isChall checkSafe : Bool) (m : CBC.Plain ℓ) (s0 : GameSt Bytes ℓ) :
    ProbComp (Option Bytes × GameSt Bytes ℓ) :=
  if !noBobSendInEpoch0 s0 Q then pure (none, s0)
  else if s0.win then pure (none, s0)
  else SM.samIfNec r >>= fun cb =>
    match s0.epMgmt 3 qep Q cb.2 with
    | none => pure (none, s0)
    | some st1 =>
      if checkSafe && !st1.safeCh 3 Q then pure (none, s0)
      else
        let out := (sessionSchemeU P ℓ).send (st1.st Q) m cb.1
        pure (some out.2, st1.record 3 Q out.1 ⟨⟨Q, st1.epoch Q, st1.idx Q + 1⟩, m, out.2⟩ isChall)

private theorem transmitR_run_eq (Q : Party) (m : CBC.Plain ℓ) (r : Option PQC) :
    (SM.transmitR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) (Q, m, r)).run st =
      spkSendRun P ℓ qep Q r false false m st := by
  unfold spkSendRun SM.transmitR SM.transmitImpl SMSchemeR.sendPart
    configRefuseEarlyBobCorr configR1OnCurve configR1
  simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hok : noBobSendInEpoch0 st Q = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases hwin : st.win
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind]
      refine bind_congr fun cb => ?_; cases st.epMgmt 3 qep Q cb.2 <;> rfl
    · simp
  · simp [hok]

private theorem challR_run_eq (Q : Party) (m₀ m₁ : CBC.Plain ℓ) (r : Option PQC) :
    (SM.challR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) (Q, m₀, m₁, r)).run st =
      spkSendRun P ℓ qep Q r true true (if st.b then m₁ else m₀) st := by
  unfold spkSendRun SM.challR SM.challImpl SMSchemeR.sendPart
    configRefuseEarlyBobCorr configR1OnCurve configR1 SM.Config.h1
  simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and]
  by_cases hok : noBobSendInEpoch0 st Q = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases hwin : st.win
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, bind_assoc, pure_bind]
      refine bind_congr fun cb => ?_; cases st.epMgmt 3 qep Q cb.2 with
      | none => rfl | some st1 => simp only [Bool.or_false]; split_ifs <;> rfl
    · simp
  · simp [hok]

private theorem spk_send_eq_core (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    {Q : Party} {r : Option PQC} (hs : SpkStateInv P decT encT ck0 s alice pqr st)
    (isChall checkSafe : Bool) (m : CBC.Plain ℓ) :
    spkSendRun P ℓ qep Q r isChall checkSafe m (mapSt (patchPartySpk rk0) st) =
      Prod.map id (mapSt (patchPartySpk rk0)) <$> spkSendRun P ℓ qep Q r isChall checkSafe m st := by
  unfold spkSendRun; rw [mapSt_noBobEpoch0, mapSt_win]
  by_cases hok : noBobSendInEpoch0 st Q = true
  · by_cases hwin : st.win = true
    · simp [hok, hwin]
    · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwin, map_bind, mapSt_epMgmt]
      refine bind_congr fun cb => ?_
      cases hep : st.epMgmt 3 qep Q cb.2 with
      | none => simp
      | some st1 =>
        obtain ⟨hs1, hpos⟩ := spkStateInv_epMgmt hs hok hep
        have hneB01 : ¬ (Q = .B ∧ (st1.st .B).epoch = 0) :=
          (epMgmt_st_trans hep).1 ▸ (patchPartySpk_st_of_noBobEpoch0 hs rk0 Q hok).2
        simp only [Option.map_some, mapSt_safeCh]
        by_cases hcs : (checkSafe && !st1.safeCh 3 Q) = true
        · simp [hcs]
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte, mapSt_st, mapSt_epoch, mapSt_idx, mapSt_record,
            send_patchPartySpk_eq hcodec hL Dh encPt hX hdec rk0 hs1 Q hneB01 hpos m cb.1,
            Prod.map_fst, Prod.map_snd, id_eq, map_pure, Prod.map_apply]
  · simp [hok]

private theorem spk_send_preserve_core (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (rk0 : BitVec 256) {Q : Party} {r : Option PQC}
    (hs : SpkStateInv P decT encT ck0 s alice pqr st) {isChall checkSafe : Bool} {m : CBC.Plain ℓ}
    {z : Option Bytes × GameSt Bytes ℓ}
    (hz : z ∈ support (spkSendRun P ℓ qep Q r isChall checkSafe m st)) :
    SpkStateInv P decT encT ck0 s alice pqr z.2 := by
  unfold spkSendRun at hz
  by_cases hok : noBobSendInEpoch0 st Q = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hz
    split at hz
    · simp at hz; exact hz ▸ hs
    · rw [MonadAttach.mem_support_bind] at hz; rcases hz with ⟨cb, _, hz⟩
      cases hep : st.epMgmt 3 qep Q cb.2 with
      | none => simp [hep] at hz; exact hz ▸ hs
      | some st1 =>
        simp only [hep] at hz; split at hz
        · simp at hz; exact hz ▸ hs
        · simp at hz; subst hz
          obtain ⟨hs1, hpos⟩ := spkStateInv_epMgmt hs hok hep
          have hneB01 : ¬ (Q = .B ∧ (st1.st .B).epoch = 0) :=
            (epMgmt_st_trans hep).1 ▸ (patchPartySpk_st_of_noBobEpoch0 hs rk0 Q hok).2
          exact (spkStateInv_record_send (hcodec := hcodec) (hL := hL) (hX := hX) (hdec := hdec)
            rk0 hs1 hneB01 hpos m cb.1 _ rfl rfl isChall).2
  · simp [hok] at hz; exact hz ▸ hs

theorem transmitR_spk_eq (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (x : Party × CBC.Plain ℓ × Option PQC) (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    (SM.transmitR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run
        (mapSt (patchPartySpk rk0) st) =
      Prod.map id (mapSt (patchPartySpk rk0)) <$>
        (SM.transmitR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st := by
  rcases x with ⟨Q, m, r⟩; rw [transmitR_run_eq, transmitR_run_eq]
  exact spk_send_eq_core hcodec hL hX hdec hs false false m

theorem challR_spk_eq (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC)
    (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    (SM.challR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run
        (mapSt (patchPartySpk rk0) st) =
      Prod.map id (mapSt (patchPartySpk rk0)) <$>
        (SM.challR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st := by
  rcases x with ⟨Q, m₀, m₁, r⟩; rw [challR_run_eq, challR_run_eq, mapSt_b]
  exact spk_send_eq_core hcodec hL hX hdec hs true true (if st.b then m₁ else m₀)

end SpkSendInternal

section SpkSendPreserve

variable (P : Params Bytes PQC) (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
  (qep : ℕ) (rk0 ck0 s alice pqr : BitVec 256)

include hcodec hL Dh encPt hX hdec rk0

theorem transmitR_spk_preserve (x : Party × CBC.Plain ℓ × Option PQC) (st : GameSt Bytes ℓ)
    (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    ∀ z ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st),
      SpkStateInv P decT encT ck0 s alice pqr z.2 := fun z hz => by
  rcases x with ⟨Q, m, r⟩; rw [transmitR_run_eq] at hz
  exact spk_send_preserve_core hcodec hL hX hdec rk0 hs hz

theorem challR_spk_preserve (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (st : GameSt Bytes ℓ)
    (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    ∀ z ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run st),
      SpkStateInv P decT encT ck0 s alice pqr z.2 := fun z hz => by
  rcases x with ⟨Q, m₀, m₁, r⟩; rw [challR_run_eq] at hz
  exact spk_send_preserve_core hcodec hL hX hdec rk0 hs hz

end SpkSendPreserve

end SpkHop2

end CryptoVerification.E2E
