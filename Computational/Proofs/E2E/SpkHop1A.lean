/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Epoch0Events -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Relabel.GameEq -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkLeakRedModel -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.E2E.SpkHop2A

/-!
# Session-Model Relabelling and Epoch-0 Key Coupling for Hop 2

**Checked by Lean.**

Defines `configR1OnCurveSpk` incorporating the early-Bob-corruption guards (`DEV-LS33`, `DEV-LS34`)
and establishes the lazy random-oracle table bijection via `hker`, epoch-0 key patching
(`patchGameSpk`), and oracle step lemmas for Hop 2 coupling.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq

/-! ## Early-Bob-corruption game configuration -/

/-- Extends `configR1OnCurve` with the early-Bob-corruption guards `noBobCorrInEpoch0` (`DEV-LS33`)
and `noBobCorrWhileAliceBelowEpoch10` (`DEV-LS34`). -/
@[expose] def configR1OnCurveSpk {St Msg : Type} (onImage : List (BitVec 8) → Bool) :
    ConfigR St Msg (List (BitVec 8)) :=
  { configR1OnCurve onImage with
    corrOK := fun st P =>
      (configR1OnCurve onImage (St := St) (Msg := Msg)).corrOK st P && noBobCorrInEpoch0 st P &&
          noBobCorrWhileAliceBelowEpoch10 st P }

@[simp] theorem mapSt_noCorrB0 {St₁ St₂ Msg C : Type} (φ : St₁ → St₂)
    (s : GameState St₁ Msg C) (P : Party) :
    noBobCorrInEpoch0 (mapSt φ s) P = noBobCorrInEpoch0 s P := rfl

@[simp] theorem mapSt_noCorrBWin {St₁ St₂ Msg C : Type} (φ : St₁ → St₂)
    (s : GameState St₁ Msg C) (P : Party) :
    noBobCorrWhileAliceBelowEpoch10 (mapSt φ s) P = noBobCorrWhileAliceBelowEpoch10 s P := rfl

/-! ## Hop 2 coupling under the random function -/

set_option linter.unusedSectionVars false

section Hop2Coupling

open CryptoGames.CKA CryptoGames.LibsignalSM.Proofs.Refinement
open HMAC HKDF MACScheme

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQ PQC : Type} [Inhabited PQ] [SampleableType PQC] {ℓ : ℕ}

/-! ### Lazy random-oracle table bijection -/

/-- Maps an abstract point-tag table `L` to the concrete PRF table under scalar `x`. -/
@[expose] def tableFor (Dh : DHFun (BitVec 256) Pt) (x : BitVec 256)
    (L : List (Pt × BitVec 256)) : List (Pt × BitVec 256) :=
  L.map fun pt => (Dh.dh x pt.1, pt.2)

@[expose] def stepTableFor (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (P_pt : Pt) (L : List (Pt × BitVec 256)) :
    ProbComp (BitVec 256 × List (Pt × BitVec 256)) :=
  match (tableFor Dh s L).lookup (Dh.dh s P_pt) with
  | some t => pure (t, L)
  | none => do
    let t ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    return (t, (P_pt, t) :: L)

omit [Zero Pt] [SampleableType Pt] in
theorem prfEval_true_tableFor_bind {Key α : Type}
    (mac : MACScheme Key Pt (BitVec 256)) (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P P' : Pt), Dh.dh x P = Dh.dh x P' ↔ Dh.dh s P = Dh.dh s P')
    (key : Key) (x : BitVec 256) (P_pt : Pt) (L : List (Pt × BitVec 256))
    (F : BitVec 256 × PRFState Key Pt (BitVec 256) → ProbComp α) :
    ((MACScheme.prfEval mac (Dh.dh x P_pt)).run ⟨key, true, tableFor Dh x L⟩ >>= F) =
      (stepTableFor Dh s P_pt L >>= fun r => F (r.1, ⟨key, true, tableFor Dh x r.2⟩)) := by
  have hlook : (tableFor Dh x L).lookup (Dh.dh x P_pt) = (tableFor Dh s L).lookup (Dh.dh s P_pt) := by
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      have hbeq : (Dh.dh x P_pt == Dh.dh x hd.1) = (Dh.dh s P_pt == Dh.dh s hd.1) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact hker x P_pt hd.1
      simp only [tableFor, List.map_cons, List.lookup_cons, hbeq]
      cases Dh.dh s P_pt == Dh.dh s hd.1 <;> [exact ih; rfl]
  unfold MACScheme.prfEval stepTableFor
  simp only [StateT.run_bind, StateT.run_get, pure_bind, ↓reduceIte, hlook]
  cases (tableFor Dh s L).lookup (Dh.dh s P_pt) with
  | some _ => simp [StateT.run_pure]
  | none => simp [StateT.run_monadLift, monadLift_self, StateT.run_set, tableFor]

/-! ### Bob epoch-0 sender-key and Alice head public-key patching -/

@[expose] def setBobSpk (kp : KeyPair) (ck0 : BitVec 256) (g : GhostState PQ) : GhostState PQ :=
  { g with session := { g.session with
      senderChain := g.session.senderChain.map fun _sc => ⟨kp, ⟨ck0, 0⟩⟩ } }

@[expose] def patchBobSpk (kp : KeyPair) (ck0 : BitVec 256) (g : GhostState PQ) : GhostState PQ :=
  if g.epoch = 0 then setBobSpk kp ck0 g else g

@[expose] def setHeadPubKey (spk : PublicKey) (cs : List ReceiverChain) : List ReceiverChain :=
  match cs with
  | [] => []
  | rc :: rest => { rc with senderRatchetKey := spk } :: rest

@[expose] def setAliceSpkPub (spk : PublicKey) (g : GhostState PQ) : GhostState PQ :=
  { g with session := { g.session with
                        receiverChains := setHeadPubKey spk g.session.receiverChains } }

@[expose] def patchAlicePub (spk : PublicKey) (g : GhostState PQ) : GhostState PQ :=
  if 0 ∈ g.chainEpochs then setAliceSpkPub spk g else g

theorem findIdx?_setHeadPubKey (spk : PublicKey) (rc0 : ReceiverChain) (rest : List ReceiverChain)
    (their : PublicKey)
    (hne0 : (rc0.senderRatchetKey == their) = false)
    (hne_spk : (spk == their) = false) :
    (setHeadPubKey spk (rc0 :: rest)).findIdx? (fun c => c.senderRatchetKey == their) =
      (rc0 :: rest).findIdx? (fun c => c.senderRatchetKey == their) := by
  simp [setHeadPubKey, List.findIdx?_cons, hne0, hne_spk]

private theorem length_setHeadPubKey (spk : PublicKey) (cs : List ReceiverChain) :
    (setHeadPubKey spk cs).length = cs.length := by cases cs <;> rfl

private abbrev setHeadR (spk : PublicKey) (r : RatchetState) : RatchetState :=
  { r with receiverChains := setHeadPubKey spk r.receiverChains }

private abbrev SetHeadStep (spk : PublicKey) (rc0 : ReceiverChain) {α : Type}
    (m : Mut RatchetState α) (r : RatchetState) : Prop :=
  Mut.exec m (setHeadR spk r) = ((Mut.exec m r).1, setHeadR spk (Mut.exec m r).2) ∧
  ∃ rest', (Mut.exec m r).2.receiverChains = rc0 :: rest'

section SetHeadInternal

variable {spk their : PublicKey}

private theorem storeSkippedKey_setHeadPubKey {key : MessageKeyGenerator}
    {r : RatchetState} {rc0 : ReceiverChain} {rest : List ReceiverChain}
    (hrc : r.receiverChains = rc0 :: rest)
    (hne0 : (rc0.senderRatchetKey == their) = false) (hne_spk : (spk == their) = false) :
    SetHeadStep spk rc0 (RatchetState.storeSkippedKey their key) r := by
  cases r; dsimp only at hrc; subst hrc
  unfold SetHeadStep RatchetState.storeSkippedKey RatchetState.findReceiverChainIndex
  simp only [setHeadR, Mut_exec_bind, Mut_exec_get, setHeadPubKey, List.findIdx?_cons,
    hne0, hne_spk, Bool.false_eq_true, ↓reduceIte]
  cases rest.findIdx? (fun c => c.senderRatchetKey == their) with
  | none => exact ⟨rfl, rest, rfl⟩
  | some j =>
    dsimp only [Option.map, List.getElem?_cons_succ]
    cases rest[j]? with
    | none => exact ⟨rfl, rest, rfl⟩
    | some _ => exact ⟨rfl, rest.set j _, rfl⟩

private theorem advanceChain_setHeadPubKey {F : ShaState → List (BitVec 8) → ShaState}
    {counter : BitVec 32} :
    ∀ (fuel : ℕ) (ck : LibsignalSession.ChainKey) {r : RatchetState} {rc0 : ReceiverChain}
      {rest : List ReceiverChain},
      r.receiverChains = rc0 :: rest →
      (rc0.senderRatchetKey == their) = false → (spk == their) = false →
      SetHeadStep spk rc0 (RatchetState.advanceChain F their counter fuel ck) r
  | 0, _, _, _, _, hrc, _, _ => ⟨rfl, _, hrc⟩
  | fuel + 1, ck, r, rc0, rest, hrc, hne0, hne_spk => by
    unfold SetHeadStep RatchetState.advanceChain
    by_cases hlt : ck.index < counter
    · simp only [hlt, ↓reduceIte, Mut_exec_bind]
      obtain ⟨hstore, rest1, hrc1⟩ := storeSkippedKey_setHeadPubKey hrc hne0 hne_spk
      rw [hstore]
      rcases h_st : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨r_st, s_st⟩
      rw [h_st] at hrc1
      cases r_st with
      | error _ => exact ⟨rfl, rest1, hrc1⟩
      | ok _ =>
        dsimp only; cases ck.nextChainKey F with
        | error _ => exact ⟨rfl, rest1, hrc1⟩
        | ok ck' => simp only [Mut_exec_liftE]; exact advanceChain_setHeadPubKey fuel ck' hrc1 hne0 hne_spk
    · simp only [hlt, ↓reduceIte]; exact ⟨rfl, rest, hrc⟩

private theorem consumeMessageKey_setHeadPubKey {F : ShaState → List (BitVec 8) → ShaState}
    {ck : LibsignalSession.ChainKey} {counter : BitVec 32} {msgType : MessageType}
    {r : RatchetState} {rc0 : ReceiverChain} {rest : List ReceiverChain}
    (hrc : r.receiverChains = rc0 :: rest)
    (hne0 : (rc0.senderRatchetKey == their) = false) (hne_spk : (spk == their) = false) :
    let m := RatchetState.consumeMessageKey F their ck counter msgType
    Mut.exec m (setHeadR spk r) = ((Mut.exec m r).1, setHeadR spk (Mut.exec m r).2) := by
  intro m; unfold m RatchetState.consumeMessageKey
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, Mut_exec_bind]
    set tk := RatchetState.takeSkippedKey their counter
    have htake : Mut.exec tk (setHeadR spk r) = ((Mut.exec tk r).1, setHeadR spk (Mut.exec tk r).2) := by
      cases r; dsimp only at hrc; subst hrc
      unfold tk RatchetState.takeSkippedKey RatchetState.findReceiverChainIndex
      simp only [setHeadR, Mut_exec_bind, Mut_exec_get, setHeadPubKey, List.findIdx?_cons,
        hne0, hne_spk, Bool.false_eq_true, ↓reduceIte]
      cases rest.findIdx? (fun c => c.senderRatchetKey == their) with
      | none => rfl
      | some j =>
        dsimp only [Option.map, List.getElem?_cons_succ]
        cases rest[j]? with
        | none => rfl
        | some c =>
          dsimp only; cases c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
          | none => rfl
          | some pos => dsimp only; cases c.messageKeys[pos]? <;> rfl
    rw [htake]; rcases Mut.exec tk r with ⟨_ | (_ | _), _⟩ <;> rfl
  · simp only [hlt, ↓reduceIte, Mut_exec_bind, Mut_exec_get]
    by_cases hj : r.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hj, ↓reduceIte]; rfl
    · simp only [hj, ↓reduceIte, Mut_exec_pure, Mut_exec_bind]
      set adv := RatchetState.advanceChain F their counter (counter - ck.index).toNat ck
      obtain ⟨hadv, rest1, hrc1⟩ := advanceChain_setHeadPubKey (counter - ck.index).toNat ck hrc hne0 hne_spk
      rw [hadv]
      rcases h_adv : Mut.exec adv r with ⟨r_adv, s_adv⟩
      rw [h_adv] at hrc1
      cases r_adv with
      | error _ => rfl
      | ok ckOut =>
        dsimp only; cases ckOut.nextChainKey F with
        | error _ => rfl
        | ok ckNext =>
          simp only [Mut_exec_liftE]
          set sr := RatchetState.setReceiverChainKey their ckNext
          have hset : Mut.exec sr (setHeadR spk s_adv) =
              ((Mut.exec sr s_adv).1, setHeadR spk (Mut.exec sr s_adv).2) := by
            cases s_adv; dsimp only at hrc1; subst hrc1
            unfold sr RatchetState.setReceiverChainKey RatchetState.findReceiverChainIndex
            simp only [setHeadR, Mut_exec_bind, Mut_exec_get, setHeadPubKey, List.findIdx?_cons,
              hne0, hne_spk, Bool.false_eq_true, ↓reduceIte]
            cases rest1.findIdx? (fun c => c.senderRatchetKey == their) with
            | none => rfl
            | some j => dsimp only [Option.map, List.getElem?_cons_succ]; cases rest1[j]? <;> rfl
          rw [hset]; rcases Mut.exec sr s_adv with ⟨_ | _, _⟩ <;> rfl

end SetHeadInternal

omit [SampleableType PQC] in
theorem send_with_rk_rc (P : Params PQ PQC) (g : GhostState PQ)
    (f_rk : Ratchet.RootKey → Ratchet.RootKey) (f_rc : List ReceiverChain → List ReceiverChain)
    (m : List (BitVec 8)) (r : PQC) :
    P.send { g with session := { g.session with
        rootKey := f_rk g.session.rootKey, receiverChains := f_rc g.session.receiverChains } } m r =
      ({ (P.send g m r).1 with session := { (P.send g m r).1.session with
          rootKey := f_rk (P.send g m r).1.session.rootKey,
          receiverChains := f_rc (P.send g m r).1.session.receiverChains } },
       (P.send g m r).2) := by
  unfold Params.send SessionState.messageEncrypt SessionState.encryptAddresses
    OutgoingTripleRatchet.applyToSessionState
  set fr := Mut.exec OutgoingTripleRatchet.fromSessionState g.session
  have hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState
      { g.session with rootKey := f_rk g.session.rootKey, receiverChains := f_rc g.session.receiverChains } =
      (fr.1, { fr.2 with rootKey := f_rk fr.2.rootKey, receiverChains := f_rc fr.2.receiverChains }) := by
    unfold fr OutgoingTripleRatchet.fromSessionState SessionState.version
    simp only [Mut_exec_bind, Mut_exec_get]
    cases hsc : g.session.senderChain with
    | none => simp [hsc, Mut_exec_throw]
    | some _ =>
      simp only [hsc, Mut_exec_bind, Mut_exec_get, Mut_exec_takePqRatchetState]
      by_cases hv : 256 ≤ (if g.session.sessionVersion = 0 then (2 : BitVec 32) else g.session.sessionVersion).toNat
      · simp only [hv, ↓reduceIte, Mut_exec_throw, Mut_exec_bind]
      · simp only [hv, ↓reduceIte]; cases g.session.remoteIdentity <;> rfl
  dsimp only; rw [hfrom]
  rcases fr with ⟨_ | o, _⟩
  · rfl
  · dsimp only
    rcases Mut.exec (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m
      (if g.session.pendingPreKey then P.sendAddrs g.party else none) r) o with ⟨_ | _, _⟩ <;> rfl

private theorem send_patchAlicePub (P : Params PQ PQC) (spk : PublicKey)
    (g : GhostState PQ) (m : List (BitVec 8)) (r : PQC) :
    P.send (patchAlicePub spk g) m r =
      (patchAlicePub spk (P.send g m r).1, (P.send g m r).2) := by
  unfold patchAlicePub; rw [(send_preserve_fields P g m r).2.1]
  split
  · exact send_with_rk_rc P g id (setHeadPubKey spk) m r
  · rfl

private theorem ratchetDecryptStep_setHeadPubKey {C : Crypto} {spk their : PublicKey}
    {counter : BitVec 32} {msgType : MessageType} {coins : BitVec 256}
    {r : RatchetState} {rc0 : ReceiverChain} {rest : List ReceiverChain}
    (hrc : r.receiverChains = rc0 :: rest)
    (hne0 : (rc0.senderRatchetKey == their) = false) (hne_spk : (spk == their) = false) :
    let step := ratchetDecryptStep C their counter msgType coins
    let keep := (r.findReceiverChainIndex their).isSome ∨ (rest.length + 1 + 1) - maxReceiverChains = 0
    (match Mut.exec step r with
      | (.ok gen, r') => Mut.exec step (setHeadR spk r) = (.ok gen, if keep then setHeadR spk r' else r')
      | (.error e, _) => (Mut.exec step (setHeadR spk r)).1 = .error e) ∧
    (∀ gen r', Mut.exec step r = (.ok gen, r') →
      if (r.findReceiverChainIndex their).isSome then r'.receiverChains.length = r.receiverChains.length
      else if (rest.length + 1 + 1) - maxReceiverChains = 0 then r'.receiverChains.length = r.receiverChains.length + 1
      else r'.receiverChains.length < r.receiverChains.length + 1) := by
  intro step keep
  have hidx_eq : (setHeadR spk r).findReceiverChainIndex their = r.findReceiverChainIndex their := by
    unfold RatchetState.findReceiverChainIndex; rw [setHeadR, hrc]
    exact findIdx?_setHeadPubKey spk rc0 rest their hne0 hne_spk
  have hidx_val : r.findReceiverChainIndex their =
      Option.map Nat.succ (rest.findIdx? (fun c => c.senderRatchetKey == their)) := by
    unfold RatchetState.findReceiverChainIndex; simp [hrc, List.findIdx?_cons, hne0]
  unfold step ratchetDecryptStep RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
  simp only [Mut_exec_bind, Mut_exec_liftE, Mut_exec_get, hidx_eq, hidx_val]
  cases hf : rest.findIdx? (fun c => c.senderRatchetKey == their) with
  | some j =>
    have hk : keep = true := by simp [keep, hidx_val, hf]
    have hget1 : (setHeadR spk r).receiverChains[j + 1]? = rest[j]? := by simp [hrc, setHeadPubKey]
    have hget2 : r.receiverChains[j + 1]? = rest[j]? := by simp [hrc]
    simp only [Option.map_some, hget1, hget2, hk, ↓reduceIte, Option.isSome_some]
    cases rest[j]? with
    | none => simp
    | some c =>
      cases hck : c.chainKey with
      | none => simp [hck]
      | some ck =>
        simp only [hck, Mut_exec_pure]
        have hcmk := consumeMessageKey_setHeadPubKey (F := C.F) (msgType := msgType) (ck := ck)
          (counter := counter) hrc hne0 hne_spk
        have hlen := consumeMessageKey_length C.F their ck counter msgType r
        refine ⟨?_, fun gen r' hok => by rw [hok] at hlen; exact hlen⟩
        rw [hcmk]; rcases Mut.exec (RatchetState.consumeMessageKey C.F their ck counter msgType) r
          with ⟨_ | _, _⟩ <;> rfl
  | none =>
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    unfold RatchetState.dhRatchetStep RatchetState.evictReceiverChains
    cases hsc : r.senderChain with
    | none => simp [setHeadR, hsc, Mut_exec_bind, Mut_exec_get, Mut_exec_throw]
    | some sc =>
      simp only [setHeadR, hsc, Mut_exec_bind, Mut_exec_get, Mut_exec_takeRootKey,
        Mut_exec_liftE, Mut_exec_modify, Mut_exec_pure]
      cases rootCreateChain C r.rootKey their sc.ratchetKey.privateKey with
      | error _ => simp
      | ok p1 =>
        dsimp only
        cases rootCreateChain C p1.1 their (KeyPair.generate C coins).privateKey with
        | error _ => simp
        | ok p2 =>
          dsimp only; simp only [hrc, setHeadPubKey, List.cons_append, List.length_cons,
            List.length_append, List.length_nil, Nat.zero_add]
          set cmk := RatchetState.consumeMessageKey C.F their p1.2 counter msgType
          rcases Nat.eq_zero_or_pos (rest.length + 1 + 1 - maxReceiverChains) with hd | hpos
          · have hk : keep := Or.inr hd
            simp only [hk, hd, ↓reduceIte, List.drop_zero]
            set s0 : RatchetState :=
              { r with
                rootKey := p2.1, senderChain := some ⟨KeyPair.generate C coins, p2.2⟩,
                previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1,
                receiverChains := rc0 :: (rest ++ [⟨their, some p1.2, []⟩]) }
            have hcmk := consumeMessageKey_setHeadPubKey (F := C.F) (msgType := msgType) (ck := p1.2)
              (counter := counter) (r := s0) rfl hne0 hne_spk
            have hlen := consumeMessageKey_length C.F their p1.2 counter msgType s0
            change (match Mut.exec cmk s0 with
              | (.ok gen, r') => Mut.exec cmk (setHeadR spk s0) = (.ok gen, setHeadR spk r')
              | (.error e, _) => (Mut.exec cmk (setHeadR spk s0)).1 = .error e) ∧ _
            rw [hcmk]
            refine ⟨by rcases Mut.exec cmk s0 with ⟨_ | _, _⟩ <;> rfl, fun gen r' hok => ?_⟩
            rw [hok] at hlen; simp [hlen, s0]
          · obtain ⟨k, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
            have hnz : ¬ (rest.length + 1 + 1 - maxReceiverChains = 0) := by omega
            have hk : ¬ keep := by simp [keep, hidx_val, hf, hnz]
            simp only [hk, hd, ↓reduceIte, List.drop_succ_cons]
            set s0 : RatchetState :=
              { r with
                rootKey := p2.1, senderChain := some ⟨KeyPair.generate C coins, p2.2⟩,
                previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1,
                receiverChains := List.drop k (rest ++ [⟨their, some p1.2, []⟩]) }
            have hlen := consumeMessageKey_length C.F their p1.2 counter msgType s0
            refine ⟨by rcases Mut.exec cmk s0 with ⟨_ | _, _⟩ <;> rfl, fun gen r' hok => ?_⟩
            rw [hok] at hlen; rw [hlen]; simp [s0]

private theorem receive_patchAlicePub_nonSpk (P : Params PQ PQC) (spk₀ spk : PublicKey)
    (g : GhostState PQ) (c : List (BitVec 8)) (rc : BitVec 256)
    (hinv : AliceInv P spk₀ g)
    (hnonSpk : 0 ∉ g.chainEpochs ∨
      ∀ msg, SignalMessage.tryFrom P.codec c = .ok msg →
        (spk₀ == msg.senderRatchetKey) = false ∧ (spk == msg.senderRatchetKey) = false) :
    P.receive (patchAlicePub spk g) c rc =
      (P.receive g c rc).map (fun x => (patchAlicePub spk x.1, x.2)) := by
  rcases hinv with ⟨hparty, hrem, hloc, hlen, ⟨hno0, hpos⟩ | ⟨rest, epochsTail, hrc, hep, hpos⟩⟩
  · simp only [patchAlicePub, hno0, ↓reduceIte]
    cases h : P.receive g c rc with
    | none => rfl
    | some val =>
      rcases val with ⟨g', t, i, m⟩
      obtain ⟨_, _, _, _, hno0', _, _, _⟩ := receive_noZero_props P P.idB g c rc hrem hlen hpos g' t i m h
      simp only [Option.map_some, hno0', ↓reduceIte]
  · rcases hnonSpk with hno0 | hmsg
    · exact absurd (by simp [hep]) hno0
    · have h0 : 0 ∈ g.chainEpochs := by simp [hep]
      simp only [patchAlicePub, h0, ↓reduceIte]
      unfold Params.receive
      cases htry : SignalMessage.tryFrom P.codec c with
      | error _ => simp
      | ok msg =>
        dsimp only [setAliceSpkPub]
        obtain ⟨hne0, hne_spk⟩ := hmsg msg htry
        set fidx := g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey)
        set keep : Prop := fidx.isSome ∨ (rest.length + 1 + 1) - maxReceiverChains = 0
        have hidx_eq : (setHeadPubKey spk g.session.receiverChains).findIdx?
            (·.senderRatchetKey == msg.senderRatchetKey) = fidx := by
          dsimp only [fidx]; rw [hrc]
          exact findIdx?_setHeadPubKey spk ⟨spk₀, some ⟨0, 0⟩, []⟩ rest msg.senderRatchetKey hne0 hne_spk
        have hstep := ratchetDecryptStep_setHeadPubKey (C := P.C) (spk := spk)
          (their := msg.senderRatchetKey) (counter := msg.counter) (msgType := .whisper) (coins := rc)
          (r := SpkHop2.spkRState g.session) hrc hne0 hne_spk
        have hdec := SpkHop2.spk_tryDecrypt_of_ratchet_map (P := P) (expected := P.expectedAddrs g.party)
          (msg := msg) (rc := rc) (s := g.session) (prev := g.session.previousCounter)
          (rk' := g.session.rootKey) (rc' := setHeadPubKey spk g.session.receiverChains)
          (sc' := g.session.senderChain)
          (f := fun r => if keep then setHeadR spk r else r)
          (g := fun s => if keep then { s with receiverChains := setHeadPubKey spk s.receiverChains } else s)
          hstep.1 (fun _ _ => by split_ifs <;> rfl)
        change SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
          { g.session with receiverChains := setHeadPubKey spk g.session.receiverChains } = _ at hdec
        rw [hdec]
        rcases htr : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
          g.session with ⟨_ | ptext, s⟩
        · rfl
        · obtain ⟨gen, r', pqr', hrat, rfl⟩ := SpkHop2.spk_tryDecrypt_ok_ratchet (P := P) htr
          have hlen_r' := hstep.2 gen r' hrat
          dsimp only [RatchetState.findReceiverChainIndex, SpkHop2.spkRState] at hlen_r'
          change (if fidx.isSome then _ else _) at hlen_r'
          dsimp only [SpkHop2.spkApplyRatchet]
          change (match (setHeadPubKey spk g.session.receiverChains).findIdx?
              (·.senderRatchetKey == msg.senderRatchetKey) with | _ => _) =
            Option.map _ (match fidx with | _ => _)
          rw [hidx_eq]
          rcases Option.eq_none_or_eq_some fidx with hidx | ⟨idx, hidx⟩
          · simp only [hidx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hlen_r' ⊢
            set ce1 := g.chainEpochs ++ [g.epoch + 1]
            by_cases hd : (rest.length + 1 + 1) - maxReceiverChains = 0
            · have hk : keep := Or.inr hd
              simp only [hd, ↓reduceIte] at hlen_r'
              have hlen1 : r'.receiverChains.length = ce1.length := by simp [ce1, hlen_r', hlen]
              have h0_1 : 0 ∈ ce1 := by simp [ce1, hep]
              simp only [hk, ↓reduceIte, length_setHeadPubKey, hlen1, Nat.sub_self, List.drop_zero,
                Option.map_some, h0_1]
            · have hk : ¬ keep := by simp [keep, hidx, hd]
              simp only [hd, ↓reduceIte] at hlen_r'
              have hce1 : ce1 = 0 :: (epochsTail ++ [g.epoch + 1]) := by simp [ce1, hep]
              have hdrop_pos : ce1.length - r'.receiverChains.length =
                  ((epochsTail ++ [g.epoch + 1]).length - r'.receiverChains.length) + 1 := by
                rw [hce1]; simp only [List.length_cons, List.length_append]
                have : epochsTail.length + 1 = g.session.receiverChains.length := by
                  rw [← List.length_cons (a := 0), ← hep, hlen]
                omega
              have hno0_drop : 0 ∉ ce1.drop (ce1.length - r'.receiverChains.length) := by
                rw [hdrop_pos, hce1, List.drop_succ_cons]
                intro h0'
                rcases List.mem_append.mp (mem_of_mem_drop _ _ _ h0') with hmem | hmem
                · exact absurd (hpos 0 hmem) (by omega)
                · simp at hmem
              simp only [hk, ↓reduceIte, Option.map_some, hno0_drop]
          · have hk : keep := Or.inl (by simp [hidx])
            simp only [hidx, Option.isSome_some, ↓reduceIte] at hlen_r' ⊢
            simp only [hk, ↓reduceIte, length_setHeadPubKey, hlen_r', hlen, Nat.sub_self, List.drop_zero,
              Option.map_some, h0]

/-! ### Full game-state SPK patching -/

@[expose] def patchPartyPub (spk : PublicKey) (kp : KeyPair) : Party → GhostState PQ → GhostState PQ
  | .A => patchAlicePub spk
  | .B => patchBobSpk kp 0

@[expose] def patchGamePub (C : Crypto) (x : BitVec 256) (s : GameSt PQ ℓ) : GameSt PQ ℓ :=
  { s with st := fun p => match p with
      | .A => patchAlicePub (KeyPair.generate C x).publicKey (s.st .A)
      | .B => patchBobSpk (KeyPair.generate C x) 0 (s.st .B) }

/-- Patches both `(KeyPair.generate C x)` and `ck0` across the game state. -/
@[expose] def patchGameSpk (C : Crypto) (x ck0 : BitVec 256) (s : GameSt PQ ℓ) : GameSt PQ ℓ :=
  patchGameState ck0 (patchGamePub C x s)

omit [Inhabited PQ] in
theorem patchAlicePub_chainEpochs (spk : PublicKey) (g : GhostState PQ) :
    (patchAlicePub spk g).chainEpochs = g.chainEpochs := by
  unfold patchAlicePub setAliceSpkPub; split <;> rfl

omit [Inhabited PQ] in
@[simp]
theorem patchGameSpk_st_A (C : Crypto) (x ck0 : BitVec 256) (s : GameSt PQ ℓ) :
    (patchGameSpk C x ck0 s).st .A =
      patchAlice ck0 (patchAlicePub (KeyPair.generate C x).publicKey (s.st .A)) :=
  rfl

omit [Inhabited PQ] in
@[simp]
theorem patchGameSpk_st_B (C : Crypto) (x ck0 : BitVec 256) (s : GameSt PQ ℓ) :
    (patchGameSpk C x ck0 s).st .B =
      patchBobSpk (KeyPair.generate C x) ck0 (s.st .B) := by
  unfold patchGameSpk patchGameState patchGamePub patchBob patchBobSpk setBobSenderKey setBobSpk
  dsimp only; split_ifs
  · cases (s.st .B).session.senderChain <;> rfl
  · rfl

omit [Inhabited PQ] [SampleableType PQC] in
private theorem gameInv_patchGamePub (P : Params PQ PQC) (spk₀ : PublicKey) (x : BitVec 256)
    (s : GameSt PQ ℓ) (hinv : GameInv P spk₀ s) :
    GameInv P (KeyPair.generate P.C x).publicKey (patchGamePub P.C x s) := by
  refine ⟨?_, ?_, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2⟩
  · rcases hinv.1 with ⟨hp, hrem, hloc, hlen, ⟨hno0, hpos⟩ | ⟨rest, et, hrc, hep, hpos⟩⟩
    · simp only [patchGamePub, patchAlicePub, hno0, ↓reduceIte]
      exact ⟨hp, hrem, hloc, hlen, Or.inl ⟨hno0, hpos⟩⟩
    · have h0 : 0 ∈ (s.st .A).chainEpochs := by simp [hep]
      simp only [patchGamePub, patchAlicePub, setAliceSpkPub, h0, ↓reduceIte]
      exact ⟨hp, hrem, hloc, hlen.trans (length_setHeadPubKey _ _).symm,
        Or.inr ⟨rest, et, by simp [hrc, setHeadPubKey], hep, hpos⟩⟩
  · rcases hinv.2.1 with ⟨hrem, hlen, hpos, h0⟩
    by_cases hep : (s.st .B).epoch = 0
    · obtain ⟨hsep, hrc, _⟩ := h0 hep
      simp only [patchGamePub, patchBobSpk, setBobSpk, hep, ↓reduceIte]
      refine ⟨hrem, hlen, hpos, fun _ => ⟨hsep, hrc, fun sc hsc => ?_⟩⟩
      simp only [Option.mem_def, Option.map_eq_some_iff] at hsc; rcases hsc with ⟨_, _, rfl⟩; rfl
    · simp only [patchGamePub, patchBobSpk, hep, ↓reduceIte]; exact ⟨hrem, hlen, hpos, h0⟩

/-! ### Oracle step lemmas -/

theorem spkForgeTerm_eq_mul_eps0IdealUnit (F : ShaState → List (BitVec 8) → ShaState) (q : ℕ) :
    epoch0ChainForgeryTerm F q = q * eps0IdealUnit F :=
  rfl

@[expose] def prfOracleImpl {Key : Type} (mac : MACScheme Key Pt (BitVec 256)) :
    QueryImpl (unifSpec + prfSpec Pt (BitVec 256))
      (StateT (PRFState Key Pt (BitVec 256)) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
    (StateT (PRFState Key Pt (BitVec 256)) ProbComp) + MACScheme.prfEval mac

omit [Zero Pt] [SampleableType Pt] in
@[local simp]
theorem simulateQ_prfOracleImpl_evalQuery {Key : Type}
    (mac : MACScheme Key Pt (BitVec 256)) (y : Pt) :
    simulateQ (prfOracleImpl mac) (evalQuery y) = MACScheme.prfEval mac y := by
  simp [evalQuery, prfOracleImpl]

@[expose] def initARef (P : Params Bytes PQC) (s prk alice pqr : BitVec 256) : GhostState Bytes :=
  let (rk1, ck1) := (expandPRG P.C.F).gen prk
  let spk := (KeyPair.generate P.C s).publicKey
  let sendingRatchetKey := KeyPair.generate P.C alice
  let sess := ((SessionState.new currentVersion P.idA P.idB rk1
    (P.spqr.init .a2b pqr)).addReceiverChain spk ⟨0, 0⟩).setSenderChain
    sendingRatchetKey ⟨ck1, 0⟩
  ⟨.A, sess.setUnacknowledgedPreKeyMessage, 0, [0]⟩

/-- Reference initial `GameState` after `initAOracle` receives `prk`, with `s` and `ck0 = 0`. -/
@[expose] def initGameSpkRef (P : Params Bytes PQC) (ℓ : ℕ) (b : Bool) (s prk alice pqr : BitVec 256) :
    GameSt Bytes ℓ :=
  { st := fun Q => match Q with
      | .A => initARef P s prk alice pqr
      | .B => P.initB ⟨0, 0, s, alice, pqr⟩,
    b := b }

omit [Zero Pt] [SampleableType Pt] in
theorem initAOracle_true_tableFor_bind {Key α : Type}
    (mac : MACScheme Key Pt (BitVec 256)) (P : Params Bytes PQC)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (hker : ∀ (x : BitVec 256) (P_pt P' : Pt), Dh.dh x P_pt = Dh.dh x P' ↔ Dh.dh s P_pt =
        Dh.dh s P')
    (key : Key) (ck0 x alice pqr : BitVec 256) (L : List (Pt × BitVec 256))
    (F : GhostState Bytes × PRFState Key Pt (BitVec 256) → ProbComp α) :
    ((simulateQ (prfOracleImpl mac) (initAOracle P Dh ck0 x alice pqr)).run
        ⟨key, true, tableFor Dh x L⟩ >>= F) =
      (stepTableFor Dh s (Dh.dh alice Dh.base) L >>= fun r =>
        F (patchAlice ck0 (patchAlicePub (KeyPair.generate P.C x).publicKey
            (initARef P s r.1 alice pqr)),
           ⟨key, true, tableFor Dh x r.2⟩)) := by
  unfold initAOracle
  simp only [simulateQ_bind, simulateQ_prfOracleImpl_evalQuery, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
  rw [prfEval_true_tableFor_bind mac Dh s hker key x (Dh.dh alice Dh.base) L]
  rfl

theorem initGameSpk_eq_patchGameSpk (P : Params Bytes PQC) (ℓ : ℕ) (b : Bool)
    (s prk ck0 x alice pqr : BitVec 256) :
    ({ st := fun Q => match Q with
        | .A => patchAlice ck0 (patchAlicePub (KeyPair.generate P.C x).publicKey
            (initARef P s prk alice pqr))
        | .B => P.initB ⟨0, ck0, x, alice, pqr⟩,
       b := b } : GameSt Bytes ℓ) =
      patchGameSpk P.C x ck0 (initGameSpkRef P ℓ b s prk alice pqr) := by
  unfold patchGameSpk patchGameState patchGamePub initGameSpkRef; congr 1

theorem gameInv_initGameSpkRef (P : Params Bytes PQC) (ℓ : ℕ) (b : Bool)
    (s prk alice pqr : BitVec 256) :
    GameInv P (KeyPair.generate P.C s).publicKey (initGameSpkRef P ℓ b s prk alice pqr) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, Or.inr ⟨[], [], rfl, rfl, by simp⟩⟩,
    ⟨rfl, rfl, by simp [initGameSpkRef, Params.initB], fun _ => ⟨rfl, rfl, fun sc hsc => ?_⟩⟩,
    rfl, rfl, by simp [initGameSpkRef]⟩
  dsimp only [initGameSpkRef, Params.initB, initializeRecipientSession,
    SessionState.new, SessionState.setSenderChain] at hsc
  injection hsc with hsc; subst hsc; rfl

@[expose] def receiveB0Post (P : Params Bytes PQC) (ℓ : ℕ)
    (g : GhostState Bytes) (msg : SignalMessage) (rc prk : BitVec 256) :
    Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) :=
  let (rk1, ck1) := (expandPRG P.C.F).gen prk
  match rootCreateChain P.C rk1 msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with
  | .error _ => none
  | .ok (rk2, ck2) =>
    let sess' : SessionState Bytes :=
      { g.session with
        previousCounter := 0
        rootKey := rk2
        receiverChains := [⟨msg.senderRatchetKey, some ⟨ck1, 0⟩, []⟩]
        senderChain := some ⟨KeyPair.generate P.C rc, ck2⟩ }
    match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .B) msg .whisper rc sess'
        with
    | (.error _, _) => none
    | (.ok m, s_out) =>
      let epochs := ([1] : List ℕ).drop (1 - s_out.receiverChains.length)
      some ({ g with session := s_out, epoch := 1, chainEpochs := epochs },
        1, msg.counter.toNat + 1, padOrTruncatePlain ℓ m)

@[expose] def stepReceiveB0 (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (s : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (L : List (Pt × BitVec 256)) :
    ProbComp (Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256)) := do
  match SignalMessage.tryFrom P.codec c with
  | .error _ => return (none, L)
  | .ok msg =>
    match decT msg.senderRatchetKey with
    | none => return (none, L)
    | some T =>
      if T = 0 ∨ encT T ≠ msg.senderRatchetKey then
        return (none, L)
      else
        let r ← stepTableFor Dh s T L
        return (receiveB0Post P ℓ g msg rc r.1, r.2)

omit [SampleableType Pt] in
theorem receiveB0_eq_bind_receiveB0Post (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (x : BitVec 256)
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256) :
    receiveB0 P ℓ Dh encT decT x g c rc =
      match SignalMessage.tryFrom P.codec c with
      | .error _ => pure none
      | .ok msg =>
        match decT msg.senderRatchetKey with
        | none => pure none
        | some T =>
          if T = 0 ∨ encT T ≠ msg.senderRatchetKey then
            pure none
          else do
            let prk ← evalQuery (Input := Pt) (Tag := BitVec 256) (Dh.dh x T)
            return receiveB0Post P ℓ g msg rc prk := by
  unfold receiveB0 receiveB0Post
  cases SignalMessage.tryFrom P.codec c with
  | error _ => rfl
  | ok msg =>
    dsimp only; cases decT msg.senderRatchetKey with
    | none => rfl
    | some T =>
      dsimp only; split
      · rfl
      · refine bind_congr fun prk => ?_
        cases rootCreateChain P.C ((expandPRG P.C.F).gen prk).1 msg.senderRatchetKey
          (KeyPair.generate P.C rc).privateKey with
        | error _ => rfl
        | ok rkck =>
          rcases rkck with ⟨rk2, ck2⟩; dsimp only
          cases SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .B) msg .whisper rc _ with
          | mk res _ => cases res <;> rfl

theorem receiveB0Post_preserves_BobInv (P : Params Bytes PQC) (ℓ : ℕ)
    (s_ep : ℕ) (g : GhostState Bytes) (msg : SignalMessage) (rc prk : BitVec 256)
    (g' : GhostState Bytes) (t' i' : ℕ) (m' : CBC.Plain ℓ)
    (hinv : BobInv P s_ep g)
    (hpost_eq : receiveB0Post P ℓ g msg rc prk = some (g', t', i', m')) :
    (∀ s_ep', BobInv P s_ep' g') ∧ t' = 1 ∧ g'.epoch = 1 ∧
    ∀ kp ck0, patchBobSpk kp ck0 g' = g' ∧ patchBob ck0 g' = g' := by
  unfold receiveB0Post at hpost_eq; dsimp only at hpost_eq
  cases hrc : rootCreateChain P.C ((expandPRG P.C.F).gen prk).1 msg.senderRatchetKey
    (KeyPair.generate P.C rc).privateKey with
  | error _ => rw [hrc] at hpost_eq; simp at hpost_eq
  | ok rkck =>
    rcases rkck with ⟨rk2, ck2⟩; rw [hrc] at hpost_eq; dsimp only at hpost_eq
    set sess' : SessionState Bytes :=
      { g.session with
        previousCounter := 0, rootKey := rk2,
        receiverChains := [⟨msg.senderRatchetKey, some ⟨((expandPRG P.C.F).gen prk).2, 0⟩, []⟩],
        senderChain := some ⟨KeyPair.generate P.C rc, ck2⟩ }
    rcases htry_dec : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs .B)
      msg .whisper rc sess' with ⟨_ | m_plain, s_out⟩
    · rw [htry_dec] at hpost_eq; simp at hpost_eq
    · rw [htry_dec] at hpost_eq
      simp only [Option.some.injEq, Prod.mk.injEq] at hpost_eq
      rcases hpost_eq with ⟨rfl, rfl, _, _⟩
      obtain ⟨gen, r', pqr', hrat, rfl⟩ := SpkHop2.spk_tryDecrypt_ok_ratchet (P := P) htry_dec
      have hfind0 : (SpkHop2.spkRState sess').findReceiverChainIndex msg.senderRatchetKey = some 0 := by
        unfold RatchetState.findReceiverChainIndex; simp [sess']
      have hlen_sout : r'.receiverChains.length = 1 :=
        ((ratchetDecryptStep_length P.C msg.senderRatchetKey msg.counter .whisper rc
          (SpkHop2.spkRState sess') r' gen hrat).1 0 hfind0).1
      refine ⟨fun _ => ⟨hinv.1, by simp [hlen_sout], fun e he => ?_,
        fun h0 => by contradiction⟩, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
      have hmem := mem_of_mem_drop _ _ _ he; simp only [List.mem_singleton] at hmem; omega

omit [Inhabited PQ] in
private theorem patchGamePub_epMgmt {C : Crypto} {x : BitVec 256}
    {s : GameSt PQ ℓ} {Δ qep : ℕ} {Q : Party} {bad : Bool} :
    (patchGamePub C x s).epMgmt Δ qep Q bad = (s.epMgmt Δ qep Q bad).map (patchGamePub C x) := by
  unfold GameState.epMgmt GameState.safeCh GameState.leak patchGamePub; dsimp only
  split <;> (try split) <;> (try split) <;> rfl

theorem patchGameSpk_epMgmt (C : Crypto) (x ck0 : BitVec 256)
    (s : GameSt PQ ℓ) (Δ qep : ℕ) (Q : Party) (bad : Bool) :
    (patchGameSpk C x ck0 s).epMgmt Δ qep Q bad =
      (s.epMgmt Δ qep Q bad).map (patchGameSpk C x ck0) := by
  unfold patchGameSpk; rw [patchGameState_epMgmt, patchGamePub_epMgmt, Option.map_map]; rfl

theorem patchGameSpk_accept (C : Crypto) (x ck0 : BitVec 256)
    (s : GameSt PQ ℓ) (Q : Party) (st' : GhostState PQ) (pos : Pos) :
    (patchGameSpk C x ck0 s).accept Q
      (patchParty ck0 Q (patchPartyPub (KeyPair.generate C x).publicKey (KeyPair.generate C x) Q
          st')) pos =
      patchGameSpk C x ck0 (s.accept Q st' pos) := by
  set kp := KeyPair.generate C x
  have hpub : (patchGamePub C x s).accept Q (patchPartyPub kp.publicKey kp Q st') pos =
      patchGamePub C x (s.accept Q st' pos) := by
    unfold GameState.accept GameState.delete patchGamePub patchPartyPub; dsimp only
    congr 1; funext p; cases Q <;> cases p <;> rfl
  unfold patchGameSpk; rw [patchGameState_accept, hpub]

theorem send_record_patchGameSpk (P : Params PQ PQC) (ℓ : ℕ) (x ck0 : BitVec 256)
    (spk₀ : PublicKey) (sRef s₁ : GameSt PQ ℓ) (qep : ℕ) (Q : Party) (m : Plain ℓ)
    (coins : PQC) (bad isChall : Bool)
    (hinv : GameInv P spk₀ sRef)
    (hsend : noBobSendInEpoch0 sRef Q = true)
    (hep : sRef.epMgmt 3 qep Q bad = some s₁) :
    let out := (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).send (s₁.st Q) m coins
    let rec' : Record (Plain ℓ) (List (BitVec 8)) := ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, out.2⟩
    ((libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).send ((patchGameSpk P.C x ck0 s₁).st Q) m coins).2 = out.2 ∧
    (patchGameSpk P.C x ck0 s₁).record 3 Q
      ((libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).send ((patchGameSpk P.C x ck0 s₁).st Q) m coins).1
      ⟨⟨Q, (patchGameSpk P.C x ck0 s₁).epoch Q, (patchGameSpk P.C x ck0 s₁).idx Q + 1⟩, m,
        ((libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).send ((patchGameSpk P.C x ck0 s₁).st Q) m coins).2⟩ isChall =
      patchGameSpk P.C x ck0 (s₁.record 3 Q out.1 rec' isChall) ∧
    GameInv P spk₀ (s₁.record 3 Q out.1 rec' isChall) := by
  intro out rec'
  set kpx := KeyPair.generate P.C x
  set spkx := kpx.publicKey
  set sch := libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0
  have hinv_pub := gameInv_patchGamePub P spk₀ x sRef hinv
  have hep_pub : (patchGamePub P.C x sRef).epMgmt 3 qep Q bad = some (patchGamePub P.C x s₁) := by
    rw [patchGamePub_epMgmt, hep]; rfl
  obtain ⟨hc1, hc2, _⟩ := send_record_patchGameState P ℓ ck0 spkx
    (patchGamePub P.C x sRef) (patchGamePub P.C x s₁) qep Q m coins bad isChall hinv_pub hsend hep_pub
  obtain ⟨_, _, hinv_next⟩ := send_record_patchGameState P ℓ 0 spk₀ sRef s₁ qep Q m coins bad isChall hinv hsend hep
  obtain ⟨_, hB_ne, hst, _, _, _, _⟩ := epMgmt_epoch_pos sRef 3 qep Q bad s₁ hsend hep
  have hout_pub : sch.send ((patchGamePub P.C x s₁).st Q) m coins =
      (patchPartyPub spkx kpx Q out.1, out.2) := by
    cases Q with
    | A =>
      dsimp only [out, sch, libsignalSessionSchemeFromEpoch0Keys, patchGamePub, patchPartyPub]
      rw [hst]; exact send_patchAlicePub P spkx (sRef.st .A) m.toList coins
    | B =>
      have hne_ep : (sRef.st .B).epoch ≠ 0 := fun h0 => (hB_ne rfl).1 (hinv.2.1.2.2.2 h0).1
      have hne' : (P.send (sRef.st .B) m.toList coins).1.epoch ≠ 0 :=
        (send_patchBob P 0 (sRef.st .B) m.toList coins hne_ep).2
      dsimp only [out, sch, libsignalSessionSchemeFromEpoch0Keys, patchGamePub, patchPartyPub]
      rw [hst]
      simp only [patchBobSpk, hne_ep, hne', ↓reduceIte]
  have hout_1 : (sch.send ((patchGamePub P.C x s₁).st Q) m coins).1 = patchPartyPub spkx kpx Q out.1 := by rw [hout_pub]
  have hout_2 : (sch.send ((patchGamePub P.C x s₁).st Q) m coins).2 = out.2 := by rw [hout_pub]
  have hpub_rec : (patchGamePub P.C x s₁).record 3 Q (patchPartyPub spkx kpx Q out.1) rec' isChall =
      patchGamePub P.C x (s₁.record 3 Q out.1 rec' isChall) := by
    unfold GameState.record GameState.safeCh patchGamePub patchPartyPub; dsimp only
    congr 1; funext p; cases Q <;> cases p <;> rfl
  refine ⟨hc1.trans hout_2, ?_, hinv_next⟩
  dsimp only [patchGameSpk] at hc2 ⊢
  rw [hc2, hout_1, hout_2]
  exact congrArg (patchGameState ck0) hpub_rec

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [SampleableType PQC] [Inhabited PQ] in
theorem corrR_patchGameSpk (P : Params PQ PQC) (ℓ : ℕ) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (x ck0 : BitVec 256) (spk₀ : PublicKey)
    (sRef : GameSt PQ ℓ) (Q : Party) (hinv : GameInv P spk₀ sRef)
    (hA0 : Q = .A → (configRefuseEarlyBobCorr (Pt := Pt) decT encT).corrOK sRef .A = true →
      0 ∉ (sRef.st .A).chainEpochs) :
    (SM.corrR (configRefuseEarlyBobCorr decT encT) Q).run (patchGameSpk P.C x ck0 sRef) =
      (Prod.map id (patchGameSpk P.C x ck0) <$> (SM.corrR (configRefuseEarlyBobCorr decT encT) Q).run sRef) := by
  unfold SM.corrR
  set cfg := configRefuseEarlyBobCorr (St := GhostState PQ) (Msg := Plain ℓ) decT encT
  set s' := patchGameSpk P.C x ck0 sRef
  have hguard : (s'.win || !s'.corrAllowed Q || (cfg.r1 && inWindow s' Q) || !cfg.corrOK s' Q) =
    (sRef.win || !sRef.corrAllowed Q || (cfg.r1 && inWindow sRef Q) || !cfg.corrOK sRef Q) := rfl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hguard]
  by_cases hg : (sRef.win || !sRef.corrAllowed Q || (cfg.r1 && inWindow sRef Q) || !cfg.corrOK sRef Q) = true
  · simp only [hg, ↓reduceIte, s']; simp
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set,
      StateT.run_pure, pure_bind, map_pure, Prod.map_apply, id_eq]
    have hcorrOK : cfg.corrOK sRef Q = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg; exact hg.2
    cases Q with
    | A =>
      have hstA : s'.st .A = sRef.st .A := by
        simp [s', patchGameSpk_st_A, patchAlice, patchAlicePub, hA0 rfl hcorrOK]
      rw [hstA]; rfl
    | B =>
      have hnoB0 : sRef.epoch .B ≠ 0 := by
        unfold cfg configRefuseEarlyBobCorr noBobCorrInEpoch0 at hcorrOK
        simp only [Bool.and_eq_true, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
          beq_eq_false_iff_ne, ne_eq] at hcorrOK; exact hcorrOK.1.2
      have hne : (sRef.st .B).epoch ≠ 0 := fun h0 => hnoB0 (hinv.2.1.2.2.2 h0).1
      have hstB : s'.st .B = sRef.st .B := by simp [s', patchGameSpk_st_B, patchBobSpk, hne]
      rw [hstB]; rfl

theorem receive_patchGameSpk_of_not_spk (P : Params PQ PQC) (ℓ : ℕ) (x ck0 : BitVec 256)
    (spk₀ : PublicKey) (sRef : GameSt PQ ℓ) (Q : Party) (c : List (BitVec 8)) (rc : BitVec 256)
    (hinv : GameInv P spk₀ sRef)
    (hB_ne : Q = .B → (sRef.st .B).epoch ≠ 0)
    (hnspk₀ : isAliceSpkQuery P spk₀ Q (sRef.st .A) c = false)
    (hnspkx : isAliceSpkQuery P (KeyPair.generate P.C x).publicKey Q (sRef.st .A) c = false) :
    ((libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive ((patchGameSpk P.C x ck0 sRef).st Q) c rc =
      ((libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive (sRef.st Q) c rc).map fun y =>
        (patchParty ck0 Q (patchPartyPub (KeyPair.generate P.C x).publicKey (KeyPair.generate P.C x)
            Q y.1),
         y.2.1, y.2.2.1, y.2.2.2)) ∧
    ∀ st' t' i' m', (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive (sRef.st Q) c rc = some (st', t', i', m') →
      0 < t' ∧
      (∀ pos : Pos, (Q = .A → 0 < pos.epoch) →
        (patchGameSpk P.C x ck0 sRef).accept Q
          (patchParty ck0 Q (patchPartyPub (KeyPair.generate P.C x).publicKey (KeyPair.generate P.C
              x) Q st')) pos =
          patchGameSpk P.C x ck0 (sRef.accept Q st' pos) ∧
        GameInv P spk₀ (sRef.accept Q st' pos)) := by
  set kpx := KeyPair.generate P.C x
  set spkx := kpx.publicKey
  set sch := libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0
  have hinv_pub := gameInv_patchGamePub P spk₀ x sRef hinv
  have hnspkx_pub : isAliceSpkQuery P spkx Q ((patchGamePub P.C x sRef).st .A) c = false := by
    simpa only [isAliceSpkQuery, patchGamePub, patchAlicePub_chainEpochs] using hnspkx
  have hstep1 := receive_patchGameState_of_not_spk P ℓ ck0 spkx (patchGamePub P.C x sRef) Q c rc hinv_pub hnspkx_pub
  have hstep0 := receive_patchGameState_of_not_spk P ℓ 0 spk₀ sRef Q c rc hinv hnspk₀
  have hpub : sch.receive ((patchGamePub P.C x sRef).st Q) c rc =
      (sch.receive (sRef.st Q) c rc).map fun y => (patchPartyPub spkx kpx Q y.1, y.2.1, y.2.2.1, y.2.2.2) := by
    cases Q with
    | A =>
      have hnonSpk : 0 ∉ (sRef.st .A).chainEpochs ∨
          ∀ msg, SignalMessage.tryFrom P.codec c = .ok msg →
            ((spk₀ == msg.senderRatchetKey) = false ∧ (spkx == msg.senderRatchetKey) = false) := by
        by_cases h0 : 0 ∈ (sRef.st .A).chainEpochs
        · refine Or.inr fun msg htry => ?_
          unfold isAliceSpkQuery at hnspk₀ hnspkx
          simp only [beq_self_eq_true, h0, decide_true, Bool.and_self, Bool.true_and, htry] at hnspk₀ hnspkx
          exact ⟨hnspk₀, hnspkx⟩
        · exact Or.inl h0
      have hA := receive_patchAlicePub_nonSpk P spk₀ spkx (sRef.st .A) c rc hinv.1 hnonSpk
      unfold sch libsignalSessionSchemeFromEpoch0Keys; dsimp only [patchGamePub, patchPartyPub]
      rw [hA]; cases P.receive (sRef.st .A) c rc <;> rfl
    | B =>
      have hne0 : (sRef.st .B).epoch ≠ 0 := hB_ne rfl
      unfold sch libsignalSessionSchemeFromEpoch0Keys; dsimp only [patchGamePub, patchPartyPub]
      rw [show patchBobSpk kpx 0 (sRef.st .B) = sRef.st .B by simp [patchBobSpk, hne0]]
      cases hrecv : P.receive (sRef.st .B) c rc with
      | none => rfl
      | some val =>
        rcases val with ⟨st', t', i', m'⟩
        obtain ⟨_, _, _, _, _, _, _, hep_cases⟩ :=
          receive_noZero_props P P.idA (sRef.st .B) c rc hinv.2.1.1 hinv.2.1.2.1 hinv.2.1.2.2.1 st' t' i' m' hrecv
        have hne' : st'.epoch ≠ 0 := by rcases hep_cases with ⟨heq, _⟩ | heq; exact heq.symm ▸ hne0; omega
        simp only [Option.map_some, patchBobSpk, hne', ↓reduceIte]
  refine ⟨by dsimp only [patchGameSpk]; rw [hstep1.1, hpub, Option.map_map]; rfl,
    fun st' t' i' m' hrecv => ?_⟩
  have h0 := hstep0.2 st' t' i' m' hrecv
  exact ⟨h0.1, fun pos hpos => ⟨patchGameSpk_accept P.C x ck0 sRef Q st' pos, h0.2 pos hpos⟩⟩

theorem receive_patchGameSpk_of_spk_test_false (P : Params PQ PQC) (ℓ : ℕ) (x ck0 : BitVec 256)
    (spk₀ : PublicKey) (sRef : GameSt PQ ℓ) (Q : Party) (c : List (BitVec 8)) (rc : BitVec 256)
    (hinv : GameInv P spk₀ sRef)
    (hspk : isAliceSpkQuery P (KeyPair.generate P.C x).publicKey Q (sRef.st .A) c = true)
    (htest : testSpk P (sRef.st .A).session.pqRatchetState c ck0 = false) :
    Q = .A ∧
    (libsignalSessionSchemeFromEpoch0Keys P ℓ 0 0).receive ((patchGameSpk P.C x ck0 sRef).st Q) c rc = none :=
  receive_patchGameState_of_spk_test_false P ℓ ck0 (KeyPair.generate P.C x).publicKey
    (patchGamePub P.C x sRef) Q c rc (gameInv_patchGamePub P spk₀ x sRef hinv)
    (by simpa only [isAliceSpkQuery, patchGamePub, patchAlicePub_chainEpochs] using hspk)
    (by have hpqr : ((patchGamePub P.C x sRef).st .A).session.pqRatchetState =
          (sRef.st .A).session.pqRatchetState := by
          dsimp only [patchGamePub]; unfold patchAlicePub setAliceSpkPub; split <;> rfl
        rw [hpqr]; exact htest)

end Hop2Coupling
end CryptoVerification.E2E.SpkHop1
