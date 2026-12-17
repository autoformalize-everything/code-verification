/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.SpuriousBounds -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalSim
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RoundTrip -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.GhostStep

/-!
# Ideal Epoch-0 Signed-Pre-Key Injection Bound

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Bounds the ideal `epoch0Distinguisher` experiment by `q * eps0IdealUnit P.C.F` (`eps0_ideal_le`)
and deduces `eps0Event_le_eps0` (DEV-LS26).
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]

local macro "Bytes" : term => `(List (BitVec 8))
local macro "BV256" : term => `(BitVec 256)
local macro "BV32" : term => `(BitVec 32)
local macro "ShaF" : term => `(ShaState → List (BitVec 8) → ShaState)
local macro "unif256" : term => `(($ᵗ BitVec 256 : ProbComp (BitVec 256)))
local macro "RSt" : term => `(RatchetState)
local macro "SSt" : term => `(SessionState)
local macro "RC" : term => `(ReceiverChain)
local macro "CK" : term => `(LibsignalSession.ChainKey)
local macro "MKG" : term => `(MessageKeyGenerator)
local macro "schE0" P:term:max l:term:max rk:term:max ck:term:max : term =>
  `(libsignalSessionSchemeFromEpoch0Keys $P $l $rk $ck)
local macro "sch0" P:term:max l:term:max : term =>
  `(libsignalSessionSchemeFromEpoch0Keys $P $l 0 0)
local macro "cfgD0" onI:term:max : term =>
  `(configEpoch0Distinguisher $onI)
local macro "cfgD0P" pq:term:max l:term:max onI:term:max : term =>
  `(configEpoch0Distinguisher (PQ := $pq) (ℓ := $l) $onI)
local macro "stRun" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind])
local macro "stLift" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind])

@[expose] def spurPred (F : ShaF) (c : ℕ) (salt : Salt) (ids : SerializedIdentityKeys)
    (ser : Bytes) (tag : BitVec 64) (ck0 : BV256) : Bool :=
  let ck := (List.range c).foldl (fun k _ => (hmacPRF F).tag k chainKeySeed) ck0
  let mk := deriveMessageKeys F salt (chainHmac F ck messageKeySeed)
  (hmacScheme F).tag mk.2 (ids.toList ++ ser) == tag

theorem verifyMacWithAddresses_implies_spurPred (F : ShaF)
    (c : ℕ) (salt : Salt) (expected : Option Bytes)
    (sender receiver : IdentityKey) (m : SignalMessage) (ck : CK) (ck0 : BV256)
    (hck : ck.key = (List.range c).foldl (fun k _ => (hmacPRF F).tag k chainKeySeed) ck0)
    (hv : m.verifyMacWithAddresses F expected sender receiver
    ((ck.messageKeys F).generateKeys F salt).macKey = true) : spurPred F c salt (macIds sender receiver)
    (m.serialized.take (m.serialized.length - macLength))
    (bytesToWord64LE (m.serialized.drop (m.serialized.length - macLength))) ck0 = true := by
  unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac computeMac
    ChainKey.messageKeys MessageKeyGenerator.generateKeys at hv
  rw [Bool.and_eq_true, beq_iff_eq] at hv
  unfold spurPred hmacScheme
  simp only [← hck, ← hv.1, beq_self_eq_true]

theorem Mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s =
      match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s'
      | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; simp only [ExceptT.run_bind, StateT.run_bind]
  rcases (m.run).run s with ⟨r, s'⟩; cases r <;> rfl

theorem Mut_exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a : Mut σ α) s = (.ok a, s) := rfl

theorem Mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl

theorem Mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r : Mut σ α) s = (r, s) := by cases r <;> rfl

theorem Mut_exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl

theorem Mut_exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ Unit) s = (.ok (), s') := rfl

theorem Mut_exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ Unit) s = (.ok (), f s) := rfl

theorem Mut_exec_takeRootKey (r : RSt) :
    Mut.exec RatchetState.takeRootKey r = (.ok r.rootKey, { r with rootKey := 0 }) := rfl

local macro "mutRun" : tactic => `(tactic| simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, Mut_exec_pure, Mut_exec_throw, Mut_exec_modify, Mut_exec_takeRootKey])

theorem Mut_exec_takePqRatchetState (s : SSt PQ) : Mut.exec SessionState.takePqRatchetState s =
    (.ok s.pqRatchetState, { s with pqRatchetState := default }) := rfl

theorem Mut_exec_fromSessionState (s : SSt PQ) :
    Mut.exec TripleRatchet.fromSessionState s =
      match s.remoteIdentity with
      | none =>
        (.error (.invalidSessionStructure .missingRemoteIdentity),
          { s with receiverChains := [], pqRatchetState := default })
      | some remote =>
        (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, maxForwardJumps⟩,
            s.pqRatchetState, s.localIdentity, remote⟩,
          { s with receiverChains := [], pqRatchetState := default }) := by
  have htakeR : Mut.exec (SessionState.takeRatchetState (PQ := PQ)) s =
      (.ok ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, maxForwardJumps⟩,
        { s with receiverChains := [] }) := rfl
  unfold TripleRatchet.fromSessionState
  simp only [Mut_exec_bind, htakeR, Mut_exec_takePqRatchetState, Mut_exec_get,
    Mut_exec_pure, Mut_exec_throw]
  cases s.remoteIdentity <;> rfl

theorem Mut_exec_onRatchet {α : Type} (m : Mut RSt α) (t : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) t =
      match Mut.exec m t.ratchet with
      | (.ok a, r') => (.ok a, { t with ratchet := r' })
      | (.error e, r') => (.error e, { t with ratchet := r' }) := by
  unfold TripleRatchet.onRatchet zoom
  simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_set, Mut_exec_liftE]
  rcases Mut.exec m t.ratchet with ⟨res, r'⟩; cases res <;> rfl

@[expose] def setHeadChainKey (ck0 : BV256) (cs : List RC) : List RC :=
  match cs with
  | [] => []
  | rc :: rest => { rc with chainKey := some ⟨ck0, 0⟩ } :: rest

local notation "shk" => setHeadChainKey

@[expose] def setAliceSpkKey (ck0 : BV256) (g : GhostState PQ) : GhostState PQ :=
  { g with session := { g.session with receiverChains := shk ck0 g.session.receiverChains } }

theorem Mut_exec_outgoingFromSessionState (ck0 : BV256) (s : SSt PQ) :
    Mut.exec OutgoingTripleRatchet.fromSessionState
    { s with receiverChains := shk ck0 s.receiverChains } =
      ((Mut.exec OutgoingTripleRatchet.fromSessionState s).1,
        { (Mut.exec OutgoingTripleRatchet.fromSessionState s).2 with
          receiverChains := shk ck0
            (Mut.exec OutgoingTripleRatchet.fromSessionState s).2.receiverChains }) := by
  unfold OutgoingTripleRatchet.fromSessionState SessionState.version
  simp only [Mut_exec_bind, Mut_exec_get]
  cases hsc : s.senderChain with
  | none => simp [hsc, Mut_exec_throw]
  | some sc =>
    simp only [hsc, Mut_exec_bind, Mut_exec_get, Mut_exec_takePqRatchetState, Mut_exec_set,
      Mut_exec_throw, Mut_exec_pure]
    by_cases hv : 256 ≤ (if s.sessionVersion = 0 then (2 : BV32) else s.sessionVersion).toNat
    · simp only [hv, ↓reduceIte, Mut_exec_throw, Mut_exec_bind]
    · simp only [hv, ↓reduceIte, Mut_exec_pure, Mut_exec_bind]
      cases s.remoteIdentity <;> rfl

private def HeadOk {α : Type} (ck0 : BV256) (rc0 : RC) (m : Mut RSt α) (r : RSt) : Prop :=
  Mut.exec m { r with receiverChains := shk ck0 r.receiverChains } =
    ((Mut.exec m r).1, { (Mut.exec m r).2 with
      receiverChains := shk ck0 (Mut.exec m r).2.receiverChains }) ∧
  ∃ rest', (Mut.exec m r).2.receiverChains = rc0 :: rest'

local macro "HeadSpec" th:term:max m:term:max r:term:max : term =>
  `((Mut.exec $m $r).2.receiverChains.length = ($r).receiverChains.length ∧
    ∀ ck0 rc0 rest, ($r).receiverChains = rc0 :: rest → (rc0.senderRatchetKey == $th) = false → HeadOk ck0 rc0 $m $r)

private theorem findIdx?_setHead (ck0 : BV256) (cs : List RC) (their : PublicKey) :
    (shk ck0 cs).findIdx? (fun c => c.senderRatchetKey == their) =
    cs.findIdx? (fun c => c.senderRatchetKey == their) := by cases cs <;> rfl

private theorem takeSkippedKey_spec (their : PublicKey) (counter : BV32) (r : RSt) :
    HeadSpec their (RatchetState.takeSkippedKey their counter) r := by
  refine ⟨?_, fun ck0 rc0 rest hrc hne => ?_⟩
  · unfold RatchetState.takeSkippedKey; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
    cases r.findReceiverChainIndex their with
    | none => rfl
    | some idx =>
      dsimp only; cases r.receiverChains[idx]? with
      | none => rfl
      | some c =>
        dsimp only; cases c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
        | none => rfl
        | some pos => dsimp only; cases c.messageKeys[pos]? with | none => rfl | some _ => exact List.length_set
  · cases r; dsimp only at hrc; subst hrc
    unfold HeadOk RatchetState.takeSkippedKey RatchetState.findReceiverChainIndex
    simp only [Mut_exec_bind, Mut_exec_get, findIdx?_setHead, List.findIdx?_cons, hne,
      Bool.false_eq_true, ↓reduceIte]
    cases rest.findIdx? (fun c => c.senderRatchetKey == their) with
    | none => exact ⟨rfl, rest, rfl⟩
    | some j =>
      dsimp only [Option.map, setHeadChainKey, List.getElem?_cons_succ]
      cases rest[j]? with
      | none => exact ⟨rfl, rest, rfl⟩
      | some c =>
        dsimp only; cases c.messageKeys.findIdx? (fun mk => mk.counter == counter) with
        | none => exact ⟨rfl, rest, rfl⟩
        | some pos => dsimp only; cases c.messageKeys[pos]? with | none => exact ⟨rfl, rest, rfl⟩ | some _ => exact ⟨rfl, rest.set j _, rfl⟩

private theorem storeSkippedKey_spec (their : PublicKey) (key : MKG) (r : RSt) :
    HeadSpec their (RatchetState.storeSkippedKey their key) r := by
  refine ⟨?_, fun ck0 rc0 rest hrc hne => ?_⟩
  · unfold RatchetState.storeSkippedKey; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
    cases r.findReceiverChainIndex their with
    | none => rfl
    | some idx => dsimp only; cases r.receiverChains[idx]? with | none => rfl | some _ => exact List.length_set
  · cases r; dsimp only at hrc; subst hrc
    unfold HeadOk RatchetState.storeSkippedKey RatchetState.findReceiverChainIndex
    simp only [Mut_exec_bind, Mut_exec_get, findIdx?_setHead, List.findIdx?_cons, hne,
      Bool.false_eq_true, ↓reduceIte]
    cases rest.findIdx? (fun c => c.senderRatchetKey == their) with
    | none => exact ⟨rfl, rest, rfl⟩
    | some j =>
      dsimp only [Option.map, setHeadChainKey, List.getElem?_cons_succ]
      cases rest[j]? with | none => exact ⟨rfl, rest, rfl⟩ | some _ => exact ⟨rfl, rest.set j _, rfl⟩

private theorem setReceiverChainKey_spec (their : PublicKey) (ck : CK) (r : RSt) :
    HeadSpec their (RatchetState.setReceiverChainKey their ck) r := by
  refine ⟨?_, fun ck0 rc0 rest hrc hne => ?_⟩
  · unfold RatchetState.setReceiverChainKey; rw [Mut_exec_bind, Mut_exec_get]; dsimp only
    cases r.findReceiverChainIndex their with
    | none => rfl
    | some idx => dsimp only; cases r.receiverChains[idx]? with | none => rfl | some _ => exact List.length_set
  · cases r; dsimp only at hrc; subst hrc
    unfold HeadOk RatchetState.setReceiverChainKey RatchetState.findReceiverChainIndex
    simp only [Mut_exec_bind, Mut_exec_get, findIdx?_setHead, List.findIdx?_cons, hne,
      Bool.false_eq_true, ↓reduceIte]
    cases rest.findIdx? (fun c => c.senderRatchetKey == their) with
    | none => exact ⟨rfl, rest, rfl⟩
    | some j =>
      dsimp only [Option.map, setHeadChainKey, List.getElem?_cons_succ]
      cases rest[j]? with | none => exact ⟨rfl, rest, rfl⟩ | some _ => exact ⟨rfl, rest.set j _, rfl⟩

section RatchetSpec
variable (F : ShaF) (their : PublicKey)

private theorem advanceChain_spec
    (counter : BV32) :
    ∀ (fuel : ℕ) (ck : CK) (r : RSt),
      (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.receiverChains.length = r.receiverChains.length ∧
      (∀ ck0 rc0 rest, r.receiverChains = rc0 :: rest → (rc0.senderRatchetKey == their) = false →
        HeadOk ck0 rc0 (RatchetState.advanceChain F their counter fuel ck) r) ∧
      (∀ ckOut s', ck.index.toNat + fuel ≤ counter.toNat →
        Mut.exec (RatchetState.advanceChain F their counter fuel ck) r = (.ok ckOut, s') →
        ckOut.key = (List.range fuel).foldl (fun k _ => (hmacPRF F).tag k chainKeySeed) ck.key)
  | 0, ck, r => ⟨rfl, fun _ _ rest hrc _ => ⟨rfl, rest, hrc⟩, fun ckOut s' _ hexec => by
      unfold RatchetState.advanceChain at hexec; rw [Mut_exec_pure] at hexec
      exact congrArg ChainKey.key (Except.ok.inj (Prod.mk.inj hexec).1).symm⟩
  | fuel + 1, ck, r => by
    unfold HeadOk RatchetState.advanceChain
    by_cases hlt : ck.index < counter
    · simp only [hlt, ↓reduceIte, Mut_exec_bind]
      have hst_all := storeSkippedKey_spec their (ck.messageKeys F) r
      have hst_len := hst_all.1
      rcases h_st : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨r_st, s_st⟩
      rw [h_st] at hst_len
      cases r_st with
      | error _ =>
        refine ⟨hst_len, fun ck0 rc0 rest hrc hne => ?_, fun _ _ _ h => by simp at h⟩
        rcases hst_all.2 ck0 rc0 rest hrc hne with ⟨hs1, rest1, hrc1⟩
        rw [h_st] at hrc1; dsimp only at hrc1
        rw [hs1, h_st]; exact ⟨rfl, rest1, hrc1⟩
      | ok _ =>
        dsimp only
        cases hnext : ck.nextChainKey F with
        | error _ =>
          refine ⟨by simp only [Mut_exec_liftE, Mut_exec_throw, Mut_exec_bind]; exact hst_len,
            fun ck0 rc0 rest hrc hne => ?_, fun _ _ _ h => by simp [Mut_exec_liftE] at h⟩
          rcases hst_all.2 ck0 rc0 rest hrc hne with ⟨hs1, rest1, hrc1⟩
          rw [h_st] at hrc1; dsimp only at hrc1
          rw [hs1, h_st]; simp only [hnext, Mut_exec_liftE, Mut_exec_bind]; exact ⟨trivial, rest1, hrc1⟩
        | ok ck' =>
          mutRun
          have ih := advanceChain_spec counter fuel ck' s_st
          refine ⟨ih.1.trans hst_len, fun ck0 rc0 rest hrc hne => ?_, fun ckOut s' hle hexec => ?_⟩
          · rcases hst_all.2 ck0 rc0 rest hrc hne with ⟨hs1, rest1, hrc1⟩
            rw [h_st] at hrc1; dsimp only at hrc1
            have h2 := ih.2.1 ck0 rc0 rest1 hrc1 hne
            rw [hs1, h_st]; simp only [hnext, Mut_exec_liftE, Mut_exec_pure, Mut_exec_bind]; exact h2
          · unfold ChainKey.nextChainKey at hnext; split at hnext
            · simp at hnext
            · injection hnext with hck'; subst hck'
              have hidx : (ck.index + 1).toNat = ck.index.toNat + 1 := by
                have := counter.isLt
                rw [BitVec.toNat_add, show (1 : BV32).toNat = 1 from rfl, Nat.mod_eq_of_lt]; omega
              rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
              exact ih.2.2 ckOut s' (by dsimp; omega) hexec
    · simp only [hlt, ↓reduceIte]
      refine ⟨rfl, fun _ _ rest hrc _ => ⟨rfl, rest, hrc⟩, fun _ _ hle _ => ?_⟩
      exfalso; apply hlt; rw [BitVec.lt_def]; omega

private theorem consumeMessageKey_spec (ck : CK) (counter : BV32) (msgType : MessageType) (r : RSt) :
    HeadSpec their (RatchetState.consumeMessageKey F their ck counter msgType) r := by
  unfold HeadOk RatchetState.consumeMessageKey
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, Mut_exec_bind]
    have htk_all := takeSkippedKey_spec their counter r
    have htk_len := htk_all.1
    rcases h_tk : Mut.exec (RatchetState.takeSkippedKey their counter) r with ⟨r_tk, s_tk⟩
    rw [h_tk] at htk_len
    refine ⟨by cases r_tk with | error _ => exact htk_len | ok optK => cases optK <;> exact htk_len,
      fun ck0 rc0 rest hrc hne => ?_⟩
    rcases htk_all.2 ck0 rc0 rest hrc hne with ⟨ht1, rest1, hrc1⟩
    rw [h_tk] at hrc1; dsimp only at hrc1
    rw [ht1, h_tk]
    cases r_tk with | error _ => exact ⟨rfl, rest1, hrc1⟩ | ok optK => cases optK <;> exact ⟨rfl, rest1, hrc1⟩
  · simp only [hlt, ↓reduceIte, Mut_exec_bind, Mut_exec_get]
    by_cases hj : r.maxForwardJumps < (counter - ck.index).toNat
    · simp only [hj, ↓reduceIte]; exact ⟨rfl, fun _ _ rest hrc _ => ⟨rfl, rest, hrc⟩⟩
    · simp only [hj, ↓reduceIte, Mut_exec_pure, Mut_exec_bind]
      have hadv_all := advanceChain_spec F their counter (counter - ck.index).toNat ck r
      have hadv_len := hadv_all.1
      rcases h_adv : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r
        with ⟨r_adv, s_adv⟩
      rw [h_adv] at hadv_len
      cases r_adv with
      | error _ =>
        refine ⟨hadv_len, fun ck0 rc0 rest hrc hne => ?_⟩
        rcases hadv_all.2.1 ck0 rc0 rest hrc hne with ⟨ha1, rest1, hrc1⟩
        rw [h_adv] at hrc1; dsimp only at hrc1
        rw [ha1, h_adv]; exact ⟨rfl, rest1, hrc1⟩
      | ok ckOut =>
        dsimp only
        cases hnext : ckOut.nextChainKey F with
        | error _ =>
          refine ⟨by simp only [Mut_exec_liftE, Mut_exec_throw, Mut_exec_bind]; exact hadv_len,
            fun ck0 rc0 rest hrc hne => ?_⟩
          rcases hadv_all.2.1 ck0 rc0 rest hrc hne with ⟨ha1, rest1, hrc1⟩
          rw [h_adv] at hrc1; dsimp only at hrc1
          rw [ha1, h_adv]; simp only [hnext, Mut_exec_liftE, Mut_exec_bind]; exact ⟨trivial, rest1, hrc1⟩
        | ok ckNext =>
          mutRun
          have hset_all := setReceiverChainKey_spec their ckNext s_adv
          have hset_len := hset_all.1
          rcases h_set : Mut.exec (RatchetState.setReceiverChainKey their ckNext) s_adv with ⟨r_set, s_set⟩
          rw [h_set] at hset_len
          refine ⟨by cases r_set <;> exact hset_len.trans hadv_len, fun ck0 rc0 rest hrc hne => ?_⟩
          rcases hadv_all.2.1 ck0 rc0 rest hrc hne with ⟨ha1, rest1, hrc1⟩
          rw [h_adv] at hrc1; dsimp only at hrc1
          rcases hset_all.2 ck0 rc0 rest1 hrc1 hne with ⟨hs1, rest2, hrc2⟩
          rw [h_set] at hrc2; dsimp only at hrc2
          rw [ha1, h_adv]; dsimp only; rw [hnext]
          mutRun; rw [hs1, h_set]
          cases r_set <;> exact ⟨rfl, rest2, hrc2⟩

theorem consumeMessageKey_length (ck : CK) (counter : BV32) (msgType : MessageType) (r : RSt) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.receiverChains.length =
    r.receiverChains.length :=
  (consumeMessageKey_spec F their ck counter msgType r).1

theorem consumeMessageKey_zero_key (ck0 : BV256) (counter : BV32) (msgType : MessageType)
    (s s' : RSt) (gen : MKG)
    (hexec : Mut.exec (RatchetState.consumeMessageKey F their ⟨ck0, 0⟩ counter msgType) s =
    (.ok gen, s')) : ∃ ckOut : CK, gen = ckOut.messageKeys F ∧
    ckOut.key = (List.range counter.toNat).foldl (fun k _ => (hmacPRF F).tag k chainKeySeed) ck0 := by
  have hlt : ¬ (counter < (0 : BV32)) := by rw [BitVec.lt_def]; simp
  have hsub : counter - (0 : BV32) = counter := by simp
  unfold RatchetState.consumeMessageKey at hexec
  simp only [hlt, ↓reduceIte, hsub, Mut_exec_bind, Mut_exec_get, Mut_exec_liftE,
    Mut_exec_pure, Mut_exec_throw] at hexec
  split at hexec
  · simp [Mut_exec_bind, Mut_exec_throw] at hexec
  · simp only [Mut_exec_bind, Mut_exec_pure, Mut_exec_liftE] at hexec
    rcases hadv : Mut.exec (RatchetState.advanceChain F their counter counter.toNat ⟨ck0, 0⟩) s
      with ⟨r1, s1⟩
    rw [hadv] at hexec
    cases r1 with
    | error _ => simp at hexec
    | ok ckOut =>
      dsimp only at hexec
      cases hnext : ckOut.nextChainKey F with
      | error _ => rw [hnext] at hexec; simp at hexec
      | ok ckNext =>
        rw [hnext] at hexec; dsimp only at hexec
        rcases hset : Mut.exec (RatchetState.setReceiverChainKey their ckNext) s1 with ⟨r2, s2⟩
        rw [hset] at hexec
        cases r2 with
        | error _ => simp at hexec
        | ok _ =>
          injection hexec with h1 _; injection h1 with hgen
          exact ⟨ckOut, hgen.symm, (advanceChain_spec F their counter counter.toNat ⟨ck0, 0⟩ s).2.2
            ckOut s1 (by simp) hadv⟩

end RatchetSpec

@[expose] def testSpk (P : Params PQ PQC) (pqrState : PQ) (c : Bytes) (ck0 : BV256) : Bool :=
  match SignalMessage.tryFrom P.codec c with
  | .error _ => false
  | .ok msg =>
    match P.spqr.recv pqrState msg.pqRatchet with
    | .error _ => false
    | .ok (_, salt) =>
      spurPred P.C.F msg.counter.toNat salt (macIds P.idB P.idA)
        (msg.serialized.take (msg.serialized.length - macLength))
        (bytesToWord64LE (msg.serialized.drop (msg.serialized.length - macLength))) ck0

theorem tryFrom_serialized_eq (codec : SignalMessageProtoCodec) (c : Bytes)
    (msg : SignalMessage) (htry : SignalMessage.tryFrom codec c = .ok msg) : msg.serialized = c := by
  obtain ⟨hl, hp⟩ := tryFrom_parse_eq codec c msg htry
  have h := tryFrom_of_parse codec c _ _ hl hp
  rw [htry] at h; injection h with h; rw [h]

theorem testSpk_le_unit (P : Params PQ PQC) (pqrState : PQ) (c : Bytes)
    (hc : c.length < 2 ^ 32) :
    𝒟[(do let ck0 ← unif256
          pure (testSpk P pqrState c ck0) : ProbComp Bool)] {true} ≤
      eps0IdealUnit P.C.F := by
  unfold testSpk
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ =>
    dsimp only; rw [OracleComp.evalDist_bind_const ($ᵗ BV256)]; simp
  | ok msg =>
    dsimp only
    cases P.spqr.recv pqrState msg.pqRatchet with
    | error _ =>
      dsimp only; rw [OracleComp.evalDist_bind_const ($ᵗ BV256)]; simp
    | ok ps =>
      have heq :
          𝒟[(unif256 >>= fun ck0 =>
              (pure (spurPred P.C.F msg.counter.toNat ps.2 (macIds P.idB P.idA)
                (msg.serialized.take (msg.serialized.length - macLength))
                (bytesToWord64LE (msg.serialized.drop (msg.serialized.length - macLength))) ck0) : ProbComp Bool))] =
          𝒟[PRGScheme.prgIdealExperiment (wireMacVerifiesTest P.C.F msg.counter.toNat ps.2
            (macIds P.idB P.idA) (msg.serialized.take (msg.serialized.length - macLength))
            (bytesToWord64LE (msg.serialized.drop (msg.serialized.length - macLength))))] := by
        symm; unfold PRGScheme.prgIdealExperiment wireMacVerifiesTest; rw [sample_prod_bind]
        dsimp only
        exact OracleComp.evalDist_bind_const (β := Bool) ($ᵗ Ratchet.RootKey) _
      dsimp only; rw [heq]
      refine spurDist_ideal_le_unit P.C.F msg.counter.toNat msg.counter.isLt ps.2 (macIds P.idB P.idA) _ ?_ _
      rw [tryFrom_serialized_eq P.codec c msg htry, List.length_take]
      exact lt_of_le_of_lt (Nat.min_le_right _ _) hc

@[expose] def ratchetDecryptStep (C : Crypto) (their : PublicKey) (counter : BV32)
    (msgType : MessageType) (coins : BV256) : Mut RSt MKG := do
  let chainKey ← RatchetState.ensureReceiverChain C their coins
  RatchetState.consumeMessageKey C.F their chainKey counter msgType

@[expose] def postRatchetDecrypt (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option Bytes)
    (msg : SignalMessage) (msgType : MessageType) (s : SSt PQ)
    (rem : IdentityKey) (gen : MKG) (r' : RSt) : Except SignalProtocolError (Bytes) × SSt PQ :=
  if spqr.recvPanics s.pqRatchetState msg.pqRatchet then
    (.error (SessionState.recordError msgType .panic), s)
  else
  match spqr.recv s.pqRatchetState msg.pqRatchet with
  | .error true => (.error (SessionState.recordError msgType .invalidState), s)
  | .error false => (.error (SessionState.recordError msgType (.invalidMessage msgType .pqRatchet)), s)
  | .ok (newPqrState, pqrKey) =>
    let messageKeys := gen.generateKeys C.F pqrKey
    if !(msg.verifyMacWithAddresses C.F expected rem s.localIdentity messageKeys.macKey) then
      (.error (SessionState.recordError msgType (.invalidMessage msgType .macFailed)), s)
    else
      match aesCbcDecrypt C.D messageKeys.cipherKey messageKeys.iv msg.ciphertext with
      | none => (.error (SessionState.recordError msgType (.invalidMessage msgType .badCiphertext)), s)
      | some ptext =>
        (.ok ptext,
          { s with
            rootKey := r'.rootKey, previousCounter := r'.previousCounter,
            senderChain := r'.senderChain, receiverChains := r'.receiverChains,
            pqRatchetState := newPqrState, pendingPreKey := false })

section PostR
variable (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option Bytes) (msg : SignalMessage) (msgType : MessageType)

theorem tryDecryptFromRecord_eq
    (coins : BV256) (s : SSt PQ) :
    SessionState.tryDecryptFromRecord C spqr expected msg msgType coins s =
      if s.version.toNat ≠ msg.messageVersion.toNat then
        (.error (.invalidMessage msgType .decryptionFailed), s)
      else
        match s.remoteIdentity with
        | none => (.error (SessionState.recordError msgType (.invalidSessionStructure .missingRemoteIdentity)), s)
        | some rem =>
          match Mut.exec (ratchetDecryptStep C msg.senderRatchetKey msg.counter msgType coins)
              ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, maxForwardJumps⟩ with
          | (.error e, _) => (.error (SessionState.recordError msgType e), s)
          | (.ok gen, r') => postRatchetDecrypt C spqr expected msg msgType s rem gen r' := by
  unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState
    TripleRatchet.decrypt ratchetDecryptStep postRatchetDecrypt
    TripleRatchet.applyToSessionState SessionState.clearUnacknowledgedPreKeyMessage
  split
  · rfl
  · simp only [Mut_exec_bind, Mut_exec_fromSessionState, Mut_exec_onRatchet, Mut_exec_liftE,
      Mut_exec_get, Mut_exec_modify, Mut_exec_pure, Mut_exec_throw]
    cases s.remoteIdentity with
    | none => rfl
    | some rem =>
      dsimp only
      rcases Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins)
        ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, maxForwardJumps⟩ with ⟨r_ens, s_ens⟩
      cases r_ens with
      | error _ => rfl
      | ok ck =>
        dsimp only
        rcases Mut.exec (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter msgType)
          s_ens with ⟨r_cmk, s_cmk⟩
        cases r_cmk with
        | error _ => rfl
        | ok gen =>
          dsimp only
          cases spqr.recvPanics s.pqRatchetState msg.pqRatchet
          case true => simp [Mut_exec_throw, Mut_exec_bind]
          simp only [Bool.false_eq_true, ↓reduceIte, Mut_exec_pure, Mut_exec_bind]
          cases spqr.recv s.pqRatchetState msg.pqRatchet with
          | error b => cases b <;> simp [Mut_exec_throw, Mut_exec_bind]
          | ok ps =>
            mutRun
            cases hmac : msg.verifyMacWithAddresses C.F expected rem s.localIdentity
                ((gen.generateKeys C.F ps.2).macKey) with
            | false => simp only [hmac, Bool.not_false, ↓reduceIte, Mut_exec_throw, Mut_exec_bind]
            | true =>
              simp only [hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases aesCbcDecrypt C.D ((gen.generateKeys C.F ps.2).cipherKey)
                ((gen.generateKeys C.F ps.2).iv) msg.ciphertext <;> rfl

theorem postRatchetDecrypt_receiverChains (s : SSt PQ) (rem : IdentityKey) (gen : MKG) (r' : RSt)
    (rc_in rc_out : List RC) :
    (postRatchetDecrypt C spqr expected msg msgType { s with receiverChains := rc_in } rem gen
      { r' with receiverChains := rc_out }).1 =
      (postRatchetDecrypt C spqr expected msg msgType s rem gen r').1 ∧
    (∀ ptext s', postRatchetDecrypt C spqr expected msg msgType s rem gen r' = (.ok ptext, s') →
      postRatchetDecrypt C spqr expected msg msgType { s with receiverChains := rc_in } rem gen
        { r' with receiverChains := rc_out } = (.ok ptext, { s' with receiverChains := rc_out }) ∧
      s'.remoteIdentity = s.remoteIdentity ∧
      s'.localIdentity = s.localIdentity ∧
      s'.receiverChains = r'.receiverChains) := by
  unfold postRatchetDecrypt; dsimp only
  cases spqr.recvPanics s.pqRatchetState msg.pqRatchet
  case true => simp
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases spqr.recv s.pqRatchetState msg.pqRatchet with
  | error b => cases b <;> simp
  | ok ps =>
    dsimp only; split
    · simp
    · cases hdec : aesCbcDecrypt C.D ((gen.generateKeys C.F ps.2).cipherKey)
        ((gen.generateKeys C.F ps.2).iv) msg.ciphertext with
      | none => simp [hdec]
      | some ptext =>
        dsimp only [hdec]
        refine ⟨rfl, fun ptext' s' hok => ?_⟩
        injection hok with hp hs; injection hp with hp'; subst hp' hs
        exact ⟨rfl, rfl, rfl, rfl⟩

end PostR

private theorem dhRatchetStep_spec (C : Crypto) (their : PublicKey) (coins : BV256) (r : RSt) :
    let m := RatchetState.dhRatchetStep C their coins
    (∀ rck r_ens, Mut.exec m r = (.ok rck, r_ens) → r_ens.receiverChains.length ≤ r.receiverChains.length + 1) ∧
    (∀ ck0 rc0 rest, r.receiverChains = rc0 :: rest →
      (Mut.exec m { r with receiverChains := shk ck0 r.receiverChains }).1 = (Mut.exec m r).1 ∧
      ∀ rck r_ens, Mut.exec m r = (.ok rck, r_ens) →
        if (rest.length + 1 + 1) - maxReceiverChains = 0 then
          Mut.exec m { r with receiverChains := shk ck0 r.receiverChains } =
            (.ok rck, { r_ens with receiverChains := shk ck0 r_ens.receiverChains }) ∧
          r_ens.receiverChains = rc0 :: (rest ++ [⟨their, some rck, []⟩]) ∧
          r_ens.receiverChains.length = r.receiverChains.length + 1
        else
          Mut.exec m { r with receiverChains := shk ck0 r.receiverChains } = (.ok rck, r_ens) ∧
          r_ens.receiverChains.length < r.receiverChains.length + 1) := by
  intro m; unfold m RatchetState.dhRatchetStep RatchetState.evictReceiverChains
  cases hsc : r.senderChain with
  | none => simp [hsc, Mut_exec_bind, Mut_exec_get, Mut_exec_throw]
  | some sc =>
    simp only [hsc, Mut_exec_bind, Mut_exec_get, Mut_exec_throw, Mut_exec_takeRootKey,
      Mut_exec_liftE, Mut_exec_modify, Mut_exec_pure]
    cases rootCreateChain C r.rootKey their sc.ratchetKey.privateKey with
    | error _ => simp
    | ok p1 =>
      dsimp only
      cases rootCreateChain C p1.1 their (KeyPair.generate C coins).privateKey with
      | error _ => simp
      | ok p2 =>
        refine ⟨fun _ _ hok => ?_, fun ck0 rc0 rest hrc => ⟨rfl, fun _ _ hok => ?_⟩⟩
        · injection hok with _ h2; subst h2; simp only [List.length_drop, List.length_append, List.length_singleton]; omega
        · injection hok with h1 h2; injection h1 with hrck; subst hrck h2
          simp only [hrc, setHeadChainKey, List.cons_append, List.length_cons, List.length_append, List.length_singleton]
          cases (rest.length + 1 + 1) - maxReceiverChains with
          | zero => simp [setHeadChainKey]
          | succ k =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, List.drop_succ_cons, List.length_drop,
              List.length_append, List.length_singleton]
            exact ⟨trivial, by omega⟩

theorem ratchetDecryptStep_length (C : Crypto) (their : PublicKey) (counter : BV32)
    (msgType : MessageType) (coins : BV256) (r r' : RSt) (gen : MKG)
    (hok : Mut.exec (ratchetDecryptStep C their counter msgType coins) r = (.ok gen, r')) :
    (∀ idx, r.findReceiverChainIndex their = some idx →
    r'.receiverChains.length = r.receiverChains.length ∧ idx < r.receiverChains.length) ∧
    (r.findReceiverChainIndex their = none →
    r'.receiverChains.length ≤ r.receiverChains.length + 1) := by
  unfold ratchetDecryptStep at hok; rw [Mut_exec_bind] at hok
  rcases hens : Mut.exec (RatchetState.ensureReceiverChain C their coins) r with ⟨r_ens, s_ens⟩
  rw [hens] at hok
  cases r_ens with
  | error _ => simp at hok
  | ok ck =>
    dsimp only at hok
    have hcmk := consumeMessageKey_length C.F their ck counter msgType s_ens
    rw [hok] at hcmk; dsimp only at hcmk
    unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey at hens
    simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE] at hens
    refine ⟨fun idx hidx => ?_, fun hnone => ?_⟩
    · rw [hidx] at hens; dsimp only at hens
      cases hget : r.receiverChains[idx]? with
      | none => rw [hget] at hens; simp [Mut_exec_throw] at hens
      | some c =>
        rw [hget] at hens; dsimp only at hens
        cases hck : c.chainKey with
        | none => rw [hck] at hens; simp [Mut_exec_throw] at hens
        | some _ =>
          rw [hck] at hens; simp only [Mut_exec_pure] at hens
          injection hens with _ hs; subst hs
          exact ⟨hcmk, (List.getElem?_eq_some_iff.mp hget).1⟩
    · rw [hnone] at hens; dsimp only at hens
      exact hcmk ▸ (dhRatchetStep_spec C their coins r).1 ck s_ens hens

private theorem ratchetDecryptStep_setHeadChainKey (C : Crypto) (ck0 : BV256) (their : PublicKey)
    (counter : BV32) (msgType : MessageType) (coins : BV256) (r : RSt) (rc0 : RC) (rest : List RC)
    (hrc : r.receiverChains = rc0 :: rest) (hne : (rc0.senderRatchetKey == their) = false) :
    let m := ratchetDecryptStep C their counter msgType coins
    let r0 := { r with receiverChains := shk ck0 r.receiverChains }
    (Mut.exec m r0).1 = (Mut.exec m r).1 ∧
    (∀ gen r', Mut.exec m r = (.ok gen, r') →
      (∀ idx, r.findReceiverChainIndex their = some idx →
        Mut.exec m r0 = (.ok gen, { r' with receiverChains := shk ck0 r'.receiverChains }) ∧
        r'.receiverChains.length = r.receiverChains.length ∧ (∃ j, idx = j + 1 ∧ j < rest.length) ∧
        ∃ rest', r'.receiverChains = rc0 :: rest') ∧
      (r.findReceiverChainIndex their = none →
        if (rest.length + 1 + 1) - maxReceiverChains = 0 then
          Mut.exec m r0 = (.ok gen, { r' with receiverChains := shk ck0 r'.receiverChains }) ∧
          r'.receiverChains.length = r.receiverChains.length + 1 ∧ ∃ rest', r'.receiverChains = rc0 :: rest'
        else Mut.exec m r0 = (.ok gen, r') ∧ r'.receiverChains.length < r.receiverChains.length + 1)) := by
  intro m r0; unfold m r0 ratchetDecryptStep RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
  have hidx_eq : ({ r with receiverChains := shk ck0 r.receiverChains }).findReceiverChainIndex their =
      r.findReceiverChainIndex their := findIdx?_setHead ck0 r.receiverChains their
  have hidx_val : r.findReceiverChainIndex their =
      Option.map Nat.succ (rest.findIdx? (fun c => c.senderRatchetKey == their)) := by
    unfold RatchetState.findReceiverChainIndex; simp [hrc, List.findIdx?_cons, hne]
  simp only [Mut_exec_bind, Mut_exec_liftE, Mut_exec_get, hidx_eq, hidx_val]
  cases hfind : rest.findIdx? (fun c => c.senderRatchetKey == their) with
  | some j =>
    simp only [Option.map_some, show (setHeadChainKey ck0 r.receiverChains)[j + 1]? = rest[j]? by simp [hrc, setHeadChainKey],
      show r.receiverChains[j + 1]? = rest[j]? by simp [hrc]]
    cases hc : rest[j]? with
    | none => simp [hc, Mut_exec_throw, Mut_exec_bind]
    | some c =>
      cases hck : c.chainKey with
      | none => simp [hc, hck, Mut_exec_throw, Mut_exec_bind]
      | some ck =>
        simp only [hc, hck, Mut_exec_pure, Mut_exec_bind]
        have hspec := consumeMessageKey_spec C.F their ck counter msgType r
        have hcmk := hspec.2 ck0 rc0 rest hrc hne
        refine ⟨by rw [hcmk.1], fun gen r' hok => ⟨fun idx hidx => ⟨by rw [hcmk.1, hok], ?_, ?_, ?_⟩, by simp⟩⟩
        · have hlen := hspec.1; rw [hok] at hlen; exact hlen
        · exact ⟨j, (Option.some.inj hidx).symm, (List.getElem?_eq_some_iff.mp hc).1⟩
        · rcases hcmk.2 with ⟨rest', hrest'⟩; rw [hok] at hrest'; exact ⟨rest', hrest'⟩
  | none =>
    simp only [Option.map_none, Mut_exec_pure, Mut_exec_bind]
    have hdh := (dhRatchetStep_spec C their coins r).2 ck0 rc0 rest hrc
    rcases h_dh : Mut.exec (RatchetState.dhRatchetStep C their coins) r with ⟨r_dh, s_dh⟩
    rw [h_dh] at hdh
    cases r_dh with
    | error e =>
      rcases h_dh1 : Mut.exec (RatchetState.dhRatchetStep C their coins)
        { r with receiverChains := shk ck0 r.receiverChains } with ⟨r_dh1, _⟩
      have herr : r_dh1 = .error e := by have h1 := hdh.1; rw [h_dh1] at h1; exact h1
      subst herr; simp
    | ok rck =>
      have h2 := hdh.2 rck s_dh rfl
      by_cases hd : (rest.length + 1 + 1) - maxReceiverChains = 0
      · simp only [hd, ↓reduceIte] at h2; rcases h2 with ⟨hdh1, hrc_dh, hlen_dh⟩; rw [hdh1]; dsimp only
        have hspec := consumeMessageKey_spec C.F their rck counter msgType s_dh
        have hcmk := hspec.2 ck0 rc0 (rest ++ [⟨their, some rck, []⟩]) hrc_dh hne
        refine ⟨by rw [hcmk.1], fun gen r' hok => ⟨by simp, fun _ => ?_⟩⟩
        simp only [hd, ↓reduceIte]
        refine ⟨by rw [hcmk.1, hok], ?_, ?_⟩
        · have hlen := hspec.1; rw [hok] at hlen; exact hlen.trans hlen_dh
        · rcases hcmk.2 with ⟨rest', hrest'⟩; rw [hok] at hrest'; exact ⟨rest', hrest'⟩
      · simp only [hd, ↓reduceIte] at h2; rcases h2 with ⟨hdh1, hlen_dh⟩; rw [hdh1]; dsimp only
        have hlen := consumeMessageKey_length C.F their rck counter msgType s_dh
        refine ⟨rfl, fun gen r' hok => ⟨by simp, fun _ => ?_⟩⟩
        simp only [hd, ↓reduceIte]; rw [hok] at hlen ⊢; exact ⟨rfl, hlen.symm ▸ hlen_dh⟩

@[expose] def setBobSenderKey (ck0 : BV256) (g : GhostState PQ) : GhostState PQ :=
  { g with
    session := { g.session with
      senderChain := g.session.senderChain.map fun sc => { sc with chainKey := ⟨ck0, 0⟩ } } }

private theorem receive_setBobSenderKey_eq (P : Params PQ PQC) (ck0 : BV256) (g : GhostState PQ)
    (c : Bytes) (rc : BV256) (hrc : g.session.receiverChains = [])
    (hidx : ∀ sc ∈ g.session.senderChain, sc.chainKey.index = 0) :
    P.receive (setBobSenderKey ck0 g) c rc = P.receive g c rc := by
  unfold Params.receive
  cases SignalMessage.tryFrom P.codec c with
  | error _ => rfl
  | ok msg =>
    dsimp only [setBobSenderKey]; rw [tryDecryptFromRecord_eq, tryDecryptFromRecord_eq]
    have hver : ({ g.session with senderChain := g.session.senderChain.map fun sc => { sc with chainKey := ⟨ck0, 0⟩ } } : SSt PQ).version = g.session.version := rfl
    rw [hver]
    by_cases hv : g.session.version.toNat = msg.messageVersion.toNat
    · simp only [ne_eq, hv, not_true_eq_false, ↓reduceIte]
      cases hrem : g.session.remoteIdentity with
      | none => rfl
      | some rem =>
        dsimp only
        let r0 : RSt := ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains, g.session.previousCounter, maxForwardJumps⟩
        let r1 : RSt := ⟨g.session.rootKey, g.session.senderChain.map fun sc => { sc with chainKey := ⟨ck0, 0⟩ }, g.session.receiverChains, g.session.previousCounter, maxForwardJumps⟩
        have hens : ∃ rErr, Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) r1 =
            match Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) r0 with
            | (.ok ck, r') => (.ok ck, r') | (.error e, _) => (.error e, rErr) := by
          unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex RatchetState.dhRatchetStep
          simp only [r0, r1, hrc, List.findIdx?_nil, Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, Mut_exec_pure, Mut_exec_throw, Mut_exec_takeRootKey, Mut_exec_modify]
          cases hsc : g.session.senderChain with
          | none => exact ⟨_, rfl⟩
          | some sc =>
            have hsc0 : sc.chainKey.index = 0 := hidx sc (by simp [hsc])
            simp only [Option.map_some, Mut_exec_bind, Mut_exec_pure, Mut_exec_takeRootKey, Mut_exec_liftE, Mut_exec_modify, hsc0, ↓reduceIte]
            rcases rootCreateChain P.C g.session.rootKey msg.senderRatchetKey sc.ratchetKey.privateKey with _ | ⟨rk1, rck⟩
            · exact ⟨_, rfl⟩
            · dsimp only
              rcases rootCreateChain P.C rk1 msg.senderRatchetKey (KeyPair.generate P.C rc).privateKey with _ | ⟨rk2, sck⟩
              · exact ⟨_, rfl⟩
              · exact ⟨r0, by simp [hrc]⟩
        rcases hens with ⟨_, hens⟩; unfold ratchetDecryptStep; rw [Mut_exec_bind, Mut_exec_bind, hens]
        rcases Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc) r0 with ⟨r_ens, s_ens⟩
        cases r_ens with
        | error _ => rfl
        | ok ck =>
          dsimp only
          rcases Mut.exec (RatchetState.consumeMessageKey P.C.F msg.senderRatchetKey ck msg.counter .whisper) s_ens with ⟨r_cmk, r'⟩
          cases r_cmk with
          | error _ => rfl
          | ok gen =>
            unfold postRatchetDecrypt; dsimp only
            by_cases hpan : P.spqr.recvPanics g.session.pqRatchetState msg.pqRatchet = true
            · simp only [hpan, ↓reduceIte]
            · simp only [hpan, Bool.false_eq_true, ↓reduceIte]
              cases P.spqr.recv g.session.pqRatchetState msg.pqRatchet with
              | error b => cases b <;> rfl
              | ok ps =>
                dsimp only
                by_cases hmac : msg.verifyMacWithAddresses P.C.F (P.expectedAddrs g.party) rem g.session.localIdentity ((gen.generateKeys P.C.F ps.2).macKey) = true
                · simp only [hmac, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  cases aesCbcDecrypt P.C.D ((gen.generateKeys P.C.F ps.2).cipherKey) ((gen.generateKeys P.C.F ps.2).iv) msg.ciphertext <;> simp [hrem]
                · simp only [Bool.eq_false_iff.mpr hmac, Bool.not_false, ↓reduceIte]
    · simp only [ne_eq, hv, not_false_eq_true, ↓reduceIte]

theorem mem_of_mem_drop {α : Type} : ∀ (k : ℕ) (l : List α) (x : α), x ∈ l.drop k → x ∈ l
  | 0, _, _, h => h
  | _ + 1, [], _, h => by simp at h
  | k + 1, a :: l, x, h => List.mem_cons_of_mem a (mem_of_mem_drop k l x h)

private theorem getD_mem_of_lt {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  simp only [List.getD, List.getElem?_eq_getElem h, Option.getD_some, List.getElem_mem]

@[expose] def patchAlice (ck0 : BV256) (g : GhostState PQ) : GhostState PQ :=
  if 0 ∈ g.chainEpochs then setAliceSpkKey ck0 g else g

/-- Invariant on Alice's reference ghost state before any epoch-0 acceptance. -/
@[expose] def AliceInv (P : Params PQ PQC) (spk : PublicKey) (g : GhostState PQ) : Prop :=
  g.party = .A ∧
  g.session.remoteIdentity = some P.idB ∧
  g.session.localIdentity = P.idA ∧
  g.chainEpochs.length = g.session.receiverChains.length ∧
  ((0 ∉ g.chainEpochs ∧ ∀ e ∈ g.chainEpochs, 0 < e) ∨
   (∃ rest epochsTail,
      g.session.receiverChains = ⟨spk, some ⟨0, 0⟩, []⟩ :: rest ∧
      g.chainEpochs = 0 :: epochsTail ∧
      ∀ e ∈ epochsTail, 0 < e))

theorem send_preserve_fields (P : Params PQ PQC) (g : GhostState PQ) (m : Bytes) (r : PQC) :
    (P.send g m r).1.party = g.party ∧ (P.send g m r).1.chainEpochs = g.chainEpochs ∧
    (P.send g m r).1.session.remoteIdentity = g.session.remoteIdentity ∧
    (P.send g m r).1.session.localIdentity = g.session.localIdentity ∧
    (P.send g m r).1.session.receiverChains = g.session.receiverChains := by
  have hf :
      (Mut.exec OutgoingTripleRatchet.fromSessionState g.session).2.remoteIdentity = g.session.remoteIdentity ∧
      (Mut.exec OutgoingTripleRatchet.fromSessionState g.session).2.localIdentity = g.session.localIdentity ∧
      (Mut.exec OutgoingTripleRatchet.fromSessionState g.session).2.receiverChains = g.session.receiverChains := by
    unfold OutgoingTripleRatchet.fromSessionState SessionState.version
    simp only [Mut_exec_bind, Mut_exec_get]
    cases hsc : g.session.senderChain with
    | none => simp [hsc, Mut_exec_throw]
    | some sc =>
      simp only [hsc, Mut_exec_bind, Mut_exec_get, Mut_exec_takePqRatchetState, Mut_exec_set,
        Mut_exec_throw, Mut_exec_pure]
      by_cases hv : 256 ≤ (if g.session.sessionVersion = 0 then (2 : BV32) else g.session.sessionVersion).toNat
      · simp only [hv, ↓reduceIte, Mut_exec_throw, Mut_exec_bind]; exact ⟨trivial, trivial, trivial⟩
      · simp only [hv, ↓reduceIte, Mut_exec_pure, Mut_exec_bind]
        cases g.session.remoteIdentity <;> simp [Mut_exec_pure, Mut_exec_throw]
  unfold Params.send SessionState.messageEncrypt SessionState.encryptAddresses
    OutgoingTripleRatchet.applyToSessionState
  rcases h_out : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨r_out, s_out⟩
  rw [h_out] at hf
  cases r_out with
  | error _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | ok o =>
    dsimp only
    rcases Mut.exec (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m
      (if g.session.pendingPreKey then P.sendAddrs g.party else none) r) o with ⟨r_enc, s_enc⟩
    cases r_enc with
    | error _ => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | ok _ => exact ⟨rfl, rfl, hf.1, hf.2.1, hf.2.2⟩

theorem send_patchAlice (P : Params PQ PQC) (ck0 : BV256) (spk : PublicKey)
    (g : GhostState PQ) (m : Bytes) (r : PQC) (hinv : AliceInv P spk g) :
    P.send (patchAlice ck0 g) m r = (patchAlice ck0 (P.send g m r).1, (P.send g m r).2) ∧
    AliceInv P spk (P.send g m r).1 := by
  have hp := send_preserve_fields P g m r
  refine ⟨?_, ?_⟩
  · unfold patchAlice; rw [hp.2.1]; split
    · unfold Params.send setAliceSpkKey SessionState.messageEncrypt SessionState.encryptAddresses
        OutgoingTripleRatchet.applyToSessionState
      simp only [Mut_exec_outgoingFromSessionState]
      rcases Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨r_out, s_out⟩
      cases r_out with
      | error _ => rfl
      | ok o =>
        dsimp only
        rcases Mut.exec (OutgoingTripleRatchet.encrypt P.C P.codec P.spqr m
          (if g.session.pendingPreKey then P.sendAddrs g.party else none) r) o with ⟨r_enc, s_enc⟩
        cases r_enc <;> rfl
    · rfl
  · rcases hinv with ⟨hp1, hp2, hp3, hp4, hp5⟩
    exact ⟨hp.1.trans hp1, hp.2.2.1.trans hp2, hp.2.2.2.1.trans hp3,
      by rw [hp.2.1, hp.2.2.2.2]; exact hp4, by rw [hp.2.1, hp.2.2.2.2]; exact hp5⟩

theorem receive_noZero_props (P : Params PQ PQC) (rid : IdentityKey)
    (g : GhostState PQ) (c : Bytes) (rc : BV256) (hrem : g.session.remoteIdentity = some rid)
    (hlen : g.chainEpochs.length = g.session.receiverChains.length)
    (hpos : ∀ e ∈ g.chainEpochs, 0 < e) : ∀ g' t i m, P.receive g c rc = some (g', t, i, m) →
    g'.party = g.party ∧ g'.session.remoteIdentity = some rid ∧
    g'.session.localIdentity = g.session.localIdentity ∧
    g'.chainEpochs.length = g'.session.receiverChains.length ∧ 0 ∉ g'.chainEpochs ∧
    (∀ e ∈ g'.chainEpochs, 0 < e) ∧ 0 < t ∧
    ((g'.epoch = g.epoch ∧ g.session.receiverChains ≠ []) ∨ g'.epoch = g.epoch + 1) := by
  intro g' t i m hrecv
  unfold Params.receive at hrecv
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => rw [htry] at hrecv; simp at hrecv
  | ok msg =>
    rw [htry] at hrecv; dsimp only at hrecv
    have hdec := tryDecryptFromRecord_eq P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g.session
    rw [hrem] at hdec
    by_cases hv : g.session.version.toNat = msg.messageVersion.toNat
    · simp only [ne_eq, hv, not_true_eq_false, ↓reduceIte] at hdec
      rcases hrat : Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
        ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains,
          g.session.previousCounter, maxForwardJumps⟩ with ⟨r_rat, r'⟩
      rw [hrat] at hdec
      cases r_rat with
      | error _ => rw [hdec] at hrecv; simp at hrecv
      | ok gen =>
        dsimp only at hdec
        have hpost := (postRatchetDecrypt_receiverChains P.C P.spqr (P.expectedAddrs g.party)
          msg .whisper g.session rid gen r' g.session.receiverChains r'.receiverChains).2
        rcases hp : postRatchetDecrypt P.C P.spqr (P.expectedAddrs g.party) msg .whisper
          g.session rid gen r' with ⟨r_post, s⟩
        rw [hp] at hdec; rw [hdec] at hrecv
        cases r_post with
        | error _ => simp at hrecv
        | ok ptext =>
          dsimp only at hrecv
          have hfields := (hpost ptext s hp).2
          have hrat_len := ratchetDecryptStep_length P.C msg.senderRatchetKey msg.counter .whisper rc _ r' gen hrat
          cases hidx : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) with
          | some idx =>
            rw [hidx] at hrecv; dsimp only at hrecv
            injection hrecv with htuple
            rcases Prod.mk.inj htuple with ⟨hg', hrest⟩; rcases Prod.mk.inj hrest with ⟨ht, _⟩
            subst hg' ht
            have hidx_len := hrat_len.1 idx hidx; dsimp only at hidx_len
            have hdrop : g.chainEpochs.length - s.receiverChains.length = 0 := by
              rw [hfields.2.2, hidx_len.1, hlen]; omega
            simp only [hdrop, List.drop_zero]
            exact ⟨trivial, hfields.1.trans hrem, hfields.2.1, by rw [hfields.2.2, hidx_len.1, hlen],
              fun h0 => by have := hpos 0 h0; omega, hpos,
              hpos _ (getD_mem_of_lt g.chainEpochs idx 0 (hlen.symm ▸ hidx_len.2)),
              Or.inl ⟨trivial, fun hnil => by simp [hnil] at hidx⟩⟩
          | none =>
            rw [hidx] at hrecv; dsimp only at hrecv
            injection hrecv with htuple
            rcases Prod.mk.inj htuple with ⟨hg', hrest⟩; rcases Prod.mk.inj hrest with ⟨ht, _⟩
            subst hg' ht
            have hnone_len := hrat_len.2 hidx; dsimp only at hnone_len
            have hpos' : ∀ e ∈ (g.chainEpochs ++ [g.epoch + 1]).drop
                ((g.chainEpochs ++ [g.epoch + 1]).length - s.receiverChains.length), 0 < e := by
              intro e he
              rcases List.mem_append.mp (mem_of_mem_drop _ _ _ he) with hmem | hmem
              · exact hpos e hmem
              · rw [List.mem_singleton.mp hmem]; omega
            refine ⟨rfl, hfields.1.trans hrem, hfields.2.1, ?_, fun h0 => by have := hpos' 0 h0; omega,
              hpos', by omega, Or.inr rfl⟩
            simp only [List.length_drop, List.length_append, List.length_singleton]
            rw [← hlen, ← hfields.2.2] at hnone_len; omega
    · simp only [ne_eq, hv, not_false_eq_true, ↓reduceIte] at hdec; rw [hdec] at hrecv; simp at hrecv

private theorem postRatchet_step_patch (P : Params PQ PQC) (ck0 : BV256)
    (g : GhostState PQ) (msg : SignalMessage) (rc : BV256) (gen : MKG) (r' : RSt) (rc_out : List RC) :
    let s0 := { g.session with receiverChains := shk ck0 g.session.receiverChains }
    let tryD := SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
    let postD := postRatchetDecrypt P.C P.spqr (P.expectedAddrs g.party) msg .whisper
    tryD s0 = postD s0 P.idB gen { r' with receiverChains := rc_out } →
    tryD g.session = postD g.session P.idB gen r' →
    (∃ e s1 s2, tryD s0 = (.error e, s1) ∧ tryD g.session = (.error e, s2)) ∨
    (∃ ptext s, tryD s0 = (.ok ptext, { s with receiverChains := rc_out }) ∧
      tryD g.session = (.ok ptext, s) ∧ s.remoteIdentity = g.session.remoteIdentity ∧
      s.localIdentity = g.session.localIdentity ∧ s.receiverChains = r'.receiverChains) := by
  intro s0 tryD postD hdec1 hdec2
  have hpost := postRatchetDecrypt_receiverChains P.C P.spqr (P.expectedAddrs g.party)
    msg .whisper g.session P.idB gen r' (shk ck0 g.session.receiverChains) rc_out
  rcases hp : postD g.session P.idB gen r' with ⟨r_post, s⟩
  rw [hp] at hdec2; dsimp only [postD] at hp; rw [hp] at hpost
  cases r_post with
  | error e =>
    rcases hp1 : postD s0 P.idB gen { r' with receiverChains := rc_out } with ⟨r_post1, s1⟩
    rw [hp1] at hdec1; dsimp only [postD, s0] at hp1; rw [hp1] at hpost
    have herr : r_post1 = .error e := hpost.1; subst herr
    exact Or.inl ⟨e, s1, s, hdec1, hdec2⟩
  | ok ptext =>
    rcases hpost.2 ptext s rfl with ⟨hp1, hs_rem, hs_loc, hs_rc⟩
    exact Or.inr ⟨ptext, s, hp1 ▸ hdec1, hdec2, hs_rem, hs_loc, hs_rc⟩

theorem AliceInv_receive_hasZero (P : Params PQ PQC) (ck0 : BV256) (spk : PublicKey)
    (g : GhostState PQ) (rest : List RC) (epochsTail : List ℕ) (c : Bytes) (rc : BV256)
    (hparty : g.party = .A) (hrem : g.session.remoteIdentity = some P.idB) (hloc : g.session.localIdentity = P.idA)
    (hlen : g.chainEpochs.length = g.session.receiverChains.length)
    (hrc : g.session.receiverChains = ⟨spk, some ⟨0, 0⟩, []⟩ :: rest)
    (hep : g.chainEpochs = 0 :: epochsTail) (hpos : ∀ e ∈ epochsTail, 0 < e)
    (hmsg : ∀ msg, SignalMessage.tryFrom P.codec c = .ok msg → (spk == msg.senderRatchetKey) = false) :
    P.receive (patchAlice ck0 g) c rc = (P.receive g c rc).map (fun x => (patchAlice ck0 x.1, x.2)) ∧
    ∀ g' t i m, P.receive g c rc = some (g', t, i, m) → AliceInv P spk g' ∧ 0 < t := by
  rw [show patchAlice ck0 g = setAliceSpkKey ck0 g by unfold patchAlice; simp [hep]]
  unfold Params.receive
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => simp
  | ok msg =>
    dsimp only [setAliceSpkKey]
    let s0 : SSt PQ := { g.session with receiverChains := shk ck0 g.session.receiverChains }
    let tryD := SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
    have hne : ((⟨spk, some ⟨0, 0⟩, []⟩ : RC).senderRatchetKey == msg.senderRatchetKey) = false := hmsg msg htry
    have hdec1 := tryDecryptFromRecord_eq P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc s0
    have hdec2 := tryDecryptFromRecord_eq P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc g.session
    have hver : s0.version = g.session.version := rfl
    rw [hver, show s0.remoteIdentity = some P.idB from hrem] at hdec1; rw [hrem] at hdec2
    by_cases hv : g.session.version.toNat = msg.messageVersion.toNat
    · simp only [ne_eq, hv, not_true_eq_false, ↓reduceIte] at hdec1 hdec2
      have hrat_step := ratchetDecryptStep_setHeadChainKey P.C ck0 msg.senderRatchetKey msg.counter .whisper rc
        ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains, g.session.previousCounter, maxForwardJumps⟩
        ⟨spk, some ⟨0, 0⟩, []⟩ rest hrc hne
      rcases hrat : Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
        ⟨g.session.rootKey, g.session.senderChain, g.session.receiverChains, g.session.previousCounter, maxForwardJumps⟩ with ⟨r_rat, r'⟩
      rw [hrat] at hdec2
      cases r_rat with
      | error e =>
        rcases hrat1 : Mut.exec (ratchetDecryptStep P.C msg.senderRatchetKey msg.counter .whisper rc)
          ⟨g.session.rootKey, g.session.senderChain, shk ck0 g.session.receiverChains, g.session.previousCounter, maxForwardJumps⟩ with ⟨r_rat1, _⟩
        have herr : r_rat1 = .error e := by have h1 := hrat_step.1; rw [hrat, hrat1] at h1; exact h1
        subst herr; rw [hrat1] at hdec1; rw [hdec1, hdec2]; simp
      | ok gen =>
        dsimp only at hdec2
        have hstep := hrat_step.2 gen r' hrat
        have hidx_eq := findIdx?_setHead ck0 g.session.receiverChains msg.senderRatchetKey
        have hlen_set : ∀ cs, (shk ck0 cs).length = cs.length := fun cs => by cases cs <;> rfl
        have hkeep : ∀ (epL epT : List ℕ) (ep_out t_out : ℕ) (rest' : List RC),
            epL = 0 :: epT → (∀ e ∈ epT, 0 < e) → 0 < t_out →
            r'.receiverChains.length = epL.length → r'.receiverChains = ⟨spk, some ⟨0, 0⟩, []⟩ :: rest' →
            tryD s0 = postRatchetDecrypt P.C P.spqr (P.expectedAddrs g.party) msg .whisper s0 P.idB gen
              { r' with receiverChains := shk ck0 r'.receiverChains } →
            let mk (res : Except SignalProtocolError Bytes × SSt PQ) :=
              match res with
              | (.error _, _) => none
              | (.ok ptext, s') => some ((⟨g.party, s', ep_out, epL.drop (epL.length - s'.receiverChains.length)⟩ : GhostState PQ),
                  t_out, msg.counter.toNat + 1, ptext)
            mk (tryD s0) = (mk (tryD g.session)).map (fun x => (patchAlice ck0 x.1, x.2)) ∧
            ∀ g' t i m, mk (tryD g.session) = some (g', t, i, m) → AliceInv P spk g' ∧ 0 < t := by
          intro epL epT ep_out t_out rest' hepL hposL ht_pos hlen_r' hrc_r' hdec1' mk
          rcases postRatchet_step_patch P ck0 g msg rc gen r' (shk ck0 r'.receiverChains) hdec1' hdec2 with
            ⟨e, s1, s2, h1, h2⟩ | ⟨ptext, s, h1, h2, hs_rem, hs_loc, hs_rc⟩
          · dsimp only [mk, tryD, s0]; rw [h1, h2]; simp
          · dsimp only [mk, tryD, s0]; rw [h1, h2]; dsimp only
            have hlen_s : s.receiverChains.length = epL.length := by rw [hs_rc, hlen_r']
            have hd1 : epL.length - (shk ck0 r'.receiverChains).length = 0 := by rw [hlen_set, hlen_r']; omega
            have hd2 : epL.length - s.receiverChains.length = 0 := by omega
            simp only [hd1, hd2, List.drop_zero]
            refine ⟨by simp only [Option.map_some, patchAlice, show 0 ∈ epL by simp [hepL], ↓reduceIte, setAliceSpkKey, hs_rc], fun g' t i m hs => ?_⟩
            injection hs with htup; rcases Prod.mk.inj htup with ⟨rfl, hr⟩; rcases Prod.mk.inj hr with ⟨rfl, _⟩
            exact ⟨⟨hparty, hs_rem.trans hrem, hs_loc.trans hloc, hlen_s.symm, Or.inr ⟨rest', epT, hs_rc.trans hrc_r', hepL, hposL⟩⟩, ht_pos⟩
        cases hidx : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) with
        | some idx =>
          rcases hstep.1 idx hidx with ⟨hrat1, hlen_r', ⟨j, rfl, hj⟩, rest', hrc_r'⟩
          dsimp only at hrat1 hlen_r'; rw [hrat1] at hdec1; dsimp only at hdec1
          have hlen_ep : epochsTail.length = rest.length := by have := hlen; rw [hep, hrc] at this; simpa using this
          have ht_pos : 0 < g.chainEpochs.getD (j + 1) 0 := by rw [hep]; exact hpos _ (getD_mem_of_lt epochsTail j 0 (hlen_ep ▸ hj))
          have hres := hkeep g.chainEpochs epochsTail g.epoch (g.chainEpochs.getD (j + 1) 0) rest' hep hpos ht_pos (hlen_r'.trans hlen.symm) hrc_r' hdec1
          simp only [hidx_eq, hidx]; exact hres
        | none =>
          have hstep_none := hstep.2 hidx
          by_cases hd : (rest.length + 1 + 1) - maxReceiverChains = 0
          · simp only [hd, ↓reduceIte] at hstep_none
            rcases hstep_none with ⟨hrat1, hlen_r', rest', hrc_r'⟩; rw [hrat1] at hdec1; dsimp only at hdec1
            have hpos' : ∀ e ∈ epochsTail ++ [g.epoch + 1], 0 < e := fun e he => by
              rcases List.mem_append.mp he with he | he; · exact hpos e he
              · rw [List.mem_singleton.mp he]; omega
            have hres := hkeep (g.chainEpochs ++ [g.epoch + 1]) (epochsTail ++ [g.epoch + 1]) (g.epoch + 1) (g.epoch + 1) rest'
              (by simp [hep]) hpos' (by omega) (by rw [hlen_r', List.length_append, List.length_singleton, hlen]) hrc_r' hdec1
            simp only [hidx_eq, hidx]; exact hres
          · simp only [hd, ↓reduceIte] at hstep_none
            rcases hstep_none with ⟨hrat1, hlen_r'⟩; rw [hrat1] at hdec1; dsimp only at hdec1
            rcases postRatchet_step_patch P ck0 g msg rc gen r' r'.receiverChains hdec1 hdec2 with
              ⟨e, s1, s2, h1, h2⟩ | ⟨ptext, s, h1, h2, hs_rem, hs_loc, hs_rc⟩
            · rw [h1, h2]; simp
            · have hs_eq : { s with receiverChains := r'.receiverChains } = s := by cases s; congr 1; exact hs_rc.symm
              rw [hs_eq] at h1; rw [h1, h2]; dsimp only; rw [hidx_eq, hidx]; dsimp only
              have hdrop_pos : (g.chainEpochs ++ [g.epoch + 1]).length - s.receiverChains.length =
                  ((epochsTail ++ [g.epoch + 1]).length - s.receiverChains.length) + 1 := by
                rw [hep, hs_rc]
                simp only [List.cons_append, List.length_cons, List.length_append, List.length_singleton] at hlen_r' ⊢
                have : epochsTail.length + 1 = g.session.receiverChains.length := by rw [← List.length_cons (a := 0), ← hep, hlen]
                omega
              have hpos_drop : ∀ e ∈ (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs ++ [g.epoch + 1]).length - s.receiverChains.length), 0 < e := by
                rw [hdrop_pos, hep, List.cons_append, List.drop_succ_cons]; intro e he
                rcases List.mem_append.mp (mem_of_mem_drop _ _ _ he) with hmem | hmem; · exact hpos e hmem
                · rw [List.mem_singleton.mp hmem]; omega
              have hno0_drop : 0 ∉ (g.chainEpochs ++ [g.epoch + 1]).drop ((g.chainEpochs ++ [g.epoch + 1]).length - s.receiverChains.length) :=
                fun h0 => by have := hpos_drop 0 h0; omega
              refine ⟨by simp only [Option.map_some, patchAlice, hno0_drop, ↓reduceIte], fun g' t i m hsome => ?_⟩
              injection hsome with htuple; rcases Prod.mk.inj htuple with ⟨rfl, hrest⟩; rcases Prod.mk.inj hrest with ⟨rfl, _⟩
              refine ⟨⟨hparty, hs_rem.trans hrem, hs_loc.trans hloc, ?_, Or.inl ⟨hno0_drop, hpos_drop⟩⟩, by omega⟩
              simp only [List.length_drop, List.length_append, List.length_singleton]; rw [← hlen, ← hs_rc] at hlen_r'; omega
    · simp only [ne_eq, hv, not_false_eq_true, ↓reduceIte] at hdec1 hdec2; rw [hdec1, hdec2]; simp

@[expose] def patchBob (ck0 : BV256) (g : GhostState PQ) : GhostState PQ :=
  if g.epoch = 0 then setBobSenderKey ck0 g else g

/-- Invariant on Bob's reference ghost state. -/
@[expose] def BobInv (P : Params PQ PQC) (s_epoch_B : ℕ) (g : GhostState PQ) : Prop :=
  g.session.remoteIdentity = some P.idA ∧
  g.chainEpochs.length = g.session.receiverChains.length ∧
  (∀ e ∈ g.chainEpochs, 0 < e) ∧
  (g.epoch = 0 →
    s_epoch_B = 0 ∧
    g.session.receiverChains = [] ∧
    ∀ sc ∈ g.session.senderChain, sc.chainKey.index = 0)

theorem send_patchBob (P : Params PQ PQC) (ck0 : BV256) (g : GhostState PQ)
    (m : Bytes) (r : PQC) (hne : g.epoch ≠ 0) :
    P.send (patchBob ck0 g) m r = (patchBob ck0 (P.send g m r).1, (P.send g m r).2) ∧
    (P.send g m r).1.epoch ≠ 0 := by
  have h2 : (P.send g m r).1.epoch ≠ 0 := by
    unfold Params.send
    rcases SessionState.messageEncrypt P.C P.codec P.spqr (P.sendAddrs g.party) m r g.session with ⟨res, _⟩
    cases res with | error _ => exact hne | ok _ => dsimp only; split <;> omega
  exact ⟨by unfold patchBob; simp [hne, h2], h2⟩

abbrev GameSt (PQ : Type) (ℓ : ℕ) := GameState (GhostState PQ) (Plain ℓ) (Bytes)

@[expose] def patchParty (ck0 : BV256) : Party → GhostState PQ → GhostState PQ
  | .A => patchAlice ck0
  | .B => patchBob ck0

@[expose] def patchGameState {ℓ : ℕ} (ck0 : BV256) (s : GameSt PQ ℓ) : GameSt PQ ℓ :=
  { s with
    st := fun p => match p with
      | .A => patchAlice ck0 (s.st .A)
      | .B => patchBob ck0 (s.st .B) }

/-- Reference game-state invariant maintained while `0 = s.maxAcc .A 0`, `s.win = false`, and `(.B, 0) ∉ s.corrs`. -/
@[expose] def GameInv {ℓ : ℕ} (P : Params PQ PQC) (spk : PublicKey) (s : GameSt PQ ℓ) : Prop :=
  AliceInv P spk (s.st .A) ∧
  BobInv P (s.epoch .B) (s.st .B) ∧
  s.maxAcc .A 0 = 0 ∧
  s.win = false ∧
  ∀ r ∈ s.trans, 0 < r.pos.epoch

theorem patchAlice_chainEpochs (ck0 : BV256) (g : GhostState PQ) :
    (patchAlice ck0 g).chainEpochs = g.chainEpochs := by
  unfold patchAlice setAliceSpkKey; split <;> rfl

theorem patchGameState_epMgmt {ℓ : ℕ} (ck0 : BV256)
    (s : GameSt PQ ℓ) (Δ qep : ℕ) (Q : Party) (bad : Bool) : (patchGameState ck0 s).epMgmt Δ qep Q bad =
    (s.epMgmt Δ qep Q bad).map (patchGameState ck0) := by
  unfold GameState.epMgmt GameState.safeCh GameState.leak patchGameState; dsimp only
  split
  · split
    · rfl
    · split <;> rfl
  · split <;> rfl

private theorem patchGameState_record {ℓ : ℕ} (ck0 : BV256) (s : GameSt PQ ℓ) (Δ : ℕ) (Q : Party)
    (st' : GhostState PQ) (r : Record (Plain ℓ) (Bytes)) (isChall : Bool) :
    (patchGameState ck0 s).record Δ Q (patchParty ck0 Q st') r isChall =
    patchGameState ck0 (s.record Δ Q st' r isChall) := by
  unfold GameState.record GameState.safeCh patchGameState patchParty
  dsimp only; congr 1; funext p; cases Q <;> cases p <;> rfl

theorem patchGameState_accept {ℓ : ℕ} (ck0 : BV256)
    (s : GameSt PQ ℓ) (Q : Party) (st' : GhostState PQ) (pos : Pos) :
    (patchGameState ck0 s).accept Q (patchParty ck0 Q st') pos =
    patchGameState ck0 (s.accept Q st' pos) := by
  unfold GameState.accept GameState.delete patchGameState patchParty
  dsimp only; congr 1; funext p; cases Q <;> cases p <;> rfl

theorem epMgmt_epoch_pos {ℓ : ℕ} (s : GameSt PQ ℓ)
    (Δ qep : ℕ) (Q : Party) (bad : Bool) (s₁ : GameSt PQ ℓ)
    (hsend : noBobSendInEpoch0 s Q = true) (hep : s.epMgmt Δ qep Q bad = some s₁) :
    0 < s₁.epoch Q ∧ (Q = .B → s.epoch .B ≠ 0 ∧ s₁.epoch .B ≠ 0) ∧
    s₁.st = s.st ∧ s₁.trans = s.trans ∧ s₁.maxAcc = s.maxAcc ∧ s₁.win = s.win ∧
    (Q = .A → s₁.epoch .B = s.epoch .B) := by
  have hB : Q = .B → s.epoch .B ≠ 0 := by
    rintro rfl; unfold noBobSendInEpoch0 at hsend; simpa using hsend
  unfold GameState.epMgmt at hep
  split at hep
  · split at hep
    · simp at hep
    · injection hep with hs₁; subst hs₁
      have hleak : ∀ (t : Bool), (if t then s.leak (s.epoch Q + 1) else s).st = s.st ∧
          (if t then s.leak (s.epoch Q + 1) else s).trans = s.trans ∧
          (if t then s.leak (s.epoch Q + 1) else s).maxAcc = s.maxAcc ∧
          (if t then s.leak (s.epoch Q + 1) else s).win = s.win ∧
          (if t then s.leak (s.epoch Q + 1) else s).epoch = s.epoch :=
        fun t => by cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases hleak (bad && !s.safeCh Δ Q) with ⟨hst, htr, hma, hwin, hep_eq⟩
      dsimp only; rw [hst, htr, hma, hwin, hep_eq, Function.update_self]
      exact ⟨by omega, fun hQ => ⟨hB hQ, by subst hQ; simp⟩, rfl, rfl, rfl, rfl, fun hQ => by subst hQ; simp⟩
  · split at hep
    · simp at hep
    · injection hep with hs₁; subst hs₁; rename_i hnsend _
      have hpos : 0 < s.epoch Q := by
        cases Q with
        | A =>
          by_cases h0 : s.epoch .A = 0
          · exact False.elim (hnsend (by rw [h0]; rfl))
          · omega
        | B => have := hB rfl; omega
      exact ⟨hpos, fun hQ => ⟨hB hQ, hB hQ⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem evalDist_bind_le_const {α : Type} (p : ProbComp α) (F : α → ProbComp Bool) (B : ℝ≥0∞)
    (h : ∀ a, 𝒟[F a] {true} ≤ B) : 𝒟[p >>= F] {true} ≤ B := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t r ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
    exact (lintegral_mono ih).trans (by simp)

theorem evalDist_bind_le_add {α : Type} (p : ProbComp α) (F G₁ G₂ : α → ProbComp Bool)
    (h : ∀ a, 𝒟[F a] {true} ≤ 𝒟[G₁ a] {true} + 𝒟[G₂ a] {true}) :
    𝒟[p >>= F] {true} ≤ 𝒟[p >>= G₁] {true} + 𝒟[p >>= G₂] {true} := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t r ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply (MeasurableSet.singleton true) Measurable.of_discrete.aemeasurable]
    rw [← lintegral_add_left Measurable.of_discrete]
    exact lintegral_mono ih

theorem evalDist_sample_split (test : BV256 → Bool) (F_bad F_good : BV256 → ProbComp Bool)
    (hle : ∀ ck0, test ck0 = false → 𝒟[F_bad ck0] {true} ≤ 𝒟[F_good ck0] {true}) :
    𝒟[unif256 >>= F_bad] {true} ≤ 𝒟[unif256 >>= fun ck0 => pure (test ck0)] {true} +
    𝒟[unif256 >>= F_good] {true} := by
  refine evalDist_bind_le_add ($ᵗ BV256) F_bad (fun ck0 => pure (test ck0)) F_good fun ck0 => ?_
  cases h : test ck0
  · exact (hle ck0 h).trans le_add_self
  · exact (Construction.AuthL11.evalDist_le_one _).trans (by simp)

private theorem receive_alice_spk_implies_testSpk (P : Params PQ PQC) (ck0 : BV256)
    (g : GhostState PQ) (spk : PublicKey) (rest : List RC)
    (c : Bytes) (rc : BV256) (msg : SignalMessage) (hrem : g.session.remoteIdentity = some P.idB)
    (hloc : g.session.localIdentity = P.idA)
    (hcs : g.session.receiverChains = ⟨spk, some ⟨0, 0⟩, []⟩ :: rest)
    (htry : SignalMessage.tryFrom P.codec c = .ok msg) (hspk : msg.senderRatchetKey = spk)
    (hrecv : (P.receive (setAliceSpkKey ck0 g) c rc).isSome) :
    testSpk P g.session.pqRatchetState c ck0 = true := by
  unfold Params.receive at hrecv; rw [htry] at hrecv; dsimp only [setAliceSpkKey] at hrecv
  rcases hdec : SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper rc
    { g.session with receiverChains := shk ck0 g.session.receiverChains } with ⟨r_dec, s_dec⟩
  rw [hdec] at hrecv
  cases r_dec with
  | error _ => simp at hrecv
  | ok _ =>
    clear hrecv
    rw [tryDecryptFromRecord_eq] at hdec; split at hdec
    · simp at hdec
    · simp only [hrem, hcs, setHeadChainKey] at hdec
      unfold ratchetDecryptStep at hdec
      have hens : Mut.exec (RatchetState.ensureReceiverChain P.C msg.senderRatchetKey rc)
          ⟨g.session.rootKey, g.session.senderChain, ⟨spk, some ⟨ck0, 0⟩, []⟩ :: rest,
            g.session.previousCounter, maxForwardJumps⟩ =
          (.ok ⟨ck0, 0⟩, ⟨g.session.rootKey, g.session.senderChain, ⟨spk, some ⟨ck0, 0⟩, []⟩ :: rest,
            g.session.previousCounter, maxForwardJumps⟩) := by
        unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
          RatchetState.findReceiverChainIndex
        simp only [Mut_exec_bind, Mut_exec_get, Mut_exec_liftE, Mut_exec_pure,
          hspk, List.findIdx?_cons, beq_self_eq_true, ↓reduceIte, List.getElem?_cons_zero]
      simp only [Mut_exec_bind, hens] at hdec
      rcases hcmk : Mut.exec (RatchetState.consumeMessageKey P.C.F msg.senderRatchetKey ⟨ck0, 0⟩ msg.counter .whisper)
        ⟨g.session.rootKey, g.session.senderChain, ⟨spk, some ⟨ck0, 0⟩, []⟩ :: rest,
          g.session.previousCounter, maxForwardJumps⟩ with ⟨r_cmk, s_cmk⟩
      rw [hcmk] at hdec
      cases r_cmk with
      | error _ => simp at hdec
      | ok gen =>
        unfold postRatchetDecrypt at hdec; dsimp only at hdec
        split at hdec
        · simp at hdec
        · unfold testSpk; rw [htry]; dsimp only
          cases hpqr : P.spqr.recv g.session.pqRatchetState msg.pqRatchet with
          | error b => rw [hpqr] at hdec; cases b <;> simp at hdec
          | ok ps =>
            rw [hpqr] at hdec; dsimp only at hdec
            rw [hspk] at hcmk
            rcases consumeMessageKey_zero_key P.C.F spk ck0 msg.counter .whisper _ _ gen hcmk
              with ⟨ckOut, rfl, hckOut⟩
            rw [hloc] at hdec
            by_cases hmac : msg.verifyMacWithAddresses P.C.F (P.expectedAddrs g.party) P.idB P.idA
                ((ckOut.messageKeys P.C.F).generateKeys P.C.F ps.2).macKey = true
            · exact verifyMacWithAddresses_implies_spurPred P.C.F msg.counter.toNat ps.2
                (P.expectedAddrs g.party) P.idB P.idA msg ckOut ck0 hckOut hmac
            · simp [Bool.eq_false_iff.mpr hmac] at hdec

@[expose] def winPred {ℓ : ℕ} (s : GameSt PQ ℓ) : Bool :=
  (decide (0 < s.maxAcc .A 0) || s.win) && !(s.corrs.contains (.B, 0))

theorem epMgmt_corrs {ℓ : ℕ} (s s₁ : GameSt PQ ℓ) (Δ qep : ℕ) (Q : Party) (bad : Bool)
    (h : s.epMgmt Δ qep Q bad = some s₁) : s₁.corrs = s.corrs := by
  unfold GameState.epMgmt GameState.leak at h
  split at h
  · split at h
    · simp at h
    · injection h with hs₁; subst hs₁; split <;> rfl
  · split at h
    · simp at h
    · injection h with hs₁; subst hs₁; rfl

theorem record_corrs {ℓ : ℕ} (s : GameSt PQ ℓ) (Δ : ℕ) (Q : Party)
    (st' : GhostState PQ) (r : Record (Plain ℓ) (Bytes)) (isChall : Bool) :
    (s.record Δ Q st' r isChall).corrs = s.corrs := rfl

@[expose] def isAliceSpkQuery (P : Params PQ PQC) (spk : PublicKey) (Q : Party) (gA : GhostState PQ)
    (c : Bytes) : Bool :=
  (Q == .A) && decide (0 ∈ gA.chainEpochs) &&
  match SignalMessage.tryFrom P.codec c with
  | .ok msg => spk == msg.senderRatchetKey
  | .error _ => false

@[expose] def TransShort {St Msg : Type} (s : GameState St Msg (Bytes)) : Prop :=
  ∀ r ∈ s.trans, r.ct.length < 2 ^ 32

section TransShortS
variable {St Msg : Type} {s : GameState St Msg Bytes}

theorem transShort_accept {St Msg : Type} {s : GameState St Msg (Bytes)}
    (h : TransShort s) (Q : Party) (st' : St) (pos : Pos) : TransShort (s.accept Q st' pos) :=
  fun r hr => h r (by simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hr.1)

theorem transShort_afterCorr {St Msg : Type} {s : GameState St Msg (Bytes)}
    (h : TransShort s) (Q : Party) : TransShort (s.afterCorr Q) := h

theorem transShort_record {St Msg : Type} {s : GameState St Msg (Bytes)}
    (h : TransShort s) (Δ : ℕ) (Q : Party) (st' : St) (r : Record Msg (Bytes))
    (b : Bool) (hr : r.ct.length < 2 ^ 32) : TransShort (s.record Δ Q st' r b) := by
  intro r' hr'
  simp only [GameState.record, List.mem_cons] at hr'
  rcases hr' with rfl | hr'
  · exact hr
  · exact h r' hr'

theorem transShort_epMgmt {St Msg : Type} {s s₁ : GameState St Msg (Bytes)}
    {Δ qep : ℕ} {Q : Party} {bad : Bool} (h : s.epMgmt Δ qep Q bad = some s₁)
    (hs : TransShort s) : TransShort s₁ := by
  have htr : s₁.trans = s.trans := by
    unfold GameState.epMgmt at h
    split at h
    · split at h
      · cases h
      · cases h; dsimp only; split <;> rfl
    · split at h
      · cases h
      · cases h; rfl
  exact fun r hr => hs r (htr ▸ hr)

theorem ct_length_lt_of_inTransit {St Msg : Type} {s : GameState St Msg (Bytes)}
    (h : TransShort s) (Q : Party) (c : Bytes) (r : Record Msg (Bytes))
    (hin : s.inTransit Q c = some r) : c.length < 2 ^ 32 := by
  unfold GameState.inTransit at hin
  have hp := List.find?_some hin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [← hp.2]; exact h r (List.mem_of_find?_eq_some hin)

end TransShortS

theorem ratchetKeyAdmissible_length_lt_of_tryFrom {Pt' : Type} [DecidableEq PublicKey]
    (codec : SignalMessageProtoCodec) (decT : PublicKey → Option Pt') (encT : Pt' → PublicKey)
    (c : Bytes) (msg : SignalMessage) (hadm : ratchetKeyAdmissible codec decT encT c = true)
    (htry : SignalMessage.tryFrom codec c = .ok msg) : c.length < 2 ^ 32 := by
  obtain ⟨hl, hp⟩ := tryFrom_parse_eq codec c msg htry
  unfold ratchetKeyAdmissible at hadm
  simp only [hl, ↓reduceIte, hp, Bool.and_eq_true, decide_eq_true_eq] at hadm
  exact hadm.1

section D0
variable {α : Type} (P : Params PQ PQC) (ℓ : ℕ)
local notation "GS0" => GameSt PQ ℓ
local notation "S0" => sch0 P ℓ
local notation "SPec" => SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes
local notation "SAdv" => SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC Bytes
local notation "pgs" => patchGameState
local macro "AllInv" P:term:max spk:term:max F:term:max B:term:max : term =>
  `(∀ u sRef', GameInv $P $spk sRef' → TransShort sRef' → 𝒟[unif256 >>= fun ck0 => $F u (patchGameState ck0 sRef')] {true} ≤ $B)

@[expose] def d0Impl (onImage : Bytes → Bool) (qep : ℕ) : QueryImpl (unifSpec + SPec)
    (StateT (GS0) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GS0) ProbComp) +
    SM.oracleImplR (S0) 3 qep (cfgD0 onImage)

theorem d0Oracle_preserves_corrs (onImage : Bytes → Bool) (qep : ℕ) (t : (unifSpec + SPec).Domain)
    (s : GS0) (h : s.corrs.contains (.B, 0) = true)
    (F : (unifSpec + SPec).Range t × GS0 → ProbComp Bool)
    (hF : ∀ u s', s'.corrs.contains (.B, 0) = true → 𝒟[F (u, s')] {true} ≤ 0) :
    𝒟[((d0Impl P ℓ onImage qep t).run s) >>= F] {true} ≤ 0 := by
  have hep_corr : ∀ {s₁ Q bad}, s.epMgmt 3 qep Q bad = some s₁ →
      ∀ st' rec' ic, (s₁.record 3 Q st' rec' ic).corrs.contains (.B, 0) = true := fun hep _ _ _ => by
    rw [record_corrs, epMgmt_corrs s _ 3 qep _ _ hep]; exact h
  rcases t with q_u | q_sm
  · change 𝒟[((query (spec := unifSpec) q_u : ProbComp _) >>= fun u => pure (u, s)) >>= F] {true} ≤ 0
    simp only [bind_assoc, pure_bind]; exact evalDist_bind_le_const _ _ 0 fun u => hF u s h
  · rcases q_sm with (((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | q_corr
    · change 𝒟[((SM.transmitR (S0) 3 qep (cfgD0 onImage) (Q, m, r)).run s) >>= F] {true} ≤ 0
      unfold SM.transmitR SM.transmitImpl; stRun; split; · exact hF none s h
      stRun; split; · exact hF none s h
      stLift; refine evalDist_bind_le_const _ _ 0 fun cb => ?_
      cases hep : s.epMgmt 3 qep Q cb.2 with
      | none => stRun; exact hF none s h
      | some s₁ => stRun; exact hF _ _ (hep_corr hep _ _ _)
    · change 𝒟[((SM.challR (S0) 3 qep (cfgD0 onImage) (Q, m₀, m₁, r)).run s) >>= F] {true} ≤ 0
      unfold SM.challR SM.challImpl; stRun; split; · exact hF none s h
      stRun; split; · exact hF none s h
      stLift; refine evalDist_bind_le_const _ _ 0 fun cb => ?_
      cases hep : s.epMgmt 3 qep Q cb.2 with
      | none => stRun; exact hF none s h
      | some s₁ => dsimp only; split; · stRun; exact hF none s h
                   exact hF _ _ (hep_corr hep _ _ _)
    · change 𝒟[((SM.deliverR (S0) (cfgD0 onImage) (Q, c)).run s) >>= F] {true} ≤ 0
      unfold SM.deliverR; stRun; split; · exact hF none s h
      cases s.inTransit Q.other c with
      | none => stRun; exact hF none s h
      | some _ =>
        stLift; exact evalDist_bind_le_const _ _ 0 fun rc => by cases (S0).receive (s.st Q) c rc <;> (split <;> exact hF _ _ h)
    · change 𝒟[((SM.injectR (S0) 3 qep (cfgD0 onImage) (Q, c)).run s) >>= F] {true} ≤ 0
      unfold SM.injectR; stRun; split; · exact hF none s h
      stLift; refine evalDist_bind_le_const _ _ 0 fun rc => ?_
      cases (S0).receive (s.st Q) c rc with
      | none => stRun; exact hF _ _ h
      | some _ =>
        split; · stRun; exact hF _ _ h
        split; · stRun; exact hF _ _ h
        split; · stRun; exact hF _ _ h
        split <;> exact hF _ _ h
    · change 𝒟[((SM.corrR (cfgD0 onImage) q_corr).run s) >>= F] {true} ≤ 0
      unfold SM.corrR; stRun; split; · exact hF none s h
      exact hF _ _ (by unfold GameState.afterCorr GameState.leak; simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_cons] at h ⊢; exact Or.inr h)

theorem initState_patchGameState (rk0 ck0 : BV256)
    (k : Ratchet.RootKey × BV256 × BV256 × BV256) (b : Bool) :
    let sRef := SM.initState (schE0 P ℓ rk0 0).sendPart k b
    let spk := (KeyPair.generate P.C k.2.1).publicKey
    SM.initState (schE0 P ℓ rk0 ck0).sendPart k b = pgs ck0 sRef ∧
    GameInv P spk sRef := by
  intro sRef spk
  refine ⟨?_, ?_, ?_, rfl, rfl, by simp [sRef, SM.initState]⟩
  · dsimp only [sRef]
    unfold SM.initState SMSchemeR.sendPart libsignalSessionSchemeFromEpoch0Keys patchGameState
    dsimp only; congr 1; funext p
    cases p with
    | A =>
      dsimp only [patchAlice, Params.initA, initializeInitiatorSession]
      cases rootCreateChain P.C rk0 (KeyPair.generate P.C k.2.1).publicKey
          (KeyPair.generate P.C k.2.2.1).privateKey <;>
        simp [Bind.bind, Except.bind, Pure.pure, Except.pure, patchAlice, setAliceSpkKey,
          setHeadChainKey, SessionState.new, SessionState.addReceiverChain,
          SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains]
    | B => rfl
  · unfold AliceInv
    dsimp only [sRef, SM.initState, SMSchemeR.sendPart, libsignalSessionSchemeFromEpoch0Keys,
      Params.initA, initializeInitiatorSession]
    cases rootCreateChain P.C rk0 (KeyPair.generate P.C k.2.1).publicKey
        (KeyPair.generate P.C k.2.2.1).privateKey <;>
      simp [Bind.bind, Except.bind, Pure.pure, Except.pure, SessionState.new,
        SessionState.addReceiverChain, SessionState.setSenderChain,
        SessionState.setUnacknowledgedPreKeyMessage, maxReceiverChains, spk]
  · refine ⟨rfl, rfl, by simp [sRef, SM.initState, SMSchemeR.sendPart,
        libsignalSessionSchemeFromEpoch0Keys, Params.initB], fun _ => ⟨rfl, rfl, fun sc hsc => ?_⟩⟩
    dsimp only [sRef, SM.initState, SMSchemeR.sendPart, libsignalSessionSchemeFromEpoch0Keys,
      Params.initB, initializeRecipientSession, SessionState.new, SessionState.setSenderChain] at hsc
    injection hsc with hsc; subst hsc; rfl

theorem send_record_patchGameState (ck0 : BV256)
    (spk : PublicKey) (sRef s₁ : GS0) (qep : ℕ) (Q : Party) (m : Plain ℓ)
    (coins : PQC) (bad isChall : Bool) (hinv : GameInv P spk sRef)
    (hsend : noBobSendInEpoch0 sRef Q = true) (hep : sRef.epMgmt 3 qep Q bad = some s₁) :
    let out := (S0).send (s₁.st Q) m coins
    let rec' : Record (Plain ℓ) (Bytes) := ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, out.2⟩
    ((S0).send ((pgs ck0 s₁).st Q) m coins).2 = out.2 ∧
    (pgs ck0 s₁).record 3 Q
      ((S0).send ((pgs ck0 s₁).st Q) m coins).1
      ⟨⟨Q, (pgs ck0 s₁).epoch Q, (pgs ck0 s₁).idx Q + 1⟩, m,
        ((S0).send ((pgs ck0 s₁).st Q) m coins).2⟩ isChall =
      pgs ck0 (s₁.record 3 Q out.1 rec' isChall) ∧
    GameInv P spk (s₁.record 3 Q out.1 rec' isChall) := by
  intro out rec'
  obtain ⟨hep_pos, hB_ne, hst, htr, hma, hwin, hA_ep⟩ := epMgmt_epoch_pos sRef 3 qep Q bad s₁ hsend hep
  have htail : (s₁.record 3 Q out.1 rec' isChall).maxAcc .A 0 = 0 ∧
      (s₁.record 3 Q out.1 rec' isChall).win = false ∧
      ∀ r ∈ (s₁.record 3 Q out.1 rec' isChall).trans, 0 < r.pos.epoch := by
    refine ⟨hma ▸ hinv.2.2.1, hwin ▸ hinv.2.2.2.1, fun r hr => ?_⟩
    simp only [GameState.record, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hep_pos
    · rw [htr] at hr; exact hinv.2.2.2.2 r hr
  cases Q with
  | A =>
    have hsendA := send_patchAlice P ck0 spk (sRef.st .A) m.toList coins hinv.1
    have h1 : (S0).send ((pgs ck0 s₁).st .A) m coins =
        (patchAlice ck0 out.1, out.2) := by
      change P.send (patchAlice ck0 (s₁.st .A)) m.toList coins =
        (patchAlice ck0 (P.send (s₁.st .A) m.toList coins).1, (P.send (s₁.st .A) m.toList coins).2)
      rw [hst]; exact hsendA.1
    refine ⟨by rw [h1], by rw [h1]; exact patchGameState_record ck0 s₁ 3 .A out.1 rec' isChall, ?_, ?_, htail⟩
    · dsimp only [GameState.record]; rw [Function.update_self]
      change AliceInv P spk (P.send (s₁.st .A) m.toList coins).1; rw [hst]; exact hsendA.2
    · dsimp only [GameState.record]; rw [hA_ep rfl, Function.update_of_ne (by decide), hst]; exact hinv.2.1
  | B =>
    have hne_ep : (sRef.st .B).epoch ≠ 0 := fun h0 => (hB_ne rfl).1 (hinv.2.1.2.2.2 h0).1
    have hsendB := send_patchBob P ck0 (sRef.st .B) m.toList coins hne_ep
    have hpB := send_preserve_fields P (sRef.st .B) m.toList coins
    have h1 : (S0).send ((pgs ck0 s₁).st .B) m coins =
        (patchBob ck0 out.1, out.2) := by
      change P.send (patchBob ck0 (s₁.st .B)) m.toList coins =
        (patchBob ck0 (P.send (s₁.st .B) m.toList coins).1, (P.send (s₁.st .B) m.toList coins).2)
      rw [hst]; exact hsendB.1
    refine ⟨by rw [h1], by rw [h1]; exact patchGameState_record ck0 s₁ 3 .B out.1 rec' isChall, ?_, ?_, htail⟩
    · dsimp only [GameState.record]; rw [Function.update_of_ne (by decide), hst]; exact hinv.1
    · dsimp only [GameState.record]; rw [Function.update_self]
      change BobInv P (s₁.epoch .B) (P.send (s₁.st .B) m.toList coins).1; rw [hst]
      exact ⟨hpB.2.2.1.trans hinv.2.1.1, by rw [hpB.2.1, hpB.2.2.2.2]; exact hinv.2.1.2.1,
        by rw [hpB.2.1]; exact hinv.2.1.2.2.1, fun h0 => False.elim (hsendB.2 h0)⟩

theorem receive_patchGameState_of_not_spk (ck0 : BV256)
    (spk : PublicKey) (sRef : GS0) (Q : Party) (c : Bytes) (rc : BV256)
    (hinv : GameInv P spk sRef) (hnspk : isAliceSpkQuery P spk Q (sRef.st .A) c = false) :
    ((S0).receive ((pgs ck0 sRef).st Q) c rc =
    ((S0).receive (sRef.st Q) c rc).map fun x => (patchParty ck0 Q x.1, x.2.1, x.2.2.1, x.2.2.2)) ∧
    ∀ st' t' i' m', (S0).receive (sRef.st Q) c rc = some (st', t', i', m') →
    0 < t' ∧ (∀ pos : Pos, (Q = .A → 0 < pos.epoch) → GameInv P spk (sRef.accept Q st' pos)) := by
  have htr : ∀ st' pos r, r ∈ (sRef.accept Q st' pos).trans → 0 < r.pos.epoch := fun _ _ r hr => by
    simp only [GameState.accept, GameState.delete, List.mem_filter] at hr; exact hinv.2.2.2.2 r hr.1
  cases Q with
  | A =>
    have hA : P.receive (patchAlice ck0 (sRef.st .A)) c rc = (P.receive (sRef.st .A) c rc).map (fun x => (patchAlice ck0 x.1, x.2)) ∧
        ∀ g' t i m, P.receive (sRef.st .A) c rc = some (g', t, i, m) → AliceInv P spk g' ∧ 0 < t := by
      rcases hinv.1 with ⟨hparty, hrem, hloc, hlen, ⟨hno0, hpos⟩ | ⟨rest, epochsTail, hrc, hep, hpos⟩⟩
      · have hmain : ∀ g' t i m, P.receive (sRef.st .A) c rc = some (g', t, i, m) →
            0 ∉ g'.chainEpochs ∧ AliceInv P spk g' ∧ 0 < t := fun g' t i m hrecv => by
          obtain ⟨hp, hrem', hloc', hlen', hno0', hpos', ht_pos, _⟩ := receive_noZero_props P P.idB (sRef.st .A) c rc hrem hlen hpos g' t i m hrecv
          exact ⟨hno0', ⟨hp.trans hparty, hrem', hloc'.trans hloc, hlen', Or.inl ⟨hno0', hpos'⟩⟩, ht_pos⟩
        refine ⟨?_, fun g' t i m h => (hmain g' t i m h).2⟩
        rw [show patchAlice ck0 (sRef.st .A) = sRef.st .A by unfold patchAlice; simp [hno0]]
        cases h : P.receive (sRef.st .A) c rc with
        | none => rfl
        | some val => rcases val with ⟨g', t, i, m⟩; simp [patchAlice, (hmain g' t i m h).1]
      · refine AliceInv_receive_hasZero P ck0 spk (sRef.st .A) rest epochsTail c rc hparty hrem hloc hlen hrc hep hpos fun msg htry => ?_
        unfold isAliceSpkQuery at hnspk; simp [hep, htry] at hnspk; exact beq_eq_false_iff_ne.mpr hnspk
    refine ⟨by change (P.receive (patchAlice ck0 (sRef.st .A)) c rc).map _ = ((P.receive (sRef.st .A) c rc).map _).map _
               rw [hA.1]; cases P.receive (sRef.st .A) c rc <;> rfl, fun st' t' i' m' hrecv => ?_⟩
    simp only [libsignalSessionSchemeFromEpoch0Keys, Option.map_eq_some_iff] at hrecv
    rcases hrecv with ⟨⟨g', t₀, i₀, m_raw⟩, hrecv_raw, htuple⟩
    rcases Prod.mk.inj htuple with ⟨rfl, ht⟩; rcases Prod.mk.inj ht with ⟨rfl, _⟩
    obtain ⟨hinvA', ht_pos⟩ := hA.2 g' t₀ i₀ m_raw hrecv_raw
    refine ⟨ht_pos, fun pos hpos => ⟨?_, ?_, ?_, hinv.2.2.2.1, htr g' pos⟩⟩
    · dsimp only [GameState.accept, GameState.delete]; rw [Function.update_self]; exact hinvA'
    · dsimp only [GameState.accept, GameState.delete]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hinv.2.1
    · dsimp only [GameState.accept, GameState.delete]; simp only [show (0 : ℕ) ≠ pos.epoch by have := hpos rfl; omega, and_false, ↓reduceIte]; exact hinv.2.2.1
  | B =>
    have hB : P.receive (patchBob ck0 (sRef.st .B)) c rc = P.receive (sRef.st .B) c rc ∧
        ∀ g' t i m, P.receive (sRef.st .B) c rc = some (g', t, i, m) →
          (∀ s_ep', BobInv P s_ep' g') ∧ 0 < t ∧ patchBob ck0 g' = g' := by
      have hmain : ∀ g' t i m, P.receive (sRef.st .B) c rc = some (g', t, i, m) →
          (∀ s_ep', BobInv P s_ep' g') ∧ 0 < t ∧ g'.epoch ≠ 0 := fun g' t i m hrecv => by
        obtain ⟨_, hrem', _, hlen', _, hpos', ht_pos, hep_cases⟩ :=
          receive_noZero_props P P.idA (sRef.st .B) c rc hinv.2.1.1 hinv.2.1.2.1 hinv.2.1.2.2.1 g' t i m hrecv
        have hep' : g'.epoch ≠ 0 := by
          rcases hep_cases with ⟨heq, hne⟩ | heq
          · exact fun h0 => hne (hinv.2.1.2.2.2 (heq.symm.trans h0)).2.1
          · omega
        exact ⟨fun _ => ⟨hrem', hlen', hpos', fun h0 => False.elim (hep' h0)⟩, ht_pos, hep'⟩
      refine ⟨?_, fun g' t i m h => ⟨(hmain g' t i m h).1, (hmain g' t i m h).2.1, by unfold patchBob; simp [(hmain g' t i m h).2.2]⟩⟩
      by_cases hep : (sRef.st .B).epoch = 0
      · unfold patchBob; simp only [hep, ↓reduceIte]; exact receive_setBobSenderKey_eq P ck0 (sRef.st .B) c rc (hinv.2.1.2.2.2 hep).2.1 (hinv.2.1.2.2.2 hep).2.2
      · unfold patchBob; simp only [hep, ↓reduceIte]
    refine ⟨?_, fun st' t' i' m' hrecv => ?_⟩
    · change (P.receive (patchBob ck0 (sRef.st .B)) c rc).map _ = ((P.receive (sRef.st .B) c rc).map _).map _
      rw [hB.1]; cases hrecv : P.receive (sRef.st .B) c rc with | none => rfl | some val => rcases val with ⟨g', t', i', m_raw⟩; simp only [Option.map_some, patchParty, (hB.2 g' t' i' m_raw hrecv).2.2]
    · simp only [libsignalSessionSchemeFromEpoch0Keys, Option.map_eq_some_iff] at hrecv
      rcases hrecv with ⟨⟨g', t₀, i₀, m_raw⟩, hrecv_raw, htuple⟩
      rcases Prod.mk.inj htuple with ⟨rfl, ht⟩; rcases Prod.mk.inj ht with ⟨rfl, _⟩
      obtain ⟨hinvB', ht_pos, _⟩ := hB.2 g' t₀ i₀ m_raw hrecv_raw
      refine ⟨ht_pos, fun pos _ => ⟨?_, ?_, ?_, hinv.2.2.2.1, htr g' pos⟩⟩
      · dsimp only [GameState.accept, GameState.delete]; rw [Function.update_of_ne (by decide)]; exact hinv.1
      · dsimp only [GameState.accept, GameState.delete]; rw [Function.update_self]; exact hinvB' _
      · dsimp only [GameState.accept, GameState.delete]; simp only [show Party.A ≠ Party.B by decide, false_and, ↓reduceIte]; exact hinv.2.2.1

theorem receive_patchGameState_of_spk_test_false (ck0 : BV256)
    (spk : PublicKey) (sRef : GS0) (Q : Party) (c : Bytes) (rc : BV256)
    (hinv : GameInv P spk sRef) (hspk : isAliceSpkQuery P spk Q (sRef.st .A) c = true)
    (htest : testSpk P (sRef.st .A).session.pqRatchetState c ck0 = false) :
    Q = .A ∧ (S0).receive ((pgs ck0 sRef).st Q) c rc = none := by
  unfold isAliceSpkQuery at hspk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hspk
  rcases hspk with ⟨⟨rfl, h0_in⟩, hmsg⟩
  refine ⟨rfl, ?_⟩
  cases htry : SignalMessage.tryFrom P.codec c with
  | error _ => rw [htry] at hmsg; cases hmsg
  | ok msg =>
    rw [htry] at hmsg; simp only [beq_iff_eq] at hmsg
    rcases hinv.1 with ⟨_, hrem, hloc, _, ⟨h0_notin, _⟩ | ⟨rest, epochsTail, hcs, _, _⟩⟩
    · exact False.elim (h0_notin h0_in)
    · change (P.receive (patchAlice ck0 (sRef.st .A)) c rc).map _ = none
      rw [show patchAlice ck0 (sRef.st .A) = setAliceSpkKey ck0 (sRef.st .A) by unfold patchAlice; simp [h0_in]]
      cases hrecv : P.receive (setAliceSpkKey ck0 (sRef.st .A)) c rc with
      | none => rfl
      | some _ =>
        have htrue := receive_alice_spk_implies_testSpk P ck0 (sRef.st .A) spk rest c rc msg
          hrem hloc hcs htry hmsg.symm (by simp [hrecv])
        rw [htrue] at htest; cases htest

theorem send_ct_length_lt (hrt : RoundTrip.RtHyp P ℓ) (g : GhostState PQ) (m : Plain ℓ) (r : PQC) :
    ((S0).send g m r).2.length < 2 ^ 32 :=
  hrt.send_length_lt g m.toList (by simp) r

private theorem d0Oracle_send_core
    (qep : ℕ) (spk : PublicKey) (sRef : GS0) (hinv : GameInv P spk sRef) (hts : TransShort sRef)
    (hrt : RoundTrip.RtHyp P ℓ) (Q : Party) (r : Option PQC) (isChall : Bool)
    (pick : GS0 → Option (Plain ℓ))
    (B : ℝ≥0∞) (F : Option Bytes → GS0 → ProbComp Bool)
    (hF : AllInv P spk F B)
    (step : BV256 → StateT (GS0) ProbComp (Option Bytes))
    (hstep : ∀ ck0, (step ck0).run (pgs ck0 sRef) =
      if !noBobSendInEpoch0 sRef Q then pure (none, pgs ck0 sRef)
      else if sRef.win then pure (none, pgs ck0 sRef)
      else SM.samIfNec r >>= fun cb =>
        match sRef.epMgmt 3 qep Q cb.2 with
        | none => pure (none, pgs ck0 sRef)
        | some s₁ =>
          match pick s₁ with
          | none => pure (none, pgs ck0 sRef)
          | some m =>
            let out := (S0).send ((pgs ck0 s₁).st Q) m cb.1
            pure (some out.2, (pgs ck0 s₁).record 3 Q out.1
              ⟨⟨Q, (pgs ck0 s₁).epoch Q, (pgs ck0 s₁).idx Q + 1⟩, m, out.2⟩ isChall)) :
    𝒟[unif256 >>= fun ck0 =>
      ((step ck0).run (pgs ck0 sRef)) >>= fun us => F us.1 us.2] {true} ≤ B := by
  simp only [hstep]
  by_cases hs : (!noBobSendInEpoch0 sRef Q) = true
  · simp only [hs, ↓reduceIte, pure_bind]; exact hF none sRef hinv hts
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]
    have hsend : noBobSendInEpoch0 sRef Q = true := by simpa using hs
    by_cases hw : sRef.win = true
    · simp only [hw, ↓reduceIte, pure_bind]; exact hF none sRef hinv hts
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, bind_assoc]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BV256) (SM.samIfNec r)]
      refine evalDist_bind_le_const (SM.samIfNec r) _ B fun cb => ?_
      cases hep : sRef.epMgmt 3 qep Q cb.2 with
      | none => simp only [pure_bind]; exact hF none sRef hinv hts
      | some s₁ =>
        dsimp only
        cases hpick : pick s₁ with
        | none => dsimp only; simp only [pure_bind]; exact hF none sRef hinv hts
        | some m =>
          dsimp only; simp only [pure_bind]
          obtain ⟨_, _, h3⟩ := send_record_patchGameState P ℓ 0 spk sRef s₁ qep Q m cb.1 cb.2 isChall hinv hsend hep
          refine le_trans (le_of_eq ?_)
            (hF (some ((S0).send (s₁.st Q) m cb.1).2) _ h3
              (transShort_record (transShort_epMgmt hep hts) 3 Q _ _ _ (send_ct_length_lt P ℓ hrt _ _ _)))
          congr 1; congr 1; congr 1; funext ck0
          obtain ⟨hc1, hc2, _⟩ := send_record_patchGameState P ℓ ck0 spk sRef s₁ qep Q m cb.1 cb.2 isChall hinv hsend hep
          rw [hc2, hc1]

theorem d0Oracle_corr_le (onImage : Bytes → Bool)
    (spk : PublicKey) (sRef : GS0) (hinv : GameInv P spk sRef) (hts : TransShort sRef) (Q : Party)
    (B : ℝ≥0∞) (F : Option (GhostState PQ) → GS0 → ProbComp Bool)
    (hF : AllInv P spk F B)
    (hF_corrs : ∀ u s', s'.corrs.contains (.B, 0) = true → 𝒟[F u s'] {true} ≤ 0) :
    𝒟[unif256 >>= fun ck0 =>
    ((SM.corrR (cfgD0 onImage) Q).run (pgs ck0 sRef)) >>= fun us => F us.1 us.2] {true} ≤ B := by
  unfold SM.corrR
  have hguard : ∀ ck0,
      ((pgs ck0 sRef).win || !(pgs ck0 sRef).corrAllowed Q ||
        ((cfgD0P PQ ℓ onImage).r1 && inWindow (pgs ck0 sRef) Q) ||
        !(cfgD0P PQ ℓ onImage).corrOK (pgs ck0 sRef) Q) =
      (sRef.win || !sRef.corrAllowed Q ||
        ((cfgD0P PQ ℓ onImage).r1 && inWindow sRef Q) ||
        !(cfgD0P PQ ℓ onImage).corrOK sRef Q) := fun ck0 => by
    unfold configEpoch0Distinguisher patchGameState GameState.corrAllowed inWindow noAliceCorrWhileAliceBelowEpoch10
    dsimp only; rw [patchAlice_chainEpochs]
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hguard]
  by_cases hg : (sRef.win || !sRef.corrAllowed Q ||
      ((cfgD0P PQ ℓ onImage).r1 && inWindow sRef Q) ||
      !(cfgD0P PQ ℓ onImage).corrOK sRef Q) = true
  · simp only [hg, ↓reduceIte, StateT.run_pure, pure_bind]; exact hF none sRef hinv hts
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
    have hafter : ∀ ck0, (pgs ck0 sRef).afterCorr Q = pgs ck0 (sRef.afterCorr Q) := fun _ => rfl
    simp only [hafter]
    cases Q with
    | A =>
      have hcorrOK : (cfgD0P PQ ℓ onImage).corrOK sRef .A = true := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg; exact hg.2
      have h0_notin : 0 ∉ (sRef.st .A).chainEpochs := by
        unfold configEpoch0Distinguisher noAliceCorrWhileAliceBelowEpoch10 at hcorrOK
        simp only [Bool.and_eq_true, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not] at hcorrOK; exact hcorrOK.2
      have hstA : ∀ ck0, (pgs ck0 sRef).st .A = sRef.st .A := fun ck0 => by
        unfold patchGameState patchAlice; simp [h0_notin]
      simp only [hstA]
      exact hF (some (sRef.st .A)) (sRef.afterCorr .A) hinv (transShort_afterCorr hts .A)
    | B =>
      by_cases heb : sRef.epoch .B = 0
      · refine (evalDist_bind_le_const ($ᵗ BV256) _ 0 fun ck0 =>
          hF_corrs _ _ (by unfold GameState.afterCorr GameState.leak patchGameState; simp [heb])).trans (zero_le : 0 ≤ B)
      · have hne : (sRef.st .B).epoch ≠ 0 := fun h0 => heb (hinv.2.1.2.2.2 h0).1
        have hstB : ∀ ck0, (pgs ck0 sRef).st .B = sRef.st .B := fun ck0 => by
          unfold patchGameState patchBob; simp [hne]
        simp only [hstB]
        exact hF (some (sRef.st .B)) (sRef.afterCorr .B) hinv (transShort_afterCorr hts .B)

private theorem d0Oracle_recv_core (spk : PublicKey)
    (sRef : GS0) (hinv : GameInv P spk sRef) (hts : TransShort sRef) (Q : Party) (c : Bytes) (B : ℝ≥0∞)
    (body : BV256 → BV256 → ProbComp Bool) (F : Option (RecvResult (Plain ℓ)) → GS0 → ProbComp Bool)
    (hF : AllInv P spk F B)
    (hc32 : isAliceSpkQuery P spk Q (sRef.st .A) c = true → c.length < 2 ^ 32)
    (hnone : ∀ ck0 rc, (S0).receive ((pgs ck0 sRef).st Q) c rc = none →
    body ck0 rc = F (some .rejected) (pgs ck0 sRef)) (hsome : ∀ rc st' t' i' m',
    (S0).receive (sRef.st Q) c rc = some (st', t', i', m') → (∀ ck0, (S0).receive
    ((pgs ck0 sRef).st Q) c rc = some (patchParty ck0 Q st', t', i', m')) → 0 < t' →
    (∀ pos : Pos, (Q = .A → 0 < pos.epoch) → GameInv P spk (sRef.accept Q st' pos)) →
    𝒟[unif256 >>= fun ck0 => body ck0 rc] {true} ≤ eps0IdealUnit P.C.F + B) : 𝒟[unif256 >>= fun ck0 =>
    unif256 >>= body ck0] {true} ≤ eps0IdealUnit P.C.F + B := by
  by_cases hspk : isAliceSpkQuery P spk Q (sRef.st .A) c = true
  · refine (evalDist_sample_split (testSpk P (sRef.st .A).session.pqRatchetState c)
      _ (fun ck0 => F (some .rejected) (pgs ck0 sRef)) fun ck0 htest => ?_).trans
      (add_le_add (testSpk_le_unit P (sRef.st .A).session.pqRatchetState c (hc32 hspk))
        (hF (some .rejected) sRef hinv hts))
    have hfun : body ck0 = fun _ => F (some .rejected) (pgs ck0 sRef) := funext fun rc =>
      hnone ck0 rc (receive_patchGameState_of_spk_test_false P ℓ ck0 spk sRef Q c rc hinv hspk htest).2
    rw [hfun, OracleComp.evalDist_bind_const ($ᵗ BV256)]
  · have hnspk := Bool.eq_false_iff.mpr hspk
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BV256) ($ᵗ BV256)]
    refine evalDist_bind_le_const ($ᵗ BV256) _ (eps0IdealUnit P.C.F + B) fun rc => ?_
    cases hrecv : (S0).receive (sRef.st Q) c rc with
    | none =>
      have heq : (fun ck0 => body ck0 rc) = fun ck0 => F (some .rejected) (pgs ck0 sRef) :=
        funext fun ck0 => hnone ck0 rc (by rw [(receive_patchGameState_of_not_spk P ℓ ck0 spk sRef Q c rc hinv hnspk).1, hrecv]; rfl)
      rw [heq]; exact (hF (some .rejected) sRef hinv hts).trans le_add_self
    | some val =>
      rcases val with ⟨st', t', i', m'⟩
      obtain ⟨ht_pos, hinv_acc⟩ :=
        (receive_patchGameState_of_not_spk P ℓ 0 spk sRef Q c rc hinv hnspk).2 st' t' i' m' hrecv
      exact hsome rc st' t' i' m' hrecv
        (fun ck0 => by rw [(receive_patchGameState_of_not_spk P ℓ ck0 spk sRef Q c rc hinv hnspk).1, hrecv]; rfl)
        ht_pos hinv_acc

theorem d0Oracle_inject_le (onImage : Bytes → Bool)
    (honImg : ∀ c msg, onImage c = true → SignalMessage.tryFrom P.codec c = .ok msg → c.length < 2 ^ 32)
    (qep : ℕ) (spk : PublicKey) (sRef : GS0) (hinv : GameInv P spk sRef) (hts : TransShort sRef)
    (Q : Party) (c : Bytes) (B : ℝ≥0∞) (F : Option (RecvResult (Plain ℓ)) → GS0 → ProbComp Bool)
    (hF : AllInv P spk F B) : 𝒟[unif256 >>= fun ck0 =>
    ((SM.injectR (S0) 3 qep (cfgD0 onImage) (Q, c)).run
    (pgs ck0 sRef)) >>= fun us => F us.1 us.2] {true} ≤ eps0IdealUnit P.C.F + B := by
  unfold SM.injectR
  have hguard : ∀ ck0,
      ((pgs ck0 sRef).win || ((pgs ck0 sRef).inTransit Q.other c).isSome ||
        !(pgs ck0 sRef).safeInj 3 || !(cfgD0P PQ ℓ onImage).injOK c) =
      (sRef.win || (sRef.inTransit Q.other c).isSome ||
        !sRef.safeInj 3 || !(cfgD0P PQ ℓ onImage).injOK c) := fun _ => rfl
  have htriv : ∀ ck0 pos, (pgs ck0 sRef).trivial 3 pos = sRef.trivial 3 pos := fun _ _ => rfl
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hguard, htriv]
  by_cases hg : (sRef.win || (sRef.inTransit Q.other c).isSome ||
      !sRef.safeInj 3 || !(cfgD0P PQ ℓ onImage).injOK c) = true
  · simp only [hg, ↓reduceIte, StateT.run_pure, pure_bind]
    exact (hF none sRef hinv hts).trans le_add_self
  · simp only [hg, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
      monadLift_self, bind_assoc, pure_bind]
    refine d0Oracle_recv_core P ℓ spk sRef hinv hts Q c B _ F hF (fun hspk => ?_)
      (fun ck0 rc hnone => by simp only [hnone, StateT.run_pure, pure_bind])
      (fun rc st' t' i' m' _ hsome ht_pos hinv_acc => ?_)
    · cases htry : SignalMessage.tryFrom P.codec c with
      | error _ => unfold isAliceSpkQuery at hspk; rw [htry] at hspk; simp at hspk
      | ok msg =>
        refine honImg c msg ?_ htry
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg; exact hg.2
    · simp only [hsome]
      by_cases hcap : qep + 1 < t'
      · simp only [hcap, ↓reduceIte, StateT.run_pure, pure_bind]
        exact (hF (some .rejected) sRef hinv hts).trans le_add_self
      · simp only [hcap, ↓reduceIte]
        by_cases htr : sRef.trivial 3 ⟨Q.other, t', i'⟩ = true
        · simp only [htr, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure,
            pure_bind, patchGameState_accept]
          exact (hF _ (sRef.accept Q st' ⟨Q.other, t', i'⟩) (hinv_acc _ (fun _ => ht_pos))
            (transShort_accept hts Q st' ⟨Q.other, t', i'⟩)).trans le_add_self
        · have hinj0 : (cfgD0P PQ ℓ onImage).base.injectFull t' = false := by
            change (t' == 0) = false; simp [Nat.ne_of_gt ht_pos]
          simp only [htr, Bool.false_eq_true, ↓reduceIte, hinj0, StateT.run_pure, pure_bind]
          exact (hF (some .rejected) sRef hinv hts).trans le_add_self

private theorem evalDist_d0Exp_le
    (onImage : Bytes → Bool) (qep : ℕ) (spk : PublicKey) (hrt : RoundTrip.RtHyp P ℓ)
    (honImg : ∀ c msg, onImage c = true → SignalMessage.tryFrom P.codec c = .ok msg → c.length < 2 ^ 32)
    {p : (unifSpec + SPec).Domain → Prop} [DecidablePred p]
    (hp_inl : ∀ t, ¬ p (.inl t)) (hp_inr : ∀ t, p (.inr t))
    (oa : SAdv α) {rem : ℕ} (hq : oa.IsQueryBoundP p rem)
    (sRef : GS0) (hinv : GameInv P spk sRef) (hts : TransShort sRef) :
    𝒟[unif256 >>= fun ck0 => do
      let (_, s') ← (simulateQ (d0Impl P ℓ onImage qep) oa).run (pgs ck0 sRef)
      pure (winPred s')] {true} ≤ (rem : ℕ) * eps0IdealUnit P.C.F := by
  induction oa using OracleComp.inductionOn generalizing rem sRef with
  | pure a =>
    have hw : ∀ ck0, winPred (pgs ck0 sRef) = false := fun ck0 => by
      unfold winPred patchGameState; simp [hinv.2.2.1, hinv.2.2.2.1]
    simp [hw]
  | query_bind t r ih =>
    rw [OracleComp.isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_eq, map_eq_bind_pure_comp, Function.comp_apply, pure_bind, StateT.run_bind, bind_assoc]
    rcases t with q_u | q_sm
    · have hq' : ∀ u, (r u).IsQueryBoundP p rem := fun u => by simpa [hp_inl q_u] using hq.2 u
      change 𝒟[unif256 >>= fun ck0 =>
        ((query (spec := unifSpec) q_u : ProbComp _) >>= fun u => pure (u, pgs ck0 sRef)) >>= _] {true} ≤ _
      simp only [bind_assoc, pure_bind]
      rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BV256) (query q_u)]
      exact evalDist_bind_le_const (query q_u) _ _ fun u => ih u (hq' u) sRef hinv hts
    · have hpos : 0 < rem := hq.1.resolve_left (not_not.mpr (hp_inr q_sm))
      have hq' : ∀ u, (r u).IsQueryBoundP p (rem - 1) := fun u => by simpa [hp_inr q_sm] using hq.2 u
      have hrem_eq : eps0IdealUnit P.C.F + (rem - 1 : ℕ) * eps0IdealUnit P.C.F = (rem : ℕ) * eps0IdealUnit P.C.F := by
        have h1 : (rem : ℝ≥0∞) = (1 : ℕ) + (rem - 1 : ℕ) := by norm_cast; omega
        rw [h1, add_mul, Nat.cast_one, one_mul]
      let F := fun u (s' : GS0) => do
        let (_, s'') ← (simulateQ (d0Impl P ℓ onImage qep) (r u)).run s'
        pure (winPred s'')
      have hF : ∀ u sRef', GameInv P spk sRef' → TransShort sRef' →
          𝒟[unif256 >>= fun ck0 => F u (pgs ck0 sRef')] {true} ≤ (rem - 1 : ℕ) * eps0IdealUnit P.C.F :=
        fun u sRef' hinv' hts' => ih u (hq' u) sRef' hinv' hts'
      rcases q_sm with (((⟨Q, m, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | q_corr
      · refine (d0Oracle_send_core P ℓ qep spk sRef hinv hts hrt Q rc false (fun _ => some m) _ F hF
          (fun _ => SM.transmitR (S0) 3 qep (cfgD0 onImage) (Q, m, rc)) fun ck0 => ?_).trans (le_add_self.trans_eq hrem_eq)
        unfold SM.transmitR SM.transmitImpl
        have h1 : (cfgD0 onImage).sendOK (pgs ck0 sRef) Q = noBobSendInEpoch0 sRef Q := rfl
        have h2 : (pgs ck0 sRef).win = sRef.win := rfl
        simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h1]; split; · rfl
        simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h2]; split; · rfl
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          pure_bind, bind_assoc, patchGameState_epMgmt]
        congr 1; funext cb; cases sRef.epMgmt 3 qep Q cb.2 <;> rfl
      · refine (d0Oracle_send_core P ℓ qep spk sRef hinv hts hrt Q rc true
          (fun s₁ => if !s₁.safeCh 3 Q || !(cfgD0P PQ ℓ onImage).base.challAllowedIn (s₁.epoch Q) then none
            else some (((cfgD0P PQ ℓ onImage).base.challMsg (s₁.epoch Q)).getD (if sRef.b then m₁ else m₀))) _ F hF
          (fun _ => SM.challR (S0) 3 qep (cfgD0 onImage) (Q, m₀, m₁, rc)) fun ck0 => ?_).trans (le_add_self.trans_eq hrem_eq)
        unfold SM.challR SM.challImpl
        have h1 : (cfgD0 onImage).sendOK (pgs ck0 sRef) Q = noBobSendInEpoch0 sRef Q := rfl
        have h2 : (pgs ck0 sRef).win = sRef.win := rfl
        have h3 : (pgs ck0 sRef).b = sRef.b := rfl
        simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h1]; split; · rfl
        simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, h2, h3]; split; · rfl
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, StateT.run_pure,
          pure_bind, bind_assoc, patchGameState_epMgmt]
        congr 1; funext cb
        cases sRef.epMgmt 3 qep Q cb.2 with
        | none => rfl
        | some s₁ =>
          dsimp only [Option.map]
          have hs : (pgs ck0 s₁).safeCh 3 Q = s₁.safeCh 3 Q := rfl
          have he : (pgs ck0 s₁).epoch Q = s₁.epoch Q := rfl
          simp only [hs, he]; split <;> rfl
      · refine le_trans ?_ hrem_eq.le
        change 𝒟[unif256 >>= fun ck0 => ((SM.deliverR (S0) (cfgD0 onImage) (Q, c)).run (pgs ck0 sRef)) >>= fun us => F us.1 us.2] {true} ≤ _
        unfold SM.deliverR
        have hwin : ∀ ck0, (pgs ck0 sRef).win = sRef.win := fun _ => rfl
        have htr : ∀ ck0, (pgs ck0 sRef).inTransit Q.other c = sRef.inTransit Q.other c := fun _ => rfl
        have hch : ∀ ck0, (pgs ck0 sRef).chall = sRef.chall := fun _ => rfl
        have hmust : ∀ ck0 r, ((cfgD0P PQ ℓ onImage).base.deliverWin && (cfgD0P PQ ℓ onImage).must (pgs ck0 sRef) Q r) = false := fun _ _ => rfl
        simp only [StateT.run_bind, StateT.run_get, pure_bind, hwin, htr, hch, hmust, Bool.false_and]
        by_cases hw : sRef.win = true
        · simp only [hw, ↓reduceIte, StateT.run_pure, pure_bind]; exact (hF none sRef hinv hts).trans le_add_self
        · simp only [hw, Bool.false_eq_true, ↓reduceIte]
          cases h_in : sRef.inTransit Q.other c with
          | none => stRun; exact (hF none sRef hinv hts).trans le_add_self
          | some rec0 =>
            have hr_pos : 0 < rec0.pos.epoch := by unfold GameState.inTransit at h_in; exact hinv.2.2.2.2 rec0 (List.mem_of_find?_eq_some h_in)
            stLift
            exact d0Oracle_recv_core P ℓ spk sRef hinv hts Q c _ _ F hF
              (fun _ => ct_length_lt_of_inTransit hts Q.other c rec0 h_in)
              (fun ck0 rc hnone => by simp only [hnone, ↓reduceIte, StateT.run_pure, pure_bind])
              (fun rc st' t' i' m' _ hsome _ hinv_acc => by
                simp only [hsome, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, patchGameState_accept]
                exact (hF _ (sRef.accept Q st' rec0.pos) (hinv_acc rec0.pos (fun _ => hr_pos)) (transShort_accept hts Q st' rec0.pos)).trans le_add_self)
      · exact (d0Oracle_inject_le P ℓ onImage honImg qep spk sRef hinv hts Q c _ F hF).trans_eq hrem_eq
      · refine (d0Oracle_corr_le P ℓ onImage spk sRef hinv hts q_corr _ F hF fun u s' hs' => ?_).trans (le_add_self.trans_eq hrem_eq)
        dsimp only [F]; generalize r u = oa'
        induction oa' using OracleComp.inductionOn generalizing s' with
        | pure a =>
          have hw : winPred s' = false := by unfold winPred; simp only [hs', Bool.not_true, Bool.and_false]
          simp [hw]
        | query_bind t' r' ih' =>
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            id_eq, map_eq_bind_pure_comp, Function.comp_apply, pure_bind, StateT.run_bind, bind_assoc]
          exact d0Oracle_preserves_corrs P ℓ onImage qep t' s' hs' _ fun u' s'' hs'' => ih' u' s'' hs''

section Eps0Main
variable (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (hX : X25519RealizesDh P.C Dh encPt encT)
  (hdec : ∀ T, decT (encT T) = some T) (hinj : Function.Injective encT)
  (hdum : ∀ T, encT T ≠ dummyKey) (hrt : RoundTrip.RtHyp P ℓ)
include hX hdec hinj hdum hrt

set_option linter.unusedVariables false in
/-- Bounds the ideal `epoch0Distinguisher` win probability for a `q`-query adversary by `q * eps0IdealUnit P.C.F`. -/
theorem eps0_ideal_le (qep q : ℕ) (A : LibAdv PQ PQC ℓ) (hq : SM.MakesAtMostQueries A q) :
    𝒟[PRGScheme.prgIdealExperiment (epoch0Distinguisher P ℓ (ratchetKeyAdmissible P.codec decT encT) qep A)] {true} ≤
    q * eps0IdealUnit P.C.F := by
  let onImage := ratchetKeyAdmissible P.codec decT encT
  unfold PRGScheme.prgIdealExperiment epoch0Distinguisher SM.runR
  rw [sample_prod_bind]
  refine evalDist_bind_le_const ($ᵗ Ratchet.RootKey) _ _ fun rk0 => ?_
  have himpl : ∀ ck0,
      (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (GS0) ProbComp) +
        SM.oracleImplR (schE0 P ℓ rk0 ck0) 3 qep (cfgD0 onImage) =
        d0Impl P ℓ onImage qep := fun _ => by
    unfold d0Impl SM.oracleImplR SM.transmitR SM.challR SM.deliverR SM.injectR SM.corrR
      SM.transmitImpl SM.challImpl SMSchemeR.sendPart libsignalSessionSchemeFromEpoch0Keys
    rfl
  simp only [bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BV256) ($ᵗ Bool)]
  refine evalDist_bind_le_const ($ᵗ Bool) _ _ fun b => ?_
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BV256)
    ($ᵗ (Ratchet.RootKey × BV256 × BV256 × BV256))]
  refine evalDist_bind_le_const ($ᵗ (Ratchet.RootKey × BV256 × BV256 × BV256)) _ _ fun k => ?_
  refine le_trans (le_of_eq ?_)
    (evalDist_d0Exp_le P ℓ onImage qep (KeyPair.generate P.C k.2.1).publicKey hrt
      (fun c msg h1 h2 => ratchetKeyAdmissible_length_lt_of_tryFrom P.codec decT encT c msg h1 h2)
      (fun _ => by rintro ⟨⟩) (fun _ => rfl) A hq
      (SM.initState (schE0 P ℓ rk0 0).sendPart k b)
      (initState_patchGameState P ℓ rk0 0 k b).2 (fun r hr => by simp [SM.initState] at hr))
  refine congrArg (fun m : ProbComp Bool => 𝒟[m] {true})
    (congrArg (Bind.bind ($ᵗ BV256)) (funext fun ck0 => ?_))
  rw [himpl ck0, (initState_patchGameState P ℓ rk0 ck0 k b).1]; rfl

/-- Bounds the probability of `eps0Event` in `libsignalSessionScheme` by `LibsignalSim.epoch0Term`. -/
theorem eps0Event_le_eps0
    (lam : Pt) (qep q : ℕ) (A : LibAdv PQ PQC ℓ) (hq : SM.MakesAtMostQueries A q) :
    𝒟[eps0Event P ℓ encPt lam (ratchetKeyAdmissible P.codec decT encT) qep A] {true} ≤
    LibsignalSim.epoch0Term P ℓ encPt lam (ratchetKeyAdmissible P.codec decT encT) qep q A := by
  refine (eps0Event_le_prgAdv_add_ideal P ℓ encPt lam (ratchetKeyAdmissible P.codec decT encT) qep A).trans ?_
  unfold LibsignalSim.epoch0Term; gcongr
  exact eps0_ideal_le P ℓ Dh encPt encT decT hX hdec hinj hdum hrt qep q A hq

end Eps0Main
end D0

end CryptoGames.LibsignalSM.Proofs.Refinement
