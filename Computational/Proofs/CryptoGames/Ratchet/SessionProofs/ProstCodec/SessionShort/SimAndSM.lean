/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.QueryBounds -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RestrictedReds -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip -- proof-setup: allow-public-import

/-!
# Short-message and short-wire invariants for `simRun`, `challSim`, and `privRedB`

**Checked by Lean.**

Proves that `LibsignalSim.simRun` emits only short public parts under `LengthsOk` and satisfies
`GuardedSMShort`, and that `challSim` and `privRedB` preserve both invariants.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM

set_option linter.unusedSectionVars false

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD LibsignalSim QueryBounds RestrictedReds

section Defs

variable {St Msg Coins C : Type}

@[expose] def badSendMsg (ok : Msg → Bool) : (unifSpec + SM.spec St Msg Coins C).Domain → Bool
  | .inr (.inl (.inl (.inl (.inl ⟨_, m, _⟩)))) => !ok m
  | .inr (.inl (.inl (.inl (.inr ⟨_, m₀, m₁, _⟩)))) => !ok m₀ || !ok m₁
  | _ => false

@[expose] def SendMsgsOk (ok : Msg → Bool) (A : SM.Adversary St Msg Coins C) : Prop :=
  A.IsQueryBoundP (fun t => badSendMsg (St := St) (Coins := Coins) (C := C) ok t = true) 0

@[expose] def smRespShort {St Msg Coins T : Type} :
    (t : (unifSpec + SM.spec St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32))).Domain) →
      (unifSpec + SM.spec St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32))).Range t →
      Prop
  | .inr (.inl (.inl (.inl (.inl _)))), r =>
      ∀ c : Header T × (ℕ × LibsignalCiphertextWithSalt32), r = some c → c.2.2.1.1.length + 8 < 2 ^ 32
  | .inr (.inl (.inl (.inl (.inr _)))), r =>
      ∀ c : Header T × (ℕ × LibsignalCiphertextWithSalt32), r = some c → c.2.2.1.1.length + 8 < 2 ^ 32
  | _, _ => True

@[expose] def smRecvLong {St Msg Coins T : Type} :
    (unifSpec + SM.spec St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32))).Domain → Prop
  | .inr (.inl (.inl (.inr ⟨_, c⟩))) => ¬ c.2.2.1.1.length < 2 ^ 32
  | .inr (.inl (.inr ⟨_, c⟩)) => ¬ c.2.2.1.1.length < 2 ^ 32
  | _ => False

instance instDecidablePredSmRecvLong {St Msg Coins T : Type} :
    DecidablePred (smRecvLong (St := St) (Msg := Msg) (Coins := Coins) (T := T))
  | .inr (.inl (.inl (.inr ⟨_, c⟩))) => inferInstanceAs (Decidable (¬ c.2.2.1.1.length < 2 ^ 32))
  | .inr (.inl (.inr ⟨_, c⟩)) => inferInstanceAs (Decidable (¬ c.2.2.1.1.length < 2 ^ 32))
  | .inl _ => isFalse not_false
  | .inr (.inl (.inl (.inl (.inl _)))) => isFalse not_false
  | .inr (.inl (.inl (.inl (.inr _)))) => isFalse not_false
  | .inr (.inr _) => isFalse not_false

/-- Under `smRespShort`, `A` never queries `deliver` or `inject` on a serialized wire of length
`≥ 2 ^ 32`. -/
@[expose] def GuardedSMShort {St Msg Coins T : Type}
    (A : SM.Adversary St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32))) : Prop :=
  GuardedSafe.GuardedSafePost smRespShort smRecvLong (fun _ => True) A

end Defs

/-! ## Short public parts in `simRun` -/

section Sim

variable {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
  {ℓ : ℕ}

abbrev QShort (Pt : Type) (ℓ : ℕ) : (FSpec Pt ℓ).Domain → Prop :=
  fun t => badSendMsg (St := Fig8St Pt) (Coins := BitVec 256) (C := Fig8C Pt)
    (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) t = true

theorem hQu_QShort : ∀ u : ℕ, ¬ QShort Pt ℓ (.inl u) := fun _ h => nomatch h

theorem shortB_mkPub {P : Params PQ PQC} (hL : LengthsOk P ℓ)
    (s : SimState PQ Pt ℓ) (R : Party) (rq : PQC) (pn : BitVec 32)
    {pq' : PQ} {pub : LibsignalMsgPublicPart}
    (hmk : mkPub (P := P) s R rq pn = some (pq', pub)) :
    pub.shortB = true := by
  unfold mkPub at hmk
  rcases Option.mem_map.mp hmk with ⟨⟨st', salt, msg⟩, hsend, hpair⟩
  obtain ⟨_, rfl⟩ := Prod.mk.inj hpair
  have hmsg : msg.length < 2 ^ 29 := hL.2.1 (s.pq R) rq st' salt msg hsend
  have haddr : (if R == Party.A && s.unackA then P.addrAB else none).all
      (fun a => decide (a.length < 2 ^ 29)) = true := by
    split
    · cases hAB : P.addrAB with
      | none => rfl
      | some a => simp only [Option.all, decide_eq_true_eq]; exact hL.2.2.1 a hAB
    · rfl
  unfold LibsignalMsgPublicPart.shortB
  rw [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hmsg, haddr⟩

theorem qb_simSend_QShort (P : Params PQ PQC) (hL : LengthsOk P ℓ) (qep : ℕ)
    (R : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    QB (QShort Pt ℓ) (simSend (P := P) (qep := qep) R m₀ chal r) 0 :=
  qb_simSend_gen P qep 0 hQu_QShort (fun pub => pub.shortB = true)
    (fun s R rq pn _ _ hmk => shortB_mkPub hL s R rq pn hmk)
    (fun _ _ _ _ hpub h => by simp [QShort, badSendMsg, hpub] at h)
    (fun _ _ _ _ _ hpub h => by simp [QShort, badSendMsg, hpub] at h)
    R m₀ chal r

end Sim

/-! ## Preservation under `challSim` and `privRedB` -/

section Red

variable {St Msg Coins C : Type} [DecidableEq Msg] [DecidableEq C]

private theorem simBaseHyp_badSend (ok : Msg → Bool) :
    SimBaseHyp (fun _ _ => True)
      (fun t => badSendMsg (St := St) (Coins := Coins) (C := C) ok t = true)
      (fun t => badSendMsg (St := St) (Coins := Coins) (C := C) ok t = true) where
  hQu _ := by simp [badSendMsg]
  hRt _ _ _ h := h
  hRd _ _ _ := by simp [badSendMsg]
  hRi _ _ _ := by simp [badSendMsg]
  hRk _ _ := by simp [badSendMsg]
  hRnone _ _ _ _ := trivial
  hRd_ok _ _ _ := trivial
  hRi_ok _ _ _ := trivial
  hRk_ok _ _ := trivial

theorem challSim_sendOk_proof (Δ qep : ℕ) (ok : Msg → Bool) (A : SM.Adversary St Msg Coins C)
    {bad : (unifSpec + SM.spec St Msg Coins C).Domain → Bool}
    (hA : A.IsQueryBoundP (fun t => bad t = true) 0)
    (hbad : ∀ t, bad t = badSendMsg (St := St) (Coins := Coins) (C := C) ok t := by
      rintro (_ | ((((_ | _) | _) | _) | _)) <;> rfl) :
    (Thm1.challSim Δ qep A).IsQueryBoundP (fun t => bad t = true) 0 := by
  refine isQueryBoundP_congr (fun t => by rw [hbad]) ?_
  have hA' : SendMsgsOk ok A := isQueryBoundP_congr (fun t => by rw [hbad]) hA
  exact SafePost.to_isQueryBoundP (SafePost.ofGuarded
    (guardedSafePost_challSim_gen Δ qep A (GuardedSafe.GuardedSafePost.of_isQueryBoundP hA')
      (simBaseHyp_badSend ok)
      (fun _ m₀ m₁ _ b h => by
        simp only [badSendMsg, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
        cases b <;> simp [badSendMsg, h.1, h.2])
      (fun _ _ _ _ _ _ _ => trivial)))

theorem privRedB_sendOk_proof (Δ qep i : ℕ) (ok : Msg → Bool) (blank : Msg → Msg)
    (hblank : ∀ m, ok (blank m) = ok m) (A : SM.Adversary St Msg Coins C)
    {bad : (unifSpec + SM.spec St Msg Coins C).Domain → Bool}
    (hA : A.IsQueryBoundP (fun t => bad t = true) 0)
    (hbad : ∀ t, bad t = badSendMsg (St := St) (Coins := Coins) (C := C) ok t := by
      rintro (_ | ((((_ | _) | _) | _) | _)) <;> rfl) :
    (ThmB.privRedB Δ qep i blank A).IsQueryBoundP (fun t => bad t = true) 0 := by
  refine isQueryBoundP_congr (fun t => by rw [hbad]) ?_
  have hA' : SendMsgsOk ok A := isQueryBoundP_congr (fun t => by rw [hbad]) hA
  exact SafePost.to_isQueryBoundP (SafePost.ofGuarded
    (guardedSafePost_privRedB_gen Δ qep i blank A (GuardedSafe.GuardedSafePost.of_isQueryBoundP hA')
      (simBaseHyp_badSend ok)
      (fun _ m₀ m₁ _ b h => by
        simp only [badSendMsg, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
        cases b <;> simp [badSendMsg, hblank, h.1, h.2])
      (fun _ m₀ m₁ _ b t h => by
        simp only [badSendMsg, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at h
        by_cases hlt : t < i <;> cases b <;> simp [hlt, badSendMsg, hblank, h.1, h.2])
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)))

end Red

/-! ## Guarded short-wire invariants -/

section GuardedShort

open GuardedSafe

theorem epMgmt_trans_eq {St Msg C : Type} {s s₁ : SM.GameState St Msg C} {Δ qep : ℕ}
    {Q : Party} {bad : Bool} (h : s.epMgmt Δ qep Q bad = some s₁) : s₁.trans = s.trans := by
  unfold SM.GameState.epMgmt at h
  split at h <;> split at h
  · cases h
  · cases h; dsimp only; split <;> rfl
  · cases h
  · cases h; rfl

theorem mem_accept_trans {St Msg C : Type} {s : SM.GameState St Msg C}
    {Q : Party} {st' : St} {pos : SM.Pos} {r : SM.Record Msg C}
    (hr : r ∈ (s.accept Q st' pos).trans) : r ∈ s.trans := by
  simp only [SM.GameState.accept, SM.GameState.delete, List.mem_filter] at hr
  exact hr.1

theorem inTransit_mem_and_ct {St Msg C : Type} [DecidableEq C]
    {s : SM.GameState St Msg C} {Q : Party} {c : C} {r : SM.Record Msg C}
    (h : s.inTransit Q c = some r) : r ∈ s.trans ∧ r.ct = c := by
  unfold SM.GameState.inTransit at h
  have hmem := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hmem, hp.2⟩

section SimGuarded

variable {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
  {ℓ : ℕ}

/-- State invariant of `simRun`: every in-transit mirrored wire and every recorded honest Fig. 8
serialized wire has length `< 2 ^ 32`. -/
@[expose] def SimShortInv (s : SimState PQ Pt ℓ) : Prop :=
  (∀ r ∈ s.mir.trans, r.ct.length < 2 ^ 32) ∧
    (∀ wc ∈ s.honest, wc.2.2.2.1.1.length < 2 ^ 32)

theorem simShortInv_initSim (pqA pqB : PQ) :
    SimShortInv (Pt := Pt) (ℓ := ℓ) (initSim pqA pqB) :=
  ⟨by simp [initSim], by simp [initSim]⟩

theorem hQu_smRecvLong {St Msg Coins T : Type} (u : ℕ) :
    ¬ smRecvLong (St := St) (Msg := Msg) (Coins := Coins) (T := T) (.inl u) :=
  not_false

abbrev SimSafeS (PQ Pt : Type) (ℓ : ℕ) {α : Type}
    (x : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α) : Prop :=
  GuardedSafeS
    (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
      (Coins := BitVec 256) (T := Pt))
    (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
      (Coins := BitVec 256) (T := Pt))
    (SimShortInv (PQ := PQ) (Pt := Pt) (ℓ := ℓ))
    (fun _ s => SimShortInv s) x

private theorem simSafeS_ite {α : Type} {c : Prop} [Decidable c]
    {t e : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α}
    (ht : SimSafeS PQ Pt ℓ t) (he : SimSafeS PQ Pt ℓ e) :
    SimSafeS PQ Pt ℓ (if c then t else e) := by
  split; exacts [ht, he]

private theorem simSafeS_ite_pure {α : Type} {c : Prop} [Decidable c] {a : α}
    {e : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α}
    (he : ¬ c → SimSafeS PQ Pt ℓ e) :
    SimSafeS PQ Pt ℓ (if c then pure a else e) := by
  split; · exact guardedSafeS_pure_true a
  · rename_i hc; exact he hc

private theorem guardedSafeS_coin_sim (α : Type) [SampleableType α] :
    SimSafeS PQ Pt ℓ (coin α) :=
  guardedSafeS_lift_true (GuardedSafePost.liftComp_unif hQu_smRecvLong ($ᵗ α))

theorem guardedSafeS_fwd (Q : Party) (c : Fig8C Pt) (hc : c.2.2.1.1.length < 2 ^ 32) :
    SimSafeS PQ Pt ℓ (fwd Q c) := by
  unfold fwd SM.deliverQuery SM.injectQuery liftQ
  refine guardedSafeS_get_bind fun _ _ => ?_
  dsimp only
  refine simSafeS_ite ?_ ?_ <;>
    exact guardedSafeS_bind_query (fun h => h hc) fun _ _ => guardedSafeS_pure_true _

theorem guardedSafeS_onAccept (qep : ℕ) (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) :
    SimSafeS PQ Pt ℓ (onAccept (qep := qep) Q w isDel t i m ci? T pq') := by
  unfold onAccept putS
  refine guardedSafeS_get_bind fun s hs => ?_
  dsimp only
  refine simSafeS_ite ?_ (simSafeS_ite_pure fun _ => simSafeS_ite ?_ ?_)
  · rcases s.mir.inTransit Q.other w with _ | r
    · exact guardedSafeS_pure_true none
    · exact guardedSafeS_bind_true
        (guardedSafeS_set_true _ fun _ _ =>
          ⟨fun r' hr' => hs.1 r' (mem_accept_trans hr'), hs.2⟩)
        fun _ => guardedSafeS_pure_true _
  · exact guardedSafeS_bind_true
      (guardedSafeS_set_true _ fun _ _ =>
        ⟨fun r' hr' => hs.1 r' (mem_accept_trans hr'), hs.2⟩)
      fun _ => guardedSafeS_pure_true _
  · exact guardedSafeS_bind_true
      (guardedSafeS_set_true _ fun _ _ => ⟨hs.1, hs.2⟩)
      fun _ => guardedSafeS_pure_true _

theorem guardedSafeS_onAnswer (qep : ℕ) (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (res : Option (SM.RecvResult (LibsignalMsgPublicPart × Plain ℓ))) :
    SimSafeS PQ Pt ℓ (onAnswer (qep := qep) Q w isDel ci? T pq' res) := by
  unfold onAnswer
  rcases res with _ | (_ | ⟨t, i, _⟩)
  · exact guardedSafeS_pure_true _
  · exact guardedSafeS_pure_true _
  · exact guardedSafeS_onAccept qep Q w isDel t i _ ci? T pq'

theorem simShortInv_record {s : SimState PQ Pt ℓ} (hs : SimShortInv s)
    {s₁ : SM.GameState Unit (Plain ℓ) (List (BitVec 8))} (htr₁ : s₁.trans = s.mir.trans)
    (R : Party) (m₀ : Plain ℓ) (isChall : Bool) (pq' : PQ) (pn' : BitVec 32)
    (c : Fig8C Pt) (hc8 : c.2.2.1.1.length + 8 < 2 ^ 32) :
    SimShortInv
      { s with
        mir := s₁.record 3 R () ⟨⟨R, s₁.epoch R, s₁.idx R + 1⟩, m₀, toWire c⟩ isChall,
        pq := Function.update s.pq R pq',
        pn := Function.update s.pn R pn',
        honest := (toWire c, c) :: s.honest } := by
  refine ⟨fun rec' hmem => ?_, fun wc hmem => ?_⟩
  · simp only [SM.GameState.record, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simpa [toWire, tagBytes] using hc8
    · rw [htr₁] at hmem; exact hs.1 rec' hmem
  · simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · dsimp only; omega
    · exact hs.2 wc hmem

theorem guardedSafeS_simSend (P : Params PQ PQC) (qep : ℕ)
    (R : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC) :
    SimSafeS PQ Pt ℓ (simSend (P := P) (qep := qep) R m₀ chal r) := by
  unfold simSend SM.transmitQuery SM.challQuery liftQ putS
  refine guardedSafeS_get_bind fun s hs => ?_
  split
  · exact guardedSafeS_pure_true none
  · cases hep : s.mir.epMgmt 3 qep R r.isSome with
    | none => exact guardedSafeS_pure_true none
    | some s₁ =>
      have htr₁ : s₁.trans = s.mir.trans := epMgmt_trans_eq hep
      dsimp only; split
      · exact guardedSafeS_pure_true none
      · rcases r with _ | rq
        on_goal 1 =>
          refine guardedSafeS_bind_true (guardedSafeS_coin_sim PQC) fun rq => ?_
          simp only [pure_bind]
        on_goal 2 =>
          simp only [pure_bind]
          refine guardedSafeS_bind_true
            (fun s' hs' => (guardedSafeS_coin_sim (BitVec 256) s' hs').map
              (R := fun p => SimShortInv p.2) (Prod.map some id) fun _ hp => hp)
            fun rc => ?_
        all_goals
          rcases mkPub (P := P) s R rq
              (if s₁.epoch R ≠ s.mir.epoch R then BitVec.ofNat 32 (s.mir.idx R - 1)
                else s.pn R) with _ | ⟨pq', pub⟩
          · exact guardedSafeS_pure_true none
          · dsimp only
            cases chal <;>
            · refine guardedSafeS_bind_query not_false fun res hres => ?_
              rcases res with _ | c
              · exact guardedSafeS_pure_true none
              · exact guardedSafeS_bind_true
                  (guardedSafeS_set_true _ fun _ _ =>
                    simShortInv_record hs htr₁ R m₀ _ pq' _ c (hres c rfl))
                  fun _ => guardedSafeS_pure_true _

end SimGuarded

section RedGuarded

variable {St Msg Coins T : Type} [DecidableEq Msg] [DecidableEq T]

private theorem simBaseHyp_smShort :
    SimBaseHyp (St := St) (Msg := Msg) (Coins := Coins)
      (C := Header T × (ℕ × LibsignalCiphertextWithSalt32))
      smRespShort smRecvLong smRecvLong where
  hQu := hQu_smRecvLong
  hRt _ _ _ _ := not_false
  hRd _ _ h := h
  hRi _ _ h := h
  hRk _ _ := not_false
  hRnone _ _ _ _ _ h := nomatch h
  hRd_ok _ _ _ := trivial
  hRi_ok _ _ _ := trivial
  hRk_ok _ _ := trivial

theorem challSim_guardedSMShort_proof (Δ qep : ℕ)
    (A : SM.Adversary St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32)))
    (hA : GuardedSMShort A) : GuardedSMShort (Thm1.challSim Δ qep A) :=
  guardedSafePost_challSim_gen Δ qep A hA simBaseHyp_smShort
    (fun _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ h => h)

theorem privRedB_guardedSMShort_proof (Δ qep i : ℕ) (blank : Msg → Msg)
    (A : SM.Adversary St Msg Coins (Header T × (ℕ × LibsignalCiphertextWithSalt32)))
    (hA : GuardedSMShort A) : GuardedSMShort (ThmB.privRedB Δ qep i blank A) :=
  guardedSafePost_privRedB_gen Δ qep i blank A hA simBaseHyp_smShort
    (fun _ _ _ _ _ _ => not_false) (fun _ _ _ _ _ _ _ => not_false)
    (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ h => h)

end RedGuarded

end GuardedShort

end CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
