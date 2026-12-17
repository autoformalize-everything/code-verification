/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.PubDefs
public import LibsignalBinary.Specifications.CryptoGames.FSAEAD.Construction
public import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs

/-!
# Public-message-to-AD reduction

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Proves query-bound preservation (`pubRed_makesAtMostQueries`, `pubRed_adClassConst`,
`pubRed_queryBound_transfer`) and game equality (`game_pubMsg_eq_on_gen`) reducing the FS-AEAD game
of `fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip` to `fromAEADPRG (reassoc ae) G maxSkip` for
adversaries with equal public challenge parts.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.PubToAD

open FSAEAD AEADScheme

variable {MK CK AD Pub M C : Type}

@[expose] def reassoc (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) :
    AEADScheme MK (ℕ × (AD × Pub)) M C where
  enc k a m := ae.enc k ((a.1, a.2.1), a.2.2) m
  dec k a c := ae.dec k ((a.1, a.2.1), a.2.2) c

local instance (priority := high) [DecidableEq C] : BEq (ℕ × C) := instBEqOfDecidableEq
local instance (priority := high) [DecidableEq Pub] [DecidableEq M] : BEq (Pub × M) :=
  instBEqOfDecidableEq

@[expose] def mapRecord (r : Record (AD × Pub) M (ℕ × C)) : Record AD (Pub × M) (ℕ × C) :=
  { idx := r.idx, ad := r.ad.1, msg := (r.ad.2, r.msg), ct := r.ct }

@[expose] def mapState {SS RS : Type} (st : State SS RS (AD × Pub) M (ℕ × C)) :
    State SS RS AD (Pub × M) (ℕ × C) :=
  { st with inTransit := st.inTransit.map mapRecord }

/-- Simulation invariant relating `pubRedImpl`'s `ended` flag to the `(AD × Pub, M)` game state. -/
@[expose] def Inv {SS RS : Type} (pubOf : C → Option Pub) (ended : Bool)
    (st : State SS RS (AD × Pub) M (ℕ × C)) : Prop :=
  ended = st.ended ∧ ∀ r ∈ st.inTransit, pubOf r.ct.2 = some r.ad.2

abbrev fsPubMsg (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) (pubOf : C → Option Pub)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) :=
  fromAEADPRG (ae.movePubPartToAD pubOf) G maxSkip

abbrev fsReassoc (ae : AEADScheme MK ((ℕ × AD) × Pub) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ) :=
  fromAEADPRG (reassoc ae) G maxSkip

abbrev RState (CK MK AD M C : Type) :=
  State (RatchetSenderState CK) (RatchetReceiverState CK MK) AD M C

abbrev pubOfPair (pubOf : C → Option Pub) (c : ℕ × C) : Option Pub := pubOf c.2

abbrev gameImpl {K SS RS AD' M' C' : Type} [DecidableEq AD'] [DecidableEq M'] [DecidableEq C']
    (fs : FSAEADScheme K SS RS AD' M' C') :
    QueryImpl (unifSpec + spec SS RS AD' M' C') (StateT (State SS RS AD' M' C') ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (State SS RS AD' M' C') ProbComp) +
    oracleImpl fs

section Helpers

private theorem stateT_lift_run {m : Type → Type} [Monad m] {σ α : Type} (x : m α) (s : σ) :
    (StateT.lift x : StateT σ m α).run s = (x >>= fun a => pure (a, s)) := rfl

@[local simp] private theorem mapState_ended {SS RS : Type}
    (st : State SS RS (AD × Pub) M (ℕ × C)) : (mapState st).ended = st.ended := rfl

@[local simp] private theorem mapState_challengesInTransit {SS RS : Type}
    (st : State SS RS (AD × Pub) M (ℕ × C)) :
    (mapState st).challengesInTransit = st.challengesInTransit := rfl

@[local simp] private theorem mapState_inTransit {SS RS : Type}
    (st : State SS RS (AD × Pub) M (ℕ × C)) :
    (mapState st).inTransit = st.inTransit.map mapRecord := rfl

@[local simp] private theorem mapState_receiverState {SS RS : Type}
    (st : State SS RS (AD × Pub) M (ℕ × C)) :
    (mapState st).receiverState = st.receiverState := rfl

private theorem mapState_removeFromTransit {SS RS : Type}
    (st : State SS RS (AD × Pub) M (ℕ × C)) (i : ℕ) :
    (mapState st).removeFromTransit i = mapState (st.removeFromTransit i) := by
  simp only [State.removeFromTransit, mapState, List.filter_map]; rfl

private theorem inv_removeFromTransit {SS RS : Type} {pubOf : C → Option Pub} {ended : Bool}
    {st : State SS RS (AD × Pub) M (ℕ × C)} (hI : Inv pubOf ended st) (i : ℕ) :
    Inv pubOf ended (st.removeFromTransit i) :=
  ⟨hI.1, fun r hr => hI.2 r (List.mem_filter.mp hr).1⟩

private theorem match_record_eq [DecidableEq AD] [DecidableEq Pub] [DecidableEq C]
    {pubOf : C → Option Pub} {r : Record (AD × Pub) M (ℕ × C)}
    (hr : pubOf r.ct.2 = some r.ad.2) (a : AD) (p : Pub) (c : ℕ × C) (hc : pubOf c.2 = some p) :
    (r.ad.1 == a && r.ct == c) = (r.ad == (a, p) && r.ct == c) := by
  rcases r with ⟨idx, ⟨a', p'⟩, msg, ct⟩; dsimp only at hr ⊢
  rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq]
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨(Prod.mk.inj h1).1, h2⟩⟩
  subst h1 h2; rw [hc] at hr; exact ⟨congrArg (a', ·) (Option.some.inj hr).symm, rfl⟩

private theorem find?_inTransit_none [DecidableEq AD] [DecidableEq C] (pubOf : C → Option Pub)
    (l : List (Record (AD × Pub) M (ℕ × C))) (hl : ∀ r ∈ l, pubOf r.ct.2 = some r.ad.2)
    (a : AD) (c : ℕ × C) (hc : pubOf c.2 = none) :
    (l.map mapRecord).find? (fun r => r.ad == a && r.ct == c) = none := by
  rw [List.find?_eq_none]
  rintro r hr; obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  simp only [mapRecord, Bool.and_eq_true, beq_iff_eq, not_and]
  intro _ hct; have h := hl r₀ hr₀; rw [hct, hc] at h; cases h

private theorem find?_inTransit_some [DecidableEq AD] [DecidableEq Pub] [DecidableEq C]
    (pubOf : C → Option Pub) (l : List (Record (AD × Pub) M (ℕ × C)))
    (hl : ∀ r ∈ l, pubOf r.ct.2 = some r.ad.2) (a : AD) (p : Pub) (c : ℕ × C)
    (hc : pubOf c.2 = some p) :
    (l.map mapRecord).find? (fun r => r.ad == a && r.ct == c) =
      (l.find? (fun r => r.ad == (a, p) && r.ct == c)).map mapRecord := by
  rw [List.find?_map]; congr 1
  induction l with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.find?_cons, Function.comp_apply, mapRecord,
      match_record_eq (hl r List.mem_cons_self) a p c hc]
    split; · rfl
    · exact ih fun r' hr' => hl r' (List.mem_cons_of_mem r hr')

private theorem any_eq_isSome_find? {α : Type} (l : List α) (p : α → Bool) :
    l.any p = (l.find? p).isSome := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]

private theorem receive_pubMsg_none (ae : AEADScheme MK ((ℕ × AD) × Pub) M C)
    (pubOf : C → Option Pub) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)
    (v : RatchetReceiverState CK MK) (a : AD) (c : ℕ × C) (hc : pubOf c.2 = none) :
    (fsPubMsg ae pubOf G maxSkip).receive v a c = none := by
  rcases c with ⟨i, e⟩; dsimp only at hc
  simp only [fsPubMsg, fromAEADPRG, AEADScheme.movePubPartToAD, hc]
  cases v.skippedKeys.lookup i with | some _ => rfl | none => split_ifs <;> rfl

private theorem receive_pubMsg_some (ae : AEADScheme MK ((ℕ × AD) × Pub) M C)
    (pubOf : C → Option Pub) (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)
    (v : RatchetReceiverState CK MK) (a : AD) (p : Pub) (c : ℕ × C) (hc : pubOf c.2 = some p) :
    (fsPubMsg ae pubOf G maxSkip).receive v a c =
      ((fsReassoc ae G maxSkip).receive v (a, p) c).map (fun x => (x.1, x.2.1, (p, x.2.2))) := by
  rcases c with ⟨i, e⟩; dsimp only at hc
  simp only [fsPubMsg, fsReassoc, fromAEADPRG, AEADScheme.movePubPartToAD, reassoc, hc]
  cases v.skippedKeys.lookup i with
  | some _ => simp only [Option.map_map]; rfl
  | none => split_ifs <;> simp only [Option.map_map] <;> rfl

/-- Public-part admissibility predicate on FS-AEAD encryption queries. -/
@[expose] def QueryPubOk (ok : Pub → Bool) :
    (spec Unit Unit AD (Pub × M) (ℕ × C)).Domain → Prop
  | .inl (.inl (.inl (.inl (.inl ⟨_, pm⟩)))) => ok pm.1 = true
  | .inl (.inl (.inl (.inl (.inr ⟨_, pm₀, _⟩)))) => ok pm₀.1 = true
  | _ => True

/-- Non-`encBadMsg` queries satisfy `QueryPubOk`. -/
theorem ok_of_not_encBadMsg (ok : Pub → Bool)
    (q : (spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD (Pub × M) (ℕ × C)).Domain)
    (hok : ¬ encBadMsg (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK)
      (AD := AD) (C := ℕ × C) (fun m : Pub × M => ok m.1) (.inr q) = true) :
    QueryPubOk ok q := by
  rcases q with ((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | ⟨_, _⟩) | ⟨_, _⟩
  · simpa [encBadMsg, QueryPubOk] using hok
  · simp only [encBadMsg, Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hok
    exact hok.1
  all_goals trivial

section Sim

variable [DecidableEq AD] [DecidableEq Pub] [DecidableEq M] [DecidableEq C]
  (ae : AEADScheme MK ((ℕ × AD) × Pub) M C) (pubOf : C → Option Pub)
  (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip : ℕ)

private theorem deliver_mapState_some (st : RState CK MK (AD × Pub) M (ℕ × C))
    (hI : ∀ r ∈ st.inTransit, pubOf r.ct.2 = some r.ad.2) (a : AD) (p : Pub) (c : ℕ × C)
    (hc : pubOf c.2 = some p) :
    deliver (fsPubMsg ae pubOf G maxSkip) (mapState st) a c =
      (((deliver (fsReassoc ae G maxSkip) st (a, p) c).1).map (withPub p),
        mapState (deliver (fsReassoc ae G maxSkip) st (a, p) c).2) := by
  unfold deliver
  simp only [mapState_inTransit, find?_inTransit_some pubOf st.inTransit hI a p c hc, mapState_ended]
  split
  · rfl
  · cases hf : st.inTransit.find? (fun r => r.ad == (a, p) && r.ct == c) with
    | none => rfl
    | some r =>
      have had := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at had
      rcases r with ⟨r_idx, ⟨r_a, r_p⟩, r_msg, r_ct⟩
      obtain ⟨ha, hp⟩ := Prod.mk.inj had.1; subst r_a r_p
      dsimp only [Option.map, mapRecord]
      rw [mapState_receiverState, receive_pubMsg_some ae pubOf G maxSkip st.receiverState a p c hc]
      rcases (fsReassoc ae G maxSkip).receive st.receiverState (a, p) c with _ | ⟨rs', i', m'⟩
      · rfl
      · dsimp only [Option.map, withPub]
        have hne : ((p, m') != (p, r_msg)) = (m' != r_msg) := by
          rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, Prod.mk.injEq, not_and]
          exact ⟨fun h => h rfl, fun h _ => h⟩
        rw [hne, ← mapState_removeFromTransit]
        change (some (ReceiveResult.accepted i'
            (if st.challengesInTransit.contains r_idx then none else some (p, m'))), _) = _
        cases st.challengesInTransit.contains r_idx <;> rfl

/-- Shared step lemma for `pubRedImpl` under a restricted public-part predicate `ok`. -/
theorem step_inr_on_gen (ok : Pub → Bool)
    (hpub : ∀ k a p m, ok p = true → pubOf (ae.enc k (a, p) m) = some p)
    (q : (spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD (Pub × M) (ℕ × C)).Domain)
    (hq : ¬ unequalPubChall (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK)
      (AD := AD) (C := ℕ × C) (.inr q) = true)
    (hok : QueryPubOk ok q)
    (ended : Bool) (st : RState CK MK (AD × Pub) M (ℕ × C)) (hI : Inv pubOf ended st) :
    ∃ ans ended' st',
      (simulateQ (gameImpl (fsReassoc ae G maxSkip))
        ((pubRedImpl (pubOfPair pubOf) (.inr q)).run ended)).run st =
        pure ((ans, ended'), st') ∧
      (gameImpl (fsPubMsg ae pubOf G maxSkip) (.inr q)).run (mapState st) =
        pure (ans, mapState st') ∧
      Inv pubOf ended' st' := by
  have hcons : ∀ {a p m}, ok p = true →
      ∀ r ∈ (⟨st.lastSentIdx + 1, (a, p), m,
        ((fsReassoc ae G maxSkip).send st.senderState (a, p) m).2⟩ :: st.inTransit),
      pubOf r.ct.2 = some r.ad.2 := fun hp r hr =>
    (List.mem_cons.mp hr).elim (· ▸ hpub _ _ _ _ hp) (hI.2 r)
  rcases q with ((((⟨a, pm⟩ | ⟨a, pm₀, pm₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, c⟩
  · refine ⟨(transmit (fsReassoc ae G maxSkip) st (a, pm.1) pm.2).1, ended,
      (transmit (fsReassoc ae G maxSkip) st (a, pm.1) pm.2).2,
      by simp [pubRedImpl, transmitQuery, gameImpl, oracleImpl, transmitImpl, StateT.run_modifyGet],
      ?_, by unfold transmit; split; exacts [hI, ⟨hI.1, hcons hok⟩]⟩
    simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, QueryImpl.add_apply_inl,
      transmitImpl, StateT.run_modifyGet]
    rcases pm with ⟨p, m⟩; unfold transmit; rw [mapState_ended]; split <;> rfl
  · have hp : pm₀.1 = pm₁.1 := by simpa [unequalPubChall] using hq
    refine ⟨(challenge (fsReassoc ae G maxSkip) st (a, pm₀.1) pm₀.2 pm₁.2).1, ended,
      (challenge (fsReassoc ae G maxSkip) st (a, pm₀.1) pm₀.2 pm₁.2).2,
      by simp [pubRedImpl, challengeQuery, gameImpl, oracleImpl, challengeImpl, StateT.run_modifyGet],
      ?_, by unfold challenge; split; exacts [hI, ⟨hI.1, hcons hok⟩]⟩
    simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, QueryImpl.add_apply_inl,
      challengeImpl, StateT.run_modifyGet]
    rcases pm₀ with ⟨p₀, m₀⟩; rcases pm₁ with ⟨p₁, m₁⟩
    rcases st with ⟨ss, rs, b, lsi, sca, ri, ended', win, it, cit⟩
    dsimp only at hp; subst hp; unfold challenge; cases b <;> cases ended' <;> cases sca <;> rfl
  · refine ⟨(corruptSender st).1, ended, (corruptSender st).2,
      by simp [pubRedImpl, corruptSenderQuery, gameImpl, oracleImpl, corruptSenderImpl,
        StateT.run_modifyGet],
      ?_, by unfold corruptSender; split <;> exact ⟨hI.1, hI.2⟩⟩
    simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, QueryImpl.add_apply_inl,
      corruptSenderImpl, StateT.run_modifyGet]
    unfold corruptSender; rw [mapState_ended]; split <;> rfl
  · refine ⟨(corruptReceiver st).1, if (corruptReceiver st).1.isSome then true else ended,
      (corruptReceiver st).2, ?_, ?_, by unfold corruptReceiver; split; exacts [hI, ⟨rfl, hI.2⟩]⟩
    · have hrun : (pubRedImpl (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK)
          (AD := AD) (M := M) (pubOfPair pubOf) (.inr (.inl (.inl (.inr u))))).run ended =
          (corruptReceiverQuery >>= fun r => pure (r, if r.isSome then true else ended)) := by
        unfold pubRedImpl; simp only [StateT.run_bind, stateT_lift_run, bind_assoc]
        exact bind_congr fun r => by cases r <;> simp
      rw [hrun]
      simp [corruptReceiverQuery, gameImpl, oracleImpl, corruptReceiverImpl, StateT.run_modifyGet]
    · simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, QueryImpl.add_apply_inl,
        corruptReceiverImpl, StateT.run_modifyGet]
      unfold corruptReceiver
      have hany : (mapState st).inTransit.any (fun r => !(mapState st).isCompromised r.idx) =
          st.inTransit.any (fun r => !st.isCompromised r.idx) := by
        change (st.inTransit.map mapRecord).any (fun r => !st.isCompromised r.idx) = _
        rw [List.any_map]; rfl
      rw [hany, mapState_ended, mapState_challengesInTransit]; split <;> rfl
  · cases hc : pubOf c.2 with
    | none =>
      refine ⟨none, ended, st, by simp [pubRedImpl, pubOfPair, hc], ?_, hI⟩
      simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, QueryImpl.add_apply_inl,
        deliverImpl, StateT.run_modifyGet]
      unfold deliver
      simp only [mapState_inTransit, find?_inTransit_none pubOf st.inTransit hI.2 a c hc,
        mapState_ended]
      split <;> rfl
    | some p =>
      refine ⟨((deliver (fsReassoc ae G maxSkip) st (a, p) c).1).map (withPub p), ended,
        (deliver (fsReassoc ae G maxSkip) st (a, p) c).2,
        by simp [pubRedImpl, pubOfPair, hc, deliverQuery, gameImpl, oracleImpl, deliverImpl,
          StateT.run_modifyGet],
        by simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, QueryImpl.add_apply_inl,
          deliverImpl, StateT.run_modifyGet,
          deliver_mapState_some ae pubOf G maxSkip st hI.2 a p c hc],
        by unfold deliver; split; · exact hI
           split; · exact hI
           split; exacts [⟨hI.1, hI.2⟩, inv_removeFromTransit ⟨hI.1, hI.2⟩ _]⟩
  · cases hc : pubOf c.2 with
    | none =>
      refine ⟨if ended then none else some .rejected, ended, st,
        by simp [pubRedImpl, pubOfPair, hc], ?_, hI⟩
      simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, injectImpl, StateT.run_modifyGet]
      unfold inject
      simp only [mapState_inTransit, mapState_receiverState, any_eq_isSome_find?,
        find?_inTransit_none pubOf st.inTransit hI.2 a c hc, Option.isSome_none,
        receive_pubMsg_none ae pubOf G maxSkip st.receiverState a c hc,
        Bool.or_false, hI.1, mapState_ended]
      split <;> rfl
    | some p =>
      refine ⟨((inject (fsReassoc ae G maxSkip) st (a, p) c).1).map (withPub p), ended,
        (inject (fsReassoc ae G maxSkip) st (a, p) c).2,
        by simp [pubRedImpl, pubOfPair, hc, injectQuery, gameImpl, oracleImpl, injectImpl,
          StateT.run_modifyGet],
        ?_, by unfold inject; split; · exact hI
               split; exacts [hI, inv_removeFromTransit ⟨hI.1, hI.2⟩ _]⟩
      simp only [gameImpl, QueryImpl.add_apply_inr, oracleImpl, injectImpl, StateT.run_modifyGet]
      unfold inject
      simp only [mapState_inTransit, mapState_receiverState, any_eq_isSome_find?,
        find?_inTransit_some pubOf st.inTransit hI.2 a p c hc, Option.isSome_map,
        receive_pubMsg_some ae pubOf G maxSkip st.receiverState a p c hc, mapState_ended]
      split
      · rfl
      · rcases (fsReassoc ae G maxSkip).receive st.receiverState (a, p) c with _ | ⟨rs', i', m'⟩
        · rfl
        · dsimp only [Option.map, withPub]; rw [← mapState_removeFromTransit]; rfl

/-- Shared simulation equivalence for `pubRedImpl` under any zero-query predicate `badQ` ensuring
`QueryPubOk ok` on non-`badQ` queries. -/
theorem run_pubRed_on_gen (ok : Pub → Bool)
    (hpub : ∀ k a p m, ok p = true → pubOf (ae.enc k (a, p) m) = some p)
    {badQ : (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK)
      AD (Pub × M) (ℕ × C)).Domain → Prop} [DecidablePred badQ]
    (hbad : ∀ q, ¬ badQ (.inr q) → QueryPubOk ok q) {α : Type}
    (oa : OracleComp
      (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK) AD (Pub × M) (ℕ × C)) α)
    (heq : oa.IsQueryBoundP (fun t =>
      unequalPubChall (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK)
        (AD := AD) (C := ℕ × C) t = true) 0)
    (hA : oa.IsQueryBoundP badQ 0) :
    ∀ (ended : Bool) (st : RState CK MK (AD × Pub) M (ℕ × C)), Inv pubOf ended st →
      (fun r => (r.1.1, mapState r.2)) <$>
        (simulateQ (gameImpl (fsReassoc ae G maxSkip))
          ((simulateQ (pubRedImpl (pubOfPair pubOf)) oa).run ended)).run st =
      (simulateQ (gameImpl (fsPubMsg ae pubOf G maxSkip)) oa).run (mapState st) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; simp
  | query_bind t k ih =>
    intro ended st hI
    rw [isQueryBoundP_query_bind_iff] at heq hA
    have ht := heq.1.resolve_right (Nat.not_lt_zero 0)
    have hok := hA.1.resolve_right (Nat.not_lt_zero 0)
    have hk := fun u => by simpa [ht] using heq.2 u
    have hkA := fun u => by simpa [hok] using hA.2 u
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases t with n | q
    · have h1 : (simulateQ (gameImpl (fsReassoc ae G maxSkip))
          ((pubRedImpl (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK)
            (AD := AD) (M := M) (pubOfPair pubOf) (.inl n)).run ended)).run st =
          (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
            fun u => pure ((u, ended), st) := by simp [pubRedImpl, gameImpl]
      have h2 : (gameImpl (fsPubMsg ae pubOf G maxSkip) (.inl n)).run (mapState st) =
          (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>=
            fun u => pure (u, mapState st) := by simp [gameImpl]
      rw [h1, h2, bind_assoc, bind_assoc]
      exact bind_congr fun u => by rw [pure_bind, pure_bind]; exact ih u (hk u) (hkA u) ended st hI
    · obtain ⟨ans, ended', st', h1, h2, hI'⟩ :=
        step_inr_on_gen ae pubOf G maxSkip ok hpub q ht (hbad q hok) ended st hI
      rw [h1, h2, pure_bind, pure_bind]
      exact ih ans (hk ans) (hkA ans) ended' st' hI'

theorem game_pubMsg_eq_on_gen [SampleableType CK] (ok : Pub → Bool)
    (hpub : ∀ k a p m, ok p = true → pubOf (ae.enc k (a, p) m) = some p)
    {badQ : (unifSpec + spec (RatchetSenderState CK) (RatchetReceiverState CK MK)
      AD (Pub × M) (ℕ × C)).Domain → Prop} [DecidablePred badQ]
    (hbad : ∀ q, ¬ badQ (.inr q) → QueryPubOk ok q)
    (A : Adversary (RatchetSenderState CK) (RatchetReceiverState CK MK) AD (Pub × M) (ℕ × C))
    (heq : EqualPubChallenges A) (hA : A.IsQueryBoundP badQ 0) :
    game (fsPubMsg ae pubOf G maxSkip) A =
      game (fsReassoc ae G maxSkip) (pubRed (pubOfPair pubOf) A) := by
  unfold game pubRed
  refine bind_congr fun b => bind_congr fun k => ?_
  dsimp only
  have hinit : mapState (initState (fsReassoc ae G maxSkip) k b) =
      initState (fsPubMsg ae pubOf G maxSkip) k b := rfl
  rw [← hinit, ← run_pubRed_on_gen ae pubOf G maxSkip ok hpub hbad A heq hA false
      (initState (fsReassoc ae G maxSkip) k b) ⟨rfl, fun _ h => nomatch h⟩]
  simp [gameImpl, StateT.run'_eq, map_eq_bind_pure_comp, mapState]

end Sim

section QueryBounds

variable {SS RS : Type}

/-- Generic query-bound transfer across `pubRed`: every step issues at most one query, and
non-`p` steps only issue non-`Q` queries. -/
theorem pubRed_queryBound_transfer (pubOf : C → Option Pub)
    {p : (unifSpec + spec SS RS AD (Pub × M) C).Domain → Prop} [DecidablePred p]
    {Q : (unifSpec + spec SS RS (AD × Pub) M C).Domain → Prop} [DecidablePred Q]
    (A : Adversary SS RS AD (Pub × M) C) {q : ℕ} (hq : A.IsQueryBoundP p q)
    (hu : ∀ n, ¬ p (.inl n) → ¬ Q (.inl n))
    (ht : ∀ a pm, ¬ p (.inr (.inl (.inl (.inl (.inl (.inl (a, pm))))))) →
      ¬ Q (.inr (.inl (.inl (.inl (.inl (.inl ((a, pm.1), pm.2))))))))
    (hc : ∀ a pm₀ pm₁, ¬ p (.inr (.inl (.inl (.inl (.inl (.inr (a, pm₀, pm₁))))))) →
      ¬ Q (.inr (.inl (.inl (.inl (.inl (.inr ((a, pm₀.1), pm₀.2, pm₁.2))))))))
    (hcs : ∀ u, ¬ p (.inr (.inl (.inl (.inl (.inr u))))) →
      ¬ Q (.inr (.inl (.inl (.inl (.inr u))))))
    (hcr : ∀ u, ¬ p (.inr (.inl (.inl (.inr u)))) →
      ¬ Q (.inr (.inl (.inl (.inr u)))))
    (hd : ∀ a c p₀, ¬ p (.inr (.inl (.inr (a, c)))) → pubOf c = some p₀ →
      ¬ Q (.inr (.inl (.inr ((a, p₀), c)))))
    (hi : ∀ a c p₀, ¬ p (.inr (.inr (a, c))) → pubOf c = some p₀ →
      ¬ Q (.inr (.inr ((a, p₀), c)))) :
    (pubRed pubOf A).IsQueryBoundP Q q := by
  have hstep : ∀ {k : ℕ} (t : (unifSpec + spec SS RS AD (Pub × M) C).Domain)
      (hk : ¬ p t ∨ 0 < k) (ended : Bool),
      ((pubRedImpl pubOf t).run ended).IsQueryBoundP Q k := by
    intro k t hk ended
    have hq : ∀ (t' : (unifSpec + spec SS RS (AD × Pub) M C).Domain)
        (hQ : ¬ Q t' ∨ 0 < k) {β : Type} (f : _ → β),
        ((query (spec := unifSpec + spec SS RS (AD × Pub) M C) t' >>=
          fun u => pure (f u)) : AdversaryComp SS RS (AD × Pub) M C β).IsQueryBoundP Q k := by
      intro t' hQ _ f
      change IsQueryBoundP (liftM ((unifSpec + spec SS RS (AD × Pub) M C).query t') >>=
        fun u => pure (f u)) Q k
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hQ, fun _ => by simp⟩
    rcases t with n | ((((⟨a, pm⟩ | ⟨a, pm₀, pm₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, c⟩
    · exact hq _ (hk.imp_left (hu n)) _
    · exact hq _ (hk.imp_left (ht a pm)) _
    · exact hq _ (hk.imp_left (hc a pm₀ pm₁)) _
    · exact hq _ (hk.imp_left (hcs u)) _
    · simp only [pubRedImpl, StateT.run_bind, stateT_lift_run, bind_assoc]
      change IsQueryBoundP (liftM ((unifSpec + spec SS RS (AD × Pub) M C).query _) >>= _) Q k
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨hk.imp_left (hcr u), fun r => by cases r <;> simp⟩
    · dsimp only [pubRedImpl]
      cases hpc : pubOf c with
      | none => simp
      | some p₀ =>
        simp only [stateT_lift_run, bind_assoc]
        exact hq _ (hk.imp_left fun h => hd a c p₀ h hpc) _
    · dsimp only [pubRedImpl]
      cases hpc : pubOf c with
      | none => simp [StateT.run_get]
      | some p₀ =>
        simp only [stateT_lift_run, bind_assoc]
        exact hq _ (hk.imp_left fun h => hi a c p₀ h hpc) _
  unfold pubRed; rw [StateT.run'_eq]
  exact (isQueryBoundP_map_iff _ _ _).mpr
    (IsQueryBoundP.simulateQ_run_of_step hq
      (fun t _ e => hstep t (Or.inr Nat.zero_lt_one) e)
      (fun t hnp e => hstep t (Or.inl hnp) e) false)

theorem pubRed_makesAtMostQueries (pubOf : C → Option Pub)
    (A : Adversary SS RS AD (Pub × M) C) {q : ℕ}
    (hq : MakesAtMostQueries A q) : MakesAtMostQueries (pubRed pubOf A) q :=
  pubRed_queryBound_transfer pubOf A hq (fun _ _ => by rintro ⟨⟩)
    (fun _ _ h => absurd rfl h) (fun _ _ _ h => absurd rfl h)
    (fun _ h => absurd rfl h) (fun _ h => absurd rfl h)
    (fun _ _ _ h _ => absurd rfl h) (fun _ _ _ h _ => absurd rfl h)

theorem pubRed_adClassConst {κ : Type} [DecidableEq κ] (cls : AD → κ) (pubOf : C → Option Pub)
    (A : Adversary SS RS AD (Pub × M) C) (hcls : AllQueriesInOneADClass cls A) :
    AllQueriesInOneADClass (fun ap : AD × Pub => cls ap.1) (pubRed pubOf A) := by
  rcases hcls with ⟨k₀, hk₀⟩
  exact ⟨k₀, pubRed_queryBound_transfer pubOf A hk₀
    (fun _ _ => by simp [queryADOutsideClass])
    (fun _ _ h => by simpa [queryADOutsideClass] using h)
    (fun _ _ _ h => by simpa [queryADOutsideClass] using h)
    (fun _ _ => by simp [queryADOutsideClass])
    (fun _ _ => by simp [queryADOutsideClass])
    (fun _ _ _ h _ => by simpa [queryADOutsideClass] using h)
    (fun _ _ _ h _ => by simpa [queryADOutsideClass] using h)⟩

end QueryBounds

end Helpers

end CryptoGames.LibsignalSM.Proofs.PubToAD
