/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SanOracleCore -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.QueryBounds -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort.SimAndSM -- proof-setup: allow-public-import
public import Computational.Proofs.SpqrV1Sync.TopStateTight -- proof-setup: allow-public-import

/-!
# Query Invariants and SPQR Tightness for `simFig8ClampSan`

Proves query count, equal-public-challenge, short-public-part, and `GuardedSafePost` invariants
for `simFig8ClampSan`, together with initial establishment and step preservation of `SanExtra`.
-/

set_option autoImplicit false

open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (evalCKS figS fsS semCorrHookTGB semFwdAnswerHookS semFwdEvictHookS semFwdHookS
   semHandleHookDedupS semRecvHookS semResyncHookS)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM.Proofs.QueryBounds
  (FSpec QEq QInr hQu_QEq hQu_QInr isQueryBoundP_congr isQueryBoundP_simulateQ_run_zero)
open CryptoGames.LibsignalSM.Proofs.SessionShort.SimAndSM
  (QShort SendMsgsOk badSendMsg hQu_QShort shortB_mkPub
   smRespShort smRecvLong SimShortInv mem_accept_trans inTransit_mem_and_ct)
open CryptoGames.LibsignalSession
  (Crypto GhostState IdentityKey LengthsOk Params PublicKey signalWireCodec)
open CryptoGames.Ratchet.LibsignalInst
  (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim
  (Fig8St Fig8C Fig8Comp SemHook SimState inReceiveOnlyEpoch mkPub onAcceptPure
   onAnswerPure semDrawSendCoins semSendHook simParseRecvC)
open CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState initSimC)
open CryptoGames.SM (RecvResult partyEnc)
open CryptoGames.GuardedSafe (GuardedSafePost)

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem

open OracleSpec OracleComp
open CryptoVerification.E2E (Bytes paramsV1)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SpqrV1Sync.SendTotal
  (TopStateTight topStateTight_init topStateTight_send topStateTight_recv)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle
  (simFig8OracleSan simFig8ClampSan SanExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (fig8IdSemHook)

section PrivateInfra

set_option linter.unusedSectionVars false

private abbrev SimSt (PQ Pt : Type) (ℓ : ℕ) := LibsignalToModularSchemeSimState PQ Pt ℓ
private abbrev idSem {PQC Pt : Type} [SampleableType PQC] {ℓ : ℕ} :=
  fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none

private theorem on_ite {α : Type _} (P : α → Prop) {c : Prop} [Decidable c] {a b : α}
    (ha : P a) (hb : P b) : P (if c then a else b) := by
  by_cases hc : c <;> simp [hc, ha, hb]

private theorem qb_bind0 {ι : Type} {S : OracleSpec ι} {α β : Type}
    {p : S.Domain → Prop} [DecidablePred p] {d : ℕ} {oa : OracleComp S α} {f : α → OracleComp S β}
    (h1 : IsQueryBoundP oa p d) (h2 : ∀ a ∈ support oa, IsQueryBoundP (f a) p 0) :
    IsQueryBoundP (oa >>= f) p d := by
  rw [← Nat.add_zero d]; exact isQueryBoundP_bind h1 h2

private theorem qb_bindL0 {ι : Type} {S : OracleSpec ι} {α β : Type}
    {p : S.Domain → Prop} [DecidablePred p] {d : ℕ} {oa : OracleComp S α} {f : α → OracleComp S β}
    (h1 : IsQueryBoundP oa p 0) (h2 : ∀ a ∈ support oa, IsQueryBoundP (f a) p d) :
    IsQueryBoundP (oa >>= f) p d := by
  rw [← Nat.zero_add d]; exact isQueryBoundP_bind h1 h2

private theorem simParseRecvC_unpack {PQ PQC Pt : Type} (P : Params PQ PQC)
    (decT : PublicKey → Option Pt) (B : ℕ) (qB : Bool) (pq : PQ) (w : Bytes)
    {pq' : PQ} {i : ℕ} {pk : PublicKey} {T? : Option Pt} {lct : ℕ × LibsignalCiphertextWithSalt32}
    (hp : simParseRecvC P decT B qB pq w = some (pq', (i, (pk, (T?, lct))))) :
    (∃ hd body, (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (hd, body) ∧
      ∃ salt, P.spqr.recv pq hd.pqRatchet = .ok (pq', salt)) ∧
      lct.2.1.1 = w.take (w.length - 8) := by
  unfold simParseRecvC at hp; split_ifs at hp; dsimp only [] at hp
  rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨hd, body⟩ <;>
    rw [hparse] at hp
  · cases hp
  · dsimp only [] at hp; split_ifs at hp
    rcases hrecv : P.spqr.recv pq hd.pqRatchet with _ | ⟨pq1, salt⟩ <;> rw [hrecv] at hp
    · cases hp
    · simp only [Option.some.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, _, _, _, hlct⟩
      exact ⟨⟨hd, body, rfl, salt, hrecv⟩,
        congrArg (fun x : ℕ × LibsignalCiphertextWithSalt32 => x.2.1.1) hlct.symm⟩

private abbrev SuppPq {PQ Pt α Ex : Type} {ℓ : ℕ} {ι : Type} {T' : OracleSpec ι}
    (G : PQ → Prop) (m : OracleComp T' (α × (SimSt PQ Pt ℓ × Ex))) : Prop :=
  ∀ x ∈ support m, ∀ R, G (x.2.1.base.pq R)

private theorem suppPq_pure {PQ Pt α Ex : Type} {ℓ : ℕ} {ι : Type} {T' : OracleSpec ι}
    {G : PQ → Prop} {a : α} {sC : SimSt PQ Pt ℓ} {ex : Ex} (hs : ∀ R, G (sC.base.pq R)) :
    SuppPq (T' := T') G (pure (a, sC, ex)) := fun _ hx => by
  simp only [support_pure, Set.mem_singleton_iff] at hx; subst hx; exact hs

private theorem pqInv_update {PQ : Type} {G : PQ → Prop} {f : Party → PQ} {Q : Party} {pq' : PQ}
    (hf : ∀ R, G (f R)) (h' : G pq') : ∀ R, G (Function.update f Q pq' R) := fun R => by
  by_cases hR : R = Q
  · subst hR; simpa using h'
  · simpa [Function.update_of_ne hR] using hf R

private theorem onAcceptPure_pq {PQ Pt : Type} {ℓ : ℕ} {G : PQ → Prop} (qep : ℕ) (Q : Party)
    (w : Bytes) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ) (hs : ∀ R, G (s.pq R)) (h' : G pq') :
    ∀ R, G ((onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.pq R) := by
  have hu := pqInv_update (Q := Q) hs h'
  unfold onAcceptPure; cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> first | exact hs | exact hu
  · simp only [↓reduceIte]; rcases s.mir.inTransit Q.other w with _ | _ <;> first | exact hs | exact hu

private theorem simShortInv_onAcceptPure {PQ Pt : Type} {ℓ : ℕ} (qep : ℕ) (Q : Party)
    (w : Bytes) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (T : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ) (hs : SimShortInv s) :
    SimShortInv (onAcceptPure qep Q w isDel t i m ci? T pq' s).2 := by
  have hacc : ∀ {s' : CryptoGames.SM.GameState Unit (Plain ℓ) Bytes}
      {pqF : Party → PQ} {ua : Bool} {ch : Party → List CryptoGames.Ratchet.LibsignalSim.GhostChain},
      (∀ r ∈ s'.trans, r.ct.length < 2 ^ 32) →
      SimShortInv { s with mir := s', pq := pqF, unackA := ua, chains := ch } := fun h => ⟨h, hs.2⟩
  unfold onAcceptPure; dsimp only []; split_ifs
  · rcases s.mir.inTransit Q.other w with _ | _
    · exact hs
    · exact hacc fun _ hr => hs.1 _ (mem_accept_trans hr)
  · exact hs
  · exact hacc fun _ hr => hs.1 _ (mem_accept_trans hr)
  · exact hs

end PrivateInfra

public section

/-- Structural branch eliminator over all terminal actions of `semRecvHookS`. -/
theorem semRecvHookS_branch_elim {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (T K : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (Q : Party) (w : Bytes) (isDel : Bool)
    (R : OracleComp T'
      (Option (RecvResult (Plain ℓ)) × LibsignalToModularSchemeSimState PQ Pt ℓ × Ex) → Prop)
    (InvS : LibsignalToModularSchemeSimState PQ Pt ℓ → Prop) (hInv : InvS sC)
    (hAmb : InvS { sC with base :=
      if inReceiveOnlyEpoch sC.base.mir Q ||
        (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
      then { sC.base with amb := sC.base.amb + 1 } else sC.base })
    (hpure : ∀ out sC', InvS sC' → R (pure (out, sC', ex)))
    (hProbe : ∀ sC' c', InvS sC' →
      R (sh.onProbe Q c' ex >>= fun ex' => pure (some .rejected, sC', ex')))
    (hAns : ∀ sC' ci? pq' i pk T? lct c', InvS sC' →
      (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
          !(ratchetKeyAdmissible P.codec decT encT w)))) = false →
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w =
        some (pq', (i, (pk, (T?, lct)))) →
      (c'.2 = lct ∨ ∃ wc ∈ sC.base.honest, c' = wc.2) →
      R (semFwdAnswerHookS P Dh encPt encT lam T sh qep sC' ex Q w isDel ci? pk pq' c'))
    (hResync : ∀ sC' ci? pq' i pk T? lct c t i' pub m', InvS sC' →
      (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
          !(ratchetKeyAdmissible P.codec decT encT w)))) = false →
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w =
        some (pq', (i, (pk, (T?, lct)))) →
      (∃ wc ∈ sC.base.honest, c = wc.2) →
      R (semResyncHookS P Dh encPt encT lam T sh qep sC' ex Q w ci? pk pq' c
        (some (t, i', (pub, m'))))) :
    R (semRecvHookS P Dh encPt encT decT lam T K sh qep B sC ex Q w isDel) := by
  have hhon : ∀ c, (sC.base.honest.find? fun wc =>
      wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c →
      ∃ wc ∈ sC.base.honest, c = wc.2 := fun c hc => by
    rcases Option.mem_map.mp hc with ⟨wc, hf, rfl⟩
    exact ⟨wc, List.mem_of_find?_eq_some hf, rfl⟩
  have hmkC : ∀ {lct : ℕ × LibsignalCiphertextWithSalt32} (t : ℕ) (To : Option Pt),
      let c' := match (sC.base.honest.find? fun wc =>
          wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with
        | some c => if c.2.2.2 = lct.2.2 then c else ((t, To), lct)
        | none => ((t, To), lct)
      c'.2 = lct ∨ ∃ wc ∈ sC.base.honest, c' = wc.2 := fun {lct} t To => by
    rcases hfind : (sC.base.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with _ | c <;> rw [hfind]
    · exact Or.inl rfl
    · dsimp only []; split_ifs
      · exact Or.inr (hhon c hfind)
      · exact Or.inl rfl
  have hFwd : ∀ sC' ci? pq' i pk T? lct c', InvS sC' →
      (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
          !(ratchetKeyAdmissible P.codec decT encT w)))) = false →
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w =
        some (pq', (i, (pk, (T?, lct)))) →
      (c'.2 = lct ∨ ∃ wc ∈ sC.base.honest, c' = wc.2) →
      R (semFwdHookS P Dh encPt encT lam T K sh qep B sC' ex Q w isDel ci? pk pq'
        ((sC.base.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2))
        c') := fun sC' ci? pq' i pk T? lct c' hs' href hp hc' => by
    unfold semFwdHookS
    rcases hfind : (sC.base.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) with _ | c <;> rw [hfind]
    · exact hAns sC' ci? pq' i pk T? lct c' hs' href hp hc'
    · dsimp only []; refine on_ite R ?_ (hAns sC' ci? pq' i pk T? lct c' hs' href hp hc')
      rcases evalCKS P Dh encPt encT lam T K B sC' Q w c c' with _ | r
      · exact hProbe sC' c' hs'
      · rcases r with _ | ⟨t, i', pub, m'⟩
        · unfold semResyncHookS; exact hpure _ sC' hs'
        · exact hResync sC' ci? pq' i pk T? lct c t i' pub m' hs' href hp (hhon c hfind)
  unfold semRecvHookS
  cases href : (sC.base.stopped || sC.base.mir.win ||
      (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
      (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
        !(ratchetKeyAdmissible P.codec decT encT w))))
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
      _ | ⟨pq', i, pk, T?, lct⟩
    · exact hpure _ sC hInv
    · dsimp only
      rcases hfi : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
        simp only [hfi]
      · refine on_ite R (hpure _ sC hInv) (on_ite R (hpure _ sC hInv) (on_ite R (hpure _ _ hAmb) ?_))
        rcases T? with _ | T₀
        · exact hpure _ _ hAmb
        · dsimp only
          refine on_ite R ?_ (hFwd _ none pq' i pk (some T₀) lct _ hAmb href hp (hmkC _ _))
          unfold semFwdEvictHookS
          exact on_ite R (hProbe _ _ hAmb)
            (hAns _ none pq' i pk (some T₀) lct _ hAmb href hp (Or.inl rfl))
      · exact on_ite R (hpure _ sC hInv) (hFwd sC (some ci) pq' i pk T? lct _ hInv href hp (hmkC _ _))
  · simp only [↓reduceIte]; exact hpure _ sC hInv

theorem liftProb_isQueryBoundP_zero {Pt α : Type} {ℓ : ℕ}
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p]
    (hQu : ∀ n, ¬ p (.inl n)) (oa : ProbComp α) :
    IsQueryBoundP (liftM oa : Fig8Comp Pt ℓ α) p 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact isQueryBoundP_pure p x 0
  | query_bind t mx ih =>
    change IsQueryBoundP (query (spec := FSpec Pt ℓ) (.inl t) >>= fun u => liftM (mx u)) p 0
    exact qb_bind0 ((isQueryBoundP_query_iff p (.inl t) 0).2 fun h => absurd h (hQu t))
      fun u _ => ih u

theorem semRecvHookS_fig8_isQueryBoundP {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (T K qep B d : ℕ)
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p]
    (hDl : ∀ Q c, p (.inr (.inl (.inl (.inr (Q, c))))) → 0 < d)
    (hIj : ∀ Q c, p (.inr (.inl (.inr (Q, c)))) → 0 < d)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) (w : Bytes) (isDel : Bool) :
    IsQueryBoundP
      (semRecvHookS P Dh encPt encT decT lam T K
        (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) qep B sC () Q w isDel) p d := by
  have hQ : ∀ {q : (FSpec Pt ℓ).Domain}, (p q → 0 < d) →
      IsQueryBoundP (query (spec := FSpec Pt ℓ) q >>= fun res => pure (res, ())) p d := fun h =>
    qb_bind0 ((isQueryBoundP_query_iff p _ d).2 h) fun _ _ => isQueryBoundP_pure p _ 0
  refine semRecvHookS_branch_elim P Dh encPt encT decT lam T K idSem qep B sC () Q w isDel
    (fun m => IsQueryBoundP m p d) (fun _ => True) trivial trivial
    (fun _ _ _ => isQueryBoundP_pure p _ d)
    (fun _ _ _ => by dsimp only [idSem, fig8IdSemHook]; rw [pure_bind]; exact isQueryBoundP_pure p _ d)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => by
      unfold semFwdAnswerHookS
      refine qb_bind0 ?_ fun _ _ => isQueryBoundP_pure p _ 0
      split_ifs <;> exact hQ (by first | exact hDl Q _ | exact hIj Q _))
    (fun _ _ _ _ _ _ _ c _ _ _ _ _ _ _ _ => by
      unfold semResyncHookS
      exact qb_bind0 (hQ (hDl Q c)) fun ⟨res, _⟩ _ => by
        rcases res with _ | (_ | _) <;> exact isQueryBoundP_pure p _ 0)

theorem semCorrHookTGB_fig8_isQueryBoundP {PQ PQC Pt : Type} [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (Bsk d : ℕ)
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p]
    (hCr : ∀ Q, p (.inr (.inr Q)) → 0 < d)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) :
    IsQueryBoundP
      (semCorrHookTGB P Dh encT
        (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) Bsk sC () Q) p d := by
  unfold semCorrHookTGB
  refine on_ite (fun m => IsQueryBoundP m p d) (isQueryBoundP_pure p _ d) ?_
  exact qb_bind0
    (qb_bind0 ((isQueryBoundP_query_iff p _ d).2 (hCr Q)) fun _ _ => isQueryBoundP_pure p _ 0)
    fun x _ => by rcases x with ⟨_ | _, _⟩ <;> exact isQueryBoundP_pure p _ 0

end

section PrivateQB

set_option linter.unusedSectionVars false

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {lam : Pt} {qep B T Kc Bsk : ℕ}

private theorem semSendHook_fig8_isQueryBoundP (d : ℕ)
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p] (hQu : ∀ n, ¬ p (.inl n))
    (sC : SimSt PQ Pt ℓ) (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (hSendQ : ∀ pub rc, (∃ rq pn pq', mkPub (P := P) sC.base Q rq pn = some (pq', pub)) →
      (match chal with
       | none => p (.inr (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))))
       | some m₁ => p (.inr (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))))) → 0 < d) :
    IsQueryBoundP (semSendHook P Dh encPt encT lam idSem qep sC () Q m₀ chal r) p d := by
  unfold semSendHook
  refine on_ite (fun m => IsQueryBoundP m p d) (isQueryBoundP_pure p _ d) ?_
  rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
  · exact isQueryBoundP_pure p _ d
  · refine on_ite (fun m => IsQueryBoundP m p d) (isQueryBoundP_pure p _ d) ?_
    have hdraw : IsQueryBoundP (semDrawSendCoins (idSem (PQC := PQC) (Pt := Pt) (ℓ := ℓ)) r) p 0 := by
      cases r <;> exact qb_bind0 (liftProb_isQueryBoundP_zero hQu _) fun _ _ => isQueryBoundP_pure p _ 0
    refine qb_bindL0 hdraw fun ⟨rq, rc⟩ _ => ?_
    dsimp only [idSem, fig8IdSemHook]; rw [pure_bind]
    set pn : BitVec 32 := if s₁.epoch Q ≠ sC.base.mir.epoch Q
      then BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q
    rcases hmk : mkPub (P := P) sC.base Q rq pn with _ | ⟨pq', pub⟩
    · exact isQueryBoundP_pure p _ d
    · rcases chal with _ | m₁ <;>
        exact qb_bind0 (qb_bind0
          ((isQueryBoundP_query_iff p _ d).2 (hSendQ pub rc ⟨rq, pn, pq', hmk⟩))
          fun _ _ => isQueryBoundP_pure p _ 0)
          fun x _ => by rcases x with ⟨_ | _, _⟩ <;> exact isQueryBoundP_pure p _ 0

private theorem simFig8OracleSan_step_isQueryBoundP (d : ℕ)
    {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p] (hQu : ∀ n, ¬ p (.inl n))
    (hDl : ∀ Q c, p (.inr (.inl (.inl (.inr (Q, c))))) → 0 < d)
    (hIj : ∀ Q c, p (.inr (.inl (.inr (Q, c)))) → 0 < d) (hCr : ∀ Q, p (.inr (.inr Q)) → 0 < d)
    (o : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain) (sC : SimSt PQ Pt ℓ)
    (hSendQ : ∀ (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) pub rc,
      (∃ rq pn pq', mkPub (P := P) sC.base Q rq pn = some (pq', pub)) →
      (match chal with
       | none => p (.inr (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))))
       | some m₁ => p (.inr (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc))))))) → 0 < d) :
    IsQueryBoundP
      ((simFig8OracleSan P Dh encPt encT decT lam qep B T Kc Bsk (.inr o)).run sC) p d := by
  dsimp only [simFig8OracleSan, StateT.run, StateT.mk]
  refine (isQueryBoundP_map_iff _ _ _).mpr ?_
  rcases o with ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact semSendHook_fig8_isQueryBoundP d hQu sC Q m none r (hSendQ Q m none)
  · exact semSendHook_fig8_isQueryBoundP d hQu sC Q m₀ (some m₁) r (hSendQ Q m₀ (some m₁))
  · dsimp only [semHandleHookDedupS, fig8IdSemHook]
    exact qb_bind0
      (semRecvHookS_fig8_isQueryBoundP P Dh encPt encT decT lam T Kc qep B d hDl hIj sC Q w true)
      fun _ _ => by rw [pure_bind]; exact isQueryBoundP_pure p _ 0
  · exact semRecvHookS_fig8_isQueryBoundP P Dh encPt encT decT lam T Kc qep B d hDl hIj sC Q w false
  · exact semCorrHookTGB_fig8_isQueryBoundP P Dh encT Bsk d hCr sC Q

private theorem simFig8OracleSan_inl_isQueryBoundP {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p]
    (hQu : ∀ n, ¬ p (.inl n)) (n : ℕ) (sC : SimSt PQ Pt ℓ) :
    IsQueryBoundP
      ((simFig8OracleSan P Dh encPt encT decT lam qep B T Kc Bsk (.inl n)).run sC) p 0 := by
  dsimp only [simFig8OracleSan, StateT.lift, StateT.run, StateT.mk]
  exact qb_bind0 ((isQueryBoundP_query_iff p (.inl n) 0).2 fun h => absurd h (hQu n))
    fun _ _ => isQueryBoundP_pure p _ 0

end PrivateQB

public section ClampBounds

/-- `simFig8ClampSan` makes at most `q` game queries whenever `A` makes at most `q` game
queries. -/
theorem simFig8ClampSan_queries {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
    {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) {q : ℕ}
    {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.MakesAtMostQueries
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) q := by
  unfold CryptoGames.SM.MakesAtMostQueries simFig8ClampSan
  refine isQueryBoundP_congr (p := QInr Pt ℓ) (by rintro (_ | _) <;> rfl) ?_
  refine qb_bindL0 (liftProb_isQueryBoundP_zero hQu_QInr ($ᵗ BitVec 256)) fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).mpr (IsQueryBoundP.simulateQ_run_of_step hq ?_ ?_ _)
  · rintro (n | o) hp sC
    · cases hp
    · exact simFig8OracleSan_step_isQueryBoundP 1 hQu_QInr (fun _ _ _ => Nat.zero_lt_one)
        (fun _ _ _ => Nat.zero_lt_one) (fun _ _ => Nat.zero_lt_one) o sC
        (fun _ _ _ _ _ _ _ => Nat.zero_lt_one)
  · rintro (n | o) hnp sC
    · exact simFig8OracleSan_inl_isQueryBoundP hQu_QInr n sC
    · exact absurd rfl hnp

theorem simFig8ClampSan_zero_of_send {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ) {p : (FSpec Pt ℓ).Domain → Prop} [DecidablePred p]
    (hQu : ∀ n, ¬ p (.inl n))
    (hDl : ∀ Q c, ¬ p (.inr (.inl (.inl (.inr (Q, c))))))
    (hIj : ∀ Q c, ¬ p (.inr (.inl (.inr (Q, c)))))
    (hCr : ∀ Q, ¬ p (.inr (.inr Q)))
    (hSend : ∀ (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) Q m₀ chal pub rc,
      (∃ rq pn pq', mkPub (P := P) sC.base Q rq pn = some (pq', pub)) →
      ¬ match chal with
        | none => p (.inr (.inl (.inl (.inl (.inl (Q, (pub, m₀), rc))))))
        | some m₁ => p (.inr (.inl (.inl (.inl (.inr (Q, (pub, m₀), (pub, m₁), rc)))))))
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    IsQueryBoundP (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) p 0 := by
  unfold simFig8ClampSan
  refine qb_bind0 (liftProb_isQueryBoundP_zero hQu ($ᵗ BitVec 256)) fun _ _ => ?_
  rw [StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).mpr (isQueryBoundP_simulateQ_run_zero A (fun t sC => ?_) _)
  rcases t with n | o
  · exact simFig8OracleSan_inl_isQueryBoundP hQu n sC
  · exact simFig8OracleSan_step_isQueryBoundP 0 hQu
      (fun Q c h => absurd h (hDl Q c)) (fun Q c h => absurd h (hIj Q c))
      (fun Q h => absurd h (hCr Q)) o sC fun Q m₀ chal pub rc hex h =>
        absurd h (hSend sC Q m₀ chal pub rc hex)

/-- `simFig8ClampSan` always issues equal public parts on `chall` queries. -/
theorem simFig8ClampSan_equalPub {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC]
    {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) :=
  simFig8ClampSan_zero_of_send P Dh encPt encT decT lam qep B T Kc Bsk (p := QEq Pt ℓ) hQu_QEq
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ _ _ chal _ _ _ h => by
      cases chal with
      | none => exact nomatch h
      | some _ => simp [QEq, CryptoGames.SM.unequalPubChall] at h) A

/-- `simFig8ClampSan` always issues `shortB = true` public parts on send/chall queries under
`LengthsOk P ℓ`. -/
theorem simFig8ClampSan_sendShort {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (hL : LengthsOk P ℓ)
    (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes) :
    SendMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB)
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) :=
  simFig8ClampSan_zero_of_send P Dh encPt encT decT lam qep B T Kc Bsk (p := QShort Pt ℓ) hQu_QShort
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)
    (fun sC Q _ chal _ _ ⟨rq, pn, pq', hmk⟩ h => by
      have hpub := shortB_mkPub hL sC.base Q rq pn hmk
      cases chal <;> simp [QShort, badSendMsg, hpub] at h) A

@[expose] def PqInv {PQ Pt : Type} {ℓ : ℕ} (G : PQ → Prop)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) : Prop :=
  ∀ Q, G (sC.base.pq Q)

theorem semHandleHookDedupS_pq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) {G : PQ → Prop}
    (hS : ∀ pq r pq' x, G pq → P.spqr.send pq r = some (pq', x) → G pq')
    (hR : ∀ pq msg pq' salt, G pq → P.spqr.recv pq msg = .ok (pq', salt) → G pq')
    (T K B_skip : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex)
    (hs : PqInv G sC₀) :
    ∀ x ∈ support (semHandleHookDedupS P Dh encPt encT decT lam T K B_skip sh qep B t sC₀ ex₀),
      PqInv G x.2.1 := by
  have hRecv : ∀ Q w isDel,
      SuppPq G (semRecvHookS P Dh encPt encT decT lam T K sh qep B sC₀ ex₀ Q w isDel) :=
    fun Q w isDel => semRecvHookS_branch_elim P Dh encPt encT decT lam T K sh qep B sC₀ ex₀ Q w isDel
      (SuppPq G) (PqInv G) hs (fun R => by split_ifs <;> exact hs R)
      (fun _ _ hs' => suppPq_pure hs')
      (fun _ _ hs' ⟨_, _, _⟩ hx => by
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
        obtain ⟨_, -, _, rfl, _⟩ := hx; exact hs')
      (fun sC' ci? pq' _ pk _ _ _ hs' _ hp _ ⟨_, _, _⟩ hx => by
        obtain ⟨⟨_, _, _, _, hrecv⟩, _⟩ := simParseRecvC_unpack P decT _ _ _ w hp
        unfold semFwdAnswerHookS at hx
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
        obtain ⟨⟨res, _⟩, -, _, rfl, _⟩ := hx
        rcases res with _ | (_ | ⟨t, i, _⟩)
        · exact hs'
        · exact hs'
        · exact onAcceptPure_pq qep Q w isDel t i _ ci? pk pq' sC'.base hs' (hR _ _ _ _ (hs Q) hrecv))
      (fun sC' ci? pq' _ pk _ _ _ t i' _ m' hs' _ hp _ ⟨_, _, _⟩ hx => by
        obtain ⟨⟨_, _, _, _, hrecv⟩, _⟩ := simParseRecvC_unpack P decT _ _ _ w hp
        unfold semResyncHookS at hx
        simp only [mem_support_bind_iff] at hx
        obtain ⟨⟨res, _⟩, -, hx⟩ := hx
        rcases res with _ | (_ | _) <;>
          (simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
           rcases hx with ⟨_, rfl, _⟩)
        · exact hs'
        · exact hs'
        · exact onAcceptPure_pq qep Q w true t i' m' ci? pk pq' sC'.base hs' (hR _ _ _ _ (hs Q) hrecv))
  have hSend : ∀ Q m₀ chal r,
      SuppPq G (semSendHook P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r) := fun Q m₀ chal r => by
    unfold semSendHook; refine on_ite (SuppPq G) (suppPq_pure hs) ?_
    rcases sC₀.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · exact suppPq_pure hs
    · refine on_ite (SuppPq G) (suppPq_pure hs) ?_
      rintro ⟨_, sC₁, _⟩ hx; simp only [mem_support_bind_iff] at hx
      obtain ⟨⟨rq, _⟩, -, ⟨_, _⟩, -, hx⟩ := hx
      rcases hpub : mkPub P sC₀.base Q rq
          (if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then
            BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q) with _ | ⟨pq', pub⟩ <;>
        simp only [hpub] at hx
      · exact suppPq_pure hs _ hx
      · have h' : G pq' := by
          unfold mkPub at hpub
          rcases hsend : P.spqr.send (sC₀.base.pq Q) rq with _ | ⟨a, b⟩ <;> rw [hsend] at hpub
          · cases hpub
          · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpub
            exact hpub.1 ▸ hS _ _ _ _ (hs Q) hsend
        simp only [mem_support_bind_iff] at hx; obtain ⟨⟨res, _⟩, -, hx⟩ := hx
        rcases res with _ | c <;>
          (simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
           rcases hx with ⟨_, rfl, _⟩)
        · exact hs
        · exact pqInv_update (Q := Q) hs h'
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hSend Q m₀ none r
  · exact hSend Q m₀ (some m₁) r
  · rintro ⟨_, sC₁, _⟩ hx; unfold semHandleHookDedupS at hx
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨rr, sC', ex'⟩, hrec, _, -, _, rfl, _⟩ := hx
    exact hRecv Q w true (rr, sC₁, ex') hrec
  · exact hRecv Q w false
  · unfold semHandleHookDedupS semCorrHookTGB
    refine on_ite (SuppPq G) (suppPq_pure hs) ?_
    rintro ⟨_, _, _⟩ hx; simp only [mem_support_bind_iff] at hx
    obtain ⟨⟨res, _⟩, -, hx⟩ := hx
    rcases res with _ | _ <;>
      (simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
       rcases hx with ⟨_, rfl, _⟩; exact hs)

theorem sanExtra_init {ℓ : ℕ} {Pt : Type} (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (k : BitVec 256) :
    SanExtra (ℓ := ℓ) (Pt := Pt) C K
      (initSimC ((paramsV1 C K idA idB).spqr.init .a2b k)
        ((paramsV1 C K idA idB).spqr.init .b2a k)) := fun Q => by
  cases Q
  · exact topStateTight_init C.F K .a2b k
  · exact topStateTight_init C.F K .b2a k

/-- `SanExtra` is preserved by every `simFig8OracleSan (paramsV1 C K idA idB)` game step. -/
theorem sanExtra_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep B T Kc Bsk : ℕ) :
    ∀ t (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ), SanExtra C K sC →
      ∀ x ∈ support ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam
          qep B T Kc Bsk (.inr t)).run sC), SanExtra C K x.2 := by
  intro t sC hsC x hx
  dsimp only [simFig8OracleSan, StateT.run, StateT.mk] at hx
  rw [support_map, Set.mem_image] at hx; obtain ⟨y, hy, rfl⟩ := hx
  exact semHandleHookDedupS_pq (paramsV1 C K idA idB) Dh encPt encT decT lam
    (fun _ _ _ ⟨_, _⟩ hpq h => topStateTight_send C.F K hpq h)
    (fun _ _ _ _ hpq h => topStateTight_recv C.F K hpq h)
    T Kc Bsk (fig8IdSemHook (PQC := BitVec 512) none) qep B t sC () hsC y hy

abbrev Fig8SafePost (PQ Pt : Type) (ℓ : ℕ) {α : Type}
    (x : Fig8Comp Pt ℓ (α × (LibsignalToModularSchemeSimState PQ Pt ℓ × Unit))) : Prop :=
  GuardedSafePost
    (smRespShort (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
    (smRecvLong (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (T := Pt))
    (fun r => SimShortInv r.2.1.base) x

theorem semRecvHookS_safePost {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ} (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (T Kc qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (hs : SimShortInv sC.base)
    (Q : Party) (w : Bytes) (isDel : Bool) :
    Fig8SafePost PQ Pt ℓ
      (semRecvHookS P Dh encPt encT decT lam T Kc
        (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) qep B sC () Q w isDel) := by
  have hlctOf : ∀ {pq' i pk T? lct},
      (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
          !(ratchetKeyAdmissible P.codec decT encT w)))) = false →
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w = some (pq', (i, (pk, (T?, lct)))) →
      lct.2.1.1.length < 2 ^ 32 := fun href hp => by
    obtain ⟨⟨h, body, hparse, _⟩, hser⟩ := simParseRecvC_unpack P decT _ _ _ w hp
    have hwlen : w.length < 2 ^ 32 := by
      cases isDel with
      | true =>
        rcases htr : sC.base.mir.inTransit Q.other w with _ | rec'
        · simp [htr] at href
        · obtain ⟨hmem, rfl⟩ := inTransit_mem_and_ct htr; exact hs.1 rec' hmem
      | false =>
        by_cases hw9 : w.length < 9
        · omega
        · have hadm : ratchetKeyAdmissible P.codec decT encT w = true := by
            revert href; cases ratchetKeyAdmissible P.codec decT encT w <;> simp
          unfold ratchetKeyAdmissible at hadm
          simp only [hw9, ↓reduceIte, hparse, Bool.and_eq_true, decide_eq_true_eq] at hadm
          exact hadm.1
    rw [hser, List.length_take]; omega
  refine semRecvHookS_branch_elim P Dh encPt encT decT lam T Kc idSem qep B sC () Q w isDel
    (Fig8SafePost PQ Pt ℓ) (fun s => SimShortInv s.base) hs
    (on_ite SimShortInv ⟨hs.1, hs.2⟩ ⟨hs.1, hs.2⟩)
    (fun _ _ hs' => GuardedSafePost.pure hs')
    (fun _ _ hs' => by dsimp only [idSem, fig8IdSemHook]; rw [pure_bind]; exact GuardedSafePost.pure hs')
    (fun sC' ci? pq' _ pk _ lct c' hs' href hp hc' => by
      have hlen : c'.2.2.1.1.length < 2 ^ 32 := by
        rcases hc' with h1 | ⟨wc, hmem, rfl⟩
        · rw [h1]; exact hlctOf href hp
        · exact hs.2 wc hmem
      unfold semFwdAnswerHookS; dsimp only []
      refine GuardedSafePost.bind (P := fun _ => True) ?_ fun ⟨res, _⟩ _ =>
        GuardedSafePost.pure (match res with
          | none => hs'
          | some .rejected => hs'
          | some (.accepted t i _) => simShortInv_onAcceptPure qep Q w isDel t i _ ci? pk pq' sC'.base hs')
      split_ifs <;>
        exact GuardedSafePost.query_bind (fun h => h hlen) fun _ _ => GuardedSafePost.pure trivial)
    (fun sC' ci? pq' _ pk _ _ c t i' _ m' hs' _ _ ⟨wc, hmem, hceq⟩ => by
      unfold semResyncHookS; dsimp only [idSem, fig8IdSemHook, CryptoGames.SM.deliverQuery]
      rw [bind_assoc]
      refine GuardedSafePost.query_bind (fun h => h (hceq ▸ hs.2 wc hmem)) fun res _ => ?_
      rw [pure_bind]; rcases res with _ | (_ | _)
      · exact GuardedSafePost.pure hs'
      · exact GuardedSafePost.pure hs'
      · exact GuardedSafePost.pure (simShortInv_onAcceptPure qep Q w true t i' m' ci? pk pq' sC'.base hs'))

theorem semCorrHookTGB_safePost {PQ PQC Pt : Type} [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey) (Bsk : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (hs : SimShortInv sC.base) (Q : Party) :
    Fig8SafePost PQ Pt ℓ
      (semCorrHookTGB P Dh encT (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) Bsk sC () Q) := by
  unfold semCorrHookTGB; dsimp only []
  refine on_ite (Fig8SafePost PQ Pt ℓ) (GuardedSafePost.pure hs) ?_
  dsimp only [fig8IdSemHook, CryptoGames.SM.corrQuery]; rw [bind_assoc]
  refine GuardedSafePost.query_bind not_false fun res _ => ?_
  rw [pure_bind]; rcases res with _ | _ <;> exact GuardedSafePost.pure hs

end ClampBounds

end Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
