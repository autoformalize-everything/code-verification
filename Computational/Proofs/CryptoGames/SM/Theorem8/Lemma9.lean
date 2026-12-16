/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9Aux -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Proof of Lemma 9 (Theorem 8, hop H0 → H1)

**Checked by Lean.** Proves ACD19 §5.3.2 Lemma 9 (`lemma9` in `SM/Theorem8.lean`), bounding the
authenticity game by the real world (`b = false`) of `redCKAAuth` in the CKA game.
-/

public section

open OracleComp OracleSpec ENNReal Function

namespace CryptoGames.SM.Construction.AuthL9

open Engine GameState

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ)
  (tL : Option ℕ) (tStar : ℕ)

local notation "PS" => PartyState Γ T Sig SS RS
local notation "PSv" => PartyState (Option Γ) T Sig SS RS
local notation "GS" => GameState (PartyState Γ T Sig SS RS) M (Header T × E)
local notation "GSv" => GameState (PartyState (Option Γ) T Sig SS RS) M (Header T × E)
local notation "ES" => EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAState T I)
local notation "SC" => CKA.GameState Γ T
local notation "Rec" => Record M (Header T × E)
local notation "AC" => AdversaryComp (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "ASpec" => unifSpec + spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)
local notation "S9" => Sync9 (Sig := Sig) (SS := SS) (RS := RS) (M := M) (E := E) cka Δcka tL tStar
local notation "S9t" => fun tS => Sync9 (Sig := Sig) (SS := SS) (RS := RS) (M := M) (E := E) cka Δcka tL tS
local notation "cImpl9" =>
  QueryImpl.liftTarget (StateT (CKA.GameState Γ T) ProbComp)
    (QueryImpl.ofLift unifSpec ProbComp) + CKA.oracleImpl cka Δcka (healEpoch tL)
local notation "hk9" => hooksCKA cka prng fs Δcka (Mode.mk true tL tStar)
local notation "sch9" => scheme cka prng fs lam
local notation "vR9" es:arg P:arg c:arg rec:arg => StateT.run (liftH (vRecv hk9 (EState.g es) P (GameState.st (EState.g es) P) c rec)) es
local notation "vS9" s₁:arg P:arg m:arg r:arg es:arg sc:arg => StateT.run (simulateQ cImpl9 (StateT.run (liftH (vSend hk9 s₁ P (GameState.st (EState.g es) P) m none r)) es)) sc

local macro "srun" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, StateT.run_lift, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc])

local macro "srun" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, StateT.run_lift, simulateQ_bind, simulateQ_pure, pure_bind, bind_assoc, $ts,*])

@[expose] def runL {α : Type} (oa : AC α) (s : GS) : ProbComp Bool :=
  ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GS ProbComp) +
    oracleImpl sch9 (2 + Δcka) qep (Config.auth tStar)) oa).run s) >>=
    fun res => pure (res.2.win && authLosingConditionsAvoided (2 + Δcka) tL tStar res.2)

@[expose] def runR {α : Type} (oa : AC α) (es : ES) (sc : SC) : ProbComp Bool :=
  ((simulateQ cImpl9 ((simulateQ (implE hk9 (2 + Δcka) qep fs.maxSkip
    (Config.auth tStar) ⟨true, tL, tStar⟩) oa).run es)).run sc) >>=
    fun res => pure (authOut (2 + Δcka) ⟨true, tL, tStar⟩ res.1.2)

local notation "rl9" => runL cka prng fs lam Δcka qep tL tStar
local notation "rr9" => runR cka prng fs Δcka qep tL tStar

@[simp] theorem simulateQ_query_eq {ι : Type} {ospec : OracleSpec.{0, 0} ι}
    {m : Type → Type} [Monad m] [LawfulMonad m] (so : QueryImpl ospec m) (t : ospec.Domain) :
    simulateQ so (query (spec := ospec) t) = so t := by simp [OracleSpec.query]

@[simp] theorem liftH_run {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS α : Type}
    (x : HM tspec HS α) (es : EState PSv M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

@[simp] theorem liftTarget_ofLift_unifSpec_run {S : Type} (n : unifSpec.Domain) (s : S) :
    ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) n).run s =
      (query (spec := unifSpec) n >>= fun u => pure (u, s)) := rfl

local macro "cka9" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| srun [hooksCKA, cacheC, liftH_run, liftC, Mode.tH, StateT.run_monadLift, monadLift_self,
    simulateQ_query_eq, QueryImpl.add_apply, CKA.oracleImpl, CKA.sendQuery, CKA.sendImpl,
    CKA.sendWithAdversaryCoinsQuery, CKA.sendWithAdversaryCoinsImpl, CKA.challQuery, CKA.challImpl,
    CKA.receiveQuery, CKA.receiveImpl, CKA.corrQuery, CKA.corrImpl, $ts,*])

theorem step_coins {HS : Type} {Δ' tCKA : ℕ} (n : unifSpec.Domain)
    {s : GS} {es : EState PSv M (Header T × E) HS} {sc : SC}
    {contL : Fin (n + 1) × GS → ProbComp Bool}
    {contR : (Fin (n + 1) × EState PSv M (Header T × E) HS) × SC → ProbComp Bool}
    (ih : ∀ u, 𝒟[contL (u, s)] = 𝒟[contR ((u, es), sc)]) :
    𝒟[(((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GS ProbComp)) n).run s >>= contL] =
      𝒟[((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT SC ProbComp) +
        CKA.oracleImpl cka Δ' tCKA) ((coinsE (tspec := CKA.spec Γ CCoins T I) n).run es)).run sc) >>= contR] := by
  srun [coinsE, simulateQ_query_eq, liftTarget_ofLift_unifSpec_run]
  exact evalDist_bind_congr _ _ _ ih

@[simp] theorem accept_update_st {St Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    (g : GameState St Msg C) (P : Party) (st₁ st₂ : St) (pos : Pos) :
    { g.accept P st₁ pos with st := update (g.accept P st₁ pos).st P st₂ } = g.accept P st₂ pos := by
  simp only [accept, delete]; congr 1; funext Q; by_cases h : Q = P <;> simp [h]

theorem commitE_same {P : Party} {new : PSv} {pos : Pos} {es : ES} {sc : SC}
    (ht : new.tcur = (es.g.st P).tcur) :
    ((simulateQ cImpl9 ((commitE hk9 es.g P (es.g.st P) new pos).run es)).run sc) =
      pure ((some (es.g.accept P new pos), es), sc) := by simp [commitE, hooksCKA, ht]

theorem commitE_new {P : Party} (σ' : Sig) (vR' : ℕ → Option RS) {pos : Pos}
    {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (ht : pos.epoch = es.g.epoch P + 1) (heq_other : es.g.epoch P + 1 = es.g.epoch P.other) (T_t : T)
    (hl_msg : ∀ l, tL = some l → es.g.epoch P.other ≤ l + 2 + Δcka → sc.lastMsg = some T_t) :
    let t := pos.epoch
    let γ_r' := (cka.receive (s.st P).γ T_t).1
    let γ_v' : Option Γ := if isLocal tL Δcka t then some γ_r' else none
    let new : PSv :=
      { es.g.st P with tcur := t, γ := (es.g.st P).γ.map (fun γ => (cka.receive γ T_t).1), root := σ', vR := vR' }
    let st_v' : PSv := { es.g.st P with tcur := t, γ := γ_v', root := σ', vR := vR' }
    let sc' : SC := if isLocal tL Δcka (es.g.epoch P) then sc else sc.afterReceive P γ_r'
    ((simulateQ cImpl9 ((commitE hk9 es.g P (es.g.st P) new pos).run es)).run sc) =
      pure ((some (es.g.accept P st_v' pos), es), sc') := by
  intro t γ_r' γ_v' new st_v' sc'
  have hγ := hs.γ_eq P; have htcur := hs.st_tcur P
  by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
  · simp only [hloc, ↓reduceIte] at hγ
    have hloc_t : isLocal tL Δcka t = true := by
      rcases htL : tL with _ | l
      · rfl
      · simp only [isLocal, htL, decide_eq_true_eq] at hloc ⊢; dsimp only [t]; omega
    have hnew_eq : new = st_v' := by simp [new, st_v', γ_v', γ_r', hγ, hloc_t]
    simp [commitE, hooksCKA, hγ, hloc, hnew_eq, sc']
  · simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hγ
    rcases htL : tL with _ | l
    · simp [isLocal, htL] at hloc
    · have hloc' : es.g.epoch P < l + 2 + Δcka := by simp [isLocal, htL] at hloc; exact hloc
      have hnew_tcur : new.tcur = t := rfl
      have hlt_tcur : (es.g.st P).tcur < t := by dsimp only [t]; rw [htcur, ht]; omega
      have hcan : sc.canReceive P = true := by
        simp only [CKA.GameState.canReceive, hs.sc_epoch l htL, ← heq_other, beq_iff_eq]; omega
      have hmsg : sc.lastMsg = some T_t := hl_msg l htL (by omega)
      have hstP : sc.st P = (s.st P).γ := by rw [hs.s_eq]; simp [realGS, realVP, hγ]
      cka9 [commitE, hnew_tcur, hγ, hlt_tcur, decide_true, Option.isNone, Bool.and_self, ↓reduceIte,
        hcan, Bool.not_true, Bool.false_eq_true, hmsg, hstP, γ_r', sc', hloc]
      by_cases hloc_t : isLocal (some l) Δcka t = true
      · have hfin_le : healEpoch (some l) + Δcka ≤ t := by simpa [isLocal, healEpoch] using hloc_t
        have hfin : (sc.afterReceive P γ_r').finished Δcka (healEpoch (some l)) P = true := by
          simp only [CKA.GameState.finished, CKA.GameState.afterReceive, update_self,
            hs.sc_epoch l htL P, decide_eq_true_eq]; dsimp only [t] at hfin_le; omega
        have hafter_st : (sc.afterReceive P γ_r').st P = γ_r' := by simp [CKA.GameState.afterReceive]
        dsimp only [γ_r'] at hfin hafter_st
        have hst_v_eq : { new with γ := some γ_r' } = st_v' := by simp [new, st_v', γ_v', htL, hloc_t]
        cka9 [hfin_le, ↓reduceIte, hfin, Bool.or_true, hafter_st, accept_update_st]
        rw [← hnew_tcur, hst_v_eq]
      · have hfin_lt : ¬(healEpoch (some l) + Δcka ≤ t) := by simpa [isLocal, healEpoch] using hloc_t
        have hst_v_eq : new = st_v' := by simp [new, st_v', γ_v', hγ, htL, hloc_t]
        srun [hfin_lt, ↓reduceIte, accept_update_st]; rw [hst_v_eq]

private theorem r_fields {tStar_hs : ℕ} (P : Party) {s : GS} {es : ES} {sc : SC} (hs : S9t tStar_hs s es sc) :
    (s.st P).id = P ∧ (s.st P).tcur = es.g.epoch P ∧
    (s.st P).root = (es.g.st P).root ∧ (s.st P).vR = (es.g.st P).vR ∧
    (s.st P).curCkaMsg = (es.g.st P).curCkaMsg ∧ (s.st P).vS = (es.g.st P).vS := by
  rw [hs.s_eq]; exact ⟨hs.st_id P, hs.st_tcur P, rfl, rfl, rfl, rfl⟩

theorem vRecv_guard_true {tStar_hs : ℕ} {P : Party} {c : Header T × E}
    {rec : Option Rec} {s : GS} {es : ES} {sc : SC} (hs : S9t tStar_hs s es sc)
    (hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true) :
    receive cka prng fs (s.st P) c = none ∧ vR9 es P c rec = pure (some none, es) := by
  obtain ⟨hid_r, htcur_r, _⟩ := r_fields cka Δcka tL P hs
  exact ⟨by unfold receive; simp [hid_r, htcur_r, hguard], by unfold vRecv; simp [hs.st_id P, hs.st_tcur P, hguard]⟩

theorem vRecv_same_epoch {tStar_hs : ℕ} {P : Party} {c : Header T × E}
    {rec : Option Rec} {s : GS} {es : ES} {sc : SC} (hs : S9t tStar_hs s es sc)
    (hnsend : P.sendsIn c.1.1 = false) (hle : c.1.1 ≤ es.g.epoch P) :
    receive cka prng fs (s.st P) c =
      (match (es.g.st P).vR c.1.1 with
      | none => none
      | some v => match fs.receive v c.1 c.2 with
        | none => none
        | some (v', i, m) => some ({ s.st P with vR := update (es.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)) ∧
    vR9 es P c rec =
      pure (some (match (es.g.st P).vR c.1.1 with
        | none => none
        | some v => match fs.receive v c.1 c.2 with
          | none => none
          | some (v', i, m) => some ({ es.g.st P with vR := update (es.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)), es) := by
  obtain ⟨hid_r, htcur_r, _, hvR_r, _⟩ := r_fields cka Δcka tL P hs
  have hlt : ¬(es.g.epoch P + 1 < c.1.1) := by omega
  have hne : c.1.1 ≠ es.g.epoch P + 1 := by omega
  constructor
  · unfold receive
    simp only [hid_r, htcur_r, hvR_r, hnsend, hlt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne]
    cases (es.g.st P).vR c.1.1 with
    | none => rfl
    | some v => dsimp only; cases fs.receive v c.1 c.2 <;> rfl
  · unfold vRecv
    simp only [hs.st_id P, hs.st_tcur P, hnsend, hlt, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hne, pure_bind, liftH_run]
    cases hv : (es.g.st P).vR c.1.1 with
    | none => simp [hv]
    | some v => simp only [hv, hooksCKA, StateT.run_bind, StateT.run_pure, pure_bind]; cases hfs : fs.receive v c.1 c.2 <;> simp [hfs]

theorem vRecv_new_honest {tStar_hs : ℕ} {P : Party} {c : Header T × E}
    {rec : Option Rec} {s : GS} {es : ES} {sc : SC} (hs : S9t tStar_hs s es sc)
    (hnsend : P.sendsIn c.1.1 = false) (heq : c.1.1 = es.g.epoch P + 1) {T_t : T} {I_t : I}
    (hcT : c.1.2 = some T_t) (hcache : es.h.cache c.1.1 = some (T_t, I_t))
    (hI : (cka.receive (s.st P).γ T_t).2 = I_t) :
    let p := prng.up (es.g.st P).root I_t
    receive cka prng fs (s.st P) c =
      (match fs.receive (fs.initReceiver p.2) c.1 c.2 with
      | none => none
      | some (v', i, m) =>
        some ({ s.st P with tcur := c.1.1, γ := (cka.receive (s.st P).γ T_t).1, root := p.1,
                            vR := update (es.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)) ∧
    vR9 es P c rec =
      pure (some (match fs.receive (fs.initReceiver p.2) c.1 c.2 with
        | none => none
        | some (v', i, m) =>
          some ({ es.g.st P with tcur := c.1.1, γ := (es.g.st P).γ.map (fun γ => (cka.receive γ T_t).1),
                                 root := p.1, vR := update (es.g.st P).vR c.1.1 (some v') },
            c.1.1, i, m)), es) := by
  intro p; obtain ⟨hid_r, htcur_r, hroot_r, hvR_r, _⟩ := r_fields cka Δcka tL P hs
  have hlt : ¬(es.g.epoch P + 1 < c.1.1) := by omega
  have hnsend' : P.sendsIn (es.g.epoch P + 1) = false := by rwa [← heq]
  constructor
  · unfold receive
    simp only [hid_r, htcur_r, hroot_r, hvR_r, hnsend, hnsend', hlt, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, heq, hcT, hI, update_self]
    cases hfs : fs.receive (fs.initReceiver p.2) c.1 c.2 <;> simp [hfs, p, heq]
  · rw [heq] at hcache; unfold vRecv
    cases hfs : fs.receive (fs.initReceiver p.2) c.1 c.2 <;>
      simp [hs.st_id P, hs.st_tcur P, hnsend, hnsend', hlt, heq, hcT, hooksCKA, StateT.run_get, hcache, hfs, p]

theorem vRecv_new_none {tStar_hs : ℕ} {P : Party} {c : Header T × E}
    {rec : Option Rec} {s : GS} {es : ES} {sc : SC} (hs : S9t tStar_hs s es sc)
    (hnsend : P.sendsIn c.1.1 = false) (heq : c.1.1 = es.g.epoch P + 1) (hcT : c.1.2 = none) :
    receive cka prng fs (s.st P) c = none ∧ vR9 es P c rec = pure (some none, es) := by
  obtain ⟨hid_r, htcur_r, _⟩ := r_fields cka Δcka tL P hs
  have hlt : ¬(es.g.epoch P + 1 < c.1.1) := by omega
  have hnsend' : P.sendsIn (es.g.epoch P + 1) = false := by rwa [← heq]
  exact ⟨by unfold receive; simp [hid_r, htcur_r, hnsend, hnsend', hlt, heq, hcT],
    by unfold vRecv; simp [hs.st_id P, hs.st_tcur P, hnsend, hnsend', hlt, heq, hcT]⟩

private theorem hooksCKA_startRecv_dishonest (ctx : GSv) (P : Party) (t : ℕ)
    (γv : Option Γ) (σ : Sig) (Tn : T) (h : CKAState T I)
    (hhon : ∀ Tc Ik, h.cache t = some (Tc, Ik) → Tc ≠ Tn) :
    ((hk9).startRecv ctx P t γv σ Tn).run h =
      if t = tStar then
        match γv with
        | some γ =>
          let k := cka.receive γ Tn; let p := prng.up σ k.2
          pure (some (some (some k.1, p.1, fs.initReceiver p.2)), h)
        | none => pure (none, h)
      else pure (some none, h) := by
  rcases hc : h.cache t with _ | ⟨Tc, Ik⟩
  · simp only [hooksCKA, hc, StateT.run_bind, StateT.run_get, pure_bind, Bool.true_and, decide_eq_true_eq]
    split <;> [split <;> rfl; rfl]
  · simp only [hooksCKA, hc, hhon Tc Ik hc, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
      Bool.true_and, decide_eq_true_eq]
    split <;> [split <;> rfl; rfl]

theorem vRecv_new_dishonest_ne {tStar_hs : ℕ} {P : Party} {c : Header T × E}
    {rec : Option Rec} {s : GS} {es : ES} {sc : SC} (hs : S9t tStar_hs s es sc)
    (hnsend : P.sendsIn c.1.1 = false) (heq : c.1.1 = es.g.epoch P + 1) {Tn : T} (hcT : c.1.2 = some Tn)
    (hhon : ∀ Tc Ik, es.h.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn) (hne : c.1.1 ≠ tStar) :
    vR9 es P c rec = pure (some none, es) := by
  have hlt : ¬(es.g.epoch P + 1 < c.1.1) := by omega
  have hnsend' : P.sendsIn (es.g.epoch P + 1) = false := by rwa [← heq]
  have hsr := hooksCKA_startRecv_dishonest cka prng fs Δcka tL tStar es.g P
    (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root Tn es.h (heq ▸ hhon)
  unfold vRecv; simp [hs.st_id P, hs.st_tcur P, hnsend, hnsend', hlt, heq, hcT, liftH_run, hsr, heq ▸ hne]

theorem vRecv_new_dishonest_tStar_local {P : Party} {c : Header T × E}
    {rec : Option Rec} {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (hnsend : P.sendsIn c.1.1 = false) (heq : c.1.1 = es.g.epoch P + 1) {Tn : T} (hcT : c.1.2 = some Tn)
    (hhon : ∀ Tc Ik, es.h.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn)
    (htStar : c.1.1 = tStar) (hloc : isLocal tL Δcka (es.g.epoch P) = true) :
    let k := cka.receive (s.st P).γ Tn
    let p := prng.up (es.g.st P).root k.2
    receive cka prng fs (s.st P) c =
      (match fs.receive (fs.initReceiver p.2) c.1 c.2 with
      | none => none
      | some (v', i, m) =>
        some ({ s.st P with tcur := c.1.1, γ := k.1, root := p.1,
                            vR := update (es.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)) ∧
    vR9 es P c rec =
      pure (some (match fs.receive (fs.initReceiver p.2) c.1 c.2 with
        | none => none
        | some (v', i, m) =>
          some ({ es.g.st P with tcur := c.1.1, γ := some k.1, root := p.1,
                                 vR := update (es.g.st P).vR c.1.1 (some v') }, c.1.1, i, m)), es) := by
  intro k p; obtain ⟨hid_r, htcur_r, hroot_r, hvR_r, _⟩ := r_fields cka Δcka tL P hs
  have hlt : ¬(es.g.epoch P + 1 < c.1.1) := by omega
  have hnsend' : P.sendsIn (es.g.epoch P + 1) = false := by rwa [← heq]
  have ht_eq : es.g.epoch P + 1 = tStar := heq.symm.trans htStar
  have hγ := hs.γ_eq P; simp only [hloc, ↓reduceIte] at hγ
  have hsr := hooksCKA_startRecv_dishonest cka prng fs Δcka tL tStar es.g P
    (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root Tn es.h (heq ▸ hhon)
  constructor
  · unfold receive
    simp only [hid_r, htcur_r, hroot_r, hvR_r, hnsend, hnsend', hlt, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, heq, hcT, update_self]
    cases hfs : fs.receive (fs.initReceiver p.2) c.1 c.2 <;> simp [hfs, p, k, heq]
  · unfold vRecv
    have hfs_eq : (hk9).fsRecv = fun _ _ _ rs h e _ => pure (some (fs.receive rs h e)) := rfl
    simp only [hs.st_id P, hs.st_tcur P, heq, hnsend', Nat.lt_irrefl, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hcT, liftH_run, StateT.run_bind]
    rw [hsr]; cases hfs : fs.receive (fs.initReceiver p.2) c.1 c.2 <;> simp [ht_eq, hγ, hfs_eq, hfs, p, k]

theorem vRecv_new_dishonest_tStar_nonlocal {P : Party} {c : Header T × E}
    {rec : Option Rec} {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (hnsend : P.sendsIn c.1.1 = false) (heq : c.1.1 = es.g.epoch P + 1) {Tn : T} (hcT : c.1.2 = some Tn)
    (hhon : ∀ Tc Ik, es.h.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn)
    (htStar : c.1.1 = tStar) (hloc : isLocal tL Δcka (es.g.epoch P) = false) :
    vR9 es P c rec = pure (none, es) := by
  have hnsend' : P.sendsIn (es.g.epoch P + 1) = false := by rwa [← heq]
  have ht_eq : es.g.epoch P + 1 = tStar := heq.symm.trans htStar
  have hγ := hs.γ_eq P; simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hγ
  have hsr := hooksCKA_startRecv_dishonest cka prng fs Δcka tL tStar es.g P
    (es.g.epoch P + 1) (es.g.st P).γ (es.g.st P).root Tn es.h (heq ▸ hhon)
  unfold vRecv
  simp only [hs.st_id P, hs.st_tcur P, heq, hnsend', Nat.lt_irrefl, decide_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hcT, liftH_run, StateT.run_bind]
  rw [hsr]; simp [ht_eq, hγ]

theorem mem_trans_of_inTransit {St Msg C : Type} [DecidableEq C]
    {g : GameState St Msg C} {Q : Party} {c : C} {r : Record Msg C}
    (h : g.inTransit Q c = some r) : r ∈ g.trans ∧ r.pos.sender = Q ∧ r.ct = c := by
  unfold inTransit at h
  have hp := List.find?_some h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1, hp.2⟩

theorem receive_t_eq {st st' : PS} {c : Header T × E} {t' i' : ℕ} {m' : M}
    (h : receive cka prng fs st c = some (st', t', i', m')) : t' = c.1.1 := by
  dsimp only [receive] at h; split_ifs at h
  · cases hc2 : c.1.2 <;> simp [hc2] at h
    rename_i _ _ Tn
    cases hfs : fs.receive (fs.initReceiver (prng.up st.root (cka.receive st.γ Tn).2).2) c.1 c.2 <;> simp [hfs] at h
    exact h.2.1.symm
  · cases hv : st.vR c.1.1 <;> simp [hv] at h
    rename_i v; cases hfs : fs.receive v c.1 c.2 <;> simp [hfs] at h; exact h.2.1.symm

theorem simulateQ_sampleT_run {ι : Type} {tspec : OracleSpec.{0, 0} ι} {σ α : Type}
    [SampleableType α] (oimpl : QueryImpl tspec (StateT σ ProbComp)) (st : σ) :
    (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oimpl)
      (sampleT α)).run st = (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) := by
  suffices ∀ (p : ProbComp α),
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oimpl)
        (liftM p : Engine.TComp tspec α)).run st = (p >>= fun a => pure (a, st)) from this ($ᵗ α)
  intro p; rw [← liftComp_eq_liftM]
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t r ih =>
    rw [liftComp_bind, liftComp_liftM_query]
    have hq : (liftM (OracleSpec.query t) : Engine.TComp tspec _) =
        (liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) : Engine.TComp tspec _) := rfl
    have hrun : ((liftM ((QueryImpl.liftTarget (StateT σ ProbComp) (QueryImpl.ofLift unifSpec ProbComp) + oimpl)
        (.inl t)) : StateT σ ProbComp (unifSpec.Range t))).run st =
        ((liftM (OracleSpec.query t) : ProbComp _) >>= fun u => pure (u, st)) := rfl
    rw [hq, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    rw [hrun]; simp only [bind_assoc, pure_bind, ih]

theorem realGS_epMgmt (sc : SC) (g : GSv) (Δ qep : ℕ) (P : Party) (bad : Bool) :
    (realGS sc g).epMgmt Δ qep P bad = (g.epMgmt Δ qep P bad).map (realGS sc) := by
  unfold epMgmt; dsimp only
  cases bad <;> by_cases h1 : P.sendsIn (g.epoch P + 1) = true <;>
    by_cases h2 : qep < g.epoch P + 1 <;> by_cases h3 : qep < g.epoch P <;>
    by_cases h4 : healedBy g.tL Δ (g.epoch P) = true <;>
    simp [safeCh, leak, realGS, h1, h2, h3, h4]

theorem vSend_same_epoch {P : Party} {m : M} {r : Option CCoins} {s : GS} {es : ES} {sc : SC}
    (hs : S9 s es sc) (hnsend : P.sendsIn (es.g.epoch P + 1) = false) :
    let h : Header T := (es.g.epoch P, (es.g.st P).curCkaMsg)
    let vS_e : Option SS × E :=
      match (es.g.st P).vS with
      | some v => (some (fs.send v h m).1, (fs.send v h m).2)
      | none => (none, default)
    (∀ coins, send cka prng fs (s.st P) m coins = ({ s.st P with vS := vS_e.1 }, (h, vS_e.2))) ∧
    ((liftH (vSend hk9 es.g P (es.g.st P) m none r)).run es =
      pure (some ({ es.g.st P with vS := vS_e.1 }, (h, vS_e.2)), es)) := by
  intro h vS_e; obtain ⟨hid_r, htcur_r, _, _, hTcur_r, hvS_r⟩ := r_fields cka Δcka tL P hs
  constructor
  · intro _; unfold send; dsimp only [vS_e]
    rw [show (s.st P).id.sendsIn ((s.st P).tcur + 1) = false by rw [hid_r, htcur_r, hnsend]]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hvS : (es.g.st P).vS with
    | none => rw [hvS_r.trans hvS]; simp only [htcur_r, hTcur_r, h, Prod.mk.injEq, and_true]; cases hp : s.st P; simp_all
    | some _ => rw [hvS_r.trans hvS]; simp [htcur_r, hTcur_r, h]
  · unfold vSend; dsimp only [vS_e]
    rw [show (es.g.st P).id.sendsIn ((es.g.st P).tcur + 1) = false by rw [hs.st_id P, hs.st_tcur P, hnsend]]
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, liftH_run]
    cases hvS : (es.g.st P).vS with
    | none => have ht := hs.st_tcur P; simp only [StateT.run_pure, pure_bind, ht, h]; congr 3; cases hp : es.g.st P; simp_all
    | some _ => simp [hooksCKA, hvS, hs.st_tcur P, h]

theorem send_new_eq {P : Party} {m : M} {coins : CCoins} {s : GS} {es : ES} {sc : SC}
    (hs : S9 s es sc) (hsend : P.sendsIn (es.g.epoch P + 1) = true) :
    let t := es.g.epoch P + 1
    let c_cka := cka.send (s.st P).γ coins
    let p := prng.up (es.g.st P).root c_cka.2.2
    let ss := fs.initSender p.2
    let h : Header T := (t, some c_cka.2.1)
    let out_fs := fs.send ss h m
    let st_r' : PS :=
      { s.st P with tcur := t, γ := c_cka.1, curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 }
    send cka prng fs (s.st P) m coins = (st_r', (h, out_fs.2)) := by
  intro t c_cka p ss h out_fs st_r'; obtain ⟨hid_r, htcur_r, hroot_r, _⟩ := r_fields cka Δcka tL P hs
  unfold send; simp [hid_r, htcur_r, hroot_r, hsend, t, c_cka, p, ss, h, out_fs, st_r']

abbrev vSendOut (P : Party) (m : M) (s : GS) (es : ES) (sc : SC) (coins : CCoins) :
    (Option (PSv × (Header T × E)) × ES) × SC :=
  let t := es.g.epoch P + 1
  let c_cka := cka.send (s.st P).γ coins
  let p := prng.up (es.g.st P).root c_cka.2.2
  let h : Header T := (t, some c_cka.2.1)
  let out_fs := fs.send (fs.initSender p.2) h m
  let γv' : Option Γ := if isLocal tL Δcka t then some c_cka.1 else none
  let st_v' : PSv :=
    { es.g.st P with tcur := t, γ := γv', curCkaMsg := some c_cka.2.1, root := p.1, vS := some out_fs.1 }
  let h' : CKAState T I := { cache := update es.h.cache t (some (c_cka.2.1, c_cka.2.2)) }
  let sc' : SC := if isLocal tL Δcka (es.g.epoch P) then sc else sc.afterSend P c_cka.1 c_cka.2.1
  ((some (st_v', (h, out_fs.2)), { es with h := h' }), sc')

local notation "vSO" => vSendOut cka prng fs Δcka tL

private theorem nonlocal_send_ctx {P : Party} {l : ℕ} {s : GS} {es : ES} {sc : SC}
    (hs : S9 s es sc) (htL : tL = some l) (hsend : P.sendsIn (es.g.epoch P + 1) = true)
    (hloc : isLocal tL Δcka (es.g.epoch P) = false) :
    (es.g.st P).γ = none ∧ sc.epoch P = es.g.epoch P ∧ sc.canSend P = true ∧ sc.st P = (s.st P).γ := by
  have hγ := hs.γ_eq P; simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hγ
  have hloc' : es.g.epoch P < l + 2 + Δcka := by simpa [isLocal, htL] using hloc
  have heq := hs.epoch_eq_of_sendsIn_succ hsend
  have hsc_P : sc.epoch P = es.g.epoch P := by rw [hs.sc_epoch l htL P]; omega
  have hsc_Po : sc.epoch P.other = es.g.epoch P := by rw [hs.sc_epoch l htL P.other, ← heq]; omega
  exact ⟨hγ, hsc_P, by simp [CKA.GameState.canSend, hsc_P, hsc_Po, hsend],
    by rw [hs.s_eq]; simp [realGS, realVP, hγ]⟩

theorem vSend_new_local {P : Party} {m : M} {r : Option CCoins}
    {s₁ : GSv} {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (hsend : P.sendsIn (es.g.epoch P + 1) = true) (hloc : isLocal tL Δcka (es.g.epoch P) = true) :
    vS9 s₁ P m r es sc =
      ((match r with | none => $ᵗ CCoins | some c => pure c) >>= fun coins => pure (vSO P m s es sc coins)) := by
  have hγ := hs.γ_eq P; simp only [hloc, ↓reduceIte] at hγ
  have hloc_t : isLocal tL Δcka (es.g.epoch P + 1) = true := by
    rcases htL : tL with _ | l
    · rfl
    · simp only [isLocal, htL, decide_eq_true_eq] at hloc ⊢; omega
  unfold vSend; simp only [hs.st_id P, hs.st_tcur P, hsend, ↓reduceIte, hooksCKA, hγ, cacheC, liftH_run]
  cases r with
  | some _ => simp [vSendOut, hs.st_id P, hloc, hloc_t]
  | none => srun [vSendOut, hs.st_id P, simulateQ_sampleT_run, hloc, hloc_t, ↓reduceIte]

theorem vSend_new_nonlocal_none {P : Party} {m : M} {s₁ : GSv} {s : GS} {es : ES} {sc : SC}
    (hs : S9 s es sc) (hsend : P.sendsIn (es.g.epoch P + 1) = true)
    (hloc : isLocal tL Δcka (es.g.epoch P) = false) :
    vS9 s₁ P m none es sc =
      (($ᵗ CCoins : ProbComp CCoins) >>= fun coins => pure (vSO P m s es sc coins)) := by
  cases htL : tL with
  | none => simp [isLocal, htL] at hloc
  | some l =>
    subst htL
    obtain ⟨hγ, hsc_P, hcan, hstP⟩ := nonlocal_send_ctx cka Δcka (some l) tStar hs rfl hsend hloc
    unfold vSend; simp only [hs.st_id P, hs.st_tcur P, hsend, ↓reduceIte, hooksCKA, hγ, cacheC, liftH_run, liftC]
    by_cases htH : es.g.epoch P + 1 = healEpoch (some l)
    all_goals
      first
      | (have heq_tH : sc.epoch P + 1 = healEpoch (some l) := by rw [hsc_P]; exact htH
         cka9 [eq_true htH, ↓reduceIte, hcan, heq_tH, bne_self_eq_false, Bool.not_true,
           Bool.or_self, Bool.false_eq_true, hs.sc_b, hstP])
      | (have hne_tH : (sc.epoch P + 1 == healEpoch (some l)) = false := by rw [hsc_P, beq_eq_false_iff_ne]; exact htH
         cka9 [eq_false htH, ↓reduceIte, hcan, hne_tH, Bool.not_true, Bool.or_self, Bool.false_eq_true, hstP])
      refine bind_congr fun coins => ?_
      by_cases hloc_t : isLocal (some l) Δcka (es.g.epoch P + 1) = true
      · have htH_le : healEpoch (some l) + Δcka ≤ es.g.epoch P + 1 := by simpa [isLocal, healEpoch] using hloc_t
        have hfin : (sc.afterSend P (cka.send (s.st P).γ coins).1 (cka.send (s.st P).γ coins).2.1).finished Δcka (healEpoch (some l)) P = true := by
          simp only [CKA.GameState.finished, CKA.GameState.afterSend, update_self, hsc_P, decide_eq_true_eq]; exact htH_le
        have hafter_st : (sc.afterSend P (cka.send (s.st P).γ coins).1 (cka.send (s.st P).γ coins).2.1).st P =
            (cka.send (s.st P).γ coins).1 := by simp [CKA.GameState.afterSend]
        simp [vSendOut, hs.st_id P, htH_le, hloc_t, hloc, liftC, CKA.corrQuery, QueryImpl.add_apply, CKA.corrImpl, hfin, hafter_st]
      · have htH_lt : ¬(healEpoch (some l) + Δcka ≤ es.g.epoch P + 1) := by simpa [isLocal, healEpoch] using hloc_t
        simp [vSendOut, hs.st_id P, htH_lt, hloc_t, hloc]

theorem vSend_new_nonlocal_some_le {P : Party} {m : M} {coins : CCoins} {l : ℕ}
    {s₁ : GSv} {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc) (htL : tL = some l)
    (hsend : P.sendsIn (es.g.epoch P + 1) = true) (hle : es.g.epoch P + 1 ≤ l) :
    vS9 s₁ P m (some coins) es sc = pure (vSO P m s es sc coins) := by
  have hloc : isLocal tL Δcka (es.g.epoch P) = false := by simp only [isLocal, htL, decide_eq_false_iff_not]; omega
  have hloc_t : isLocal tL Δcka (es.g.epoch P + 1) = false := by simp only [isLocal, htL, decide_eq_false_iff_not]; omega
  have htH_lt : ¬((Mode.mk true tL tStar).tH + Δcka ≤ es.g.epoch P + 1) := by simp only [Mode.tH, healEpoch, htL]; omega
  obtain ⟨hγ, hsc_P, hcan, hstP⟩ := nonlocal_send_ctx cka Δcka tL tStar hs htL hsend hloc
  have hbad_ok : ¬(healEpoch tL < sc.epoch P + 1 + 2) := by simp only [hsc_P, healEpoch, htL]; omega
  unfold vSend
  simp [vSendOut, hs.st_id P, hs.st_tcur P, hsend, hooksCKA, hγ, cacheC, liftH_run, liftC,
    CKA.sendWithAdversaryCoinsQuery, QueryImpl.add_apply, CKA.oracleImpl,
    CKA.sendWithAdversaryCoinsImpl, hcan, hbad_ok, hstP, htH_lt, hloc, hloc_t]

theorem vSend_new_nonlocal_some_gt {P : Party} {m : M} {coins : CCoins} {l : ℕ}
    {s₁ : GSv} {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc) (htL : tL = some l)
    (hsend : P.sendsIn (es.g.epoch P + 1) = true)
    (hloc : isLocal tL Δcka (es.g.epoch P) = false) (hgt : l < es.g.epoch P + 1) :
    vS9 s₁ P m (some coins) es sc = pure ((none, es), sc) := by
  obtain ⟨hγ, hsc_P, _, _⟩ := nonlocal_send_ctx cka Δcka tL tStar hs htL hsend hloc
  have hbad_f : healEpoch tL < sc.epoch P + 1 + 2 := by simp only [hsc_P, healEpoch, htL]; omega
  unfold vSend
  simp [hs.st_id P, hs.st_tcur P, hsend, hooksCKA, hγ, liftH_run, liftC,
    CKA.sendWithAdversaryCoinsQuery, QueryImpl.add_apply, CKA.oracleImpl,
    CKA.sendWithAdversaryCoinsImpl, hbad_f]

theorem transmitImpl_run_eq {P : Party} {m : M} {r : Option CCoins}
    {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc) (hw : es.g.win = false) :
    ((transmitImpl sch9 (2 + Δcka) qep (P, m, r)).run s) =
      ((match r with | none => $ᵗ CCoins | some c => pure c) >>= fun coins =>
        match es.g.epMgmt (2 + Δcka) qep P r.isSome with
        | none => pure (none, s)
        | some s₁ =>
          let out := send cka prng fs (s.st P) m coins
          pure (some out.2,
            (realGS sc s₁).record (2 + Δcka) P out.1 ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, out.2⟩ false)) := by
  have hwin : s.win = false := by rw [hs.s_eq]; exact hw
  have hep : ∀ bad, s.epMgmt (2 + Δcka) qep P bad = (es.g.epMgmt (2 + Δcka) qep P bad).map (realGS sc) :=
    fun _ => by rw [hs.s_eq, realGS_epMgmt]
  have hst1 : ∀ bad s₁, es.g.epMgmt (2 + Δcka) qep P bad = some s₁ → realVP (sc.st P) (s₁.st P) = s.st P := by
    intro _ s₁ h1
    have hst_eq : s₁.st = es.g.st := by
      unfold epMgmt at h1; split_ifs at h1 <;> (injection h1 with h1; subst h1; simp [leak])
    rw [hs.s_eq]; simp [realGS, hst_eq]
  unfold transmitImpl samIfNec
  cases r with
  | none =>
    srun [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, monadLift_self, Option.isSome_none, hep false]
    refine bind_congr fun _ => ?_
    cases h1 : es.g.epMgmt (2 + Δcka) qep P false with
    | none => simp
    | some _ => simp [realGS, hst1 false _ h1, scheme]
  | some _ =>
    srun [hwin, Bool.false_eq_true, ↓reduceIte, StateT.run_monadLift, monadLift_self, Option.isSome_some, hep true]
    cases h1 : es.g.epMgmt (2 + Δcka) qep P true with
    | none => simp
    | some _ => simp [realGS, hst1 true _ h1, scheme]

private theorem doomed_abort_eq {α : Type} {s' : GS} {es' : ES} {sc' : SC} (k₁ k₂ : AC α)
    (hd : DoomedAuth tL tStar s') (hab : es'.abort = true) :
    𝒟[rl9 k₁ s'] = 𝒟[rr9 k₂ es' sc'] :=
  (evalDist_runL_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar k₁ s' hd).trans
    (evalDist_runR_eq_pure_false_of_abort hk9 (2 + Δcka) qep fs.maxSkip (Config.auth tStar)
      ⟨true, tL, tStar⟩ (CKA.oracleImpl cka Δcka (healEpoch tL)) k₂ es' sc' hab).symm

private theorem step_corr {α : Type} (P : Party) (k : Option PS → AC α)
    {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (ih : ∀ u {s' es' sc'}, S9 s' es' sc' → 𝒟[rl9 (k u) s'] = 𝒟[rr9 (k u) es' sc']) :
    𝒟[(corrImpl (St := PS) (Msg := M) (C := Header T × E) P).run s >>= fun r => rl9 (k r.1) r.2] =
      𝒟[((simulateQ cImpl9 ((corrE hk9 ⟨true, tL, tStar⟩ P).run es)).run sc) >>=
        fun r => rr9 (k r.1.1) r.1.2 r.2] := by
  dsimp only [corrImpl, corrE]
  have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
  have hca : s.corrAllowed P = es.g.corrAllowed P := by rw [hs.s_eq]; rfl
  srun [hs.no_abort, Bool.false_or, hwin, hca]
  by_cases hguard : (es.g.win || !es.g.corrAllowed P) = true
  · simp [hguard, ih none hs]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hwin_f : es.g.win = false := by cases hw : es.g.win <;> simp_all
    by_cases hd : ((Policy.mk true tL tStar).leakDoom es.g (es.g.afterCorr P) ||
        (Policy.mk true tL tStar).corrDoom es.g P) = true
    · srun [hd, ↓reduceIte, abortE]
      exact doomed_abort_eq cka prng fs lam Δcka qep tL tStar _ _ (hs.doomed_of_corr_doom hwin_f hd) rfl
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hd) with ⟨hld, hcd⟩
      have hγ := hs.γ_eq P
      by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
      · simp only [hloc, ↓reduceIte] at hγ
        have hst_eq : realParty (es.g.st P) (s.st P).γ (es.g.st P).root (es.g.st P).vS (es.g.st P).vR = s.st P := by
          rw [hs.s_eq]; rfl
        srun [hooksCKA, hγ, liftH_run, hst_eq]; exact ih (some (s.st P)) (hs.sync9_corr P)
      · simp only [hloc, Bool.false_eq_true, ↓reduceIte] at hγ
        rcases htL : tL with _ | l
        · simp [isLocal, htL] at hloc
        · have hloc' : es.g.epoch P < l + 2 + Δcka := by simp [isLocal, htL] at hloc; exact hloc
          have hall' : sc.allowCorr (healEpoch tL) = true := by
            simpa [htL, healEpoch] using hs.allowCorr_of_corr htL hloc' hld hcd
          have hst_eq : realParty (es.g.st P) (sc.st P) (es.g.st P).root (es.g.st P).vS (es.g.st P).vR = s.st P := by
            rw [hs.s_eq]; simp [realGS, realVP, realParty, hγ]
          cka9 [hγ, hall', Bool.true_or, ↓reduceIte, hst_eq, ← htL]
          exact ih (some (s.st P)) (hs.sync9_corr P)

private theorem step_deliver {α : Type} (P : Party) (c : Header T × E) (k : Option (RecvResult M) → AC α)
    {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (ih : ∀ u {s' es' sc'}, S9 s' es' sc' → 𝒟[rl9 (k u) s'] = 𝒟[rr9 (k u) es' sc']) :
    𝒟[(deliverImpl sch9 (Config.auth tStar) (P, c)).run s >>= fun r => rl9 (k r.1) r.2] =
      𝒟[((simulateQ cImpl9 ((deliverE hk9 fs.maxSkip (Config.auth tStar) (P, c)).run es)).run sc) >>=
        fun r => rr9 (k r.1.1) r.1.2 r.2] := by
  dsimp only [deliverImpl, deliverE, Config.auth]
  have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
  have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hs.s_eq]; rfl
  have hch_eq : s.chall = es.g.chall := by rw [hs.s_eq]; rfl
  srun [hs.no_abort, Bool.false_or, hwin, hin_eq]
  by_cases hw : es.g.win = true
  · simp [hw, ih none hs]
  · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    cases hin : es.g.inTransit P.other c with
    | none => simp [hin, ih none hs]
    | some r =>
      simp only [hin]
      obtain ⟨hmem, hsnd, hct⟩ := mem_trans_of_inTransit hin
      obtain ⟨ht_ep, hsnd_sends, hle_snd, hTcur⟩ := hs.trans_inv r hmem
      have hpos_c : r.pos.epoch = c.1.1 := by rw [← hct, ht_ep]
      have hnsend : P.sendsIn c.1.1 = false := by
        have h1 : P.other.sendsIn c.1.1 = true := by rw [← hpos_c, ← hsnd]; exact hsnd_sends
        rw [sendsIn_other, Bool.not_eq_true'] at h1; exact h1
      have hle_P1 : c.1.1 ≤ es.g.epoch P + 1 := by
        have hle_other : c.1.1 ≤ es.g.epoch P.other := by rw [← hpos_c, ← hsnd]; exact hle_snd
        have hle2 := hs.epoch_le P.other; rw [Party.other_other] at hle2; omega
      by_cases hstep : c.1.1 = es.g.epoch P + 1
      · have heq_other := hs.epoch_eq_of_deliver_step hmem hsnd (by rw [hct]; exact hstep)
        obtain ⟨T_t, I_t, hcache, hT_other, hl_msg, hI, hagr⟩ := hs.cka_step P heq_other
        have hcT : c.1.2 = some T_t := by rw [← hct, hTcur (by rw [hsnd]; omega), hsnd, hT_other]
        obtain ⟨hrcvL, hrcvR⟩ := vRecv_new_honest cka prng fs Δcka tL tStar (rec := some r) hs hnsend hstep hcT (by rwa [hstep, heq_other]) hI
        dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; srun
        rcases hfs : fs.receive (fs.initReceiver (prng.up (es.g.st P).root I_t).2) c.1 c.2 with _ | ⟨v', i', m'⟩
        · simp [hfs, ih (some .rejected) hs]
        · have hpos_ep : r.pos.epoch = es.g.epoch P + 1 := by omega
          have hcom := commitE_new cka prng fs Δcka tL tStar (prng.up (es.g.st P).root I_t).1
            (update (es.g.st P).vR c.1.1 (some v')) hs hpos_ep heq_other T_t hl_msg
          have hsync := hs.sync9_accept_new (prng.up (es.g.st P).root I_t).1
            (update (es.g.st P).vR c.1.1 (some v')) hpos_ep heq_other (hpos_c ▸ hnsend) T_t hagr
          dsimp only at hcom hsync; rw [hpos_c] at hcom hsync
          srun [hfs, hcom, hch_eq]; exact ih _ hsync
      · obtain ⟨hrcvL, hrcvR⟩ := vRecv_same_epoch cka prng fs Δcka tL tStar (rec := some r) hs hnsend (by omega)
        dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; srun
        rcases hv : (es.g.st P).vR c.1.1 with _ | v
        · simp [hv, ih (some .rejected) hs]
        · simp only [hv]
          rcases hfs : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
          · simp [hfs, ih (some .rejected) hs]
          · have hcom := commitE_same cka prng fs Δcka tL tStar (P := P)
              (new := { es.g.st P with vR := update (es.g.st P).vR c.1.1 (some v') })
              (pos := r.pos) (es := es) (sc := sc) rfl
            srun [hfs, hcom, hch_eq]; exact ih _ (hs.sync9_accept_same _ (by omega))

private theorem step_inject {α : Type} (P : Party) (c : Header T × E) (k : Option (RecvResult M) → AC α)
    {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (ih : ∀ u {s' es' sc'}, S9 s' es' sc' → 𝒟[rl9 (k u) s'] = 𝒟[rr9 (k u) es' sc']) :
    𝒟[(injectImpl sch9 (2 + Δcka) qep (Config.auth tStar) (P, c)).run s >>= fun r => rl9 (k r.1) r.2] =
      𝒟[((simulateQ cImpl9 ((injectE hk9 (2 + Δcka) qep (Config.auth tStar) (P, c)).run es)).run sc) >>=
        fun r => rr9 (k r.1.1) r.1.2 r.2] := by
  dsimp only [injectImpl, injectE, Config.auth]
  have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
  have hin_eq : s.inTransit P.other c = es.g.inTransit P.other c := by rw [hs.s_eq]; rfl
  have hsafe_eq : s.safeInj (2 + Δcka) = es.g.safeInj (2 + Δcka) := by rw [hs.s_eq]; rfl
  have htriv_eq : ∀ pos, s.trivial (2 + Δcka) pos = es.g.trivial (2 + Δcka) pos := fun _ => by rw [hs.s_eq]; rfl
  have hrej := ih (some .rejected) hs; have hwin_t := ih (some .rejected) (hs.sync9_win true)
  srun [hs.no_abort, Bool.false_or, hwin, hin_eq, hsafe_eq]
  by_cases hcond : (es.g.win || (es.g.inTransit P.other c).isSome || !es.g.safeInj (2 + Δcka)) = true
  · simp [hcond, ih none hs]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hsafe : es.g.safeInj (2 + Δcka) = true := by cases h : es.g.safeInj (2 + Δcka) <;> simp_all
    by_cases hguard : (P.sendsIn c.1.1 || decide (es.g.epoch P + 1 < c.1.1)) = true
    · obtain ⟨hrcvL, hrcvR⟩ := vRecv_guard_true cka prng fs Δcka tL tStar (rec := none) hs hguard
      dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp [hrej]
    · have hnsend : P.sendsIn c.1.1 = false := by cases h : P.sendsIn c.1.1 <;> simp_all
      have hle_P1 : c.1.1 ≤ es.g.epoch P + 1 := by simp [hnsend] at hguard; omega
      by_cases hstep : c.1.1 = es.g.epoch P + 1
      · have htriv_f : ∀ i', es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = false :=
          fun _ => hs.trivial_false_of_safeInj (P := P) hsafe (by dsimp; omega)
        cases hc2 : c.1.2 with
        | none =>
          obtain ⟨hrcvL, hrcvR⟩ := vRecv_new_none cka prng fs Δcka tL tStar (rec := none) hs hnsend hstep hc2
          dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; simp [hrej]
        | some Tn =>
          have hpair :
              (∃ (rs : RS) (st_r' : RS → PS) (st_v' : RS → PSv),
                receive cka prng fs (s.st P) c =
                  (match fs.receive rs c.1 c.2 with | none => none | some (v', i, m) => some (st_r' v', c.1.1, i, m)) ∧
                (liftH (vRecv hk9 es.g P (es.g.st P) c none)).run es =
                  pure (some (match fs.receive rs c.1 c.2 with | none => none | some (v', i, m) => some (st_v' v', c.1.1, i, m)), es)) ∨
              ((∀ Tc Ik, es.h.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn) ∧
                ((c.1.1 = tStar ∧ isLocal tL Δcka (es.g.epoch P) = false) ∨ c.1.1 ≠ tStar)) := by
            by_cases hhon_ex : ∃ I_t, es.h.cache c.1.1 = some (Tn, I_t)
            · rcases hhon_ex with ⟨I_t, hcache'⟩
              have hle_max : c.1.1 ≤ max (es.g.epoch .A) (es.g.epoch .B) := by
                by_contra hgt; have := hs.cache_gt c.1.1 (by omega); rw [this] at hcache'; nomatch hcache'
              have heq_other : es.g.epoch P + 1 = es.g.epoch P.other := by
                have hle2 := hs.epoch_le P.other; rw [Party.other_other] at hle2
                cases P <;> simp [Party.other] at hle_max hstep hle2 ⊢ <;> omega
              obtain ⟨T_t, I_t', hcache_step, _, _, hI, _⟩ := hs.cka_step P heq_other
              rw [← heq_other, ← hstep, hcache'] at hcache_step
              injection hcache_step with hpair; injection hpair with hT_eq hI_eq; subst hT_eq hI_eq
              exact Or.inl ⟨_, _, _, vRecv_new_honest cka prng fs Δcka tL tStar (rec := none) hs hnsend hstep hc2 hcache' hI⟩
            · have hhon : ∀ Tc Ik, es.h.cache c.1.1 = some (Tc, Ik) → Tc ≠ Tn := fun _ Ik hc heq => hhon_ex ⟨Ik, heq ▸ hc⟩
              by_cases htStar : c.1.1 = tStar
              · by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
                · exact Or.inl ⟨_, _, _, vRecv_new_dishonest_tStar_local cka prng fs Δcka tL tStar (rec := none) hs hnsend hstep hc2 hhon htStar hloc⟩
                · exact Or.inr ⟨hhon, Or.inl ⟨htStar, Bool.eq_false_iff.mpr hloc⟩⟩
              · exact Or.inr ⟨hhon, Or.inr htStar⟩
          rcases hpair with ⟨rs, st_r', st_v', hrcvL, hrcvR⟩ | ⟨hhon, ⟨htStar, hloc⟩ | htStar⟩
          · dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; srun
            rcases hfs : fs.receive rs c.1 c.2 with _ | ⟨v', i', m'⟩
            · simp [hfs, hrej]
            · simp only [hfs, htriv_eq, htriv_f, Bool.false_eq_true, ↓reduceIte]
              by_cases hqep : qep + 1 < c.1.1
              · simp [hqep, hrej]
              · simp only [hqep, ↓reduceIte]; by_cases hfull : (c.1.1 == tStar) = true
                · srun [hfull, ↓reduceIte]; exact hwin_t
                · simp [hfull, hrej]
          · have hd4 := (hs.doomed4_or_local_of_safeInj_tStar (P := P) hsafe (by omega)).resolve_left (by simp [hloc])
            have hrcvR := vRecv_new_dishonest_tStar_nonlocal cka prng fs Δcka tL tStar (rec := none) hs hnsend hstep hc2 hhon htStar hloc
            rw [StateT.run_bind, hrcvR]; srun [abortE]
            have hrun : 𝒟[(injectImpl sch9 (2 + Δcka) qep (Config.auth tStar) (P, c)).run s >>= fun r => rl9 (k r.1) r.2] =
                𝒟[(pure false : ProbComp Bool)] :=
              evalDist_bind_eq_pure_false _ _ fun ⟨u, _⟩ hm =>
                evalDist_runL_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar (k u) _
                  (doomedAuth_oracleImpl sch9 (by omega) tL tStar (.inr (.inl (.inr (P, c))))
                    (Or.inr (Or.inr (Or.inr hd4))) hm)
            dsimp only [injectImpl, Config.auth] at hrun
            simp only [hwin, hin_eq, hsafe_eq, hcond, Bool.false_eq_true, ↓reduceIte,
              StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind] at hrun
            exact hrun.trans (evalDist_runR_eq_pure_false_of_abort hk9 (2 + Δcka) qep fs.maxSkip (Config.auth tStar)
              ⟨true, tL, tStar⟩ (CKA.oracleImpl cka Δcka (healEpoch tL)) (k none) { es with abort := true } sc rfl).symm
          · have hrcvR := vRecv_new_dishonest_ne cka prng fs Δcka tL tStar (rec := none) hs hnsend hstep hc2 hhon htStar
            rw [StateT.run_bind, hrcvR]; srun; dsimp only [scheme]
            rcases hrcvL : receive cka prng fs (s.st P) c with _ | ⟨_, _, _, _⟩
            · simp [hrcvL, hrej]
            · have ht' := receive_t_eq cka prng fs hrcvL; subst ht'
              simp only [hrcvL, htriv_eq, htriv_f, beq_false_of_ne htStar, Bool.false_eq_true, ↓reduceIte]
              by_cases hqep : qep + 1 < c.1.1 <;> simp [hqep, hrej]
      · have hle_P : c.1.1 ≤ es.g.epoch P := by omega
        obtain ⟨hrcvL, hrcvR⟩ := vRecv_same_epoch cka prng fs Δcka tL tStar (rec := none) hs hnsend hle_P
        dsimp only [scheme]; rw [hrcvL, StateT.run_bind, hrcvR]; srun
        rcases hv : (es.g.st P).vR c.1.1 with _ | v
        · simp [hv, hrej]
        · simp only [hv]; rcases hfs : fs.receive v c.1 c.2 with _ | ⟨v', i', m'⟩
          · simp [hfs, hrej]
          · simp only [hfs]
            by_cases hqep : qep + 1 < c.1.1
            · simp [hqep, hrej]
            · simp only [hqep, ↓reduceIte, htriv_eq]
              by_cases htriv : es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
              · have hcom := commitE_same cka prng fs Δcka tL tStar (P := P)
                  (new := { es.g.st P with vR := update (es.g.st P).vR c.1.1 (some v') })
                  (pos := ⟨P.other, c.1.1, i'⟩) (es := es) (sc := sc) rfl
                srun [htriv, ↓reduceIte, hcom]; exact ih _ (hs.sync9_accept_same _ (pos := ⟨P.other, c.1.1, i'⟩) hle_P)
              · simp only [htriv, Bool.false_eq_true, ↓reduceIte]
                by_cases hfull : (c.1.1 == tStar) = true
                · srun [hfull, ↓reduceIte]; exact hwin_t
                · simp [hfull, hrej]

private theorem step_transmit {α : Type} (P : Party) (m : M) (r : Option CCoins)
    (k : Option (Header T × E) → AC α) {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc)
    (ih : ∀ u {s' es' sc'}, S9 s' es' sc' → 𝒟[rl9 (k u) s'] = 𝒟[rr9 (k u) es' sc']) :
    𝒟[(transmitImpl sch9 (2 + Δcka) qep (P, m, r)).run s >>= fun r => rl9 (k r.1) r.2] =
      𝒟[((simulateQ cImpl9 ((transmitE hk9 (2 + Δcka) qep ⟨true, tL, tStar⟩ (P, m, r)).run es)).run sc) >>=
        fun r => rr9 (k r.1.1) r.1.2 r.2] := by
  by_cases hw : es.g.win = true
  · have hwin : s.win = true := by rw [hs.s_eq]; exact hw
    dsimp only [transmitImpl, transmitE]; simp [hs.no_abort, hw, hwin, ih none hs]
  · have hw_f : es.g.win = false := Bool.eq_false_iff.mpr hw
    rw [transmitImpl_run_eq cka prng fs lam Δcka qep tL tStar hs hw_f]
    dsimp only [transmitE]; srun [hs.no_abort, hw_f, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    let rComp : ProbComp CCoins := match r with | none => $ᵗ CCoins | some c => pure c
    change 𝒟[rComp >>= _] = _
    cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
    | none => srun [OracleComp.evalDist_bind_const]; exact ih none hs
    | some s₁ =>
      have hs₁_st : s₁.st = es.g.st := by
        unfold epMgmt at hep; split_ifs at hep <;> (injection hep with hep; subst hep; simp [leak])
      by_cases hld : (Policy.mk true tL tStar).leakDoom es.g s₁ = true
      · srun [hld, ↓reduceIte, abortE]
        exact (evalDist_bind_eq_pure_false _ _ fun coins _ =>
          evalDist_runL_eq_pure_false_of_doomed cka prng fs lam Δcka qep tL tStar _ _
            (hs.doomed_of_leakDoom_epMgmt hw_f hep hld _ m _ false)).trans
          (evalDist_runR_eq_pure_false_of_abort hk9 (2 + Δcka) qep fs.maxSkip (Config.auth tStar)
            ⟨true, tL, tStar⟩ (CKA.oracleImpl cka Δcka (healEpoch tL)) (k none) { es with abort := true } sc rfl).symm
      · simp only [hld, Bool.false_eq_true, ↓reduceIte, hs₁_st]
        have hld_f : (Policy.mk true tL tStar).leakDoom es.g s₁ = false := Bool.eq_false_iff.mpr hld
        by_cases hsend : P.sendsIn (es.g.epoch P + 1) = true
        · have hq : ¬qep < es.g.epoch P + 1 := fun hq => by simp [epMgmt, hsend, hq] at hep
          have ⟨hs₁_ep, hs₁_idx⟩ : s₁.epoch P = es.g.epoch P + 1 ∧ s₁.idx P = 0 := by
            unfold epMgmt at hep; simp only [hsend, hq, ↓reduceIte] at hep
            split_ifs at hep <;> (injection hep with hep; subst hep; simp [leak])
          have hsend_eq := fun coins => send_new_eq cka prng fs Δcka tL tStar (m := m) (coins := coins) hs hsend
          dsimp only at hsend_eq
          have hstep_new := fun coins => by
            have h := ih (some (send cka prng fs (s.st P) m coins).2)
              (hs.sync9_send_new prng fs hsend hep coins m false)
            rw [hsend_eq coins] at h; exact h
          have hok :
              (vS9 s₁ P m r es sc = (rComp >>= fun coins => pure (vSO P m s es sc coins))) ∨
              (∃ coins l, r = some coins ∧ tL = some l ∧ es.g.epoch P < l + 2 + Δcka ∧ l < es.g.epoch P + 1 ∧
                vS9 s₁ P m r es sc = pure ((none, es), sc)) := by
            by_cases hloc : isLocal tL Δcka (es.g.epoch P) = true
            · exact Or.inl (vSend_new_local cka prng fs Δcka tL tStar (m := m) (r := r) (s₁ := s₁) hs hsend hloc)
            · have hloc_f : isLocal tL Δcka (es.g.epoch P) = false := Bool.eq_false_iff.mpr hloc
              obtain ⟨l, htL⟩ : ∃ l, tL = some l := by cases h : tL <;> [simp [isLocal, h] at hloc_f; exact ⟨_, rfl⟩]
              have hloc' : es.g.epoch P < l + 2 + Δcka := by simpa [isLocal, htL] using hloc_f
              cases r with
              | none => exact Or.inl (vSend_new_nonlocal_none cka prng fs Δcka tL tStar (m := m) (s₁ := s₁) hs hsend hloc_f)
              | some coins =>
                by_cases hle : es.g.epoch P + 1 ≤ l
                · exact Or.inl (by simpa [rComp] using vSend_new_nonlocal_some_le cka prng fs Δcka tL tStar (m := m) (coins := coins) (s₁ := s₁) hs htL hsend hle)
                · exact Or.inr ⟨coins, l, rfl, htL, hloc', by omega,
                    vSend_new_nonlocal_some_gt cka prng fs Δcka tL tStar (m := m) (coins := coins) (s₁ := s₁) hs htL hsend hloc_f (by omega)⟩
          rcases hok with hrun_ok | ⟨coins, l, rfl, htL, hloc', hgt, hrun_abort⟩
          · rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hrun_ok]; srun [hs₁_ep, hs₁_idx]
            exact evalDist_bind_congr rComp _ _ fun coins => by rw [hsend_eq coins]; exact hstep_new coins
          · rw [StateT.run_bind, simulateQ_bind, StateT.run_bind, hrun_abort]; srun [rComp, abortE]
            exact doomed_abort_eq cka prng fs lam Δcka qep tL tStar _ _
              (hs.doomed4_of_sendBad_gt htL hloc' hsend hep hld_f hgt _ m _ false) rfl
        · have hnsend : P.sendsIn (es.g.epoch P + 1) = false := Bool.eq_false_iff.mpr hsend
          have hs₁_eq : s₁ = es.g := by
            unfold epMgmt at hep; simp only [hnsend, Bool.false_eq_true, ↓reduceIte] at hep
            split_ifs at hep; injection hep with hep; exact hep.symm
          subst hs₁_eq
          obtain ⟨hsendL, hsendR⟩ := vSend_same_epoch cka prng fs Δcka tL tStar (m := m) (r := r) hs hnsend
          have hreal_eq : realGS sc es.g = s := hs.s_eq.symm
          rw [StateT.run_bind, hsendR]; srun [hsendL, hreal_eq, OracleComp.evalDist_bind_const]
          exact ih _ (hs.sync9_send_same hnsend _ m _ false)

private theorem runL_eq_runR_of_sync {α : Type} (oa : AC α) {s : GS} {es : ES} {sc : SC} (hs : S9 s es sc) :
    𝒟[rl9 oa s] = 𝒟[rr9 oa es sc] := by
  induction oa using OracleComp.inductionOn generalizing s es sc with
  | pure _ =>
    have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
    have hok : authLosingConditionsAvoided (2 + Δcka) tL tStar s = authLosingConditionsAvoided (2 + Δcka) tL tStar es.g := by
      rw [hs.s_eq]; rfl
    simp [runL, runR, authOut, hs.no_abort, hwin, hok]
  | query_bind t k ih =>
    change 𝒟[rl9 (query (spec := ASpec) t >>= k) s] = 𝒟[rr9 (query (spec := ASpec) t >>= k) es sc]
    have hqL : rl9 (query (spec := ASpec) t >>= k) s =
        ((((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT GS ProbComp) +
          oracleImpl sch9 (2 + Δcka) qep (Config.auth tStar)) t).run s >>= fun res => rl9 (k res.1) res.2) := by
      simp [runL, StateT.run_bind, bind_assoc]
    have hqR : rr9 (query (spec := ASpec) t >>= k) es sc =
        (((simulateQ cImpl9 ((implE hk9 (2 + Δcka) qep fs.maxSkip (Config.auth tStar)
          ⟨true, tL, tStar⟩ t).run es)).run sc) >>= fun res => rr9 (k res.1.1) res.1.2 res.2) := by
      simp [runR, StateT.run_bind, bind_assoc]
    rw [hqL, hqR]
    rcases t with n | ((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
    · exact step_coins cka n (fun u => ih u hs)
    · exact step_transmit cka prng fs lam Δcka qep tL tStar P m r k hs @ih
    · have hwin : s.win = es.g.win := by rw [hs.s_eq]; rfl
      dsimp only [QueryImpl.add_apply, oracleImpl, implE, challImpl, challE, Config.auth]
      srun [hs.no_abort, Bool.false_or, hwin]
      by_cases hw : es.g.win = true
      · simp [hw, ih none hs]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
        cases r <;> srun [samIfNec, Option.isSome, StateT.run_monadLift, monadLift_self] <;>
          cases s.epMgmt (2 + Δcka) qep P _ <;> cases es.g.epMgmt (2 + Δcka) qep P _ <;>
          simp [OracleComp.evalDist_bind_const, ih none hs]
    · exact step_deliver cka prng fs lam Δcka qep tL tStar P c k hs @ih
    · exact step_inject cka prng fs lam Δcka qep tL tStar P c k hs @ih
    · exact step_corr cka prng fs lam Δcka qep tL tStar P k hs @ih

theorem sync9_init_none (hc : cka.Correct)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) none tStar = true) (kr : KR) (kc kc_ext : KC) :
    let out := prng.up (prng.init kr) lam
    let γv := mkParties (T := T) (some (cka.initA kc)) (some (cka.initB kc))
      out.1 (fs.initSender out.2) (fs.initReceiver out.2)
    let g₀ : Ctx (Option Γ) T Sig SS RS M E := { st := fun P => match P with | .A => γv.1 | .B => γv.2, b := false }
    Sync9 cka Δcka none tStar (initState sch9 (kr, kc) false)
      { g := g₀, h := {} } (CKA.initState cka kc_ext false) := by
  intro out γv g₀
  have h0 := Sync9.sync9_init prng fs lam hc hvg kr kc; dsimp only at h0
  exact { h0 with
    s_eq := by simp only [initState, scheme, realGS, g₀]; congr 1; funext P; cases P <;> rfl
    sc_b := rfl
    γ_eq := fun P => by dsimp only [g₀, γv, mkParties, initState, scheme, initParty]; cases P <;> simp [isLocal]
    sc_epoch := fun _ htL => by nomatch htL }

theorem lemma9_proof (hc : cka.Correct) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    authAdvantage sch9 (2 + Δcka) qep tL t A ≤
      𝒟[CKA.branch cka Δcka (healEpoch tL) false (redCKAAuth cka prng fs lam Δcka qep tL t A)] {true} := by
  by_cases hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true
  · apply le_of_eq; unfold authAdvantage; congr 1
    have hauth : authGame sch9 (2 + Δcka) qep tL t A =
        ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
          runL cka prng fs lam Δcka qep tL t A (initState sch9 (kr, kc) false)) := by
      unfold authGame CryptoGames.SM.run runL
      simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
        Function.comp_apply, pure_bind, bind_assoc]
    rw [hauth]
    cases htL : tL
    all_goals
      subst htL; unfold CKA.branch redCKAAuth runCKA engRun initCKA
      srun [StateT.run'_eq, simulateQ_sampleT_run, map_bind, Functor.map_map]
    · symm
      refine (evalDist_bind_congr ($ᵗ KC) _ (fun _ => $ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
          runL cka prng fs lam Δcka qep none t A (initState sch9 (kr, kc) false))
        fun kc_ext => evalDist_bind_congr _ _ _ fun kr => evalDist_bind_congr _ _ _ fun kc =>
          ((runL_eq_runR_of_sync cka prng fs lam Δcka qep none t A
            (sync9_init_none cka prng fs lam Δcka t hc hvg kr kc kc_ext)).trans
            (by simp only [runR, Mode.cfg, Mode.policy, bind_pure_comp, ↓reduceIte, map_pure]; rfl)).symm).trans
        (OracleComp.evalDist_bind_const ($ᵗ KC) _)
    · rw [OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
      exact evalDist_bind_congr _ _ _ fun kc => evalDist_bind_congr _ _ _ fun kr =>
        (runL_eq_runR_of_sync cka prng fs lam Δcka qep (some _) t A
          (Sync9.sync9_init prng fs lam hc hvg kr kc)).trans
          (by simp only [runR, Mode.cfg, Mode.policy, bind_pure_comp, ↓reduceIte, map_pure]; rfl)
  · have hvg_f : lastLeakGuessAdmissible (2 + Δcka) tL t = false := Bool.eq_false_iff.mpr hvg
    have hzero : authAdvantage sch9 (2 + Δcka) qep tL t A = 0 := by
      unfold authAdvantage authGame CryptoGames.SM.run
      exact evalDist_true_eq_zero_of_support _ _ fun _ _ => by simp [authLosingConditionsAvoided, hvg_f]
    rw [hzero]; exact bot_le

end CryptoGames.SM.Construction.AuthL9
