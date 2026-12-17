/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux -- proof-setup: allow-public-import
import VCVio.OracleComp.EvalDist.Measure

/-!
# Proof of Lemma 11 (Theorem 8, hop H2 → FS-AEAD)

**Checked by Lean.**

Proves ACD19 §5.3.2 Lemma 11 (`lemma11` in `SM/Theorem8.lean`), reducing `localAuthAt j` in `H2`
to `redFSAuth j` in the FS-AEAD game by hoisting session `j`'s uniform key sample and coupling with
the FS-AEAD oracle simulation.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.SM.Construction.AuthL11

open CryptoGames.SM.Construction
open Function (update update_self update_of_ne update_idem update_eq_self)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

local macro "srun" : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, Bool.false_eq_true, ↓reduceIte])

local macro "srun" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$xs,*, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, Bool.false_eq_true, ↓reduceIte])

local macro "ssupp" h:ident : tactic =>
  `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at $h:ident)

local macro "ssupp" h:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$xs,*, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
    StateT.run_pure, pure_bind, bind_assoc, simulateQ_bind, simulateQ_pure, support_pure,
    Set.mem_singleton_iff, Prod.mk.injEq, Bool.false_eq_true, ↓reduceIte] at $h:ident)

local macro "updP" P:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (intro Q; by_cases hQ : Q = $P:ident <;> simp [hQ, $xs,*]))

local macro "srunh" h:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$xs,*, StateT.run_bind, StateT.run_pure, run_liftH, bind_assoc, pure_bind,
    simulateQ_bind, simulateQ_pure] at $h:ident ⊢)

section HalfA

open Engine

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (mo : Mode)

local notation "LS" => LState T Sig K I
local notation "VPL" => VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)
local notation "CtxL" => Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E
local notation "ESL" => EStateL Γ T Sig SS RS M E K I
local notation "SMS" => SMSpec Γ T Sig SS RS M CCoins E
local notation "SMC" => SMComp Γ T Sig SS RS M CCoins E
local notation "SimL" => simulateQ lImpl
local notation "HkL" => hooksLocal cka prng fs mo
local notation "LHM" => HM nilSpec (LState T Sig K I)

@[expose] def lookupFLFixed (j : ℕ) (k_fs : K) (Ik : I) : LHM K := do
  let s ← get
  match s.table.lookup Ik with
  | some k => return k
  | none =>
    let k ← StateT.lift (sampleT K)
    let k_use := if s.sessions.length == j then k_fs else k
    modify fun s => { s with table := (Ik, k_use) :: s.table }
    return k_use

@[expose] def rootLFixed (j : ℕ) (k_fs : K) (t : ℕ) (Ik : I) (σ : Sig) : LHM (Sig × K × Option I) := do
  if mo.tStar < t then
    let p := prng.up σ Ik
    return (p.1, p.2, none)
  else if t = mo.tStar then
    if mo.tL.isSome && t = mo.tH then
      let Ir ← StateT.lift (sampleT I)
      let k ← StateT.lift (sampleT K)
      let s ← get
      let k_use := if decide (Ir ∉ s.sessions) && (s.sessions.length == j) then k_fs else k
      return ((prng.up σ Ir).1, k_use, some Ir)
    else
      let k ← lookupFLFixed j k_fs Ik
      return ((prng.up σ Ik).1, k, some Ik)
  else if mo.tL.isSome && t = mo.tH then
    let Ir ← StateT.lift (sampleT I)
    let p := prng.up σ Ir
    return (p.1, p.2, none)
  else
    let p := prng.up σ Ik
    return (p.1, p.2, none)

@[expose] def hooksLocalFixed (j : ℕ) (k_fs : K) :
    Hooks nilSpec (LS) Γ T Sig SS RS M E CCoins Γ Sig
      (SS × Option ℕ) (RS × Option ℕ) where
  startSend _ _ t γ σ r := do
    let coins ← match r with
      | some c => pure c
      | none => StateT.lift (sampleT CCoins)
    let c := cka.send γ coins
    let (σ', k, sid) ← rootLFixed prng mo j k_fs t c.2.2 σ
    let idx? ← regSessOf sid
    modify fun s => { s with cache := update s.cache t (some (c.2.1, σ', k, idx?)) }
    return some (c.1, c.2.1, σ', (fs.initSender k, idx?))
  startRecv _ _ t γ σ Tn := do
    let honest := match (← get).cache t with
      | some (Tc, σc, k, idx?) => if Tc = Tn then some (σc, k, idx?) else none
      | none => none
    match honest with
    | some (σc, k, idx?) =>
      return some (some ((cka.receive γ Tn).1, σc, (fs.initReceiver k, idx?)))
    | none =>
      if mo.auth && t = mo.tStar then
        if mo.tL.isSome && mo.tStar = mo.tH then return none
        let kk := cka.receive γ Tn
        let k' ← lookupFLFixed j k_fs kk.2
        let idx ← regSess kk.2
        return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
      else return some none
  fsSend _ _ _ ssv h m _ := do
    let o := fs.send ssv.1 h m
    return some ((o.1, ssv.2), o.2)
  fsRecv _ _ _ rsv h e _ := do
    match fs.receive rsv.1 h e with
    | none => return some none
    | some (rs', i, m) =>
      modify fun s => { s with lastIdx := rsv.2 }
      return some (some ((rs', rsv.2), i, m))
  commit _ _ _ new := pure (some new)
  reveal _ _ vp := do
    return some (realParty vp vp.γ vp.root (vp.vS.map Prod.fst) (fun t => (vp.vR t).map Prod.fst))

local notation "HkLF" => hooksLocalFixed cka prng fs mo

@[expose] def initLocalFixed (j : ℕ) (k_fs : K) :
    LHM (Option (VPL ×
      VPL)) := do
  let kr ← StateT.lift (sampleT KR)
  let kc ← StateT.lift (sampleT KC)
  let (σ, k, sid) ← rootLFixed prng mo j k_fs 0 lam (prng.init kr)
  let idx? ← regSessOf sid
  return some (mkParties (cka.initA kc) (cka.initB kc) σ
    (fs.initSender k, idx?) (fs.initReceiver k, idx?))

@[expose] def stepLFixed (j : ℕ) (k_fs : K) (q : (SMS).Domain)
    (esL : ESL) :
    ProbComp ((SMS).Range q × ESL) :=
  SimL
    ((implE (HkLF j k_fs) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esL)

@[expose] def runLocAtFixed (j : ℕ) (k_fs : K) (oa : SMC Bool)
    (esL : ESL) : ProbComp Bool := do
  let r ← SimL
    ((simulateQ (implE (HkLF j k_fs)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esL)
  pure (authOut (2 + Δcka) mo.policy r.2 && (r.2.h.lastIdx == some j))

local notation "StepL" => stepL cka prng fs Δcka qep mo
local notation "StepLF" => stepLFixed cka prng fs Δcka qep mo
local notation "RunLA" => runLocAt cka prng fs Δcka qep mo
local notation "RunLAF" => runLocAtFixed cka prng fs Δcka qep mo

/-- Local `H2` authenticity game restricted to session `j` with key fixed to `k_fs`. -/
@[expose] def localAuthAtFixed (j : ℕ) (k_fs : K) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) : ProbComp Bool := do
  let mo : Mode := ⟨true, tL, t⟩
  let (vs, h) ← SimL ((initLocalFixed cka prng fs lam mo j k_fs).run {})
  match vs with
  | none => return false
  | some (vA, vB) =>
    let g : CtxL := { st := fun P => match P with | .A => vA | .B => vB, b := false }
    runLocAtFixed cka prng fs Δcka qep mo j k_fs A { g, h }

theorem runLocAtFixed_pure (j : ℕ) (k_fs : K) (b' : Bool) (esL : ESL) :
    RunLAF j k_fs (pure b') esL =
      pure (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) := by
  simp [runLocAtFixed, map_eq_bind_pure_comp]

theorem runLocAtFixed_query_bind (j : ℕ) (k_fs : K) (q : (SMS).Domain)
    (k : (SMS).Range q → SMC Bool)
    (esL : ESL) :
    RunLAF j k_fs (liftM (OracleSpec.query q) >>= k) esL =
      StepLF j k_fs q esL >>= fun r =>
        RunLAF j k_fs (k r.1) r.2 := by
  simp [runLocAtFixed, stepLFixed, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp,
    bind_assoc]

theorem stepLFixed_coinsE (j : ℕ) (k_fs : K) (n : unifSpec.Domain)
    (esL : ESL) :
    StepLF j k_fs (.inl n) esL =
      (fun u => (u, esL)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
  simp [stepLFixed, implE, coinsE, lImpl, map_eq_bind_pure_comp, simulateQ_bind,
    simulateQ_query]

/-! ### Agreement after session `j` is created -/

theorem lookupFLFixed_eq_of_lt {j : ℕ} (k_fs : K) (Ik : I) {s : LS}
    (hlt : j < s.sessions.length) :
    (lookupFLFixed j k_fs Ik).run s = (lookupFL Ik).run s := by
  have hne : (s.sessions.length == j) = false := beq_eq_false_iff_ne.mpr (ne_of_gt hlt)
  unfold lookupFLFixed lookupFL
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases s.table.lookup Ik with
  | some k => rfl
  | none => simp only [hne, Bool.false_eq_true, ↓reduceIte]

theorem rootLFixed_eq_of_lt {j : ℕ} (k_fs : K) (t : ℕ) (Ik : I) (σ : Sig)
    {s : LS} (hlt : j < s.sessions.length) :
    (rootLFixed prng mo j k_fs t Ik σ).run s = (rootL prng mo t Ik σ).run s := by
  have hne : s.sessions.length ≠ j := ne_of_gt hlt
  unfold rootLFixed rootL
  split
  · rfl
  · split
    · split
      · simp [StateT.run_bind, StateT.run_get, hne]
      · simp [StateT.run_bind, lookupFLFixed_eq_of_lt k_fs Ik hlt]
    · rfl

theorem startSend_fixed_eq_of_lt {j : ℕ} (k_fs : K) (ctx : CtxL)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (r : Option CCoins)
    {s : LS} (hlt : j < s.sessions.length) :
    ((HkLF j k_fs).startSend ctx P t γ σ r).run s =
      ((HkL).startSend ctx P t γ σ r).run s := by
  cases r with
  | some c =>
    simp [hooksLocalFixed, hooksLocal, StateT.run_bind,
      rootLFixed_eq_of_lt prng mo k_fs t (cka.send γ c).2.2 σ hlt]
  | none =>
    simp [hooksLocalFixed, hooksLocal, StateT.run_bind,
      rootLFixed_eq_of_lt prng mo k_fs t _ σ hlt]

theorem vSend_fixed_eq_of_lt {j : ℕ} (k_fs : K) (ctx : CtxL) (P : Party) (vp : VPL)
    (m : M) (pair : Option (M × M)) (r : Option CCoins)
    {s : LS} (hlt : j < s.sessions.length) :
    (vSend (HkLF j k_fs) ctx P vp m pair r).run s =
      (vSend HkL ctx P vp m pair r).run s := by
  unfold vSend
  split
  · rw [StateT.run_bind, StateT.run_bind,
      startSend_fixed_eq_of_lt cka prng fs mo k_fs ctx P (vp.tcur + 1) vp.γ vp.root r hlt]
    rfl
  · rfl

theorem startRecv_fixed_eq_of_lt {j : ℕ} (k_fs : K) (ctx : CtxL)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (Tn : T) {s : LS} (hlt : j < s.sessions.length) :
    ((HkLF j k_fs).startRecv ctx P t γ σ Tn).run s = ((HkL).startRecv ctx P t γ σ Tn).run s := by
  have hmiss : (if mo.auth && decide (t = mo.tStar) then
        if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
        else do
          let kk := cka.receive γ Tn; let k' ← lookupFLFixed j k_fs kk.2; let idx ← regSess kk.2
          return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
      else pure (some none) : LHM _).run s =
      (if mo.auth && decide (t = mo.tStar) then
        if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
        else do
          let kk := cka.receive γ Tn; let k' ← lookupFL kk.2; let idx ← regSess kk.2
          return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
      else pure (some none) : LHM _).run s := by
    by_cases h1 : (mo.auth && decide (t = mo.tStar)) = true
    · by_cases h2 : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, StateT.run_bind]
        rw [lookupFLFixed_eq_of_lt k_fs (cka.receive γ Tn).2 hlt]
    · simp [h1]
  simp only [hooksLocalFixed, hooksLocal, StateT.run_bind, StateT.run_get, pure_bind]
  cases hcache : s.cache t with
  | none => exact hmiss
  | some val =>
    rcases val with ⟨Tc, σc, k, idx?⟩
    by_cases hTc : Tc = Tn
    · simp [hTc]
    · simp only [hTc, ↓reduceIte]; exact hmiss

theorem vRecv_fixed_eq_of_lt {j : ℕ} (k_fs : K) (ctx : CtxL) (P : Party) (vp : VPL)
    (c : Header T × E) (rec : Option (SM.Record M (Header T × E)))
    {s : LS} (hlt : j < s.sessions.length) :
    (vRecv (HkLF j k_fs) ctx P vp c rec).run s =
      (vRecv HkL ctx P vp c rec).run s := by
  unfold vRecv; dsimp only
  split
  · rfl
  · split
    · cases c.1.2 with
      | none => rfl
      | some Tn =>
        rw [StateT.run_bind, StateT.run_bind,
          startRecv_fixed_eq_of_lt cka prng fs mo k_fs ctx P c.1.1 vp.γ vp.root Tn hlt]
        rfl
    · rfl

theorem stepLFixed_eq_of_lt {j : ℕ} (k_fs : K) (q : (SMS).Domain)
    {esL : ESL} (hlt : j < esL.h.sessions.length) :
    StepLF j k_fs q esL =
      StepL q esL := by
  rcases q with n | ((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · rw [stepLFixed_coinsE, stepL_coinsE]
  · simp only [stepLFixed, stepL, implE, QueryImpl.add_apply, transmitE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · rfl
    cases esL.g.epMgmt (2 + Δcka) qep P rc.isSome with
    | none => rfl
    | some s₁ =>
      dsimp only; split; · rfl
      simp [StateT.run_bind, run_liftH, vSend_fixed_eq_of_lt cka prng fs mo k_fs s₁ P (s₁.st P) m none rc hlt]
  · simp only [stepLFixed, stepL, implE, QueryImpl.add_apply, challE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · rfl
    cases esL.g.epMgmt (2 + Δcka) qep P rc.isSome with
    | none => rfl
    | some s₁ =>
      dsimp only; split; · rfl
      split; · rfl
      simp [StateT.run_bind, run_liftH, vSend_fixed_eq_of_lt cka prng fs mo k_fs s₁ P (s₁.st P) _ (some (m₀, m₁)) rc hlt]
  · simp only [stepLFixed, stepL, implE, QueryImpl.add_apply, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · rfl
    split; · rfl
    simp only [StateT.run_bind, run_liftH, vRecv_fixed_eq_of_lt cka prng fs mo k_fs esL.g P (esL.g.st P) c _ hlt]; rfl
  · simp only [stepLFixed, stepL, implE, QueryImpl.add_apply, injectE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · rfl
    simp only [StateT.run_bind, run_liftH, vRecv_fixed_eq_of_lt cka prng fs mo k_fs esL.g P (esL.g.st P) c none hlt]; rfl
  · simp [stepLFixed, stepL, implE, QueryImpl.add_apply, corrE, hooksLocalFixed, hooksLocal,
      StateT.run_bind, StateT.run_get, pure_bind, run_liftH]

theorem mem_support_vRecv_sessions_le {ctx : CtxL} {P : Party} {vp : VPL} {c : Header T × E}
    {rec : Option (SM.Record M (Header T × E))} {s : LS}
    {res : Option (Option (VPL × ℕ × ℕ × M))} {s' : LS}
    (h : (res, s') ∈ support (SimL ((vRecv HkL ctx P vp c rec).run s))) :
    s.sessions.length ≤ s'.sessions.length :=
  (mem_support_vRecv_core cka prng fs mo h).1

theorem mem_support_stepL_sessions_le (q : (SMS).Domain) (esL : ESL) {r : (SMS).Range q × ESL}
    (hr : r ∈ support (StepL q esL)) :
    esL.h.sessions.length ≤ r.2.h.sessions.length := by
  rcases q with n | ((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · rw [stepL_coinsE, support_map] at hr; rcases hr with ⟨_, _, rfl⟩; exact le_rfl
  · ssupp hr [stepL, implE, QueryImpl.add_apply, transmitE]
    split at hr; · ssupp hr; subst hr; exact le_rfl
    cases hep : esL.g.epMgmt (2 + Δcka) qep P rc.isSome with
    | none => ssupp hr [hep]; subst hr; exact le_rfl
    | some s₁ =>
      simp only [hep] at hr; split at hr; · ssupp hr [abortE]; subst hr; exact le_rfl
      ssupp hr [run_liftH, MonadAttach.mem_support_bind]
      rcases hr with ⟨⟨res_vs, h'⟩, hvs, hr2⟩
      have hl := (mem_support_vSend_local cka prng fs mo hvs).1
      rcases res_vs with _ | ⟨st', c⟩ <;> (ssupp hr2 [abortE]; subst hr2; exact hl)
  · ssupp hr [stepL, implE, QueryImpl.add_apply, challE]
    split at hr; · ssupp hr; subst hr; exact le_rfl
    cases hep : esL.g.epMgmt (2 + Δcka) qep P rc.isSome with
    | none => ssupp hr [hep]; subst hr; exact le_rfl
    | some s₁ =>
      simp only [hep] at hr; split at hr; · ssupp hr; subst hr; exact le_rfl
      split at hr; · ssupp hr [abortE]; subst hr; exact le_rfl
      ssupp hr [run_liftH, MonadAttach.mem_support_bind]
      rcases hr with ⟨⟨res_vs, h'⟩, hvs, hr2⟩
      have hl := (mem_support_vSend_local cka prng fs mo hvs).1
      rcases res_vs with _ | ⟨st', c⟩ <;> (ssupp hr2 [abortE]; subst hr2; exact hl)
  · ssupp hr [stepL, implE, QueryImpl.add_apply, deliverE]
    split at hr; · ssupp hr; subst hr; exact le_rfl
    split at hr; · ssupp hr; subst hr; exact le_rfl
    ssupp hr [run_liftH, MonadAttach.mem_support_bind]
    rcases hr with ⟨⟨res_vr, h'⟩, hvr, hr2⟩
    have hl := mem_support_vRecv_sessions_le cka prng fs mo hvr
    rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
    · ssupp hr2 [abortE]; subst hr2; exact hl
    · simp only [pure_bind] at hr2; split at hr2 <;> (ssupp hr2; subst hr2; exact hl)
    · ssupp hr2 [commitE, hooksLocal, run_liftH]; subst hr2; exact hl
  · ssupp hr [stepL, implE, QueryImpl.add_apply, injectE]
    split at hr; · ssupp hr; subst hr; exact le_rfl
    ssupp hr [run_liftH, MonadAttach.mem_support_bind]
    rcases hr with ⟨⟨res_vr, h'⟩, hvr, hr2⟩
    have hl := mem_support_vRecv_sessions_le cka prng fs mo hvr
    rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
    · ssupp hr2 [abortE]; subst hr2; exact hl
    · ssupp hr2; subst hr2; exact hl
    · simp only [pure_bind] at hr2; split at hr2; · ssupp hr2; subst hr2; exact hl
      split at hr2; · ssupp hr2 [commitE, hooksLocal, run_liftH]; subst hr2; exact hl
      split at hr2 <;> (ssupp hr2; subst hr2; exact hl)
  · ssupp hr [stepL, implE, QueryImpl.add_apply, corrE]
    split at hr; · ssupp hr; subst hr; exact le_rfl
    split at hr <;> (ssupp hr [abortE, hooksLocal, run_liftH]; subst hr; exact le_rfl)

theorem evalDist_runLocAt_eq_fixed_of_lt {j : ℕ} (k_fs : K) (oa : SMC Bool)
    {esL : ESL} (hlt : j < esL.h.sessions.length) :
    𝒟[RunLA j oa esL] {true} =
      𝒟[RunLAF j k_fs oa esL] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure b' =>
    rw [runLocAt_pure, runLocAtFixed_pure]
  | query_bind q k ih =>
    rw [runLocAt_query_bind, runLocAtFixed_query_bind,
      stepLFixed_eq_of_lt cka prng fs Δcka qep mo k_fs q hlt]
    refine evalDist_bind_congr_true _ _ _ fun r hr => ?_
    exact ih r.1 (lt_of_lt_of_le hlt (mem_support_stepL_sessions_le cka prng fs Δcka qep mo q esL hr))

/-! ### `ShiftLe` key-hoisting coupling -/

@[expose] def TabSessInv (s : LS) : Prop :=
  ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) →
    ∀ Ik, (s.table.lookup Ik).isSome = decide (Ik ∈ s.sessions)

/-- Relational coupling for shifting `k_fs ← $ᵗ K` from session `j`'s creation to the top level. -/
@[expose] def ShiftLe {α : Type} (j : ℕ) (getH : α → LS)
    (mL : ProbComp α) (mF : K → ProbComp α) : Prop :=
  ∀ (contL : α → ProbComp Bool) (contF : K → α → ProbComp Bool),
    (∀ a, j < (getH a).sessions.length → ∀ k_fs, 𝒟[contL a] {true} ≤ 𝒟[contF k_fs a] {true}) →
    (∀ a, (getH a).sessions.length ≤ j → TabSessInv mo (getH a) →
      𝒟[contL a] {true} ≤ 𝒟[($ᵗ K : ProbComp K) >>= fun k_fs => contF k_fs a] {true}) →
    𝒟[mL >>= contL] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs => mF k_fs >>= contF k_fs] {true}

theorem evalDist_bind_comm {α β : Type} (x : ProbComp α) (y : ProbComp β)
    (f : α → β → ProbComp Bool) :
    𝒟[x >>= fun a => y >>= fun b => f a b] {true} =
      𝒟[y >>= fun b => x >>= fun a => f a b] {true} := by
  rw [OracleComp.evalDist_bind_bind_swap x y f]

theorem ShiftLe.of_eq {α : Type} {j : ℕ} {getH : α → LS}
    {mL : ProbComp α} {mF : K → ProbComp α} (heq : ∀ k_fs, mF k_fs = mL)
    (hsupp : ∀ a ∈ support mL, (getH a).sessions.length ≤ j ∧ TabSessInv mo (getH a)) :
    ShiftLe (K := K) mo j getH mL mF := fun _ _ _ h1 => by
  simp only [heq]; rw [evalDist_bind_comm ($ᵗ K) mL]
  exact evalDist_bind_mono mL _ _ fun a ha => h1 a (hsupp a ha).1 (hsupp a ha).2

theorem ShiftLe.pure {α : Type} {j : ℕ} {getH : α → LS}
    (a : α) {s : LS} (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s)
    (hs : (getH a).sessions = s.sessions ∧ (getH a).table = s.table := by exact ⟨rfl, rfl⟩) :
    ShiftLe (K := K) mo j getH (Pure.pure a) (fun _ => Pure.pure a) :=
  ShiftLe.of_eq mo (fun _ => rfl) fun a' ha' => by
    simp only [support_pure, Set.mem_singleton_iff] at ha'; subst ha'
    exact ⟨hs.1 ▸ hle, fun hnot Ik => by rw [hs.1, hs.2]; exact hinv hnot Ik⟩

theorem ShiftLe.sample_bind {α δ : Type} {j : ℕ} {getH : α → LS}
    (p : ProbComp δ) {fL : δ → ProbComp α} {fF : K → δ → ProbComp α}
    (hf : ∀ d ∈ support p, ShiftLe mo j getH (fL d) (fun k_fs => fF k_fs d)) :
    ShiftLe mo j getH (p >>= fL) (fun k_fs => p >>= fF k_fs) := fun contL contF h2 h1 => by
  simp only [bind_assoc]; rw [evalDist_bind_comm ($ᵗ K) p]
  exact evalDist_bind_mono p _ _ fun d hd => hf d hd contL contF h2 h1

theorem ShiftLe.transition {α : Type} {j : ℕ} {getH : α → LS}
    (f : K → α) (hlt : ∀ k, j < (getH (f k)).sessions.length) :
    ShiftLe mo j getH (($ᵗ K : ProbComp K) >>= fun k => Pure.pure (f k))
      (fun k_fs => ($ᵗ K : ProbComp K) >>= fun _ => Pure.pure (f k_fs)) := fun _ contF h2 _ => by
  simp only [bind_assoc, pure_bind]
  refine evalDist_bind_mono ($ᵗ K) _ _ fun k _ => ?_
  rw [OracleComp.evalDist_bind_const]
  exact h2 (f k) (hlt k) k

theorem ShiftLe.post {α β : Type} {j : ℕ} {getH₁ : α → LS} {getH₂ : β → LS}
    {mL : ProbComp α} {mF : K → ProbComp α} (hm : ShiftLe mo j getH₁ mL mF)
    (f : α → ProbComp β)
    (hpres : ∀ a, ∀ b ∈ support (f a),
      (getH₂ b).sessions = (getH₁ a).sessions ∧ (getH₂ b).table = (getH₁ a).table) :
    ShiftLe mo j getH₂ (mL >>= f) (fun k_fs => mF k_fs >>= f) := fun contL contF h2 h1 => by
  simp only [bind_assoc]
  refine hm (fun a => f a >>= contL) (fun k_fs a => f a >>= contF k_fs)
    (fun a hlt k_fs => evalDist_bind_mono (f a) _ _ fun b hb => h2 b ((hpres a b hb).1 ▸ hlt) k_fs)
    (fun a hle hinv => by
      rw [evalDist_bind_comm ($ᵗ K) (f a)]
      exact evalDist_bind_mono (f a) _ _ fun b hb =>
        let ⟨hsess, htab⟩ := hpres a b hb
        h1 b (hsess ▸ hle) (fun hnot Ik => by rw [htab, hsess]; exact hinv hnot Ik))

private theorem ShiftLe.post_pure {α β : Type} {j : ℕ} {getH₁ : α → LS} {getH₂ : β → LS}
    {mL : ProbComp α} {mF : K → ProbComp α} (hm : ShiftLe mo j getH₁ mL mF) (f : α → β)
    (hpres : ∀ a, (getH₂ (f a)).sessions = (getH₁ a).sessions ∧
      (getH₂ (f a)).table = (getH₁ a).table) :
    ShiftLe mo j getH₂ (mL >>= fun a => Pure.pure (f a))
      (fun k_fs => mF k_fs >>= fun a => Pure.pure (f a)) :=
  hm.post mo (fun a => Pure.pure (f a)) fun a b hb => by
    simp only [support_pure, Set.mem_singleton_iff] at hb; subst hb; exact hpres a

private theorem ShiftLe.reg_step {α : Type} {j : ℕ} {getH : α → LS}
    {s : LS} (hle : s.sessions.length ≤ j)
    (f : K → α) (hlen : ∀ k, (getH (f k)).sessions.length = s.sessions.length + 1)
    (hinv : ∀ k, s.sessions.length < j → TabSessInv mo (getH (f k))) :
    ShiftLe mo j getH (($ᵗ K : ProbComp K) >>= fun k => Pure.pure (f k))
      (fun k_fs => ($ᵗ K : ProbComp K) >>= fun k =>
        Pure.pure (f (if s.sessions.length == j then k_fs else k))) := by
  by_cases hlen_eq : s.sessions.length = j
  · subst hlen_eq; simp only [beq_self_eq_true, ↓reduceIte]
    exact ShiftLe.transition mo f fun k => by rw [hlen k]; exact Nat.lt_succ_self _
  · have hlt : s.sessions.length < j := Nat.lt_of_le_of_ne hle hlen_eq
    simp only [beq_eq_false_iff_ne.mpr hlen_eq, Bool.false_eq_true, ↓reduceIte]
    exact ShiftLe.sample_bind mo ($ᵗ K) fun k _ => ShiftLe.pure mo (f k) (by rw [hlen k]; omega) (hinv k hlt)

theorem tabSessInv_insert {s : LS} (hinv : TabSessInv mo s)
    (Ik : I) (k : K) :
    TabSessInv mo { s with table := (Ik, k) :: s.table, sessions := s.sessions ++ [Ik] } := by
  intro hnot Ik'; dsimp only [List.lookup]
  by_cases heq : Ik' = Ik
  · subst heq; simp
  · simp [beq_eq_false_iff_ne.mpr heq, heq, hinv hnot Ik']

private theorem shiftLe_lookupFL_regSess {j : ℕ} (Ik : I) {s : LS}
    (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s)
    (hnot_th : ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH)) :
    ShiftLe mo j Prod.snd
      (SimL (((lookupFL Ik >>= fun k => regSess Ik >>= fun idx => pure (k, idx)) :
        LHM (K × ℕ)).run s))
      (fun k_fs => SimL
        (((lookupFLFixed j k_fs Ik >>= fun k => regSess Ik >>= fun idx => pure (k, idx)) :
          LHM (K × ℕ)).run s)) := by
  have htab_iff := hinv hnot_th Ik
  simp only [lookupFL, lookupFLFixed, regSess, StateT.run_bind, StateT.run_get, pure_bind]
  by_cases hmem : Ik ∈ s.sessions
  · have hsome : (s.table.lookup Ik).isSome = true := by simpa [hmem] using htab_iff
    obtain ⟨k₀, hlk⟩ := Option.isSome_iff_exists.mp hsome
    srun [hlk, hmem]; exact ShiftLe.pure (getH := Prod.snd) mo ((k₀, s.sessions.idxOf Ik), s) hle hinv
  · have hnone : s.table.lookup Ik = none := by
      cases h : s.table.lookup Ik with | none => rfl | some _ => simp [h, hmem] at htab_iff
    srun [hnone, hmem, simulateQ_lImpl_run_lift_sampleT]
    exact ShiftLe.reg_step (getH := Prod.snd) mo hle
      (fun k => ((k, s.sessions.length), { s with table := (Ik, k) :: s.table, sessions := s.sessions ++ [Ik] }))
      (fun _ => by simp) (fun k _ => tabSessInv_insert mo hinv Ik k)

private theorem shiftLe_rootL_regSessOf {j : ℕ} (t : ℕ) (Ik : I) (σ : Sig) {s : LS}
    (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s) :
    ShiftLe mo j Prod.snd
      (SimL (((rootL prng mo t Ik σ >>= fun (σ', k, sid) =>
        regSessOf sid >>= fun idx? => pure (σ', k, idx?)) : LHM (Sig × K × Option ℕ)).run s))
      (fun k_fs => SimL (((rootLFixed prng mo j k_fs t Ik σ >>= fun (σ', k, sid) =>
        regSessOf sid >>= fun idx? => pure (σ', k, idx?)) : LHM (Sig × K × Option ℕ)).run s)) := by
  unfold rootL rootLFixed
  by_cases hgt : mo.tStar < t
  · srun [hgt, regSessOf]; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
  · simp only [hgt, ↓reduceIte]
    by_cases heq : t = mo.tStar
    · subst heq; simp only [↓reduceIte]
      by_cases hth : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · srun [hth, regSessOf, regSess, StateT.run_map, simulateQ_lImpl_run_lift_sampleT]
        have hinv_any : ∀ s' : LS, TabSessInv mo s' := fun _ hnot =>
          False.elim (hnot (by simpa [Bool.and_eq_true] using hth))
        refine ShiftLe.sample_bind mo ($ᵗ I) fun Ir _ => ?_
        by_cases hmem : Ir ∈ s.sessions
        · srun [hmem, not_true_eq_false, decide_false, Bool.false_and]
          exact ShiftLe.sample_bind mo ($ᵗ K) fun _ _ => ShiftLe.pure (getH := Prod.snd) mo _ hle (hinv_any s)
        · srun [hmem, not_false_eq_true, decide_true, Bool.true_and]
          exact ShiftLe.reg_step (getH := Prod.snd) mo hle
            (fun k => (((prng.up σ Ir).1, k, some s.sessions.length), { s with sessions := s.sessions ++ [Ir] }))
            (fun _ => by simp) (fun _ _ => hinv_any _)
      · simp only [hth, Bool.false_eq_true, ↓reduceIte]
        have hnot_th : ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) := fun ⟨h1, h2⟩ => by simp [h1, h2] at hth
        simpa only [regSessOf, StateT.run_bind, StateT.run_map, StateT.run_pure, pure_bind,
          map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, simulateQ_bind, simulateQ_pure] using
          ShiftLe.post_pure (getH₂ := Prod.snd) mo (shiftLe_lookupFL_regSess mo Ik hle hinv hnot_th)
            (fun r => (((prng.up σ Ik).1, r.1.1, some r.1.2), r.2)) (fun _ => ⟨rfl, rfl⟩)
    · simp only [heq, ↓reduceIte]
      split
      · srun [regSessOf, simulateQ_lImpl_run_lift_sampleT]
        exact ShiftLe.sample_bind mo ($ᵗ I) fun _ _ => ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
      · srun [regSessOf]; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv

theorem shiftLe_initLocal {j : ℕ} {s : LS}
    (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s) :
    ShiftLe mo j Prod.snd
      (SimL ((initLocal cka prng fs lam mo).run s))
      (fun k_fs => SimL ((initLocalFixed cka prng fs lam mo j k_fs).run s)) := by
  srun [initLocal, initLocalFixed, simulateQ_lImpl_run_lift_sampleT]
  refine ShiftLe.sample_bind mo ($ᵗ KR) fun kr _ => ShiftLe.sample_bind mo ($ᵗ KC) fun kc _ => ?_
  simpa only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] using
    ShiftLe.post_pure (getH₂ := Prod.snd) mo (shiftLe_rootL_regSessOf prng mo 0 lam (prng.init kr) hle hinv)
      (fun r => (some (mkParties (cka.initA kc) (cka.initB kc) r.1.1
        (fs.initSender r.1.2.1, r.1.2.2) (fs.initReceiver r.1.2.1, r.1.2.2)), r.2)) (fun _ => ⟨rfl, rfl⟩)

private theorem shiftLe_startSend {j : ℕ} (ctx : CtxL)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (r : Option CCoins)
    {s : LS} (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s) :
    ShiftLe mo j Prod.snd
      (SimL (((HkL).startSend ctx P t γ σ r).run s))
      (fun k_fs => SimL
        (((HkLF j k_fs).startSend ctx P t γ σ r).run s)) := by
  have hsome : ∀ coins : CCoins,
      ShiftLe mo j Prod.snd
        (SimL (((HkL).startSend ctx P t γ σ (some coins)).run s))
        (fun k_fs => SimL
          (((HkLF j k_fs).startSend ctx P t γ σ (some coins)).run s)) := by
    intro coins; let c := cka.send γ coins
    simpa only [c, hooksLocal, hooksLocalFixed, StateT.run_bind, StateT.run_modify,
      StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] using
      ShiftLe.post_pure (getH₂ := Prod.snd) mo (shiftLe_rootL_regSessOf prng mo t c.2.2 σ hle hinv)
        (fun r => (some (c.1, c.2.1, r.1.1, (fs.initSender r.1.2.1, r.1.2.2)),
          { r.2 with cache := update r.2.cache t (some (c.2.1, r.1.1, r.1.2.1, r.1.2.2)) }))
        (fun _ => ⟨rfl, rfl⟩)
  cases r with
  | some c => exact hsome c
  | none =>
    have hL : ((HkL).startSend ctx P t γ σ none).run s =
        ((StateT.lift (sampleT CCoins) : LHM CCoins).run s >>= fun p =>
          ((HkL).startSend ctx P t γ σ (some p.1)).run p.2) := rfl
    have hF : ∀ k_fs, ((HkLF j k_fs).startSend ctx P t γ σ none).run s =
        ((StateT.lift (sampleT CCoins) : LHM CCoins).run s >>= fun p =>
          ((HkLF j k_fs).startSend ctx P t γ σ (some p.1)).run p.2) := fun _ => rfl
    simp only [hL, hF, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT, bind_assoc, pure_bind]
    exact ShiftLe.sample_bind mo ($ᵗ CCoins) fun c _ => hsome c

private theorem shiftLe_vSend {j : ℕ} (ctx : CtxL) (P : Party) (vp : VPL)
    (m : M) (pair : Option (M × M)) (r : Option CCoins)
    {s : LS} (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s) :
    ShiftLe mo j Prod.snd
      (SimL ((vSend HkL ctx P vp m pair r).run s))
      (fun k_fs => SimL
        ((vSend (HkLF j k_fs) ctx P vp m pair r).run s)) := by
  unfold vSend
  split
  · simp only [StateT.run_bind, simulateQ_bind]
    refine (shiftLe_startSend cka prng fs mo ctx P (vp.tcur + 1) vp.γ vp.root r hle hinv).post mo
      _ fun ⟨res_ss, s_ss⟩ b hb => ?_
    rcases res_ss with _ | ⟨γ', T', σ', ss⟩ <;> (ssupp hb [hooksLocal]; subst hb; exact ⟨rfl, rfl⟩)
  · simp only [pure_bind, hooksLocal, hooksLocalFixed]
    cases vp.vS <;> (srun; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv)

private theorem shiftLe_startRecv {j : ℕ} (ctx : CtxL)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (Tn : T)
    {s : LS} (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s) :
    ShiftLe mo j Prod.snd
      (SimL (((HkL).startRecv ctx P t γ σ Tn).run s))
      (fun k_fs => SimL
        (((HkLF j k_fs).startRecv ctx P t γ σ Tn).run s)) := by
  have hmiss :
      ShiftLe mo j Prod.snd
        (SimL ((if mo.auth && decide (t = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
          else do
            let kk := cka.receive γ Tn; let k' ← lookupFL kk.2; let idx ← regSess kk.2
            return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
        else pure (some none) : LHM _).run s))
        (fun k_fs => SimL ((if mo.auth && decide (t = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
          else do
            let kk := cka.receive γ Tn; let k' ← lookupFLFixed j k_fs kk.2; let idx ← regSess kk.2
            return some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx)))
        else pure (some none) : LHM _).run s)) := by
    split
    · split
      · srun; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
      · rename_i _ hth
        have hnot_th : ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) := fun ⟨h1, h2⟩ => by simp [h1, h2] at hth
        let kk := cka.receive γ Tn
        simpa only [kk, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind] using
          ShiftLe.post_pure (getH₂ := Prod.snd) mo (shiftLe_lookupFL_regSess mo kk.2 hle hinv hnot_th)
            (fun r => (some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver r.1.1, some r.1.2))), r.2))
            (fun _ => ⟨rfl, rfl⟩)
    · srun; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
  simp only [hooksLocal, hooksLocalFixed, StateT.run_bind, StateT.run_get, pure_bind]
  cases s.cache t with
  | none => exact hmiss
  | some val =>
    rcases val with ⟨Tc, σc, k, idx?⟩
    by_cases hTc : Tc = Tn
    · srun [hTc]; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
    · simp only [hTc, ↓reduceIte]; exact hmiss

theorem shiftLe_vRecv {j : ℕ} (ctx : CtxL) (P : Party) (vp : VPL)
    (c : Header T × E) (rec : Option (SM.Record M (Header T × E)))
    {s : LS} (hle : s.sessions.length ≤ j) (hinv : TabSessInv mo s) :
    ShiftLe mo j Prod.snd
      (SimL ((vRecv HkL ctx P vp c rec).run s))
      (fun k_fs => SimL
        ((vRecv (HkLF j k_fs) ctx P vp c rec).run s)) := by
  unfold vRecv; dsimp only
  split
  · srun; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
  · split
    · cases c.1.2 with
      | none => srun; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
      | some Tn =>
        simp only [StateT.run_bind, simulateQ_bind]
        refine (shiftLe_startRecv cka prng fs mo ctx P c.1.1 vp.γ vp.root Tn hle hinv).post mo
          _ fun ⟨res_sr, s_sr⟩ b hb => ?_
        rcases res_sr with _ | (_ | ⟨γ', σ', rs⟩)
        · ssupp hb; subst hb; exact ⟨rfl, rfl⟩
        · ssupp hb; subst hb; exact ⟨rfl, rfl⟩
        · simp only [hooksLocal, pure_bind, update_self] at hb
          cases hfs : fs.receive rs.1 c.1 c.2 <;> (ssupp hb [hfs]; subst hb; exact ⟨rfl, rfl⟩)
    · simp only [pure_bind, hooksLocal, hooksLocalFixed]
      cases vp.vR c.1.1 with
      | none => srun; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv
      | some v =>
        dsimp only
        cases hfs : fs.receive v.1 c.1 c.2 <;> (srun [hfs]; exact ShiftLe.pure (getH := Prod.snd) mo _ hle hinv)

theorem shiftLe_stepL {j : ℕ} (q : (SMS).Domain) {esL : ESL}
    (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    ShiftLe mo j (fun r => r.2.h)
      (StepL q esL)
      (fun k_fs => StepLF j k_fs q esL) := by
  rcases q with n | ((((⟨P, m, r_coins⟩ | ⟨P, m₀, m₁, r_coins⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
  · rw [stepL_coinsE]
    refine ShiftLe.of_eq mo (fun k_fs => stepLFixed_coinsE cka prng fs Δcka qep mo j k_fs n esL) fun r hr => ?_
    rw [support_map] at hr; rcases hr with ⟨_, _, rfl⟩; exact ⟨hle, hinv⟩
  · simp only [stepL, stepLFixed, implE, QueryImpl.add_apply, transmitE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · srun; exact ShiftLe.pure mo _ hle hinv
    cases esL.g.epMgmt (2 + Δcka) qep P r_coins.isSome with
    | none => srun; exact ShiftLe.pure mo _ hle hinv
    | some s₁ =>
      dsimp only; split
      · srun [abortE]; exact ShiftLe.pure mo _ hle hinv
      · srun [run_liftH]
        refine (shiftLe_vSend cka prng fs mo s₁ P (s₁.st P) m none r_coins hle hinv).post mo _ fun ⟨res_vs, h'⟩ b hb => ?_
        rcases res_vs with _ | ⟨st', c⟩ <;> (ssupp hb [abortE]; subst hb; exact ⟨rfl, rfl⟩)
  · simp only [stepL, stepLFixed, implE, QueryImpl.add_apply, challE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · srun; exact ShiftLe.pure mo _ hle hinv
    cases esL.g.epMgmt (2 + Δcka) qep P r_coins.isSome with
    | none => srun; exact ShiftLe.pure mo _ hle hinv
    | some s₁ =>
      dsimp only; split; · srun; exact ShiftLe.pure mo _ hle hinv
      split
      · srun [abortE]; exact ShiftLe.pure mo _ hle hinv
      · srun [run_liftH]
        refine (shiftLe_vSend cka prng fs mo s₁ P (s₁.st P) _ (some (m₀, m₁)) r_coins hle hinv).post mo _
          fun ⟨res_vs, h'⟩ b hb => ?_
        rcases res_vs with _ | ⟨st', c⟩ <;> (ssupp hb [abortE]; subst hb; exact ⟨rfl, rfl⟩)
  · simp only [stepL, stepLFixed, implE, QueryImpl.add_apply, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · srun; exact ShiftLe.pure mo _ hle hinv
    split; · srun; exact ShiftLe.pure mo _ hle hinv
    srun [run_liftH, commitE, hooksLocal, hooksLocalFixed]
    refine (shiftLe_vRecv cka prng fs mo esL.g P (esL.g.st P) c _ hle hinv).post mo _ fun ⟨res_vr, h'⟩ b hb => ?_
    rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
    · ssupp hb [abortE]; subst hb; exact ⟨rfl, rfl⟩
    · simp only [pure_bind] at hb; split at hb <;> (ssupp hb; subst hb; exact ⟨rfl, rfl⟩)
    · ssupp hb; subst hb; exact ⟨rfl, rfl⟩
  · simp only [stepL, stepLFixed, implE, QueryImpl.add_apply, injectE, StateT.run_bind, StateT.run_get, pure_bind]
    split; · srun; exact ShiftLe.pure mo _ hle hinv
    srun [run_liftH, commitE, hooksLocal, hooksLocalFixed]
    refine (shiftLe_vRecv cka prng fs mo esL.g P (esL.g.st P) c none hle hinv).post mo _ fun ⟨res_vr, h'⟩ b hb => ?_
    rcases res_vr with _ | (_ | ⟨st', t', i', m'⟩)
    · ssupp hb [abortE]; subst hb; exact ⟨rfl, rfl⟩
    · ssupp hb; subst hb; exact ⟨rfl, rfl⟩
    · simp only [pure_bind] at hb; split at hb
      · ssupp hb; subst hb; exact ⟨rfl, rfl⟩
      · split at hb
        · ssupp hb; subst hb; exact ⟨rfl, rfl⟩
        · split at hb <;> (ssupp hb; subst hb; exact ⟨rfl, rfl⟩)
  · simp only [stepL, stepLFixed, implE, QueryImpl.add_apply, corrE, StateT.run_bind,
      StateT.run_get, pure_bind, hooksLocal, hooksLocalFixed, run_liftH]
    split
    · srun; exact ShiftLe.pure mo _ hle hinv
    · split <;> (srun [abortE]; exact ShiftLe.pure mo _ hle hinv)

theorem evalDist_runLocAt_le_fixed {j : ℕ} (oa : SMC Bool) {esL : ESL}
    (hle : esL.h.sessions.length ≤ j) (hinv : TabSessInv mo esL.h) :
    𝒟[RunLA j oa esL] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        RunLAF j k_fs oa esL] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure b' =>
    simp only [runLocAt_pure, runLocAtFixed_pure, OracleComp.evalDist_bind_const, le_rfl]
  | query_bind q k ih =>
    simp only [runLocAt_query_bind, runLocAtFixed_query_bind]
    refine shiftLe_stepL cka prng fs Δcka qep mo q hle hinv
      (fun r => RunLA j (k r.1) r.2)
      (fun k_fs r => RunLAF j k_fs (k r.1) r.2) ?_ ?_
    · intro r hlt k_fs
      exact (evalDist_runLocAt_eq_fixed_of_lt cka prng fs Δcka qep mo k_fs (k r.1) hlt).le
    · intro r hle' hinv'
      exact ih r.1 hle' hinv'

theorem localAuthAt_le_localAuthAtFixed (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAt cka prng fs lam Δcka qep j tL t A] {true} ≤
      𝒟[($ᵗ K : ProbComp K) >>= fun k_fs =>
        localAuthAtFixed cka prng fs lam Δcka qep j k_fs tL t A] {true} := by
  let mo : Mode := ⟨true, tL, t⟩
  dsimp only [localAuthAt, localAuthAtFixed]
  refine shiftLe_initLocal cka prng fs lam mo (Nat.zero_le j) (fun _ _ => rfl) _ _ ?_ ?_
  · rintro ⟨_ | ⟨vA, vB⟩, h⟩ hlt k_fs
    · exact le_rfl
    · exact (evalDist_runLocAt_eq_fixed_of_lt cka prng fs Δcka qep mo k_fs A hlt).le
  · rintro ⟨_ | ⟨vA, vB⟩, h⟩ hle hinv
    · simp [OracleComp.evalDist_bind_const]
    · exact evalDist_runLocAt_le_fixed cka prng fs Δcka qep mo A hle hinv

end HalfA

/-! ## Coupling `localAuthAtFixed` with `fsWin` -/

section HalfB

open Engine

variable {ι : Type} {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (mo : Mode)

abbrev EStateF (Γ T Sig SS RS M E K I : Type) :=
  EState (PartyState Γ T Sig (Option SS) (Option RS)) M (Header T × E)
    (FSState T Sig K I SS RS E)

abbrev FSGameState (SS RS T M E : Type) :=
  FSAEAD.State SS RS (Header T) M E

local notation "LS" => LState T Sig K I
local notation "FSS" => FSState T Sig K I SS RS E
local notation "FSG" => FSGameState SS RS T M E
local notation "FSpec" => FSAEAD.spec SS RS (Header T) M E
local notation "LHM" => HM nilSpec (LState T Sig K I)
local notation "FHM" => HM (FSAEAD.spec SS RS (Header T) M E) (FSState T Sig K I SS RS E)
local notation "VPL" => VP Γ T Sig (SS × Option ℕ) (RS × Option ℕ)
local notation "VPF" => VP Γ T Sig (Option SS) (Option RS)
local notation "CtxL" => Ctx Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E
local notation "CtxF" => Ctx Γ T Sig (Option SS) (Option RS) M E
local notation "ESL" => EStateL Γ T Sig SS RS M E K I
local notation "ESF" => EStateF Γ T Sig SS RS M E K I
local notation "SMS" => SMSpec Γ T Sig SS RS M CCoins E
local notation "SMC" => SMComp Γ T Sig SS RS M CCoins E
local notation "SimL" => simulateQ lImpl
local notation "SimF" => simulateQ (implFS fs)
local notation "HkLF" => hooksLocalFixed cka prng fs mo
local notation "HkFS" => hooksFS cka prng fs Δcka mo
local notation "StepLF" => stepLFixed cka prng fs Δcka qep mo
local notation "RunLAF" => runLocAtFixed cka prng fs Δcka qep mo
local notation "PRt" => Party.receiverOf mo.tStar
local notation "PSt" => Party.senderOf mo.tStar

@[expose] def stepF (j : ℕ) (q : (SMS).Domain)
    (esF : ESF) (st : FSG) :
    ProbComp (((SMS).Range q ×
      ESF) × FSG) :=
  (SimF
    ((implE (HkFS j) (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy q).run
      esF)).run st

def runF (j : ℕ) (oa : SMC Bool)
    (esF : ESF) (st : FSG) : ProbComp Bool := do
  let r ← (SimF ((simulateQ (implE (HkFS j)
      (2 + Δcka) qep fs.maxSkip mo.cfg mo.policy) oa).run esF)).run st
  pure r.2.win

local notation "StepF" => stepF cka prng fs Δcka qep mo
local notation "RunF" => runF cka prng fs Δcka qep mo

theorem runF_query_bind (j : ℕ) (q : (SMS).Domain) (k : (SMS).Range q → SMC Bool)
    (esF : ESF) (st : FSG) :
    RunF j
      (liftM (OracleSpec.query q) >>= k) esF st =
      StepF j q esF st >>= fun r =>
        RunF j (k r.1.1) r.1.2 r.2 := by
  simp [runF, stepF, simulateQ_bind, StateT.run_bind, map_eq_bind_pure_comp, bind_assoc]

theorem stepF_coinsE (j : ℕ) (n : unifSpec.Domain)
    (esF : ESF) (st : FSG) :
    StepF j (.inl n) esF st =
      (fun u => ((u, esF), st)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
  simp [stepF, implE, coinsE, implFS, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_query,
    StateT.run_bind]

/-! ### Absorbing `st.win` state -/

private theorem fsOracleImpl_preserves_win (q : (FSpec).Domain)
    (st : FSG) (hwin : st.win = true) :
    ∀ r ∈ support ((FSAEAD.oracleImpl fs q).run st), r.2.win = true := by
  intro r hr
  rcases q with (((((⟨a, m⟩ | ⟨a, m₀, m₁⟩) | ⟨⟩) | ⟨⟩) | ⟨a, e⟩) | ⟨a, e⟩) <;>
    (simp only [FSAEAD.oracleImpl, QueryImpl.add_apply, FSAEAD.transmitImpl, FSAEAD.challengeImpl,
      FSAEAD.corruptSenderImpl, FSAEAD.corruptReceiverImpl, FSAEAD.deliverImpl, FSAEAD.injectImpl,
      StateT.run_modifyGet, FSAEAD.transmit, FSAEAD.challenge, FSAEAD.corruptSender,
      FSAEAD.corruptReceiver, FSAEAD.deliver, FSAEAD.inject, support_pure,
      Set.mem_singleton_iff] at hr
     subst hr
     all_goals (try split) <;> (try split) <;> (try split) <;>
       simp [FSAEAD.State.removeFromTransit, hwin])

theorem simulateQ_implFS_preserves_win {α : Type}
    (oa : FSAEAD.AdversaryComp SS RS (Header T) M E α)
    (st : FSG) (hwin : st.win = true) :
    ∀ r ∈ support ((SimF oa).run st), r.2.win = true := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a =>
    intro r hr
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hwin
  | query_bind q k ih =>
    intro r hr
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      StateT.run_bind, MonadAttach.mem_support_bind] at hr
    obtain ⟨u, hu, hr⟩ := hr
    cases q with
    | inl n =>
      change u ∈ support
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun x => pure (x, st)) at hu
      simp only [MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hu
      obtain ⟨_, _, rfl⟩ := hu
      exact ih _ st hwin r hr
    | inr oq =>
      change u ∈ support ((FSAEAD.oracleImpl fs oq).run st) at hu
      exact ih u.1 u.2 (fsOracleImpl_preserves_win fs oq st hwin u hu) r hr

theorem evalDist_runF_eq_one_of_win (j : ℕ) (oa : SMC Bool) (esF : ESF) (st : FSG)
    (hwin : st.win = true) :
    𝒟[RunF j oa esF st] {true} = 1 := by
  unfold runF
  refine evalDist_bind_eq_one _ _ fun r hr => ?_
  rw [simulateQ_implFS_preserves_win fs _ st hwin r hr]
  simp

/-! ### Absorbing `LHSDead` state -/

@[expose] def RWrongSession (j : ℕ) (esL : ESL) : Prop :=
  let vpR := esL.g.st (PRt)
  mo.tStar ≤ vpR.tcur ∧
  ∀ rs, vpR.vR mo.tStar ≠ some (rs, some j)

/-- Terminal / doomed LHS states from which `runLocAtFixed` outputs `true` with probability `0`. -/
@[expose] def LHSDead (j : ℕ) (esL : ESL) : Prop :=
  ((esL.abort || esL.g.win) = true ∧
    (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) = false) ∨
  (esL.abort = false ∧ esL.g.win = false ∧ (∀ P, (esL.g.st P).id = P) ∧ RWrongSession mo j esL)

local notation "LDead" => LHSDead Δcka mo

theorem LHSDead.of_abort (j : ℕ) {esL : ESL}
    (hab : esL.abort = true) : LDead j esL := by
  left
  simp [authOut, hab]

theorem LHSDead.of_win_ne (j : ℕ) {esL : ESL}
    (hwin : esL.g.win = true) (hne : esL.h.lastIdx ≠ some j) : LDead j esL := by
  left
  have hbeq : (esL.h.lastIdx == some j) = false := beq_eq_false_iff_ne.mpr hne
  simp [hwin, hbeq]

theorem stepLFixed_eq_of_abort_or_win (j : ℕ) (k_fs : K)
    (oq : (spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (esL : ESL) (h : (esL.abort || esL.g.win) = true) :
    ∀ r ∈ support (StepLF j k_fs (.inr oq) esL), r.2 = esL := by
  intro r hr
  rcases oq with ((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) <;>
    (simp only [stepLFixed, implE, QueryImpl.add_apply, transmitE, challE, deliverE, injectE,
      corrE, StateT.run_bind, StateT.run_get, pure_bind, h, Bool.true_or, ↓reduceIte,
      StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
     exact congrArg Prod.snd hr)

theorem vSend_LFixed_preserves_id_vR (j : ℕ) (k_fs : K) (ctx : CtxL) (P : Party) (vp : VPL)
    (m : M) (pair : Option (M × M)) (r : Option CCoins) (s : LS) :
    ∀ out ∈ support (SimL ((vSend (HkLF j k_fs) ctx P vp m pair r).run s)),
      ∀ vp' c, out.1 = some (vp', c) → vp'.id = vp.id ∧ vp.tcur ≤ vp'.tcur ∧ vp'.vR = vp.vR := by
  intro out hout vp' c hsome; unfold vSend at hout
  by_cases hsends : vp.id.sendsIn (vp.tcur + 1) = true
  · ssupp hout [hsends, MonadAttach.mem_support_bind]
    obtain ⟨⟨r1, s1⟩, _, hout⟩ := hout
    rcases r1 with _ | ⟨γ', T', σ', ss⟩
    · ssupp hout; rw [hout] at hsome; cases hsome
    · ssupp hout [hooksLocalFixed]; rw [hout] at hsome; cases hsome; exact ⟨rfl, Nat.le_succ _, rfl⟩
  · simp only [hsends, Bool.false_eq_true, ↓reduceIte, pure_bind, hooksLocalFixed] at hout
    cases hvs : vp.vS <;> (ssupp hout [hvs]; rw [hout] at hsome; cases hsome; exact ⟨rfl, le_rfl, rfl⟩)

theorem party_eq_receiverOf_of_sendsIn_false (P : Party) (t : ℕ)
    (h : P.sendsIn t = false) : P = Party.receiverOf t := by
  unfold Party.sendsIn at h; unfold Party.receiverOf Party.senderOf
  cases P <;> split <;> simp_all

theorem vRecv_LFixed_preserves_RWrongSession (j : ℕ) (k_fs : K) (ctx : CtxL)
    (P : Party) (vp : VPL) (c : Header T × E) (rec : Option (Record M (Header T × E))) (s : LS)
    (hid : vp.id = P) (hR : P = PRt → mo.tStar ≤ vp.tcur ∧ ∀ rs, vp.vR mo.tStar ≠ some (rs, some j)) :
    ∀ out ∈ support (SimL ((vRecv (HkLF j k_fs) ctx P vp c rec).run s)),
      ∀ vp' t' i' m', out.1 = some (some (vp', t', i', m')) →
        vp'.id = P ∧ (P = PRt → mo.tStar ≤ vp'.tcur ∧ ∀ rs, vp'.vR mo.tStar ≠ some (rs, some j)) ∧
        (t' = mo.tStar → out.2.lastIdx ≠ some j) := by
  intro out hout vp' t' i' m' hsome; unfold vRecv at hout
  by_cases hcond : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = true
  · ssupp hout [hcond]; rw [hout] at hsome; cases hsome
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hout
    have hnsends : vp.id.sendsIn c.1.1 = false := by cases h : vp.id.sendsIn c.1.1 <;> [rfl; simp [h] at hcond]
    have hP_recv : P = Party.receiverOf c.1.1 := party_eq_receiverOf_of_sendsIn_false P c.1.1 (hid ▸ hnsends)
    by_cases hstep : c.1.1 = vp.tcur + 1
    · simp only [hstep, ↓reduceIte] at hout
      cases hhdr : c.1.2 with
      | none => ssupp hout [hhdr]; rw [hout] at hsome; cases hsome
      | some Tn =>
        simp only [hhdr, StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hout
        obtain ⟨⟨r1, s1⟩, _, hout⟩ := hout
        rcases r1 with _ | (_ | ⟨γ', σ', rs⟩)
        · ssupp hout; rw [hout] at hsome; cases hsome
        · ssupp hout; rw [hout] at hsome; cases hsome
        · simp only [pure_bind, update_self, hooksLocalFixed] at hout
          cases hrcv : fs.receive rs.1 c.1 c.2 with
          | none => ssupp hout [hrcv]; rw [hout] at hsome; cases hsome
          | some r_fs =>
            rcases r_fs with ⟨rs', i0, m0⟩; ssupp hout [hrcv]; rw [hout] at hsome; cases hsome
            have ht_ne' : vp.tcur + 1 ≠ mo.tStar := hstep ▸ fun heq => by have := (hR (heq ▸ hP_recv)).1; omega
            refine ⟨hid, fun hPR => ⟨by dsimp only; have := (hR hPR).1; omega, fun rs0 => ?_⟩, fun heq => False.elim (ht_ne' heq)⟩
            dsimp only; rw [update_of_ne ht_ne'.symm, update_of_ne ht_ne'.symm]; exact (hR hPR).2 rs0
    · simp only [hstep, ↓reduceIte, pure_bind] at hout
      cases hvr : vp.vR c.1.1 with
      | none => ssupp hout [hvr]; rw [hout] at hsome; cases hsome
      | some v =>
        simp only [hvr, hooksLocalFixed] at hout
        cases hrcv : fs.receive v.1 c.1 c.2 with
        | none => ssupp hout [hrcv]; rw [hout] at hsome; cases hsome
        | some r_fs =>
          rcases r_fs with ⟨rs', i0, m0⟩; ssupp hout [hrcv]; rw [hout] at hsome; cases hsome
          refine ⟨hid, fun hPR => ⟨(hR hPR).1, fun rs0 => ?_⟩, fun heq hv2 => ?_⟩
          · dsimp only; by_cases heq : c.1.1 = mo.tStar
            · rw [heq, update_self]; intro hpair; injection hpair with hpair; injection hpair with _ hv2
              exact (hR hPR).2 v.1 (by rw [← heq, hvr, ← Prod.eta v, hv2])
            · rw [update_of_ne (Ne.symm heq)]; exact (hR hPR).2 rs0
          · rw [hout] at hv2; dsimp only at hv2
            exact (hR (heq ▸ hP_recv)).2 v.1 (by rw [← heq, hvr, ← Prod.eta v, hv2])

theorem stepLFixed_preserves_LHSDead (hmo : mo.auth = true) (j : ℕ) (k_fs : K) (q : (SMS).Domain)
    (esL : ESL) (hdead : LDead j esL) :
    ∀ r ∈ support (StepLF j k_fs q esL), LDead j r.2 := fun r hr => by
  cases q with
  | inl n => rw [stepLFixed_coinsE] at hr; simp only [support_map, Set.mem_image] at hr; obtain ⟨_, _, rfl⟩ := hr; exact hdead
  | inr oq =>
    rcases hdead with ⟨habw, hout⟩ | ⟨hab, hwin, hid, hR⟩
    · rw [stepLFixed_eq_of_abort_or_win cka prng fs Δcka qep mo j k_fs oq esL habw r hr]; exact Or.inl ⟨habw, hout⟩
    · have habw : (esL.abort || esL.g.win) = false := by simp [hab, hwin]
      have hself_h : ∀ h' : LS, LDead j { esL with h := h' } := fun _ => Or.inr ⟨hab, hwin, hid, hR⟩
      have hacc_dead : ∀ (P : Party) (vp' : VPL) (pos : Pos) (h' : LS), vp'.id = P →
          (P = PRt → mo.tStar ≤ vp'.tcur ∧ ∀ rs, vp'.vR mo.tStar ≠ some (rs, some j)) →
          LDead j { esL with g := { (esL.g.accept P vp' pos) with st := update (esL.g.accept P vp' pos).st P vp' }, h := h' } :=
        fun P vp' pos h' hid' hR' => Or.inr ⟨hab, hwin, fun Q => by
          by_cases hQP : Q = P <;> simp [GameState.accept, GameState.delete, hQP, hid', hid], by
          unfold RWrongSession at hR ⊢
          by_cases hRP : PRt = P
          · simp only [hRP, update_self]; exact hR' hRP.symm
          · simp only [GameState.accept, GameState.delete, update_of_ne hRP]; exact hR⟩
      rcases oq with ((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P)
      · ssupp hr [stepLFixed, implE, QueryImpl.add_apply, transmitE, habw]
        cases hep : esL.g.epMgmt (2 + Δcka) qep P rc.isSome with
        | none => ssupp hr [hep]; subst hr; exact hself_h esL.h
        | some s₁ =>
          have hs1_sw : s₁.st = esL.g.st ∧ s₁.win = false := by
            unfold GameState.epMgmt at hep; split at hep <;> split at hep <;> cases hep
            · split <;> exact ⟨rfl, hwin⟩
            · exact ⟨rfl, hwin⟩
          simp only [hep] at hr; split at hr; · ssupp hr [abortE]; subst hr; exact LHSDead.of_abort Δcka mo j rfl
          ssupp hr [run_liftH, MonadAttach.mem_support_bind]; obtain ⟨out, hout, hr⟩ := hr
          rcases hout1 : out.1 with _ | ⟨vp', ct⟩
          · ssupp hr [hout1, abortE]; subst hr; exact LHSDead.of_abort Δcka mo j rfl
          · ssupp hr [hout1]; subst hr
            obtain ⟨hid', htcur', hvR'⟩ := vSend_LFixed_preserves_id_vR cka prng fs mo j k_fs s₁ P (s₁.st P) m none rc esL.h out hout vp' ct hout1
            refine Or.inr ⟨hab, hs1_sw.2, fun Q => by by_cases hQP : Q = P <;> simp [GameState.record, hQP, hid', hs1_sw.1, hid], ?_⟩
            unfold RWrongSession at hR ⊢
            by_cases hRP : PRt = P
            · rw [hRP] at hR ⊢; simp only [GameState.record, update_self]; rw [hs1_sw.1] at htcur' hvR'
              exact ⟨le_trans hR.1 htcur', fun rs => by rw [hvR']; exact hR.2 rs⟩
            · simp only [GameState.record, update_of_ne hRP, hs1_sw.1]; exact hR
      · have hcfg : (mo.cfg : Config M).challAllowedIn = fun _ => false := by simp [Mode.cfg, hmo, Config.auth]
        ssupp hr [stepLFixed, implE, QueryImpl.add_apply, challE, habw]
        cases hep : esL.g.epMgmt (2 + Δcka) qep P rc.isSome <;>
          (ssupp hr [hep, hcfg, Bool.not_false, Bool.or_true]; subst hr; exact hself_h esL.h)
      · have hdelWin : (mo.cfg : Config M).deliverWin = false := by simp [Mode.cfg, hmo, Config.auth]
        ssupp hr [stepLFixed, implE, QueryImpl.add_apply, deliverE, habw, hdelWin, Bool.false_and]
        cases hint : esL.g.inTransit P.other c with
        | none => ssupp hr [hint]; subst hr; exact hself_h esL.h
        | some rec =>
          ssupp hr [hint, run_liftH, MonadAttach.mem_support_bind]; obtain ⟨out, hout, hr⟩ := hr
          rcases hout1 : out.1 with _ | (_ | ⟨vp', t', i', m'⟩)
          · ssupp hr [hout1, abortE]; subst hr; exact LHSDead.of_abort Δcka mo j rfl
          · ssupp hr [hout1]; subst hr; exact hself_h out.2
          · ssupp hr [hout1, commitE, hooksLocalFixed, run_liftH, Bool.false_and]; subst hr
            obtain ⟨hid', hR', _⟩ := vRecv_LFixed_preserves_RWrongSession cka prng fs mo j k_fs esL.g P (esL.g.st P)
              c (some rec) esL.h (hid P) (fun hPR => hPR ▸ hR) out hout vp' t' i' m' hout1
            exact hacc_dead P vp' rec.pos out.2 hid' hR'
      · have hinjFull : (mo.cfg : Config M).injectFull = fun t => t == mo.tStar := by simp [Mode.cfg, hmo, Config.auth]
        ssupp hr [stepLFixed, implE, QueryImpl.add_apply, injectE, hab, hwin, Bool.false_or]
        split at hr; · ssupp hr; subst hr; exact hself_h esL.h
        ssupp hr [run_liftH, MonadAttach.mem_support_bind]; obtain ⟨out, hout, hr⟩ := hr
        rcases hout1 : out.1 with _ | (_ | ⟨vp', t', i', m'⟩)
        · ssupp hr [hout1, abortE]; subst hr; exact LHSDead.of_abort Δcka mo j rfl
        · ssupp hr [hout1]; subst hr; exact hself_h out.2
        · simp only [hout1, pure_bind] at hr
          obtain ⟨hid', hR', hlast⟩ := vRecv_LFixed_preserves_RWrongSession cka prng fs mo j k_fs esL.g P (esL.g.st P)
            c none esL.h (hid P) (fun hPR => hPR ▸ hR) out hout vp' t' i' m' hout1
          split at hr; · ssupp hr; subst hr; exact hself_h out.2
          split at hr
          · ssupp hr [commitE, hooksLocalFixed, run_liftH]; subst hr; exact hacc_dead P vp' ⟨P.other, t', i'⟩ out.2 hid' hR'
          · simp only [hinjFull] at hr
            by_cases ht_eq : (t' == mo.tStar) = true
            · ssupp hr [ht_eq]; subst hr; exact LHSDead.of_win_ne Δcka mo j rfl (hlast (beq_iff_eq.mp ht_eq))
            · ssupp hr [ht_eq]; subst hr; exact hself_h out.2
      · ssupp hr [stepLFixed, implE, QueryImpl.add_apply, corrE, hab, hwin, Bool.false_or]
        split at hr; · ssupp hr; subst hr; exact hself_h esL.h
        split at hr
        · ssupp hr [abortE]; subst hr; exact LHSDead.of_abort Δcka mo j rfl
        · ssupp hr [run_liftH, hooksLocalFixed]; subst hr; exact Or.inr ⟨hab, hwin, hid, hR⟩

theorem evalDist_runLocAtFixed_eq_zero_of_dead (hmo : mo.auth = true) (j : ℕ) (k_fs : K)
    (oa : SMC Bool)
    (esL : ESL) (hdead : LDead j esL) :
    𝒟[RunLAF j k_fs oa esL] {true} = 0 := by
  induction oa using OracleComp.inductionOn generalizing esL with
  | pure b' =>
    rw [runLocAtFixed_pure]
    rcases hdead with ⟨_, hout⟩ | ⟨_, hwin, _, _⟩
    · simp [hout]
    · simp [authOut, hwin]
  | query_bind q k ih =>
    rw [runLocAtFixed_query_bind]
    exact evalDist_bind_eq_zero _ _ fun r hr =>
      ih r.1 r.2 (stepLFixed_preserves_LHSDead cka prng fs Δcka qep mo hmo j k_fs q esL hdead r hr)

theorem evalDist_runLocAtFixed_eq_zero_of_not_validGuess (j : ℕ) (k_fs : K)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = false) (oa : SMC Bool)
    (esL : ESL) :
    𝒟[RunLAF j k_fs oa esL] {true} = 0 := by
  unfold runLocAtFixed
  refine evalDist_bind_eq_zero _ _ fun r _ => ?_
  have h : authOut (2 + Δcka) mo.policy r.2 = false := by
    simp [authOut, Mode.policy, authLosingConditionsAvoided, hvg]
  simp [h]

/-! ### Bookkeeping coupling `BookSync` -/

/-- Synchronization between `sL : LState` and `sF : FSState` on `sessions`, `table`, and `cache`. -/
@[expose] def BookSync (j : ℕ) (k_fs : K) (sL : LS)
    (sF : FSS) : Prop :=
  sL.sessions = sF.sessions ∧
  sL.sessions.Nodup ∧
  (¬(mo.tL.isSome = true ∧ mo.tStar = mo.tH) →
    ∀ Ik : I,
      (sL.table.lookup Ik).isSome = decide (Ik ∈ sL.sessions) ∧
      (sF.table.lookup Ik).isSome = decide (Ik ∈ sL.sessions) ∧
      (Ik ∈ sL.sessions →
        (sL.sessions.idxOf Ik = j → sL.table.lookup Ik = some k_fs) ∧
        (sL.sessions.idxOf Ik ≠ j → sL.table.lookup Ik = sF.table.lookup Ik))) ∧
  (∀ t : ℕ, t ≠ mo.tStar →
    (sL.cache t = none ∧ sF.cache t = none) ∨
    ∃ Tc σc k, sL.cache t = some (Tc, σc, k, none) ∧ sF.cache t = some (Tc, σc, k, false)) ∧
  ((sL.cache mo.tStar = none ∧ sF.cache mo.tStar = none) ∨
    ∃ Tc σc kL kF idx,
      sL.cache mo.tStar = some (Tc, σc, kL, some idx) ∧
      sF.cache mo.tStar = some (Tc, σc, kF, idx == j) ∧
      (idx = j → kL = k_fs) ∧
      (idx ≠ j → kL = kF))

local notation "BSync" => BookSync mo

theorem bookSync_init (j : ℕ) (k_fs : K) :
    BSync j k_fs ({} : LS) ({} : FSS) := by
  refine ⟨rfl, List.nodup_nil, fun _ Ik => ⟨rfl, rfl, fun h => by cases h⟩,
    fun _ _ => Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

theorem idxOf_append_singleton_of_mem {α : Type} [DecidableEq α] {l : List α} {a x : α}
    (hx : x ∈ l) : (l ++ [a]).idxOf x = l.idxOf x := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxy : y == x
    · simp [hxy]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp at hxy
      · rw [ih hx']

theorem idxOf_append_singleton_self {α : Type} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∉ l) : (l ++ [a]).idxOf a = l.length := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have hy : (y == a) = false := beq_eq_false_iff_ne.mpr ( fun h => ha (by simp [h]))
    have ha' : a ∉ l := fun h => ha (List.mem_cons_of_mem y h)
    simp [List.cons_append, List.idxOf_cons, hy, ih ha']

theorem bookSync_insert (j : ℕ) (k_fs : K) {sL : LS} {sF : FSS} (hbs : BSync j k_fs sL sF)
    (Ik : I) (hmem : Ik ∉ sL.sessions) (kL kF : K)
    (hk_eq : (sL.sessions.length = j → kL = k_fs) ∧ (sL.sessions.length ≠ j → kL = kF)) :
    BSync j k_fs
      { sL with table := (Ik, kL) :: sL.table, sessions := sL.sessions ++ [Ik] }
      { sF with table := (Ik, kF) :: sF.table, sessions := sF.sessions ++ [Ik] } := by
  rcases hbs with ⟨hsess, hnodup, htab, hcache_ne, hcache_eq⟩
  refine ⟨by dsimp only; rw [hsess],
    hnodup.append (List.nodup_singleton Ik) (fun x hx1 hx2 => by simp only [List.mem_singleton] at hx2; subst hx2; exact hmem hx1),
    fun hnot_th Ik' => ?_, hcache_ne, hcache_eq⟩
  obtain ⟨htL, htF, hidx⟩ := htab hnot_th Ik'
  dsimp only [List.lookup]
  by_cases heq : (Ik' == Ik) = true
  · have heq' : Ik' = Ik := beq_iff_eq.mp heq; subst heq'
    simp only [heq, Option.isSome_some, List.mem_append, List.mem_singleton, or_true,
      decide_true, idxOf_append_singleton_self hmem, Option.some.injEq, true_and]
    exact fun _ => hk_eq
  · have hne : Ik' ≠ Ik := fun h => by subst h; simp at heq
    simp only [heq, List.mem_append, List.mem_singleton, hne, or_false]
    exact ⟨htL, htF, fun hmem' => by rw [idxOf_append_singleton_of_mem hmem']; exact hidx hmem'⟩

theorem bookSync_update_cache (j : ℕ) (k_fs : K) {sL : LS} {sF : FSS} (hbs : BSync j k_fs sL sF)
    (t : ℕ) (Tc : T) (σ' : Sig) (kL kF : K) (idx? : Option ℕ) (ext : Bool)
    (h_tstar : t = mo.tStar →
      ∃ idx, idx? = some idx ∧ ext = (idx == j) ∧ (idx = j → kL = k_fs) ∧ (idx ≠ j → kL = kF))
    (h_ne : t ≠ mo.tStar → idx? = none ∧ ext = false ∧ kL = kF) :
    BSync j k_fs
      { sL with cache := update sL.cache t (some (Tc, σ', kL, idx?)) }
      { sF with cache := update sF.cache t (some (Tc, σ', kF, ext)) } := by
  obtain ⟨hsess, hnodup, htab, hcache_ne, hcache_eq⟩ := hbs
  refine ⟨hsess, hnodup, htab, fun t' ht' => ?_, ?_⟩
  · dsimp only; by_cases heq : t' = t
    · subst heq; obtain ⟨rfl, rfl, rfl⟩ := h_ne ht'; simp only [update_self]; exact Or.inr ⟨Tc, σ', kL, rfl, rfl⟩
    · simp only [update_of_ne heq]; exact hcache_ne t' ht'
  · dsimp only; by_cases heq : mo.tStar = t
    · subst heq; obtain ⟨idx, rfl, rfl, h1, h2⟩ := h_tstar rfl; simp only [update_self]; exact Or.inr ⟨Tc, σ', kL, kF, idx, rfl, rfl, h1, h2⟩
    · simp only [update_of_ne heq]; exact hcache_eq

theorem simulateQ_implFS_run_lift_sampleT {α : Type} [SampleableType α]
    (sF : FSS) (st : FSG) :
    (SimF
      ((StateT.lift (sampleT α) :
        FHM α).run sF)).run st =
      (($ᵗ α : ProbComp α) >>= fun a => pure ((a, sF), st)) := by
  have h1 : ((StateT.lift (sampleT α) :
      FHM α).run sF) =
      (sampleT α >>= fun a => pure (a, sF)) := by
    simp [StateT.run_lift, map_eq_bind_pure_comp]
  rw [h1]
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    simulateQ_sampleT_run, bind_assoc, pure_bind]

private abbrev LookupRegRel (j : ℕ) (k_fs : K) (sL : LS) (sF : FSS) (st : FSG)
    (rL : (K × ℕ) × LS)
    (rF : ((K × Bool) × FSS) × FSG) : Prop :=
  rF.2 = st ∧
  rF.1.1.2 = (rL.1.2 == j) ∧
  (rL.1.2 = j → rL.1.1 = k_fs) ∧
  (rL.1.2 ≠ j → rL.1.1 = rF.1.1.1) ∧
  (sL.sessions = [] → rL.1.2 = 0) ∧
  rL.2.cache = sL.cache ∧
  rF.1.2.cache = sF.cache ∧
  rF.1.2.fsTrans = sF.fsTrans ∧
  rF.1.2.fsCount = sF.fsCount ∧
  rF.1.2.fsSCorr = sF.fsSCorr ∧
  rF.1.2.ext = sF.ext ∧
  BSync j k_fs rL.2 rF.1.2

private abbrev RootRegRel (j : ℕ) (k_fs : K) (t : ℕ) (sL : LS) (sF : FSS) (st : FSG)
    (rL : (Sig × K × Option ℕ) × LS)
    (rF : ((Sig × K × Bool) × FSS) × FSG) : Prop :=
  rF.2 = st ∧
  rL.1.1 = rF.1.1.1 ∧
  (t = mo.tStar →
    ∃ idx,
      rL.1.2.2 = some idx ∧
      rF.1.1.2.2 = (idx == j) ∧
      (idx = j → rL.1.2.1 = k_fs) ∧
      (idx ≠ j → rL.1.2.1 = rF.1.1.2.1) ∧
      (sL.sessions = [] → idx = 0)) ∧
  (t ≠ mo.tStar →
    rL.1.2.2 = none ∧
    rF.1.1.2.2 = false ∧
    rL.1.2.1 = rF.1.1.2.1 ∧
    rL.2.sessions = sL.sessions) ∧
  rL.2.cache = sL.cache ∧
  rF.1.2.cache = sF.cache ∧
  rF.1.2.fsTrans = sF.fsTrans ∧
  rF.1.2.fsCount = sF.fsCount ∧
  rF.1.2.fsSCorr = sF.fsSCorr ∧
  rF.1.2.ext = sF.ext ∧
  BSync j k_fs rL.2 rF.1.2

private theorem leComp_lookup_regSess (j : ℕ) (k_fs : K) (Ik : I) {sL : LS} {sF : FSS}
    (hbs : BSync j k_fs sL sF) (hnot_th : ¬(mo.tL.isSome = true ∧ mo.tStar = mo.tH))
    (st : FSG) :
    LeComp (LookupRegRel mo j k_fs sL sF st)
      (SimL
        (((lookupFLFixed j k_fs Ik >>= fun k => regSess Ik >>= fun idx => pure (k, idx)) :
          LHM (K × ℕ)).run sL))
      ((SimF
        (((lookupF Ik >>= fun k => isExt j Ik >>= fun ext => pure (k, ext)) :
          FHM (K × Bool)).run sF)).run st) := by
  obtain ⟨hsess, hnodup, htab, hcache_ne, hcache_eq⟩ := hbs
  obtain ⟨htL, htF, hidx⟩ := htab hnot_th Ik
  unfold lookupFLFixed lookupF regSess isExt
  by_cases hmem : Ik ∈ sL.sessions
  · have hmemF : Ik ∈ sF.sessions := hsess ▸ hmem
    have hL_s : (sL.table.lookup Ik).isSome = true := by simpa [hmem] using htL
    have hF_s : (sF.table.lookup Ik).isSome = true := by simpa [hmem] using htF
    obtain ⟨kL, hkL⟩ := Option.isSome_iff_exists.mp hL_s
    obtain ⟨kF, hkF⟩ := Option.isSome_iff_exists.mp hF_s
    obtain ⟨h_eq_j, h_ne_j⟩ := hidx hmem
    srun [hkL, hkF, hmem, hmemF]
    exact LeComp.pure ⟨rfl, by rw [hsess], fun hj => Option.some.inj (hkL ▸ h_eq_j hj),
      fun hne => Option.some.inj (hkL ▸ hkF ▸ h_ne_j hne), fun hemp => by simp [hemp] at hmem,
      rfl, rfl, rfl, rfl, rfl, rfl, ⟨hsess, hnodup, htab, hcache_ne, hcache_eq⟩⟩
  · have hmemF : Ik ∉ sF.sessions := hsess ▸ hmem
    have hnoneL : sL.table.lookup Ik = none := by cases h : sL.table.lookup Ik with | none => rfl | some _ => simp [h, hmem] at htL
    have hnoneF : sF.table.lookup Ik = none := by cases h : sF.table.lookup Ik with | none => rfl | some _ => simp [h, hmem] at htF
    srun [hnoneL, hnoneF, hmem, hmemF, simulateQ_implFS_run_lift_sampleT, simulateQ_lImpl_run_lift_sampleT]
    refine LeComp.sample_bind ($ᵗ K) fun k _ => ?_
    have hk : (sL.sessions.length = j → (if sL.sessions.length == j then k_fs else k) = k_fs) ∧
        (sL.sessions.length ≠ j → (if sL.sessions.length == j then k_fs else k) = k) :=
      ⟨fun h => by simp [h], fun h => by simp [beq_eq_false_iff_ne.mpr h]⟩
    exact LeComp.pure ⟨rfl, by rw [hsess], hk.1, hk.2, fun hemp => by simp [hemp],
      rfl, rfl, rfl, rfl, rfl, rfl,
      bookSync_insert mo j k_fs ⟨hsess, hnodup, htab, hcache_ne, hcache_eq⟩ Ik hmem _ k hk⟩

private theorem leComp_lookup_regSess_bind {α β : Type} {R : α → β → Prop}
    (j : ℕ) (k_fs : K) (Ik : I) {sL : LS} {sF : FSS} (hbs : BSync j k_fs sL sF)
    (hnot_th : ¬(mo.tL.isSome = true ∧ mo.tStar = mo.tH)) (st : FSG)
    (fL : (K × ℕ) × LS → ProbComp α) (fF : ((K × Bool) × FSS) × FSG → ProbComp β)
    (hf : ∀ rL rF, LookupRegRel mo j k_fs sL sF st rL rF → LeComp R (fL rL) (fF rF)) :
    LeComp R
      (SimL ((lookupFLFixed j k_fs Ik).run sL) >>= fun x =>
        SimL ((regSess Ik).run x.2) >>= fun x_1 =>
        fL ((x.1, x_1.1), x_1.2))
      ((SimF ((lookupF Ik).run sF)).run st >>= fun p =>
        (SimF ((isExt j Ik).run p.1.2)).run p.2 >>= fun p_1 =>
        fF (((p.1.1, p_1.1.1), p_1.1.2), p_1.2)) := by
  simpa only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
    bind_assoc, pure_bind] using
    LeComp.bind (leComp_lookup_regSess fs mo j k_fs Ik hbs hnot_th st) hf

private theorem leComp_root_regSessOf (j : ℕ) (k_fs : K) (t : ℕ) (Ik : I) (σ : Sig)
    {sL : LS} {sF : FSS} (hbs : BSync j k_fs sL sF)
    (hsess_empty : t = mo.tStar → mo.tL.isSome = true → t = mo.tH → sL.sessions = [])
    (st : FSG) :
    LeComp (RootRegRel mo j k_fs t sL sF st)
      (SimL
        (((rootLFixed prng mo j k_fs t Ik σ >>= fun (σ', k, sid) =>
            regSessOf sid >>= fun idx? => pure (σ', k, idx?)) :
          LHM (Sig × K × Option ℕ)).run sL))
      ((SimF
        (((rootFS prng mo t Ik σ >>= fun (σ', k, sid) =>
            extOf j sid >>= fun ext => pure (σ', k, ext)) :
          FHM (Sig × K × Bool)).run sF)).run st) := by
  unfold rootLFixed rootFS
  by_cases hgt : mo.tStar < t
  · have hne : t ≠ mo.tStar := by omega
    srun [hgt, regSessOf, extOf]
    exact LeComp.pure ⟨rfl, rfl, fun h => False.elim (hne h),
      fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hbs⟩
  · simp only [hgt, ↓reduceIte]
    by_cases heq : t = mo.tStar
    · subst heq; simp only [↓reduceIte]
      by_cases hth : (mo.tL.isSome && decide (mo.tStar = mo.tH)) = true
      · have hth' : mo.tL.isSome = true ∧ mo.tStar = mo.tH := by simpa [Bool.and_eq_true] using hth
        have hempL : sL.sessions = [] := hsess_empty rfl hth'.1 hth'.2
        have hempF : sF.sessions = [] := hbs.1 ▸ hempL
        srun [hth, regSessOf, regSess, extOf, isExt,
          StateT.run_map, simulateQ_lImpl_run_lift_sampleT, simulateQ_implFS_run_lift_sampleT]
        refine LeComp.sample_bind ($ᵗ I) fun Ir _ => LeComp.sample_bind ($ᵗ K) fun k _ => ?_
        srun [hempL, hempF, List.not_mem_nil, not_false_eq_true, decide_true, Bool.true_and,
          List.length_nil, List.nil_append]
        exact LeComp.pure ⟨rfl, rfl,
          fun _ => ⟨0, rfl, rfl, fun h0j => by simp [h0j],
            fun h0ne => by simp [beq_eq_false_iff_ne.mpr h0ne], fun _ => rfl⟩,
          fun hne => False.elim (hne rfl), rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨rfl, List.nodup_singleton Ir, fun hnot => False.elim (hnot hth'),
            hbs.2.2.2.1, hbs.2.2.2.2⟩⟩
      · have hnot_th : ¬(mo.tL.isSome = true ∧ mo.tStar = mo.tH) := fun ⟨h1, h2⟩ => hth (by simp [h1, h2])
        srun [Bool.eq_false_iff.mpr hth, regSessOf, extOf, StateT.run_map, map_eq_bind_pure_comp, Function.comp_apply]
        refine leComp_lookup_regSess_bind fs mo j k_fs Ik hbs hnot_th st
          (fun rL => pure (((prng.up σ Ik).1, rL.1.1, some rL.1.2), rL.2))
          (fun rF => pure ((((prng.up σ Ik).1, rF.1.1.1, rF.1.1.2), rF.1.2), rF.2)) ?_
        rintro rL rF ⟨hr_st, hr_ext, hr_eq_j, hr_ne_j, hr_emp, hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs⟩
        exact LeComp.pure ⟨hr_st, rfl, fun _ => ⟨rL.1.2, rfl, hr_ext, hr_eq_j, hr_ne_j, hr_emp⟩,
          fun hne => False.elim (hne rfl), hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs⟩
    · simp only [heq, ↓reduceIte]
      by_cases hth : (mo.tL.isSome && decide (t = mo.tH)) = true
      · srun [hth, regSessOf, extOf, simulateQ_lImpl_run_lift_sampleT, simulateQ_implFS_run_lift_sampleT]
        exact LeComp.sample_bind ($ᵗ I) fun _ _ => LeComp.pure ⟨rfl, rfl,
          fun h => False.elim (heq h), fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hbs⟩
      · srun [Bool.eq_false_iff.mpr hth, regSessOf, extOf]
        exact LeComp.pure ⟨rfl, rfl, fun h => False.elim (heq h),
          fun _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, hbs⟩

private theorem leComp_root_regSessOf_bind {α β : Type} {R : α → β → Prop}
    (j : ℕ) (k_fs : K) (t : ℕ) (Ik : I) (σ : Sig) {sL : LS} {sF : FSS}
    (hbs : BSync j k_fs sL sF)
    (hsess_empty : t = mo.tStar → mo.tL.isSome = true → t = mo.tH → sL.sessions = [])
    (st : FSG) (fL : (Sig × K × Option ℕ) × LS → ProbComp α)
    (fF : ((Sig × K × Bool) × FSS) × FSG → ProbComp β)
    (hf : ∀ rL rF, RootRegRel mo j k_fs t sL sF st rL rF → LeComp R (fL rL) (fF rF)) :
    LeComp R
      (SimL ((rootLFixed prng mo j k_fs t Ik σ).run sL) >>= fun x =>
        SimL ((regSessOf x.1.2.2).run x.2) >>= fun x_1 =>
        fL ((x.1.1, x.1.2.1, x_1.1), x_1.2))
      ((SimF ((rootFS prng mo t Ik σ).run sF)).run st >>= fun p =>
        (SimF ((extOf j p.1.1.2.2).run p.1.2)).run p.2 >>= fun p_1 =>
        fF (((p.1.1.1, p.1.1.2.1, p_1.1.1), p_1.1.2), p_1.2)) := by
  simpa only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
    bind_assoc, pure_bind] using
    LeComp.bind (leComp_root_regSessOf prng fs mo j k_fs t Ik σ hbs hsess_empty st) hf

/-! ### State invariant `SyncLFS` and oracle steps -/

theorem simulateQ_implFS_transmitQuery (h : Header T) (m : M) (sF : FSS) (st : FSG) :
    (SimF ((liftF (FSAEAD.transmitQuery (SenderState := SS) (ReceiverState := RS) h m)).run sF)).run st =
      pure (((FSAEAD.transmit fs st h m).1, sF), (FSAEAD.transmit fs st h m).2) := by
  simp [liftF, StateT.run_lift, map_eq_bind_pure_comp, FSAEAD.transmitQuery, implFS, FSAEAD.oracleImpl,
    FSAEAD.transmitImpl, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]; rfl

theorem simulateQ_implFS_corruptSenderQuery (sF : FSS) (st : FSG) :
    (SimF ((liftF (FSAEAD.corruptSenderQuery (ReceiverState := RS) (AssocData := Header T) (Message := M) (Ciphertext := E))).run sF)).run st =
      pure (((FSAEAD.corruptSender st).1, sF), (FSAEAD.corruptSender st).2) := by
  simp [liftF, StateT.run_lift, map_eq_bind_pure_comp, FSAEAD.corruptSenderQuery, implFS, FSAEAD.oracleImpl,
    FSAEAD.corruptSenderImpl, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]; rfl

theorem simulateQ_implFS_deliverQuery (h : Header T) (e : E) (sF : FSS) (st : FSG) :
    (SimF ((liftF (FSAEAD.deliverQuery (SenderState := SS) (ReceiverState := RS) h e)).run sF)).run st =
      pure (((FSAEAD.deliver fs st h e).1, sF), (FSAEAD.deliver fs st h e).2) := by
  simp [liftF, StateT.run_lift, map_eq_bind_pure_comp, FSAEAD.deliverQuery, implFS, FSAEAD.oracleImpl,
    FSAEAD.deliverImpl, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]; rfl

theorem simulateQ_implFS_injectQuery (h : Header T) (e : E) (sF : FSS) (st : FSG) :
    (SimF ((liftF (FSAEAD.injectQuery (SenderState := SS) (ReceiverState := RS) h e)).run sF)).run st =
      pure (((FSAEAD.inject fs st h e).1, sF), (FSAEAD.inject fs st h e).2) := by
  simp [liftF, StateT.run_lift, map_eq_bind_pure_comp, FSAEAD.injectQuery, implFS, FSAEAD.oracleImpl,
    FSAEAD.injectImpl, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]; rfl

@[expose] def SenderIsJ (j : ℕ) (esL : ESL) : Prop :=
  (mo.tStar = 0 ∧ j = 0) ∨
  ∃ Tc σc k, esL.h.cache mo.tStar = some (Tc, σc, k, some j)

local notation "SIsJ" => SenderIsJ mo

/-- Full synchronization invariant between `esL : EStateL`, `esF : EStateF`, and
`st : FSGameState`. -/
structure SyncLFS (j : ℕ) (k_fs : K) (esL : ESL) (esF : ESF)
    (st : FSG) : Prop where
  habortL : esL.abort = false
  habortF : esF.abort = false
  hwinL : esL.g.win = false
  hwinF : esF.g.win = false
  hwinFS : st.win = false
  hendedFS : st.ended = false
  hchallFS : st.challengesInTransit = []
  hextF : esF.h.ext = none
  hepoch : esL.g.epoch = esF.g.epoch
  hidx : esL.g.idx = esF.g.idx
  htL : esL.g.tL = esF.g.tL
  htrans : esL.g.trans = esF.g.trans
  hchall : esL.g.chall = []
  hchallF : esF.g.chall = []
  hcomp : esL.g.comp = esF.g.comp
  hcomp_inv : ∀ pos ∈ esL.g.comp, healedBy esL.g.tL (2 + Δcka) pos.epoch = false
  hmaxAcc : esL.g.maxAcc = esF.g.maxAcc
  hb : esL.g.b = esF.g.b
  hleaks : esL.g.leaks = esF.g.leaks
  hcorrs : esL.g.corrs = esF.g.corrs
  hbs : BSync j k_fs esL.h esF.h
  hcache_zero : esL.h.cache 0 = none
  hcache_gt : ∀ t, (esL.g.st (Party.senderOf t)).tcur < t → esL.h.cache t = none
  hsess_before :
    (esL.g.st (PSt)).tcur < mo.tStar →
    mo.tL.isSome = true → mo.tStar = mo.tH → esL.h.sessions = []
  hidL : ∀ P, (esL.g.st P).id = P
  hidF : ∀ P, (esF.g.st P).id = P
  hroot : ∀ P, (esL.g.st P).root = (esF.g.st P).root
  hγ : ∀ P, (esL.g.st P).γ = (esF.g.st P).γ
  hTcur : ∀ P, (esL.g.st P).curCkaMsg = (esF.g.st P).curCkaMsg
  htcur : ∀ P, (esL.g.st P).tcur = (esF.g.st P).tcur
  htcur_epoch : ∀ P, (esL.g.st P).tcur = esL.g.epoch P
  htcur_le_qep : ∀ P, P.sendsIn (esL.g.st P).tcur = true → (esL.g.st P).tcur ≤ qep
  hTcur_sender : ∀ P, P.sendsIn (esL.g.st P).tcur = true → 0 < (esL.g.st P).tcur →
    ∃ Tc σc k idx?, esL.h.cache (esL.g.st P).tcur = some (Tc, σc, k, idx?) ∧
      (esL.g.st P).curCkaMsg = some Tc
  hvS_some : ∀ P, P.sendsIn (esL.g.st P).tcur = true → (esL.g.st P).vS ≠ none
  hvS : ∀ P,
    ((esL.g.st P).vS = none ∧ (esF.g.st P).vS = none) ∨
    (∃ ss idx?, (esL.g.st P).vS = some (ss, idx?) ∧ (esF.g.st P).vS = some (some ss) ∧
      idx? ≠ some j ∧
      (P = PSt → (esL.g.st P).tcur = mo.tStar → ¬ SIsJ j esL)) ∨
    (P = PSt ∧
      mo.tStar ≤ (esL.g.st P).tcur ∧
      mo.tStar ≤ qep ∧
      (P.sendsIn (esL.g.st P).tcur = true →
        (esL.g.st P).tcur = mo.tStar ∧ st.lastSentIdx = esL.g.idx P) ∧
      SIsJ j esL ∧
      (esL.g.st P).vS = some (st.senderState, some j) ∧
      (esF.g.st P).vS = some none)
  hvR_other : ∀ P t, (P, t) ≠ (PRt, mo.tStar) →
    ((esL.g.st P).vR t = none ∧ (esF.g.st P).vR t = none) ∨
    ∃ rs idx?, (esL.g.st P).vR t = some (rs, idx?) ∧ (esF.g.st P).vR t = some (some rs) ∧
      idx? ≠ some j
  hvR_target_lt :
    (esL.g.st (PRt)).tcur < mo.tStar →
    (esL.g.st (PRt)).vR mo.tStar = none ∧
    (esF.g.st (PRt)).vR mo.tStar = none ∧
    st.receiverState = fs.initReceiver k_fs
  hvR_target_ge :
    mo.tStar ≤ (esL.g.st (PRt)).tcur →
    SIsJ j esL ∧
    (esL.g.st (PRt)).vR mo.tStar = some (st.receiverState, some j) ∧
    (esF.g.st (PRt)).vR mo.tStar = some none
  hfsCount : esF.h.fsCount = st.lastSentIdx
  hfsTrans : esF.h.fsTrans = st.inTransit.map (fun r => (r.idx, r.ad, r.ct))
  hfsSCorr : esF.h.fsSCorr = st.senderCorruptedAt.isSome
  htrans_wf : ∀ r ∈ esL.g.trans,
    r.pos.epoch = r.ct.1.1 ∧
    r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ (esL.g.st r.pos.sender).tcur ∧
    (0 < r.pos.epoch → ∃ Tc σc k idx?, esL.h.cache r.pos.epoch = some (Tc, σc, k, idx?) ∧
      r.ct.1 = (r.pos.epoch, some Tc)) ∧
    (r.pos.epoch = mo.tStar → SIsJ j esL → r.pos.idx ≤ st.lastSentIdx)
  hnot_senderJ : ¬ SIsJ j esL →
    st.senderState = fs.initSender k_fs ∧
    st.lastSentIdx = 0 ∧
    st.senderCorruptedAt = none ∧
    st.inTransit = []
  hsenderJ_trans : SIsJ j esL →
    st.inTransit = (esL.g.trans.filter (fun r => r.pos.epoch == mo.tStar)).map
      (fun r => ⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩)
  hcorr_sync : ∀ corrAt, st.senderCorruptedAt = some corrAt →
    SIsJ j esL ∧
    mo.tStar ≤ qep ∧
    healedBy esL.g.tL (2 + Δcka) mo.tStar = false ∧
    (∀ r ∈ esL.g.trans, r.pos.epoch = mo.tStar → corrAt < r.pos.idx → r.pos ∈ esL.g.comp)

@[expose] def StepRelFS {α : Type} (j : ℕ) (k_fs : K) (rL : α × ESL)
    (rF : (α × ESF) × FSG) : Prop :=
  LDead j rL.2 ∨
  rF.2.win = true ∨
  (rL.1 = rF.1.1 ∧ SyncLFS fs Δcka qep mo j k_fs rL.2 rF.1.2 rF.2)

local notation "SLFS" => SyncLFS fs Δcka qep mo
local notation "SRFS" => StepRelFS fs Δcka qep mo

theorem lhsDead_of_abort (j : ℕ) (esL : ESL) :
    LDead j { esL with abort := true } := by
  exact Or.inl ⟨by simp, by simp [authOut]⟩

theorem leComp_challE (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (q : Party × M × M × Option CCoins) {esL : ESL} {esF : ESF} {st : FSG}
    (hs : SLFS j k_fs esL esF st) :
    LeComp (SRFS j k_fs)
      (SimL ((challE (HkLF j k_fs) (2 + Δcka) qep mo.cfg mo.policy q).run esL))
      ((SimF
        ((challE (HkFS j) (2 + Δcka) qep mo.cfg mo.policy q).run esF)).run st) := by
  rcases q with ⟨P, m₀, m₁, r⟩
  have hcfg : ∀ t, (mo.cfg (M := M)).challAllowedIn t = false := by
    intro t
    simp [Mode.cfg, hauth, Config.auth]
  unfold challE
  simp only [StateT.run_bind, StateT.run_get, pure_bind,
    hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  cases esL.g.epMgmt (2 + Δcka) qep P r.isSome <;>
    cases esF.g.epMgmt (2 + Δcka) qep P r.isSome <;>
    simp only [hcfg, Bool.not_false, Bool.or_true, ↓reduceIte,
      StateT.run_pure, simulateQ_pure] <;>
    exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))

theorem corrDoom_true_of_ge (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true)
    {St Msg C : Type} (g : GameState St Msg C)
    (hge : mo.tStar ≤ g.epoch (PRt)) :
    mo.policy.corrDoom g (PRt) = true := by
  simp only [Policy.corrDoom, Mode.policy, beq_self_eq_true, hauth, ↓reduceIte, Bool.true_and]
  simp only [lastLeakGuessAdmissible, healedBy] at hvg
  cases h : mo.tL with
  | none => rfl
  | some l =>
    rw [h] at hvg
    simp only [decide_eq_true_eq] at hvg
    simp only [ltOpt, decide_eq_true_eq]
    omega

theorem healedBy_leak_false_of_false {tL : Option ℕ} {Δ t l : ℕ}
    (h : healedBy tL Δ t = false) :
    healedBy (some (maxOpt tL l)) Δ t = false :=
  healedBy_leak_false tL l Δ t h

theorem healedBy_leak_false_of_le {tL : Option ℕ} {Δ t l : ℕ} (hΔ : 0 < Δ) (hle : t ≤ l) :
    healedBy (some (maxOpt tL l)) Δ t = false := by
  simp only [healedBy, decide_eq_false_iff_not]; cases tL <;> simp [maxOpt, Nat.max_def] <;> [omega; (split <;> omega)]

theorem leComp_corrE (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true) (P : Party) {esL : ESL}
    {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st) :
    LeComp (SRFS j k_fs)
      (SimL ((corrE (HkLF j k_fs) mo.policy P).run esL))
      ((SimF ((corrE (HkFS j) mo.policy P).run esF)).run st) := by
  have hcorrAll : esF.g.corrAllowed P = esL.g.corrAllowed P := by
    simp only [GameState.corrAllowed, ← hs.hchallF, hs.hchall, ← hs.htrans, ← hs.hcomp]
  unfold corrE
  srun [hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, Bool.false_or, hcorrAll]
  by_cases hallow : esL.g.corrAllowed P = true
  · simp only [hallow, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hdoom_eq : (mo.policy.leakDoom esF.g (esF.g.afterCorr P) || mo.policy.corrDoom esF.g P) =
        (mo.policy.leakDoom esL.g (esL.g.afterCorr P) || mo.policy.corrDoom esL.g P) := by
      simp only [Policy.leakDoom, Policy.corrDoom, GameState.afterCorr, GameState.leak, ← hs.hepoch, ← hs.htL, ← hs.hleaks]
    rw [hdoom_eq]
    by_cases hdoom : (mo.policy.leakDoom esL.g (esL.g.afterCorr P) || mo.policy.corrDoom esL.g P) = true
    · srun [hdoom, abortE]; exact LeComp.pure (Or.inl (lhsDead_of_abort Δcka mo j esL))
    · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
      have hlt_recv : P = PRt → (esL.g.st (PRt)).tcur < mo.tStar := fun hP => by
        subst hP; rw [hs.htcur_epoch]; by_contra hge
        have hcd := corrDoom_true_of_ge Δcka mo hauth hvg esL.g (Nat.le_of_not_lt hge); simp [hcd] at hdoom
      have hvR_tStar : (esF.g.st P).vR mo.tStar ≠ some none := by
        by_cases hP : P = PRt
        · rw [hP, (hs.hvR_target_lt (hlt_recv hP)).2.1]; simp
        · rcases hs.hvR_other P mo.tStar (fun h => hP (Prod.ext_iff.mp h).1) with ⟨_, hF⟩ | ⟨_, _, _, hF, _⟩ <;> simp [hF]
      have hvR_eq : ∀ t, (match (esF.g.st P).vR t with
            | some (some rs) => some rs | some none => none | none => none) = ((esL.g.st P).vR t).map Prod.fst := fun t => by
        by_cases hPt : (P, t) = (PRt, mo.tStar)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hPt; obtain ⟨hL, hF, _⟩ := hs.hvR_target_lt (hlt_recv rfl); rw [hL, hF]; rfl
        · rcases hs.hvR_other P t hPt with ⟨hL, hF⟩ | ⟨_, _, hL, hF, _⟩ <;> (rw [hL, hF]; rfl)
      have hcorr_pres : ∀ corrAt, st.senderCorruptedAt = some corrAt →
          SIsJ j esL ∧ mo.tStar ≤ qep ∧ healedBy (esL.g.afterCorr P).tL (2 + Δcka) mo.tStar = false ∧
          (∀ r ∈ (esL.g.afterCorr P).trans, r.pos.epoch = mo.tStar → corrAt < r.pos.idx → r.pos ∈ (esL.g.afterCorr P).comp) :=
        fun corrAt hcorr => let ⟨hsJ, hqep, hheal, hcomp_mem⟩ := hs.hcorr_sync corrAt hcorr
          ⟨hsJ, hqep, healedBy_leak_false_of_false hheal, fun r hr he hlt => List.mem_append_right _ (hcomp_mem r hr he hlt)⟩
      have hreal : ∀ (vSL : Option (SS × Option ℕ)) (vSF : Option SS), vSL.map Prod.fst = vSF →
          realParty (esL.g.st P) (esL.g.st P).γ (esL.g.st P).root (vSL.map Prod.fst) (fun t => ((esL.g.st P).vR t).map Prod.fst) =
          realParty (esF.g.st P) (esF.g.st P).γ (esF.g.st P).root vSF
            (fun t => match (esF.g.st P).vR t with | some (some rs) => some rs | some none => none | none => none) :=
        fun _ _ hv => by
          dsimp only [realParty]
          congr 1; exact (hs.hidL P).trans (hs.hidF P).symm; exact hs.hroot P
          exact funext fun t => (hvR_eq t).symm; exact hs.hγ P; exact hs.hTcur P; exact hs.htcur P
      have hs_after : SLFS j k_fs { esL with g := esL.g.afterCorr P } { esF with g := esF.g.afterCorr P } st :=
        { hs with
          htL := by simp [GameState.afterCorr, GameState.leak, hs.htL, hs.hepoch]
          hcomp := by simp [GameState.afterCorr, GameState.leak, hs.htrans, hs.hcomp]
          hcomp_inv := comp_inv_afterCorr esL.g (2 + Δcka) (by omega) P
            (fun r hr => by rw [← hs.htcur_epoch r.pos.sender]; exact (hs.htrans_wf r hr).2.2.1) hs.hcomp_inv
          hleaks := by simp [GameState.afterCorr, GameState.leak, hs.htL, hs.hepoch, hs.hleaks]
          hcorrs := by simp [GameState.afterCorr, GameState.leak, hs.hepoch, hs.hcorrs]
          hcorr_sync := hcorr_pres }
      have hvr_cases : (esF.g.st P).vR mo.tStar = none ∨ ∃ rs, (esF.g.st P).vR mo.tStar = some (some rs) := by
        cases h : (esF.g.st P).vR mo.tStar with
        | none => exact Or.inl rfl
        | some v => cases v with | none => exact False.elim (hvR_tStar h) | some rs => exact Or.inr ⟨rs, rfl⟩
      rcases hs.hvS P with ⟨hvSL, hvSF⟩ | ⟨ss, idx?, hvSL, hvSF, _, _⟩ | ⟨_, _, hqep_s, _, hsJ, hvSL, hvSF⟩
      · rcases hvr_cases with hvr | ⟨rs, hvr⟩ <;>
          (srun [run_liftH, hooksLocalFixed, hooksFS, hvSL, hvSF, hvr]
           exact LeComp.pure (Or.inr (Or.inr ⟨congrArg some (hreal none none rfl), hs_after⟩)))
      · rcases hvr_cases with hvr | ⟨rs, hvr⟩ <;>
          (srun [run_liftH, hooksLocalFixed, hooksFS, hvSL, hvSF, hvr]
           exact LeComp.pure (Or.inr (Or.inr ⟨congrArg some (hreal (some (ss, idx?)) (some ss) rfl), hs_after⟩)))
      · have hsync_corr : SLFS j k_fs { esL with g := esL.g.afterCorr P }
            { esF with g := esF.g.afterCorr P, h := { esF.h with fsSCorr := true } }
            { st with senderCorruptedAt := some (st.senderCorruptedAt.getD st.lastSentIdx) } := by
          refine { hs_after with
            hendedFS := hs.hendedFS, hextF := hs.hextF, hfsSCorr := rfl
            hnot_senderJ := fun hnot => False.elim (hnot hsJ), hcorr_sync := fun corrAt hcorr => ?_ }
          dsimp only at hcorr; injection hcorr with hcorr_eq; subst hcorr_eq
          have hle_max : mo.tStar ≤ max (esL.g.epoch .A) (esL.g.epoch .B) := by
            have hep : mo.tStar ≤ esL.g.epoch P := by rwa [← hs.htcur_epoch P]
            cases P <;> omega
          refine ⟨hsJ, hqep_s, healedBy_leak_false_of_le (by omega) hle_max, fun r hr he hlt => ?_⟩
          cases hsc : st.senderCorruptedAt with
          | none => rw [hsc, Option.getD_none] at hlt; have := (hs.htrans_wf r hr).2.2.2.2 he hsJ; omega
          | some c₀ => rw [hsc, Option.getD_some] at hlt; exact (hcorr_pres c₀ hsc).2.2.2 r hr he hlt
        rcases hvr_cases with hvr | ⟨rs, hvr⟩ <;>
          (srun [run_liftH, hooksLocalFixed, hooksFS, hvSL, hvSF, hvr, hs.hextF,
             simulateQ_implFS_corruptSenderQuery, FSAEAD.corruptSender, hs.hendedFS]
           exact LeComp.pure (Or.inr (Or.inr
             ⟨congrArg some (hreal (some (st.senderState, some j)) (some st.senderState) rfl),
              by simpa only [hs.hextF, hs.hendedFS] using hsync_corr⟩)))
  · srun [hallow, Bool.not_false]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))

theorem leComp_init (j : ℕ) (k_fs : K) (b_fs : Bool) :
    LeComp
      (fun (rL : Option (VPL ×
                  VPL) × LS)
           (rF : (Option (VPF ×
                  VPF) × FSS) ×
                  FSG) =>
        ∃ vAL vBL vAF vBF,
          rL.1 = some (vAL, vBL) ∧
          rF.1.1 = some (vAF, vBF) ∧
          let esL : ESL :=
            { g := { st := (fun P => match P with | .A => vAL | .B => vBL), b := false }, h := rL.2 }
          let esF : ESF :=
            { g := { st := (fun P => match P with | .A => vAF | .B => vBF), b := false }, h := rF.1.2 }
          LDead j esL ∨ SLFS j k_fs esL esF rF.2)
      (SimL ((initLocalFixed cka prng fs lam mo j k_fs).run {}))
      ((SimF ((initFS cka prng fs lam mo j).run {})).run (FSAEAD.initState fs k_fs b_fs)) := by
  unfold initLocalFixed initFS
  simp only [StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure,
    simulateQ_lImpl_run_lift_sampleT, simulateQ_implFS_run_lift_sampleT, bind_assoc, pure_bind]
  refine LeComp.sample_bind ($ᵗ KR) fun kr _ => ?_
  refine LeComp.sample_bind ($ᵗ KC) fun kc _ => ?_
  refine leComp_root_regSessOf_bind prng fs mo j k_fs 0 lam (prng.init kr)
    (bookSync_init mo j k_fs) (fun _ _ _ => rfl) (FSAEAD.initState fs k_fs b_fs)
    (fun rL => pure (some (mkParties (cka.initA kc) (cka.initB kc) rL.1.1
      (fs.initSender rL.1.2.1, rL.1.2.2) (fs.initReceiver rL.1.2.1, rL.1.2.2)), rL.2))
    (fun rF => pure ((some (mkParties (cka.initA kc) (cka.initB kc) rF.1.1.1
      (if rF.1.1.2.2 = true then none else some (fs.initSender rF.1.1.2.1))
      (if rF.1.1.2.2 = true then none else some (fs.initReceiver rF.1.1.2.1))),
      rF.1.2), rF.2)) ?_
  intro rL rF ⟨hr_st, hr_σ, hr_tstar, hr_ne, hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs⟩
  refine LeComp.pure ⟨_, _, _, _, rfl, rfl, ?_⟩
  let pL := mkParties (T := T) (cka.initA kc) (cka.initB kc) rL.1.1
    (fs.initSender rL.1.2.1, rL.1.2.2) (fs.initReceiver rL.1.2.1, rL.1.2.2)
  let esL₀ : ESL :=
    { g := { st := (fun P => match P with | .A => pL.1 | .B => pL.2), b := false }, h := rL.2 }
  have hrec0 : Party.receiverOf 0 = .A := rfl
  have hsend0 : Party.senderOf 0 = .B := rfl
  let pF := mkParties (T := T) (cka.initA kc) (cka.initB kc) rF.1.1.1
    (if rF.1.1.2.2 = true then none else some (fs.initSender rF.1.1.2.1))
    (if rF.1.1.2.2 = true then none else some (fs.initReceiver rF.1.1.2.1))
  let esF₀ : ESF :=
    { g := { st := (fun P => match P with | .A => pF.1 | .B => pF.2), b := false }, h := rF.1.2 }
  let mkSync {j' : ℕ} (hbs' : BSync j' k_fs rL.2 rF.1.2)
      (hsess : (esL₀.g.st (PSt)).tcur < mo.tStar → rL.2.sessions = [])
      hvS hvRo hvRlt hvRge hnsJ hsJtr : SLFS j' k_fs esL₀ esF₀ rF.2 :=
    { habortL := rfl, habortF := rfl, hwinL := rfl, hwinF := rfl
      hwinFS := by rw [hr_st]; rfl, hendedFS := by rw [hr_st]; rfl, hchallFS := by rw [hr_st]; rfl
      hextF := hr_ex, hepoch := rfl, hidx := rfl, htL := rfl, htrans := rfl, hchall := rfl
      hchallF := rfl, hcomp := rfl, hcomp_inv := (fun _ h => by cases h), hmaxAcc := rfl
      hb := rfl, hleaks := rfl, hcorrs := rfl, hbs := hbs'
      hcache_zero := by rw [hr_cL], hcache_gt := fun _ _ => by rw [hr_cL]
      hsess_before := fun hlt _ _ => hsess hlt
      hidL := fun P => by cases P <;> rfl, hidF := fun P => by cases P <;> rfl
      hroot := fun P => by cases P <;> exact hr_σ, hγ := fun P => by cases P <;> rfl
      hTcur := fun P => by cases P <;> rfl, htcur := fun P => by cases P <;> rfl
      htcur_epoch := fun P => by cases P <;> rfl
      htcur_le_qep := fun P _ => by cases P <;> simp [esL₀, pL, mkParties]
      hTcur_sender := fun P _ hpos => by cases P <;> simp [esL₀, pL, mkParties] at hpos
      hvS_some := fun P hsends => by cases P <;> simp [Party.sendsIn, esL₀, pL, mkParties] at hsends ⊢
      hvS := hvS, hvR_other := hvRo, hvR_target_lt := hvRlt, hvR_target_ge := hvRge
      hfsCount := by rw [hr_cnt, hr_st]; rfl, hfsTrans := by rw [hr_tr, hr_st]; rfl
      hfsSCorr := by rw [hr_sc, hr_st]; rfl, htrans_wf := fun _ hr => by cases hr
      hnot_senderJ := hnsJ, hsenderJ_trans := hsJtr
      hcorr_sync := fun _ hcorr => by rw [hr_st] at hcorr; cases hcorr }
  by_cases h0 : 0 = mo.tStar
  · obtain ⟨idx, hidx?, hext, h_eq_j, h_ne_j, hidx0⟩ := hr_tstar h0
    have hidx_zero : idx = 0 := hidx0 rfl; subst hidx_zero
    by_cases hj0 : 0 = j
    · subst hj0
      have hkL : rL.1.2.1 = k_fs := h_eq_j rfl
      have hsJ : SIsJ 0 esL₀ := Or.inl ⟨h0.symm, rfl⟩
      refine Or.inr (mkSync hr_bs (fun hlt => by simp [← h0, esL₀, pL, mkParties] at hlt)
        (fun P => by
          cases P
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨by rw [← h0, hsend0], by simp [← h0, esL₀, pL, mkParties],
              by omega, fun _ => ⟨by simp [← h0, esL₀, pL, mkParties], by rw [hr_st]; rfl⟩,
              hsJ, by simp [esL₀, pL, mkParties, hidx?, hkL, hr_st, FSAEAD.initState],
              by simp [esF₀, pF, mkParties, hext]⟩))
        (fun P t hne => by
          cases P
          · have ht0 : t ≠ 0 := fun ht => hne (by subst ht; rw [← h0, hrec0])
            exact Or.inl ⟨by simp [esL₀, pL, mkParties, ht0], by simp [esF₀, pF, mkParties, ht0]⟩
          · exact Or.inl ⟨rfl, rfl⟩)
        (fun hlt => by simp [← h0, esL₀, pL, mkParties] at hlt)
        (fun _ => ⟨hsJ,
          by rw [← h0, hrec0]; simp [esL₀, pL, mkParties, hidx?, hkL, hr_st, FSAEAD.initState],
          by rw [← h0, hrec0]; simp [esF₀, pF, mkParties, hext]⟩)
        (fun hnot => False.elim (hnot hsJ)) (fun _ => by rw [hr_st]; rfl))
    · refine Or.inl (Or.inr ⟨rfl, rfl, fun P => by cases P <;> rfl,
        by simp [← h0, esL₀, pL, mkParties], fun rs hrs => ?_⟩)
      rw [← h0, hrec0] at hrs
      simp only [esL₀, pL, mkParties, ↓reduceIte, hidx?, Option.some.injEq, Prod.mk.injEq] at hrs
      exact hj0 hrs.2
  · obtain ⟨hidx?, hext, hk_eq, hsess0⟩ := hr_ne h0
    have hnot_sJ : ¬ SIsJ j esL₀ := by
      rintro (⟨h1, _⟩ | ⟨Tc, σc, k, h2⟩)
      · exact h0 h1.symm
      · change rL.2.cache mo.tStar = _ at h2; rw [hr_cL] at h2; cases h2
    exact Or.inr (mkSync hr_bs (fun _ => hsess0)
      (fun P => by
        cases P
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨fs.initSender rL.1.2.1, none,
            by simp [esL₀, pL, mkParties, hidx?], by simp [esF₀, pF, mkParties, hext, hk_eq],
            (by intro h; cases h), fun _ htcur => False.elim (h0 htcur)⟩))
      (fun P t _ => by
        cases P
        · by_cases ht0 : t = 0
          · subst ht0
            exact Or.inr ⟨fs.initReceiver rL.1.2.1, none,
              by simp [esL₀, pL, mkParties, hidx?], by simp [esF₀, pF, mkParties, hext, hk_eq],
              (by intro h; cases h)⟩
          · exact Or.inl ⟨by simp [esL₀, pL, mkParties, ht0], by simp [esF₀, pF, mkParties, ht0]⟩
        · exact Or.inl ⟨rfl, rfl⟩)
      (fun _ => by
        have hne0 : mo.tStar ≠ 0 := Ne.symm h0
        cases hR : PRt <;> simp [esL₀, pL, esF₀, pF, mkParties, hne0, hr_st, FSAEAD.initState])
      (fun hge => by cases hR : PRt <;> simp [hR, esL₀, pL, mkParties] at hge <;> omega)
      (fun _ => by rw [hr_st]; exact ⟨rfl, rfl, rfl, rfl⟩)
      (fun hsJ => False.elim (hnot_sJ hsJ)))

theorem bookSync_cache {j : ℕ} {k_fs : K} {sL : LS}
    {sF : FSS} (hbs : BSync j k_fs sL sF) (t : ℕ) :
    (sL.cache t = none ∧ sF.cache t = none) ∨
    ∃ Tc σc kL kF idx? ext,
      sL.cache t = some (Tc, σc, kL, idx?) ∧
      sF.cache t = some (Tc, σc, kF, ext) ∧
      ext = (idx? == some j) ∧
      (idx? = some j → kL = k_fs ∧ t = mo.tStar) ∧
      (idx? ≠ some j → kL = kF) ∧
      (t ≠ mo.tStar → idx? = none) := by
  rcases hbs with ⟨_, _, _, hcache_ne, hcache_eq⟩
  by_cases ht : t = mo.tStar
  · subst ht
    rcases hcache_eq with ⟨h1, h2⟩ | ⟨Tc, σc, kL, kF, idx, h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨Tc, σc, kL, kF, some idx, idx == j, h1, h2, rfl,
        fun h => ⟨h3 (Option.some.inj h), rfl⟩,
        fun h => h4 (fun heq => h (congrArg some heq)),
        fun hne => False.elim (hne rfl)⟩
  · rcases hcache_ne t ht with ⟨h1, h2⟩ | ⟨Tc, σc, k, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨Tc, σc, k, k, none, false, h1, h2, rfl,
        (fun h => by cases h), fun _ => rfl, fun _ => rfl⟩

private abbrev StartSendRel (j : ℕ) (k_fs : K) (t : ℕ) (γ : Γ) (sL : LS) (sF : FSS) (st : FSG)
    (rL : Option (Γ × T × Sig × (SS × Option ℕ)) × LS)
    (rF : (Option (Γ × T × Sig × Option SS) × FSS) ×
           FSG) : Prop :=
  ∃ coins σ' kL kF idx? ext,
    let c := cka.send γ coins
    rL.1 = some (c.1, c.2.1, σ', (fs.initSender kL, idx?)) ∧
    rF.1.1 = some (c.1, c.2.1, σ', if ext then none else some (fs.initSender kF)) ∧
    rF.2 = st ∧
    (t = mo.tStar →
      ∃ idx, idx? = some idx ∧ ext = (idx == j) ∧
        (idx = j → kL = k_fs) ∧ (idx ≠ j → kL = kF) ∧ (sL.sessions = [] → idx = 0)) ∧
    (t ≠ mo.tStar → idx? = none ∧ ext = false ∧ kL = kF ∧ rL.2.sessions = sL.sessions) ∧
    rL.2.cache = update sL.cache t (some (c.2.1, σ', kL, idx?)) ∧
    rF.1.2.cache = update sF.cache t (some (c.2.1, σ', kF, ext)) ∧
    rF.1.2.fsTrans = sF.fsTrans ∧ rF.1.2.fsCount = sF.fsCount ∧
    rF.1.2.fsSCorr = sF.fsSCorr ∧ rF.1.2.ext = sF.ext ∧
    BSync j k_fs rL.2 rF.1.2

private theorem leComp_startSend (j : ℕ) (k_fs : K) (ctxL : CtxL) (ctxF : CtxF)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (r : Option CCoins) {sL : LS} {sF : FSS}
    (hbs : BSync j k_fs sL sF)
    (hsess_empty : t = mo.tStar → mo.tL.isSome = true → t = mo.tH → sL.sessions = [])
    (st : FSG) :
    LeComp (StartSendRel cka fs mo j k_fs t γ sL sF st)
      (SimL (((HkLF j k_fs).startSend ctxL P t γ σ r).run sL))
      ((SimF (((HkFS j).startSend ctxF P t γ σ r).run sF)).run st) := by
  have hsome : ∀ coins : CCoins,
      LeComp (StartSendRel cka fs mo j k_fs t γ sL sF st)
        (SimL (((HkLF j k_fs).startSend ctxL P t γ σ (some coins)).run sL))
        ((SimF (((HkFS j).startSend ctxF P t γ σ (some coins)).run sF)).run st) := by
    intro coins; let c := cka.send γ coins
    srun [hooksLocalFixed, hooksFS]
    refine leComp_root_regSessOf_bind prng fs mo j k_fs t c.2.2 σ hbs hsess_empty st
      (fun rL => pure (some (c.1, c.2.1, rL.1.1, (fs.initSender rL.1.2.1, rL.1.2.2)),
        { rL.2 with cache := update rL.2.cache t (some (c.2.1, rL.1.1, rL.1.2.1, rL.1.2.2)) }))
      (fun rF => pure ((some (c.1, c.2.1, rF.1.1.1, if rF.1.1.2.2 = true then none else some (fs.initSender rF.1.1.2.1)),
        { rF.1.2 with cache := update rF.1.2.cache t (some (c.2.1, rF.1.1.1, rF.1.1.2.1, rF.1.1.2.2)) }), rF.2)) ?_
    rintro rL rF ⟨hr_st, hr_σ, hr_tstar, hr_ne, hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs⟩
    refine LeComp.pure ⟨coins, rL.1.1, rL.1.2.1, rF.1.1.2.1, rL.1.2.2, rF.1.1.2.2,
      rfl, by rw [hr_σ], hr_st, hr_tstar, hr_ne, by dsimp only; rw [hr_cL],
      by dsimp only; rw [hr_cF, hr_σ], hr_tr, hr_cnt, hr_sc, hr_ex, ?_⟩
    dsimp only; rw [← hr_σ]
    exact bookSync_update_cache mo j k_fs hr_bs t c.2.1 rL.1.1 rL.1.2.1 rF.1.1.2.1 rL.1.2.2
      rF.1.1.2.2 (fun ht => let ⟨idx, h1, h2, h3, h4, _⟩ := hr_tstar ht; ⟨idx, h1, h2, h3, h4⟩)
      (fun ht => let ⟨h1, h2, h3, _⟩ := hr_ne ht; ⟨h1, h2, h3⟩)
  cases r with
  | some coins => exact hsome coins
  | none =>
    have hL : ((HkLF j k_fs).startSend ctxL P t γ σ none).run sL =
        ((StateT.lift (sampleT CCoins) : LHM CCoins).run sL >>= fun p =>
          ((HkLF j k_fs).startSend ctxL P t γ σ (some p.1)).run p.2) := rfl
    have hF : ((HkFS j).startSend ctxF P t γ σ none).run sF =
        ((StateT.lift (sampleT CCoins) : HM (FSpec) _ CCoins).run sF >>= fun p =>
          ((HkFS j).startSend ctxF P t γ σ (some p.1)).run p.2) := rfl
    srun [hL, hF, simulateQ_lImpl_run_lift_sampleT, simulateQ_implFS_run_lift_sampleT]
    exact LeComp.sample_bind ($ᵗ CCoins) fun coins _ => hsome coins

abbrev StartRecvRelFS (j : ℕ) (k_fs : K) (t : ℕ) (γ : Γ) (Tn : T)
    (sL : LS) (sF : FSS) (st : FSG) (rL : Option (Option (Γ × Sig × (RS × Option ℕ))) × LS)
    (rF : (Option (Option (Γ × Sig × Option RS)) × FSS) × FSG) : Prop :=
  rF.2 = st ∧ rL.2.cache = sL.cache ∧ rF.1.2.cache = sF.cache ∧
  rF.1.2.fsTrans = sF.fsTrans ∧ rF.1.2.fsCount = sF.fsCount ∧
  rF.1.2.fsSCorr = sF.fsSCorr ∧ rF.1.2.ext = sF.ext ∧ BSync j k_fs rL.2 rF.1.2 ∧
  ((rL.1 = none ∧ rF.1.1 = none) ∨
   (rL.1 = some none ∧ rF.1.1 = some none ∧ rL.2.sessions = sL.sessions) ∨
   (∃ σ' kL kF idx? ext,
     rL.1 = some (some ((cka.receive γ Tn).1, σ', (fs.initReceiver kL, idx?))) ∧
     rF.1.1 = some (some ((cka.receive γ Tn).1, σ', if ext then none else some (fs.initReceiver kF))) ∧
     ext = (idx? == some j) ∧ (idx? = some j → kL = k_fs ∧ t = mo.tStar) ∧
     (idx? ≠ some j → kL = kF) ∧ (t ≠ mo.tStar → idx? = none ∧ rL.2.sessions = sL.sessions) ∧
     ((∃ σc, sL.cache t = some (Tn, σc, kL, idx?) ∧ σ' = σc ∧ rL.2.sessions = sL.sessions) ∨
      (t = mo.tStar ∧ ¬ (mo.tL.isSome = true ∧ mo.tStar = mo.tH) ∧
       (∀ Tc σc k idx?, sL.cache t = some (Tc, σc, k, idx?) → Tc ≠ Tn) ∧
       ∃ idx, idx? = some idx ∧ (sL.sessions = [] → idx = 0)))))

theorem leComp_startRecv (j : ℕ) (k_fs : K) (ctxL : CtxL) (ctxF : CtxF)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (Tn : T) {sL : LS} {sF : FSS}
    (hbs : BSync j k_fs sL sF) (st : FSG) :
    LeComp (StartRecvRelFS cka fs mo j k_fs t γ Tn sL sF st)
      (SimL (((HkLF j k_fs).startRecv ctxL P t γ σ Tn).run sL))
      ((SimF (((HkFS j).startRecv ctxF P t γ σ Tn).run sF)).run st) := by
  dsimp only [hooksLocalFixed, hooksFS]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  suffices hmiss : ∀ (hno : ∀ Tc σc k idx?, sL.cache t = some (Tc, σc, k, idx?) → Tc ≠ Tn),
      LeComp (StartRecvRelFS cka fs mo j k_fs t γ Tn sL sF st)
        (SimL ((if mo.auth && decide (t = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
          else do
            let kk := cka.receive γ Tn; let k' ← lookupFLFixed j k_fs kk.2; let idx ← regSess kk.2
            pure (some (some (kk.1, (prng.up σ kk.2).1, (fs.initReceiver k', some idx))))
        else pure (some none) : LHM _).run sL))
        ((SimF ((if mo.auth && decide (t = mo.tStar) then
          if mo.tL.isSome && decide (mo.tStar = mo.tH) then pure none
          else do
            let kk := cka.receive γ Tn; let k' ← lookupF kk.2; let ext ← isExt j kk.2
            pure (some (some (kk.1, (prng.up σ kk.2).1, if ext then none else some (fs.initReceiver k'))))
        else pure (some none) : FHM _).run sF)).run st) by
    rcases bookSync_cache mo hbs t with ⟨hL_c, hF_c⟩ |
      ⟨Tc, σc, kL, kF, idx?, ext, hL_c, hF_c, hext, h_eq_j, h_ne_j, h_ne_t⟩
    · conv_lhs => arg 2; rw [hL_c]
      conv_rhs => arg 1; arg 2; rw [hF_c]
      exact hmiss fun _ _ _ _ h => by rw [hL_c] at h; cases h
    · by_cases hTc : Tc = Tn
      · subst hTc
        conv_lhs => arg 2; rw [hL_c]
        conv_rhs => arg 1; arg 2; rw [hF_c]
        srun
        exact LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbs,
          Or.inr (Or.inr ⟨σc, kL, kF, idx?, ext, rfl, rfl, hext, h_eq_j, h_ne_j,
            fun ht => ⟨h_ne_t ht, rfl⟩, Or.inl ⟨σc, hL_c, rfl, rfl⟩⟩)⟩
      · conv_lhs => arg 2; rw [hL_c]
        conv_rhs => arg 1; arg 2; rw [hF_c]
        simp only [hTc, ↓reduceIte]
        exact hmiss fun _ _ _ _ h => by rw [hL_c] at h; injection h with h; injection h with hTc'; exact hTc' ▸ hTc
  intro hno_cache
  by_cases h1 : mo.auth = true ∧ t = mo.tStar
  · rcases h1 with ⟨hauth_eq, rfl⟩
    simp only [hauth_eq, Bool.true_and, ↓reduceIte]
    by_cases h2 : mo.tL.isSome = true ∧ mo.tStar = mo.tH
    · srun [h2.1, h2.2, Bool.true_and]
      exact LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbs, Or.inl ⟨rfl, rfl⟩⟩
    · srun [Bool.and_eq_true, decide_eq_true_eq, h2]
      refine leComp_lookup_regSess_bind fs mo j k_fs (cka.receive γ Tn).2 hbs h2 st
        (fun rL => pure (some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1,
          (fs.initReceiver rL.1.1, some rL.1.2))), rL.2))
        (fun rF => pure ((some (some ((cka.receive γ Tn).1, (prng.up σ (cka.receive γ Tn).2).1,
          if rF.1.1.2 = true then none else some (fs.initReceiver rF.1.1.1))), rF.1.2), rF.2)) ?_
      rintro rL rF ⟨hr_st, hr_ext, hr_eq_j, hr_ne_j, hr_idx0, hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs⟩
      exact LeComp.pure ⟨hr_st, hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs,
        Or.inr (Or.inr ⟨(prng.up σ (cka.receive γ Tn).2).1, rL.1.1, rF.1.1.1,
          some rL.1.2, rF.1.1.2, rfl, rfl, hr_ext,
          fun h => ⟨hr_eq_j (Option.some.inj h), rfl⟩,
          fun h => hr_ne_j (fun he => h (congrArg some he)),
          fun hne => False.elim (hne rfl),
          Or.inr ⟨rfl, by simp [h2], hno_cache, rL.1.2, rfl, hr_idx0⟩⟩)⟩
  · srun [Bool.and_eq_true, decide_eq_true_eq, h1]
    exact LeComp.pure ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbs, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩

theorem senderOf_eq_of_sendsIn {P : Party} {t : ℕ} (h : P.sendsIn t = true) :
    Party.senderOf t = P :=
  (eq_senderOf_of_sendsIn h).symm

theorem syncLFS_fsSend_corrupt (j : ℕ) (k_fs : K) (P : Party) {esL : ESL} {esF : ESF}
    {st : FSG} (hs : SLFS j k_fs esL esF st) (hsends : P.sendsIn (esL.g.st P).tcur = true)
    (htcur_s : (esL.g.st P).tcur = mo.tStar) (hsJ : SIsJ j esL)
    (hlast : st.lastSentIdx = esL.g.idx P)
    (hnsafe : esL.g.safeCh (2 + Δcka) P = false) :
    SLFS j k_fs esL
      { esF with h := { esF.h with fsSCorr := true } }
      { st with senderCorruptedAt := some (st.senderCorruptedAt.getD st.lastSentIdx) } := by
  refine { hs with
    hendedFS := hs.hendedFS
    hextF := hs.hextF
    hfsSCorr := rfl
    hnot_senderJ := fun hnot => False.elim (hnot hsJ)
    hcorr_sync := ?_ }
  intro corrAt hcorr
  dsimp only at hcorr
  injection hcorr with hcorr_eq
  subst hcorr_eq
  have hqep : mo.tStar ≤ qep := by
    have := hs.htcur_le_qep P hsends
    rwa [htcur_s] at this
  have hheal : healedBy esL.g.tL (2 + Δcka) mo.tStar = false := by
    have h1 := hnsafe
    simp only [GameState.safeCh, ← hs.htcur_epoch P, htcur_s] at h1
    exact h1
  refine ⟨hsJ, hqep, hheal, ?_⟩
  intro r hr hepoch_r hlt_r
  cases hsc : st.senderCorruptedAt with
  | none =>
    rw [hsc, Option.getD_none] at hlt_r
    have hle_idx := (hs.htrans_wf r hr).2.2.2.2 hepoch_r hsJ
    omega
  | some c₀ =>
    rw [hsc, Option.getD_some] at hlt_r
    exact (hs.hcorr_sync c₀ hsc).2.2.2 r hr hepoch_r hlt_r

@[expose] def vSendTail {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (vp₁ : VP Γv T Sv SSv RSv) (m : M) :
    HM tspec HS (Option (VP Γv T Sv SSv RSv × (Header T × E))) := do
  let h : Header T := (vp₁.tcur, vp₁.curCkaMsg)
  match vp₁.vS with
  | none => return some (vp₁, (h, default))
  | some v =>
    match ← hk.fsSend ctx P vp₁.tcur v h m none with
    | none => return none
    | some (v', e) => return some ({ vp₁ with vS := some v' }, (h, e))

def transmitTail {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (P : Party) (m : M)
    (g_abort : Ctx Γv T Sv SSv RSv M E)
    (es₁ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    TComp tspec (Option (Header T × E) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  (do
    match ← liftH (vSendTail hk es₁.g P (es₁.g.st P) m) with
    | none =>
      modify fun (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
        { es with g := g_abort, abort := true }
      return none
    | some (st', c) =>
      modify fun (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
        { es with
          g := es.g.record (2 + Δcka) P st' ⟨⟨P, es.g.epoch P, es.g.idx P + 1⟩, m, c⟩ false }
      return some c).run es₁

private theorem syncLFS_record_vS {j : ℕ} {k_fs : K} (P : Party) (m : M) (ct : E)
    (vSL' : SS × Option ℕ) (vSF' : Option SS) {esL : ESL} {esF : ESF}
    {st st' : FSG} {hF' : FSS} (hs : SLFS j k_fs esL esF st)
    (hsends : P.sendsIn (esL.g.st P).tcur = true)
    (hfs_inv : st'.win = false ∧ st'.ended = false ∧ st'.challengesInTransit = [] ∧
      st'.receiverState = st.receiverState ∧ hF'.ext = none ∧ BSync j k_fs esL.h hF' ∧
      hF'.fsCount = st'.lastSentIdx ∧ hF'.fsTrans = st'.inTransit.map (fun r => (r.idx, r.ad, r.ct)) ∧
      hF'.fsSCorr = st'.senderCorruptedAt.isSome ∧ st.lastSentIdx ≤ st'.lastSentIdx)
    (hQ_ne : ∀ Q, Q ≠ P → Q = PSt → st'.senderState = st.senderState ∧ st'.lastSentIdx = st.lastSentIdx)
    (hvS_P :
      (∃ ss idx?, vSL' = (ss, idx?) ∧ vSF' = some ss ∧ idx? ≠ some j ∧
        (P = PSt → (esL.g.st P).tcur = mo.tStar → ¬ SIsJ j esL)) ∨
      (P = PSt ∧ mo.tStar ≤ (esL.g.st P).tcur ∧ mo.tStar ≤ qep ∧
        (P.sendsIn (esL.g.st P).tcur = true → (esL.g.st P).tcur = mo.tStar ∧ st'.lastSentIdx = esL.g.idx P + 1) ∧
        SIsJ j esL ∧ vSL' = (st'.senderState, some j) ∧ vSF' = none))
    (hnew_idx : esL.g.epoch P = mo.tStar → SIsJ j esL → esL.g.idx P + 1 ≤ st'.lastSentIdx)
    (hnot_sJ' : ¬ SIsJ j esL →
      st'.senderState = fs.initSender k_fs ∧ st'.lastSentIdx = 0 ∧ st'.senderCorruptedAt = none ∧ st'.inTransit = [])
    (hsJ_trans' : SIsJ j esL →
      st'.inTransit = ((⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, (((esL.g.st P).tcur, (esL.g.st P).curCkaMsg), ct)⟩ :: esL.g.trans).filter
        (fun r => r.pos.epoch == mo.tStar)).map (fun r => ⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩))
    (hcorr_sync' : ∀ corrAt, st'.senderCorruptedAt = some corrAt →
      let g' := esL.g.record (2 + Δcka) P { esL.g.st P with vS := some vSL' }
        ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, (((esL.g.st P).tcur, (esL.g.st P).curCkaMsg), ct)⟩ false
      SIsJ j esL ∧ mo.tStar ≤ qep ∧ healedBy esL.g.tL (2 + Δcka) mo.tStar = false ∧
      ∀ r ∈ g'.trans, r.pos.epoch = mo.tStar → corrAt < r.pos.idx → r.pos ∈ g'.comp) :
    SLFS j k_fs
      { esL with g := (esL.g.record (2 + Δcka) P { esL.g.st P with vS := some vSL' }
          ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, (((esL.g.st P).tcur, (esL.g.st P).curCkaMsg), ct)⟩ false) }
      { esF with g := (esF.g.record (2 + Δcka) P { esF.g.st P with vS := some vSF' }
          ⟨⟨P, esF.g.epoch P, esF.g.idx P + 1⟩, m, (((esF.g.st P).tcur, (esF.g.st P).curCkaMsg), ct)⟩ false), h := hF' }
      st' := by
  obtain ⟨hw', he', hc', hr_st_eq, hex', hbs', hcnt', htr', hsc', hlast_le⟩ := hfs_inv
  have hhdr : ((esF.g.st P).tcur, (esF.g.st P).curCkaMsg) = ((esL.g.st P).tcur, (esL.g.st P).curCkaMsg) :=
    Prod.ext (hs.htcur P).symm (hs.hTcur P).symm
  have hsender_ep : Party.senderOf (esL.g.epoch P) = P := senderOf_eq_of_sendsIn (by rwa [← hs.htcur_epoch P])
  have htcur_same : ∀ Q, (update esL.g.st P { esL.g.st P with vS := some vSL' } Q).tcur =
      (esL.g.st Q).tcur := fun Q => by by_cases hQ : Q = P <;> simp [hQ]
  exact { hs with
    hwinFS := hw', hendedFS := he', hchallFS := hc', hextF := hex'
    hidx := by dsimp only [GameState.record]; rw [hs.hidx]
    htrans := by dsimp only [GameState.record]; rw [hs.htrans, hs.hepoch, hs.hidx, hhdr]
    hcomp := by
      have hsafe_eq : esL.g.safeCh (2 + Δcka) P = esF.g.safeCh (2 + Δcka) P := by simp only [GameState.safeCh, hs.htL, hs.hepoch]
      dsimp only [GameState.record]; rw [hsafe_eq, hs.hepoch, hs.hidx, hs.hcomp]
    hcomp_inv := comp_inv_record esL.g (2 + Δcka) P _ _ false rfl hs.hcomp_inv, hbs := hbs'
    hcache_gt := fun t ht => hs.hcache_gt t (by simpa only [GameState.record, htcur_same] using ht)
    hsess_before := fun hlt => hs.hsess_before (by simpa only [GameState.record, htcur_same] using hlt)
    hidL := by updP P [GameState.record, hs.hidL]
    hidF := by updP P [GameState.record, hs.hidF]
    hroot := by updP P [GameState.record, hs.hroot]
    hγ := by updP P [GameState.record, hs.hγ]
    hTcur := by updP P [GameState.record, hs.hTcur]
    htcur := by updP P [GameState.record, hs.htcur]
    htcur_epoch := fun Q => by dsimp only [GameState.record]; rw [htcur_same, hs.htcur_epoch]
    htcur_le_qep := fun Q hQ_s => by
      dsimp only [GameState.record] at hQ_s ⊢; rw [htcur_same] at hQ_s ⊢; exact hs.htcur_le_qep Q hQ_s
    hTcur_sender := fun Q hQ_s hpos => by
      dsimp only [GameState.record] at hQ_s hpos ⊢; rw [htcur_same] at hQ_s hpos ⊢
      by_cases hQ : Q = P
      · subst hQ; simpa using hs.hTcur_sender Q hQ_s hpos
      · simpa [hQ] using hs.hTcur_sender Q hQ_s hpos
    hvS_some := fun Q hQ_s => by
      dsimp only [GameState.record] at hQ_s ⊢
      by_cases hQ : Q = P; · subst hQ; simp
      · simp only [update_of_ne hQ] at hQ_s ⊢; exact hs.hvS_some Q hQ_s
    hvS := fun Q => by
      dsimp only [GameState.record]
      by_cases hQ : Q = P
      · subst hQ
        rcases hvS_P with ⟨ss, idx?, hvL, hvF, hne, hns⟩ | ⟨hP_s, hle, hq, hs_imp, hsJ, hvL, hvF⟩
        · exact Or.inr (Or.inl ⟨ss, idx?, by simp [hvL], by simp [hvF], hne, fun h1 h2 => hns h1 (by simpa using h2)⟩)
        · exact Or.inr (Or.inr ⟨hP_s, by simp [hle], hq, fun h => by simpa using hs_imp (by simpa using h), hsJ, by simp [hvL], by simp [hvF]⟩)
      · simp only [update_of_ne hQ, SenderIsJ]
        rcases hs.hvS Q with h | h | ⟨hQ_s, hle, hq, himp, hsJ, hvL, hvF⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨hss, hls⟩ := hQ_ne Q hQ hQ_s
          exact Or.inr (Or.inr ⟨hQ_s, hle, hq, by rw [hls]; exact himp, hsJ, by rw [hss]; exact hvL, hvF⟩)
    hvR_other := fun Q t hne => by
      dsimp only [GameState.record]
      by_cases hQ : Q = P
      · subst hQ; simpa using hs.hvR_other Q t hne
      · simpa [hQ] using hs.hvR_other Q t hne
    hvR_target_lt := fun hlt => by
      dsimp only [GameState.record] at hlt ⊢; rw [hr_st_eq]
      by_cases hQ : PRt = P
      · simpa only [hQ, update_self] using hs.hvR_target_lt (by simpa only [hQ, update_self] using hlt)
      · simpa only [update_of_ne hQ] using hs.hvR_target_lt (by simpa only [update_of_ne hQ] using hlt)
    hvR_target_ge := fun hge => by
      dsimp only [GameState.record, SenderIsJ] at hge ⊢; rw [hr_st_eq]
      by_cases hQ : PRt = P
      · simpa only [hQ, update_self, SenderIsJ] using hs.hvR_target_ge (by simpa only [hQ, update_self] using hge)
      · simpa only [update_of_ne hQ, SenderIsJ] using hs.hvR_target_ge (by simpa only [update_of_ne hQ] using hge)
    hfsCount := hcnt', hfsTrans := htr', hfsSCorr := hsc'
    htrans_wf := fun r hr => by
      dsimp only [GameState.record] at hr ⊢
      rcases List.mem_cons.mp hr with rfl | hr'
      · refine ⟨(hs.htcur_epoch P).symm, hsender_ep.symm, by simp [hs.htcur_epoch P], fun hpos => ?_, hnew_idx⟩
        dsimp only at hpos ⊢; rw [← hs.htcur_epoch P] at hpos ⊢
        obtain ⟨Tc, σc, k, idx?, h1, h2⟩ := hs.hTcur_sender P hsends hpos
        exact ⟨Tc, σc, k, idx?, h1, by simp [h2]⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hs.htrans_wf r hr'
        exact ⟨h1, h2, by rw [htcur_same]; exact h3, h4, fun he hsJ => le_trans (h5 he hsJ) hlast_le⟩
    hnot_senderJ := hnot_sJ', hsenderJ_trans := hsJ_trans', hcorr_sync := hcorr_sync' }

private theorem leComp_transmitTail (j : ℕ) (k_fs : K) (P : Party) (m : M) (gL : CtxL)
    (gF : CtxF) {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st)
    (hsends : P.sendsIn (esL.g.st P).tcur = true) :
    LeComp (SRFS j k_fs)
      (SimL (transmitTail Δcka (HkLF j k_fs) P m gL esL))
      ((SimF (transmitTail Δcka (HkFS j) P m gF esF)).run st) := by
  have hhdr : ((esF.g.st P).tcur, (esF.g.st P).curCkaMsg) = ((esL.g.st P).tcur, (esL.g.st P).curCkaMsg) :=
    Prod.ext (hs.htcur P).symm (hs.hTcur P).symm
  have hsender_ep : Party.senderOf (esL.g.epoch P) = P := senderOf_eq_of_sendsIn (by rwa [← hs.htcur_epoch P])
  rcases hs.hvS P with ⟨hnone, _⟩ | ⟨ss, idx?, hvSL, hvSF, hne_j, hnot_sJ⟩ |
    ⟨hP_s, _, _, hsend_s, hsJ, hvSL, hvSF⟩
  · exact absurd hnone (hs.hvS_some P hsends)
  · srun [transmitTail, vSendTail, hooksLocalFixed, hooksFS, run_liftH, hvSL, hvSF]
    have hnot_ep_sJ : esL.g.epoch P = mo.tStar → ¬ SIsJ j esL := fun hep =>
      hnot_sJ (by rw [← hep, hsender_ep]) (by rw [hs.htcur_epoch P, hep])
    refine LeComp.pure (Or.inr (Or.inr ⟨by simp [hhdr], ?_⟩))
    rw [show fs.send ss ((esF.g.st P).tcur, (esF.g.st P).curCkaMsg) m =
        fs.send ss ((esL.g.st P).tcur, (esL.g.st P).curCkaMsg) m from by rw [hhdr]]
    exact syncLFS_record_vS fs Δcka qep mo P m _ _ (some _) (hF' := esF.h) (st' := st) hs hsends
      ⟨hs.hwinFS, hs.hendedFS, hs.hchallFS, rfl, hs.hextF, hs.hbs, hs.hfsCount, hs.hfsTrans, hs.hfsSCorr, le_rfl⟩
      (fun _ _ _ => ⟨rfl, rfl⟩) (Or.inl ⟨_, idx?, rfl, rfl, hne_j, hnot_sJ⟩)
      (fun hep hsJ' => False.elim (hnot_ep_sJ hep hsJ')) hs.hnot_senderJ
      (fun hsJ => by dsimp only [List.filter]; rw [beq_eq_false_iff_ne.mpr (fun hep => hnot_ep_sJ hep hsJ)]; exact hs.hsenderJ_trans hsJ)
      (fun corrAt hcorr => by
        obtain ⟨hsJ, hqep, hheal, hcomp_mem⟩ := hs.hcorr_sync corrAt hcorr
        refine ⟨hsJ, hqep, hheal, fun r hr hepoch_r hlt_r => ?_⟩
        dsimp only [GameState.record] at hr ⊢
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact False.elim (hnot_ep_sJ hepoch_r hsJ)
        · have hmem := hcomp_mem r hr' hepoch_r hlt_r
          cases esL.g.safeCh (2 + Δcka) P <;> [exact List.mem_cons_of_mem _ hmem; exact hmem])
  · obtain ⟨htcur_s, hlast⟩ := hsend_s hsends
    have hepoch_P : esL.g.epoch P = mo.tStar := by rw [← hs.htcur_epoch P, htcur_s]
    have hsafe_eq : esF.g.safeCh (2 + Δcka) P = esL.g.safeCh (2 + Δcka) P := by simp only [GameState.safeCh, hs.htL, hs.hepoch]
    have hext_pure : ∀ {esF₁ : ESF} {st₁ : FSG} (hs₁ : SLFS j k_fs esL esF₁ st₁),
        esF₁.g = esF.g → st₁.senderState = st.senderState → st₁.lastSentIdx = esL.g.idx P →
        let o := fs.send st.senderState ((esL.g.st P).tcur, (esL.g.st P).curCkaMsg) m
        let hdrF := ((esF.g.st P).tcur, (esF.g.st P).curCkaMsg)
        SRFS j k_fs
          (some (((esL.g.st P).tcur, (esL.g.st P).curCkaMsg), o.2),
            { esL with g := (esL.g.record (2 + Δcka) P { esL.g.st P with vS := some (o.1, some j) }
                ⟨⟨P, esL.g.epoch P, esL.g.idx P + 1⟩, m, (((esL.g.st P).tcur, (esL.g.st P).curCkaMsg), o.2)⟩ false) })
          ((some (hdrF, (fs.send st.senderState hdrF m).2),
            { esF₁ with
              g := (esF.g.record (2 + Δcka) P { esF.g.st P with vS := some none }
                ⟨⟨P, esF.g.epoch P, esF.g.idx P + 1⟩, m, (hdrF, (fs.send st.senderState hdrF m).2)⟩ false),
              h :=
                { esF₁.h with
                  fsCount := esF₁.h.fsCount + 1,
                  fsTrans := (esF₁.h.fsCount + 1, hdrF, (fs.send st.senderState hdrF m).2) :: esF₁.h.fsTrans } }),
            { st₁ with
              senderState := (fs.send st.senderState hdrF m).1, lastSentIdx := st₁.lastSentIdx + 1,
              inTransit := ⟨st₁.lastSentIdx + 1, hdrF, m, (fs.send st.senderState hdrF m).2⟩ :: st₁.inTransit }) :=
      fun {esF₁ st₁} hs₁ hg₁ hss₁ hlast₁ => by
        dsimp only; rw [show fs.send st.senderState ((esF.g.st P).tcur, (esF.g.st P).curCkaMsg) m =
            fs.send st.senderState ((esL.g.st P).tcur, (esL.g.st P).curCkaMsg) m from by rw [hhdr]]
        refine Or.inr (Or.inr ⟨by simp [hhdr], ?_⟩)
        rw [← hg₁]
        exact syncLFS_record_vS fs Δcka qep mo P m _ (_, some j) none
          (hF' := { esF₁.h with fsCount := esF₁.h.fsCount + 1, fsTrans := (esF₁.h.fsCount + 1, _, _) :: esF₁.h.fsTrans })
          (st' :=
            { st₁ with
              senderState := _, lastSentIdx := st₁.lastSentIdx + 1,
              inTransit := ⟨st₁.lastSentIdx + 1, _, m, _⟩ :: st₁.inTransit }) hs₁ hsends
          ⟨hs₁.hwinFS, hs₁.hendedFS, hs₁.hchallFS, rfl, hs₁.hextF, hs₁.hbs,
            by dsimp only; rw [hs₁.hfsCount], by dsimp only [List.map]; rw [hs₁.hfsCount, hs₁.hfsTrans],
            hs₁.hfsSCorr, Nat.le_succ _⟩
          (fun _ hQ hQs => False.elim (hQ (hQs.trans hP_s.symm)))
          (Or.inr ⟨hP_s, by omega, htcur_s ▸ hs₁.htcur_le_qep P hsends, fun _ => ⟨htcur_s, by simp [hlast₁]⟩, hsJ, rfl, rfl⟩)
          (fun _ _ => by dsimp only; omega) (fun hnot => False.elim (hnot hsJ))
          (fun _ => by dsimp only [List.filter]; rw [beq_iff_eq.mpr hepoch_P]; dsimp only [↓reduceIte, List.map]; rw [hs₁.hsenderJ_trans hsJ, hlast₁, hg₁, hhdr])
          (fun corrAt hcorr => by
            obtain ⟨_, hqep, hheal, hcomp_mem⟩ := hs₁.hcorr_sync corrAt hcorr
            refine ⟨hsJ, hqep, hheal, fun r hr hepoch_r hlt_r => ?_⟩
            dsimp only [GameState.record] at hr ⊢
            have hnsafe_P : esL.g.safeCh (2 + Δcka) P = false := by simp only [GameState.safeCh, hepoch_P]; exact hheal
            simp only [hnsafe_P, Bool.false_eq_true, ↓reduceIte]
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hcomp_mem r hr' hepoch_r hlt_r))
    by_cases hcond : (!(esL.g.safeCh (2 + Δcka) P) && !esF.h.fsSCorr) = true
    · have hnsafe : esL.g.safeCh (2 + Δcka) P = false := by simpa using (Bool.and_eq_true_iff.mp hcond).1
      srun [transmitTail, vSendTail, hooksLocalFixed, hooksFS, run_liftH, hvSL, hvSF, hs.hextF, hsafe_eq,
        hcond, simulateQ_implFS_corruptSenderQuery, simulateQ_implFS_transmitQuery, FSAEAD.corruptSender,
        FSAEAD.transmit, hs.hendedFS, Bool.not_true]
      simpa only [hs.hextF, hs.hendedFS] using LeComp.pure (R := SRFS j k_fs)
        (hext_pure (syncLFS_fsSend_corrupt fs Δcka qep mo j k_fs P hs hsends htcur_s hsJ hlast hnsafe) rfl rfl hlast)
    · rw [Bool.not_eq_true] at hcond
      srun [transmitTail, vSendTail, hooksLocalFixed, hooksFS, run_liftH, hvSL, hvSF, hs.hextF, hsafe_eq,
        hcond, Bool.not_true, simulateQ_implFS_transmitQuery, FSAEAD.transmit, hs.hendedFS]
      simpa only [hs.hextF, hs.hendedFS] using LeComp.pure (R := SRFS j k_fs) (hext_pure hs rfl rfl hlast)

theorem not_senderIsJ_of_lt (j : ℕ) (k_fs : K) {esL : ESL} {esF : ESF} {st : FSG}
    (hs : SLFS j k_fs esL esF st)
    (hlt : (esL.g.st (PSt)).tcur < mo.tStar) :
    ¬ SIsJ j esL := by
  rintro (⟨h0, _⟩ | ⟨Tc, σc, k, hc⟩)
  · omega
  · rw [hs.hcache_gt mo.tStar hlt] at hc
    cases hc

private theorem syncLFS_after_startSend (j : ℕ) (k_fs : K) (P : Party) (cond : Bool)
    (coins : CCoins) (σ' : Sig) (kL kF : K) (idx? : Option ℕ) (ext : Bool)
    {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st)
    (hsends_next : P.sendsIn ((esL.g.st P).tcur + 1) = true)
    (hqep_next : (esL.g.st P).tcur + 1 ≤ qep) (hL' : LS) (hF' : FSS)
    (hr_tstar : (esL.g.st P).tcur + 1 = mo.tStar →
      ∃ idx, idx? = some idx ∧ ext = (idx == j) ∧
        (idx = j → kL = k_fs) ∧ (idx ≠ j → kL = kF) ∧ (esL.h.sessions = [] → idx = 0))
    (hr_ne : (esL.g.st P).tcur + 1 ≠ mo.tStar →
      idx? = none ∧ ext = false ∧ kL = kF ∧ hL'.sessions = esL.h.sessions)
    (hr_cL : hL'.cache = update esL.h.cache ((esL.g.st P).tcur + 1)
      (some ((cka.send (esL.g.st P).γ coins).2.1, σ', kL, idx?)))
    (hr_tr : hF'.fsTrans = esF.h.fsTrans) (hr_cnt : hF'.fsCount = esF.h.fsCount)
    (hr_sc : hF'.fsSCorr = esF.h.fsSCorr) (hr_ex : hF'.ext = esF.h.ext)
    (hr_bs : BSync j k_fs hL' hF') :
    let s₀L := if cond then esL.g.leak (esL.g.epoch P + 1) else esL.g
    let s₀F := if cond then esF.g.leak (esF.g.epoch P + 1) else esF.g
    let s₁L := { s₀L with epoch := update s₀L.epoch P (s₀L.epoch P + 1), idx := update s₀L.idx P 0 }
    let s₁F := { s₀F with epoch := update s₀F.epoch P (s₀F.epoch P + 1), idx := update s₀F.idx P 0 }
    let c := cka.send (esL.g.st P).γ coins
    let t := (esL.g.st P).tcur + 1
    let vp₁L : VPL :=
      { esL.g.st P with γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (fs.initSender kL, idx?), tcur := t }
    let vp₁F : VPF :=
      { esF.g.st P with
        γ := c.1, curCkaMsg := some c.2.1, root := σ',
        vS := some (if ext then none else some (fs.initSender kF)), tcur := (esF.g.st P).tcur + 1 }
    SLFS j k_fs
      { esL with g := { s₁L with st := update s₁L.st P vp₁L }, h := hL' }
      { esF with g := { s₁F with st := update s₁F.st P vp₁F }, h := hF' } st := by
  intro s₀L s₀F s₁L s₁F c t vp₁L vp₁F
  have hs₁_stL : s₁L.st = esL.g.st := by cases cond <;> rfl
  have hs₁_stF : s₁F.st = esF.g.st := by cases cond <;> rfl
  have hs₁_epL : s₁L.epoch = update esL.g.epoch P (esL.g.epoch P + 1) := by cases cond <;> rfl
  have hs₁_epF : s₁F.epoch = update esF.g.epoch P (esF.g.epoch P + 1) := by cases cond <;> rfl
  have hs₁_idxL : s₁L.idx = update esL.g.idx P 0 := by cases cond <;> rfl
  have hs₁_idxF : s₁F.idx = update esF.g.idx P 0 := by cases cond <;> rfl
  have hs₁_heal : ∀ u, healedBy esL.g.tL (2 + Δcka) u = false → healedBy s₁L.tL (2 + Δcka) u = false := fun u h => by
    cases cond; · exact h
    · exact healedBy_leak_false_of_false h
  have hsender_t : Party.senderOf t = P := senderOf_eq_of_sendsIn hsends_next
  have hsJ_iff : ∀ (g' : CtxL), t ≠ mo.tStar →
      (SIsJ j { esL with g := g', h := hL' } ↔ SIsJ j esL) := fun _ ht_ne => by
    simp only [SenderIsJ, hr_cL, update_of_ne (Ne.symm ht_ne : mo.tStar ≠ (esL.g.st P).tcur + 1)]
  have hlt_of_eq : t = mo.tStar → (esL.g.st (PSt)).tcur < mo.tStar := fun heq => by
    rw [show PSt = P by rw [← heq, hsender_t]]; dsimp only [t] at heq; omega
  have ht_ne_of_sJ : SIsJ j esL → t ≠ mo.tStar := fun hsJ_b heq =>
    not_senderIsJ_of_lt fs Δcka qep mo j k_fs hs (hlt_of_eq heq) hsJ_b
  have hle_tcur : ∀ Q, (esL.g.st Q).tcur ≤ (update s₁L.st P vp₁L Q).tcur := fun Q => by
    rw [hs₁_stL]; by_cases hQ : Q = P
    · subst hQ; simp [vp₁L, t]
    · simp [hQ]
  refine { hs with
    hwinL := by cases cond <;> exact hs.hwinL
    hwinF := by cases cond <;> exact hs.hwinF
    hextF := hr_ex.trans hs.hextF, hepoch := by dsimp only; rw [hs₁_epL, hs₁_epF, hs.hepoch]
    hidx := by dsimp only; rw [hs₁_idxL, hs₁_idxF, hs.hidx]
    htL := by cases cond <;> simp [s₁L, s₁F, s₀L, s₀F, GameState.leak, hs.htL, hs.hepoch]
    htrans := by cases cond <;> exact hs.htrans
    hchall := by cases cond <;> exact hs.hchall
    hchallF := by cases cond <;> exact hs.hchallF
    hcomp := by cases cond <;> exact hs.hcomp
    hcomp_inv := fun pos hpos => hs₁_heal pos.epoch (hs.hcomp_inv pos (by cases cond <;> exact hpos))
    hmaxAcc := by cases cond <;> exact hs.hmaxAcc
    hb := by cases cond <;> exact hs.hb
    hleaks := by cases cond <;> simp [s₁L, s₁F, s₀L, s₀F, GameState.leak, hs.hleaks, hs.htL, hs.hepoch]
    hcorrs := by cases cond <;> exact hs.hcorrs
    hbs := hr_bs
    hcache_zero := by dsimp only; rw [hr_cL, update_of_ne (by omega)]; exact hs.hcache_zero
    hcache_gt := fun t' ht' => by
      dsimp only at ht' ⊢
      by_cases heq : t' = t
      · subst heq; rw [hsender_t, update_self] at ht'; dsimp only [vp₁L] at ht'; omega
      · rw [hr_cL, update_of_ne heq]; exact hs.hcache_gt t' (lt_of_le_of_lt (hle_tcur _) ht')
    hsess_before := fun hlt hsome hstar => by
      dsimp only at hlt ⊢
      have ht_ne : t ≠ mo.tStar := fun heq => by
        rw [show PSt = P by rw [← heq, hsender_t], update_self] at hlt
        dsimp only [vp₁L] at hlt; omega
      rw [(hr_ne ht_ne).2.2.2]; exact hs.hsess_before (lt_of_le_of_lt (hle_tcur _) hlt) hsome hstar
    hidL := by updP P [hs₁_stL, vp₁L, hs.hidL]
    hidF := by updP P [hs₁_stF, vp₁F, hs.hidF]
    hroot := by updP P [hs₁_stL, hs₁_stF, vp₁L, vp₁F, hs.hroot]
    hγ := by updP P [hs₁_stL, hs₁_stF, vp₁L, vp₁F, hs.hγ]
    hTcur := by updP P [hs₁_stL, hs₁_stF, vp₁L, vp₁F, hs.hTcur]
    htcur := by updP P [hs₁_stL, hs₁_stF, vp₁L, vp₁F, t, hs.htcur]
    htcur_epoch := by updP P [hs₁_stL, hs₁_epL, vp₁L, t, hs.htcur_epoch]
    htcur_le_qep := fun Q hQ_s => by
      dsimp only at hQ_s ⊢; rw [hs₁_stL] at hQ_s ⊢
      by_cases hQ : Q = P; · subst hQ; simp only [update_self, vp₁L, t]; exact hqep_next
      · simp only [update_of_ne hQ] at hQ_s ⊢; exact hs.htcur_le_qep Q hQ_s
    hTcur_sender := fun Q hQ_s hpos => by
      dsimp only at hQ_s hpos ⊢; rw [hs₁_stL] at hQ_s hpos ⊢
      by_cases hQ : Q = P
      · subst hQ; simp only [update_self, vp₁L]; exact ⟨c.2.1, σ', kL, idx?, by rw [hr_cL, update_self], rfl⟩
      · simp only [update_of_ne hQ] at hQ_s hpos ⊢
        have hne_t : (esL.g.st Q).tcur ≠ t := fun heq =>
          hQ (by have := senderOf_eq_of_sendsIn hQ_s; rw [heq, hsender_t] at this; exact this.symm)
        rw [hr_cL, update_of_ne hne_t]; exact hs.hTcur_sender Q hQ_s hpos
    hvS_some := fun Q hQ_s => by
      dsimp only at hQ_s ⊢; rw [hs₁_stL] at hQ_s ⊢
      by_cases hQ : Q = P; · subst hQ; simp [vp₁L]
      · simp only [update_of_ne hQ] at hQ_s ⊢; exact hs.hvS_some Q hQ_s
    hvS := fun Q => by
      dsimp only; rw [hs₁_stL, hs₁_stF, hs₁_idxL]
      by_cases hQ : Q = P
      · subst hQ; simp only [update_self]
        by_cases ht_star : t = mo.tStar
        · obtain ⟨idx, hidx?, hext, h_eq_j, h_ne_j, _⟩ := hr_tstar ht_star
          have hP_s : Q = PSt := by rw [← ht_star, hsender_t]
          have hnot_before := not_senderIsJ_of_lt fs Δcka qep mo j k_fs hs (hlt_of_eq ht_star)
          by_cases hidx_j : idx = j
          · subst hidx_j; obtain ⟨hst_ss, hst_last, _, _⟩ := hs.hnot_senderJ hnot_before
            refine Or.inr (Or.inr ⟨hP_s, by simp [vp₁L, ht_star], ht_star ▸ hqep_next,
              fun _ => ⟨ht_star, hst_last⟩, Or.inr ⟨c.2.1, σ', kL, by dsimp only; rw [hr_cL, ← ht_star, update_self, hidx?]⟩,
              by simp [vp₁L, hidx?, h_eq_j rfl, hst_ss], by simp [vp₁F, hext]⟩)
          · have hne_some : idx? ≠ some j := by rw [hidx?]; simpa using hidx_j
            refine Or.inr (Or.inl ⟨fs.initSender kL, idx?, rfl, by simp [vp₁F, hext, hidx_j, h_ne_j hidx_j], hne_some, fun _ _ h => ?_⟩)
            rcases h with ⟨h0, _⟩ | ⟨Tc, σc, k, hc⟩
            · omega
            · dsimp only at hc; rw [hr_cL, ← ht_star, update_self] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hc; exact hne_some hc.2.2.2
        · obtain ⟨hidx?, hext, hkL_eq, _⟩ := hr_ne ht_star
          exact Or.inr (Or.inl ⟨fs.initSender kL, idx?, rfl, by simp [vp₁F, hext, hkL_eq],
            by simp [hidx?], fun _ htcur_eq => False.elim (ht_star htcur_eq)⟩)
      · simp only [update_of_ne hQ]
        have ht_ne_of_s : Q = PSt → t ≠ mo.tStar := fun hQ_s heq => hQ (by rw [hQ_s, ← heq, hsender_t])
        rcases hs.hvS Q with ⟨h1, h2⟩ | ⟨ss', idx'?, h1, h2, h3, h4⟩ | ⟨hQ_s, h1, h2, h3, h4, h5, h6⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨ss', idx'?, h1, h2, h3, fun hQ_s htcur_Q => by rw [hsJ_iff _ (ht_ne_of_s hQ_s)]; exact h4 hQ_s htcur_Q⟩)
        · exact Or.inr (Or.inr ⟨hQ_s, h1, h2, fun hQ_send => by simp [hQ, h3 hQ_send], (hsJ_iff _ (ht_ne_of_s hQ_s)).mpr h4, h5, h6⟩)
    hvR_other := fun Q t' hne => by
      dsimp only; rw [hs₁_stL, hs₁_stF]
      by_cases hQ : Q = P
      · subst hQ; simpa [vp₁L, vp₁F] using hs.hvR_other Q t' hne
      · simp [hQ, hs.hvR_other Q t' hne]
    hvR_target_lt := fun hlt => by
      dsimp only at hlt ⊢; rw [hs₁_stL] at hlt ⊢; rw [hs₁_stF]
      by_cases hQ : PRt = P
      · rw [hQ, update_self] at hlt ⊢; rw [update_self]; dsimp only [vp₁L, vp₁F, t] at hlt ⊢
        simpa only [hQ] using hs.hvR_target_lt (by rw [hQ]; omega)
      · rw [update_of_ne hQ] at hlt ⊢; rw [update_of_ne hQ]; exact hs.hvR_target_lt hlt
    hvR_target_ge := fun hge => by
      dsimp only at hge ⊢; rw [hs₁_stL] at hge ⊢; rw [hs₁_stF]
      by_cases hQ : PRt = P
      · rw [hQ, update_self] at hge ⊢; rw [update_self]; dsimp only [vp₁L, vp₁F, t] at hge ⊢
        have hne_t : (esL.g.st P).tcur + 1 ≠ mo.tStar := fun heq => by
          have h1 := hsender_t; dsimp only [t] at h1; rw [heq, ← hQ] at h1
          cases h2 : Party.senderOf mo.tStar <;> simp [Party.receiverOf, Party.other, h2] at h1
        obtain ⟨hsJ_b, hvRL, hvRF⟩ := hs.hvR_target_ge (by rw [hQ]; omega)
        exact ⟨(hsJ_iff _ (ht_ne_of_sJ hsJ_b)).mpr hsJ_b, hQ ▸ hvRL, hQ ▸ hvRF⟩
      · rw [update_of_ne hQ] at hge ⊢; rw [update_of_ne hQ]
        obtain ⟨hsJ_b, hvRL, hvRF⟩ := hs.hvR_target_ge hge
        exact ⟨(hsJ_iff _ (ht_ne_of_sJ hsJ_b)).mpr hsJ_b, hvRL, hvRF⟩
    hfsCount := hr_cnt.trans hs.hfsCount, hfsTrans := hr_tr.trans hs.hfsTrans, hfsSCorr := hr_sc.trans hs.hfsSCorr
    htrans_wf := fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs.htrans_wf r (by cases cond <;> exact hr)
      have hr_ne_t : r.pos.epoch ≠ t := fun heq => by
        rw [show r.pos.sender = P by rw [h2, heq, hsender_t]] at h3; dsimp only [t] at heq; omega
      exact ⟨h1, h2, le_trans h3 (hle_tcur _), fun hpos => by rw [hr_cL, update_of_ne hr_ne_t]; exact h4 hpos,
        fun he hsJ' => h5 he ((hsJ_iff _ (he ▸ hr_ne_t.symm)).mp hsJ')⟩
    hnot_senderJ := fun hnot => hs.hnot_senderJ fun hsJ_before => hnot ((hsJ_iff _ (ht_ne_of_sJ hsJ_before)).mpr hsJ_before)
    hsenderJ_trans := fun hsJ_after => by
      have htr : s₁L.trans = esL.g.trans := by cases cond <;> rfl
      dsimp only; rw [htr]
      by_cases ht_star : t = mo.tStar
      · have hlt_s := hlt_of_eq ht_star
        rw [(hs.hnot_senderJ (not_senderIsJ_of_lt fs Δcka qep mo j k_fs hs hlt_s)).2.2.2]
        have hfilter : esL.g.trans.filter (fun r => r.pos.epoch == mo.tStar) = [] := by
          rw [List.filter_eq_nil_iff]; intro r hr
          obtain ⟨_, h2, h3, _, _⟩ := hs.htrans_wf r hr
          simp only [beq_iff_eq]; intro heq; rw [heq] at h2 h3; rw [h2] at h3; omega
        rw [hfilter, List.map_nil]
      · exact hs.hsenderJ_trans ((hsJ_iff _ ht_star).mp hsJ_after)
    hcorr_sync := fun corrAt hcorr =>
      let ⟨hsJ_before, hqep_s, hheal_s, hcomp_mem⟩ := hs.hcorr_sync corrAt hcorr
      ⟨(hsJ_iff _ (ht_ne_of_sJ hsJ_before)).mpr hsJ_before, hqep_s, hs₁_heal mo.tStar hheal_s,
        fun r hr hepoch_r hlt_r => by
          have hmem := hcomp_mem r (by cases cond <;> exact hr) hepoch_r hlt_r
          cases cond <;> exact hmem⟩ }

private theorem vSend_eq_vSendTail_of_false {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (vp : VP Γv T Sv SSv RSv) (m : M) (r : Option CCoins)
    (h : vp.id.sendsIn (vp.tcur + 1) = false) :
    vSend hk ctx P vp m none r = vSendTail hk ctx P vp m := by
  dsimp only [vSend, vSendTail]; simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind]; rfl

private theorem vSend_eq_bind_vSendTail_of_true {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (vp : VP Γv T Sv SSv RSv) (m : M) (r : Option CCoins)
    (h : vp.id.sendsIn (vp.tcur + 1) = true) :
    vSend hk ctx P vp m none r =
      (do
        match ← hk.startSend ctx P (vp.tcur + 1) vp.γ vp.root r with
        | none => return none
        | some (γ', T', σ', ss) =>
          vSendTail hk ctx P
            { vp with tcur := vp.tcur + 1, γ := γ', curCkaMsg := some T', root := σ', vS := some ss } m) := by
  dsimp only [vSend, vSendTail]; simp only [h, ↓reduceIte, bind_assoc, pure_bind]; rfl

private theorem vSendTail_update_eq {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) (P : Party) (m : M)
    (s₁ : Ctx Γv T Sv SSv RSv M E) (vp₁ : VP Γv T Sv SSv RSv)
    (hfs : ∀ v h, hk.fsSend { s₁ with st := update s₁.st P vp₁ } P vp₁.tcur v h m none =
      hk.fsSend s₁ P vp₁.tcur v h m none) :
    vSendTail hk { s₁ with st := update s₁.st P vp₁ } P vp₁ m = vSendTail hk s₁ P vp₁ m := by
  dsimp only [vSendTail]; cases vp₁.vS with | none => rfl | some v => dsimp only; rw [hfs]

private theorem leComp_transmitE (j : ℕ) (k_fs : K) (q : Party × M × Option CCoins)
    {esL : ESL} {esF : ESF}
    {st : FSG} (hs : SLFS j k_fs esL esF st) :
    LeComp (SRFS j k_fs)
      (SimL ((transmitE (HkLF j k_fs) (2 + Δcka) qep mo.policy q).run esL))
      ((SimF ((transmitE (HkFS j) (2 + Δcka) qep mo.policy q).run esF)).run st) := by
  rcases q with ⟨P, m, r⟩
  unfold transmitE
  srun [hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, Bool.or_self]
  have hsends_next_eq : P.sendsIn (esF.g.epoch P + 1) = P.sendsIn (esL.g.epoch P + 1) := by rw [hs.hepoch]
  by_cases hsends_next : P.sendsIn (esL.g.epoch P + 1) = true
  · by_cases hgt : qep < esL.g.epoch P + 1
    · have hgtF : qep < esF.g.epoch P + 1 := by rwa [← hs.hepoch]
      srun [GameState.epMgmt, hsends_next_eq, hsends_next, hgt, hgtF]
      exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    · have hgtF : ¬ (qep < esF.g.epoch P + 1) := by rwa [← hs.hepoch]
      have hqep_tcur : (esL.g.st P).tcur + 1 ≤ qep := by rw [hs.htcur_epoch P]; exact Nat.le_of_not_lt hgt
      have hsends_next_tcur : P.sendsIn ((esL.g.st P).tcur + 1) = true := by rw [hs.htcur_epoch P]; exact hsends_next
      have hsends_next_tcurF : P.sendsIn ((esF.g.st P).tcur + 1) = true := by rw [← hs.htcur P]; exact hsends_next_tcur
      have hsafe_eq : esF.g.safeCh (2 + Δcka) P = esL.g.safeCh (2 + Δcka) P := by simp only [GameState.safeCh, hs.htL, hs.hepoch]
      let cond := r.isSome && !(esL.g.safeCh (2 + Δcka) P)
      let s₀L := if cond then esL.g.leak (esL.g.epoch P + 1) else esL.g
      let s₀F := if cond then esF.g.leak (esF.g.epoch P + 1) else esF.g
      let s₁L : CtxL :=
        { s₀L with epoch := update s₀L.epoch P (s₀L.epoch P + 1), idx := update s₀L.idx P 0 }
      let s₁F : CtxF :=
        { s₀F with epoch := update s₀F.epoch P (s₀F.epoch P + 1), idx := update s₀F.idx P 0 }
      have hepL : esL.g.epMgmt (2 + Δcka) qep P r.isSome = some s₁L := by simp only [GameState.epMgmt, hsends_next, hgt, ↓reduceIte]; rfl
      have hepF : esF.g.epMgmt (2 + Δcka) qep P r.isSome = some s₁F := by simp only [GameState.epMgmt, hsends_next_eq, hsends_next, hgtF, hsafe_eq, ↓reduceIte]; rfl
      rw [hepL, hepF]; dsimp only
      have hs₁_stL : s₁L.st = esL.g.st := by dsimp only [s₁L, s₀L]; split <;> rfl
      have hs₁_stF : s₁F.st = esF.g.st := by dsimp only [s₁F, s₀F]; split <;> rfl
      have hs₁_leaks : s₁L.leaks = s₁F.leaks := by dsimp only [s₁L, s₁F, s₀L, s₀F]; split <;> simp [GameState.leak, hs.hleaks, hs.htL, hs.hepoch]
      have hdoom_eq : mo.policy.leakDoom esF.g s₁F = mo.policy.leakDoom esL.g s₁L := by
        simp only [Policy.leakDoom, ← hs.hepoch, ← hs.htL, ← hs₁_leaks]
      rw [hdoom_eq]
      by_cases hdoom : mo.policy.leakDoom esL.g s₁L = true
      · srun [hdoom, abortE]; exact LeComp.pure (Or.inl (lhsDead_of_abort Δcka mo j esL))
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
        have hsess_empty : (esL.g.st P).tcur + 1 = mo.tStar → mo.tL.isSome = true →
            (esL.g.st P).tcur + 1 = mo.tH → esL.h.sessions = [] := fun ht_star hsome hth => by
          apply hs.hsess_before _ hsome (ht_star.symm.trans hth)
          rw [show PSt = P by rw [← ht_star, senderOf_eq_of_sendsIn hsends_next_tcur]]; omega
        have hstart := leComp_startSend cka prng fs Δcka mo j k_fs s₁L s₁F P
          ((esL.g.st P).tcur + 1) (esL.g.st P).γ (esL.g.st P).root r hs.hbs hsess_empty st
        have hstart_eq : ((HkFS j).startSend s₁F P ((esF.g.st P).tcur + 1) (esF.g.st P).γ (esF.g.st P).root r) =
            ((HkFS j).startSend s₁F P ((esL.g.st P).tcur + 1) (esL.g.st P).γ (esL.g.st P).root r) := by
          rw [hs.htcur P, hs.hγ P, hs.hroot P]
        have hvSendL := vSend_eq_bind_vSendTail_of_true (HkLF j k_fs)
          s₁L P (esL.g.st P) m r (by rw [hs.hidL P]; exact hsends_next_tcur)
        have hvSendF := vSend_eq_bind_vSendTail_of_true (HkFS j)
          s₁F P (esF.g.st P) m r (by rw [hs.hidF P]; exact hsends_next_tcurF)
        srun [hs₁_stL, hs₁_stF, hvSendL, hvSendF, run_liftH, hstart_eq]
        refine LeComp.bind hstart fun rL rF hrel => ?_
        rcases hrel with ⟨coins, σ', kL, kF, idx?, ext, hrL1, hrF1, hr_st,
          hr_tstar, hr_ne, hr_cL, hr_cF, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs⟩
        subst hr_st; rw [hrL1, hrF1]; dsimp only
        let c := cka.send (esL.g.st P).γ coins
        let t := (esL.g.st P).tcur + 1
        let vp₁L : VPL :=
          { esL.g.st P with γ := c.1, curCkaMsg := some c.2.1, root := σ', vS := some (fs.initSender kL, idx?), tcur := t }
        let vp₁F : VPF :=
          { esF.g.st P with
            γ := c.1, curCkaMsg := some c.2.1, root := σ',
            vS := some (if ext then none else some (fs.initSender kF)), tcur := (esF.g.st P).tcur + 1 }
        let es₁L : ESL := { esL with g := { s₁L with st := update s₁L.st P vp₁L }, h := rL.2 }
        let es₁F : ESF := { esF with g := { s₁F with st := update s₁F.st P vp₁F }, h := rF.1.2 }
        have hs₁ : SLFS j k_fs es₁L es₁F rF.2 :=
          syncLFS_after_startSend cka fs Δcka qep mo j k_fs P cond coins σ' kL kF idx? ext hs
            hsends_next_tcur hqep_tcur rL.2 rF.1.2 hr_tstar hr_ne hr_cL hr_tr hr_cnt hr_sc hr_ex hr_bs
        have hsends_es₁L : P.sendsIn (es₁L.g.st P).tcur = true := by dsimp only [es₁L]; rw [update_self]; exact hsends_next_tcur
        convert leComp_transmitTail cka prng fs Δcka qep mo j k_fs P m esL.g esF.g hs₁ hsends_es₁L using 1
        · dsimp only [transmitTail, es₁L]
          rw [update_self, vSendTail_update_eq (HkLF j k_fs) P m s₁L vp₁L (fun _ _ => rfl)]
          srun [run_liftH]; congr 1; funext x
          rcases x.1 with _ | ⟨st', ct⟩ <;> (srun [abortE, GameState.record, GameState.safeCh, update_idem]; try rfl)
        · dsimp only [transmitTail, es₁F]
          rw [update_self, vSendTail_update_eq (HkFS j) P m s₁F vp₁F (fun _ _ => rfl)]
          srun [run_liftH]; congr 1; funext x
          rcases x.1.1 with _ | ⟨st', ct⟩ <;> (srun [abortE, GameState.record, GameState.safeCh, update_idem]; try rfl)
  · rw [Bool.not_eq_true] at hsends_next
    by_cases hgt : qep < esL.g.epoch P
    · have hgtF : qep < esF.g.epoch P := by rwa [← hs.hepoch]
      srun [GameState.epMgmt, hsends_next_eq, hsends_next, hgt, hgtF]
      exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    · have hgtF : ¬ (qep < esF.g.epoch P) := by rwa [← hs.hepoch]
      simp only [GameState.epMgmt, hsends_next_eq, hsends_next, Bool.false_eq_true, hgt, hgtF, ↓reduceIte]
      have hdoom_eq : mo.policy.leakDoom esF.g esF.g = mo.policy.leakDoom esL.g esL.g := by
        simp only [Policy.leakDoom, ← hs.hepoch, ← hs.htL, ← hs.hleaks]
      rw [hdoom_eq]
      by_cases hdoom : mo.policy.leakDoom esL.g esL.g = true
      · srun [hdoom, abortE]; exact LeComp.pure (Or.inl (lhsDead_of_abort Δcka mo j esL))
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte]
        have hsends_cur : P.sendsIn (esL.g.epoch P) = true := by cases P <;> simp [Party.sendsIn] at hsends_next ⊢ <;> omega
        have hsends_tcur : P.sendsIn (esL.g.st P).tcur = true := by rw [hs.htcur_epoch P]; exact hsends_cur
        have hvSendL := vSend_eq_vSendTail_of_false (HkLF j k_fs)
          esL.g P (esL.g.st P) m r (by rw [hs.hidL P, hs.htcur_epoch P]; exact hsends_next)
        have hvSendF := vSend_eq_vSendTail_of_false (HkFS j)
          esF.g P (esF.g.st P) m r (by rw [hs.hidF P, ← hs.htcur P, hs.htcur_epoch P]; exact hsends_next)
        convert leComp_transmitTail cka prng fs Δcka qep mo j k_fs P m esL.g esF.g hs hsends_tcur using 1
        · dsimp only [transmitTail]; simp only [hvSendL, run_liftH, StateT.run_bind, bind_assoc, abortE]; congr 2; funext x; cases x.1 <;> rfl
        · dsimp only [transmitTail]; simp only [hvSendF, run_liftH, StateT.run_bind, bind_assoc, abortE]; congr 3; funext x; cases x.1 <;> rfl

theorem filter_filter_ne_epoch {M C : Type} (xs : List (Record M C)) (pos : Pos) (t : ℕ)
    (hne : pos.epoch ≠ t) :
    (xs.filter (fun r => r.pos != pos)).filter (fun r => r.pos.epoch == t) =
      xs.filter (fun r => r.pos.epoch == t) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filter_cons]
    by_cases h1 : r.pos = pos
    · subst h1; simp [bne_self_eq_false, beq_eq_false_iff_ne.mpr hne, ih]
    · simp [bne_iff_ne.mpr h1, List.filter_cons, ih]

theorem filter_map_filter_delete (xs : List (Record M (Header T × E))) (P : Party) (t drop : ℕ)
    (hwf : ∀ r ∈ xs, r.pos.epoch = t → r.pos.sender = P) :
    (((xs.filter (fun r => r.pos != (⟨P, t, drop⟩ : Pos))).filter
        (fun r => r.pos.epoch == t)).map
        (fun r => (⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩ : FSAEAD.Record (Header T) M E))) =
      ((xs.filter (fun r => r.pos.epoch == t)).map
        (fun r => (⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩ : FSAEAD.Record (Header T) M E))).filter
        (fun r' => r'.idx != drop) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have ih' := ih (fun r' hr' => hwf r' (List.mem_cons_of_mem r hr'))
    by_cases he : r.pos.epoch = t
    · have hs : r.pos.sender = P := hwf r List.mem_cons_self he
      have hpos_eq : (r.pos != (⟨P, t, drop⟩ : Pos)) = (r.pos.idx != drop) := by
        cases h : r.pos with
        | mk s ep i =>
          have : s = P := by simpa [h] using hs
          have : ep = t := by simpa [h] using he
          subst this; subst ‹s = P›
          by_cases hi : i = drop <;> simp [hi, bne, Pos.mk.injEq]
      cases hi : (r.pos.idx != drop) <;>
        simp_all [List.filter_cons, beq_iff_eq.mpr he]
    · cases hp : (r.pos != (⟨P, t, drop⟩ : Pos)) <;>
        simp_all [List.filter_cons, beq_eq_false_iff_ne.mpr he]

theorem map_filter_removeFromTransit (xs : List (FSAEAD.Record (Header T) M E)) (drop : ℕ) :
    (xs.filter (fun r => r.idx != drop)).map (fun r => (r.idx, r.ad, r.ct)) =
      (xs.map (fun r => (r.idx, r.ad, r.ct))).filter (fun x => x.1 != drop) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.filter_cons, List.map_cons]
    cases (r.idx != drop) <;> simp [ih]

theorem find?_map_eq (xs : List (FSAEAD.Record (Header T) M E)) (c : Header T × E) :
    (xs.map (fun r => (r.idx, r.ad, r.ct))).find? (fun x => x.2 == c) =
      (xs.find? (fun r => r.ad == c.1 && r.ct == c.2)).map (fun r => (r.idx, r.ad, r.ct)) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rcases c with ⟨h, e⟩
    have hpred : (((r.idx, r.ad, r.ct).2 == (h, e)) : Bool) = (r.ad == h && r.ct == e) := by
      by_cases h1 : r.ad = h <;> by_cases h2 : r.ct = e <;> simp [h1, h2, BEq.beq, instBEqProd]
    rw [List.map_cons, List.find?_cons, List.find?_cons, hpred]
    cases (r.ad == h && r.ct == e) <;> simp [ih]

theorem find?_map_filter (xs : List (Record M (Header T × E))) (S : Party) (t : ℕ)
    (c : Header T × E) (hc : c.1.1 = t)
    (hwf : ∀ r ∈ xs, r.pos.epoch = r.ct.1.1 ∧ (r.pos.epoch = t → r.pos.sender = S)) :
    ((xs.filter (fun r => r.pos.epoch == t)).map
        (fun r => (⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩ : FSAEAD.Record (Header T) M E))).find?
        (fun r' => r'.ad == c.1 && r'.ct == c.2) =
      (xs.find? (fun r => r.pos.sender == S && decide (r.ct = c))).map
        (fun r => (⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩ : FSAEAD.Record (Header T) M E)) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have ih' := ih (fun r' hr' => hwf r' (List.mem_cons_of_mem r hr'))
    have hr := hwf r List.mem_cons_self
    rw [List.filter_cons]
    by_cases he : r.pos.epoch = t
    · have hpred : ((r.ct.1 == c.1 && r.ct.2 == c.2) : Bool) =
          (r.pos.sender == S && decide (r.ct = c)) := by
        rw [hr.2 he, beq_self_eq_true, Bool.true_and]
        rcases r.ct with ⟨h1, e1⟩; rcases c with ⟨h2, e2⟩
        by_cases hh : h1 = h2 <;> by_cases heq : e1 = e2 <;> simp [hh, heq]
      simp only [beq_iff_eq.mpr he, ↓reduceIte, List.map_cons, List.find?_cons, hpred]
      cases (r.pos.sender == S && decide (r.ct = c)) <;> simp [ih']
    · have hne_ct : r.ct ≠ c := fun hct => he (by rw [hr.1, hct, hc])
      simp only [beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte,
        List.find?_cons, decide_eq_false hne_ct, Bool.and_false, ih']

private structure VPAcc (P : Party) (t : ℕ) (esL : ESL) (esF : ESF) (vpL' : VPL) (vpF' : VPF) : Prop where
  idL : vpL'.id = P
  idF : vpF'.id = P
  γ : vpL'.γ = vpF'.γ
  root : vpL'.root = vpF'.root
  TcurL : vpL'.curCkaMsg = (esL.g.st P).curCkaMsg
  TcurF : vpF'.curCkaMsg = (esF.g.st P).curCkaMsg
  tcurL : vpL'.tcur = max (esL.g.st P).tcur t
  tcurF : vpF'.tcur = max (esF.g.st P).tcur t
  vSL : vpL'.vS = (esL.g.st P).vS
  vSF : vpF'.vS = (esF.g.st P).vS

private theorem syncLFS_accept_base {j : ℕ} {k_fs : K} (P : Party) (t drop : ℕ)
    (lastIdx' : Option ℕ) (fsTrans' : List (ℕ × Header T × E)) {esL : ESL} {esF : ESF}
    {st st' : FSG} (hs : SLFS j k_fs esL esF st) (hsends_false : P.sendsIn t = false)
    {vpL' : VPL} {vpF' : VPF} (hvp : VPAcc P t esL esF vpL' vpF')
    (hwinFS' : st'.win = false) (hendedFS' : st'.ended = false) (hchallFS' : st'.challengesInTransit = [])
    (hss_eq : st'.senderState = st.senderState) (hlast_eq : st'.lastSentIdx = st.lastSentIdx)
    (hcorr_eq : st'.senderCorruptedAt = st.senderCorruptedAt)
    (hvR_other_P : ∀ t', (P, t') ≠ (PRt, mo.tStar) →
      (vpL'.vR t' = none ∧ vpF'.vR t' = none) ∨
      ∃ rs idx?, vpL'.vR t' = some (rs, idx?) ∧ vpF'.vR t' = some (some rs) ∧ idx? ≠ some j)
    (hvR_target_lt' :
      ((esL.g.accept P vpL' ⟨P.other, t, drop⟩).st PRt).tcur < mo.tStar →
      ((esL.g.accept P vpL' ⟨P.other, t, drop⟩).st PRt).vR mo.tStar = none ∧
      ((esF.g.accept P vpF' ⟨P.other, t, drop⟩).st PRt).vR mo.tStar = none ∧
      st'.receiverState = fs.initReceiver k_fs)
    (hvR_target_ge' :
      mo.tStar ≤ ((esL.g.accept P vpL' ⟨P.other, t, drop⟩).st PRt).tcur →
      SIsJ j esL ∧
      ((esL.g.accept P vpL' ⟨P.other, t, drop⟩).st PRt).vR mo.tStar = some (st'.receiverState, some j) ∧
      ((esF.g.accept P vpF' ⟨P.other, t, drop⟩).st PRt).vR mo.tStar = some none)
    (hfsTrans' : fsTrans' = st'.inTransit.map (fun r => (r.idx, r.ad, r.ct)))
    (hnot_sJ' : ¬ SIsJ j esL →
      st'.senderState = fs.initSender k_fs ∧ st'.lastSentIdx = 0 ∧
      st'.senderCorruptedAt = none ∧ st'.inTransit = [])
    (hsJ_trans' : SIsJ j esL →
      st'.inTransit = ((esL.g.accept P vpL' ⟨P.other, t, drop⟩).trans.filter
        (fun r => r.pos.epoch == mo.tStar)).map (fun r => ⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩)) :
    SLFS j k_fs
      { esL with g := esL.g.accept P vpL' ⟨P.other, t, drop⟩, h := { esL.h with lastIdx := lastIdx' } }
      { esF with g := esF.g.accept P vpF' ⟨P.other, t, drop⟩, h := { esF.h with fsTrans := fsTrans' } }
      st' := by
  have hmax_sends : P.sendsIn (max (esL.g.st P).tcur t) = true → max (esL.g.st P).tcur t = (esL.g.st P).tcur := fun hs_m => by
    rcases max_choice (esL.g.st P).tcur t with hm | hm
    · exact hm
    · rw [hm, hsends_false] at hs_m; cases hs_m
  have hle_tcur : ∀ Q, (esL.g.st Q).tcur ≤ ((esL.g.accept P vpL' ⟨P.other, t, drop⟩).st Q).tcur := fun Q => by
    simp only [GameState.accept, GameState.delete]
    by_cases hQ : Q = P
    · subst Q; rw [update_self, hvp.tcurL]; exact Nat.le_max_left _ _
    · rw [update_of_ne hQ]
  exact { hs with
    hwinFS := hwinFS', hendedFS := hendedFS', hchallFS := hchallFS'
    hepoch := by simp only [GameState.accept, GameState.delete, hs.hepoch]
    htrans := by simp only [GameState.accept, GameState.delete, hs.htrans]
    hchall := by simp only [GameState.accept, GameState.delete, hs.hchall, List.filter_nil]
    hchallF := by simp only [GameState.accept, GameState.delete, hs.hchallF, List.filter_nil]
    hcomp := by simp only [GameState.accept, GameState.delete, hs.hcomp]
    hcomp_inv := comp_inv_accept esL.g (2 + Δcka) P vpL' ⟨P.other, t, drop⟩ hs.hcomp_inv
    hmaxAcc := by simp only [GameState.accept, GameState.delete, hs.hmaxAcc]
    hcache_gt := fun t' ht' => hs.hcache_gt t' (lt_of_le_of_lt (hle_tcur _) ht')
    hsess_before := fun ht' h1 h2 => hs.hsess_before (lt_of_le_of_lt (hle_tcur _) ht') h1 h2
    hidL := by updP P [GameState.accept, GameState.delete, hvp.idL, hs.hidL]
    hidF := by updP P [GameState.accept, GameState.delete, hvp.idF, hs.hidF]
    hroot := by updP P [GameState.accept, GameState.delete, hvp.root, hs.hroot]
    hγ := by updP P [GameState.accept, GameState.delete, hvp.γ, hs.hγ]
    hTcur := by updP P [GameState.accept, GameState.delete, hvp.TcurL, hvp.TcurF, hs.hTcur]
    htcur := by updP P [GameState.accept, GameState.delete, hvp.tcurL, hvp.tcurF, hs.htcur]
    htcur_epoch := by updP P [GameState.accept, GameState.delete, hvp.tcurL, hs.htcur_epoch]
    htcur_le_qep := fun Q hQs => by
      simp only [GameState.accept, GameState.delete] at hQs ⊢
      by_cases hQ : Q = P
      · subst Q; rw [update_self, hvp.tcurL] at hQs ⊢; have hm := hmax_sends hQs; rw [hm] at hQs ⊢; exact hs.htcur_le_qep P hQs
      · rw [update_of_ne hQ] at hQs ⊢; exact hs.htcur_le_qep Q hQs
    hTcur_sender := fun Q hQs hpos => by
      simp only [GameState.accept, GameState.delete] at hQs hpos ⊢
      by_cases hQ : Q = P
      · subst Q; rw [update_self, hvp.tcurL] at hQs hpos ⊢; rw [hvp.TcurL]; have hm := hmax_sends hQs; rw [hm] at hQs hpos ⊢; exact hs.hTcur_sender P hQs hpos
      · rw [update_of_ne hQ] at hQs hpos ⊢; exact hs.hTcur_sender Q hQs hpos
    hvS_some := fun Q hQs => by
      simp only [GameState.accept, GameState.delete] at hQs ⊢
      by_cases hQ : Q = P
      · subst Q; rw [update_self, hvp.tcurL] at hQs; rw [update_self, hvp.vSL]; exact hs.hvS_some P (hmax_sends hQs ▸ hQs)
      · rw [update_of_ne hQ] at hQs ⊢; exact hs.hvS_some Q hQs
    hvS := fun Q => by
      simp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst Q; simp only [update_self, hvp.vSL, hvp.vSF, hvp.tcurL, hss_eq, hlast_eq, SenderIsJ]
        rcases hs.hvS P with ⟨h1, h2⟩ | ⟨ss, idx₀, h1, h2, hne, hnotJ⟩ | ⟨hP, hle, hqep, hsends_imp, hsJ, h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨ss, idx₀, h1, h2, hne, fun hPs hmax =>
            hnotJ hPs (hmax.symm.trans (hmax_sends (by rw [hmax, hPs]; exact sendsIn_senderOf mo.tStar)) |>.symm)⟩)
        · exact Or.inr (Or.inr ⟨hP, le_trans hle (Nat.le_max_left _ _), hqep,
            fun hPs => by have hm := hmax_sends hPs; rw [hm] at hPs ⊢; exact hsends_imp hPs, hsJ, h1, h2⟩)
      · simp only [update_of_ne hQ, hss_eq, hlast_eq, SenderIsJ]; exact hs.hvS Q
    hvR_other := fun Q t' hne => by
      simp only [GameState.accept, GameState.delete]
      by_cases hQ : Q = P
      · subst Q; simp only [update_self]; exact hvR_other_P t' hne
      · simp only [update_of_ne hQ]; exact hs.hvR_other Q t' hne
    hvR_target_lt := hvR_target_lt', hvR_target_ge := hvR_target_ge'
    hfsCount := by dsimp only; rw [hlast_eq, hs.hfsCount], hfsTrans := hfsTrans'
    hfsSCorr := by dsimp only; rw [hcorr_eq, hs.hfsSCorr]
    htrans_wf := fun r hr => by
      simp only [GameState.accept, GameState.delete, List.mem_filter] at hr
      obtain ⟨h1, h2, h3, h4, h5⟩ := hs.htrans_wf r hr.1
      exact ⟨h1, h2, le_trans h3 (hle_tcur _), h4, fun he hsJ => hlast_eq.symm ▸ h5 he hsJ⟩
    hnot_senderJ := hnot_sJ', hsenderJ_trans := hsJ_trans'
    hcorr_sync := fun corrAt hcorr =>
      let ⟨h1, h2, h3, h4⟩ := hs.hcorr_sync corrAt (hcorr_eq ▸ hcorr)
      ⟨h1, h2, h3, fun r hr he hlt => by
        simp only [GameState.accept, GameState.delete, List.mem_filter] at hr ⊢; exact ⟨h4 r hr.1 he hlt, hr.2⟩⟩ }

theorem syncLFS_accept_local (j : ℕ) (k_fs : K) (P : Party) (t i' : ℕ)
    (rs' : RS) (idx? : Option ℕ) {esL : ESL} {esF : ESF}
    {st : FSG} (hs : SLFS j k_fs esL esF st)
    (hsends_false : P.sendsIn t = false) (ht_le : t ≤ (esL.g.st P).tcur + 1)
    (ht_ne : t ≠ mo.tStar) (hidx_ne : idx? ≠ some j) (vpL' : VPL) (vpF' : VPF)
    (hidL' : vpL'.id = P) (hidF' : vpF'.id = P) (hγ' : vpL'.γ = vpF'.γ) (hroot' : vpL'.root = vpF'.root)
    (hTcurL' : vpL'.curCkaMsg = (esL.g.st P).curCkaMsg) (hTcurF' : vpF'.curCkaMsg = (esF.g.st P).curCkaMsg)
    (htcurL' : vpL'.tcur = max (esL.g.st P).tcur t) (htcurF' : vpF'.tcur = max (esF.g.st P).tcur t)
    (hvSL' : vpL'.vS = (esL.g.st P).vS) (hvSF' : vpF'.vS = (esF.g.st P).vS)
    (hvRL' : vpL'.vR = update (esL.g.st P).vR t (some (rs', idx?)))
    (hvRF' : vpF'.vR = update (esF.g.st P).vR t (some (some rs'))) :
    SLFS j k_fs
      { esL with g := esL.g.accept P vpL' ⟨P.other, t, i'⟩, h := { esL.h with lastIdx := idx? } }
      { esF with g := esF.g.accept P vpF' ⟨P.other, t, i'⟩, h := esF.h } st :=
  syncLFS_accept_base fs Δcka qep mo P t i' idx? esF.h.fsTrans hs hsends_false
    ⟨hidL', hidF', hγ', hroot', hTcurL', hTcurF', htcurL', htcurF', hvSL', hvSF'⟩
    hs.hwinFS hs.hendedFS hs.hchallFS rfl rfl rfl
    (fun t' hne => by
      rw [hvRL', hvRF']
      by_cases ht' : t' = t
      · subst t'; simp only [update_self]; exact Or.inr ⟨rs', idx?, rfl, rfl, hidx_ne⟩
      · simp only [update_of_ne ht']; exact hs.hvR_other P t' hne)
    (fun hlt => by
      simp only [GameState.accept, GameState.delete] at hlt ⊢
      by_cases hR : PRt = P
      · rw [hR, update_self, htcurL'] at hlt
        obtain ⟨h1, h2, h3⟩ := hs.hvR_target_lt (by rw [hR]; omega)
        rw [hR, update_self, update_self, hvRL', hvRF', update_of_ne (Ne.symm ht_ne), update_of_ne (Ne.symm ht_ne)]
        exact ⟨hR ▸ h1, hR ▸ h2, h3⟩
      · rw [update_of_ne hR] at hlt ⊢; rw [update_of_ne hR]; exact hs.hvR_target_lt hlt)
    (fun hge => by
      simp only [GameState.accept, GameState.delete] at hge ⊢
      by_cases hR : PRt = P
      · rw [hR, update_self, htcurL'] at hge
        obtain ⟨h1, h2, h3⟩ := hs.hvR_target_ge (by rw [hR]; omega)
        rw [hR, update_self, update_self, hvRL', hvRF', update_of_ne (Ne.symm ht_ne), update_of_ne (Ne.symm ht_ne)]
        exact ⟨h1, hR ▸ h2, hR ▸ h3⟩
      · rw [update_of_ne hR] at hge ⊢; rw [update_of_ne hR]; exact hs.hvR_target_ge hge)
    hs.hfsTrans hs.hnot_senderJ
    (fun hsJ => by
      simp only [GameState.accept, GameState.delete]
      rw [filter_filter_ne_epoch esL.g.trans ⟨P.other, t, i'⟩ mo.tStar ht_ne]; exact hs.hsenderJ_trans hsJ)

private theorem syncLFS_accept_ext {j : ℕ} {k_fs : K} (P : Party) (drop i' : ℕ) (rs' : RS)
    {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st)
    (hP : P = PRt) (hsJ : SIsJ j esL) {vpL' : VPL} {vpF' : VPF}
    (hvp : VPAcc P mo.tStar esL esF vpL' vpF')
    (hvRL' : vpL'.vR = update (esL.g.st P).vR mo.tStar (some (rs', some j)))
    (hvRF' : vpF'.vR = update (esF.g.st P).vR mo.tStar (some none)) :
    SLFS j k_fs
      { esL with g := esL.g.accept P vpL' ⟨P.other, mo.tStar, drop⟩, h := { esL.h with lastIdx := some j } }
      { esF with g := esF.g.accept P vpF' ⟨P.other, mo.tStar, drop⟩,
                 h := { esF.h with fsTrans := esF.h.fsTrans.filter (·.1 != drop) } }
      (({ st with receiverState := rs', receiverIdx := max st.receiverIdx i', win := false } :
        FSG).removeFromTransit drop) := by
  have hPother_sender : P.other = PSt := by rw [hP]; unfold Party.receiverOf; cases PSt <;> rfl
  exact syncLFS_accept_base fs Δcka qep mo P mo.tStar drop (some j)
    (esF.h.fsTrans.filter (·.1 != drop)) hs (hP ▸ sendsIn_receiverOf mo.tStar) hvp
    rfl hs.hendedFS (by simp only [FSAEAD.State.removeFromTransit, hs.hchallFS, List.filter_nil]) rfl rfl rfl
    (fun t' hne => by
      rw [hvRL', hvRF', update_of_ne (fun h => hne (by rw [hP, h])), update_of_ne (fun h => hne (by rw [hP, h]))]
      exact hs.hvR_other P t' hne)
    (fun hlt => by simp only [GameState.accept, GameState.delete, ← hP, update_self, hvp.tcurL] at hlt; omega)
    (fun _ => by
      simp only [GameState.accept, GameState.delete, ← hP, update_self, hvRL', hvRF', FSAEAD.State.removeFromTransit]
      exact ⟨hsJ, trivial, trivial⟩)
    (by simp only [FSAEAD.State.removeFromTransit, hs.hfsTrans]; exact (map_filter_removeFromTransit st.inTransit drop).symm)
    (fun hnotJ => absurd hsJ hnotJ)
    (fun _ => by
      simp only [GameState.accept, GameState.delete, FSAEAD.State.removeFromTransit, hs.hsenderJ_trans hsJ]
      refine (filter_map_filter_delete esL.g.trans P.other mo.tStar drop fun r hr he => ?_).symm
      rw [(hs.htrans_wf r hr).2.1, he, hPother_sender])

theorem syncLFS_with_book (j : ℕ) (k_fs : K) {esL : ESL} {esF : ESF} {st : FSG}
    (hs : SLFS j k_fs esL esF st) (hL' : LS) (hF' : FSS) (hbs' : BSync j k_fs hL' hF')
    (hcL : hL'.cache = esL.h.cache)
    (hsess : mo.tL.isSome = true → mo.tStar = mo.tH → hL'.sessions = esL.h.sessions)
    (hext : hF'.ext = esF.h.ext) (hcnt : hF'.fsCount = esF.h.fsCount)
    (htr : hF'.fsTrans = esF.h.fsTrans)
    (hsc : hF'.fsSCorr = esF.h.fsSCorr) :
    SLFS j k_fs { esL with h := hL' } { esF with h := hF' } st := by
  have hSenderJ_iff : SIsJ j { esL with h := hL' } ↔ SIsJ j esL := by
    simp only [SenderIsJ, hcL]
  exact { hs with
    hextF := hext.trans hs.hextF, hbs := hbs'
    hcache_zero := by rw [hcL]; exact hs.hcache_zero
    hcache_gt := fun t ht => by rw [hcL]; exact hs.hcache_gt t ht
    hsess_before := fun ht h1 h2 => by rw [hsess h1 h2]; exact hs.hsess_before ht h1 h2
    hTcur_sender := fun P h1 h2 => by rw [hcL]; exact hs.hTcur_sender P h1 h2
    hvS := fun P => by rw [hSenderJ_iff]; exact hs.hvS P
    hvR_target_ge := fun hge => by rw [hSenderJ_iff]; exact hs.hvR_target_ge hge
    hfsCount := hcnt.trans hs.hfsCount, hfsTrans := htr.trans hs.hfsTrans
    hfsSCorr := hsc.trans hs.hfsSCorr
    htrans_wf := fun r hr => by rw [hcL, hSenderJ_iff]; exact hs.htrans_wf r hr
    hnot_senderJ := fun hnot => hs.hnot_senderJ (fun h => hnot (hSenderJ_iff.mpr h))
    hsenderJ_trans := fun hsJ => hs.hsenderJ_trans (hSenderJ_iff.mp hsJ)
    hcorr_sync := fun corrAt hcorr => by rw [hSenderJ_iff]; exact hs.hcorr_sync corrAt hcorr }

@[expose] def vRecvTail {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (s₁ : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) :
    HM tspec HS (Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M))) := do
  let t := c.1.1
  match s₁.vR t with
  | none => return some none
  | some v =>
    match ← hk.fsRecv ctx P t v c.1 c.2 rec with
    | none => return none
    | some none => return some none
    | some (some (v', i, m)) =>
      return some (some ({ s₁ with vR := update s₁.vR t (some v') }, t, i, m))

theorem vRecv_eq_vRecvTail_of_ne {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (vp : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E)))
    (hcond : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = false)
    (hne : c.1.1 ≠ vp.tcur + 1) :
    vRecv hk ctx P vp c rec = vRecvTail hk ctx P vp c rec := by
  dsimp only [vRecv, vRecvTail]
  simp only [hcond, Bool.false_eq_true, hne, ↓reduceIte, pure_bind]
  rfl

theorem vRecv_eq_bind_vRecvTail_of_eq {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (ctx : Ctx Γv T Sv SSv RSv M E) (P : Party) (vp : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (Tn : T)
    (hcond : (vp.id.sendsIn c.1.1 || decide (vp.tcur + 1 < c.1.1)) = false)
    (heq : c.1.1 = vp.tcur + 1)
    (hTn : c.1.2 = some Tn) :
    vRecv hk ctx P vp c rec =
      (do
        match ← hk.startRecv ctx P c.1.1 vp.γ vp.root Tn with
        | none => return none
        | some none => return some none
        | some (some (γ', σ', rs)) =>
          vRecvTail hk ctx P
            { vp with tcur := c.1.1, γ := γ', root := σ',
                      vR := update vp.vR c.1.1 (some rs) } c rec) := by
  dsimp only [vRecv, vRecvTail]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  simp only [heq, hTn, ↓reduceIte, bind_assoc, pure_bind]
  rfl

@[simp]
theorem beq_header_eq_instBEqOfDecidableEq (a b : Header T) :
    @BEq.beq (Header T) instBEqOfDecidableEq a b = (a == b) := by
  by_cases h : a = b <;> simp [h]

theorem fs_deliver_of_ended_false (st : FSG) (c : Header T × E)
    (r_tr : FSAEAD.Record (Header T) M E) (hended : st.ended = false)
    (hchall : st.challengesInTransit = [])
    (hfind : st.inTransit.find? (fun r' => r'.ad == c.1 && r'.ct == c.2) = some r_tr) :
    FSAEAD.deliver fs st c.1 c.2 =
      match fs.receive st.receiverState c.1 c.2 with
      | none =>
        let missed := !st.isCompromised r_tr.idx && decide (r_tr.idx ≤ st.receiverIdx + fs.maxSkip + 1)
        (some FSAEAD.ReceiveResult.rejected, { st with win := st.win || missed })
      | some (rs', i', m') =>
        let forged := (!st.isCompromised r_tr.idx && decide (r_tr.idx ≤ st.receiverIdx + fs.maxSkip + 1)) &&
                      (i' != r_tr.idx || m' != r_tr.msg)
        let st' := { st with receiverState := rs',
                             receiverIdx := max st.receiverIdx i',
                             win := st.win || forged }
        (some (FSAEAD.ReceiveResult.accepted i' (some m')), st'.removeFromTransit r_tr.idx) := by
  unfold FSAEAD.deliver
  split
  · rename_i h
    exfalso; rw [hended] at h; exact Bool.false_ne_true h
  · simp only [beq_header_eq_instBEqOfDecidableEq, hfind]
    cases fs.receive st.receiverState c.1 c.2 with
    | none => rfl
    | some val =>
      rcases val with ⟨rs', i', m'⟩
      simp only [hchall, List.contains_nil, Bool.false_eq_true, ↓reduceIte]

theorem fs_inject_of_ended_false (st : FSG) (c : Header T × E) (hended : st.ended = false)
    (hany : st.inTransit.any (fun r' => r'.ad == c.1 && r'.ct == c.2) = false) :
    FSAEAD.inject fs st c.1 c.2 =
      match fs.receive st.receiverState c.1 c.2 with
      | none => (some FSAEAD.ReceiveResult.rejected, st)
      | some (rs', i', m') =>
        let forged := !st.isCompromised i'
        let st' := { st with receiverState := rs',
                             receiverIdx := max st.receiverIdx i',
                             win := st.win || forged }
        (some (FSAEAD.ReceiveResult.accepted i' (some m')), st'.removeFromTransit i') := by
  unfold FSAEAD.inject
  split
  · rename_i h
    exfalso
    simp [beq_header_eq_instBEqOfDecidableEq, hended, hany] at h
  · rfl

theorem accept_update_self {St Msg C : Type} (s : GameState St Msg C) (P : Party) (st' : St) (pos : Pos) :
    { s.accept P st' pos with st := update (s.accept P st' pos).st P st' } = s.accept P st' pos := by
  simp [GameState.accept]

@[expose] def deliverTail {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (P : Party) (c : Header T × E) (r : Record M (Header T × E)) (s₁ : VP Γv T Sv SSv RSv)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    TComp tspec (Option (RecvResult M) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  (do
    let s := es.g
    let must := (mo.cfg (M := M)).deliverWin && s.mustBeCorrect fs.maxSkip P r
    match ← liftH (vRecvTail hk s P s₁ c (some r)) with
    | none =>
      abortE
      return none
    | some none =>
      if must then
        modify fun (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
          { es with g := { es.g with win := true } }
      return some RecvResult.rejected
    | some (some (st', t', i', m')) =>
      match ← commitE hk s P (s.st P) st' r.pos with
      | none => return none
      | some s₂ =>
        let bad := must && !(decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg)))
        modify fun (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
          { es with g := if bad then { s₂ with win := true } else s₂ }
        return some (RecvResult.accepted t' i' (if s.chall.contains r.pos then none else some m'))).run es

theorem inTransit_some_props {esL : ESL} {esF : ESF} {st : FSG} {j : ℕ} {k_fs : K}
    (hs : SLFS j k_fs esL esF st) (P : Party) (c : Header T × E) (r : Record M (Header T × E))
    (hin : esL.g.inTransit P.other c = some r) :
    r ∈ esL.g.trans ∧
    r.ct = c ∧
    r.pos = ⟨P.other, c.1.1, r.pos.idx⟩ ∧
    P.other = Party.senderOf c.1.1 ∧
    P = Party.receiverOf c.1.1 ∧
    P.sendsIn c.1.1 = false := by
  have hmem := List.mem_of_find?_eq_some hin
  have hpred := List.find?_some hin
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  obtain ⟨hsender, hct⟩ := hpred
  obtain ⟨hepoch_eq, hsender_of, _⟩ := hs.htrans_wf r hmem
  have hepoch_c : r.pos.epoch = c.1.1 := by rw [hepoch_eq, hct]
  have hPother_s : P.other = Party.senderOf c.1.1 := by
    rw [← hsender, hsender_of, hepoch_c]
  have hP_recv : P = Party.receiverOf c.1.1 := by
    unfold Party.receiverOf
    rw [← hPother_s]
    cases P <;> rfl
  have hsends_f : P.sendsIn c.1.1 = false := hP_recv ▸ sendsIn_receiverOf c.1.1
  have hpos_eq : r.pos = ⟨P.other, c.1.1, r.pos.idx⟩ := by
    cases rpos : r.pos with
    | mk s ep idx =>
      have hs' : s = P.other := by simpa [rpos] using hsender
      have hep' : ep = c.1.1 := by simpa [rpos] using hepoch_c
      subst s ep; rfl
  exact ⟨hmem, hct, hpos_eq, hPother_s, hP_recv, hsends_f⟩

private theorem lhsDead_accept_wrong {j : ℕ} {k_fs : K} {P : Party} {t : ℕ}
    {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st)
    (hP_recv : P = Party.receiverOf t) (ht_star : t = mo.tStar) {s₁L : VPL}
    (hidL' : s₁L.id = P) (htcurL' : s₁L.tcur = max (esL.g.st P).tcur t)
    {rs' : RS} {idx? : Option ℕ} (hidx_ne : idx? ≠ some j) (pos : Pos) :
    LDead j
      { esL with
        g := esL.g.accept P { s₁L with vR := update s₁L.vR t (some (rs', idx?)) } pos,
        h := { esL.h with lastIdx := idx? } } := by
  refine Or.inr ⟨hs.habortL, hs.hwinL, fun Q => ?_, ?_⟩
  · simp only [GameState.accept, GameState.delete]
    by_cases hQ : Q = P <;> simp [hQ, hidL', hs.hidL]
  · dsimp only [RWrongSession]
    have hP_tstar : P = PRt := ht_star ▸ hP_recv
    simp only [GameState.accept, GameState.delete, ← hP_tstar, update_self,
      htcurL', ht_star, Nat.le_max_right, true_and]
    intro rs₀ hrs₀; injection hrs₀ with hpair; injection hpair with _ hidx_eq; exact hidx_ne hidx_eq

private theorem hvR_upd_eq {α : Type} {f g : ℕ → α} {t : ℕ}
    (h : ∀ t', t' ≠ t → f t' = g t') (v : α) :
    update f t v = update g t v := by
  funext t'; by_cases ht' : t' = t <;> simp [ht', h]

private abbrev VRCase (j : ℕ) (st : FSG) (t : ℕ) (s₁L : VPL) (s₁F : VPF) (Q : Prop) : Prop :=
  (s₁L.vR t = none ∧ s₁F.vR t = none) ∨
  (∃ rs idx₀, s₁L.vR t = some (rs, idx₀) ∧ s₁F.vR t = some (some rs) ∧ idx₀ ≠ some j) ∨
  (t = mo.tStar ∧ Q ∧ s₁L.vR t = some (st.receiverState, some j) ∧ s₁F.vR t = some none)

private theorem VRCase.imp {j : ℕ} {st : FSG} {t : ℕ} {s₁L : VPL} {s₁F : VPF} {P Q : Prop}
    (h : VRCase mo j st t s₁L s₁F P) (f : t = mo.tStar → P → Q) : VRCase mo j st t s₁L s₁F Q := by
  rcases h with h | h | ⟨ht, hp, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ht, f ht hp, h1, h2⟩)

private theorem VRCase.drop {j : ℕ} {st : FSG} {t : ℕ} {s₁L : VPL} {s₁F : VPF} {P : Prop}
    (h : VRCase mo j st t s₁L s₁F P) :
    (s₁L.vR t = none ∧ s₁F.vR t = none) ∨
    (∃ rs idx₀, s₁L.vR t = some (rs, idx₀) ∧ s₁F.vR t = some (some rs) ∧ idx₀ ≠ some j) ∨
    (t = mo.tStar ∧ s₁L.vR t = some (st.receiverState, some j) ∧ s₁F.vR t = some none) := by
  rcases h with h | h | ⟨ht, _, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨ht, h1, h2⟩)

private theorem hvR_c_existing {j : ℕ} {k_fs : K} {P : Party} {t : ℕ} {esL : ESL} {esF : ESF}
    {st : FSG} (hs : SLFS j k_fs esL esF st)
    (hP_recv : P = Party.receiverOf t) (ht_le_cur : t ≤ (esL.g.st P).tcur) :
    VRCase mo j st t (esL.g.st P) (esF.g.st P) (SIsJ j esL) := by
  by_cases ht_star : t = mo.tStar
  · have hP_tstar : P = PRt := ht_star ▸ hP_recv
    obtain ⟨hsJ, h1, h2⟩ := hs.hvR_target_ge (by rw [← hP_tstar, ← ht_star]; exact ht_le_cur)
    exact Or.inr (Or.inr ⟨ht_star, hsJ, ht_star ▸ hP_tstar ▸ h1, ht_star ▸ hP_tstar ▸ h2⟩)
  · rcases hs.hvR_other P t (fun h => ht_star (congrArg Prod.snd h)) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

private theorem inTransit_find_eq {j : ℕ} {k_fs : K} {P : Party} {c : Header T × E}
    {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st)
    (ht_star : c.1.1 = mo.tStar) (hPother_s : P.other = Party.senderOf c.1.1) (hsJ : SIsJ j esL) :
    st.inTransit.find? (fun r' => r'.ad == c.1 && r'.ct == c.2) =
      (esL.g.inTransit P.other c).map fun r => ⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩ := by
  rw [hs.hsenderJ_trans hsJ, find?_map_filter esL.g.trans P.other mo.tStar c ht_star
      (fun r' hr' => ⟨(hs.htrans_wf r' hr').1, fun he => by rw [(hs.htrans_wf r' hr').2.1, he, ← ht_star, hPother_s]⟩)]
  rfl

private theorem leComp_startRecv_bind {j : ℕ} {k_fs : K} (P : Party) (t : ℕ) (Tc : T)
    {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st)
    (hP_recv : P = Party.receiverOf t) (heq : t = (esL.g.st P).tcur + 1)
    {α : Type} {fL : Option (Option (Γ × Sig × (RS × Option ℕ))) × LS → ProbComp (α × ESL)}
    {fF : (Option (Option (Γ × Sig × Option RS)) × FSS) × FSG → ProbComp ((α × ESF) × FSG)}
    (hnone : ∀ hL hF, LeComp (SRFS j k_fs) (fL (none, hL)) (fF ((none, hF), st)))
    (hsnone : ∀ hL hF, SLFS j k_fs { esL with h := hL } { esF with h := hF } st →
      LeComp (SRFS j k_fs) (fL (some none, hL)) (fF ((some none, hF), st)))
    (hsome : ∀ hL hF σ' kL kF idx? (ext : Bool),
      let s₁L : VPL :=
        { esL.g.st P with
          tcur := t, γ := (cka.receive (esL.g.st P).γ Tc).1, root := σ',
          vR := update (esL.g.st P).vR t (some (fs.initReceiver kL, idx?)) }
      let s₁F : VPF :=
        { esF.g.st P with
          tcur := t, γ := (cka.receive (esL.g.st P).γ Tc).1, root := σ',
          vR := update (esF.g.st P).vR t (some (if ext then none else some (fs.initReceiver kF))) }
      hL.cache = esL.h.cache →
      ((∃ σc, esL.h.cache t = some (Tc, σc, kL, idx?) ∧ σ' = σc ∧ hL.sessions = esL.h.sessions) ∨
       (t = mo.tStar ∧ ¬(mo.tL.isSome = true ∧ mo.tStar = mo.tH) ∧
        (∀ Tc' σc k idx?, esL.h.cache t = some (Tc', σc, k, idx?) → Tc' ≠ Tc) ∧
        ∃ idx, idx? = some idx ∧ (esL.h.sessions = [] → idx = 0))) →
      SLFS j k_fs { esL with h := hL } { esF with h := hF } st →
      VPAcc P t { esL with h := hL } { esF with h := hF } s₁L s₁F →
      (∀ t', t' ≠ t → s₁L.vR t' = (esL.g.st P).vR t' ∧ s₁F.vR t' = (esF.g.st P).vR t') →
      VRCase mo j st t s₁L s₁F (idx? = some j) →
      LeComp (SRFS j k_fs)
        (fL (some (some ((cka.receive (esL.g.st P).γ Tc).1, σ', (fs.initReceiver kL, idx?))), hL))
        (fF ((some (some ((cka.receive (esL.g.st P).γ Tc).1, σ', if ext then none else some (fs.initReceiver kF))), hF), st))) :
    LeComp (SRFS j k_fs)
      (SimL (((HkLF j k_fs).startRecv esL.g P t (esL.g.st P).γ (esL.g.st P).root Tc).run esL.h) >>= fL)
      ((SimF (((HkFS j).startRecv esF.g P t (esL.g.st P).γ (esL.g.st P).root Tc).run esF.h)).run st >>= fF) := by
  refine LeComp.bind (leComp_startRecv cka prng fs Δcka mo j k_fs esL.g esF.g P t
    (esL.g.st P).γ (esL.g.st P).root Tc hs.hbs st) ?_
  rintro ⟨rL1, hL⟩ ⟨⟨rF1, hF⟩, st'⟩ ⟨hr_st, hr_cL, _, hr_tr, hr_cnt, hr_sc, hr_ex, hr_bs, hcases⟩
  dsimp only at hr_st; subst hr_st
  rcases hcases with ⟨hLn, hFn⟩ | ⟨hLsn, hFsn, hr_sess⟩ |
    ⟨σ', kL, kF, idx?, ext, hLs, hFs, hext, h_eq_j, h_ne_j, _, h_origin⟩
  · dsimp only at hLn hFn; subst hLn hFn; exact hnone hL hF
  · dsimp only at hLsn hFsn; subst hLsn hFsn
    exact hsnone hL hF (syncLFS_with_book fs Δcka qep mo j k_fs hs hL hF hr_bs hr_cL (fun _ _ => hr_sess) hr_ex hr_cnt hr_tr hr_sc)
  · dsimp only at hLs hFs; subst hLs hFs
    refine hsome hL hF σ' kL kF idx? ext hr_cL h_origin
      (syncLFS_with_book fs Δcka qep mo j k_fs hs hL hF hr_bs hr_cL
        (fun h1 h2 => by rcases h_origin with ⟨_, _, _, hsess⟩ | ⟨_, hnot, _, _⟩ <;> [exact hsess; exact absurd ⟨h1, h2⟩ hnot])
        hr_ex hr_cnt hr_tr hr_sc)
      ⟨hs.hidL P, hs.hidF P, rfl, rfl, rfl, rfl, by dsimp only; omega, by dsimp only; have := hs.htcur P; omega, rfl, rfl⟩
      (fun t' ht' => by dsimp only; exact ⟨update_of_ne ht' _ _, update_of_ne ht' _ _⟩) ?_
    dsimp only
    by_cases hj : idx? = some j
    · obtain ⟨hkL, ht_star⟩ := h_eq_j hj
      have hlt : (esL.g.st (PRt)).tcur < mo.tStar := by rw [← ht_star, ← hP_recv]; omega
      exact Or.inr (Or.inr ⟨ht_star, hj, by dsimp only; rw [update_self, hj, hkL, (hs.hvR_target_lt hlt).2.2],
        by dsimp only; rw [update_self, hext, hj, beq_self_eq_true]; rfl⟩)
    · exact Or.inr (Or.inl ⟨fs.initReceiver kL, idx?, by dsimp only; rw [update_self],
        by dsimp only; rw [update_self, hext, beq_eq_false_iff_ne.mpr hj, h_ne_j hj]; rfl, hj⟩)

private theorem leComp_deliverTail {j : ℕ} {k_fs : K} (hauth : mo.auth = true)
    (P : Party) (c : Header T × E) (r : Record M (Header T × E)) {esL : ESL} {esF : ESF}
    {st : FSG} (hs : SLFS j k_fs esL esF st) (hin : esL.g.inTransit P.other c = some r)
    (ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1) {s₁L : VPL} {s₁F : VPF}
    (hvp : VPAcc P c.1.1 esL esF s₁L s₁F)
    (hvR_other' : ∀ t', t' ≠ c.1.1 → s₁L.vR t' = (esL.g.st P).vR t' ∧ s₁F.vR t' = (esF.g.st P).vR t')
    (hvR_c : VRCase mo j st c.1.1 s₁L s₁F (SIsJ j esL)) :
    LeComp (SRFS j k_fs)
      (SimL (deliverTail fs mo (HkLF j k_fs) P c r s₁L esL))
      ((SimF (deliverTail fs mo (HkFS j) P c r s₁F esF)).run st) := by
  obtain ⟨_, _, hpos_eq, hPother_s, hP_recv, hsends_f⟩ := inTransit_some_props fs Δcka qep mo hs P c r hin
  have hdelWin : (mo.cfg (M := M)).deliverWin = false := by simp [Mode.cfg, hauth, Config.auth]
  have hvRL_upd := hvR_upd_eq (fun t' ht' => (hvR_other' t' ht').1)
  have hvRF_upd := hvR_upd_eq (fun t' ht' => (hvR_other' t' ht').2)
  rcases hvR_c with ⟨hnoneL, hnoneF⟩ | ⟨rs, idx?, hsomeL, hsomeF, hidx_ne⟩ | ⟨ht_star, hsJ, hsomeL, hsomeF⟩
  · srun [deliverTail, vRecvTail, run_liftH, hnoneL, hnoneF, hdelWin, Bool.false_and]
    exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  · dsimp only [deliverTail, vRecvTail, hooksLocalFixed, hooksFS]
    simp only [StateT.run_bind, StateT.run_pure, pure_bind, run_liftH, hsomeL, hsomeF, hdelWin, Bool.false_and]
    cases hrcv : fs.receive rs c.1 c.2 with
    | none => srun [hrcv, Option.map_none]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    | some val =>
      rcases val with ⟨rs', i', m'⟩
      srun [commitE, hooksLocalFixed, hooksFS, hrcv, Option.map_some, run_liftH, accept_update_self,
        Bool.false_and, hs.hchall, hs.hchallF, List.contains_nil]
      by_cases ht_star : c.1.1 = mo.tStar
      · exact LeComp.pure (Or.inl (lhsDead_accept_wrong fs Δcka qep mo hs hP_recv ht_star hvp.idL hvp.tcurL hidx_ne r.pos))
      · refine LeComp.pure (Or.inr (Or.inr ⟨rfl, ?_⟩)); rw [hpos_eq]
        exact syncLFS_accept_local fs Δcka qep mo j k_fs P c.1.1 r.pos.idx rs' idx? hs hsends_f ht_le ht_star hidx_ne
          { s₁L with vR := update s₁L.vR c.1.1 (some (rs', idx?)) }
          { s₁F with vR := update s₁F.vR c.1.1 (some (some rs')) }
          hvp.idL hvp.idF hvp.γ hvp.root hvp.TcurL hvp.TcurF hvp.tcurL hvp.tcurF hvp.vSL hvp.vSF (hvRL_upd _) (hvRF_upd _)
  · have hfind_tr : st.inTransit.find? (fun r' => r'.ad == c.1 && r'.ct == c.2) = some ⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩ := by
      rw [inTransit_find_eq fs Δcka qep mo hs ht_star hPother_s hsJ, hin]; rfl
    have hmatched : esF.h.fsTrans.find? (fun x => x.2 == c) = some (r.pos.idx, r.ct.1, r.ct.2) := by
      rw [hs.hfsTrans, find?_map_eq, hfind_tr, Option.map_some]
    srun [deliverTail, vRecvTail, commitE, hooksLocalFixed, hooksFS, run_liftH, hsomeL, hsomeF, hs.hextF, hmatched,
      Option.isSome_some, hdelWin, Bool.false_and, simulateQ_implFS_deliverQuery,
      fs_deliver_of_ended_false fs st c ⟨r.pos.idx, r.ct.1, r.msg, r.ct.2⟩ hs.hendedFS hs.hchallFS hfind_tr]
    cases hrcv : fs.receive st.receiverState c.1 c.2 with
    | none =>
      srun [hrcv]
      by_cases hwin' : (st.win || (!st.isCompromised r.pos.idx && decide (r.pos.idx ≤ st.receiverIdx + fs.maxSkip + 1))) = true
      · exact LeComp.pure (Or.inr (Or.inl hwin'))
      · rw [Bool.not_eq_true] at hwin'
        have hst_eq : { st with win := st.win || (!st.isCompromised r.pos.idx && decide (r.pos.idx ≤ st.receiverIdx + fs.maxSkip + 1)) } = st := by
          have hwin0 := hs.hwinFS; cases st; dsimp only at hwin' hwin0 ⊢; congr; exact hwin'.trans hwin0.symm
        rw [hst_eq]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    | some val =>
      rcases val with ⟨rs', i', m'⟩
      srun [hrcv, Option.map_some, Option.getD_some, run_liftH, accept_update_self, hs.hchall, hs.hchallF, List.contains_nil]
      by_cases hwin' : (st.win || ((!st.isCompromised r.pos.idx && decide (r.pos.idx ≤ st.receiverIdx + fs.maxSkip + 1)) && (i' != r.pos.idx || m' != r.msg))) = true
      · exact LeComp.pure (Or.inr (Or.inl (by simp [FSAEAD.State.removeFromTransit, hwin'])))
      · rw [Bool.not_eq_true] at hwin'; refine LeComp.pure (Or.inr (Or.inr ⟨rfl, ?_⟩))
        rw [hpos_eq, ht_star, hwin']
        exact syncLFS_accept_ext fs Δcka qep mo P r.pos.idx i' rs' hs (ht_star ▸ hP_recv) hsJ
          ⟨hvp.idL, hvp.idF, hvp.γ, hvp.root, hvp.TcurL, hvp.TcurF, ht_star ▸ hvp.tcurL, ht_star ▸ hvp.tcurF, hvp.vSL, hvp.vSF⟩
          (ht_star ▸ hvRL_upd _) (ht_star ▸ hvRF_upd _)

theorem leComp_deliverE (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (q : Party × (Header T × E)) {esL : ESL} {esF : ESF}
    {st : FSG} (hs : SLFS j k_fs esL esF st) :
    LeComp (SRFS j k_fs)
      (SimL ((deliverE (HkLF j k_fs) fs.maxSkip mo.cfg q).run esL))
      ((SimF ((deliverE (HkFS j) fs.maxSkip mo.cfg q).run esF)).run st) := by
  rcases q with ⟨P, c⟩
  unfold deliverE; srun [hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, Bool.or_self]
  have hin_eq : esF.g.inTransit P.other c = esL.g.inTransit P.other c := by simp only [GameState.inTransit, hs.htrans]
  rw [hin_eq]
  cases hin : esL.g.inTransit P.other c with
  | none => srun; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  | some r =>
    obtain ⟨hmem, hct, _, _, hP_recv, hsends_f⟩ := inTransit_some_props fs Δcka qep mo hs P c r hin
    have hdelWin : (mo.cfg (M := M)).deliverWin = false := by simp [Mode.cfg, hauth, Config.auth]
    have hcondL_eq : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) =
        decide ((esL.g.st P).tcur + 1 < c.1.1) := by rw [hs.hidL P, hsends_f, Bool.false_or]
    have hcondF_eq : ((esF.g.st P).id.sendsIn c.1.1 || decide ((esF.g.st P).tcur + 1 < c.1.1)) =
        decide ((esL.g.st P).tcur + 1 < c.1.1) := by rw [hs.hidF P, ← hs.htcur P, hsends_f, Bool.false_or]
    by_cases hgt : (esL.g.st P).tcur + 1 < c.1.1
    · have hvL : vRecv (HkLF j k_fs) esL.g P (esL.g.st P) c (some r) = pure (some none) := by simp [vRecv, hcondL_eq, hgt]
      have hvF : vRecv (HkFS j) esF.g P (esF.g.st P) c (some r) = pure (some none) := by simp [vRecv, hcondF_eq, hgt]
      srun [hvL, hvF, run_liftH, hdelWin, Bool.false_and]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    · have ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1 := Nat.le_of_not_lt hgt
      have hcondL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = false := by
        rw [hcondL_eq, decide_eq_false_iff_not]; exact hgt
      have hcondF : ((esF.g.st P).id.sendsIn c.1.1 || decide ((esF.g.st P).tcur + 1 < c.1.1)) = false := by
        rw [hcondF_eq, decide_eq_false_iff_not]; exact hgt
      by_cases heq : c.1.1 = (esL.g.st P).tcur + 1
      · have heqF : c.1.1 = (esF.g.st P).tcur + 1 := by rw [← hs.htcur P]; exact heq
        obtain ⟨hepoch_r, _, _, hcache_r, _⟩ := hs.htrans_wf r hmem
        have hepoch_c : r.pos.epoch = c.1.1 := by rw [hepoch_r, hct]
        obtain ⟨Tc, σc, k_c, idx_c, hcache_c, hct1⟩ := hcache_r (by omega)
        have hTn : c.1.2 = some Tc := by rw [show c.1 = (r.pos.epoch, some Tc) by rw [← hct, hct1]]
        have hvRecvL := vRecv_eq_bind_vRecvTail_of_eq (HkLF j k_fs) esL.g P (esL.g.st P) c (some r) Tc hcondL heq hTn
        have hvRecvF := vRecv_eq_bind_vRecvTail_of_eq (HkFS j) esF.g P (esF.g.st P) c (some r) Tc hcondF heqF hTn
        srun [hvRecvL, hvRecvF, run_liftH]; rw [← hs.hγ P, ← hs.hroot P]
        refine leComp_startRecv_bind cka prng fs Δcka qep mo P c.1.1 Tc hs hP_recv heq
          (fun _ _ => by srun [abortE]; exact LeComp.pure (Or.inl (lhsDead_of_abort Δcka mo j _)))
          (fun _ _ hs₁ => by srun [hdelWin, Bool.false_and]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs₁⟩)))
          (fun hL _ σ' kL _ idx? _ hr_cL h_origin hs₁ hvp hvRo hvR_raw => by
            obtain ⟨σc', hcache_c', _, _⟩ : ∃ σc', esL.h.cache c.1.1 = some (Tc, σc', kL, idx?) ∧ σ' = σc' ∧ hL.sessions = esL.h.sessions := by
              rcases h_origin with h1 | ⟨_, _, hno_c, _⟩; · exact h1
              · exact absurd rfl (hno_c Tc σc k_c idx_c (hepoch_c ▸ hcache_c))
            have htail := leComp_deliverTail cka prng fs Δcka qep mo hauth P c r hs₁ hin ht_le hvp hvRo
              (VRCase.imp mo hvR_raw fun ht_s hj => Or.inr ⟨Tc, σc', kL, by dsimp only; rw [hr_cL, ← ht_s, ← hj]; exact hcache_c'⟩)
            srunh htail [deliverTail]; exact htail)
      · have heqF : c.1.1 ≠ (esF.g.st P).tcur + 1 := by rw [← hs.htcur P]; exact heq
        have hvRecvL := vRecv_eq_vRecvTail_of_ne (HkLF j k_fs) esL.g P (esL.g.st P) c (some r) hcondL heq
        have hvRecvF := vRecv_eq_vRecvTail_of_ne (HkFS j) esF.g P (esF.g.st P) c (some r) hcondF heqF
        have htail := leComp_deliverTail cka prng fs Δcka qep mo hauth P c r hs hin ht_le
          ⟨hs.hidL P, hs.hidF P, hs.hγ P, hs.hroot P, rfl, rfl, by omega, by have := hs.htcur P; omega, rfl, rfl⟩
          (fun _ _ => ⟨rfl, rfl⟩) (hvR_c_existing fs Δcka qep mo hs hP_recv (by omega))
        srunh htail [deliverTail, hvRecvL, hvRecvF]; exact htail

@[expose] def injectTail {tspec : OracleSpec.{0, 0} ι} {Γv Sv SSv RSv HS : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (P : Party) (c : Header T × E) (s₁ : VP Γv T Sv SSv RSv)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    TComp tspec (Option (RecvResult M) × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :=
  (do
    let s := es.g
    match ← liftH (vRecvTail hk s P s₁ c none) with
    | none =>
      abortE
      return none
    | some none => return some RecvResult.rejected
    | some (some (st', t', i', m')) =>
      if qep + 1 < t' then return some RecvResult.rejected
      let pos : Pos := ⟨P.other, t', i'⟩
      if s.trivial (2 + Δcka) pos then
        match ← commitE hk s P (s.st P) st' pos with
        | none => return none
        | some s₂ =>
          modify fun (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
            { es with g := s₂ }
          return some (RecvResult.accepted t' i' (some m'))
      else
        if (mo.cfg (M := M)).injectFull t' then
          modify fun (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) =>
            { es with g := { es.g with win := true } }
        return some RecvResult.rejected).run es

omit [SampleableType KR] [SampleableType KC] in
theorem leComp_injectTail (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (P : Party) (c : Header T × E) {esL : ESL} {esF : ESF} {st : FSG}
    (hs : SLFS j k_fs esL esF st) (hin : esL.g.inTransit P.other c = none)
    (hsends_f : P.sendsIn c.1.1 = false) (ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1) (s₁L : VPL)
    (s₁F : VPF) (hidL' : s₁L.id = P) (hidF' : s₁F.id = P)
    (hγ' : s₁L.γ = s₁F.γ) (hroot' : s₁L.root = s₁F.root)
    (hTcurL' : s₁L.curCkaMsg = (esL.g.st P).curCkaMsg) (hTcurF' : s₁F.curCkaMsg = (esF.g.st P).curCkaMsg)
    (htcurL' : s₁L.tcur = max (esL.g.st P).tcur c.1.1)
    (htcurF' : s₁F.tcur = max (esF.g.st P).tcur c.1.1)
    (hvSL' : s₁L.vS = (esL.g.st P).vS) (hvSF' : s₁F.vS = (esF.g.st P).vS)
    (hvR_other' : ∀ t', t' ≠ c.1.1 →
      s₁L.vR t' = (esL.g.st P).vR t' ∧ s₁F.vR t' = (esF.g.st P).vR t')
    (hvR_c :
      (s₁L.vR c.1.1 = none ∧ s₁F.vR c.1.1 = none) ∨
      (∃ rs idx?, s₁L.vR c.1.1 = some (rs, idx?) ∧ s₁F.vR c.1.1 = some (some rs) ∧ idx? ≠ some j) ∨
      (c.1.1 = mo.tStar ∧
        s₁L.vR c.1.1 = some (st.receiverState, some j) ∧ s₁F.vR c.1.1 = some none)) :
    LeComp (SRFS j k_fs)
      (SimL
        (injectTail Δcka qep mo (HkLF j k_fs) P c s₁L esL))
      ((SimF
        (injectTail Δcka qep mo (HkFS j) P c s₁F esF)).run st) := by
  have hP_recv : P = Party.receiverOf c.1.1 := party_eq_receiverOf_of_sendsIn_false P c.1.1 hsends_f
  have hPother_s : P.other = Party.senderOf c.1.1 := by
    rw [hP_recv]; unfold Party.receiverOf; cases Party.senderOf c.1.1 <;> rfl
  have hvRL_upd := hvR_upd_eq (fun t' ht' => (hvR_other' t' ht').1)
  have hvRF_upd := hvR_upd_eq (fun t' ht' => (hvR_other' t' ht').2)
  rcases hvR_c with ⟨hnoneL, hnoneF⟩ | ⟨rs, idx?, hsomeL, hsomeF, hidx_ne⟩ | ⟨ht_star, hsomeL, hsomeF⟩
  · srun [injectTail, vRecvTail, run_liftH, hnoneL, hnoneF]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  · dsimp only [injectTail, vRecvTail, hooksLocalFixed, hooksFS]
    simp only [StateT.run_bind, StateT.run_pure, pure_bind, run_liftH, hsomeL, hsomeF]
    cases hrcv : fs.receive rs c.1 c.2 with
    | none => srun [hrcv, Option.map_none]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    | some val =>
      rcases val with ⟨rs', i', m'⟩
      have hs_book := syncLFS_with_book fs Δcka qep mo j k_fs hs { esL.h with lastIdx := idx? } esF.h hs.hbs rfl (fun _ _ => rfl) rfl rfl rfl rfl
      by_cases hqep : qep + 1 < c.1.1
      · srun [hrcv, Option.map_some, hqep]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs_book⟩))
      · have htriv_eq : esF.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ := by
          unfold GameState.trivial; rw [← hs.hcomp, ← hs.htrans, ← hs.htL]
        by_cases htriv : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true
        · srun [commitE, hooksLocalFixed, hooksFS, hrcv, Option.map_some, run_liftH, accept_update_self, hqep, htriv_eq, htriv]
          by_cases ht_star : c.1.1 = mo.tStar
          · exact LeComp.pure (Or.inl (lhsDead_accept_wrong fs Δcka qep mo hs hP_recv ht_star hidL' htcurL' hidx_ne _))
          · exact LeComp.pure (Or.inr (Or.inr ⟨rfl,
              syncLFS_accept_local fs Δcka qep mo j k_fs P c.1.1 i' rs' idx? hs hsends_f ht_le ht_star hidx_ne
                { s₁L with vR := update s₁L.vR c.1.1 (some (rs', idx?)) }
                { s₁F with vR := update s₁F.vR c.1.1 (some (some rs')) }
                hidL' hidF' hγ' hroot' hTcurL' hTcurF' htcurL' htcurF' hvSL' hvSF' (hvRL_upd _) (hvRF_upd _)⟩))
        · have htrivL_f : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = false := Bool.eq_false_iff.mpr htriv
          by_cases hinjFull : (mo.cfg (M := M)).injectFull c.1.1 = true
          · srun [hrcv, Option.map_some, hqep, htriv_eq, htrivL_f, hinjFull]
            exact LeComp.pure (Or.inl (LHSDead.of_win_ne Δcka mo j rfl hidx_ne))
          · srun [hrcv, Option.map_some, hqep, htriv_eq, htrivL_f, Bool.eq_false_iff.mpr hinjFull]
            exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs_book⟩))
  · have hfind_tr : st.inTransit.find? (fun r' => r'.ad == c.1 && r'.ct == c.2) = none := by
      by_cases hsJ : SIsJ j esL
      · rw [inTransit_find_eq fs Δcka qep mo hs ht_star hPother_s hsJ, hin]; rfl
      · rw [(hs.hnot_senderJ hsJ).2.2.2]; rfl
    have hany_tr : st.inTransit.any (fun r' => r'.ad == c.1 && r'.ct == c.2) = false :=
      Bool.eq_false_iff.mpr fun hany => let ⟨x, hx, hpx⟩ := List.any_eq_true.mp hany; List.find?_eq_none.mp hfind_tr x hx hpx
    have hmatched : esF.h.fsTrans.find? (fun x => x.2 == c) = none := by rw [hs.hfsTrans, find?_map_eq, hfind_tr, Option.map_none]
    srun [injectTail, vRecvTail, commitE, hooksLocalFixed, hooksFS, run_liftH, hsomeL, hsomeF, hs.hextF, hmatched,
      Option.isSome_none, simulateQ_implFS_injectQuery, fs_inject_of_ended_false fs st c hs.hendedFS hany_tr]
    cases hrcv : fs.receive st.receiverState c.1 c.2 with
    | none => srun [hrcv]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
    | some val =>
      rcases val with ⟨rs', i', m'⟩
      srun [hrcv, Option.map_none, Option.getD_none, run_liftH, accept_update_self]
      by_cases hcomp_i : st.isCompromised i' = true
      · have hwin_f : (st.win || !st.isCompromised i') = false := by rw [hs.hwinFS, hcomp_i]; rfl
        have ⟨corrAt, hcorr_at, hcorr_lt⟩ : ∃ corrAt, st.senderCorruptedAt = some corrAt ∧ corrAt < i' := by
          unfold FSAEAD.State.isCompromised at hcomp_i
          cases hsc : st.senderCorruptedAt with
          | none => simp [hsc] at hcomp_i
          | some corrAt => simp only [hsc, decide_eq_true_eq] at hcomp_i; exact ⟨corrAt, rfl, hcomp_i⟩
        obtain ⟨hsJ, hqep_le, hheal, hcomp_mem⟩ := hs.hcorr_sync corrAt hcorr_at
        have hqep_f : ¬ (qep + 1 < c.1.1) := by omega
        have htrivL : esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true := by
          unfold GameState.trivial
          by_cases hany_tr' : esL.g.trans.any (fun r => r.pos == ⟨P.other, c.1.1, i'⟩) = true
          · obtain ⟨r_tr, hr_tr, hpos_tr⟩ := List.any_eq_true.mp hany_tr'; rw [beq_iff_eq] at hpos_tr
            have hmem_comp : (⟨P.other, c.1.1, i'⟩ : Pos) ∈ esL.g.comp :=
              hpos_tr ▸ hcomp_mem r_tr hr_tr (by rw [hpos_tr, ht_star]) (by rw [hpos_tr]; exact hcorr_lt)
            rw [List.contains_iff_mem.mpr hmem_comp, Bool.true_or]
          · rw [Bool.eq_false_iff.mpr hany_tr', ht_star, hheal]; cases esL.g.comp.contains ⟨P.other, mo.tStar, i'⟩ <;> rfl
        have htrivF : esF.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true := by
          unfold GameState.trivial; rw [← hs.hcomp, ← hs.htrans, ← hs.htL]; exact htrivL
        srun [hqep_f, htrivL, htrivF, run_liftH, accept_update_self]
        refine LeComp.pure (Or.inr (Or.inr ⟨rfl, ?_⟩)); rw [ht_star, hwin_f]
        exact syncLFS_accept_ext fs Δcka qep mo P i' i' rs' hs (ht_star ▸ hP_recv) hsJ
          ⟨hidL', hidF', hγ', hroot', hTcurL', hTcurF', ht_star ▸ htcurL', ht_star ▸ htcurF', hvSL', hvSF'⟩
          (ht_star ▸ hvRL_upd _) (ht_star ▸ hvRF_upd _)
      · have hwin_t : (st.win || !st.isCompromised i') = true := by rw [Bool.eq_false_iff.mpr hcomp_i]; simp
        have htriv_eq : esF.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = esL.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ := by
          unfold GameState.trivial; rw [← hs.hcomp, ← hs.htrans, ← hs.htL]
        rw [htriv_eq]
        all_goals (try split) <;> (try split) <;> (try split) <;>
          (srun [run_liftH, accept_update_self]
           exact LeComp.pure (Or.inr (Or.inl (by simp [FSAEAD.State.removeFromTransit, hwin_t]))))

private theorem leComp_injectE (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (q : Party × (Header T × E)) {esL : ESL} {esF : ESF}
    {st : FSG} (hs : SLFS j k_fs esL esF st) :
    LeComp (SRFS j k_fs)
      (SimL ((injectE (HkLF j k_fs) (2 + Δcka) qep mo.cfg q).run esL))
      ((SimF ((injectE (HkFS j) (2 + Δcka) qep mo.cfg q).run esF)).run st) := by
  rcases q with ⟨P, c⟩
  unfold injectE; srun [hs.habortL, hs.habortF, hs.hwinL, hs.hwinF, Bool.false_or]
  have hin_eq : esF.g.inTransit P.other c = esL.g.inTransit P.other c := by simp only [GameState.inTransit, hs.htrans]
  have hsafe_eq : esF.g.safeInj (2 + Δcka) = esL.g.safeInj (2 + Δcka) := by simp only [GameState.safeInj, hs.htL, hs.hepoch]
  rw [hin_eq, hsafe_eq]
  cases hin : esL.g.inTransit P.other c with
  | some _ => srun [Option.isSome_some, Bool.true_or]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  | none =>
    simp only [Option.isSome_none, Bool.false_or]
    by_cases hsafe : esL.g.safeInj (2 + Δcka) = true
    · simp only [hsafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcond_eq : ((esF.g.st P).id.sendsIn c.1.1 || decide ((esF.g.st P).tcur + 1 < c.1.1)) =
            ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) := by
        rw [hs.hidF P, hs.hidL P, ← hs.htcur P]
      by_cases hcondL : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = true
      · dsimp only [vRecv]; srun [hcond_eq, hcondL, run_liftH]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
      · have hcondL_f : ((esL.g.st P).id.sendsIn c.1.1 || decide ((esL.g.st P).tcur + 1 < c.1.1)) = false := Bool.eq_false_iff.mpr hcondL
        have hcondF_f : ((esF.g.st P).id.sendsIn c.1.1 || decide ((esF.g.st P).tcur + 1 < c.1.1)) = false := hcond_eq.trans hcondL_f
        have hboth := Bool.or_eq_false_iff.mp hcondL_f
        have hsends_f : P.sendsIn c.1.1 = false := hs.hidL P ▸ hboth.1
        have ht_le : c.1.1 ≤ (esL.g.st P).tcur + 1 := by have := decide_eq_false_iff_not.mp hboth.2; omega
        have hP_recv : P = Party.receiverOf c.1.1 := party_eq_receiverOf_of_sendsIn_false P c.1.1 hsends_f
        by_cases heq : c.1.1 = (esL.g.st P).tcur + 1
        · have heqF : c.1.1 = (esF.g.st P).tcur + 1 := by rw [← hs.htcur P]; exact heq
          cases hTn : c.1.2 with
          | none =>
            have hvL : vRecv (HkLF j k_fs) esL.g P (esL.g.st P) c none = pure (some none) := by simp [vRecv, hcondL_f, heq, hTn]
            have hvF : vRecv (HkFS j) esF.g P (esF.g.st P) c none = pure (some none) := by simp [vRecv, hcondF_f, heqF, hTn]
            srun [hvL, hvF, run_liftH]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
          | some Tc =>
            have hvRecvL := vRecv_eq_bind_vRecvTail_of_eq (HkLF j k_fs) esL.g P (esL.g.st P) c none Tc hcondL_f heq hTn
            have hvRecvF := vRecv_eq_bind_vRecvTail_of_eq (HkFS j) esF.g P (esF.g.st P) c none Tc hcondF_f heqF hTn
            srun [hvRecvL, hvRecvF, run_liftH]; rw [← hs.hγ P, ← hs.hroot P]
            refine leComp_startRecv_bind cka prng fs Δcka qep mo P c.1.1 Tc hs hP_recv heq
              (fun _ _ => by srun [abortE]; exact LeComp.pure (Or.inl (lhsDead_of_abort Δcka mo j _)))
              (fun _ _ hs₁ => by srun; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs₁⟩)))
              (fun _ _ _ _ _ _ _ _ _ hs₁ hvp hvRo hvR_raw => by
                have htail := leComp_injectTail cka prng fs Δcka qep mo j k_fs hauth P c hs₁ hin hsends_f ht_le
                  _ _ hvp.idL hvp.idF hvp.γ hvp.root hvp.TcurL hvp.TcurF hvp.tcurL hvp.tcurF hvp.vSL hvp.vSF hvRo (VRCase.drop mo hvR_raw)
                srunh htail [injectTail]; exact htail)
        · have heqF : c.1.1 ≠ (esF.g.st P).tcur + 1 := by rw [← hs.htcur P]; exact heq
          have hvRecvL := vRecv_eq_vRecvTail_of_ne (HkLF j k_fs) esL.g P (esL.g.st P) c none hcondL_f heq
          have hvRecvF := vRecv_eq_vRecvTail_of_ne (HkFS j) esF.g P (esF.g.st P) c none hcondF_f heqF
          have htail := leComp_injectTail cka prng fs Δcka qep mo j k_fs hauth P c hs hin hsends_f ht_le
            (esL.g.st P) (esF.g.st P) (hs.hidL P) (hs.hidF P) (hs.hγ P) (hs.hroot P) rfl rfl
            (by omega) (by have := hs.htcur P; omega) rfl rfl (fun _ _ => ⟨rfl, rfl⟩)
            (VRCase.drop mo (hvR_c_existing fs Δcka qep mo hs hP_recv (by omega)))
          srunh htail [injectTail, hvRecvL, hvRecvF]; exact htail
    · srun [Bool.eq_false_iff.mpr hsafe, Bool.not_false]; exact LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))

theorem leComp_stepLFixed_stepF (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true) (q : (SMS).Domain)
    {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st) :
    LeComp (SRFS j k_fs) (StepLF j k_fs q esL) (StepF j q esF st) := by
  rcases q with n | ((((q1 | q2) | q3) | q4) | P)
  · rw [stepLFixed_coinsE, stepF_coinsE]; simp only [map_eq_bind_pure_comp, Function.comp_def]
    exact LeComp.sample_bind (query (spec := unifSpec) n) fun _ _ => LeComp.pure (Or.inr (Or.inr ⟨rfl, hs⟩))
  · exact leComp_transmitE cka prng fs Δcka qep mo j k_fs q1 hs
  · exact leComp_challE cka prng fs Δcka qep mo j k_fs hauth q2 hs
  · exact leComp_deliverE cka prng fs Δcka qep mo j k_fs hauth q3 hs
  · exact leComp_injectE cka prng fs Δcka qep mo j k_fs hauth q4 hs
  · exact leComp_corrE cka prng fs Δcka qep mo j k_fs hauth hvg P hs

theorem runLocAtFixed_le_runF (j : ℕ) (k_fs : K) (hauth : mo.auth = true)
    (hvg : lastLeakGuessAdmissible (2 + Δcka) mo.tL mo.tStar = true) (oa : SMC Bool)
    {esL : ESL} {esF : ESF} {st : FSG} (hs : SLFS j k_fs esL esF st) :
    𝒟[RunLAF j k_fs oa esL] {true} ≤ 𝒟[RunF j oa esF st] {true} := by
  induction oa using OracleComp.inductionOn generalizing esL esF st with
  | pure b' =>
    have hout : (authOut (2 + Δcka) mo.policy esL && (esL.h.lastIdx == some j)) = false := by simp [authOut, hs.hwinL]
    simp only [runLocAtFixed, simulateQ_pure, StateT.run_pure, pure_bind, hout, evalDist_pure]
    simp
  | query_bind q k ih =>
    rw [runLocAtFixed_query_bind, runF_query_bind]
    refine leComp_stepLFixed_stepF cka prng fs Δcka qep mo j k_fs hauth hvg q hs
      (fun rL => RunLAF j k_fs (k rL.1) rL.2) (fun rF => RunF j (k rF.1.1) rF.1.2 rF.2) ?_
    rintro rL rF (hdead | hwin | ⟨heq_ans, hs'⟩)
    · rw [evalDist_runLocAtFixed_eq_zero_of_dead cka prng fs Δcka qep mo hauth j k_fs (k rL.1) rL.2 hdead]; exact zero_le
    · rw [evalDist_runF_eq_one_of_win cka prng fs Δcka qep mo j (k rF.1.1) rF.1.2 rF.2 hwin]; exact prob_le_one
    · rw [heq_ans]; exact ih rF.1.1 hs'

/-! ### Proof of `lemma11` -/

theorem localAuthAtFixed_le_runFS (j : ℕ) (k_fs : K) (b_fs : Bool) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAtFixed cka prng fs lam Δcka qep j k_fs tL t A] {true} ≤
      𝒟[(SimF (runFS cka prng fs lam Δcka qep ⟨true, tL, t⟩ j false A)).run
          (FSAEAD.initState fs k_fs b_fs) >>= fun z => pure z.2.win] {true} := by
  by_cases hvg : lastLeakGuessAdmissible (2 + Δcka) tL t = true
  · unfold localAuthAtFixed runFS engRun; simp only [simulateQ_bind, StateT.run_bind, bind_assoc]
    refine leComp_init cka prng fs lam Δcka qep ⟨true, tL, t⟩ j k_fs b_fs _ _ ?_
    rintro ⟨vsL, hL⟩ ⟨⟨vsF, hF⟩, stF⟩ ⟨vAL, vBL, vAF, vBF, hrL1, hrF1, hrel⟩
    dsimp only at hrL1 hrF1; subst hrL1 hrF1; dsimp only at hrel ⊢
    rcases hrel with hdead | hs
    · rw [evalDist_runLocAtFixed_eq_zero_of_dead cka prng fs Δcka qep ⟨true, tL, t⟩ rfl j k_fs A _ hdead]; exact zero_le
    · refine le_trans (runLocAtFixed_le_runF cka prng fs Δcka qep ⟨true, tL, t⟩ j k_fs rfl hvg A hs) (le_of_eq (congrArg (fun p => 𝒟[p] {true}) ?_))
      srun [runF, map_eq_bind_pure_comp, Function.comp_def]; rfl
  · have hzero : 𝒟[localAuthAtFixed cka prng fs lam Δcka qep j k_fs tL t A] {true} = 0 := by
      unfold localAuthAtFixed
      refine evalDist_bind_eq_zero _ _ fun r _ => ?_
      rcases r with ⟨_ | ⟨vA, vB⟩, h⟩
      · simp
      · exact evalDist_runLocAtFixed_eq_zero_of_not_validGuess cka prng fs Δcka qep ⟨true, tL, t⟩ j k_fs (Bool.eq_false_iff.mpr hvg) A _
    rw [hzero]; exact zero_le

theorem localAuthAt_le_fsWin (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : SchemeAdversary Γ T Sig SS RS M CCoins E) :
    𝒟[localAuthAt cka prng fs lam Δcka qep j tL t A] {true} ≤
      FSAEAD.advantage fs (redFSAuth cka prng fs lam Δcka qep j tL t A) := by
  rw [redFSAuth, advantage_bind_sampleT_bool]
  refine le_trans (localAuthAt_le_localAuthAtFixed cka prng fs lam Δcka qep j tL t A) ?_
  unfold fsWin
  rw [← OracleComp.evalDist_bind_const ($ᵗ Bool)
        (($ᵗ K : ProbComp K) >>= fun k_fs => localAuthAtFixed cka prng fs lam Δcka qep j k_fs tL t A)]
  exact evalDist_bind_mono ($ᵗ Bool) _ _ fun b_fs _ =>
    evalDist_bind_mono ($ᵗ K) _ _ fun k_fs _ => localAuthAtFixed_le_runFS cka prng fs lam Δcka qep j k_fs b_fs tL t A

theorem lemma11_proof (tL : Option ℕ) (t q : ℕ) (A : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hq : MakesAtMostQueries A q) :
    𝒟[PRFPRNG.branch prng true (redPRNGAuth cka prng fs lam Δcka qep tL t A)] {true} ≤
      ∑ j ∈ Finset.range q, FSAEAD.advantage fs (redFSAuth cka prng fs lam Δcka qep j tL t A) := by
  refine le_trans (branch_redPRNGAuth_le_localAuth cka prng fs lam Δcka qep tL t A) ?_
  refine le_trans (localAuth_le_sum_localAuthAt cka prng fs lam Δcka qep tL t q A hq) ?_
  exact Finset.sum_le_sum fun j _ => localAuthAt_le_fsWin cka prng fs lam Δcka qep j tL t A

end HalfB

end CryptoGames.SM.Construction.AuthL11
