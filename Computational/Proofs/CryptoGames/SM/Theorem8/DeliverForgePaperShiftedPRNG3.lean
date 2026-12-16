/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperFS
import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePRNG
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma9
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma10

/-!
# Shifted-Paper Hop 2 (`lemma10_df_shifted_paper` & `lemma10_df_shifted_dir2_paper`)

Synchronization invariant `Sync10ShiftedPaper`, unified step lemmas, and shifted-paper Lemma 10
bounds (`CKA.branch cka 1 (l + 1) true` ≤ `PRFPRNG.branch prng false`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory OracleComp OracleSpec

namespace CryptoGames.SM.Construction.DeliverForge

open CryptoGames.SM CryptoGames.SM.Engine CryptoGames.SM.Construction
open CryptoGames.SM.Construction.AuthL9 CryptoGames.SM.Construction.AuthL10
open CryptoGames.SM.Construction.DeliverForge.AuthL10DF
open CryptoGames.LibsignalSM.Proofs.Refinement
open AuthL10Shifted

namespace AuthL10ShiftedPaper

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

private abbrev clearCompTL {St Msg C : Type} (g : SM.GameState St Msg C) : SM.GameState St Msg C :=
  { g with comp := [], tL := none, leaks := [], corrs := [] }

@[simp] private theorem clearCompTL_accept {St Msg C : Type} [DecidableEq C]
    (g : SM.GameState St Msg C) (P : Party) (st' : St) (pos : SM.Pos) :
    clearCompTL (g.accept P st' pos) = (clearCompTL g).accept P st' pos := by
  simp [clearCompTL, SM.GameState.accept, SM.GameState.delete]

@[simp] private theorem clearCompTL_record {St Msg C : Type}
    (g : SM.GameState St Msg C) (Δ : ℕ) (P : Party) (st' : St) (rcd : SM.Record Msg C) :
    clearCompTL (g.record Δ P st' rcd false) =
      (clearCompTL g).record (2 + 1) P st' rcd false := by
  simp [clearCompTL, SM.GameState.record, SM.GameState.safeCh, SM.healedBy]

@[simp] private theorem clearCompTL_epMgmtNew {St Msg C : Type}
    (g : SM.GameState St Msg C) (Δ : ℕ) (P : Party) (bad : Bool) :
    clearCompTL (epMgmtNew g Δ P bad) = epMgmtNew (clearCompTL g) (2 + 1) P false := by
  dsimp only [epMgmtNew, clearCompTL, SM.GameState.leak]
  split <;> rfl

@[simp] private theorem clearCompTL_afterCorrShifted {St Msg C : Type}
    (l : ℕ) (g : SM.GameState St Msg C) (P : Party) :
    clearCompTL (afterCorrShifted l g P) = clearCompTL g := by
  dsimp only [afterCorrShifted, clearCompTL, SM.GameState.leak]

private abbrev EStateS (Γ T Sig SS RS M E I : Type) :=
  EState (PartyState (Option Γ) T Sig SS RS) M (Header T × E) (CKAStateShifted Γ T I)

private abbrev toBaseCS (esS : EStateS Γ T Sig SS RS M E I) : EStateC Γ T Sig SS RS M E I :=
  { g := clearCompTL esS.g, h := esS.h.base, abort := esS.abort }

private abbrev toBasePS (esP : EStateP Γ T Sig SS RS M E K) : EStateP Γ T Sig SS RS M E K :=
  { g := clearCompTL esP.g, h := esP.h, abort := esP.abort }

private abbrev tStarHook (b_auth : Bool) (t : ℕ) : ℕ := if b_auth then t else 0
private abbrev moHook (b_auth : Bool) (l t : ℕ) : Mode := ⟨b_auth, some (l - 1), t⟩

private def trivHook {St Msg C : Type} (b_auth : Bool) (Δ_off tStar : ℕ)
    (s : SM.GameState St Msg C) (pos : SM.Pos) : Bool :=
  if b_auth then s.trivial (2 + Δ_off) pos
  else
    s.trivial (2 + Δ_off) pos ||
      (pos.epoch != tStar && decide (pos.epoch < min (s.epoch .A) (s.epoch .B)))

@[simp] private theorem eraseSt_trivHook {St₁ St₂ Msg C : Type} [DecidableEq Msg] [DecidableEq C]
    {g₁ : SM.GameState St₁ Msg C} {g₂ : SM.GameState St₂ Msg C}
    (h : AuthL10.eraseSt g₁ = AuthL10.eraseSt g₂) (b_auth : Bool) (Δ_off tStar : ℕ)
    (pos : SM.Pos) :
    trivHook b_auth Δ_off tStar g₁ pos = trivHook b_auth Δ_off tStar g₂ pos := by
  cases b_auth <;> simp [trivHook, AuthL10.eraseSt_trivial h, AuthL10.eraseSt_epoch h]

private theorem trivHook_eq_trivial_of_new_epoch {St Msg C : Type} (b_auth : Bool) (Δ_off tStar : ℕ)
    (s : SM.GameState St Msg C) (P : Party) (i' : ℕ) :
    trivHook b_auth Δ_off tStar s ⟨P.other, s.epoch P + 1, i'⟩ =
      s.trivial (2 + Δ_off) ⟨P.other, s.epoch P + 1, i'⟩ := by
  have hnot : ¬ s.epoch P + 1 < min (s.epoch .A) (s.epoch .B) := by
    have : min (s.epoch .A) (s.epoch .B) ≤ s.epoch P := by cases P <;> simp
    omega
  cases b_auth <;> simp [trivHook, hnot]

private def postRecvInj {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (b_auth : Bool) (Δ_off qep tStar : ℕ) (cfg : SM.Config M)
    (s : SM.GameState (VP Γv T Sv SSv RSv) M (Header T × E)) (P : Party)
    (extraRej : ℕ → Bool)
    (vr : Option (Option (VP Γv T Sv SSv RSv × ℕ × ℕ × M))) :
    EM tspec Γv T Sv SSv RSv M E HS (Option (SM.RecvResult M)) :=
  match vr with
  | none => do abortE; return none
  | some none => return some .rejected
  | some (some (st', t', i', m')) => do
    if qep + 1 < t' || extraRej t' then return some .rejected
    let pos : SM.Pos := ⟨P.other, t', i'⟩
    if trivHook b_auth Δ_off tStar s pos then
      match ← commitE hk s P (s.st P) st' pos with
      | none => return none
      | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
    else
      if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
      return some .rejected

private def injectEG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (b_auth : Bool) (Δ_off qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun ⟨P, c⟩ => do
  let es ← get; let s := es.g
  if es.abort || s.win || (s.inTransit P.other c).isSome || !(s.safeInj (2 + Δ_off)) then
    return none
  let vr ← liftH (vRecv hk s P (s.st P) c none)
  postRecvInj hk b_auth Δ_off qep tStar cfg s P (fun _ => false) vr

private def deliverForgeEG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (b_auth : Bool) (Δ_off qep tStar : ℕ) (cfg : SM.Config M) :
    QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := fun ⟨P, c, c'⟩ => do
  let es ← get; let s := es.g
  if es.abort || s.win then return none
  match s.inTransit P.other c with
  | none => return none
  | some r =>
    if (s.inTransit P.other c').isSome || s.comp.contains r.pos || c.1 != c'.1 then return none
    let vr ← liftH (vRecv hk s P (s.st P) c' none)
    postRecvInj hk b_auth Δ_off qep tStar cfg s P (fun t' => t' != r.pos.epoch) vr

private def implEDFG {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (b_auth : Bool) (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ_off qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy) :
    QueryImpl (unifSpec + DeliverForge.specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
  let i₀ : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS) := coinsE
  let i₁ : QueryImpl (SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
      (EM tspec Γv T Sv SSv RSv M E HS) :=
    HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (transmitE hk (2 + Δ_off) qep π)
      (challE hk (2 + Δ_off) qep cfg π)) (deliverE hk maxSkip cfg))
      (injectEG hk b_auth Δ_off qep tStar cfg)) (corrEShiftedPaper l hk π)
  let i₂ : QueryImpl ((Party × (Header T × E) × (Header T × E)) →ₒ Option (SM.RecvResult M))
      (EM tspec Γv T Sv SSv RSv M E HS) := deliverForgeEG hk b_auth Δ_off qep tStar cfg
  HAdd.hAdd i₀ (HAdd.hAdd i₁ i₂)

private def stepCS (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off : ℕ) (b_auth : Bool) (qep l t : ℕ)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esS : EStateS Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      EStateS Γ T Sig SS RS M E I) × CKA.GameState Γ T) :=
  (simulateQ (cImpl cka 1 (l + 1))
    ((implEDFG b_auth l (hooksCKAShifted cka prng fs l (tStarHook b_auth t))
      Δ_off qep fs.maxSkip t (SM.Config.auth t) ⟨true, some (l - 1), t⟩ q).run esS)).run sc

private def stepPS (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off : ℕ) (b_auth : Bool) (qep l t : ℕ)
    (q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) :
    ProbComp (((SMSpecDF Γ T Sig SS RS M CCoins E).Range q ×
      EStateP Γ T Sig SS RS M E K) × PRFPRNG.GameState Sig I K) :=
  (simulateQ (pImpl prng)
    ((implEDFG b_auth l (hooksPRNG cka prng fs (moHook b_auth l t))
      Δ_off qep fs.maxSkip t (SM.Config.auth t) ⟨true, some (l - 1), t⟩ q).run esP)).run sp

private def runCS (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off : ℕ) (b_auth : Bool) (qep l t : ℕ)
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α)
    (es : EStateS Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T) : ProbComp Bool :=
  ((simulateQ (cImpl cka 1 (l + 1))
    ((simulateQ (implEDFG b_auth l (hooksCKAShifted cka prng fs l (tStarHook b_auth t))
      Δ_off qep fs.maxSkip t (SM.Config.auth t) ⟨true, some (l - 1), t⟩) oa).run es)).run sc) >>=
    fun res => pure (authOut (2 + Δ_off) ⟨true, some (l - 1), t⟩ res.1.2)

private def runPS (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off : ℕ) (b_auth : Bool) (qep l t : ℕ)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) : ProbComp Bool := do
  let r ← (simulateQ (pImpl prng)
    ((simulateQ (implEDFG b_auth l (hooksPRNG cka prng fs (moHook b_auth l t))
      Δ_off qep fs.maxSkip t (SM.Config.auth t) ⟨true, some (l - 1), t⟩) oa).run esP)).run sp
  pure (authOut (2 + Δ_off) ⟨true, some (l - 1), t⟩ r.1.2)

private theorem abort_simulateQ {Γv Sv SSv RSv HS : Type} {ι : Type}
    {tspec : OracleSpec.{0, 0} ι} {S : Type}
    (b_auth : Bool) (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ_off qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy)
    (tImpl : QueryImpl tspec (StateT S ProbComp))
    {α : Type} (oa : AdversaryCompDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E) α) :
    ∀ {es es' : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS} {sc sc' : S} {a : α},
      es.abort = true →
      ((a, es'), sc') ∈ support ((simulateQ
        ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT S ProbComp) + tImpl)
        ((simulateQ (implEDFG b_auth l hk Δ_off qep maxSkip tStar cfg π)
          oa).run es)).run sc) →
      es'.abort = true := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro es es' sc sc' a' hab hmem
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.ext_iff] at hmem
    rw [hmem.1.2]; exact hab
  | query_bind q k ih =>
    intro es es' sc sc' a' hab hmem
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, MonadAttach.mem_support_bind] at hmem
    rcases hmem with ⟨⟨⟨u, es₁⟩, sc₁⟩, h₁, h₂⟩
    rcases q with n | (((((⟨P, m, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · dsimp only [implEDFG, coinsE, HAdd.hAdd, Add.add, QueryImpl.add] at h₁
      simp only [StateT.run_lift, simulateQ_bind, QueryImpl.liftTarget,
        simulateQ_pure, StateT.run_bind, StateT.run_pure, MonadAttach.mem_support_bind,
        support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h₁
      rcases h₁ with ⟨_, _, ⟨_, rfl⟩, rfl⟩
      exact ih u hab h₂
    all_goals
      dsimp only [implEDFG, transmitE, challE, deliverE, injectEG,
        corrEShiftedPaper, deliverForgeEG, HAdd.hAdd, Add.add, QueryImpl.add] at h₁
      simp only [hab, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.ext_iff] at h₁
      rw [← h₁.1.2] at hab
      exact ih u hab h₂

private theorem runCS_abort_le (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off : ℕ) (b_auth : Bool) (qep l t : ℕ)
    (oa : SMCompDF Γ T Sig SS RS M CCoins E Bool)
    {esS : EStateS Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T}
    (hab : esS.abort = true) (rhs : ℝ≥0∞) :
    𝒟[runCS cka prng fs Δ_off b_auth qep l t oa esS sc] {true} ≤ rhs := by
  have hEq : 𝒟[runCS cka prng fs Δ_off b_auth qep l t oa esS sc] =
      𝒟[(pure false : ProbComp Bool)] := by
    apply evalDist_bind_eq_pure_false
    rintro ⟨⟨a, es'⟩, sc'⟩ hmem
    have hab' := abort_simulateQ b_auth l
      (hooksCKAShifted cka prng fs l (tStarHook b_auth t))
      Δ_off qep fs.maxSkip t (SM.Config.auth t) ⟨true, some (l - 1), t⟩
      (CKA.oracleImpl cka 1 (l + 1)) oa hab hmem
    simp [authOut, hab']
  rw [hEq]; simp

private structure SyncSP (prng : PRFPRNG KR Sig I K) (Δ_off l t : ℕ)
    (esS : EStateS Γ T Sig SS RS M E I) (sc : CKA.GameState Γ T)
    (esP : EStateP Γ T Sig SS RS M E K) (sp : PRFPRNG.GameState Sig I K) : Prop where
  hl : 1 ≤ l
  baseSync : AuthL10.Sync prng 1 ⟨true, some (l - 1), t⟩ (toBaseCS esS) sc (toBasePS esP) sp
  g_eq : eraseSt esP.g = eraseSt esS.g
  comp_inv : ∀ pos ∈ esS.g.comp, SM.healedBy esS.g.tL (2 + Δ_off) pos.epoch = false
  γPre_eq : ∀ P, esS.g.epoch P + 1 ≤ l → esS.h.γPre P = some (esP.g.st P).γ

section SyncProj
variable {prng : PRFPRNG KR Sig I K} {Δ_off l t : ℕ}
  {esS : EStateS Γ T Sig SS RS M E I} {sc : CKA.GameState Γ T}
  {esP : EStateP Γ T Sig SS RS M E K} {sp : PRFPRNG.GameState Sig I K}

local notation "Sync" => SyncSP prng Δ_off l t
local notation "moT" => Mode.mk true (some (l - 1)) t

private theorem SyncSP.abort_C (h : Sync esS sc esP sp) : esS.abort = false := h.baseSync.abort_C
private theorem SyncSP.abort_P (h : Sync esS sc esP sp) : esP.abort = false := h.baseSync.abort_P
private theorem SyncSP.id_C (h : Sync esS sc esP sp) (P : Party) : (esS.g.st P).id = P := h.baseSync.id_C P
private theorem SyncSP.id_P (h : Sync esS sc esP sp) (P : Party) : (esP.g.st P).id = P := h.baseSync.id_P P
private theorem SyncSP.tcur_C (h : Sync esS sc esP sp) (P : Party) : (esS.g.st P).tcur = esS.g.epoch P := h.baseSync.tcur_C P
private theorem SyncSP.tcur_P (h : Sync esS sc esP sp) (P : Party) : (esP.g.st P).tcur = esS.g.epoch P := h.baseSync.tcur_P P
private theorem SyncSP.vS_eq (h : Sync esS sc esP sp) (P : Party) : (esP.g.st P).vS = (esS.g.st P).vS := h.baseSync.vS_eq P
private theorem SyncSP.vR_eq (h : Sync esS sc esP sp) (P : Party) : (esP.g.st P).vR = (esS.g.st P).vR := h.baseSync.vR_eq P
private theorem SyncSP.Tcur_eq (h : Sync esS sc esP sp) (P : Party) : (esP.g.st P).curCkaMsg = (esS.g.st P).curCkaMsg := h.baseSync.Tcur_eq P
private theorem SyncSP.b_C (h : Sync esS sc esP sp) : sc.b = true := h.baseSync.b_C
private theorem SyncSP.b_P (h : Sync esS sc esP sp) : sp.b = false := h.baseSync.b_P
private theorem SyncSP.γ_C (h : Sync esS sc esP sp) (P : Party) :
    (esS.g.st P).γ = if localCKA moT 1 (esS.g.epoch P) then some (esP.g.st P).γ else none := h.baseSync.γ_C P
private theorem SyncSP.root_P (h : Sync esS sc esP sp) (P : Party) :
    (esP.g.st P).root = if knownRoot moT (esS.g.epoch P) then some (esS.g.st P).root else none := h.baseSync.root_P P
private theorem SyncSP.cka_st (h : Sync esS sc esP sp) (P : Party)
    (h' : localCKA moT 1 (esS.g.epoch P) = false ∨ localCKA moT 1 (esS.g.epoch P.other) = false) :
    sc.st P = (esP.g.st P).γ ∧ sc.epoch P = esS.g.epoch P := h.baseSync.cka_st P h'
private theorem SyncSP.trans_inv (h : Sync esS sc esP sp)
    (r : SM.Record M (Header T × E)) (hr : r ∈ esS.g.trans) :
    r.ct.1.1 = r.pos.epoch ∧ r.pos.sender.sendsIn r.pos.epoch = true ∧
    r.pos.epoch ≤ esS.g.epoch r.pos.sender ∧
    (r.pos.epoch = esS.g.epoch r.pos.sender → r.ct.1.2 = (esS.g.st r.pos.sender).curCkaMsg) := h.baseSync.trans_inv r hr
private theorem SyncSP.epoch_S (h : Sync esS sc esP sp) :
    esS.g.epoch (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B))) =
      max (esS.g.epoch .A) (esS.g.epoch .B) := h.baseSync.epoch_S
private theorem SyncSP.ping_pong (h : Sync esS sc esP sp) :
    let m := max (esS.g.epoch .A) (esS.g.epoch .B)
    (esS.g.epoch (Party.receiverOf m) = m ∧ (esS.g.st .A).root = (esS.g.st .B).root) ∨
    (0 < m ∧ esS.g.epoch (Party.receiverOf m) + 1 = m ∧
      ∃ Tm Im, esS.h.base.cache m = some (Tm, Im) ∧ (esS.g.st (Party.senderOf m)).curCkaMsg = some Tm ∧
        (esS.g.st (Party.senderOf m)).root = (prng.up (esS.g.st (Party.receiverOf m)).root Im).1 ∧
        esP.h.cache m = some (Tm, (esP.g.st (Party.senderOf m)).root, (prng.up (esS.g.st (Party.receiverOf m)).root Im).2) ∧
        (localCKA moT 1 (m - 1) = false → sc.lastMsg = some Tm)) := h.baseSync.ping_pong
private theorem SyncSP.sp_at_recv_tStar (h : Sync esS sc esP sp) (P : Party)
    (htStar : esS.g.epoch P + 1 = t) (hloc : localCKA moT 1 (esS.g.epoch P) = true) :
    sp.σ = (esS.g.st P).root ∧ sp.corr = false ∧ sp.prng = false := h.baseSync.sp_at_recv_tStar P htStar hloc
private theorem SyncSP.cache_at_succ (h : Sync esS sc esP sp) (P : Party) (m : ℕ)
    (hm : m = esS.g.epoch P + 1) :
    (esS.h.base.cache m = none ∧ esP.h.cache m = none) ∨
      ∃ Tm Im, esS.h.base.cache m = some (Tm, Im) ∧
        esP.h.cache m = some (Tm, (esP.g.st (Party.senderOf m)).root, (prng.up (esS.g.st P).root Im).2) :=
  h.baseSync.cache_at_succ P m hm
private theorem SyncSP.deliver_new_info (h : Sync esS sc esP sp)
    {P : Party} {c : Header T × E} {r : SM.Record M (Header T × E)}
    (hr : esS.g.inTransit P.other c = some r) (hnew : c.1.1 = esS.g.epoch P + 1) :
    let m := esS.g.epoch P + 1
    r.pos.epoch = m ∧ P = Party.receiverOf m ∧ P.other = Party.senderOf m ∧
    esS.g.epoch P.other = m ∧ max (esS.g.epoch .A) (esS.g.epoch .B) = m ∧
    ∃ Tm Im, c.1.2 = some Tm ∧ esS.h.base.cache m = some (Tm, Im) ∧
      (esS.g.st P.other).curCkaMsg = some Tm ∧
      (esS.g.st P.other).root = (prng.up (esS.g.st P).root Im).1 ∧
      esP.h.cache m = some (Tm, (esP.g.st P.other).root, (prng.up (esS.g.st P).root Im).2) ∧
      (localCKA moT 1 (esS.g.epoch P) = false → sc.lastMsg = some Tm) :=
  h.baseSync.deliver_new_info hr hnew
private theorem SyncSP.ping_pong_synced (h : Sync esS sc esP sp) (P : Party)
    (hsend : P.sendsIn (esS.g.epoch P + 1) = true) :
    esS.g.epoch P.other = esS.g.epoch P ∧ max (esS.g.epoch .A) (esS.g.epoch .B) = esS.g.epoch P ∧
    (esS.g.st P.other).root = (esS.g.st P).root := h.baseSync.ping_pong_synced P hsend

private theorem SyncSP.epoch_other_le_succ (hS : Sync esS sc esP sp) (P : Party) :
    esS.g.epoch P.other ≤ esS.g.epoch P + 1 := by
  rcases hS.ping_pong with ⟨hR, _⟩ | ⟨_, hR, _⟩
  · have := epoch_eq_of_synced hS.epoch_S hR P; have := epoch_eq_of_synced hS.epoch_S hR P.other; omega
  · rcases party_cases_of_epoch (max (esS.g.epoch .A) (esS.g.epoch .B)) P with hP | hP
    · have hO : P.other = Party.receiverOf (max (esS.g.epoch .A) (esS.g.epoch .B)) := by rw [hP, senderOf_other]
      have hS_ep := hS.epoch_S; rw [← hP] at hS_ep; rw [← hO] at hR; omega
    · have hO : P.other = Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B)) := by rw [hP, receiverOf_other]
      have hS_ep := hS.epoch_S; rw [← hO] at hS_ep; rw [← hP] at hR; omega

private theorem SyncSP.set_prf (hS : Sync esS sc esP sp) (p : Bool)
    (hp : p = sp.prf ∨ (sp.corr = false ∧ max (esS.g.epoch .A) (esS.g.epoch .B) + 1 ≥ t)) :
    Sync esS sc esP { sp with prf := p } :=
  ⟨hS.hl, hS.baseSync.set_prf p hp, hS.g_eq, hS.comp_inv, hS.γPre_eq⟩

private theorem SyncSP.set_win_prf (hS : Sync esS sc esP sp) (w p : Bool)
    (hp : p = sp.prf ∨ (sp.corr = false ∧ max (esS.g.epoch .A) (esS.g.epoch .B) + 1 ≥ t)) :
    Sync { esS with g := { esS.g with win := w } } sc
      { esP with g := { esP.g with win := w } } { sp with prf := p } :=
  ⟨hS.hl, hS.baseSync.set_win_prf w p hp,
    by simp [eraseSt, eraseSt_epoch hS.g_eq, eraseSt_idx hS.g_eq, eraseSt_tL hS.g_eq,
      eraseSt_trans hS.g_eq, eraseSt_chall hS.g_eq, eraseSt_comp hS.g_eq, eraseSt_maxAcc hS.g_eq,
      eraseSt_b hS.g_eq, eraseSt_leaks hS.g_eq, eraseSt_corrs hS.g_eq],
    hS.comp_inv, hS.γPre_eq⟩

private theorem SyncSP.accept_old (hS : Sync esS sc esP sp) (P : Party) (vR' : ℕ → Option RS) (pos : SM.Pos)
    (hle : pos.epoch ≤ esS.g.epoch P) :
    Sync { esS with g := esS.g.accept P { esS.g.st P with vR := vR' } pos } sc
      { esP with g := esP.g.accept P { esP.g.st P with vR := vR' } pos } sp := by
  refine ⟨hS.hl, by simpa [toBaseCS, toBasePS] using hS.baseSync.accept_old P vR' pos hle,
    eraseSt_accept hS.g_eq P _ _ pos, comp_inv_accept esS.g (2 + Δ_off) P _ pos hS.comp_inv, fun Q hQ => ?_⟩
  rw [accept_epoch_of_le _ _ _ _ hle] at hQ
  rcases party_eq_or_eq_other Q P with rfl | rfl <;> simpa [accept_st, Party.other_ne] using hS.γPre_eq _ hQ

private theorem SyncSP.accept_new {sc' : CKA.GameState Γ T}
    (hS : Sync esS sc esP sp) (P : Party) (γP' : Γ) (vR' : ℕ → Option RS)
    (pos : SM.Pos) (hpos : pos.epoch = esS.g.epoch P + 1)
    (hother : esS.g.epoch P.other = esS.g.epoch P + 1) (hsc_b : sc'.b = true)
    (hcka' : localCKA moT 1 (esS.g.epoch P + 1) = false →
      sc'.st P = γP' ∧ sc'.epoch P = esS.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esS.g.epoch P + 1) :
    let m := esS.g.epoch P + 1
    let stC' : VP (Option Γ) T Sig SS RS :=
      { esS.g.st P with tcur := m, γ := if localCKA moT 1 m then some γP' else none,
                        root := (esS.g.st P.other).root, vR := vR' }
    let stP' : VP Γ T (Option Sig) SS RS :=
      { esP.g.st P with tcur := m, γ := γP', root := (esP.g.st P.other).root, vR := vR' }
    let h' : CKAStateShifted Γ T I :=
      if m + 1 ≤ l then { esS.h with γPre := Function.update esS.h.γPre P (some γP') } else esS.h
    Sync { esS with g := esS.g.accept P stC' pos, h := h' } sc' { esP with g := esP.g.accept P stP' pos } sp := by
  intro m stC' stP' h'
  have hbaseC : toBaseCS { esS with g := esS.g.accept P stC' pos, h := h' } =
      { toBaseCS esS with g := (toBaseCS esS).g.accept P stC' pos } := by
    dsimp only [toBaseCS, h']; split <;> simp [clearCompTL_accept]
  refine ⟨hS.hl, by rw [hbaseC]; simpa [toBasePS] using hS.baseSync.accept_new P γP' vR' pos hpos hother hsc_b hcka',
    eraseSt_accept hS.g_eq P stP' stC' pos, comp_inv_accept esS.g (2 + Δ_off) P stC' pos hS.comp_inv, fun Q hQ => ?_⟩
  dsimp only at hQ ⊢; rw [accept_epoch_of_succ _ _ _ _ hpos hother] at hQ
  have hm_le : m + 1 ≤ l := hQ
  rcases party_eq_or_eq_other Q P with rfl | rfl
  · simp [h', hm_le, accept_st, stP']
  · simp only [h', hm_le, ↓reduceIte, accept_st, Function.update_of_ne (Party.other_ne P)]
    exact hS.γPre_eq P.other (by omega)

private theorem SyncSP.record_same_epoch (hS : Sync esS sc esP sp) (P : Party) (vS' : Option SS) (m_msg : M) (e : E)
    (hsend : P.sendsIn (esS.g.epoch P) = true) :
    let rcd : SM.Record M (Header T × E) := ⟨⟨P, esS.g.epoch P, esS.g.idx P + 1⟩, m_msg, ((esS.g.epoch P, (esS.g.st P).curCkaMsg), e)⟩
    Sync { esS with g := esS.g.record (2 + Δ_off) P { esS.g.st P with vS := vS' } rcd false } sc
      { esP with g := esP.g.record (2 + Δ_off) P { esP.g.st P with vS := vS' } rcd false } sp := by
  intro rcd
  refine ⟨hS.hl, by simpa [toBaseCS, toBasePS] using hS.baseSync.record_same_epoch P vS' m_msg e hsend,
    eraseSt_record hS.g_eq (2 + Δ_off) P _ _ rcd false,
    comp_inv_record esS.g (2 + Δ_off) P _ rcd false rfl hS.comp_inv, fun Q hQ => ?_⟩
  rcases party_eq_or_eq_other Q P with rfl | rfl <;> simpa [SM.GameState.record, Party.other_ne] using hS.γPre_eq _ hQ

private theorem SyncSP.record_new_epoch (hS : Sync esS sc esP sp) (P : Party) (bad : Bool)
    (γP' : Γ) (Tm : T) (Im : I) (v' : SS) (m_msg : M) (e : E)
    (sc' : CKA.GameState Γ T) (sp' : PRFPRNG.GameState Sig I K)
    (hsend : P.sendsIn (esS.g.epoch P + 1) = true) (hb_sc' : sc'.b = true) (hb_sp' : sp'.b = false)
    (hcka' : localCKA moT 1 (esS.g.epoch P) = false →
      sc'.st P = γP' ∧ sc'.epoch P = esS.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esS.g.epoch P ∧ sc'.lastMsg = some Tm)
    (hprng_before : esS.g.epoch P + 1 < t → ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 < (moT).tH)) = true →
      sp'.σ = (prng.up (esS.g.st P).root Im).1 ∧ sp'.corr = true ∧ sp'.prng = false ∧ sp'.prf = false)
    (hprng_after : esS.g.epoch P + 1 < t → ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 < (moT).tH)) = false →
      sp'.σ = (prng.up (esS.g.st P).root Im).1 ∧ sp'.corr = false ∧ sp'.prng = false ∧ (esS.g.epoch P + 1 + 1 < t → sp'.prf = false))
    (hprng_at : esS.g.epoch P + 1 = t → ((some (l - 1)).isSome && decide (t = (moT).tH)) = false →
      sp'.σ = (esS.g.st P).root ∧ sp'.corr = false ∧ sp'.prng = false) :
    let m := esS.g.epoch P + 1
    let p := prng.up (esS.g.st P).root Im
    let σP' := if knownRoot moT m then some p.1 else none
    let stC' : VP (Option Γ) T Sig SS RS :=
      { esS.g.st P with tcur := m, γ := if localCKA moT 1 m then some γP' else none,
                        curCkaMsg := some Tm, root := p.1, vS := some v' }
    let stP' : VP Γ T (Option Sig) SS RS :=
      { esP.g.st P with tcur := m, γ := γP', curCkaMsg := some Tm, root := σP', vS := some v' }
    let rcd : SM.Record M (Header T × E) := ⟨⟨P, m, 1⟩, m_msg, ((m, some Tm), e)⟩
    let h' : CKAStateShifted Γ T I :=
      { base := { cache := Function.update esS.h.base.cache m (some (Tm, Im)) }
        γPre := if m + 1 ≤ l then Function.update esS.h.γPre P (some γP') else esS.h.γPre }
    Sync { esS with g := (epMgmtNew esS.g (2 + Δ_off) P bad).record (2 + Δ_off) P stC' rcd false, h := h' } sc'
      { esP with g := (epMgmtNew esP.g (2 + Δ_off) P bad).record (2 + Δ_off) P stP' rcd false,
                 h := { cache := Function.update esP.h.cache m (some (Tm, σP', p.2)) } } sp' := by
  intro m p σP' stC' stP' rcd h'
  refine ⟨hS.hl, (by
      simpa [toBaseCS, toBasePS, h'] using hS.baseSync.record_new_epoch P false γP' Tm Im v' m_msg e sc' sp'
        hsend hb_sc' hb_sp' hcka' hprng_before hprng_after hprng_at),
    eraseSt_record (eraseSt_epMgmtNew hS.g_eq (2 + Δ_off) P bad) (2 + Δ_off) P stP' stC' rcd false,
    comp_inv_record _ (2 + Δ_off) P stC' rcd false (by simp [rcd, epMgmtNew_epoch, m])
      (comp_inv_epMgmtNew esS.g (2 + Δ_off) P bad hS.comp_inv), fun Q hQ => ?_⟩
  dsimp only [SM.GameState.record] at hQ ⊢; rw [epMgmtNew_epoch] at hQ
  rcases party_eq_or_eq_other Q P with rfl | rfl
  · simp only [Function.update_self] at hQ; simp [h', show m + 1 ≤ l from hQ, stP']
  · simp only [epMgmtNew_st, Function.update_of_ne (Party.other_ne P)] at hQ ⊢
    dsimp only [h']; split
    · rw [Function.update_of_ne (Party.other_ne P)]; exact hS.γPre_eq P.other hQ
    · exact hS.γPre_eq P.other hQ

private theorem SyncSP.afterCorrShifted (hS : Sync esS sc esP sp) (P : Party) :
    Sync { esS with g := DeliverForge.afterCorrShifted l esS.g P } sc
      { esP with g := DeliverForge.afterCorrShifted l esP.g P } sp :=
  ⟨hS.hl, by simpa [toBaseCS, toBasePS] using hS.baseSync, eraseSt_afterCorrShifted hS.g_eq l P,
    comp_inv_afterCorrShifted esS.g l (2 + Δ_off) (by omega) P (fun r hr => (hS.trans_inv r hr).2.2.1) hS.comp_inv,
    fun Q hQ => hS.γPre_eq Q hQ⟩

end SyncProj

section StepLemmas

variable (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off : ℕ) (b_auth : Bool) (qep l t : ℕ)

local notation "EStS" => EStateS Γ T Sig SS RS M E I
local notation "EStP" => EStateP Γ T Sig SS RS M E K
local notation "CKAGs" => CKA.GameState Γ T
local notation "PRNGGs" => PRFPRNG.GameState Sig I K
local notation "Sync" => SyncSP prng Δ_off l t
local notation "moT" => Mode.mk true (some (l - 1)) t
local notation "rCS" => runCS cka prng fs Δ_off b_auth qep l t
local notation "rPS" => runPS cka prng fs Δ_off b_auth qep l t
local notation "sCS" => stepCS cka prng fs Δ_off b_auth qep l t
local notation "sPS" => stepPS cka prng fs Δ_off b_auth qep l t
local notation "hkCS" => hooksCKAShifted cka prng fs l (tStarHook b_auth t)
local notation "hkPR" => hooksPRNG cka prng fs (moHook b_auth l t)
local notation "CompDF" => SMCompDF Γ T Sig SS RS M CCoins E Bool
local notation "cIm" => cImpl cka 1 (l + 1)
local notation "pIm" => pImpl prng

/-- Unified new-epoch honest `commitE` synchronization used by both `deliverE` and `deliverForgeEG`. -/
private theorem commitE_new_honest_sync (P : Party) (Tm : T) (v' : RS) (pos : SM.Pos)
    {esS : EStS} {sc : CKAGs} {esP : EStP} {sp : PRNGGs}
    (hS : Sync esS sc esP sp)
    (hpos : pos.epoch = esS.g.epoch P + 1) (hO_ep : esS.g.epoch P.other = esS.g.epoch P + 1)
    (hlast : localCKA moT 1 (esS.g.epoch P) = false → sc.lastMsg = some Tm) :
    let m := esS.g.epoch P + 1
    let γP' := (cka.receive (esP.g.st P).γ Tm).1
    let vR' := Function.update (esS.g.st P).vR m (some v')
    let stC_v : VP (Option Γ) T Sig SS RS :=
      { esS.g.st P with id := P, tcur := m, γ := (esS.g.st P).γ.map fun γ => (cka.receive γ Tm).1
                        root := (esS.g.st P.other).root, vR := vR' }
    let stP_v : VP Γ T (Option Sig) SS RS :=
      { esP.g.st P with id := P, tcur := m, γ := γP', root := (esP.g.st P.other).root, vR := vR' }
    ∃ (gC' : SM.GameState (VP (Option Γ) T Sig SS RS) M (Header T × E))
      (hC' : CKAStateShifted Γ T I) (sc' : CKAGs),
      (simulateQ cIm ((commitE hkCS esS.g P (esS.g.st P) stC_v pos).run esS)).run sc =
        pure ((some gC', { esS with h := hC' }), sc') ∧
      (simulateQ pIm ((commitE hkPR esP.g P (esP.g.st P) stP_v pos).run esP)).run sp =
        pure ((some (esP.g.accept P stP_v pos), esP), sp) ∧
      Sync { esS with g := gC', h := hC' } sc' { esP with g := esP.g.accept P stP_v pos } sp := by
  intro m γP' vR' stC_v stP_v
  have htH : (moT).tH = l + 1 := by have := hS.hl; simp [Mode.tH, healEpoch]; omega
  let γC_final := if localCKA moT 1 m then some γP' else none
  let stC_final : VP (Option Γ) T Sig SS RS :=
    { esS.g.st P with tcur := m, γ := γC_final, root := (esS.g.st P.other).root, vR := vR' }
  have hstP_eq : stP_v = { esP.g.st P with tcur := m, γ := γP', root := (esP.g.st P.other).root, vR := vR' } := by
    simp [stP_v, hS.id_P P]
  let h_final : CKAStateShifted Γ T I :=
    if m + 1 ≤ l then { esS.h with γPre := Function.update esS.h.γPre P (some γP') } else esS.h
  have hP_commit : (simulateQ pIm ((commitE hkPR esP.g P (esP.g.st P) stP_v pos).run esP)).run sp =
      pure ((some (esP.g.accept P stP_v pos), esP), sp) := by
    simp [commitE, hooksPRNG, SM.GameState.accept, StateT.run_bind, StateT.run_pure, simulateQ_pure]
  have hAcceptEq : ∀ (g : SM.GameState (VP (Option Γ) T Sig SS RS) M (Header T × E))
      (st1 st2 : VP (Option Γ) T Sig SS RS),
      { g.accept P st1 pos with st := Function.update (g.accept P st1 pos).st P st2 } = g.accept P st2 pos :=
    fun _ _ _ => by simp [SM.GameState.accept]
  by_cases hloc : localCKA moT 1 (esS.g.epoch P) = true
  · have hge : l + 2 ≤ esS.g.epoch P := by
      simp only [localCKA, Option.isNone_some, Bool.false_or, htH, decide_eq_true_eq] at hloc; omega
    have hloc_m : localCKA moT 1 m = true := by simp [localCKA, htH, show l + 1 + 1 ≤ m by omega]
    have hh_eq : h_final = esS.h := by simp [h_final, show ¬ (m + 1 ≤ l) by omega]
    have hγC : (esS.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
    refine ⟨esS.g.accept P stC_final pos, h_final, sc, ?_, hP_commit,
      by rw [hstP_eq]; exact hS.accept_new P γP' vR' pos hpos hO_ep hS.b_C (fun h => by simp [m, hloc_m] at h)⟩
    rw [hh_eq]
    simp [commitE, hooksCKAShifted, hS.id_C P, hγC, hloc_m, hAcceptEq, stC_v, stC_final, γC_final, γP',
      StateT.run_bind, StateT.run_pure, simulateQ_pure]
  · simp only [Bool.not_eq_true] at hloc
    have hγC : (esS.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
    obtain ⟨hsc_stP, hsc_epP⟩ := hS.cka_st P (Or.inl hloc)
    obtain ⟨hsc_stO, hsc_epO⟩ := hS.cka_st P.other (Or.inr (by simpa using hloc))
    have hcanR : sc.canReceive P = true := by simp [CKA.GameState.canReceive, hsc_epO, hsc_epP, hO_ep]
    have hlast_eq : sc.lastMsg = some Tm := hlast hloc
    let sc' := sc.afterReceive P γP'
    have hstP' : sc'.st P = γP' := by simp [sc', CKA.GameState.afterReceive]
    have hSync : Sync { esS with g := esS.g.accept P stC_final pos, h := h_final }
        sc' { esP with g := esP.g.accept P stP_v pos } sp := by
      rw [hstP_eq]
      refine hS.accept_new P γP' vR' pos hpos hO_ep hS.b_C fun _ => ?_
      simp [sc', CKA.GameState.afterReceive, Party.other_ne, hsc_epP, hsc_stO, hsc_epO, hO_ep]
    refine ⟨esS.g.accept P stC_final pos, h_final, sc', ?_, hP_commit, hSync⟩
    by_cases hfin : l + 2 ≤ m
    · have hloc_m : localCKA moT 1 m = true := by simp [localCKA, htH, show l + 1 + 1 ≤ m by omega]
      have hfin_sc : sc'.finished 1 (l + 1) P = true := finished_afterReceive_of_ge γP' (by rw [hsc_epP]; exact hfin)
      rw [show h_final = esS.h by simp [h_final, show ¬ (m + 1 ≤ l) by omega]]
      simp [commitE, hooksCKAShifted, liftCShifted, CKA.receiveQuery, CKA.corrQuery, cImpl,
        CKA.oracleImpl, CKA.receiveImpl, CKA.corrImpl, hS.id_C P, hS.tcur_C P, hγC, hcanR, hlast_eq, hsc_stP, hfin,
        hfin_sc, hstP', hloc_m, sc', hAcceptEq, stC_v, stC_final, γC_final, γP', m,
        simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure]
    · have hloc_m : localCKA moT 1 m = false := by simp [localCKA, htH, show ¬ (l + 1 + 1 ≤ m) by omega]
      by_cases hpre : m + 1 ≤ l
      · have hall : sc'.allowCorr (l + 1) = true :=
          allowCorr_afterReceive_of_le γP' (by rw [hsc_epP, hsc_epO, hO_ep]) (by rw [hsc_epP]; exact hpre)
        rw [show h_final = { esS.h with γPre := Function.update esS.h.γPre P (some γP') } by simp [h_final, hpre]]
        simp [commitE, hooksCKAShifted, setγPreShifted, liftCShifted, CKA.receiveQuery,
          CKA.corrQuery, cImpl, CKA.oracleImpl, CKA.receiveImpl, CKA.corrImpl, hS.id_C P, hS.tcur_C P, hγC, hcanR,
          hlast_eq, hsc_stP, hfin, show esS.g.epoch P + 1 < l by omega, hall, hstP', hloc_m,
          sc', hAcceptEq, stC_v, stC_final, γC_final, γP', m,
          simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp,
          StateT.run_bind, StateT.run_pure, StateT.run_modify]
      · rw [show h_final = esS.h by simp [h_final, hpre]]
        simp [commitE, hooksCKAShifted, liftCShifted, CKA.receiveQuery, cImpl, CKA.oracleImpl,
          CKA.receiveImpl, hS.id_C P, hS.tcur_C P, hγC, hcanR, hlast_eq, hsc_stP, hfin,
          show ¬ (esS.g.epoch P + 1 < l) by omega, hloc_m, sc', hAcceptEq, stC_v, stC_final,
          γC_final, γP', m, simulateQ_bind, simulateQ_query, simulateQ_pure,
          map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure]

/-- Unified old-epoch `vRecv` evaluation for `deliverE`, `injectEG`, and `deliverForgeEG`. -/
private theorem vRecv_old_sync (P : Party) (c : Header T × E)
    (rec : Option (SM.Record M (Header T × E)))
    {esS : EStS} {sc : CKAGs} {esP : EStP} {sp : PRNGGs}
    (hS : Sync esS sc esP sp) (hsend0 : P.sendsIn c.1.1 = false)
    (hle : ¬ (esS.g.epoch P + 1 < c.1.1)) (hnew : c.1.1 ≠ esS.g.epoch P + 1) :
    ((vRecv hkCS esS.g P (esS.g.st P) c rec).run esS.h = pure (some none, esS.h) ∧
      (vRecv hkPR esP.g P (esP.g.st P) c rec).run esP.h = pure (some none, esP.h)) ∨
    ∃ v' i' m',
      let vR' := Function.update (esS.g.st P).vR c.1.1 (some v')
      (vRecv hkCS esS.g P (esS.g.st P) c rec).run esS.h = pure (some (some ({ esS.g.st P with vR := vR' }, c.1.1, i', m')), esS.h) ∧
      (vRecv hkPR esP.g P (esP.g.st P) c rec).run esP.h = pure (some (some ({ esP.g.st P with vR := vR' }, c.1.1, i', m')), esP.h) := by
  have hvRP := hS.vR_eq P
  cases hvR : (esS.g.st P).vR c.1.1 with
  | none => left; constructor <;> simp [vRecv, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0,
      hle, hnew, hvRP, hvR]
  | some v =>
    cases hfs : fs.receive v c.1 c.2 with
    | none => left; constructor <;> simp [vRecv, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0,
        hle, hnew, hvRP, hvR, hfs]
    | some vim =>
      rcases vim with ⟨v', i', m'⟩
      right; refine ⟨v', i', m', ?_, ?_⟩ <;> simp [vRecv, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P,
          hsend0, hle, hnew, hvRP, hvR, hfs]

/-- Unified `postRecvInj` step lemma shared by `injectEG` and `deliverForgeEG`. -/
private theorem postRecvInj_sync_le (P : Party) (extraRej : ℕ → Bool)
    (k : Option (SM.RecvResult M) → CompDF)
    {esS : EStS} {sc : CKAGs} {esP : EStP} {sp sp' : PRNGGs}
    (hS : Sync esS sc esP sp)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (hsp' : sp'.prf = sp.prf ∨ (sp.corr = false ∧ max (esS.g.epoch .A) (esS.g.epoch .B) + 1 ≥ t))
    (hsp_eq : sp' = { sp with prf := sp'.prf })
    (stC' : VP (Option Γ) T Sig SS RS) (stP' : VP Γ T (Option Sig) SS RS) (t' i' : ℕ) (m' : M)
    (hTriv : trivHook b_auth Δ_off t esS.g ⟨P.other, t', i'⟩ = true →
      ∃ gC' hC' sc' gP',
        (simulateQ cIm ((commitE hkCS esS.g P (esS.g.st P) stC' ⟨P.other, t', i'⟩).run esS)).run sc =
          pure ((some gC', { esS with h := hC' }), sc') ∧
        (simulateQ pIm ((commitE hkPR esP.g P (esP.g.st P) stP' ⟨P.other, t', i'⟩).run esP)).run sp' =
          pure ((some gP', esP), sp') ∧
        Sync { esS with g := gC', h := hC' } sc' { esP with g := gP' } sp') :
    𝒟[(simulateQ cIm ((postRecvInj hkCS b_auth Δ_off qep t (SM.Config.auth t) esS.g P extraRej
          (some (some (stC', t', i', m')))).run esS)).run sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[(simulateQ pIm ((postRecvInj hkPR b_auth Δ_off qep t (SM.Config.auth t) esP.g P extraRej
          (some (some (stP', t', i', m')))).run esP)).run sp' >>= fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
  have hS' : Sync esS sc esP sp' := by rw [hsp_eq]; exact hS.set_prf sp'.prf hsp'
  dsimp only [postRecvInj]
  by_cases hrej : (decide (qep + 1 < t') || extraRej t') = true
  · simp only [hrej, ↓reduceIte, StateT.run_pure, simulateQ_pure, pure_bind]
    exact ih (some .rejected) esS sc esP sp' hS'
  · simp only [Bool.not_eq_true] at hrej
    let pos : SM.Pos := ⟨P.other, t', i'⟩
    have htriv_eq := eraseSt_trivHook hS.g_eq b_auth Δ_off t pos
    by_cases htriv : trivHook b_auth Δ_off t esS.g pos = true
    · obtain ⟨gC', hC', sc', gP', hC_com, hP_com, hSync⟩ := hTriv htriv
      simp only [hrej, Bool.false_eq_true, ↓reduceIte, pos, htriv_eq, htriv, StateT.run_bind,
        simulateQ_bind, hC_com, hP_com, pure_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure]
      exact ih (some (.accepted t' i' (some m'))) _ sc' _ sp' hSync
    · simp only [Bool.not_eq_true] at htriv
      by_cases hinj : (SM.Config.auth (Msg := M) t).injectFull t' = true
      · simp only [hrej, Bool.false_eq_true, ↓reduceIte, pos, htriv_eq, htriv, hinj, StateT.run_bind,
          StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind]
        rw [hsp_eq]; exact ih (some .rejected) _ sc _ _ (hS.set_win_prf true sp'.prf hsp')
      · simp only [Bool.not_eq_true] at hinj
        simp only [hrej, Bool.false_eq_true, ↓reduceIte, pos, htriv_eq, htriv, hinj,
          StateT.run_pure, simulateQ_pure, pure_bind]
        exact ih (some .rejected) esS sc esP sp' hS'

private theorem vRecv_old_postRecvInj_le (P : Party) (c : Header T × E) (extraRej : ℕ → Bool)
    (k : Option (SM.RecvResult M) → CompDF)
    {esS : EStS} {sc : CKAGs} {esP : EStP} {sp : PRNGGs}
    (hS : Sync esS sc esP sp)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (hsend0 : P.sendsIn c.1.1 = false) (hle : ¬ (esS.g.epoch P + 1 < c.1.1)) (hnew : c.1.1 ≠ esS.g.epoch P + 1) :
    𝒟[(simulateQ cIm ((liftH (vRecv hkCS esS.g P (esS.g.st P) c none) >>=
        postRecvInj hkCS b_auth Δ_off qep t (SM.Config.auth t) esS.g P extraRej).run esS)).run sc >>=
        fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[(simulateQ pIm ((liftH (vRecv hkPR esP.g P (esP.g.st P) c none) >>=
        postRecvInj hkPR b_auth Δ_off qep t (SM.Config.auth t) esP.g P extraRej).run esP)).run sp >>=
        fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
  have hle_ep : c.1.1 ≤ esS.g.epoch P := by omega
  rcases vRecv_old_sync cka prng fs Δ_off b_auth l t P c none hS hsend0 hle hnew with
    ⟨hvC, hvP⟩ | ⟨v', i', m', hvC, hvP⟩
  · simp [hvC, hvP, postRecvInj, StateT.run_pure, simulateQ_pure]
    exact ih (some .rejected) esS sc esP sp hS
  · simp only [run_liftH, hvC, hvP, StateT.run_bind, pure_bind]
    refine postRecvInj_sync_le cka prng fs Δ_off b_auth qep l t P extraRej k
      hS ih (Or.inl rfl) rfl _ _ c.1.1 i' m' fun _ => ?_
    let vR' := Function.update (esS.g.st P).vR c.1.1 (some v')
    refine ⟨esS.g.accept P { esS.g.st P with vR := vR' } ⟨P.other, c.1.1, i'⟩, esS.h, sc,
      esP.g.accept P { esP.g.st P with vR := vR' } ⟨P.other, c.1.1, i'⟩, ?_, ?_,
      hS.accept_old P vR' ⟨P.other, c.1.1, i'⟩ hle_ep⟩ <;>
      simp [commitE, hooksCKAShifted, hooksPRNG, SM.GameState.accept, vR', StateT.run_bind,
          StateT.run_pure, simulateQ_pure]

private theorem step_corrE_le (P : Party) (esS : EStS) (sc : CKAGs) (esP : EStP) (sp : PRNGGs)
    (k : Option (PartyState Γ T Sig SS RS) → CompDF)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (hS : Sync esS sc esP sp) :
    𝒟[sCS (.inr (.inl (.inr P))) esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
    𝒟[sPS (.inr (.inl (.inr P))) esP sp >>= fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
  have hwin := eraseSt_win hS.g_eq
  have hca := AuthL11.eraseSt_corrAllowedPaper hS.g_eq P
  by_cases hguard : esS.g.win || !esS.g.corrAllowedPaper P
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hguard
    rw [show sCS (.inr (.inl (.inr P))) esS sc = pure ((none, esS), sc) by simp [stepCS, implEDFG, corrEShiftedPaper, hS.abort_C, hguard],
      show sPS (.inr (.inl (.inr P))) esP sp = pure ((none, esP), sp) by simp [stepPS, implEDFG, corrEShiftedPaper, hS.abort_P, hwin, hca, hguard],
      pure_bind, pure_bind]
    exact ih none esS sc esP sp hS
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    have hld_eq := eraseSt_leakDoom hS.g_eq (eraseSt_afterCorrShifted hS.g_eq l P) (moT).policy
    have hcd_eq := eraseSt_corrDoom hS.g_eq (moT).policy P
    by_cases hdoom : (moT).policy.leakDoom esS.g (afterCorrShifted l esS.g P) || (moT).policy.corrDoom esS.g P
    · simp only [Bool.or_eq_true, Mode.policy] at hdoom
      rw [show sCS (.inr (.inl (.inr P))) esS sc = pure ((none, { esS with abort := true }), sc) by
          simp [stepCS, implEDFG, corrEShiftedPaper, abortE, hS.abort_C, hguard, hdoom,
              StateT.run_modify], pure_bind]
      exact runCS_abort_le cka prng fs Δ_off b_auth qep l t (k none) rfl _
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hdoom
      have hkr : knownRoot moT (esS.g.epoch P) = true := by
        by_cases hle : esS.g.epoch P + 1 ≤ l
        · have : esS.g.epoch P < (moT).tH := by have := hS.hl; simp only [Mode.tH, healEpoch]; omega
          simp [knownRoot, this]
        · exact knownRoot_of_not_doom moT rfl esS.g P (afterCorrShifted_eq_afterCorr_of_not l esS.g P (fun h => hle h.2) ▸ hdoom.1) hdoom.2
      dsimp only [Mode.policy] at hld_eq hcd_eq hdoom
      have hrootP : (esP.g.st P).root = some (esS.g.st P).root := by rw [hS.root_P P, hkr]; rfl
      let ps := realParty (esS.g.st P) (esP.g.st P).γ (esS.g.st P).root (esS.g.st P).vS (esS.g.st P).vR
      rw [show sPS (.inr (.inl (.inr P))) esP sp = pure ((some ps, { esP with g := afterCorrShifted l esP.g P }), sp) by
          simp [stepPS, implEDFG, corrEShiftedPaper, hooksPRNG, hS.abort_P, hwin, hca, hguard, hld_eq, hcd_eq,
            hdoom.1, hdoom.2, hrootP, StateT.run_modify, ps, realParty, hS.id_C P, hS.id_P P, hS.vS_eq P,
            hS.vR_eq P, hS.Tcur_eq P, hS.tcur_C P, hS.tcur_P P], pure_bind]
      have hfin : sCS (.inr (.inl (.inr P))) esS sc =
          pure ((some ps, { esS with g := afterCorrShifted l esS.g P }), sc) →
          𝒟[sCS (.inr (.inl (.inr P))) esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
          𝒟[rPS (k (some ps)) { esP with g := afterCorrShifted l esP.g P } sp] {true} :=
        fun hC => by rw [hC, pure_bind]; exact ih _ _ _ _ _ (hS.afterCorrShifted P)
      by_cases hloc : localCKA moT 1 (esS.g.epoch P)
      · have hγC : (esS.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
        exact hfin (by simp [stepCS, implEDFG, corrEShiftedPaper, hooksCKAShifted, hS.abort_C, hguard, hdoom.1, hdoom.2, hγC, ps, StateT.run_modify])
      · simp only [Bool.not_eq_true] at hloc
        have hγC : (esS.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
        by_cases hle : (esS.g.st P).tcur < l
        · have hγPre : esS.h.γPre P = some (esP.g.st P).γ := hS.γPre_eq P (hS.tcur_C P ▸ hle)
          exact hfin (by simp [stepCS, implEDFG, corrEShiftedPaper, hooksCKAShifted, hS.abort_C, hguard, hdoom.1, hdoom.2,
            hγC, hle, hγPre, ps, StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_modify, simulateQ_pure])
        · have hst_sc := (hS.cka_st P (Or.inl hloc)).1
          by_cases hcorr : sc.allowCorr (l + 1) || sc.finished 1 (l + 1) P
          · simp only [Bool.or_eq_true] at hcorr
            exact hfin (by simp [stepCS, implEDFG, corrEShiftedPaper, hooksCKAShifted, liftCShifted, CKA.corrQuery, cImpl,
              CKA.oracleImpl, CKA.corrImpl, hS.abort_C, hguard, hdoom.1, hdoom.2, hγC, hle, hcorr, hst_sc, ps,
              StateT.run_bind, StateT.run_pure, StateT.run_modify, simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp])
          · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hcorr
            rw [show sCS (.inr (.inl (.inr P))) esS sc = pure ((none, { esS with abort := true }), sc) by
                simp [stepCS, implEDFG, corrEShiftedPaper, abortE, hooksCKAShifted, liftCShifted, CKA.corrQuery, cImpl,
                  CKA.oracleImpl, CKA.corrImpl, hS.abort_C, hguard, hdoom.1, hdoom.2, hγC, hle, hcorr, StateT.run_bind,
                  simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp], pure_bind]
            exact runCS_abort_le cka prng fs Δ_off b_auth qep l t (k none) rfl _

private theorem step_deliverE_le (P : Party) (c : Header T × E)
    (esS : EStS) (sc : CKAGs) (esP : EStP) (sp : PRNGGs)
    (k : Option (SM.RecvResult M) → CompDF)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (hS : Sync esS sc esP sp) :
    𝒟[sCS (.inr (.inl (.inl (.inl (.inr (P, c)))))) esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
    𝒟[sPS (.inr (.inl (.inl (.inl (.inr (P, c)))))) esP sp >>= fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
  have hwin := eraseSt_win hS.g_eq; have htrans := eraseSt_inTransit hS.g_eq P.other c
  have hchall := eraseSt_chall hS.g_eq; have hesS_eq := estate_mk_abort_false hS.abort_C
  have hesP_eq := estate_mk_abort_false hS.abort_P
  let q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain := .inr (.inl (.inl (.inl (.inr (P, c)))))
  have hnoop : ∀ out, sCS q esS sc = pure ((out, esS), sc) → sPS q esP sp = pure ((out, esP), sp) →
      𝒟[sCS q esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[sPS q esP sp >>= fun r => rPS (k r.1.1) r.1.2 r.2] {true} :=
    fun out hC hP => by rw [hC, hP, pure_bind, pure_bind]; exact ih out esS sc esP sp hS
  by_cases hwin0 : esS.g.win = true
  · exact hnoop none (by simp [q, stepCS, implEDFG, deliverE, hS.abort_C, hwin0])
      (by simp [q, stepPS, implEDFG, deliverE, hS.abort_P, hwin, hwin0])
  · simp only [Bool.not_eq_true] at hwin0
    cases hr : esS.g.inTransit P.other c with
    | none =>
      exact hnoop none (by simp [q, stepCS, implEDFG, deliverE, hS.abort_C, hwin0, hr])
        (by simp [q, stepPS, implEDFG, deliverE, hS.abort_P, hwin, hwin0, htrans, hr])
    | some r =>
      obtain ⟨hmem, hsender, hct⟩ := inTransit_some_props hr
      obtain ⟨ht1, hsend_other, hle_other, _⟩ := hS.trans_inv r hmem
      rw [hct] at ht1; rw [hsender] at hsend_other hle_other
      have hsend0 : P.sendsIn c.1.1 = false := by
        rw [ht1]
        have h1 := AuthL10.sendsIn_other P r.pos.epoch
        rw [hsend_other] at h1
        simpa using h1.symm
      have hmax_bound := hS.epoch_other_le_succ P
      have hle : ¬ (esS.g.epoch P + 1 < c.1.1) := by omega
      by_cases hnew : c.1.1 = esS.g.epoch P + 1
      · have hsend0' : P.sendsIn (esS.g.epoch P + 1) = false := hnew ▸ hsend0
        obtain ⟨hr_ep, _, _, hO_ep, _, Tm, Im, hct2, hcC, _, hSroot, hcP, hlast⟩ := hS.deliver_new_info hr hnew
        let p := prng.up (esS.g.st P).root Im
        have hp1 : p.1 = (esS.g.st P.other).root := hSroot.symm
        have hstartC := fun ctx γv => hooksCKAShifted_startRecv_honest cka prng fs l (tStarHook b_auth t) ctx P
          (esS.g.epoch P + 1) γv (esS.g.st P).root Tm Im esS.h hcC
        have hstartP : (simulateQ pIm (((hkPR).startRecv esP.g P (esS.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root Tm).run esP.h)).run sp =
            pure ((some (some ((cka.receive (esP.g.st P).γ Tm).1, (esP.g.st P.other).root, fs.initReceiver p.2)), esP.h), sp) := by
          simp [hooksPRNG, hcP, p, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]
        rcases hfs : fs.receive (fs.initReceiver p.2) c.1 c.2 with _ | ⟨v', i', m'⟩
        · exact hnoop (some .rejected)
            (by simp [q, stepCS, implEDFG, deliverE, vRecv, SM.Config.auth, hS.abort_C, hwin0, hr,
              hS.id_C P, hS.tcur_C P, hsend0', hnew, hct2, hstartC, hp1, p, hfs, StateT.run_bind, StateT.run_pure, simulateQ_pure, hesS_eq])
            (by simp [q, stepPS, implEDFG, deliverE, vRecv, SM.Config.auth, hS.abort_P, hwin, hwin0, htrans, hr,
              hS.id_P P, hS.tcur_P P, hsend0', hnew, hct2, hstartP, hfs, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, hesP_eq])
        · obtain ⟨gC', hC', sc', hC_com, _, hSync⟩ := commitE_new_honest_sync cka prng fs Δ_off b_auth l t P Tm v' r.pos hS hr_ep hO_ep hlast
          let stP_v : VP Γ T (Option Sig) SS RS :=
            { esP.g.st P with id := P, tcur := esS.g.epoch P + 1, γ := (cka.receive (esP.g.st P).γ Tm).1
                              root := (esP.g.st P.other).root, vR := Function.update (esS.g.st P).vR (esS.g.epoch P + 1) (some v') }
          rw [show sCS q esS sc = pure ((some (.accepted (esS.g.epoch P + 1) i' (if esS.g.chall.contains r.pos then none else some m')),
                { esS with g := gC', h := hC' }), sc') by
              simp [q, stepCS, implEDFG, deliverE, vRecv, SM.Config.auth, hS.abort_C, hwin0, hr, hS.id_C P, hS.tcur_C P,
                hsend0', hnew, hct2, hstartC, hp1, p, hfs, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure, hesS_eq, hC_com, StateT.run_modify],
            show sPS q esP sp = pure ((some (.accepted (esS.g.epoch P + 1) i' (if esS.g.chall.contains r.pos then none else some m')),
                { esP with g := esP.g.accept P stP_v r.pos }), sp) by
              simp [q, stepPS, implEDFG, deliverE, vRecv, SM.Config.auth, hS.abort_P, hwin, hwin0, htrans, hr, hchall,
                hS.id_P P, hS.tcur_P P, hsend0', hnew, hct2, hS.vR_eq P, hstartP, hfs, stP_v, StateT.run_bind, StateT.run_pure,
                simulateQ_bind, simulateQ_pure, hesP_eq, StateT.run_modify],
            pure_bind, pure_bind]
          exact ih _ _ sc' _ sp hSync
      · have hle_ep : r.pos.epoch ≤ esS.g.epoch P := by omega
        rcases vRecv_old_sync cka prng fs Δ_off b_auth l t P c (some r) hS hsend0 hle hnew with
          ⟨hvC, hvP⟩ | ⟨v', i', m', hvC, hvP⟩
        · exact hnoop (some .rejected)
            (by simp [q, stepCS, implEDFG, deliverE, SM.Config.auth, hS.abort_C, hwin0, hr, hvC, StateT.run_bind, StateT.run_pure, simulateQ_pure, hesS_eq])
            (by simp [q, stepPS, implEDFG, deliverE, SM.Config.auth, hS.abort_P, hwin, hwin0, htrans, hr, hvP, StateT.run_bind, StateT.run_pure, simulateQ_pure, hesP_eq])
        · let vR' := Function.update (esS.g.st P).vR c.1.1 (some v')
          rw [show sCS q esS sc = pure ((some (.accepted c.1.1 i' (if esS.g.chall.contains r.pos then none else some m')),
                { esS with g := esS.g.accept P { esS.g.st P with vR := vR' } r.pos }), sc) by
              simp only [q, stepCS, implEDFG, QueryImpl.add_apply, deliverE, SM.Config.auth, hS.abort_C, hwin0, hr, hvC,
                run_liftH, StateT.run_bind, StateT.run_get, simulateQ_bind, pure_bind, hesS_eq, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
              simp [commitE, hooksCKAShifted, SM.GameState.accept, vR', hS.abort_C, StateT.run_bind,
                  StateT.run_pure, StateT.run_modify, simulateQ_pure],
            show sPS q esP sp = pure ((some (.accepted c.1.1 i' (if esS.g.chall.contains r.pos then none else some m')),
                { esP with g := esP.g.accept P { esP.g.st P with vR := vR' } r.pos }), sp) by
              simp only [q, stepPS, implEDFG, QueryImpl.add_apply, deliverE, SM.Config.auth, hS.abort_P, hwin, hwin0, htrans, hr, hchall, hvP,
                run_liftH, StateT.run_bind, StateT.run_get, simulateQ_bind, pure_bind, hesP_eq, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
              simp [commitE, hooksPRNG, SM.GameState.accept, vR', hS.abort_P, StateT.run_bind,
                  StateT.run_pure, StateT.run_modify, simulateQ_pure],
            pure_bind, pure_bind]
          exact ih _ _ sc _ sp (hS.accept_old P vR' r.pos hle_ep)

private theorem step_injectE_le (P : Party) (c : Header T × E)
    (esS : EStS) (sc : CKAGs) (esP : EStP) (sp : PRNGGs)
    (k : Option (SM.RecvResult M) → CompDF)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (hS : Sync esS sc esP sp) :
    𝒟[sCS (.inr (.inl (.inl (.inr (P, c))))) esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
    𝒟[sPS (.inr (.inl (.inl (.inr (P, c))))) esP sp >>= fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
  have hwin := eraseSt_win hS.g_eq; have htrans := eraseSt_inTransit hS.g_eq P.other c
  have hsafe := eraseSt_safeInj hS.g_eq (2 + Δ_off)
  by_cases hguard : esS.g.win || (esS.g.inTransit P.other c).isSome || !esS.g.safeInj (2 + Δ_off)
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hguard
    rw [show sCS (.inr (.inl (.inl (.inr (P, c))))) esS sc = pure ((none, esS), sc) by simp [stepCS, implEDFG, injectEG, hS.abort_C, hguard],
      show sPS (.inr (.inl (.inl (.inr (P, c))))) esP sp = pure ((none, esP), sp) by simp [stepPS, implEDFG, injectEG, hS.abort_P, hwin, htrans, hsafe, hguard],
      pure_bind, pure_bind]
    exact ih none esS sc esP sp hS
  · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hguard
    rcases hguard with ⟨⟨hwin0, htrans0⟩, hsafe0⟩
    rw [show sCS (.inr (.inl (.inl (.inr (P, c))))) esS sc =
          (simulateQ cIm ((liftH (vRecv hkCS esS.g P (esS.g.st P) c none) >>=
            postRecvInj hkCS b_auth Δ_off qep t (SM.Config.auth t) esS.g P (fun _ => false)).run esS)).run sc by
        simp [stepCS, implEDFG, injectEG, hS.abort_C, hwin0, htrans0, hsafe0, StateT.run_bind,
            StateT.run_get, pure_bind],
      show sPS (.inr (.inl (.inl (.inr (P, c))))) esP sp =
          (simulateQ pIm ((liftH (vRecv hkPR esP.g P (esP.g.st P) c none) >>=
            postRecvInj hkPR b_auth Δ_off qep t (SM.Config.auth t) esP.g P (fun _ => false)).run esP)).run sp by
        simp [stepPS, implEDFG, injectEG, hS.abort_P, hwin, htrans, hsafe, hwin0, htrans0, hsafe0,
            StateT.run_bind, StateT.run_get, pure_bind]]
    by_cases hsend : P.sendsIn c.1.1 || decide (esS.g.epoch P + 1 < c.1.1)
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hsend
      simp [vRecv, postRecvInj, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend, StateT.run_bind,
          StateT.run_pure, simulateQ_pure]
      exact ih (some .rejected) esS sc esP sp hS
    · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hsend
      rcases hsend with ⟨hsend0, hle⟩
      by_cases hnew : c.1.1 = esS.g.epoch P + 1
      · have hsend0' : P.sendsIn (esS.g.epoch P + 1) = false := hnew ▸ hsend0
        cases hTn : c.1.2 with
        | none =>
          simp [vRecv, postRecvInj, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0', hnew, hTn,
              StateT.run_bind, StateT.run_pure, simulateQ_pure]
          exact ih (some .rejected) esS sc esP sp hS
        | some Tn =>
          have hafter : ∀ (γC' : Option Γ) (σC' : Sig) (γP' : Γ) (σP' : Option Sig) (rs : RS) (sp' : PRNGGs),
              (sp'.prf = sp.prf ∨ (sp.corr = false ∧ max (esS.g.epoch .A) (esS.g.epoch .B) + 1 ≥ t)) →
              sp' = { sp with prf := sp'.prf } →
              ((hkCS).startRecv esS.g P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root Tn).run esS.h =
                pure (some (some (γC', σC', rs)), esS.h) →
              (simulateQ pIm (((hkPR).startRecv esP.g P (esS.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root Tn).run esP.h)).run sp =
                pure ((some (some (γP', σP', rs)), esP.h), sp') →
              𝒟[(simulateQ cIm ((liftH (vRecv hkCS esS.g P (esS.g.st P) c none) >>=
                  postRecvInj hkCS b_auth Δ_off qep t (SM.Config.auth t) esS.g P (fun _ => false)).run esS)).run sc >>=
                fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
              𝒟[(simulateQ pIm ((liftH (vRecv hkPR esP.g P (esP.g.st P) c none) >>=
                  postRecvInj hkPR b_auth Δ_off qep t (SM.Config.auth t) esP.g P (fun _ => false)).run esP)).run sp >>=
                fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
            intro γC' σC' γP' σP' rs sp' hsp' hsp_eq hsC hsP
            rcases hfs : fs.receive rs c.1 c.2 with _ | ⟨v', i', m'⟩
            · simp [vRecv, postRecvInj, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0', hnew, hTn, hsC, hsP, hfs,
                StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
              rw [hsp_eq]; exact ih (some .rejected) esS sc esP _ (hS.set_prf sp'.prf hsp')
            · simp only [vRecv, run_liftH, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0', hnew, hTn, Nat.lt_irrefl,
                decide_false, ↓reduceIte, Bool.or_self, Bool.false_eq_true, StateT.run_bind, simulateQ_bind, hsC, hsP, simulateQ_pure,
                pure_bind, Function.update_self]
              simp only [hooksCKAShifted, hooksPRNG, hfs, StateT.run_pure, simulateQ_pure, pure_bind,
                  Function.update_idem]
              refine postRecvInj_sync_le cka prng fs Δ_off b_auth qep l t P (fun _ => false) k hS ih hsp' hsp_eq _ _ (esS.g.epoch P + 1) i' m' fun htriv => ?_
              rw [trivHook_eq_trivial_of_new_epoch, trivial_false_of_safeInj esS.g (2 + Δ_off) P i' hsafe0 hS.comp_inv] at htriv
              cases htriv
          have hnone : (∀ Im, esS.h.base.cache (esS.g.epoch P + 1) ≠ some (Tn, Im)) →
              (∀ σc k, esP.h.cache (esS.g.epoch P + 1) ≠ some (Tn, σc, k)) →
              𝒟[(simulateQ cIm ((liftH (vRecv hkCS esS.g P (esS.g.st P) c none) >>=
                  postRecvInj hkCS b_auth Δ_off qep t (SM.Config.auth t) esS.g P (fun _ => false)).run esS)).run sc >>=
                fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
              𝒟[(simulateQ pIm ((liftH (vRecv hkPR esP.g P (esP.g.st P) c none) >>=
                  postRecvInj hkPR b_auth Δ_off qep t (SM.Config.auth t) esP.g P (fun _ => false)).run esP)).run sp >>=
                fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
            intro hcC_none hcP_none
            have hsC_un := startRecv_CKAShifted_unhonest cka prng fs l (tStarHook b_auth t) esS.g P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root Tn esS.h hcC_none
            have hsP_un := startRecv_PRNG_unhonest cka prng fs (moHook b_auth l t) esP.g P (esS.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root Tn esP.h hcP_none
            by_cases htStar : b_auth = true ∧ esS.g.epoch P + 1 = t
            · rcases htStar with ⟨hb_t, htStar⟩
              by_cases hloc : localCKA moT 1 (esS.g.epoch P)
              · have hγC : (esS.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
                obtain ⟨hσ, hcorr0, hprng0⟩ := hS.sp_at_recv_tStar P htStar hloc
                have hm_ge : max (esS.g.epoch .A) (esS.g.epoch .B) + 1 ≥ t := by
                  have : esS.g.epoch P ≤ max (esS.g.epoch .A) (esS.g.epoch .B) := by cases P <;> simp
                  omega
                let kk := cka.receive (esP.g.st P).γ Tn; let p := prng.up (esS.g.st P).root kk.2
                refine hafter (some kk.1) p.1 kk.1 (some p.1) (fs.initReceiver p.2) { sp with prf := true } (Or.inr ⟨hcorr0, hm_ge⟩) rfl
                  (by rw [hsC_un]; simp [tStarHook, hb_t, htStar, hγC, kk, p]) ?_
                rw [hsP_un]; simp [hb_t, htStar, liftP, PRFPRNG.challPrfQuery, pImpl, PRFPRNG.oracleImpl,
                    PRFPRNG.challPrfImpl,
                  hcorr0, hprng0, hS.b_P, hσ, kk, p, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp,
                  StateT.run_bind, StateT.run_get, StateT.run_pure, StateT.run_set]
              · simp only [Bool.not_eq_true] at hloc
                have hγC : (esS.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
                have hsC_ab : ((hkCS).startRecv esS.g P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root Tn).run esS.h = pure (none, esS.h) := by
                  rw [hsC_un]; simp [tStarHook, hb_t, htStar, hγC]
                simp [vRecv, postRecvInj, abortE, hS.id_C P, hS.tcur_C P, hsend0', hnew, hTn, hsC_ab,
                  StateT.run_bind, StateT.run_pure, StateT.run_modify, simulateQ_pure]
                exact runCS_abort_le cka prng fs Δ_off b_auth qep l t (k none) rfl _
            · have htStarC : esS.g.epoch P + 1 ≠ tStarHook b_auth t := by cases b_auth <;> simp [tStarHook] at htStar ⊢; exact htStar
              have htStarP : ¬ ((moHook b_auth l t).auth = true ∧ esS.g.epoch P + 1 = (moHook b_auth l t).tStar) := by simpa [moHook] using htStar
              have hsC_r : ((hkCS).startRecv esS.g P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root Tn).run esS.h = pure (some none, esS.h) := by rw [hsC_un]; simp [htStarC]
              have hsP_r : ((hkPR).startRecv esP.g P (esS.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root Tn).run esP.h = pure (some none, esP.h) := by rw [hsP_un]; simp [htStarP]
              simp [vRecv, postRecvInj, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0', hnew, hTn, hsC_r, hsP_r,
                StateT.run_bind, StateT.run_pure, simulateQ_pure]
              exact ih (some .rejected) esS sc esP sp hS
          rcases hS.cache_at_succ P c.1.1 hnew with ⟨hcC, hcP⟩ | ⟨Tm, Im, hcC, hcP⟩
          · rw [hnew] at hcC hcP; exact hnone (by simp [hcC]) (by simp [hcP])
          · rw [hnew] at hcC hcP
            by_cases hTm : Tm = Tn
            · subst hTm; let p := prng.up (esS.g.st P).root Im
              refine hafter ((esS.g.st P).γ.map fun γ => (cka.receive γ Tm).1) p.1 (cka.receive (esP.g.st P).γ Tm).1
                (esP.g.st (Party.senderOf (esS.g.epoch P + 1))).root (fs.initReceiver p.2) sp (Or.inl rfl) rfl
                (by simp [hooksCKAShifted, hcC, p, StateT.run_bind, StateT.run_get, StateT.run_pure])
                (by simp [hooksPRNG, hcP, p, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure])
            · exact hnone (by simp [hcC, hTm]) (by simp [hcP, hTm])
      · exact vRecv_old_postRecvInj_le cka prng fs Δ_off b_auth qep l t P c (fun _ => false) k hS ih hsend0 hle hnew

private theorem step_deliverForgeE_le (P : Party) (c c' : Header T × E)
    (esS : EStS) (sc : CKAGs) (esP : EStP) (sp : PRNGGs)
    (k : Option (SM.RecvResult M) → CompDF)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (hS : Sync esS sc esP sp) :
    𝒟[sCS (.inr (.inr (P, c, c'))) esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
    𝒟[sPS (.inr (.inr (P, c, c'))) esP sp >>= fun r => rPS (k r.1.1) r.1.2 r.2] {true} := by
  have hwin := eraseSt_win hS.g_eq; have htrans_c := eraseSt_inTransit hS.g_eq P.other c
  have htrans_c' := eraseSt_inTransit hS.g_eq P.other c'; have hcomp := eraseSt_comp hS.g_eq
  let q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain := .inr (.inr (P, c, c'))
  have hnoop : sCS q esS sc = pure ((none, esS), sc) → sPS q esP sp = pure ((none, esP), sp) →
      𝒟[sCS q esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2] {true} ≤
      𝒟[sPS q esP sp >>= fun r => rPS (k r.1.1) r.1.2 r.2] {true} :=
    fun hC hP => by rw [hC, hP, pure_bind, pure_bind]; exact ih none esS sc esP sp hS
  by_cases hwin0 : esS.g.win = true
  · exact hnoop (by simp [q, stepCS, implEDFG, deliverForgeEG, hS.abort_C, hwin0])
      (by simp [q, stepPS, implEDFG, deliverForgeEG, hS.abort_P, hwin, hwin0])
  · simp only [Bool.not_eq_true] at hwin0
    cases hr : esS.g.inTransit P.other c with
    | none =>
      exact hnoop (by simp [q, stepCS, implEDFG, deliverForgeEG, hS.abort_C, hwin0, hr])
        (by simp [q, stepPS, implEDFG, deliverForgeEG, hS.abort_P, hwin, hwin0, htrans_c, hr])
    | some r =>
      by_cases hguard : ((esS.g.inTransit P.other c').isSome || esS.g.comp.contains r.pos || c.1 != c'.1) = true
      · simp only [Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne] at hguard
        exact hnoop (by simp [q, stepCS, implEDFG, deliverForgeEG, hS.abort_C, hwin0, hr, hguard])
          (by simp [q, stepPS, implEDFG, deliverForgeEG, hS.abort_P, hwin, hwin0, htrans_c, hr, htrans_c', hcomp, hguard])
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hguard
        rcases hguard with ⟨⟨htrans0, hcomp0⟩, hhdr⟩
        have hcomp0' : r.pos ∉ esS.g.comp := by simpa using hcomp0
        rw [show sCS q esS sc = (simulateQ cIm ((liftH (vRecv hkCS esS.g P (esS.g.st P) c' none) >>=
              postRecvInj hkCS b_auth Δ_off qep t (SM.Config.auth t) esS.g P (fun t' => t' != r.pos.epoch)).run esS)).run sc by
            simp [q, stepCS, implEDFG, deliverForgeEG, hS.abort_C, hwin0, hr, htrans0, hcomp0', hhdr,
                StateT.run_bind, StateT.run_get, pure_bind],
          show sPS q esP sp = (simulateQ pIm ((liftH (vRecv hkPR esP.g P (esP.g.st P) c' none) >>=
              postRecvInj hkPR b_auth Δ_off qep t (SM.Config.auth t) esP.g P (fun t' => t' != r.pos.epoch)).run esP)).run sp by
            simp [q, stepPS, implEDFG, deliverForgeEG, hS.abort_P, hwin, hwin0, htrans_c, hr, htrans_c',
                htrans0, hcomp, hcomp0', hhdr, StateT.run_bind, StateT.run_get, pure_bind]]
        obtain ⟨hmem, hsender, hct⟩ := inTransit_some_props hr
        obtain ⟨ht1, hsend_other, hle_other, _⟩ := hS.trans_inv r hmem
        rw [hct] at ht1; rw [hsender] at hsend_other hle_other
        have hsend0 : P.sendsIn c'.1.1 = false := by
          rw [← hhdr, ht1]
          have h1 := AuthL10.sendsIn_other P r.pos.epoch
          rw [hsend_other] at h1
          simpa using h1.symm
        have hmax_bound := hS.epoch_other_le_succ P
        have hle : ¬ (esS.g.epoch P + 1 < c'.1.1) := by rw [← hhdr, ht1]; omega
        by_cases hnew : c'.1.1 = esS.g.epoch P + 1
        · have hnew_c : c.1.1 = esS.g.epoch P + 1 := by rw [hhdr, hnew]
          have hsend0' : P.sendsIn (esS.g.epoch P + 1) = false := hnew ▸ hsend0
          obtain ⟨_, _, _, hO_ep, _, Tm, Im, hct2, hcC, _, hSroot, hcP, hlast⟩ := hS.deliver_new_info hr hnew_c
          have hc'2 : c'.1.2 = some Tm := by rw [← hhdr, hct2]
          let p := prng.up (esS.g.st P).root Im
          have hp1 : p.1 = (esS.g.st P.other).root := hSroot.symm
          have hstartC := fun ctx γv => hooksCKAShifted_startRecv_honest cka prng fs l (tStarHook b_auth t) ctx P
            (esS.g.epoch P + 1) γv (esS.g.st P).root Tm Im esS.h hcC
          have hstartP : (simulateQ pIm (((hkPR).startRecv esP.g P (esS.g.epoch P + 1) (esP.g.st P).γ (esP.g.st P).root Tm).run esP.h)).run sp =
              pure ((some (some ((cka.receive (esP.g.st P).γ Tm).1, (esP.g.st P.other).root, fs.initReceiver p.2)), esP.h), sp) := by
            simp [hooksPRNG, hcP, p, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure]
          rcases hfs : fs.receive (fs.initReceiver p.2) c'.1 c'.2 with _ | ⟨v', i', m'⟩
          · simp [vRecv, postRecvInj, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0', hnew, hc'2,
              hstartC, hstartP, hp1, p, hfs, StateT.run_bind, StateT.run_pure, simulateQ_bind, simulateQ_pure]
            exact ih (some .rejected) esS sc esP sp hS
          · simp only [vRecv, run_liftH, hS.id_C P, hS.id_P P, hS.tcur_C P, hS.tcur_P P, hsend0', hnew, hc'2,
              Nat.lt_irrefl, decide_false, ↓reduceIte, Bool.or_self, Bool.false_eq_true, StateT.run_bind, simulateQ_bind,
              hstartC, hstartP, hS.vR_eq P, simulateQ_pure, pure_bind, Function.update_self]
            have hfs' : fs.receive (fs.initReceiver (prng.up (esS.g.st P).root Im).2) c'.1 c'.2 = some (v', i', m') := hfs
            simp only [hooksCKAShifted, hooksPRNG, p, hfs', ← hSroot, StateT.run_pure, simulateQ_pure,
                pure_bind, Function.update_idem]
            refine postRecvInj_sync_le cka prng fs Δ_off b_auth qep l t P (fun t' => t' != r.pos.epoch) k hS ih
              (Or.inl rfl) rfl _ _ (esS.g.epoch P + 1) i' m' fun _ => ?_
            obtain ⟨gC', hC', sc', hC_com, hP_com, hSync⟩ :=
              commitE_new_honest_sync cka prng fs Δ_off b_auth l t P Tm v' ⟨P.other, esS.g.epoch P + 1, i'⟩ hS rfl hO_ep hlast
            exact ⟨gC', hC', sc', _, hC_com, hP_com, hSync⟩
        · exact vRecv_old_postRecvInj_le cka prng fs Δ_off b_auth qep l t P c' (fun t' => t' != r.pos.epoch) k hS ih hsend0 hle hnew

private def postSendCS (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off : ℕ) (P : Party)
    (m_msg : M) (bad : Bool) (esS : EStateS Γ T Sig SS RS M E I)
    (res : Option (Option Γ × T × Sig × SS) × CKAStateShifted Γ T I) :
    Option (Header T × E) × EStateS Γ T Sig SS RS M E I :=
  match res.1 with
  | none => (none, { esS with h := res.2, abort := true })
  | some (γ', Tm, σ', ss) =>
    let m := esS.g.epoch P + 1; let h : Header T := (m, some Tm); let fe := fs.send ss h m_msg
    let stC' : VP (Option Γ) T Sig SS RS := { esS.g.st P with tcur := m, γ := γ', curCkaMsg := some Tm, root := σ', vS := some fe.1 }
    let rcd : SM.Record M (Header T × E) := ⟨⟨P, m, 1⟩, m_msg, (h, fe.2)⟩
    (some (h, fe.2), { esS with g := (epMgmtNew esS.g (2 + Δ_off) P bad).record (2 + Δ_off) P stC' rcd false, h := res.2 })

private def resCS (fs : FSAEADScheme K SS RS (Header T) M E) (mo : Mode) (l : ℕ)
    (P : Party) (m : ℕ) (γ' : Γ) (Tm : T) (Im : I) (p : Sig × K) (h : CKAStateShifted Γ T I) :
    Option (Option Γ × T × Sig × SS) × CKAStateShifted Γ T I :=
  (some (if localCKA mo 1 m then some γ' else none, Tm, p.1, fs.initSender p.2),
    { base := { cache := Function.update h.base.cache m (some (Tm, Im)) }
      γPre := if m + 1 ≤ l then Function.update h.γPre P (some γ') else h.γPre })

private theorem stepCS_transmit_new (P : Party) (m_msg : M) (r : Option CCoins)
    (esS : EStS) (sc : CKAGs) (hab : esS.abort = false) (hwin : esS.g.win = false)
    (hid : (esS.g.st P).id = P) (htcur : (esS.g.st P).tcur = esS.g.epoch P)
    (hsend : P.sendsIn (esS.g.epoch P + 1) = true) (hqep : ¬ qep < esS.g.epoch P + 1)
    (hdoom : (⟨true, some (l - 1), t⟩ : Policy).leakDoom esS.g (epMgmtNew esS.g (2 + Δ_off) P r.isSome) = false) :
    sCS (.inr (.inl (.inl (.inl (.inl (.inl (P, m_msg, r))))))) esS sc =
      (simulateQ cIm (((hkCS).startSend (epMgmtNew esS.g (2 + Δ_off) P r.isSome)
        P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root r).run esS.h)).run sc >>=
        fun out => pure (postSendCS fs Δ_off P m_msg r.isSome esS out.1, out.2) := by
  have hep := epMgmt_eq_epMgmtNew esS.g (2 + Δ_off) qep P r.isSome hsend hqep
  simp only [stepCS, implEDFG, QueryImpl.add_apply, transmitE, hab, hwin, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, hep, hdoom, vSend, epMgmtNew_st, hid, htcur, hsend,
    run_liftH, StateT.run_bind, StateT.run_get, pure_bind, bind_assoc, simulateQ_bind]
  congr 1; funext ⟨⟨ans, h'⟩, sc'⟩
  rcases ans with _ | ⟨γ', Tm, σ', ss⟩
  · simp [postSendCS, abortE, StateT.run_modify, simulateQ_pure, StateT.run_pure]
  · simp [postSendCS, hooksCKAShifted, hid, hab, StateT.run_modify, StateT.run_pure, simulateQ_pure]

private theorem ih_postSend_new (P : Party) (m_msg : M) (bad : Bool)
    (k : Option (Header T × E) → CompDF)
    {esS : EStS} {sc : CKAGs} {esP : EStP} {sp : PRNGGs}
    (hS : Sync esS sc esP sp)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (γP' : Γ) (Tm : T) (Im : I) (sc' : CKAGs) (sp' : PRNGGs)
    (hsend : P.sendsIn (esS.g.epoch P + 1) = true) (hb_sc' : sc'.b = true) (hb_sp' : sp'.b = false)
    (hcka' : localCKA moT 1 (esS.g.epoch P) = false →
      sc'.st P = γP' ∧ sc'.epoch P = esS.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esS.g.epoch P ∧ sc'.lastMsg = some Tm)
    (hprng_before : esS.g.epoch P + 1 < t → ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 < (moT).tH)) = true →
      sp'.σ = (prng.up (esS.g.st P).root Im).1 ∧ sp'.corr = true ∧ sp'.prng = false ∧ sp'.prf = false)
    (hprng_after : esS.g.epoch P + 1 < t → ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 < (moT).tH)) = false →
      sp'.σ = (prng.up (esS.g.st P).root Im).1 ∧ sp'.corr = false ∧ sp'.prng = false ∧ (esS.g.epoch P + 1 + 1 < t → sp'.prf = false))
    (hprng_at : esS.g.epoch P + 1 = t → ((some (l - 1)).isSome && decide (t = (moT).tH)) = false →
      sp'.σ = (esS.g.st P).root ∧ sp'.corr = false ∧ sp'.prng = false) :
    let m := esS.g.epoch P + 1; let p := prng.up (esS.g.st P).root Im
    let σP' := if knownRoot moT m then some p.1 else none
    let resC := resCS fs moT l P m γP' Tm Im p esS.h
    let resP : Option (Γ × T × Option Sig × SS) × PRNGState T Sig K :=
      (some (γP', Tm, σP', fs.initSender p.2), { cache := Function.update esP.h.cache m (some (Tm, σP', p.2)) })
    𝒟[rCS (k (postSendCS fs Δ_off P m_msg bad esS resC).1) (postSendCS fs Δ_off P m_msg bad esS resC).2 sc'] {true} ≤
      𝒟[rPS (k (postSendP fs Δ_off P m_msg bad esP resP).1) (postSendP fs Δ_off P m_msg bad esP resP).2 sp'] {true} := by
  intro m p σP' resC resP
  have hepP : esP.g.epoch P = esS.g.epoch P := congrFun (eraseSt_epoch hS.g_eq) P
  let fe := fs.send (fs.initSender p.2) (m, some Tm) m_msg
  have hS' := hS.record_new_epoch P bad γP' Tm Im fe.1 m_msg fe.2 sc' sp' hsend hb_sc' hb_sp' hcka' hprng_before hprng_after hprng_at
  dsimp only [resC, resCS, resP, postSendCS, postSendP]; simp only [hepP, m]
  exact ih (some ((m, some Tm), fe.2)) _ _ _ _ hS'

private theorem startSendP_coins_le
    (hvalid : SM.lastLeakGuessAdmissible (2 + Δ_off) (some (l - 1)) t = true)
    (P : Party) (m_msg : M) (bad : Bool) (k : Option (Header T × E) → CompDF)
    {esS : EStS} {sc : CKAGs} {esP : EStP} {sp : PRNGGs}
    (hS : Sync esS sc esP sp)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (coins : CCoins) (sc' : CKAGs) (hsend : P.sendsIn (esS.g.epoch P + 1) = true)
    (hnot_tH : ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 = (moT).tH)) = false) (hb_sc' : sc'.b = true)
    (hcka' : localCKA moT 1 (esS.g.epoch P) = false →
      sc'.st P = (cka.send (esP.g.st P).γ coins).1 ∧ sc'.epoch P = esS.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esS.g.epoch P ∧
      sc'.lastMsg = some (cka.send (esP.g.st P).γ coins).2.1) :
    let m := esS.g.epoch P + 1
    let c_cka := cka.send (esP.g.st P).γ coins
    let p := prng.up (esS.g.st P).root c_cka.2.2
    let outC := postSendCS fs Δ_off P m_msg bad esS (resCS fs moT l P m c_cka.1 c_cka.2.1 c_cka.2.2 p esS.h)
    𝒟[rCS (k outC.1) outC.2 sc'] {true} ≤
      𝒟[(simulateQ pIm ((startSendP_body cka prng fs moT m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp >>=
        fun out => let outP := postSendP fs Δ_off P m_msg bad esP out.1; rPS (k outP.1) outP.2 out.2] {true} := by
  intro m c_cka p outC
  obtain ⟨_, hmax0, hroot0⟩ := hS.ping_pong_synced P hsend
  have hroot_max : (esS.g.st (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B)))).root = (esS.g.st P).root := by
    rcases party_eq_or_eq_other (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B))) P with hEq | hEq <;> simp [hEq, hroot0]
  have hfin : ∀ sp' : PRNGGs,
      (simulateQ pIm ((startSendP_body cka prng fs moT m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp =
        pure ((some (c_cka.1, c_cka.2.1, if knownRoot moT m then some p.1 else none, fs.initSender p.2),
          ({ cache := Function.update esP.h.cache m (some (c_cka.2.1, if knownRoot moT m then some p.1 else none, p.2)) } : PRNGState T Sig K)), sp') →
      sp'.b = false →
      (m < t → ((some (l - 1)).isSome && decide (m < (moT).tH)) = true →
        sp'.σ = p.1 ∧ sp'.corr = true ∧ sp'.prng = false ∧ sp'.prf = false) →
      (m < t → ((some (l - 1)).isSome && decide (m < (moT).tH)) = false →
        sp'.σ = p.1 ∧ sp'.corr = false ∧ sp'.prng = false ∧ (m + 1 < t → sp'.prf = false)) →
      (m = t → ((some (l - 1)).isSome && decide (t = (moT).tH)) = false →
        sp'.σ = (esS.g.st P).root ∧ sp'.corr = false ∧ sp'.prng = false) →
      𝒟[rCS (k outC.1) outC.2 sc'] {true} ≤
        𝒟[(simulateQ pIm ((startSendP_body cka prng fs moT m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp >>=
          fun out => let outP := postSendP fs Δ_off P m_msg bad esP out.1; rPS (k outP.1) outP.2 out.2] {true} := by
    intro sp' hP hb' h1 h2 h3; rw [hP, pure_bind]
    exact ih_postSend_new cka prng fs Δ_off b_auth qep l t P m_msg bad k hS ih
      c_cka.1 c_cka.2.1 c_cka.2.2 sc' sp' hsend hb_sc' hb' hcka' h1 h2 h3
  by_cases hgt_star : t < m
  · have hkr0 : knownRoot moT (esS.g.epoch P) = true := by simp [knownRoot, show t ≤ esS.g.epoch P by omega]
    have hkr_m : knownRoot moT m = true := by simp [knownRoot, show t ≤ m by omega]
    have hrootP0 : (esP.g.st P).root = some (esS.g.st P).root := by rw [hS.root_P P, hkr0]; rfl
    exact hfin sp (by simp [startSendP_body, rootPRNG, hgt_star, hrootP0, hkr_m, c_cka, p, StateT.run_pure, StateT.run_modify, simulateQ_pure])
      hS.b_P (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
  · by_cases heq_star : m = t
    · have hkr_m : knownRoot moT m = true := by simp [knownRoot, heq_star]
      have hnot_lt0 : ((some (l - 1)).isSome && decide (max (esS.g.epoch .A) (esS.g.epoch .B) < (moT).tH)) = false := by
        rw [hmax0]; have : (moT).tH + Δ_off ≤ t := tH_le_tStar_of_validGuess moT Δ_off hvalid (by simp)
        simp only [Option.isSome_some, Bool.true_and, decide_eq_false_iff_not] at hnot_tH ⊢; omega
      obtain ⟨hσ, hcorr, hprng, _⟩ := hS.baseSync.prng_after_tH
        (by change max (esS.g.epoch .A) (esS.g.epoch .B) < t; rw [hmax0]; omega) hnot_lt0
      change sp.σ = (esS.g.st (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B)))).root at hσ
      rw [hroot_max] at hσ
      have hnot_tH_star : ¬ (t = (moT).tH) := fun h => by
        have h1 : m = (moT).tH := heq_star.trans h
        simp [m, h1] at hnot_tH
      exact hfin { sp with prf := true }
        (by simp [startSendP_body, rootPRNG, heq_star, hnot_tH_star, liftP, PRFPRNG.challPrfQuery, pImpl, PRFPRNG.oracleImpl,
          PRFPRNG.challPrfImpl, knownRoot, hcorr, hprng, hS.b_P, hσ, c_cka, p, simulateQ_bind, simulateQ_query, simulateQ_pure,
          map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify, bind_assoc])
        hS.b_P (fun _ => by omega) (fun _ => by omega) (fun _ _ => ⟨hσ, hcorr, hprng⟩)
    · have hlt0 : max (esS.g.epoch .A) (esS.g.epoch .B) < t := by omega
      by_cases hlt_tH : ((moT).tL.isSome && decide (m < (moT).tH)) = true
      · have hkr_m : knownRoot moT m = true := by simp [knownRoot, show m < (moT).tH by simpa using hlt_tH]
        have hlt_tH0 : ((some (l - 1)).isSome && decide (max (esS.g.epoch .A) (esS.g.epoch .B) < (moT).tH)) = true := by
          rw [hmax0]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt_tH ⊢; exact ⟨hlt_tH.1, by omega⟩
        obtain ⟨hσ, hcorr, hprng, hprf⟩ := hS.baseSync.prng_before_tH hlt0 hlt_tH0
        change sp.σ = (esS.g.st (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B)))).root at hσ
        rw [hroot_max] at hσ
        exact hfin { sp with σ := p.1, corr := true }
          (by simp [startSendP_body, rootPRNG, processCorr, hgt_star, heq_star,
            show ¬ (m = (moT).tH) by simpa [m] using hnot_tH,
            show m < (moT).tH by simpa using hlt_tH,
            liftP, PRFPRNG.processQuery, PRFPRNG.corrQuery, pImpl, PRFPRNG.oracleImpl, PRFPRNG.processImpl, PRFPRNG.corrImpl,
            PRFPRNG.samIfNec, hcorr, hprng, hprf, hσ, hkr_m, c_cka, p, simulateQ_bind, simulateQ_query, simulateQ_pure,
            map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify])
          hS.b_P (fun _ _ => ⟨rfl, rfl, hprng, hprf⟩)
          (fun _ h => by change ((moT).tL.isSome && decide (m < (moT).tH)) = false at h; rw [hlt_tH] at h; cases h) (fun _ => by omega)
      · simp only [Bool.not_eq_true] at hlt_tH
        have hkr_m : knownRoot moT m = false := by
          simp [knownRoot, show ¬ (m < (moT).tH) by simpa using hlt_tH, show ¬ t ≤ m by omega]
        have hlt_tH0 : ((some (l - 1)).isSome && decide (max (esS.g.epoch .A) (esS.g.epoch .B) < (moT).tH)) = false := by
          rw [hmax0]; simp only [Option.isSome_some, Bool.true_and,
              decide_eq_false_iff_not] at hnot_tH hlt_tH ⊢; omega
        obtain ⟨hσ, hcorr, hprng, hprf0⟩ := hS.baseSync.prng_after_tH hlt0 hlt_tH0
        change sp.σ = (esS.g.st (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B)))).root at hσ
        rw [hroot_max] at hσ
        have hprf : sp.prf = false := hprf0 (by change max (esS.g.epoch .A) (esS.g.epoch .B) + 1 < t; rw [hmax0]; omega)
        exact hfin { sp with σ := p.1, corr := false }
          (by simp [startSendP_body, rootPRNG, hgt_star, heq_star,
            show ¬ (m = (moT).tH) by simpa [m] using hnot_tH,
            show ¬ (m < (moT).tH) by simpa using hlt_tH,
            liftP, PRFPRNG.processQuery, pImpl, PRFPRNG.oracleImpl, PRFPRNG.processImpl, PRFPRNG.samIfNec,
            hcorr, hprng, hprf, hσ, hkr_m, c_cka, p, simulateQ_bind, simulateQ_query, simulateQ_pure,
            map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify])
          hS.b_P (fun _ h => by change ((moT).tL.isSome && decide (m < (moT).tH)) = true at h; rw [hlt_tH] at h; cases h)
          (fun _ _ => ⟨rfl, rfl, hprng, fun _ => hprf⟩) (fun _ => by omega)

private theorem startSendP_chall_le
    (hvalid : SM.lastLeakGuessAdmissible (2 + Δ_off) (some (l - 1)) t = true)
    (P : Party) (m_msg : M) (k : Option (Header T × E) → CompDF)
    {esS : EStS} {sc : CKAGs} {esP : EStP} {sp : PRNGGs}
    (hS : Sync esS sc esP sp)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (coins : CCoins) (sc' : CKAGs) (hsend : P.sendsIn (esS.g.epoch P + 1) = true)
    (htH : ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 = (moT).tH)) = true) (hb_sc' : sc'.b = true)
    (hcka' : localCKA moT 1 (esS.g.epoch P) = false →
      sc'.st P = (cka.send (esP.g.st P).γ coins).1 ∧ sc'.epoch P = esS.g.epoch P + 1 ∧
      sc'.st P.other = (esP.g.st P.other).γ ∧ sc'.epoch P.other = esS.g.epoch P ∧
      sc'.lastMsg = some (cka.send (esP.g.st P).γ coins).2.1) :
    let m := esS.g.epoch P + 1; let c_cka := cka.send (esP.g.st P).γ coins
    𝒟[($ᵗ I : ProbComp I) >>= fun I₁ =>
        let outC := postSendCS fs Δ_off P m_msg false esS
          (resCS fs moT l P m c_cka.1 c_cka.2.1 I₁ (prng.up (esS.g.st P).root I₁) esS.h)
        rCS (k outC.1) outC.2 sc'] {true} ≤
      𝒟[(simulateQ pIm ((startSendP_body cka prng fs moT m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp >>=
        fun out => let outP := postSendP fs Δ_off P m_msg false esP out.1; rPS (k outP.1) outP.2 out.2] {true} := by
  intro m c_cka
  obtain ⟨_, hmax0, hroot0⟩ := hS.ping_pong_synced P hsend
  have hroot_max : (esS.g.st (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B)))).root = (esS.g.st P).root := by
    rcases party_eq_or_eq_other (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B))) P with hEq | hEq <;> simp [hEq, hroot0]
  obtain ⟨htL_some, hm_tH⟩ : (moT).tL.isSome = true ∧ m = (moT).tH := by simpa [m, Bool.and_eq_true, decide_eq_true_eq] using htH
  have hm_le_star : m ≤ t := by have : (moT).tH + Δ_off ≤ t := tH_le_tStar_of_validGuess moT Δ_off hvalid htL_some; omega
  have hgt_star : ¬ t < m := by omega
  have hlt_tH0 : ((some (l - 1)).isSome && decide (max (esS.g.epoch .A) (esS.g.epoch .B) < (moT).tH)) = true := by
    rw [hmax0]; simp [show esS.g.epoch P < (moT).tH by omega]
  obtain ⟨hσ, _, hprng, hprf⟩ := hS.baseSync.prng_before_tH
    (by change max (esS.g.epoch .A) (esS.g.epoch .B) < t; rw [hmax0]; omega) hlt_tH0
  change sp.σ = (esS.g.st (Party.senderOf (max (esS.g.epoch .A) (esS.g.epoch .B)))).root at hσ
  rw [hroot_max] at hσ
  have hfin : ∀ spF : I → PRNGGs,
      (simulateQ pIm ((startSendP_body cka prng fs moT m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp =
        ($ᵗ I : ProbComp I) >>= (fun I₁ =>
          let p := prng.up (esS.g.st P).root I₁; let σP' := if knownRoot moT m then some p.1 else none
          pure ((some (c_cka.1, c_cka.2.1, σP', fs.initSender p.2),
            { cache := Function.update esP.h.cache m (some (c_cka.2.1, σP', p.2)) }), spF I₁)) →
      (∀ I₁, (spF I₁).b = false) →
      (∀ I₁, m < t → ((some (l - 1)).isSome && decide (m < (moT).tH)) = true →
        (spF I₁).σ = (prng.up (esS.g.st P).root I₁).1 ∧ (spF I₁).corr = true ∧
        (spF I₁).prng = false ∧ (spF I₁).prf = false) →
      (∀ I₁, m < t → ((some (l - 1)).isSome && decide (m < (moT).tH)) = false →
        (spF I₁).σ = (prng.up (esS.g.st P).root I₁).1 ∧ (spF I₁).corr = false ∧
        (spF I₁).prng = false ∧ (m + 1 < t → (spF I₁).prf = false)) →
      (∀ I₁, m = t → ((some (l - 1)).isSome && decide (t = (moT).tH)) = false →
        (spF I₁).σ = (esS.g.st P).root ∧ (spF I₁).corr = false ∧ (spF I₁).prng = false) →
      𝒟[($ᵗ I : ProbComp I) >>= fun I₁ =>
          let outC := postSendCS fs Δ_off P m_msg false esS
            (resCS fs moT l P m c_cka.1 c_cka.2.1 I₁ (prng.up (esS.g.st P).root I₁) esS.h)
          rCS (k outC.1) outC.2 sc'] {true} ≤
        𝒟[(simulateQ pIm ((startSendP_body cka prng fs moT m (esP.g.st P).γ (esP.g.st P).root coins).run esP.h)).run sp >>=
          fun out => let outP := postSendP fs Δ_off P m_msg false esP out.1; rPS (k outP.1) outP.2 out.2] {true} := by
    intro spF hP hb' h1 h2 h3; rw [hP, bind_assoc]
    refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun I₁ _ => ?_
    rw [pure_bind]
    exact ih_postSend_new cka prng fs Δ_off b_auth qep l t P m_msg false k hS ih
      c_cka.1 c_cka.2.1 I₁ sc' (spF I₁) hsend hb_sc' (hb' I₁) hcka' (h1 I₁) (h2 I₁) (h3 I₁)
  by_cases heq_star : m = t
  · have hstar_eq_tH : (moT).tH = t := hm_tH.symm.trans heq_star
    exact hfin (fun I₁ => { sp with σ := (prng.up (esS.g.st P).root I₁).1, corr := true, prng := true })
      (by simp [startSendP_body, rootPRNG, heq_star, hstar_eq_tH, liftP, PRFPRNG.challPrngQuery, PRFPRNG.corrQuery,
        pImpl, PRFPRNG.oracleImpl, PRFPRNG.challPrngImpl, PRFPRNG.corrImpl, PRFPRNG.samIfNec, knownRoot, hprf,
        hS.b_P, hσ, c_cka, simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp,
        StateT.run_bind, StateT.run_pure, StateT.run_modify, bind_assoc])
      (fun _ => hS.b_P) (fun _ _ => by omega) (fun _ _ => by omega)
      (fun _ _ h => by simp [hstar_eq_tH] at h)
  · have hlt_tH : ((moT).tL.isSome && decide (m < (moT).tH)) = false := by simp [hm_tH]
    have hkr_m : knownRoot moT m = false := by simp [knownRoot, ← hm_tH, show ¬ t ≤ m by omega]
    exact hfin (fun I₁ => { sp with σ := (prng.up (esS.g.st P).root I₁).1, corr := false })
      (by simp [startSendP_body, rootPRNG, hgt_star, heq_star, ← hm_tH, liftP, PRFPRNG.processQuery,
        pImpl, PRFPRNG.oracleImpl, PRFPRNG.processImpl, PRFPRNG.samIfNec, hprng, hprf, hσ, hkr_m, c_cka,
        simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify, bind_assoc])
      (fun _ => hS.b_P)
      (fun _ _ h => by change ((moT).tL.isSome && decide (m < (moT).tH)) = true at h; rw [hlt_tH] at h; cases h)
      (fun _ _ _ => ⟨rfl, rfl, hprng, fun _ => hprf⟩) (fun _ _ => by omega)

private theorem step_transmitE_le
    (hl : 1 ≤ l) (hvalid : SM.lastLeakGuessAdmissible (2 + Δ_off) (some (l - 1)) t = true)
    (P : Party) (m_msg : M) (r : Option CCoins)
    (esS : EStS) (sc : CKAGs) (esP : EStP) (sp : PRNGGs)
    (k : Option (Header T × E) → CompDF)
    (ih : ∀ r esS' sc' esP' sp', Sync esS' sc' esP' sp' → 𝒟[rCS (k r) esS' sc'] {true} ≤ 𝒟[rPS (k r) esP' sp'] {true})
    (hS : Sync esS sc esP sp) :
    𝒟[sCS (.inr (.inl (.inl (.inl (.inl (.inl (P, m_msg, r))))))) esS sc >>= fun res => rCS (k res.1.1) res.1.2 res.2] {true} ≤
    𝒟[sPS (.inr (.inl (.inl (.inl (.inl (.inl (P, m_msg, r))))))) esP sp >>= fun res => rPS (k res.1.1) res.1.2 res.2] {true} := by
  let q : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain := .inr (.inl (.inl (.inl (.inl (.inl (P, m_msg, r))))))
  have hP_eq : sPS q esP sp = stepP cka prng fs Δ_off qep moT (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esP sp := rfl
  have hwin := eraseSt_win hS.g_eq
  have hepP : esP.g.epoch P = esS.g.epoch P := congrFun (eraseSt_epoch hS.g_eq) P
  have hnoop : sCS q esS sc = pure ((none, esS), sc) →
      stepP cka prng fs Δ_off qep moT (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esP sp = pure ((none, esP), sp) →
      𝒟[sCS q esS sc >>= fun res => rCS (k res.1.1) res.1.2 res.2] {true} ≤
      𝒟[sPS q esP sp >>= fun res => rPS (k res.1.1) res.1.2 res.2] {true} :=
    fun hC hP => by rw [hC, hP_eq, hP, pure_bind, pure_bind]; exact ih none esS sc esP sp hS
  by_cases hwin0 : esS.g.win = true
  · exact hnoop (by simp [q, stepCS, implEDFG, transmitE, hS.abort_C, hwin0])
      (by simp [stepP, implE, transmitE, hS.abort_P, hwin, hwin0])
  · simp only [Bool.not_eq_true] at hwin0
    by_cases hsend : P.sendsIn (esS.g.epoch P + 1) = true
    · by_cases hqep : qep < esS.g.epoch P + 1
      · have hqep_le : qep ≤ esS.g.epoch P := by omega
        exact hnoop (by simp [q, stepCS, implEDFG, transmitE, SM.GameState.epMgmt, hS.abort_C, hwin0, hsend, hqep_le])
          (by simp [stepP, implE, transmitE, SM.GameState.epMgmt, hS.abort_P, hwin, hwin0, hepP, hsend, hqep_le])
      · have hld := eraseSt_leakDoom hS.g_eq (eraseSt_epMgmtNew hS.g_eq (2 + Δ_off) P r.isSome) (moT).policy
        by_cases hdoom : (moT).policy.leakDoom esS.g (epMgmtNew esS.g (2 + Δ_off) P r.isSome)
        · have hdoom' : (⟨true, some (l - 1), t⟩ : Policy).leakDoom esS.g (epMgmtNew esS.g (2 + Δ_off) P r.isSome) = true := hdoom
          rw [show sCS q esS sc = pure ((none, { esS with abort := true }), sc) by
              simp [q, stepCS, implEDFG, transmitE, abortE, epMgmt_eq_epMgmtNew esS.g (2 + Δ_off) qep P r.isSome hsend hqep,
                hS.abort_C, hwin0, hdoom', StateT.run_modify], pure_bind]
          exact runCS_abort_le cka prng fs Δ_off b_auth qep l t (k none) rfl _
        · simp only [Bool.not_eq_true] at hdoom
          rw [stepCS_transmit_new cka prng fs Δ_off b_auth qep l t P m_msg r esS sc hS.abort_C hwin0 (hS.id_C P) (hS.tcur_C P) hsend hqep hdoom,
            hP_eq, stepP_transmit_new cka prng fs Δ_off qep moT P m_msg r esP sp hS.abort_P (by rw [hwin, hwin0])
              (hS.id_P P) (by rw [hS.tcur_P P, hepP]) (by rw [hepP]; exact hsend) (by rw [hepP]; exact hqep) (by rw [hld, hdoom]),
            bind_assoc, bind_assoc]
          let m := esS.g.epoch P + 1
          have htH_mo : (moT).tH = l + 1 := by simp [Mode.tH, healEpoch]; omega
          have hloc_eq : ∀ e, localCKA moT 1 e = decide (l + 2 ≤ e) := fun e => by
            change (Option.isNone (some (l - 1)) || decide ((moT).tH + 1 ≤ e)) = decide (l + 2 ≤ e)
            rw [htH_mo]
            rfl
          by_cases hloc : localCKA moT 1 (esS.g.epoch P)
          · have hloc_m := localCKA_mono moT 1 hloc (Nat.le_succ _)
            have hloc_le : l + 2 ≤ esS.g.epoch P := by rw [hloc_eq, decide_eq_true_eq] at hloc; exact hloc
            have hnot_tH : ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 = (moT).tH)) = false := by rw [htH_mo]; simp; omega
            have hγC : (esS.g.st P).γ = some (esP.g.st P).γ := by rw [hS.γ_C P, hloc]; rfl
            cases r with
            | some coins =>
              simp only [Option.isSome_some, hooksCKAShifted, cacheCShifted, hγC, pure_bind, hepP,
                  startSendP_some_eq]
              simpa [resCS, m, hloc_m, show ¬ (m + 1 ≤ l) by omega] using
                startSendP_coins_le cka prng fs Δ_off b_auth qep l t hvalid P m_msg true k hS ih coins sc hsend hnot_tH hS.b_C (fun h => by rw [h] at hloc; cases hloc)
            | none =>
              have hC : (simulateQ cIm (((hkCS).startSend (epMgmtNew esS.g (2 + Δ_off) P false)
                  P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root none).run esS.h)).run sc =
                  ($ᵗ CCoins : ProbComp CCoins) >>= fun coins =>
                    let c_cka := cka.send (esP.g.st P).γ coins
                    pure (resCS fs moT l P m c_cka.1 c_cka.2.1 c_cka.2.2 (prng.up (esS.g.st P).root c_cka.2.2) esS.h, sc) := by
                simp [resCS, hooksCKAShifted, cacheCShifted, hγC, hloc_m, show ¬ (esS.g.epoch P + 1 < l) by omega, m,
                  StateT.run_bind, StateT.run_pure, StateT.run_modify, simulateQ_bind, simulateQ_pure, map_eq_bind_pure_comp, bind_assoc]
              simp only [Option.isSome_none]; rw [hC, hepP, startSendP_none_eq, bind_assoc, bind_assoc]
              refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
              rw [pure_bind, pure_bind]
              exact startSendP_coins_le cka prng fs Δ_off b_auth qep l t hvalid P m_msg false k hS ih coins sc hsend hnot_tH hS.b_C (fun h => by rw [h] at hloc; cases hloc)
          · simp only [Bool.not_eq_true] at hloc
            have hγC : (esS.g.st P).γ = none := by rw [hS.γ_C P, hloc]; rfl
            obtain ⟨hsc_stP, hsc_epP⟩ := hS.cka_st P (Or.inl hloc)
            obtain ⟨hsc_stO, hsc_epO⟩ := hS.cka_st P.other (Or.inr (by simpa using hloc))
            obtain ⟨hO_ep, _, _⟩ := hS.ping_pong_synced P hsend
            have hcanS : sc.canSend P = true := by simp [CKA.GameState.canSend, hsc_epP, hsc_epO, hO_ep, hsend]
            have hcka_after : ∀ coins, localCKA moT 1 (esS.g.epoch P) = false →
                let c := cka.send (esP.g.st P).γ coins; let sc' := sc.afterSend P c.1 c.2.1
                sc'.st P = c.1 ∧ sc'.epoch P = esS.g.epoch P + 1 ∧ sc'.st P.other = (esP.g.st P.other).γ ∧
                sc'.epoch P.other = esS.g.epoch P ∧ sc'.lastMsg = some c.2.1 := fun _ _ => by
              simp [CKA.GameState.afterSend, Party.other_ne, hsc_epP, hsc_stO, hsc_epO, hO_ep]
            cases r with
            | some coins =>
              by_cases hbad_ok : l < esS.g.epoch P + 2
              · simp [hooksCKAShifted, liftCShifted, CKA.sendWithAdversaryCoinsQuery, cImpl, CKA.oracleImpl,
                  CKA.sendWithAdversaryCoinsImpl, hγC, hcanS, hsc_epP, hbad_ok, simulateQ_bind, simulateQ_query,
                  simulateQ_pure, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, postSendCS]
                exact runCS_abort_le cka prng fs Δ_off b_auth qep l t (k none) rfl _
              · have hpre : m + 1 ≤ l := by omega
                have hnot_tH : ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 = (moT).tH)) = false := by rw [htH_mo]; simp; omega
                have hloc_m : localCKA moT 1 m = false := by rw [hloc_eq, decide_eq_false_iff_not]; omega
                let c_cka := cka.send (esP.g.st P).γ coins; let sc' := sc.afterSend P c_cka.1 c_cka.2.1
                have hall : sc'.allowCorr (l + 1) = true :=
                  allowCorr_afterSend_of_le c_cka.1 c_cka.2.1 (by rw [hsc_epP, hsc_epO, hO_ep]) (by rw [hsc_epP]; exact hpre)
                have hstP' : sc'.st P = c_cka.1 := by simp [sc', CKA.GameState.afterSend]
                have hC : (simulateQ cIm (((hkCS).startSend (epMgmtNew esS.g (2 + Δ_off) P true)
                    P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root (some coins)).run esS.h)).run sc =
                    pure (resCS fs moT l P m c_cka.1 c_cka.2.1 c_cka.2.2 (prng.up (esS.g.st P).root c_cka.2.2) esS.h, sc') := by
                  simp [resCS, hooksCKAShifted, cacheCShifted, setγPreShifted, liftCShifted, CKA.sendWithAdversaryCoinsQuery,
                    CKA.corrQuery, cImpl, CKA.oracleImpl, CKA.sendWithAdversaryCoinsImpl, CKA.corrImpl, hγC, hcanS,
                    hsc_epP, hsc_stP, hbad_ok, show ¬ (l < esS.g.epoch P) by omega, show esS.g.epoch P + 1 < l by omega,
                    hall, hstP', hloc_m, m, c_cka, sc', simulateQ_bind, simulateQ_query, simulateQ_pure,
                    map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify, StateT.run_set]
                simp only [Option.isSome_some]; rw [hC, pure_bind, pure_bind, hepP, startSendP_some_eq]
                exact startSendP_coins_le cka prng fs Δ_off b_auth qep l t hvalid P m_msg true k hS ih coins sc' hsend hnot_tH hS.b_C (hcka_after coins)
            | none =>
              by_cases heq_tH : esS.g.epoch P = l
              · have htH : ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 = (moT).tH)) = true := by rw [htH_mo]; simp [heq_tH]
                have hloc_l1 : localCKA moT 1 (l + 1) = false := by rw [hloc_eq, decide_eq_false_iff_not]; omega
                have hC : (simulateQ cIm (((hkCS).startSend (epMgmtNew esS.g (2 + Δ_off) P false)
                    P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root none).run esS.h)).run sc =
                    ($ᵗ CCoins : ProbComp CCoins) >>= fun coins => ($ᵗ I : ProbComp I) >>= fun I₁ =>
                      let c_cka := cka.send (esP.g.st P).γ coins
                      pure (resCS fs moT l P m c_cka.1 c_cka.2.1 I₁ (prng.up (esS.g.st P).root I₁) esS.h,
                        sc.afterSend P c_cka.1 c_cka.2.1) := by
                  simp [resCS, hooksCKAShifted, cacheCShifted, liftCShifted, CKA.challQuery, cImpl, CKA.oracleImpl, CKA.challImpl,
                    hγC, heq_tH, hcanS, hsc_epP, hsc_stP, hS.b_C, hloc_l1, m, simulateQ_bind, simulateQ_query, simulateQ_pure,
                    map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify, StateT.run_set, StateT.run_lift, bind_assoc]
                simp only [Option.isSome_none]; rw [hC, hepP, startSendP_none_eq, bind_assoc, bind_assoc]
                refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
                rw [bind_assoc]
                simpa [pure_bind] using startSendP_chall_le cka prng fs Δ_off b_auth qep l t hvalid P m_msg k hS ih coins
                  (sc.afterSend P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1) hsend htH hS.b_C (hcka_after coins)
              · have hnot_tH : ((some (l - 1)).isSome && decide (esS.g.epoch P + 1 = (moT).tH)) = false := by rw [htH_mo]; simp [heq_tH]
                have hC : (simulateQ cIm (((hkCS).startSend (epMgmtNew esS.g (2 + Δ_off) P false)
                    P (esS.g.epoch P + 1) (esS.g.st P).γ (esS.g.st P).root none).run esS.h)).run sc =
                    ($ᵗ CCoins : ProbComp CCoins) >>= fun coins =>
                      let c_cka := cka.send (esP.g.st P).γ coins
                      pure (resCS fs moT l P m c_cka.1 c_cka.2.1 c_cka.2.2 (prng.up (esS.g.st P).root c_cka.2.2) esS.h,
                        sc.afterSend P c_cka.1 c_cka.2.1) := by
                  have hstP' : ∀ coins, (sc.afterSend P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1).st P =
                      (cka.send (esP.g.st P).γ coins).1 := fun _ => by simp [CKA.GameState.afterSend]
                  by_cases hfin : l + 2 ≤ m
                  · have hloc_m : localCKA moT 1 m = true := by rw [hloc_eq, decide_eq_true_eq]; exact hfin
                    have hfin_sc : ∀ coins, (sc.afterSend P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1).finished 1 (l + 1) P = true :=
                      fun _ => finished_afterSend_of_ge _ _ (by rw [hsc_epP]; exact hfin)
                    simp [resCS, hooksCKAShifted, cacheCShifted, liftCShifted, CKA.sendQuery, CKA.corrQuery, cImpl, CKA.oracleImpl,
                      CKA.sendImpl, CKA.corrImpl, hγC, heq_tH, hcanS, hsc_epP, hsc_stP, show l < esS.g.epoch P by omega,
                      show ¬ (esS.g.epoch P + 1 < l) by omega, hfin_sc, hstP', hloc_m, m, simulateQ_bind, simulateQ_query,
                      simulateQ_pure, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure, StateT.run_modify, StateT.run_set, StateT.run_lift, bind_assoc]
                  · have hloc_m : localCKA moT 1 m = false := by rw [hloc_eq, decide_eq_false_iff_not]; exact hfin
                    by_cases hpre : m + 1 ≤ l
                    · have hall : ∀ coins, (sc.afterSend P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1).allowCorr (l + 1) = true :=
                        fun _ => allowCorr_afterSend_of_le _ _ (by rw [hsc_epP, hsc_epO, hO_ep]) (by rw [hsc_epP]; exact hpre)
                      simp [resCS, hooksCKAShifted, cacheCShifted, setγPreShifted, liftCShifted, CKA.sendQuery, CKA.corrQuery, cImpl,
                        CKA.oracleImpl, CKA.sendImpl, CKA.corrImpl, hγC, heq_tH, hcanS, hsc_epP, hsc_stP,
                        show ¬ (l < esS.g.epoch P) by omega, show esS.g.epoch P + 1 < l by omega, hall, hstP', hloc_m, m,
                        simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, StateT.run_bind, StateT.run_pure,
                        StateT.run_modify, StateT.run_set, StateT.run_lift, bind_assoc]
                    · simp [resCS, hooksCKAShifted, cacheCShifted, liftCShifted, CKA.sendQuery, cImpl, CKA.oracleImpl, CKA.sendImpl,
                        hγC, heq_tH, hcanS, hsc_epP, hsc_stP, show ¬ (l < esS.g.epoch P) by omega, show ¬ (esS.g.epoch P + 1 < l) by omega,
                        hloc_m, m, simulateQ_bind, simulateQ_query, simulateQ_pure, map_eq_bind_pure_comp, StateT.run_bind,
                        StateT.run_pure, StateT.run_modify, StateT.run_set, StateT.run_lift, bind_assoc]
                simp only [Option.isSome_none]; rw [hC, hepP, startSendP_none_eq, bind_assoc, bind_assoc]
                refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun coins _ => ?_
                rw [pure_bind, pure_bind]
                exact startSendP_coins_le cka prng fs Δ_off b_auth qep l t hvalid P m_msg false k hS ih coins
                  (sc.afterSend P (cka.send (esP.g.st P).γ coins).1 (cka.send (esP.g.st P).γ coins).2.1) hsend hnot_tH hS.b_C (hcka_after coins)
    · simp only [Bool.not_eq_true] at hsend
      have hidxP : esP.g.idx P = esS.g.idx P := congrFun (eraseSt_idx hS.g_eq) P
      have hsend0 := sendsIn_of_succ_false hsend
      by_cases hqep : qep < esS.g.epoch P
      · exact hnoop (by simp [q, stepCS, implEDFG, transmitE, SM.GameState.epMgmt, hS.abort_C, hwin0, hsend, hqep])
          (by simp [stepP, implE, transmitE, SM.GameState.epMgmt, hS.abort_P, hwin, hwin0, hepP, hsend, hqep])
      · have hld := eraseSt_leakDoom hS.g_eq hS.g_eq (moT).policy
        by_cases hdoom : (moT).policy.leakDoom esS.g esS.g
        · have hdoom' : (⟨true, some (l - 1), t⟩ : Policy).leakDoom esS.g esS.g = true := hdoom
          rw [show sCS q esS sc = pure ((none, { esS with abort := true }), sc) by
              simp [q, stepCS, implEDFG, transmitE, abortE, SM.GameState.epMgmt, hS.abort_C, hwin0, hsend,
                  hqep, hdoom', StateT.run_modify], pure_bind]
          exact runCS_abort_le cka prng fs Δ_off b_auth qep l t (k none) rfl _
        · simp only [Bool.not_eq_true] at hdoom
          have hdoom' : (⟨true, some (l - 1), t⟩ : Policy).leakDoom esS.g esS.g = false := hdoom
          have hvSP := hS.vS_eq P; have hTcurP := hS.Tcur_eq P
          cases hvS : (esS.g.st P).vS with
          | none =>
            have hstC : ({ esS.g.st P with vS := none } : VP (Option Γ) T Sig SS RS) = esS.g.st P := by rcases h : esS.g.st P with ⟨_, _, _, _, _, _, _⟩; rw [h] at hvS; subst hvS; rfl
            have hstP : ({ esP.g.st P with vS := none } : VP Γ T (Option Sig) SS RS) = esP.g.st P := by have h0 := hvSP.trans hvS; rcases h : esP.g.st P with ⟨_, _, _, _, _, _, _⟩; rw [h] at h0; subst h0; rfl
            let c : Header T × E := ((esS.g.epoch P, (esS.g.st P).curCkaMsg), default)
            let rcd : SM.Record M (Header T × E) := ⟨⟨P, esS.g.epoch P, esS.g.idx P + 1⟩, m_msg, c⟩
            rw [show sCS q esS sc = pure ((some c, { esS with g := esS.g.record (2 + Δ_off) P (esS.g.st P) rcd false }), sc) by
                simp [q, stepCS, implEDFG, transmitE, vSend, SM.GameState.epMgmt, hS.abort_C, hwin0,
                    hsend, hqep, hdoom', hS.id_C P, hS.tcur_C P, hvS, c, rcd, StateT.run_pure, StateT.run_modify],
              hP_eq, show stepP cka prng fs Δ_off qep moT (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esP sp =
                pure ((some c, { esP with g := esP.g.record (2 + Δ_off) P (esP.g.st P) rcd false }), sp) by
                simp [stepP, implE, transmitE, vSend, SM.GameState.epMgmt, hS.abort_P, hwin, hwin0, hepP,
                    hidxP, hld, hsend, hqep, hdoom, hS.id_P P, hS.tcur_P P, hvSP, hvS, hTcurP, c, rcd, StateT.run_pure, StateT.run_modify],
              pure_bind, pure_bind, ← hstC, ← hstP]
            exact ih (some c) _ _ _ _ (hS.record_same_epoch P none m_msg default hsend0)
          | some v =>
            let fe := fs.send v (esS.g.epoch P, (esS.g.st P).curCkaMsg) m_msg
            let c : Header T × E := ((esS.g.epoch P, (esS.g.st P).curCkaMsg), fe.2)
            let rcd : SM.Record M (Header T × E) := ⟨⟨P, esS.g.epoch P, esS.g.idx P + 1⟩, m_msg, c⟩
            rw [show sCS q esS sc = pure ((some c, { esS with g := esS.g.record (2 + Δ_off) P { esS.g.st P with vS := some fe.1 } rcd false }), sc) by
                simp [q, stepCS, implEDFG, transmitE, vSend, hooksCKAShifted, SM.GameState.epMgmt,
                    hS.abort_C, hwin0, hsend, hqep, hdoom', hS.id_C P, hS.tcur_C P, hvS, fe, c, rcd, StateT.run_pure, StateT.run_modify],
              hP_eq, show stepP cka prng fs Δ_off qep moT (.inr (.inl (.inl (.inl (.inl (P, m_msg, r)))))) esP sp =
                pure ((some c, { esP with g := esP.g.record (2 + Δ_off) P { esP.g.st P with vS := some fe.1 } rcd false }), sp) by
                simp [stepP, implE, transmitE, vSend, SM.GameState.epMgmt, hS.abort_P, hwin, hwin0, hepP,
                    hidxP, hld, hsend, hqep, hdoom, hS.id_P P, hS.tcur_P P, hvSP, hvS, hTcurP, fe, c, rcd, StateT.run_pure, StateT.run_modify],
              pure_bind, pure_bind]
            exact ih (some c) _ _ _ _ (hS.record_same_epoch P (some fe.1) m_msg fe.2 hsend0)

private theorem runCS_le_runPS
    (hl : 1 ≤ l) (hvalid : SM.lastLeakGuessAdmissible (2 + Δ_off) (some (l - 1)) t = true)
    (oa : CompDF) {esS : EStS} {sc : CKAGs} {esP : EStP} {sp : PRNGGs}
    (hS : Sync esS sc esP sp) :
    𝒟[rCS oa esS sc] {true} ≤ 𝒟[rPS oa esP sp] {true} := by
  induction oa using OracleComp.inductionOn generalizing esS sc esP sp with
  | pure b' =>
    have hauth : authOut (2 + Δ_off) (moT).policy esS = authOut (2 + Δ_off) (moT).policy esP := by
      simp [authOut, hS.abort_C, hS.abort_P, eraseSt_win hS.g_eq, eraseSt_authOK hS.g_eq]
    dsimp only [Mode.policy] at hauth
    simp [runCS, runPS, hauth]
  | query_bind q k ih =>
    rw [show rCS (liftM (OracleSpec.query q) >>= k) esS sc = sCS q esS sc >>= fun r => rCS (k r.1.1) r.1.2 r.2 by simp [runCS, stepCS, StateT.run_bind],
      show rPS (liftM (OracleSpec.query q) >>= k) esP sp = sPS q esP sp >>= fun r => rPS (k r.1.1) r.1.2 r.2 by simp [runPS, stepPS, simulateQ_bind, StateT.run_bind]]
    rcases q with n | (((((⟨P, m_msg, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
    · have hC : sCS (.inl n) esS sc = (fun u => ((u, esS), sc)) <$> (query (spec := unifSpec) n : ProbComp (Fin (n + 1))) := by
        simp [stepCS, implEDFG, coinsE, cImpl, map_eq_bind_pure_comp, simulateQ_bind, simulateQ_query,
            bind_assoc]
      have hP : sPS (.inl n) esP sp = stepP cka prng fs Δ_off qep moT (.inl n) esP sp := rfl
      rw [hC, hP, stepP_coinsE, bind_map_left, bind_map_left]
      exact OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true) fun u _ => ih u hS
    · exact step_transmitE_le cka prng fs Δ_off b_auth qep l t hl hvalid P m_msg r esS sc esP sp k (fun r _ _ _ _ h => ih r h) hS
    · have hC : sCS (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) esS sc = pure ((none, esS), sc) := by
        simp only [stepCS, implEDFG, QueryImpl.add_apply, challE, SM.Config.auth, Bool.not_false,
            Bool.or_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
        split <;> [simp; split <;> simp]
      have hP : sPS (.inr (.inl (.inl (.inl (.inl (.inr (P, m₀, m₁, r))))))) esP sp =
          stepP cka prng fs Δ_off qep moT (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) esP sp := rfl
      rw [hC, hP, stepP_challE cka prng fs Δ_off qep moT rfl, pure_bind, pure_bind]; exact ih none hS
    · exact step_deliverE_le cka prng fs Δ_off b_auth qep l t P c esS sc esP sp k (fun r _ _ _ _ h => ih r h) hS
    · exact step_injectE_le cka prng fs Δ_off b_auth qep l t P c esS sc esP sp k (fun r _ _ _ _ h => ih r h) hS
    · exact step_corrE_le cka prng fs Δ_off b_auth qep l t P esS sc esP sp k (fun r _ _ _ _ h => ih r h) hS
    · exact step_deliverForgeE_le cka prng fs Δ_off b_auth qep l t P c c' esS sc esP sp k (fun r _ _ _ _ h => ih r h) hS

end StepLemmas

private def initES_S (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (kr : KR) (kc : KC) :
    EStateS Γ T Sig SS RS M E I :=
  let out := prng.up (prng.init kr) lam
  let vp := mkParties (T := T) (none : Option Γ) (none : Option Γ) out.1
    (fs.initSender out.2) (fs.initReceiver out.2)
  { g := { st := fun | .A => vp.1 | .B => vp.2, b := false }
    h := { base := {}, γPre := fun | .A => some (cka.initA kc) | .B => some (cka.initB kc) } }

private theorem syncSP_init (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δ_off l t : ℕ) (hl : 1 ≤ l)
    (hvg : SM.lastLeakGuessAdmissible (2 + Δ_off) (some (l - 1)) t = true) (kr : KR) (kc : KC) :
    SyncSP prng Δ_off l t (initES_S cka prng fs lam kr kc) (CKA.initState cka kc true)
      (initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc)
      (initSP prng lam (some (l - 1)) kr) := by
  have ht := validGuess_some_pos hvg
  have hloc0 : localCKA ⟨true, some (l - 1), t⟩ 1 0 = false := by simp [localCKA, Mode.tH, healEpoch]
  have hkr : knownRoot ⟨true, some (l - 1), t⟩ 0 = true := by simp [knownRoot, Mode.tH, healEpoch]
  exact
    { hl := hl
      baseSync :=
        { abort_C := rfl, abort_P := rfl, b_C := rfl, b_P := rfl, g_eq := rfl
          id_C := fun P => by cases P <;> rfl
          id_P := fun P => by cases P <;> rfl
          tcur_C := fun P => by cases P <;> rfl
          tcur_P := fun P => by cases P <;> rfl
          vS_eq := fun P => by cases P <;> rfl
          vR_eq := fun P => by cases P <;> rfl
          Tcur_eq := fun P => by cases P <;> rfl
          γ_C := fun P => by cases P <;> simp [initES_S, mkParties, hloc0]
          root_P := fun P => by cases P <;> simp [initES_P, initES_S, mkParties, hkr]
          cka_st := fun P _ => by cases P <;> exact ⟨rfl, rfl⟩
          trans_inv := fun r hr => by simp [initES_S] at hr
          comp_inv := fun pos hpos => by cases hpos
          epoch_S := rfl, cache_gt := fun _ _ => ⟨rfl, rfl⟩, ping_pong := Or.inl ⟨rfl, rfl⟩
          prng_before_tH := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
          prng_after_tH := fun _ h => by simp [initES_S, Mode.tH, healEpoch] at h
          prng_at_tStar := fun h => by change 0 = t at h; omega }
      g_eq := rfl
      comp_inv := fun _ h => by cases h
      γPre_eq := fun P _ => by cases P <;> rfl }

private def engRunGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (b_auth : Bool) (l : ℕ) (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (Δ_off qep maxSkip tStar : ℕ) (cfg : SM.Config M) (π : Policy)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS) (b : Bool)
    (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec (Option (Bool × EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)) := do
  let (vpOpt, h₁) ← init.run h₀
  match vpOpt with
  | none => return none
  | some (vpA, vpB) =>
    let es₀ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS :=
      { g := { st := fun | .A => vpA | .B => vpB, b := b }, h := h₁, abort := false }
    let res ← (simulateQ (implEDFG b_auth l hk Δ_off qep maxSkip tStar cfg π) A).run es₀
    return some res

private def authSimGen {ι : Type} {tspec : OracleSpec.{0, 0} ι} {HS Γv Sv SSv RSv : Type}
    (b_auth : Bool) (l : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    TComp tspec Bool := do
  let π : Policy := ⟨true, tL, tStar⟩
  let r ← engRunGen b_auth l hk Δ_off qep fs.maxSkip tStar (SM.Config.auth tStar) π init h₀ false A
  match r with
  | none => return false
  | some (_, es) => return authOut (2 + Δ_off) π es

private theorem lemma10_gen (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δ_off : ℕ) (b_auth : Bool)
    (qep l t : ℕ) (hl : 1 ≤ l) (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    let hkC := hooksCKAShifted cka prng fs l (tStarHook b_auth t)
    let hkP := hooksPRNG cka prng fs (moHook b_auth l t)
    𝒟[CKA.branch cka 1 (l + 1) true
        (authSimGen b_auth l fs Δ_off qep hkC (initCKAShifted cka prng fs lam l) {}
          (some (l - 1)) t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
        (authSimGen b_auth l fs Δ_off qep hkP
          (initPRNG cka prng fs lam (moHook b_auth l t)) {} (some (l - 1)) t A)] {true} := by
  intro hkC hkP
  by_cases hvg : SM.lastLeakGuessAdmissible (2 + Δ_off) (some (l - 1)) t = true
  · have hL : 𝒟[CKA.branch cka 1 (l + 1) true
        (authSimGen b_auth l fs Δ_off qep hkC (initCKAShifted cka prng fs lam l) {}
          (some (l - 1)) t A)] =
        𝒟[$ᵗ KC >>= fun kc => $ᵗ KR >>= fun kr =>
          runCS cka prng fs Δ_off b_auth qep l t A
            (initES_S cka prng fs lam kr kc) (CKA.initState cka kc true)] := by
      unfold CKA.branch authSimGen engRunGen initCKAShifted runCS initES_S
      simp only [hkC, hl, ↓reduceIte, liftCShifted, setγPreShifted, StateT.run'_eq, StateT.run_bind,
        StateT.run_lift, StateT.run_modify, StateT.run_pure, pure_bind, bind_assoc,
        simulateQ_bind, simulateQ_pure, AuthL9.simulateQ_sampleT_run, map_bind]
      refine evalDist_bind_congr _ _ _ fun kc => evalDist_bind_congr _ _ _ fun kr => ?_
      have hall := allowCorr_initState_of_one_le cka kc true hl
      have hstA : (CKA.initState cka kc true).st .A = cka.initA kc := rfl
      have hstB : (CKA.initState cka kc true).st .B = cka.initB kc := rfl
      have hγPre : Function.update (Function.update (fun _ : Party => (none : Option Γ)) .A
          (some (cka.initA kc))) .B (some (cka.initB kc)) =
          (fun | .A => some (cka.initA kc) | .B => some (cka.initB kc)) := by
        funext P; cases P <;> rfl
      simp only [CKA.corrQuery, AuthL9.simulateQ_query_eq, QueryImpl.add_apply, CKA.oracleImpl,
        CKA.corrImpl, hall, Bool.true_or, ↓reduceIte, StateT.run_bind, StateT.run_get,
        StateT.run_pure, pure_bind, hstA, hstB, hγPre, bind_pure_comp, map_pure]; rfl
    have hR : PRFPRNG.branch prng false
        (authSimGen b_auth l fs Δ_off qep hkP (initPRNG cka prng fs lam (moHook b_auth l t)) {}
          (some (l - 1)) t A) =
        ($ᵗ KR >>= fun kr => $ᵗ KC >>= fun kc =>
          runPS cka prng fs Δ_off b_auth qep l t A
            (initES_P cka prng fs lam (some (prng.up (prng.init kr) lam).1) kr kc)
            (initSP prng lam (some (l - 1)) kr)) := by
      unfold PRFPRNG.branch authSimGen engRunGen runPS initES_P
      change _ = _
      have hinit_mo : initPRNG cka prng fs lam (moHook b_auth l t) =
          initPRNG cka prng fs lam ⟨true, some (l - 1), t⟩ := rfl
      rw [hinit_mo]
      simp only [hkP, pImpl, StateT.run'_eq, StateT.run_bind, simulateQ_bind,
        initPRNG_run_some cka prng fs lam Δ_off (l - 1) t hvg, map_eq_bind_pure_comp,
        bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure, Function.comp_apply]; rfl
    rw [hL, hR, OracleComp.evalDist_bind_bind_swap ($ᵗ KR) ($ᵗ KC)]
    refine OracleComp.evalDist_bind_apply_mono_of_support _ _ _ (MeasurableSet.singleton true)
      fun kc _ => OracleComp.evalDist_bind_apply_mono_of_support _ _ _
        (MeasurableSet.singleton true) fun kr _ =>
        runCS_le_runPS cka prng fs Δ_off b_auth qep l t hl hvg A
          (syncSP_init cka prng fs lam Δ_off l t hl hvg kr kc)
  · have hvg_f : SM.lastLeakGuessAdmissible (2 + Δ_off) (some (l - 1)) t = false :=
      Bool.eq_false_iff.mpr hvg
    have hred : authSimGen b_auth l fs Δ_off qep hkC (initCKAShifted cka prng fs lam l) {}
          (some (l - 1)) t A =
        (engRunGen b_auth l hkC Δ_off qep fs.maxSkip t (Config.auth t) ⟨true, some (l - 1), t⟩
          (initCKAShifted cka prng fs lam l) {} false A >>= fun _ => pure false) := by
      dsimp only [authSimGen]; congr 1; funext r
      rcases r with _ | p
      · rfl
      · exact congrArg pure (AuthL10.authOut_of_validGuess_false (2 + Δ_off) _ hvg_f p.2)
    have hbranch : 𝒟[CKA.branch cka 1 (l + 1) true
        (authSimGen b_auth l fs Δ_off qep hkC (initCKAShifted cka prng fs lam l) {}
          (some (l - 1)) t A)] = 𝒟[(pure false : ProbComp Bool)] := by
      unfold CKA.branch; rw [hred]
      simp only [StateT.run'_eq, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
      exact AuthL10.evalDist_bind_false_of_support ($ᵗ KC) _ fun _ _ =>
        OracleComp.evalDist_bind_const _ _
    rw [hbranch]; simp

private theorem authSimGen_true_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv Sv SSv RSv : Type} (l : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) (Δ_off qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    authSimGen true l fs Δ_off qep hk init h₀ tL tStar A =
      authSimDFShiftedPaper l fs Δ_off qep hk init h₀ tL tStar A := by
  dsimp only [authSimGen, authSimDFShiftedPaper, engRunGen, engRunDFShiftedPaper]
  have hImpl : implEDFG true l hk Δ_off qep fs.maxSkip tStar (Config.auth tStar)
      ⟨true, tL, tStar⟩ = implEDFShiftedPaper l hk (2 + Δ_off) qep fs.maxSkip (Config.auth tStar)
      ⟨true, tL, tStar⟩ := by
    funext q; rcases q with _ | (((((_ | _) | _) | ⟨P, c⟩) | _) | ⟨P, c, c'⟩) <;>
      simp [implEDFG, implEDFShiftedPaper, injectEG, injectE, deliverForgeEG, deliverForgeE,
        postRecvInj, trivHook] <;> congr!
  rw [hImpl]; congr 1; funext r; cases r <;> rfl

private theorem authSimGen_false_zero_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {HS Γv Sv SSv RSv : Type} (l : ℕ) (fs : FSAEADScheme K SS RS (Header T) M E) (qep : ℕ)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (init : HM tspec HS (Option (VP Γv T Sv SSv RSv × VP Γv T Sv SSv RSv))) (h₀ : HS)
    (tL : Option ℕ) (tStar : ℕ) (A : DeliverForge.SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    authSimGen false l fs 0 qep hk init h₀ tL tStar A =
      authSimDFShiftedDir2Paper l fs qep hk init h₀ tL tStar A := by
  dsimp only [authSimGen, authSimDFShiftedDir2Paper, engRunGen, engRunDFShiftedDir2Paper]
  have hImpl : implEDFG false l hk 0 qep fs.maxSkip tStar (Config.auth tStar)
      ⟨true, tL, tStar⟩ = implEDFShiftedDir2Paper l hk qep fs.maxSkip tStar (Config.auth tStar)
      ⟨true, tL, tStar⟩ := by
    funext q; rcases q with _ | (((((_ | _) | _) | ⟨P, c⟩) | _) | ⟨P, c, c'⟩) <;>
      simp [implEDFG, implEDFShiftedDir2Paper, injectEG, injectEB1, deliverForgeEG,
        deliverForgeEB1, postRecvInj, trivHook, trivB1] <;> congr!
  rw [hImpl]; congr 1; funext r; cases r <;> rfl

end AuthL10ShiftedPaper

public section

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

/-- Shifted-paper Lemma 10 for `redCKAAuthDFShiftedPaper` and `redPRNGAuthDFShiftedPaper`. -/
theorem lemma10_df_shifted_paper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δ_off qep l t : ℕ) (hl : 1 ≤ l)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka 1 (l + 1) true
        (redCKAAuthDFShiftedPaper cka prng fs lam Δ_off qep l t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
        (redPRNGAuthDFShiftedPaper cka prng fs lam Δ_off qep l t A)] {true} := by
  have h := AuthL10ShiftedPaper.lemma10_gen cka prng fs lam Δ_off true qep l t hl A
  dsimp only [AuthL10ShiftedPaper.tStarHook, AuthL10ShiftedPaper.moHook, ↓reduceIte] at h
  rwa [AuthL10ShiftedPaper.authSimGen_true_eq, AuthL10ShiftedPaper.authSimGen_true_eq] at h

/-- Shifted-paper Lemma 10 at `Δ = 2` for `redCKAAuthDFShiftedDir2Paper` and
`redPRNGAuthDFShiftedDir2Paper`. -/
theorem lemma10_df_shifted_dir2_paper (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (qep l t : ℕ) (hl : 1 ≤ l)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) :
    𝒟[CKA.branch cka 1 (l + 1) true
        (redCKAAuthDFShiftedDir2Paper cka prng fs lam qep l t A)] {true} ≤
      𝒟[PRFPRNG.branch prng false
        (redPRNGAuthDFShiftedDir2Paper cka prng fs lam qep l t A)] {true} := by
  have h := AuthL10ShiftedPaper.lemma10_gen cka prng fs lam 0 false qep l t hl A
  dsimp only [AuthL10ShiftedPaper.tStarHook, AuthL10ShiftedPaper.moHook,
    Bool.false_eq_true, ↓reduceIte] at h
  rwa [AuthL10ShiftedPaper.authSimGen_false_zero_eq,
    AuthL10ShiftedPaper.authSimGen_false_zero_eq] at h

end

end CryptoGames.SM.Construction.DeliverForge
