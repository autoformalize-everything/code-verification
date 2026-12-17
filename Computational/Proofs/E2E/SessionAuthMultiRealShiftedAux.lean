/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS3
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperShiftedFS2 -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthRouter -- proof-setup: allow-public-import

import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11
import Computational.Proofs.E2E.SessionAuthMultiRealCore
import Computational.Proofs.E2E.SessionAuthMultiRealPaperAux

/-!
# Session-Index `0` Invariants for `B1` (`ShiftedDir2Paper`)

Proves that when `mo.auth = false` and `2 ≤ t`, both the post-PRNG local game
`localAuthDFShiftedDir2Paper` and the Stage-2 multi-session reduction
`redFSAuthDFShiftedDir2PaperMulti` register at most one FS-AEAD session (index `0`, created
at most once when `Party.senderOf t` enters epoch `t`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiRealShiftedAux

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult healedBy)
open _root_.CryptoGames.SM.Engine (EState Hooks VP abortE challE commitE deliverE
  deliverForgeEGen injectEGen liftH transmitE vRecv vSend)
open _root_.CryptoGames.SM.Construction (FSMultiBook FSMultiSpec FSMultiState Header Mode
  PartyState hooksFSMulti initFSMultiRaw liftFSMulti mkParties regSessOptMulti rootFSMulti sampleT)
open _root_.CryptoGames.SM.Construction.AuthL11 (EStateL LState SMCompDF SMSpecDF hooksLocal
  initLocal lImpl mem_support_regSessOf mem_support_rootL run_liftH
  simulateQ_lImpl_run_lift_sampleT)
open _root_.CryptoGames.SM.Construction.DeliverForge (MakesAtMostQueriesDF
  SchemeAdversaryDF afterCorrShifted corrEShiftedPaper deliverForgeEB1
  implEDFShiftedB1 implEDFShiftedPaperGen injectEB1 localAuthAtDFShiftedDir2Paper
  localAuthDFShiftedDir2Paper localAuthDFShiftedDir2Paper_le_sum_localAuthAtDFShiftedDir2Paper
  moAuth runLocAtDFShiftedDir2Paper)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec sessOffRange)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedDir2PaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper)
open Computational.Proofs.E2E.SessionAuthMultiRealCore (OffZeroBound off_sampleT off_lift_sampleT
  epMgmt_st_eq sendsIn_iff_senderOf VPInv)
open Computational.Proofs.E2E.SessionAuthMultiRealPaperAux (FSMultiInvH InRangeSum
  off_liftFSMulti hooksFSMulti_inRange challE_auth_run_gen commitE_trivial_run)

/-! ## 1. Local `H2` Session-Index `0` Invariant (`localAuthDFShiftedDir2Paper_le_at_zero`) -/

private structure Dir2SessZeroL {Γ T Sig SS RS M E K I : Type} (t : ℕ)
    (esL : EStateL Γ T Sig SS RS M E K I) : Prop where
  id_eq : ∀ P, (esL.g.st P).id = P
  sess_le : esL.h.sessions.length ≤
    if t ≤ (esL.g.st (Party.senderOf t)).tcur ∨ esL.abort = true then 1 else 0
  cache_zero : ∀ t' Tc σc kc idx, esL.h.cache t' = some (Tc, σc, kc, some idx) → idx = 0
  vR_zero : ∀ P t' rs idx, (esL.g.st P).vR t' = some (rs, some idx) → idx = 0
  last_zero : ∀ idx, esL.h.lastIdx = some idx → idx = 0

section Dir2SessZeroLHelpers

variable {Γ T Sig SS RS M E K I : Type} {t : ℕ}

private theorem dir2SessZeroL_abort {esL : EStateL Γ T Sig SS RS M E K I} (hZ : Dir2SessZeroL t esL)
    (h' : LState T Sig K I) (hs1 : h'.sessions = esL.h.sessions) (hc1 : h'.cache = esL.h.cache)
    (hl1 : ∀ idx, h'.lastIdx = some idx → idx = 0) :
    Dir2SessZeroL t { esL with h := h', abort := true } :=
  ⟨hZ.id_eq, by dsimp only; rw [hs1]; simp only [or_true, ↓reduceIte]; exact hZ.sess_le.trans (by split <;> omega),
    fun ep Tc σc kc idx hc => hZ.cache_zero ep Tc σc kc idx (hc1 ▸ hc), hZ.vR_zero, hl1⟩

private theorem dir2SessZeroL_win {esL : EStateL Γ T Sig SS RS M E K I} (hZ : Dir2SessZeroL t esL)
    (h' : LState T Sig K I) (w : Bool) (hs1 : h'.sessions = esL.h.sessions)
    (hc1 : h'.cache = esL.h.cache) (hl1 : ∀ idx, h'.lastIdx = some idx → idx = 0) :
    Dir2SessZeroL t { esL with g := if w then { esL.g with win := true } else esL.g, h := h' } := by
  cases w <;> exact ⟨hZ.id_eq, by dsimp only; rw [hs1]; exact hZ.sess_le,
    fun ep Tc σc kc idx hc => hZ.cache_zero ep Tc σc kc idx (hc1 ▸ hc), hZ.vR_zero, hl1⟩

private theorem dir2SessZeroL_update {esL es' : EStateL Γ T Sig SS RS M E K I}
    (hZ : Dir2SessZeroL t esL) (P : Party) (st' : PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ))
    (hst : es'.g.st = Function.update esL.g.st P st') (hid' : st'.id = (esL.g.st P).id)
    (hsess : es'.h.sessions.length ≤
      if t ≤ (Function.update esL.g.st P st' (Party.senderOf t)).tcur ∨ es'.abort = true then 1 else 0)
    (hca : ∀ ep Tc σc kc idx, es'.h.cache ep = some (Tc, σc, kc, some idx) → idx = 0)
    (hvR' : ∀ ep rs idx, st'.vR ep = some (rs, some idx) → idx = 0)
    (hlast : ∀ idx, es'.h.lastIdx = some idx → idx = 0) :
    Dir2SessZeroL t es' := by
  refine ⟨fun Q => ?_, by rw [hst]; exact hsess, hca, fun Q ep rs idx hv => ?_, hlast⟩
  · rw [hst]; by_cases hQ : Q = P <;> [subst hQ; skip] <;> simp [Function.update_of_ne, hZ.id_eq, *]
  · rw [hst] at hv; by_cases hQ : Q = P
    · subst hQ; simp only [Function.update_self] at hv; exact hvR' ep rs idx hv
    · simp only [Function.update_of_ne hQ] at hv; exact hZ.vR_zero Q ep rs idx hv

private theorem sess_le_monoL {esL : EStateL Γ T Sig SS RS M E K I} (hZ : Dir2SessZeroL t esL)
    (P : Party) (st' : PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ))
    (htcur : (esL.g.st P).tcur ≤ st'.tcur) :
    esL.h.sessions.length ≤
      if t ≤ (Function.update esL.g.st P st' (Party.senderOf t)).tcur ∨ esL.abort = true then 1 else 0 := by
  refine hZ.sess_le.trans ?_
  by_cases hPs : Party.senderOf t = P
  · rw [hPs] at *; rw [Function.update_self]; cases esL.abort
    · simp only [Bool.false_eq_true, or_false]; split <;> split <;> omega
    · simp
  · rw [Function.update_of_ne hPs]

private theorem dir2SessZeroL_record {esL : EStateL Γ T Sig SS RS M E K I} (hZ : Dir2SessZeroL t esL)
    {s₁ : GameState (PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) M (Header T × E)}
    (hst1 : s₁.st = esL.g.st) (P : Party) (st' : PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ))
    (rec : Record M (Header T × E)) (h' : LState T Sig K I) (hid' : st'.id = (esL.g.st P).id)
    (hsess : h'.sessions.length ≤
      if t ≤ (Function.update esL.g.st P st' (Party.senderOf t)).tcur ∨ esL.abort = true then 1 else 0)
    (hca : ∀ ep Tc σc kc idx, h'.cache ep = some (Tc, σc, kc, some idx) → idx = 0)
    (hvR' : ∀ ep rs idx, st'.vR ep = some (rs, some idx) → idx = 0)
    (hlast : ∀ idx, h'.lastIdx = some idx → idx = 0) :
    Dir2SessZeroL t { esL with g := s₁.record 2 P st' rec false, h := h' } :=
  dir2SessZeroL_update hZ P st' (by dsimp only [GameState.record]; rw [hst1]) hid' hsess hca hvR' hlast

private theorem dir2SessZeroL_accept (esL : EStateL Γ T Sig SS RS M E K I) (hZ : Dir2SessZeroL t esL)
    (h' : LState T Sig K I) (hs1 : h'.sessions = esL.h.sessions) (hc1 : h'.cache = esL.h.cache)
    (hlast1 : ∀ idx, h'.lastIdx = some idx → idx = 0)
    (P : Party) (st' : PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ)) (pos : Pos)
    (hid' : st'.id = (esL.g.st P).id) (htcur' : (esL.g.st P).tcur ≤ st'.tcur)
    (hvR' : ∀ ep rs idx, st'.vR ep = some (rs, some idx) → idx = 0) (bad : Bool) :
    let s₁ := esL.g.accept P st' pos
    let s₂ := { s₁ with st := Function.update s₁.st P st' }
    Dir2SessZeroL t { esL with g := if bad then { s₂ with win := true } else s₂, h := h' } :=
  dir2SessZeroL_update hZ P st'
    (funext fun Q => by cases bad <;> simp [GameState.accept, GameState.delete, Function.update_idem])
    hid' (by dsimp only; rw [hs1]; exact sess_le_monoL hZ P st' htcur')
    (fun ep Tc σc kc idx hc => hZ.cache_zero ep Tc σc kc idx (hc1 ▸ hc)) hvR' hlast1

variable {KC CCoins KR : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) {l : ℕ}

private theorem dir2SessZeroL_init (lam : I) (ht2 : 2 ≤ t)
    {vA vB : PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ)} {h : LState T Sig K I}
    (hx : (some (vA, vB), h) ∈ support (simulateQ lImpl
      ((initLocal cka prng fs lam ⟨false, some (l - 1), t⟩).run {}))) :
    Dir2SessZeroL (M := M) (E := Header T × E) t
      { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h } := by
  have ht0 : (⟨false, some (l - 1), t⟩ : Mode).tStar ≠ 0 := by dsimp; omega
  simp only [initLocal, StateT.run_bind, simulateQ_bind, simulateQ_lImpl_run_lift_sampleT,
    MonadAttach.mem_support_bind] at hx
  rcases hx with ⟨⟨kr, s1⟩, ⟨_, _, hs1⟩, ⟨kc, s2⟩, ⟨_, _, hs2⟩,
    ⟨⟨σ, k, sid⟩, s3⟩, hroot, ⟨idx?, s4⟩, hreg, hpure⟩
  injection hs1 with _ hs1; injection hs2 with _ hs2; subst hs1 hs2
  simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpure
  injection hpure with hvAB hh; injection hvAB with hvAB; injection hvAB with hvA hvB
  subst hvA hvB hh
  obtain ⟨hl_r, hc_r, hlast_r, _, hsid_r2⟩ := mem_support_rootL prng ⟨false, some (l - 1), t⟩ hroot
  obtain ⟨hnone_reg, _⟩ := mem_support_regSessOf hreg
  obtain ⟨hidx_none, hs4⟩ := hnone_reg (hsid_r2 ht0.symm)
  refine ⟨fun P => by cases P <;> rfl, (by dsimp only; rw [hs4, hl_r]; exact Nat.zero_le _),
    fun _ _ _ _ _ hc => (by rw [hs4, hc_r] at hc; cases hc),
    fun Q _ _ _ hv => (by subst hidx_none; cases Q <;> simp at hv),
    fun _ hlast => (by rw [hs4, hlast_r] at hlast; cases hlast)⟩

private theorem mem_support_vRecv_sessZeroL
    (esL : EStateL Γ T Sig SS RS M E K I) (hZ : Dir2SessZeroL t esL)
    (P : Party) (c : Header T × E) (rec : Option (Record M (Header T × E)))
    {out : Option (Option (PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ) × ℕ × ℕ × M))}
    {h' : LState T Sig K I}
    (hr : (out, h') ∈ support (simulateQ lImpl
      ((vRecv (hooksLocal cka prng fs ⟨false, some (l - 1), t⟩) esL.g P (esL.g.st P) c rec).run
        esL.h))) :
    h'.sessions = esL.h.sessions ∧ h'.cache = esL.h.cache ∧
    (∀ idx, h'.lastIdx = some idx → idx = 0) ∧
    (∀ st' t' i' m', out = some (some (st', t', i', m')) →
      st'.id = (esL.g.st P).id ∧ (esL.g.st P).tcur ≤ st'.tcur ∧
      ∀ ep rs idx, st'.vR ep = some (rs, some idx) → idx = 0) := by
  have htriv : ∀ o, (o = none ∨ o = some none) → (out, h') = (o, esL.h) →
      h'.sessions = esL.h.sessions ∧ h'.cache = esL.h.cache ∧
      (∀ idx, h'.lastIdx = some idx → idx = 0) ∧
      (∀ st' t' i' m', out = some (some (st', t', i', m')) →
        st'.id = (esL.g.st P).id ∧ (esL.g.st P).tcur ≤ st'.tcur ∧
        ∀ ep rs idx, st'.vR ep = some (rs, some idx) → idx = 0) := by
    rintro o (rfl | rfl) hEq <;>
      (rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, hZ.last_zero, fun _ _ _ _ h => by cases h⟩)
  unfold vRecv at hr; dsimp only at hr
  split at hr
  · exact htriv _ (Or.inr rfl) (by simpa using hr)
  · split at hr
    · cases hc2 : c.1.2 with
      | none => exact htriv _ (Or.inr rfl) (by simpa [hc2] using hr)
      | some Tn =>
        simp only [hc2, StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨⟨res_sr, s_sr⟩, hsr, h2⟩
        have hsr_spec : s_sr = esL.h ∧ ∀ γ' σ' rs, res_sr = some (some (γ', σ', rs)) →
            ∀ idx, rs.2 = some idx → idx = 0 := by
          unfold hooksLocal at hsr; dsimp only at hsr
          simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte] at hsr
          cases hcache : esL.h.cache c.1.1 with
          | none =>
            simp only [hcache, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hsr
            rcases hsr with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ _ _ h => by cases h⟩
          | some quad =>
            rcases quad with ⟨Tc, σc, kc, idx?⟩
            by_cases hT : Tc = Tn
            · simp only [hcache, hT, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hsr
              rcases hsr with ⟨rfl, rfl⟩
              refine ⟨rfl, fun _ _ rs hout idx hrs => ?_⟩
              injection hout with hout; injection hout with hout
              have hrs_eq := (Prod.mk.inj (Prod.mk.inj hout).2).2
              rw [← hrs_eq] at hrs; dsimp only at hrs; rw [hrs] at hcache
              exact hZ.cache_zero c.1.1 Tc σc kc idx hcache
            · simp only [hcache, hT, ↓reduceIte, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hsr
              rcases hsr with ⟨rfl, rfl⟩; exact ⟨rfl, fun _ _ _ h => by cases h⟩
        rcases hsr_spec with ⟨rfl, hrs_zero⟩
        rcases res_sr with _ | (_ | ⟨γ', σ', rs⟩)
        · exact htriv _ (Or.inl rfl) (by simpa using h2)
        · exact htriv _ (Or.inr rfl) (by simpa using h2)
        · simp only [pure_bind, Function.update_self, hooksLocal] at h2
          cases hfs : fs.receive rs.1 c.1 c.2 with
          | none => exact htriv _ (Or.inr rfl) (by simpa [hfs] using h2)
          | some val =>
            rcases val with ⟨rs', i0, m0⟩
            simp only [hfs, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩
            refine ⟨rfl, rfl, fun idx hli => hrs_zero γ' σ' rs rfl idx hli, fun st' t' i' m' hout => ?_⟩
            injection hout with hout; injection hout with hout; rcases hout with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨rfl, by dsimp only; omega, fun ep rs0 idx hv => ?_⟩
            by_cases hep : ep = c.1.1
            · subst ep; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hv
              exact hrs_zero γ' σ' rs rfl idx hv.2
            · simp only [Function.update_of_ne hep] at hv; exact hZ.vR_zero P ep rs0 idx hv
    · simp only [pure_bind] at hr
      cases hvR : (esL.g.st P).vR c.1.1 with
      | none => exact htriv _ (Or.inr rfl) (by simpa [hvR] using hr)
      | some rsv =>
        simp only [hvR, hooksLocal] at hr
        cases hfs : fs.receive rsv.1 c.1 c.2 with
        | none => exact htriv _ (Or.inr rfl) (by simpa [hfs] using hr)
        | some val =>
          rcases val with ⟨rs', i0, m0⟩
          simp only [hfs, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
          rcases hr with ⟨rfl, rfl⟩
          refine ⟨rfl, rfl, fun idx hli => ?_, fun st' t' i' m' hout => ?_⟩
          · dsimp only at hli; rcases rsv with ⟨rs0, idx0⟩; subst hli
            exact hZ.vR_zero P c.1.1 rs0 idx hvR
          · injection hout with hout; injection hout with hout; rcases hout with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨rfl, le_rfl, fun ep rs0 idx hv => ?_⟩
            by_cases hep : ep = c.1.1
            · subst ep; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hv
              rcases rsv with ⟨rs1, idx1⟩; dsimp only at hv; rw [hv.2] at hvR
              exact hZ.vR_zero P c.1.1 rs1 idx hvR
            · simp only [Function.update_of_ne hep] at hv; exact hZ.vR_zero P ep rs0 idx hv

private theorem vRecv_forged_tail_sessZeroL
    (esL : EStateL Γ T Sig SS RS M E K I) (hZ : Dir2SessZeroL t esL)
    (P : Party) (c : Header T × E) (cfg : _root_.CryptoGames.SM.Config M)
    (badCond : ℕ → Prop) [DecidablePred badCond]
    {out : Option (Option (PartyState Γ T Sig (SS × Option ℕ) (RS × Option ℕ) × ℕ × ℕ × M))}
    {h1 : LState T Sig K I}
    (hv : (out, h1) ∈ support (simulateQ lImpl
      ((vRecv (hooksLocal cka prng fs ⟨false, some (l - 1), t⟩) esL.g P (esL.g.st P) c none).run esL.h)))
    {r : Option (RecvResult M) × EStateL Γ T Sig SS RS M E K I}
    (htail : r ∈ support (simulateQ lImpl
      ((match out with
        | none => do abortE; return none
        | some none => return some RecvResult.rejected
        | some (some (st', t', i', m')) =>
          if badCond t' then return some RecvResult.rejected
          else if _root_.CryptoGames.SM.Construction.DeliverForge.trivB1 t esL.g ⟨P.other, t', i'⟩ then do
            match ← commitE (hooksLocal cka prng fs ⟨false, some (l - 1), t⟩) esL.g P (esL.g.st P) st'
                ⟨P.other, t', i'⟩ with
            | none => return none
            | some s₁ =>
              modify (fun es => { es with g := s₁ })
              return some (RecvResult.accepted t' i' (some m'))
          else if cfg.injectFull t' then do
            modify (fun es => { es with g := { es.g with win := true } })
            return some RecvResult.rejected
          else return some RecvResult.rejected :
        _root_.CryptoGames.SM.Engine.EM _root_.CryptoGames.SM.Construction.AuthL11.nilSpec
          Γ T Sig (SS × Option ℕ) (RS × Option ℕ) M E (LState T Sig K I) _).run { esL with h := h1 }))) :
    Dir2SessZeroL t r.2 := by
  obtain ⟨hs1, hc1, hl1, hout⟩ := mem_support_vRecv_sessZeroL cka prng fs esL hZ P c none hv
  rcases out with _ | (_ | ⟨st', t', i', m'⟩)
  · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure,
      pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
    subst htail; exact dir2SessZeroL_abort hZ h1 hs1 hc1 hl1
  · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
    subst htail; exact dir2SessZeroL_win hZ h1 false hs1 hc1 hl1
  · obtain ⟨hid', htcur', hvR'⟩ := hout st' t' i' m' rfl
    dsimp only at htail; split at htail
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
      subst htail; exact dir2SessZeroL_win hZ h1 false hs1 hc1 hl1
    · split at htail
      · simp only [commitE, hooksLocal, run_liftH, StateT.run_bind, StateT.run_pure,
          StateT.run_modify, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
        subst htail
        exact dir2SessZeroL_accept esL hZ h1 hs1 hc1 hl1 P st' ⟨P.other, t', i'⟩ hid' htcur' hvR' false
      · split at htail <;>
          (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
             simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
           subst htail
           first
           | exact dir2SessZeroL_win hZ h1 true hs1 hc1 hl1
           | exact dir2SessZeroL_win hZ h1 false hs1 hc1 hl1)

private theorem stepLDFShiftedDir2Paper_preserves_sessZeroL {qep : ℕ}
    (x : (SMSpecDF Γ T Sig SS RS M CCoins E).Domain)
    (esL : EStateL Γ T Sig SS RS M E K I) (hZ : Dir2SessZeroL t esL)
    {r : (SMSpecDF Γ T Sig SS RS M CCoins E).Range x × EStateL Γ T Sig SS RS M E K I}
    (hr : r ∈ support (simulateQ lImpl
      ((implEDFShiftedB1 l (hooksLocal cka prng fs ⟨false, some (l - 1), t⟩) 2 qep fs.maxSkip t
        (moAuth ⟨false, some (l - 1), t⟩).cfg (moAuth ⟨false, some (l - 1), t⟩).policy x).run esL))) :
    Dir2SessZeroL t r.2 := by
  let mo : Mode := ⟨false, some (l - 1), t⟩
  rcases x with n | (((((⟨P, m, rc⟩ | ⟨P, m₀, m₁, rc⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · simp only [implEDFShiftedB1, QueryImpl.add_apply, _root_.CryptoGames.SM.Engine.coinsE] at hr
    unfold StateT.lift at hr
    simp only [StateT.run, simulateQ_bind, MonadAttach.mem_support_bind, simulateQ_pure,
      support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, rfl⟩; exact hZ
  · simp only [implEDFShiftedB1, QueryImpl.add_apply, transmitE, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split at hr
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
    · rename_i hnot_ab; simp only [Bool.or_eq_true, not_or] at hnot_ab
      have hab : esL.abort = false := Bool.eq_false_iff.mpr hnot_ab.1
      cases hep : esL.g.epMgmt 2 qep P rc.isSome with
      | none => simp only [hep, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
      | some s₁ =>
        have hst1 : s₁.st = esL.g.st := epMgmt_st_eq hep; simp only [hep] at hr
        split at hr
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
          subst hr; exact dir2SessZeroL_abort hZ esL.h rfl rfl hZ.last_zero
        · simp only [pure_bind, StateT.run_bind, run_liftH, bind_assoc, simulateQ_bind,
            MonadAttach.mem_support_bind] at hr
          rcases hr with ⟨⟨s1_opt, h4⟩, hstart, hfin⟩
          unfold vSend hooksLocal at hstart; dsimp only at hstart
          by_cases hsend : ((s₁.st P).id.sendsIn ((s₁.st P).tcur + 1)) = true
          · have hsendP : P.sendsIn ((esL.g.st P).tcur + 1) = true := by simpa [hst1, hZ.id_eq P] using hsend
            have hP : P = Party.senderOf ((esL.g.st P).tcur + 1) := (sendsIn_iff_senderOf P _).mp hsendP
            rw [hst1] at hsend; simp only [hst1, hsend, ↓reduceIte] at hstart
            have hstart_c : ∃ (coins : CCoins) (σ1 : Sig) (k1 : K) (sid : Option I)
                (h2 : LState T Sig K I) (idx1 : Option ℕ) (h3 : LState T Sig K I),
                ((σ1, k1, sid), h2) ∈ support (simulateQ lImpl
                  ((_root_.CryptoGames.SM.Construction.AuthL11.rootL prng mo ((esL.g.st P).tcur + 1)
                    (cka.send (esL.g.st P).γ coins).2.2 (esL.g.st P).root).run esL.h)) ∧
                (idx1, h3) ∈ support (simulateQ lImpl
                  ((_root_.CryptoGames.SM.Construction.AuthL11.regSessOf sid).run h2)) ∧
                s1_opt = some (
                  { id := (esL.g.st P).id, root := σ1,
                    vS := some ((fs.send (fs.initSender k1)
                      ((esL.g.st P).tcur + 1, some (cka.send (esL.g.st P).γ coins).2.1) m).1, idx1),
                    vR := (esL.g.st P).vR, γ := (cka.send (esL.g.st P).γ coins).1,
                    curCkaMsg := some (cka.send (esL.g.st P).γ coins).2.1,
                    tcur := (esL.g.st P).tcur + 1 },
                  ((esL.g.st P).tcur + 1, some (cka.send (esL.g.st P).γ coins).2.1),
                  (fs.send (fs.initSender k1)
                    ((esL.g.st P).tcur + 1, some (cka.send (esL.g.st P).γ coins).2.1) m).2) ∧
                h4 = { h3 with cache := (Function.update h3.cache ((esL.g.st P).tcur + 1)
                  (some ((cka.send (esL.g.st P).γ coins).2.1, σ1, k1, idx1))) } := by
              cases rc with
              | none =>
                simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind,
                  bind_assoc, simulateQ_bind, simulateQ_pure, simulateQ_lImpl_run_lift_sampleT,
                  MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff] at hstart
                rcases hstart with ⟨coins, _, ⟨⟨σ1, k1, sid⟩, h2⟩, hroot, ⟨idx1, h3⟩, hreg, rfl, rfl⟩
                exact ⟨coins, σ1, k1, sid, h2, idx1, h3, hroot, hreg, rfl, rfl⟩
              | some coins =>
                simp only [StateT.run_bind, StateT.run_pure, StateT.run_modify, pure_bind,
                  bind_assoc, simulateQ_bind, simulateQ_pure, MonadAttach.mem_support_bind,
                  support_pure, Set.mem_singleton_iff] at hstart
                rcases hstart with ⟨⟨⟨σ1, k1, sid⟩, h2⟩, hroot, ⟨idx1, h3⟩, hreg, rfl, rfl⟩
                exact ⟨coins, σ1, k1, sid, h2, idx1, h3, hroot, hreg, rfl, rfl⟩
            rcases hstart_c with ⟨coins, σ1, k1, sid, h2, idx1, h3, hroot, hreg, rfl, rfl⟩
            obtain ⟨hl_r, hc_r, hlast_r, _, hsid_ne⟩ := mem_support_rootL prng mo hroot
            obtain ⟨hnone_reg, hsome_reg⟩ := mem_support_regSessOf hreg
            simp only [StateT.run_modify, StateT.run_pure, StateT.run_bind, pure_bind,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin
            rcases sid with _ | Ik
            · obtain ⟨hidx_n, hh3⟩ := hnone_reg rfl; subst hidx_n hh3
              refine dir2SessZeroL_record hZ hst1 P _ _ _ rfl
                (by dsimp only; rw [hl_r]; exact sess_le_monoL hZ P _ (Nat.le_succ _))
                (fun ep Tc0 σc0 kc0 idx0 hc0 => by
                  by_cases hep0 : ep = (esL.g.st P).tcur + 1
                  · subst hep0; simp at hc0
                  · simp only [Function.update_of_ne hep0, hc_r] at hc0
                    exact hZ.cache_zero ep Tc0 σc0 kc0 idx0 hc0)
                (hZ.vR_zero P) (fun i hi => hZ.last_zero i (by simpa [hlast_r] using hi))
            · have ht_eq : (esL.g.st P).tcur + 1 = t :=
                Decidable.byContradiction fun hne => by have := hsid_ne hne; simp at this
              have hP_s : P = Party.senderOf t := by rw [ht_eq] at hP; exact hP
              have hlen0 : esL.h.sessions.length = 0 := by
                have := hZ.sess_le
                have hlt : ¬ (t ≤ (esL.g.st (Party.senderOf t)).tcur) := by rw [← hP_s]; omega
                simp [hlt, hab] at this; simp [this]
              obtain ⟨⟨j0, hj0_lt, hidx_s⟩, _, hh3_le, hh3_cache, hh3_last⟩ := hsome_reg Ik rfl
              have hh3_1 : h3.sessions.length ≤ 1 := by rw [hl_r, hlen0] at hh3_le; omega
              have hj0 : j0 = 0 := by omega
              subst hj0 hidx_s
              refine dir2SessZeroL_record hZ hst1 P _ _ _ rfl ?_ ?_
                (hZ.vR_zero P) (fun i hi => hZ.last_zero i (by simpa [hh3_last, hlast_r] using hi))
              · have htcur_new : t ≤ (esL.g.st P).tcur + 1 := by omega
                simp only [← hP_s, Function.update_self, htcur_new, true_or, ↓reduceIte]; exact hh3_1
              · intro ep Tc0 σc0 kc0 idx0 hc0
                by_cases hep0 : ep = (esL.g.st P).tcur + 1
                · subst hep0; simp only [Function.update_self] at hc0; injection hc0 with hc0
                  exact Option.some.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hc0).2).2).2.symm
                · simp only [Function.update_of_ne hep0, hh3_cache, hc_r] at hc0
                  exact hZ.cache_zero ep Tc0 σc0 kc0 idx0 hc0
          · rw [hst1] at hsend; simp only [hst1, hsend, pure_bind] at hstart
            cases hvs : (esL.g.st P).vS <;>
              (simp only [hvs] at hstart; rcases hstart with ⟨rfl, rfl⟩
               simp only [StateT.run_pure, StateT.run_bind, StateT.run_modify, pure_bind,
                 simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin
               exact dir2SessZeroL_record hZ hst1 P _ _ _ rfl
                 (sess_le_monoL hZ P _ le_rfl) hZ.cache_zero (hZ.vR_zero P) hZ.last_zero)
  · simp only [implEDFShiftedB1, QueryImpl.add_apply] at hr; rw [challE_auth_run_gen] at hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
  · simp only [implEDFShiftedB1, QueryImpl.add_apply, deliverE, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split at hr
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
    · cases hit : esL.g.inTransit P.other c with
      | none => simp only [hit, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
      | some rec =>
        simp only [hit, StateT.run_bind, run_liftH, bind_assoc, pure_bind, simulateQ_bind,
          MonadAttach.mem_support_bind] at hr
        rcases hr with ⟨⟨out, h1⟩, hv, htail⟩
        obtain ⟨hs1, hc1, hl1, hout⟩ := mem_support_vRecv_sessZeroL cka prng fs esL hZ P c (some rec) hv
        rcases out with _ | (_ | ⟨st', t', i', m'⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
          subst htail; exact dir2SessZeroL_abort hZ h1 hs1 hc1 hl1
        · dsimp only at htail; split at htail <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
               simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
             subst htail
             first
             | exact dir2SessZeroL_win hZ h1 true hs1 hc1 hl1
             | exact dir2SessZeroL_win hZ h1 false hs1 hc1 hl1)
        · obtain ⟨hid', htcur', hvR'⟩ := hout st' t' i' m' rfl
          simp only [commitE, hooksLocal, run_liftH, StateT.run_bind, StateT.run_pure,
            StateT.run_modify, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at htail
          subst htail
          exact dir2SessZeroL_accept esL hZ h1 hs1 hc1 hl1 P st' rec.pos hid' htcur' hvR' _
  · simp only [implEDFShiftedB1, QueryImpl.add_apply, injectEB1, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split at hr
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
    · simp only [StateT.run_bind, run_liftH, bind_assoc, pure_bind, simulateQ_bind,
        MonadAttach.mem_support_bind] at hr
      rcases hr with ⟨⟨out, h1⟩, hv, htail⟩; dsimp only at htail
      exact vRecv_forged_tail_sessZeroL cka prng fs esL hZ P c (moAuth ⟨false, some (l - 1), t⟩).cfg
        (fun t' => qep + 1 < t') hv (by convert htail; all_goals first | rfl | (rcases out with _ | _ | ⟨_, _, _, _⟩ <;> rfl))
  · simp only [implEDFShiftedB1, QueryImpl.add_apply, corrEShiftedPaper, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split at hr
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
    · split at hr
      · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
        subst hr; exact dir2SessZeroL_abort hZ esL.h rfl rfl hZ.last_zero
      · simp only [hooksLocal, run_liftH, StateT.run_bind, StateT.run_pure, StateT.run_modify,
          pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr
        have hst_corr : (afterCorrShifted l esL.g P).st = esL.g.st := by unfold afterCorrShifted; split <;> rfl
        exact ⟨fun Q => by rw [hst_corr]; exact hZ.id_eq Q, by dsimp only; rw [hst_corr]; exact hZ.sess_le,
          hZ.cache_zero, fun Q ep rs idx hv => by dsimp only at hv; rw [hst_corr] at hv; exact hZ.vR_zero Q ep rs idx hv,
          hZ.last_zero⟩
  · simp only [implEDFShiftedB1, QueryImpl.add_apply, deliverForgeEB1, StateT.run_bind, StateT.run_get, pure_bind] at hr
    split at hr
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
    · cases hit : esL.g.inTransit P.other c with
      | none => simp only [hit, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
      | some rec =>
        simp only [hit] at hr; split at hr
        · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
        · simp only [StateT.run_bind, run_liftH, bind_assoc, pure_bind, simulateQ_bind,
            MonadAttach.mem_support_bind] at hr
          rcases hr with ⟨⟨out, h1⟩, hv, htail⟩; dsimp only at htail
          exact vRecv_forged_tail_sessZeroL cka prng fs esL hZ P c' (moAuth ⟨false, some (l - 1), t⟩).cfg
            (fun t' => (decide (qep + 1 < t') || t' != rec.pos.epoch) = true) hv
            (by convert htail; all_goals first | rfl | (rcases out with _ | _ | ⟨_, _, _, _⟩ <;> rfl))

private theorem dir2SessZeroL_run {qep : ℕ} {α : Type}
    (oa : SMCompDF Γ T Sig SS RS M CCoins E α)
    (esL : EStateL Γ T Sig SS RS M E K I) (hZ : Dir2SessZeroL t esL)
    {r : α × EStateL Γ T Sig SS RS M E K I}
    (hr : r ∈ support (simulateQ lImpl
      ((simulateQ (implEDFShiftedB1 l (hooksLocal cka prng fs ⟨false, some (l - 1), t⟩)
        2 qep fs.maxSkip t (moAuth ⟨false, some (l - 1), t⟩).cfg
        (moAuth ⟨false, some (l - 1), t⟩).policy) oa).run esL))) :
    Dir2SessZeroL t r.2 := by
  induction oa using OracleComp.inductionOn generalizing esL r with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hZ
  | query_bind x k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, support_bind, Set.mem_iUnion] at hr
    rcases hr with ⟨⟨u, esL'⟩, hu, hr⟩
    exact ih u esL' (stepLDFShiftedDir2Paper_preserves_sessZeroL cka prng fs x esL hZ hu) hr

end Dir2SessZeroLHelpers

/-- In `B1` (`localAuthDFShiftedDir2Paper` with `2 ≤ t`), every winning forged delivery hits
session index `0`, so the union bound over `q` collapses to `j = 0`. -/
theorem localAuthDFShiftedDir2Paper_le_at_zero
    {KC Γ CCoins T I KR Sig K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    (q qep l t : ℕ) (ht2 : 2 ≤ t)
    (A : SchemeAdversaryDF Γ T Sig SS RS M CCoins E) (hq : MakesAtMostQueriesDF A q) :
    𝒟[localAuthDFShiftedDir2Paper cka prng fs lam 0 qep l (some (l - 1)) t A] {true} ≤
      𝒟[localAuthAtDFShiftedDir2Paper cka prng fs lam 0 qep 0 l (some (l - 1)) t A] {true} := by
  refine (localAuthDFShiftedDir2Paper_le_sum_localAuthAtDFShiftedDir2Paper cka prng fs lam 0 qep
    l (some (l - 1)) t q A hq).trans ?_
  by_cases hq0 : q = 0
  · subst hq0; simp
  · rw [Finset.sum_eq_single 0]
    · intro j _ hj0
      unfold localAuthAtDFShiftedDir2Paper runLocAtDFShiftedDir2Paper
      refine _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero _ _ fun r hes0 => ?_
      rcases r with ⟨_ | ⟨vA, vB⟩, h⟩
      · simp
      · refine _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero _ _ fun r' hesf => ?_
        have hZ0 := dir2SessZeroL_init (M := M) (E := E) cka prng fs lam ht2 hes0
        have hZf := dir2SessZeroL_run cka prng fs A _
          ⟨hZ0.1, hZ0.2, hZ0.3, hZ0.4, hZ0.5⟩ hesf
        cases hlast : r'.2.h.lastIdx with
        | none => simp
        | some idx => have h0 := hZf.last_zero idx hlast; subst h0; simp [hj0.symm]
    · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hq0)))

/-! ## 2. Multi-Session `sessOffRange 1` Bound (`redFSAuthDFShiftedDir2PaperMulti_offRange_one`) -/

private abbrev Off1 {SS RS T M E α : Type} (post : α → Prop)
    (oa : OracleComp (unifSpec + FSMultiSpec SS RS T M E) α) : Prop :=
  OffZeroBound (sessOffRange 1) post oa

private def dir2Rem {Γ T RSt SS RS K I M E : Type} (t : ℕ)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiState T RSt K I E)) : ℕ :=
  if t ≤ (es.g.st (Party.senderOf t)).tcur ∨ es.abort = true then 0 else 1

private structure Dir2SessZeroM {Γ T RSt SS RS K I M E : Type} (t : ℕ)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
      (FSMultiState T RSt K I E)) : Prop where
  id_eq : ∀ P, (es.g.st P).id = P
  hInv : FSMultiInvH 1 (dir2Rem t es) es.h
  hVP : ∀ P, VPInv (InRangeSum 1) (InRangeSum 1) (es.g.st P)

private theorem off1_lift_sampleT {SS RS T M E HS : Type} (α : Type) [SampleableType α] (h : HS) :
    Off1 (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (fun z => z.2 = h)
      ((StateT.lift (sampleT α)).run h) :=
  off_lift_sampleT (sessOffRange 1) (fun _ => rfl) α (fun s => s = h) h rfl

section Dir2StepHelpers

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
  [SampleableType CCoins] [SampleableType I] [SampleableType K]
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) {qep l t : ℕ} (la : Bool)

private theorem liftH_off1 {HS Γv T' Sv SSv RSv M' E' α SS' RS' : Type} {Post : α × HS → Prop}
    {x : _root_.CryptoGames.SM.Engine.HM (FSMultiSpec SS' RS' T' M' E') HS α}
    {es : EState (VP Γv T' Sv SSv RSv) M' (Header T' × E') HS}
    (hx : Off1 Post (x.run es.h)) :
    Off1 (fun z => Post (z.1, z.2.h) ∧ z.2.g = es.g ∧ z.2.abort = es.abort)
      ((liftH x).run es) := by
  unfold liftH; exact hx.bind fun ⟨a, h'⟩ hp => OffZeroBound.pure ⟨hp, rfl, rfl⟩

private theorem fsmultiInvH_mono {r₁ r₂ : ℕ} {h : FSMultiState T RSt K I E}
    (hle : r₁ ≤ r₂) (hH : FSMultiInvH 1 r₂ h) : FSMultiInvH 1 r₁ h :=
  ⟨by have := hH.1; omega, hH.2⟩

private theorem dir2Rem_mono {es es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E)
    (FSMultiState T RSt K I E)}
    (htcur : (es.g.st (Party.senderOf t)).tcur ≤ (es'.g.st (Party.senderOf t)).tcur)
    (hab : es.abort = true → es'.abort = true) :
    dir2Rem t es' ≤ dir2Rem t es := by
  unfold dir2Rem
  by_cases h1 : t ≤ (es'.g.st (Party.senderOf t)).tcur ∨ es'.abort = true <;>
    by_cases h2 : t ≤ (es.g.st (Party.senderOf t)).tcur ∨ es.abort = true <;>
    simp only [h1, h2, ↓reduceIte]
  · exact le_rfl
  · exact Nat.zero_le _
  · exfalso; rcases h2 with ht0 | ha
    · exact h1 (Or.inl (ht0.trans htcur))
    · exact h1 (Or.inr (hab ha))
  · exact le_rfl

private theorem dir2SessZeroM_update
    {es es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)}
    (hZ : Dir2SessZeroM t es) (P : Party) (st' : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (hst : es'.g.st = Function.update es.g.st P st') (hid : st'.id = P)
    (hvp : VPInv (InRangeSum 1) (InRangeSum 1) st')
    (hH : FSMultiInvH 1 (dir2Rem t es') es'.h) :
    Dir2SessZeroM t es' :=
  { id_eq := fun Q => by
      rw [hst]; by_cases hQP : Q = P
      · subst hQP; simpa [Function.update_self] using hid
      · simpa [Function.update_of_ne hQP] using hZ.id_eq Q
    hInv := hH
    hVP := fun Q => by
      rw [hst]; by_cases hQP : Q = P
      · subst hQP; simpa [Function.update_self] using hvp
      · simpa [Function.update_of_ne hQP] using hZ.hVP Q }

private theorem dir2SessZeroM_same_st
    {es es' : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E)}
    (hZ : Dir2SessZeroM t es) (hst : es'.g.st = es.g.st)
    (hH : FSMultiInvH 1 (dir2Rem t es') es'.h) :
    Dir2SessZeroM t es' :=
  ⟨fun P => by rw [hst]; exact hZ.id_eq P, hH, fun P => by rw [hst]; exact hZ.hVP P⟩

private theorem rootFSMulti_ne_t_off1 (ep : ℕ) (hne : ep ≠ t) (Ik : I) (σ : RSt)
    (h : FSMultiState T RSt K I E) :
    Off1 (SS := SS) (RS := RS) (T := T) (M := M) (E := E)
      (fun z => z.2 = h ∧ z.1.2.2 = none)
      ((rootFSMulti prng ⟨false, some (l - 1), t⟩ ep Ik σ).run h) := by
  unfold rootFSMulti; dsimp only
  by_cases h1 : t < ep
  · simp only [h1, ↓reduceIte]; exact OffZeroBound.pure ⟨rfl, rfl⟩
  · simp only [h1, hne, ↓reduceIte]
    split_ifs
    · simp only [StateT.run_bind]
      exact (off1_lift_sampleT I h).bind fun ⟨_, h1⟩ hh1 => by
        rw [hh1]; exact OffZeroBound.pure ⟨rfl, rfl⟩
    · exact OffZeroBound.pure ⟨rfl, rfl⟩

private theorem startSend_ne_t_off1
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (ep : ℕ) (hne : ep ≠ t) (γ : Γ) (σ : RSt) (r : Option CCoins)
    (rem : ℕ) (h : FSMultiState T RSt K I E) (hH : FSMultiInvH 1 rem h) :
    Off1 (fun z => FSMultiInvH 1 rem z.2 ∧
        ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → InRangeSum 1 ssv)
      (((hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la).startSend
        ctx P ep γ σ r).run h) := by
  have hsome : ∀ coins : CCoins,
      Off1 (fun z => FSMultiInvH 1 rem z.2 ∧
          ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → InRangeSum 1 ssv)
        ((do
          let c := cka.send γ coins
          let (σ', k, sid) ← rootFSMulti prng ⟨false, some (l - 1), t⟩ ep c.2.2 σ
          let optIdx ← regSessOptMulti sid
          modify fun s => { s with cache := Function.update s.cache ep (some (c.2.1, σ', k, optIdx)) }
          return some (c.1, c.2.1, σ',
            match optIdx with | none => .inl (fs.initSender k) | some sIdx => .inr sIdx) :
          _root_.CryptoGames.SM.Engine.HM (FSMultiSpec SS RS T M E)
            (FSMultiState T RSt K I E) _).run h) := fun coins => by
    simp only [StateT.run_bind]
    refine (rootFSMulti_ne_t_off1 prng (l := l) (t := t) ep hne (cka.send γ coins).2.2 σ h).bind
      fun ⟨⟨σ', k0, sid⟩, h1⟩ ⟨hh1, hsid⟩ => ?_
    dsimp only at hh1 hsid; subst hh1 hsid
    simp only [regSessOptMulti, StateT.run_pure, pure_bind, StateT.run_modify]
    refine OffZeroBound.pure ⟨⟨hH.1, fun ep' Tc σc kc sIdx hc => ?_⟩, fun _ _ _ _ hs => ?_⟩
    · by_cases heq : ep' = ep
      · subst heq; simp at hc
      · simp only [Function.update_of_ne heq] at hc; exact hH.2 ep' Tc σc kc sIdx hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨_, _, _, rfl⟩; trivial
  dsimp only [hooksFSMulti]; cases r with
  | some coins => simp only [StateT.run_bind, StateT.run_pure, pure_bind]; exact hsome coins
  | none =>
    simp only [StateT.run_bind]
    exact (off1_lift_sampleT CCoins h).bind fun ⟨coins, h0⟩ hh0 => by rw [hh0]; exact hsome coins

private theorem startRecv_dir2_off1
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (ep : ℕ) (γ : Γ) (σ : RSt) (Tn : T) (rem : ℕ)
    (h : FSMultiState T RSt K I E) (hH : FSMultiInvH 1 rem h) :
    Off1 (fun z => FSMultiInvH 1 rem z.2 ∧
        ∀ γ' σ' rsv, z.1 = some (some (γ', σ', rsv)) → InRangeSum 1 rsv)
      (((hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la).startRecv
        ctx P ep γ σ Tn).run h) := by
  dsimp only [hooksFSMulti]; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  rcases hca : h.cache ep with _ | ⟨Tc, σc, k0, optIdx⟩
  · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, StateT.run_pure]
    exact OffZeroBound.pure ⟨hH, fun _ _ _ hs => by cases hs⟩
  · by_cases hTc : Tc = Tn
    · simp only [hTc, ↓reduceIte, StateT.run_pure]
      refine OffZeroBound.pure ⟨hH, fun _ _ rsv hs => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hs; rcases hs with ⟨_, _, rfl⟩
      cases hopt : optIdx with
      | none => trivial
      | some idx0 => exact hH.2 ep Tc σc k0 idx0 (hopt ▸ hca)
    · simp only [hTc, Bool.false_eq_true, Bool.false_and, ↓reduceIte, StateT.run_pure]
      exact OffZeroBound.pure ⟨hH, fun _ _ _ hs => by cases hs⟩

private theorem reveal_dir2_off1
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (vp : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ))
    (hvS : ∀ s, vp.vS = some s → InRangeSum 1 s) (rem : ℕ)
    (h : FSMultiState T RSt K I E) (hH : FSMultiInvH 1 rem h) :
    Off1 (fun z => FSMultiInvH 1 rem z.2)
      (((hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la).reveal
        ctx P vp).run h) := by
  dsimp only [hooksFSMulti]; rcases hvs_eq : vp.vS with _ | (ss | sIdx)
  · dsimp only; split_ifs <;> exact OffZeroBound.pure hH
  · dsimp only; split_ifs <;> exact OffZeroBound.pure hH
  · have hs0 : sIdx < 1 := hvS (.inr sIdx) hvs_eq
    cases la with
    | true => exact OffZeroBound.pure hH
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
      refine (off_liftFSMulti hs0 h _).bind fun ⟨res, h1⟩ hh1 => ?_
      dsimp only at hh1; subst h1; cases res with
      | none => exact OffZeroBound.pure hH
      | some _ => dsimp only; split_ifs <;> exact OffZeroBound.pure hH

private theorem vSend_dir2_off1
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))
    (hZ : Dir2SessZeroM t es) (habort : es.abort = false)
    (ctx : _root_.CryptoGames.SM.Engine.Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E)
    (P : Party) (s : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) (hs_eq : s = es.g.st P)
    (m : M) (pair : Option (M × M)) (r : Option CCoins) :
    Off1 (fun z => FSMultiInvH 1 0 z.2 ∧
        ∀ st' c, z.1 = some (st', c) →
          st'.id = P ∧ VPInv (InRangeSum 1) (InRangeSum 1) st' ∧
          FSMultiInvH 1 (if t ≤ (Function.update es.g.st P st' (Party.senderOf t)).tcur ∨ es.abort = true
            then 0 else 1) z.2)
      ((vSend (hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la)
        ctx P s m pair r).run es.h) := by
  let H := hooksFSMulti_inRange cka prng fs 0 ⟨false, some (l - 1), t⟩ la 1
  unfold vSend
  have hid_s : s.id = P := hs_eq ▸ hZ.id_eq P
  have hvp_s : VPInv (InRangeSum 1) (InRangeSum 1) s := hs_eq ▸ hZ.hVP P
  cases hsend : s.id.sendsIn (s.tcur + 1) with
  | true =>
    simp only [↓reduceIte, StateT.run_bind]
    have hP_ep : P = Party.senderOf (s.tcur + 1) := (sendsIn_iff_senderOf P _).mp (hid_s ▸ hsend)
    have hstart : Off1 (fun z => FSMultiInvH 1 (if s.tcur + 1 = t then 0 else dir2Rem t es) z.2 ∧
          ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → InRangeSum 1 ssv)
        (((hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la).startSend
          ctx P (s.tcur + 1) s.γ s.root r).run es.h) := by
      by_cases het : s.tcur + 1 = t
      · have hP_t : P = Party.senderOf t := het ▸ hP_ep
        have hrem1 : dir2Rem t es = 1 := by
          unfold dir2Rem; have hlt : ¬ (t ≤ (es.g.st (Party.senderOf t)).tcur) := by rw [← hP_t, ← hs_eq]; omega
          simp [hlt, habort]
        exact (H.startSend 0 ctx P (s.tcur + 1) s.γ s.root r es.h (Nat.succ_pos _)
          (by rw [show (0 : ℕ) + 1 = dir2Rem t es from hrem1.symm]; exact hZ.hInv)).mono fun z ⟨h1, h2⟩ =>
            ⟨by simp only [het, ↓reduceIte]; exact h1, h2⟩
      · simp only [het, ↓reduceIte]
        exact startSend_ne_t_off1 cka prng fs la ctx P (s.tcur + 1) het s.γ s.root r
          (dir2Rem t es) es.h hZ.hInv
    refine hstart.bind fun ⟨o, h1⟩ ⟨hH1, hss⟩ => ?_
    dsimp only at hH1 hss ⊢; rcases o with _ | ⟨γ', T', σ', ss⟩
    · simp only [pure_bind]
      exact OffZeroBound.pure ⟨fsmultiInvH_mono (Nat.zero_le _) hH1, fun _ _ hc => by cases hc⟩
    · simp only [pure_bind, StateT.run_bind]
      refine (H.fsSend _ ctx P (s.tcur + 1) ss (s.tcur + 1, some T') m pair h1
        (hss γ' T' σ' ss rfl) hH1).bind fun ⟨res, h2⟩ ⟨hH2, hv_eq⟩ => ?_
      dsimp only at hH2 hv_eq ⊢; rcases res with _ | ⟨v', e⟩
      · exact OffZeroBound.pure ⟨fsmultiInvH_mono (Nat.zero_le _) hH2, fun _ _ hc => by cases hc⟩
      · refine OffZeroBound.pure ⟨fsmultiInvH_mono (Nat.zero_le _) hH2, fun st' _ hc => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, _⟩
        refine ⟨hid_s, ⟨fun s0 hs0 => by cases hs0; exact hv_eq v' e rfl, hvp_s.2⟩, ?_⟩
        by_cases het : s.tcur + 1 = t
        · have hP_t : P = Party.senderOf t := het ▸ hP_ep
          rw [← hP_t, Function.update_self]; dsimp only
          have ht_ok : t ≤ s.tcur + 1 := by omega
          simp only [ht_ok, true_or, ↓reduceIte]; simpa [het] using hH2
        · simp only [het, ↓reduceIte] at hH2
          refine fsmultiInvH_mono ?_ hH2
          have hmono := dir2Rem_mono (t := t) (es := es)
            (es' := { es with g := { es.g with st := (Function.update es.g.st P
              { s with tcur := s.tcur + 1, γ := γ', curCkaMsg := some T', root := σ', vS := some v' }) } })
            (by dsimp only; by_cases hSP : Party.senderOf t = P
                · rw [hSP, Function.update_self, ← hs_eq]; exact Nat.le_succ _
                · rw [Function.update_of_ne hSP]) id
          exact hmono
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]; rcases hv : s.vS with _ | v
    · exact OffZeroBound.pure ⟨fsmultiInvH_mono (Nat.zero_le _) hZ.hInv, fun st' _ hc => by
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, _⟩
        refine ⟨hid_s, hvp_s, fsmultiInvH_mono ?_ hZ.hInv⟩
        exact dir2Rem_mono (t := t) (es := es) (es' := { es with g := { es.g with st := Function.update es.g.st P s } })
          (by dsimp only; rw [hs_eq, Function.update_eq_self]) id⟩
    · simp only [StateT.run_bind]
      refine (H.fsSend _ ctx P s.tcur v (s.tcur, s.curCkaMsg) m pair es.h
        (hvp_s.1 v hv) hZ.hInv).bind fun ⟨res, h2⟩ ⟨hH2, hv_eq⟩ => ?_
      dsimp only at hH2 hv_eq ⊢; rcases res with _ | ⟨v', e⟩
      · exact OffZeroBound.pure ⟨fsmultiInvH_mono (Nat.zero_le _) hH2, fun _ _ hc => by cases hc⟩
      · refine OffZeroBound.pure ⟨fsmultiInvH_mono (Nat.zero_le _) hH2, fun st' _ hc => ?_⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, _⟩
        refine ⟨hid_s, ⟨fun s0 hs0 => by cases hs0; exact hv_eq v' e rfl, hvp_s.2⟩, fsmultiInvH_mono ?_ hH2⟩
        exact dir2Rem_mono (t := t) (es := es)
          (es' := { es with g := { es.g with st := Function.update es.g.st P { s with vS := some v' } } })
          (by dsimp only; by_cases hSP : Party.senderOf t = P
              · rw [hSP, Function.update_self, ← hs_eq]
              · rw [Function.update_of_ne hSP]) id

private theorem vRecv_dir2_off1
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))
    (hZ : Dir2SessZeroM t es) (P : Party) (c : Header T × E)
    (rec : Option (Record M (Header T × E))) :
    Off1 (fun z => FSMultiInvH 1 (dir2Rem t es) z.2 ∧
        ∀ st' t' i' m', z.1 = some (some (st', t', i', m')) →
          st'.id = P ∧ (es.g.st P).tcur ≤ st'.tcur ∧ VPInv (InRangeSum 1) (InRangeSum 1) st')
      ((vRecv (hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la)
        es.g P (es.g.st P) c rec).run es.h) := by
  let H := hooksFSMulti_inRange cka prng fs 0 ⟨false, some (l - 1), t⟩ la 1
  unfold vRecv; dsimp only
  by_cases hguard : ((es.g.st P).id.sendsIn c.1.1 || decide ((es.g.st P).tcur + 1 < c.1.1)) = true
  · simp only [hguard, ↓reduceIte]; exact OffZeroBound.pure ⟨hZ.hInv, fun _ _ _ _ hc => by cases hc⟩
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]; by_cases hnew : c.1.1 = (es.g.st P).tcur + 1
    · simp only [hnew, ↓reduceIte]; rcases c.1.2 with _ | Tn
      · simp only [pure_bind]; exact OffZeroBound.pure ⟨hZ.hInv, fun _ _ _ _ hc => by cases hc⟩
      · simp only [StateT.run_bind]
        refine (startRecv_dir2_off1 cka prng fs la es.g P ((es.g.st P).tcur + 1)
          (es.g.st P).γ (es.g.st P).root Tn (dir2Rem t es) es.h hZ.hInv).bind fun ⟨o, h1⟩ ⟨hH1, hrs⟩ => ?_
        dsimp only at hH1 hrs ⊢; rcases o with _ | (_ | ⟨γ', σ', rs⟩)
        · simp only [pure_bind]; exact OffZeroBound.pure ⟨hH1, fun _ _ _ _ hc => by cases hc⟩
        · simp only [pure_bind]; exact OffZeroBound.pure ⟨hH1, fun _ _ _ _ hc => by cases hc⟩
        · simp only [pure_bind, Function.update_self, StateT.run_bind]
          refine (H.fsRecv _ es.g P ((es.g.st P).tcur + 1) rs c.1 c.2 rec h1
            (hrs γ' σ' rs rfl) hH1).bind fun ⟨res, h2⟩ ⟨hH2, hv_eq⟩ => ?_
          dsimp only at hH2 hv_eq ⊢; rcases res with _ | (_ | ⟨v', i', m'⟩)
          · exact OffZeroBound.pure ⟨hH2, fun _ _ _ _ hc => by cases hc⟩
          · exact OffZeroBound.pure ⟨hH2, fun _ _ _ _ hc => by cases hc⟩
          · refine OffZeroBound.pure ⟨hH2, fun st' _ _ _ hc => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, _, _, _⟩
            refine ⟨hZ.id_eq P, Nat.le_succ _, (hZ.hVP P).1, fun ep rv hr => ?_⟩
            simp only [Function.update_idem] at hr; by_cases heq : ep = (es.g.st P).tcur + 1
            · subst heq; simp only [Function.update_self, Option.some.injEq] at hr
              subst hr; exact hv_eq v' i' m' rfl
            · simp only [Function.update_of_ne heq] at hr; exact (hZ.hVP P).2 ep rv hr
    · simp only [hnew, ↓reduceIte, pure_bind]; rcases hv : (es.g.st P).vR c.1.1 with _ | v
      · exact OffZeroBound.pure ⟨hZ.hInv, fun _ _ _ _ hc => by cases hc⟩
      · simp only [StateT.run_bind]
        refine (H.fsRecv _ es.g P c.1.1 v c.1 c.2 rec es.h ((hZ.hVP P).2 c.1.1 v hv) hZ.hInv).bind
          fun ⟨res, h2⟩ ⟨hH2, hv_eq⟩ => ?_
        dsimp only at hH2 hv_eq ⊢; rcases res with _ | (_ | ⟨v', i', m'⟩)
        · exact OffZeroBound.pure ⟨hH2, fun _ _ _ _ hc => by cases hc⟩
        · exact OffZeroBound.pure ⟨hH2, fun _ _ _ _ hc => by cases hc⟩
        · refine OffZeroBound.pure ⟨hH2, fun st' _ _ _ hc => ?_⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hc; rcases hc with ⟨rfl, _, _, _⟩
          refine ⟨hZ.id_eq P, le_rfl, (hZ.hVP P).1, fun ep rv hr => ?_⟩
          by_cases heq : ep = c.1.1
          · subst heq; simp only [Function.update_self, Option.some.injEq] at hr
            subst hr; exact hv_eq v' i' m' rfl
          · simp only [Function.update_of_ne heq] at hr; exact (hZ.hVP P).2 ep rv hr

private theorem vRecv_forged_dir2_off1 (cfg : _root_.CryptoGames.SM.Config M) (P : Party)
    (c : Header T × E) (badCond : ℕ → Prop) [DecidablePred badCond]
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))
    (hZ : Dir2SessZeroM t es) :
    Off1 (fun z => Dir2SessZeroM t z.2)
      (((liftH (vRecv (hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la)
          es.g P (es.g.st P) c none) >>= fun out => match out with
        | none => abortE >>= fun _ => pure none
        | some none => pure (some RecvResult.rejected)
        | some (some (st', t', i', m')) =>
          if badCond t' then pure (some RecvResult.rejected)
          else if _root_.CryptoGames.SM.Construction.DeliverForge.trivB1 t es.g ⟨P.other, t', i'⟩ then
            commitE (hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la)
              es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ >>= fun s₁? => match s₁? with
            | none => pure none
            | some s₁ => modify (fun es => { es with g := s₁ }) >>= fun _ =>
                pure (some (RecvResult.accepted t' i' (some m')))
          else if cfg.injectFull t' then
            modify (fun es => { es with g := { es.g with win := true } }) >>= fun _ =>
              pure (some RecvResult.rejected)
          else pure (some RecvResult.rejected)) :
        _root_.CryptoGames.SM.Engine.EM (FSMultiSpec SS RS T M E)
          Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M E (FSMultiState T RSt K I E) (Option (RecvResult M))).run es) := by
  simp only [StateT.run_bind]
  refine (liftH_off1 (vRecv_dir2_off1 cka prng fs la es hZ P c none)).bind
    fun ⟨res, es1⟩ ⟨⟨hH1, hst'⟩, hg1, hab1⟩ => ?_
  have hrem1 : dir2Rem t es1 = dir2Rem t es := by unfold dir2Rem; rw [hg1, hab1]
  have hsame : Dir2SessZeroM t es1 :=
    dir2SessZeroM_same_st hZ (congrArg GameState.st hg1) (hrem1 ▸ hH1)
  rcases res with _ | (_ | ⟨st', t', i', m'⟩)
  · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
    exact OffZeroBound.pure (dir2SessZeroM_same_st hZ (congrArg GameState.st hg1)
      (fsmultiInvH_mono (by simp [dir2Rem]) hH1))
  · simp only [StateT.run_pure]; exact OffZeroBound.pure hsame
  · by_cases hrej : badCond t'
    · simp only [hrej, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hsame
    · simp only [hrej, ↓reduceIte]
      rcases hst' st' t' i' m' rfl with ⟨hid', htcur', hvp'⟩
      by_cases htriv : _root_.CryptoGames.SM.Construction.DeliverForge.trivB1 t es.g ⟨P.other, t', i'⟩ = true
      · simp only [htriv, ↓reduceIte, StateT.run_bind]
        rw [commitE_trivial_run _ (fun _ _ _ _ => rfl)]
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure]
        refine OffZeroBound.pure (dir2SessZeroM_update hZ P st'
          (by simp [GameState.accept, GameState.delete]) hid' hvp' (fsmultiInvH_mono ?_ hH1))
        refine dir2Rem_mono (t := t) ?_ (by rw [hab1]; exact id)
        simp only [GameState.accept, GameState.delete]
        by_cases hSP : Party.senderOf t = P
        · rw [hSP, Function.update_self]; exact htcur'
        · rw [Function.update_of_ne hSP]
      · simp only [htriv, Bool.false_eq_true, ↓reduceIte]; by_cases hfull : cfg.injectFull t' = true
        · simp only [hfull, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure (dir2SessZeroM_same_st hZ (by dsimp only; exact congrArg GameState.st hg1)
            (by dsimp only [dir2Rem]; rw [hg1, hab1]; exact hH1))
        · simp only [hfull, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
          exact OffZeroBound.pure hsame

private theorem stepM_dir2_off1 (x : (SMSpecDF Γ T RSt SS RS M CCoins E).Domain)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × E) (FSMultiState T RSt K I E))
    (hZ : Dir2SessZeroM t es) :
    Off1 (fun z => Dir2SessZeroM t z.2)
      ((implEDFShiftedPaperGen true l
        (hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la) 2 qep fs.maxSkip t
        (⟨true, some (l - 1), t⟩ : Mode).cfg (⟨true, some (l - 1), t⟩ : Mode).policy x).run es) := by
  rcases x with u | (((((⟨P, m, r⟩ | q2) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩)
  · unfold implEDFShiftedPaperGen _root_.CryptoGames.SM.Engine.coinsE
    simp only [QueryImpl.add_apply_inl, StateT.run_lift]
    exact OffZeroBound.query_bind rfl fun _ => OffZeroBound.pure hZ
  · change Off1 _ ((transmitE _ 2 qep _ (P, m, r)).run es)
    unfold transmitE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hguard : (es.abort || es.g.win) = true
    · simp only [hguard, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hZ
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      have habort : es.abort = false := by
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1
      cases hep : es.g.epMgmt 2 qep P r.isSome with
      | none => simp only [StateT.run_pure]; exact OffZeroBound.pure hZ
      | some s₁ =>
        dsimp only; have hst1 : s₁.st = es.g.st := epMgmt_st_eq hep
        by_cases hdoom : (⟨true, some (l - 1), t⟩ : Mode).policy.leakDoom es.g s₁ = true
        · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
            StateT.run_pure, pure_bind]
          exact OffZeroBound.pure (dir2SessZeroM_same_st hZ rfl
            (fsmultiInvH_mono (by simp [dir2Rem]) hZ.hInv))
        · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
          refine (liftH_off1 (vSend_dir2_off1 cka prng fs la es hZ habort s₁ P (s₁.st P)
            (congrFun hst1 P) m none r)).bind fun ⟨res, es1⟩ ⟨⟨hH0, hst'⟩, hg1, hab1⟩ => ?_
          rcases res with _ | ⟨st', c⟩
          · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact OffZeroBound.pure (dir2SessZeroM_same_st hZ (congrArg GameState.st hg1)
              (by simpa [dir2Rem] using hH0))
          · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            rcases hst' st' c rfl with ⟨hid', hvp', hH'⟩
            exact OffZeroBound.pure (dir2SessZeroM_update hZ P st'
              (by dsimp only [GameState.record]; rw [hst1]) hid' hvp'
              (by dsimp only [dir2Rem, GameState.record]; rw [hst1, hab1]; exact hH'))
  · change Off1 _ ((challE _ 2 qep _ _ q2).run es)
    rw [challE_auth_run_gen]; exact OffZeroBound.pure hZ
  · change Off1 _ ((deliverE _ fs.maxSkip _ (P, c)).run es)
    unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hguard : (es.abort || es.g.win) = true
    · simp only [hguard, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hZ
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]; cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact OffZeroBound.pure hZ
      | some r =>
        simp only [StateT.run_bind]
        refine (liftH_off1 (vRecv_dir2_off1 cka prng fs la es hZ P c (some r))).bind
          fun ⟨res, es1⟩ ⟨⟨hH1, hst'⟩, hg1, hab1⟩ => ?_
        have hrem1 : dir2Rem t es1 = dir2Rem t es := by unfold dir2Rem; rw [hg1, hab1]
        rcases res with _ | (_ | ⟨st', t', i', m'⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure (dir2SessZeroM_same_st hZ (congrArg GameState.st hg1)
            (fsmultiInvH_mono (by simp [dir2Rem]) hH1))
        · by_cases hmust : ((⟨true, some (l - 1), t⟩ : Mode).cfg (M := M).deliverWin &&
              es.g.mustBeCorrect fs.maxSkip P r) = true
          · simp only [hmust, ↓reduceIte, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
            exact OffZeroBound.pure (dir2SessZeroM_same_st hZ (by dsimp only; exact congrArg GameState.st hg1)
              (by dsimp only [dir2Rem]; rw [hg1, hab1]; exact hH1))
          · simp only [hmust, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
            exact OffZeroBound.pure (dir2SessZeroM_same_st hZ (congrArg GameState.st hg1)
              (hrem1 ▸ hH1))
        · simp only [StateT.run_bind]
          rcases hst' st' t' i' m' rfl with ⟨hid', htcur', hvp'⟩
          rw [commitE_trivial_run _ (fun _ _ _ _ => rfl)]
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure]
          refine OffZeroBound.pure (dir2SessZeroM_update hZ P st'
            (by dsimp only; split_ifs <;> simp [GameState.accept, GameState.delete])
            hid' hvp' (fsmultiInvH_mono ?_ hH1))
          refine dir2Rem_mono (t := t) ?_ (by rw [hab1]; exact id)
          dsimp only; split_ifs <;>
            (simp only [GameState.accept, GameState.delete]
             by_cases hSP : Party.senderOf t = P
             · rw [hSP, Function.update_self]; exact htcur'
             · rw [Function.update_of_ne hSP])
  · change Off1 _ ((injectEB1 _ qep t _ (P, c)).run es)
    unfold injectEB1; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hguard : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj 2)) = true
    · simp only [hguard, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hZ
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      convert vRecv_forged_dir2_off1 cka prng fs la (⟨true, some (l - 1), t⟩ : Mode).cfg
        P c (fun t' => qep + 1 < t') es hZ
      all_goals (split <;> simp_all; split_ifs <;> rfl)
  · change Off1 _ ((corrEShiftedPaper l _ _ P).run es)
    unfold corrEShiftedPaper; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hguard : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true
    · simp only [hguard, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hZ
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
      by_cases hdoom : ((⟨true, some (l - 1), t⟩ : Mode).policy.leakDoom es.g (afterCorrShifted l es.g P) ||
          (⟨true, some (l - 1), t⟩ : Mode).policy.corrDoom es.g P) = true
      · simp only [hdoom, ↓reduceIte, abortE, StateT.run_bind, StateT.run_modify,
          StateT.run_pure, pure_bind]
        exact OffZeroBound.pure (dir2SessZeroM_same_st hZ rfl
          (fsmultiInvH_mono (by simp [dir2Rem]) hZ.hInv))
      · simp only [hdoom, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
        refine (liftH_off1 (reveal_dir2_off1 cka prng fs la es.g P (es.g.st P)
          (hZ.hVP P).1 (dir2Rem t es) es.h hZ.hInv)).bind fun ⟨stOpt, es1⟩ ⟨hH1, hg1, hab1⟩ => ?_
        rcases stOpt with _ | st
        · simp only [abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          exact OffZeroBound.pure (dir2SessZeroM_same_st hZ (congrArg GameState.st hg1)
            (fsmultiInvH_mono (by simp [dir2Rem]) hH1))
        · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
          have hst_corr : (afterCorrShifted l es.g P).st = es.g.st := by
            unfold afterCorrShifted; split <;> rfl
          exact OffZeroBound.pure (dir2SessZeroM_same_st hZ hst_corr
            (by dsimp only [dir2Rem]; rw [hst_corr, hab1]; exact hH1))
  · change Off1 _ ((deliverForgeEB1 _ qep t _ (P, c, c')).run es)
    unfold deliverForgeEB1; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hguard : (es.abort || es.g.win) = true
    · simp only [hguard, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hZ
    · simp only [hguard, Bool.false_eq_true, ↓reduceIte]; cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact OffZeroBound.pure hZ
      | some r =>
        dsimp only
        by_cases hchk : ((es.g.inTransit P.other c').isSome || es.g.comp.contains r.pos || (c.1 != c'.1)) = true
        · simp only [hchk, ↓reduceIte, StateT.run_pure]; exact OffZeroBound.pure hZ
        · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
          convert vRecv_forged_dir2_off1 cka prng fs la (⟨true, some (l - 1), t⟩ : Mode).cfg P c'
            (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) es hZ
          all_goals (split <;> simp_all; split_ifs <;> rfl)

end Dir2StepHelpers

/-- `redFSAuthDFShiftedDir2PaperMulti` (`B1`, `2 ≤ t`) never queries any multi-session index `≥ 1`. -/
theorem redFSAuthDFShiftedDir2PaperMulti_offRange_one
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq E] [Inhabited E]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I)
    {qep l t : ℕ} (ht2 : 2 ≤ t) (la : Bool)
    (A : SchemeAdversaryDF Γ T RSt SS RS M CCoins E) :
    (redFSAuthDFShiftedDir2PaperMulti cka prng fs lam qep l t la A).IsQueryBoundP
      (fun u => sessOffRange 1 u = true) 0 := by
  apply OffZeroBound.to_isQueryBoundP (post := fun _ => True)
  unfold redFSAuthDFShiftedDir2PaperMulti redFSAuthDFShiftedPaperMultiGen runFSMultiDFShiftedPaper
  rw [bind_assoc]
  have hInit : Off1 (fun es₀ => Dir2SessZeroM (M := M) (E := E) t es₀)
      (initFSMultiRaw cka prng fs lam ⟨false, some (l - 1), t⟩ false) := by
    unfold initFSMultiRaw
    refine (off_sampleT (fun _ => rfl) KR).bind fun kr _ => ?_
    refine (off_sampleT (fun _ => rfl) KC).bind fun kc _ => ?_
    refine (rootFSMulti_ne_t_off1 prng (l := l) (t := t) 0 (by omega) lam (prng.init kr) {}).bind
      fun ⟨⟨σ, k0, sid⟩, h₁⟩ ⟨hh1, hsid⟩ => ?_
    dsimp only at hh1 hsid; subst hh1 hsid
    simp only [regSessOptMulti, StateT.run_pure, pure_bind]
    exact OffZeroBound.pure
      { id_eq := fun P => by cases P <;> rfl
        hInv := ⟨by dsimp [dir2Rem]; split_ifs <;> simp, fun _ _ _ _ _ hc => by cases hc⟩
        hVP := fun P => by
          cases P with
          | A =>
            exact ⟨fun s hs => by simp [mkParties] at hs,
              fun u rv hr => by simp [mkParties] at hr; rcases hr with ⟨_, rfl⟩; trivial⟩
          | B =>
            exact ⟨fun s hs => by simp [mkParties] at hs; subst hs; trivial,
              fun u rv hr => by simp [mkParties] at hr⟩ }
  have hRun : ∀ {α : Type} (oa : SMCompDF Γ T RSt SS RS M CCoins E α) es,
      Dir2SessZeroM t es →
      Off1 (fun _ => True)
        ((simulateQ (implEDFShiftedPaperGen true l
          (hooksFSMulti cka prng fs 0 ⟨false, some (l - 1), t⟩ false la) 2 qep fs.maxSkip t
          (⟨true, some (l - 1), t⟩ : Mode).cfg (⟨true, some (l - 1), t⟩ : Mode).policy) oa).run es) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro es _; simp only [simulateQ_pure, StateT.run_pure]; exact OffZeroBound.pure trivial
    | query_bind x k ih =>
      intro es hZ
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind]
      exact (stepM_dir2_off1 cka prng fs la x es hZ).bind fun ⟨u, es'⟩ hZ' => ih u es' hZ'
  exact hInit.bind fun es₀ hes₀ => (hRun A es₀ hes₀).bind fun _ _ => OffZeroBound.pure trivial

end

end Computational.Proofs.E2E.SessionAuthMultiRealShiftedAux
