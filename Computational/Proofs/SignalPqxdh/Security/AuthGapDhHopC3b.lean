/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC2 -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC1 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC3 -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHop
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopA
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB2
import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopB3
import Computational.Proofs.SignalPqxdh.Security.FgGapDhCouplingA
import Computational.Proofs.SignalPqxdh.Security.FgGapDhE
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv
import Computational.Proofs.SignalPqxdh.Security.RoKemHop
import Computational.Proofs.SignalPqxdh.Security.RoKemHopB
import Computational.Proofs.SignalPqxdh.Security.SigHop

/-!
# `Auth` hop `G3 → G3.5`: sticky-latch `DH1` simulation and monotonicity

Introduces the `.corruptIK`-latched `.g3` simulation `runAuthFgLatchedSim`, proves its
target-pre-sampling equivalence for `DH1`, and shows `.corruptIK` monotonicity on `AuthAdvLatchedState`.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security
open OracleSpec OracleComp
open scoped ENNReal
open Proofs.SignalPqxdh.Security.FgGapDh

namespace Proofs.SignalPqxdh.Security

/-! ## `latchDh1ForPrincipal` properties -/

theorem mem_latchDh1ForPrincipal_iff {S : Setup} (P : Primitives) (uVal : ℕ)
    (st : AuthState S) (advRoLog : List Bytes) (respRecs : List AuthRespRecord)
    (latched : List (Nat × Nat)) (uIdx bIdx : ℕ) :
    (uIdx, bIdx) ∈ latchDh1ForPrincipal S P uVal st advRoLog respRecs latched ↔
      (uIdx = uVal ∧ bIdx < S.N_spk_tot ∧
        badAuthFgDh1At P advRoLog.length uVal bIdx st advRoLog respRecs = true) ∨
      (uIdx, bIdx) ∈ latched := by
  unfold latchDh1ForPrincipal
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨b', hb', hEq⟩ | hMem)
    · injection hEq with hu hb
      subst hu; subst hb
      rcases List.mem_filter.mp hb' with ⟨hRange, hBad⟩
      exact Or.inl ⟨rfl, List.mem_range.mp hRange, hBad⟩
    · exact Or.inr hMem
  · rintro (⟨rfl, hbLt, hBad⟩ | hMem)
    · refine Or.inl ⟨bIdx, List.mem_filter.mpr ⟨List.mem_range.mpr hbLt, hBad⟩, rfl⟩
    · exact Or.inr hMem

/-! ## Latched `.g3` simulation -/

@[expose] def unlatchFg {S : Setup} (hst : AuthFgCutoffState S) : AuthFgCutoffState S :=
  { hst with latchedDh1 := [] }

@[simp]
theorem unlatchFg_empty (S : Setup) (secb : Bool) :
    unlatchFg (AuthFgCutoffState.empty S secb) = AuthFgCutoffState.empty S secb := rfl

@[simp]
theorem unlatchFg_base {S : Setup} (hst : AuthFgCutoffState S) :
    (unlatchFg hst).base = hst.base := rfl

@[simp]
theorem unlatchFg_advRoLog {S : Setup} (hst : AuthFgCutoffState S) :
    (unlatchFg hst).advRoLog = hst.advRoLog := rfl

@[simp]
theorem unlatchFg_respRecs {S : Setup} (hst : AuthFgCutoffState S) :
    (unlatchFg hst).respRecs = hst.respRecs := rfl

/-- `.g3` `Auth` oracle on `AuthFgCutoffState S` that latches `badAuthFgDh1At` pairs right before `.corruptIK`. -/
@[expose] def pqxdhAuthFgLatchedImpl (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthFgCutoffState S) ProbComp)
  | .corruptIK u => StateT.mk (fun hst => do
    let latched' :=
      latchDh1ForPrincipal S P u.val hst.base hst.advRoLog hst.respRecs hst.latchedDh1
    let (resp, h') ←
      (pqxdhAuthHybridKoskImpl .g3 true false S P (.corruptIK u)).run (mkG3Hybrid hst.base)
    return (resp, { hst with base := h'.base, latchedDh1 := latched' }))
  | q => pqxdhAuthFgImpl S P q

theorem map_unlatchFg_pqxdhAuthFgLatchedImpl (S : Setup) (P : Primitives)
    (q : AuthQuery S) (hst : AuthFgCutoffState S) :
    Prod.map id unlatchFg <$> ((pqxdhAuthFgLatchedImpl S P q).run hst) =
      (pqxdhAuthFgImpl S P q).run (unlatchFg hst) := by
  cases q <;> simp [pqxdhAuthFgLatchedImpl, pqxdhAuthFgImpl, unlatchFg, StateT.run_mk, Prod.map]

/-! ## Pre-sampled latched `.g3` oracle -/

/-- Target-pre-sampled `.g3` `Auth` oracle with sticky `latchedDh1` updates on `.corruptIK`. -/
@[expose] def pqxdhAuthFgLatchedPreImpl (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthFgCutoffState S) ProbComp)
  | .corruptIK u => pqxdhAuthFgLatchedImpl S P (.corruptIK u)
  | q => pqxdhAuthFgPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q

theorem pqxdhAuthFgLatchedPreImpl_none_none (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ)
    (S : Setup) (P : Primitives) (q : AuthQuery S) :
    pqxdhAuthFgLatchedPreImpl useDh1 targetIdx targetSpkIdx none none S P q =
      pqxdhAuthFgLatchedImpl S P q := by
  have hPre := congrFun (pqxdhAuthFgPreImpl_none_none_eq useDh1 targetIdx targetSpkIdx P) q
  cases q with
  | corruptIK u => rfl
  | _ => exact hPre

theorem exists_support_pqxdhAuthFgPreImpl_of_latched {S : Setup}
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes)
    (P : Primitives) (q : AuthQuery S) (hst : AuthFgCutoffState S)
    (x : AuthResponse × AuthFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhAuthFgLatchedPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    ∃ x' ∈ support
      ((pqxdhAuthFgPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst),
      x'.1 = x.1 ∧ x'.2.base = x.2.base ∧
      x'.2.advRoLog = x.2.advRoLog ∧ x'.2.respRecs = x.2.respRecs := by
  cases q with
  | corruptIK u =>
    unfold pqxdhAuthFgLatchedPreImpl pqxdhAuthFgLatchedImpl at hx
    simp only [StateT_run_mk, MonadAttach.mem_support_bind, support_pure,
      Set.mem_singleton_iff] at hx
    rcases hx with ⟨⟨resp, h'⟩, hh, rfl⟩
    refine ⟨(resp, { hst with base := h'.base }), ?_, rfl, rfl, rfl, rfl⟩
    unfold pqxdhAuthFgPreImpl pqxdhAuthFgImpl
    simp only [StateT_run_mk, MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
    exact ⟨(resp, h'), hh, rfl⟩
  | _ =>
    exact ⟨x, hx, rfl, rfl, rfl, rfl⟩

theorem pqxdhAuthFgLatchedPreImpl_preserves_hasFired {S : Setup}
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes)
    (P : Primitives) (q : AuthQuery S) (hst : AuthFgCutoffState S)
    (x : AuthResponse × AuthFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhAuthFgLatchedPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    (∀ bIdx, hasFiredAuthSpk S bIdx hst → hasFiredAuthSpk S bIdx x.2) ∧
    (∀ uIdx, hasFiredAuthPrin S uIdx hst → hasFiredAuthPrin S uIdx x.2) ∧
    (∀ sIdx, hasFiredAuthSess S sIdx hst → hasFiredAuthSess S sIdx x.2) := by
  rcases exists_support_pqxdhAuthFgPreImpl_of_latched
    useDh1 targetIdx targetSpkIdx optUsk optVsk P q hst x hx with ⟨x', hx', _, hB, _, _⟩
  rcases pqxdhAuthFgPreImpl_preserves_hasFired
    useDh1 targetIdx targetSpkIdx optUsk optVsk P q hst x' hx' with ⟨h1, h2, h3⟩
  refine ⟨fun bIdx h => ?_, fun uIdx h => ?_, fun sIdx h => ?_⟩
  · have h' := h1 bIdx h
    rcases h' with ⟨u, j, hj, hMem⟩
    exact ⟨u, j, hj, hB ▸ hMem⟩
  · have h' := h2 uIdx h
    unfold hasFiredAuthPrin at h' ⊢
    rwa [← hB]
  · have h' := h3 sIdx h
    unfold hasFiredAuthSess at h' ⊢
    rwa [← hB]

/-! ## `AuthAdvLatchedState` and `.corruptIK` monotonicity -/

/-- Pairs `AuthAdvCutoffState S` with ghost `latchedDh1` state for `.g3`/`.g3_5` coupling. -/
structure AuthAdvLatchedState (S : Setup) where
  adv        : AuthAdvCutoffState S
  latchedDh1 : List (Nat × Nat) := []

@[expose] def AuthAdvLatchedState.empty (S : Setup) (secb : Bool) : AuthAdvLatchedState S :=
  { adv        := AuthAdvCutoffState.empty S secb
    latchedDh1 := [] }

@[expose] def AuthAdvLatchedState.toFg {S : Setup} (s : AuthAdvLatchedState S) : AuthFgCutoffState S :=
  { base       := s.adv.hyb.base
    advRoLog   := s.adv.advRoLog
    respRecs   := s.adv.respRecs
    latchedDh1 := s.latchedDh1 }

@[expose] def AuthAdvLatchedState.hyb {S : Setup} (s : AuthAdvLatchedState S) : AuthHybridState S :=
  s.adv.hyb

@[simp]
theorem AuthAdvLatchedState.toFg_empty (S : Setup) (secb : Bool) :
    (AuthAdvLatchedState.empty S secb).toFg = AuthFgCutoffState.empty S secb := rfl

@[simp]
theorem AuthAdvLatchedState.adv_empty (S : Setup) (secb : Bool) :
    (AuthAdvLatchedState.empty S secb).adv = AuthAdvCutoffState.empty S secb := rfl

@[simp]
theorem AuthAdvLatchedState.hyb_empty (S : Setup) (secb : Bool) :
    (AuthAdvLatchedState.empty S secb).hyb = AuthHybridState.empty S secb := rfl

@[expose] def pqxdhAuthAdvLatchedStageImpl (stage : AuthHybridStage) (S : Setup) (P : Primitives) :
    QueryImpl (authSpec S) (StateT (AuthAdvLatchedState S) ProbComp)
  | .corruptIK u => StateT.mk (fun s => do
    let latched' :=
      latchDh1ForPrincipal S P u.val s.adv.hyb.base s.adv.advRoLog s.adv.respRecs s.latchedDh1
    let (resp, adv') ← (pqxdhAuthAdvStageImpl stage S P (.corruptIK u)).run s.adv
    return (resp, { adv := adv', latchedDh1 := latched' }))
  | q => StateT.mk (fun s => do
    let (resp, adv') ← (pqxdhAuthAdvStageImpl stage S P q).run s.adv
    return (resp, { s with adv := adv' }))

end Proofs.SignalPqxdh.Security
