/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhC -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDhD
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpk -- shake: keep

/-!
# Case D (`DH4`) pre-sampled `KeyInd` implementation

Pre-sampled variant `pqxdhKeyIndFgPreImplOpk sIdx oIdx optU optV` of `pqxdhKeyIndFgImpl`, which
uses `uSk` as the ephemeral secret of initiator slot `sIdx` and `vSk` as the one-time prekey
secret of OPK slot `oIdx`, together with the pre-sampling equivalence
`evalDist_runKeyIndFgSim_eq_preSample_dh4`.
-/

public section

set_option autoImplicit false

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh.Opk

open Proofs.SignalPqxdh.Security.FgGapDh

@[expose] def OpkKeysMono {S : Setup} (st st' : KeyIndState S) : Prop :=
  ∀ key : ℕ × ℕ × ℕ, st.opkEntries.any (fun (k, _) => k == key) = true →
    st'.opkEntries.any (fun (k, _) => k == key) = true

theorem pqxdhKeyIndFgPreImpl_opkMono {S : Setup} (useDh1 : Bool)
    (targetIdx targetSpkIdx : ℕ) (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optUsk optVsk S P q).run hst)) :
    OpkKeysMono hst.base x.2.base := by
  have unchanged : x.2.base.opkEntries = hst.base.opkEntries → OpkKeysMono hst.base x.2.base :=
    fun hO key h => by rw [hO]; exact h
  refine mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 targetIdx targetSpkIdx optUsk optVsk P q hst x hx
    (fun _ _ hO _ => unchanged hO) (fun _ _ _ _ hB => unchanged (by rw [hB]))
    (fun _ _ _ _ _ hB => unchanged (by rw [hB])) (fun _ _ _ _ _ _ _ hB => unchanged (by rw [hB]))
    (fun _ _ _ _ _ _ _ hB key h => by rw [hB]; simp [List.any_cons, h])
    (fun _ _ _ hB => unchanged (by rw [hB])) (fun _ _ _ _ _ _ hO key h => ?_)
    (fun _ _ _ _ _ _ _ hO _ => unchanged hO) (fun _ _ hB => unchanged (by rw [hB]))
  rw [hO, List.any_map, List.any_eq_true] at *
  rcases h with ⟨⟨idx, e⟩, hy0, hk⟩
  exact ⟨(idx, e), hy0, by dsimp only [Function.comp_apply] at hk ⊢; split_ifs <;> exact hk⟩

@[expose] def fgPreGenOPK (targetOpkIdx : ℕ) (optVsk : Option Bytes)
    (S : Setup) (P : Primitives) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    StateT (KeyIndState S) ProbComp KeyIndResponse := do
  let st ← get
  if st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then return .noneResp
  let opkSk ← liftM (match optVsk with
    | some vSk => if opkFlatIdx S u j o == targetOpkIdx then pure vSk else sampleScalar32
    | none => sampleScalar32)
  let opkPk := P.x25519Base opkSk
  let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
  set { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries }
  return .pkResp opkPk

/-- Case D pre-sampled implementation: `uSk` as the ephemeral secret of initiator slot
    `targetIdx`, `vSk` as the OPK secret of OPK slot `targetOpkIdx`. -/
@[expose] def pqxdhKeyIndFgPreImplOpk (targetIdx targetOpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (S : Setup) (P : Primitives) :
    QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp)
  | .genOPK u j o => liftFgBase (fgPreGenOPK targetOpkIdx optVsk S P u j o)
  | q => pqxdhKeyIndFgPreImpl false targetIdx (noSpkIdx S) optUsk none S P q

theorem pqxdhKeyIndFgPreImplOpk_none_eq {S : Setup} (targetIdx targetOpkIdx : ℕ)
    (optUsk : Option Bytes) (P : Primitives) :
    pqxdhKeyIndFgPreImplOpk targetIdx targetOpkIdx optUsk none S P =
      pqxdhKeyIndFgPreImpl false targetIdx (noSpkIdx S) optUsk none S P :=
  funext fun q => by cases q <;> rfl

@[expose] def hasFiredOpk (S : Setup) (oIdx : ℕ) (hst : KeyIndFgCutoffState S) : Prop :=
  ∃ (u₀ : Fin S.N_id) (j₀ : Fin S.N_recv) (o₀ : Fin S.N_opk),
    opkFlatIdx S u₀ j₀ o₀ = oIdx ∧
    hst.base.opkEntries.any (fun (k, _) => k == (u₀.val, j₀.val, o₀.val)) = true

theorem opkEntries_any_of_hasFiredOpk (S : Setup) (oIdx : ℕ) (hst : KeyIndFgCutoffState S)
    (hFired : hasFiredOpk S oIdx hst) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hb : (opkFlatIdx S u j o == oIdx) = true) :
    hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) = true := by
  rcases hFired with ⟨u₀, j₀, o₀, hidx₀, hany₀⟩
  rw [opkSlotFlatIdx_inj S j.isLt o.isLt j₀.isLt o₀.isLt ((beq_iff_eq.mp hb).trans hidx₀.symm)]
  exact hany₀

theorem hasFiredOpk_of_mono {S : Setup} (oIdx : ℕ) (hst hst' : KeyIndFgCutoffState S)
    (hM : OpkKeysMono hst.base hst'.base) (h : hasFiredOpk S oIdx hst) :
    hasFiredOpk S oIdx hst' :=
  let ⟨u₀, j₀, o₀, h1, h2⟩ := h; ⟨u₀, j₀, o₀, h1, hM _ h2⟩

theorem pqxdhKeyIndFgPreImplOpk_preserves {S : Setup} (targetIdx targetOpkIdx : ℕ)
    (optUsk optVsk : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support
      ((pqxdhKeyIndFgPreImplOpk targetIdx targetOpkIdx optUsk optVsk S P q).run hst)) :
    OpkKeysMono hst.base x.2.base ∧
    (∀ sIdx, hasFiredSess S sIdx hst → hasFiredSess S sIdx x.2) := by
  cases q
  case genOPK u j o =>
    unfold pqxdhKeyIndFgPreImplOpk fgPreGenOPK at hx
    rcases mem_support_liftFgBase _ hst x hx with ⟨hb, _⟩; clear hx
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb
    revert hb; cases hst.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, bind_assoc, pure_bind,
        MonadAttach.mem_support_bind, support_pure, Set.mem_singleton_iff]
      rintro ⟨_, _, hEq⟩; have hB := (Prod.mk.inj hEq).2
      exact ⟨fun key h => by rw [hB]; simp [List.any_cons, h],
        fun sIdx h => by unfold hasFiredSess at h ⊢; rw [hB]; exact h⟩
    · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
      intro hEq; have hB := (Prod.mk.inj hEq).2
      exact ⟨fun key h => by rw [hB]; exact h,
        fun sIdx h => by unfold hasFiredSess at h ⊢; rw [hB]; exact h⟩
  all_goals exact
    ⟨pqxdhKeyIndFgPreImpl_opkMono false targetIdx (noSpkIdx S) optUsk none P _ hst x hx,
     (pqxdhKeyIndFgPreImpl_preserves_hasFired false targetIdx (noSpkIdx S)
       optUsk none P _ hst x hx).2.2⟩

end Proofs.SignalPqxdh.Security.FgGapDh.Opk
