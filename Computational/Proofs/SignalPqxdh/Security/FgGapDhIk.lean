/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDhB -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import ProofLib.Solvers

/-!
# Fiedler–Günther `KeyInd` `GapDH` Reduction, Case B (`DH2 = CDH(ek_U*, ik_V*)`)

Embeds the `GapDH` challenge `(U, V)` as the ephemeral key of initiator slot `sIdx` and the
identity DH key of principal `kIdx`, and characterizes the simulator under `gapDhFullImpl`.
-/

public section

set_option autoImplicit false

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh.Ik

open Proofs.SignalPqxdh.Security.FgGapDh

open _root_.SignalPqxdh.Security.FgGapDh.Ik
export _root_.SignalPqxdh.Security.FgGapDh.Ik (
  noSpkIdx fgKeyIndStepIk extractCdh2FromAdvRoLog
  fgKeyIndGapDhRunAtIk fgKeyIndGapDhAdvAtIk
)

theorem spkBundleFlatIdx_lt (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) :
    spkBundleFlatIdx S u j < S.N_spk_tot :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ u.isLt)

theorem spkBundleFlatIdx_ne_noSpkIdx (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) :
    (spkBundleFlatIdx S u j == noSpkIdx S) = false := by
  have := spkBundleFlatIdx_lt S u j
  unfold noSpkIdx; simp only [beq_eq_false_iff_ne, ne_eq]; bound_solve

@[expose] def fgKeyIndStepPureIk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetPrinIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S) :
    ProbComp (KeyIndResponse × FgKeyIndSimState S) :=
  match q with
  | .initPrin u =>
    fgKeyIndStepPure P ddh true targetPrinIdx (noSpkIdx S) S maxLen V V (.initPrin u) st
  | q => fgKeyIndStepPure P ddh false targetIdx (noSpkIdx S) S maxLen U V q st

@[simp]
theorem simulateQ_gapDhFullImpl_fgKeyIndStepIk (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetIdx targetPrinIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S) :
    simulateQ (gapDhFullImpl P ddh)
      (fgKeyIndStepIk targetIdx targetPrinIdx S maxLen U V q st) =
      fgKeyIndStepPureIk P ddh targetIdx targetPrinIdx S maxLen U V q st := by
  cases q <;> simp only [fgKeyIndStepIk, fgKeyIndStepPureIk] <;>
    exact simulateQ_gapDhFullImpl_fgKeyIndStep P ddh _ _ (noSpkIdx S) S maxLen _ V _ st

/-- Pure `QueryImpl` induced by simulating `fgKeyIndStepIk` under `gapDhFullImpl P ddh`. -/
@[expose] def fgKeyIndSimImplIk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetPrinIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes) :
    QueryImpl (keyIndSpec S) (StateT (FgKeyIndSimState S) ProbComp) :=
  fun gq => StateT.mk (fun st =>
    simulateQ (gapDhFullImpl P ddh)
      (fgKeyIndStepIk targetIdx targetPrinIdx S maxLen U V gq st))

theorem fgKeyIndSimImplIk_run (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetPrinIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : KeyIndQuery S) (st : FgKeyIndSimState S) :
    (fgKeyIndSimImplIk P ddh targetIdx targetPrinIdx S maxLen U V q).run st =
      fgKeyIndStepPureIk P ddh targetIdx targetPrinIdx S maxLen U V q st := by
  simp [fgKeyIndSimImplIk]

@[expose] def pureExtractCdh2FromAdvRoLog (ddh : Bytes → Bytes → Bytes → Bool)
    (maxLen : ℕ) (U V : Bytes) (advRoLog : List Bytes) : Bytes :=
  let cands := (advRoLog.take maxLen).map extractDh2
  match cands.find? (fun z => ddh U V z) with
  | some z => z
  | none   => List.replicate 32 0

@[simp]
theorem simulateQ_gapDhFullImpl_extractCdh2FromAdvRoLog (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (U V : Bytes) (advRoLog : List Bytes) :
    simulateQ (gapDhFullImpl P ddh) (extractCdh2FromAdvRoLog maxLen U V advRoLog) =
      pure (pureExtractCdh2FromAdvRoLog ddh maxLen U V advRoLog) := by
  unfold extractCdh2FromAdvRoLog; dsimp only [pureExtractCdh2FromAdvRoLog]
  rw [simulateQ_bind, simulateQ_gapDhFullImpl_findMGdh P ddh _ _
    (simulateQ_gapDhFullImpl_ddhGdhQ P ddh U V), pure_bind]
  cases ((advRoLog.take maxLen).map extractDh2).find? (fun z => ddh U V z) <;> simp

theorem pureExtractCdh2FromAdvRoLog_wins_of_mem
    (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (maxLen : ℕ) (u v : Bytes) (advRoLog : List Bytes)
    (h_mem : ∃ sec ∈ advRoLog.take maxLen, extractDh2 sec = P.x25519 u (P.x25519Base v)) :
    (P.pow8 (pureExtractCdh2FromAdvRoLog P.isValidDhTriple maxLen
      (P.x25519Base u) (P.x25519Base v) advRoLog) ==
      P.pow8 (P.x25519 u (P.x25519Base v))) = true := by
  rcases h_mem with ⟨sec, hMem, hEq⟩
  dsimp only [pureExtractCdh2FromAdvRoLog]
  have hSome : (((advRoLog.take maxLen).map extractDh2).find?
      (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z)).isSome = true :=
    List.find?_isSome.mpr ⟨_, hEq ▸ List.mem_map_of_mem hMem, (hWF.ddh_consistent u v _).mpr rfl⟩
  rcases Option.isSome_iff_exists.mp hSome with ⟨Z, hZ⟩
  rw [hZ]; simp [(hWF.ddh_consistent u v Z).mp (List.find?_some hZ)]

end Proofs.SignalPqxdh.Security.FgGapDh.Ik
