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
# Fiedler–Günther `KeyInd` `GapDH` Reduction, Case D (`DH4 = CDH(ek_U*, opk_V*)`)

Embeds the `GapDH` challenge `(U, V)` as the ephemeral key of initiator slot `sIdx` and the
public key of one-time prekey slot `oIdx`, and characterizes the simulator under `gapDhFullImpl`.
-/

public section

set_option autoImplicit false

open SignalPqxdh OracleSpec OracleComp MeasureTheory SignalPqxdh.Security
open scoped ENNReal

namespace Proofs.SignalPqxdh.Security.FgGapDh.Opk

open Proofs.SignalPqxdh.Security.FgGapDh

open _root_.SignalPqxdh.Security.FgGapDh.Opk
export _root_.SignalPqxdh.Security.FgGapDh.Opk (
  opkFlatIdx noSpkIdx fgGenOPKGdhOpk fgRunAcceptOPKGdhOpk
  fgKeyIndStepOpk extractCdh4FromAdvRoLog
  fgKeyIndGapDhRunAtOpk fgKeyIndGapDhAdvAtOpk
)

theorem spkBundleFlatIdx_lt (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) :
    spkBundleFlatIdx S u j < S.N_spk_tot :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ u.isLt)

theorem spkBundleFlatIdx_ne_noSpkIdx (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) :
    (spkBundleFlatIdx S u j == noSpkIdx S) = false := by
  have := spkBundleFlatIdx_lt S u j
  unfold noSpkIdx; simp only [beq_eq_false_iff_ne, ne_eq]; bound_solve

@[expose] def fgGenOPKPureOpk (P : Primitives) (targetOpkIdx : ℕ) (S : Setup) (V : Bytes)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (st : FgKeyIndSimState S) : ProbComp (KeyIndResponse × FgKeyIndSimState S) := do
  if st.base.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val)) then
    return (.noneResp, st)
  let isTargetOpk : Bool := opkFlatIdx S u j o == targetOpkIdx
  let opkSkRaw ← sampleScalar32
  let opkPkRaw := P.x25519Base opkSkRaw
  let oEntry : OpkEntry := {
    opkSk    := if isTargetOpk then [] else opkSkRaw
    opkPk    := if isTargetOpk then V else opkPkRaw
    consumed := false }
  let base' := { st.base with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.base.opkEntries }
  return (.pkResp oEntry.opkPk, { st with base := base' })

@[simp]
theorem simulateQ_gapDhFullImpl_fgGenOPKGdhOpk (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetOpkIdx : ℕ) (S : Setup) (V : Bytes)
    (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) (st : FgKeyIndSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgGenOPKGdhOpk targetOpkIdx S V u j o st) =
      fgGenOPKPureOpk P targetOpkIdx S V u j o st := by
  unfold fgGenOPKGdhOpk fgGenOPKPureOpk; split_ifs <;> simp

abbrev fgRunAcceptOPKPureOpk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (S : Setup) (maxLen : ℕ) (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) (st : FgKeyIndSimState S) :
    ProbComp (KeyIndResponse × FgKeyIndSimState S) :=
  fgRunAcceptOPKGen P ddh S maxLen false
    (fun oEntry ek => computeTwoSideOrPairPosPure P [] oEntry.opkSk ek oEntry.opkPk) k j o hdr st

@[simp]
theorem simulateQ_gapDhFullImpl_fgRunAcceptOPKGdhOpk (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (S : Setup) (maxLen : ℕ)
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (hdr : HandshakeHdr) (st : FgKeyIndSimState S) :
    simulateQ (gapDhFullImpl P ddh) (fgRunAcceptOPKGdhOpk S maxLen k j o hdr st) =
      fgRunAcceptOPKPureOpk P ddh S maxLen k j o hdr st := by
  unfold fgRunAcceptOPKGdhOpk fgRunAcceptOPKPureOpk fgRunAcceptOPKGen; dsimp only
  split; · simp
  split; · simp
  simp only [simulateQ_bind, simulateQ_gapDhFullImpl_embedPrim, simulateQ_primBaseImpl_koskSenderOkPrim, pure_bind]
  split; · simp
  cases st.base.principals.find? (fun (idx, _) => idx == k.val); · simp
  dsimp only; cases st.base.spkBundles.find? (fun (idx, _) => idx == (k.val, j.val)); · simp
  dsimp only; cases st.base.opkEntries.find? (fun (idx, _) => idx == (k.val, j.val, o.val)); · simp
  dsimp only; split; · simp
  rcases checkAndMarkKyberBaseKeySeen st.base.seenKyberBaseKeys k.val hdr.pqspkId hdr.spkId hdr.ekAPk with ⟨_, _⟩
  simp only [Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_gapDhFullImpl_primGdhQ_isCanonical,
    simulateQ_gapDhFullImpl_primGdhQ_x25519, simulateQ_gapDhFullImpl_primGdhQ_kemDecaps, pure_bind]
  split; · simp
  cases P.kemDecaps _ hdr.kemCt; · simp
  simp only [simulateQ_bind, simulateQ_gapDhFullImpl_computeTwoSideOrPairPos,
    simulateQ_gapDhFullImpl_fgPatch, simulateQ_gapDhFullImpl_embedPrim,
    simulateQ_primBaseImpl_findHonestPrincipalPrim,
    simulateQ_gapDhFullImpl_choosePartnerDrKeyRandGdh, pure_bind]
  refine congrArg _ (funext fun p => congrArg _ (funext fun _ => ?_))
  cases findHonestPrincipal P (st.base.principals.take S.N_dh) hdr.ikAPk <;> simp

@[expose] def fgKeyIndStepPureOpk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetOpkIdx : ℕ) (S : Setup) (maxLen : ℕ)
    (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S) :
    ProbComp (KeyIndResponse × FgKeyIndSimState S) :=
  match q with
  | .genOPK u j o => fgGenOPKPureOpk P targetOpkIdx S V u j o st
  | .acceptOPK k j o hdr => fgRunAcceptOPKPureOpk P ddh S maxLen k j o hdr st
  | q => fgKeyIndStepPure P ddh false targetIdx (noSpkIdx S) S maxLen U V q st

@[simp]
theorem simulateQ_gapDhFullImpl_fgKeyIndStepOpk (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (targetIdx targetOpkIdx : ℕ)
    (S : Setup) (maxLen : ℕ) (U V : Bytes) (q : KeyIndQuery S) (st : FgKeyIndSimState S) :
    simulateQ (gapDhFullImpl P ddh)
      (fgKeyIndStepOpk targetIdx targetOpkIdx S maxLen U V q st) =
      fgKeyIndStepPureOpk P ddh targetIdx targetOpkIdx S maxLen U V q st := by
  cases q
  case genOPK u j o => exact simulateQ_gapDhFullImpl_fgGenOPKGdhOpk P ddh targetOpkIdx S V u j o st
  case acceptOPK k j o hdr =>
    exact simulateQ_gapDhFullImpl_fgRunAcceptOPKGdhOpk P ddh S maxLen k j o hdr st
  all_goals
    simp only [fgKeyIndStepOpk, fgKeyIndStepPureOpk]
    exact simulateQ_gapDhFullImpl_fgKeyIndStep P ddh false targetIdx (noSpkIdx S) S maxLen U V _ st

/-- Pure `QueryImpl` induced by simulating `fgKeyIndStepOpk` under `gapDhFullImpl P ddh`. -/
@[expose] def fgKeyIndSimImplOpk (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetOpkIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes) :
    QueryImpl (keyIndSpec S) (StateT (FgKeyIndSimState S) ProbComp) :=
  fun gq => StateT.mk (fun st =>
    simulateQ (gapDhFullImpl P ddh)
      (fgKeyIndStepOpk targetIdx targetOpkIdx S maxLen U V gq st))

theorem fgKeyIndSimImplOpk_run (P : Primitives) (ddh : Bytes → Bytes → Bytes → Bool)
    (targetIdx targetOpkIdx : ℕ) (S : Setup) (maxLen : ℕ) (U V : Bytes)
    (q : KeyIndQuery S) (st : FgKeyIndSimState S) :
    (fgKeyIndSimImplOpk P ddh targetIdx targetOpkIdx S maxLen U V q).run st =
      fgKeyIndStepPureOpk P ddh targetIdx targetOpkIdx S maxLen U V q st := by
  simp [fgKeyIndSimImplOpk]

@[expose] def pureExtractCdh4FromAdvRoLog (ddh : Bytes → Bytes → Bytes → Bool)
    (maxLen : ℕ) (U V : Bytes) (advRoLog : List Bytes) : Bytes :=
  let cands := (advRoLog.take maxLen).map extractDh4
  match cands.find? (fun z => ddh U V z) with
  | some z => z
  | none   => List.replicate 32 0

@[simp]
theorem simulateQ_gapDhFullImpl_extractCdh4FromAdvRoLog (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (maxLen : ℕ) (U V : Bytes) (advRoLog : List Bytes) :
    simulateQ (gapDhFullImpl P ddh) (extractCdh4FromAdvRoLog maxLen U V advRoLog) =
      pure (pureExtractCdh4FromAdvRoLog ddh maxLen U V advRoLog) := by
  unfold extractCdh4FromAdvRoLog; dsimp only [pureExtractCdh4FromAdvRoLog]
  rw [simulateQ_bind, simulateQ_gapDhFullImpl_findMGdh P ddh _ _
    (simulateQ_gapDhFullImpl_ddhGdhQ P ddh U V), pure_bind]
  cases ((advRoLog.take maxLen).map extractDh4).find? (fun z => ddh U V z) <;> simp

theorem pureExtractCdh4FromAdvRoLog_wins_of_mem
    (P : Primitives) (hWF : WellFormedPrimitivesδ P)
    (maxLen : ℕ) (u v : Bytes) (advRoLog : List Bytes)
    (h_mem : ∃ sec ∈ advRoLog.take maxLen, extractDh4 sec = P.x25519 u (P.x25519Base v)) :
    (P.pow8 (pureExtractCdh4FromAdvRoLog P.isValidDhTriple maxLen
      (P.x25519Base u) (P.x25519Base v) advRoLog) ==
      P.pow8 (P.x25519 u (P.x25519Base v))) = true := by
  rcases h_mem with ⟨sec, hMem, hEq⟩
  dsimp only [pureExtractCdh4FromAdvRoLog]
  have hSome : (((advRoLog.take maxLen).map extractDh4).find?
      (fun z => P.isValidDhTriple (P.x25519Base u) (P.x25519Base v) z)).isSome = true :=
    List.find?_isSome.mpr ⟨_, hEq ▸ List.mem_map_of_mem hMem, (hWF.ddh_consistent u v _).mpr rfl⟩
  rcases Option.isSome_iff_exists.mp hSome with ⟨Z, hZ⟩
  rw [hZ]; simp [(hWF.ddh_consistent u v Z).mp (List.find?_some hZ)]

end Proofs.SignalPqxdh.Security.FgGapDh.Opk
