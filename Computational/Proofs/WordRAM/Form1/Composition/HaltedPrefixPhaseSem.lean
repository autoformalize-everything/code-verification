/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group

/-!
# Whole-Phase `#67` Track B Semantic, Reachability, & Answer Assembly (`HaltedPrefixPhaseSem`)

Untrusted, proofs only (`Computational/Proofs/`, standard Lean kernel foundations `std3`, zero
option raises). Connects `HaltedPrefixPreClosed` (Stage-1 `init`, `resume`, `handlePre`),
`HaltedPrefixPreClosed` (Stage-1/Stage-2 `handlePre`/`handlePost`), and `HaltedPrefixGuardedPhaseSem` (`chDone`,
`PrefixStdInv`, `guardedPrefixReachOK_and_ex_of_shp_and_sem`, and
`prefixAnsOKWithInv_and_ex_of_pre_and_postBhAns`) on `Rp' := haltedPurePrefixRed2Guarded` with
**zero** open arm hypotheses:

1. **Canonical State Invariants (§1):**
   * `PrefixCanonicalInv S ℓ b qStart`: `PrefixStdInv S ℓ nInst PrefixKiRespLenInv`
     (`KindGsInv ∧ PrefixKeyLenAndClamps nInst ∧ PrefixKiRespLenInv`).
   * `PrefixCanonicalPreInv S ℓ b qStart k`: `PrefixPreInstLen k nInst` (`k < nInst → |insts| ≤ k`).
2. **Closed 4-Phase State Semantics & Honest-Answer Closers (§2):**
   * `guardedPreOnlySem_closed` & `guardedPreAns_closed`: unconditional Stage-1 `Rp'.handlePre`
     semantic and answer-post closers under `MPrimGuardOn A` and `qTot ≤ 2 ^ 144`.
   * `guardedPostOnlySem_closed` & `guardedPostBhAns_closed`: unconditional Stage-2 `Rp'.handlePost`
     semantic and `ShortAnsAt ∧ BhAnsWordWFSat` closers under `MPrimGuardOn A` (plus
     `PrefixSessHonestAns A` for honest answers).
   * `guardedPrefixPhaseSem_closed`: unconditional 4-phase `GuardedPrefixPhaseSem` across `init`,
     `handlePre`, `resume`, and `handlePost` under `MPrimGuardOn A` (requiring no walker `Sat`
     hypothesis).
3. **Whole-Phase `reach_ok` & `PrefixAnsOKWithInv` Certificates + 4 `X25519Pt` Witnesses (§3–§4):**
   * `guardedPrefixReachOK_and_ex_closed`: upgrades Track A's walker shape `GuardedPrefixWalkShp`
     directly to both `t`-indexed `GuardedPrefixReachOK` (`HaltedCompPureKit`) and `∃ t`-packaged
     `GuardedPrefixReachOKEx` (`HaltedNativeHolesInst`).
   * `prefixAnsOKWithInv_and_ex_closed` & `prefixAnsOKWithInv_and_ex_honest`: proves both
     `PrefixAnsOKWithInv` and `PrefixAnsOKWithInvEx` across all three output-answer phases under
     `RAMWidthOK` alone (instantiated at `prefixHonestAnsPred`).
   * `PrefixPhaseSemClosedCert` / `prefixPhaseSemClosedCert` and four closed zero-binder
     `X25519Pt` witnesses (`regimeA_w64`, `regimeA_lmax`, `regimeB_w192_n130`, `regimeB_lmax`,
     NO `ramWireMax`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem

open scoped BigOperators
open _root_.MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (ModelPrimArgs modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot
  two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit (DrvFlipPres
  PrefixPreInstLen PrefixStdInv chDone_reach1_to_reach2_with_inv drvFlipPres_stdInv emptyPrefixState
  emptyPrefixState_kiRespStInv emptyPrefixState_preInstLen emptyPrefixState_stdInv
  prefixKeyLenAndClamps_of_stateSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (GuardedPostBhAns
  GuardedPostOnlySem GuardedPreAns GuardedPreOnlySem PrefixAnsOKWithInv PrefixAnsOKWithInvEx
  PrefixReach1Inv PrefixReach2Inv prefixAnsOKWithInv_and_ex_of_pre_and_postBhAns)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp (PrefixKiRespLenInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
  (handlePost_closed_honest_ans handlePost_closed_reach2Sem handlePre_closed_sem_and_ansPost
    qStart_le_two_pow_32_add_prefixQTot_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  PrefixSessHonestAns mprimGuardOn_prefixHonestAnsPred prefixHonestAnsPred
  prefixSessHonestAns_prefixHonestAnsPred two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)

/-! ## §1. Canonical Global & Stage-1 State Invariants -/

section CanonicalInvariants

/-- Canonical global Track-B state invariant on `(PrefixExecSigmaTy S ℓ Pt).denote`:
`KindGsInv S ℓ ∧ PrefixKeyLenAndClamps nInst ∧ PrefixKiRespLenInv` on `drvSt`. -/
@[expose] def PrefixCanonicalInv (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixStdInv S ℓ (min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) s

/-- Canonical Stage-1 pre-pause `insts`-length invariant (`k < nInst → s.1.2.2.2.1.length ≤ k`). -/
@[expose] def PrefixCanonicalPreInv (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart k : ℕ)
    {Pt : Type} (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixPreInstLen (S := S) (ℓ := ℓ) (Pt := Pt) k
    (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) s

theorem emptyPrefixState_canonicalInv (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ)
    (Pt : Type) :
    PrefixCanonicalInv S ℓ b qStart (emptyPrefixState S ℓ Pt) :=
  emptyPrefixState_stdInv S ℓ (min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt))
    (emptyPrefixState_kiRespStInv S ℓ Pt)

theorem emptyPrefixState_canonicalPreInv (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart k : ℕ)
    (Pt : Type) :
    PrefixCanonicalPreInv S ℓ b qStart k (emptyPrefixState S ℓ Pt) :=
  emptyPrefixState_preInstLen S ℓ k (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) Pt

theorem drvFlipPres_canonicalInv (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) {Pt : Type} :
    DrvFlipPres (PrefixCanonicalInv S ℓ b qStart (Pt := Pt)) :=
  drvFlipPres_stdInv S ℓ (min qStart (min (min b.q_on b.q_total) S.N_send_tot))
    (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt))

end CanonicalInvariants

/-! ## §2. Closed 4-Phase State Semantics & Honest-Answer Closers -/

section ClosedPhases

/-- **Closed Stage-1 → Stage-2 `chDone` reachability & invariant transition** for
`PrefixCanonicalInv` / `PrefixCanonicalPreInv`. -/
theorem chDone_closed_reach1_to_reach2 {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget}
    {qStart qTot k m : ℕ} {Pt : Type} [BitCodec Pt]
    {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hm : m ≤ qTot)
    (hs : PrefixReach1Inv S ℓ nIO b qStart qTot
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) m s) :
    PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) qTot s :=
  chDone_reach1_to_reach2_with_inv hm hs

/-- **Unconditional Stage-1 `Rp'.handlePre` state-semantics closer** (zero arm hypotheses). -/
theorem guardedPreOnlySem_closed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : qTot ≤ 2 ^ 144) :
    GuardedPreOnlySem S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) := by
  intro m s t hm ⟨hR1, ⟨hGs, _, hKi⟩, hPreLen⟩ ht res hres
  have h := handlePre_closed_sem_and_ansPost S ℓ MP qep w nIO hWin hMPrim
    b qStart qDR qInst k qTot hu144 m hm s t hR1 hGs hPreLen hKi ht res hres
  rcases res with ⟨r, s'⟩ | ⟨_, pv, s'⟩
  · exact ⟨h.1, ⟨h.2.1, prefixKeyLenAndClamps_of_stateSem h.1.2, h.2.2.2.1⟩, h.2.2.1⟩
  · exact ⟨h.1, ⟨h.2.1, prefixKeyLenAndClamps_of_stateSem h.1.2.2, h.2.2⟩⟩

/-- **Unconditional Stage-1 `Rp'.handlePre.inl` `PrefixHandleAnsPost` closer** (zero arm
hypotheses). -/
theorem guardedPreAns_closed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : qTot ≤ 2 ^ 144) :
    GuardedPreAns S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot
      (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) := by
  intro m s t hm ⟨hR1, ⟨hGs, _, hKi⟩, hPreLen⟩ ht res hres rs hrs
  subst hrs
  exact (handlePre_closed_sem_and_ansPost S ℓ MP qep w nIO hWin hMPrim
    b qStart qDR qInst k qTot hu144 m hm s t hR1 hGs hPreLen hKi ht (.inl rs) hres).2.2.2.2

/-- **Unconditional Stage-2 `Rp'.handlePost` state-semantics closer** (zero arm hypotheses). -/
theorem guardedPostOnlySem_closed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144) :
    GuardedPostOnlySem S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot
      (PrefixCanonicalInv S ℓ b qStart) := by
  intro m s t hm ⟨hR2, hGs, _, hKi⟩ ht rs hrs
  have h := handlePost_closed_reach2Sem S ℓ MP qep w nIO hWin
    b qStart qDR qInst k qTot hu144 hMPrim m hm s t hR2 hGs hKi ht rs hrs
  exact ⟨h.1, ⟨h.2.1, prefixKeyLenAndClamps_of_stateSem h.1.2, h.2.2⟩⟩

/-- **Unconditional Stage-2 `Rp'.handlePost` `ShortAnsAt ∧ BhAnsWordWFSat` closer** (zero arm
hypotheses). -/
theorem guardedPostBhAns_closed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (hHon : PrefixSessHonestAns A)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    (huW : 2 * qTot + 4 < 2 ^ (w - 32)) :
    GuardedPostBhAns S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot
      (PrefixCanonicalInv S ℓ b qStart) := by
  intro m s t hm ⟨hR2, hGs, _, hKi⟩ ht rs hrs
  exact handlePost_closed_honest_ans S ℓ MP qep w nIO hWin
    b qStart qDR qInst k qTot hu144 huW hMPrim hHon m hm s t hR2 hGs hKi ht rs hrs

end ClosedPhases

/-! ## §3. Whole-Phase `reach_ok` & `PrefixAnsOKWithInv` Certificates -/

section Certificates

/-- **Closed 3-phase `PrefixAnsOKWithInv` & `PrefixAnsOKWithInvEx` closer** across
`Rp'.handlePre.inl`, `Rp'.resume`, and `Rp'.handlePost` under `RAMWidthOK` (`hW`),
`MPrimGuardOn A`, and `PrefixSessHonestAns A` (zero arm hypotheses). -/
theorem prefixAnsOKWithInv_and_ex_closed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hMPrim : MPrimGuardOn A) (hHon : PrefixSessHonestAns A)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    PrefixAnsOKWithInv S ℓ MP qep w n hWin A b qStart qs k
        (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) ∧
      PrefixAnsOKWithInvEx S ℓ MP qep w n hWin A b qStart qs k
        (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) := by
  have h144 := two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW
  have huW := two_qTot_add_four_lt_two_pow_sub_32_of_modelRAMWidthOK hWin hW
  exact prefixAnsOKWithInv_and_ex_of_pre_and_postBhAns S ℓ MP qep w n hWin A b qStart qs k
    (qStart_le_two_pow_32_add_prefixQTot_succ b qStart qs)
    (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) hW
    (guardedPreAns_closed S ℓ MP qep w (sessionIOBound ℓ qep n) hWin hMPrim b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
      (prefixQTot b qStart qs) (by omega))
    (guardedPostBhAns_closed S ℓ MP qep w (sessionIOBound ℓ qep n) hWin hMPrim hHon b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs) k
      (prefixQTot b qStart qs) h144 huW)

/-- Specialization of `prefixAnsOKWithInv_and_ex_closed` to `prefixHonestAnsPred` under
`RAMWidthOK` alone (zero answer-predicate or arm hypotheses). -/
theorem prefixAnsOKWithInv_and_ex_honest {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n)) :
    let A_hon := prefixHonestAnsPred ℓ Pt MP w (hwPos hWin)
    PrefixAnsOKWithInv S ℓ MP qep w n hWin A_hon b qStart qs k
        (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) ∧
      PrefixAnsOKWithInvEx S ℓ MP qep w n hWin A_hon b qStart qs k
        (PrefixCanonicalInv S ℓ b qStart) (PrefixCanonicalPreInv S ℓ b qStart k) :=
  prefixAnsOKWithInv_and_ex_closed S ℓ MP qep w n hWin
    (mprimGuardOn_prefixHonestAnsPred ℓ Pt MP w (hwPos hWin))
    (prefixSessHonestAns_prefixHonestAnsPred ℓ Pt MP w (hwPos hWin))
    b qStart qs k hW

end Certificates

/-! ## §4. Closed Zero-Binder `X25519Pt` Regime A & Regime B Witnesses -/

section RegimeWitnesses

end RegimeWitnesses

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
