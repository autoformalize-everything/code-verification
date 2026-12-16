/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyCoupling
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyGapDh
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval
public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1Key -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import VCVio.CryptoFoundations.SecExp.Measure
public import Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyDefs

/-!
# Active Creation-Order `GapDhWithSign` Averaging and Union Bound

Proves the four-way flat-index averaging identity for `fgKeyInd1KeyGapDhActiveAdv4`, the active
creation-order union bound for `badKeyIndFgAny4`, and `ki1KeyActiveGapDh_of_four_legs` concluding
`KI1KeyActiveG3BoundStmt` for `(pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh`.
-/

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory (measure_ne_top)
open OracleSpec OracleComp
open SignalPqxdh (
  Setup Bytes KeyIndState KeyIndInitiatorEntry KeyIndAdversary
  QueryBudget BoundedAdv Primitives CryptoWellFormedPrimitivesδ
  GapDhWithSignAdv GapDhWithSign gapDhWithSignExp GapDhWithSignReal
  sampleScalar32 activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount
)
open SignalPqxdh.Security (kemDecapsFailureTermActiveReal keyInd1KeyAllTestedClean opkSlotFlatIdx)
open SignalPqxdh.Security.RoKem (sampleIndexRange)
open SignalPqxdh.Security.FgGapDh (initSessionSlotIdx)
open SignalPqxdh.Security.FgGapDh1Key (unifGdhSign)
open Proofs.SignalPqxdh.Security (
  keyInd1KeyAdvG3 keyIndAdvG3_1Key keyInd1KeyExpG3 keyIndExpG3_1Key
  pqxdhKeyInd1KeyShCrImpl pqxdhKeyIndShCrImpl1Key
  runKeyInd1KeyShCrSim runKeyIndShCrSim1Key
  finalizeKeyIndG3 badKeyIndFgAny4
  keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key
  mul_toReal_sampleIndexRange_bind_eq_sum sum_range_mul_div_mod
)
open Proofs.SignalPqxdh.Security.FgGapDh (
  KeyIndFgCutoffState spkBundleFlatIdxVal
  badKeyIndFgDh1At badKeyIndFgDh3At badKeyIndFgAny prob_or_le_add_fg
  toReal_any_double_range_le_sum2 evalDist_bind_true_mono_of_support
)
open Proofs.SignalPqxdh.Security.FgGapDh.Ik (badKeyIndFgDh2At)
open Proofs.SignalPqxdh.Security.FgGapDh.Opk (badKeyIndFgDh4At)
open Proofs.SignalPqxdh.Security.FgGapDh1Key (
  runKeyIndFgSim1Key gapDhWithSignFullImpl simulateQ_gapDhWithSignFullImpl_unifGdhSign
)
open Proofs.SignalPqxdh.Security.PqxdhDelta (KI1KeyActiveG3BoundStmt)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  fgActiveTotalIndexCount pqxdhKeyInd1KeyActiveCostedSims
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShallow (
  fgKeyInd1KeyGapDhActiveAdvAt fgKeyInd1KeyGapDhActiveAdvAtIk fgKeyInd1KeyGapDhActiveAdvAtOpk
  fgKeyInd1KeyGapDhActiveRunAtFlat fgKeyInd1KeyGapDhActiveAdvAtFlat fgKeyInd1KeyGapDhActiveAdv4
  fgKeyInd1KeyGapDhActiveAdvAtFlat_dh1 fgKeyInd1KeyGapDhActiveAdvAtFlat_dh3
  fgKeyInd1KeyGapDhActiveAdvAtFlat_dh2 fgKeyInd1KeyGapDhActiveAdvAtFlat_dh4
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhLegs (
  prinSlotAtOrd spkSlotAtOrd opkSlotAtOrd sessSlotAtOrd
  isOpkInitSession opkSessions sessOpkSlotAtOrd
  badKeyIndFgDh1OrdAt badKeyIndFgDh3OrdAt badKeyIndFgDh2OrdAt badKeyIndFgDh4OrdAt
  ordLookup ordLookup_exists_of_mem
)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhEval (
  gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq
)

namespace Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion

public section

theorem keyInd1KeyAdvG3_eq_keyIndAdvG3_1Key (S : Setup) (P : Primitives)
    (A : KeyIndAdversary S) :
    keyInd1KeyAdvG3 S P A = keyIndAdvG3_1Key S P A := by
  have hImpl : pqxdhKeyInd1KeyShCrImpl false S P = pqxdhKeyIndShCrImpl1Key false S P := by
    funext q; cases q <;> rfl
  have hRun : runKeyInd1KeyShCrSim S P A = runKeyIndShCrSim1Key S P A := by
    unfold runKeyInd1KeyShCrSim runKeyIndShCrSim1Key; rw [hImpl]
  unfold keyInd1KeyAdvG3 keyIndAdvG3_1Key keyInd1KeyExpG3 keyIndExpG3_1Key
    finalizeKeyIndG3 Proofs.SignalPqxdh.Security.isKeyIndG3Abort keyInd1KeyAllTestedClean
  rw [hRun]

private theorem evalDist_gapDhWithSignExp_fgKeyInd1KeyGapDhActiveAdv4_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[gapDhWithSignExp P ddh pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A)] =
    𝒟[sampleIndexRange (fgActiveTotalIndexCount S b.q_on) >>= fun idx =>
        gapDhWithSignExp P ddh pow8 (fgKeyInd1KeyGapDhActiveAdvAtFlat idx S b A)] := by
  have hStep1 : gapDhWithSignExp P ddh pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A) = (do
      let u ← sampleScalar32; let v ← sampleScalar32
      let idx ← sampleIndexRange (fgActiveTotalIndexCount S b.q_on)
      let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
        (fgKeyInd1KeyGapDhActiveRunAtFlat idx S b A (P.x25519Base u) (P.x25519Base v))
      return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) := by
    unfold gapDhWithSignExp fgKeyInd1KeyGapDhActiveAdv4
    congr 1; ext u; congr 1; ext v
    change (simulateQ (gapDhWithSignFullImpl P u ddh)
        (unifGdhSign (sampleIndexRange (fgActiveTotalIndexCount S b.q_on)) >>= fun idx =>
          fgKeyInd1KeyGapDhActiveRunAtFlat idx S b A (P.x25519Base u) (P.x25519Base v)) >>= _) = _
    rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  rw [hStep1, OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun _ _ =>
        OracleComp.evalDist_bind_bind_swap sampleScalar32 (sampleIndexRange _) _),
      OracleComp.evalDist_bind_bind_swap sampleScalar32 (sampleIndexRange _)]
  rfl

private theorem sum_gapDhWithSign_fgKeyInd1KeyGapDhActiveAdv4_eq
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b) :
    let n_id := activeIdCount S b.q_on
    let n_spk := activeSpkCount S b.q_on
    let n_opk := activeOpkCount S b.q_on
    let n_send := activeSendCount S b.q_on
    let n_send_opk := activeSendOpkCount S b.q_on
    let G := GapDhWithSignReal P P.isValidDhTriple P.pow8
    (∑ p ∈ Finset.range n_id, ∑ spk ∈ Finset.range n_spk,
        G (fgKeyInd1KeyGapDhActiveAdvAt true p spk S b A)) +
    (∑ s ∈ Finset.range n_send, ∑ spk ∈ Finset.range n_spk,
        G (fgKeyInd1KeyGapDhActiveAdvAt false s spk S b A)) +
    (∑ s ∈ Finset.range n_send, ∑ p ∈ Finset.range n_id,
        G (fgKeyInd1KeyGapDhActiveAdvAtIk s p S b A)) +
    (∑ sOpk ∈ Finset.range n_send_opk, ∑ opk ∈ Finset.range n_opk,
        G (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpk opk S b A)) =
    (fgActiveTotalIndexCount S b.q_on : ℝ) * G (fgKeyInd1KeyGapDhActiveAdv4 S b A) := by
  dsimp only
  let n_id := activeIdCount S b.q_on; let n_spk := activeSpkCount S b.q_on
  let n_opk := activeOpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  let n_send_opk := activeSendOpkCount S b.q_on
  let G := GapDhWithSignReal P P.isValidDhTriple P.pow8
  have hRhs : (fgActiveTotalIndexCount S b.q_on : ℝ) * G (fgKeyInd1KeyGapDhActiveAdv4 S b A) =
      ∑ idx ∈ Finset.range (fgActiveTotalIndexCount S b.q_on),
        G (fgKeyInd1KeyGapDhActiveAdvAtFlat idx S b A) := by
    unfold G GapDhWithSignReal GapDhWithSign
    rw [evalDist_gapDhWithSignExp_fgKeyInd1KeyGapDhActiveAdv4_eq]
    exact mul_toReal_sampleIndexRange_bind_eq_sum _ _
  have hRect : ∀ (off m n : Nat) (g : Nat → Nat → GapDhWithSignAdv),
      (∀ x < m * n, fgKeyInd1KeyGapDhActiveAdvAtFlat (off + x) S b A = g (x / n) (x % n)) →
      ∑ x ∈ Finset.range (m * n), G (fgKeyInd1KeyGapDhActiveAdvAtFlat (off + x) S b A) =
      ∑ a ∈ Finset.range m, ∑ c ∈ Finset.range n, G (g a c) := fun off m n g hg => by
    rw [← sum_range_mul_div_mod]
    exact Finset.sum_congr rfl fun x hx => by rw [hg x (Finset.mem_range.mp hx)]
  have hTotEq : fgActiveTotalIndexCount S b.q_on =
      n_id * n_spk + n_send * n_spk + n_send * n_id + n_send_opk * n_opk := rfl
  have h1 := hRect 0 n_id n_spk (fgKeyInd1KeyGapDhActiveAdvAt true · · S b A)
    (fun x hx => by simpa only [Nat.zero_add] using fgKeyInd1KeyGapDhActiveAdvAtFlat_dh1 S b A x hx)
  simp only [Nat.zero_add] at h1
  have h2 := hRect (n_id * n_spk) n_send n_spk (fgKeyInd1KeyGapDhActiveAdvAt false · · S b A)
    (fun x hx => by
      have h := fgKeyInd1KeyGapDhActiveAdvAtFlat_dh3 S b A (n_id * n_spk + x)
        (by dsimp only [n_id, n_spk]; omega) (by dsimp only [n_id, n_spk, n_send] at hx ⊢; omega)
      dsimp only at h; rw [h, Nat.add_sub_cancel_left])
  have h3 := hRect (n_id * n_spk + n_send * n_spk) n_send n_id
    (fgKeyInd1KeyGapDhActiveAdvAtIk · · S b A)
    (fun x hx => by
      have h := fgKeyInd1KeyGapDhActiveAdvAtFlat_dh2 S b A (n_id * n_spk + n_send * n_spk + x)
        (by dsimp only [n_id, n_spk, n_send]; omega)
        (by dsimp only [n_id, n_spk, n_send] at hx ⊢; omega)
      dsimp only at h; rw [h, Nat.add_sub_cancel_left])
  have h4 := hRect (n_id * n_spk + n_send * n_spk + n_send * n_id) n_send_opk n_opk
    (fgKeyInd1KeyGapDhActiveAdvAtOpk · · S b A)
    (fun x hx => by
      have h := fgKeyInd1KeyGapDhActiveAdvAtFlat_dh4 S b A
        (n_id * n_spk + n_send * n_spk + n_send * n_id + x)
        (by dsimp only [n_id, n_spk, n_send]; omega) (by rw [hTotEq]; omega)
      dsimp only at h; rw [h, Nat.add_sub_cancel_left])
  rw [hRhs, hTotEq, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, h1, h2, h3, h4]

private theorem exists_ord_of_find {α : Type} (proj : α → Nat) (dflt : Nat) {L : List α} {v : Nat}
    {a : α} (hFind : L.find? (fun x => proj x == v) = some a) :
    ∃ ord < L.length, ordLookup proj dflt L ord = v := by
  obtain ⟨ord, hLt, hEq⟩ :=
    ordLookup_exists_of_mem (proj := proj) (dflt := dflt) (List.mem_of_find?_eq_some hFind)
  exact ⟨ord, hLt, hEq.trans (beq_iff_eq.mp (List.find?_some (p := fun x => proj x == v) hFind))⟩

private theorem badKeyIndFgAny4_imp_exists_ord {S : Setup} (P : Primitives) (maxLen : Nat)
    (n_id n_spk n_opk n_send n_send_opk : Nat) (st : KeyIndState S) (advRoLog : List Bytes)
    (hPrin : st.principals.length ≤ n_id) (hSpk : st.spkBundles.length ≤ n_spk)
    (hOpk : st.opkEntries.length ≤ n_opk) (hSess : st.sessions.length ≤ n_send)
    (hSessOpk : (opkSessions st).length ≤ n_send_opk)
    (hBad : badKeyIndFgAny4 P maxLen st advRoLog = true) :
    (∃ pOrd < n_id, ∃ spkOrd < n_spk,
      badKeyIndFgDh1OrdAt P maxLen pOrd spkOrd st advRoLog = true) ∨
    (∃ sOrd < n_send, ∃ spkOrd < n_spk,
      badKeyIndFgDh3OrdAt P maxLen sOrd spkOrd st advRoLog = true) ∨
    (∃ sOrd < n_send, ∃ pOrd < n_id,
      badKeyIndFgDh2OrdAt P maxLen sOrd pOrd st advRoLog = true) ∨
    (∃ sOpkOrd < n_send_opk, ∃ opkOrd < n_opk,
      badKeyIndFgDh4OrdAt P maxLen sOpkOrd opkOrd st advRoLog = true) := by
  unfold badKeyIndFgAny4 badKeyIndFgAny at hBad
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range] at hBad
  rcases hBad with ((⟨uIdx, _, bIdx, _, h1⟩ | ⟨sIdx, _, bIdx, _, h3⟩) |
      ⟨sIdx, _, kIdx, _, h2⟩) | ⟨sIdx, hsIdx, oIdx, _, h4⟩
  · unfold badKeyIndFgDh1At at h1
    cases hFP : st.principals.find? (fun (u, _) => u == uIdx) with
    | none => simp [hFP] at h1
    | some _ => cases hFB : st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
      | none => simp [hFP, hFB] at h1
      | some _ =>
        obtain ⟨pOrd, hpLt, hpEq⟩ := exists_ord_of_find Prod.fst S.N_id hFP
        obtain ⟨spkOrd, hspkLt, hspkEq⟩ := exists_ord_of_find
          (fun kv : (Nat × Nat) × SignalPqxdh.SpkBundleEntry => spkBundleFlatIdxVal S kv.1)
          S.N_spk_tot hFB
        refine Or.inl ⟨pOrd, Nat.lt_of_lt_of_le hpLt hPrin,
          spkOrd, Nat.lt_of_lt_of_le hspkLt hSpk, ?_⟩
        unfold badKeyIndFgDh1OrdAt prinSlotAtOrd spkSlotAtOrd; rw [hpEq, hspkEq]; exact h1
  · unfold badKeyIndFgDh3At at h3
    cases hFS : st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
    | none => simp [hFS] at h3
    | some _ => cases hFB : st.spkBundles.find? (fun (k, _) => spkBundleFlatIdxVal S k == bIdx) with
      | none => simp [hFS, hFB] at h3
      | some _ =>
        obtain ⟨sOrd, hsLt, hsEq⟩ := exists_ord_of_find
          (fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid) S.N_send_tot hFS
        obtain ⟨spkOrd, hspkLt, hspkEq⟩ := exists_ord_of_find
          (fun kv : (Nat × Nat) × SignalPqxdh.SpkBundleEntry => spkBundleFlatIdxVal S kv.1)
          S.N_spk_tot hFB
        refine Or.inr (Or.inl ⟨sOrd, Nat.lt_of_lt_of_le hsLt hSess,
          spkOrd, Nat.lt_of_lt_of_le hspkLt hSpk, ?_⟩)
        unfold badKeyIndFgDh3OrdAt sessSlotAtOrd spkSlotAtOrd; rw [hsEq, hspkEq]; exact h3
  · unfold badKeyIndFgDh2At at h2
    cases hFS : st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
    | none => simp [hFS] at h2
    | some _ => cases hFP : st.principals.find? (fun (u, _) => u == kIdx) with
      | none => simp [hFS, hFP] at h2
      | some _ =>
        obtain ⟨sOrd, hsLt, hsEq⟩ := exists_ord_of_find
          (fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid) S.N_send_tot hFS
        obtain ⟨pOrd, hpLt, hpEq⟩ := exists_ord_of_find Prod.fst S.N_id hFP
        refine Or.inr (Or.inr (Or.inl ⟨sOrd, Nat.lt_of_lt_of_le hsLt hSess,
          pOrd, Nat.lt_of_lt_of_le hpLt hPrin, ?_⟩))
        unfold badKeyIndFgDh2OrdAt sessSlotAtOrd prinSlotAtOrd; rw [hsEq, hpEq]; exact h2
  · unfold badKeyIndFgDh4At at h4
    cases hFS : st.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx) with
    | none => simp [hFS] at h4
    | some s => cases hFO : st.opkEntries.find? (fun (k, _) => opkSlotFlatIdx S k == oIdx) with
      | none => simp [hFS, hFO] at h4
      | some _ =>
        have hEqS : initSessionSlotIdx s.sid = sIdx := beq_iff_eq.mp
          (List.find?_some (p := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid == sIdx) hFS)
        have hIsOpk : isOpkInitSession s = true := by
          unfold isOpkInitSession; cases hSid : s.sid with
          | sendOPK _ _ => rfl
          | sendNoOPK _ _ | recvOPK _ _ _ | recvNoOPK _ _ =>
            exfalso; rw [hSid] at hEqS; dsimp [initSessionSlotIdx, Setup.N_send_tot] at hEqS; omega
        obtain ⟨sOpkOrd, hsLt, hsEq⟩ := ordLookup_exists_of_mem
          (proj := fun s : KeyIndInitiatorEntry S => initSessionSlotIdx s.sid)
          (dflt := S.N_send_tot) (xs := opkSessions st)
          (List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hFS, hIsOpk⟩)
        obtain ⟨opkOrd, hoLt, hoEq⟩ := exists_ord_of_find
          (fun kv : (Nat × Nat × Nat) × SignalPqxdh.OpkEntry => opkSlotFlatIdx S kv.1)
          S.N_opk_tot hFO
        refine Or.inr (Or.inr (Or.inr ⟨sOpkOrd, Nat.lt_of_lt_of_le hsLt hSessOpk, opkOrd,
          Nat.lt_of_lt_of_le hoLt hOpk, ?_⟩))
        unfold badKeyIndFgDh4OrdAt sessOpkSlotAtOrd opkSlotAtOrd
        rw [hsEq, hEqS, hoEq]; exact h4

theorem prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs
    (S : Setup) (P : Primitives) (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b)
    (hLen : ∀ x ∈ support (runKeyIndFgSim1Key S P A.1),
      x.2.2.base.principals.length ≤ activeIdCount S b.q_on ∧
      x.2.2.base.spkBundles.length ≤ activeSpkCount S b.q_on ∧
      x.2.2.base.opkEntries.length ≤ activeOpkCount S b.q_on ∧
      x.2.2.base.sessions.length ≤ activeSendCount S b.q_on ∧
      (opkSessions x.2.2.base).length ≤ activeSendOpkCount S b.q_on)
    (hDh1 : ∀ pOrd < activeIdCount S b.q_on, ∀ spkOrd < activeSpkCount S b.q_on,
      (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A))
    (hDh3 : ∀ sOrd < activeSendCount S b.q_on, ∀ spkOrd < activeSpkCount S b.q_on,
      (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A))
    (hDh2 : ∀ sOrd < activeSendCount S b.q_on, ∀ pOrd < activeIdCount S b.q_on,
      (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh2OrdAt P b.q_ro sOrd pOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtIk sOrd pOrd S b A))
    (hDh4 : ∀ sOpkOrd < activeSendOpkCount S b.q_on, ∀ opkOrd < activeOpkCount S b.q_on,
      (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A)) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgAny4 P b.q_ro x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
      (fgActiveTotalIndexCount S b.q_on : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdv4 S b A) := by
  let mx := runKeyIndFgSim1Key S P A.1
  let n_id := activeIdCount S b.q_on; let n_spk := activeSpkCount S b.q_on
  let n_opk := activeOpkCount S b.q_on; let n_send := activeSendCount S b.q_on
  let n_send_opk := activeSendOpkCount S b.q_on
  let rect := fun n1 n2 (p : Nat → Nat → Bool × Bool × KeyIndFgCutoffState S → Bool) x =>
    (List.range n1).any fun a => (List.range n2).any fun c => p a c x
  let p1 := fun a c (x : Bool × Bool × KeyIndFgCutoffState S) =>
    badKeyIndFgDh1OrdAt P b.q_ro a c x.2.2.base x.2.2.advRoLog
  let p3 := fun a c (x : Bool × Bool × KeyIndFgCutoffState S) =>
    badKeyIndFgDh3OrdAt P b.q_ro a c x.2.2.base x.2.2.advRoLog
  let p2 := fun a c (x : Bool × Bool × KeyIndFgCutoffState S) =>
    badKeyIndFgDh2OrdAt P b.q_ro a c x.2.2.base x.2.2.advRoLog
  let p4 := fun a c (x : Bool × Bool × KeyIndFgCutoffState S) =>
    badKeyIndFgDh4OrdAt P b.q_ro a c x.2.2.base x.2.2.advRoLog
  have hMono : (𝒟[mx >>= fun x => pure (badKeyIndFgAny4 P b.q_ro x.2.2.base x.2.2.advRoLog)]
      {true}).toReal ≤
      (𝒟[mx >>= fun x => pure (((rect n_id n_spk p1 x || rect n_send n_spk p3 x) ||
        rect n_send n_id p2 x) || rect n_send_opk n_opk p4 x)] {true}).toReal := by
    refine ENNReal.toReal_mono (measure_ne_top _ _)
      (evalDist_bind_true_mono_of_support mx _ _ fun x hx => ?_)
    cases hBad : badKeyIndFgAny4 P b.q_ro x.2.2.base x.2.2.advRoLog
    · simp
    · obtain ⟨hP, hS, hO, hSe, hSO⟩ := hLen x hx
      have hEx := badKeyIndFgAny4_imp_exists_ord P b.q_ro n_id n_spk n_opk n_send n_send_opk
        x.2.2.base x.2.2.advRoLog hP hS hO hSe hSO hBad
      have hT : (((rect n_id n_spk p1 x || rect n_send n_spk p3 x) || rect n_send n_id p2 x) ||
          rect n_send_opk n_opk p4 x) = true := by
        simp only [rect, p1, p3, p2, p4, Bool.or_eq_true, List.any_eq_true, List.mem_range]
        rcases hEx with h | h | h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      rw [hT]
  have hOr1 := prob_or_le_add_fg mx
    (fun x => (rect n_id n_spk p1 x || rect n_send n_spk p3 x) || rect n_send n_id p2 x)
    (rect n_send_opk n_opk p4)
  have hOr2 := prob_or_le_add_fg mx
    (fun x => rect n_id n_spk p1 x || rect n_send n_spk p3 x) (rect n_send n_id p2)
  have hOr3 := prob_or_le_add_fg mx (rect n_id n_spk p1) (rect n_send n_spk p3)
  have hLeg : ∀ n1 n2 (p : Nat → Nat → Bool × Bool × KeyIndFgCutoffState S → Bool)
      (adv : Nat → Nat → GapDhWithSignAdv),
      (∀ a < n1, ∀ c < n2, (𝒟[mx >>= fun x => pure (p a c x)] {true}).toReal ≤
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (adv a c)) →
      (𝒟[mx >>= fun x => pure (rect n1 n2 p x)] {true}).toReal ≤
        ∑ a ∈ Finset.range n1, ∑ c ∈ Finset.range n2,
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (adv a c) :=
    fun n1 n2 p adv h => (toReal_any_double_range_le_sum2 mx n1 n2 p).trans
      (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc =>
        h a (Finset.mem_range.mp ha) c (Finset.mem_range.mp hc))
  have hS1 := hLeg n_id n_spk p1 (fgKeyInd1KeyGapDhActiveAdvAt true · · S b A) hDh1
  have hS3 := hLeg n_send n_spk p3 (fgKeyInd1KeyGapDhActiveAdvAt false · · S b A) hDh3
  have hS2 := hLeg n_send n_id p2 (fgKeyInd1KeyGapDhActiveAdvAtIk · · S b A) hDh2
  have hS4 := hLeg n_send_opk n_opk p4 (fgKeyInd1KeyGapDhActiveAdvAtOpk · · S b A) hDh4
  have hAvg := sum_gapDhWithSign_fgKeyInd1KeyGapDhActiveAdv4_eq S P b A
  dsimp only at hAvg
  linarith

/-- Establishes `KI1KeyActiveG3BoundStmt` for `(pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh` from
    active support length bounds and the four per-ordinal `GapDhWithSign` leg bounds. -/
theorem ki1KeyActiveGapDh_of_four_legs (S : Setup)
    (hLen : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ x ∈ support (runKeyIndFgSim1Key S P A.1),
        x.2.2.base.principals.length ≤ activeIdCount S b.q_on ∧
        x.2.2.base.spkBundles.length ≤ activeSpkCount S b.q_on ∧
        x.2.2.base.opkEntries.length ≤ activeOpkCount S b.q_on ∧
        x.2.2.base.sessions.length ≤ activeSendCount S b.q_on ∧
        (opkSessions x.2.2.base).length ≤ activeSendOpkCount S b.q_on)
    (hDh1 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ pOrd < activeIdCount S b.q_on, ∀ spkOrd < activeSpkCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh1OrdAt P b.q_ro pOrd spkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAt true pOrd spkOrd S b A))
    (hDh3 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ sOrd < activeSendCount S b.q_on, ∀ spkOrd < activeSpkCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh3OrdAt P b.q_ro sOrd spkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAt false sOrd spkOrd S b A))
    (hDh2 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ sOrd < activeSendCount S b.q_on, ∀ pOrd < activeIdCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh2OrdAt P b.q_ro sOrd pOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtIk sOrd pOrd S b A))
    (hDh4 : ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      ∀ (b : QueryBudget) (A : BoundedAdv (KeyIndAdversary S) b),
      ∀ sOpkOrd < activeSendOpkCount S b.q_on, ∀ opkOrd < activeOpkCount S b.q_on,
        (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
          pure (badKeyIndFgDh4OrdAt P b.q_ro sOpkOrd opkOrd x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
          GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhActiveAdvAtOpk sOpkOrd opkOrd S b A)) :
    KI1KeyActiveG3BoundStmt S (pqxdhKeyInd1KeyActiveCostedSims S).eval.gdh := by
  intro P hP δ hδ b A
  dsimp only
  rw [gapDhWithSignReal_fgKeyInd1KeyGapDhActiveAtomicProg_eq, keyInd1KeyAdvG3_eq_keyIndAdvG3_1Key]
  have hC := keyIndAdvG3_1Key_le_prob_badKeyIndFgAny4_add_corr_1Key S P hP b A
  have hG := prob_badKeyIndFgAny4_1Key_le_gapDhWithSign_active_of_four_legs S P b A
    (hLen P hP b A) (hDh1 P hP b A) (hDh3 P hP b A) (hDh2 P hP b A) (hDh4 P hP b A)
  have hCorr : (𝒟[runKeyIndShCrSim1Key S P A.1 >>= fun x =>
      pure (Proofs.SignalPqxdh.Security.PqxdhDelta.hasBadKemCorrRecords S P
        x.2.2.initKemRecs x.2.2.recvKemRecs)] {true}).toReal ≤
      (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δ :=
    Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveShcrHop.prob_hasBadKemCorrRecords_1Key_le_active
      S P δ hδ b A
  have hTot : (fgActiveTotalIndexCount S b.q_on : ℝ) =
      (activeSpkCount S b.q_on : ℝ) * ((activeIdCount S b.q_on : ℝ) + (activeSendCount S b.q_on : ℝ)) +
      (activeIdCount S b.q_on : ℝ) * (activeSendCount S b.q_on : ℝ) +
      (activeOpkCount S b.q_on : ℝ) * (activeSendOpkCount S b.q_on : ℝ) := by
    unfold fgActiveTotalIndexCount; push_cast; ring
  have hTerm : (activeSendCount S b.q_on : ℝ) * (activeSpkCount S b.q_on : ℝ) * δ =
      kemDecapsFailureTermActiveReal S b.q_on δ := rfl
  rw [hTot] at hG
  linarith

end

end Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveGapDhUnion
