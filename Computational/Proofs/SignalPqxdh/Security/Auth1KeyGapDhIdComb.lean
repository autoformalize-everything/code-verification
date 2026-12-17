/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhRestCaseC
import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhSigBound
public import Computational.Proofs.SignalPqxdh.Security.AuthGapDhHopC6c -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
public import Computational.Proofs.SignalPqxdh.Security.Auth1KeyGapDhIdSim -- proof-setup: allow-public-import

/-!
# One-key `Auth` `G3 → G3.5` Case A + Case C combiner

**Checked by Lean.** Combines the per-index Case A (`DH1`) and Case C (`DH3`) `GapDhWithSign`
bounds into the union bound for `badAuthFgAnyLatched` on `runAuthFgLatchedSim1Key` against the
mixture reduction `fgAuth1KeyGapDhAdv4`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open OracleSpec OracleComp
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh1Key

namespace Proofs.SignalPqxdh.Security

/-! ## Case C (`DH3`-only) one-key `Auth` `GapDhWithSign` mixture (`G3 → G3.5_send`) -/

/-- Case C (`DH3`-only) one-key `Auth` `GapDhWithSign` mixture reduction (`G3 → G3.5_send`). -/
@[expose] def fgAuth1KeyGapDhSendAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapDhWithSignAdv where
  run U V := do
    let (sIdx, bIdx) ← unifGdhSign (sampleIndexRange2 S.N_send_tot S.N_spk_tot)
    fgAuth1KeyGapDhRunAt false sIdx bIdx S b A U V
  q_ddh  := authGdhQueryBudget S b
  q_sig  := 2 * min S.N_spk_tot S.N_recv
  q_prim := gdhPrimQueryBudget S b

theorem evalDist_gapDhWithSignExp_fgAuth1KeyGapDhSendAdv_eq (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    𝒟[gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhSendAdv S b A)] =
    𝒟[sampleIndexRange2 S.N_send_tot S.N_spk_tot >>= fun p =>
        gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhAdvAt false p.1 p.2 S b A)] := by
  have hStep1 :
      gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhSendAdv S b A) =
      (do
        let u ← sampleScalar32
        let v ← sampleScalar32
        let p ← sampleIndexRange2 S.N_send_tot S.N_spk_tot
        let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
          (fgAuth1KeyGapDhRunAt false p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v))
        return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) := by
    unfold gapDhWithSignExp fgAuth1KeyGapDhSendAdv
    congr 1; ext u; congr 1; ext v
    change (simulateQ (gapDhWithSignFullImpl P u ddh)
        (unifGdhSign (sampleIndexRange2 S.N_send_tot S.N_spk_tot) >>= fun p =>
          fgAuth1KeyGapDhRunAt false p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v)) >>=
      fun Z => pure (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))) = _
    rw [simulateQ_bind, simulateQ_gapDhWithSignFullImpl_unifGdhSign, bind_assoc]
  rw [hStep1]
  have hSwap1 :
      𝒟[do
        let u ← sampleScalar32
        let v ← sampleScalar32
        let p ← sampleIndexRange2 S.N_send_tot S.N_spk_tot
        let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
          (fgAuth1KeyGapDhRunAt false p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v))
        return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))] =
      𝒟[do
        let u ← sampleScalar32
        let p ← sampleIndexRange2 S.N_send_tot S.N_spk_tot
        let v ← sampleScalar32
        let Z ← simulateQ (gapDhWithSignFullImpl P u ddh)
          (fgAuth1KeyGapDhRunAt false p.1 p.2 S b A (P.x25519Base u) (P.x25519Base v))
        return (pow8 Z == pow8 (P.x25519 u (P.x25519Base v)))] := by
    refine OracleComp.evalDist_bind_congr_of_support sampleScalar32 _ _ (fun u _ => ?_)
    exact OracleComp.evalDist_bind_bind_swap sampleScalar32
      (sampleIndexRange2 S.N_send_tot S.N_spk_tot) _
  rw [hSwap1, OracleComp.evalDist_bind_bind_swap sampleScalar32
    (sampleIndexRange2 S.N_send_tot S.N_spk_tot)]
  refine OracleComp.evalDist_bind_congr_of_support
    (sampleIndexRange2 S.N_send_tot S.N_spk_tot) _ _ (fun _ _ => rfl)

theorem sum_gapDhWithSign_fgAuth1KeyGapDhSendAdv_eq (S : Setup) (P : Primitives)
    (ddh : Bytes → Bytes → Bytes → Bool) (pow8 : Bytes → Bytes)
    (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    (∑ idx ∈ Finset.range S.N_send_tot, ∑ bIdx ∈ Finset.range S.N_spk_tot,
      GapDhWithSignReal P ddh pow8 (fgAuth1KeyGapDhAdvAt false idx bIdx S b A)) =
    (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) *
      GapDhWithSignReal P ddh pow8 (fgAuth1KeyGapDhSendAdv S b A) := by
  have hExp := evalDist_gapDhWithSignExp_fgAuth1KeyGapDhSendAdv_eq P ddh pow8 S b A
  have hDouble := mul_toReal_sampleIndexRange2_bind_eq_double_sum_fg S.N_send_tot S.N_spk_tot
    (fun idx bIdx => gapDhWithSignExp P ddh pow8 (fgAuth1KeyGapDhAdvAt false idx bIdx S b A))
  unfold GapDhWithSignReal GapDhWithSign
  rw [hExp, ← hDouble]; ring

/-- Bounds `badAuthFgDh3Any` in `runAuthFgLatchedSim1Key` by `(N_spk_tot * N_send_tot)` times the
`GapDhWithSign` advantage of `fgAuth1KeyGapDhSendAdv`. -/
theorem prob_badAuthFgDh3Any_runAuthFgLatchedSim1Key_le_gapDhWithSign (S : Setup)
    (b : QueryBudget) (P : Primitives) (hP : CryptoWellFormedPrimitivesδ P)
    (A : BoundedAdv (AuthAdversary S) b) :
    (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
        pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal ≤
      (S.N_spk_tot : ℝ) * (S.N_send_tot : ℝ) *
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhSendAdv S b A) := by
  have hUnion :
      (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
          pure (badAuthFgDh3Any P b.q_ro x.2.2)] {true}).toReal ≤
        ∑ sIdx ∈ Finset.range S.N_send_tot, ∑ bIdx ∈ Finset.range S.N_spk_tot,
          (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
            pure (badAuthFgDh3At P b.q_ro sIdx bIdx
              x.2.2.base x.2.2.advRoLog x.2.2.respRecs)] {true}).toReal :=
    toReal_any_double_range_le_sum2 (runAuthFgLatchedSim1Key S P A.1) S.N_send_tot S.N_spk_tot
      (fun sIdx bIdx x => badAuthFgDh3At P b.q_ro sIdx bIdx
        x.2.2.base x.2.2.advRoLog x.2.2.respRecs)
  have hSum :
      (∑ sIdx ∈ Finset.range S.N_send_tot, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        (𝒟[runAuthFgLatchedSim1Key S P A.1 >>= fun x =>
          pure (badAuthFgDh3At P b.q_ro sIdx bIdx
            x.2.2.base x.2.2.advRoLog x.2.2.respRecs)] {true}).toReal) ≤
      (∑ sIdx ∈ Finset.range S.N_send_tot, ∑ bIdx ∈ Finset.range S.N_spk_tot,
        GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgAuth1KeyGapDhAdvAt false sIdx bIdx S b A)) :=
    Finset.sum_le_sum (fun sIdx hsIdx => Finset.sum_le_sum (fun bIdx hbIdx =>
      prob_badAuthFgDh3At_1Key_le_gapDhWithSign S b P hP A sIdx hsIdx bIdx hbIdx))
  rw [sum_gapDhWithSign_fgAuth1KeyGapDhSendAdv_eq S P P.isValidDhTriple P.pow8 b A] at hSum
  exact le_trans hUnion hSum

end Proofs.SignalPqxdh.Security
