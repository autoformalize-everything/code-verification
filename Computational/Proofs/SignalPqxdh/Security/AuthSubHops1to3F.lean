/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.AuthSubHops1to3 -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhB -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# PQXDH authentication sub-hop 1 (`G3.5 → G3.6`, `RootKdfRO`): cutoff hybrid

Defines `rootRoCache` collision bounds, the parameterized `G3.5 ↔ G3.6` cutoff experiment
`authRkCutoffExp`, and its `SlotM` pre-sampling equivalence `evalDist_preSample_authRk_eq_cutoff`.
-/

public section

set_option autoImplicit false

open scoped ENNReal BigOperators
open OracleComp OracleSpec MeasureTheory
open SignalPqxdh SignalPqxdh.Security
open _root_.Proofs.SignalPqxdh.Security
open _root_.Proofs.SignalPqxdh.Security.FgGapDh

namespace SignalPqxdh.Security.AuthSubHops1to3

/-! ## `RootKdfRO` cache helpers and collision bound -/

@[expose] def bytesToWord256Nat : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * bytesToWord256Nat bs

@[expose] def encodeLEBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat (x % 256) :: encodeLEBytes n (x / 256)

theorem encodeLEBytes_succ (n x : Nat) :
    encodeLEBytes (n + 1) x = UInt8.ofNat (x % 256) :: encodeLEBytes n (x / 256) := rfl

theorem bytesToWord256Nat_encodeLEBytes : ∀ (n x : Nat), x < 256 ^ n →
    bytesToWord256Nat (encodeLEBytes n x) = x
  | 0, x, hx => by simp at hx; simp [encodeLEBytes, bytesToWord256Nat, hx]
  | n + 1, x, hx => by
    rw [encodeLEBytes_succ, bytesToWord256Nat]
    have hdiv : x / 256 < 256 ^ n := by rw [pow_succ'] at hx; omega
    rw [bytesToWord256Nat_encodeLEBytes n (x / 256) hdiv]
    have hmod : (UInt8.ofNat (x % 256)).toNat = x % 256 := by simp
    omega

theorem word256ToBytes_eq_encodeLEBytes (w : BitVec 256) :
    word256ToBytes w = encodeLEBytes 32 w.toNat := by
  unfold word256ToBytes
  have hgen : ∀ (k : Nat) (x : Nat),
      List.ofFn (fun (i : Fin k) => UInt8.ofNat ((x >>> (8 * i.val)) % 256)) =
        encodeLEBytes k x := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [List.ofFn_succ, encodeLEBytes_succ]
      congr 1
      rw [← ih (x / 256)]
      congr 1
      funext i
      simp only [Fin.val_succ, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_div_eq_div_mul]
      have hpow : 256 * 2 ^ (8 * i.val) = 2 ^ (8 * (i.val + 1)) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
        congr 1; ring
      rw [hpow]
  exact hgen 32 w.toNat

theorem word256ToBytes_injective : Function.Injective word256ToBytes := by
  intro w1 w2 h
  rw [word256ToBytes_eq_encodeLEBytes, word256ToBytes_eq_encodeLEBytes] at h
  have h1 := bytesToWord256Nat_encodeLEBytes 32 w1.toNat (by have := w1.isLt; simpa using this)
  have h2 := bytesToWord256Nat_encodeLEBytes 32 w2.toNat (by have := w2.isLt; simpa using this)
  apply BitVec.eq_of_toNat_eq
  rw [← h1, ← h2, h]

theorem evalDist_sampleBytes32_beq_le (target : Bytes) :
    𝒟[sampleBytes32 >>= fun rk => pure (target == rk)] {true} ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
  unfold sampleBytes32
  have hmap : ((word256ToBytes <$> ($ᵗ BitVec 256)) >>= fun rk => pure (target == rk)) =
      (fun x : BitVec 256 => target == word256ToBytes x) <$> ($ᵗ BitVec 256) := by
    simp [map_eq_bind_pure_comp]
  rw [hmap, evalDist_map ($ᵗ BitVec 256) Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true),
    SampleableType.evalDist_bitVec]
  have hpre : ((fun x : BitVec 256 => target == word256ToBytes x) ⁻¹' {true}) =
      {x : BitVec 256 | target == word256ToBytes x} := by
    ext x; simp
  rw [hpre, ProbabilityTheory.uniformOn_univ_apply_setOf]
  have hcard : (Finset.filter (fun x : BitVec 256 =>
      (target == word256ToBytes x) = true) Finset.univ).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha hb
    exact word256ToBytes_injective (ha.symm.trans hb)
  have hinv : (1 : ℝ≥0∞) / (Fintype.card (BitVec 256) : ℝ≥0∞) =
      ENNReal.ofReal (1 / (2 : ℝ) ^ 256) := by
    rw [Fintype.card_bitVec, div_eq_mul_inv, one_mul, one_div,
        ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
    simp; norm_num
  rw [← hinv]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

end SignalPqxdh.Security.AuthSubHops1to3
