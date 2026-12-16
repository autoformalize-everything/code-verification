/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.FsAtomicBoundsBase
import Computational.Proofs.ReductionDsl.FsSpkIoFacts
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.ReductionDsl.SizeBudgetBridge
import Mathlib.Tactic.Linarith

/-! # Salt, wire, and fallback bounds for `FsAtomicBounds` -/

public section

set_option autoImplicit false

open ReductionDsl (Expr Comp Ops Iface CostedReduction bits reductionSizeBudget
  atomicFsOps_sizeHonest atomicBaseSamplers_sizeHonest coinOnlyBaseIface saltPrfTargetIface
  wireOtccaTargetIface slotOtccaTargetIface fsaeadPubTargetIface fsaeadPubCodec fsaeadRatchetCodec
  atomicSig_ioCapSound atomicFsOps_noTbl fsPub_ioHonest fsPrg_ioHonest fsMulti_ioHonest
  fsSlot_ioHonest fsLSalt_ioHonest fsLWire_ioHonest)

namespace Computational.Proofs.ReductionDsl.FsAtomicBounds

open CryptoGames (Party)
open CryptoGames.AEAD.Costed (saltWireOps wireOps wireRedIface saltRedIface slotOtccaIface)
open CryptoGames.OTCCA.Costed (otccaOps)
open CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey SignalMessageProtoCodec
  maxForwardJumps)
open CryptoVerification.LibsignalSession (ratchetFsAdapterBudget fsRatchetCostBudget
  GRedBounded fsCostedBounds)
open Computational.Proofs.ReductionDsl.MacroLift (gTwoStageBounded_of_bounds
  dummyTwoStageRed_totalCost dummyTwoStageRed_size dummyTwoStageRed_totalQueries)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (exprCostBound compCostBound
  compilePureRed_size_le compilePureRed_size_le_nodes compilePureRed_totalQueries_le)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec
  sampleU64Comp sampleMsgKeyComp sampleIdealComp)
open Computational.Proofs.ReductionDsl.FsAtomicBundles

section SwProgBounds

open CryptoGames.Ratchet.LibsignalInst.Costed

variable {Pt : Type} [DecidableEq Pt]
  (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

private lemma slotSwSamp_queries (s) :
    ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries (fun _ => 1) (fun _ => 0) ≤ 0 := by
  rcases s with u | (_ | N | (_ | _)) <;> try cases u
  all_goals simp [slotSwMacroBundle, sampleIdealComp, sampleU64Comp, sampleMsgKeyComp, Comp.queries]

omit [DecidableEq Pt] in
private lemma adapterCost_close {cI cH cF uC cC qR qep : ℕ}
    (hI : cI ≤ 8000000 + 400 * qR) (hH : cH ≤ 5000000 + 200 * qR) (hF : cF ≤ 100)
    (hu : uC ≤ 1000) (hc : cC ≤ 200000) :
    cI + qR * max uC (cH + cC) + cF ≤ ratchetFsAdapterBudget qR qep := by
  have hmax : max uC (cH + cC) ≤ 6000000 + 200 * qR := by omega
  have := Nat.mul_le_mul_left qR hmax; have := fs_poly_le_ratchetFsAdapterBudget qR qep; nlinarith

theorem fsSlotSaltRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) :
    GRedBounded (fsSlotSaltRedAtomic (Pt := Pt) C ℓ encT idOf qR j)
      (fun _ => 1) (fun _ => 0) qR qR (ratchetFsAdapterBudget qR qep) := by
  have hbud := fs_poly_le_ratchetFsAdapterBudget qR qep
  have hqR_le : qR ≤ ratchetFsAdapterBudget qR qep := by omega
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hmfj : maxForwardJumps = 25000 := rfl
  have hN : (if CryptoGames.FSAEAD.Thm5.isLookaheadHop j then qR + (maxForwardJumps + 1) else qR) ≤
      qR + 25002 := by split_ifs <;> omega
  have hj1 : j / 2 ≤ qR + 25002 := by omega
  have hj2 : j / 2 + 1 ≤ qR + 25002 := by omega
  have hc1 : bits 1 = 1 := rfl
  refine CryptoVerification.E2E.Costed.gRedBounded_of_bounds _ _ _ _ _ _ ?_ ?_ ?_
    (atomicFsOps_sizeHonest ℓ Pt C encT) (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsSlot_ioHonest ℓ Pt C encT)
  · dsimp only [fsSlotSaltRedAtomic]
    have hl1 : ∀ {Γ}, compCostBound swOpCU slotSwSC slotSwQC
        (otImplEncC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)) ≤
        3000000 + 50 * qR := fun {_} => (compCostBound_le_UB _ _ _ _).trans (by
      dsimp only [otImplEncC, sampleSlotIdealC, isSomeE, encRE,
        saltWireOps, Ops.sum, otccaOps, slotOtccaIface, Iface.withSamp]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, swOpCU, slotSwSC]; omega)
    have hl2 : ∀ {Γ}, compCostBound swOpCU slotSwSC slotSwQC
        (otImplDecC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (Γ := Γ)) ≤
        1000000 + 50 * qR := fun {_} => (compCostBound_le_UB _ _ _ _).trans (by
      dsimp only [otImplDecC, orE, eqChalSomeE, eqADE, eqCE, decRE, saltWireOps, Ops.sum, otccaOps]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, swOpCU]; omega)
    have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT idOf (j / 2) qR
      (bits_le_qR_add_15 hj1) (bits_le_qR_add_15 hj2) _ _ _ _ hl1 hl2
      (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR)
      (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false false qR)
    refine (compilePureRed_totalCost_le_UB (ReductionDsl.slotOtccaCodec ℓ Pt)
      (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl swOpCU slotSwSC slotSwQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (slotSwSampMacro_cost_le C ℓ encT idOf hℓ)
      (slotSwQueryMacro_cost_le C ℓ encT idOf hℓ)
      (cInit := 8000000 + 400 * qR) (cHandle := 5000000 + 200 * qR) (cFin := 20) ?_ hh ?_ qR).trans ?_
    · dsimp only [slotSaltRedProg, slotSaltInitC, sampleSlotSeedC, emptySaltSlotStE,
        saltWireOps, Ops.sum, otccaOps, slotOtccaIface, Iface.withSamp]
      unfold_vars; dsimp only [compCostBound, exprCostBound, slotSwSC]; simp only [hc1]; omega
    · dsimp only [slotSaltRedProg]; unfold_vars; dsimp only [compCostBound, exprCostBound]; omega
    · exact adapterCost_close le_rfl le_rfl (by omega)
        (by dsimp [slotOtccaTargetIface]; omega) (by dsimp [ReductionDsl.slotOtccaCodec]; omega)
  · refine SizeBudgetBridge.size_le_budget_of_log_cost_mono
      (C₀ := 1000000) (C₁ := 20) (by norm_num) (by norm_num) hqR_le ?_
    dsimp only [fsSlotSaltRedAtomic]
    refine (compilePureRed_size_le_nodes (ReductionDsl.slotOtccaCodec ℓ Pt)
      (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl 650
      (fun o => Nat.le_of_succ_le (swOpMacro_size_le C ℓ encT idOf o))
      (fun s => Nat.le_of_succ_le (slotSwSampMacro_size_le C ℓ encT idOf hℓ s))
      (fun g => Nat.le_of_succ_le (slotSwQueryMacro_size_le C ℓ encT idOf g))).trans ?_
    have hbN := bits_le_bits_add_16 hN
    have hhS := slotRedHandleC_size_le (Pt := Pt) C ℓ encT idOf (j / 2) qR
      (bits_le_bits_add_16 hj1) (bits_le_bits_add_16 hj2)
      (otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1)
      (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1)
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR)
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR)
      (fun {Γ} => by
        dsimp only [otImplEncC, sampleSlotIdealC, isSomeE, encRE, saltWireOps, Ops.sum, otccaOps]
        unfold_vars; dsimp only [Comp.size, Expr.size, Sum.elim]; omega)
      (fun {Γ} => by
        dsimp only [otImplDecC, orE, eqChalSomeE, eqADE, eqCE, decRE, saltWireOps, Ops.sum, otccaOps]
        unfold_vars; dsimp only [Comp.size, Expr.size, Sum.elim]; omega)
      (fun {Γ} => (slotSaltEncC_size_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR).trans (by omega))
      (fun {Γ} => slotSaltDecC_size_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false false qR)
    have hhN := slotRedHandleC_nodes_le (Pt := Pt) C ℓ encT idOf (j / 2)
      (otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1)
      (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1)
      (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 false qR)
      (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 false false qR)
      (fun {Γ} => by
        dsimp only [otImplEncC, sampleSlotIdealC, isSomeE, encRE]; unfold_vars
        dsimp only [Comp.nodes, Expr.nodes]; omega)
      (fun {Γ} => by
        dsimp only [otImplDecC, orE, eqChalSomeE, eqADE, eqCE, decRE]; unfold_vars
        dsimp only [Comp.nodes, Expr.nodes]; omega)
      (fun {Γ} => (slotSaltEncC_nodes_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR).trans (by omega))
      (fun {Γ} => slotSaltDecC_nodes_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false false qR)
    dsimp only [CostedReduction.size, CostedReduction.nodes, slotSaltRedProg, slotSaltInitC,
      sampleSlotSeedC, emptySaltSlotStE]
    generalize hhs : (slotRedHandleC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (j / 2)
      _ _ _ _).size = hs
    generalize hhn : (slotRedHandleC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (j / 2)
      _ _ _ _).nodes = hn
    have : hs ≤ 900 + 8 * bits qR := hhs ▸ hhS
    have : hn ≤ 900 := hhn ▸ hhN
    unfold_vars; dsimp only [Comp.size, Expr.size, Comp.nodes, Expr.nodes]; simp only [hc1]; omega
  · dsimp only [fsSlotSaltRedAtomic]
    refine (compilePureRed_totalQueries_le (ReductionDsl.slotOtccaCodec ℓ Pt)
      (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => 1) (fun _ => 0)
      (fun _ => 1) (fun _ => 0) (slotSwSamp_queries C ℓ encT idOf)
      (fun g => by cases g <;> simp [slotSwMacroBundle, Comp.queries]) qR).trans ?_
    simp [CostedReduction.totalQueries, slotSaltRedProg, slotSaltInitC, slotRedHandleC,
      slotRedEncC, slotRedDecC, otImplEncC, otImplDecC, slotSaltEncC, slotSaltDecC,
      slotKeyOfC, sampleSlotSeedC, sampleSlotIdealC, sampleSlotMsgKeyC,
      querySlotEncC, querySlotDecC, Comp.queries]

theorem fsLSaltRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) :
    GRedBounded (fsLSaltRedAtomic (Pt := Pt) C ℓ encT idOf)
      (fun _ => 1) (fun _ => 0) qR qR (ratchetFsAdapterBudget qR qep) := by
  have hbud := fs_poly_le_ratchetFsAdapterBudget qR qep
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  refine CryptoVerification.E2E.Costed.gRedBounded_of_bounds_const _ _ _ _ _ _ ?_ ?_ ?_
    (atomicFsOps_sizeHonest ℓ Pt C encT) (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsLSalt_ioHonest ℓ Pt C encT)
  · dsimp only [fsLSaltRedAtomic]
    refine (compilePureRed_totalCost_le_UB (ReductionDsl.slotOtccaCodec ℓ Pt)
      (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl swOpCU lSaltSC lSaltQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (lSaltSampMacro_cost_le C ℓ encT idOf hℓ)
      (lSaltQueryMacro_cost_le C ℓ encT idOf)
      (cInit := 100) (cHandle := 3500000) (cFin := 50) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [lSaltRedProg, lSaltInitC, sampleSaltBoolC,
        saltWireOps, Ops.sum, otccaOps, saltRedIface, Iface.withSamp]
      unfold_vars; dsimp only [compCostBound, exprCostBound, lSaltSC]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [lSaltRedProg, lSaltEncC, lSaltDecC, sampleSaltIdealC, querySaltPrfC,
        isSomeE, saltOfE, encKE, decKE, orE, eqChalSomeE, eqADE, eqCE, eqSaltE,
        saltWireOps, Ops.sum, otccaOps, saltRedIface, Iface.withSamp]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, swOpCU, lSaltSC, lSaltQC]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [lSaltRedProg, lSaltFinishC, eqBoolE, saltWireOps, Ops.sum, otccaOps]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB]; omega
    · exact adapterCost_close (by omega) (by omega) (by omega)
        (by dsimp [saltPrfTargetIface]; omega) (by dsimp [ReductionDsl.slotOtccaCodec]; omega)
  · dsimp only [fsLSaltRedAtomic]
    refine (compilePureRed_size_le (ReductionDsl.slotOtccaCodec ℓ Pt)
      (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl 650 (by omega)
      (swOpMacro_size_le C ℓ encT idOf) (lSaltSampMacro_size_le C ℓ encT idOf hℓ)
      (lSaltQueryMacro_size_le C ℓ encT idOf)).trans ?_
    dsimp only [CostedReduction.size, lSaltRedProg, lSaltInitC, lSaltEncC, lSaltDecC, lSaltFinishC,
      sampleSaltBoolC, sampleSaltIdealC, querySaltPrfC, isSomeE, saltOfE, encKE, decKE, orE,
      eqChalSomeE, eqADE, eqCE, eqSaltE, eqBoolE, saltWireOps, Ops.sum, otccaOps]
    unfold_vars; dsimp only [Comp.size, Expr.size, Sum.elim]; simp only [reductionSizeBudget_eq]
    omega
  · dsimp only [fsLSaltRedAtomic]
    refine (compilePureRed_totalQueries_le (ReductionDsl.slotOtccaCodec ℓ Pt)
      (lSaltMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => 1) (fun _ => 0)
      (fun _ => 1) (fun _ => 0)
      (fun s => by
        rcases s with (e | ⟨⟩) | (_ | N | e)
        · exact nomatch e
        · simp [lSaltMacroBundle, sampleIdealComp, sampleU64Comp, Comp.queries]
        · simp [lSaltMacroBundle, Comp.queries]
        · simp [lSaltMacroBundle, Comp.queries]
        · exact nomatch e)
      (fun g => by cases g; simp [lSaltMacroBundle, Comp.queries]) qR).trans ?_
    simp [CostedReduction.totalQueries, lSaltRedProg, lSaltInitC, lSaltEncC, lSaltDecC,
      lSaltFinishC, sampleSaltBoolC, sampleSaltIdealC, querySaltPrfC, Comp.queries]

theorem fsSlotWireRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep j : ℕ)
    (hj : j ≤ 2 * (qR + maxForwardJumps + 1)) :
    GRedBounded (fsSlotWireRedAtomic (Pt := Pt) C ℓ encT idOf qR j)
      (fun _ => 1) (fun _ => 0) qR qR (ratchetFsAdapterBudget qR qep) := by
  have hbud := fs_poly_le_ratchetFsAdapterBudget qR qep
  have hqR_le : qR ≤ ratchetFsAdapterBudget qR qep := by omega
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hmfj : maxForwardJumps = 25000 := rfl
  have hj1 : j / 2 ≤ qR + 25002 := by omega
  have hj2 : j / 2 + 1 ≤ qR + 25002 := by omega
  refine CryptoVerification.E2E.Costed.gRedBounded_of_bounds _ _ _ _ _ _ ?_ ?_ ?_
    (atomicFsOps_sizeHonest ℓ Pt C encT) (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsSlot_ioHonest ℓ Pt C encT)
  · dsimp only [fsSlotWireRedAtomic]
    have hh := slotRedHandleC_cost_le (Pt := Pt) C ℓ encT idOf (j / 2) qR
      (bits_le_qR_add_15 hj1) (bits_le_qR_add_15 hj2) _ _ _ _
      (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR)
      (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true false qR)
      (fun {Γ} => slotSaltEncC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true qR)
      (fun {Γ} => slotSaltDecC_cost_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false true qR)
    refine (compilePureRed_totalCost_le_UB (ReductionDsl.slotOtccaCodec ℓ Pt)
      (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl swOpCU slotSwSC slotSwQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (slotSwSampMacro_cost_le C ℓ encT idOf hℓ)
      (slotSwQueryMacro_cost_le C ℓ encT idOf hℓ)
      (cInit := 50) (cHandle := 5000000 + 200 * qR) (cFin := 20) ?_ hh ?_ qR).trans ?_
    · dsimp only [slotWireRedProg, emptySaltSlotStE, compCostBound, exprCostBound]; omega
    · dsimp only [slotWireRedProg]; unfold_vars; dsimp only [compCostBound, exprCostBound]; omega
    · exact adapterCost_close (by omega) le_rfl (by omega)
        (by dsimp [slotOtccaTargetIface]; omega) (by dsimp [ReductionDsl.slotOtccaCodec]; omega)
  · refine SizeBudgetBridge.size_le_budget_of_log_cost_mono
      (C₀ := 1000000) (C₁ := 20) (by norm_num) (by norm_num) hqR_le ?_
    dsimp only [fsSlotWireRedAtomic]
    refine (compilePureRed_size_le_nodes (ReductionDsl.slotOtccaCodec ℓ Pt)
      (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl 650
      (fun o => Nat.le_of_succ_le (swOpMacro_size_le C ℓ encT idOf o))
      (fun s => Nat.le_of_succ_le (slotSwSampMacro_size_le C ℓ encT idOf hℓ s))
      (fun g => Nat.le_of_succ_le (slotSwQueryMacro_size_le C ℓ encT idOf g))).trans ?_
    have hhS := slotRedHandleC_size_le (Pt := Pt) C ℓ encT idOf (j / 2) qR
      (bits_le_bits_add_16 hj1) (bits_le_bits_add_16 hj2) _ _ _ _
      (fun {Γ} => (slotSaltEncC_size_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR).trans (by omega))
      (fun {Γ} => slotSaltDecC_size_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true false qR)
      (fun {Γ} => (slotSaltEncC_size_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true qR).trans (by omega))
      (fun {Γ} => slotSaltDecC_size_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false true qR)
    have hhN := slotRedHandleC_nodes_le (Pt := Pt) C ℓ encT idOf (j / 2) _ _ _ _
      (fun {Γ} => (slotSaltEncC_nodes_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false qR).trans (by omega))
      (fun {Γ} => slotSaltDecC_nodes_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true false qR)
      (fun {Γ} => (slotSaltEncC_nodes_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf true qR).trans (by omega))
      (fun {Γ} => slotSaltDecC_nodes_le (Pt := Pt) (Γ := Γ) C ℓ encT idOf false true qR)
    dsimp only [CostedReduction.size, CostedReduction.nodes, slotWireRedProg, emptySaltSlotStE]
    generalize hhs : (slotRedHandleC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (j / 2)
      _ _ _ _).size = hs
    generalize hhn : (slotRedHandleC (Pt := Pt) C clampedProtoSignalCodec ℓ encT idOf 1 1 (j / 2)
      _ _ _ _).nodes = hn
    have : hs ≤ 900 + 8 * bits qR := hhs ▸ hhS
    have : hn ≤ 900 := hhn ▸ hhN
    unfold_vars; dsimp only [Comp.size, Expr.size, Comp.nodes, Expr.nodes]; omega
  · dsimp only [fsSlotWireRedAtomic]
    refine (compilePureRed_totalQueries_le (ReductionDsl.slotOtccaCodec ℓ Pt)
      (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => 1) (fun _ => 0)
      (fun _ => 1) (fun _ => 0) (slotSwSamp_queries C ℓ encT idOf)
      (fun g => by cases g <;> simp [slotSwMacroBundle, Comp.queries]) qR).trans ?_
    simp [CostedReduction.totalQueries, slotWireRedProg, slotRedHandleC, slotRedEncC, slotRedDecC,
      slotSaltEncC, slotSaltDecC, slotKeyOfC, sampleSlotIdealC, sampleSlotMsgKeyC,
      querySlotEncC, querySlotDecC, Comp.queries]

theorem fsLWireRedAtomic_bounds (hℓ : ℓ < 10 ^ 6) (qR qep : ℕ) :
    GRedBounded (fsLWireRedAtomic (Pt := Pt) C ℓ encT idOf qR)
      (fun _ => 1) (fun _ => 0) qR qR (ratchetFsAdapterBudget qR qep) := by
  have hdiv : ℓ / 32 ≤ 31250 := by omega
  have hb0 : bits 0 = 1 := rfl
  refine CryptoVerification.E2E.Costed.gRedBounded_of_bounds _ _ _ _ _ _ ?_ ?_ ?_
    (atomicFsOps_sizeHonest ℓ Pt C encT) (atomicBaseSamplers_sizeHonest ℓ Pt)
    (atomicSig_ioCapSound ℓ Pt) (atomicFsOps_noTbl ℓ Pt C encT) (fsLWire_ioHonest ℓ Pt C encT)
  · dsimp only [fsLWireRedAtomic]
    refine (compilePureRed_totalCost_le_UB (ReductionDsl.slotOtccaCodec ℓ Pt)
      (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl swOpCU lWireSC lWireQC
      (swOpMacro_cost_le C ℓ encT idOf hℓ) (lWireSampMacro_cost_le C ℓ encT idOf)
      (lWireQueryMacro_cost_le C ℓ encT idOf hℓ)
      (cInit := 50) (cHandle := 500000 + 100 * qR) (cFin := 100) ?_ ?_ ?_ qR).trans ?_
    · dsimp only [lWireRedProg, compCostBound, exprCostBound]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [lWireRedProg, lWireEncC, lWireDecC, wireSlotE,
        queryWireEncC, queryWireDecC, saltOfE, eqSaltE, idsOfE, hdrOfE, eqHdrE, fitPlainE, orE,
        saltWireOps, Ops.sum, otccaOps, wireOps, wireRedIface, Iface.withSamp]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, swOpCU, lWireQC]
      simp only [hb0]; omega
    · refine (compCostBound_le_UB _ _ _ _).trans ?_
      dsimp only [lWireRedProg, lWireFinishC, sampleWireBoolC, orE,
        saltWireOps, Ops.sum, otccaOps, wireRedIface, Iface.withSamp]
      unfold_vars; dsimp only [compCostBoundUB, exprCostBoundUB, lWireSC]; simp only [hb0]; omega
    · exact adapterCost_close (by omega) (by omega) (by omega)
        (by dsimp [wireOtccaTargetIface]; omega) (by dsimp [ReductionDsl.slotOtccaCodec]; omega)
  · have hqR_le : qR ≤ ratchetFsAdapterBudget qR qep := by
      have := fs_poly_le_ratchetFsAdapterBudget qR qep; omega
    refine SizeBudgetBridge.size_le_budget_of_log_cost_mono
      (C₀ := 1000000) (C₁ := 1500) (by norm_num) (by norm_num) hqR_le ?_
    dsimp only [fsLWireRedAtomic]
    refine (compilePureRed_size_le (ReductionDsl.slotOtccaCodec ℓ Pt)
      (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl 650 (by omega)
      (swOpMacro_size_le C ℓ encT idOf) (lWireSampMacro_size_le C ℓ encT idOf)
      (lWireQueryMacro_size_le C ℓ encT idOf)).trans ?_
    dsimp only [CostedReduction.size, lWireRedProg, lWireEncC, lWireDecC, lWireFinishC,
      wireSlotE, sampleWireBoolC, queryWireEncC, queryWireDecC, saltOfE, eqSaltE, idsOfE,
      hdrOfE, eqHdrE, fitPlainE, orE, saltWireOps, Ops.sum, otccaOps, wireOps]
    unfold_vars; dsimp only [Comp.size, Expr.size, Sum.elim]; simp only [hb0]; omega
  · dsimp only [fsLWireRedAtomic]
    refine (compilePureRed_totalQueries_le (ReductionDsl.slotOtccaCodec ℓ Pt)
      (lWireMacroBundle (Pt := Pt) C ℓ encT idOf) _ rfl rfl (fun _ => 1) (fun _ => 0)
      (fun _ => 1) (fun _ => 0)
      (fun s => by
        rcases s with e | (_ | N | e)
        · exact nomatch e
        · simp [lWireMacroBundle, Comp.queries]
        · simp [lWireMacroBundle, Comp.queries]
        · exact nomatch e)
      (fun g => by cases g <;> simp [lWireMacroBundle, Comp.queries]) qR).trans ?_
    simp [CostedReduction.totalQueries, lWireRedProg, lWireEncC, lWireDecC, lWireFinishC,
      sampleWireBoolC, queryWireEncC, queryWireDecC, Comp.queries]

omit [DecidableEq Pt] in
theorem fsCostedRedsBoundedWitness_bounds (qR qep : ℕ) :
    fsCostedBounds qR qep (fsCostedRedsBoundedWitness (Pt := Pt) C codec ℓ encT idOf) := by
  have hbud := fs_poly_le_ratchetFsAdapterBudget qR qep
  have hbud_hyb := fs_poly_le_fsRatchetCostBudget qR qep
  have hmax21 : max 1 21 = 21 := rfl
  have hmax22 : max 1 22 = 22 := rfl
  have hOps := atomicFsOps_sizeHonest ℓ Pt C encT
  have hSamp := atomicBaseSamplers_sizeHonest ℓ Pt
  have hSig := atomicSig_ioCapSound ℓ Pt
  have hNT := atomicFsOps_noTbl ℓ Pt C encT
  refine ⟨?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_, ?_, fun _ _ => ?_, ?_,
    fun _ _ => ?_, fun _ => ?_⟩
  all_goals
    first
      | (refine CryptoVerification.E2E.Costed.gRedBounded_of_bounds_const _ _ _ _ _ _
            ?_ ?_ ?_ hOps hSamp hSig hNT (by first
              | exact fsPub_ioHonest ℓ Pt C encT
              | exact fsSlot_ioHonest ℓ Pt C encT
              | exact fsLSalt_ioHonest ℓ Pt C encT
              | exact fsLWire_ioHonest ℓ Pt C encT)
         · simp only [CostedReduction.totalCost, fsCostedRedsBoundedWitness, Comp.cost, Expr.cost,
             fsaeadPubTargetIface, slotOtccaTargetIface, saltPrfTargetIface, wireOtccaTargetIface,
             fsaeadPubCodec, ReductionDsl.slotOtccaCodec, Nat.reduceAdd, hmax21]; omega
         · simp only [CostedReduction.size, fsCostedRedsBoundedWitness, Comp.size, Expr.size,
             reductionSizeBudget_eq]; omega
         · simp only [CostedReduction.totalQueries, fsCostedRedsBoundedWitness, Comp.queries]; omega)
      | (refine gTwoStageBounded_of_bounds _ _ _ _ _ _ ?_ ?_ ?_ hOps hSamp hSig hNT (by first
              | exact fsPrg_ioHonest ℓ Pt C encT
              | exact fsMulti_ioHonest ℓ Pt C encT)
         · dsimp only [fsCostedRedsBoundedWitness]; rw [dummyTwoStageRed_totalCost]
           dsimp only [coinOnlyBaseIface, slotOtccaTargetIface, fsaeadRatchetCodec]
           simp only [Expr.cost, Nat.reduceAdd, hmax22]; omega
         · refine Nat.le_trans ?_ (Nat.le_add_right reductionSizeBudget _)
           dsimp only [fsCostedRedsBoundedWitness]; rw [dummyTwoStageRed_size]
           simp only [Expr.size, reductionSizeBudget_eq]; omega
         · dsimp only [fsCostedRedsBoundedWitness]; rw [dummyTwoStageRed_totalQueries]
           try exact Nat.zero_le _)

end SwProgBounds

end Computational.Proofs.ReductionDsl.FsAtomicBounds
