/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import immCapC appears in public SessChainBudget feasibility fields

/-!
# Tiered Static Advice Budgets for the 8-Hop Banked Session Chain (`TightAdviceBudget`)

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Parameterizes the 8-hop banked Session chain linkers by a `SessChainBudget` assigning each of the
34 dynamic Session reductions to five static `(ramProgramBits, length)` tiers (`XS`, `S`, `M1`,
`M2`, `L`) plus a tight `refuseCorrB0` cap (`bits < 2 ^ 20`, `len ≤ 405`).
-/

public section

set_option autoImplicit false

open CryptoGames.LibsignalSession (maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (spkSwapHybridCount)
open CryptoVerification.E2E.RAM (SessionRAMReds fsQ)
open MainSecurity (OracleRAMTransducer TwoStageRAMTransducer ramProgramBits)
open Computational.Proofs.WordRAM.Link.BankedChainExec (immCapC)

namespace Computational.Proofs.WordRAM.Session.TightAdviceBudget

/-- Total `ramProgramBits` across the 3 phases of a 1-stage `OracleRAMTransducer`. -/
@[expose] def red1Bits (R : OracleRAMTransducer) : ℕ :=
  ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP

/-- Total instruction count across the 3 phases of a 1-stage `OracleRAMTransducer`. -/
@[expose] def red1Len (R : OracleRAMTransducer) : ℕ :=
  R.initP.length + R.handleP.length + R.finishP.length

/-- Total `ramProgramBits` across the 6 phases of a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def red2Bits (R : TwoStageRAMTransducer) : ℕ :=
  ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.resumeP +
    ramProgramBits R.handlePostP + ramProgramBits R.chDoneP + ramProgramBits R.finishP

/-- Total instruction count across the 6 phases of a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def red2Len (R : TwoStageRAMTransducer) : ℕ :=
  R.initP.length + R.handlePreP.length + R.resumeP.length +
    R.handlePostP.length + R.chDoneP.length + R.finishP.length

/-- Static cap predicate for a 1-stage `OracleRAMTransducer` at `(B, L)`. -/
@[expose] def Red1StaticCap (B L : ℕ) (R : OracleRAMTransducer) : Prop :=
  red1Bits R ≤ B ∧ red1Len R ≤ L

/-- Static cap predicate for a 2-stage `TwoStageRAMTransducer` at `(B, L)`. -/
@[expose] def Red2StaticCap (B L : ℕ) (R : TwoStageRAMTransducer) : Prop :=
  red2Bits R ≤ B ∧ red2Len R ≤ L

theorem Red1StaticCap.mono {B₁ L₁ B₂ L₂ : ℕ} {R : OracleRAMTransducer}
    (hB : B₁ ≤ B₂) (hL : L₁ ≤ L₂) (h : Red1StaticCap B₁ L₁ R) : Red1StaticCap B₂ L₂ R :=
  ⟨h.1.trans hB, h.2.trans hL⟩

theorem Red2StaticCap.mono {B₁ L₁ B₂ L₂ : ℕ} {R : TwoStageRAMTransducer}
    (hB : B₁ ≤ B₂) (hL : L₁ ≤ L₂) (h : Red2StaticCap B₁ L₁ R) : Red2StaticCap B₂ L₂ R :=
  ⟨h.1.trans hB, h.2.trans hL⟩

/-- Sharp Session advice budget (`2 ^ 36` bits). -/
@[expose] def sessionAdviceBudgetTight : ℕ := 2 ^ 36

/-- Tiered static advice budget for the 8-hop banked Session chain. -/
structure SessChainBudget where
  D_sess : ℕ
  codeSlack : ℕ
  refuseInstr : ℕ
  tierXS_B : ℕ
  tierXS_L : ℕ
  tierXS_I : ℕ
  tierS_B : ℕ
  tierS_L : ℕ
  tierS_I : ℕ
  tierM1_B : ℕ
  tierM1_L : ℕ
  tierM1_I : ℕ
  tierM2_B : ℕ
  tierM2_L : ℕ
  tierM2_I : ℕ
  tierL_B : ℕ
  tierL_L : ℕ
  tierL_I : ℕ
  hRefuseCode : 5 * 1048576 + 10000 ≤ codeSlack
  hRefuseInstr : 1048576 + 11500 * 405 + 200000 ≤ refuseInstr
  hXS_step : tierXS_B + 11500 * tierXS_L + 500 * 60 + 500 * 24 + 200000 ≤ tierXS_I
  hS_step : tierS_B + 11500 * tierS_L + 500 * 60 + 500 * 24 + 200000 ≤ tierS_I
  hM1_step : tierM1_B + 11500 * tierM1_L + 500 * 60 + 500 * 24 + 200000 ≤ tierM1_I
  hM2_step : tierM2_B + 11500 * tierM2_L + 500 * 60 + 500 * 24 + 200000 ≤ tierM2_I
  hL_step : tierL_B + 11500 * tierL_L + 500 * 60 + 500 * 24 + 200000 ≤ tierL_I
  hCodeMax : 5 * tierL_B + 120 + 60 + 24 + 10000 ≤ codeSlack
  hCodeImm : 8 * codeSlack + 4 * 2 ^ 192 + 50000 < immCapC
  hCodeImmCoin : 7 * codeSlack + 5 * tierL_B + 4 * 2 ^ 192 + 50000 < immCapC
  hMono_B : tierXS_B ≤ tierS_B ∧ tierS_B ≤ tierM1_B ∧ tierM1_B ≤ tierM2_B ∧ tierM2_B ≤ tierL_B
  hMono_I : tierXS_I ≤ tierS_I ∧ tierS_I ≤ tierM1_I ∧ tierM1_I ≤ tierM2_I ∧ tierM2_I ≤ tierL_I
  hMaxPath :
    refuseInstr + tierM1_I + tierXS_I + tierL_I + tierXS_I + tierS_I + tierXS_I + tierXS_I +
      2750000 ≤ D_sess

/-- Worst-case 8-hop path instruction accumulator of a `SessChainBudget`. -/
@[expose] def SessChainBudget.maxInstr (B : SessChainBudget) : ℕ :=
  B.refuseInstr + B.tierM1_I + B.tierXS_I + B.tierL_I +
    B.tierXS_I + B.tierS_I + B.tierXS_I + B.tierXS_I

/-- Worst-case depth-4 `FsG` accumulator (`refuse + M1 + XS + L`). -/
@[expose] def SessChainBudget.fsDepth4Max (B : SessChainBudget) : ℕ :=
  B.refuseInstr + B.tierM1_I + B.tierXS_I + B.tierL_I

theorem SessChainBudget.codeLen_le {B : SessChainBudget} {bits : ℕ} (hb : bits ≤ B.tierL_B) :
    5 * bits + 120 + 60 + 24 + 10000 ≤ B.codeSlack := by
  have := B.hCodeMax; omega

theorem SessChainBudget.coinInstr_le {bits len capB capL capI : ℕ}
    (hStep : capB + 11500 * capL + 500 * 60 + 500 * 24 + 200000 ≤ capI)
    (hb : bits ≤ capB) (hl : len ≤ capL) : bits + 10000 * len ≤ capI := by omega

theorem SessChainBudget.closeAdv_l2_le (B : SessChainBudget) {acc : ℕ} (h : acc ≤ B.maxInstr) :
    150000 + acc + 500 * (515 + 2 * 65) + 800 + 2 ^ 21 ≤ B.D_sess := by
  have := B.hMaxPath; unfold SessChainBudget.maxInstr at h; omega

theorem SessChainBudget.closeCoin1_l2_le (B : SessChainBudget) {acc cI : ℕ}
    (h : acc + cI ≤ B.maxInstr) :
    150000 + acc + cI + 500 * 60 + 500 * (525 + 2 * 65) + 30000 + 2 ^ 21 ≤ B.D_sess := by
  have := B.hMaxPath; unfold SessChainBudget.maxInstr at h; omega

theorem SessChainBudget.closeCoin2_l2_le (B : SessChainBudget) {acc cI : ℕ}
    (h : acc + cI ≤ B.maxInstr) :
    150000 + acc + cI + 500 * 60 + 500 * (615 + 2 * 65) + 60000 + 2 ^ 21 ≤ B.D_sess := by
  have := B.hMaxPath; unfold SessChainBudget.maxInstr at h; omega

theorem SessChainBudget.closeAdv_l3_le (B : SessChainBudget) {acc : ℕ} (h : acc ≤ B.maxInstr) :
    160000 + acc + 500 * (515 + 2 * 59) + 800 + 1090000 ≤ B.D_sess := by
  have := B.hMaxPath; unfold SessChainBudget.maxInstr at h; omega

theorem SessChainBudget.closeCoin2_l3_le (B : SessChainBudget) {acc cI : ℕ}
    (h : acc + cI ≤ B.maxInstr) :
    160000 + acc + cI + 500 * 60 + 500 * (615 + 2 * 59) + 60000 + 1090000 ≤ B.D_sess := by
  have := B.hMaxPath; unfold SessChainBudget.maxInstr at h; omega

/-- Legacy placeholder budget (`D_sess = 2 ^ 60`). -/
@[expose] def SessChainBudget.legacy60 : SessChainBudget := by
  refine
    { D_sess := 2 ^ 60, codeSlack := 2 ^ 58, refuseInstr := 3 * 2 ^ 55
      tierXS_B := 2 ^ 55, tierXS_L := 2 ^ 42, tierXS_I := 3 * 2 ^ 55
      tierS_B := 2 ^ 55, tierS_L := 2 ^ 42, tierS_I := 3 * 2 ^ 55
      tierM1_B := 2 ^ 55, tierM1_L := 2 ^ 42, tierM1_I := 3 * 2 ^ 55
      tierM2_B := 2 ^ 55, tierM2_L := 2 ^ 42, tierM2_I := 3 * 2 ^ 55
      tierL_B := 2 ^ 55, tierL_L := 2 ^ 42, tierL_I := 3 * 2 ^ 55
      hRefuseCode := ?_, hRefuseInstr := ?_, hXS_step := ?_, hS_step := ?_, hM1_step := ?_,
      hM2_step := ?_, hL_step := ?_, hCodeMax := ?_, hCodeImm := ?_, hCodeImmCoin := ?_,
      hMono_B := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, hMono_I := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩,
      hMaxPath := ?_ }
  all_goals norm_num [immCapC]

/-- **Sharp Tier-1 tight budget (`D_sess = 2 ^ 36 = 68,719,476,736`)**. -/
@[expose] def SessChainBudget.tight36 : SessChainBudget := by
  refine
    { D_sess := sessionAdviceBudgetTight, codeSlack := 2 ^ 58, refuseInstr := 6000000
      tierXS_B := 100000000, tierXS_L := 140000, tierXS_I := 1711000000
      tierS_B := 180000000, tierS_L := 300000, tierS_I := 3631000000
      tierM1_B := 900000000, tierM1_L := 1560000, tierM1_I := 18841000000
      tierM2_B := 1400000000, tierM2_L := 2600000, tierM2_I := 31400000000
      tierL_B := 1700000000, tierL_L := 3250000, tierL_I := 39076000000
      hRefuseCode := ?_, hRefuseInstr := ?_, hXS_step := ?_, hS_step := ?_, hM1_step := ?_,
      hM2_step := ?_, hL_step := ?_, hCodeMax := ?_, hCodeImm := ?_, hCodeImmCoin := ?_,
      hMono_B := ?_, hMono_I := ?_, hMaxPath := ?_ }
  all_goals norm_num [immCapC, sessionAdviceBudgetTight]

/-- **Tiered 34-reduction static `(ramProgramBits, length)` bundle (`SessRedsStaticCapsAt`)**. -/
structure SessRedsStaticCapsAt (B : SessChainBudget) (qep q : ℕ) (D : SessionRAMReds) : Prop where
  spkLeakRed : Red1StaticCap B.tierM1_B B.tierM1_L D.spk.spkLeakRed
  spkLeakRedU : Red1StaticCap B.tierXS_B B.tierXS_L D.spk.spkLeakRedU
  hop2PrgRedK : ∀ j < spkSwapHybridCount, Red1StaticCap B.tierM2_B B.tierM2_L (D.spk.hop2PrgRedK j)
  hop2PrfRedK : ∀ j < spkSwapHybridCount, Red1StaticCap B.tierM2_B B.tierM2_L (D.spk.hop2PrfRedK j)
  challSim : Red1StaticCap B.tierXS_B B.tierXS_L D.fig8.challSim
  privRedB : ∀ i < qep + 2, Red1StaticCap B.tierXS_B B.tierXS_L (D.fig8.privRedB i)
  redCKAAuth : ∀ tL ∈ admissibleLastLeakGuesses 3 (qep + 2),
    Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redCKAAuth tL)
  redPRNGAuth : ∀ (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redPRNGAuth tL t)
  redFSAuth : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 3 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j ≤ q → Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redFSAuth stage la j tL t)
  redCKAPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redCKAPriv tL i)
  redCKAPrivU : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redCKAPrivU tL i)
  redPRNGPriv : ∀ (tL : Option ℕ) (i : ℕ), i < qep + 2 → tL ∈ admissibleLastLeakGuesses 3 i →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redPRNGPriv tL i)
  redFSPriv : ∀ i < qep + 2, Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redFSPriv i)
  redFSPrivCoin : ∀ i < qep + 2, Red1StaticCap B.tierM1_B B.tierM1_L (D.fig8.redFSPrivCoin i)
  pubRed : Red1StaticCap B.tierXS_B B.tierXS_L D.fs.pubRed
  prgRedZero : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red2StaticCap B.tierS_B B.tierS_L (D.fs.prgRedZero m)
  multiRed : ∀ la : Bool, Red2StaticCap B.tierS_B B.tierS_L (D.fs.multiRed la)
  slotSaltRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red1StaticCap B.tierXS_B B.tierXS_L (D.fs.slotSaltRed m)
  lSaltRed : Red1StaticCap B.tierXS_B B.tierXS_L D.fs.lSaltRed
  slotWireRed : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red1StaticCap B.tierXS_B B.tierXS_L (D.fs.slotWireRed m)
  lWireRed : Red1StaticCap B.tierXS_B B.tierXS_L D.fs.lWireRed
  prgRedAuth : ∀ m < 2 * (fsQ q + maxForwardJumps + 2),
    Red2StaticCap B.tierS_B B.tierS_L (D.fs.prgRedAuth m)
  multiRedAuth : ∀ la : Bool, Red2StaticCap B.tierS_B B.tierS_L (D.fs.multiRedAuth la)
  simFig8 : Red1StaticCap B.tierM1_B B.tierM1_L D.simFig8
  simDeliverForge : Red1StaticCap B.tierM1_B B.tierM1_L D.simDeliverForge
  epoch0Red : Red1StaticCap B.tierM1_B B.tierM1_L D.epoch0Red
  uniformStartRed : Red1StaticCap B.tierM1_B B.tierM1_L D.uniformStartRed
  challSimDF : Red1StaticCap B.tierXS_B B.tierXS_L D.challSimDF
  B_cka : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.B_cka tL t)
  B_prng : ∀ (tL : Option ℕ) (t : ℕ),
    t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.B_prng tL t)
  B_fs : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ),
    j < q → t < qep + 3 → ((2 ≤ t ∧ tL = some (t - 2)) ∨ (3 ≤ t ∧ tL = some (t - 3))) →
    Red1StaticCap B.tierM2_B B.tierM2_L (D.B_fs stage la j tL t)
  B_cka_u : ∀ (tL : Option ℕ) (par : Bool), tL ∈ admissibleLastLeakGuesses 4 (qep + 2) →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.B_cka_u tL par)
  B_prng_u : ∀ (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    Red1StaticCap B.tierM1_B B.tierM1_L (D.B_prng_u tL par t)
  B_fs_u : ∀ (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ),
    tL ∈ admissibleLastLeakGuesses 4 (qep + 2) → t ∈ Finset.Ico (healEpoch tL) (qep + 3) →
    j < q → Red1StaticCap B.tierL_B B.tierL_L (D.B_fs_u stage la j tL par t)

end Computational.Proofs.WordRAM.Session.TightAdviceBudget
