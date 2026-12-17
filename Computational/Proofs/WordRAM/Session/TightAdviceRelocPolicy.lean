/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocPhaseBitsTight, relocTransducer1BitsTight, relocTransducer2BitsTight appear in public policy and site-aware cap helpers
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import advQuerySitesAux and advHaltSitesAux appear in public site-aware relocation cap helpers
public import Computational.Proofs.WordRAM.Session.TightAdviceBudget -- proof-setup: allow-public-import Red1StaticCap, Red2StaticCap, SessChainBudget, red1Bits, red1Len, red2Bits, red2Len appear in public signatures
public import Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy -- proof-setup: allow-public-import StageRelocPolicy, SessRelocBudget, Red1RelocCap, Red2RelocCap appear in public signatures

/-!
# `RelocTight` → `TightAdviceChainPolicy.StageRelocPolicy` Bridge (`TightAdviceRelocPolicy`)

**Not trusted** (`Computational/Proofs/` only, `std3` axioms only, `0` edits to
`Computational/Specifications/` or `Computational/Theorems/`).

Instantiates `StageRelocPolicy` with `RelocTight.{step1MkCode_instrBits_tight,
step2MkCodeG_instrBits_tight}` (`relocTightPolicy`), providing the `2 ^ 35` affine bridge and
site-aware `443`-slope `2 ^ 33` (`1` GiB) bridge.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy

open _root_.MainSecurity (OracleRAMTransducer RAMInstr RAMProgram
  TwoStageRAMTransducer ramProgramBits)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight
  (relocPhaseBitsTight relocTransducer1BitsTight relocTransducer2BitsTight
   step1MkCode_instrBits_tight step2MkCodeG_instrBits_tight)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advHaltSitesAux advQuerySitesAux)
open Computational.Proofs.WordRAM.Session.TightAdviceBudget (red1Bits red1Len red2Bits red2Len)
open Computational.Proofs.WordRAM.Session.TightAdviceChainPolicy
  (Red1RelocCap Red2RelocCap SessRelocBudget StageRelocPolicy)

private theorem advQH_len_le {r₀ : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r₀)),
      (advQuerySitesAux pc xs).length + (advHaltSitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, x :: rest => by
      have ih := advQH_len_le (pc + 1) rest
      cases x <;> simp only [advQuerySitesAux, advHaltSitesAux, List.length_cons] <;> omega

private theorem relocPhaseBitsTight_le_5372 {r₀ : ℕ} (p : RAMProgram r₀) :
    relocPhaseBitsTight p ≤ ramProgramBits p + 5372 * p.length + 506 := by
  have := advQH_len_le 0 p; dsimp only [relocPhaseBitsTight]; omega

private theorem relocTransducer1BitsTight_le_5372 (R : OracleRAMTransducer) :
    relocTransducer1BitsTight R ≤ red1Bits R + 5372 * red1Len R + 1518 := by
  have := relocPhaseBitsTight_le_5372 R.initP
  have := relocPhaseBitsTight_le_5372 R.handleP
  have := relocPhaseBitsTight_le_5372 R.finishP
  dsimp only [relocTransducer1BitsTight, red1Bits, red1Len]; omega

/-- Concrete `StageRelocPolicy` backed by `RelocTight.{step1,step2}MkCode*_instrBits_tight`. -/
@[expose] def relocTightPolicy : StageRelocPolicy where
  cost1 := relocTransducer1BitsTight
  cost2 := relocTransducer2BitsTight
  cost1_tighten _ _ _ _ := rfl
  cost2_tighten _ _ _ _ _ _ _ := rfl
  hStep1 := fun {_ _ _} => step1MkCode_instrBits_tight
  hStep2 := fun sharedFuel {_ _ _} => step2MkCodeG_instrBits_tight sharedFuel

/-- `refuseCorrB0Transducer` fits under `3,500,000` bits under `relocTightPolicy`. -/
theorem relocTightPolicy_hRefuse_tight33 (R : OracleRAMTransducer)
    (hB : red1Bits R < 1048576) (hL : red1Len R ≤ 405) :
    relocTightPolicy.cost1 R + 127000 ≤ 3500000 := by
  have := relocTransducer1BitsTight_le_5372 R
  change relocTransducer1BitsTight R + 127000 ≤ 3500000; omega

/-- Concrete `D_sess = 2 ^ 33` (`1` GiB) site-aware relocation budget under `relocTightPolicy`. -/
@[expose] def sessRelocBudget_tight33 : SessRelocBudget relocTightPolicy :=
  SessRelocBudget.mkTight33 relocTightPolicy relocTightPolicy_hRefuse_tight33

/-- Total query-site count across the 3 phases of a 1-stage `OracleRAMTransducer`. -/
@[expose] def red1QSites (R : OracleRAMTransducer) : ℕ :=
  (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handleP).length +
    (advQuerySitesAux 0 R.finishP).length

/-- Total halt-site count across the 3 phases of a 1-stage `OracleRAMTransducer`. -/
@[expose] def red1HSites (R : OracleRAMTransducer) : ℕ :=
  (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handleP).length +
    (advHaltSitesAux 0 R.finishP).length

/-- Total query-site count across the 6 phases of a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def red2QSites (R : TwoStageRAMTransducer) : ℕ :=
  (advQuerySitesAux 0 R.initP).length + (advQuerySitesAux 0 R.handlePreP).length +
    (advQuerySitesAux 0 R.resumeP).length + (advQuerySitesAux 0 R.handlePostP).length +
    (advQuerySitesAux 0 R.chDoneP).length + (advQuerySitesAux 0 R.finishP).length

/-- Total halt-site count across the 6 phases of a 2-stage `TwoStageRAMTransducer`. -/
@[expose] def red2HSites (R : TwoStageRAMTransducer) : ℕ :=
  (advHaltSitesAux 0 R.initP).length + (advHaltSitesAux 0 R.handlePreP).length +
    (advHaltSitesAux 0 R.resumeP).length + (advHaltSitesAux 0 R.handlePostP).length +
    (advHaltSitesAux 0 R.chDoneP).length + (advHaltSitesAux 0 R.finishP).length

private theorem relocTightPolicy_cost1_eq (R : OracleRAMTransducer) :
    relocTightPolicy.cost1 R =
      red1Bits R + 443 * red1Len R + 4929 * red1QSites R + 1409 * red1HSites R + 1518 := by
  dsimp only [relocTightPolicy, relocTransducer1BitsTight, relocPhaseBitsTight,
    red1Bits, red1Len, red1QSites, red1HSites]; omega

private theorem relocTightPolicy_cost2_eq (R : TwoStageRAMTransducer) :
    relocTightPolicy.cost2 R =
      red2Bits R + 443 * red2Len R + 4929 * red2QSites R + 1409 * red2HSites R + 3036 := by
  dsimp only [relocTightPolicy, relocTransducer2BitsTight, relocPhaseBitsTight,
    red2Bits, red2Len, red2QSites, red2HSites]; omega

/-- Site-aware `Red1RelocCap` helper for `relocTightPolicy` at body slope `443`. -/
theorem red1RelocCap_relocTight_of_sites {capB capI b l qS hS : ℕ} {R : OracleRAMTransducer}
    (hb : red1Bits R ≤ b) (hl : red1Len R ≤ l) (hq : red1QSites R ≤ qS) (hh : red1HSites R ≤ hS)
    (hbCap : b ≤ capB) (hFit : b + 443 * l + 4929 * qS + 1409 * hS + 243518 ≤ capI) :
    Red1RelocCap relocTightPolicy capB capI R :=
  ⟨hb.trans hbCap, by rw [relocTightPolicy_cost1_eq]; omega⟩

/-- Site-aware `Red2RelocCap` helper for `relocTightPolicy` at body slope `443`. -/
theorem red2RelocCap_relocTight_of_sites {capB capI b l qS hS : ℕ} {R : TwoStageRAMTransducer}
    (hb : red2Bits R ≤ b) (hl : red2Len R ≤ l) (hq : red2QSites R ≤ qS) (hh : red2HSites R ≤ hS)
    (hbCap : b ≤ capB) (hFit : b + 443 * l + 4929 * qS + 1409 * hS + 245036 ≤ capI) :
    Red2RelocCap relocTightPolicy capB capI R :=
  ⟨hb.trans hbCap, by rw [relocTightPolicy_cost2_eq]; omega⟩

end Computational.Proofs.WordRAM.Session.TightAdviceRelocPolicy
