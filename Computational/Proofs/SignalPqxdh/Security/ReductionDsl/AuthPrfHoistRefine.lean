/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoist -- proof-setup: allow-public-import

/-!
# Hoisted `AuthPrf`/`AuthAead` helpers refine the originals (E8 Auth refine)

Helper-level refinement facts for the `pow8`-hoisted scans of `AuthPrfHoist` (lane A2) that do
not touch the ideal-session state: `findHonestHC`, `isGameSpkHC`, `isGameOpkHC`, `koskBundleOkHC`,
`resolveSigPkHC`, `checkBundleProvenanceExactHC`, `checkBundleSpkHonIdealHC` (namespace
`AuthPrf`) and `spkHonIdealFromPeerHC` (namespace `AuthAead`).

For each helper `h` with hoisted copy `hH`:

* `*_emul`: `hH` is trace-emulated by `h` up to `pow8` primitive queries (`pow8Q`) with equal
  results, so query bounds on predicates disjoint from `pow8` transfer;
* `*_elim`: the two evaluations agree after pure primitive elimination `primElim0 P`.

These are the atoms of the program-level refinements of the hoisted `ck`/`mk`/`cpa`/`hm`
one-key `Auth` reductions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Primitives Setup)
open _root_.ReductionDsl (Ty Var Expr Comp Env)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface B)
open _root_.SignalPqxdh.Security.ReductionDsl (preKeyBundleTy principalEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (authStateTy Ext v bindV letV caseOptV findMV anyMV
  findHonestC findHonestHC isGameSpkC isGameSpkHC isGameOpkC isGameOpkHC koskBundleOkC
  koskBundleOkHC resolveSigPkC resolveSigPkHC checkBundleProvenanceExactC
  checkBundleProvenanceExactHC checkBundleSpkHonIdealC checkBundleSpkHonIdealHC)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthAead (spkHonIdealFromPeerC spkHonIdealFromPeerHC)
open Computational.Proofs.ReductionDsl.QueryEmul (Emul CRel CElim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primElim0)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine (
  simulateQ_findML simulateQ_anyML)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (pow8Q skipOnly_pow8)

/-- Unfold the `AuthPrf` binder-style wrappers to raw `Comp` constructors. -/
local macro "unfold_vhelpers" : tactic => `(tactic| (
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bindV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.letV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.caseOptV
  try unfold _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC))

/-- The hoisted `pow8`-prefixed scan `pow8 x >>= anyM (pow8 yᵢ >>= ret ...)` against the
original per-iteration `anyM (pow8 yᵢ >>= pow8 x >>= ret ...)`. -/
local macro "hoist_any_emul" : tactic => `(tactic| (
  exact CRel.atom fun ρ => by
    simp only [Comp.eval]
    refine Emul.hoist_anyML (skipOnly_pow8 _ _) (fun b hb _ => ?_) fun _ => rfl
    exact Emul.right_bind_after (skipOnly_pow8 _ _) b hb fun _ => Emul.rfl' _))

local macro "hoist_any_elim" : tactic => `(tactic| (
  exact CElim.atom fun ρ => by simp only [Comp.eval, simulateQ_bind, simulateQ_anyML]; rfl))

section Helpers

variable (S : Setup) (K : Nat) {Γ Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}

theorem findHonest_emul (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((findHonestHC S K st ik).eval env) ((findHonestC S K st ik).eval env) := by
  simp only [findHonestC, findHonestHC, letV, findMV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine Emul.hoist_findML (skipOnly_pow8 _ _) (fun b hb _ => ?_) fun _ => rfl
  exact Emul.right_bind (skipOnly_pow8 _ _) b hb (Emul.rfl' _)

theorem findHonest_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((findHonestHC S K st ik).eval env) =
      simulateQ (primElim0 P) ((findHonestC S K st ik).eval env) := by
  simp only [findHonestC, findHonestHC, letV, findMV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, simulateQ_bind, simulateQ_findML]; rfl

theorem isGameSpk_emul (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((isGameSpkHC S K st pk).eval env) ((isGameSpkC S K st pk).eval env) := by
  simp only [isGameSpkC, isGameSpkHC, letV, anyMV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine Emul.hoist_anyML (skipOnly_pow8 _ _) (fun b hb _ => ?_) fun _ => rfl
  exact Emul.right_bind_after (skipOnly_pow8 _ _) b hb fun _ => Emul.rfl' _

theorem isGameSpk_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((isGameSpkHC S K st pk).eval env) =
      simulateQ (primElim0 P) ((isGameSpkC S K st pk).eval env) := by
  simp only [isGameSpkC, isGameSpkHC, letV, anyMV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, simulateQ_bind, simulateQ_anyML]; rfl

theorem isGameOpk_emul (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((isGameOpkHC S K st pk).eval env) ((isGameOpkC S K st pk).eval env) := by
  simp only [isGameOpkC, isGameOpkHC, letV, anyMV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  refine Emul.hoist_anyML (skipOnly_pow8 _ _) (fun b hb _ => ?_) fun _ => rfl
  exact Emul.right_bind_after (skipOnly_pow8 _ _) b hb fun _ => Emul.rfl' _

theorem isGameOpk_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((isGameOpkHC S K st pk).eval env) =
      simulateQ (primElim0 P) ((isGameOpkC S K st pk).eval env) := by
  simp only [isGameOpkC, isGameOpkHC, letV, anyMV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, simulateQ_bind, simulateQ_anyML]; rfl

theorem resolveSigPk_emul (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    Emul pow8Q (· = ·) ((resolveSigPkHC S K st ik).eval env) ((resolveSigPkC S K st ik).eval env) := by
  simp only [resolveSigPkC, resolveSigPkHC, letV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC]
  exact (findHonest_emul S K st _ _).bind fun _ _ h => h ▸ Emul.rfl' _

theorem resolveSigPk_elim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) (env : Env Δ) :
    simulateQ (primElim0 P) ((resolveSigPkHC S K st ik).eval env) =
      simulateQ (primElim0 P) ((resolveSigPkC S K st ik).eval env) := by
  simp only [resolveSigPkC, resolveSigPkHC, letV, bindV, Comp.eval,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC, simulateQ_bind, findHonest_elim S K P st]

/-- Structural form of `findHonest_emul`. -/
theorem findHonest_crel (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    CRel pow8Q (findHonestHC S K st ik) (findHonestC S K st ik) :=
  .atom fun ρ => findHonest_emul S K st ik ρ

theorem findHonest_celim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    CElim (primElim0 P) (findHonestHC S K st ik) (findHonestC S K st ik) :=
  .atom fun ρ => findHonest_elim S K P st ik ρ

theorem resolveSigPk_crel (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    CRel pow8Q (resolveSigPkHC S K st ik) (resolveSigPkC S K st ik) :=
  .atom fun ρ => resolveSigPk_emul S K st ik ρ

theorem resolveSigPk_celim (P : Primitives) (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    CElim (primElim0 P) (resolveSigPkHC S K st ik) (resolveSigPkC S K st ik) :=
  .atom fun ρ => resolveSigPk_elim S K P st ik ρ

set_option hygiene false in
local macro "prf_crel_solve" : tactic => `(tactic| (
  unfold_vhelpers; try unfold anyMV
  repeat' (first
    | with_reducible exact CRel.refl _
    | exact CRel.atom fun ρ => findHonest_emul S K _ _ ρ
    | exact CRel.atom fun ρ => isGameSpk_emul S K _ _ ρ
    | exact CRel.atom fun ρ => isGameOpk_emul S K _ _ ρ
    | apply CRel.bind | apply CRel.ite | apply CRel.caseOpt | hoist_any_emul)))

set_option hygiene false in
local macro "prf_celim_solve" : tactic => `(tactic| (
  unfold_vhelpers; try unfold anyMV
  repeat' (first
    | with_reducible exact CElim.refl _
    | exact CElim.atom fun ρ => findHonest_elim S K P _ _ ρ
    | exact CElim.atom fun ρ => isGameSpk_elim S K P _ _ ρ
    | exact CElim.atom fun ρ => isGameOpk_elim S K P _ _ ρ
    | apply CElim.bind | apply CElim.ite | apply CElim.caseOpt | hoist_any_elim)))

theorem koskBundleOk_crel (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q (koskBundleOkHC S K st bu) (koskBundleOkC S K st bu) := by
  unfold koskBundleOkHC koskBundleOkC
  prf_crel_solve

theorem koskBundleOk_celim (P : Primitives) (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (koskBundleOkHC S K st bu) (koskBundleOkC S K st bu) := by
  unfold koskBundleOkHC koskBundleOkC
  prf_celim_solve

theorem checkBundleProvenanceExact_crel (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q (checkBundleProvenanceExactHC S K st bu)
      (checkBundleProvenanceExactC S K st bu) := by
  unfold checkBundleProvenanceExactHC checkBundleProvenanceExactC
  prf_crel_solve

theorem checkBundleProvenanceExact_celim (P : Primitives) (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (checkBundleProvenanceExactHC S K st bu)
      (checkBundleProvenanceExactC S K st bu) := by
  unfold checkBundleProvenanceExactHC checkBundleProvenanceExactC
  prf_celim_solve

theorem checkBundleSpkHonIdeal_crel (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CRel (Γ := Δ) pow8Q (checkBundleSpkHonIdealHC S K st bu)
      (checkBundleSpkHonIdealC S K st bu) := by
  unfold checkBundleSpkHonIdealHC checkBundleSpkHonIdealC
  prf_crel_solve

theorem checkBundleSpkHonIdeal_celim (P : Primitives) (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    CElim (Γ := Δ) (primElim0 P) (checkBundleSpkHonIdealHC S K st bu)
      (checkBundleSpkHonIdealC S K st bu) := by
  unfold checkBundleSpkHonIdealHC checkBundleSpkHonIdealC
  prf_celim_solve

theorem spkHonIdealFromPeer_crel (st : Var Γ₁ authStateTy)
    (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy))) (bu : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    CRel (Γ := Δ) pow8Q (spkHonIdealFromPeerHC S K st pp bu)
      (spkHonIdealFromPeerC S K st pp bu) := by
  unfold spkHonIdealFromPeerHC spkHonIdealFromPeerC
  prf_crel_solve

theorem spkHonIdealFromPeer_celim (P : Primitives) (st : Var Γ₁ authStateTy)
    (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy))) (bu : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    CElim (Γ := Δ) (primElim0 P) (spkHonIdealFromPeerHC S K st pp bu)
      (spkHonIdealFromPeerC S K st pp bu) := by
  unfold spkHonIdealFromPeerHC spkHonIdealFromPeerC
  prf_celim_solve

end Helpers

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistRefine
