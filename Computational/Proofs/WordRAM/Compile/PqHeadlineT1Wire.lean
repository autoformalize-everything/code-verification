/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqCodecFits  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqIteNatSafe  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LenAIRfl  -- proof-setup: allow-public-import

/-!
# Size-mirror and `ExtR` helpers for `pqE` (`PqHeadlineT1Wire`)

**Not trusted.** Provides `dslExprSize_le_size`, `dslCompSize_le_size`, and `pqE_extR`,
plus re-exports for downstream `Form1` callers (`PqT1DynResid`, `HaltedCompBounds`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire

open OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (dslCompSize dslExprSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE)

/-- Fixed heap base, frame base and result slot of the compiled programs. -/
abbrev pqHB : Nat := 2 ^ 40
@[inherit_doc pqHB] abbrev pqFB : Nat := 2 ^ 39
@[inherit_doc pqHB] abbrev pqDst : Nat := 3

theorem layout_of_req {r : Nat} (h : r ≤ 2 ^ 39 - 3) : LayoutOK pqFB pqHB pqDst r :=
  ⟨by decide, by decide, by simp only [pqFB, pqHB, pqDst]; omega⟩

/-- The trusted `Comp.size` dominates its mirror `dslCompSize` (the mirror omits `opSize`). -/
theorem dslExprSize_le_size {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : dslExprSize e ≤ e.size := by
  induction e <;> simp only [dslExprSize, Expr.size] at * <;> omega

theorem dslCompSize_le_size {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S T'} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    dslCompSize c ≤ c.size := by
  induction c with
  | bind _ _ ih1 ih2 => simp only [dslCompSize, Comp.size]; omega
  | consumeFirstM _ l _ mk _ =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size mk
      simp only [dslCompSize, Comp.size]; omega
  | foldM _ l z _ _ =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size z
      simp only [dslCompSize, Comp.size]; omega
  | ret e | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _ | sample _ e | query _ e
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := dslExprSize_le_size e; simp only [dslCompSize, Comp.size]; omega

/-- Expression-hole windows of `pqE w` add at most `7`. -/
theorem pqE_extR {w : Nat} (hw : 64 ≤ w) : ExtR 7 (pqE w hw) where
  findB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  anyB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  mapB _ ra rb := by show max 5 (max ra (rb + 4)) ≤ _; omega
  foldrB _ ra rb rc := by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
  op _ ra := by show max 2 (ra + 1) ≤ _; omega

end Computational.Proofs.WordRAM.Compile.PqHeadlineT1Wire
