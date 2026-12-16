/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`CompSitesV` transitively used by importers)
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV
-- proof-setup: allow-public-import (`CodeSizeDepth` transitively used by importers)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth

/-! # Boolean `ExprOps` / `CompOps` checkers (`SitesBudgetV`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.SitesBudgetV

open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Boolean `ExprOps`. -/
@[expose] def exprOpsB (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => p o && exprOpsB p a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpsB p a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprOpsB p a && exprOpsB p b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprOpsB p a && exprOpsB p b && exprOpsB p c

/-- Boolean `CompOps`. -/
@[expose] def compOpsB (p : O.Op → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpsB p e
  | _, _, .bind c k => compOpsB p c && compOpsB p k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpsB p b && compOpsB p c && compOpsB p d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      exprOpsB p e && compOpsB p body
  | _, _, .consumeFirstM _ l q mk => exprOpsB p l && compOpsB p q && exprOpsB p mk
  | _, _, .foldM _ l z f => exprOpsB p l && exprOpsB p z && compOpsB p f

end Computational.Proofs.WordRAM.Compile.SitesBudgetV
