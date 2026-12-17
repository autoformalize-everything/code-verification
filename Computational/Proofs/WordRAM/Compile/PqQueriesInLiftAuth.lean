/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueriesInLift  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshake -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase -- proof-setup: allow-public-import

/-! # `QueriesIn` lift lemmas for the Auth challenger lifts (`PqQueriesInLiftAuth`) -/

public section

namespace Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Ty Comp)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqChalIface ChallengerOracle)
open CompCompileOn (QueriesIn)

local macro "qin_ind_inl " c:ident h:ident : tactic =>
  `(tactic| induction $c:ident with
    | ret _ | sample _ _ => trivial
    | query _ _ => exact $h:ident
    | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
        exact ⟨ih1 ($h:ident).1, ih2 ($h:ident).2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih $h:ident)

variable {C : ChallengerOracle} {U : (pqChalIface C).Tag → Prop} {Γ : List (Ty pqSig)} {t : Ty pqSig}

theorem qin_liftChal {c : Comp pqxdhOps pqPrimIface Γ t}
    (h : QueriesIn (fun g => U (Sum.inl g)) c) : QueriesIn U (c.liftChal (C := C)) := by
  qin_ind_inl c h

theorem qin_liftPrimComp {c : Comp pqxdhOps pqPrimIface Γ t}
    (h : QueriesIn (fun g => U (Sum.inl g)) c) :
    QueriesIn U (SignalPqxdh.Security.ReductionDsl.AuthPrf.liftPrimComp (C := C) c) := by
  qin_ind_inl c h

end Computational.Proofs.WordRAM.Compile.PqQueriesInLiftAuth
