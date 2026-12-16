/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.WsIdx1CensusDefs
public import BugInjection.Proofs.Spec.Common443.WsIdx1DecryptNoop
public import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy

@[expose] public section
set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1PrefDefs

open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open Symbolic.BugInjection.Proofs.Common443.Census443Defs

def Links40Own (r : Records) (ms' : List Move) (tr₁ tr₂ tr₃ : ExecTrace)
    (cl₁ cl₂ : Nat) : Prop :=
  let o₁ := iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₁ := iniAliceStartState tr₁ r.bob o₁
  let w₁ := some (tr₁.length + 3, tr₁.length + 4)
  ∃ (k₁ k₂ k₃ : Nat) (hb₁ : DY.Libsignal.PQXDH.BundleHandles) (sh₁ s₁ s₂ : Nat),
    k₁ < k₂ ∧ k₂ < k₃ ∧
    runTraceMoves r (ms'.take k₁) = tr₁ ∧
    ms'[k₁]? = some (.aliceStart r.alice r.bob 4 6 hb₁ sh₁) ∧
    runTraceMoves r (ms'.take k₂) = tr₂ ∧
    ms'[k₂]? = some (.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w₁) ∧
    runTraceMoves r (ms'.take k₃) = tr₃ ∧
    ms'[k₃]? = some (.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w₁) ∧
    (Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁).next tr₁ =
      iniAliceStartTr tr₁ r.alice r.bob o₁ ∧
    (Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w₁).next tr₂ =
      encNextTr tr₂ r.alice s₁ stA₁ cl₁ (tr₂.length + 2) ∧
    (Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w₁).next tr₃ =
      encNextTr tr₃ r.alice s₂ (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2)

def Links81Own (r : Records) (ms' : List Move) (tr₁ tr₂ tr₃ tr₄ tr₅ : ExecTrace)
    (cl₁ cl₂ cl₅ : Nat) : Prop :=
  let o₁ := iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₁ := iniAliceStartState tr₁ r.bob o₁
  let o₂ := iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA₂ := iniAliceStartState tr₄ r.bob o₂
  let w₁ := some (tr₁.length + 3, tr₁.length + 4)
  let w₂ := some (tr₄.length + 3, tr₄.length + 4)
  CompSetupSecrecy.NoBrk r ms' ∧
  ∃ (k₁ k₂ k₃ k₄ k₅ : Nat) (hb₁ hb₄ : DY.Libsignal.PQXDH.BundleHandles)
    (sh₁ sh₄ s₁ s₂ s₅ : Nat),
    k₁ < k₂ ∧ k₂ < k₃ ∧ k₃ < k₄ ∧ k₄ < k₅ ∧
    runTraceMoves r (ms'.take k₁) = tr₁ ∧
    ms'[k₁]? = some (.aliceStart r.alice r.bob 4 6 hb₁ sh₁) ∧
    runTraceMoves r (ms'.take k₂) = tr₂ ∧
    ms'[k₂]? = some (.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w₁) ∧
    runTraceMoves r (ms'.take k₃) = tr₃ ∧
    ms'[k₃]? = some (.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w₁) ∧
    runTraceMoves r (ms'.take k₄) = tr₄ ∧
    ms'[k₄]? = some (.aliceStart r.alice r.bob 4 6 hb₄ sh₄) ∧
    runTraceMoves r (ms'.take k₅) = tr₅ ∧
    ms'[k₅]? = some (.encrypt r.alice s₅ cl₅ (tr₅.length + 2) w₂) ∧
    (Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁).next tr₁ =
      iniAliceStartTr tr₁ r.alice r.bob o₁ ∧
    (Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄).next tr₄ =
      iniAliceStartTr tr₄ r.alice r.bob o₂ ∧
    (Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w₁).next tr₂ =
      encNextTr tr₂ r.alice s₁ stA₁ cl₁ (tr₂.length + 2) ∧
    (Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w₁).next tr₃ =
      encNextTr tr₃ r.alice s₂ (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2) ∧
    (Move.encrypt r.alice s₅ cl₅ (tr₅.length + 2) w₂).next tr₅ =
      encNextTr tr₅ r.alice s₅ stA₂ cl₅ (tr₅.length + 2)

end Symbolic.BugInjection.Proofs.Common443.WsIdx1PrefDefs
