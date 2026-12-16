/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.AtomicLift

/-!
# Input-Specialized (`costAtS`) Dispatch Bounds for `dispatchKeyIndQ`

`costAtS` analogues of `KeyIndCoreKCost.dispatchKeyIndQ_{ro,online}_costAt_le`, generic over the
14 arms of `dispatchKeyIndQ` (so they apply verbatim to the hoisted
`sig1KeyKindHandleCH` / `gdh1KeyKindHandleCH` and to the unhoisted handlers): on a `.roQuery`
input the handler's `costAtS` is at most `onRo.cost + 20`; on an online (kind-0) input it is at
most `B + 26` for any common bound `B` on the 13 online arms' static costs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd

open OracleSpec OracleComp
open _root_.SignalPqxdh (Setup KeyIndQuery)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.ReductionDsl (Sig Ops Env Ty Comp Iface pqAtomicSig pqAtomicOps pqKeyIndCodec PB bundleT hdrT
  sidT)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename_cost)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS DispatchesToS
  costAtS_le_arm_cost_of_dispatchesToS)

theorem dispatchKeyIndQ_ro_costAtS_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {A R : Ty pqAtomicSig}
    (st : A.denote) (sec : List UInt8)
    (onInitPrin  : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onCorrupt   : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onInitOpk   : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onInitNoOpk : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccNoOpk  : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onTest      : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRo        : Comp pqAtomicOps I (PB 192 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevDh     : Comp pqAtomicOps I (.unit :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSess   : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRegKey    : Comp pqAtomicOps I (PB 32 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R) :
    costAtS (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
      onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk)
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) ≤
      onRo.cost + 20 := by
  have hDisp : DispatchesToS
      (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
        onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk)
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))
      20 _ _ :=
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inr rfl <|
    DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
  have hLe := costAtS_le_arm_cost_of_dispatchesToS hDisp (Nat.le_refl 20)
  simpa only [compRename_cost] using hLe

private theorem costAtS_le_B_of_dispatchesToS {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {R : Ty S} {p : Comp O I Γ R} {ρ : Env Γ}
    {d D B : Nat} {arm : Comp O I Δ R} {ρ' : Env Δ}
    (h : DispatchesToS p ρ d arm ρ') (hd : d ≤ D) (hc : arm.cost ≤ B) :
    costAtS p ρ ≤ B + D :=
  (costAtS_le_arm_cost_of_dispatchesToS h hd).trans (Nat.add_le_add_right hc D)

theorem dispatchKeyIndQ_online_costAtS_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {A R : Ty pqAtomicSig} (B : ℕ)
    (st : A.denote) (q : KeyIndQuery S)
    (hq : keyIndQueryKind q = ⟨0, by decide⟩)
    (onInitPrin  : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onCorrupt   : Comp pqAtomicOps I (.base (.fin S.N_id) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R)
    (onGenOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))) :: [A, (pqKeyIndCodec S).Q]) R)
    (onInitOpk   : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_opk)) (bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onInitNoOpk : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_send_no_opk)) (bundleT (ℓ := 0) (Pt := Empty))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccOpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onAccNoOpk  : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id))
        (.prod (.base (.fin S.N_recv))
          (.prod (.base (.fin S.N_no_opk)) (hdrT (ℓ := 0) (Pt := Empty)))) ::
          [A, (pqKeyIndCodec S).Q]) R)
    (onTest      : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRo        : Comp pqAtomicOps I (PB 192 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevDh     : Comp pqAtomicOps I (.unit :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSess   : Comp pqAtomicOps I (sidT (ℓ := 0) (Pt := Empty) S ::
      [A, (pqKeyIndCodec S).Q]) R)
    (onRegKey    : Comp pqAtomicOps I (PB 32 :: [A, (pqKeyIndCodec S).Q]) R)
    (onRevSpk    : Comp pqAtomicOps I
      (.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)) :: [A, (pqKeyIndCodec S).Q]) R)
    (h1  : onInitPrin.cost ≤ B)
    (h2  : onCorrupt.cost ≤ B)
    (h3  : onGenSpk.cost ≤ B)
    (h4  : onGenOpk.cost ≤ B)
    (h5  : onInitOpk.cost ≤ B)
    (h6  : onInitNoOpk.cost ≤ B)
    (h7  : onAccOpk.cost ≤ B)
    (h8  : onAccNoOpk.cost ≤ B)
    (h9  : onTest.cost ≤ B)
    (h11 : onRevDh.cost ≤ B)
    (h12 : onRevSess.cost ≤ B)
    (h13 : onRegKey.cost ≤ B)
    (h14 : onRevSpk.cost ≤ B) :
    costAtS (dispatchKeyIndQ S .v1 onInitPrin onCorrupt onGenSpk onGenOpk onInitOpk onInitNoOpk
      onAccOpk onAccNoOpk onTest onRo onRevDh onRevSess onRegKey onRevSpk)
        (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      B + 26 := by
  cases q with
  | roQuery _ => simp [keyIndQueryKind] at hq
  | _ =>
    apply costAtS_le_B_of_dispatchesToS
    · repeat' (first | exact DispatchesToS.caseSum_inl rfl (DispatchesToS.refl _ _)
                     | apply DispatchesToS.caseSum_inr rfl)
      try exact DispatchesToS.refl _ _
    · simp [ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, ReductionDsl.Expr.cost]
    · try simp only [compRename_cost]
      assumption

end Computational.Proofs.WordRAM.Form1.KindDispatchKeyInd
