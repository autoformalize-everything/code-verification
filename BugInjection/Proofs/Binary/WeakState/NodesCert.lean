/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc81
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealX25519Certs

/-!
Isolated kernel-certified disjointness certificates (`ws81Extra_cert` and `ws81DhCerts`) for Call 6
of `Cheval26WeakStateIdx1Cli`, delegating candidate construction to `RealBsc81.withBsc81Cands`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesCert

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Keygen (KeygenSetup)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli (keygenSetup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry candPairSafe)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81
  (anchorSfxs81 newCs81 proxyCs81 withBsc81Cands withBsc81Cands_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (shiftExtraLeavesBytesDisjointBool shiftExtraLeavesDisjointBool shiftExtraLeavesKg)

/-- Candidate entries for the 8 DH public keys in Call 6 (`dhKeysWs8`). -/
@[expose] def dhCandsWs8 : List CandEntry :=
  [{ shapeTag := 5, ai := true, isPt := false, bytes := ikAPkCert },
   { shapeTag := 6, ai := true, isPt := false, bytes := ikBPkCert },
   { shapeTag := 7, ai := true, isPt := false, bytes := spkBPkCert },
   { shapeTag := 11, ai := true, isPt := false, bytes := ek1PkCert },
   { shapeTag := 22, ai := true, isPt := false, bytes := dhs1PkCert },
   { shapeTag := 63, ai := true, isPt := false, bytes := dhsBobPkCert },
   { shapeTag := 69, ai := true, isPt := false, bytes := ek2PkCert },
   { shapeTag := 80, ai := true, isPt := false, bytes := dhs2PkCert }]

private def ws81ExtraAndDhCheck (allCs : List CandEntry) (sfxs : List HwBytes)
    (extra : List (Nat × Nat × HwBytes)) : Bool :=
  shiftExtraLeavesBytesDisjointBool (allCs.map (·.bytes))
    ((allCs.filter (fun c => c.ai && !(c.shapeTag == 41 && c.bytes.length == 1))).map (·.bytes))
    sfxs extra &&
  dhCandsWs8.all (fun c₁ => allCs.all (fun c₂ => candPairSafe c₁ c₂)) &&
  dhCandsWs8.all (fun c₁ => dhCandsWs8.all (fun c₂ => candPairSafe c₁ c₂)) &&
  shiftExtraLeavesDisjointBool dhCandsWs8 sfxs extra

private def ws81ExtraFastBool : Bool :=
  forceListBV8 keygenSetup.coinsA fun cA =>
  forceListBV8 keygenSetup.coinsB fun cB =>
  let ksFast : KeygenSetup :=
    ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
     keygenSetup.nA, keygenSetup.nB, cA, cB⟩
  let extra := shiftExtraLeavesKg ksFast false
  withBsc81Cands fun newCs proxyCs sfxs =>
    ws81ExtraAndDhCheck (newCs ++ proxyCs) sfxs extra

set_option maxRecDepth 400000 in
private theorem ws81ExtraFastBool_true : ws81ExtraFastBool = true := by
  rfl_kernel

private theorem ws81ExtraFastBool_eq :
    ws81ExtraFastBool =
      ws81ExtraAndDhCheck (newCs81 ++ proxyCs81) anchorSfxs81
        (shiftExtraLeavesKg keygenSetup false) := by
  unfold ws81ExtraFastBool
  rw [forceListBV8_eq, forceListBV8_eq, withBsc81Cands_eq]

private theorem ws81ExtraAndDh_cert :
    ws81ExtraAndDhCheck (newCs81 ++ proxyCs81) anchorSfxs81
      (shiftExtraLeavesKg keygenSetup false) = true :=
  ws81ExtraFastBool_eq ▸ ws81ExtraFastBool_true

theorem ws81Extra_cert :
    shiftExtraLeavesBytesDisjointBool ((newCs81 ++ proxyCs81).map (·.bytes))
      (((newCs81 ++ proxyCs81).filter
        (fun c => c.ai && !(c.shapeTag == 41 && c.bytes.length == 1))).map (·.bytes))
      anchorSfxs81 (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := ws81ExtraAndDh_cert
  unfold ws81ExtraAndDhCheck at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem ws81DhCerts :
    (∀ c₁ ∈ dhCandsWs8, ∀ c₂ ∈ newCs81 ++ proxyCs81, candPairSafe c₁ c₂ = true) ∧
    (∀ c₁ ∈ dhCandsWs8, ∀ c₂ ∈ dhCandsWs8, candPairSafe c₁ c₂ = true) ∧
    shiftExtraLeavesDisjointBool dhCandsWs8 anchorSfxs81
      (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := ws81ExtraAndDh_cert
  unfold ws81ExtraAndDhCheck at h
  simp only [Bool.and_eq_true] at h
  exact ⟨fun c₁ hc₁ c₂ hc₂ => List.all_eq_true.mp (List.all_eq_true.mp h.1.1.2 c₁ hc₁) c₂ hc₂,
         fun c₁ hc₁ c₂ hc₂ => List.all_eq_true.mp (List.all_eq_true.mp h.1.2 c₁ hc₁) c₂ hc₂,
         h.2⟩

end Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesCert
