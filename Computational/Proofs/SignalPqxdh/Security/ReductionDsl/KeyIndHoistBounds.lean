/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase -- proof-setup: allow-public-import

/-!
# Primitive Query Upper Bounds for the Hoisted `KeyInd` Helpers (E8 lane A1)

`queriesUB` lemmas for the helpers of `KeyIndHoist`, in the same form as their `KeyIndGapDhProofsBase`
counterparts. Each hoisted helper is bounded by (in fact, at most) its original's count; the
wire-side `pow8` values are charged once per leg via `bundleP8C_primUB`.
-/

public section

set_option autoImplicit false

open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh
open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh.LegacyCosted
open OracleSpec OracleComp

namespace SignalPqxdh.Security.ReductionDsl.KeyIndGapDh

open SignalPqxdh.Security.ReductionDsl.KeyInd

@[simp] theorem findHonestHC_primUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    (findHonestHC S K st ikP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [findHonestHC, Comp.queriesUB]

@[simp] theorem isGameSpkHC_primUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkHC S K st pkP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [isGameSpkHC, Comp.queriesUB]

@[simp] theorem isGameOpkHC_primUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkHC S K st pkP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [isGameOpkHC, Comp.queriesUB]

@[simp] theorem resolveSigPkHC_primUB (S : Setup) (K : Nat) {Γ Γ₁ Δ : List PT} [Ext Γ Δ]
    [Ext Γ₁ Δ] (st : Var Γ keyIndStateTy) (ikP8 : Var Γ₁ (B 32)) (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkHC S K st ikP8 ik).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [resolveSigPkHC, Comp.queriesUB]

@[simp] theorem honestPeerHC_primUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    (honestPeerHC S K st ikP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp [honestPeerHC, Comp.queriesUB]

@[simp] theorem checkProvHC_primUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ bundleT) (ikP8 : Var Γ₃ (B 32))
    (spkP8 : Var Γ₄ (B 32)) (opkP8 : Expr pqxdhOps Δ (.opt (B 32))) :
    (checkProvHC S K st bu ikP8 spkP8 opkP8).queriesUB wPrimBase wsZeroBase = 3 * (min K S.N_dh) := by
  simp only [checkProvHC, bindV_queriesUB, letV_queriesUB, caseOptV_queriesUB, anyMV_queriesUB,
    findHonestHC_primUB, qPow8_queriesUB, Comp.queriesUB]; omega

@[simp] theorem koskBundleOkPowsHC_primUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₂ (B 32)) (spkP8 : Var Γ₃ (B 32)) (opkP8 : Var Γ₄ (.opt (B 32))) :
    (koskBundleOkPowsHC S K st pows ikP8 spkP8 opkP8).queriesUB wPrimBase wsZeroBase = 3 * (min K S.N_dh) := by
  simp only [koskBundleOkPowsHC, letV_queriesUB, bindV_queriesUB, caseOptV_queriesUB,
    findHonestHC_primUB, isGameSpkHC_primUB, isGameOpkHC_primUB, Comp.queriesUB]; omega

@[simp] theorem lookupSpkSkHC_primUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (spkP8 : Expr pqxdhOps Δ (B 32)) :
    (lookupSpkSkHC S K st pows spkP8).queriesUB wPrimBase wsZeroBase = min K S.N_dh := by
  simp only [lookupSpkSkHC, letV_queriesUB, bindV_queriesUB, findMV_queriesUB, qPow8_queriesUB, Comp.queriesUB]
  omega

@[simp] theorem partnerHC_primUB {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) :
    (partnerHC (Δ := Δ) s r).queriesUB wPrimBase wsZeroBase = 5 := by simp [partnerHC, Comp.queriesUB]

@[simp] theorem recordRespHC_primUB (S : Setup) (K : Nat) {Δ : List PT}
    (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy)) :
    (recordRespHC S K p).queriesUB wPrimBase wsZeroBase = 5 * (min K S.N_dh) := by
  simp [recordRespHC, Comp.queriesUB, Nat.mul_comm]

@[simp] theorem chooseRespRandHC_primUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (r : Var Δ keyIndRespEntryTy) :
    (chooseRespRandHC S K st r).queriesUB wPrimGdh wsZero = 5 * (min K S.N_dh) := by
  simp [chooseRespRandHC, Comp.queriesUB, Nat.mul_comm]

@[simp] theorem chooseInitRandHC_primUB (S : Setup) (K : Nat) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (s : Var Δ keyIndSessionEntryTy) :
    (chooseInitRandHC S K st s).queriesUB wPrimGdh wsZero = 5 * (min K S.N_sess_tot) := by
  simp [chooseInitRandHC, Comp.queriesUB, Nat.mul_comm]

@[simp] theorem bundleP8C_primUB {Γ : List PT} (bu : Expr pqxdhOps Γ bundleT) :
    (bundleP8C bu).queriesUB wPrimBase wsZeroBase = 3 := by simp [bundleP8C, Comp.queriesUB]

end SignalPqxdh.Security.ReductionDsl.KeyIndGapDh
