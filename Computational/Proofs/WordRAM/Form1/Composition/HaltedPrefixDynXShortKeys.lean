/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Session.FsSim2Base

/-!
# `PrefixTrackAInv` (`PrefixCanonicalInv ∧ PrefixShortKeysInv`) Phase-Sem Closers (`HaltedPrefixDynXShortKeys`, #67)

Thin consumer of `CompRegimePrefixSupp`: exports `PrefixKeyKiAndShortInv`,
`PrefixRed2ShortKeysInvG`, and `haltedPurePrefixRed2Guarded_phases_pres_shortKeys`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec)
open SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG)
open ReductionDsl (Iface TwoStageCostedReduction atomicE2EOps atomicPureOps atomicSig
  e2eSessionTargetIface prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp (PrefixAllSuppInv
  PrefixKeyAndKiRespInv QBundleShort SuppC drv_unlift_eq_self gsupp_liftC_reSampC_sub_suppC
  guardPurePrefixRed2_sigma_eq haltedPurePrefixRed2Sat_sigma_eq liftPureRed2_phases_gsupp_eq
  qBundleShort_of_guard_true redsHalted_prefixRed_phases_supp_all)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (PrefixShortKeysInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (guardPurePrefixRed2
  haltedPurePrefixRed2Guarded qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys

/-- Combined inductive invariant `PrefixKeyAndKiRespInv nInst ∧ PrefixShortKeysInv` on `PrefixExecSigmaTy`. -/
@[expose] def PrefixKeyKiAndShortInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (nInst : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKeyAndKiRespInv nInst s ∧ PrefixShortKeysInv s

/-- Top-level 4-phase (`init`, `handlePre`, `resume`, `handlePost`) `gsupp` preservation of
`PrefixKeyKiAndShortInv nInst` on a guarded 2-stage `atomicPureOps` prefix reduction `Rp'`. -/
@[expose] def PrefixRed2ShortKeysInvG {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (b : QueryBudget) (qStart : ℕ)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))} (A : AnsPred J)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt) : Prop :=
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  (∀ out ∈ gsupp J A (wireEval Rp.init (.cons () .nil)), PrefixKeyKiAndShortInv nInst (hσ ▸ out.2)) ∧
  (∀ (s : Rp.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote),
    PrefixKeyKiAndShortInv nInst (hσ ▸ s) →
    ∀ res ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons q .nil))),
      match res with
      | .inl rs => PrefixKeyKiAndShortInv nInst (hσ ▸ rs.2)
      | .inr cp => PrefixKeyKiAndShortInv nInst (hσ ▸ cp.2.2)) ∧
  (∀ (s : Rp.σ.denote) (pv : Rp.π.denote) (flip : Bool),
    PrefixKeyKiAndShortInv nInst (hσ ▸ s) →
    ∀ rs ∈ gsupp J A (wireEval Rp.resume (.cons s (.cons pv (.cons flip .nil)))),
      PrefixKeyKiAndShortInv nInst (hσ ▸ rs.2)) ∧
  (∀ (s : Rp.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote),
    PrefixKeyKiAndShortInv nInst (hσ ▸ s) →
    ∀ rs ∈ gsupp J A (wireEval Rp.handlePost (.cons s (.cons q .nil))),
      PrefixKeyKiAndShortInv nInst (hσ ▸ rs.2))

private theorem prefixKeyKiAndShortInv_iff_all {S : Setup} {ℓ : ℕ} {Pt : Type}
    (nInst : ℕ) (s0 : (PrefixExecSigmaTy S ℓ Pt).denote) :
    PrefixKeyKiAndShortInv nInst s0 ↔ PrefixAllSuppInv nInst s0 := by
  constructor
  · rintro ⟨hK, h⟩; refine ⟨hK, ?_⟩; rw [drv_unlift_eq_self]
    exact ⟨⟨h.1, h.2, h.3, h.4⟩, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩
  · rintro ⟨hK, hD⟩; rw [drv_unlift_eq_self] at hD
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hD
    exact ⟨hK, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

private theorem guardPurePrefixRed2_phases_pres_shortKeysG {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (b : QueryBudget) (qStart : ℕ)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))} (A : AnsPred J)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ : Rp.σ = PrefixExecSigmaTy S ℓ Pt)
    (hInit : ∀ out ∈ gsupp J A (wireEval Rp.init (.cons () .nil)),
      PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ out.2))
    (hPre : ∀ (s : Rp.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote),
      QBundleShort q → PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ s) →
      ∀ res ∈ gsupp J A (wireEval Rp.handlePre (.cons s (.cons q .nil))),
        match res with
        | .inl rs => PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ rs.2)
        | .inr cp => PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ cp.2.2))
    (hRes : ∀ (s : Rp.σ.denote) (pv : Rp.π.denote) (flip : Bool),
      PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ s) →
      ∀ rs ∈ gsupp J A (wireEval Rp.resume (.cons s (.cons pv (.cons flip .nil)))),
        PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ rs.2))
    (hPost : ∀ (s : Rp.σ.denote) (q : (e2eTargetGameCodecSat S ℓ Pt w).Q.denote),
      QBundleShort q → PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ s) →
      ∀ rs ∈ gsupp J A (wireEval Rp.handlePost (.cons s (.cons q .nil))),
        PrefixKeyKiAndShortInv (min qStart (min (min b.q_on b.q_total) S.N_send_tot)) (hσ ▸ rs.2)) :
    PrefixRed2ShortKeysInvG S ℓ w b qStart A (guardPurePrefixRed2 S ℓ w Rp)
      ((guardPurePrefixRed2_sigma_eq S ℓ w Rp).trans hσ) := by
  refine ⟨hInit, fun s q hs res hres => ?_, hRes, fun s q hs rs hrs => ?_⟩
  · have hres' : res ∈ gsupp J A
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s (.cons q .nil)) = true
         then wireEval Rp.handlePre (.cons s (.cons q .nil))
         else pure (.inl ((.inl (.inl (.inl ())), s)))) := hres
    cases hCond : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s (.cons q .nil))
    · rw [hCond] at hres'; have hEq := mem_gsupp_pure hres'
      rcases res with ⟨_, _⟩ | _
      · injection hEq with hPair; cases hPair; exact hs
      · cases hEq
    · rw [hCond] at hres'
      rcases res with _ | _ <;> exact hPre s q (qBundleShort_of_guard_true s q hCond) hs _ hres'
  · have hrs' : rs ∈ gsupp J A
        (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s (.cons q .nil)) = true
         then wireEval Rp.handlePost (.cons s (.cons q .nil))
         else pure ((.inl (.inl (.inl ())), s))) := hrs
    cases hCond : (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval (.cons s (.cons q .nil))
    · rw [hCond] at hrs'; rw [congrArg Prod.snd (mem_gsupp_pure hrs')]; exact hs
    · rw [hCond] at hrs'
      exact hPost s q (qBundleShort_of_guard_true s q hCond) hs rs hrs'

private theorem guarded_liftPureRed2_phases_pres_shortKeys {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ)
    (R₀ : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hσ₀ : R₀.σ = PrefixExecSigmaTy S ℓ Pt)
    (hσL : (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).σ =
      PrefixExecSigmaTy S ℓ Pt)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (hSupp :
      let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
      let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
      (∀ out, SuppC tbl R₀.init (.cons () .nil) out → PrefixAllSuppInv nInst (hσ₀ ▸ out.2)) ∧
      (∀ (s : R₀.σ.denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote),
        QBundleShort q → PrefixAllSuppInv nInst (hσ₀ ▸ s) →
        ∀ res, SuppC tbl R₀.handlePre (.cons s (.cons q .nil)) res →
          match res with
          | .inl rs => PrefixAllSuppInv nInst (hσ₀ ▸ rs.2)
          | .inr cp => PrefixAllSuppInv nInst (hσ₀ ▸ cp.2.2)) ∧
      (∀ (s : R₀.σ.denote) (pv : R₀.π.denote) (flip : Bool),
        PrefixAllSuppInv nInst (hσ₀ ▸ s) →
        ∀ rs, SuppC tbl R₀.resume (.cons s (.cons pv (.cons flip .nil))) rs →
          PrefixAllSuppInv nInst (hσ₀ ▸ rs.2)) ∧
      (∀ (s : R₀.σ.denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote),
        QBundleShort q → PrefixAllSuppInv nInst (hσ₀ ▸ s) →
        ∀ rs, SuppC tbl R₀.handlePost (.cons s (.cons q .nil)) rs →
          PrefixAllSuppInv nInst (hσ₀ ▸ rs.2))) :
    PrefixRed2ShortKeysInvG S ℓ w b qStart A
      (guardPurePrefixRed2 S ℓ w (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))))
      ((guardPurePrefixRed2_sigma_eq S ℓ w _).trans hσL) := by
  cases Subsingleton.elim hσL hσ₀
  obtain ⟨hInitEq, hPreEq, hResEq, hPostEq⟩ := liftPureRed2_phases_gsupp_eq S ℓ MP w hw0 R₀ A
  refine guardPurePrefixRed2_phases_pres_shortKeysG S ℓ w b qStart A _ hσ₀
    (fun out hout => (prefixKeyKiAndShortInv_iff_all _ _).2
      (hSupp.1 out (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) R₀.init _
        ((hInitEq (.cons () .nil)).subset hout))))
    (fun s q hQB hs res hres => ?_)
    (fun s pv flip hs rs hrs => (prefixKeyKiAndShortInv_iff_all _ _).2
      (hSupp.2.2.1 s pv flip ((prefixKeyKiAndShortInv_iff_all _ _).1 hs) rs
        (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) R₀.resume _
          ((hResEq (.cons s (.cons pv (.cons flip .nil)))).subset hrs))))
    (fun s q hQB hs rs hrs => (prefixKeyKiAndShortInv_iff_all _ _).2
      (hSupp.2.2.2 s q hQB ((prefixKeyKiAndShortInv_iff_all _ _).1 hs) rs
        (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) R₀.handlePost _
          ((hPostEq (.cons s (.cons q .nil))).subset hrs))))
  have hAll := hSupp.2.1 s q hQB ((prefixKeyKiAndShortInv_iff_all _ _).1 hs) res
    (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) R₀.handlePre _
      ((hPreEq (.cons s (.cons q .nil))).subset hres))
  rcases res with _ | _ <;> exact (prefixKeyKiAndShortInv_iff_all _ _).2 hAll

/-- **4-phase `gsupp` preservation of `PrefixKeyKiAndShortInv` on `haltedPurePrefixRed2Guarded`**. -/
theorem haltedPurePrefixRed2Guarded_phases_pres_shortKeys {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) :
    PrefixRed2ShortKeysInvG S ℓ w b qStart A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) rfl :=
  let R₀ := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
  guarded_liftPureRed2_phases_pres_shortKeys S ℓ MP w hw0 b qStart R₀ rfl rfl A
    (redsHalted_prefixRed_phases_supp_all S ℓ MP qep b qStart qDR qInst k)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXShortKeys
