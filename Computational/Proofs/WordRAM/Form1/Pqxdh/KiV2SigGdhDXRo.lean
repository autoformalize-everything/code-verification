/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.QueryG
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles

/-!
# V2 Compositional Guarded `decide +kernel` RO DX Certificate (`KiV2SigGdhDXRo`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (embedTy exprRename mapExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  gdhLift1Key liftGdhAtomic roLenEqE roNotPrefixE roParsedPostPosShadowAtomicC
  roParsedPrePos160C roParsedPrePos192C roParsedShadowAtomicC roPosPackTy
  roRawFallbackShadowAtomicC runAt1 simShadowAtomicTy wkSndVar)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.QueryG (mem_gsupp_query)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp EnvBShp EnvBShpOK
  FuelPoly compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (authDeclAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts (kiAF kiRawAns kiRawSiteD)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase (KiArmCert compLoopCapsP_eq
  compLoopCapsP_rename compLoopCapsP_toAuth declShp eraseLoopsC_rename eraseLoopsC_toAuth
  kiArmCert_mk kiCertOK kiCertOK_of_erase kiF0 polyRo respShp shAuxShp simShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase (caps_roPost caps_roRaw
  erase_roPost erase_roRaw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (compLoopCapsP eraseLoopsC
  polyLe polyLe_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (authPTagLay pqAuthSigDdhCodLay)
open Computational.Proofs.WordRAM.Native.PqLay (ptagLay)
open ReductionDsl (Comp Env Expr PB pqAtomicOps)
open Set (image)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (B pqGapDhIface pqxdhOps)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXRo


local notation "AIf" => pqAuthSigAndDdhIface
local notation "AC" => Comp pqAtomicOps pqAuthSigAndDdhIface
local notation "TrC" => canonKiTruncC tightWidths

private abbrev roEnv (m : ℕ) : EnvBShp [simShadowAtomicTy, PB 192] :=
  .cons (simShp, shAuxShp) (.cons (⟨m, 0⟩ : BLin) .nil)
private abbrev fpC (c kOn hCap : ℕ := 0) : FuelPoly :=
  ⟨c, kOn, 0, 0, 0, 0, hCap, 0, 0, 0, 0⟩
private def roPackShp : BShp (embedTy roPosPackTy) := declShp 32 32 (embedTy roPosPackTy)
private abbrev polyRoNotPre := fpC 5_000_000
private abbrev polyRoLen := fpC 1_000_000
private abbrev polyRoPre := fpC 40_000_000
private abbrev polyRoRaw := fpC 80_000_000 0 7_500_000
private abbrev polyRoPost := fpC 40_000_000 3_000_000 7_500_000
private abbrev liftRoE (e : Expr pqxdhOps [B 192] .bool) :
    Expr pqAtomicOps [simShadowAtomicTy, PB 192] .bool :=
  exprRename wkSndVar (mapExpr e)
private abbrev liftPre (c : Comp pqxdhOps pqGapDhIface [B 192] roPosPackTy) :
    AC [simShadowAtomicTy, PB 192] (embedTy roPosPackTy) :=
  pqSigDdhToAuthC (runAt1 .v1 (liftGdhAtomic gdhLift1Key c))
private abbrev pre160C := liftPre (roParsedPrePos160C (Γ := [B 192]) (Δ := [B 192]) .zero)
private abbrev pre192C := liftPre (roParsedPrePos192C (Γ := [B 192]) (Δ := [B 192]) .zero)

private theorem arm_roRaw (f : KeyIndKFuels) :
    KiArmCert (roEnv 116508) (respShp, (simShp, shAuxShp)) polyRoRaw (kiAF f) f.kOff
      (pqSigDdhToAuthC (roRawFallbackShadowAtomicC gdhLift1Key f)) := by
  refine kiArmCert_mk (guard := true) [.hCap, .hCap] (kiCertOK_of_erase true
    (c0 := pqSigDdhToAuthC (roRawFallbackShadowAtomicC gdhLift1Key kiF0))
    (by rw [eraseLoopsC_toAuth, eraseLoopsC_toAuth, erase_roRaw]) (by decide +kernel)) ?_
  rw [compLoopCapsP_eq, compLoopCapsP_toAuth, caps_roRaw]
  exact ⟨le_rfl, le_rfl, trivial⟩

private theorem arm_roPost (f : KeyIndKFuels) :
    KiArmCert (.cons roPackShp (roEnv 192)) (respShp, (simShp, shAuxShp)) polyRoPost (kiAF f) f.kOff
      (pqSigDdhToAuthC (runAt3 .v0 .v1 .v2 (roParsedPostPosShadowAtomicC gdhLift1Key f))) := by
  refine kiArmCert_mk (guard := true) [.hCap, .kOn, .hCap] (kiCertOK_of_erase true
    (c0 := pqSigDdhToAuthC (runAt3 .v0 .v1 .v2 (roParsedPostPosShadowAtomicC gdhLift1Key kiF0)))
    (by rw [eraseLoopsC_toAuth, eraseLoopsC_toAuth]; unfold runAt3; simp only [eraseLoopsC, eraseLoopsC_rename, erase_roPost])
    (by decide +kernel)) ?_
  rw [compLoopCapsP_eq, compLoopCapsP_toAuth]; unfold runAt3
  simp only [compLoopCapsP, compLoopCapsP_rename, caps_roPost]
  exact ⟨le_rfl, le_rfl, le_rfl, trivial⟩

private def isCanonOnlyB : ∀ {Γ t}, AC Γ t → Bool
  | _, _, .ret _ => true
  | _, _, .query g _ => match g with | .inl (.inl .isCanonical) => true | _ => false
  | _, _, .bind c k => isCanonOnlyB c && isCanonOnlyB k
  | _, _, _ => false

private theorem isCanonOnlyB_sub {Γ t} {c : AC Γ t} (hc : isCanonOnlyB c = true) :
    ∀ (ρ : Env Γ) {y}, y ∈ gsupp AIf authDeclAns (wireEval c ρ) →
      y ∈ gsupp AIf kiRawAns (wireEval (TrC c) ρ) := by
  induction c with
  | ret _ => intro ρ y hy; rw [mem_gsupp_pure hy]; simp [gsupp, canonKiTruncC, mapQueryComp, wireEval]
  | query g e =>
    rcases g with (pt | _) | (_ | _) <;> try cases hc
    cases pt <;> try cases hc
    intro ρ y _
    have hRaw : kiRawAns (.inl (.inl .isCanonical)) (e.eval ρ) y := ⟨trivial, by
      change (layEnc sEnc (pqAuthSigDdhCodLay (.inl (.inl .isCanonical))) y).length ≤ keyIndAnsCap
      simp [pqAuthSigDdhCodLay, authPTagLay, ptagLay, layEnc, keyIndAnsCap]⟩
    exact (RoBothAvlReach.mem_gsupp_bind_iff kiRawAns _ _ y).mpr
      ⟨y, mem_gsupp_query kiRawAns (.inl (.inl .isCanonical)) (e.eval ρ) y hRaw, by simp [gsupp, wireEval]; rfl⟩
  | bind _ _ ihc ihk =>
    intro ρ y hy; simp only [isCanonOnlyB, Bool.and_eq_true] at hc
    obtain ⟨x, hx, hy⟩ := mem_gsupp_bind hy
    exact (RoBothAvlReach.mem_gsupp_bind_iff kiRawAns _ _ y).mpr ⟨x, ihc hc.1 ρ hx, ihk hc.2 (.cons x ρ) hy⟩
  | _ => cases hc

private theorem fp_add_le {a b p : FuelPoly} (h : polyLe (a.add b) p = true) (F M L) :
    a.eval F M L + b.eval F M L ≤ p.eval F M L :=
  (by dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.add]; ring : a.eval F M L + b.eval F M L = (a.add b).eval F M L) ▸
    polyLe_eval h F M L

private theorem kiArm_ite_ref {Γ t} {sh shT : EnvBShp Γ} {out : BShp t}
    {fpG fpT fpF fp : FuelPoly} {F M} {b : Expr pqAtomicOps Γ .bool} {ct cf : AC Γ t}
    (hb : kiCertOK false [] sh () fpG (.ret b) = true)
    (href : ∀ L ρ, EnvBShpOK L sh ρ → b.eval ρ = true → EnvBShpOK L shT ρ)
    (ht : KiArmCert shT out fpT F M ct) (hf : KiArmCert sh out fpF F M cf)
    (h1 : polyLe (fpG.add fpT) fp = true) (h2 : polyLe (fpG.add fpF) fp = true)
    (hbc : compLoopCaps (ReductionDsl.Comp.ret (I := AIf) b) = []) : KiArmCert sh out fp F M (.ite b ct cf) := by
  intro L w hw64 hw192 ρ hρ hnd
  have hg := (kiArmCert_mk (guard := false) (F := F) (M := M) [] hb (hbc ▸ trivial) L hw64 hw192 ρ hρ hnd).1
  have hF := hf L hw64 hw192 ρ hρ hnd
  change exprWork (kiRawSiteD w).f b ρ +
      (if b.eval ρ then dynX kiRawAns (kiRawSiteD w) (TrC ct) ρ else dynX kiRawAns (kiRawSiteD w) (TrC cf) ρ) ≤ _ ∧
    (∀ y ∈ gsupp AIf kiRawAns (if b.eval ρ then wireEval (TrC ct) ρ else wireEval (TrC cf) ρ), _) ∧
    (L = 0 → if b.eval ρ then compQFit authDeclAns (AuthSigDdhArgLen (2 ^ 32)) ct ρ
      else compQFit authDeclAns (AuthSigDdhArgLen (2 ^ 32)) cf ρ)
  cases h : b.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨(Nat.add_le_add hg hF.1).trans (fp_add_le h2 F M L), hF.2.1, hF.2.2⟩
  · have hT := ht L hw64 hw192 ρ (href L ρ hρ h) hnd
    simp only [↓reduceIte]; exact ⟨(Nat.add_le_add hg hT.1).trans (fp_add_le h1 F M L), hT.2.1, hT.2.2⟩

private theorem kiArm_bind {Γ a t} {sh : EnvBShp Γ} {mid : BShp a} {out : BShp t}
    {fp1 fp2 fp : FuelPoly} {F M} {c : AC Γ a} {k : AC (a :: Γ) t}
    (hc : kiCertOK false [] sh mid fp1 c = true) (hcc : compLoopCaps c = [])
    (hk : KiArmCert (.cons mid sh) out fp2 F M k) (hco : isCanonOnlyB c = true)
    (hfp : polyLe (fp1.add fp2) fp = true) : KiArmCert sh out fp F M (.bind c k) := by
  intro L w hw64 hw192 ρ hρ hnd
  have h1 := kiArmCert_mk (guard := false) (F := F) (M := M) [] hc (hcc ▸ trivial) L hw64 hw192 ρ hρ hnd
  have hk' (x) (hx : x ∈ gsupp AIf kiRawAns (wireEval (TrC c) ρ)) :=
    hk L hw64 hw192 (.cons x ρ) (And.intro (h1.2.1 x hx).1 hρ) (And.intro (h1.2.1 x hx).2 hnd)
  refine ⟨?_, fun y hy => let ⟨x, hx, hy⟩ := mem_gsupp_bind hy; (hk' x hx).2.1 y hy,
    fun hL0 => ⟨h1.2.2 hL0, fun x hx => (hk' x (isCanonOnlyB_sub hco ρ hx)).2.2 hL0⟩⟩
  change dynX kiRawAns (kiRawSiteD w) (TrC c) ρ +
    sSup ((fun x => dynX kiRawAns (kiRawSiteD w) (TrC k) (.cons x ρ)) '' gsupp AIf kiRawAns (wireEval (TrC c) ρ)) ≤ _
  exact (Nat.add_le_add h1.1 (csSup_le'
    (by rintro _ ⟨x, hx, rfl⟩; exact (hk' x hx).1))).trans (fp_add_le hfp F M L)

private theorem ref_len (k : ℕ) (hk : k ≤ 192) (L : ℕ) (ρ : Env [simShadowAtomicTy, PB 192])
    (hρ : EnvBShpOK L (roEnv 116508) ρ) (h : (liftRoE (roLenEqE k)).eval ρ = true) : EnvBShpOK L (roEnv 192) ρ := by
  rcases ρ with _ | ⟨st, _ | ⟨sec, _ | _⟩⟩
  have hLen : sec.length = k := of_decide_eq_true (show decide (sec.length = k) = true from h)
  exact ⟨hρ.1, show sec.length ≤ 192 + 0 * L by omega, trivial⟩

private theorem roZero_certs :
    kiCertOK false [] (roEnv 116508) () polyRoNotPre (.ret (liftRoE roNotPrefixE)) = true ∧
    kiCertOK false [] (roEnv 116508) () polyRoLen (.ret (liftRoE (roLenEqE 160))) = true ∧
    kiCertOK false [] (roEnv 116508) () polyRoLen (.ret (liftRoE (roLenEqE 192))) = true ∧
    kiCertOK false [] (roEnv 192) roPackShp polyRoPre pre160C = true ∧
    kiCertOK false [] (roEnv 192) roPackShp polyRoPre pre192C = true ∧
    isCanonOnlyB pre160C = true ∧ isCanonOnlyB pre192C = true := by decide +kernel

private theorem caps_pre : compLoopCaps pre160C = [] ∧ compLoopCaps pre192C = [] :=
  ⟨(compLoopCapsP_eq pre160C).trans rfl, (compLoopCapsP_eq pre192C).trans rfl⟩

attribute [local irreducible] roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
  roParsedPrePos160C roParsedPrePos192C in
theorem arm_ro (f : KeyIndKFuels) :
    KiArmCert (.cons (simShp, shAuxShp) (.cons (⟨116508, 0⟩ : BLin) .nil))
      (respShp, (simShp, shAuxShp)) polyRo (kiAF f) f.kOff
      (pqSigDdhToAuthC (roParsedShadowAtomicC gdhLift1Key f)) := by
  let p80 := fpC 80_000_000 3_000_000 7_500_000
  let p81 := fpC 81_000_000 3_000_000 7_500_000
  let p82 := fpC 82_000_000 3_000_000 7_500_000
  obtain ⟨hNot, h160E, h192E, hPre160, hPre192, hC160, hC192⟩ := roZero_certs
  have h160 := kiArm_bind (fp := p80) hPre160 caps_pre.1 (arm_roPost f) hC160 (by decide)
  have h192 := kiArm_bind (fp := p80) hPre192 caps_pre.2 (arm_roPost f) hC192 (by decide)
  have hI2 := kiArm_ite_ref (fp := p81) h192E (ref_len 192 le_rfl) h192 (arm_roRaw f) (by decide) (by decide) rfl
  have hI1 := kiArm_ite_ref (fp := p82) h160E (ref_len 160 (by decide)) h160 hI2 (by decide) (by decide) rfl
  exact kiArm_ite_ref (fp := polyRo) hNot (fun _ _ h _ => h) (arm_roRaw f) hI1 (by decide) (by decide) rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXRo
