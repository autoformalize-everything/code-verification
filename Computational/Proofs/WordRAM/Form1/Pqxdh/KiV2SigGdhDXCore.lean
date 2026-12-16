/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Form1.SokS

/-!
# V2 Short-State Predicates, `DX`/`GS` Combinators, & `init` Bounds (`KiV2SigGdhDXCore`)
-/

public section

set_option autoImplicit false

open scoped ReductionDsl
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedCtx embedTy embedVar
  exprRename exprRename_eval finSidToNatExpr mapComp mapExpr projBase projVal tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount gdh1KeyActiveStateTy sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindBaseInit gdh1KeyKindInitC initParams1KeyKindC sig1KeyActiveKindStTy
  sig1KeyKindBaseInit sig1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (accPayToNatE
  dispatchKeyIndQ finPairToNatE finTripleToNatE initPayToNatE keyIndSentinel ren2 runAt2
  wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (emptyFgShadowE
  fgShadowAtomicTy)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (queriesIn_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets EnvAvoidsDh
  containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BShp BShpOK EnvBShp
  EnvBShpOK FuelPoly baseOK evalExprDXG exprLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (evalExprDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTExactXCore (kiTComp kiTSupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncR
  redOpsB_canonKiTruncR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (redOpsB_pqSigDdhToAuthR
  redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (KiSigDdhTag)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts (KeyIndRespShort
  canonKiTruncC_pqSigDdh_queriesIn gsupp_kiTComp_eq_raw kiAns kiOpH kiOpH_ok kiRawAns
  kiRawSiteD kiT_exactX_le_rawDynX kiTruncX kiTruncX_compRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase (accQRawShp gdh1Shp gdhStShp
  initQRawShp paShp respShp shAuxShp sig1Shp sigStShp simShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampIn1
  clampPhase1 reSampC_compRename redOpsB_pqMFOpB_clampIn1 renClamp1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhEC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (polyLe polyLe_eval)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (gdhKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  pqEMF_opX_finVal_le_10k pqEMF_opX_pbytesTakeK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Form1.SokS (dynX_rename exprWork_rename)
open MainSecurity (BitCodec)
open MainSecurity.RAMBound (ramWireMax)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec PB Ty Var bundleT bundleV hdrT
  hdrV pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface sidT sidV)
open SignalPqxdh (Bytes HandshakeHdr KeyIndQuery PreKeyBundleInput QueryBudget Setup
  SetupFits32 activeIdCount)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps)
open SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT accQTy bernoulliRatioGdhC bindV
  chooseArm2C emptySimE gPrim initQTy keyIndRespTy letV liftBase paMk paramsTy s1Mk s1Prim
  sBool sIndex simTy v)
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXCore


private abbrev B32 := _root_.SignalPqxdh.LegacyCosted.B 32
local notation "TyA" => Ty pqAtomicSig
local notation "kC" => pqKeyIndCodec
abbrev KiComp Γ R := Comp pqAtomicOps pqSigAndDdhIface Γ R
abbrev AC Γ t := Comp pqAtomicOps pqAuthSigAndDdhIface Γ t

/-! ## §1. State Predicates, `KeyIndRespShort` Bridge, & `dispatchKeyIndQ_eval` -/

@[expose] def SigStateShort (st : sig1KeyActiveKindStTy.denote) : Prop :=
  BShpOK 0 sig1KeyActiveKindStTy sigStShp st

@[expose] def GdhStepStateShort (st : gdh1KeyActiveKindStateTy.denote) : Prop :=
  BShpOK 0 gdh1KeyActiveKindStateTy gdhStShp st

theorem envAvoidsDh_of_all {Γ : List TyA} (h : Γ.all (fun t => !containsDhSecretsB t) = true)
    (ρ : Env Γ) : EnvAvoidsDh ρ :=
  Form1.AuthNoDhSecrets.envAvoidsDh_of_all (fun t ht => (Bool.not_eq_true' _).mp (List.all_eq_true.mp h t ht)) ρ

theorem bshpB {k : ℕ+} {m : ℕ} {x : Bytes}
    (h : BShpOK 0 (embedTy (_root_.SignalPqxdh.LegacyCosted.B k)) ⟨m, 0⟩ x) : x.length ≤ m := by
  simpa [BShpOK, baseOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] using h

theorem mkBshpB {k : ℕ+} {m : ℕ} {x : Bytes} (h : x.length ≤ m) :
    BShpOK 0 (embedTy (_root_.SignalPqxdh.LegacyCosted.B k)) ⟨m, 0⟩ x := by
  simpa [BShpOK, baseOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] using h

theorem keyIndRespShort_of_bshp_noDh {r : (embedTy keyIndRespTy).denote}
    (hb : BShpOK 0 (embedTy keyIndRespTy) respShp r)
    (hnd : AvoidsDhSecrets (embedTy keyIndRespTy) r) : KeyIndRespShort r := by
  rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _, _, _, opk, _, _, _⟩
    | ⟨_, _, _, _, _, _⟩ | ⟨⟨_, _, _⟩, ⟨_, _, _, _, _, _⟩⟩ | ⟨⟩ | ⟨_, _, _⟩ | _ | _
  all_goals repeat first | (replace hb := hb.2 _ rfl) | (replace hb := hb.1 _ rfl)
  all_goals try first
    | trivial
    | exact hnd.1.elim
  · refine ⟨bshpB hb.1, bshpB hb.2.2.1, bshpB hb.2.2.2.1, fun p hp => ?_,
      bshpB hb.2.2.2.2.2.2.1, bshpB hb.2.2.2.2.2.2.2⟩
    rcases opk with _ | q
    · cases hp
    · simp [projVal, projBase] at hp; subst hp; exact bshpB (hb.2.2.2.2.1 q rfl).2
  · exact ⟨bshpB hb.1, bshpB hb.2.1, bshpB hb.2.2.2.2.2⟩
  · exact ⟨⟨bshpB hb.1.1, bshpB hb.1.2.1, bshpB hb.1.2.2⟩,
      ⟨bshpB hb.2.1, bshpB hb.2.2.1, bshpB hb.2.2.2.2.2.2⟩⟩

theorem kiTComp_gsupp_eq_kiTSupp {w : ℕ} (hw : 0 < w)
    {Γ : List TyA} {t : TyA} (c : KiComp Γ t) (ρ : Env Γ) :
    gsupp (kiSdJ w hw) kiAns (wireEval (kiTComp w hw c) ρ) = kiTSupp w hw c ρ :=
  Compile.CompXBCongrA.wireEval_gsupp_congr (I := kiSdJ w hw) kiAns _
    (fun g hg _ _ => by
      rcases g with (_ | _) | _ <;>
        first | exact hg.2.elim | exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)
    (kiTComp w hw c)
    ((queriesIn_reSampC (I := pqAuthSigAndDdhIface) (pqBaseSampFn w hw)
      (KiSigDdhTag tightWidths) (kiTruncX c)).mpr (canonKiTruncC_pqSigDdh_queriesIn tightWidths c)) ρ

abbrev Fi (n : ℕ) : TyA := .base (.fin n)
abbrev KA (S : Setup) (σ R T : TyA) := KiComp [T, σ, (kC S).Q] R

abbrev kiDispatchRHS {α : Sort*} {S : Setup} {σ R : TyA}
    (F : ∀ {Γ}, KiComp Γ R → Env Γ → α) (st : σ.denote) (t : KeyIndQuery S)
    (a1 a2 : KA S σ R (Fi S.N_id))
    (a3 : KA S σ R (.prod (Fi S.N_id) (Fi S.N_recv)))
    (a4 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_recv) (Fi S.N_opk))))
    (a5 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_send_opk) bundleT)))
    (a6 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_send_no_opk) bundleT)))
    (a7 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_recv) (.prod (Fi S.N_opk) hdrT))))
    (a8 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_recv) (.prod (Fi S.N_no_opk) hdrT))))
    (a9 : KA S σ R (sidT S)) (a10 : KA S σ R (PB 192)) (a11 : KA S σ R .unit)
    (a12 : KA S σ R (sidT S)) (a13 : KA S σ R (PB 32))
    (a14 : KA S σ R (.prod (Fi S.N_id) (Fi S.N_recv))) : α :=
  let ρ {T : TyA} (x : T.denote) : Env [T, σ, (kC S).Q] := ReductionDsl.Env.cons x (.cons st (.cons ((kC S).qenc t) .nil))
  match t with
  | .initPrin u => F a1 (ρ u)
  | .corruptIK u => F a2 (ρ u)
  | .genSPK u j => F a3 (ρ (u, j))
  | .genOPK u j o => F a4 (ρ (u, (j, o)))
  | .initiateOPK u i bu => F a5 (ρ (u, (i, bundleV bu)))
  | .initiateNoOPK u i bu => F a6 (ρ (u, (i, bundleV bu)))
  | .acceptOPK k j o h => F a7 (ρ (k, (j, (o, hdrV h))))
  | .acceptNoOPK k j l h => F a8 (ρ (k, (j, (l, hdrV h))))
  | .testSession sid => F a9 (ρ (sidV sid))
  | .roQuery sec => F a10 (ρ sec)
  | .revealDhSecrets => F a11 (ρ ())
  | .revealSessionKey sid => F a12 (ρ (sidV sid))
  | .registerKey sk => F a13 (ρ sk)
  | .revealSpkSk u j => F a14 (ρ (u, j))

theorem dispatchKeyIndQ_eval {α : Sort*} {S : Setup} {σ R : TyA}
    (F : ∀ {Γ}, KiComp Γ R → Env Γ → α)
    (hR : ∀ {Γ' : List TyA} {A B : TyA} (c : KiComp (A :: Γ') R) x (y : B.denote) ρ',
      F (compRename wkRen1 c) (.cons x (.cons y ρ')) = F c (.cons x ρ'))
    (hL : ∀ {Γ' : List TyA} {A B : TyA} (v : Var Γ' (.sum A B)) l r ρ' x,
      ρ'.get v = .inl x → F (.caseSum (.var v) l r) ρ' = F l (.cons x ρ'))
    (hRi : ∀ {Γ' : List TyA} {A B : TyA} (v : Var Γ' (.sum A B)) l r ρ' y,
      ρ'.get v = .inr y → F (.caseSum (.var v) l r) ρ' = F r (.cons y ρ'))
    (st : σ.denote) (t : KeyIndQuery S)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14} :
    F (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((kC S).qenc t) .nil)) =
      kiDispatchRHS F st t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 := by
  unfold dispatchKeyIndQ; dsimp only [ReductionDsl.Expr.v0, ReductionDsl.Expr.v1]
  cases t <;> repeat first | rw [hL _ _ _ _ _ rfl] | rw [hRi _ _ _ _ _ rfl] | rw [hR]

theorem kiTSupp_dispatchKeyIndQ {S : Setup} {w : ℕ} (hw : 0 < w)
    {σ R : TyA} (st : σ.denote) (t : KeyIndQuery S)
    (a1 a2 : KA S σ R (Fi S.N_id))
    (a3 : KA S σ R (.prod (Fi S.N_id) (Fi S.N_recv)))
    (a4 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_recv) (Fi S.N_opk))))
    (a5 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_send_opk) bundleT)))
    (a6 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_send_no_opk) bundleT)))
    (a7 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_recv) (.prod (Fi S.N_opk) hdrT))))
    (a8 : KA S σ R (.prod (Fi S.N_id) (.prod (Fi S.N_recv) (.prod (Fi S.N_no_opk) hdrT))))
    (a9 : KA S σ R (sidT S)) (a10 : KA S σ R (PB 192)) (a11 : KA S σ R .unit)
    (a12 : KA S σ R (sidT S)) (a13 : KA S σ R (PB 32))
    (a14 : KA S σ R (.prod (Fi S.N_id) (Fi S.N_recv))) :
    kiTSupp w hw (dispatchKeyIndQ S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
      (.cons st (.cons ((kC S).qenc t) .nil)) =
      kiDispatchRHS (fun c ρ => kiTSupp w hw c ρ) st t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 :=
  dispatchKeyIndQ_eval (fun c ρ => kiTSupp w hw c ρ)
    (fun c _ _ _ => by
      unfold kiTSupp
      rw [show kiTComp w hw (compRename wkRen1 c) = compRename wkRen1 (kiTComp w hw c) by
        change reSampC _ (kiTruncX (compRename wkRen1 c)) = compRename wkRen1 (reSampC _ (kiTruncX c))
        rw [kiTruncX_compRename, reSampC_compRename]]
      exact congrArg (gsupp _ _) (wireEval_rename _ wkRen1 _ _ fun v => by cases v <;> rfl))
    (fun _ _ _ _ _ hx => by simp only [kiTSupp, kiTComp, reSampC, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, wireEval, ReductionDsl.Expr.eval, hx])
    (fun _ _ _ _ _ hy => by simp only [kiTSupp, kiTComp, reSampC, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, wireEval, ReductionDsl.Expr.eval, hy])
    st t

/-! ## §2. `DX`/`GS` Combinators, Wire-Length `BShpOK` Extractors, & Payload `exprWork` -/

noncomputable abbrev DX (w : ℕ) {Γ t} (c : AC Γ t) (ρ : Env Γ) : ℕ := dynX kiRawAns (kiRawSiteD w) c ρ
abbrev GS {Γ t} (c : AC Γ t) (ρ : Env Γ) : Set t.denote := gsupp pqAuthSigAndDdhIface kiRawAns (wireEval c ρ)

theorem dx_bind_le {w Γ t u B₁ B₂} {c : AC Γ t} {k : AC (t :: Γ) u} {ρ : Env Γ}
    (h1 : DX w c ρ ≤ B₁) (h2 : ∀ a ∈ GS c ρ, DX w k (.cons a ρ) ≤ B₂) :
    DX w (.bind c k) ρ ≤ B₁ + B₂ :=
  Nat.add_le_add h1 (csSup_le' fun _ ⟨a, ha, hEq⟩ => hEq ▸ h2 a ha)

theorem dx_rename {w Γ Δ t} (c : AC Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {a} (v : Var Γ a), ρ'.get (ξ v) = ρ.get v) : DX w (compRename ξ c) ρ' = DX w c ρ :=
  dynX_rename kiRawAns (kiRawSiteD w) c ξ ρ ρ' hρ

theorem dx_gs_runAt2 {w Γ a b t B} {P : t.denote → Prop}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b) (c : KiComp [a, b] t) (ρ : Env Γ)
    (hc : DX w (kiTruncX c) (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil)) ≤ B ∧
      ∀ y ∈ GS (kiTruncX c) (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil)), P y) :
    DX w (kiTruncX (runAt2 e1 e2 c)) ρ ≤
      exprWork (pqEMF w).opX e2 ρ + exprWork (pqEMF w).opX e1 ρ + B ∧
    ∀ y ∈ GS (kiTruncX (runAt2 e1 e2 c)) ρ, P y := by
  have hEq : kiTruncX (runAt2 e1 e2 c) =
      .bind (.ret e2) (.bind (.ret (exprRename .succ e1)) (compRename ren2 (kiTruncX c))) :=
    congrArg (fun d => ReductionDsl.Comp.bind (.ret e2) (.bind (.ret (exprRename .succ e1)) d)) (kiTruncX_compRename ren2 c)
  have hRen : ∀ {u} (v : Var [a, b] u),
      (ReductionDsl.Env.cons (e1.eval ρ) (ReductionDsl.Env.cons (e2.eval ρ) ρ)).get (ren2 v) =
      (ReductionDsl.Env.cons (e1.eval ρ) (ReductionDsl.Env.cons (e2.eval ρ) .nil)).get v := fun
    | .zero | .succ .zero => rfl | .succ (.succ v) => nomatch v
  rw [hEq]; refine ⟨?_, fun y hy => ?_⟩
  · refine (dx_bind_le (B₁ := exprWork (pqEMF w).opX e2 ρ) (B₂ := exprWork (pqEMF w).opX e1 ρ + B)
      le_rfl fun _ hx2 => ?_).trans (by omega)
    rw [mem_gsupp_pure hx2]
    exact dx_bind_le (B₁ := exprWork (pqEMF w).opX e1 ρ) (B₂ := B)
      (exprWork_rename (pqEMF w).opX e1 .succ ρ _ fun _ => rfl).le fun _ hx1 => by
        rw [mem_gsupp_pure hx1, exprRename_eval e1 .succ ρ _ fun _ => rfl, dx_rename _ ren2 _ _ hRen]; exact hc.1
  · obtain ⟨_, hx2, hy⟩ := mem_gsupp_bind hy; rw [mem_gsupp_pure hx2] at hy
    obtain ⟨_, hx1, hy⟩ := mem_gsupp_bind hy
    rw [mem_gsupp_pure hx1, exprRename_eval e1 .succ ρ _ fun _ => rfl] at hy
    exact hc.2 y (by rwa [wireEval_rename _ ren2 _ _ hRen] at hy)

theorem dx_gs_ite_guard {w Γ t B_g B_t B_f} {P : t.denote → Prop}
    {cond : Expr pqAtomicOps Γ .bool} {ct cf : AC Γ t} {ρ : Env Γ}
    (hg : exprWork (pqEMF w).opX cond ρ ≤ B_g)
    (ht : cond.eval ρ = true → DX w ct ρ ≤ B_t ∧ ∀ y ∈ GS ct ρ, P y)
    (hf : cond.eval ρ = false → DX w cf ρ ≤ B_f ∧ ∀ y ∈ GS cf ρ, P y) :
    DX w (.ite cond ct cf) ρ ≤ B_g + max B_t B_f ∧ ∀ y ∈ GS (.ite cond ct cf) ρ, P y := by
  change exprWork (pqEMF w).opX cond ρ + (if cond.eval ρ then DX w ct ρ else DX w cf ρ) ≤ _ ∧
    ∀ y ∈ gsupp _ _ (if cond.eval ρ then wireEval ct ρ else wireEval cf ρ), P y
  cases hc : cond.eval ρ
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.add_le_add hg ((hf hc).1.trans (Nat.le_max_right _ _)), (hf hc).2⟩
  · simp only [↓reduceIte]; exact ⟨Nat.add_le_add hg ((ht hc).1.trans (Nat.le_max_left _ _)), (ht hc).2⟩

theorem encR {α : Type} [BitCodec α] {n : ℕ} (xs : List Bool) (a : α)
    (h : (xs ++ MainSecurity.BitCodec.encode a).length ≤ n) : (MainSecurity.BitCodec.encode a).length ≤ n :=
  (Nat.le_add_left _ _).trans (List.length_append ▸ h)

theorem encQ_bytes_le {n : ℕ} (hn : n ≤ ramWireMax) {bs : Bytes}
    (hb : (MainSecurity.BitCodec.encode bs).length ≤ n) : bs.length ≤ 116508 := by
  rw [bytes_encode_length] at hb; change n ≤ 2 ^ 20 at hn; omega

private theorem encB {n : ℕ} (hn : n ≤ ramWireMax) {k : ℕ+} (bs : Bytes)
    (h : (MainSecurity.BitCodec.encode bs).length ≤ n) :
    BShpOK 0 (embedTy (_root_.SignalPqxdh.LegacyCosted.B k)) ⟨116508, 0⟩ bs :=
  mkBshpB (k := k) (encQ_bytes_le hn h)

theorem bu_rawShp {n : ℕ} (hn : n ≤ ramWireMax) {u i : ℕ} {bu : PreKeyBundleInput}
    (hb : (MainSecurity.BitCodec.encode bu).length ≤ n) :
    BShpOK 0 (embedTy initQTy) initQRawShp (u, (i, bundleV bu)) := by
  rcases bu with ⟨ik, _, spk, sSig, opk?, _, pqspk, pSig⟩
  have hL : (MainSecurity.BitCodec.encode ik ++ MainSecurity.BitCodec.encode _ ++ MainSecurity.BitCodec.encode spk ++ MainSecurity.BitCodec.encode sSig ++
    MainSecurity.BitCodec.encode opk? ++ MainSecurity.BitCodec.encode _ ++ MainSecurity.BitCodec.encode pqspk ++ MainSecurity.BitCodec.encode pSig).length ≤ n := hb
  simp only [List.length_append] at hL; dsimp only [bundleV]
  refine ⟨trivial, trivial, encB hn ik (by omega), trivial, encB hn spk (by omega), encB hn sSig (by omega), ?_,
    trivial, encB hn pqspk (by omega), encB hn pSig (by omega)⟩
  rcases opk? with _ | ⟨oid, opk⟩
  · exact fun _ h => nomatch h
  · rintro _ ⟨rfl⟩
    have hO : (true :: (MainSecurity.BitCodec.encode oid ++ MainSecurity.BitCodec.encode opk)).length ≤ n :=
      show (MainSecurity.BitCodec.encode (some (oid, opk))).length ≤ n by omega
    simp only [List.length_cons, List.length_append] at hO; exact ⟨trivial, encB hn opk (by omega)⟩

theorem hd_rawShp {n : ℕ} (hn : n ≤ ramWireMax) {k j o : ℕ} {hd : HandshakeHdr}
    (hh : (MainSecurity.BitCodec.encode hd).length ≤ n) :
    BShpOK 0 (embedTy accQTy) accQRawShp (k, (j, (o, hdrV hd))) := by
  rcases hd with ⟨ik, ek, _, _, _, ct⟩
  have hL : (MainSecurity.BitCodec.encode ik ++ MainSecurity.BitCodec.encode ek ++ MainSecurity.BitCodec.encode _ ++ MainSecurity.BitCodec.encode _ ++
    MainSecurity.BitCodec.encode _ ++ MainSecurity.BitCodec.encode ct).length ≤ n := hh
  simp only [List.length_append] at hL; dsimp only [hdrV]
  exact ⟨trivial, trivial, trivial, encB hn ik (by omega), encB hn ek (by omega), trivial,
    fun _ _ => trivial, trivial, encB hn ct (by omega)⟩

abbrev ew (w : ℕ) {Γ t} := exprWork (pqEMF w).opX (Γ := Γ) (t := t)

section EwPay
variable {w : ℕ} {Γ : List TyA}

private theorem finW {N} (hw : 64 ≤ w) (hN : N ≤ 2 ^ 32) (x : Fin N) :
    (pqEMF w).opX (.finVal N) x ≤ 10_000 := pqEMF_opX_finVal_le_10k hw hN x

theorem ew_finVal_v0 {N} (hw : 64 ≤ w) (hN : N ≤ 2 ^ 32) (x : Fin N) (ρ : Env Γ) :
    ew w (ReductionDsl.Expr.op (ReductionDsl.AtomicPureOp.finVal N) .v0) (.cons x ρ) ≤ 100_000 :=
  (Nat.zero_add _).le.trans ((finW hw hN x).trans (by decide))

theorem ew_finPair_v0 {N1 N2} (hw : 64 ≤ w) (h1 : N1 ≤ 2 ^ 32) (h2 : N2 ≤ 2 ^ 32)
    (x : Fin N1 × Fin N2) (ρ : Env Γ) : ew w (finPairToNatE N1 N2 .v0) (.cons x ρ) ≤ 100_000 := by
  have := finW hw h1 x.1; have := finW hw h2 x.2
  simp only [finPairToNatE, ew, exprWork, ReductionDsl.Expr.v0, ReductionDsl.Expr.eval, ReductionDsl.Env.get]; omega

theorem ew_finTriple_v0 {N1 N2 N3} (hw : 64 ≤ w) (h1 : N1 ≤ 2 ^ 32) (h2 : N2 ≤ 2 ^ 32) (h3 : N3 ≤ 2 ^ 32)
    (x : Fin N1 × Fin N2 × Fin N3) (ρ : Env Γ) : ew w (finTripleToNatE N1 N2 N3 .v0) (.cons x ρ) ≤ 100_000 := by
  have := finW hw h1 x.1; have := finW hw h2 x.2.1; have := finW hw h3 x.2.2
  simp only [finTripleToNatE, ew, exprWork, ReductionDsl.Expr.v0, ReductionDsl.Expr.eval, ReductionDsl.Env.get]; omega

theorem ew_initPay_v0 {S : Setup} {Ns} (hw : 64 ≤ w) (h1 : S.N_id ≤ 2 ^ 32) (h2 : Ns ≤ 2 ^ 32)
    (x : Fin S.N_id × Fin Ns × (bundleT (ℓ := 0) (Pt := Empty)).denote) (ρ : Env Γ) :
    ew w (initPayToNatE Ns S .v0) (.cons x ρ) ≤ 100_000 := by
  have := finW hw h1 x.1; have := finW hw h2 x.2.1
  simp only [initPayToNatE, ew, exprWork, ReductionDsl.Expr.v0, ReductionDsl.Expr.eval, ReductionDsl.Env.get]; omega

theorem ew_accPay_v0 {S : Setup} {No} (hw : 64 ≤ w) (h1 : S.N_id ≤ 2 ^ 32) (h2 : S.N_recv ≤ 2 ^ 32) (h3 : No ≤ 2 ^ 32)
    (x : Fin S.N_id × Fin S.N_recv × Fin No × (hdrT (ℓ := 0) (Pt := Empty)).denote) (ρ : Env Γ) :
    ew w (accPayToNatE No S .v0) (.cons x ρ) ≤ 100_000 := by
  have := finW hw h1 x.1; have := finW hw h2 x.2.1; have := finW hw h3 x.2.2.1
  simp only [accPayToNatE, ew, exprWork, ReductionDsl.Expr.v0, ReductionDsl.Expr.eval, ReductionDsl.Env.get]; omega

theorem ew_finSid_v0 {S : Setup} (hw : 64 ≤ w) (hFit : SetupFits32 S)
    (x : (sidT (ℓ := 0) (Pt := Empty) S).denote) (ρ : Env Γ) :
    ew w (finSidToNatExpr S .v0) (.cons x ρ) ≤ 100_000 := by
  obtain ⟨hId, hRecv, hOpk, hNoOpk, hSendOpk, hSendNoOpk⟩ := hFit
  rcases x with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp only [finSidToNatExpr, ew, exprWork, Sum.elim_inl, Sum.elim_inr, ReductionDsl.Expr.eval, ReductionDsl.Env.get, ReductionDsl.Expr.v0]
  · have := finW hw hId a; have := finW hw hSendOpk b; omega
  · have := finW hw hId a; have := finW hw hSendNoOpk b; omega
  · have := finW hw hId a; have := finW hw hRecv b; have := finW hw hOpk c; omega
  · have := finW hw hId a; have := finW hw hRecv b; have := finW hw hNoOpk c; omega
end EwPay

theorem redOps_canonKiT {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : TyA} (w : ℕ) (hw : 0 < w)
    (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out) (h : redOpsB pqMFOpB R = true) :
    Compile.CodeSizeDepth.RedOps (fun o => pqMFOpB o = true)
      (reSampR (pqBaseSampFn w hw) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))) :=
  redOps_of_redOpsB _ _ ((redOpsB_reSampR _ _ _).trans ((redOpsB_canonKiTruncR tightWidths _).trans
    ((redOpsB_pqSigDdhToAuthR _).trans ((redOpsB_pqMFOpB_clampIn1 R).trans h))))

/-! ## §3. Unified `init` Certificates (`canonKiTSigR.init` & `canonKiTGdhR.init`) -/

attribute [local irreducible] Compile.Interface.gsupp

private abbrev poly5M : FuelPoly := ⟨5_000_000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private theorem evalExprDXG_const_ok {w : ℕ} (hw64 : 64 ≤ w) {Γ₀ Γ t} {sh₀ : EnvBShp Γ₀}
    {out : BShp t} {e₀ : Expr pqAtomicOps Γ₀ t} {e : Expr pqAtomicOps Γ t}
    (ξ : ∀ {a}, Var Γ₀ a → Var Γ a) (hRen : exprRename ξ e₀ = e) (hCaps : exprLoopCaps e₀ = [])
    (hCert : (evalExprDXG kiOpH [] sh₀ e₀).any
      (fun r => r.2.2.isEmpty && Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BShp.le t r.2.1 out && polyLe r.1 poly5M) = true)
    (ρ₀ : Env Γ₀) (hρ₀ : EnvBShpOK 0 sh₀ ρ₀) (ρ : Env Γ) (hρ : ∀ {a} (v : Var Γ₀ a), ρ.get (ξ v) = ρ₀.get v) :
    ew w e ρ ≤ 5_000_000 ∧ BShpOK 0 t out (e.eval ρ) := by
  cases hr : evalExprDXG kiOpH [] sh₀ e₀ with
  | none => simp [hr] at hCert
  | some r =>
    simp only [hr, Option.any_some, Bool.and_eq_true] at hCert
    have hs := (evalExprDXG_sound (F := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) (M := 0) (L := 0) (pqEMF w).opX
      kiOpH (kiOpH_ok _ 0 0 hw64) e₀ [] sh₀ r hr [] (by rw [List.append_nil, hCaps]; trivial)).2 ρ₀ hρ₀
    rw [← hRen, ew, exprWork_rename _ _ ξ ρ₀ ρ hρ, exprRename_eval _ ξ ρ₀ ρ hρ]
    exact ⟨hs.1.trans (polyLe_eval hCert.2 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ 0 0),
      Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound.BShp.le_ok 0 t r.2.1 out _ hCert.1.2 hs.2⟩

private theorem emptyFgShadow_ok {w : ℕ} (hw64 : 64 ≤ w) {Γ} (ρ : Env Γ) :
    ew w (emptyFgShadowE (Γ := Γ)) ρ ≤ 5_000_000 ∧
    BShpOK 0 _ shAuxShp ((emptyFgShadowE (Γ := Γ)).eval ρ) :=
  evalExprDXG_const_ok hw64 (sh₀ := .nil) (out := shAuxShp) (e₀ := emptyFgShadowE (Γ := []))
    (fun v => nomatch v) rfl rfl (by decide +kernel) .nil trivial ρ (fun v => nomatch v)

private theorem emptySimE_ok {w : ℕ} (hw64 : 64 ≤ w) {Γ : List PT} (bv : Bool) (ρ : Env (embedCtx Γ)) :
    ew w (mapExpr (emptySimE (Γ := .bool :: Γ) (.var .zero))) (.cons bv ρ) ≤ 5_000_000 ∧
    BShpOK 0 (embedTy simTy) simShp ((mapExpr (emptySimE (Γ := .bool :: Γ) (.var .zero))).eval (.cons bv ρ)) :=
  evalExprDXG_const_ok hw64 (sh₀ := .cons () .nil) (out := simShp)
    (e₀ := mapExpr (emptySimE (Γ := [.bool]) (.var .zero)))
    (fun | .zero => .zero) rfl rfl (by decide +kernel) (.cons bv .nil) ⟨trivial, trivial⟩
    (.cons bv ρ) (fun | .zero => rfl)

private theorem dx_sig1KeyKindBaseInit {w : ℕ} (hw64 : 64 ≤ w) (S : Setup) (b : QueryBudget)
    (pk : Bytes) (hpk : pk.length ≤ 32) :
    DX w (kiTruncX (mapComp tlSigDdhKeyInd (sig1KeyKindBaseInit S b))) (.cons pk .nil) ≤ 6_000_000 ∧
    ∀ v ∈ GS (kiTruncX (mapComp tlSigDdhKeyInd (sig1KeyKindBaseInit S b))) (.cons pk .nil),
      BShpOK 0 (embedTy sig1KeyActiveStTy) sig1Shp v.2 := by
  unfold sig1KeyKindBaseInit bindV
  dsimp only [kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, mapComp,
    SignalPqxdh.AtomicLift.mapSampCast, s1Prim, liftBase, sIndex, sBool]
  have hB : ∀ (k : ℕ) (bv : Bool),
      let e := mapExpr (Γ := [.bool, .nat, B32]) (.pair .unit (.pair .none
        (s1Mk (emptySimE (.var .zero))
          (if activeIdCount S b.q_on = 0 then .nat (keyIndSentinel S b) else .var (.succ .zero))
          (.var (.succ (.succ .zero))) (.nat (activeSigBudget S b)) .none)))
      DX w (.ret e) (.cons bv (.cons k (.cons pk .nil))) ≤ 5_000_000 ∧
      BShpOK 0 (embedTy sig1KeyActiveStTy) sig1Shp (e.eval (.cons bv (.cons k (.cons pk .nil)))).2 := fun k bv => by
    obtain ⟨hwE, hbE⟩ := emptySimE_ok hw64 (Γ := [.nat, B32]) bv (.cons k (.cons pk .nil))
    split_ifs <;> exact ⟨by
        change exprWork (pqEMF w).opX _ _ ≤ 5_000_000; dsimp only [ew] at hwE; dsimp only [mapExpr, exprWork, s1Mk]; omega,
      ⟨fun _ => nofun, hbE, trivial, mkBshpB hpk, trivial, fun _ => nofun⟩⟩
  refine ⟨?_, fun v hv => by
      obtain ⟨k, _, hv⟩ := mem_gsupp_bind hv; obtain ⟨bv, _, hv⟩ := mem_gsupp_bind hv
      rw [mem_gsupp_pure hv]; exact (hB k bv).2⟩
  refine le_trans ?_ (by decide : 6 + (6 + 5_000_000) ≤ 6_000_000)
  exact dx_bind_le (B₁ := 6) (B₂ := 6 + 5_000_000) (show 0 + 6 ≤ 6 from le_rfl) fun k _ =>
    dx_bind_le (B₁ := 6) (B₂ := 5_000_000) (show 0 + 6 ≤ 6 from le_rfl) fun bv _ => (hB k bv).1

private abbrev gdhTr {Γ' : List PT} {α : PT} (c : Comp pqxdhOps pqGapDhIface Γ' α) : AC (embedCtx Γ') (embedTy α) :=
  kiTruncX (mapComp tlSigDdhKeyInd (liftGdhComp c))

private abbrev PaOK (w : ℕ) {Γ' : List PT} (c : Comp pqxdhOps pqGapDhIface Γ' paramsTy)
    (ρ : Env (embedCtx Γ')) (B : ℕ) : Prop :=
  DX w (gdhTr c) ρ ≤ B ∧ ∀ y ∈ GS (gdhTr c) ρ, BShpOK 0 (embedTy paramsTy) paShp y

private theorem dx_sIndex_bind {w : ℕ} {Γ' : List PT} {t : PT} {N B : ℕ}
    {k : Comp pqxdhOps pqGapDhIface (.nat :: Γ') t} {ρ' : Env (embedCtx Γ')}
    (hk : ∀ x, DX w (gdhTr k) (.cons x ρ') ≤ B) :
    DX w (gdhTr (.bind (gPrim (sIndex N)) k)) ρ' ≤ 6 + B :=
  dx_bind_le (show 0 + 6 ≤ 6 from le_rfl) fun x _ => hk x

private theorem dx_initParams1KeyKindC {w : ℕ} (S : Setup) (b : QueryBudget)
    (uv : Bytes × Bytes) (huv : uv.1.length ≤ 32 ∧ uv.2.length ≤ 32) :
    let D0 : List PT := [.prod B32 B32, .prod B32 B32]
    PaOK w (initParams1KeyKindC S b (Γ₁ := D0) (Δ := D0) .zero) (.cons uv (.cons uv .nil)) 1000 := by
  intro D0
  let ρ0 : Env (embedCtx D0) := .cons uv (.cons uv .nil)
  let P (c : ∀ {Δ'} [Ext D0 Δ'], Comp pqxdhOps pqGapDhIface Δ' paramsTy) (B : ℕ) : Prop :=
    ∀ {Δ'} [Ext D0 Δ'] (ρ' : Env (embedCtx Δ')),
      ρ'.get (embedVar (SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk (Γ := D0) .zero)) = uv → PaOK w c ρ' B
  have hBern : ∀ {Γ'} (w1 w2 : ℕ) (ρ' : Env (embedCtx Γ')), DX w (gdhTr (bernoulliRatioGdhC w1 w2)) ρ' ≤ 100 :=
    fun _ _ _ => by
      unfold bernoulliRatioGdhC bindV
      split_ifs <;> try exact Nat.zero_le _
      all_goals
        refine (dx_sIndex_bind fun _ => dx_sIndex_bind fun _ => dx_sIndex_bind (B := 0) fun _ => ?_).trans (by decide)
        simp only [DX, gdhTr, kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, mapComp, liftGdhComp,
          dynX, kiRawSiteD, v, mapExpr, exprWork, Nat.add_zero, le_rfl]
  have hCh : ∀ w1 w2 c1 c2 {B B'}, B + 100 ≤ B' → P c1 B → P c2 B →
      P (fun {_} [_] => chooseArm2C (Γ₁ := D0) w1 w2 c1 c2) B' := fun w1 w2 c1 c2 B B' hB h1 h2 Δ' _ ρ' huv' => by
    unfold chooseArm2C bindV
    split_ifs
    · exact ⟨(h2 ρ' huv').1.trans (by omega), (h2 ρ' huv').2⟩
    · exact ⟨(h1 ρ' huv').1.trans (by omega), (h1 ρ' huv').2⟩
    · refine ⟨(dx_bind_le (B₁ := 100) (B₂ := B) (hBern w1 w2 ρ') fun bv _ => by
          cases bv <;> [exact (Nat.zero_add _).le.trans (h2 (Δ' := .bool :: Δ') (.cons false ρ') huv').1;
                        exact (Nat.zero_add _).le.trans (h1 (Δ' := .bool :: Δ') (.cons true ρ') huv').1]).trans (by omega),
        fun y hy => by
          obtain ⟨bv, _, hy⟩ := mem_gsupp_bind hy
          cases bv <;> [exact (h2 (Δ' := .bool :: Δ') (.cons false ρ') huv').2 y hy;
                        exact (h1 (Δ' := .bool :: Δ') (.cons true ρ') huv').2 y hy]⟩
  have hPa : ∀ {a b c : Bytes}, a.length ≤ 32 → b.length ≤ 32 → c.length ≤ 32 →
      ∀ {x4 x5 x6 x7 x8 x9 x10 x11}, BShpOK 0 (embedTy paramsTy) paShp (a, b, c, x4, x5, x6, x7, x8, x9, x10, x11) :=
    fun ha hb hc => ⟨mkBshpB ha, mkBshpB hb, mkBshpB hc, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hRet : ∀ {Δ' B'} (e : Expr pqxdhOps Δ' paramsTy) (ρ' : Env (embedCtx Δ')),
      ew w (mapExpr e) ρ' = 0 → BShpOK 0 (embedTy paramsTy) paShp ((mapExpr e).eval ρ') → PaOK w (.ret e) ρ' B' :=
    fun _ _ hw0 hb0 => ⟨hw0.le.trans (Nat.zero_le _), fun _ hy => mem_gsupp_pure hy ▸ hb0⟩
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte]
    exact hRet (Δ' := D0) _ ρ0 (by simp only [ew, paMk, v, mapExpr, exprWork]) (hPa huv.1 huv.2 huv.1)
  · simp only [h0, ↓reduceIte]
    refine hCh _ _ _ _ (B := 200) (B' := 1000) (by decide) ?_ ?_ ρ0 rfl <;>
      (refine hCh _ _ _ _ (B := 20) (B' := 200) (by decide) ?_ ?_) <;>
      (intro Δ' _ ρ' huv'; split_ifs
       · exact hRet _ ρ' (by simp only [ew, paMk, v, mapExpr, exprWork]) (by
           dsimp only [paMk, v, mapExpr, ReductionDsl.Expr.eval]; rw [huv']; exact hPa (by omega) (by omega) (by omega))
       · exact ⟨(dx_sIndex_bind fun _ => dx_sIndex_bind (B := 0) fun _ => by
             change ew w _ _ ≤ 0; simp only [ew, paMk, v, mapExpr, exprWork]; exact le_rfl).trans (by decide),
           fun y hy => by
             obtain ⟨k1, _, hy⟩ := mem_gsupp_bind hy; obtain ⟨k2, _, hy⟩ := mem_gsupp_bind hy
             have h2 : (ReductionDsl.Env.cons k2 (ReductionDsl.Env.cons k1 ρ')).get
                 (embedVar (SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk (Γ := D0) (Δ := .nat :: .nat :: Δ') .zero)) = uv := huv'
             rw [mem_gsupp_pure hy]; dsimp only [paMk, v, mapExpr, ReductionDsl.Expr.eval]; rw [h2]
             exact hPa (by omega) (by omega) (by omega)⟩)

private theorem dx_gdh1KeyKindBaseInit {w : ℕ} (hw64 : 64 ≤ w) (S : Setup) (b : QueryBudget)
    (uv : Bytes × Bytes) (huv : uv.1.length ≤ 32 ∧ uv.2.length ≤ 32) :
    DX w (kiTruncX (mapComp tlSigDdhKeyInd (gdh1KeyKindBaseInit S b))) (.cons uv .nil) ≤ 6_000_000 ∧
    ∀ v ∈ GS (kiTruncX (mapComp tlSigDdhKeyInd (gdh1KeyKindBaseInit S b))) (.cons uv .nil),
      BShpOK 0 (embedTy gdh1KeyActiveStateTy) gdh1Shp v.2 := by
  unfold gdh1KeyKindBaseInit letV bindV
  let D0 : List PT := [.prod B32 B32, .prod B32 B32]
  have hP := dx_initParams1KeyKindC (w := w) S b uv huv
  refine ⟨?_, fun v hv => ?_⟩
  · refine (dx_bind_le (B₁ := 0) (B₂ := 5_002_000)
      (by change ew w _ _ ≤ 0; dsimp only [ew, mapExpr, v, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk, exprWork]; exact le_rfl) fun _ huv' => ?_).trans (by decide)
    dsimp only [kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, mapComp, mapExpr,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk] at huv'
    rw [mem_gsupp_pure huv']
    refine (dx_bind_le (B₁ := 1000) (B₂ := 5_000_100) hP.1 fun pa _ => ?_).trans (by decide)
    refine (dx_bind_le (B₁ := 6) (B₂ := 5_000_000)
      (by change ew w _ _ + 6 ≤ 6; dsimp only [ew, mapExpr, exprWork]; exact le_rfl) fun bv _ => ?_).trans (by decide)
    have hE := (emptySimE_ok hw64 (Γ := paramsTy :: D0) bv (.cons pa (.cons uv (.cons uv .nil)))).1
    change ew w (mapExpr _) _ ≤ 5_000_000
    dsimp only [ew, mapExpr, exprWork, v, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk] at hE ⊢
    omega
  · obtain ⟨_, huv', hv⟩ := mem_gsupp_bind hv
    dsimp only [kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, mapComp, mapExpr,
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.wk] at huv'
    rw [mem_gsupp_pure huv'] at hv
    obtain ⟨pa, hpa, hv⟩ := mem_gsupp_bind hv
    obtain ⟨bv, _, hv⟩ := mem_gsupp_bind hv
    rw [mem_gsupp_pure hv]
    exact ⟨⟨⟨hP.2 pa hpa, (emptySimE_ok hw64 (Γ := paramsTy :: D0) bv (.cons pa (.cons uv (.cons uv .nil)))).2⟩,
      trivial⟩, ⟨fun _ => nofun, trivial⟩⟩

section ClampInit
variable {rIn stTy : TyA} {w : ℕ} (hw0 : 0 < w)
  (cBase : KiComp [rIn] (.prod .unit stTy)) (x xC : rIn.denote)
  (hxC : (clampFixedE rIn (.var .zero)).eval (.cons x .nil) = xC)
  (cInit : KiComp [rIn] (.prod .unit (.prod stTy fgShadowAtomicTy)))
  (hEqI : kiTruncX (clampPhase1 cInit) =
    .bind (.ret (clampFixedE rIn (.var .zero)))
      (kiTruncX (compRename renClamp1 (.bind cBase (.ret (.pair (.fst (.var .zero))
        (.pair (.snd (.var .zero)) emptyFgShadowE)))))))
include hxC hEqI

private theorem dx_clampInit_short {stShp : BShp stTy}
    {v : Unit × (stTy.denote × fgShadowAtomicTy.denote)}
    (hv : v ∈ gsupp (kiSdJ w hw0) kiAns
      (wireEval (reSampC (pqBaseSampFn w hw0) (kiTruncX (clampPhase1 cInit))) (.cons x .nil)))
    (hB : ∀ u ∈ GS (kiTruncX cBase) (.cons xC .nil), BShpOK 0 stTy stShp u.2) :
    BShpOK 0 (.prod stTy _) (stShp, shAuxShp) v.2 := by
  have hv' : v ∈ GS (kiTruncX (clampPhase1 cInit)) (.cons x .nil) :=
    (Set.ext_iff.mp (gsupp_kiTComp_eq_raw hw0 (clampPhase1 cInit) (.cons x .nil)) v).mp hv
  rw [hEqI] at hv'; obtain ⟨_, hxc, hv'⟩ := mem_gsupp_bind hv'
  rw [mem_gsupp_pure hxc, hxC, kiTruncX_compRename,
    wireEval_rename _ renClamp1 (.cons xC .nil) _ (fun | .zero => rfl)] at hv'
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind hv'; rw [mem_gsupp_pure hv']
  exact ⟨hB u hu, (emptyFgShadow_ok (w := 64) le_rfl _).2⟩

private theorem dx_clampInit_exactX (hw64 : 64 ≤ w)
    (hOps : Compile.CodeSizeDepth.CompOps (fun o => pqMFOpB o = true)
      (reSampC (pqBaseSampFn w hw0) (kiTruncX (clampPhase1 cInit))))
    (hCl : DX w (.ret (clampFixedE rIn (.var .zero))) (.cons x .nil) ≤ 16_000_000)
    (hB : DX w (kiTruncX cBase) (.cons xC .nil) ≤ 6_000_000) :
    exactX (I := kiSdJ w hw0) kiRawAns (pqEMF w) (kiGdhEC w hw0)
      (reSampC (pqBaseSampFn w hw0) (kiTruncX (clampPhase1 cInit))) (.cons x .nil) ≤ 1_000_000_000 := by
  refine (kiT_exactX_le_rawDynX hw0 _ hOps (.cons x .nil)).trans ?_; rw [hEqI]
  refine (dx_bind_le (B₁ := 16_000_000) (B₂ := 12_000_000) hCl fun _ hxc => ?_).trans (by decide)
  rw [mem_gsupp_pure hxc, hxC, kiTruncX_compRename, dx_rename _ renClamp1 (.cons xC .nil) _ (fun | .zero => rfl)]
  exact (dx_bind_le (B₁ := 6_000_000) (B₂ := 5_000_000) hB fun u _ => by
    change exprWork (pqEMF w).opX _ _ ≤ 5_000_000
    have hE := (emptyFgShadow_ok hw64 (.cons u (.cons xC .nil))).1; dsimp only [ew] at hE; dsimp only [exprWork]; omega).trans (by decide)
end ClampInit

private theorem takeK32_le {w : ℕ} {bs : Bytes} (h : bs.length ≤ 200_000) :
    (pqEMF w).opX (.pbytesTakeK 32 32) bs ≤ 8_000_000 := by rw [pqEMF_opX_pbytesTakeK]; omega

theorem canonKiTSig_init_short_any (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (pk : Bytes) {v : Unit × sig1KeyActiveKindStTy.denote}
    (hv : v ∈ gsupp (kiSdJ w hw) kiAns (wireEval (canonKiTSigR S b w hw).init (.cons pk .nil))) :
    SigStateShort v.2 :=
  dx_clampInit_short (rIn := PB 32) (stShp := sig1Shp) hw
    (mapComp tlSigDdhKeyInd (sig1KeyKindBaseInit S b)) pk (pk.take 32) rfl (sig1KeyKindInitC S b) rfl hv
    (dx_sig1KeyKindBaseInit (w := 64) le_rfl S b _ (List.length_take_le 32 pk)).2

theorem canonKiTSig_init_exactX_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (pk : Bytes) (hpk : pk.length ≤ 200_000) :
    let hw0 : 0 < w := by omega
    exactX (I := kiSdJ w hw0) kiRawAns (pqEMF w) (kiGdhEC w hw0)
      (canonKiTSigR S b w hw0).init (.cons pk .nil) ≤ 1_000_000_000 :=
  dx_clampInit_exactX (rIn := PB 32) (by omega)
    (mapComp tlSigDdhKeyInd (sig1KeyKindBaseInit S b)) pk (pk.take 32) rfl (sig1KeyKindInitC S b) rfl hw64
    (redOps_canonKiT w (by omega) _ (sigKH_pqMFOpB S b)).1
    (show 0 + (pqEMF w).opX (.pbytesTakeK 32 32) pk ≤ 16_000_000 from
      (Nat.zero_add _).le.trans ((takeK32_le hpk).trans (by decide)))
    (dx_sig1KeyKindBaseInit hw64 S b _ (List.length_take_le 32 pk)).1

theorem canonKiTGdh_init_short_any (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 0 < w)
    (uv : Bytes × Bytes) {v : Unit × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ gsupp (kiSdJ w hw) kiAns (wireEval (canonKiTGdhR S b w hw).init (.cons uv .nil))) :
    GdhStepStateShort v.2 :=
  dx_clampInit_short (rIn := .prod (PB 32) (PB 32)) (stShp := gdh1Shp) hw
    (mapComp tlSigDdhKeyInd (gdh1KeyKindBaseInit S b)) uv (uv.1.take 32, uv.2.take 32) rfl
    (gdh1KeyKindInitC S b) rfl hv
    (dx_gdh1KeyKindBaseInit (w := 64) le_rfl S b _ ⟨List.length_take_le 32 uv.1, List.length_take_le 32 uv.2⟩).2

theorem canonKiTGdh_init_exactX_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w)
    (uv : Bytes × Bytes) (huv : uv.1.length ≤ 200_000 ∧ uv.2.length ≤ 200_000) :
    let hw0 : 0 < w := by omega
    exactX (I := kiSdJ w hw0) kiRawAns (pqEMF w) (kiGdhEC w hw0)
      (canonKiTGdhR S b w hw0).init (.cons uv .nil) ≤ 1_000_000_000 :=
  dx_clampInit_exactX (rIn := .prod (PB 32) (PB 32)) (by omega)
    (mapComp tlSigDdhKeyInd (gdh1KeyKindBaseInit S b)) uv (uv.1.take 32, uv.2.take 32) rfl
    (gdh1KeyKindInitC S b) rfl hw64 (redOps_canonKiT w (by omega) _ (gdhKH_pqMFOpB S b)).1
    (show (0 + (pqEMF w).opX (.pbytesTakeK 32 32) uv.1) + (0 + (pqEMF w).opX (.pbytesTakeK 32 32) uv.2) ≤ 16_000_000 from
      Nat.add_le_add ((Nat.zero_add _).le.trans (takeK32_le huv.1)) ((Nat.zero_add _).le.trans (takeK32_le huv.2)))
    (dx_gdh1KeyKindBaseInit hw64 S b _ ⟨List.length_take_le 32 uv.1, List.length_take_le 32 uv.2⟩).1

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXCore
