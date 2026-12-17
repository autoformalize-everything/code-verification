/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts2
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts3
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsA
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsA2
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsB
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsC
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsC2
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD2
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn

/-! # V2 `compFitsW`, `NatLN`, & Per-Phase Reachability Closure for `KeyInd.shcr` (`KiV2ShcrFits`) -/

public section

set_option autoImplicit false

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename_eval
  finSidToNatExpr mapComp mapExpr mapSampCast tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindBaseInit
  shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcr1KeyKindHandlePostCH
  shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (accPayToNatE
  emptyRoAvlE initPayToNatE keyIndCoreFuels keyIndSentinel ren2 runAt2 shcrActiveGenSpkLeg
  shcrChDoneLeg shcrCorruptLeg shcrGenOpkLeg shcrInitPrin1KeyLeg shcrKindChDoneC
  shcrKindFinishC shcrLiftLegArmK shcrRegKeyLeg shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg
  shcrRoArmK shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (shcrAccArmPostKH
  shcrInitArmPostKH shcrInitArmPreKH tryPauseHC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (compFitsW_rename exprFitsW_rename
  wireEval_rename)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Form1.BlobLenReach (LeafAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK FuelPoly
  LoopCapTag compLoopCaps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (CapsOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev (NatLN ValLev natLN_of_noNatList
  tyLevCapOk)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscDynX (csSup_image_le_const)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuthLeafOK (compFitsW_canonAuthPrimReSamp_const)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthPTagInRange canonAuthPrimC
  mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (gsupp_reSampC_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts2 (cert_accPost cert_initPost)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrCerts3 (cert_finish cert_genSpk
  cert_resume cert_revSess cert_roArm2 cert_test cert_tryPause)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsA (ok_initPost_lev_false)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsA2 (ok_initPost_lev_true)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsB (capOk_initQ capOk_stRaw
  noFin_initQ noFin_st ok_cd ok_empAvl ok_fin ok_leg1 ok_leg11 ok_leg12 ok_leg13 ok_leg14
  ok_leg2 ok_leg3 ok_leg4 ok_leg9 ok_resume ok_ro)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsC (ok_accPost_lev_false)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsC2 (ok_accPost_lev_true)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD (ok_initPost_meta ok_tp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD2 (ok_accPost_meta)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef (CRes KiAns KiLeg LNLe bShpToLev
  fits_of_kiOkC kiOkC noFinTy valLev_of_bShp vf_of_lev)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE clampFixedE_eval
  clampFixedVal clampPhase1 clampPhase3 needsClamp pqPrimToAuthC_clampPhase3 renClamp1
  renClamp3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (ArmEnv DispatchSteps KiAns0
  KiBundle KiC KiCtx KiE KiFin KiHdr KiPause KiQ KiR KiShcrSt KiSt KiTy L_ki PreOutTy RelArm
  arm_accPost_rel arm_initPost_rel arm_roArmK_rel bShpOK_bytesBot_of_leafLen cXP
  canonX_clampPhase3 canonX_eq_canonAuthPrimC capsOK_2g capsOK_rep_kOn compLoopCaps_canonX
  compLoopCaps_pqPrimToAuthC compQFit_ren dispatchKeyIndQ_elim dynX_canonX_rename
  dynX_eval_runAt2 eW get_wkTop3 init_roAvl_bShpOK init_shcrSt_bShpOK keyIndQ_respLeaf116508
  kiAuthF kiHonPull leg_compLoopCaps mem_gsupp_bind_inv_ki mem_gsupp_pure_ki polyPre
  pqPrimToAuthC_compRename rawDX resp14563 resp64 sSup_zero_img
  shcr1KeyKindHandlePostCH_dispatch_eq shcr1KeyKindHandlePreCH_dispatch_eq
  supportWhere_reSampC_sub_gsupp_hon tryPauseC wireEval_canonX_rename wrapPreInl)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (accArmPost2G bytesBot
  canonX certPairOK certPairOK_sound cert_corrupt cert_genOpk cert_initPrin cert_regKey
  cert_revDh cert_revSpk csAccPost csInitPost csResume csTryPause eraseLoopsC
  erase_accArmPost2G erase_initArmPost2G erase_resume2G erase_roArm2G initArmPost2G
  kiPauseShp kiRTy kiRawAns kiRawHonestAns kiRawTightSiteD kiS0 legCertOK polyFin polyOn
  polyResume polyRo polyTryPause rShpHon rShpRaw resume2G roArm2G stShpHon stShpRaw)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX (kiIn2 kiQArg kiShcrGs
  kiShcrRd kiShcrW)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  RespLeaf gsupp_canonKiPrim_subset gsupp_pqPrimToAuthC kiShcrNBase kiShcrNTop
  pair_bytes_len_le_of_encode shcrKH_clampPhase1_inRange shcrKH_clampPhase3_finish_inRange
  shcrKH_clampPhase3_resume_inRange wireEval_clampPhase1 wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (canonKiShcrHR2_cd_eq
  canonKiShcrHR2_fin_eq canonKiShcrHR2_init_eq canonKiShcrHR2_post_eq canonKiShcrHR2_pre_eq
  canonKiShcrHR2_res_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open MainSecurity (Fits)
open ReductionDsl (Comp Env PB Ty Var bits bundleV hdrV pqAtomicOps pqAtomicSig sidV)
open Set (image)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)
open SignalPqxdh.Costed (pqAuthPrimIface)
open SignalPqxdh.Security.RAM (keyIndGame)
open SignalPqxdh.Security.ReductionDsl.KeyInd (accQTy bindV emptyStE initQTy sBool sIndex
  scMk v)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrFits

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Expr)

export KiV2ShcrOkDef (LNLe lnLe_mono KiAns)

abbrev PostRaw (S : Setup) (v : (ReductionDsl.Ty.prod (KiR S) KiSt).denote) : Prop :=
  LeafAll (RespLeaf 14563) (KiR S) v.1 ∧ BShpOK L_ki KiSt stShpRaw v.2
abbrev PostHon (S : Setup) (v : (ReductionDsl.Ty.prod (KiR S) KiSt).denote) : Prop :=
  LeafAll (RespLeaf 64) (KiR S) v.1 ∧ BShpOK L_ki KiSt stShpHon v.2
abbrev PreRaw (S : Setup) (v : (PreOutTy S).denote) : Prop :=
  match v with
  | .inl (r, s') => PostRaw S (r, s')
  | .inr (ch, pv, s') =>
      ch.length ≤ 118077 ∧ BShpOK L_ki _ (kiPauseShp 14563) pv ∧ BShpOK L_ki KiSt stShpRaw s'
abbrev PreHon (S : Setup) (v : (PreOutTy S).denote) : Prop :=
  match v with
  | .inl (r, s') => PostHon S (r, s')
  | .inr (_, pv, s') => BShpOK L_ki _ (kiPauseShp 64) pv ∧ BShpOK L_ki KiSt stShpHon s'

abbrev kiLift {w : ℕ} (hw0 : 0 < w) {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) :
    Comp pqAtomicOps (kiPrJ w hw0) Γ t :=
  reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))

abbrev cl3 (y : Bytes × Bytes) := clampFixedVal (.prod (PB 32) (PB 1568)) y
private abbrev cl3Shp : BShp (.prod (PB 32) (PB 1568)) := ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin))
private abbrev GsA (A : AnsPred pqAuthPrimIface) {Γ : KiCtx} {t : KiTy} (c : KiC Γ t) (ρ : Env Γ) :=
  gsupp pqAuthPrimIface A (wireEval (cXP c) ρ)
private abbrev PayOK (w N : ℕ) {Γ : KiCtx} {P : KiTy} (e : KiE Γ P) (ρ : Env Γ) : Prop :=
  exprFitsW w sEnc e ρ ∧ eW w e ρ ≤ 25000 ∧
  BShpOK L_ki P (bytesBot ⟨0, 1⟩ P) (e.eval ρ) ∧ NatLN N P (e.eval ρ)
private abbrev ArmAll (w N B0 : ℕ) {R : KiTy} (RawOut HonOut : R.denote → Prop)
    {Γ : KiCtx} (c : KiC Γ R) (ρ : Env Γ) (s : KiSt.denote) : Prop :=
  (BShpOK L_ki KiSt stShpRaw s →
    rawDX w c ρ ≤ B0 ∧ (∀ v ∈ GsA kiRawAns c ρ, RawOut v) ∧
    (NatLN N KiSt s → CRes w (N + 40000) c ρ)) ∧
  (BShpOK L_ki KiSt stShpHon s → ∀ v ∈ GsA kiRawHonestAns c ρ, HonOut v)

local macro "kiCS" h:term:max hc:term:max hcaps:term:max ρ:term:max : term =>
  `(certPairOK_sound (kiAuthF _ _) 0 L_ki L_ki ($h).hw64 ($h).hw192 $hc $hcaps $ρ)

private theorem stRaw_lev {s : KiSt.denote} (hsR : BShpOK L_ki KiSt stShpRaw s) :
    ValLev 0 0 0 L_ki KiSt (bShpToLev KiSt stShpRaw) s :=
  valLev_of_bShp KiSt stShpRaw s noFin_st hsR

private theorem kiBotB (t : KiTy) (x : t.denote) (hx : LeafAll (RespLeaf 116508) t x) :
    BShpOK L_ki t (bytesBot ⟨0, 1⟩ t) x :=
  bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) t x hx

private theorem clamp3_hyShp (y : Bytes × Bytes) : BShpOK L_ki (.prod (PB 32) (PB 1568)) cl3Shp (cl3 y) :=
  ⟨(List.length_take_le 32 y.1).trans (by decide), (List.length_take_le 1568 y.2).trans (by decide)⟩

private theorem pay_pair {w N : ℕ} {Γ : KiCtx} {A B : KiTy} {a : KiE Γ A} {b : KiE Γ B} {ρ : Env Γ}
    (ha : PayOK w N a ρ) (hb : PayOK w N b ρ) (hw : eW w a ρ + eW w b ρ ≤ 25000) :
    PayOK w N (.pair a b) ρ :=
  ⟨⟨ha.1, hb.1⟩, hw, ⟨ha.2.2.1, hb.2.2.1⟩, ⟨ha.2.2.2, hb.2.2.2⟩⟩

private theorem finPay {S : Setup} {b : QueryBudget} {w n N m : ℕ}
    (h : KiShcrWidthHyps S b w n) (hN0 : kiShcrNBase S b ≤ N) (hm : m ≤ 2 ^ 32)
    {Γ : KiCtx} (e : KiE Γ (KiFin m)) (ρ : Env Γ) (hw : eW w e ρ = 0 := by rfl) (hf : exprFitsW w sEnc e ρ := by trivial) :
    exprFitsW w sEnc (aop (.finVal m) e) ρ ∧ eW w (aop (.finVal m) e) ρ ≤ 4131 ∧
      NatLN N _ ((aop (.finVal m) e).eval ρ) := by
  set x := e.eval ρ
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.hw64
  have := h.hw192; have := x.isLt
  have hb := bits_le_of_lt_two_pow (by decide) (lt_of_lt_of_le x.isLt hm)
  have hd : bits x.val / 256 = 0 := Nat.div_eq_of_lt (by omega)
  have hEx := Compile.InlineFinVal.finValExtra_le m x; rw [hd] at hEx; unfold kiShcrNBase at hN0
  refine ⟨⟨hf, show x.val < 2 ^ w by omega, by
      change opFitsK * w * ((bits x.val / 256 + 1) + (bits x.val / 256 + 1) + 1) < 2 ^ w
      rw [hd]; unfold opFitsK; omega⟩,
    by change eW w e ρ + Compile.Templates.FinVal.finValExtra (_root_.MainSecurity.natToBits x.val).length ≤ 4131; omega,
    show x.val ≤ N by omega⟩

private theorem sidPay_all {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hN0 : kiShcrNBase S b ≤ N)
    (ρ : ArmEnv S (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S)) :
    PayOK w N (finSidToNatExpr S .v0) ρ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.setup32
  have hf : ∀ {m}, m ≤ 2 ^ 32 → ∀ x : Fin m,
      (ValFitsW w (sEnc (S := pqAtomicSig)) .nat x.val ∧ Fits w (opFitsK * w * (pqAtomicOps.ioW (.finVal m) x + 1))) ∧
      (pqAuthEMF w).opX (.finVal m) x ≤ 4131 ∧ x.val ≤ N := fun hm x => by
    obtain ⟨⟨_, h1⟩, h2, h3⟩ := finPay h hN0 hm (.v0 : KiE [KiFin _] (KiFin _)) (.cons x .nil)
    change 0 + (pqAuthEMF w).opX (.finVal _) x ≤ 4131 at h2
    exact ⟨h1, by omega, h3⟩
  rcases h0 : ρ.get .zero with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c, d⟩ | ⟨a, c, d⟩ <;> (
    simp only [PayOK, finSidToNatExpr, exprFitsW, eW, exprWork, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Env.get, aop,
      Sum.elim_inl, Sum.elim_inr, h0]
    obtain ⟨a1, _, a3⟩ := hf f1 a
    first
    | (obtain ⟨c1, _, c3⟩ := hf f5 c; exact ⟨⟨trivial, ⟨trivial, a1⟩, ⟨trivial, c1⟩⟩, by omega, kiBotB _ _ ⟨trivial, trivial⟩, ⟨a3, c3⟩⟩)
    | (obtain ⟨c1, _, c3⟩ := hf f6 c; exact ⟨⟨trivial, trivial, ⟨trivial, a1⟩, ⟨trivial, c1⟩⟩, by omega, kiBotB _ _ ⟨trivial, trivial⟩, ⟨a3, c3⟩⟩)
    | (obtain ⟨c1, _, c3⟩ := hf f2 c; obtain ⟨d1, _, d3⟩ := hf f3 d
       exact ⟨⟨trivial, trivial, trivial, ⟨trivial, a1⟩, ⟨trivial, c1⟩, ⟨trivial, d1⟩⟩, by omega, kiBotB _ _ ⟨trivial, trivial, trivial⟩, ⟨a3, c3, d3⟩⟩)
    | (obtain ⟨c1, _, c3⟩ := hf f2 c; obtain ⟨d1, _, d3⟩ := hf f4 d
       exact ⟨⟨trivial, trivial, trivial, ⟨trivial, a1⟩, ⟨trivial, c1⟩, ⟨trivial, d1⟩⟩, by omega, kiBotB _ _ ⟨trivial, trivial, trivial⟩, ⟨a3, c3, d3⟩⟩))

section CResHelpers
variable {w N : ℕ}

private theorem cres_ren {Δ Γ : KiCtx} {t : KiTy} (ξ : ∀ {u}, Var Δ u → Var Γ u)
    {c : KiC Δ t} {ρ : Env Δ} {ρ' : Env Γ} (hρ : ∀ {u} (v : Var Δ u), ρ'.get (ξ v) = ρ.get v)
    (hc : CRes w N c ρ) : CRes w N (compRename ξ c) ρ' :=
  ⟨pqPrimToAuthC_compRename ξ c ▸ (compQFit_ren _ _ _ ξ ρ ρ' hρ).mpr hc.1,
   pqPrimToAuthC_compRename ξ c ▸ (compFitsW_rename w sEnc _ _ ξ ρ ρ' hρ).mpr hc.2.1,
   fun v hv => hc.2.2 v (by rwa [pqPrimToAuthC_compRename, wireEval_rename _ ξ ρ ρ' hρ] at hv)⟩

private theorem cres_bind {Γ : KiCtx} {A B0 : KiTy} {c : KiC Γ A} {k : KiC (A :: Γ) B0} {ρ : Env Γ}
    (hc : CRes w N c ρ) (hk : ∀ a, NatLN N A a → ValFitsW w sEnc A a → CRes w N k (.cons a ρ)) :
    CRes w N (.bind c k) ρ :=
  ⟨⟨hc.1, fun a ha => (hk a (hc.2.2 a ha).1 (hc.2.2 a ha).2).1⟩,
   ⟨hc.2.1, fun a ha => ⟨(hc.2.2 a ha).2, (hk a (hc.2.2 a ha).1 (hc.2.2 a ha).2).2.1⟩⟩,
   fun v hv => let ⟨a, ha, hv'⟩ := mem_gsupp_bind_inv_ki KiAns0 hv
     (hk a (hc.2.2 a ha).1 (hc.2.2 a ha).2).2.2 v hv'⟩

private theorem cres_bind_ret {Γ : KiCtx} {A t : KiTy} {e : KiE Γ A} {k : KiC (A :: Γ) t}
    {ρ : Env Γ} (he : exprFitsW w sEnc e ρ) (hv : ValFitsW w sEnc A (e.eval ρ))
    (hk : CRes w N k (.cons (e.eval ρ) ρ)) : CRes w N (.bind (.ret e) k) ρ :=
  ⟨⟨trivial, fun _ hx => mem_gsupp_pure_ki hx ▸ hk.1⟩,
   ⟨he, fun _ hx => ⟨mem_gsupp_pure_ki hx ▸ hv, mem_gsupp_pure_ki hx ▸ hk.2.1⟩⟩,
   fun v hv' => let ⟨_, hx, hv''⟩ := mem_gsupp_bind_inv_ki KiAns0 hv'
     hk.2.2 v (mem_gsupp_pure_ki hx ▸ hv'')⟩

private theorem cres_runAt2 {Γ : KiCtx} {A B0 R : KiTy} (aE : KiE Γ A) (bE : KiE Γ B0)
    (k : KiC [A, B0] R) (ρ : Env Γ) (haE : exprFitsW w sEnc aE ρ) (hbE : exprFitsW w sEnc bE ρ)
    (haV : ValFitsW w sEnc A (aE.eval ρ)) (hbV : ValFitsW w sEnc B0 (bE.eval ρ))
    (hk : CRes w N k (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))) : CRes w N (runAt2 aE bE k) ρ :=
  let he := exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  cres_bind_ret hbE hbV (cres_bind_ret
    ((exprFitsW_rename w sEnc aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)).mpr haE) (he ▸ haV)
    (cres_ren ren2 (ρ := .cons (aE.eval ρ) (.cons (bE.eval ρ) .nil))
      (fun | .zero => he | .succ .zero => rfl) hk))

private theorem cres_pure {Γ : KiCtx} {t : KiTy} {e : KiE Γ t} {ρ : Env Γ}
    (hf : exprFitsW w sEnc e ρ) (hln : NatLN N t (e.eval ρ)) (hvf : ValFitsW w sEnc t (e.eval ρ)) :
    CRes w N (.ret e) ρ :=
  ⟨trivial, hf, fun _ hv => mem_gsupp_pure_ki hv ▸ ⟨hln, hvf⟩⟩

private theorem dispatch_armAll_steps {B0 : ℕ} {R : KiTy}
    {RawOut HonOut : R.denote → Prop} {s : KiSt.denote} :
    DispatchSteps (fun {Γ} (c : KiC Γ R) (ρ : Env Γ) => ArmAll w N B0 RawOut HonOut c ρ s) := by
  refine ⟨fun _ _ _ _ _ he h => ?_, fun _ _ _ _ _ he h => ?_, fun c a b ρ h =>
    let hg : ∀ {u} (v : Var _ u), (ReductionDsl.Env.cons a (.cons b ρ)).get (wkRen1 v) = (ReductionDsl.Env.cons a ρ).get v :=
      fun | .zero | .succ _ => rfl
    ⟨fun hsR => let ⟨h1, h2, h3⟩ := h.1 hsR
       ⟨by rwa [rawDX, dynX_canonX_rename kiRawAns (kiRawTightSiteD w) wkRen1 c _ _ hg],
        by rwa [GsA, wireEval_canonX_rename wkRen1 c _ _ hg], fun hsLN => cres_ren wkRen1 hg (h3 hsLN)⟩,
     fun hsH => by simpa only [GsA, wireEval_canonX_rename wkRen1 c _ _ hg] using h.2 hsH⟩⟩
  all_goals
    simp only [ArmAll, rawDX, GsA, CRes, cXP, pqPrimToAuthC, canonX, mapQueryComp, dynX,
      kiRawTightSiteD, wireEval, compQFit, compFitsW, ReductionDsl.Expr.eval, exprWork, Nat.zero_add, he] at h ⊢
    exact ⟨fun hsR => let ⟨h1, h2, h3⟩ := h.1 hsR
      ⟨h1, h2, fun hsLN => let hC := h3 hsLN
        ⟨hC.1, ⟨trivial, hC.2.1⟩, hC.2.2⟩⟩, h.2⟩

private theorem armAll_of_relArm {E B1 B2 : ℕ} {P : Prop} {Γ₁ Γ₂ : KiCtx} {R : KiTy}
    {RawOut HonOut : R.denote → Prop} {c₁ : KiC Γ₁ R} {ρ₁ : Env Γ₁} {c₂ : KiC Γ₂ R} {ρ₂ : Env Γ₂}
    {s : KiSt.denote} (hr : RelArm w E P c₁ ρ₁ c₂ ρ₂) (hB : E + B2 ≤ B1) (hp : P)
    (h2 : ArmAll w N B2 RawOut HonOut c₂ ρ₂ s) : ArmAll w N B1 RawOut HonOut c₁ ρ₁ s :=
  ⟨fun hsR =>
     let ⟨hdx, hgs, hc⟩ := h2.1 hsR
     ⟨hr.2.1.trans (by omega), fun v hv => hgs v (by rwa [GsA, ← hr.1]),
      fun hsLN => let hC := hc hsLN
        ⟨hr.2.2.2.1 hC.1, hr.2.2.2.2 hp hC.2.1, fun v hv => hC.2.2 v (hr.2.2.1 ▸ hv)⟩⟩,
   fun hsH v hv => h2.2 hsH v (by rwa [GsA, ← hr.1])⟩

end CResHelpers

private theorem caps_cXP {S : Setup} {b : QueryBudget} {Γ : KiCtx} {t : KiTy} {c : KiC Γ t}
    {cs : List LoopCapTag} (h : CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP c) ++ []) cs) :
    CapsOK (kiAuthF S b) 0 (compLoopCaps c) cs := by
  dsimp only [cXP] at h
  rwa [List.append_nil, compLoopCaps_canonX, compLoopCaps_pqPrimToAuthC] at h

private theorem postAll_of_2g {S : Setup} {b : QueryBudget} {w n N B2 : ℕ}
    (h : KiShcrWidthHyps S b w n) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    {A : KiTy} (shA : BShp A) (cs : List LoopCapTag) (fp : FuelPoly)
    (c c₀ : KiC [A, KiSt] (.prod kiRTy KiSt)) (a : A.denote) (s : KiSt.denote)
    (hfp : fp.eval (kiAuthF S b) 0 L_ki ≤ B2) (haB : BShpOK L_ki A shA a)
    (haF : noFinTy A = true) (haLN : NatLN N A a)
    (hcert : certPairOK cs (.cons shA (.cons stShpRaw .nil)) (.cons shA (.cons stShpHon .nil))
      (rShpRaw _, stShpRaw) (rShpHon _, stShpHon) fp (cXP c) = true)
    (he : eraseLoopsC c = eraseLoopsC c₀) (hok : kiOkC cs (.cons shA (.cons stShpRaw .nil)) c₀ = true)
    (hcaps : CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP c) ++ []) cs) :
    ArmAll w N B2 (PostRaw S) (PostHon S) c (.cons a (.cons s .nil)) s :=
  let hCP := kiCS h hcert hcaps (.cons a (.cons s .nil))
  ⟨fun hsR =>
     let ⟨hdx, hgs⟩ := hCP.1 ⟨haB, hsR, trivial⟩
     ⟨hdx.trans hfp, fun v hv => ⟨resp14563 v.1 (hgs v hv).1, (hgs v hv).2⟩,
      fun hsLN => fits_of_kiOkC h (.cons shA (.cons stShpRaw .nil)) cs c c₀ (.cons a (.cons s .nil))
        he hok (caps_cXP hcaps) ⟨valLev_of_bShp A shA a haF haB, stRaw_lev hsR, trivial⟩
        ⟨haLN, hsLN, trivial⟩ hN0 hNT⟩,
   fun hsH v hv => let hv' := hCP.2 ⟨haB, hsH, trivial⟩ v hv
     ⟨resp64 v.1 hv'.1, hv'.2⟩⟩

private theorem poly_pre_le (S : Setup) (b : QueryBudget) :
    polyOn.eval (kiAuthF S b) 0 L_ki ≤ polyPre.eval (kiAuthF S b) 0 L_ki ∧
    polyTryPause.eval (kiAuthF S b) 0 L_ki + polyOn.eval (kiAuthF S b) 0 L_ki ≤
      polyPre.eval (kiAuthF S b) 0 L_ki := by
  dsimp only [polyTryPause, polyOn, polyPre, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.zero]
  exact ⟨by omega, by omega⟩

private theorem shcrInitArmPreKH_def (S : Setup) (M K N_s : ℕ) (opk : Bool) :
    shcrInitArmPreKH S M K N_s opk =
      .bind (runAt2 (.fst .v1) (initPayToNatE N_s S .v0) (tryPauseC S M opk))
        (.caseOpt .v0 (.bind (compRename wkTop3 (shcrInitArmPostKH S M K N_s opk)) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.snd .v0)))))))))
            (.pair .v0 .v3))))) := rfl

private theorem erase_tryPause (S : Setup) (M : ℕ) (opk : Bool) :
    eraseLoopsC (tryPauseC S M opk) = eraseLoopsC (tryPauseC kiS0 0 opk) := by cases opk <;> rfl

private theorem shcr1KeyKindResumeCH_eq_resume2G (S : Setup) (b : QueryBudget) :
    shcr1KeyKindResumeCH S b = resume2G S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap := rfl

private theorem finC_caps_erase (M : ℕ) :
    eraseLoopsC (shcrKindFinishC M) = eraseLoopsC (shcrKindFinishC 0) ∧
    compLoopCaps (shcrKindFinishC M) = [M] := ⟨rfl, rfl⟩

attribute [local irreducible]
  shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH resume2G shcrKindFinishC
  shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrRoArmK shcrLiftLegArmK wrapPreInl
  initArmPost2G accArmPost2G roArm2G tryPauseHC gsupp supportWhere

private theorem gsupp_initPre_elim_gen {A : AnsPred pqAuthPrimIface} {S : Setup} {AT : KiTy}
    {e : KiE [AT, KiSt, KiQ S] (embedTy initQTy)}
    {cPost : KiC [AT, KiSt, KiQ S] (.prod (KiR S) KiSt)}
    {cTp : KiC [embedTy KiShcrSt, embedTy initQTy] (.opt (embedTy KiPause))}
    {a : AT.denote} {s : KiSt.denote} {q0 : (KiQ S).denote} {v : (PreOutTy S).denote}
    (hv : v ∈ GsA A (.bind (runAt2 (.fst .v1) e cTp)
      (.caseOpt .v0 (.bind (compRename wkTop3 cPost) (.ret (.inl .v0)))
        (.ret (.inr (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.snd .v0)))))))))
          (.pair .v0 .v3)))))) (.cons a (.cons s (.cons q0 .nil)))) :
    let ρ : ArmEnv S AT := .cons a (.cons s (.cons q0 .nil))
    (∃ x ∈ GsA A cPost ρ, v = .inl x) ∨
    (∃ pv, some pv ∈ GsA A cTp (.cons s.1 (.cons (e.eval ρ) .nil)) ∧
      v = .inr (pv.2.1.2.2.2.2.2.2.1, pv, s)) := by
  intro ρ
  rw [GsA] at hv
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki A hv
  change u ∈ GsA A (runAt2 (.fst .v1) e cTp) ρ at hu
  rw [GsA, (dynX_eval_runAt2 (w := 64) (.fst .v1) e cTp ρ).1] at hu
  cases u with
  | none =>
    obtain ⟨x, hx, hv''⟩ := mem_gsupp_bind_inv_ki A hv'
    change x ∈ GsA A (compRename wkTop3 cPost) (ReductionDsl.Env.cons (t := .opt (embedTy KiPause)) none ρ) at hx
    rw [GsA, wireEval_canonX_rename wkTop3 _ ρ (ReductionDsl.Env.cons (t := .opt (embedTy KiPause)) none ρ) (get_wkTop3 _ ρ)] at hx
    exact Or.inl ⟨x, hx, mem_gsupp_pure_ki hv''⟩
  | some pv => exact Or.inr ⟨pv, hu, mem_gsupp_pure_ki hv'⟩

private theorem ok_initPost (opk : Bool) :
    kiOkC csInitPost (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (.cons stShpRaw .nil))
      (initArmPost2G kiS0 0 0 opk) = true :=
  Bool.and_eq_true _ _ |>.mpr
    ⟨by cases opk <;> [exact ok_initPost_lev_false; exact ok_initPost_lev_true],
     ok_initPost_meta opk⟩

private theorem arm_init_pre_of_parts {S : Setup} {w N B0 B_on : ℕ} {AT : KiTy}
    (e : KiE [AT, KiSt, KiQ S] (embedTy initQTy))
    (cPost : KiC [AT, KiSt, KiQ S] (.prod (KiR S) KiSt))
    (cTp : KiC [embedTy KiShcrSt, embedTy initQTy] (.opt (embedTy KiPause)))
    (a : AT.denote) (s : KiSt.denote) (q0 : (KiQ S).denote)
    (hPost : ArmAll w N B_on (PostRaw S) (PostHon S) cPost (.cons a (.cons s (.cons q0 .nil))) s)
    (hdxTp : BShpOK L_ki KiSt stShpRaw s →
      eW w e (.cons a (.cons s (.cons q0 .nil))) +
        rawDX w cTp (.cons s.1 (.cons (e.eval (.cons a (.cons s (.cons q0 .nil)))) .nil)) +
        B_on ≤ B0)
    (hgsTpRaw : BShpOK L_ki KiSt stShpRaw s →
      ∀ pv, some pv ∈ GsA kiRawAns cTp (.cons s.1 (.cons (e.eval (.cons a (.cons s (.cons q0 .nil)))) .nil)) →
        BShpOK L_ki _ (kiPauseShp 14563) pv)
    (hgsTpHon : BShpOK L_ki KiSt stShpHon s →
      ∀ pv, some pv ∈ GsA kiRawHonestAns cTp (.cons s.1 (.cons (e.eval (.cons a (.cons s (.cons q0 .nil)))) .nil)) →
        BShpOK L_ki _ (kiPauseShp 64) pv)
    (hcrTp : BShpOK L_ki KiSt stShpRaw s → NatLN N KiSt s →
      CRes w (N + 40000) (runAt2 (.fst .v1) e cTp) (.cons a (.cons s (.cons q0 .nil))) ∧
        ValFitsW w sEnc KiSt s) :
    ArmAll w N B0 (PreRaw S) (PreHon S)
      (.bind (runAt2 (.fst .v1) e cTp)
        (.caseOpt .v0 (.bind (compRename wkTop3 cPost) (.ret (.inl .v0)))
          (.ret (.inr (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.fst (.snd .v0)))))))))
            (.pair .v0 .v3)))))) (.cons a (.cons s (.cons q0 .nil))) s := by
  let ρ : ArmEnv S AT := .cons a (.cons s (.cons q0 .nil))
  have hRun := dynX_eval_runAt2 (w := w) (.fst .v1) e cTp ρ
  let n0 : (ReductionDsl.Ty.opt (embedTy KiPause)).denote := none
  refine ⟨fun hsR => ?_, fun hsH v hv => (gsupp_initPre_elim_gen hv).elim
    (fun ⟨x, hx, he⟩ => he ▸ hPost.2 hsH x hx)
    (fun ⟨pv, hpv, he⟩ => he ▸ ⟨hgsTpHon hsH pv hpv, hsH⟩)⟩
  have ⟨hdxP, hgsP, hcrP⟩ := hPost.1 hsR
  refine ⟨by
      change rawDX w (runAt2 (.fst .v1) e cTp) ρ + sSup ((fun u => rawDX w _ (.cons u ρ)) '' _) ≤ B0
      refine (Nat.add_le_add_left (csSup_image_le_const (c := B_on) fun u _ => ?_) _).trans ?_
      · cases u with
        | none =>
          change 0 + (rawDX w (compRename wkTop3 cPost) (.cons n0 ρ) + sSup ((fun _ => 0) '' _)) ≤ _
          rw [Nat.zero_add, sSup_zero_img, Nat.add_zero, rawDX,
            dynX_canonX_rename kiRawAns (kiRawTightSiteD w) wkTop3 cPost ρ (.cons n0 ρ) (get_wkTop3 n0 ρ)]
          exact hdxP
        | some _ => exact Nat.zero_le _
      · rw [hRun.2]
        have hB := hdxTp hsR
        change eW w e (.cons a (.cons s (.cons q0 .nil))) + (0 + 0) +
          rawDX w cTp (.cons s.1 (.cons (e.eval (.cons a (.cons s (.cons q0 .nil)))) .nil)) + B_on ≤ B0
        omega,
    fun v hv => (gsupp_initPre_elim_gen hv).elim (fun ⟨x, hx, he⟩ => he ▸ hgsP x hx)
      (fun ⟨pv, hpv, he⟩ => let hpP := hgsTpRaw hsR pv hpv
        he ▸ ⟨(hpP.2.1.2.2.2.2.2.2.1 : pv.2.1.2.2.2.2.2.2.1.length ≤ 0 + 1 * L_ki).trans (by decide), hpP, hsR⟩),
    fun hsLN => by
      obtain ⟨hRunCR, hsVF⟩ := hcrTp hsR hsLN
      refine cres_bind hRunCR fun u hu hvf => ?_
      cases u with
      | none =>
        have hI := cres_bind (cres_ren wkTop3 (get_wkTop3 n0 ρ) (hcrP hsLN)) fun _ ha hv =>
          cres_pure (e := .inl .v0) (t := PreOutTy S) trivial ha hv
        exact ⟨hI.1, ⟨trivial, hI.2.1⟩, hI.2.2⟩
      | some _ =>
        exact ⟨trivial, ⟨trivial, trivial, trivial, trivial⟩, fun _ hv => mem_gsupp_pure_ki hv ▸
          ⟨⟨trivial, hu, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono (by omega) _ hsLN⟩,
           ⟨hvf.2.1.2.2.2.2.2.2.1, hvf, hsVF⟩⟩⟩⟩

private theorem arm_leg_all {S : Setup} {b : QueryBudget} {w n N B0 : ℕ}
    (h : KiShcrWidthHyps S b w n) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    (s : KiSt.denote) {A : KiTy} {P : Ty _root_.SignalPqxdh.LegacyCosted.pqSig} (k : ℕ)
    {payE : KiE [A, KiSt, KiQ S] (embedTy P)} {leg : KiLeg P} (leg₀ : KiLeg P)
    {a : A.denote} {q0 : (KiQ S).denote} (hB0 : polyOn.eval (kiAuthF S b) 0 L_ki + 25000 ≤ B0)
    (hcert : legCertOK (List.replicate k .kOn) leg = true)
    (hok : kiOkC (List.replicate k .kOn)
      (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy P)) .nil)) (mapComp tlPrimKeyInd leg₀) = true)
    (hlc : compLoopCaps (mapComp tlPrimKeyInd leg) = List.replicate k (keyIndCoreFuels S b).M_on)
    (hp : PayOK w N payE (.cons a (.cons s (.cons q0 .nil))))
    (hnf : noFinTy (embedTy P) = true := by rfl)
    (hcapP : tyLevCapOk (embedTy P) (bShpToLev (embedTy P) (bytesBot ⟨0, 1⟩ (embedTy P))) = true := by rfl)
    (her : eraseLoopsC (mapComp tlPrimKeyInd leg) = eraseLoopsC (mapComp tlPrimKeyInd leg₀) := by rfl) :
    ArmAll w N B0 (PostRaw S) (PostHon S) (shcrLiftLegArmK S payE leg)
      (.cons a (.cons s (.cons q0 .nil))) s := by
  let ρ : ArmEnv S A := .cons a (.cons s (.cons q0 .nil))
  let c := mapComp tlPrimKeyInd leg
  let ρ2 : Env [embedTy KiShcrSt, embedTy P] := .cons s.1 (.cons (payE.eval ρ) .nil)
  obtain ⟨hpF, hpW, hpB, hpLN⟩ := hp
  have hRun := dynX_eval_runAt2 (w := w) (.fst .v1) payE c ρ
  have hCaps : CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP c) ++ []) (List.replicate k .kOn) := by
    rw [List.append_nil, compLoopCaps_canonX, compLoopCaps_pqPrimToAuthC]; exact capsOK_rep_kOn S b k hlc rfl
  have hCP := kiCS h hcert hCaps ρ2
  unfold shcrLiftLegArmK
  refine ⟨fun hsR =>
      let ⟨hdx, hgs⟩ := hCP.1 ⟨hsR.1, hpB, trivial⟩
      ⟨by change rawDX w (runAt2 (.fst .v1) payE c) ρ + sSup ((fun _ => 0) '' _) ≤ B0
          rw [sSup_zero_img, Nat.add_zero, hRun.2]
          change eW w payE ρ + 0 + rawDX w c ρ2 ≤ B0; change rawDX w c ρ2 ≤ _ at hdx
          dsimp only [ρ] at *; omega,
       fun v hv => let ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawAns hv
         let hu' := hgs u (hRun.1 ▸ hu); mem_gsupp_pure_ki hv' ▸ ⟨resp14563 u.1 hu'.1, hu'.2, hsR.2⟩,
       fun hsLN =>
         let hsVF := vf_of_lev h (by omega) capOk_stRaw (stRaw_lev hsR) hsLN
         let hpLev := valLev_of_bShp (embedTy P) _ _ hnf hpB
         cres_bind (cres_runAt2 (.fst .v1) payE c ρ trivial hpF hsVF.1 (vf_of_lev h (by omega) hcapP hpLev hpLN)
             (fits_of_kiOkC h (.cons stShpRaw.1 (.cons _ .nil)) (List.replicate k .kOn) c (mapComp tlPrimKeyInd leg₀)
               ρ2 her hok (capsOK_rep_kOn S b k hlc rfl) ⟨(stRaw_lev hsR).1, hpLev, trivial⟩ ⟨hsLN.1, hpLN, trivial⟩ hN0 hNT))
           fun _ hu hvf => cres_pure ⟨trivial, trivial, trivial⟩
             ⟨hu.1, hu.2, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthSigValLev.NatLN.mono (by omega) _ hsLN.2⟩ ⟨hvf.1, hvf.2, hsVF.2⟩⟩,
    fun hsH v hv => let ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawHonestAns hv
      let huB := hCP.2 ⟨hsH.1, hpB, trivial⟩ u (hRun.1 ▸ hu)
      mem_gsupp_pure_ki hv' ▸ ⟨resp64 u.1 huB.1, huB.2, hsH.2⟩⟩

private theorem arm_init_all {S : Setup} {b : QueryBudget} {w n N B0 : ℕ}
    (h : KiShcrWidthHyps S b w n) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    (s : KiSt.denote) (N_s : ℕ) (hNs : N_s ≤ 2 ^ 32) (opk : Bool)
    (a : (ReductionDsl.Ty.prod (KiFin S.N_id) (.prod (KiFin N_s) KiBundle)).denote) (q0 : (KiQ S).denote)
    (hB0 : polyPre.eval (kiAuthF S b) 0 L_ki + 25000 ≤ B0) (ha : LeafAll (RespLeaf 116508) _ a.2.2) :
    let f := keyIndCoreFuels S b
    let ρ : ArmEnv S _ := .cons a (.cons s (.cons q0 .nil))
    ArmAll w N B0 (PostRaw S) (PostHon S) (shcrInitArmPostKH S f.M_on f.roCap N_s opk) ρ s ∧
    ArmAll w N B0 (PreRaw S) (PreHon S) (shcrInitArmPreKH S f.M_on f.roCap N_s opk) ρ s := by
  intro f ρ
  let e : KiE [_, KiSt, KiQ S] _ := initPayToNatE N_s S .v0
  let ρ2 : Env [embedTy KiShcrSt, embedTy initQTy] := .cons s.1 (.cons (e.eval ρ) .nil)
  have h1 := finPay h hN0 h.setup32.1 (.fst .v0) ρ rfl trivial
  have h2 := finPay h hN0 hNs (.fst (.snd .v0)) ρ rfl trivial
  have hew : eW w e ρ ≤ 8262 := by
    change eW w (aop (.finVal S.N_id) (.fst .v0)) ρ + (eW w (aop (.finVal N_s) (.fst (.snd .v0))) ρ + 0) ≤ 8262; omega
  have hpF : exprFitsW w sEnc e ρ := ⟨h1.1, h2.1, trivial⟩
  have hpB : BShpOK L_ki _ (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (e.eval ρ) := ⟨trivial, trivial, kiBotB _ _ ha⟩
  have hpLN : NatLN N _ (e.eval ρ) := ⟨h1.2.2, h2.2.2, natLN_of_noNatList N KiBundle a.2.2 rfl⟩
  let B_on := 8262 + polyOn.eval (kiAuthF S b) 0 L_ki
  have hPost0 := armAll_of_relArm (B1 := B_on) (arm_initPost_rel S f.M_on f.roCap N_s opk a s q0)
    (Nat.add_le_add_right hew _) hpF
    (postAll_of_2g h hN0 hNT (bytesBot ⟨0, 1⟩ (embedTy initQTy)) csInitPost polyOn
      (initArmPost2G S f.M_on f.roCap opk) (initArmPost2G kiS0 0 0 opk)
      _ s le_rfl hpB noFin_initQ hpLN (cert_initPost S f.M_on f.roCap opk) (erase_initArmPost2G S f.M_on f.roCap opk)
      (ok_initPost opk) (capsOK_2g S b opk).1)
  obtain ⟨_, _⟩ := poly_pre_le S b
  refine ⟨⟨fun hsR => let ⟨hx, hgs, hc⟩ := hPost0.1 hsR; ⟨hx.trans (by omega), hgs, hc⟩, hPost0.2⟩, ?_⟩
  have hCP := kiCS h (cert_tryPause S f.M_on opk) (capsOK_2g S b opk).2.1 ρ2
  rw [shcrInitArmPreKH_def]
  exact arm_init_pre_of_parts e (shcrInitArmPostKH S f.M_on f.roCap N_s opk) (tryPauseC S f.M_on opk) a s q0 hPost0
    (fun hsR => by
      have hdxTp : rawDX w (tryPauseC S f.M_on opk) ρ2 ≤ polyTryPause.eval (kiAuthF S b) 0 L_ki :=
        (hCP.1 ⟨hsR.1, hpB, trivial⟩).1
      dsimp only [B_on, ρ2, ρ] at hdxTp hew ⊢
      omega)
    (fun hsR pv hpv => (hCP.1 ⟨hsR.1, hpB, trivial⟩).2 (some pv) hpv pv rfl)
    (fun hsH pv hpv => hCP.2 ⟨hsH.1, hpB, trivial⟩ (some pv) hpv pv rfl)
    (fun hsR hsLN =>
      let hsVF := vf_of_lev h (by omega) capOk_stRaw (stRaw_lev hsR) hsLN
      let hpLev := valLev_of_bShp (embedTy initQTy) _ _ noFin_initQ hpB
      ⟨cres_runAt2 (.fst .v1) e (tryPauseC S f.M_on opk) ρ trivial hpF hsVF.1
          (vf_of_lev h (by omega) capOk_initQ hpLev hpLN)
          (fits_of_kiOkC h (.cons stShpRaw.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) .nil)) csTryPause
            (tryPauseC S f.M_on opk) (tryPauseC kiS0 0 opk) ρ2
            (erase_tryPause S f.M_on opk) (ok_tp opk) (caps_cXP (capsOK_2g S b opk).2.1)
            ⟨(stRaw_lev hsR).1, hpLev, trivial⟩ ⟨hsLN.1, hpLN, trivial⟩ hN0 hNT),
       hsVF⟩)

private theorem arm_acc_all {S : Setup} {b : QueryBudget} {w n N B0 : ℕ}
    (h : KiShcrWidthHyps S b w n) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    (s : KiSt.denote) (N_o : ℕ) (hNo : N_o ≤ 2 ^ 32) (opk : Bool)
    (a : (ReductionDsl.Ty.prod (KiFin S.N_id) (.prod (KiFin S.N_recv) (.prod (KiFin N_o) KiHdr))).denote)
    (q0 : (KiQ S).denote) (hB0 : polyOn.eval (kiAuthF S b) 0 L_ki + 25000 ≤ B0)
    (ha : LeafAll (RespLeaf 116508) _ a.2.2.2) :
    let f := keyIndCoreFuels S b
    ArmAll w N B0 (PostRaw S) (PostHon S) (shcrAccArmPostKH S f.M_on f.roCap N_o opk)
      (.cons a (.cons s (.cons q0 .nil))) s := by
  intro f
  let ρ : ArmEnv S _ := .cons a (.cons s (.cons q0 .nil))
  have h1 := finPay h hN0 h.setup32.1 (.fst .v0) ρ rfl trivial
  have h2 := finPay h hN0 h.setup32.2.1 (.fst (.snd .v0)) ρ rfl trivial
  have h3 := finPay h hN0 hNo (.fst (.snd (.snd .v0))) ρ rfl trivial
  have hew : 2 * eW w (accPayToNatE N_o S .v0) ρ ≤ 25000 := by
    change 2 * (eW w (aop (.finVal S.N_id) (.fst .v0)) ρ +
      (eW w (aop (.finVal S.N_recv) (.fst (.snd .v0))) ρ + (eW w (aop (.finVal N_o) (.fst (.snd (.snd .v0)))) ρ + 0))) ≤ 25000
    omega
  exact armAll_of_relArm (arm_accPost_rel S f.M_on f.roCap N_o opk a s q0) (by dsimp only [ρ] at hew; omega)
    ⟨h1.1, h2.1, h3.1, trivial⟩
    (postAll_of_2g h hN0 hNT (bytesBot ⟨0, 1⟩ (embedTy accQTy)) (csAccPost opk) polyOn
      (accArmPost2G S f.M_on f.roCap opk) (accArmPost2G kiS0 0 0 opk) _ s le_rfl
      ⟨trivial, trivial, trivial, kiBotB _ _ ha⟩
      (by decide +kernel) ⟨h1.2.2, h2.2.2, h3.2.2, natLN_of_noNatList N KiHdr a.2.2.2 rfl⟩
      (cert_accPost S f.M_on f.roCap opk) (erase_accArmPost2G S f.M_on f.roCap opk)
      (Bool.and_eq_true _ _ |>.mpr ⟨by cases opk <;> [exact ok_accPost_lev_false; exact ok_accPost_lev_true],
        ok_accPost_meta opk⟩) (capsOK_2g S b opk).2.2.1)

private theorem armAll_wrap {S : Setup} {w N B0 : ℕ} {s : KiSt.denote} {A : KiTy}
    {c : KiC [A, KiSt, KiQ S] (.prod (KiR S) KiSt)} {ρ}
    (hc : ArmAll w N B0 (PostRaw S) (PostHon S) c ρ s) :
    ArmAll w N B0 (PreRaw S) (PreHon S) (wrapPreInl c) ρ s := by
  unfold wrapPreInl
  exact ⟨fun hsR =>
      let ⟨hdx, hgs, hcr⟩ := hc.1 hsR
      ⟨by change rawDX w c ρ + sSup ((fun _ => 0) '' _) ≤ B0
          rw [sSup_zero_img, Nat.add_zero]
          exact hdx,
       fun v hv => let ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki _ hv
         mem_gsupp_pure_ki hv' ▸ hgs u hu,
       fun hsLN => cres_bind (hcr hsLN) fun _ ha hv => cres_pure trivial ha hv⟩,
    fun hsH v hv => let ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki _ hv
      mem_gsupp_pure_ki hv' ▸ hc.2 hsH u hu⟩

local macro "kiGo" dP:ident dR:ident hA:term : tactic =>
  `(tactic| (
    refine (fun hA => ⟨dispatchKeyIndQ_elim _ $dP _ _ hA, dispatchKeyIndQ_elim _ $dR _ _ (armAll_wrap hA)⟩) ?_
    exact $hA))

local macro "kL" hL:ident dP:ident dR:ident k:term:max lg0:term:max ct:term:max ok:term:max cp:term:max py:term:max : tactic =>
  `(tactic| kiGo $dP $dR ($hL $k $lg0 $ct $ok $cp $py rfl rfl rfl rfl))

private theorem handle_all_both {S : Setup} {b : QueryBudget} {w n nQ N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) (hN0 : kiShcrNBase S b ≤ N)
    (hNT : N + 40000 ≤ kiShcrNTop S b) (s : KiSt.denote) {t : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ t).length ≤ nQ) :
    let B0 := if (keyIndGame S).kind t = 0 then polyPre.eval (kiAuthF S b) 0 L_ki + 25000
      else polyRo.eval (kiAuthF S b) 0 L_ki
    ArmAll w N B0 (PostRaw S) (PostHon S) (shcr1KeyKindHandlePostCH S b) (.cons s (.cons (kiQArg S t) .nil)) s ∧
    ArmAll w N B0 (PreRaw S) (PreHon S) (shcr1KeyKindHandlePreCH S b) (.cons s (.cons (kiQArg S t) .nil)) s := by
  intro B0
  let f := keyIndCoreFuels S b
  let qt := kiQArg S t
  let ρ0 : Env [KiSt, KiQ S] := .cons s (.cons qt .nil)
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.setup32
  have hqL := keyIndQ_respLeaf116508 (hq.trans hnQ)
  have hOnB : (keyIndGame S).kind t = 0 → polyOn.eval (kiAuthF S b) 0 L_ki + 25000 ≤ B0 := fun hk => by
    have := (poly_pre_le S b).1
    simp only [B0, hk, ↓reduceIte]
    omega
  let hFP := fun {Γ : KiCtx} {m} hm (e : KiE Γ (KiFin m)) (ρ' : Env Γ) (hw : eW w e ρ' = 0)
      (hf : exprFitsW w sEnc e ρ') =>
    let a := finPay h hN0 hm e ρ' hw hf
    (⟨a.1, a.2.1.trans (by decide), trivial, a.2.2⟩ : PayOK w N (aop (.finVal m) e) ρ')
  let hFV {A : KiTy} {m} (e : KiE [A, KiSt, KiQ S] (KiFin m)) (ρ' : ArmEnv S A) hm
      (hw : eW w e ρ' = 0 := by rfl) (hf : exprFitsW w sEnc e ρ' := by simp [exprFitsW, ReductionDsl.Expr.v0]) :=
    And.intro (hFP hm e ρ' hw hf) (finPay h hN0 hm e ρ' hw hf).2.1
  let hF1 := fun {m} hm (u : Fin m) => hFP hm .v0 (.cons u ρ0) rfl trivial
  let hF2 := fun {m1 m2} h1 h2 (u : Fin m1) (j : Fin m2) =>
    let ρ' : ArmEnv S _ := .cons (u, j) ρ0
    let a := hFV (.fst .v0) ρ' h1; let b := hFV (.snd .v0) ρ' h2
    pay_pair a.1 b.1 (by have := a.2; have := b.2; omega)
  let hF3 := fun {m1 m2 m3} h1 h2 h3 (u : Fin m1) (j : Fin m2) (o : Fin m3) =>
    let ρ' : ArmEnv S _ := .cons (u, j, o) ρ0
    let a := hFV (.fst .v0) ρ' h1; let b := hFV (.fst (.snd .v0)) ρ' h2
    let c := hFV (.snd (.snd .v0)) ρ' h3
    pay_pair a.1 (pay_pair b.1 c.1 (by have := b.2; have := c.2; omega))
      (show eW w _ ρ' + (eW w _ ρ' + eW w _ ρ') ≤ 25000 by have := a.2; have := b.2; have := c.2; omega)
  obtain ⟨c0, c1, c2, c3, c8, c10, c11, c12, c13⟩ := leg_compLoopCaps S f.M_on
  let dP := dispatch_armAll_steps (w := w) (N := N) (B0 := B0) (RawOut := PostRaw S) (HonOut := PostHon S) (s := s)
  let dR := dispatch_armAll_steps (w := w) (N := N) (B0 := B0) (RawOut := PreRaw S) (HonOut := PreHon S) (s := s)
  let sPay := fun sid => sidPay_all h hN0 (.cons (sidV sid) ρ0)
  have hL := fun {A : KiTy} {P} k {payE} {lg : KiLeg P} lg0 {a : A.denote} ct ok cp py hnf hcapP her (hk : (keyIndGame S).kind t = 0) =>
    arm_leg_all (B0 := B0) h hN0 hNT s k (payE := payE) (leg := lg) lg0 (a := a) (q0 := qt) (hOnB hk) ct ok cp py hnf hcapP her
  have hInitA := fun N_s hNs opk u i bu (hk : (keyIndGame S).kind t = 0) ha =>
    arm_init_all (B0 := B0) h hN0 hNT s N_s hNs opk (u, i, bundleV bu) qt
      (by simp only [B0, hk, ↓reduceIte]; exact le_rfl) ha
  have hAccA := fun N_o hNo opk k j o hd hk ha => arm_acc_all (B0 := B0) h hN0 hNT s N_o hNo opk (k, j, o, hdrV hd) qt (hOnB hk) ha
  rw [shcr1KeyKindHandlePostCH_dispatch_eq S b, shcr1KeyKindHandlePreCH_dispatch_eq S b]
  cases t with
  | initPrin u => kL hL dP dR 1 (shcrInitPrin1KeyLeg 0) (cert_initPrin f.M_on) ok_leg1 c0 (hF1 s1 u)
  | corruptIK u => kL hL dP dR 2 (shcrCorruptLeg 0) (cert_corrupt f.M_on) ok_leg2 c1 (hF1 s1 u)
  | genSPK u j => kL hL dP dR 6 (shcrActiveGenSpkLeg kiS0 0) (cert_genSpk S f.M_on) ok_leg3 c2 (hF2 s1 s2 u j)
  | genOPK u j o => kL hL dP dR 1 (shcrGenOpkLeg 0) (cert_genOpk f.M_on) ok_leg4 c3 (hF3 s1 s2 s3 u j o)
  | initiateOPK u i bu =>
    have hA := hInitA S.N_send_opk s5 true u i bu rfl hqL.2.2
    exact ⟨dispatchKeyIndQ_elim _ dP s _ hA.1, dispatchKeyIndQ_elim _ dR s _ hA.2⟩
  | initiateNoOPK u i bu =>
    have hA := hInitA S.N_send_no_opk s6 false u i bu rfl hqL.2.2
    exact ⟨dispatchKeyIndQ_elim _ dP s _ hA.1, dispatchKeyIndQ_elim _ dR s _ hA.2⟩
  | acceptOPK k j o hd => kiGo dP dR (hAccA S.N_opk s3 true k j o hd rfl hqL.2.2.2)
  | acceptNoOPK k j l hd => kiGo dP dR (hAccA S.N_no_opk s4 false k j l hd rfl hqL.2.2.2)
  | testSession sid => kL hL dP dR 6 (shcrTestLeg 0) (cert_test f.M_on) ok_leg9 c8 (sPay sid)
  | roQuery sec =>
      kiGo dP dR (armAll_of_relArm (arm_roArmK_rel S f.roCap sec s qt) (Nat.zero_add _).le trivial
        (postAll_of_2g h hN0 hNT (⟨0, 1⟩ : BLin) [.hCap, .hCap] polyRo (roArm2G f.roCap) (roArm2G 0)
          sec s le_rfl (kiBotB (PB 192) sec hqL) rfl trivial
          (cert_roArm2 f.roCap) (erase_roArm2G f.roCap) ok_ro (capsOK_2g S b false).2.2.2.2))
  | revealDhSecrets => kL hL dP dR 0 (shcrRevDhLeg 0) (cert_revDh f.M_on) ok_leg11 c10 ⟨trivial, Nat.zero_le _, trivial, trivial⟩
  | revealSessionKey sid => kL hL dP dR 4 (shcrRevSessLeg 0) (cert_revSess f.M_on) ok_leg12 c11 (sPay sid)
  | registerKey sk => kL hL dP dR 0 shcrRegKeyLeg cert_regKey ok_leg13 c12 ⟨trivial, Nat.zero_le _, kiBotB (PB 32) sk hqL, trivial⟩
  | revealSpkSk u j => kL hL dP dR 2 (shcrRevSpkLeg 0) (cert_revSpk f.M_on) ok_leg14 c13 (hF2 s1 s2 u j)

private theorem baseSamp_sub {w : ℕ} (hw0 : 0 < w) (s : pqAuthPrimIface.smp.Samp)
    (x : (pqAuthPrimIface.smp.sDom s).denote) :
    support (pqBaseSampFn w hw0 s x) ⊆ support (pqAuthPrimIface.smp.samp s x) :=
  (OracleComp.support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)).subset

private theorem lift_reSamp_fits {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) {Γ : KiCtx} {t : KiTy} (c : KiC Γ t)
    (hR : QueriesIn (AuthPTagInRange tightWidths) (pqPrimToAuthC c)) (ρ : Env Γ) {N : ℕ}
    (hc : CRes w N c ρ) : compFitsW (I := kiPrJ w hw0) w sEnc KiAns0 (kiLift hw0 c) ρ :=
  compFitsW_canonAuthPrimReSamp_const (pqBaseSampFn w hw0) (baseSamp_sub hw0) tightWidths keyIndAnsCap
    h.widenRoom_valLev.1 h.widenRoom_valLev.2 (pqPrimToAuthC c) hR ρ hc.1 hc.2.1

private theorem gsupp_reSamp_canonX_sub {w : ℕ} (hw0 : 0 < w) {Γ : KiCtx} {t : KiTy}
    (c : KiC Γ t) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) KiAns0
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) ρ)) :
    v ∈ GsA kiRawAns c ρ := by
  dsimp only [GsA, cXP]
  rw [canonX_eq_canonAuthPrimC]
  exact gsupp_reSampC_subset (I := pqAuthPrimIface) (pqBaseSampFn w hw0) (baseSamp_sub hw0) kiRawAns _ ρ hv

private theorem hon_of_reSamp {w : ℕ} (hw0 : 0 < w) {Γ : KiCtx} {t : KiTy}
    (c : KiC Γ t) (ρ : Env Γ) {v : t.denote}
    (hv : v ∈ supportWhere (kiHonPull hw0)
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) ρ)) :
    v ∈ GsA kiRawHonestAns c ρ := by
  dsimp only [GsA, cXP]
  rw [canonX_eq_canonAuthPrimC]
  exact supportWhere_reSampC_sub_gsupp_hon hw0 (canonAuthPrimC tightWidths (pqPrimToAuthC c))
    (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) c) ρ hv

private theorem clampFixed_pair_fits {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (k₁ k₂ : ℕ+) {Γ : KiCtx} (v : Var Γ (.prod (PB k₁) (PB k₂)))
    (ρ : Env Γ) (hy : (MainSecurity.BitCodec.encode (ρ.get v)).length ≤ keyIndNIO n) :
    exprFitsW w sEnc (clampFixedE (.prod (PB k₁) (PB k₂)) (.var v)) ρ ∧
    ValFitsW w sEnc (.prod (PB k₁) (PB k₂)) (clampFixedVal (.prod (PB k₁) (PB k₂)) (ρ.get v)) := by
  have hlen := pair_bytes_len_le_of_encode hy
  have htk : ∀ (k : ℕ+) (xs : Bytes), xs.length ≤ keyIndNIO n →
      ValFitsW w (sEnc (S := pqAtomicSig)) (PB k) (xs.take k.val) ∧
      Fits w (opFitsK * w * (pqAtomicOps.ioW (.pbytesTakeK k k) xs + 1)) := fun k xs hxs =>
    have := (List.length_take_le' k.val xs).trans hxs
    ⟨by change Fits w (sEnc (S := pqAtomicSig) (.pbytes k) (xs.take k.val)).length
        rw [AuthGapDhReach.sEnc_pbytes_len]; exact fits_mono (by omega) h.widenRoom_nIO.2,
     fits_mono (Nat.mul_le_mul_left (opFitsK * w) (by
       change ((xs.length + 31) / 32 + 1) + (((xs.take k.val).length + 31) / 32 + 1) + 1 ≤ _
       have := Nat.div_le_div_right (c := 32) (show xs.length + 31 ≤ keyIndNIO n + 31 by omega)
       have := Nat.div_le_div_right (c := 32) (show (xs.take k.val).length + 31 ≤ keyIndNIO n + 31 by omega)
       omega)) h.widenRoom_nIO.1⟩
  have ht1 := htk k₁ (ρ.get v).1 hlen.1; have ht2 := htk k₂ (ρ.get v).2 hlen.2
  exact ⟨⟨⟨trivial, ht1.1, ht1.2⟩, ⟨trivial, ht2.1, ht2.2⟩⟩, ⟨ht1.1, ht2.1⟩⟩

private theorem clampPhase3_fits {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) {t₀ t₁ out : KiTy} (c : KiC [t₀, t₁, .prod (PB 32) (PB 1568)] out)
    (v₀ : t₀.denote) (v₁ : t₁.denote) (y : Bytes × Bytes) (hy : kiIn2 S n y)
    (hc : CRes w N c (.cons v₀ (.cons v₁ (.cons (cl3 y) .nil)))) :
    CRes w N (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) := by
  have hCl := clampFixed_pair_fits h 32 1568 (.succ (.succ .zero) : Var [t₀, t₁, .prod (PB 32) (PB 1568)] _)
    (.cons v₀ (.cons v₁ (.cons y .nil))) hy
  unfold clampPhase3
  simp only [show needsClamp (.prod (PB 32) (PB 1568)) = true from rfl, ↓reduceIte]
  exact cres_bind_ret hCl.1 (clampFixedE_eval _ _ _ ▸ hCl.2) (cres_ren renClamp3
    (ρ := .cons v₀ (.cons v₁ (.cons (cl3 y) .nil)))
    (fun | .zero | .succ .zero => rfl | .succ (.succ .zero) => (clampFixedE_eval _ _ _).trans rfl
         | .succ (.succ (.succ v)) => nomatch v) hc)

private theorem gsupp_reSamp_canonX_clamp3 {w : ℕ} (hw0 : 0 < w) {t₀ t₁ out : KiTy}
    (c : KiC [t₀, t₁, .prod (PB 32) (PB 1568)] out) (v₀ : t₀.denote) (v₁ : t₁.denote)
    (y : Bytes × Bytes) {v : out.denote}
    (hv : v ∈ gsupp (kiPrJ w hw0) KiAns0
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 c))))
        (.cons v₀ (.cons v₁ (.cons y .nil))))) :
    v ∈ GsA kiRawAns c (.cons v₀ (.cons v₁ (.cons (cl3 y) .nil))) := by
  have hv1 := gsupp_reSamp_canonX_sub hw0 (clampPhase3 c) (.cons v₀ (.cons v₁ (.cons y .nil))) hv
  dsimp only [GsA, cXP] at hv1 ⊢
  rwa [pqPrimToAuthC_clampPhase3, canonX_clampPhase3, wireEval_clampPhase3] at hv1

theorem kiShcr_fitsW_and_reach_init {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) {x : Bytes × Bytes}
    (hx : ((kiShcrW S).cIn₁.encode x).length ≤ keyIndNIO n) :
    compFitsW w sEnc (KiAns hw0) (kiShcrRd S b hw0).init (.cons x .nil) ∧
    ∀ v ∈ kiShcrGs hw0 (kiShcrRd S b hw0).init (.cons x .nil),
      BShpOK L_ki KiSt stShpRaw v.2 ∧ BShpOK L_ki KiSt stShpHon v.2 ∧ LNLe (kiShcrNBase S b + 40000) KiSt v.2 := by
  set N1 := kiShcrNBase S b + 40000
  have hNtop : N1 ≤ kiShcrNTop S b := by unfold N1 kiShcrNTop; omega
  let StT := embedTy KiShcrSt; let x' := clampFixedVal (.prod (PB 1568) (PB 3168)) x
  let mkSt := fun bb tb sIdx => (((bb, ([], ([], ([], ([], ([], ([], ([], ([], ([], [])))))))))),
    (tb, (x'.1, (x'.2, (0, ([], ([], (sIdx, x'.1)))))))) : StT.denote)
  let CP := fun {Γ : KiCtx} (c : KiC Γ (.prod .unit StT)) (ρ : Env Γ) =>
    CRes w N1 c ρ ∧ ∀ u ∈ gsupp pqAuthPrimIface KiAns0 (wireEval (pqPrimToAuthC c) ρ),
      BShpOK L_ki StT stShpRaw.1 u.2 ∧ BShpOK L_ki StT stShpHon.1 u.2
  have hSmpI : ∀ {Γ : KiCtx} (m : ℕ) (ρ : Env Γ), m ≤ kiShcrNBase S b →
      CRes w N1 (mapSampCast tlPrimKeyInd (SignalPqxdh.LegacyCosted.PSamp.index m)) ρ := fun m ρ hm =>
    have hs : ∀ y ∈ support (_root_.ReductionDsl.sampleIndex m), NatLN N1 .nat y ∧ ValFitsW w (sEnc (S := pqAtomicSig)) .nat y :=
      fun y hy => have := AuthMkSimDynXHooks.sampleIndex_le m y hy
        ⟨by show y ≤ N1; dsimp only [N1]; omega, fits_mono (by omega) h.fits_kiShcrNTop⟩
    ⟨trivial, ⟨trivial, fun y hy => (hs y hy).2⟩, fun y hy =>
      hs y ((RoBothAvlReach.gsupp_coins_eq (I := pqAuthPrimIface) KiAns0 _).subset hy)⟩
  have hSmpB : ∀ {Γ : KiCtx} (ρ : Env Γ), CRes w N1 (mapSampCast tlPrimKeyInd .bool) ρ :=
    fun _ => ⟨trivial, ⟨trivial, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩
  have hBnd := fun {Γ : KiCtx} {A : KiTy} {c : KiC Γ A} {k : KiC (A :: Γ) (.prod .unit StT)} {ρ : Env Γ}
      (hc : CRes w N1 c ρ) (hk : ∀ a, NatLN N1 A a → ValFitsW w sEnc A a → CP k (.cons a ρ)) =>
    (⟨cres_bind hc fun a ha hv => (hk a ha hv).1, fun u hu =>
      let ⟨a, ha, hu'⟩ := mem_gsupp_bind_inv_ki KiAns0 hu
      (hk a (hc.2.2 a ha).1 (hc.2.2 a ha).2).2 u hu'⟩ : CP (.bind c k) ρ)
  have h0Fit : Fits w 0 := fits_mono (Nat.zero_le _) h.fits_kiShcrNTop
  have hSent : keyIndSentinel S b ≤ N1 := by unfold keyIndSentinel N1 kiShcrNBase; omega
  have hSentFit : Fits w (keyIndSentinel S b) := fits_mono (by omega) h.fits_kiShcrNTop
  have hRetSt := fun {Γ : KiCtx} {e : KiE Γ (.prod .unit StT)} {ρ : Env Γ} {bb tb sIdx}
      (he : e.eval ρ = ((), mkSt bb tb sIdx)) (htb : NatLN N1 (.opt (.prod .nat .nat)) tb)
      (hsIdx : sIdx ≤ N1) (hfit : compFitsW w sEnc KiAns0 (pqPrimToAuthC (.ret e)) ρ) =>
    have hnil : ∀ {t : KiTy}, NatLN N1 (.list t) [] := ⟨Nat.zero_le _, fun _ h => nomatch h⟩
    have hln : NatLN N1 StT (mkSt bb tb sIdx) :=
      ⟨⟨trivial, hnil, hnil, hnil, hnil, hnil, hnil, hnil, hnil, hnil, hnil⟩,
       htb, trivial, trivial, Nat.zero_le _, hnil, hnil, hsIdx, trivial⟩
    let mkB := fun a1 a2 a3 => init_shcrSt_bShpOK a1 a2 a3 bb tb sIdx x'.1 x'.2 (List.length_take_le _ _) (List.length_take_le _ _)
    have hR := mkB 14563 14563 14563
    have hVF := vf_of_lev h hNtop (Bool.and_eq_true_iff.1 capOk_stRaw).1
      (valLev_of_bShp StT stShpRaw.1 _ (Bool.and_eq_true_iff.1 noFin_st).1 hR) hln
    (⟨⟨trivial, hfit, fun _ hu => (mem_gsupp_pure_ki hu).trans he ▸ ⟨⟨trivial, hln⟩, ⟨trivial, hVF⟩⟩⟩,
      fun _ hu => (mem_gsupp_pure_ki hu).trans he ▸ ⟨hR, mkB 64 1568 3168⟩⟩ : CP (.ret e) ρ)
  have hBase0 : CP (mapComp tlPrimKeyInd (shcr1KeyKindBaseInit S b)) (.cons x' .nil) := by
    dsimp only [shcr1KeyKindBaseInit]; split_ifs
    · dsimp only [mapComp, mapExpr, emptyStE, scMk, sBool, bindV, v]
      exact hBnd (hSmpB _) fun _ _ _ =>
        hRetSt rfl trivial hSent (by simp [compFitsW, pqPrimToAuthC, exprFitsW, h0Fit, hSentFit])
    · dsimp only [mapComp, mapExpr, emptyStE, scMk, sBool, sIndex, bindV, v]
      exact hBnd (hSmpI _ _ (le_trans (le_max_left _ _) (le_max_left _ _))) fun _ hi1 _ =>
        hBnd (hSmpI _ _ (le_trans (le_max_right _ _) (le_max_left _ _))) fun _ hi2 _ =>
          hBnd (hSmpB _) fun _ _ _ =>
            hRetSt rfl ⟨hi1, Nat.zero_le _⟩ hi2 (by simp [compFitsW, pqPrimToAuthC, exprFitsW, h0Fit])
  have hE0 : CRes w N1 (.ret (emptyRoAvlE (Γ := []))) .nil :=
    fits_of_kiOkC h .nil [] (.ret emptyRoAvlE) (.ret emptyRoAvlE) .nil rfl ok_empAvl trivial trivial trivial le_rfl hNtop
  have hEA := hE0.2.2 _ ((RoBothAvlReach.mem_gsupp_pure_iff KiAns0).mpr rfl)
  have hCl := clampFixed_pair_fits h 1568 3168 (.zero : Var [.prod (PB 1568) (PB 3168)] _) (.cons x .nil) hx
  have hClF : CRes w N1 (clampPhase1 (shcr1KeyKindInitC S b)) (.cons x .nil) := by
    unfold clampPhase1; simp only [show needsClamp (.prod (PB 1568) (PB 3168)) = true from rfl, ↓reduceIte]
    exact cres_bind_ret hCl.1 (clampFixedE_eval _ _ _ ▸ hCl.2)
      (cres_ren renClamp1 (fun | .zero => (clampFixedE_eval _ _ _).trans rfl | .succ v => nomatch v)
        (cres_bind hBase0.1 fun _ hu hvf => cres_pure
          ⟨trivial, trivial, (exprFitsW_rename w sEnc (emptyRoAvlE (Γ := [])) (fun v => nomatch v) .nil _ (fun v => nomatch v)).mpr hE0.2.1⟩
          ⟨trivial, hu.2, hEA.1⟩ ⟨trivial, hvf.2, hEA.2⟩))
  refine ⟨canonKiShcrHR2_init_eq S b hw0 ▸ lift_reSamp_fits h hw0 _ (shcrKH_clampPhase1_inRange S b) _ hClF, fun res hv => ?_⟩
  have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap _ (shcrKH_clampPhase1_inRange S b) (.cons x .nil) hv
  have hLN := (hClF.2.2 res ((gsupp_pqPrimToAuthC KiAns0 _ _).symm ▸ hv0)).1.2
  rw [wireEval_clampPhase1] at hv0; obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki _ hv0
  have huB := hBase0.2 u ((gsupp_pqPrimToAuthC KiAns0 _ _).symm ▸ hu)
  rw [mem_gsupp_pure_ki hv'] at hLN ⊢
  exact ⟨⟨huB.1, init_roAvl_bShpOK 14563 14563 14563 _⟩, ⟨huB.2, init_roAvl_bShpOK 64 1568 3168 _⟩, hLN⟩

theorem kiShcr_fitsW_and_reach_cd {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    {s : KiSt.denote} (hsR : BShpOK L_ki KiSt stShpRaw s) (hsLN : LNLe N KiSt s) (c : Bool) :
    compFitsW w sEnc (KiAns hw0) (kiShcrRd S b hw0).chDone (.cons s (.cons c .nil)) ∧
    ∀ ch ∈ kiShcrGs hw0 (kiShcrRd S b hw0).chDone (.cons s (.cons c .nil)), ch.length ≤ 118077 := by
  have hQ := (shcrKH_toAuth_inRange S b).chDone
  have h0 := fits_of_kiOkC h (.cons stShpRaw (.cons (t := .bool) () .nil)) [] shcrKindChDoneC shcrKindChDoneC
    (.cons s (.cons c .nil)) rfl ok_cd trivial ⟨stRaw_lev hsR, trivial, trivial⟩ ⟨hsLN, trivial, trivial⟩ hN0 hNT
  refine ⟨canonKiShcrHR2_cd_eq S b hw0 ▸ lift_reSamp_fits h hw0 _ hQ _ h0, fun ch hch => ?_⟩
  have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap shcrKindChDoneC hQ (.cons s (.cons c .nil)) hch
  have hw : wireEval shcrKindChDoneC (.cons s (.cons c .nil)) = pure s.1.2.2.1 := by
    dsimp only [shcrKindChDoneC, runAt2, wireEval]
    rw [pure_bind, pure_bind]
    exact (wireEval_rename (mapComp tlPrimKeyInd shcrChDoneLeg) ren2 (.cons s.1 (.cons c .nil)) _
      (fun | .zero | .succ .zero => rfl)).trans rfl
  exact (mem_gsupp_pure_ki (hw ▸ hv0) ▸ hsR.1.2.2.1).trans (by decide)

theorem kiShcr_phase_fin {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    {s : KiSt.denote} (hsR : BShpOK L_ki KiSt stShpRaw s) (c : Bool) (y : Bytes × Bytes) :
    rawDX w (shcrKindFinishC (keyIndCoreFuels S b).M_on) (.cons s (.cons c (.cons (cl3 y) .nil))) ≤
      polyFin.eval (kiAuthF S b) 0 L_ki ∧
    (LNLe N KiSt s → kiIn2 S n y →
      compFitsW w sEnc (KiAns hw0) (kiShcrRd S b hw0).finish (.cons s (.cons c (.cons y .nil))) ∧
      ∀ o ∈ kiShcrGs hw0 (kiShcrRd S b hw0).finish (.cons s (.cons c (.cons y .nil))), o.length ≤ 118077) := by
  let M := (keyIndCoreFuels S b).M_on
  let cf := shcrKindFinishC M
  let ρc : Env [KiSt, .bool, .prod (PB 32) (PB 1568)] := .cons s (.cons c (.cons (cl3 y) .nil))
  have hFC := finC_caps_erase M
  have hCaps : CapsOK (kiAuthF S b) 0 (compLoopCaps (cXP cf) ++ []) [.kOn] := by
    rw [List.append_nil, compLoopCaps_canonX, compLoopCaps_pqPrimToAuthC, hFC.2]
    exact ⟨le_rfl, trivial⟩
  have hCP := (kiCS h (cert_finish M) hCaps ρc).1 ⟨hsR, trivial, clamp3_hyShp y, trivial⟩
  have hEq := canonKiShcrHR2_fin_eq S b hw0
  refine ⟨hCP.1, fun hsLN hy => ?_⟩
  have h0 := fits_of_kiOkC h (.cons stShpRaw (.cons (t := .bool) () (.cons cl3Shp .nil))) [.kOn] cf (shcrKindFinishC 0) ρc
    hFC.1 ok_fin (hFC.2 ▸ ⟨le_rfl, trivial⟩) ⟨stRaw_lev hsR, trivial, valLev_of_bShp _ _ _ rfl (clamp3_hyShp y), trivial⟩
    ⟨hsLN, trivial, ⟨trivial, trivial⟩, trivial⟩ hN0 hNT
  exact ⟨hEq ▸ lift_reSamp_fits h hw0 _ (shcrKH_clampPhase3_finish_inRange S b) _ (clampPhase3_fits h cf s c y hy h0),
    fun o ho => (hCP.2 o (gsupp_reSamp_canonX_clamp3 hw0 cf s c y (hEq ▸ ho))).trans (by decide)⟩

theorem kiShcr_phase_res {S : Setup} {b : QueryBudget} {w n N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) (hN0 : kiShcrNBase S b ≤ N) (hNT : N + 40000 ≤ kiShcrNTop S b)
    (s : KiSt.denote) (pv : (embedTy KiPause).denote) (y : Bytes × Bytes) :
    (BShpOK L_ki KiSt stShpRaw s → BShpOK L_ki _ (kiPauseShp 14563) pv →
      rawDX w (resume2G S (keyIndCoreFuels S b).M_on (keyIndCoreFuels S b).roCap)
          (.cons s (.cons pv (.cons (cl3 y) .nil))) ≤ polyResume.eval (kiAuthF S b) 0 L_ki ∧
      (LNLe N KiSt s → LNLe N _ pv → kiIn2 S n y →
        compFitsW w sEnc (KiAns hw0) (kiShcrRd S b hw0).resume (.cons s (.cons pv (.cons y .nil))) ∧
        ∀ v ∈ kiShcrGs hw0 (kiShcrRd S b hw0).resume (.cons s (.cons pv (.cons y .nil))),
          PostRaw S v ∧ LNLe (N + 40000) KiSt v.2)) ∧
    (BShpOK L_ki KiSt stShpHon s → BShpOK L_ki _ (kiPauseShp 64) pv →
      ∀ v ∈ supportWhere (kiHonPull hw0) (wireEval (kiShcrRd S b hw0).resume (.cons s (.cons pv (.cons y .nil)))),
        PostHon S v) := by
  let f := keyIndCoreFuels S b
  let cR := shcr1KeyKindResumeCH S b
  let ρc : Env [KiSt, embedTy KiPause, .prod (PB 32) (PB 1568)] := .cons s (.cons pv (.cons (cl3 y) .nil))
  let ρy : Env [KiSt, embedTy KiPause, .prod (PB 32) (PB 1568)] := .cons s (.cons pv (.cons y .nil))
  have hResEq := shcr1KeyKindResumeCH_eq_resume2G S b
  have hEq := canonKiShcrHR2_res_eq S b hw0
  have hQR := shcrKH_clampPhase3_resume_inRange S b
  have hCP := kiCS h (cert_resume S f.M_on f.roCap) (capsOK_2g S b false).2.2.2.1 ρc
  refine ⟨fun hsR hpR => let ⟨hdx, hgs⟩ := hCP.1 ⟨hsR, hpR, clamp3_hyShp y, trivial⟩
      ⟨hdx, fun hsLN hpLN hy =>
        let hBody := fits_of_kiOkC h (.cons stShpRaw (.cons (kiPauseShp 14563) (.cons cl3Shp .nil)))
          csResume (resume2G S f.M_on f.roCap) (resume2G kiS0 0 0) ρc (erase_resume2G S f.M_on f.roCap) ok_resume
          (caps_cXP (capsOK_2g S b false).2.2.2.1)
          ⟨stRaw_lev hsR, valLev_of_bShp (embedTy KiPause) (kiPauseShp 14563) pv (by decide +kernel) hpR,
           valLev_of_bShp _ _ _ rfl (clamp3_hyShp y), trivial⟩ ⟨hsLN, hpLN, ⟨trivial, trivial⟩, trivial⟩ hN0 hNT
        ⟨hEq ▸ lift_reSamp_fits h hw0 _ hQR _ (clampPhase3_fits h _ s pv y hy (hResEq.symm ▸ hBody)), fun v hv => by
          have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap _ hQR ρy hv
          rw [wireEval_clampPhase3, ← gsupp_pqPrimToAuthC KiAns0, hResEq] at hv0
          have hvB := hgs v (hResEq ▸ gsupp_reSamp_canonX_clamp3 hw0 cR s pv y (hEq ▸ hv))
          exact ⟨⟨resp14563 v.1 hvB.1, hvB.2⟩, (hBody.2.2 v hv0).1.2⟩⟩⟩,
    fun hsH hpH v hv => by
      have hv1 := hon_of_reSamp hw0 (clampPhase3 cR) ρy (hEq ▸ hv)
      dsimp only [GsA, cXP, cR] at hv1
      rw [pqPrimToAuthC_clampPhase3, canonX_clampPhase3, wireEval_clampPhase3, hResEq] at hv1
      have hvB := hCP.2 ⟨hsH, hpH, clamp3_hyShp y, trivial⟩ v hv1
      exact ⟨resp64 v.1 hvB.1, hvB.2⟩⟩

abbrev PhaseH {w : ℕ} (hw0 : 0 < w) (N B0 : ℕ) {R : KiTy} (RawOut HonOut : R.denote → Prop)
    {Γ : KiCtx} (c : KiC Γ R) (cL : Comp pqAtomicOps (kiPrJ w hw0) Γ R) (ρ : Env Γ) (s : KiSt.denote) : Prop :=
  (BShpOK L_ki KiSt stShpRaw s → rawDX w c ρ ≤ B0 ∧
    (LNLe N KiSt s → compFitsW w sEnc (KiAns hw0) cL ρ ∧
      ∀ v ∈ kiShcrGs hw0 cL ρ, RawOut v ∧ LNLe (N + 40000) R v)) ∧
  (BShpOK L_ki KiSt stShpHon s → ∀ v ∈ supportWhere (kiHonPull hw0) (wireEval cL ρ), HonOut v)

theorem kiShcr_phase_handle_both {S : Setup} {b : QueryBudget} {w n nQ N : ℕ}
    (h : KiShcrWidthHyps S b w n) (hw0 : 0 < w) (hnQ : nQ ≤ 2 ^ 20) (hN0 : kiShcrNBase S b ≤ N)
    (hNT : N + 40000 ≤ kiShcrNTop S b) (s : KiSt.denote) {t : KeyIndQuery S}
    (hq : ((keyIndGame S).encQ t).length ≤ nQ) :
    let B0 := if (keyIndGame S).kind t = 0 then polyPre.eval (kiAuthF S b) 0 L_ki + 25000
      else polyRo.eval (kiAuthF S b) 0 L_ki
    let ρ : Env [KiSt, KiQ S] := .cons s (.cons (kiQArg S t) .nil)
    let Rd := kiShcrRd S b hw0
    PhaseH hw0 N B0 (PostRaw S) (PostHon S) (shcr1KeyKindHandlePostCH S b) Rd.handlePost ρ s ∧
    PhaseH hw0 N B0 (PreRaw S) (PreHon S) (shcr1KeyKindHandlePreCH S b) Rd.handlePre ρ s := by
  obtain ⟨hPost, hPre⟩ := handle_all_both h hnQ hN0 hNT s hq
  have hL := fun {R B0 RawOut HonOut} {c : KiC [KiSt, KiQ S] R} {cL : Comp pqAtomicOps (kiPrJ w hw0) [KiSt, KiQ S] R} {ρ}
      (heq : cL = reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC c))) hR
      (hA : ArmAll w N B0 RawOut HonOut c ρ s) =>
    (⟨fun hsR => let ⟨hdx, hgs, hcr⟩ := hA.1 hsR
       ⟨hdx, fun hsLN => let hF := hcr hsLN
         ⟨heq ▸ lift_reSamp_fits h hw0 _ hR _ hF, fun v hv =>
           let hv' := heq ▸ hv
           ⟨hgs v (gsupp_reSamp_canonX_sub hw0 _ _ hv'),
            (hF.2.2 v ((gsupp_pqPrimToAuthC KiAns0 _ _).symm ▸
              gsupp_canonKiPrim_subset hw0 keyIndAnsCap _ hR _ hv')).1⟩⟩⟩,
      fun hsH v hv => hA.2 hsH v (hon_of_reSamp hw0 _ _ (heq ▸ hv))⟩ : PhaseH hw0 N B0 RawOut HonOut c cL ρ s)
  exact ⟨hL (canonKiShcrHR2_post_eq S b hw0) (shcrKH_toAuth_inRange S b).handlePost hPost,
    hL (canonKiShcrHR2_pre_eq S b hw0) (shcrKH_toAuth_inRange S b).handlePre hPre⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrFits
