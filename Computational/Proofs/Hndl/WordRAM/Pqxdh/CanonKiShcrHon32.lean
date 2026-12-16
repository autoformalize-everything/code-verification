/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit

/-!
# 32-Byte Honest `shcr` Shape & Per-Query Budget Certification (`CanonKiShcrHon32`)

Untrusted, proof-side only (`std3` axioms only). Refines `PqCanonKiShcrCerts` to 32-byte honest
key shapes (`stShpHon32`, `respBShp32`, `kiHonestQOut32`) and combines them with
`CanonKiHonAt.compSmallB` to certify `kiShcr_honestStep32_at`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Comp Env Expr Iface PB Ty Var bundleT bundleV drKeyT hdrT hdrV keyIndRT
  pqAtomicOps pqAtomicSig pqKeyIndCodec pqPrimIface sidT sidV)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup)
open _root_.SignalPqxdh.Costed (pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (SCS accQTy bindV initQTy initRecTy
  keyIndRespEntryTy keyIndSessionEntryTy keyIndStateTy opkEntryTy pauseTy principalEntryTy recvRecTy
  sessionIdTy shcrStTy spkBundleEntryTy)
open Computational.Proofs.SignalPqxdh.AtomicLift (aop compRename embedTy exprRename exprRename_eval
  finSidToNatExpr mapComp tlPrimKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindBaseInit
  shcr1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcr1KeyKindHandlePostCH shcr1KeyKindHandlePreCH shcr1KeyKindResumeCH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (accPayToNatE dispatchKeyIndQ finPairToNatE finTripleToNatE initPayToNatE keyIndCoreFuels ren2
   ren3 ren4 ren5 roAvlTy roShadowQueryC runAt2 runAt3 runAt4 runAt5 shcrAccMidTy shcrActiveGenSpkLeg
   shcrCorruptLeg shcrGenOpkLeg shcrInitMidTy shcrInitPrin1KeyLeg shcrKindStTy shcrLiftLegArmK
   shcrRegKeyLeg shcrRevDhLeg shcrRevSessLeg shcrRevSpkLeg shcrRoArmK shcrTestLeg wkRen1 wkTop3)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
  (shcrAccArmPostKH shcrInitArmPostKH shcrInitArmPreKH)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCkSimStepDynXCore (auCkSOut)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGdhInitSplit (wireEval_clampPhase1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK CompHooks DXRes
  EnvBShp EnvBShpOK FuelPoly LoopCapTag OpHook baseOK compLoopCaps evalCompDXG evalExprDXG
  exprLoopCaps popCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok capShp
  sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (BShp.le_ok CapsOK CompHooksOK
  evalCompDXG_sound)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC mapQueryComp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiSigStepXCore (KeyIndRespShort
  keyIndResp_encode_len_le_18000)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedVal clampPhase1 clampPhase3
  needsClamp pqPrimToAuthC_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrArms (L_ki
  bShpOK_bytesBot_of_leafLen canonX_compRename canonX_eq_canonAuthPrimC init_roAvl_bShpOK
  init_shcrSt_bShpOK isKiCapTag keyIndQ_respLeaf116508 mem_gsupp_bind_inv_ki mem_gsupp_pure_ki
  supportWhere_reSampC_sub_gsupp_hon wireEval_canonX_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (accArmPost2G bytesBot canonX
  csAccPost csInitPost csInitPre csResume eraseLoopsC eraseLoopsC_canonX eraseLoopsC_pqPrimToAuthC
  eraseLoopsE erase_accArmPost2G erase_initArmPost2G erase_initArmPre2G erase_resume2G erase_roArm2G
  evalCompDXG_eraseLoopsC initArmPost2G initArmPre2G kiHonestSiteD kiPauseShp kiRawHonestAns kiS0
  kiShcrStShp resume2G roArm2G)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (kiShcr_hw0 queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  gsupp_canonKiPrim_subset kiShcr_noDh_post kiShcr_noDh_pre kiShcr_noDh_res
  shcrKH_clampPhase1_inRange wireEval_clampPhase3)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal (KiHonPull)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrRespFit (canonKiShcrHR2_post_eq
  canonKiShcrHR2_pre_eq canonKiShcrHR2_res_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt (SmallTagKeyIndResp compSmallB
  compSmallB_hom compSmallB_mapQueryComp exprSmallB exprSmallCore hasKiR hasKiR_shcrSt
  hybridShcrAnsBudget isSmallKeyIndQuery keyIndRespShort_encode_len_le_hybrid
  smallRespVal_of_not_hasKiR smallTag_of_compSmallB_prod)

private abbrev PrimC := Comp pqAtomicOps pqPrimIface
private abbrev AuthEval {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : PrimC Γ t) (ρ : Env Γ) :=
  wireEval (canonX (pqPrimToAuthC c)) ρ
private abbrev HonSupp {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : PrimC Γ t) (ρ : Env Γ) :=
  gsupp pqAuthPrimIface kiRawHonestAns (AuthEval c ρ)
private abbrev QEnv (S : Setup) {A : Ty pqAtomicSig} (a : A.denote)
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q] :=
  .cons a (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))

/-! ## §1. `compSmallB` Preservation Under `eraseLoopsC` & `canonX ∘ pqPrimToAuthC` -/

private theorem exprSmallCore_eraseLoopsE :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (tail : Option ℕ) (e : Expr pqAtomicOps Γ t),
      exprSmallCore tail (eraseLoopsE e) = exprSmallCore tail e := by
  intro Γ t tail e; induction e generalizing tail with
  | var _ | unit | bool _ | nat _ | none | nil | op _ _ | add _ _ | sub _ _ | mulK _ _ | divK _ _
  | modK _ _ | lt _ _ | eqN _ _ | and _ _ | not _ | len _ | findB _ _ _ | anyB _ _ _ | mapB _ _ _
  | foldrB _ _ _ _ => cases tail <;> simp [exprSmallCore, eraseLoopsE]
  | fst _ ih | snd _ ih | some _ ih | inl _ ih | inr _ ih | tconst _ ih | take _ _ _ ih | tget _ _ ih _ =>
      cases tail <;> simp [exprSmallCore, eraseLoopsE, ih]
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | ite _ _ _ _ ih1 ih2
  | tset _ _ _ ih1 _ ih2 | letE _ _ ih1 ih2 => cases tail <;> simp [exprSmallCore, eraseLoopsE, ih1, ih2]
  | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
      cases tail <;> simp [exprSmallCore, eraseLoopsE, ih1, ih2, ih3]

private theorem compSmallB_eraseLoopsC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSmallB (eraseLoopsC c) = compSmallB c := by
  intro Γ t c; induction c with
  | ret _ =>
      unfold compSmallB
      split_ifs <;> [rfl; simp only [eraseLoopsC, exprSmallB, exprSmallCore_eraseLoopsE]]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 =>
      unfold compSmallB
      split_ifs <;> [rfl; simp only [eraseLoopsC, ih1, ih2]]
  | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      unfold compSmallB
      split_ifs <;> [rfl; simp only [eraseLoopsC, exprSmallB, exprSmallCore_eraseLoopsE, ih1, ih2]]
  | sample _ _ | query _ _ | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => unfold compSmallB; split_ifs <;> rfl

private theorem compSmallB_canonX_prim {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : PrimC Γ t) (hc : compSmallB c = true) : compSmallB (canonX (pqPrimToAuthC c)) = true :=
  compSmallB_mapQueryComp _ _
    (compSmallB_hom pqPrimToAuthC (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) c hc)

/-! ## §2. 32-Byte Honest Shapes (`KiStHon32`, `KiPauseHon32`, `kiHonestCH32`) -/

private def kiHonestQOut32 : (g : pqAuthPrimIface.Tag) → BShp (pqAuthPrimIface.dom g) →
    Option (FuelPoly × BShp (pqAuthPrimIface.cod g))
  | .inl (.sigSign _), _ => some (.zero, ⟨64, 0⟩)
  | .inl .kemKeyGen, _ => some (.zero, (⟨1568, 0⟩, ⟨3168, 0⟩))
  | .inl .kemEncaps, _ => some (.zero, (⟨32, 0⟩, ⟨1568, 0⟩))
  | .inl _, _ => some (.zero, capShp 32 _)
  | .inr _, _ => none

private def kiHonestCH32 : CompHooks pqAuthPrimIface := ⟨auCkSOut, kiHonestQOut32⟩

private theorem kiHonestCH32_ok (F : AuthKindFuels) (M L : ℕ) :
    CompHooksOK F M L kiRawHonestAns kiHonestSiteD kiHonestCH32 := by
  refine ⟨fun s _ _ hr _ _ => ?_, fun g _ _ hr _ _ => ?_⟩
  · cases s with
    | bool =>
        simp only [kiHonestCH32, auCkSOut, Option.some.injEq] at hr; subst hr
        exact ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun _ _ => trivial⟩
    | index _ =>
        simp only [kiHonestCH32, auCkSOut, Option.some.injEq] at hr; subst hr
        exact ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun y hy => by
          have := sampleIndex_le _ y hy; show y ≤ _ + 0 * L; simpa using this⟩
    | base b =>
        simp only [kiHonestCH32, auCkSOut, Option.some.injEq] at hr; subst hr
        exact ⟨by simp [kiHonestSiteD, FuelPoly.eval, FuelPoly.const], fun _ _ => by cases b <;> trivial⟩
  · rcases g with pt | _
    · cases pt <;> (simp only [kiHonestCH32, kiHonestQOut32, Option.some.injEq] at hr; subst hr)
      all_goals (refine ⟨Nat.zero_le _, fun y hy => ?_⟩; dsimp only [kiRawHonestAns] at hy)
      case x25519 | x25519Base | pow8 | sigPkGen => show y.length ≤ 32 + 0 * L; omega
      case sigSign => show y.length ≤ 64 + 0 * L; omega
      case isCanonical | sigVerify => trivial
      case kemKeyGen => exact ⟨by show y.1.length ≤ 1568 + 0 * L; omega, by show y.2.length ≤ 3168 + 0 * L; omega⟩
      case kemEncaps => intro p hp; have := hy p hp; exact ⟨by show p.1.length ≤ 32 + 0 * L; omega, by show p.2.length ≤ 1568 + 0 * L; omega⟩
      case kemDecaps => intro p hp; have := hy p hp; show p.length ≤ 32 + 0 * L; omega
      case hkdfDerive96 => exact ⟨by show y.1.length ≤ 32 + 0 * L; omega, by show y.2.1.length ≤ 32 + 0 * L; omega, by show y.2.2.length ≤ 32 + 0 * L; omega⟩
    · simp [kiHonestCH32, kiHonestQOut32] at hr

private def respBShp32 : (t : Ty pqAtomicSig) → BShp t
  | .base (.pbytes m) | .base (.bytes m) =>
      if m.val = 1568 then ⟨1568, 0⟩ else if m.val = 64 then ⟨64, 0⟩ else ⟨32, 0⟩
  | .base _ => ⟨0, 0⟩
  | .nat => none
  | .prod t u | .sum t u => (respBShp32 t, respBShp32 u)
  | .opt t | .list t | .tbl t => respBShp32 t
  | .unit | .bool => ()

private def stShpHon32 : BShp shcrKindStTy :=
  let c0 : BLin := ⟨0, 0⟩; let c32 : BLin := ⟨32, 0⟩; let c64 : BLin := ⟨64, 0⟩
  let c1568 : BLin := ⟨1568, 0⟩; let c3168 : BLin := ⟨3168, 0⟩
  let cSecQ : BLin := ⟨32 + 5 * 32, 1⟩; let cQ : BLin := ⟨0, 1⟩; let cChosen : BLin := ⟨1568, 1⟩
  let dkShp : BShp (drKeyT (ℓ := 0) (Pt := Empty)) := bytesBot c32 _
  let sidShp : BShp (embedTy sessionIdTy) := bytesBot c0 _
  let hdrInitShp : BShp (hdrT (ℓ := 0) (Pt := Empty)) := (c32, (c32, (c0, (c0, (c0, c1568)))))
  let spkShp : BShp (embedTy (.prod (.prod .nat .nat) spkBundleEntryTy)) :=
    ((none, none), (c32, (c32, (c64, (c3168, (c1568, (c64, ())))))))
  let sessShp : BShp (embedTy keyIndSessionEntryTy) :=
    (sidShp, (none, (c32, (c32, (c32, (cQ, ((), ((), ((), (c32, ((), (dkShp, (dkShp, (hdrInitShp, ((), ())))))))))))))))
  let respShp : BShp (embedTy keyIndRespEntryTy) :=
    (sidShp, (c32, (c32, (c32, (c1568, (bytesBot cQ _, ((), (dkShp, (dkShp, ((), ()))))))))))
  let baseShp : BShp (embedTy keyIndStateTy) :=
    ((), (bytesBot c32 _, (spkShp, (bytesBot c32 _, (sessShp, (respShp,
      (bytesBot c0 _, (bytesBot c0 _, (bytesBot cQ _, ((cSecQ, dkShp), (⟨32, 1⟩, ⟨32, 1⟩)))))))))))
  let shcrShp : BShp (embedTy shcrStTy) :=
    (baseShp, ((none, none), (c1568, (c3168, (none, ((none, (sidShp, (cQ, (c1568, c32)))),
      ((none, (none, (none, (c1568, (c3168, (cQ, c32)))))), (none, cChosen))))))))
  (shcrShp, (none, (none, ((cSecQ, dkShp), (none, (none, none))))))

/-- 32-byte honest `shcr` state shape invariant. -/
def KiStHon32 (s : shcrKindStTy.denote) : Prop := BShpOK L_ki shcrKindStTy stShpHon32 s

/-- 32-byte honest `shcr` paused-state shape invariant. -/
def KiPauseHon32 (pv : (embedTy pauseTy).denote) : Prop := BShpOK L_ki _ (kiPauseShp 32) pv

private theorem keyIndRespShort_of_respBShp32 {r : (keyIndRT (ℓ := 0) (Pt := Empty)).denote}
    (hno : NoDhSecretsKeyInd r)
    (h32 : BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) r) :
    KeyIndRespShort r := by
  have hB : ∀ {k : ℕ+} {x : Bytes}, baseOK L_ki (.pbytes k) ⟨k.val, 0⟩ x → x.length ≤ k.val :=
    fun hx => by simpa [baseOK, BLin.eval] using hx
  rcases r with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _, _, _, opkB?, _, _, _⟩ | ⟨_, _, _, _, _, _⟩ |
    ⟨⟨_, _, _⟩, ⟨_, _, _, _, _, _⟩⟩ | ⟨⟩ | ⟨_, _, _⟩ | _ | _
  · trivial
  · have h := (h32.2 _ rfl).1 _ rfl; exact ⟨hB h.1, hB h.2⟩
  · exact hB ((h32.2 _ rfl).2 _ rfl |>.1 _ rfl)
  · have h := ((((h32.2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl); exact ⟨hB h.1, hB h.2⟩
  · have h := (((((h32.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
    refine ⟨hB h.1, hB h.2.2.1, hB h.2.2.2.1, fun p hp => ?_, hB h.2.2.2.2.2.2.1, hB h.2.2.2.2.2.2.2⟩
    cases opkB? with | none => cases hp | some _ => cases hp; exact hB (h.2.2.2.2.1 _ rfl).2
  · have h := ((((((h32.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
    exact ⟨hB h.1, hB h.2.1, hB h.2.2.2.2.2⟩
  · have h := (((((((h32.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
    exact ⟨⟨hB h.1.1, hB h.1.2.1, hB h.1.2.2⟩, ⟨hB h.2.1, hB h.2.2.1, hB h.2.2.2.2.2.2⟩⟩
  · trivial
  · have h := (((((((((h32.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).1 _ rfl)
    exact ⟨hB h.1, hB h.2.1, hB h.2.2⟩
  · exact hno.elim
  · exact hB (((((((((h32.2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl).2 _ rfl |>.2 _ rfl)

/-! ## §3. Abstract Shape Checker (`certHon32OK`) & Per-Arm Soundness Certificates -/

private def certHon32OK {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (out : BShp t)
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) : Bool :=
  match evalCompDXG auMkOpH kiHonestCH32 cs sh c with
  | some (_, s, []) => BShp.le t s out
  | _ => false

private theorem certHon32OK_of_erase {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (sh : EnvBShp Γ) (out : BShp t) {c c₀ : PrimC Γ t}
    (he : eraseLoopsC c = eraseLoopsC c₀) (h0 : certHon32OK cs sh out (canonX (pqPrimToAuthC c₀)) = true) :
    certHon32OK cs sh out (canonX (pqPrimToAuthC c)) = true := by
  unfold certHon32OK at h0 ⊢
  rw [← evalCompDXG_eraseLoopsC auMkOpH kiHonestCH32 cs sh (canonX (pqPrimToAuthC c)),
    eraseLoopsC_canonX, eraseLoopsC_pqPrimToAuthC, he,
    ← eraseLoopsC_pqPrimToAuthC, ← eraseLoopsC_canonX,
    evalCompDXG_eraseLoopsC auMkOpH kiHonestCH32 cs sh (canonX (pqPrimToAuthC c₀))]
  exact h0

private theorem popCap_len_loc {cs : List LoopCapTag} {pc : LoopCapTag × List LoopCapTag}
    (h : popCap cs = some pc) : cs.length = 1 + pc.2.length := by
  cases cs with
  | nil => simp [popCap] at h
  | cons _ _ => simp only [popCap, Option.some.injEq] at h; subst h; simp [Nat.add_comm]

set_option linter.unusedSimpArgs false in
private theorem evalExprDXG_len_loc (H : OpHook) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (e : Expr pqAtomicOps Γ t) (r : DXRes t),
      evalExprDXG H cs sh e = some r → cs.length = (exprLoopCaps e).length + r.2.2.length := by
  intro Γ t cs sh e; induction e generalizing cs with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro r h; simp only [evalExprDXG, Option.some.injEq] at h; subst h; simp [exprLoopCaps]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro r h; simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rfl⟩ := h; simpa [exprLoopCaps] using ih cs sh ra ha
  | op _ _ ih =>
      intro r h; simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, _, _, rfl⟩ := h; simpa [exprLoopCaps] using ih cs sh ra ha
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb | letE _ _ iha ihb =>
      intro r h; simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rb, hb, rfl⟩ := h
      have := iha cs sh ra ha; have := ihb ra.2.2 _ rb hb; simp only [exprLoopCaps, List.length_append]; omega
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc =>
      intro r h; simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨ra, ha, rb, hb, rc, hc, rfl⟩ := h
      have := iha cs sh ra ha; have := ihb ra.2.2 _ rb hb; have := ihc rb.2.2 _ rc hc
      simp only [exprLoopCaps, List.length_append]; omega
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
      intro r h; simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rp, hp, _, _, rfl⟩ := h
      have := popCap_len_loc hpc; have := ihl pc.2 sh rl hl; have := ihp rl.2.2 _ rp hp
      simp only [exprLoopCaps, List.length_cons, List.length_append]; omega
  | foldrB _ _ _ _ ihl ihz ihf =>
      intro r h; simp only [evalExprDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rz, hz, _, _, rf, hf, _, _, _, _, rfl⟩ := h
      have := popCap_len_loc hpc; have := ihl pc.2 sh rl hl; have := ihz rl.2.2 sh rz hz; have := ihf rz.2.2 _ rf hf
      simp only [exprLoopCaps, List.length_cons, List.length_append]; omega

set_option linter.unusedSimpArgs false in
private theorem evalCompDXG_len_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (H : OpHook) (CH : CompHooks I) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cs : List LoopCapTag) (sh : EnvBShp Γ) (c : Comp pqAtomicOps I Γ t) (r : DXRes t),
      evalCompDXG H CH cs sh c = some r → cs.length = (compLoopCaps c).length + r.2.2.length := by
  intro Γ t cs sh c; induction c generalizing cs with
  | ret e => intro r h; exact evalExprDXG_len_loc H cs sh e r h
  | sample _ e | query _ e =>
      intro r h; simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, _, _, rfl⟩ := h; exact evalExprDXG_len_loc H cs sh e re he
  | bind _ _ ihc ihk =>
      intro r h; simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨rc, hc, rk, hk, rfl⟩ := h
      have := ihc cs sh rc hc; have := ihk rc.2.2 _ rk hk; simp only [compLoopCaps, List.length_append]; omega
  | ite e _ _ iha ihb | caseOpt e _ _ iha ihb | caseSum e _ _ iha ihb =>
      intro r h; simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨re, he, ra, ha, rb, hb, rfl⟩ := h
      have := evalExprDXG_len_loc H cs sh e re he; have := iha re.2.2 _ ra ha; have := ihb ra.2.2 _ rb hb
      simp only [compLoopCaps, List.length_append]; omega
  | iter _ e _ ihb =>
      intro r h; simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, re, he, _, _, rb, hb, _, _, _, _, rfl⟩ := h
      have := popCap_len_loc hpc; have := evalExprDXG_len_loc H pc.2 sh e re he; have := ihb re.2.2 _ rb hb
      simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      intro r h; simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rp, hp, _, _, rfl⟩ := h
      have := popCap_len_loc hpc; have := evalExprDXG_len_loc H pc.2 sh l rl hl; have := ihp rl.2.2 _ rp hp
      simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | consumeFirstM _ l _ mk ihp =>
      intro r h; simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rp, hp, rm, hm, _, _, rfl⟩ := h
      have := popCap_len_loc hpc; have := evalExprDXG_len_loc H pc.2 sh l rl hl
      have := ihp rl.2.2 _ rp hp; have := evalExprDXG_len_loc H rp.2.2 _ mk rm hm
      simp only [compLoopCaps, List.length_cons, List.length_append]; omega
  | foldM _ l z _ ihf =>
      intro r h; simp only [evalCompDXG, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨pc, hpc, rl, hl, rz, hz, _, _, rf, hf, _, _, _, _, rfl⟩ := h
      have := popCap_len_loc hpc; have := evalExprDXG_len_loc H pc.2 sh l rl hl
      have := evalExprDXG_len_loc H rl.2.2 sh z rz hz; have := ihf rz.2.2 _ rf hf
      simp only [compLoopCaps, List.length_cons, List.length_append]; omega

private theorem le_foldr_max_loc {k : ℕ} {Ks : List ℕ} (h : k ∈ Ks) : k ≤ Ks.foldr max 0 := by
  induction Ks with
  | nil => cases h
  | cons _ _ ih =>
      simp only [List.foldr_cons]; rcases List.mem_cons.mp h with rfl | hxs
      · exact le_max_left _ _
      · exact (ih hxs).trans (le_max_right _ _)

private theorem capsOK_big_aux_loc (M : ℕ) :
    ∀ (Ks : List ℕ) (cs : List LoopCapTag),
      Ks.length = cs.length → (∀ k ∈ Ks, k ≤ M) → cs.all isKiCapTag = true →
      CapsOK ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M (Ks ++ []) cs
  | [], [], _, _, _ => trivial
  | [], _ :: _, hl, _, _ | _ :: _, [], hl, _, _ => by simp at hl
  | k :: Ks, tg :: cs, hl, hM, hcs => by
      simp only [List.all_cons, Bool.and_eq_true] at hcs
      have hkM : k ≤ M := hM k (List.mem_cons_self ..)
      have hrest := capsOK_big_aux_loc M Ks cs (Nat.succ.inj hl) (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hcs.2
      cases tg with
      | kOn => exact ⟨hkM, hrest⟩
      | hCap =>
          refine ⟨hkM.trans ?_, hrest⟩
          unfold Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlHeightCap
            _root_.ReductionDsl.bits
          dsimp only; rw [Nat.log_pow (by decide : 1 < 2)]; omega
      | _ => simp [isKiCapTag] at hcs

private theorem certHon32OK_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {cs : List LoopCapTag} {sh : EnvBShp Γ} {out : BShp t}
    {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (hc : certHon32OK cs sh out c = true) (hcs : cs.all isKiCapTag = true)
    (ρ : Env Γ) (hρ : EnvBShpOK L_ki sh ρ) :
    ∀ y ∈ gsupp pqAuthPrimIface kiRawHonestAns (wireEval c ρ), BShpOK L_ki t out y := by
  unfold certHon32OK at hc; split at hc
  · rename_i p s hev
    have hlen : (compLoopCaps c).length = cs.length := by
      simpa using (evalCompDXG_len_loc auMkOpH kiHonestCH32 cs sh c (p, s, []) hev).symm
    let M := (compLoopCaps c).foldr max 0
    have hs := (evalCompDXG_sound ⟨M, M, M, M, M, M, M, 2 ^ M⟩ M L_ki kiRawHonestAns kiHonestSiteD
      auMkOpH (auMkOpH_ok _ M L_ki (by decide)) kiHonestCH32 (kiHonestCH32_ok _ M L_ki)
      c cs sh (p, s, []) hev [] (capsOK_big_aux_loc M (compLoopCaps c) cs hlen (fun _ => le_foldr_max_loc) hcs)).2 ρ hρ
    exact fun y hy => BShp.le_ok L_ki t s out y hc (hs.2 y hy)
  · simp at hc

private def legCert32OK {P : Ty pqSig} (cs : List LoopCapTag)
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS) : Bool :=
  certHon32OK cs (.cons stShpHon32.1 (.cons (bytesBot ⟨0, 1⟩ (embedTy P)) .nil))
    (respBShp32 _, stShpHon32.1) (canonX (pqPrimToAuthC (mapComp tlPrimKeyInd leg)))

private theorem legCert32_of_erase {P : Ty pqSig} (cs : List LoopCapTag)
    {leg leg₀ : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS}
    (he : eraseLoopsC (mapComp tlPrimKeyInd leg) = eraseLoopsC (mapComp tlPrimKeyInd leg₀))
    (h0 : legCert32OK cs leg₀ = true) : legCert32OK cs leg = true :=
  certHon32OK_of_erase cs _ _ he h0

private theorem small_of_erase {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {c c₀ : PrimC Γ t}
    (he : eraseLoopsC c = eraseLoopsC c₀) (h0 : compSmallB (eraseLoopsC c₀) = true) : compSmallB c = true := by
  rw [← compSmallB_eraseLoopsC, he]; exact h0

/-! ## §4. Init, Arm-Reduction Helpers, & Unified `handlePost` / `handlePre` / `resume` Certification -/

private theorem init_bShpOK32 (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (x : Bytes × Bytes) :
    ∀ v ∈ gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap)
        (wireEval (canonKiShcrHR2 S b w hw0).init (.cons x .nil)), KiStHon32 v.2 := by
  intro v hv
  have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap (clampPhase1 (shcr1KeyKindInitC S b))
    (shcrKH_clampPhase1_inRange S b) (.cons x .nil) hv
  rw [wireEval_clampPhase1] at hv0
  let x' := clampFixedVal (.prod (PB 1568) (PB 3168)) x
  dsimp only [shcr1KeyKindInitC, wireEval] at hv0
  obtain ⟨u, hu, hv1⟩ := mem_gsupp_bind_inv_ki _ hv0
  have heq := mem_gsupp_pure_ki hv1; subst heq
  have hBase : BShpOK L_ki (embedTy shcrStTy) (kiShcrStShp 32 1568 3168).1 u.2 := by
    dsimp only [shcr1KeyKindBaseInit] at hu; split_ifs at hu <;> dsimp only [bindV, mapComp, wireEval] at hu
    · obtain ⟨bb, _, hu'⟩ := mem_gsupp_bind_inv_ki _ hu; cases mem_gsupp_pure_ki hu'
      exact init_shcrSt_bShpOK 32 1568 3168 bb none _ x'.1 x'.2 (List.length_take_le 1568 x.1) (List.length_take_le 3168 x.2)
    · obtain ⟨i1, _, hu1⟩ := mem_gsupp_bind_inv_ki _ hu; obtain ⟨i2, _, hu2⟩ := mem_gsupp_bind_inv_ki _ hu1
      obtain ⟨bb, _, hu3⟩ := mem_gsupp_bind_inv_ki _ hu2; cases mem_gsupp_pure_ki hu3
      exact init_shcrSt_bShpOK 32 1568 3168 bb (some (i1, 0)) i2 x'.1 x'.2 (List.length_take_le 1568 x.1) (List.length_take_le 3168 x.2)
  exact BShp.le_ok L_ki shcrKindStTy (kiShcrStShp 32 1568 3168) stShpHon32 _ (by decide)
    ⟨hBase, init_roAvl_bShpOK 32 1568 3168 (.cons u (.cons x' .nil))⟩

private def renHead1_loc {T0 : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} :
    ∀ {a : Ty pqAtomicSig}, Var [T0] a → Var (T0 :: Γ) a
  | _, .zero => .zero

private theorem roShadow_eq_bind_loc (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ _) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    roShadowQueryC tlPrimKeyInd cap roListE tblE secE =
      .bind (.ret (.pair roListE (.pair tblE (.pair secE (aop (.pbytesToBytes 192) secE)))))
        (compRename renHead1_loc
          (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C cap
              (.fst (.snd .v0)) (.snd (.snd (.snd .v0))))
            (.caseOpt (.fst .v0)
              (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC rfl)
                (.bind (Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC cap
                    (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0)
                  (.ret (.pair .v1 (.pair (.cons (.pair (.fst (.snd (.snd .v3))) .v1) (.fst .v3)) .v0)))))
              (.ret (.pair .v0 (.pair (.fst .v2) (.fst (.snd .v2)))))))) := rfl

private theorem wireEval_roShadow_congr_loc (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)}
    (roL₁ : Expr pqAtomicOps Γ₁ _) (tbl₁ : Expr pqAtomicOps Γ₁ roAvlTy) (sec₁ : Expr pqAtomicOps Γ₁ (PB 192))
    (roL₂ : Expr pqAtomicOps Γ₂ _) (tbl₂ : Expr pqAtomicOps Γ₂ roAvlTy) (sec₂ : Expr pqAtomicOps Γ₂ (PB 192))
    (ρ₁ : Env Γ₁) (ρ₂ : Env Γ₂)
    (h1 : roL₁.eval ρ₁ = roL₂.eval ρ₂) (h2 : tbl₁.eval ρ₁ = tbl₂.eval ρ₂) (h3 : sec₁.eval ρ₁ = sec₂.eval ρ₂) :
    AuthEval (roShadowQueryC tlPrimKeyInd cap roL₁ tbl₁ sec₁) ρ₁ =
      AuthEval (roShadowQueryC tlPrimKeyInd cap roL₂ tbl₂ sec₂) ρ₂ := by
  rw [roShadow_eq_bind_loc cap roL₁ tbl₁ sec₁, roShadow_eq_bind_loc cap roL₂ tbl₂ sec₂]
  let hdr₁ := (Expr.pair roL₁ (.pair tbl₁ (.pair sec₁ (aop (.pbytesToBytes 192) sec₁)))).eval ρ₁
  let hdr₂ := (Expr.pair roL₂ (.pair tbl₂ (.pair sec₂ (aop (.pbytesToBytes 192) sec₂)))).eval ρ₂
  have hhdr : hdr₁ = hdr₂ := by dsimp only [hdr₁, hdr₂, aop, Expr.eval]; rw [h1, h2, h3]
  change (pure hdr₁ >>= fun z => AuthEval (compRename _ _) (.cons z ρ₁)) =
    (pure hdr₂ >>= fun z => AuthEval (compRename _ _) (.cons z ρ₂))
  rw [pure_bind, pure_bind, hhdr]
  exact (wireEval_canonX_rename _ _ (.cons hdr₂ .nil) (.cons hdr₂ ρ₁) (fun | .zero => rfl)).trans
    (wireEval_canonX_rename _ _ (.cons hdr₂ .nil) (.cons hdr₂ ρ₂) (fun | .zero => rfl)).symm

section ArmEval

variable {Γ : List (Ty pqAtomicSig)}

private theorem wireEval_runAt2_loc {A B R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (c : PrimC [A, B] R) (ρ : Env Γ) :
    AuthEval (runAt2 aE bE c) ρ = AuthEval c (.cons (aE.eval ρ) (.cons (bE.eval ρ) .nil)) := by
  have haE := exprRename_eval aE .succ ρ (.cons (bE.eval ρ) ρ) (fun _ => rfl)
  dsimp only [runAt2, AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [pure_bind, pure_bind, haE]
  exact wireEval_canonX_rename ren2 c _ _ (fun | .zero => rfl | .succ .zero => rfl)

private theorem wireEval_runAt3_loc {A B C R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (c : PrimC [A, B, C] R) (ρ : Env Γ) :
    AuthEval (runAt3 aE bE cE c) ρ =
      AuthEval c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) .nil))) := by
  have hbE := exprRename_eval bE .succ ρ (.cons (cE.eval ρ) ρ) (fun _ => rfl)
  have haE := exprRename_eval aE (fun v => .succ (.succ v)) ρ (.cons (bE.eval ρ) (.cons (cE.eval ρ) ρ)) (fun _ => rfl)
  dsimp only [runAt3, AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]
  rw [pure_bind, pure_bind, pure_bind, hbE, haE]
  exact wireEval_canonX_rename ren3 c _ _ (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl)

private theorem wireEval_runAt4_loc {A B C D R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (c : PrimC [A, B, C, D] R) (ρ : Env Γ) :
    AuthEval (runAt4 aE bE cE dE c) ρ =
      AuthEval c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) .nil)))) := by
  have hcE := exprRename_eval cE .succ ρ (.cons (dE.eval ρ) ρ) (fun _ => rfl)
  have hbE := exprRename_eval bE (fun v => .succ (.succ v)) ρ (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ)) (fun _ => rfl)
  have haE := exprRename_eval aE (fun v => .succ (.succ (.succ v))) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) ρ))) (fun _ => rfl)
  dsimp only [runAt4, AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, hcE, hbE, haE]
  exact wireEval_canonX_rename ren4 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl | .succ (.succ (.succ .zero)) => rfl)

private theorem wireEval_runAt5_loc {A B C D E R : Ty pqAtomicSig}
    (aE : Expr pqAtomicOps Γ A) (bE : Expr pqAtomicOps Γ B) (cE : Expr pqAtomicOps Γ C)
    (dE : Expr pqAtomicOps Γ D) (eE : Expr pqAtomicOps Γ E) (c : PrimC [A, B, C, D, E] R) (ρ : Env Γ) :
    AuthEval (runAt5 aE bE cE dE eE c) ρ =
      AuthEval c (.cons (aE.eval ρ) (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) .nil))))) := by
  have hdE := exprRename_eval dE .succ ρ (.cons (eE.eval ρ) ρ) (fun _ => rfl)
  have hcE := exprRename_eval cE (fun v => .succ (.succ v)) ρ (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)) (fun _ => rfl)
  have hbE := exprRename_eval bE (fun v => .succ (.succ (.succ v))) ρ
    (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ))) (fun _ => rfl)
  have haE := exprRename_eval aE (fun v => .succ (.succ (.succ (.succ v)))) ρ
    (.cons (bE.eval ρ) (.cons (cE.eval ρ) (.cons (dE.eval ρ) (.cons (eE.eval ρ) ρ)))) (fun _ => rfl)
  dsimp only [runAt5, AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]
  rw [pure_bind, pure_bind, pure_bind, pure_bind, pure_bind, hdE, hcE, hbE, haE]
  exact wireEval_canonX_rename ren5 c _ _
    (fun | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl
         | .succ (.succ (.succ .zero)) => rfl | .succ (.succ (.succ (.succ .zero))) => rfl)

private theorem wireEval_canonX_bind_loc {A B : Ty pqAtomicSig} (c : PrimC Γ A) (k : PrimC (A :: Γ) B) (ρ : Env Γ) :
    AuthEval (.bind c k) ρ = (AuthEval c ρ >>= fun u => AuthEval k (.cons u ρ)) := rfl

private theorem caseSum_inl_loc {A B R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum A B))
    (l : PrimC (A :: Γ) R) (r : PrimC (B :: Γ) R) (ρ : Env Γ) {a : A.denote} (he : e.eval ρ = .inl a) :
    AuthEval (.caseSum e l r) ρ = AuthEval l (.cons a ρ) := by
  dsimp only [AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem caseSum_inr_loc {A B R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.sum A B))
    (l : PrimC (A :: Γ) R) (r : PrimC (B :: Γ) R) (ρ : Env Γ) {b : B.denote} (he : e.eval ρ = .inr b) :
    AuthEval (.caseSum e l r) ρ = AuthEval r (.cons b ρ) := by
  dsimp only [AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem caseOpt_none_loc {A R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.opt A))
    (n : PrimC Γ R) (s : PrimC (A :: Γ) R) (ρ : Env Γ) (he : e.eval ρ = none) :
    AuthEval (.caseOpt e n s) ρ = AuthEval n ρ := by
  dsimp only [AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem caseOpt_some_loc {A R : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ (.opt A))
    (n : PrimC Γ R) (s : PrimC (A :: Γ) R) (ρ : Env Γ) {a : A.denote} (he : e.eval ρ = some a) :
    AuthEval (.caseOpt e n s) ρ = AuthEval s (.cons a ρ) := by
  dsimp only [AuthEval, pqPrimToAuthC, canonX, mapQueryComp, wireEval]; rw [he]

private theorem wk1_wireEval_loc {A B R : Ty pqAtomicSig} (c : PrimC (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    AuthEval (compRename wkRen1 c) (.cons a (.cons b ρ)) = AuthEval c (.cons a ρ) :=
  wireEval_canonX_rename _ c (.cons a ρ) (.cons a (.cons b ρ)) (fun | .zero => rfl | .succ _ => rfl)

end ArmEval

private theorem wireEval_roArmK_loc (S : Setup) (capRo : ℕ)
    (sec : (PB 192).denote) (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    AuthEval (shcrRoArmK S capRo) (.cons sec (.cons s (.cons q .nil))) =
      AuthEval (roArm2G capRo) (.cons sec (.cons s .nil)) := by
  unfold shcrRoArmK roArm2G; rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc]
  refine congrArg₂ (· >>= ·) (wireEval_roShadow_congr_loc capRo _ _ _ _ _ _ _ _ rfl rfl rfl) (funext fun _ => ?_)
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt3_loc, wireEval_runAt3_loc]
  exact congrArg (_ >>= ·) (funext fun _ => rfl)

private theorem wireEval_initArmPostKH_loc (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    AuthEval (shcrInitArmPostKH S K_on capRo N_s opk) ρ =
      AuthEval (initArmPost2G S K_on capRo opk) (.cons ((initPayToNatE N_s S .v0).eval ρ) (.cons s .nil)) := by
  intro ρ; let ρ₀ : Env [embedTy initQTy, shcrKindStTy] := .cons ((initPayToNatE N_s S .v0).eval ρ) (.cons s .nil)
  unfold shcrInitArmPostKH initArmPost2G
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt2_loc, wireEval_runAt2_loc]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | inl _ => rw [caseSum_inl_loc .v0 _ _ _ rfl, caseSum_inl_loc .v0 _ _ _ rfl]; rfl
  | inr mid =>
      let uInr : (Ty.sum ((pqKeyIndCodec S).R.prod (embedTy shcrStTy)) (embedTy shcrInitMidTy)).denote := .inr mid
      rw [caseSum_inr_loc .v0 _ _ (.cons uInr ρ) (b := mid) rfl,
          caseSum_inr_loc .v0 _ _ (.cons uInr ρ₀) (b := mid) rfl, wireEval_canonX_bind_loc, wireEval_canonX_bind_loc]
      refine congrArg₂ (· >>= ·)
        (wireEval_roShadow_congr_loc capRo _ _ _ _ _ _ (.cons mid (.cons uInr ρ)) (.cons mid (.cons uInr ρ₀)) rfl rfl rfl)
        (funext fun _ => by rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt4_loc, wireEval_runAt4_loc]; exact congrArg (_ >>= ·) (funext fun _ => rfl))

private theorem wireEval_initArmPreKH_loc (S : Setup) (K_on capRo N_s : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    AuthEval (shcrInitArmPreKH S K_on capRo N_s opk) ρ =
      AuthEval (initArmPre2G S K_on capRo opk) (.cons ((initPayToNatE N_s S .v0).eval ρ) (.cons s .nil)) := by
  intro ρ; let ρ₀ : Env [embedTy initQTy, shcrKindStTy] := .cons ((initPayToNatE N_s S .v0).eval ρ) (.cons s .nil)
  unfold shcrInitArmPreKH initArmPre2G
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt2_loc, wireEval_runAt2_loc]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | some pv =>
      let uSome : (Ty.opt (embedTy pauseTy)).denote := some pv
      rw [caseOpt_some_loc .v0 _ _ (.cons uSome ρ) (a := pv) rfl, caseOpt_some_loc .v0 _ _ (.cons uSome ρ₀) (a := pv) rfl]; rfl
  | none =>
      let uNone : (Ty.opt (embedTy pauseTy)).denote := none
      rw [caseOpt_none_loc .v0 _ _ (.cons uNone ρ) rfl, caseOpt_none_loc .v0 _ _ (.cons uNone ρ₀) rfl,
          wireEval_canonX_bind_loc, wireEval_canonX_bind_loc]
      dsimp only [AuthEval]
      rw [wireEval_canonX_rename wkTop3 (shcrInitArmPostKH S K_on capRo N_s opk) ρ (.cons uNone ρ)
            (fun v => by cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v),
          wireEval_canonX_rename (fun {t} (v : Var [_, _] t) => .succ v) (initArmPost2G S K_on capRo opk) ρ₀ (.cons uNone ρ₀) (fun _ => rfl)]
      change (AuthEval (shcrInitArmPostKH S K_on capRo N_s opk) ρ >>= _) = _
      rw [wireEval_initArmPostKH_loc S K_on capRo N_s opk a s q]
      exact congrArg (_ >>= ·) (funext fun _ => rfl)

private theorem wireEval_accArmPostKH_loc (S : Setup) (K_on capRo N_o : ℕ) (opk : Bool)
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))).denote)
    (s : shcrKindStTy.denote) (q : ((pqKeyIndCodec S).Q).denote) :
    let ρ : Env [_, shcrKindStTy, (pqKeyIndCodec S).Q] := .cons a (.cons s (.cons q .nil))
    AuthEval (shcrAccArmPostKH S K_on capRo N_o opk) ρ =
      AuthEval (accArmPost2G S K_on capRo opk) (.cons ((accPayToNatE N_o S .v0).eval ρ) (.cons s .nil)) := by
  intro ρ; let ρ₀ : Env [embedTy accQTy, shcrKindStTy] := .cons ((accPayToNatE N_o S .v0).eval ρ) (.cons s .nil)
  unfold shcrAccArmPostKH accArmPost2G
  rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt2_loc, wireEval_runAt2_loc]
  refine congrArg (_ >>= ·) (funext fun u => ?_)
  cases u with
  | none =>
      let uNone : (Ty.opt (embedTy shcrAccMidTy)).denote := none
      rw [caseOpt_none_loc .v0 _ _ (.cons uNone ρ) rfl, caseOpt_none_loc .v0 _ _ (.cons uNone ρ₀) rfl]; rfl
  | some mid =>
      let uSome : (Ty.opt (embedTy shcrAccMidTy)).denote := some mid
      rw [caseOpt_some_loc .v0 _ _ (.cons uSome ρ) (a := mid) rfl,
          caseOpt_some_loc .v0 _ _ (.cons uSome ρ₀) (a := mid) rfl, wireEval_canonX_bind_loc, wireEval_canonX_bind_loc]
      refine congrArg₂ (· >>= ·)
        (wireEval_roShadow_congr_loc capRo _ _ _ _ _ _ (.cons mid (.cons uSome ρ)) (.cons mid (.cons uSome ρ₀)) rfl rfl rfl)
        (funext fun _ => by rw [wireEval_canonX_bind_loc, wireEval_canonX_bind_loc, wireEval_runAt5_loc, wireEval_runAt5_loc]; exact congrArg (_ >>= ·) (funext fun _ => rfl))

private def wrapPreInl_loc {S : Setup} {A : Ty pqAtomicSig}
    (c : PrimC [A, shcrKindStTy, (pqKeyIndCodec S).Q] (.prod ((pqKeyIndCodec S).R) shcrKindStTy)) :
    PrimC [A, shcrKindStTy, (pqKeyIndCodec S).Q]
      (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy) (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))) :=
  .bind c (.ret (.inl .v0))

attribute [local irreducible] gsupp supportWhere

private theorem wrapInl_hon_gsupp_loc {S : Setup} {A : Ty pqAtomicSig}
    {c : PrimC [A, shcrKindStTy, (pqKeyIndCodec S).Q] (.prod ((pqKeyIndCodec S).R) shcrKindStTy)}
    {ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q]}
    {v : (Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy) (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))).denote}
    (hv : v ∈ HonSupp (wrapPreInl_loc c) ρ) : ∃ u ∈ HonSupp c ρ, v = .inl u := by
  unfold wrapPreInl_loc HonSupp at hv; rw [wireEval_canonX_bind_loc] at hv
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawHonestAns hv; exact ⟨u, hu, mem_gsupp_pure_ki hv'⟩

local macro "ki_step" : tactic =>
  `(tactic| (rw [caseSum_inr_loc .v1 _ _ _ rfl]; repeat rw [caseSum_inr_loc .v0 _ _ _ rfl]
             try rw [caseSum_inl_loc .v0 _ _ _ rfl]
             dsimp only; repeat rw [wk1_wireEval_loc]))

private theorem dispatchKeyIndQ_hon_gsupp_loc (S : Setup) {R : Ty pqAtomicSig}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) {P_hon : R.denote → Prop}
    (h1 : ∀ u, t = .initPrin u → ∀ v ∈ HonSupp a1 (QEnv S u s t), P_hon v)
    (h2 : ∀ u, t = .corruptIK u → ∀ v ∈ HonSupp a2 (QEnv S u s t), P_hon v)
    (h3 : ∀ u j, t = .genSPK u j → ∀ v ∈ HonSupp a3 (QEnv S (u, j) s t), P_hon v)
    (h4 : ∀ u j o, t = .genOPK u j o → ∀ v ∈ HonSupp a4 (QEnv S (u, j, o) s t), P_hon v)
    (h5 : ∀ u i bu, t = .initiateOPK u i bu → ∀ v ∈ HonSupp a5 (QEnv S (u, i, bundleV bu) s t), P_hon v)
    (h6 : ∀ u i bu, t = .initiateNoOPK u i bu → ∀ v ∈ HonSupp a6 (QEnv S (u, i, bundleV bu) s t), P_hon v)
    (h7 : ∀ k j o hd, t = .acceptOPK k j o hd → ∀ v ∈ HonSupp a7 (QEnv S (k, j, o, hdrV hd) s t), P_hon v)
    (h8 : ∀ k j l hd, t = .acceptNoOPK k j l hd → ∀ v ∈ HonSupp a8 (QEnv S (k, j, l, hdrV hd) s t), P_hon v)
    (h9 : ∀ sid, t = .testSession sid → ∀ v ∈ HonSupp a9 (QEnv S (sidV sid) s t), P_hon v)
    (h10 : ∀ sec, t = .roQuery sec → ∀ v ∈ HonSupp a10 (QEnv S sec s t), P_hon v)
    (h11 : t = .revealDhSecrets → ∀ v ∈ HonSupp a11 (QEnv S () s t), P_hon v)
    (h12 : ∀ sid, t = .revealSessionKey sid → ∀ v ∈ HonSupp a12 (QEnv S (sidV sid) s t), P_hon v)
    (h13 : ∀ sk, t = .registerKey sk → ∀ v ∈ HonSupp a13 (QEnv S sk s t), P_hon v)
    (h14 : ∀ u j, t = .revealSpkSk u j → ∀ v ∈ HonSupp a14 (QEnv S (u, j) s t), P_hon v) :
    ∀ v ∈ HonSupp (dispatchKeyIndQ (R := R) S .v1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)), P_hon v := by
  unfold dispatchKeyIndQ HonSupp
  cases t with
  | initPrin u => rw [caseSum_inl_loc .v1 _ _ _ rfl]; exact h1 u rfl
  | corruptIK u => ki_step; exact h2 u rfl
  | genSPK u j => ki_step; exact h3 u j rfl
  | genOPK u j o => ki_step; exact h4 u j o rfl
  | initiateOPK u i bu => ki_step; exact h5 u i bu rfl
  | initiateNoOPK u i bu => ki_step; exact h6 u i bu rfl
  | acceptOPK k j o hd => ki_step; exact h7 k j o hd rfl
  | acceptNoOPK k j l hd => ki_step; exact h8 k j l hd rfl
  | testSession sid => ki_step; exact h9 sid rfl
  | roQuery sec => ki_step; exact h10 sec rfl
  | revealDhSecrets => ki_step; exact h11 rfl
  | revealSessionKey sid => ki_step; exact h12 sid rfl
  | registerKey sk => ki_step; exact h13 sk rfl
  | revealSpkSk u j => ki_step; exact h14 u j rfl

private theorem gsupp_hon_of_hr2_loc {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {lhs : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t} {raw : PrimC Γ t}
    (hlhs : lhs = reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC raw)))
    (ρ : Env Γ) {P : t.denote → Prop} (h : ∀ v ∈ HonSupp raw ρ, P v) :
    ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval (I := kiPrJ w hw0) lhs ρ), P v := by
  intro v hv
  have hv' : v ∈ supportWhere (KiHonPull hw0)
      (wireEval (I := kiPrJ w hw0) (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths (pqPrimToAuthC raw))) ρ) := by
    rwa [← hlhs]
  have hv0 := supportWhere_reSampC_sub_gsupp_hon hw0 _ (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) raw) _ hv'
  rw [← canonX_eq_canonAuthPrimC] at hv0; exact h v hv0

private def PostProp32 {S : Setup} (t : KeyIndQuery S)
    (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote × shcrKindStTy.denote) : Prop :=
  BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) v.1 ∧
  KiStHon32 v.2 ∧ (isSmallKeyIndQuery t = true → SmallTagKeyIndResp v.1)

private theorem liftLeg_hon32 (S : Setup) {A : Ty pqAtomicSig} {P : Ty pqSig} {cs : List LoopCapTag}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS)
    (hcert : legCert32OK cs leg = true) (hcs : cs.all isKiCapTag = true) (hPayK : hasKiR (embedTy P) = false)
    (a : A.denote) (s : shcrKindStTy.denote) (t : KeyIndQuery S)
    (hpayS : BShpOK L_ki (embedTy P) (bytesBot ⟨0, 1⟩ (embedTy P)) (payE.eval (QEnv S a s t)))
    (hsH : KiStHon32 s)
    (hSm : isSmallKeyIndQuery t = true → compSmallB (mapComp tlPrimKeyInd leg) = true) :
    ∀ v ∈ HonSupp (shcrLiftLegArmK S payE leg) (QEnv S a s t), PostProp32 t v := by
  intro v hv; let ρ := QEnv S a s t
  dsimp only [HonSupp, QEnv] at hv; unfold shcrLiftLegArmK at hv; rw [wireEval_canonX_bind_loc] at hv
  obtain ⟨u, hu, hv'⟩ := mem_gsupp_bind_inv_ki kiRawHonestAns hv; rw [wireEval_runAt2_loc] at hu
  have hu' := certHon32OK_sound hcert hcs (.cons s.1 (.cons (payE.eval ρ) .nil)) ⟨hsH.1, hpayS, trivial⟩ u hu
  have hvEq : v = (u.1, (u.2, s.2)) := mem_gsupp_pure_ki hv'; subst hvEq
  exact ⟨hu'.1, ⟨hu'.2, hsH.2⟩, fun hS =>
    smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ (hSm hS)) kiRawHonestAns
      (.cons s.1 (.cons (payE.eval ρ) .nil))
      ⟨smallRespVal_of_not_hasKiR _ s.1 (by decide), smallRespVal_of_not_hasKiR _ _ hPayK, trivial⟩ hu⟩

private theorem sid_bShpOK_loc {S : Setup} (sid : (sidT (ℓ := 0) (Pt := Empty) S).denote)
    (s : shcrKindStTy.denote) (t : KeyIndQuery S) :
    BShpOK L_ki (embedTy sessionIdTy) (bytesBot ⟨0, 1⟩ (embedTy sessionIdTy))
      ((finSidToNatExpr S .v0).eval (QEnv S sid s t)) :=
  bShpOK_bytesBot_of_leafLen (by decide) _ _ (by rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> trivial)

private theorem accPost_arm_hon32 (S : Setup) (M capRo N_o : ℕ) (opk : Bool)
    {s : shcrKindStTy.denote} (hsH : KiStHon32 s) {t : KeyIndQuery S}
    (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (hdrT (ℓ := 0) (Pt := Empty))))).denote)
    (hLeaf : BShpOK L_ki (hdrT (ℓ := 0) (Pt := Empty)) (bytesBot ⟨0, 1⟩ (hdrT (ℓ := 0) (Pt := Empty))) a.2.2.2) :
    ∀ v ∈ HonSupp (shcrAccArmPostKH S M capRo N_o opk) (QEnv S a s t), PostProp32 t v := by
  intro v hv
  let p := (accPayToNatE N_o S .v0).eval (QEnv S a s t)
  have hsP : BShpOK L_ki (embedTy accQTy) (bytesBot ⟨0, 1⟩ (embedTy accQTy)) p :=
    ⟨trivial, trivial, trivial, hLeaf⟩
  dsimp only [HonSupp, QEnv] at hv; rw [wireEval_accArmPostKH_loc] at hv
  have hCert : certHon32OK (csAccPost opk) (.cons (bytesBot ⟨0, 1⟩ (embedTy accQTy)) (.cons stShpHon32 .nil))
      (respBShp32 _, stShpHon32) (canonX (pqPrimToAuthC (accArmPost2G S M capRo opk))) = true :=
    certHon32OK_of_erase _ _ _ (erase_accArmPost2G S M capRo opk) (by cases opk <;> decide +kernel)
  have hSm : compSmallB (accArmPost2G S M capRo opk) = true :=
    small_of_erase (erase_accArmPost2G S M capRo opk) (by cases opk <;> decide +kernel)
  have hv' := certHon32OK_sound hCert (by cases opk <;> rfl) (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ v hv
  exact ⟨hv'.1, hv'.2, fun _ =>
    smallTag_of_compSmallB_prod _ (compSmallB_canonX_prim _ hSm) kiRawHonestAns (.cons p (.cons s .nil))
      ⟨smallRespVal_of_not_hasKiR _ p (by decide), smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩ hv⟩

private theorem cert32_initPrin (M : ℕ) :
    legCert32OK [.kOn] (shcrInitPrin1KeyLeg M) = true ∧ compSmallB (mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg M)) = true :=
  ⟨legCert32_of_erase _ (leg₀ := shcrInitPrin1KeyLeg 0) rfl (by decide +kernel),
   small_of_erase (c₀ := mapComp tlPrimKeyInd (shcrInitPrin1KeyLeg 0)) rfl (by decide +kernel)⟩

private theorem cert32_corrupt (M : ℕ) :
    legCert32OK [.kOn, .kOn] (shcrCorruptLeg M) = true ∧ compSmallB (mapComp tlPrimKeyInd (shcrCorruptLeg M)) = true :=
  ⟨legCert32_of_erase _ (leg₀ := shcrCorruptLeg 0) rfl (by decide +kernel),
   small_of_erase (c₀ := mapComp tlPrimKeyInd (shcrCorruptLeg 0)) rfl (by decide +kernel)⟩

private theorem cert32_genSpk (S : Setup) (M : ℕ) :
    legCert32OK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrActiveGenSpkLeg S M) = true :=
  legCert32_of_erase _ (leg₀ := shcrActiveGenSpkLeg kiS0 0) rfl (by decide +kernel)

private theorem cert32_genOpk (M : ℕ) :
    legCert32OK [.kOn] (shcrGenOpkLeg M) = true ∧ compSmallB (mapComp tlPrimKeyInd (shcrGenOpkLeg M)) = true :=
  ⟨legCert32_of_erase _ (leg₀ := shcrGenOpkLeg 0) rfl (by decide +kernel),
   small_of_erase (c₀ := mapComp tlPrimKeyInd (shcrGenOpkLeg 0)) rfl (by decide +kernel)⟩

private theorem cert32_test (M : ℕ) :
    legCert32OK [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (shcrTestLeg M) = true ∧
    compSmallB (mapComp tlPrimKeyInd (shcrTestLeg M)) = true :=
  ⟨legCert32_of_erase _ (leg₀ := shcrTestLeg 0) rfl (by decide +kernel),
   small_of_erase (c₀ := mapComp tlPrimKeyInd (shcrTestLeg 0)) rfl (by decide +kernel)⟩

private theorem cert32_roArm (K : ℕ) :
    certHon32OK [.hCap, .hCap] (.cons (⟨0, 1⟩ : BLin) (.cons stShpHon32 .nil))
      (respBShp32 _, stShpHon32) (canonX (pqPrimToAuthC (roArm2G K))) = true ∧
    compSmallB (roArm2G K) = true :=
  ⟨certHon32OK_of_erase _ _ _ (erase_roArm2G K) (by decide +kernel),
   small_of_erase (erase_roArm2G K) (by decide +kernel)⟩

private theorem cert32_revDh (M : ℕ) :
    legCert32OK [] (shcrRevDhLeg M) = true ∧ compSmallB (mapComp tlPrimKeyInd (shcrRevDhLeg M)) = true :=
  ⟨legCert32_of_erase _ (leg₀ := shcrRevDhLeg 0) rfl (by decide +kernel),
   small_of_erase (c₀ := mapComp tlPrimKeyInd (shcrRevDhLeg 0)) rfl (by decide +kernel)⟩

private theorem cert32_revSess (M : ℕ) :
    legCert32OK [.kOn, .kOn, .kOn, .kOn] (shcrRevSessLeg M) = true ∧
    compSmallB (mapComp tlPrimKeyInd (shcrRevSessLeg M)) = true :=
  ⟨legCert32_of_erase _ (leg₀ := shcrRevSessLeg 0) rfl (by decide +kernel),
   small_of_erase (c₀ := mapComp tlPrimKeyInd (shcrRevSessLeg 0)) rfl (by decide +kernel)⟩

private theorem cert32_regKey :
    legCert32OK [] shcrRegKeyLeg = true ∧ compSmallB (mapComp tlPrimKeyInd shcrRegKeyLeg) = true := by
  decide +kernel

private theorem cert32_revSpk (M : ℕ) :
    legCert32OK [.kOn, .kOn] (shcrRevSpkLeg M) = true ∧ compSmallB (mapComp tlPrimKeyInd (shcrRevSpkLeg M)) = true :=
  ⟨legCert32_of_erase _ (leg₀ := shcrRevSpkLeg 0) rfl (by decide +kernel),
   small_of_erase (c₀ := mapComp tlPrimKeyInd (shcrRevSpkLeg 0)) rfl (by decide +kernel)⟩

private theorem cert32_resume (S : Setup) (M K : ℕ) :
    certHon32OK csResume
      (.cons stShpHon32 (.cons (kiPauseShp 32)
        (.cons (t := .prod (PB 32) (PB 1568)) ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) .nil)))
      (respBShp32 _, stShpHon32) (canonX (pqPrimToAuthC (resume2G S M K))) = true :=
  certHon32OK_of_erase csResume _ _ (erase_resume2G S M K) (by decide +kernel)

/-- Unified certification of the 12 shared arms of `shcrKindHandlePostCH` and `shcrKindHandlePreCH`. -/
private theorem shcr_shared_arms_hon32 (S : Setup) (b : QueryBudget) {R : Ty pqAtomicSig}
    (wrap : ∀ {A : Ty pqAtomicSig},
      PrimC [A, shcrKindStTy, (pqKeyIndCodec S).Q] (.prod ((pqKeyIndCodec S).R) shcrKindStTy) →
      PrimC [A, shcrKindStTy, (pqKeyIndCodec S).Q] R)
    {s : shcrKindStTy.denote} (hsH : KiStHon32 s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ 2 ^ 20) {P_hon : R.denote → Prop}
    (hWrap : ∀ {A : Ty pqAtomicSig}
      (c : PrimC [A, shcrKindStTy, (pqKeyIndCodec S).Q] (.prod ((pqKeyIndCodec S).R) shcrKindStTy))
      (ρ : Env [A, shcrKindStTy, (pqKeyIndCodec S).Q]),
      (∀ u ∈ HonSupp c ρ, PostProp32 t u) → ∀ v ∈ HonSupp (wrap c) ρ, P_hon v)
    {a5 a6}
    (h5 : ∀ u i bu, t = .initiateOPK u i bu → ∀ v ∈ HonSupp a5 (QEnv S (u, i, bundleV bu) s t), P_hon v)
    (h6 : ∀ u i bu, t = .initiateNoOPK u i bu → ∀ v ∈ HonSupp a6 (QEnv S (u, i, bundleV bu) s t), P_hon v) :
    let f := keyIndCoreFuels S b
    ∀ v ∈ HonSupp (dispatchKeyIndQ (R := R) S .v1
        (wrap (shcrLiftLegArmK S (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)))
        (wrap (shcrLiftLegArmK S (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)))
        (wrap (shcrLiftLegArmK S (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)))
        (wrap (shcrLiftLegArmK S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)))
        a5 a6
        (wrap (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true))
        (wrap (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false))
        (wrap (shcrLiftLegArmK S (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)))
        (wrap (shcrRoArmK S f.roCap))
        (wrap (shcrLiftLegArmK S .unit (shcrRevDhLeg f.M_on)))
        (wrap (shcrLiftLegArmK S (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)))
        (wrap (shcrLiftLegArmK S .v0 shcrRegKeyLeg))
        (wrap (shcrLiftLegArmK S (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on))))
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)), P_hon v := by
  intro f
  have hLeg : ∀ {A : Ty pqAtomicSig} {P : Ty pqSig} (cs : List LoopCapTag)
      (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
      (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS)
      (a : A.denote),
      legCert32OK cs leg = true → cs.all isKiCapTag = true → hasKiR (embedTy P) = false →
      BShpOK L_ki (embedTy P) (bytesBot ⟨0, 1⟩ (embedTy P)) (payE.eval (QEnv S a s t)) →
      (isSmallKeyIndQuery t = true → compSmallB (mapComp tlPrimKeyInd leg) = true) →
      ∀ v ∈ HonSupp (wrap (shcrLiftLegArmK S payE leg)) (QEnv S a s t), P_hon v :=
    fun cs payE leg a hC hcs hK hSh hSm =>
      hWrap _ _ (liftLeg_hon32 S payE leg hC hcs hK a s t hSh hsH hSm)
  refine dispatchKeyIndQ_hon_gsupp_loc S s t (P_hon := P_hon)
    (fun u _ => hLeg [.kOn] (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on) u
      (cert32_initPrin f.M_on).1 rfl rfl trivial fun _ => (cert32_initPrin f.M_on).2)
    (fun u _ => hLeg [.kOn, .kOn] (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on) u
      (cert32_corrupt f.M_on).1 rfl rfl trivial fun _ => (cert32_corrupt f.M_on).2)
    (fun u j htEq => hLeg [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (finPairToNatE S.N_id S.N_recv .v0)
      (shcrActiveGenSpkLeg S f.M_on) (u, j)
      (cert32_genSpk S f.M_on) rfl rfl ⟨trivial, trivial⟩ fun hSm => by subst htEq; simp [isSmallKeyIndQuery] at hSm)
    (fun u j o _ => hLeg [.kOn] (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on) (u, j, o)
      (cert32_genOpk f.M_on).1 rfl rfl ⟨trivial, trivial, trivial⟩ fun _ => (cert32_genOpk f.M_on).2)
    h5 h6
    (fun k j o hd htEq => hWrap _ _ (accPost_arm_hon32 S f.M_on f.roCap S.N_opk true hsH _ (bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .acceptOPK k j o hd) (htEq ▸ ht)).2.2.2)))
    (fun k j l hd htEq => hWrap _ _ (accPost_arm_hon32 S f.M_on f.roCap S.N_no_opk false hsH _ (bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .acceptNoOPK k j l hd) (htEq ▸ ht)).2.2.2)))
    (fun sid _ => hLeg [.kOn, .kOn, .kOn, .kOn, .kOn, .kOn] (finSidToNatExpr S .v0) (shcrTestLeg f.M_on) (sidV sid)
      (cert32_test f.M_on).1 rfl (by decide) (sid_bShpOK_loc _ s t) fun _ => (cert32_test f.M_on).2)
    (fun sec htEq => hWrap _ _ fun v hv => by
      have hsecB : BShpOK L_ki (PB 192) (⟨0, 1⟩ : BLin) sec :=
        bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (PB 192) sec (keyIndQ_respLeaf116508 (q := .roQuery sec) (htEq ▸ ht))
      dsimp only [HonSupp, QEnv] at hv; rw [wireEval_roArmK_loc] at hv
      have hv' := certHon32OK_sound (cert32_roArm f.roCap).1 rfl (.cons sec (.cons s .nil)) ⟨hsecB, hsH, trivial⟩ v hv
      exact ⟨hv'.1, hv'.2, fun _ => smallTag_of_compSmallB_prod _
        (compSmallB_canonX_prim _ (cert32_roArm f.roCap).2) kiRawHonestAns (.cons sec (.cons s .nil))
        ⟨smallRespVal_of_not_hasKiR (PB 192) sec rfl, smallRespVal_of_not_hasKiR _ s hasKiR_shcrSt, trivial⟩ hv⟩)
    (fun _ => hLeg (A := .unit) [] .unit (shcrRevDhLeg f.M_on) () (cert32_revDh f.M_on).1 rfl rfl trivial fun _ => (cert32_revDh f.M_on).2)
    (fun sid _ => hLeg [.kOn, .kOn, .kOn, .kOn] (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on) (sidV sid)
      (cert32_revSess f.M_on).1 rfl (by decide) (sid_bShpOK_loc _ s t) fun _ => (cert32_revSess f.M_on).2)
    (fun sk htEq => hLeg [] .v0 shcrRegKeyLeg sk cert32_regKey.1 rfl rfl
      (bShpOK_bytesBot_of_leafLen (L := L_ki) (by decide) (embedTy (_root_.SignalPqxdh.LegacyCosted.B 32)) sk (keyIndQ_respLeaf116508 (q := .registerKey sk) (htEq ▸ ht)))
      fun _ => cert32_regKey.2)
    (fun u j _ => hLeg [.kOn, .kOn] (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on) (u, j)
      (cert32_revSpk f.M_on).1 rfl rfl ⟨trivial, trivial⟩ fun _ => (cert32_revSpk f.M_on).2)

private theorem handlePost_hon32_raw {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote} (hsH : KiStHon32 s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ 2 ^ 20) :
    ∀ v ∈ supportWhere (KiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      PostProp32 t v := by
  let f := keyIndCoreFuels S b
  refine gsupp_hon_of_hr2_loc hw0 (raw := shcr1KeyKindHandlePostCH S b) (canonKiShcrHR2_post_eq S b hw0) _ ?_
  have hInit : ∀ (N_s : ℕ) (opk : Bool) (hNotSm : isSmallKeyIndQuery t = false)
      (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote),
      BShpOK L_ki (bundleT (ℓ := 0) (Pt := Empty)) (bytesBot ⟨0, 1⟩ (bundleT (ℓ := 0) (Pt := Empty))) a.2.2 →
      ∀ v ∈ HonSupp (shcrInitArmPostKH S f.M_on f.roCap N_s opk) (QEnv S a s t), PostProp32 t v := by
    intro N_s opk hNotSm a hLeaf v hv
    let p := (initPayToNatE N_s S .v0).eval (QEnv S a s t)
    have hsP : BShpOK L_ki (embedTy initQTy) (bytesBot ⟨0, 1⟩ (embedTy initQTy)) p :=
      ⟨trivial, trivial, hLeaf⟩
    dsimp only [HonSupp, QEnv] at hv; rw [wireEval_initArmPostKH_loc] at hv
    have hv' := certHon32OK_sound
      (certHon32OK_of_erase csInitPost (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (.cons stShpHon32 .nil))
        (respBShp32 _, stShpHon32) (erase_initArmPost2G S f.M_on f.roCap opk) (by cases opk <;> decide +kernel))
      rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ v hv
    exact ⟨hv'.1, hv'.2, fun hSm => by simp [hNotSm] at hSm⟩
  exact shcr_shared_arms_hon32 S b (fun c => c) hsH ht (fun _ _ h => h)
    (fun u i bu htEq => hInit S.N_send_opk true (by subst htEq; rfl) _ (bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateOPK u i bu) (htEq ▸ ht)).2.2))
    (fun u i bu htEq => hInit S.N_send_no_opk false (by subst htEq; rfl) _ (bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateNoOPK u i bu) (htEq ▸ ht)).2.2))

private theorem handlePre_hon32_raw {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote} (hsH : KiStHon32 s)
    {t : KeyIndQuery S} (ht : ((keyIndGame S).encQ t).length ≤ 2 ^ 20) :
    ∀ v ∈ supportWhere (KiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
      match v with
      | .inl u => PostProp32 t u
      | .inr (_, pv, s') => KiPauseHon32 pv ∧ KiStHon32 s' ∧ isSmallKeyIndQuery t = false := by
  let f := keyIndCoreFuels S b
  let P_pre : (Ty.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
      (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))).denote → Prop :=
    fun | .inl u => PostProp32 t u | .inr (_, pv, s') => KiPauseHon32 pv ∧ KiStHon32 s' ∧ isSmallKeyIndQuery t = false
  intro v hv
  have hv' : P_pre v := by
    refine gsupp_hon_of_hr2_loc hw0 (raw := shcr1KeyKindHandlePreCH S b) (canonKiShcrHR2_pre_eq S b hw0) _ (P := P_pre) ?_ v hv
    have hInit : ∀ (N_s : ℕ) (opk : Bool) (hNotSm : isSmallKeyIndQuery t = false)
        (a : (Ty.prod (S := pqAtomicSig) (.base (.fin S.N_id)) (.prod (.base (.fin N_s)) (bundleT (ℓ := 0) (Pt := Empty)))).denote),
        BShpOK L_ki (bundleT (ℓ := 0) (Pt := Empty)) (bytesBot ⟨0, 1⟩ (bundleT (ℓ := 0) (Pt := Empty))) a.2.2 →
        ∀ w0 ∈ HonSupp (shcrInitArmPreKH S f.M_on f.roCap N_s opk) (QEnv S a s t), P_pre w0 := by
      intro N_s opk hNotSm a hLeaf w0 hw
      let p := (initPayToNatE N_s S .v0).eval (QEnv S a s t)
      have hsP : BShpOK L_ki (embedTy initQTy) (bytesBot ⟨0, 1⟩ (embedTy initQTy)) p :=
        ⟨trivial, trivial, hLeaf⟩
      dsimp only [HonSupp, QEnv] at hw; rw [wireEval_initArmPreKH_loc] at hw
      have hw' := certHon32OK_sound
        (certHon32OK_of_erase csInitPre (.cons (bytesBot ⟨0, 1⟩ (embedTy initQTy)) (.cons stShpHon32 .nil))
          ((respBShp32 _, stShpHon32), (⟨1568, 1⟩, (kiPauseShp 32, stShpHon32)))
          (erase_initArmPre2G S f.M_on f.roCap opk) (by cases opk <;> decide +kernel))
        rfl (.cons p (.cons s .nil)) ⟨hsP, hsH, trivial⟩ w0 hw
      rcases w0 with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
      · have hL := hw'.1 (r, s') rfl; exact ⟨hL.1, hL.2, fun hSm => by simp [hNotSm] at hSm⟩
      · have hR := hw'.2 (ch, pv, s') rfl; exact ⟨hR.2.1, hR.2.2, hNotSm⟩
    exact shcr_shared_arms_hon32 S b wrapPreInl_loc hsH ht
      (fun _ _ hPost _ hw => let ⟨u', hu', hEq⟩ := wrapInl_hon_gsupp_loc hw; hEq ▸ hPost u' hu')
      (fun u i bu htEq => hInit S.N_send_opk true (by subst htEq; rfl) _ (bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateOPK u i bu) (htEq ▸ ht)).2.2))
      (fun u i bu htEq => hInit S.N_send_no_opk false (by subst htEq; rfl) _ (bShpOK_bytesBot_of_leafLen (by decide) _ _ (keyIndQ_respLeaf116508 (q := .initiateNoOPK u i bu) (htEq ▸ ht)).2.2))
  rcases v with ⟨r, s'⟩ | ⟨_, pv, s'⟩ <;> exact hv'

set_option linter.constructorNameAsVariable false in
private theorem resume_hon32_raw {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w)
    {s : shcrKindStTy.denote} {pv : (embedTy pauseTy).denote}
    (hsH : KiStHon32 s) (hpH : KiPauseHon32 pv) (y : Bytes × Bytes) :
    ∀ v ∈ supportWhere (KiHonPull hw0)
        (wireEval (canonKiShcrHR2 S b w hw0).resume (.cons s (.cons pv (.cons y .nil)))),
      BShpOK L_ki (keyIndRT (ℓ := 0) (Pt := Empty)) (respBShp32 _) v.1 ∧ KiStHon32 v.2 := by
  intro v hv
  have hv' : v ∈ supportWhere (KiHonPull hw0)
      (wireEval (I := kiPrJ w hw0) (reSampC (pqBaseSampFn w hw0)
        (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b)))))
        (.cons s (.cons pv (.cons y .nil)))) := by rwa [← canonKiShcrHR2_res_eq S b hw0]
  let f := keyIndCoreFuels S b
  let y' : (Ty.prod (PB 32) (PB 1568)).denote := clampFixedVal (.prod (PB 32) (PB 1568)) y
  have hyShp : BShpOK L_ki (.prod (PB 32) (PB 1568)) ((⟨32, 0⟩ : BLin), (⟨1568, 0⟩ : BLin)) y' :=
    ⟨le_trans (List.length_take_le 32 y.1) (by decide), le_trans (List.length_take_le 1568 y.2) (by decide)⟩
  have hv0 := supportWhere_reSampC_sub_gsupp_hon hw0 _
    (queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) (clampPhase3 (shcr1KeyKindResumeCH S b))) _ hv'
  have hC3 : canonX (clampPhase3 (pqPrimToAuthC (resume2G S f.M_on f.roCap))) =
      clampPhase3 (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap))) := by
    have hn : needsClamp (.prod (PB 32) (PB 1568)) = true := rfl
    unfold clampPhase3; simp only [hn, ↓reduceIte]
    change Comp.bind (.ret _) (canonX (compRename _ _)) = Comp.bind (.ret _) (compRename _ (canonX _))
    rw [canonX_compRename]
  have hw3 : wireEval (canonAuthPrimC tightWidths (pqPrimToAuthC (clampPhase3 (shcr1KeyKindResumeCH S b))))
      (.cons s (.cons pv (.cons y .nil))) = AuthEval (resume2G S f.M_on f.roCap) (.cons s (.cons pv (.cons y' .nil))) := by
    rw [← canonX_eq_canonAuthPrimC, show shcr1KeyKindResumeCH S b = resume2G S f.M_on f.roCap from rfl,
      pqPrimToAuthC_clampPhase3, hC3]
    exact wireEval_clampPhase3 (canonX (pqPrimToAuthC (resume2G S f.M_on f.roCap))) s pv y
  have hv1 : v ∈ gsupp pqAuthPrimIface kiRawHonestAns
      (AuthEval (resume2G S f.M_on f.roCap) (.cons s (.cons pv (.cons y' .nil)))) := hw3 ▸ hv0
  exact certHon32OK_sound (cert32_resume S f.M_on f.roCap) rfl
    (.cons s (.cons pv (.cons y' .nil))) ⟨hsH, hpH, hyShp, trivial⟩ v hv1

private theorem hybridShcrAnsBudget_of_not_small {S : Setup} {t : KeyIndQuery S}
    (h : isSmallKeyIndQuery t = false) : hybridShcrAnsBudget S t = 2 ^ 15 := by
  cases t <;> simp [isSmallKeyIndQuery, hybridShcrAnsBudget] at h ⊢

set_option linter.constructorNameAsVariable false in
/-- **Exported 32-byte honest-step & per-query `≤ hybridShcrAnsBudget S t` summary for `canonKiShcrHR2`**
(consumed by `ClampResp` to prove `RAMStage1ChainHonestRespAt` and honest coupling). -/
theorem kiShcr_honestStep32_at {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) :
    let hw0 := kiShcr_hw0 h.hw64; let Rd := canonKiShcrHR2 S b w hw0
    let Ans := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
    (∀ (x : Bytes × Bytes) v,
      v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.init (.cons x .nil)) → KiStHon32 v.2) ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        match v with
        | .inl (r, s') =>
            (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32 s'
        | .inr (_, pv, s') =>
            KiPauseHon32 pv ∧ KiStHon32 s' ∧ hybridShcrAnsBudget S t = 2 ^ 15) ∧
    (∀ pv s (t : KeyIndQuery S) (y : Bytes × Bytes),
      KiStHon32 s → KiPauseHon32 pv → hybridShcrAnsBudget S t = 2 ^ 15 →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32 v.2) ∧
    (∀ (s : shcrKindStTy.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) Ans (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32 v.2) := by
  intro hw0 Rd Ans
  refine ⟨fun x v hv => init_bShpOK32 S b hw0 x v hv,
    fun s t hq hsH v hv hvg => ?_, fun pv s t y hsH hpH hBud v hv hvg => ?_,
    fun s t hq hsH v hv hvg => ?_⟩
  · have h32 := handlePre_hon32_raw hw0 hsH (hq.trans hnQ) v hv
    rcases v with ⟨r, s'⟩ | ⟨_, pv, s'⟩
    · have hSh := keyIndRespShort_of_respBShp32 (kiShcr_noDh_pre S b hw0 s ((pqKeyIndCodec S).qenc t) hvg) h32.1
      exact ⟨keyIndRespShort_encode_len_le_hybrid t hSh h32.2.2, h32.2.1⟩
    · exact ⟨h32.1, h32.2.1, hybridShcrAnsBudget_of_not_small h32.2.2⟩
  · have h32 := resume_hon32_raw hw0 hsH hpH y v hv
    have hSh := keyIndRespShort_of_respBShp32 (kiShcr_noDh_res S b hw0 y v hvg) h32.1
    rw [hBud]; exact ⟨(keyIndResp_encode_len_le_18000 t hSh).trans (by decide), h32.2⟩
  · have h32 := handlePost_hon32_raw hw0 hsH (hq.trans hnQ) v hv
    have hSh := keyIndRespShort_of_respBShp32 (kiShcr_noDh_post S b hw0 s ((pqKeyIndCodec S).qenc t) hvg) h32.1
    exact ⟨keyIndRespShort_encode_len_le_hybrid t hSh h32.2.2, h32.2.1⟩

end Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32
