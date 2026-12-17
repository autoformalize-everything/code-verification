/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.CompTightCompilerBounds -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.KindRedHalted
import Computational.Proofs.E2E.Dsl.KindRedHaltedInst
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.SmReachInvParty
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.WordRAM.Compile.LenAIRfl
import Mathlib.Tactic.CasesM

/-!
# Tight `uCompG` Bounds for `redsHalted.kindRed` & `redsHalted.prefixRed`

Untrusted, proofs only (`std3` axioms only). Evaluates `uCompG` on all subprograms of
`redsHalted.kindRed` and `redsHalted.prefixRed k` via `Nat.ble` kernel reduction plus the
`≤ 128`-byte `serializedPartyAddresses` bound.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits

open OracleSpec
open _root_.ReductionDsl (BV256 Comp Expr FinT Iface Ops Sig Ty atomicBaseSamplers atomicE2EOps
  atomicSig e2eKeyIndTargetIface e2eSessionTargetIface keyIndQT keyIndRT sidT smQT)
open _root_.SignalPqxdh (Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.E2E (Bytes e2eTargetGameCodec serializedPartyAddresses)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted redsHalted)
open Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy)
open Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE atomicListSetE)
open Proofs.E2E.Dsl.HaltedDrSessionSim (atomicSmQT atomicSmRT haltedStepLocalSmGenC)
open Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC appLiftE)
open Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy trArgAtomicTy)
open Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted gsAtomicTy
  haltedDrRecvTailC ijCoreUnlifted smRecvTailTy)
open Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChStepC haltedDrTrStepC)
open Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drTrSendStageC e2eSendStageOutTy)
open Proofs.E2E.Dsl.HaltedDrTrackerDsl (findRevHonestWireIdxAtomicE
  initKemFailSessionTrackAtomicE kemOnDeliverPostAtomicE sessHTy)
open Proofs.E2E.Dsl.HaltedPrefixSubprogs (defaultPrefixCtxHaltedE drvSetBitHaltedE
  emptyDrvStateHaltedE extSmStepHaltedC finishPrefixHaltedClampedC kiStepBodyClampedC
  kiStepHaltedClampedC localStartBodyClampedC localStartHaltedClampedC promoteSlotKHaltedC)
open Proofs.E2E.Dsl.HaltedStartSessionSim (drvBitE finishKindClampedE finishSpkWithPqrClampedBodyE
  finishStartSpkHaltedClampedC initKindC kiQueryOkClampedE mirrorClampedBodyE mirrorClampedE
  prepStartSpkClampedE)
open Proofs.E2E.Dsl.KindRedHalted (kindHandleHalted krIsDrKeyRespAtomicE)
open Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted)
open Proofs.E2E.Dsl.SmReachInvParty (serializedPartyAddresses_length_le_128)
open Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftTy)
open CompTightCompilerBounds (CRes URes aIsC aOpL aOpQL aOpQW aOpW cBranch cLoop1 eIsC eOpL
  eOpQL eOpQW eOpW uBin uCompG uCompG_liftE2ECoinComp uCompG_liftSessionComp uCompG_renComp
  uCompG_wk1Comp uExprG uExprG_liftE2EExpr_aux uExprG_liftE2EExpr_dr uExprG_liftE2EExpr_start
  uExprG_renameM uExprG_wk1Expr uTri uUn)

local macro "eU" Pt:term:max e:term:max : term =>
  `(uExprG (eIsC (Pt := $Pt)) (eOpL (Pt := $Pt)) (eOpW (Pt := $Pt))
    (eOpQL (Pt := $Pt)) (eOpQW (Pt := $Pt)) $e)
local macro "eC" Pt:term:max g:term:max c:term:max : term =>
  `(uCompG (eIsC (Pt := $Pt)) (eOpL (Pt := $Pt)) (eOpW (Pt := $Pt))
    (eOpQL (Pt := $Pt)) (eOpQW (Pt := $Pt)) $g $c)
local macro "aU" e:term:max : term => `(uExprG aIsC aOpL aOpW aOpQL aOpQW $e)
local macro "aC" g:term:max c:term:max : term => `(uCompG aIsC aOpL aOpW aOpQL aOpQW $g $c)
local macro "u5R" : term => `(URes.mk true 3 24 0 0 0)
local macro "u5_simp" : term =>
  `(⟨rfl, by simp [uExprG, uUn, uBin], by simp [uExprG, uUn, uBin], le_rfl, le_rfl, le_rfl⟩)

/-! ## §1. Order Predicates, `Nat.ble` Reflection, Monotonicity, & `eOp128` Bridge -/

private structure UResLe (a b : URes) : Prop where
  qf : a.qf = b.qf
  nodes : a.nodes ≤ b.nodes
  len : a.len ≤ b.len
  opW : a.opW ≤ b.opW
  mprimQ : a.mprimQ ≤ b.mprimQ
  qLen : a.qLen ≤ b.qLen

private theorem UResLe.compN {a b : URes} (h : UResLe a b) : a.compN ≤ b.compN := by
  unfold URes.compN; rw [h.qf]; split_ifs <;> have := h.nodes <;> omega

private theorem UResLe.refl (a : URes) : UResLe a a :=
  ⟨rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

private def uresLeB (a b : URes) : Bool :=
  (a.qf == b.qf) && Nat.ble a.nodes b.nodes && Nat.ble a.len b.len &&
    Nat.ble a.opW b.opW && Nat.ble a.mprimQ b.mprimQ && Nat.ble a.qLen b.qLen

private theorem uresLe_of_leB {a b : URes} (h : uresLeB a b = true) : UResLe a b := by
  simp only [uresLeB, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private structure CResLe (a b : CRes) : Prop where
  nodes : a.nodes ≤ b.nodes
  len : a.len ≤ b.len
  opW : a.opW ≤ b.opW
  samps : a.samps ≤ b.samps
  mprimQ : a.mprimQ ≤ b.mprimQ
  gameQ : a.gameQ ≤ b.gameQ
  qLen : a.qLen ≤ b.qLen

private theorem CResLe.trans {a b c : CRes} (h1 : CResLe a b) (h2 : CResLe b c) : CResLe a c :=
  ⟨h1.nodes.trans h2.nodes, h1.len.trans h2.len, h1.opW.trans h2.opW, h1.samps.trans h2.samps,
   h1.mprimQ.trans h2.mprimQ, h1.gameQ.trans h2.gameQ, h1.qLen.trans h2.qLen⟩

private theorem CResLe.add {a₁ b₁ a₂ b₂ : CRes} (h1 : CResLe a₁ b₁) (h2 : CResLe a₂ b₂) :
    CResLe (a₁.add a₂) (b₁.add b₂) :=
  ⟨Nat.add_le_add h1.nodes h2.nodes, Nat.add_le_add h1.len h2.len, Nat.add_le_add h1.opW h2.opW,
   Nat.add_le_add h1.samps h2.samps, Nat.add_le_add h1.mprimQ h2.mprimQ,
   Nat.add_le_add h1.gameQ h2.gameQ, Nat.add_le_add h1.qLen h2.qLen⟩

private def cresLeB (a b : CRes) : Bool :=
  Nat.ble a.nodes b.nodes && Nat.ble a.len b.len && Nat.ble a.opW b.opW &&
    Nat.ble a.samps b.samps && Nat.ble a.mprimQ b.mprimQ && Nat.ble a.gameQ b.gameQ &&
    Nat.ble a.qLen b.qLen

private theorem cresLe_of_leB {a b : CRes} (h : cresLeB a b = true) : CResLe a b := by
  simp only [cresLeB, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

local macro "ures_done" : tactic => `(tactic| (
  try casesm* UResLe _ _, CResLe _ _
  try dsimp -zeta only at *
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only); (try split_ifs) <;> omega)))
local macro "cres_done" : tactic => `(tactic| (
  try casesm* UResLe _ _, CResLe _ _
  try dsimp -zeta only at *
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ((try dsimp only); (try split_ifs) <;> omega)))

private theorem uExprG_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)}
    {t : Ty S} (v : _root_.ReductionDsl.Var Γ t) :
    UResLe (uExprG isC opL opW opQL opQW (.var v : Expr O Γ t)) u5R := u5_simp
private theorem uExprG_fst_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)}
    {a b : Ty S} (v : _root_.ReductionDsl.Var Γ (.prod a b)) :
    UResLe (uExprG isC opL opW opQL opQW (.fst (.var v) : Expr O Γ a)) u5R := u5_simp
private theorem uExprG_snd_var_le5 {S : Sig} {O : Ops S} {isC opL opW opQL opQW} {Γ : List (Ty S)}
    {a b : Ty S} (v : _root_.ReductionDsl.Var Γ (.prod a b)) :
    UResLe (uExprG isC opL opW opQL opQW (.snd (.var v) : Expr O Γ b)) u5R := u5_simp

private theorem uCompG_gQ_eq_of_gameQ_zero {S : Sig} {O : Ops S} (isC : O.Op → Bool)
    (opL opW opQL opQW : O.Op → ℕ) {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (gQ : ℕ) {Γ t} (c : Comp O I Γ t) (h0 : (uCompG isC opL opW opQL opQW 0 c).gameQ = 0) :
    uCompG isC opL opW opQL opQW gQ c = uCompG isC opL opW opQL opQW 0 c := by
  induction c with
  | ret _ | sample _ _ => rfl
  | query _ _ => simp [uCompG] at h0
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      simp only [uCompG, cBranch] at h0 ⊢; rw [ihc (by omega), ihk (by omega)]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [uCompG, cLoop1] at h0 ⊢; rw [ih h0]

section Op128Bridge
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private def eOpL128 : (e2eOps ℓ P C K decT encT).Op → ℕ
  | o@(.inl (.bytesLit w v)) => if w.1 = 32 then (match v with | [] => 14 | _ :: _ => 142) else eOpL (Pt := Pt) o
  | o => eOpL (Pt := Pt) o

private def eOpW128 : (e2eOps ℓ P C K decT encT).Op → ℕ
  | o@(.inl (.bytesLit w v)) => if w.1 = 32 then (match v with | [] => 10 | _ :: _ => 6922) else eOpW (Pt := Pt) o
  | o => eOpW (Pt := Pt) o

private def opLit32Len : (e2eOps ℓ P C K decT encT).Op → List ℕ
  | .inl (.bytesLit 32 v) => [v.length]
  | _ => []

private def exprLit32Lens :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} → Expr (e2eOps ℓ P C K decT encT) Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => exprLit32Lens a
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b =>
      exprLit32Lens a ++ exprLit32Lens b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .foldrB _ a b c | _, _, .tset a b c => exprLit32Lens a ++ exprLit32Lens b ++ exprLit32Lens c
  | _, _, .op o a => opLit32Len o ++ exprLit32Lens a

private def compLit32Lens {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} → Comp (e2eOps ℓ P C K decT encT) I Γ t → List ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLit32Lens e
  | _, _, .bind c k => compLit32Lens c ++ compLit32Lens k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprLit32Lens b ++ compLit32Lens c ++ compLit32Lens d
  | _, _, .iter _ e b | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b =>
      exprLit32Lens e ++ compLit32Lens b
  | _, _, .consumeFirstM _ l p mk => exprLit32Lens l ++ compLit32Lens p ++ exprLit32Lens mk
  | _, _, .foldM _ l z f => exprLit32Lens l ++ exprLit32Lens z ++ compLit32Lens f

private theorem eOpL_le_eOpL128 (o : (e2eOps ℓ P C K decT encT).Op)
    (h : ∀ n ∈ opLit32Len o, n ≤ 128) :
    eOpL (Pt := Pt) o ≤ eOpL128 (Pt := Pt) o ∧ eOpW (Pt := Pt) o ≤ eOpW128 (Pt := Pt) o := by
  rcases o with o | _ | _
  · cases o with
    | bytesLit w v =>
        rcases w with ⟨m, _⟩; by_cases hw : m = 32
        · subst hw; cases v with
          | nil => exact ⟨le_rfl, le_rfl⟩
          | cons b bs =>
              have := h (b :: bs).length (List.mem_singleton_self _)
              change 14 + (b :: bs).length ≤ 142 ∧ 10 + 54 * (b :: bs).length ≤ 6922; omega
        · simp only [eOpL128, eOpW128, hw, ↓reduceIte]; exact ⟨le_rfl, le_rfl⟩
    | _ => exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩

private theorem uExprG_le_eOp128 {Γ t} (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
    (h : ∀ n ∈ exprLit32Lens e, n ≤ 128) :
    UResLe (eU Pt e) (uExprG (eIsC (Pt := Pt)) (eOpL128 (Pt := Pt)) (eOpW128 (Pt := Pt))
      (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => exact UResLe.refl _
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      have ha := ih h; have := ha.compN; simp only [uExprG, uUn, ha.qf]; split_ifs <;> ures_done
  | add _ _ iha ihb | sub _ _ iha ihb | and _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb =>
      have ha := iha fun n hn => h n (List.mem_append_left _ hn)
      have hb := ihb fun n hn => h n (List.mem_append_right _ hn)
      have := ha.compN; have := hb.compN; simp only [uExprG, uBin, ha.qf, hb.qf]; split_ifs <;> ures_done
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      have ha := iha fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have hb := ihb fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have hc := ihc fun n hn => h n (List.mem_append_right _ hn)
      have := ha.compN; have := hb.compN; have := hc.compN
      simp only [uExprG, uTri, ha.qf, hb.qf, hc.qf]; split_ifs <;> ures_done
  | op o _ iha =>
      have ha := iha fun n hn => h n (List.mem_append_right _ hn)
      obtain ⟨_, _⟩ := eOpL_le_eOpL128 (Pt := Pt) o fun n hn => h n (List.mem_append_left _ hn)
      have := ha.compN; simp only [uExprG, ha.qf]; split_ifs <;> ures_done

private theorem uCompG_le_eOp128 {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    (gQ : ℕ) {Γ t} (c : Comp (e2eOps ℓ P C K decT encT) I Γ t)
    (h : ∀ n ∈ compLit32Lens c, n ≤ 128) :
    CResLe (eC Pt gQ c) (uCompG (eIsC (Pt := Pt)) (eOpL128 (Pt := Pt)) (eOpW128 (Pt := Pt))
      (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) gQ c) := by
  induction c with
  | ret e => have he := uExprG_le_eOp128 e h; have := he.compN; simp only [uCompG]; cres_done
  | bind _ _ ihc ihk =>
      have _ := ihc fun n hn => h n (List.mem_append_left _ hn)
      have _ := ihk fun n hn => h n (List.mem_append_right _ hn)
      simp only [uCompG]; cres_done
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
      have hb := uExprG_le_eOp128 b fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have _ := ihc fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have _ := ihd fun n hn => h n (List.mem_append_right _ hn)
      have := hb.compN; simp only [uCompG, cBranch, hb.qf]; cres_done
  | sample _ e | query _ e =>
      have he := uExprG_le_eOp128 (Pt := Pt) e h; have := he.compN
      simp only [uCompG, he.qf]; cres_done
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have he := uExprG_le_eOp128 (Pt := Pt) e fun n hn => h n (List.mem_append_left _ hn)
      have _ := ih fun n hn => h n (List.mem_append_right _ hn)
      have := he.compN; simp only [uCompG, cLoop1, he.qf]; cres_done
  | consumeFirstM _ l _ mk ih =>
      have hl := uExprG_le_eOp128 (Pt := Pt) l fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have _ := ih fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have hm := uExprG_le_eOp128 (Pt := Pt) mk fun n hn => h n (List.mem_append_right _ hn)
      have := hl.compN; have := hm.compN; simp only [uCompG, hl.qf, hm.qf]; cres_done
  | foldM _ l z _ ih =>
      have hl := uExprG_le_eOp128 (Pt := Pt) l fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn))
      have hz := uExprG_le_eOp128 (Pt := Pt) z fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn))
      have _ := ih fun n hn => h n (List.mem_append_right _ hn)
      have := hl.compN; have := hz.compN; simp only [uCompG, hl.qf, hz.qf]; cres_done

private def optBytesLen : Option Bytes → List ℕ | none => [] | some bs => [bs.length]

private theorem mem_optBytesLen_le_128 (p q : CryptoGames.Party) {n : ℕ}
    (hn : n ∈ optBytesLen (serializedPartyAddresses uuidTryParse p q)) : n ≤ 128 := by
  cases h : serializedPartyAddresses uuidTryParse p q with
  | none => simp [optBytesLen, h] at hn
  | some bs =>
      simp only [optBytesLen, h, List.mem_singleton] at hn; subst hn
      exact serializedPartyAddresses_length_le_128 uuidTryParse p q bs h

private theorem cresLe_of_lit32_eq {ι : Type} {T : OracleSpec ι} {I : Iface (e2eSig ℓ) T}
    {Γ t} {c : Comp (e2eOps ℓ P C K decT encT) I Γ t} {B : CRes}
    {zs : List ℕ} (hz : ∀ n ∈ zs, n ≤ 128) (p₁ q₁ p₂ q₂ : CryptoGames.Party)
    (hlit : compLit32Lens c = zs ++ optBytesLen (serializedPartyAddresses uuidTryParse p₁ q₁) ++
      optBytesLen (serializedPartyAddresses uuidTryParse p₂ q₂))
    (hle : cresLeB (uCompG (eIsC (Pt := Pt)) (eOpL128 (Pt := Pt)) (eOpW128 (Pt := Pt))
      (eOpQL (Pt := Pt)) (eOpQW (Pt := Pt)) 0 c) B = true) : CResLe (eC Pt 0 c) B :=
  CResLe.trans (uCompG_le_eOp128 0 c fun n hn => by
    rw [hlit] at hn; simp only [List.mem_append] at hn
    rcases hn with (h0 | h1) | h2
    · exact hz n h0
    · exact mem_optBytesLen_le_128 p₁ q₁ h1
    · exact mem_optBytesLen_le_128 p₂ q₂ h2) (cresLe_of_leB hle)
end Op128Bridge

/-! ## §2. Kernel-Checked `uExprG` / `uCompG` Bounds on All Subprograms -/

section SubprogramBounds
variable {Pt : Type} (S : Setup) (ℓ : ℕ) (P : Primitives) (C : Crypto) (K : MlKem)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

local notation "AO" => atomicE2EOps ℓ P C K decT encT
local notation "AT" => Ty (atomicSig ℓ Pt)
local notation "AE" => Expr (atomicE2EOps ℓ P C K decT encT)

local macro "lit32_proof" zs:term "," p1:term "," q1:term "," p2:term "," q2:term ","
    "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : term =>
  `(cresLe_of_lit32_eq (zs := $zs) (by decide) $p1 $q1 $p2 $q2
      (by dsimp only [$ds,*]
          cases serializedPartyAddresses uuidTryParse $p1 $q1 <;>
          cases serializedPartyAddresses uuidTryParse $p2 $q2 <;> as_aux_lemma => kernel_rfl)
      (by dsimp only [$ds,*]
          rcases serializedPartyAddresses uuidTryParse $p1 $q1 with _ | (_ | ⟨_, _⟩) <;>
          rcases serializedPartyAddresses uuidTryParse $p2 $q2 with _ | (_ | ⟨_, _⟩) <;> as_aux_lemma => kernel_rfl))

private theorem k01_kiQueryOkE (q n : ℕ) :
    UResLe (eU Pt (E2E.Dsl.E2EStateRepr.kiQueryOkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q n
      (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.keyIndQT S)])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨false, 874, 10392, 15490, 4, 4000⟩ :=
  uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k02_mirrorClampedBodyE (b : QueryBudget) :
    UResLe (eU Pt (mirrorClampedBodyE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) S b))
      ⟨true, 968, 11970, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k03_prepStartSpkE (a b c d e : ℕ) :
    UResLe (eU Pt (E2E.Dsl.E2EStateRepr.prepStartSpkE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) a b c d e
      (Γ := [.prod (e2eDrvStateTy S ℓ) (CryptoVerification.E2E.Costed.sidT S)])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨true, 1411, 30218, 64042, 0, 0⟩ :=
  uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k04_finishSpkWithPqrClampedBodyE (b : QueryBudget) (q : ℕ) :
    UResLe (eU Pt (finishSpkWithPqrClampedBodyE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b q)) ⟨false, 1628, 27331, 44028, 6, 6000⟩ :=
  uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k05_finishKindE (q : ℕ) :
    UResLe (eU Pt (E2E.Dsl.FreshnessSim.finishKindE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q (Γ := [.prod (e2eDrvStateTy S ℓ) .bool])
      (.fst (.var .zero)) (.snd (.var .zero)))) ⟨true, 74, 680, 0, 0, 0⟩ :=
  uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k06_drvSetBitE :
    UResLe (eU Pt (E2E.Dsl.M3Interfaces.drvSetBitE (S := S) (ℓ := ℓ) (O := e2eOps ℓ P C K decT encT)
      (Γ := [.prod (e2eDrvStateTy S ℓ) .bool]) (.fst (.var .zero)) (.snd (.var .zero))))
      ⟨true, 57, 552, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k07_promoteSlotKC (q : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.StartAndExtSm.promoteSlotKC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q
      (Γ := [.prod .nat (.prod (.opt .nat) (e2eDrvStateTy S ℓ))])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨331, 3453, 2332, 0, 0, 0, 0⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k08_extSmStepC (a b c : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.StartAndExtSm.extSmStepC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) a b c
      (Γ := [.prod .nat (.prod (e2eDrvStateTy S ℓ) CryptoVerification.E2E.Costed.smQT)])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨1204, 34866, 151140, 0, 0, 5, 5500⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k09_finishPrefixClampedC (q n : ℕ) :
    CResLe (eC Pt 1100 (E2E.Dsl.FreshnessSim.finishPrefixClampedC (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) q n
      (Γ := [.prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)])
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))) ⟨1184, 11699, 45024, 1, 12, 0, 12000⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k10_kiStepBodyClampedC (q : ℕ) (b : QueryBudget) :
    CResLe (eC Pt 1100 (kiStepBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q b)) ⟨19891, 316032, 951658, 25, 136, 0, 136000⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k11_localStartBodyClampedC (b : QueryBudget) (q : ℕ) (bm : Bool) :
    CResLe (eC Pt 1100 (localStartBodyClampedC (S := S) (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) b q bm)) ⟨6827, 139961, 294122, 1, 6, 0, 6000⟩ :=
  cresLe_of_leB (by cases bm <;> as_aux_lemma => kernel_rfl)

private theorem k12_prepLocalSmE2EE (a b c : ℕ) :
    UResLe (eU Pt (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a b c))
      ⟨true, 888, 31253, 149966, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k13_finishLocalSmE2EE (a : ℕ) :
    UResLe (eU Pt (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) a))
      ⟨true, 244, 2460, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k14_drTrSendStageC (a b c : ℕ) :
    CResLe (eC Pt 0 (drTrSendStageC (ℓ := ℓ) P C K decT encT a b c)) ⟨2315, 36070, 82640, 1, 8, 0, 13200⟩ :=
  lit32_proof [0, 0, 0, 0, 0, 0], .B, .A, .A, .B,
    [drTrSendStageC, E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC,
     E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, E2E.Dsl.DrSessionSimSend.drSendC,
     E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.DrSessionSimHooks.sendAddrsE]

private theorem k15_drChSendStageC (a b c : ℕ) :
    CResLe (eC Pt 0 (drChSendStageC (ℓ := ℓ) P C K decT encT a b c)) ⟨2386, 36659, 82640, 1, 8, 0, 13200⟩ :=
  lit32_proof [0, 0, 0, 0, 0, 0], .B, .A, .A, .B,
    [drChSendStageC, E2E.Dsl.HaltedDrSessionSimStepsAux.drSendStageCallC,
     E2E.Dsl.HaltedDrSessionSimStepsAux.drSendInOracleCtx, E2E.Dsl.DrSessionSimSend.drSendC,
     E2E.Dsl.DrSessionSimSend.drSendPostE, E2E.Dsl.DrSessionSimHooks.sendAddrsE]

private theorem k16_dlCoreUnlifted (q : ℕ) :
    CResLe (eC Pt 0 (dlCoreUnlifted ℓ P C K decT encT q)) ⟨4931, 75606, 355410, 1, 18, 0, 28400⟩ :=
  lit32_proof [0, 0], .A, .B, .B, .A,
    [dlCoreUnlifted, E2E.Dsl.DrSessionSim.drDlArmC, E2E.Dsl.DrSessionSimRecv.drReceiveC,
     E2E.Dsl.DrSessionSimRecv.drRecvFinishE, E2E.Dsl.DrSessionSimHooks.expectedAddrsE]

private theorem k17_ijCoreUnlifted (q qep : ℕ) :
    CResLe (eC Pt 0 (ijCoreUnlifted ℓ P C K decT encT q qep)) ⟨5292, 78963, 359150, 1, 19, 0, 29400⟩ :=
  lit32_proof [0, 0], .A, .B, .B, .A,
    [ijCoreUnlifted, E2E.Dsl.DrSessionSim.drIjArmC, E2E.Dsl.DrSessionSimRecv.drReceiveC,
     E2E.Dsl.DrSessionSimRecv.drRecvFinishE, E2E.Dsl.DrSessionSimHooks.expectedAddrsE]

private theorem k18_crCoreUnlifted (q : ℕ) :
    CResLe (eC Pt 0 (crCoreUnlifted ℓ P C K decT encT q)) ⟨503, 4628, 0, 0, 0, 0, 0⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k19_finishHaltedSendBodyC {ι : Type} {T : OracleSpec ι} (I : Iface (atomicSig ℓ Pt) T)
    (q : ℕ) {Δctx : List AT} :
    CResLe (aC 0 (finishHaltedSendBodyC (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) I q (Δctx := Δctx))) ⟨1058, 13942, 35866, 0, 6, 0, 6000⟩ :=
  cresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k20_findRevHonestWireIdxAtomicE (q : ℕ) {Γ : List AT} :
    UResLe (aU (findRevHonestWireIdxAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q
      (Γ := .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (_root_.ReductionDsl.B 32))) :: Γ)
      (.snd (.fst (.snd .v0))) (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0)))))
      ⟨true, 57, 597, 16, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k21_kemOnDeliverPostAtomicE (q : ℕ) {Γ : List AT} :
    UResLe (aU (kemOnDeliverPostAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) q
      (Γ := .prod (_root_.ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) _root_.ReductionDsl.GhostStT) (gsAtomicTy ℓ Pt) ::
        .opt .nat :: .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (.prod .bool (_root_.ReductionDsl.B 32))) :: Γ)
      (.fst (.snd (.snd .v2))) .v1 (.fst (.snd (.fst .v0))) (.fst (.fst (.snd .v2)))))
      ⟨false, 339, 4324, 19184, 1, 1000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k22_initTrackZeroE {Γ : List AT} :
    UResLe (aU (initKemFailSessionTrackAtomicE (ℓ := ℓ) (Pt := Pt) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Γ := Γ)
      (Expr.op (O := AO) (.inl (.inl (.bv256Lit 0#256))) .unit)))
      ⟨false, 172, 2026, 17532, 2, 2000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k23_initKemFailSessionTrack_start {Γ : List AT} :
    UResLe (aU (E2E.Dsl.HaltedStartSessionSim.initKemFailSessionTrackE2EE (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨false, 171, 1998, 15992, 2, 2000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k24_initKemFailSessionTrack_prefix {Γ : List AT} :
    UResLe (aU (E2E.Dsl.HaltedPrefixSubprogs.initKemFailSessionTrackE2EE (ℓ := ℓ) (Pt := Pt)
      (P := P) (C := C) (K := K) (decT := decT) (encT := encT) (Γ := BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨false, 171, 1998, 15992, 2, 2000⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

private theorem k25_atomicListGetOptE (n : ℕ) {Γ : List AT} {τ}
    (lE : AE Γ (.list τ)) (iE : AE Γ .nat) (hl : UResLe (aU lE) u5R) (hi : UResLe (aU iE) u5R) :
    UResLe (aU (atomicListGetOptE n lE iE)) ⟨true, 41, 448, 0, 0, 0⟩ := by
  dsimp only [atomicListGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, uExprG, uUn, uBin, uTri]
  simp only [hl.qf, hi.qf, Bool.and_self, ↓reduceIte]; ures_done

private theorem k26_atomicListSetE (n : ℕ) {Γ : List AT} {τ}
    (lE : AE Γ (.list τ)) (iE : AE Γ .nat) (xE : AE Γ τ)
    (hl : UResLe (aU lE) u5R) (hi : UResLe (aU iE) u5R) (hx : UResLe (aU xE) u5R) :
    UResLe (aU (atomicListSetE n lE iE xE)) ⟨true, 49, 572, 0, 0, 0⟩ := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, uExprG, uUn, uBin, uTri]
  simp only [hl.qf, hi.qf, hx.qf, Bool.and_self, ↓reduceIte]; ures_done

private theorem k27_krIsDrKeyRespAtomicE {Γ : List AT} :
    UResLe (aU (krIsDrKeyRespAtomicE (ℓ := ℓ) (Pt := Pt) (O := AO)
      (Γ := keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ) (.var .zero)))
      ⟨true, 28, 445, 0, 0, 0⟩ := uresLe_of_leB (by as_aux_lemma => kernel_rfl)

/-! ## §3. Shared `haltedStepLocalSmGenC` & Subprogram Bounds -/

private theorem uExprG_appLift_dr_le {Γ : List AT} {a b : Ty (e2eSig ℓ)}
    (f : Expr (e2eOps ℓ P C K decT encT) [a] b) (arg : AE Γ (liftTy (Pt := Pt) a))
    {na la nf lf wf : ℕ}
    (harg : UResLe (aU arg) ⟨true, na, la, 0, 0, 0⟩) (hf : UResLe (eU Pt f) ⟨true, nf, lf, wf, 0, 0⟩) :
    UResLe (aU (appLiftE f arg)) ⟨true, na + nf + 2, la + lf + 17, wf, 0, 0⟩ := by
  dsimp only [appLiftE, uExprG, uBin]; rw [uExprG_wk1Expr, uExprG_liftE2EExpr_dr]
  simp only [harg.qf, hf.qf, Bool.and_true, ↓reduceIte]; ures_done

private theorem uCompG_haltedDrTrStepC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List AT}
    (gsE : AE Γ (gsAtomicTy ℓ Pt)) (shE : AE Γ (sessHTy ℓ Pt)) (argE : AE Γ (trArgAtomicTy ℓ Pt))
    (hgs : UResLe (aU gsE) u5R) (hsh : UResLe (aU shE) u5R) (harg : UResLe (aU argE) u5R) :
    CResLe (aC 0 (haltedDrTrStepC I₀ hsmp q qep gsE shE argE)) ⟨3410, 50333, 118600, 1, 14, 0, 19200⟩ := by
  dsimp only [haltedDrTrStepC, E2E.Dsl.HaltedDrSessionSimSteps.haltedDrTrArmC, appLiftC, Expr.v0, Expr.v1, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftE2ECoinComp]
  have _ := k14_drTrSendStageC (Pt := Pt) ℓ P C K decT encT q (2 + 1) qep
  have _ := k19_finishHaltedSendBodyC (Pt := Pt) ℓ P C K decT encT I₀ q
    (Δctx := liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (trArgAtomicTy ℓ Pt)) :: Γ)
  dsimp only [uExprG, uUn, uBin]; simp only [hgs.qf, hsh.qf, harg.qf, Bool.and_true, ↓reduceIte, URes.compN]; cres_done

private theorem uCompG_haltedDrChStepC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List AT}
    (gsE : AE Γ (gsAtomicTy ℓ Pt)) (shE : AE Γ (sessHTy ℓ Pt)) (argE : AE Γ (chArgAtomicTy ℓ Pt))
    (hgs : UResLe (aU gsE) u5R) (hsh : UResLe (aU shE) u5R) (harg : UResLe (aU argE) u5R) :
    CResLe (aC 0 (haltedDrChStepC I₀ hsmp q qep gsE shE argE)) ⟨3481, 50922, 118600, 1, 14, 0, 19200⟩ := by
  dsimp only [haltedDrChStepC, E2E.Dsl.HaltedDrSessionSimSteps.haltedDrChArmC, appLiftC, Expr.v0, Expr.v1, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftE2ECoinComp]
  have _ := k15_drChSendStageC (Pt := Pt) ℓ P C K decT encT q (2 + 1) qep
  have _ := k19_finishHaltedSendBodyC (Pt := Pt) ℓ P C K decT encT I₀ q
    (Δctx := liftTy (Pt := Pt) (e2eSendStageOutTy ℓ) :: .prod (gsAtomicTy ℓ Pt) (.prod (sessHTy ℓ Pt) (chArgAtomicTy ℓ Pt)) :: Γ)
  dsimp only [uExprG, uUn, uBin]; simp only [hgs.qf, hsh.qf, harg.qf, Bool.and_true, ↓reduceIte, URes.compN]; cres_done

private theorem uCompG_haltedDrRecvTailC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (q qep : ℕ) {Γ : List AT}
    (gsE : AE Γ (gsAtomicTy ℓ Pt)) (shE : AE Γ (sessHTy ℓ Pt)) (tailE : AE Γ (smRecvTailTy ℓ Pt))
    (hgs : UResLe (aU gsE) u5R) (hsh : UResLe (aU shE) u5R) (htail : UResLe (aU tailE) u5R) :
    CResLe (aC 0 (haltedDrRecvTailC I₀ hsmp q qep gsE shE tailE)) ⟨11343, 165973, 735000, 2, 38, 0, 58800⟩ := by
  dsimp only [haltedDrRecvTailC, E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrDlArmC,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrIjArmC, E2E.Dsl.HaltedDrSessionSimRecvSteps.haltedDrCrArmC,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedDlCore, E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedIjCore,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.runLiftedCrCore, E2E.Dsl.HaltedDrSessionSimRecvSteps.dummySmQE,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR1E, E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR2E,
    E2E.Dsl.HaltedDrSessionSimRecvSteps.dummyR3E, Expr.v0, Expr.v1, Expr.v2, Expr.v4, Expr.v5, uCompG, cBranch]
  simp only [uCompG_renComp, uCompG_liftE2ECoinComp]
  let Γdl : List AT :=
    .prod .bool (_root_.ReductionDsl.B 32) :: .prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt) :: Γ
  have _ := k16_dlCoreUnlifted (Pt := Pt) ℓ P C K decT encT q
  have _ := k17_ijCoreUnlifted (Pt := Pt) ℓ P C K decT encT q qep
  have _ := k18_crCoreUnlifted (Pt := Pt) ℓ P C K decT encT q
  have h20 := k20_findRevHonestWireIdxAtomicE (Pt := Pt) ℓ P C K decT encT q (Γ := Γdl)
  have h21 := k21_kemOnDeliverPostAtomicE (Pt := Pt) ℓ P C K decT encT q (Γ := Γdl)
  dsimp only [Expr.v0, Expr.v1, Expr.v2] at h20 h21; dsimp only [uExprG, uUn, uBin, uTri, URes.compN]
  simp only [hgs.qf, hsh.qf, htail.qf, h20.qf, h21.qf, Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done

private theorem uCompG_haltedStepLocalSmGenC_le {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = atomicBaseSamplers ℓ Pt) (gQ : ℕ) (b : QueryBudget) (qStart qInst qep : ℕ) {Γ : List AT}
    (σHE : AE Γ (.prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : AE Γ .nat) (sqE : AE Γ (atomicSmQT ℓ Pt))
    (hσ : UResLe (aU σHE) u5R) (hi : UResLe (aU idxE) u5R) (hsq : UResLe (aU sqE) u5R) :
    CResLe (aC gQ (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
      I₀ hsmp b qStart qInst qep σHE idxE sqE)) ⟨19778, 304920, 1150000, 4, 68, 0, 99200⟩ := by
  suffices h0 : CResLe (aC 0 (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ P C K decT encT)
      I₀ hsmp b qStart qInst qep σHE idxE sqE)) ⟨19778, 304920, 1150000, 4, 68, 0, 99200⟩ by
    rwa [uCompG_gQ_eq_of_gameQ_zero aIsC aOpL aOpW aOpQL aOpQW gQ _ (Nat.eq_zero_of_le_zero h0.gameQ)]
  let topT : AT := .prod (.prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (.prod .nat (atomicSmQT ℓ Pt))
  let prepOutAT : AT := liftTy (Pt := Pt) (prepLocalSmOutTy S ℓ)
  let activeT : AT := .prod (gsAtomicTy ℓ Pt) (.prod (atomicSmQT ℓ Pt) (liftTy (Pt := Pt) (prepLocalSmCtxTy S ℓ)))
  let stepOutT : AT := .prod (atomicSmRT ℓ Pt) (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))
  have hPrep := uExprG_appLift_dr_le (Pt := Pt) ℓ P C K decT encT
    (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (min qStart (min b.q_total S.N_send_tot)) b.q_total b.q_total)
    (Γ := topT :: Γ) (.pair (.fst (.fst (.var .zero))) (.snd (.var .zero))) (na := 10) (la := 80) u5_simp
    (k12_prepLocalSmE2EE (Pt := Pt) S ℓ P C K decT encT _ _ _)
  have hFin := uExprG_appLift_dr_le (Pt := Pt) ℓ P C K decT encT
    (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (min qStart (min b.q_total S.N_send_tot)))
    (Γ := stepOutT :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))
      (.pair (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))
        (.pair (.snd (.snd (.var (.succ (.succ .zero)))))
          (.pair (.fst (.snd (.var (.succ (.succ .zero))))) (.pair (.fst (.var .zero)) (.fst (.snd (.var .zero))))))))
    (na := 30) (la := 250) u5_simp (k13_finishLocalSmE2EE (Pt := Pt) S ℓ P C K decT encT _)
  have h22 := k22_initTrackZeroE (Pt := Pt) ℓ P C K decT encT (Γ := activeT :: prepOutAT :: topT :: Γ)
  have hGet := k25_atomicListGetOptE (Pt := Pt) ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot))
    (Γ := activeT :: prepOutAT :: topT :: Γ) (.snd (.fst (.var (.succ (.succ .zero)))))
    (.fst (.snd (.var (.succ (.succ .zero))))) u5_simp u5_simp
  have hSet := k26_atomicListSetE (Pt := Pt) ℓ P C K decT encT (min qStart (min b.q_total S.N_send_tot))
    (Γ := stepOutT :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.snd (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ .zero))))))) (.snd (.snd (.var .zero))) u5_simp u5_simp u5_simp
  have _ := uCompG_haltedDrTrStepC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := trArgAtomicTy ℓ Pt :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ .zero)))) (.var (.succ .zero)) (.var .zero)
    (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  have _ := uCompG_haltedDrChStepC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := chArgAtomicTy ℓ Pt :: .sum (chArgAtomicTy ℓ Pt) (smRecvTailTy ℓ Pt) :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))) (.var .zero)
    (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  have _ := uCompG_haltedDrRecvTailC_le (Pt := Pt) ℓ P C K decT encT I₀ hsmp qInst (min qep (qInst + 4))
    (Γ := smRecvTailTy ℓ Pt :: .sum (chArgAtomicTy ℓ Pt) (smRecvTailTy ℓ Pt) :: sessHTy ℓ Pt :: activeT :: prepOutAT :: topT :: Γ)
    (.fst (.var (.succ (.succ (.succ .zero))))) (.var (.succ (.succ .zero))) (.var .zero)
    (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
  dsimp only [haltedStepLocalSmGenC, haltedDrStepOps, E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, uCompG, cBranch, uExprG, uUn, uBin, uTri, URes.compN]
  simp only [hσ.qf, hi.qf, hsq.qf, hPrep.qf, hFin.qf, h22.qf, hGet.qf, hSet.qf,
    Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done

private theorem uExprG_kiQueryOkClamped_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)) (kqE : AE Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) u5R) (hkq : UResLe (aU kqE) u5R) :
    UResLe (aU (kiQueryOkClampedE b qStart σE kqE)) ⟨false, 896, 10540, 15490, 4, 4000⟩ := by
  dsimp only [kiQueryOkClampedE, E2E.Dsl.HaltedStartSessionSim.kiQueryOkE,
    E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG, uBin]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h01 := k01_kiQueryOkE (Pt := Pt) S ℓ P C K decT encT b.q_total (min qStart (min b.q_total S.N_send_tot))
  dsimp only [URes.compN]; simp only [hσ.qf, hkq.qf, h01.qf, Bool.and, Bool.false_eq_true, ↓reduceIte]; ures_done

private theorem uExprG_mirrorClamped_le (b : QueryBudget) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt))
    (kqE : AE Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)) (krE : AE Γ (keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (hσ : UResLe (aU σE) u5R) (hkq : UResLe (aU kqE) u5R) (hkr : UResLe (aU krE) u5R) :
    UResLe (aU (mirrorClampedE b σE kqE krE)) ⟨true, 998, 12180, 0, 0, 0⟩ := by
  dsimp only [mirrorClampedE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG, uBin]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h02 := k02_mirrorClampedBodyE (Pt := Pt) S ℓ P C K decT encT b
  simp only [hσ.qf, hkq.qf, hkr.qf, h02.qf, Bool.and_true, ↓reduceIte]; ures_done

private theorem uExprG_prepStartSpkClamped_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt)) (sidE : AE Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) u5R) (hsid : UResLe (aU sidE) u5R) :
    UResLe (aU (prepStartSpkClampedE b qStart σE sidE)) ⟨true, 1435, 30380, 64042, 0, 0⟩ := by
  dsimp only [prepStartSpkClampedE, E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, uExprG, uBin]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h03 := k03_prepStartSpkE (Pt := Pt) S ℓ P C K decT encT
    (min qStart (min b.q_total S.N_send_tot)) b.q_total (min b.q_total S.N_spk_tot)
    (min b.q_total S.N_opk_tot) (min b.q_total S.N_send_tot)
  simp only [hσ.qf, hsid.qf, h03.qf, Bool.and_true, ↓reduceIte]; ures_done

private theorem uCompG_finishStartSpkHaltedClampedC_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (bmE : AE Γ (.opt .bool)) (σHE : AE Γ (.prod (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : AE Γ (sidT (ℓ := ℓ) (Pt := Pt) S)) (kr1E kr2E : AE Γ (keyIndRT (ℓ := ℓ) (Pt := Pt)))
    (acE : AE Γ (BV256 (ℓ := ℓ) (Pt := Pt)))
    (hbm : UResLe (aU bmE) ⟨true, 20, 200, 0, 0, 0⟩) (hσH : UResLe (aU σHE) u5R)
    (hsid : UResLe (aU sidE) u5R) (hkr1 : UResLe (aU kr1E) u5R) (hkr2 : UResLe (aU kr2E) u5R) (hac : UResLe (aU acE) u5R) :
    CResLe (aC 16000 (finishStartSpkHaltedClampedC b qStart bmE σHE sidE kr1E kr2E acE)) ⟨1965, 30330, 60100, 0, 8, 0, 8000⟩ := by
  let Γ23 : List AT :=
    .nat :: liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt CryptoVerification.E2E.Costed.BV256)) ::
    .prod (E2E.Dsl.HaltedStartSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)) :: Γ
  dsimp only [finishStartSpkHaltedClampedC, E2E.Dsl.HaltedStartSessionSim.finishStartSpkHaltedClampedE,
    E2E.Dsl.HaltedStartSessionSim.snocAtomicE, E2E.Dsl.HaltedStartSessionSim.liftLet1E,
    E2E.Dsl.HaltedStartSessionSim.wk1E, Expr.wkTop1, uCompG, uExprG, uUn, uBin, uTri]
  simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
  have h04 := k04_finishSpkWithPqrClampedBodyE (Pt := Pt) S ℓ P C K decT encT b qStart
  have h23 := k23_initKemFailSessionTrack_start (Pt := Pt) ℓ P C K decT encT (Γ := Γ23)
  dsimp only [URes.compN]
  simp only [hbm.qf, hσH.qf, hsid.qf, hkr1.qf, hkr2.qf, hac.qf, h04.qf, h23.qf,
    Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done

private theorem uCompG_kiStepHaltedClampedC_le (qStart : ℕ) (b : QueryBudget) {Γ : List AT}
    (σE : AE Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)) (kqE : AE Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σE) u5R) (hkq : UResLe (aU kqE) u5R) :
    CResLe (aC 1100 (kiStepHaltedClampedC qStart b σE kqE)) ⟨19920, 316190, 951658, 25, 136, 0, 136000⟩ := by
  dsimp only [kiStepHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have _ := k10_kiStepBodyClampedC (Pt := Pt) S ℓ P C K decT encT qStart b
  dsimp only [uExprG, uUn, uBin, URes.compN]; simp only [hσ.qf, hkq.qf, Bool.and, ↓reduceIte]; cres_done

private theorem uCompG_promoteSlotKHaltedC_le (qStart : ℕ) {Γ : List AT}
    (kE : AE Γ .nat) (idxOptE : AE Γ (.opt .nat)) (σE : AE Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt))
    (hk : UResLe (aU kE) u5R) (hidx : UResLe (aU idxOptE) u5R) (hσ : UResLe (aU σE) u5R) :
    CResLe (aC 1100 (promoteSlotKHaltedC qStart kE idxOptE σE)) ⟨354, 3602, 2332, 0, 0, 0, 0⟩ := by
  dsimp only [promoteSlotKHaltedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h07 := k07_promoteSlotKC (Pt := Pt) S ℓ P C K decT encT qStart; dsimp only [Expr.v0] at h07
  dsimp only [uExprG, uBin, URes.compN]; simp only [hk.qf, hidx.qf, hσ.qf, Bool.and, ↓reduceIte]; cres_done

private theorem uCompG_extSmStepHaltedC_le (b : QueryBudget) (qStart : ℕ) {Γ : List AT}
    (kE : AE Γ .nat) (σE : AE Γ (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)) (sqE : AE Γ (smQT (ℓ := ℓ) (Pt := Pt)))
    (hk : UResLe (aU kE) u5R) (hσ : UResLe (aU σE) u5R) (hsq : UResLe (aU sqE) u5R) :
    CResLe (aC 1100 (extSmStepHaltedC b qStart kE σE sqE)) ⟨1234, 35002, 151140, 0, 0, 5, 5500⟩ := by
  dsimp only [extSmStepHaltedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have h08 := k08_extSmStepC (Pt := Pt) S ℓ P C K decT encT qStart b.q_total b.q_total; dsimp only [Expr.v0] at h08
  dsimp only [uExprG, uBin, URes.compN]; simp only [hk.qf, hσ.qf, hsq.qf, Bool.and, ↓reduceIte]; cres_done

private theorem uCompG_localStartHaltedClampedC_le (b : QueryBudget) (qStart : ℕ) (bm : Bool) {Γ : List AT}
    (σHE : AE Γ (.prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : AE Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσ : UResLe (aU σHE) u5R) (hsid : UResLe (aU sidE) u5R) :
    CResLe (aC 1100 (localStartHaltedClampedC b qStart bm σHE sidE)) ⟨7080, 142533, 311000, 1, 8, 0, 8000⟩ := by
  let Γ24 : List AT :=
    .nat :: liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt CryptoVerification.E2E.Costed.BV256)) ::
    .prod (.prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ
  dsimp only [localStartHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp,
    E2E.Dsl.HaltedPrefixSubprogsAux.snocAtomicE, uCompG]
  simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
  have _ := k11_localStartBodyClampedC (Pt := Pt) S ℓ P C K decT encT b qStart bm
  have h24 := k24_initKemFailSessionTrack_prefix (Pt := Pt) ℓ P C K decT encT (Γ := Γ24)
  dsimp only [uExprG, uUn, uBin, uTri, URes.compN]
  simp only [hσ.qf, hsid.qf, h24.qf, Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done
end SubprogramBounds

/-! ## §4. Public `uCompG` Closers (`kindRed` & `prefixRed`) -/

/-- Public 7-field unlifted `uCompG` upper bounds for `redsHalted.kindRed`. -/
theorem redsHalted_kindRed_cresLe {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    let rk := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).kindRed
    let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.init
    let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.handle
    let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 16000 rk.finish
    let tot := u1.add (u2.add u3)
    tot.nodes ≤ 26000 ∧ tot.len ≤ 393000 ∧ tot.opW ≤ 1425000 ∧
    tot.samps ≤ 6 ∧ tot.mprimQ ≤ 80 ∧ tot.gameQ ≤ 3 ∧ tot.qLen ≤ 159200 := by
  intro rk u1 u2 u3 tot
  suffices h : CResLe tot ⟨26000, 393000, 1425000, 6, 80, 3, 159200⟩ from
    ⟨h.nodes, h.len, h.opW, h.samps, h.mprimQ, h.gameQ, h.qLen⟩
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  have hu1 : CResLe u1 ⟨54, 727, 0, 1, 0, 0, 0⟩ := by
    change CResLe (aC 16000 (.bind initKindC (.ret (.pair .unit (.pair .v0 .nil))))) _
    exact cresLe_of_leB (by as_aux_lemma => kernel_rfl)
  have hu3 : CResLe u3 ⟨85, 760, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 16000 (.ret (finishKindClampedE b_on qStart (.fst .v0) .v1))) _
    dsimp only [finishKindClampedE, E2E.Dsl.HaltedStartSessionSim.finishKindE,
      E2E.Dsl.HaltedStartSessionSim.liftLet1E, Expr.wkTop1, Expr.v0, Expr.v1, uCompG, uExprG, uUn, uBin]
    simp only [uExprG_renameM, uExprG_liftE2EExpr_start]
    have h05 := k05_finishKindE (Pt := Pt) S ℓ P C K decT encT (min qStart (min b_on.q_total S.N_send_tot))
    simp only [h05.qf, Bool.and_true, ↓reduceIte, URes.compN]; cres_done
  have hu2 : CResLe u2 ⟨25330, 390800, 1425000, 5, 80, 3, 159200⟩ := by
    change CResLe (aC 16000 (kindHandleHalted _ b_on qStart qInst qep)) _
    let drvHT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedDrSessionSim.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))
    let qT : Ty (atomicSig ℓ Pt) := (e2eTargetGameCodec S ℓ Pt).Q
    let Γ_ki := [keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
    let Γ_ctl := [sidT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
    let Γ_s1 := .prod drvHT (sidT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ctl
    let Γ_s5 := BV256 (ℓ := ℓ) (Pt := Pt) :: keyIndRT (ℓ := ℓ) (Pt := Pt) ::
      keyIndRT (ℓ := ℓ) (Pt := Pt) :: .prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ_s1
    let Γ_sm : List (Ty (atomicSig ℓ Pt)) := [.prod .nat (atomicSmQT ℓ Pt), drvHT, qT]
    have hKiOk := uExprG_kiQueryOkClamped_le (Pt := Pt) S ℓ P C K decT encT b_on qStart
      (Γ := Γ_ki) (.fst (.var (.succ (.succ .zero)))) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _)
    have hMir := uExprG_mirrorClamped_le (Pt := Pt) S ℓ P C K decT encT b_on
      (Γ := keyIndRT (ℓ := ℓ) (Pt := Pt) :: Γ_ki) (.fst (.var (.succ (.succ (.succ .zero)))))
      (.var (.succ .zero)) (.var .zero) (uExprG_fst_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hPrep := uExprG_prepStartSpkClamped_le (Pt := Pt) S ℓ P C K decT encT b_on qStart
      (Γ := Γ_s1) (.fst (.fst (.var .zero))) (.snd (.var .zero)) u5_simp (uExprG_snd_var_le5 _)
    have hKr := k27_krIsDrKeyRespAtomicE (Pt := Pt) ℓ P C K decT encT
      (Γ := .prod (FinT (ℓ := ℓ) (Pt := Pt) S.N_id) (FinT (ℓ := ℓ) (Pt := Pt) S.N_recv) :: Γ_s1)
    have hFin := uCompG_finishStartSpkHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart (Γ := Γ_s5)
      (.some (drvBitE (.fst (.fst (.var (.succ (.succ (.succ (.succ .zero)))))))))
      (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
      (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)
      ⟨rfl, by simp [drvBitE, uExprG, uUn], by simp [drvBitE, uExprG, uUn], le_rfl, le_rfl, le_rfl⟩
      (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hSM := uCompG_haltedStepLocalSmGenC_le (Pt := Pt) S ℓ P C K decT encT (e2eKeyIndTargetIface S ℓ Pt) rfl 16000 b_on qStart qInst qep
      (Γ := Γ_sm) (.var (.succ .zero)) (.fst (.var .zero)) (.snd (.var .zero))
      (uExprG_var_le5 _) (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    dsimp only [b_on] at hKiOk hMir hPrep hKr hFin hSM ⊢
    dsimp only [kindHandleHalted, E2E.Dsl.KindRedHalted.kindStartStepHaltedC, E2E.Dsl.KindRedHalted.drvKindHaltedTy,
      E2E.Dsl.KindRedHalted.mkAtomicTestSessionE, E2E.Dsl.KindRedHalted.mkAtomicRevealSpkSkE,
      E2E.Dsl.KindRedHaltedInst.mkKindSubprogramsHaltedClamped, _root_.ReductionDsl.AtomicBaseUnif.sort,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, uCompG, cBranch]
    simp only [uExprG, uUn, uBin, URes.compN, hKiOk.qf, hMir.qf, hPrep.qf, hKr.qf,
      Bool.and, Bool.false_eq_true, ↓reduceIte]; cres_done
  exact CResLe.trans (CResLe.add hu1 (CResLe.add hu2 hu3))
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Public 7-field unlifted `uCompG` upper bounds for `redsHalted.prefixRed k`. -/
theorem redsHalted_prefixRed_cresLe {Pt : Type} (S : Setup) (ℓ : ℕ)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let rp := (redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst).prefixRed k
    let u1 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.init
    let u2 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePre
    let u3 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.chDone
    let u4 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.resume
    let u5 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.handlePost
    let u6 := uCompG aIsC aOpL aOpW aOpQL aOpQW 1100 rp.finish
    let tot := u1.add (u2.add (u3.add (u4.add (u5.add u6))))
    tot.nodes ≤ 98000 ∧ tot.len ≤ 1581000 ∧ tot.opW ≤ 5300000 ∧
    tot.samps ≤ 61 ∧ tot.mprimQ ≤ 436 ∧ tot.gameQ ≤ 5 ∧ tot.qLen ≤ 503900 := by
  intro rp u1 u2 u3 u4 u5 u6 tot
  suffices h : CResLe tot ⟨98000, 1581000, 5300000, 61, 436, 5, 503900⟩ from
    ⟨h.nodes, h.len, h.opW, h.samps, h.mprimQ, h.gameQ, h.qLen⟩
  let b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  let drvHT : Ty (atomicSig ℓ Pt) := .prod (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))
  let qT : Ty (atomicSig ℓ Pt) := (e2eTargetGameCodec S ℓ Pt).Q
  let Γ_ki := [keyIndQT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
  let Γ_st := [sidT (ℓ := ℓ) (Pt := Pt) S, .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S), drvHT, qT]
  let Γ_sm : List (Ty (atomicSig ℓ Pt)) := [.prod .nat (atomicSmQT ℓ Pt), drvHT, qT]
  have hKi := uCompG_kiStepHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT qStart b_on
    (Γ := .prod drvHT (keyIndQT (ℓ := ℓ) (Pt := Pt) S) :: Γ_ki) (.fst (.fst (.var .zero))) (.snd (.var .zero)) u5_simp (uExprG_snd_var_le5 _)
  have hSM := uCompG_haltedStepLocalSmGenC_le (Pt := Pt) S ℓ P C K decT encT (e2eSessionTargetIface ℓ Pt) rfl 1100 b_on qStart qInst qep
    (Γ := Γ_sm) (.var (.succ .zero)) (.fst (.var .zero)) (.snd (.var .zero))
    (uExprG_var_le5 _) (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
  have hu1 : CResLe u1 ⟨48, 650, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret (.pair .unit (.pair (emptyDrvStateHaltedE (.bool false)) .nil)))) _
    exact cresLe_of_leB (by as_aux_lemma => kernel_rfl)
  have hu3 : CResLe u3 ⟨15, 294, 3500, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret defaultPrefixCtxHaltedE)) _
    exact cresLe_of_leB (by as_aux_lemma => kernel_rfl)
  have hu4 : CResLe u4 ⟨75, 700, 0, 0, 0, 0, 0⟩ := by
    change CResLe (aC 1100 (.ret (.pair (.inl (.inr .v1)) (.pair (drvSetBitHaltedE (.fst .v0) .v2) (.snd .v0))))) _
    dsimp only [drvSetBitHaltedE, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Expr, Expr.v0, Expr.v1, Expr.v2, uCompG, uExprG, uUn, uBin]
    simp only [uExprG_wk1Expr, uExprG_liftE2EExpr_aux]
    have h06 := k06_drvSetBitE (Pt := Pt) S ℓ P C K decT encT
    dsimp only [URes.compN]; simp only [h06.qf, Bool.and, ↓reduceIte]; cres_done
  have hu6 : CResLe u6 ⟨1200, 11800, 45024, 1, 12, 0, 12000⟩ := by
    change CResLe (aC 1100 (finishPrefixHaltedClampedC b_on qStart (.fst .v0) .v1 .v2)) _
    dsimp only [finishPrefixHaltedClampedC, E2E.Dsl.HaltedPrefixSubprogsAux.lift1Comp, Expr.v0, Expr.v1, Expr.v2, uCompG]
    simp only [uCompG_wk1Comp, uCompG_liftSessionComp]
    have h09 := k09_finishPrefixClampedC (Pt := Pt) S ℓ P C K decT encT qStart b_on.q_total
    dsimp only [Expr.v0] at h09; dsimp only [uExprG, uUn, uBin, URes.compN]; simp only [Bool.and, ↓reduceIte]; cres_done
  have hu2 : CResLe u2 ⟨47330, 768140, 2550000, 30, 212, 0, 243200⟩ := by
    change CResLe (aC 1100 (prefixHandlePreHalted _ b_on qStart qInst qep (min k (min qStart (min b_on.q_total S.N_send_tot))))) _
    have hSt := uCompG_localStartHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart true
      (Γ := Γ_st) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hProm := uCompG_promoteSlotKHaltedC_le (Pt := Pt) S ℓ P C K decT encT (min qStart (min b_on.q_total S.N_send_tot))
      (Γ := .prod .nat (.prod (.opt .nat) (E2E.Dsl.HaltedPrefixSubprogs.drvTy S ℓ Pt)) :: .prod (.opt .nat) drvHT :: Γ_st)
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))) (uExprG_fst_var_le5 _) u5_simp u5_simp
    dsimp only [b_on] at hKi hSt hProm hSM ⊢
    dsimp only [prefixHandlePreHalted, E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC, prefixSubprogramsHalted,
      Expr.v0, Expr.v1, Expr.v2, uCompG, cBranch]
    simp only [uExprG, uUn, uBin, URes.compN, Bool.and, ↓reduceIte]; cres_done
  have hu5 : CResLe u5 ⟨48230, 799370, 2700000, 30, 212, 5, 248700⟩ := by
    change CResLe (aC 1100 (prefixHandlePostHalted _ b_on qStart qInst qep (min k (min qStart (min b_on.q_total S.N_send_tot))))) _
    have hSt := uCompG_localStartHaltedClampedC_le (Pt := Pt) S ℓ P C K decT encT b_on qStart false
      (Γ := Γ_st) (.var (.succ (.succ .zero))) (.var .zero) (uExprG_var_le5 _) (uExprG_var_le5 _)
    have hExt := uCompG_extSmStepHaltedC_le (Pt := Pt) S ℓ P C K decT encT b_on (min qStart (min b_on.q_total S.N_send_tot))
      (Γ := Γ_sm) (.nat (min k (min qStart (min b_on.q_total S.N_send_tot)))) (.fst (.var (.succ .zero))) (.snd (.var .zero))
      u5_simp (uExprG_fst_var_le5 _) (uExprG_snd_var_le5 _)
    dsimp only [b_on] at hKi hSt hExt hSM ⊢
    dsimp only [prefixHandlePostHalted, E2E.Dsl.PrefixRedHalted.prefixKiStepHaltedC, prefixSubprogramsHalted,
      Expr.v0, Expr.v1, Expr.v2, uCompG, cBranch]
    simp only [uExprG, uUn, uBin, URes.compN, Bool.and, ↓reduceIte]; cres_done
  exact CResLe.trans (CResLe.add hu1 (CResLe.add hu2 (CResLe.add hu3 (CResLe.add hu4 (CResLe.add hu5 hu6)))))
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Computational.Proofs.WordRAM.Form1.Composition.CompTightDescBits
