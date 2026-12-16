/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compFullEMFInst`, `activeAnsPred` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
-- proof-setup: allow-public-import (`rkBOrig`, `wtIO`, `rkQueryArgOK` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
-- proof-setup: allow-public-import (`hwFour`, `ptWidth_eq_and_le` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`SessOK`, `envHd`, `envTl` in exported signatures)
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
-- proof-setup: allow-public-import (`wExpr`, `wComp`, `eWork`, `cWork` in exported signatures)
public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Base Per-Tag Words, `rkSiteD`, Answer-Fitting, and `KindOK` Combinators (`HaltedKindSimBase`)

Untrusted, proofs only (`Computational/Proofs/`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWordWindow ansBudgetSum wordsFor)
open _root_.SignalPqxdh (KeyIndQuery Primitives QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (MPrimGA mprimAnsBudget)
open CryptoVerification.E2E.RAM (MPrimG ModelPrimArgs)
open _root_.ReductionDsl (AtomicPureOp AtomicSpqrKemOp Comp CostedReduction Env Expr Iface Ops Sig
  Ty Var atomicAdapterOps atomicE2EOps atomicPureOps atomicSig atomicSpqrKemOps consumeFirstML
  e2eKeyIndTargetIface foldML iterM liftRen mapML)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR RestQ guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (SitesOK exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX loopX_mono)
open Computational.Proofs.WordRAM.Compile.ExprCompile (loopX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_foldML_fits gsupp_iterM_fits
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_inlR compOps_liftC_of_untabled
  compOps_renameM)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat IfHooks OpHooks Sat Shp aComp
  aComp_sound aExpr aExpr_sound envSat_cons loopShp loop_family sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_bytes_le
  blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred e2eOpCod_adm
  e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_18ell_23 e2eOpRawExt keyIndRespLay
  keyIndRespLay_layEnc keyIndRespLay_valFitsW kindWireAnsEnc mprimAnsBudget_le_e2eOpRawExt
  pqxdhOp_layEnc shortAnsAt_kindWire_iff)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred
  compFullEMFInst compFullEMFInst_opTableOKSize compKindAnsPred_active_finite compPureCw
  compPureGateHooks compPureGateHooks_sound compPureOpWeight_le_of_gate compXB_exactX_on
  dynX_eq_activeAnsPred exactX_eq_activeAnsPred gsuppFiniteAll_activeAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat withCodecSat)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (isIOOp isSpqrStateOp
  ramWordWindow_ge64 rkArgCap rkQueryArgOK wtIO)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (bucket_words_le
  wordsFor_antitone_w)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (atomicE2EOps_one_le_cost compKindBij
  compKindIface compKindSampCode e2eActiveTag e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos
  pureKindRedOf tblPostOps_isPureE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp IsPureE2EOp compOps_compUnInl
  compOps_isInl_of_pure compUnInl exprOps_exprUnInl exprOps_isInl_of_pure exprUnInl)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt sLayPt_layEnc_eq_sLay)
open Computational.Proofs.WordRAM.Native.SessQuerySer (valFitsW_of_layNoNatTag)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (cWork eWork eWork_le liftE_of_qFree
  sessOK_of_aComp wComp wExpr)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (natLeavesLt_of_layNoNatTag ofCapAndNat
  sat_ofCapAndNat_of_layEnc)

/-! ## §1. Per-Tag Word Split (`wtConst`, `wtIOScaled`, `rkTagWord_le`) -/

section TagWords

section WtDefs
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}

local notation "KIf" => compKindIface S ℓ Pt MP w hw
local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "WTIO" => wtIO (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw)

@[expose] def wtConst : (KIf).Tag → ℕ
  | .inl (.inl ⟨o, _⟩) => 21800 * (E2EO).cost o
  | _ => 0

@[expose] def wtIOScaled (nIO : ℕ) (g : (KIf).Tag) : ℕ := 3 * (nIO + 1) * WTIO g

local notation "WTC" => wtConst (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw)
local notation "WTIOS" => wtIOScaled (S := S) (ℓ := ℓ) (Pt := Pt) (MP := MP) (w := w) (hw := hw)

theorem wtConst_op_le (g : { o // (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true }) :
    WTC (.inl (.inl g)) ≤ 21800 * (E2EO).cost g.1 := le_rfl

theorem wtConst_keyInd_eq_zero (g : (e2eKeyIndTargetIfaceR S ℓ Pt w hw).Tag) :
    WTC (.inl (.inr (.inr g))) = 0 := rfl

private theorem queries_wtIOScaled_eq {O : Ops (atomicSig ℓ Pt)}
    {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (c : Comp O KIf Δ u) (nIO : ℕ) :
    c.queries (WTIOS nIO) (fun _ => 0) = 3 * (nIO + 1) * c.queries WTIO (fun _ => 0) := by
  induction c with
  | ret _ | sample _ _ => simp [Comp.queries]
  | query _ _ => simp [Comp.queries, wtIOScaled]
  | bind _ _ ih1 ih2 => simp only [Comp.queries, ih1, ih2, Nat.mul_add]
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [Comp.queries, ih1, ih2, Nat.mul_max_mul_left]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih
  | consumeFirstM _ _ _ _ ih => simp only [Comp.queries, ih]; ring

theorem queries_wtIOScaled_le {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp O KIf Γ t) (nIO r : ℕ) (h : cm.queries WTIO (fun _ => 0) ≤ r) :
    cm.queries (WTIOS nIO) (fun _ => 0) ≤ 3 * (nIO + 1) * r := by
  rw [queries_wtIOScaled_eq]; exact Nat.mul_le_mul_left _ h

theorem queriesAt_wtIOScaled_zero {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp O KIf Γ t) (ρ : Env Γ) (nIO : ℕ) (h : cm.queriesAt WTIO (fun _ => 0) ρ = 0) :
    cm.queriesAt (WTIOS nIO) (fun _ => 0) ρ = 0 := by
  suffices hEq : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (c : Comp O KIf Δ u) (env : Env Δ),
      c.queriesAt (WTIOS nIO) (fun _ => 0) env = 3 * (nIO + 1) * c.queriesAt WTIO (fun _ => 0) env by
    rw [hEq, h, Nat.mul_zero]
  intro Δ u c
  induction c with
  | ret _ | sample _ _ => intro _; simp [Comp.queriesAt]
  | query _ _ => intro _; simp [Comp.queriesAt, wtIOScaled]
  | bind c0 _ ih1 ih2 =>
      intro env; dsimp only [Comp.queriesAt]
      cases c0.pureEval? env <;> simp only [ih1 env, ih2, queries_wtIOScaled_eq, Nat.mul_add]
  | ite _ _ _ ih1 ih2 => intro env; dsimp only [Comp.queriesAt]; split <;> [exact ih1 env; exact ih2 env]
  | caseOpt e _ _ ih1 ih2 =>
      intro env; dsimp only [Comp.queriesAt]; cases e.eval env <;> [exact ih1 env; exact ih2 _]
  | caseSum e _ _ ih1 ih2 =>
      intro env; dsimp only [Comp.queriesAt]; cases e.eval env <;> [exact ih1 _; exact ih2 _]
  | iter _ _ b0 _ | findM _ _ b0 _ | anyM _ _ b0 _ | mapM _ _ b0 _ | foldM _ _ _ b0 _
  | consumeFirstM _ _ b0 _ _ =>
      intro env; simp only [Comp.queriesAt, queries_wtIOScaled_eq b0 nIO]; ring

end WtDefs

theorem rkTagWord_le {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (hnIO : 18 * ℓ + 2 ^ 28 ≤ nIO)
    (g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote)
    (mq : (MPrimG ℓ Pt).Domain) (hg : e2eActiveTag g)
    (hQ : rkQueryArgOK ℓ nIO MP (hwPos hWin) g x)
    (hto : (compKindBij S ℓ Pt MP w (hwPos hWin)).toQ g x = .inl mq) :
    let ansChal := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
      (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20)
    wordsFor w ((BitCodec.encode (.inl mq : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length) +
      wordsFor w ((BitCodec.encode (.inl mq : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length +
        ansChal (.inl mq)) ≤
      wtConst g + wtIOScaled nIO g := by
  intro ansChal
  have hw35 : 35 ≤ w := by have := (ramWordWindow_ge64 hWin).1; omega
  dsimp only [rkQueryArgOK] at hQ; rw [hto] at hQ
  set qLen := (BitCodec.encode (.inl mq : (MPrimG ℓ Pt + keyIndSpec S).Domain)).length
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · dsimp only [wtConst, wtIOScaled, wtIO, rkArgCap] at hQ ⊢
    have hExt := mprimAnsBudget_le_e2eOpRawExt MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin))
      (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) o ho x (bW := fun _ : KeyIndQuery S => 2 ^ 20)
    dsimp only at hExt
    change ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)
        ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x) ≤
      e2eOpRawExt ℓ o
        (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length
      at hExt
    rw [hto] at hExt; change ansChal (.inl mq) ≤ e2eOpRawExt ℓ o qLen at hExt
    by_cases hio : isIOOp o = true
    · simp only [hio, ↓reduceIte, Nat.mul_one] at hQ ⊢
      have ha : ansChal (.inl mq) ≤ qLen + 18 * ℓ + 2 ^ 20 := hExt.trans (by
        rcases o with (_ | oc) | ((_ | _) | os | (osp | _)) <;> try exact Bool.noConfusion hio
        · cases oc <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt]; omega)
        · cases os <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt]; omega)
        · cases osp <;> first | exact Bool.noConfusion hio | (simp only [e2eOpRawExt]; omega))
      have hwq := wordsFor_antitone_w (by omega) hw35 qLen
      have hwa := wordsFor_antitone_w (by omega) hw35 (qLen + ansChal (.inl mq))
      simp only [wordsFor, show w ≠ 0 by omega, show (35 : ℕ) ≠ 0 by decide, ↓reduceIte] at hwq hwa ⊢
      omega
    · simp only [hio, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hQ ⊢
      by_cases hsp : isSpqrStateOp o = true
      · simp only [hsp, ↓reduceIte] at hQ
        rcases o with (_ | _) | ((_ | _) | _ | (osp | _)) <;> try exact Bool.noConfusion hsp
        have ha : ansChal (.inl mq) ≤ 2 ^ 23 := by
          cases osp <;> first | exact Bool.noConfusion hsp |
            exact hExt.trans (by simp only [e2eOpRawExt]; omega)
        have hc : 24 ≤ (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost
            (.inr (.inr (.inr (.inl osp)))) := by
          cases osp <;> first | exact Bool.noConfusion hsp |
            (dsimp only [atomicE2EOps, Ops.sum, Sum.elim, atomicAdapterOps, atomicSpqrKemOps,
              AtomicSpqrKemOp.cost]; omega)
        exact (bucket_words_le hw35 hQ ha (by norm_num [wordsFor])).trans
          (Nat.mul_le_mul_left 21800 hc)
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hQ
        have hcost1 := atomicE2EOps_one_le_cost ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT o
        have h17 (hE : ansChal (.inl mq) ≤ 2 ^ 17) :
            wordsFor w qLen + wordsFor w (qLen + ansChal (.inl mq)) ≤
              21800 * (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).cost o :=
          (bucket_words_le (B := 21800) hw35 hQ hE (by norm_num [wordsFor])).trans (by omega)
        rcases o with (_ | oc) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
        · exact Bool.noConfusion ho
        · exact h17 hExt
        · exact h17 hExt
        · exact h17 hExt
        · cases os <;> first | exact absurd rfl hio | exact h17 hExt
        · cases osp with
          | spqrBraidRecv => exact absurd rfl hio
          | spqrChainAddEpoch | spqrBraidSend => exact absurd rfl hsp
          | spqrChainFromVn =>
              simp only [e2eOpRawExt] at hExt
              exact (bucket_words_le (B := 21800 * 16) hw35 hQ hExt (by norm_num [wordsFor])).trans
                (Nat.mul_le_mul_left 21800 (show 16 ≤ _ by
                  dsimp only [atomicE2EOps, Ops.sum, Sum.elim, atomicAdapterOps, atomicSpqrKemOps,
                    AtomicSpqrKemOp.cost]; omega))
          | spqrNegotiateInit =>
              simp only [e2eOpRawExt] at hExt
              exact (bucket_words_le (B := 21800 * 2) hw35 hQ hExt (by norm_num [wordsFor])).trans
                (Nat.mul_le_mul_left 21800 (show 2 ≤ _ by
                  dsimp only [atomicE2EOps, Ops.sum, Sum.elim, atomicAdapterOps, atomicSpqrKemOps,
                    AtomicSpqrKemOp.cost]; omega))
          | spqrV1InitOp | spqrChainNextKey | kem768FromSeed | kem768Encaps1
          | kem768Encaps2 | kem768Decaps | kem768ValidPk => exact h17 hExt
        · exact h17 hExt
  · nomatch s
  · exact nomatch hto
  · exact hg.elim

end TagWords

/-! ## §2. `rkPureOpW` / `rkSiteD`, & `exactX ≤ dynX` -/

section RkSiteD

@[expose] def rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ
  | .bytesEq _ _, (a, b) => blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length
  | .pbytesEq _ _, (a, b) => blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length
  | o, x => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x

theorem compFullEMFInst_opX_le_rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) (o : AtomicPureOp) (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    (compFullEMFInst ℓ Pt w hWin).opX o x ≤ rkPureOpW ℓ Pt w o x := by
  cases o with
  | bytesEq _ _ | pbytesEq _ _ => rcases x with ⟨_, _⟩; exact le_rfl
  | _ => exact compFullEMFInst_opTableOKSize ℓ Pt w hWin _ trivial x

theorem rkPureOpW_le_1600 (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (o : AtomicPureOp)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    rkPureOpW ℓ Pt w o x ≤ 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x := by
  cases o with
  | bytesEq _ _ =>
      rcases x with ⟨a, b⟩; have := blobEqExtra_bytes_le w a b; dsimp only [rkPureOpW, compSz]; omega
  | pbytesEq _ _ =>
      rcases x with ⟨a, b⟩; have := blobEqExtra_pbytes_le w a b; dsimp only [rkPureOpW, compSz]; omega
  | _ => exact le_rfl

theorem rkPureOpW_le_of_gate {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    (o : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom o))
    (x : ((atomicPureOps ℓ Pt).dom o).denote) (hx : Sat (aEnc ℓ Pt) _ s x)
    (hf : Fits w (opFitsK * w * ((compPureGateHooks w L G Nb K H).opIo o s + 1))) :
    rkPureOpW ℓ Pt w o x ≤ compPureCw ℓ Pt L G Nb K o :=
  (rkPureOpW_le_1600 ℓ Pt w o x).trans
    (compPureOpWeight_le_of_gate (ramWordWindow_ge64 hWin).1 L G Nb K H hH o s x hx hf)

theorem kindExpr_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (L G Nb K : ℕ)
    (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ε : AEnv Γ) (e : Expr (atomicPureOps ℓ Pt) Γ t) {B : ℕ}
    (hok : (aExpr w (compPureGateHooks w L G Nb K H) ε e).2)
    (hw : wExpr w (compPureGateHooks w L G Nb K H) ε e)
    (hwork : eWork w (compPureGateHooks w L G Nb K H) (compPureCw ℓ Pt L G Nb K) ε e ≤ B)
    (ρ : Env Γ) (hρ : EnvSat (aEnc ℓ Pt) ε ρ) :
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
      Sat (aEnc ℓ Pt) t (aExpr w (compPureGateHooks w L G Nb K H) ε e).1 (e.eval ρ) ∧
      exprWork (rkPureOpW ℓ Pt w) e ρ ≤ B := by
  have hHg := compPureGateHooks_sound w L G Nb K H hH
  obtain ⟨hf, hs⟩ := aExpr_sound w (aEnc ℓ Pt) _ hHg e ε ρ hρ hok
  exact ⟨hf, hs, (eWork_le w (aEnc ℓ Pt) _ hHg (rkPureOpW ℓ Pt w) (compPureCw ℓ Pt L G Nb K)
    (fun o s x hx hfit => rkPureOpW_le_of_gate hWin L G Nb K H hH o s x hx hfit)
    e ε ρ hρ hok hw).trans hwork⟩

@[expose] def rkSiteD (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w hw)) :
    SiteD (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w hw) where
  f := rkPureOpW ℓ Pt w
  s := fun _ _ => 6
  q := fun g x => qc.XQ g x + 6

private theorem foldrAll_true {α β : Type} (f : α → β → β) {P : α → β → Prop}
    (hP : ∀ a b, P a b) : ∀ (xs : List α) (z : β), foldrAll f P xs z
  | [], _ => trivial
  | x :: xs, z => ⟨hP x _, foldrAll_true f hP xs z⟩

private theorem exprCalls_opX_le_rkPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicPureOps ℓ Pt) Γ t) (ρ : Env Γ) :
    ExprCalls (fun o x => (compFullEMFInst ℓ Pt w hWin).opX o x ≤ rkPureOpW ℓ Pt w o x) e ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o a iha => exact ⟨iha ρ, compFullEMFInst_opX_le_rkPureOpW ℓ Pt w hWin o (a.eval ρ)⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih ρ
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => exact ⟨iha ρ, ihb ρ⟩
  | letE a _ iha ihb => exact ⟨iha ρ, ihb (.cons (a.eval ρ) ρ)⟩
  | ite _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb => exact ⟨ihc ρ, iha ρ, ihb ρ⟩
  | caseOpt e _ _ ihe ihn ihs =>
      refine ⟨ihe ρ, ?_⟩; cases e.eval ρ with | none => exact ihn ρ | some v => exact ihs (.cons v ρ)
  | caseSum e _ _ ihe ihl ihr =>
      refine ⟨ihe ρ, ?_⟩; cases e.eval ρ with | inl a => exact ihl (.cons a ρ) | inr b => exact ihr (.cons b ρ)
  | findB _ _ _ ihl ihq | anyB _ _ _ ihl ihq | mapB _ _ _ ihl ihq =>
      exact ⟨ihl ρ, fun x _ => ihq (.cons x ρ)⟩
  | foldrB _ _ _ _ ihl ihz ihf =>
      exact ⟨ihl ρ, ihz ρ, foldrAll_true _ (fun x acc => ihf (.cons x (.cons acc ρ))) _ _⟩

private theorem sitesOK_true {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A : AnsPred I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) : SitesOK A (fun _ _ => True) cm ρ := by
  induction cm with
  | ret _ | sample _ _ | query _ _ => trivial
  | bind _ _ ihc ihk => exact ⟨ihc ρ, fun x _ => ihk (.cons x ρ)⟩
  | ite _ _ _ ihc ihd => exact ⟨trivial, fun _ => ihc ρ, fun _ => ihd ρ⟩
  | caseOpt e _ _ ihn ihs =>
      refine ⟨trivial, ?_⟩; cases e.eval ρ with | none => exact ihn ρ | some v => exact ihs (.cons v ρ)
  | caseSum e _ _ ihl ihr =>
      refine ⟨trivial, ?_⟩; cases e.eval ρ with | inl a => exact ihl (.cons a ρ) | inr b => exact ihr (.cons b ρ)
  | iter _ _ _ ihb => exact ⟨trivial, fun _ _ a _ => ihb (.cons a ρ)⟩
  | findM _ _ _ ihp | anyM _ _ _ ihp | mapM _ _ _ ihp => exact ⟨trivial, fun x _ => ihp (.cons x ρ)⟩
  | consumeFirstM _ _ _ _ ihp => exact ⟨trivial, fun x _ => ⟨ihp (.cons x ρ), trivial⟩⟩
  | foldM _ _ _ _ ihf => exact ⟨trivial, trivial, fun _ _ x _ acc _ => ihf (.cons x (.cons acc ρ))⟩

theorem compXB_and_exactX_le_dynX_rkSiteD {S : Setup} {ℓ w cap : ℕ}
    {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (compKindIface S ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) :
    let A := compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (compKindSampCode S ℓ Pt MP w (hwPos hWin)) qc
    CompXB A E EC cm (exactX A E EC cm) ∧
      ∀ ρ : Env Γ, exactX A E EC cm ρ ≤ dynX A (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) cm ρ := by
  intro A E EC
  have hFin := compKindAnsPred_active_finite (S := S) (cap := cap) hLaw MP (hwPos hWin)
  refine ⟨compXB_exactX_on A E EC hFin cm hU, fun ρ => ?_⟩
  rw [exactX_eq_activeAnsPred A E EC cm ρ hU,
      dynX_eq_activeAnsPred A (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) cm ρ hU]
  refine exactX_le_dynX (activeAnsPred e2eActiveTag A) E EC
    (rkSiteD S ℓ Pt MP w (hwPos hWin) qc) (gsuppFiniteAll_activeAnsPred hFin) (fun _ _ => True)
    (fun e ρ' _ => exprCalls_opX_le_rkPureOpW ℓ Pt w hWin e ρ')
    (fun s' _ e ρ' _ => by
      change (compKindSampCode S ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') + 6 ≤ 6
      rw [show (compKindSampCode S ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') = 0 from
        unifSampCodeR_XS (I := compKindIface S ℓ Pt MP w (hwPos hWin))
          (atomicBaseRand ℓ Pt w (hwPos hWin)) rfl s' (e.eval ρ')])
    (fun _ _ _ _ _ => le_rfl) cm ρ (sitesOK_true _ cm ρ)

end RkSiteD

/-! ## §3. `compKindAnsPred` Answer-Fitting Bounds -/

section AnsPredBounds

private theorem e2eOp_sLay_layEnc {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y =
    kindWireAnsEnc S ℓ Pt ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)
      ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
  rcases o with (_ | oc) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · cases oc <;> [exact sessCodLay_layEnc (.curve .decEncCheck) y;
      exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y]
  · exact sessCodLay_layEnc .ptEnc y
  · exact sessCodLay_layEnc .ptDec y
  · exact sessCodLay_layEnc (.sym os) y
  · exact sessCodLay_layEnc (.spqr osp) y
  · exact pqxdhOp_layEnc ℓ Pt op x y

theorem compKindAnsPred_valFitsW {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30)
    (g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag) (hg : e2eActiveTag g)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod g).denote)
    (hA : compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap g x y) :
    ValFitsW w (aEnc ℓ Pt) ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod g) y := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1
  rcases g with (⟨o, ho⟩ | (s | ⟨⟩)) | _
  · have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hA hg)
    have := e2eOpGuardCap_le_18ell_23 ℓ o
    refine valFitsW_of_layNoNatTag _ (e2eOpCod_noNatTag MP _ o ho) y ?_
    rw [e2eOp_sLay_layEnc MP (hwPos hWin) o ho x y]
    exact lt_of_le_of_lt h (lt_of_lt_of_le (by omega : e2eOpGuardCap ℓ o < 2 ^ 64) h2pow)
  · nomatch s
  · dsimp only [compKindAnsPred] at hA
    have h := (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA
    refine keyIndRespLay_valFitsW ℓ w Pt y ?_
    rw [keyIndRespLay_layEnc ℓ Pt y]
    exact lt_of_le_of_lt h (lt_of_lt_of_le (by omega : cap < 2 ^ 64) h2pow)
  · exact hg.elim

theorem compKindAnsPred_sat_op {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [Zero Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hnh : isNonHmacE2EOp o = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))).denote)
    (hA : compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap (.inl (.inl ⟨o, ho⟩)) x y) :
    let codT := (compKindIface S ℓ Pt MP w (hwPos hWin)).cod (.inl (.inl ⟨o, ho⟩))
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT (adm_noTbl codT (e2eOpCod_adm MP _ o ho))) y).length ≤
      e2eOpGuardCap ℓ o ∧
    Sat (aEnc ℓ Pt) codT (ofCapAndNat (e2eOpGuardCap ℓ o) 0 codT) y := by
  intro codT
  have hlen : (layEnc (aEnc ℓ Pt) (sLay ℓ Pt codT
      (adm_noTbl codT (e2eOpCod_adm MP _ o ho))) y).length ≤ e2eOpGuardCap ℓ o := by
    rw [e2eOp_sLay_layEnc MP (hwPos hWin) o ho x y]
    exact (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hA hnh)
  exact ⟨hlen, sat_ofCapAndNat_of_layEnc codT (e2eOpCod_adm MP _ o ho) y
    (by rw [sLayPt_layEnc_eq_sLay]; exact hlen)
    (natLeavesLt_of_layNoNatTag 1 _ (e2eOpCod_noNatTag MP _ o ho) y)⟩

end AnsPredBounds

/-! ## §4. `KindOK` (`SessOK` + `compQFit`) Combinators -/

section KindOKAlgebra

variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

private theorem env_liftRen {Γ Δ : List (Ty S₀)} {a : Ty S₀}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ v) = (Env.cons x ρ).get v
  | _, .zero => rfl
  | _, .succ v => hξ v

theorem compQFit_renameM (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) {Δ : List (Ty S₀)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      (compQFit A Q_dom (c.renameM ξ) ρ' ↔ compQFit A Q_dom c ρ) := by
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => intro _ _ _ _ _; exact Iff.rfl
  | query _ e => intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
  | bind c _ ihc ihk =>
      intro _ ξ ρ ρ' hξ
      simp only [Comp.renameM, compQFit, wireEval_renameM c ξ ρ ρ' hξ, ihc ξ ρ ρ' hξ]
      exact and_congr_right fun _ => forall₂_congr fun x _ =>
        ihk (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | ite b _ _ ihc ihd =>
      intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval b hξ]
      cases b.eval ρ <;> simp [ihc ξ ρ ρ' hξ, ihd ξ ρ ρ' hξ]
  | caseOpt e _ _ ihn ihs =>
      intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | none => exact ihn ξ ρ ρ' hξ
      | some x => exact ihs (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | caseSum e _ _ ihl ihr =>
      intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval e hξ]
      cases e.eval ρ with
      | inl x => exact ihl (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
      | inr y => exact ihr (liftRen ξ) (.cons y ρ) (.cons y ρ') (env_liftRen hξ y)
  | iter _ e body ihb =>
      intro _ ξ ρ ρ' hξ; dsimp only [Comp.renameM, compQFit]
      rw [Expr.renameM_eval e hξ, show (fun a => wireEval (body.renameM (liftRen ξ)) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) from
        funext fun a => wireEval_renameM body (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)]
      exact forall₂_congr fun _ _ => forall₂_congr fun a _ =>
        ihb (liftRen ξ) (.cons a ρ) (.cons a ρ') (env_liftRen hξ a)
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp | consumeFirstM _ l _ _ ihp =>
      intro _ ξ ρ ρ' hξ; simp only [Comp.renameM, compQFit, Expr.renameM_eval l hξ]
      exact forall₂_congr fun x _ => ihp (liftRen ξ) (.cons x ρ) (.cons x ρ') (env_liftRen hξ x)
  | foldM _ l z f ihf =>
      intro _ ξ ρ ρ' hξ; dsimp only [Comp.renameM, compQFit]
      rw [Expr.renameM_eval l hξ, Expr.renameM_eval z hξ,
        show (fun x acc => wireEval (f.renameM (liftRen (liftRen ξ))) (.cons x (.cons acc ρ'))) =
            (fun x acc => wireEval f (.cons x (.cons acc ρ))) from
          funext fun x => funext fun acc =>
            wireEval_renameM f (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
              (env_liftRen (env_liftRen hξ acc) x)]
      exact forall₂_congr fun _ _ => forall₂_congr fun x _ => forall₂_congr fun acc _ =>
        ihf (liftRen (liftRen ξ)) (.cons x (.cons acc ρ)) (.cons x (.cons acc ρ'))
          (env_liftRen (env_liftRen hξ acc) x)

structure KindOK (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (W : SiteD O I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (P : Env Γ → Prop) (cm : Comp O I Γ t) (Q : Env Γ → t.denote → Prop) (B : ℕ) : Prop where
  sok : SessOK w enc A W P cm Q B
  qfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → compQFit A Q_dom cm ρ

section KindOKExplicit
variable {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}

theorem KindOK.ret (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hq : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprWork W.f e ρ ≤ B) :
    KindOK w enc A Q_dom W P (.ret e) Q B where
  sok := SessOK.ret A W hfits hq hdyn
  qfit _ _ _ := trivial

theorem KindOK.sample (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S₀)} {P : Env Γ → Prop} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s))
    {Q : Env Γ → (I.smp.sTy s).denote → Prop} {Be Bs : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      W.s s (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support (I.smp.samp s (e.eval ρ)), ValFitsW w enc (I.smp.sTy s) y ∧ Q ρ y) :
    KindOK w enc A Q_dom W P (.sample s e) Q (Be + Bs) where
  sok := SessOK.sample s e he hsmp
  qfit _ _ _ := trivial

theorem KindOK.query (A : AnsPred I) (Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S₀)} {P : Env Γ → Prop} (g : I.Tag) (e : Expr O Γ (I.dom g))
    {Q : Env Γ → (I.cod g).denote → Prop} {Be Bq : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      W.q g (e.eval ρ) ≤ Bq ∧ Q_dom g (e.eval ρ))
    (hq : ∀ ρ, P ρ → EnvFitsW w enc ρ → ∀ y, A g (e.eval ρ) y →
      ValFitsW w enc (I.cod g) y ∧ Q ρ y) :
    KindOK w enc A Q_dom W P (.query g e) Q (Be + Bq) where
  sok := SessOK.query g e (fun ρ hp hρ => ⟨(he ρ hp hρ).1, (he ρ hp hρ).2.1, (he ρ hp hρ).2.2.1⟩) hq
  qfit ρ hp hρ := (he ρ hp hρ).2.2.2

end KindOKExplicit

section KindOKRules
variable {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
  {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

theorem KindOK.conseq {Γ : List (Ty S₀)} {t : Ty S₀}
    {P P' : Env Γ → Prop} {cm : Comp O I Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KindOK w enc A Q_dom W P cm Q B)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    KindOK w enc A Q_dom W P' cm Q' B' where
  sok := h.sok.conseq hP hQ hB
  qfit ρ hp hρ := h.qfit ρ (hP ρ hp) hρ

theorem KindOK.bind {Γ : List (Ty S₀)} {a b : Ty S₀}
    {P : Env Γ → Prop} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : KindOK w enc A Q_dom W P c Qa Bc)
    (hk : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y) Bk) :
    KindOK w enc A Q_dom W P (.bind c k) Qb (Bc + Bk) where
  sok := hc.sok.bind hk.sok
  qfit ρ hp hρ := ⟨hc.qfit ρ hp hρ, fun x hx =>
    hk.qfit (.cons x ρ) ⟨hp, hc.sok.post ρ hp hρ x hx⟩ ⟨hc.sok.valFitsW hp hρ hx, hρ⟩⟩

theorem KindOK.ite {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : Env Γ → Prop} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {Bb Bbody : ℕ}
    (hb : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc b ρ ∧ exprWork W.f b ρ ≤ Bb)
    (hc : KindOK w enc A Q_dom W (fun ρ => P ρ ∧ b.eval ρ = true) c Q Bbody)
    (hd : KindOK w enc A Q_dom W (fun ρ => P ρ ∧ b.eval ρ = false) d Q Bbody) :
    KindOK w enc A Q_dom W P (.ite b c d) Q (Bb + Bbody) where
  sok := hc.sok.ite hb hd.sok
  qfit ρ hp hρ := by
    dsimp only [compQFit]; cases hx : b.eval ρ <;> [exact hd.qfit ρ ⟨hp, hx⟩ hρ; exact hc.qfit ρ ⟨hp, hx⟩ hρ]

theorem KindOK.caseOpt {Γ : List (Ty S₀)} {a t : Ty S₀}
    {P : Env Γ → Prop} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      ∀ x, e.eval ρ = some x → Qa ρ x)
    (hn : KindOK w enc A Q_dom W (fun ρ => P ρ ∧ e.eval ρ = none) n Q Bbody)
    (hs : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Q (envTl ρ') y) Bbody) :
    KindOK w enc A Q_dom W P (.caseOpt e n s) Q (Be + Bbody) where
  sok := SessOK.caseOpt he hn.sok hs.sok
  qfit ρ hp hρ := by
    obtain ⟨hef, _, hex⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef; dsimp only [compQFit]
    cases hx : e.eval ρ with
    | none => exact hn.qfit ρ ⟨hp, hx⟩ hρ
    | some x => rw [hx] at hev; exact hs.qfit (.cons x ρ) ⟨hp, hex x hx⟩ ⟨hev, hρ⟩

theorem KindOK.caseSum {Γ : List (Ty S₀)} {a b t : Ty S₀}
    {P : Env Γ → Prop} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      (∀ x, e.eval ρ = .inl x → Qa ρ x) ∧ (∀ y, e.eval ρ = .inr y → Qb ρ y))
    (hl : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Q (envTl ρ') z) Bbody) :
    KindOK w enc A Q_dom W P (.caseSum e l r) Q (Be + Bbody) where
  sok := SessOK.caseSum he hl.sok hr.sok
  qfit ρ hp hρ := by
    obtain ⟨hef, _, hxa, hxb⟩ := he ρ hp hρ
    have hev := exprFitsW_val w enc e ρ hρ hef; dsimp only [compQFit]
    cases hx : e.eval ρ with
    | inl x => rw [hx] at hev; exact hl.qfit (.cons x ρ) ⟨hp, hxa x hx⟩ ⟨hev, hρ⟩
    | inr y => rw [hx] at hev; exact hr.qfit (.cons y ρ) ⟨hp, hxb y hx⟩ ⟨hev, hρ⟩

theorem KindOK.renameM {Γ Δ : List (Ty S₀)} {t : Ty S₀}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : KindOK w enc A Q_dom W P cm Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    KindOK w enc A Q_dom W P' (cm.renameM ξ) Q' B where
  sok := h.sok.renameM ξ hpull
  qfit ρ' hp' hρ' := by
    obtain ⟨ρ, hp, hρ, hξ, _⟩ := hpull ρ' hp' hρ'
    exact (compQFit_renameM A Q_dom cm ξ ρ ρ' hξ).mpr (h.qfit ρ hp hρ)

theorem KindOK.iter {Γ : List (Ty S₀)} {t : Ty S₀}
    {P : Env Γ → Prop} (n : ℕ) (e : Expr O Γ t) (body : Comp O I (t :: Γ) t)
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ} (hn : Fits w n)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧ exprWork W.f e ρ ≤ Be ∧
      Inv ρ 0 (e.eval ρ))
    (hb : ∀ j < n, KindOK w enc A Q_dom W
      (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      body (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    KindOK w enc A Q_dom W P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb) where
  sok := SessOK.iter n e body Inv hn he (fun j hj => (hb j hj).sok)
  qfit ρ hp hρ j hj a ha := by
    have hinv : ∀ k ≤ n, ∀ b ∈ gsupp I A (iterM (fun x => wireEval body (.cons x ρ)) k (e.eval ρ)),
        ValFitsW w enc t b ∧ Inv ρ k b := by
      intro k
      induction k with
      | zero =>
          intro _ b hb'; cases mem_gsupp_pure hb'
          exact ⟨exprFitsW_val w enc e ρ hρ (he ρ hp hρ).1, (he ρ hp hρ).2.2⟩
      | succ k ih =>
          intro hk b hb'; rw [iterM_succ_right] at hb'
          obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind hb'
          obtain ⟨hva0, hia0⟩ := ih (Nat.le_of_succ_le hk) a0 ha0
          have hbk := (hb k (Nat.lt_of_succ_le hk)).sok
          exact ⟨hbk.valFitsW (ρ := .cons a0 ρ) ⟨hp, hia0⟩ ⟨hva0, hρ⟩ ha1,
            hbk.post (.cons a0 ρ) ⟨hp, hia0⟩ ⟨hva0, hρ⟩ b ha1⟩
    obtain ⟨hva, hia⟩ := hinv j (Nat.le_of_lt hj) a ha
    exact (hb j hj).qfit (.cons a ρ) ⟨hp, hia⟩ ⟨hva, hρ⟩

private theorem list_qfit {Γ : List (Ty S₀)} {a t : Ty S₀} {P : Env Γ → Prop}
    {K : ℕ} {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) t}
    {El : Env Γ → a.denote → Prop} {Q : Env (a :: Γ) → t.denote → Prop} {B : ℕ}
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ ∀ x ∈ (l.eval ρ).take K, El ρ x)
    (hp : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ El (envTl ρ') (envHd ρ')) p Q B)
    (ρ : Env Γ) (hP : P ρ) (hρ : EnvFitsW w enc ρ) :
    ∀ x ∈ (l.eval ρ).take K, compQFit A Q_dom p (.cons x ρ) := fun x hx =>
  hp.qfit (.cons x ρ) ⟨hP, (hl ρ hP hρ).2 x hx⟩
    ⟨(exprFitsW_val w enc l ρ hρ (hl ρ hP hρ).1).2 x (List.mem_of_mem_take hx), hρ⟩

theorem KindOK.findM {Γ : List (Ty S₀)} {a : Ty S₀}
    {P : Env Γ → Prop} (K M : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ M ∧ ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hp : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp) :
    KindOK w enc A Q_dom W P (.findM K l p)
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + M * Bp) where
  sok := SessOK.findM K M l p hK hl hp.sok
  qfit := list_qfit (fun ρ hP hρ => ⟨(hl ρ hP hρ).1, (hl ρ hP hρ).2.2.2⟩) hp

theorem KindOK.anyM {Γ : List (Ty S₀)} {a : Ty S₀}
    {P : Env Γ → Prop} (K M : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I (a :: Γ) .bool)
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ M ∧ ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hp : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp) :
    KindOK w enc A Q_dom W P (.anyM K l p) (fun _ _ => True) (Bl + M * Bp) where
  sok := SessOK.anyM K M l p hK hl hp.sok
  qfit := list_qfit (fun ρ hP hρ => ⟨(hl ρ hP hρ).1, (hl ρ hP hρ).2.2.2⟩) hp

private theorem loopX_const_le {α : Type} (K L_cap B : ℕ) (xs : List α) (f : α → ℕ)
    (hlen : (xs.take K).length ≤ L_cap) (hf : ∀ x ∈ xs.take K, f x ≤ B) :
    loopX K xs f ≤ L_cap * B := by
  have h1 := loopX_mono K xs f (fun _ => B) hf
  unfold loopX at h1 ⊢
  exact (h1.trans (by simp only [List.map_const', List.sum_replicate, smul_eq_mul, le_refl])).trans
    (Nat.mul_le_mul_right B hlen)

private theorem gsupp_mapML {α β : Type} (A : AnsPred I)
    (f : α → OracleComp (unifSpec + wireSpec I) β) (P_out : β → Prop) :
    ∀ (xs : List α), (∀ x ∈ xs, ∀ y ∈ gsupp I A (f x), P_out y) →
      ∀ ys ∈ gsupp I A (mapML f xs), ys.length = xs.length ∧ ∀ y ∈ ys, P_out y
  | [], _ => fun _ hys => by cases mem_gsupp_pure hys; exact ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs, hxs => fun _ hys => by
      obtain ⟨y, hy, hrest⟩ := mem_gsupp_bind hys
      obtain ⟨ys', hys', hret⟩ := mem_gsupp_bind hrest; cases mem_gsupp_pure hret
      obtain ⟨hlen, hall⟩ := gsupp_mapML A f P_out xs (fun z hz => hxs z (List.mem_cons_of_mem x hz)) ys' hys'
      exact ⟨by simp [hlen], fun u hu =>
        (List.mem_cons.1 hu).elim (fun h => h.symm ▸ hxs x List.mem_cons_self y hy) (hall u)⟩

theorem KindOK.mapM {Γ : List (Ty S₀)} {a b : Ty S₀}
    {P : Env Γ → Prop} (K L_cap : ℕ) (l : Expr O Γ (.list a)) (f : Comp O I (a :: Γ) b)
    {El : Env Γ → a.denote → Prop} {Eb : Env Γ → b.denote → Prop} {Bl Bf : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ L_cap ∧ ∀ x ∈ (l.eval ρ).take K, El ρ x)
    (hf : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ El (envTl ρ') (envHd ρ')) f
      (fun ρ' y => Eb (envTl ρ') y) Bf) :
    KindOK w enc A Q_dom W P (.mapM K l f)
      (fun ρ ys => ys.length ≤ L_cap ∧ ∀ y ∈ ys, Eb ρ y) (Bl + L_cap * Bf) where
  sok := {
    fits := fun ρ hP hρ =>
      let ⟨hlf, _, _, hel⟩ := hl ρ hP hρ
      ⟨hK, hlf, fun x hx => hf.sok.fits (.cons x ρ) ⟨hP, hel x hx⟩
        ⟨(exprFitsW_val w enc l ρ hρ hlf).2 x (List.mem_of_mem_take hx), hρ⟩⟩
    post := fun ρ hP hρ ys hys =>
      let ⟨hlf, _, hlen, hel⟩ := hl ρ hP hρ
      let ⟨hlEq, hall⟩ := gsupp_mapML A (fun x => wireEval f (.cons x ρ)) (Eb ρ) ((l.eval ρ).take K)
        (fun x hx => hf.sok.post (.cons x ρ) ⟨hP, hel x hx⟩
          ⟨(exprFitsW_val w enc l ρ hρ hlf).2 x (List.mem_of_mem_take hx), hρ⟩) ys hys
      ⟨hlEq.le.trans hlen, hall⟩
    dyn := fun ρ hP hρ =>
      let ⟨hlf, hlw, hlen, hel⟩ := hl ρ hP hρ
      Nat.add_le_add hlw (loopX_const_le K L_cap Bf (l.eval ρ) _ hlen fun x hx =>
        hf.sok.dyn (.cons x ρ) ⟨hP, hel x hx⟩
          ⟨(exprFitsW_val w enc l ρ hρ hlf).2 x (List.mem_of_mem_take hx), hρ⟩)
  }
  qfit := list_qfit (fun ρ hP hρ => ⟨(hl ρ hP hρ).1, (hl ρ hP hρ).2.2.2⟩) hf

private theorem gsupp_consumeFirstML {α : Type} (A : AnsPred I)
    (p : α → OracleComp (unifSpec + wireSpec I) Bool) (mk : α → α)
    (P_el : α → Prop) (hmk : ∀ x, P_el x → P_el (mk x)) :
    ∀ (xs : List α), (∀ x ∈ xs, P_el x) →
      ∀ r ∈ gsupp I A (consumeFirstML p mk xs), r.2.length = xs.length ∧ (∀ y ∈ r.2, P_el y)
  | [], _ => fun _ hr => by cases mem_gsupp_pure hr; exact ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs, hxs => fun _ hr => by
      obtain ⟨b, _, hb⟩ := mem_gsupp_bind hr
      cases b with
      | false =>
          obtain ⟨r', hr', hret⟩ := mem_gsupp_bind hb; cases mem_gsupp_pure hret
          obtain ⟨hlen, h2⟩ := gsupp_consumeFirstML A p mk P_el hmk xs
            (fun z hz => hxs z (List.mem_cons_of_mem x hz)) r' hr'
          exact ⟨by simp [hlen], fun y hy =>
            (List.mem_cons.1 hy).elim (fun h => h.symm ▸ hxs x List.mem_cons_self) (h2 y)⟩
      | true =>
          cases mem_gsupp_pure hb
          exact ⟨by simp, fun y hy => (List.mem_cons.1 hy).elim
            (fun h => h.symm ▸ hmk x (hxs x List.mem_cons_self)) (fun hy' => hxs y (List.mem_cons_of_mem x hy'))⟩

theorem KindOK.consumeFirstM {Γ : List (Ty S₀)} {a : Ty S₀}
    {P : Env Γ → Prop} (K L_cap : ℕ) (l : Expr O Γ (.list a))
    (p : Comp O I (a :: Γ) .bool) (mk : Expr O (a :: Γ) a)
    {El : Env Γ → a.denote → Prop} {Bl Bp Bmk : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ((l.eval ρ).take K).length ≤ L_cap ∧ ∀ x ∈ (l.eval ρ).take K, El ρ x)
    (hp : KindOK w enc A Q_dom W (fun ρ' => P (envTl ρ') ∧ El (envTl ρ') (envHd ρ')) p
      (fun _ _ => True) Bp)
    (hmk : ∀ ρ x, P ρ → EnvFitsW w enc ρ → ValFitsW w enc a x → El ρ x →
      exprFitsW w enc mk (.cons x ρ) ∧ exprWork W.f mk (.cons x ρ) ≤ Bmk ∧
        El ρ (mk.eval (.cons x ρ))) :
    KindOK w enc A Q_dom W P (.consumeFirstM K l p mk)
      (fun ρ r => r.2.length ≤ L_cap ∧ (∀ y ∈ r.2, El ρ y)) (Bl + L_cap * (Bp + Bmk)) where
  sok := {
    fits := fun ρ hP hρ =>
      let ⟨hlf, _, _, hel⟩ := hl ρ hP hρ
      ⟨hK, hlf, fun x hx =>
        let hvx := (exprFitsW_val w enc l ρ hρ hlf).2 x (List.mem_of_mem_take hx)
        ⟨hp.sok.fits (.cons x ρ) ⟨hP, hel x hx⟩ ⟨hvx, hρ⟩, (hmk ρ x hP hρ hvx (hel x hx)).1⟩⟩
    post := fun ρ hP hρ r hr =>
      let ⟨hlf, _, hlen, hel⟩ := hl ρ hP hρ
      let ⟨hlEq, h2⟩ := gsupp_consumeFirstML A (fun x => wireEval p (.cons x ρ))
        (fun x => mk.eval (.cons x ρ)) (fun x => ValFitsW w enc a x ∧ El ρ x)
        (fun x ⟨hvx, hex⟩ =>
          let ⟨hmkf, _, hmke⟩ := hmk ρ x hP hρ hvx hex
          ⟨exprFitsW_val w enc mk (.cons x ρ) ⟨hvx, hρ⟩ hmkf, hmke⟩)
        ((l.eval ρ).take K)
        (fun x hx => ⟨(exprFitsW_val w enc l ρ hρ hlf).2 x (List.mem_of_mem_take hx), hel x hx⟩) r hr
      ⟨hlEq.le.trans hlen, fun y hy => (h2 y hy).2⟩
    dyn := fun ρ hP hρ =>
      let ⟨hlf, hlw, hlen, hel⟩ := hl ρ hP hρ
      Nat.add_le_add hlw (loopX_const_le K L_cap (Bp + Bmk) (l.eval ρ) _ hlen fun x hx =>
        let hvx := (exprFitsW_val w enc l ρ hρ hlf).2 x (List.mem_of_mem_take hx)
        Nat.add_le_add (hp.sok.dyn (.cons x ρ) ⟨hP, hel x hx⟩ ⟨hvx, hρ⟩)
          (hmk ρ x hP hρ hvx (hel x hx)).2.1)
  }
  qfit := list_qfit (fun ρ hP hρ => ⟨(hl ρ hP hρ).1, (hl ρ hP hρ).2.2.2⟩) hp

theorem KindOK.foldM {Γ : List (Ty S₀)} {a u : Ty S₀}
    {P : Env Γ → Prop} (K : ℕ) (l : Expr O Γ (.list a)) (z : Expr O Γ u)
    (f : Comp O I (a :: u :: Γ) u)
    (ElemOK : Env Γ → a.denote → Prop) (Inv : Env Γ → ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ} (hK : Fits w K)
    (hl : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc l ρ ∧ exprWork W.f l ρ ≤ Bl ∧
      ∀ x ∈ (l.eval ρ).take K, ElemOK ρ x)
    (hz : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc z ρ ∧ exprWork W.f z ρ ≤ Bz ∧
      Inv ρ 0 (z.eval ρ))
    (hf : ∀ j < K, KindOK w enc A Q_dom W
      (fun ρ'' => P (envTl (envTl ρ'')) ∧ ElemOK (envTl (envTl ρ'')) (envHd ρ'') ∧
        Inv (envTl (envTl ρ'')) j (envHd (envTl ρ'')))
      f (fun ρ'' y => Inv (envTl (envTl ρ'')) (j + 1) y) Bf) :
    KindOK w enc A Q_dom W P (.foldM K l z f)
      (fun ρ y => Inv ρ (min K (l.eval ρ).length) y) (Bl + Bz + K * Bf) where
  sok := SessOK.foldM K l z f ElemOK Inv hK hl hz (fun j hj => (hf j hj).sok)
  qfit ρ hP hρ j hjK x hx acc hacc := by
    obtain ⟨hlf, _, hle⟩ := hl ρ hP hρ
    have hlv := exprFitsW_val w enc l ρ hρ hlf
    obtain ⟨hjLen, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    have hxMem : (l.eval ρ)[j] ∈ (l.eval ρ).take K :=
      List.mem_take_iff_getElem.2 ⟨j, Nat.lt_min.mpr ⟨hjK, hjLen⟩, rfl⟩
    have hinv : ∀ k ≤ min K (l.eval ρ).length,
        ∀ b ∈ gsupp I A (foldML (fun x' acc' => wireEval f (.cons x' (.cons acc' ρ)))
          (z.eval ρ) ((l.eval ρ).take k)),
        ValFitsW w enc u b ∧ Inv ρ k b := by
      intro k hk
      induction k with
      | zero =>
          intro b hb; simp only [List.take_zero, foldML] at hb; cases mem_gsupp_pure hb
          exact ⟨exprFitsW_val w enc z ρ hρ (hz ρ hP hρ).1, (hz ρ hP hρ).2.2⟩
      | succ k ih =>
          intro b hb
          have hkLen : k < (l.eval ρ).length := Nat.lt_of_succ_le (hk.trans (Nat.min_le_right _ _))
          have hkK : k < K := Nat.lt_of_succ_le (hk.trans (Nat.min_le_left _ _))
          rw [List.take_succ_eq_append_getElem hkLen, foldML_append_single] at hb
          obtain ⟨acc0, hacc0, hacc1⟩ := mem_gsupp_bind hb
          obtain ⟨hvacc0, hiacc0⟩ := ih (Nat.le_of_succ_le hk) acc0 hacc0
          have hx0 : (l.eval ρ)[k] ∈ (l.eval ρ).take K :=
            List.mem_take_iff_getElem.2 ⟨k, Nat.lt_min.mpr ⟨hkK, hkLen⟩, rfl⟩
          have hfk := (hf k hkK).sok
          have hP2 : P (envTl (envTl (.cons (l.eval ρ)[k] (.cons acc0 ρ)))) ∧
              ElemOK (envTl (envTl (.cons (l.eval ρ)[k] (.cons acc0 ρ)))) (envHd (.cons (l.eval ρ)[k] (.cons acc0 ρ))) ∧
              Inv (envTl (envTl (.cons (l.eval ρ)[k] (.cons acc0 ρ)))) k (envHd (envTl (.cons (l.eval ρ)[k] (.cons acc0 ρ)))) :=
            ⟨hP, hle _ hx0, hiacc0⟩
          have hρ2 : EnvFitsW w enc (.cons (l.eval ρ)[k] (.cons acc0 ρ)) :=
            ⟨hlv.2 _ (List.mem_of_mem_take hx0), hvacc0, hρ⟩
          exact ⟨hfk.valFitsW hP2 hρ2 hacc1, hfk.post _ hP2 hρ2 b hacc1⟩
    obtain ⟨hvacc, hiacc⟩ := hinv j (Nat.le_min.mpr ⟨Nat.le_of_lt hjK, Nat.le_of_lt hjLen⟩) acc hacc
    have hP3 : P (envTl (envTl (.cons (l.eval ρ)[j] (.cons acc ρ)))) ∧
        ElemOK (envTl (envTl (.cons (l.eval ρ)[j] (.cons acc ρ)))) (envHd (.cons (l.eval ρ)[j] (.cons acc ρ))) ∧
        Inv (envTl (envTl (.cons (l.eval ρ)[j] (.cons acc ρ)))) j (envHd (envTl (.cons (l.eval ρ)[j] (.cons acc ρ)))) :=
      ⟨hP, hle _ hxMem, hiacc⟩
    have hρ3 : EnvFitsW w enc (.cons (l.eval ρ)[j] (.cons acc ρ)) :=
      ⟨hlv.2 _ (List.mem_of_mem_take hxMem), hvacc, hρ⟩
    exact (hf j hjK).qfit _ hP3 hρ3

end KindOKRules

@[expose] def qComp (w : ℕ) (H : OpHooks O) (G : IfHooks I)
    (qd : (g : I.Tag) → Shp (I.dom g) → Prop) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → AEnv Γ → Comp O I Γ t → Prop
  | _, _, _, .ret _ | _, _, _, .sample _ _ => True
  | _, _, ε, .query g e => qd g (aExpr w H ε e).1
  | _, _, ε, .bind c k => qComp w H G qd ε c ∧ qComp w H G qd (.cons (aComp w H G ε c).1 ε) k
  | _, _, ε, .ite _ c d => qComp w H G qd ε c ∧ qComp w H G qd ε d
  | _, _, ε, .caseOpt (t := a) e n s =>
      qComp w H G qd ε n ∧ qComp w H G qd (.cons (show Shp a from (aExpr w H ε e).1) ε) s
  | _, _, ε, .caseSum e l r =>
      let re := aExpr w H ε e
      qComp w H G qd (.cons re.1.1 ε) l ∧ qComp w H G qd (.cons re.1.2 ε) r
  | _, t, ε, .iter n e body =>
      qComp w H G qd (.cons (loopShp t (fun s => aComp w H G (.cons s ε) body) (aExpr w H ε e).1 n) ε) body
  | _, _, ε, .findM _ l p | _, _, ε, .anyM _ l p | _, _, ε, .mapM _ l p
  | _, _, ε, .consumeFirstM _ l p _ => qComp w H G qd (.cons (aExpr w H ε l).1.2 ε) p
  | _, u, ε, .foldM K l z f =>
      let rl := aExpr w H ε l
      qComp w H G qd (.cons rl.1.2 (.cons (loopShp u
        (fun s => aComp w H G (.cons rl.1.2 (.cons s ε)) f) (aExpr w H ε z).1 (min K rl.1.1)) ε)) f

private theorem qComp_sound (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool) (A : AnsPred I)
    {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop}
    (H : OpHooks O) (G : IfHooks I) (hH : H.Sound enc) (hS : G.SmpSound enc)
    (hA : G.AnsSound enc A) (qd : (g : I.Tag) → Shp (I.dom g) → Prop)
    (hqd : ∀ g sh x, Sat enc _ sh x → qd g sh → Q_dom g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ε : AEnv Γ) (ρ : Env Γ)
    (hρ : EnvSat enc ε ρ) (hok : (aComp w H G ε c).2) (hw : wComp w H G ε c)
    (hq : qComp w H G qd ε c) : compQFit A Q_dom c ρ := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query g e => exact hqd g _ _ (aExpr_sound w enc H hH e ε ρ hρ hok.1).2 hq
  | bind c _ ihc ihk =>
      exact ⟨ihc ε ρ hρ hok.1 hw.1 hq.1, fun x hx => ihk (.cons _ ε) (.cons x ρ)
        (envSat_cons enc ((aComp_sound w enc A H G hH hS hA c ε ρ hρ hok.1).2 x hx) hρ)
        hok.2.2 hw.2 hq.2⟩
  | ite b _ _ ihc ihd =>
      dsimp only [compQFit]; cases b.eval ρ <;> [exact ihd ε ρ hρ hok.2.2 hw.2.2 hq.2;
        exact ihc ε ρ hρ hok.2.1 hw.2.1 hq.1]
  | caseOpt e _ _ ihn ihs =>
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2; dsimp only [compQFit]
      cases hx : e.eval ρ with
      | none => exact ihn ε ρ hρ hok.2.1 hw.2.1 hq.1
      | some v => rw [hx] at se; exact ihs (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2 hq.2
  | caseSum e _ _ ihl ihr =>
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2; dsimp only [compQFit]
      cases hx : e.eval ρ with
      | inl v => rw [hx] at se; exact ihl (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.1 hw.2.1 hq.1
      | inr v => rw [hx] at se; exact ihr (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2 hq.2
  | iter n e body ihb =>
      intro j hj a ha
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.2.1).2
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2
      have hinv := gsupp_iterM_fits A (fun B b => B ≤ n → Sat enc _ (sh B) b) 1
        (fun x => wireEval body (.cons x ρ))
        (fun B b hb' b' hb'' hB => sat_mono enc _ _ _ _ (hb B (by omega)).2
          ((aComp_sound w enc A H G hH hS hA body _ _
            (envSat_cons enc (hb' (by omega)) hρ) (hb B (by omega)).1).2 b' hb''))
        j 0 (e.eval ρ) (fun _ => sat_mono enc _ _ _ _ h0 se) a ha (by simpa using Nat.le_of_lt hj)
      exact ihb (.cons _ ε) (.cons a ρ)
        (envSat_cons enc (sat_mono enc _ _ _ _ (hout j (Nat.le_of_lt hj)) (by simpa using hinv)) hρ)
        hw.2.1 hw.2.2 hq
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      intro x hx
      exact ihp (.cons _ ε) (.cons x ρ)
        (envSat_cons enc ((aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2.2 x (List.mem_of_mem_take hx)) hρ)
        hok.2.2 hw.2 hq
  | consumeFirstM _ l _ _ ihp =>
      intro x hx
      exact ihp (.cons _ ε) (.cons x ρ)
        (envSat_cons enc ((aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2.2 x (List.mem_of_mem_take hx)) hρ)
        hok.2.2.1 hw.2.1 hq
  | foldM K l z f ihf =>
      intro j hjK x hx acc hacc
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have sz := (aExpr_sound w enc H hH z ε ρ hρ hok.2.2.1).2
      obtain ⟨hjLen, rfl⟩ := List.getElem?_eq_some_iff.mp hx
      have hlenk : ((l.eval ρ).take j).length ≤ min K (aExpr w H ε l).1.1 := by
        rw [List.length_take]; exact min_le_min (Nat.le_of_lt hjK) sl.1
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2.2
      have hinv := gsupp_foldML_fits A
        (fun B b => B ≤ min K (aExpr w H ε l).1.1 → Sat enc _ (sh B) b)
        (fun x' => Sat enc _ (aExpr w H ε l).1.2 x') 1
        (fun x' acc' => wireEval f (.cons x' (.cons acc' ρ)))
        (fun B x' b hx' hb' b' hb'' hB => sat_mono enc _ _ _ _ (hb B (by omega)).2
          ((aComp_sound w enc A H G hH hS hA f _ _
            (envSat_cons enc hx' (envSat_cons enc (hb' (by omega)) hρ)) (hb B (by omega)).1).2 b' hb''))
        ((l.eval ρ).take j) 0 (z.eval ρ) (fun u hu => sl.2 u (List.mem_of_mem_take hu))
        (fun _ => sat_mono enc _ _ _ _ h0 sz) acc hacc (by simpa using hlenk)
      exact ihf (.cons _ (.cons _ ε)) (.cons (l.eval ρ)[j] (.cons acc ρ))
        (envSat_cons enc (sl.2 _ (List.getElem_mem hjLen))
          (envSat_cons enc (sat_mono enc _ _ _ _ (hout _ hlenk) (by simpa using hinv)) hρ))
        hw.2.2.1 hw.2.2.2 hq

theorem kindOK_of_aComp {w : ℕ} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {A : AnsPred I} {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
    (H : OpHooks O) (G : IfHooks I)
    (hH : H.Sound enc) (hS : G.SmpSound enc) (hA : G.AnsSound enc A)
    (cw : O.Op → ℕ) (ws : (s : I.smp.Samp) → Shp (I.smp.sDom s) → ℕ)
    (wq : (g : I.Tag) → Shp (I.dom g) → ℕ) (qd : (g : I.Tag) → Shp (I.dom g) → Prop)
    (hop : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → W.f o x ≤ cw o)
    (hsmp : ∀ s sh x, Sat enc _ sh x → W.s s x ≤ ws s sh)
    (hqry : ∀ g sh x, Sat enc _ sh x → W.q g x ≤ wq g sh)
    (hqd : ∀ g sh x, Sat enc _ sh x → qd g sh → Q_dom g x)
    {Γ : List (Ty S₀)} {t : Ty S₀} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (ε : AEnv Γ)
    (henv : ∀ ρ, P ρ → EnvFitsW w enc ρ → EnvSat enc ε ρ)
    (hok : (aComp w H G ε c).2) (hw : wComp w H G ε c) (hq : qComp w H G qd ε c)
    (hpost : ∀ ρ y, P ρ → EnvFitsW w enc ρ → Sat enc t (aComp w H G ε c).1 y → Q ρ y)
    (hwork : cWork w H G cw ws wq ε c ≤ B) :
    KindOK w enc A Q_dom W P c Q B where
  sok := sessOK_of_aComp H G hH hS hA cw ws wq hop hsmp hqry ε henv hok hw hpost hwork
  qfit ρ hp hρ := qComp_sound w enc A H G hH hS hA qd hqd c ε ρ (henv ρ hp hρ) hok hw hq

end KindOKAlgebra

/-! ## §5. `pureifyExpr` / `pureifyComp` & `lowerKindC` / `lowerKindE` Lowering Algebra -/

section LowerKindAlgebra

section PureifyDefs
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "E2E" => atomicE2EOps ℓ P C K decT encT

@[expose] def pureifyExpr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2E Γ t) (h : ExprOps IsPureE2EOp e) : Expr (atomicPureOps ℓ Pt) Γ t :=
  exprUnInl (exprUnInl e (exprOps_isInl_of_pure e h).1)
    (exprOps_exprUnInl e (exprOps_isInl_of_pure e h).1 (exprOps_isInl_of_pure e h).2)

@[expose] def pureifyComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp E2E I Γ t) (h : CompOps IsPureE2EOp c) : Comp (atomicPureOps ℓ Pt) I Γ t :=
  compUnInl (compUnInl c (compOps_isInl_of_pure c h).1)
    (compOps_compUnInl c (compOps_isInl_of_pure c h).1 (compOps_isInl_of_pure c h).2)

@[simp] theorem pureifyExpr_eval {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2E Γ t) (h : ExprOps IsPureE2EOp e) (ρ : Env Γ) :
    (pureifyExpr e h).eval ρ = e.eval ρ := by simp [pureifyExpr]

theorem pureifyComp_eq_of_eq {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {c₁ c₂ : Comp E2E I Γ t}
    (hc : c₁ = c₂) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = pureifyComp c₂ h₂ := by subst hc; rfl

end PureifyDefs

theorem exprUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (e : Expr (Ops.sum O₁ O₂) Γ t) (h : ExprOps IsInlOp e) (h' : ExprOps IsInlOp (e.renameM ξ)),
      exprUnInl (e.renameM ξ) h' = (exprUnInl e h).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o _ iha =>
      intro h h'; rcases o with o₁ | _
      · exact congrArg (Expr.op o₁) (iha ξ h.2 h'.2)
      · exact nomatch h.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro h h'; simp only [Expr.renameM, exprUnInl, ih ξ h h']
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
      intro h h'; simp only [Expr.renameM, exprUnInl, iha ξ h.1 h'.1, ihb ξ h.2 h'.2]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      intro h h'; simp only [Expr.renameM, exprUnInl, iha ξ h.1 h'.1, ihb (liftRen ξ) h.2 h'.2]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro h h'; simp only [Expr.renameM, exprUnInl, iha ξ h.1 h'.1, ihb ξ h.2.1 h'.2.1, ihc ξ h.2.2 h'.2.2]
  | caseOpt _ _ _ iha ihb ihc =>
      intro h h'; simp only [Expr.renameM, exprUnInl, iha ξ h.1 h'.1, ihb ξ h.2.1 h'.2.1, ihc (liftRen ξ) h.2.2 h'.2.2]
  | caseSum _ _ _ iha ihb ihc =>
      intro h h'
      simp only [Expr.renameM, exprUnInl, iha ξ h.1 h'.1, ihb (liftRen ξ) h.2.1 h'.2.1, ihc (liftRen ξ) h.2.2 h'.2.2]
  | foldrB _ _ _ _ iha ihb ihc =>
      intro h h'
      simp only [Expr.renameM, exprUnInl, iha ξ h.1 h'.1, ihb ξ h.2.1 h'.2.1, ihc (liftRen (liftRen ξ)) h.2.2 h'.2.2]

theorem compUnInl_renameM {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
      (c : Comp (Ops.sum O₁ O₂) I Γ t) (h : CompOps IsInlOp c) (h' : CompOps IsInlOp (c.renameM ξ)),
      compUnInl (c.renameM ξ) h' = (compUnInl c h).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e =>
      intro h h'; simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ e h h']
  | bind _ _ ihc ihk =>
      intro h h'; simp only [Comp.renameM, compUnInl, ihc ξ h.1 h'.1, ihk (liftRen ξ) h.2 h'.2]
  | ite b _ _ ihc ihd =>
      intro h h'; simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ b h.1 h'.1, ihc ξ h.2.1 h'.2.1, ihd ξ h.2.2 h'.2.2]
  | caseOpt e _ _ ihn ihs =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ e h.1 h'.1, ihn ξ h.2.1 h'.2.1, ihs (liftRen ξ) h.2.2 h'.2.2]
  | caseSum e _ _ ihl ihr =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ e h.1 h'.1, ihl (liftRen ξ) h.2.1 h'.2.1, ihr (liftRen ξ) h.2.2 h'.2.2]
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      intro h h'; simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ e h.1 h'.1, ihb (liftRen ξ) h.2 h'.2]
  | consumeFirstM _ l _ mk ihp =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ l h.1 h'.1,
        ihp (liftRen ξ) h.2.1 h'.2.1, exprUnInl_renameM (liftRen ξ) mk h.2.2 h'.2.2]
  | foldM _ l z _ ihf =>
      intro h h'
      simp only [Comp.renameM, compUnInl, exprUnInl_renameM ξ l h.1 h'.1,
        exprUnInl_renameM ξ z h.2.1 h'.2.1, ihf (liftRen (liftRen ξ)) h.2.2 h'.2.2]

private theorem compUnInl_congr {S₀ : Sig} {O₁ O₂ : Ops S₀} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} {Γ : List (Ty S₀)} {t : Ty S₀}
    {d₁ d₂ : Comp (Ops.sum O₁ O₂) I Γ t} (hd : d₁ = d₂)
    (p₁ : CompOps IsInlOp d₁) (p₂ : CompOps IsInlOp d₂) :
    compUnInl d₁ p₁ = compUnInl d₂ p₂ := by subst hd; rfl

theorem pureifyComp_congr_renameM {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {c₁ : Comp (atomicE2EOps ℓ P C K decT encT) I Δ t}
    {c₂ : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t}
    (hc : c₁ = c₂.renameM ξ) (h₁ : CompOps IsPureE2EOp c₁) (h₂ : CompOps IsPureE2EOp c₂) :
    pureifyComp c₁ h₁ = (pureifyComp c₂ h₂).renameM ξ := by
  subst hc; dsimp only [pureifyComp]
  have hInner := compUnInl_renameM ξ c₂ (compOps_isInl_of_pure c₂ h₂).1
    (compOps_isInl_of_pure (c₂.renameM ξ) h₁).1
  have hpMid : CompOps IsInlOp ((compUnInl c₂ (compOps_isInl_of_pure c₂ h₂).1).renameM ξ) :=
    (compOps_renameM _ ξ).2 (compOps_compUnInl c₂ _ (compOps_isInl_of_pure c₂ h₂).2)
  exact (compUnInl_congr hInner _ hpMid).trans (compUnInl_renameM ξ _ _ hpMid)

theorem inlR_renameM {S₀ : Sig} {O : Ops S₀} {ι₁ : Type} {T₁ : OracleSpec ι₁}
    (I' : Iface S₀ T₁) (Rt : RestQ S₀ T₁) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I' Γ t),
      Comp.inlR I' Rt (c.renameM ξ) = (Comp.inlR I' Rt c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 => simp only [Comp.renameM, Comp.inlR, ih1 ξ, ih2 (liftRen ξ)]
  | ite _ _ _ ih1 ih2 => simp only [Comp.renameM, Comp.inlR, ih1 ξ, ih2 ξ]
  | caseSum _ _ _ ih1 ih2 => simp only [Comp.renameM, Comp.inlR, ih1 (liftRen ξ), ih2 (liftRen ξ)]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      simp only [Comp.renameM, Comp.inlR, ih (liftRen ξ)]
  | foldM _ _ _ _ ih => simp only [Comp.renameM, Comp.inlR, ih (liftRen (liftRen ξ))]

theorem pureifyComp_wk1 {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ P C K decT encT) I Γ t)
    (hc : CompOps IsPureE2EOp c) (hw : CompOps IsPureE2EOp (Comp.wk1 (a := a) c)) :
    pureifyComp (Comp.wk1 (a := a) c) hw = Comp.wk1 (a := a) (pureifyComp c hc) :=
  pureifyComp_congr_renameM (fun ⦃_⦄ v => Var.succ (u := a) v) rfl hw hc

theorem untabled_isPureE2EOp (ℓ : ℕ) (Pt : Type) {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt)
    (o : (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : modelRawTbl ℓ Pt W MP o = none) : IsPureE2EOp o := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | _ | (_ | _))
  · trivial
  all_goals cases ho

private theorem qFree_of_isPureE2EOp {ℓ : ℕ} {Pt : Type} {ιW : Type} (W : OracleSpec ιW)
    (MP : ModelPrimArgs ℓ Pt) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (h : ExprOps IsPureE2EOp e) : qFree (modelRawTbl ℓ Pt W MP) e = true := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha => rcases o with (_ | _) | _ <;> [exact iha h.2; exact nomatch h.1; exact nomatch h.1]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => dsimp only [qFree]; rw [iha h.1, ihb h.2]; rfl
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      dsimp only [qFree]; rw [iha h.1, ihb h.2.1, ihc h.2.2]; rfl

section LowerKindLaws
variable (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
  (w : ℕ) (hw : 0 < w)

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KiIf" => e2eKeyIndTargetIface S ℓ Pt
local notation "KIf" => compKindIface S ℓ Pt MP w hw
local notation "KIR" => e2eKeyIndTargetIfaceR S ℓ Pt w hw
local notation "ME" => modelE ℓ Pt (keyIndSpec S)
local notation "MT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

theorem compOps_isPure_liftE_kind {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2EO Γ t) :
    CompOps IsPureE2EOp
      (Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (keyIndSpec S))
        (liftE KIR ME MT (noStbl KIR) e)) :=
  (compOps_inlR _ _ _).2 (compOps_liftC_of_untabled (I := KIR) (Emb := ME) (stbl := noStbl KIR)
    (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP) (untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP) (.ret e))

theorem compOps_isPure_liftC_kind {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp E2EO KiIf Γ t) :
    CompOps IsPureE2EOp
      (Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (keyIndSpec S))
        (liftC KIR ME MT (noStbl KIR) (reSampC (atomicSampFn ℓ Pt w hw) c))) :=
  (compOps_inlR _ _ _).2 (compOps_liftC_of_untabled (I := KIR) (Emb := ME) (stbl := noStbl KIR)
    (tblPostOps_isPureE2EOp ℓ Pt (keyIndSpec S) MP) (untabled_isPureE2EOp ℓ Pt (keyIndSpec S) MP)
    (reSampC (atomicSampFn ℓ Pt w hw) c))

@[expose] def lowerKindC {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp E2EO KiIf Γ t) : Comp (atomicPureOps ℓ Pt) KIf Γ t :=
  pureifyComp _ (compOps_isPure_liftC_kind S ℓ MP w hw c)

@[expose] def lowerKindE {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2EO Γ t) : Comp (atomicPureOps ℓ Pt) KIf Γ t :=
  pureifyComp _ (compOps_isPure_liftE_kind S ℓ MP w hw e)

theorem lowerKindC_ret {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2EO Γ t) : lowerKindC S ℓ MP w hw (.ret e) = lowerKindE S ℓ MP w hw e := rfl

theorem lowerKindC_bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp E2EO KiIf Γ a) (k : Comp E2EO KiIf (a :: Γ) b) :
    lowerKindC S ℓ MP w hw (.bind c k) =
      .bind (lowerKindC S ℓ MP w hw c) (lowerKindC S ℓ MP w hw k) := rfl

local notation "liftEK" =>
  fun e => Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (keyIndSpec S))
    (liftE KIR ME MT (noStbl KIR) e)
local notation "liftCK" =>
  fun c => Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (keyIndSpec S))
    (liftC KIR ME MT (noStbl KIR) (reSampC (I := KiIf) (atomicSampFn ℓ Pt w hw) c))

theorem lowerKindE_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2EO Γ t) (h : ExprOps IsPureE2EOp e) :
    lowerKindE S ℓ MP w hw e = .ret (pureifyExpr e h) :=
  pureifyComp_eq_of_eq (c₂ := Comp.ret (I := KIf) e)
    (congrArg (Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (keyIndSpec S)))
      (liftE_of_qFree KIR ME MT (noStbl KIR) e (qFree_of_isPureE2EOp (keyIndSpec S) MP e h))) _ h

theorem lowerKindE_tabledOp {Γ : List (Ty (atomicSig ℓ Pt))} (o : (E2EO).Op)
    (ho : (MT o).isSome = true) (a : Expr E2EO Γ ((E2EO).dom o))
    (hpost : ExprOps IsPureE2EOp (((MT o).get ho).postE Γ)) :
    lowerKindE S ℓ MP w hw (.op o a) =
      .bind (lowerKindE S ℓ MP w hw a)
        (.bind (.query (I := KIf) (.inl (.inl ⟨o, ho⟩)) (.var .zero))
          (.ret (pureifyExpr (((MT o).get ho).postE Γ) hpost))) :=
  pureifyComp_eq_of_eq (c₂ := .bind (liftEK a)
    (.bind (.query (I := KIf) (.inl (.inl ⟨o, ho⟩)) (.var .zero)) (.ret (((MT o).get ho).postE Γ))))
    (by simp only [liftE, ho, ↓reduceDIte, Comp.inlR]; rfl) _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw a, trivial, hpost⟩

theorem lowerKindC_ite_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr E2EO Γ .bool) (c d : Comp E2EO KiIf Γ t) (hb : ExprOps IsPureE2EOp b) :
    lowerKindC S ℓ MP w hw (.ite b c d) =
      .ite (pureifyExpr b hb) (lowerKindC S ℓ MP w hw c) (lowerKindC S ℓ MP w hw d) :=
  pureifyComp_eq_of_eq (c₂ := .ite b (liftCK c) (liftCK d))
    (by dsimp only [reSampC, liftC]; simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP b hb, ↓reduceIte, Comp.inlR])
    _ ⟨hb, compOps_isPure_liftC_kind S ℓ MP w hw c, compOps_isPure_liftC_kind S ℓ MP w hw d⟩

theorem lowerKindC_caseOpt_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2EO Γ (.opt a)) (n : Comp E2EO KiIf Γ t) (s : Comp E2EO KiIf (a :: Γ) t)
    (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.caseOpt e n s) =
      .caseOpt (pureifyExpr e he) (lowerKindC S ℓ MP w hw n) (lowerKindC S ℓ MP w hw s) :=
  pureifyComp_eq_of_eq (c₂ := .caseOpt e (liftCK n) (liftCK s))
    (by dsimp only [reSampC, liftC]; simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP e he, ↓reduceIte, Comp.inlR])
    _ ⟨he, compOps_isPure_liftC_kind S ℓ MP w hw n, compOps_isPure_liftC_kind S ℓ MP w hw s⟩

theorem lowerKindC_caseSum_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2EO Γ (.sum a b)) (l : Comp E2EO KiIf (a :: Γ) t) (r : Comp E2EO KiIf (b :: Γ) t)
    (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.caseSum e l r) =
      .caseSum (pureifyExpr e he) (lowerKindC S ℓ MP w hw l) (lowerKindC S ℓ MP w hw r) :=
  pureifyComp_eq_of_eq (c₂ := .caseSum e (liftCK l) (liftCK r))
    (by dsimp only [reSampC, liftC]; simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP e he, ↓reduceIte, Comp.inlR])
    _ ⟨he, compOps_isPure_liftC_kind S ℓ MP w hw l, compOps_isPure_liftC_kind S ℓ MP w hw r⟩

theorem lowerKindC_sample_pure {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : (KiIf).smp.Samp) (e : Expr E2EO Γ ((KiIf).smp.sDom s)) (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.sample s e) = .sample (I := KIf) s (pureifyExpr e he) :=
  pureifyComp_eq_of_eq (c₂ := .sample (I := KIf) s e)
    (by dsimp only [reSampC, reSampI, e2eKeyIndTargetIfaceR, liftC, noStbl]
        rw [qFree_of_isPureE2EOp (keyIndSpec S) MP e he]; rfl) _ he

theorem lowerKindC_query_pure {Γ : List (Ty (atomicSig ℓ Pt))}
    (g : (KiIf).Tag) (e : Expr E2EO Γ ((KiIf).dom g)) (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.query g e) =
      .query (I := KIf) (.inl (.inr (.inr g))) (pureifyExpr e he) :=
  pureifyComp_eq_of_eq (c₂ := .query (I := KIf) (.inl (.inr (.inr g))) e)
    (by dsimp only [reSampC, reSampI, e2eKeyIndTargetIfaceR, liftC]
        rw [qFree_of_isPureE2EOp (keyIndSpec S) MP e he]; rfl) _ he

theorem lowerKindC_iter_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (n : ℕ) (e : Expr E2EO Γ t) (body : Comp E2EO KiIf (t :: Γ) t) (he : ExprOps IsPureE2EOp e) :
    lowerKindC S ℓ MP w hw (.iter n e body) =
      .iter n (pureifyExpr e he) (lowerKindC S ℓ MP w hw body) :=
  pureifyComp_eq_of_eq (c₂ := .iter n e (liftCK body))
    (by dsimp only [reSampC, liftC]; simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP e he, ↓reduceIte, Comp.inlR])
    _ ⟨he, compOps_isPure_liftC_kind S ℓ MP w hw body⟩

theorem lowerKindC_findM_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr E2EO Γ (.list a)) (p : Comp E2EO KiIf (a :: Γ) .bool)
    (hl : ExprOps IsPureE2EOp l) :
    lowerKindC S ℓ MP w hw (.findM K l p) =
      .findM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw p) :=
  pureifyComp_eq_of_eq (c₂ := .findM K l (liftCK p))
    (by dsimp only [reSampC, liftC]; simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP l hl, ↓reduceIte, Comp.inlR])
    _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw p⟩

theorem lowerKindC_anyM_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr E2EO Γ (.list a)) (p : Comp E2EO KiIf (a :: Γ) .bool)
    (hl : ExprOps IsPureE2EOp l) :
    lowerKindC S ℓ MP w hw (.anyM K l p) =
      .anyM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw p) :=
  pureifyComp_eq_of_eq (c₂ := .anyM K l (liftCK p))
    (by dsimp only [reSampC, liftC]; simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP l hl, ↓reduceIte, Comp.inlR])
    _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw p⟩

theorem lowerKindC_mapM_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr E2EO Γ (.list a)) (f : Comp E2EO KiIf (a :: Γ) b)
    (hl : ExprOps IsPureE2EOp l) :
    lowerKindC S ℓ MP w hw (.mapM K l f) =
      .mapM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw f) :=
  pureifyComp_eq_of_eq (c₂ := .mapM K l (liftCK f))
    (by dsimp only [reSampC, liftC]; simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP l hl, ↓reduceIte, Comp.inlR])
    _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw f⟩

theorem lowerKindC_consumeFirstM_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr E2EO Γ (.list a)) (p : Comp E2EO KiIf (a :: Γ) .bool)
    (mk : Expr E2EO (a :: Γ) a) (hl : ExprOps IsPureE2EOp l) (hmk : ExprOps IsPureE2EOp mk) :
    lowerKindC S ℓ MP w hw (.consumeFirstM K l p mk) =
      .consumeFirstM K (pureifyExpr l hl) (lowerKindC S ℓ MP w hw p) (pureifyExpr mk hmk) :=
  pureifyComp_eq_of_eq (c₂ := .consumeFirstM K l (liftCK p) mk)
    (by dsimp only [reSampC, liftC]
        simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP l hl,
          qFree_of_isPureE2EOp (keyIndSpec S) MP mk hmk, Bool.and_self, ↓reduceIte, Comp.inlR])
    _ ⟨hl, compOps_isPure_liftC_kind S ℓ MP w hw p, hmk⟩

theorem lowerKindC_foldM_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (l : Expr E2EO Γ (.list a)) (z : Expr E2EO Γ u)
    (f : Comp E2EO KiIf (a :: u :: Γ) u) (hl : ExprOps IsPureE2EOp l) (hz : ExprOps IsPureE2EOp z) :
    lowerKindC S ℓ MP w hw (.foldM K l z f) =
      .foldM K (pureifyExpr l hl) (pureifyExpr z hz) (lowerKindC S ℓ MP w hw f) :=
  pureifyComp_eq_of_eq (c₂ := .foldM K l z (liftCK f))
    (by dsimp only [reSampC, liftC]
        simp only [qFree_of_isPureE2EOp (keyIndSpec S) MP l hl,
          qFree_of_isPureE2EOp (keyIndSpec S) MP z hz, Bool.and_self, ↓reduceIte, Comp.inlR])
    _ ⟨hl, hz, compOps_isPure_liftC_kind S ℓ MP w hw f⟩

theorem lowerKindE_letE_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr E2EO Γ a) (eb : Expr E2EO (a :: Γ) b) (hq : qFree MT (.letE ea eb) = false) :
    lowerKindE S ℓ MP w hw (.letE ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea) (lowerKindE S ℓ MP w hw eb) :=
  pureifyComp_eq_of_eq (c₂ := .bind (liftEK ea) (liftEK eb))
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR]) _
    ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea, compOps_isPure_liftE_kind S ℓ MP w hw eb⟩

private theorem pureify_bind_ite_wk1 {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₀ : Comp E2EO KIf Γ t} {cc : Comp E2EO KIf Γ .bool} {ca cb : Comp E2EO KIf Γ t}
    (heq : c₀ = .bind cc (.ite (.var .zero) ca.wk1 cb.wk1))
    (h₀ : CompOps IsPureE2EOp c₀) (hc : CompOps IsPureE2EOp cc)
    (ha : CompOps IsPureE2EOp ca) (hb : CompOps IsPureE2EOp cb) :
    pureifyComp c₀ h₀ =
      .bind (pureifyComp cc hc) (.ite (.var .zero) (pureifyComp ca ha).wk1 (pureifyComp cb hb).wk1) :=
  (pureifyComp_eq_of_eq heq h₀ ⟨hc, trivial, (compOps_renameM _ _).2 ha, (compOps_renameM _ _).2 hb⟩).trans
    (congrArg (Comp.bind _) (congrArg₂ (Comp.ite (.var .zero))
      (pureifyComp_wk1 _ ha ((compOps_renameM _ _).2 ha))
      (pureifyComp_wk1 _ hb ((compOps_renameM _ _).2 hb))))

private theorem pureify_bind_caseOpt_wk1 {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {c₀ : Comp E2EO KIf Γ t} {ce : Comp E2EO KIf Γ (.opt a)}
    {cn : Comp E2EO KIf Γ t} {cs : Comp E2EO KIf (a :: Γ) t}
    (heq : c₀ = .bind ce (.caseOpt (.var .zero) cn.wk1 (cs.renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
    (h₀ : CompOps IsPureE2EOp c₀) (he : CompOps IsPureE2EOp ce)
    (hn : CompOps IsPureE2EOp cn) (hs : CompOps IsPureE2EOp cs) :
    pureifyComp c₀ h₀ =
      .bind (pureifyComp ce he)
        (.caseOpt (.var .zero) (pureifyComp cn hn).wk1
          ((pureifyComp cs hs).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) :=
  (pureifyComp_eq_of_eq heq h₀ ⟨he, trivial, (compOps_renameM _ _).2 hn, (compOps_renameM _ _).2 hs⟩).trans
    (congrArg (Comp.bind _) (congrArg₂ (Comp.caseOpt (.var .zero))
      (pureifyComp_wk1 _ hn ((compOps_renameM _ _).2 hn))
      (pureifyComp_congr_renameM _ rfl ((compOps_renameM _ _).2 hs) hs)))

theorem lowerKindE_ite_nq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ec : Expr E2EO Γ .bool) (ea eb : Expr E2EO Γ t) (hq : qFree MT (.ite ec ea eb) = false) :
    lowerKindE S ℓ MP w hw (.ite ec ea eb) =
      .bind (lowerKindE S ℓ MP w hw ec)
        (.ite (.var .zero) (lowerKindE S ℓ MP w hw ea).wk1 (lowerKindE S ℓ MP w hw eb).wk1) :=
  pureify_bind_ite_wk1 S ℓ MP w hw
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM])
    _ (compOps_isPure_liftE_kind S ℓ MP w hw ec)
    (compOps_isPure_liftE_kind S ℓ MP w hw ea) (compOps_isPure_liftE_kind S ℓ MP w hw eb)

theorem lowerKindE_caseOpt_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (ee : Expr E2EO Γ (.opt a)) (en : Expr E2EO Γ t) (es : Expr E2EO (a :: Γ) t)
    (hq : qFree MT (.caseOpt ee en es) = false) :
    lowerKindE S ℓ MP w hw (.caseOpt ee en es) =
      .bind (lowerKindE S ℓ MP w hw ee)
        (.caseOpt (.var .zero) (lowerKindE S ℓ MP w hw en).wk1
          ((lowerKindE S ℓ MP w hw es).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) :=
  pureify_bind_caseOpt_wk1 S ℓ MP w hw
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM])
    _ (compOps_isPure_liftE_kind S ℓ MP w hw ee)
    (compOps_isPure_liftE_kind S ℓ MP w hw en) (compOps_isPure_liftE_kind S ℓ MP w hw es)

theorem lowerKindE_pair_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr E2EO Γ a) (eb : Expr E2EO Γ b) (hq : qFree MT (.pair ea eb) = false) :
    lowerKindE S ℓ MP w hw (.pair ea eb) =
      .bind (lowerKindE S ℓ MP w hw ea)
        (.bind (lowerKindE S ℓ MP w hw eb).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))) :=
  (pureifyComp_eq_of_eq (c₂ := .bind (liftEK ea) (.bind (liftEK eb).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM])
    _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ea,
       (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb), ⟨trivial, trivial⟩⟩).trans
    (congrArg (Comp.bind _) (congrArg (Comp.bind · (.ret (.pair (.var (.succ .zero)) (.var .zero))))
      (pureifyComp_wk1 _ (compOps_isPure_liftE_kind S ℓ MP w hw eb)
        ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw eb)))))

theorem lowerKindE_findB_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (K : ℕ) (el : Expr E2EO Γ (.list a)) (ep : Expr E2EO (a :: Γ) .bool)
    (hq : qFree MT (.findB K el ep) = false) :
    lowerKindE S ℓ MP w hw (.findB K el ep) =
      .bind (lowerKindE S ℓ MP w hw el)
        (.findM K (.var .zero)
          ((lowerKindE S ℓ MP w hw ep).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) :=
  (pureifyComp_eq_of_eq (c₂ := .bind (liftEK el)
      (.findM K (.var .zero) ((liftEK ep).renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
    (by dsimp only [liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR, inlR_renameM])
    _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw el, trivial,
       (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep)⟩).trans
    (congrArg (Comp.bind _) (congrArg (Comp.findM K (.var .zero))
      (pureifyComp_congr_renameM _ rfl
        ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw ep))
        (compOps_isPure_liftE_kind S ℓ MP w hw ep))))

theorem lowerKindC_ite_nq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr E2EO Γ .bool) (c d : Comp E2EO KiIf Γ t) (hq : qFree MT b = false) :
    lowerKindC S ℓ MP w hw (.ite b c d) =
      .bind (lowerKindE S ℓ MP w hw b)
        (.ite (.var .zero) (lowerKindC S ℓ MP w hw c).wk1 (lowerKindC S ℓ MP w hw d).wk1) :=
  pureify_bind_ite_wk1 S ℓ MP w hw
    (by dsimp only [reSampC, liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM])
    _ (compOps_isPure_liftE_kind S ℓ MP w hw b)
    (compOps_isPure_liftC_kind S ℓ MP w hw c) (compOps_isPure_liftC_kind S ℓ MP w hw d)

theorem lowerKindC_caseOpt_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr E2EO Γ (.opt a)) (n : Comp E2EO KiIf Γ t) (s : Comp E2EO KiIf (a :: Γ) t)
    (hq : qFree MT e = false) :
    lowerKindC S ℓ MP w hw (.caseOpt e n s) =
      .bind (lowerKindE S ℓ MP w hw e)
        (.caseOpt (.var .zero) (lowerKindC S ℓ MP w hw n).wk1
          ((lowerKindC S ℓ MP w hw s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) :=
  pureify_bind_caseOpt_wk1 S ℓ MP w hw
    (by dsimp only [reSampC, liftC]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM])
    _ (compOps_isPure_liftE_kind S ℓ MP w hw e)
    (compOps_isPure_liftC_kind S ℓ MP w hw n) (compOps_isPure_liftC_kind S ℓ MP w hw s)

end LowerKindLaws

private theorem pureKindRedOf_phases_eq_lowerKindC {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw : 0 < w)
    (R_orig : CostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) (bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool .bool) :
    let Rk := withCodecSat w (pureKindRedOf S ℓ Pt MP w hw R_orig)
    Rk.init = lowerKindC S ℓ MP w hw R_orig.init ∧
    Rk.handle = lowerKindC S ℓ MP w hw R_orig.handle ∧
    Rk.finish = lowerKindC S ℓ MP w hw R_orig.finish :=
  ⟨rfl, rfl, rfl⟩

theorem haltedPureKindRedSat_phases_eq_lowerKindC {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst : ℕ) :
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
      b qStart qDR qInst).kindRed
    let Rk := haltedPureKindRedSat S ℓ MP qep w hWin b qStart qDR qInst
    Rk.init = lowerKindC S ℓ MP w (hwPos hWin) R_orig.init ∧
    Rk.handle = lowerKindC S ℓ MP w (hwPos hWin) R_orig.handle ∧
    Rk.finish = lowerKindC S ℓ MP w (hwPos hWin) R_orig.finish :=
  pureKindRedOf_phases_eq_lowerKindC S ℓ MP w (hwPos hWin) _

end LowerKindAlgebra

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
