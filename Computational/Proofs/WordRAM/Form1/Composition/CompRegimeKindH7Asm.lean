/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.LocalSessionStepAux  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Security.AbstractInSec  -- proof-setup: allow-public-import
import ProofLib.Solvers
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Unified Halted-Kind Prep, Filter, Track, & H7 Assembly Fuel Regime (`CompRegimeKindH7Asm`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates all 12 H7-assembly
& glue `Ext=0` modules (`GluePrepFilterKEOK`, `GluePrepKEOK`, `H7Asm{Post,Glue,Asm,GlueA,GlueFin,
Track,Inst}`, `RecvTailCtLe`, `RecvTailCtPre`, `QencFits`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm

open OracleComp OracleSpec
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE atomicListSetE
  castExprTy liftE2EExpr liftE2EOp liftPureOp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftE appLiftE_eval gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (haltedDrRecvTailC smRecvTailTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (haltedDrChArmC haltedDrTrArmC)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStep (corrTblOfListE drvInstCleanDrvStateE
  instIkACorrListE instIkACorrTblE)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (emptySmRespE filterLocalSmQueryE hdrEqE
  initPrinOptE initRegIdE listGetOptE listSetE setInstMetaAcceptE)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eMirrorPrinEntryTy
  e2eModelInstTy respNotRevealedE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (eAny eCaseOpt eCaseSum eLet env_get_succ
  env_get_zero ext_refl_wk ext_step_wk hdrEkA hdrIkA hdrKemCt hdrOpkId hdrPqId hdrSpkId isNoneE
  optEqByE orE v)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget
  onlineClampedBudget_q_total_le)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar wk1Expr_eval)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed
  initKemFailSessionTrackE initKemFailTrackE initV1BraidStE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX_le_mul loopX)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW gsupp numRegs
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer (keyIndQLayA_layEnc
  kiOrCtlLayA kiOrCtlLayA_noNatList sidLayA_layEnc)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (e2eOpSer e2eOpSer_bits
  sessOpTagBits_len_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindArms (BqBraid17 crArmBudget17
  dlArmB dlArmB_eq dlArmKCOK3_close dlBraidW dlCBw_mono dlPostB dlPostB_le drReceiveBudget17
  drReceiveKCOK_xq17 ijArmBudget17 recvTailBudget recvTailBudget17_close_le
  recvTailKCOK3_xq17_of_dl spqrQryOK_braidRecv_xq17 spqrRecvKCOK)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (ChArmKCOK ChArmKCOK3
  GsTransWF KEOK.and KEOK.caseOptEq KEOK.fst KEOK.letEq KEOK.mono KEOK.not KEOK.snd KEOK.struct
  KindOK.post_and KindQDom RecvTailCtLe RecvTailKCOK RecvTailKCOK3 SpqrQryOK TrArmKCOK TrArmKCOK3
  bLen haltedStepCtx isStruct isStruct_fits isStruct_noOps spqrAOp spqrAOp_tabled spqrKTag stepQepC
  tag_recvTailCtLe_of_prep_inr)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (kindDrvShpK
  kindReach_iff)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (KEOK.post_and_ksupp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindReachKCOK (dlCBw)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (ArmShpIn3 SessArmOK
  StepShpPre3 armShpIn3_of_stepArmPre stepShpPre_of_reach trackE_shp_step3)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (kSupp_of_nf)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindV2Core (KEOK.ofStatic_true
  KEOK.spqrTabledD PureBnd fits_of_lt64 fits_opFitsK_of_le40)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (mpArgsOfBundle)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPureKindRedSat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (KCOK.bind
  KCOK.caseSum_pure KCOK.conseq KCOK.ret KEOK.appLiftE KEOK.caseSum KEOK.checkShortCiphertext
  KEOK.conseq KEOK.ite KEOK.parsePreKeyWire atomicPureOpE castExprTy_eq_self)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations (KindStepSem
  KindStepShp p6SmStep_stepC_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPureSubprogsSOKDKi (
  exprFitsW_pureifyExpr exprOps_noOps_pureifyExpr exprWork_eq_zero_of_noOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst (kindInvN kindQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK KindOK.conseq
  lowerKindE_pure pureifyExpr pureifyExpr_eval rkPureOpW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KEOK.caseOpt
  KEOK.letE KEOK.pair KEOK.pure KindReach compKindQueryCode17 kindOK_ret_unpack kindUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO StepArmPre armCtx
  finRetE inlRetE nInstOf prepE prepOutAT stOps stepArmPre_cons stepCtx stepOutT tagE topE topT
  trackE trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (CompKindQueryCodecSpec
  TwoUncoveredInlineOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp exprUnInl)
open Computational.Proofs.WordRAM.Native.DesComb (layEnc_sum_inl layEnc_sum_inr)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (valFitsW_of_noNatList
  valFitsW_of_noNatListTag)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sessDomTy sessDom_noTbl sessOpTagBits)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (smQTagLay smQ_bits_eq)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (hdrConstShp outerPureHooks_sound)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Abstract (ModelPrimBundle sessionIOBound)
open CryptoVerification.E2E.Costed (E2EPureOp e2eOps e2eSig smQT)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs bhGame)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open _root_.MainSecurity (BitCodec Fits RAMSnapshot RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSort B BV256 Env Expr Ops PB PU32 Ty U32
  atomicE2EOps atomicPureOps atomicSig bits e2eKeyIndTargetIface e2ePartneredInnerBytes hdrOfV
  hdrT keyIndQT keyIndQenc sidT sidV smQenc)
open _root_.SignalPqxdh (QueryBudget Setup SetupFits32)

private abbrev ESidT {ℓ : ℕ} (S : Setup) :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.sidT (ℓ := ℓ) S
private abbrev EHdrT {ℓ : ℕ} :=
  Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT (ℓ := ℓ)
private abbrev UnifShp {ℓ : ℕ} {Pt : Type} (t : Ty (atomicSig ℓ Pt)) :=
  kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) t

section SharedKEOKHelpers
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom
local notation "KC" => KCOK S ℓ w cap MP hWin qc Q_dom

private theorem kcMono {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {c : _root_.ReductionDsl.Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eKeyIndTargetIface S ℓ Pt) Γ t} {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KC P c Q B) (hle : B ≤ B') : KC P c Q B' :=
  KCOK.conseq h (fun _ hp _ => hp) (fun _ _ _ _ hq => hq) hle

private theorem struct_keok {Γ t} {P : Env Γ → Prop} (e : AE Γ t) (hc : isStruct e = true)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) : KE P e Q B :=
  KEOK.mono (KEOK.struct e hc hq) (Nat.zero_le B)

private theorem keok_triv {Γ t} {P : Env Γ → Prop} (e : AE Γ t) (h : isStruct e = true)
    (B : ℕ := 0) : KE P e (fun _ _ => True) B := struct_keok e h fun _ _ => trivial

private theorem noop_keok {Γ t} {P : Env Γ → Prop} (e : AE Γ t) (h0 : ExprOps (fun _ => False) e)
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hq : ∀ ρ, P ρ → Q ρ (e.eval ρ)) : KE P e Q B := by
  have hpure : ExprOps IsPureE2EOp e := ExprOps.mono (fun _ hf => hf.elim) e h0
  refine KEOK.pure e hpure (fun ρ hp hρ => (exprFitsW_pureifyExpr _ _ _).2 (hfits ρ hp hρ))
    (fun ρ hp _ => hq ρ hp) (fun ρ _ _ => ?_)
  rw [exprWork_eq_zero_of_noOps _ _ ρ (exprOps_noOps_pureifyExpr _ hpure h0)]; exact Nat.zero_le B

private theorem keok_pair_true {Γ a b} {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE Γ b}
    (ha : KE P ea (fun _ _ => True) 0) (hb : KE P eb (fun _ _ => True) 0) :
    KE P (.pair ea eb) (fun _ _ => True) 0 :=
  (KEOK.pair ha hb).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl

private theorem keok_letS {Γ a b} {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {B : ℕ} (hs : isStruct ea = true)
    (hq : ∀ ρ, P ρ → Qa ρ (ea.eval ρ))
    (hb : KE (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) eb (fun _ _ => True) B) :
    KE P (.letE ea eb) (fun _ _ => True) B :=
  KEOK.mono (KEOK.letE (KEOK.struct (B := 0) _ hs hq) hb) (Nat.zero_add _).le

private theorem keok_letST {Γ a b} {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {B : ℕ}
    (hs : isStruct ea = true) (hb : KE (fun ρ' => P (envTl ρ') ∧ True) eb (fun _ _ => True) B) :
    KE P (.letE ea eb) (fun _ _ => True) B := keok_letS (Qa := fun _ _ => True) hs (fun _ _ => trivial) hb

private theorem keok_sumS {Γ a b t} {P : Env Γ → Prop} {ee : AE Γ (.sum a b)}
    {el : AE (a :: Γ) t} {er : AE (b :: Γ) t} {B : ℕ} (hs : isStruct ee = true)
    (hl : KE (fun ρ' => P (envTl ρ') ∧ .inl (envHd ρ') = ee.eval (envTl ρ')) el (fun _ _ => True) B)
    (hr : KE (fun ρ' => P (envTl ρ') ∧ .inr (envHd ρ') = ee.eval (envTl ρ')) er (fun _ _ => True) B) :
    KE P (.caseSum ee el er) (fun _ _ => True) B :=
  KEOK.mono (KEOK.caseSum (Be := 0) (Qe := fun ρ v => v = ee.eval ρ)
    (KEOK.struct (B := 0) ee hs fun _ _ => rfl) hl hr) (Nat.zero_add _).le

private theorem keok_iteS {Γ t} {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t} {B : ℕ}
    (hs : isStruct ec = true) (ha : KE P ea (fun _ _ => True) B) (hb : KE P eb (fun _ _ => True) B) :
    KE P (.ite ec ea eb) (fun _ _ => True) B :=
  KEOK.mono (KEOK.ite (Bc := 0) (Qc := fun _ _ => True) (keok_triv _ hs) ha hb
    fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) (Nat.zero_add _).le

private theorem keok_iteBranchesS {Γ t} {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t}
    {Bc : ℕ} (hc : KE P ec (fun _ _ => True) Bc) (ha : isStruct ea = true)
    (hb : isStruct eb = true) : KE P (.ite ec ea eb) (fun _ _ => True) Bc :=
  KEOK.mono (KEOK.ite (Qa := fun _ _ => True) (Qb := fun _ _ => True) (Bbody := 0) hc
    (keok_triv _ ha) (keok_triv _ hb) fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
    (Nat.add_zero _).le

private theorem keok_letEval {Γ a b} {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b}
    {Ba Bb : ℕ} (ha : KE P ea (fun ρ x => x = ea.eval ρ) Ba)
    (hb : KE (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => y = eb.eval ρ') Bb) :
    KE P (.letE ea eb) (fun ρ y => y = (Expr.letE ea eb).eval ρ) (Ba + Bb) :=
  KEOK.letEq ha (KEOK.conseq hb (fun _ h _ => h) (fun
    | .cons _ _, _, hp', _, hy => by dsimp only [Expr.eval, envHd, envTl] at hp' hy ⊢; exact hp'.2 ▸ hy) le_rfl)

private theorem keok_letPure0 {Γ a b} {P : Env Γ → Prop} {ea : AE Γ a} {eb : AE (a :: Γ) b} {Bb : ℕ}
    (hc : isStruct ea = true)
    (hb : KE (fun ρ' => P (envTl ρ') ∧ envHd ρ' = ea.eval (envTl ρ')) eb
      (fun ρ' y => y = eb.eval ρ') Bb) :
    KE P (.letE ea eb) (fun ρ y => y = (Expr.letE ea eb).eval ρ) Bb :=
  Nat.zero_add Bb ▸ keok_letEval (Ba := 0) (struct_keok ea hc fun _ _ => rfl) hb

private theorem keok_caseOptEval {Γ a t} {P : Env Γ → Prop} {ee : AE Γ (.opt a)}
    {en : AE Γ t} {es : AE (a :: Γ) t} {Be Bbody : ℕ}
    (he : KE P ee (fun ρ x => x = ee.eval ρ) Be)
    (hn : KE (fun ρ => P ρ ∧ none = ee.eval ρ) en (fun ρ y => y = en.eval ρ) Bbody)
    (hs : KE (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => y = es.eval ρ') Bbody) :
    KE P (.caseOpt ee en es) (fun ρ y => y = (Expr.caseOpt ee en es).eval ρ) (Be + Bbody) :=
  KEOK.caseOptEq he
    (KEOK.conseq hn (fun _ h _ => h) (fun _ _ hp _ hy => by
      dsimp only [Expr.eval] at hp hy ⊢; rw [← hp.2]; exact hy) le_rfl)
    (KEOK.conseq hs (fun _ h _ => h) (fun
      | .cons _ _, _, hp', _, hy => by dsimp only [Expr.eval, envHd, envTl] at hp' hy ⊢; rw [← hp'.2]; exact hy) le_rfl)

private theorem keok_caseOpt0 {Γ a t} {P : Env Γ → Prop} {ee : AE Γ (.opt a)}
    {en : AE Γ t} {es : AE (a :: Γ) t} {Bbody : ℕ}
    (he : KE P ee (fun ρ x => x = ee.eval ρ) 0) (hn : isStruct en = true)
    (hs : KE (fun ρ' => P (envTl ρ') ∧ some (envHd ρ') = ee.eval (envTl ρ')) es
      (fun ρ' y => y = es.eval ρ') Bbody) :
    KE P (.caseOpt ee en es) (fun ρ y => y = (Expr.caseOpt ee en es).eval ρ) Bbody :=
  Nat.zero_add Bbody ▸ keok_caseOptEval he (struct_keok en hn fun _ _ => rfl) hs

private theorem keok_iteEval {Γ t} {P : Env Γ → Prop} {ec : AE Γ .bool} {ea eb : AE Γ t}
    {Bc Bbody : ℕ} (hc : KE P ec (fun ρ x => x = ec.eval ρ) Bc)
    (ha : KE P ea (fun ρ y => y = ea.eval ρ) Bbody)
    (hb : KE P eb (fun ρ y => y = eb.eval ρ) Bbody) :
    KE P (.ite ec ea eb) (fun ρ y => y = (Expr.ite ec ea eb).eval ρ) (Bc + Bbody) :=
  KEOK.ite hc ha hb fun ρ y _ =>
    ⟨fun hct hya => by change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ; simp [← hct, hya],
     fun hcf hyb => by change y = if ec.eval ρ = true then ea.eval ρ else eb.eval ρ; simp [← hcf, hyb]⟩

omit [BitCodec Pt] in
private theorem foldr_cnt_fst {α β : Type} (g : α → ℕ × β → β) (z : β) :
    ∀ l : List α, (l.foldr (fun y acc => (acc.1 + 1, g y acc)) (0, z)).1 = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, foldr_cnt_fst g z l, List.length_cons]

omit [BitCodec Pt] in
private theorem foldr_cons_snd_len {α : Type} (f : α → ℕ × List α → α) :
    ∀ l : List α, (l.foldr (fun y acc => (acc.1 + 1, f y acc :: acc.2)) (0, [])).2.length = l.length
  | [] => rfl
  | _ :: l => by simp only [List.foldr_cons, List.length_cons, foldr_cons_snd_len f l]

omit [BitCodec Pt] in
private theorem foldr_opt_mem {α : Type} (p : α → ℕ × Option α → Bool) :
    ∀ (xs : List α) (y : α),
      (xs.foldr (fun x acc => (acc.1 + 1, if p x acc then some x else acc.2)) (0, none)).2 =
        some y → y ∈ xs
  | [], _, h => by simp at h
  | x :: xs, y, h => by
      rw [List.foldr_cons] at h; dsimp only at h
      split at h; · cases h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (foldr_opt_mem p xs y h)

private theorem atomicListGetOpt_eval_keok {Γ t} {P : Env Γ → Prop}
    (K : ℕ) (lE : AE Γ (.list t)) (iE : AE Γ .nat) (hl : isStruct lE = true)
    (hi : isStruct iE = true) (hF : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KE P (atomicListGetOptE K lE iE) (fun ρ y => y = (atomicListGetOptE K lE iE).eval ρ) 0 := by
  refine noop_keok _ (by
    simp only [atomicListGetOptE, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_true]
    exact ⟨isStruct_noOps lE hl, isStruct_noOps iE hi⟩) (fun ρ hp _ => ?_) (fun _ _ => rfl)
  have hFle : ∀ m, m ≤ K + 1 + iE.eval ρ → Fits w m := fun m hm => lt_of_le_of_lt hm (hF ρ hp)
  simp only [atomicListGetOptE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
    isStruct_fits w _ lE ρ hl, isStruct_fits w _ iE ρ hi, foldr_cnt_fst, true_and, and_true,
    hFle K (by omega), hFle 0 (by omega), hFle 1 (by omega)]
  intro j _ _
  have := List.length_take_le K (lE.eval ρ); simp only [List.length_drop]
  exact ⟨hFle _ (by omega), ⟨hFle _ (by omega), hFle _ (by omega)⟩, by split <;> trivial⟩

theorem getOpt_keok {Γ t} {P : Env Γ → Prop} (K : ℕ) (lE : AE Γ (.list t)) (iE : AE Γ .nat)
    (hl : isStruct lE = true) (hi : isStruct iE = true)
    (hF : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KE P (atomicListGetOptE K lE iE) (fun _ _ => True) 0 :=
  KEOK.conseq (atomicListGetOpt_eval_keok K lE iE hl hi hF)
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl

private theorem atomicListSet_eval_keok {K : ℕ} {Γ t} {P : Env Γ → Prop}
    (lE : AE Γ (.list t)) (iE : AE Γ .nat) (xE : AE Γ t)
    (hl : isStruct lE = true) (hi : isStruct iE = true) (hx : isStruct xE = true)
    (hBound : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KE P (atomicListSetE K lE iE xE) (fun ρ y => y = (atomicListSetE K lE iE xE).eval ρ) 0 := by
  refine noop_keok _ (by
    simp only [atomicListSetE, ExprOps, Expr.v0, Expr.v1, Expr.v2, Expr.v3, and_true]
    exact ⟨isStruct_noOps _ hl, isStruct_noOps _ hi, isStruct_noOps _ hx⟩)
    (fun ρ hp _ => ?_) (fun _ _ => rfl)
  have hFle : ∀ m, m ≤ K + 1 + iE.eval ρ → Fits w m := fun m hm => lt_of_le_of_lt hm (hBound ρ hp)
  simp only [atomicListSetE, exprFitsW, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get,
    isStruct_fits w (aEnc ℓ Pt) _ ρ hl, isStruct_fits w (aEnc ℓ Pt) _ ρ hi,
    isStruct_fits w (aEnc ℓ Pt) _ ρ hx, foldr_cnt_fst, foldr_cons_snd_len, true_and, and_true,
    hFle K (by omega), hFle 0 (by omega), hFle 1 (by omega)]
  intro j _ _
  have := List.length_take_le K (lE.eval ρ); simp only [List.length_drop]
  exact ⟨hFle _ (by omega), ⟨⟨hFle _ (by omega), hFle _ (by omega)⟩, by split <;> trivial⟩,
    hFle _ (by omega)⟩

private theorem keok_atomicListSetE_zero {K : ℕ} {Γ t} {P : Env Γ → Prop}
    (lE : AE Γ (.list t)) (iE : AE Γ .nat) (xE : AE Γ t)
    (hl : isStruct lE = true) (hi : isStruct iE = true) (hx : isStruct xE = true)
    (hBound : ∀ ρ, P ρ → Fits w (K + 1 + iE.eval ρ)) :
    KE P (atomicListSetE K lE iE xE) (fun _ _ => True) 0 :=
  KEOK.conseq (atomicListSet_eval_keok lE iE xE hl hi hx hBound)
    (fun _ h _ => h) (fun _ _ _ _ _ => trivial) le_rfl

theorem keok_finRetE {Γ' : List (Ty (atomicSig ℓ Pt))}
    {P : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') → Prop} (bOn : QueryBudget) (qSt : ℕ)
    (hBound : ∀ ρ, P ρ →
      Fits w (nInstOf S bOn qSt + 1 + (ρ.get (.succ (.succ (.succ (.succ .zero))))).2.1)) :
    KE P (finRetE (S := S) (MP := MP) Γ' bOn qSt) (fun _ _ => True) 0 := by
  unfold finRetE
  refine keok_pair_true (keok_triv _ rfl) (keok_pair_true ?_
    (keok_atomicListSetE_zero _ _ _ rfl rfl rfl fun ρ hP => hBound ρ hP))
  refine KEOK.appLiftE (Ba := 0) (Bf := 0) (a := finishLocalSmInTy S ℓ) (b := e2eDrvStateTy S ℓ)
    (f := finishLocalSmE2EE (S := S) (nInstOf S bOn qSt))
    (Qa := fun _ x => Fits w (nInstOf S bOn qSt + 1 + x.2.1)) (Qb := fun _ _ => True)
    (KEOK.struct _ rfl fun ρ hP => hBound ρ hP) ?_ (fun _ _ _ _ _ _ => trivial)
  unfold finishLocalSmE2EE
  refine KEOK.letEq (Ba := 0) (Bb := 0) (KEOK.struct _ rfl fun _ _ => rfl)
    (keok_pair_true (keok_triv _ rfl) (keok_pair_true (keok_triv _ rfl)
      (keok_pair_true (keok_triv _ rfl) (keok_pair_true ?_ (keok_pair_true ?_ (keok_triv _ rfl))))))
  · exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl fun ρ2 hP2 => by
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP2.1.choose_spec.2
  · exact keok_atomicListSetE_zero _ _ _ rfl rfl rfl fun ρ2 hP2 => by
      rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP2.1.choose_spec.2

end SharedKEOKHelpers

section S_GluePrepFilterKEOK

@[expose] def SmQCtLe (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (Wc : ℕ) :
    (liftTy (Pt := Pt) (smQT (ℓ := ℓ))).denote → Prop
  | .inl _ | .inr (.inl _) | .inr (.inr (.inr (.inr _))) => True
  | .inr (.inr (.inl dl)) => (aEnc ℓ Pt (.bytes 32) dl.2).length ≤ Wc
  | .inr (.inr (.inr (.inl ij))) => (aEnc ℓ Pt (.bytes 32) ij.2).length ≤ Wc

theorem smQCtLe_of_qenc {S : Setup} {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    {t : (BhG S ℓ).Domain}
    {p : (Ty.prod .nat (liftTy (Pt := Pt) (smQT (ℓ := ℓ)))).denote}
    (ht : (BitCodec.encode t).length ≤ nIO)
    (hq : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr p) :
    SmQCtLe ℓ Pt nIO p.2 := by
  rcases t with (_ | _) | ⟨i, sq⟩
  · cases hq
  · cases hq
  · cases Sum.inr.inj hq
    rcases sq with (((_ | _) | ⟨pt, c⟩) | ⟨pt, c⟩) | _ <;> try trivial
    · refine le_trans ?_ ht
      change (BitCodec.encode c).length ≤ (true :: (BitCodec.encode i ++
        (false :: false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)))).length
      list_solve
    · refine le_trans ?_ ht
      change (BitCodec.encode c).length ≤ (true :: (BitCodec.encode i ++
        (false :: true :: (BitCodec.encode pt ++ BitCodec.encode c)))).length
      list_solve

@[expose] def filterB (nIO : ℕ) : ℕ := 24 * nIO + 3000000

section Helpers
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EE" => Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

private theorem pure_of_struct {Γ t} (e : AE Γ t) (hs : isStruct e = true) :
    ExprOps IsPureE2EOp e := ExprOps.mono (fun _ h => h.elim) e (isStruct_noOps e hs)

private theorem exprOps_cast {Γ t₁ t₂} (h : t₁ = t₂) (e : AE Γ t₁) (he : ExprOps IsPureE2EOp e) :
    ExprOps IsPureE2EOp (castExprTy h e) := by subst h; exact he

private theorem exprOps_liftPure {Γ} (o : E2EPureOp) (a : EE Γ (o.dom ℓ))
    (ha : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) a)) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (e2ePureOp o a)) :=
  exprOps_cast _ _ ⟨trivial, exprOps_cast _ _ ha⟩

private theorem lift_parsePreKeyWire {Γ} (a : EE Γ (.base (.bytes 32))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .parsePreKeyWire a) =
      atomicPureOpE .parsePreKeyWire (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans (congrArg (atomicPureOpE .parsePreKeyWire) (castExprTy_eq_self _ _))

private theorem lift_checkShortCiphertext {Γ}
    (a : EE Γ (.prod (.base (.bytes 32)) (.opt (.base (.bytes 32))))) :
    liftE2EExpr (Pt := Pt) (e2ePureOp .checkShortCiphertext a) =
      atomicPureOpE .checkShortCiphertext (liftE2EExpr a) :=
  (castExprTy_eq_self _ _).trans
    (congrArg (atomicPureOpE .checkShortCiphertext) (castExprTy_eq_self _ _))

private def hdrEqBodyE {Γ : List (Ty (atomicSig ℓ Pt))} :
    AE (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) hdrT :: Γ) .bool :=
  let a : AE _ (hdrT (ℓ := ℓ) (Pt := Pt)) := .fst (.var .zero)
  let b : AE _ (hdrT (ℓ := ℓ) (Pt := Pt)) := .snd (.var .zero)
  .and (atomicPureOpE (.pbytesEq 32 32) (.pair (.fst a) (.fst b)))
    (.and (atomicPureOpE (.pbytesEq 32 32) (.pair (.fst (.snd a)) (.fst (.snd b))))
      (.and (atomicPureOpE .pu32Eq (.pair (.fst (.snd (.snd a))) (.fst (.snd (.snd b)))))
        (.and (.letE (.pair (.fst (.snd (.snd (.snd a)))) (.fst (.snd (.snd (.snd b)))))
            (.caseOpt (.fst (.var .zero)) (.caseOpt (.snd (.var .zero)) (.bool true) (.bool false))
              (.caseOpt (.snd (.var (.succ .zero))) (.bool false)
                (atomicPureOpE .pu32Eq (.pair (.var (.succ .zero)) (.var .zero))))))
          (.and (atomicPureOpE .pu32Eq
              (.pair (.fst (.snd (.snd (.snd (.snd a))))) (.fst (.snd (.snd (.snd (.snd b)))))))
            (atomicPureOpE (.pbytesEq 1568 1568)
              (.pair (.snd (.snd (.snd (.snd (.snd a))))) (.snd (.snd (.snd (.snd (.snd b)))))))))))

private theorem lift_hdrEq {Γe} (h1 h2 : EE Γe EHdrT) :
    liftE2EExpr (Pt := Pt) (hdrEqE h1 h2) =
      .letE (.pair (liftE2EExpr (Pt := Pt) h1) (liftE2EExpr (Pt := Pt) h2))
        (hdrEqBodyE (MP := MP)) := by
  unfold hdrEqE optEqByE isNoneE eLet eCaseOpt hdrEqBodyE
  dsimp only [liftE2EExpr, v, liftVar, hdrIkA, hdrEkA, hdrSpkId, hdrOpkId, hdrPqId, hdrKemCt]
  simp only [e2ePureOp, liftE2EExpr]; rfl

private abbrev initRegIdAE {Γ} (sE : AE Γ (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S)))
    (eOpt : AE (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S) :: Γ) (.opt (ReductionDsl.FinT S.N_id))) :
    AE Γ U32 :=
  .letE sE (.caseOpt eOpt (atomicPureOpE (.u32Lit 0#32) .unit)
    (atomicPureOpE .u32OfNat (atomicPureOpE (.finVal S.N_id) (.var .zero))))

private theorem lift_partneredCall {Γe} (sE : EE Γe (ESidT S)) (hE : EE Γe EHdrT)
    (cE : EE Γe (.base (.bytes 32))) :
    liftE2EExpr (Pt := Pt)
      (e2ePureOp .partneredInnerBytes (.pair (.bool false) (.pair (initRegIdE sE) (.pair hE cE)))) =
    atomicPureOpE .partneredInnerBytes (.pair (.bool false) (.pair
      (initRegIdAE (S := S) (liftE2EExpr (Pt := Pt) sE)
        (liftE2EExpr (Pt := Pt) (initPrinOptE (.var .zero))))
      (.pair (liftE2EExpr (Pt := Pt) hE) (liftE2EExpr (Pt := Pt) cE)))) := by
  unfold initRegIdE; simp only [e2ePureOp, eLet, eCaseOpt, v, liftE2EExpr]; rfl

private theorem bits_lt32_div {n : ℕ} (hn : n < 2 ^ 32) : bits n / 256 = 0 := by
  have h1 := Nat.log_mono_right (b := 2) (show n ≤ 2 ^ 32 by omega)
  rw [Nat.log_pow (by decide)] at h1; simp only [bits]; omega

private theorem exprOps_hdrEq {Γ} (a b : EE Γ EHdrT)
    (ha : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) a))
    (hb : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) b)) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (hdrEqE a b)) := by
  rw [lift_hdrEq]
  exact ⟨⟨ha, hb⟩, by simp only [hdrEqBodyE, atomicPureOpE, ExprOps, IsPureE2EOp, and_self]⟩

private theorem exprOps_initRegId {Γ} (s : EE Γ (ESidT S))
    (hs : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) s)) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (initRegIdE s)) := by
  unfold initRegIdE eLet eCaseOpt; dsimp only [liftE2EExpr, v]
  exact ⟨hs, pure_of_struct _ rfl, exprOps_liftPure _ _ trivial,
    exprOps_liftPure _ _ (exprOps_liftPure _ _ trivial)⟩

section FilterPureOpaque
attribute [local irreducible] e2ePureOp initRegIdE hdrEqE

private theorem exprOps_filter {Γ} (bobAccE : EE Γ .bool) (sidE : EE Γ (ESidT S))
    (hdrE : EE Γ EHdrT) (qE : EE Γ smQT)
    (hbaS : isStruct (liftE2EExpr (Pt := Pt) bobAccE) = true)
    (hsS : isStruct (liftE2EExpr (Pt := Pt) sidE) = true)
    (hhS : isStruct (liftE2EExpr (Pt := Pt) hdrE) = true)
    (hqS : isStruct (liftE2EExpr (Pt := Pt) qE) = true) :
    ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)) := by
  unfold filterLocalSmQueryE eLet eCaseSum eCaseOpt
  dsimp only [liftE2EExpr, v, ext_refl_wk, ext_step_wk]
  exact ⟨⟨pure_of_struct _ hbaS, pure_of_struct _ hsS, pure_of_struct _ hhS, pure_of_struct _ hqS⟩,
    trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    ⟨trivial, trivial, trivial, ⟨exprOps_liftPure _ _ trivial, trivial, trivial⟩,
      ⟨trivial, ⟨exprOps_liftPure _ _ ⟨trivial, exprOps_initRegId _ trivial, trivial, trivial⟩,
          trivial, ⟨trivial, trivial⟩⟩,
        ⟨exprOps_liftPure _ _ trivial, ⟨trivial, trivial⟩,
          ⟨exprOps_hdrEq _ _ trivial trivial, ⟨trivial, trivial⟩, trivial⟩⟩⟩⟩,
    ⟨trivial, ⟨trivial, trivial, trivial, ⟨exprOps_liftPure _ _ trivial, trivial, trivial⟩,
      ⟨trivial, trivial, ⟨exprOps_liftPure _ _ trivial, ⟨trivial, trivial⟩,
        ⟨⟨exprOps_hdrEq _ _ trivial trivial, exprOps_liftPure _ _ ⟨trivial, trivial⟩⟩,
          ⟨trivial, trivial⟩, trivial⟩⟩⟩⟩, trivial⟩⟩

end FilterPureOpaque

section KeokHelpers
variable [BitCodec Pt] {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "K" => KEOK S ℓ w cap MP hWin qc Q_dom

private theorem keok_pure_eq {Γ t} {P : Env Γ → Prop} {e : AE Γ t} {Q : Env Γ → t.denote → Prop}
    {B : ℕ} (hp : ExprOps IsPureE2EOp e) (h : K P e Q B) :
    K P e (fun ρ y => y = e.eval ρ) B := by
  unfold KEOK at h; rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hp] at h
  exact KEOK.pure e hp (fun ρ hP hρ => (kindOK_ret_unpack h ρ hP hρ).1) (fun _ _ _ => rfl)
    (fun ρ hP hρ => (kindOK_ret_unpack h ρ hP hρ).2.2)

private theorem keok_aop {Γ} (o : AtomicPureOp) (ea : AE Γ (o.dom ℓ Pt))
    {P : Env Γ → Prop} {Qa : Env Γ → (o.dom ℓ Pt).denote → Prop}
    {Q : Env Γ → (o.cod ℓ Pt).denote → Prop} {Ba Bo : ℕ}
    (ha : K P ea Qa Ba) (hpa : ExprOps IsPureE2EOp ea)
    (hstep : ∀ ρ x, P ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) (o.cod ℓ Pt) (o.eval ℓ Pt x) ∧
      Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW o x + 1)) ∧
      rkPureOpW ℓ Pt w o x ≤ Bo ∧ Q ρ (o.eval ℓ Pt x)) :
    K P (atomicPureOpE o ea) Q (Ba + Bo) := by
  unfold KEOK at ha; rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hpa] at ha
  have h1 := fun ρ hp hρ => kindOK_ret_unpack ha ρ hp hρ
  have hop : pureifyExpr (atomicPureOpE o ea) ⟨trivial, hpa⟩ =
      Expr.op (O := atomicPureOps ℓ Pt) o (pureifyExpr ea hpa) := rfl
  refine KEOK.pure (atomicPureOpE o ea) ⟨trivial, hpa⟩
    (fun ρ hp hρ => by
      rw [hop]; obtain ⟨hfa, hqa, _⟩ := h1 ρ hp hρ; rw [pureifyExpr_eval] at hqa
      obtain ⟨hv, hio, _, _⟩ := hstep ρ _ hp hqa
      exact ⟨hfa, by rw [pureifyExpr_eval]; exact hv, by rw [pureifyExpr_eval]; exact hio⟩)
    (fun ρ hp hρ => by
      obtain ⟨_, hqa, _⟩ := h1 ρ hp hρ; rw [pureifyExpr_eval] at hqa; exact (hstep ρ _ hp hqa).2.2.2)
    (fun ρ hp hρ => by
      rw [hop]; obtain ⟨_, hqa, hwa⟩ := h1 ρ hp hρ; rw [pureifyExpr_eval] at hqa
      have hwo := (hstep ρ _ hp hqa).2.2.1
      change exprWork _ (pureifyExpr ea hpa) ρ + rkPureOpW ℓ Pt w o ((pureifyExpr ea hpa).eval ρ) ≤ _
      rw [pureifyExpr_eval]; exact Nat.add_le_add hwa hwo)

private theorem keok_initRegId (hS : SetupFits32 S) {Γ} {P : Env Γ → Prop}
    (sE : AE Γ (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S)))
    (eOpt : AE (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S) :: Γ) (.opt (ReductionDsl.FinT S.N_id)))
    (hsS : isStruct sE = true) (hoS : isStruct eOpt = true) :
    K P (initRegIdAE (S := S) sE eOpt) (fun _ _ => True) 9600 := by
  have hF2 : Fits w (opFitsK * w * (2 + 1)) := fits_opFitsK_of_le40 hWin (by decide)
  have hU : ∀ x : BitVec 32, ValFitsW w (aEnc ℓ Pt) U32 x := fun x => by
    change Fits w (BitCodec.encode x).length; rw [encode_bv_length]; exact fits_of_lt64 hWin (by decide)
  refine keok_letST hsS (KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (Bbody := 9600)
    (keok_triv _ hoS) (KEOK.ofStatic_true hWin _ rfl (by decide))
    (keok_aop .u32OfNat _
      (KEOK.mono (keok_aop (.finVal S.N_id) (.var .zero) (Qa := fun _ _ => True)
        (Q := fun _ n => n < 2 ^ 32) (keok_triv (.var .zero) rfl) trivial (Bo := 4800) fun _ u _ _ => by
          have hlt := lt_of_lt_of_le u.isLt hS.1; have hb := bits_lt32_div hlt
          exact ⟨fits_of_lt64 hWin (by change u.val < 2 ^ 64; bound_solve),
            by change Fits w (opFitsK * w * (((bits u.val / 256 + 1) + (bits u.val / 256 + 1)) + 1))
               rw [hb]; exact hF2,
            by change 1600 * 1 + 1600 * ((bits u.val / 256 + 1) + (bits u.val / 256 + 1)) ≤ 4800
               rw [hb], hlt⟩) (B' := 4800) (by bound_solve))
      ⟨trivial, trivial⟩ (Bo := 4800) fun _ n _ hn => by
        have hb := bits_lt32_div hn
        exact ⟨hU _, by change Fits w (opFitsK * w * (((bits n / 256 + 1) + 1) + 1)); rw [hb]; exact hF2,
          by change 1600 * 1 + 1600 * ((bits n / 256 + 1) + 1) ≤ 4800; rw [hb], trivial⟩))
    (by bound_solve))

private theorem pbytesEq_ok (hWin : RAMWordWindow w) (m : ℕ+) {L1 B : ℕ}
    (hB : 139 * (L1 / 64 + 1) + 1500 ≤ B) (hL1 : L1 ≤ 2000)
    {pa pb : (PB (ℓ := ℓ) (Pt := Pt) m).denote}
    (h1 : (aEnc ℓ Pt (.pbytes m) pa).length ≤ 9 * L1 + 1)
    (h2 : (aEnc ℓ Pt (.pbytes m) pb).length ≤ 2 ^ 17) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.pbytesEq m m) (pa, pb) + 1)) ∧
    rkPureOpW ℓ Pt w (.pbytesEq m m) (pa, pb) ≤ B := by
  rw [aEnc_pbytes_length] at h1 h2
  have hdiv : min pa.length pb.length / w ≤ L1 / 64 :=
    (Nat.div_le_div_left hWin.1 (by decide)).trans
      (Nat.div_le_div_right (le_trans (Nat.min_le_left _ _) (by omega)))
  have hex := blobEqExtra_pbytes_le w pa pb
  exact ⟨fits_opFitsK_of_le40 hWin (by
      change (1 + ((pa.length + 31) / 32 + 1) + ((pb.length + 31) / 32 + 1)) + 1 ≤ 2 ^ 40
      bound_solve), by dsimp only [rkPureOpW]; bound_solve⟩

private theorem keok_pbytesEq {m : ℕ+} {L1 B : ℕ} (hB : 139 * (L1 / 64 + 1) + 1500 ≤ B)
    (hL1 : L1 ≤ 2000) {Γ} {P : Env Γ → Prop} (ea : AE Γ (.prod (PB m) (PB m)))
    (ha : isStruct ea = true)
    (hSat : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (PB m) (1, 9 * L1 + 1) (ea.eval ρ).1 ∧
      Sat (aEnc ℓ Pt) (PB m) (500, 2 ^ 17) (ea.eval ρ).2) :
    K P (atomicPureOpE (.pbytesEq m m) ea) (fun _ _ => True) B :=
  KEOK.mono (keok_aop (.pbytesEq m m) ea
    (Qa := fun _ (x : ((PB m).prod (PB m)).denote) =>
      Sat (aEnc ℓ Pt) (PB m) (1, 9 * L1 + 1) x.1 ∧ Sat (aEnc ℓ Pt) (PB m) (500, 2 ^ 17) x.2)
    (KEOK.struct (B := 0) ea ha hSat) (pure_of_struct ea ha) (Bo := B) fun _ ⟨pa, pb⟩ _ ⟨hs1, hs2⟩ => by
      have ⟨hF, hW⟩ := pbytesEq_ok hWin m hB hL1 hs1.2 hs2.2; exact ⟨trivial, hF, hW, trivial⟩)
    (Nat.zero_add _).le

private theorem keok_hdrEq {Γ} {P : Env Γ → Prop} (h1 h2 : AE Γ (hdrT (ℓ := ℓ) (Pt := Pt)))
    (h1S : isStruct h1 = true) (h2S : isStruct h2 = true)
    (hSat : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) _ hdrConstShp (h1.eval ρ) ∧ Sat (aEnc ℓ Pt) _ (UnifShp _) (h2.eval ρ)) :
    K P (.letE (.pair h1 h2) (hdrEqBodyE (MP := MP))) (fun _ _ => True) 35000 := by
  unfold hdrEqBodyE
  have and0 : ∀ {Γ'} {P' : Env Γ' → Prop} {a b : AE Γ' .bool} {Ba Bb},
      K P' a (fun _ _ => True) Ba → K P' b (fun _ _ => True) Bb →
      K P' (.and a b) (fun _ _ => True) (Ba + Bb) :=
    fun ha hb => KEOK.and ha hb fun _ _ _ _ _ _ => trivial
  refine keok_letS (Qa := fun _ (ab : (Ty.prod (hdrT (ℓ := ℓ) (Pt := Pt)) hdrT).denote) =>
      Sat (aEnc ℓ Pt) _ hdrConstShp ab.1 ∧ Sat (aEnc ℓ Pt) _ (UnifShp _) ab.2)
    (by dsimp only [isStruct]; simp only [h1S, h2S, Bool.and_self]) hSat (KEOK.mono (and0
    (keok_pbytesEq (m := 32) (L1 := 32) (B := 2000) (by decide) (by decide) _ rfl
      fun | .cons _ _, ⟨_, hs⟩ => ⟨hs.1.1, hs.2.1⟩)
    (and0 (keok_pbytesEq (m := 32) (L1 := 32) (B := 2000) (by decide) (by decide) _ rfl
        fun | .cons _ _, ⟨_, hs⟩ => ⟨hs.1.2.1, hs.2.2.1⟩)
      (and0 (KEOK.ofStatic_true (B' := 8000) hWin _ rfl (by decide))
        (and0 (keok_letST rfl (KEOK.caseOpt (Qe := fun _ _ => True) (keok_triv _ rfl)
            (keok_triv _ rfl (B := 8000))
            (KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (keok_triv _ rfl)
              (keok_triv _ rfl (B := 8000)) (KEOK.ofStatic_true (B' := 8000) hWin _ rfl (by decide)))
              (by bound_solve))))
          (and0 (KEOK.ofStatic_true (B' := 8000) hWin _ rfl (by decide))
            (keok_pbytesEq (m := 1568) (L1 := 1568) (B := 5500) (by decide) (by decide) _ rfl
              fun | .cons _ _, ⟨_, hs⟩ => ⟨hs.1.2.2.2.2.2, hs.2.2.2.2.2.2⟩)))))) (by bound_solve))

private theorem keok_partneredInnerBytes (hS : SetupFits32 S)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {nIO : ℕ} (hFit : Fits w (16 * w * (nIO + 2000))) {Γ} {P : Env Γ → Prop}
    (sE : AE Γ (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S)))
    (eOpt : AE (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S) :: Γ) (.opt (ReductionDsl.FinT S.N_id)))
    (hE : AE Γ (hdrT (ℓ := ℓ) (Pt := Pt))) (cE : AE Γ (B 32))
    (hsS : isStruct sE = true) (hoS : isStruct eOpt = true)
    (hhS : isStruct hE = true) (hcS : isStruct cE = true)
    (hPre : ∀ ρ, P ρ → Sat (aEnc ℓ Pt) _ (UnifShp _) (hE.eval ρ) ∧
      (aEnc ℓ Pt (.bytes 32) (cE.eval ρ)).length ≤ nIO) :
    K P (atomicPureOpE .partneredInnerBytes (.pair (.bool false) (.pair (initRegIdAE (S := S) sE eOpt)
        (.pair hE cE)))) (fun _ _ => True) (12 * nIO + 2660000) := by
  have hnIOfit : Fits w nIO := lt_of_le_of_lt (by
    have := Nat.mul_le_mul_right (nIO + 2000) (show 1 ≤ 16 * w by have := hWin.1; omega); bound_solve) hFit
  have hpa : ExprOps IsPureE2EOp (.pair (.bool false) (.pair (initRegIdAE (S := S) sE eOpt) (.pair hE cE))) :=
    ⟨trivial, ⟨pure_of_struct _ hsS, pure_of_struct _ hoS, ⟨trivial, trivial⟩,
      ⟨trivial, ⟨trivial, trivial⟩⟩⟩, pure_of_struct _ hhS, pure_of_struct _ hcS⟩
  have harg : K P (.pair (.bool false) (.pair (initRegIdAE (S := S) sE eOpt) (.pair hE cE)))
      (fun _ x => Sat (aEnc ℓ Pt) hdrT (UnifShp _) x.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ nIO) 9600 :=
    KEOK.conseq (KEOK.pair (keok_triv (.bool false) rfl) (KEOK.pair (keok_initRegId hS sE eOpt hsS hoS)
      (KEOK.pair (KEOK.struct (B := 0) _ hhS (Q := fun _ h => Sat (aEnc ℓ Pt) hdrT (UnifShp _) h)
          fun ρ hP => (hPre ρ hP).1)
        (KEOK.struct (B := 0) _ hcS (Q := fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ nIO)
          fun ρ hP => (hPre ρ hP).2))))
      (fun _ h _ => h) (fun _ _ _ _ h => h.2.2) (by bound_solve)
  refine KEOK.mono (keok_aop .partneredInnerBytes _ harg hpa (Bo := 12 * nIO + 2650000)
    fun _ ⟨ba, reg, hdr, c⟩ _ ⟨hh, hcL⟩ => ?_) (by bound_solve)
  dsimp only at hh hcL
  have hy : Sat (aEnc ℓ Pt) (.opt (B 32)) (nIO / 288 + 1, nIO)
      (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) :=
    (outerPureHooks_sound ℓ Pt hPt .partneredInnerBytes
      ((), ((1, 32), (UnifShp _, (nIO / 288 + 1, nIO)))) (ba, (reg, (hdr, c)))
      ⟨trivial, ⟨le_rfl, by change (BitCodec.encode reg).length ≤ 32; rw [encode_bv_length]⟩, hh,
        ⟨by have hcl := hcL; rw [aEnc_bytes_length] at hcl; show (c.length + 31) / 32 ≤ nIO / 288 + 1
            bound_solve, hcL⟩⟩).1
  have hhio : (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr ≤ 500 + 500 + 2 ^ 17 / 288 + 15 := by
    rcases hdr with ⟨ik, ek, spk, opk?, pqspk, ct⟩
    have hct : (aEnc ℓ Pt (.pbytes 1568) ct).length ≤ 2 ^ 17 := hh.2.2.2.2.2.2
    rw [aEnc_pbytes_length] at hct
    have hopk : (Ty.opt (PU32 (ℓ := ℓ) (Pt := Pt))).io opk? ≤ 2 := by
      cases opk? <;> [change 1 ≤ 2; change 1 + 1 ≤ 2] <;> decide
    have h1 : AtomicSort.blocks ℓ Pt (.pbytes 32) ik ≤ 500 := hh.1.1
    have h2 : AtomicSort.blocks ℓ Pt (.pbytes 32) ek ≤ 500 := hh.2.1.1
    dsimp only [hdrT, PB, Ty.io, atomicSig, AtomicSort.io, AtomicSort.blocks, PNat.val_ofNat] at h1 h2 ⊢
    bound_solve
  have hbio : ∀ b : Bytes, (aEnc ℓ Pt (.bytes 32) b).length ≤ nIO →
      AtomicSort.io ℓ Pt (.bytes 32) b ≤ nIO / 288 + 2 := fun b hb => by
    have := aEnc_bytes_length ℓ Pt 32 b; change (b.length + 31) / 32 + 1 ≤ nIO / 288 + 2; bound_solve
  have hcio := hbio c hcL
  have hcod : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤
      nIO / 288 + 3 := by
    cases hres : e2ePartneredInnerBytes ba reg (hdrOfV hdr) c with
    | none => change 1 ≤ nIO / 288 + 3; bound_solve
    | some inn => rw [hres] at hy; have := hbio inn hy.2; dsimp only [B, Ty.io]; bound_solve
  have hio : (atomicPureOps ℓ Pt).ioW .partneredInnerBytes (ba, (reg, (hdr, c))) ≤
      2 * (nIO / 288) + 1528 := by
    have hr1 : AtomicSort.io ℓ Pt .u32 reg = 1 := rfl
    change (1 + 1 + (1 + AtomicSort.io ℓ Pt .u32 reg +
      (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + AtomicSort.io ℓ Pt (.bytes 32) c))) +
      (Ty.opt (B 32)).io (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤ _; rw [hr1]; bound_solve
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt (B 32)) (nIO / 288 + 1, nIO) _ hnIOfit hy,
    lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by bound_solve)) hFit,
    by change 1600 * 128 + 1600 * (atomicPureOps ℓ Pt).ioW .partneredInnerBytes _ ≤ _; bound_solve,
    trivial⟩

private theorem keok_pkwCase (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) {nIO : ℕ}
    (hFit : Fits w (16 * w * (nIO + 128))) {Δ t} {P' : Env (B 32 :: Δ) → Prop}
    {en : AE (B 32 :: Δ) t}
    {es : AE (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)) :: B 32 :: Δ) t} {Bbody : ℕ}
    (hc : ∀ ρ, P' ρ → (aEnc ℓ Pt (.bytes 32) (envHd ρ)).length ≤ nIO) (hn : isStruct en = true)
    (hs : K (fun ρ' => P' (envTl ρ') ∧
        ∀ p : (Ty.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32))).denote,
          some (envHd ρ') = some p → Sat (aEnc ℓ Pt) U32 (1, 32) p.1 ∧
            Sat (aEnc ℓ Pt) hdrT hdrConstShp p.2.1 ∧ (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ nIO)
      es (fun _ _ => True) Bbody) (hB : Bbody ≤ 12 * nIO + 2600000) :
    K P' (.caseOpt (atomicPureOpE .parsePreKeyWire (.var .zero)) en es) (fun _ _ => True) (filterB nIO) :=
  KEOK.mono (KEOK.caseOpt (KEOK.parsePreKeyWire hWin hPt hFit (pure_of_struct _ rfl)
    (KEOK.struct (B := 0) _ rfl fun | .cons _ _, h => hc _ h))
    (keok_triv _ hn (B := Bbody)) hs) (by bound_solve [filterB])

section FilterMain
attribute [local irreducible] e2ePureOp initRegIdE hdrEqE

private theorem filterLocalSmQuery_lift_keok (hS : SetupFits32 S) {nIO : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)))
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bobAccE : EE Γ .bool) (sidE : EE Γ (ESidT S)) (hdrE : EE Γ EHdrT) (qE : EE Γ smQT)
    (hbaS : isStruct (liftE2EExpr (Pt := Pt) bobAccE) = true)
    (hsS : isStruct (liftE2EExpr (Pt := Pt) sidE) = true)
    (hhS : isStruct (liftE2EExpr (Pt := Pt) hdrE) = true)
    (hqS : isStruct (liftE2EExpr (Pt := Pt) qE) = true)
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) _ (UnifShp _) ((liftE2EExpr (Pt := Pt) sidE).eval ρ) ∧
      Sat (aEnc ℓ Pt) _ (UnifShp _) ((liftE2EExpr (Pt := Pt) hdrE).eval ρ) ∧
      SmQCtLe ℓ Pt nIO ((liftE2EExpr (Pt := Pt) qE).eval ρ)) :
    K P (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (filterLocalSmQueryE bobAccE sidE hdrE qE)).eval ρ)
      (filterB nIO) := by
  have hFit : ∀ k, k ≤ 2000 → Fits w (16 * w * (nIO + k)) := fun _ hk =>
    lt_of_le_of_lt (Nat.mul_le_mul_left (16 * w) (by bound_solve)) hFw
  refine keok_pure_eq (Q := fun _ _ => True) (exprOps_filter bobAccE sidE hdrE qE hbaS hsS hhS hqS) ?_
  unfold filterLocalSmQueryE
  dsimp only [eLet, eCaseSum, eCaseOpt, v, ext_refl_wk, ext_step_wk, liftE2EExpr]
  refine keok_letS (Qa := fun _ (a : (Ty.prod .bool (.prod (liftTy (Pt := Pt) (ESidT (ℓ := ℓ) S))
      (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (liftTy (Pt := Pt) smQT)))).denote) =>
      Sat (aEnc ℓ Pt) _ (UnifShp _) a.2.2.1 ∧ SmQCtLe ℓ Pt nIO a.2.2.2)
    (by dsimp only [isStruct]; simp only [hbaS, hsS, hhS, hqS, Bool.and_self]) (fun ρ hP => (hPre ρ hP).2) ?_
  refine keok_letST rfl (keok_letST rfl ?_)
  refine keok_letS (Qa := fun _ h => Sat (aEnc ℓ Pt) _ (UnifShp _) h) rfl
    (fun | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, ha⟩, _⟩, _⟩ => ha.1) ?_
  refine keok_letS (Qa := fun _ q0 => SmQCtLe ℓ Pt nIO q0) rfl
    (fun | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨_, ha⟩, _⟩, _⟩, _⟩ => ha.2) ?_
  refine keok_sumS rfl (keok_triv _ rfl (filterB nIO))
    (keok_sumS rfl (keok_triv _ rfl (filterB nIO)) (keok_sumS rfl ?_ ?_))
  · refine keok_letST rfl (keok_letS (Qa := fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ nIO) rfl
      (fun ρ hp => match ρ, hp with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨⟨⟨⟨⟨_, hq0⟩, hr1⟩, hr2⟩, hdl⟩, _⟩ => by
          simp only [envHd, envTl, Expr.eval, Env.get, liftVar] at hq0 hr1 hr2 hdl ⊢
          rw [← hr1, ← hr2, ← hdl] at hq0; exact hq0) ?_)
    refine keok_iteS rfl ?_ (keok_iteS rfl ?_ ?_)
    · rw [lift_parsePreKeyWire]
      exact keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl
        (keok_triv _ rfl) (by bound_solve)
    · refine KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (Be := 12 * nIO + 2660000) (Bbody := 0) ?_
        (keok_triv _ rfl) (keok_triv _ rfl)) (by bound_solve [filterB])
      rw [lift_partneredCall]
      exact keok_partneredInnerBytes hS hPt (hFit 2000 le_rfl) _ _ _ _ rfl rfl rfl rfl fun
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))),
          ⟨⟨⟨⟨⟨⟨⟨_, hh⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hc⟩ => by
          simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hh hc ⊢; exact ⟨hh, hc⟩
    · rw [lift_parsePreKeyWire]
      refine keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl
        (Bbody := 35000) ?_ (by bound_solve)
      refine keok_iteBranchesS (by
        rw [lift_hdrEq]
        exact keok_hdrEq _ _ rfl rfl fun
          | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))))),
            ⟨⟨⟨⟨⟨⟨⟨⟨_, hh⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpk⟩ => by
            simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hh hpk ⊢
            exact ⟨(hpk _ rfl).2.1, hh⟩) rfl rfl
  · refine keok_sumS rfl ?_ (keok_triv _ rfl (filterB nIO))
    refine keok_letST rfl (keok_letS (Qa := fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ nIO) rfl
      (fun ρ hp => match ρ, hp with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _))))),
            ⟨⟨⟨⟨⟨⟨_, hq0⟩, hr1⟩, hr2⟩, hr3⟩, hij⟩, _⟩ => by
          simp only [envHd, envTl, Expr.eval, Env.get, liftVar] at hq0 hr1 hr2 hr3 hij ⊢
          rw [← hr1, ← hr2, ← hr3, ← hij] at hq0; exact hq0) ?_)
    refine keok_iteS rfl ?_ (keok_iteS rfl (keok_triv _ rfl (filterB nIO)) ?_)
    · rw [lift_parsePreKeyWire]
      exact keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl
        (keok_triv _ rfl) (by bound_solve)
    · rw [lift_parsePreKeyWire]
      refine keok_pkwCase hPt (hFit 128 (by decide)) (fun | .cons _ _, ⟨_, hc⟩ => hc) rfl
        (Bbody := 35000 + (0 + 12 * nIO + 50000)) ?_ (by bound_solve)
      refine keok_iteBranchesS (KEOK.and
        (by
          rw [lift_hdrEq]
          exact keok_hdrEq _ _ rfl rfl fun
            | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))))))),
              ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hh⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hpk⟩ => by
              simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hh hpk ⊢
              exact ⟨(hpk _ rfl).2.1, hh⟩)
        (by
          rw [lift_checkShortCiphertext]
          exact KEOK.checkShortCiphertext hWin (hFit 32 (by decide))
            (pure_of_struct _ rfl) (KEOK.struct (B := 0) _ rfl fun
              | .cons _ (.cons _ _), ⟨⟨_, hc⟩, hpk⟩ => by
                simp only [liftE2EExpr, liftVar, Expr.eval, Env.get, envHd, envTl] at hc hpk ⊢
                exact ⟨hc, fun _ hi => by cases hi; exact (hpk _ rfl).2.2⟩))
        fun _ _ _ _ _ _ => trivial) rfl rfl

end FilterMain
end KeokHelpers
end Helpers
end S_GluePrepFilterKEOK

section S_GluePrepKEOK
open CryptoVerification.E2E.Costed (FinT PB)
open SpecLemmas.Reductions.E2E.CompositionCostedTables (sidT)

@[expose] def prepOuterB (b : QueryBudget) : ℕ :=
  60800 * (onlineClampedBudget b).q_total + 4800

theorem prepOuterB_le_1000_prepCost {S : Setup} {ℓ : ℕ}
    {P : SignalPqxdh.Primitives} {C : CryptoGames.LibsignalSession.Crypto}
    {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {Pt : Type} {decT : CryptoGames.LibsignalSession.PublicKey → Option Pt}
    {encT : Pt → CryptoGames.LibsignalSession.PublicKey}
    (b : QueryBudget) (nInst : ℕ) :
    prepOuterB b ≤
      1000 * (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
        (decT := decT) (encT := encT) nInst
        (onlineClampedBudget b).q_total (onlineClampedBudget b).q_total).cost := by
  let q := (onlineClampedBudget b).q_total
  let eIk := instIkACorrListE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) q q (Γ := [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
    (.fst .v1) (.fst (.fst (.snd .v1))) (.fst (.snd (.fst .v2))) (.fst (.fst (.fst .v2)))
  have hp64 : (e2eOps ℓ P C K decT encT).cost (.inl (.pbytesEq 32 32)) = 64 := rfl
  have hf1 : (e2eOps ℓ P C K decT encT).cost (.inl (.finVal S.N_id)) = 1 := rfl
  have hany : 64 * q + 5 ≤ eIk.cost := by
    dsimp only [eIk, instIkACorrListE, instIkACorrTblE, eLet, orE, eAny, e2ePureOp, v, Expr.v1,
      Expr.v2, Expr.cost]
    rw [hp64, hf1]; omega
  have hprep : eIk.cost ≤ (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst q q).cost := by
    unfold prepLocalSmE2EE; dsimp only [eIk, Expr.cost]; omega
  change 60800 * q + 4800 ≤ 1000 * (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P)
    (C := C) (K := K) (decT := decT) (encT := encT) nInst q q).cost; bound_solve

section Leaves
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "EE" => Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "KE" => KEOK S ℓ w cap MP hWin qc Q_dom

omit [BitCodec Pt] in
private theorem finVal_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finVal N) u = 2 := by
  change (bits u.val / 256 + 1) + (bits u.val / 256 + 1) = 2
  rw [bits_lt32_div (lt_of_lt_of_le u.isLt hN)]

omit [BitCodec Pt] in
private theorem fits_finVal (hWin : RAMWordWindow w) {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    Fits w u.val ∧ Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW (.finVal N) u + 1)) :=
  ⟨fits_of_lt64 hWin (by bound_solve),
   by rw [finVal_ioW (ℓ := ℓ) (Pt := Pt) hN u]; exact fits_opFitsK_of_le40 hWin (by decide)⟩

private theorem finVal_work {N : ℕ} (hN : N ≤ 2 ^ 32) (u : Fin N) :
    rkPureOpW ℓ Pt w (.finVal N) u = 4800 := by
  change 1600 * 1 + 1600 * (atomicPureOps ℓ Pt).ioW (.finVal N) u = 4800
  rw [finVal_ioW (ℓ := ℓ) (Pt := Pt) hN u]

omit [BitCodec Pt] in
private theorem finEq_ioW {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    (atomicPureOps ℓ Pt).ioW (.finEq N) a = 4 := by
  change (1 + (bits a.1.val / 256 + 1) + (bits a.2.val / 256 + 1)) + 1 = 4
  rw [bits_lt32_div (lt_of_lt_of_le a.1.isLt hN), bits_lt32_div (lt_of_lt_of_le a.2.isLt hN)]

private theorem finEq_work {N : ℕ} (hN : N ≤ 2 ^ 32) (a : Fin N × Fin N) :
    rkPureOpW ℓ Pt w (.finEq N) a = 9600 := by
  change 1600 * 2 + 1600 * (atomicPureOps ℓ Pt).ioW (.finEq N) a = 9600
  rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hN a]

private theorem pbytesEq32_work_le (hWin : RAMWordWindow w) {pa pb : List UInt8}
    (hb : Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pb) :
    rkPureOpW ℓ Pt w (.pbytesEq 32 32) (pa, pb) ≤ 32000 := by
  have hblen : (aEnc ℓ Pt (.pbytes 32) pb).length ≤ 2 ^ 17 := hb.2
  rw [aEnc_pbytes_length] at hblen
  have hdiv : min pa.length pb.length / w ≤ 14563 / 64 :=
    (Nat.div_le_div_left hWin.1 (by decide)).trans
      (Nat.div_le_div_right ((Nat.min_le_right _ _).trans (by omega)))
  have := blobEqExtra_pbytes_le w pa pb
  dsimp only [rkPureOpW]; bound_solve

private theorem listGetOpt_lift_keok {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K : ℕ) (lE : EE Γ (.list t)) (iE : EE Γ .nat)
    (hl : isStruct (liftE2EExpr (Pt := Pt) lE) = true)
    (hi : isStruct (liftE2EExpr (Pt := Pt) iE) = true)
    (hF : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) iE).eval ρ)) :
    KE P (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (listGetOptE K lE iE)).eval ρ) 0 :=
  atomicListGetOpt_eval_keok K (liftE2EExpr (Pt := Pt) lE) (liftE2EExpr (Pt := Pt) iE) hl hi hF

omit [BitCodec Pt] in
private theorem loopX_le_mul_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ∀ x ∈ xs.take K, f x ≤ c := fun x hx => hf x (List.mem_of_mem_take hx)
  have h2 : (xs.take K).length ≤ K := List.length_take_le K xs
  generalize xs.take K = ys at h1 h2 ⊢
  have h3 : (ys.map f).sum ≤ ys.length * c := by list_sum_solve
  have := Nat.mul_le_mul_right c h2; bound_solve

private theorem respNotRevealed_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (imE : EE Γ (e2eInstMetaTy S ℓ))
    (revE : EE Γ (.list (.prod (FinT S.N_id) (FinT S.N_recv))))
    (him : isStruct (liftE2EExpr (Pt := Pt) imE) = true)
    (hrev : isStruct (liftE2EExpr (Pt := Pt) revE) = true) :
    KE P (liftE2EExpr (Pt := Pt) (respNotRevealedE nCorr imE revE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (respNotRevealedE nCorr imE revE)).eval ρ)
      (19200 * nCorr) := by
  unfold respNotRevealedE eLet eCaseOpt eAny e2ePureOp
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr, castExprTy, liftE2EOp, liftPureOp]
  refine keok_letPure0 (by simp [isStruct, him, hrev])
    (KEOK.pure _ (by simp [ExprOps, IsPureE2EOp]) (fun | .cons pVal _, _, _ => ?_) (fun _ _ _ => rfl)
      (fun | .cons pVal _, _, _ => ?_))
  · dsimp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, liftVar]; simp only [Env.get]
    refine ⟨trivial, ?_⟩
    rcases pVal.1.2.2.1 with _ | _; · trivial
    refine ⟨trivial, ?_⟩
    rcases pVal.1.2.2.2.1 with _ | _; · trivial
    refine ⟨trivial, ?_⟩
    by_cases h1 : pVal.1.1 = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1]
      refine ⟨hFn, trivial, fun _ _ => ⟨⟨⟨trivial, trivial⟩, trivial, ?_⟩,
        ⟨trivial, trivial⟩, trivial, ?_⟩⟩
      · rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hS.1]; exact fits_opFitsK_of_le40 hWin (by decide)
      · rw [finEq_ioW (ℓ := ℓ) (Pt := Pt) hS.2.1]; exact fits_opFitsK_of_le40 hWin (by decide)
  · dsimp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, liftVar]; simp only [Env.get]
    rcases pVal.1.2.2.1 with _ | _; · change 0 + 0 ≤ _; bound_solve
    rcases pVal.1.2.2.2.1 with _ | _; · change 0 + (0 + 0) ≤ _; bound_solve
    dsimp only [Option.elim]; simp only [Nat.zero_add, Nat.max_eq_right (Nat.zero_le _)]
    exact (loopX_le_mul_mem nCorr 19200 pVal.2 fun _ _ => by
      rw [finEq_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1,
        finEq_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.2.1]).trans (by bound_solve)

private theorem drvInstClean_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (K nCorr : ℕ) (hFn : Fits w nCorr)
    (revE : EE Γ (.list (.prod (FinT S.N_id) (FinT S.N_recv))))
    (instsE : EE Γ (.list (e2eModelInstTy S ℓ)))
    (instMetaE : EE Γ (.list (e2eInstMetaTy S ℓ))) (ixE : EE Γ .nat)
    (hrev : isStruct (liftE2EExpr (Pt := Pt) revE) = true)
    (hinsts : isStruct (liftE2EExpr (Pt := Pt) instsE) = true)
    (hmetas : isStruct (liftE2EExpr (Pt := Pt) instMetaE) = true)
    (hix : isStruct (liftE2EExpr (Pt := Pt) ixE) = true)
    (hFK : ∀ ρ, P ρ → Fits w (K + 1 + (liftE2EExpr (Pt := Pt) ixE).eval ρ)) :
    KE P (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt) (drvInstCleanDrvStateE K nCorr revE instsE instMetaE ixE)).eval ρ)
      (19200 * nCorr) := by
  unfold drvInstCleanDrvStateE eLet eCaseOpt
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr]
  refine keok_letPure0 (by simp [isStruct, hrev, hinsts, hmetas, hix]) ?_
  refine keok_caseOpt0 (listGetOpt_lift_keok K (.fst (.snd (.var .zero)))
    (.snd (.snd (.snd (.var .zero)))) rfl rfl fun
      | .cons _ ρ0, ⟨hP0, hx0⟩ => by
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0; exact hx0 ▸ hFK ρ0 hP0) rfl ?_
  refine keok_caseOpt0 (listGetOpt_lift_keok K (.fst (.snd (.snd (.var (.succ .zero)))))
    (.snd (.snd (.snd (.var (.succ .zero))))) rfl rfl fun
      | .cons _ (.cons _ ρ0), ⟨⟨hP0, hx0⟩, _⟩ => by
        dsimp only [envHd_cons, envTl_cons, Expr.eval] at hP0 hx0; exact hx0 ▸ hFK ρ0 hP0) rfl ?_
  exact Nat.zero_add (19200 * nCorr) ▸ KEOK.and (Ba := 0) (struct_keok _ rfl fun _ _ => rfl)
    (respNotRevealed_lift_keok hS nCorr hFn (.var .zero) (.fst (.var (.succ (.succ .zero)))) rfl rfl)
    (fun _ _ _ _ h1 h2 => by subst h1 h2; rfl)

private theorem corrTbl_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr : ℕ) (hFn : Fits w nCorr)
    (cpE : EE Γ (.list (FinT S.N_id))) (hcp : isStruct (liftE2EExpr (Pt := Pt) cpE) = true) :
    KE P (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)).eval ρ)
      (4800 * nCorr) := by
  have hpure : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) (corrTblOfListE nCorr cpE)) :=
    ⟨pure_of_struct _ hcp, trivial, trivial, ⟨trivial, trivial⟩, trivial⟩
  refine KEOK.pure _ hpure (fun ρ _ _ => ?_) (fun _ _ _ => rfl) (fun ρ _ _ => ?_)
  · exact ⟨hFn, (exprFitsW_pureifyExpr _ hpure.1 _).2 (isStruct_fits w (aEnc ℓ Pt) _ ρ hcp), trivial,
      fun _ u _ => ⟨trivial, ⟨trivial, fits_finVal (ℓ := ℓ) (Pt := Pt) hWin hS.1 u⟩, trivial⟩⟩
  · have hcpW := exprWork_eq_zero_of_noOps (rkPureOpW ℓ Pt w) _ ρ
      (exprOps_noOps_pureifyExpr _ hpure.1 (isStruct_noOps _ hcp))
    change exprWork (rkPureOpW ℓ Pt w)
      (.foldrB nCorr (pureifyExpr (liftE2EExpr (Pt := Pt) cpE) hpure.1) (.tconst (.bool false))
        (.tset (.var (.succ .zero))
          (Expr.op (O := atomicPureOps ℓ Pt) (AtomicPureOp.finVal S.N_id) (.var .zero))
          (.bool true))) ρ ≤ _
    dsimp only [exprWork]; rw [hcpW, Nat.zero_add, Nat.mul_comm 4800 nCorr]
    apply foldrX_le_mul; intro x _
    dsimp only [Expr.eval]; simp only [Env.get]
    have := finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 x; bound_solve

private theorem instIkACorr_lift_keok (hS : SetupFits32 S) {Γ : List (Ty (e2eSig ℓ))}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (nCorr nPrins : ℕ) (hFc : Fits w nCorr)
    (hFp : Fits w nPrins) (sidE : EE Γ (sidT S)) (ikE : EE Γ (PB 32))
    (cpE : EE Γ (.list (FinT S.N_id))) (prE : EE Γ (.list (e2eMirrorPrinEntryTy S)))
    (hsid : isStruct (liftE2EExpr (Pt := Pt) sidE) = true)
    (hik : isStruct (liftE2EExpr (Pt := Pt) ikE) = true)
    (hcp : isStruct (liftE2EExpr (Pt := Pt) cpE) = true)
    (hpr : isStruct (liftE2EExpr (Pt := Pt) prE) = true)
    (hPre : ∀ ρ, P ρ →
      Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) ((liftE2EExpr (Pt := Pt) ikE).eval ρ) ∧
      ∀ pe ∈ (liftE2EExpr (Pt := Pt) prE).eval ρ,
        Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) :
    KE P (liftE2EExpr (Pt := Pt) (instIkACorrListE nCorr nPrins sidE ikE cpE prE))
      (fun ρ y => y =
        (liftE2EExpr (Pt := Pt) (instIkACorrListE nCorr nPrins sidE ikE cpE prE)).eval ρ)
      (4800 * nCorr + (36800 * nPrins + 4800)) := by
  unfold instIkACorrListE instIkACorrTblE eLet orE eCaseOpt eAny e2ePureOp
  dsimp only [v, ext_refl_wk, ext_step_wk, liftE2EExpr, castExprTy, liftE2EOp, liftPureOp]
  refine keok_letEval (Ba := 4800 * nCorr) (Bb := 36800 * nPrins + 4800) ?_ ?_
  · refine KEOK.conseq (KEOK.pair (struct_keok _ hsid (B := 0) fun _ _ => rfl)
      (KEOK.pair (struct_keok _ hik (B := 0) fun _ _ => rfl)
        (KEOK.pair (corrTbl_lift_keok hS nCorr hFc cpE hcp)
          (struct_keok _ hpr (B := 0) fun _ _ => rfl))))
      (fun _ h _ => h) (fun _ _ _ _ ⟨ha, hb, hc, hd⟩ =>
        Prod.ext ha.symm (Prod.ext hb.symm (Prod.ext hc hd.symm))) (by bound_solve)
  refine keok_letPure0 rfl (keok_letPure0 rfl (keok_letPure0 rfl (keok_letPure0 rfl ?_)))
  refine KEOK.mono (KEOK.not (KEOK.and (Ba := 4800) (Bb := 36800 * nPrins)
    (KEOK.not (keok_caseOpt0 (struct_keok _ rfl fun _ _ => rfl) rfl ?_)
      fun _ _ _ h => congrArg Bool.not h.symm)
    (KEOK.not ?_ fun _ _ _ h => congrArg Bool.not h)
    (fun _ _ _ _ h1 h2 => by subst h1 h2; rfl)) fun _ _ _ h => congrArg Bool.not h) (by bound_solve)
  · refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp])
      (fun ρ _ _ => match ρ with
        | .cons u (.cons _ (.cons _ _)) => by
          dsimp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, liftVar, env_get_zero, env_get_succ]
          exact ⟨trivial, trivial, fits_finVal (ℓ := ℓ) (Pt := Pt) hWin hS.1 u⟩)
      (fun _ _ _ => rfl)
      (fun ρ _ _ => match ρ with
        | .cons u (.cons _ (.cons _ _)) => by
          dsimp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, liftVar, env_get_zero, env_get_succ]
          change 0 + (0 + rkPureOpW ℓ Pt w (.finVal S.N_id) u) ≤ 4800
          rw [finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 u])
  · refine KEOK.pure _ (by simp [ExprOps, IsPureE2EOp])
      (fun ρ hp _ => match ρ, hp with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ ρ0)))),
            ⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, hikV⟩, _⟩, hprV⟩ => by
          dsimp only [envHd_cons, envTl_cons, Expr.eval, env_get_zero, env_get_succ,
            liftVar] at hP0 hargs hikV hprV
          subst hargs hikV hprV; obtain ⟨hikSat, hprSat⟩ := hPre ρ0 hP0
          dsimp only [pureifyExpr, exprUnInl, exprFitsW, Expr.eval, liftVar, env_get_zero, env_get_succ]
          refine ⟨hFp, trivial, fun pe hpe => ?_⟩
          have hpe1 : (pe.2.length + 31) / 32 ≤ 500 := (hprSat pe (List.mem_of_mem_take hpe)).1
          have hik1 : (((liftE2EExpr (Pt := Pt) ikE).eval ρ0).length + 31) / 32 ≤ 500 := hikSat.1
          exact ⟨⟨⟨trivial, trivial⟩, trivial, fits_opFitsK_of_le40 hWin (by
              show (1 + ((pe.2.length + 31) / 32 + 1) +
                ((((liftE2EExpr (Pt := Pt) ikE).eval ρ0).length + 31) / 32 + 1)) + 1 ≤ 2 ^ 40
              bound_solve)⟩, trivial, trivial, fits_finVal (ℓ := ℓ) (Pt := Pt) hWin hS.1 pe.1⟩)
      (fun _ _ _ => rfl)
      (fun ρ hp _ => match ρ, hp with
        | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ ρ0)))),
            ⟨⟨⟨⟨⟨hP0, hargs⟩, _⟩, hikV⟩, _⟩, hprV⟩ => by
          dsimp only [envHd_cons, envTl_cons, Expr.eval, env_get_zero, env_get_succ,
            liftVar] at hP0 hargs hikV hprV
          subst hargs hikV hprV; obtain ⟨hikSat, _⟩ := hPre ρ0 hP0
          dsimp only [pureifyExpr, exprUnInl, exprWork, Expr.eval, liftVar, env_get_zero, env_get_succ]
          rw [Nat.zero_add]
          exact (loopX_le_mul_mem nPrins 36800 _ fun pe _ => by
            have := pbytesEq32_work_le (ℓ := ℓ) (Pt := Pt) hWin hikSat (pa := pe.2)
            have := finVal_work (ℓ := ℓ) (Pt := Pt) (w := w) hS.1 pe.1
            change ((0 + 0) + rkPureOpW ℓ Pt w (.pbytesEq 32 32)
                (pe.2, (liftE2EExpr (Pt := Pt) ikE).eval ρ0)) +
              (0 + (0 + rkPureOpW ℓ Pt w (.finVal S.N_id) pe.1)) ≤ 36800
            bound_solve).trans (by bound_solve))

end Leaves

theorem qenc_idx_le {S : Setup} {ℓ w : ℕ} {Pt : Type} {t : (BhG S ℓ).Domain}
    {p : (Ty.prod .nat (liftTy (Pt := Pt) (smQT (ℓ := ℓ)))).denote}
    (h : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr p) : p.1 ≤ 2 ^ (w - 2) := by
  rcases t with a | ⟨_, _⟩
  · rcases a with _ | ⟨_⟩ <;> cases h
  · rw [← Sum.inr.inj h]; exact Nat.min_le_right _ _

@[expose] def prepB (b : QueryBudget) (nIO : ℕ) : ℕ :=
  prepOuterB b + filterB nIO

section PrepGen
variable {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

omit [BitCodec Pt] in
private theorem hdMem_of_getOpt {K : ℕ} {d : (liftTy (Pt := Pt) (e2eModelInstTy S ℓ)).denote}
    {inp : (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)).denote}
    (h : some d = (liftE2EExpr (Pt := Pt)
      (listGetOptE (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
        (Γ := [prepLocalSmInTy S ℓ]) K (.fst (.snd (.snd (.snd (.fst .v0))))) (.fst (.snd .v0)))).eval
      (.cons inp .nil)) :
    d ∈ inp.1.2.2.2.1 := by
  dsimp only [listGetOptE, liftE2EExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
    Env.get, liftVar] at h
  exact List.mem_of_mem_take (foldr_opt_mem _ _ d h.symm)

private abbrev prepElseE {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) :=
  Expr.caseOpt (O := e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (Γ := [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
    (.snd (.snd (.snd (.snd (.snd .v2)))))
    (.inl (.pair emptySmRespE (.fst .v3)))
    (.caseOpt (filterLocalSmQueryE (.fst .v2) (.fst .v3) (.fst (.snd .v3)) (.snd (.snd .v4)))
      (.inl (.pair emptySmRespE (.fst .v4)))
      (.inr (.pair .v1 (.pair .v0 (.pair .v4 (.pair .v3 .v2))))))

private theorem prepLocalSm_else_keok (hS : SetupFits32 S) (nIO : ℕ)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)))
    {P : Env (liftCtx (Pt := Pt)
      [.bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ]) → Prop}
    (hP : ∀ ρ4, P ρ4 →
      match ρ4 with
      | .cons _ (.cons _ (.cons d (.cons inp _))) =>
        Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (sidT S)) (UnifShp _) d.1 ∧
        Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) EHdrT) (UnifShp _) d.2.1 ∧ SmQCtLe ℓ Pt nIO inp.2.2) :
    KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) (prepElseE S ℓ MP))
      (fun ρ y => y = (liftE2EExpr (Pt := Pt) (prepElseE S ℓ MP)).eval ρ) (filterB nIO) := by
  dsimp only [prepElseE, liftE2EExpr]
  refine keok_caseOpt0 (struct_keok _ rfl fun _ _ => rfl) rfl ?_
  exact Nat.add_zero (filterB nIO) ▸ keok_caseOptEval (a := liftTy (Pt := Pt) smQT)
    (Be := filterB nIO) (Bbody := 0)
    (filterLocalSmQuery_lift_keok (MP := MP)
      (Γ := [e2eGsTy ℓ, .bool, e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
      hS hPt hFw (.fst .v2) (.fst .v3) (.fst (.snd .v3)) (.snd (.snd .v4))
      rfl rfl rfl rfl fun | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ _)))), ⟨h4, _⟩ => hP _ h4)
    (struct_keok _ rfl fun _ _ => rfl) (struct_keok _ rfl fun _ _ => rfl)

theorem prepLocalSm_gen_keok (hS : SetupFits32 S) (b : QueryBudget) (qStart nIO : ℕ)
    {DrvP : (drvTy S ℓ Pt).denote → Prop}
    (hDrv : ∀ σ, DrvP σ →
      (∀ pe ∈ σ.1.1, Sat (aEnc ℓ Pt) (.base (.pbytes 32)) (500, 2 ^ 17) pe.2) ∧
      ∀ d ∈ σ.2.2.2.1,
        Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (sidT S)) (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) d.1 ∧
        Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) (Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.hdrT (ℓ := ℓ)))
          (kindUniformShp 500 (2 ^ 17) 0 (2 ^ 32) _) d.2.1)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hℓ : ℓ < 10 ^ 6)
    (hFqOn : Fits w (onlineClampedBudget b).q_total)
    (hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) → Fits w (nInstOf S (onlineClampedBudget b) qStart + 1 + idx))
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))) :
    KEOK S ℓ w (2 ^ 17) MP hWin qc Q_dom
      (fun ρ1 : Env [liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)] =>
        DrvP (envHd ρ1).1 ∧ (envHd ρ1).2.1 ≤ 2 ^ (w - 2) ∧ SmQCtLe ℓ Pt nIO (envHd ρ1).2.2)
      (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (P := MP.P) (C := MP.sp.C)
        (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
        (onlineClampedBudget b).q_total))
      (fun ρ1 y => y = (liftE2EExpr (Pt := Pt) (prepLocalSmE2EE (S := S) (P := MP.P)
        (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT)
        (nInstOf S (onlineClampedBudget b) qStart) (onlineClampedBudget b).q_total
        (onlineClampedBudget b).q_total)).eval ρ1)
      (prepB b nIO) := by
  have _ := hℓ
  set qOn := (onlineClampedBudget b).q_total
  set nI := nInstOf S (onlineClampedBudget b) qStart
  unfold prepLocalSmE2EE; dsimp only [liftE2EExpr]
  refine KEOK.mono (B := 19200 * qOn + (41600 * qOn + 4800 + filterB nIO))
    (keok_iteEval (KEOK.not (drvInstClean_lift_keok (Γ := [prepLocalSmInTy S ℓ]) hS nI qOn hFqOn
        _ _ _ _ rfl rfl rfl rfl fun | .cons _ _, hp1 => hFitIdx _ hp1.2.1)
        fun _ _ _ h => congrArg Bool.not h)
      (struct_keok _ rfl fun _ _ => rfl) ?_) (by bound_solve [prepB, prepOuterB])
  refine keok_caseOpt0 (listGetOpt_lift_keok (Γ := [prepLocalSmInTy S ℓ]) nI _ _ rfl rfl
    fun | .cons _ _, hp1 => hFitIdx _ hp1.2.1) rfl ?_
  refine keok_caseOpt0 (listGetOpt_lift_keok (Γ := [e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
    nI _ _ rfl rfl fun | .cons _ (.cons _ _), hp2 => hFitIdx _ hp2.1.2.1) rfl ?_
  refine KEOK.mono (B := (4800 * qOn + (36800 * qOn + 4800)) + filterB nIO)
    (keok_letEval (instIkACorr_lift_keok
        (Γ := [e2eInstMetaTy S ℓ, e2eModelInstTy S ℓ, prepLocalSmInTy S ℓ])
        hS qOn qOn hFqOn hFqOn _ _ _ _ rfl rfl rfl rfl fun
          | .cons _ (.cons d (.cons inp .nil)), ⟨⟨hPin, hdGet⟩, _⟩ => by
            dsimp only [envHd_cons, envTl_cons] at hPin hdGet
            have ⟨hPr, hInst⟩ := hDrv inp.1 hPin.1
            exact ⟨(hInst d (hdMem_of_getOpt (MP := MP) hdGet)).2.1, hPr⟩) ?_) (by bound_solve)
  refine Nat.zero_add (filterB nIO) ▸ keok_iteEval (Bc := 0) (Bbody := filterB nIO)
    (struct_keok _ rfl fun _ _ => rfl) ?_
    (prepLocalSm_else_keok (MP := MP) (hWin := hWin) (qc := qc) (Q_dom := Q_dom) hS nIO hPt hFw
      (fun
        | .cons _ (.cons _ (.cons d (.cons inp .nil))), ⟨⟨⟨hPin, hdGet⟩, _⟩, _⟩ => by
          dsimp only [envHd_cons, envTl_cons] at hPin hdGet
          have ⟨hSid, hHdr⟩ := (hDrv inp.1 hPin.1).2 d (hdMem_of_getOpt (MP := MP) hdGet)
          exact ⟨hSid, hHdr, hPin.2.2⟩))
  refine KEOK.mono (B := 0) (noop_keok _ ?_ (fun ρ4 hp4 _ => ?_) fun _ _ => rfl) (Nat.zero_le _)
  · simp [emptySmRespE, listSetE, setInstMetaAcceptE, liftE2EExpr, ExprOps,
      Expr.v0, Expr.v1, Expr.v2, Expr.v3]
  · match ρ4, hp4 with
    | .cons _ (.cons _ (.cons _ (.cons inp _))), ⟨⟨⟨hPin, _⟩, _⟩, _⟩ =>
      have hidx := hPin.2.1; dsimp only [envHd_cons, envTl_cons] at hidx
      have hFle : ∀ m0, m0 ≤ nI + 1 + inp.2.1 → Fits w m0 :=
        fun m0 hm0 => lt_of_le_of_lt hm0 (hFitIdx inp.2.1 hidx)
      simp only [emptySmRespE, listSetE, setInstMetaAcceptE, liftE2EExpr, exprFitsW,
        Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Env.get, liftVar, foldr_cnt_fst,
        foldr_cons_snd_len, true_and, and_true, hFle nI (by omega), hFle 0 (by omega),
        hFle 1 (by omega)]
      intro j _ _
      have := List.length_take_le nI inp.1.2.2.2.2.1; simp only [List.length_drop]
      exact ⟨hFle _ (by omega), ⟨⟨hFle _ (by omega), hFle _ (by omega)⟩, by split <;> trivial⟩,
        hFle _ (by omega)⟩

end PrepGen
end S_GluePrepKEOK

section S_H7AsmTrack
@[expose] def trkArgC : ℕ := 2 ^ 20
@[expose] def trkLitC : ℕ := 2 ^ 16
@[expose] def trackK : ℕ := 2 ^ 23

private theorem negInit_toQ_len (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit)).denote) :
    (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit) x)).length ≤ 62 + bLen ℓ Pt x.2.2 := by
  have hb := congrArg List.length (e2eOpSer_bits MP
    (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) (e2eKeyIndWireBijR S ℓ Pt w (hwPos hWin)) w
    (spqrAOp ℓ MP .spqrNegotiateInit) (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) rfl x)
  rw [show (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (spqrKTag S ℓ Pt MP w hWin .spqrNegotiateInit) x)).length =
      ((e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) w
        (spqrAOp ℓ MP .spqrNegotiateInit) (spqrAOp_tabled S ℓ Pt MP .spqrNegotiateInit) rfl).2.bits
        x).length from hb.symm]
  have htag := sessOpTagBits_len_le (.spqr .spqrNegotiateInit) rfl
  have h8 := encode_bv_length x.1; have h32 := encode_bv_length x.2.1
  change ([false, true] ++ sessOpTagBits (.spqr .spqrNegotiateInit) ++
    (BitCodec.encode x.1 ++ (BitCodec.encode x.2.1 ++ aEnc ℓ Pt (.bytes 32) x.2.2))).length ≤ _
  unfold bLen; list_solve

section TrackLeaves
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [Inhabited Pt]
  {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : KindQDom S ℓ w Pt MP hWin}

local notation "AE" => Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
local notation "EMB" => e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

omit [DecidableEq Pt] [Zero Pt] [Inhabited Pt] in
theorem u64_keok {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P ((EMB).pureE (.u64Lit 1#64) .unit : AE Γ _)
      (fun _ _ => True) trkLitC :=
  KEOK.ofStatic_true hWin _ rfl (by unfold trkLitC; omega)

omit [DecidableEq Pt] [Inhabited Pt] in
theorem braid_keok [Inhabited Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {N BqNeg : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit N BqNeg) (hN : 351 ≤ N)
    (isAlice : Bool) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env (BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (initV1BraidStE EMB isAlice .v0 : AE (BV256 (ℓ := ℓ) (Pt := Pt) :: Γ) _)
      (fun _ _ => True) (trkArgC + BqNeg + trkLitC) := by
  unfold initV1BraidStE
  have hlit : ∀ {Γ' : List (Ty (atomicSig ℓ Pt))} {P' : Env Γ' → Prop},
      KEOK S ℓ w cap MP hWin qc Q_dom P' ((EMB).pureE (.bytesLit 32 []) .unit : AE Γ' _)
        (fun _ _ => True) trkLitC := fun {_ _} => KEOK.ofStatic_true hWin _ rfl (by unfold trkLitC; norm_num)
  refine KEOK.caseOpt (Q := fun _ _ => True) (Bbody := trkLitC)
    (KEOK.snd (KEOK.spqrTabledD hWin hℓ hcap .spqrNegotiateInit hNeg _
      (((PureBnd.ofStatic hWin _ (B := 67200) (by cases isAlice <;> rfl)).mono
        (by unfold trkArgC; omega)).toKEOK_post
        (Q := fun _ (x : (_root_.ReductionDsl.AtomicSpqrKemOp.dom ℓ Pt .spqrNegotiateInit).denote) =>
          bLen ℓ Pt x.2.2 ≤ 289) fun ρ _ => by
        show (aEnc ℓ Pt (.bytes 32) (CryptoGames.HMAC.keyToBytes32 (ρ.get .zero))).length ≤ 289
        rw [aEnc_bytes_length]
        have : (CryptoGames.HMAC.keyToBytes32 (ρ.get .zero)).length = 32 := by
          simp [CryptoGames.HMAC.keyToBytes32]
        bound_solve)
      (fun _ x _ hx => (negInit_toQ_len S ℓ w Pt MP hWin x).trans (by bound_solve))
      (Q := fun _ _ => True) (fun _ _ _ _ _ _ => trivial))) hlit ?_
  exact KEOK.mono (KEOK.caseOpt (Qe := fun _ _ => True) (Be := 0) (Bbody := trkLitC)
    (keok_triv _ rfl) hlit (keok_triv _ rfl trkLitC)) (Nat.zero_add _).le

omit [DecidableEq Pt] [Inhabited Pt] in
theorem initTrackZero_keok [Inhabited Pt] (hℓ : ℓ < 10 ^ 6) (hcap : cap ≤ 2 ^ 30) {N BqNeg : ℕ}
    (hNeg : SpqrQryOK S ℓ w Pt MP hWin qc Q_dom .spqrNegotiateInit N BqNeg) (hN : 351 ≤ N)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} :
    KEOK S ℓ w cap MP hWin qc Q_dom P
      (initKemFailSessionTrackE EMB ((EMB).pureE (.bv256Lit 0#256) .unit) : AE Γ _)
      (fun _ _ => True) (2 * BqNeg + trackK) := by
  unfold initKemFailSessionTrackE initKemFailTrackE
  refine KindOK.conseq (KEOK.pair (KEOK.letE (Qb := fun _ _ => True)
    (KEOK.ofStatic_true (B' := trkLitC) hWin _ rfl (by unfold trkLitC; norm_num))
    (KindOK.conseq (KEOK.pair u64_keok (KEOK.pair (keok_triv _ rfl)
      (KEOK.pair (KEOK.pair (braid_keok hℓ hcap hNeg hN true) (braid_keok hℓ hcap hNeg hN false))
        (noop_keok (Q := fun _ _ => True) (B := 0) _ (by simp [ExprOps])
          (fun _ _ _ => by simp [exprFitsW]; exact fits_of_lt64 hWin (by norm_num))
          fun _ _ => trivial)))) (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
    (noop_keok (Q := fun _ _ => True) (B := 0) _ (by simp [ExprOps])
      (fun _ _ _ => by simp [exprFitsW]) fun _ _ => trivial))
    (fun _ h => h) (fun _ _ _ _ => trivial) (by
      have e1 : trkArgC = 1048576 := by norm_num [trkArgC]
      have e2 : trkLitC = 65536 := by norm_num [trkLitC]
      have e3 : trackK = 8388608 := by norm_num [trackK]
      rw [e1, e2, e3]; clear hNeg hℓ hcap hN e1 e2 e3; omega)

end TrackLeaves
end S_H7AsmTrack

section S_MiscDefs
@[expose] def HaltedStepCertG (S : Setup) (ℓ w cap : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin)))
    (Q_dom : KindQDom S ℓ w Pt MP hWin)
    (b : QueryBudget) (nIO qStart qInst qep qTot : ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop) (B : ℕ) : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KCOK S ℓ w cap MP hWin qc Q_dom (Γ := haltedStepCtx S ℓ Pt Γ')
      (fun ρ => (m < qTot ∧ KindReach S ℓ nIO b qStart qTot (m + 1) (ρ.get (.succ .zero)) ∧
        ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
          (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) ∧
        G (ρ.get (.succ .zero)))
      (haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K
          MP.sp.decT MP.sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qInst qep
        .v1 (.fst .v0) (.snd .v0))
      (fun _ y => KindReach S ℓ nIO b qStart qTot m y.2) B

@[expose] def GsAllWF (S : Setup) (ℓ : ℕ) {Pt : Type}
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  ∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2, GsTransWF ℓ gs

private theorem gsTrans_of_stepArmPre {S : Setup} {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop) (RT) (hP : ∀ ρ, P ρ → GsAllWF S ℓ (envHd (envTl ρ)))
    (ρ4 : Env (armCtx S ℓ Pt Γ')) (h : StepArmPre (MP := MP) P RT b qSt ρ4) :
    GsTransWF ℓ (envHd (envTl ρ4)).1 := by
  match ρ4 with
  | .cons sh (.cons act (.cons po (.cons top ρ))) =>
    obtain ⟨hPρ, htop, hpo, hinr, -⟩ := (stepArmPre_cons P RT b qSt sh act po top ρ).1 h
    obtain ⟨hmem, hg⟩ := CompRegimeKindDrSem.appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act
      (hpo.symm.trans hinr)
    subst htop; match ρ, hPρ with | .cons _ (.cons _ _), hPρ => exact hP _ hPρ _ hmem act.1 hg

@[expose] def asmB (Btop Bprep Binl Btrk Bfin BTr BCh BRt : ℕ) : ℕ :=
  Btop + (Bprep + (0 + max Binl (Btrk + ((0 + max BTr (0 + max BCh BRt)) + Bfin))))

theorem recvTail_ctLe_of_qenc {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {w nIO : ℕ}
    (t : (BhG S ℓ).Domain) (ht : (BitCodec.encode t).length ≤ nIO)
    {idx : ℕ} {tail : (smRecvTailTy ℓ Pt).denote}
    (h : (e2eTargetGameCodecSat S ℓ Pt w).qenc t = Sum.inr (idx, Sum.inr (Sum.inr tail))) :
    (∀ x, tail = Sum.inl x → (aEnc ℓ Pt (.bytes 32) x.2).length ≤ nIO) ∧
      (∀ x, tail = Sum.inr (Sum.inl x) → (aEnc ℓ Pt (.bytes 32) x.2).length ≤ nIO) := by
  have hm := smQCtLe_of_qenc ht h
  exact ⟨fun _ hx => by subst hx; exact hm, fun _ hx => by subst hx; exact hm⟩

section IndexHelpers
variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem foldr_getStep_lt {α : Type} (L i : ℕ) :
    ∀ (xs : List α) {d : α},
      (xs.foldr (fun x (acc : ℕ × Option α) =>
        (acc.1 + 1, if decide (acc.1 + 1 + i = L) = true then some x else acc.2))
        (0, none)).2 = some d → i < L
  | [], _, h => nomatch h
  | _ :: xs, _, h => by
    dsimp only [List.foldr_cons] at h
    split at h; · have := of_decide_eq_true ‹_›; omega
    · exact foldr_getStep_lt L i xs h

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inr h
  · exact Or.inl h

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u}
    {ρ : Env Γ} {v : u.denote} (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private theorem prepLocalSmE2EE_eval_inr_idx_lt (nInst nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst nCorr nPrins).eval (.cons x .nil) = .inr p) :
    x.2.1 < x.1.2.2.2.1.length := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hd, -⟩; · exact (Sum.inl_ne_inr h).elim
  dsimp only [listGetOptE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval,
    env_get_zero, env_get_succ] at hd
  exact foldr_getStep_lt _ _ _ hd

private theorem appLiftPrep_inr_idx_lt {Γ : List (Ty (atomicSig ℓ Pt))} (nInst nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (e2eGsTy ℓ) (.prod smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (appLiftE (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) nInst nCorr nPrins) argE).eval ρ = .inr pa) :
    (argE.eval ρ).2.1 < (argE.eval ρ).1.2.2.2.1.length := by
  let x : (prepLocalSmInTy S ℓ).denote := cast (liftTy_denote_eq _) (argE.eval ρ)
  have hx : liftVal (Pt := Pt) x = argE.eval ρ :=
    eq_of_heq ((liftVal_heq x).trans (cast_heq (liftTy_denote_eq _) _))
  rw [appLiftE_eval _ argE ρ x hx.symm] at h; rw [← hx]
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) nInst nCorr nPrins).eval (.cons x .nil) with
  | inl _ => rw [hr] at h; cases h
  | inr p =>
    have hlt := prepLocalSmE2EE_eval_inr_idx_lt (Pt := Pt) nInst nCorr nPrins x p hr
    obtain ⟨⟨_, _, _, insts, _⟩, ix, _⟩ := x
    change ix < (List.map _ insts).length; rwa [List.length_map]

end IndexHelpers
end S_MiscDefs

section P6
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (qc : QueryCode (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)))
  (Q_dom : ∀ g : (compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt (mpArgsOfBundle MP) w (hwPos hWin)).dom g).denote → Prop)
  (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop)

local notation "MPA" => mpArgsOfBundle MP
local notation "MAO" => KO ℓ (mpArgsOfBundle MP)
local notation "nIO" => sessionIOBound ℓ qep n
local notation "qOn" => QueryBudget.q_total (onlineClampedBudget b)
local notation "nI" => nInstOf S (onlineClampedBudget b) qStart
local notation "qSup" => Finset.sup (Finset.range qStart) qs
local notation "KE17" => KEOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom
local notation "KC17" => KCOK S ℓ w (2 ^ 17) (mpArgsOfBundle MP) hWin qc Q_dom

abbrev inlT : Ty (atomicSig ℓ Pt) :=
  liftTy (Pt := Pt) (.prod (CryptoVerification.E2E.Costed.smRT
    CryptoVerification.E2E.Costed.GhostStT) (e2eDrvStateTy S ℓ))

@[expose] def StepPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (stepCtx S ℓ Pt Γ')) :
    Prop :=
  (m < kindQTot b qStart qs ∧
    KindReach S ℓ nIO b qStart (kindQTot b qStart qs) (m + 1) (ρ.get (.succ .zero)) ∧
    ∃ t : (BhG S ℓ).Domain, (BitCodec.encode t).length ≤ nIO ∧
      (e2eTargetGameCodecSat S ℓ Pt w).qenc t = .inr (ρ.get .zero)) ∧
    G (ρ.get (.succ .zero))

@[expose] def Pre2 (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (topT S ℓ Pt :: stepCtx S ℓ Pt Γ')) : Prop :=
  StepPre S ℓ qep w n b qStart qs G m (envTl ρ) ∧
    envHd ρ = (topE (MP := MPA) Γ').eval (envTl ρ)

@[expose] def Pre3 (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ')) : Prop :=
  Pre2 S ℓ MP qep w n b qStart qs G m (envTl ρ) ∧
    envHd ρ = (prepE (MP := MPA) Γ' (onlineClampedBudget b) qStart).eval (envTl ρ)

@[expose] def InlPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (inlT S ℓ :: prepOutAT S ℓ Pt :: topT S ℓ Pt :: stepCtx S ℓ Pt Γ')) : Prop :=
  Pre3 S ℓ MP qep w n b qStart qs G m (envTl ρ) ∧ envHd (envTl ρ) = .inl (envHd ρ)

@[expose] def TrkPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))} (ρ : Env (trkCtx S ℓ Pt Γ')) :
    Prop :=
  Pre3 S ℓ MP qep w n b qStart qs G m (envTl ρ) ∧ envHd (envTl ρ) = .inr (envHd ρ)

@[expose] def FinPre (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')) : Prop :=
  StepArmPre (MP := MPA) (StepPre S ℓ qep w n b qStart qs G m) (fun _ _ => True)
    (onlineClampedBudget b) qStart (envTl ρ)

@[expose] def GlueHyps : Prop :=
  (∀ p : Pt, (BitCodec.encode p).length ≤ 768) ∧ ℓ < 10 ^ 6 ∧
    Fits w (qStart + kindQTot b qStart qs + 2 ^ 33) ∧
    Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))

@[expose] def TopFuel (Btop : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KE17 (StepPre S ℓ qep w n b qStart qs G m) (topE (MP := MPA) Γ')
      (fun ρ y => y = (topE (MP := MPA) Γ').eval ρ) Btop

@[expose] def PrepFuel (Bprep : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KE17 (Pre2 S ℓ MP qep w n b qStart qs G m) (prepE (MP := MPA) Γ' (onlineClampedBudget b) qStart)
      (fun ρ y => y = (prepE (MP := MPA) Γ' (onlineClampedBudget b) qStart).eval ρ) Bprep

@[expose] def InlFuel (Binl : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KE17 (InlPre S ℓ MP qep w n b qStart qs G m) (inlRetE (MP := MPA) Γ') (fun _ _ => True) Binl

@[expose] def TrackFuel (Btrk : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KE17 (TrkPre S ℓ MP qep w n b qStart qs G m)
      (trackE (MP := MPA) Γ' (onlineClampedBudget b) qStart) (fun _ _ => True) Btrk

@[expose] def FinFuel (Bfin : ℕ) : Prop :=
  GlueHyps (Pt := Pt) ℓ qep w n b qStart qs →
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))),
    KE17 (FinPre S ℓ MP qep w n b qStart qs G m)
      (finRetE (MP := MPA) Γ' (onlineClampedBudget b) qStart) (fun _ _ => True) Bfin

@[expose] def RecvTailCtPre : Prop :=
  ∀ (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt))) (ρ4 : Env (armCtx S ℓ Pt Γ')),
    StepArmPre (MP := MPA) (StepPre S ℓ qep w n b qStart qs G m)
      (fun _ _ => True) (onlineClampedBudget b) qStart ρ4 →
    ∀ tail, (tagE (MP := MPA) Γ').eval ρ4 = .inr (.inr tail) → RecvTailCtLe ℓ Pt nIO tail

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem topFuel : TopFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G 0 :=
  fun _ _ _ => KEOK.struct _ rfl fun _ _ => rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem inlFuel : InlFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G 0 :=
  fun _ _ _ => KEOK.struct _ rfl fun _ _ => trivial

include hWin in
omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    MP qep n qc Q_dom G in
private theorem fits_nI_idx (hFq : Fits w (qStart + kindQTot b qStart qs + 2 ^ 33))
    {idx : ℕ} (hidx : idx ≤ 2 ^ (w - 2)) : Fits w (nI + 1 + idx) := by
  have : nI ≤ qStart := Nat.min_le_left _ _
  have : qStart ≤ kindQTot b qStart qs := by bound_solve [kindQTot]
  have hw : 64 ≤ w := hWin.1
  have h4 : 2 ^ w = 2 ^ (w - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; congr 1; omega
  have hA : 1 ≤ 2 ^ (w - 2) := Nat.one_le_two_pow
  unfold Fits at hFq ⊢; rw [h4] at hFq ⊢
  generalize 2 ^ (w - 2) = a at hA hidx hFq ⊢; bound_solve

section PrepFuelSec
attribute [local irreducible] prepLocalSmE2EE

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem prepFuel (hS : SetupFits32 S) :
    PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G (prepB b nIO) := by
  intro ⟨hPt, hℓ, hFq, hFw⟩ m Γ'
  have hFqOn : Fits w qOn := by
    have := onlineClampedBudget_q_total_le b; bound_solve [Fits, kindQTot]
  have hFitIdx : ∀ idx : ℕ, idx ≤ 2 ^ (w - 2) → Fits w (nI + 1 + idx) :=
    fun _ => fits_nI_idx S w hWin b qStart qs hFq
  have harg : KE17 (Pre2 S ℓ MP qep w n b qStart qs G m)
      (.pair (.fst (.fst .v0)) (.snd .v0) :
        Expr MAO (topT S ℓ Pt :: stepCtx S ℓ Pt Γ') (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
      (fun ρ x => x = ((envHd ρ).1.1, (envHd ρ).2) ∧
        Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO (kindQTot b qStart qs - (m + 1))) x.1 ∧
        x.2.1 ≤ 2 ^ (w - 2) ∧ SmQCtLe ℓ Pt nIO x.2.2) 0 :=
    KEOK.struct _ rfl fun
      | .cons top (.cons _ (.cons sPair _)), ⟨⟨⟨_, hR, _, htLen, htEnc⟩, _⟩, htop⟩ => by
        dsimp only [envHd_cons, envTl_cons, topE, Expr.eval, Expr.v0, Expr.v1, Env.get] at hR htEnc htop ⊢
        subst htop
        exact ⟨rfl, ((kindReach_iff S ℓ nIO b qStart (kindQTot b qStart qs) (m + 1) sPair).1 hR).1.1,
          qenc_idx_le htEnc, smQCtLe_of_qenc htLen htEnc⟩
  refine Nat.zero_add (prepB b nIO) ▸ KEOK.appLiftE harg
    (KEOK.conseq (prepLocalSm_gen_keok (MP := MPA) (hWin := hWin) (qc := qc) (Q_dom := Q_dom)
        hS b qStart nIO
        (DrvP := Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO (kindQTot b qStart qs - (m + 1))))
        (fun _ h => ⟨fun pe hpe => (h.1.1.2 pe hpe).2,
          fun d hd => ⟨(h.2.2.2.1.2 d hd).1, (h.2.2.2.1.2 d hd).2.1⟩⟩)
        hPt hℓ hFqOn hFitIdx hFw)
      (fun _ h _ => by rcases h with ⟨_, _, _, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩) (fun _ _ _ _ h => h) le_rfl)
    (fun ρ _ _ _ hQa hQb => by
      dsimp only [prepE, HaltedKindStepWalk.stOps, haltedDrStepOps,
        Computational.Proofs.E2E.Dsl.HaltedDrSessionSim.mkHaltedDrStepOps, appLiftE, Expr.eval]
      rw [hQa.1] at hQb; rw [wk1Expr_eval]; cases ρ; exact hQb)

end PrepFuelSec

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem finPre_idx_le (m : ℕ) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (ρ : Env (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')) (hFin : FinPre S ℓ MP qep w n b qStart qs G m ρ) :
    (ρ.get (.succ (.succ (.succ (.succ .zero))))).2.1 ≤ qStart := by
  rcases ρ with _ | ⟨_, _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ0⟩⟩⟩⟩⟩
  obtain ⟨hStep, htop, hpo, hinr, -⟩ := (stepArmPre_cons (MP := MPA)
    _ _ (onlineClampedBudget b) qStart sh act po top ρ0).1 hFin
  have hlt : top.2.1 < top.1.1.2.2.2.1.length := by
    simpa only [Expr.eval, Expr.v0, Env.get] using appLiftPrep_inr_idx_lt (S := S) (ℓ := ℓ) (Pt := Pt)
      nI qOn qOn (.pair (.fst (.fst .v0)) (.snd .v0)) (.cons top ρ0) act (hinr ▸ hpo).symm
  have hKR := (kindReach_iff S ℓ _ b qStart (kindQTot b qStart qs) (m + 1)
    (ρ0.get (.succ .zero))).1 hStep.1.2.1
  have hLenLe : (ρ0.get (.succ .zero)).1.2.2.2.1.length ≤ qStart + 1 :=
    hKR.2.2.2.1.1.trans (Nat.add_le_add_right (Nat.min_le_left qStart _) 1)
  have h1 : top.1 = ρ0.get (.succ .zero) := by rw [htop]; rfl
  rw [h1] at hlt; exact Nat.le_of_lt_succ (hlt.trans_le hLenLe)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
theorem finFuel : FinFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G 0 := fun hGlue m Γ' => by
  have hK_le : nI ≤ qStart := Nat.min_le_left qStart _
  have hFitBig := hGlue.2.2.1
  have hFitMax : Fits w (nI + 1 + qStart) := by bound_solve [Fits, kindQTot]
  exact keok_finRetE (onlineClampedBudget b) qStart fun ρ hFin =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (finPre_idx_le S ℓ MP qep w n b qStart qs G m ρ hFin) _) hFitMax

omit [DecidableEq Pt] [SampleableType Pt] in
theorem trackFuel (BqNeg : ℕ)
    (hNeg : SpqrQryOK S ℓ w Pt MPA hWin qc Q_dom .spqrNegotiateInit 6100000 BqNeg) :
    TrackFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G (2 * BqNeg + trackK) := by
  intro ⟨_, hℓ, hFq, _⟩ m Γ'
  refine KEOK.mono (KEOK.caseOpt (Q := fun _ _ => True) (Bbody := 2 * BqNeg + trackK)
    (getOpt_keok nI _ _ rfl rfl fun
      | .cons _ (.cons _ (.cons top ρs)), hp => by
        unfold TrkPre Pre3 Pre2 StepPre at hp
        obtain ⟨⟨⟨⟨⟨_, _, _, _, ht⟩, _⟩, htop⟩, _⟩, _⟩ := hp
        change top = (topE (MP := MPA) Γ').eval ρs at htop; subst htop
        exact fits_nI_idx S w hWin b qStart qs hFq (qenc_idx_le ht))
    (KindOK.conseq (initTrackZero_keok hℓ (by decide) hNeg (by decide))
      (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl) (keok_triv _ rfl (2 * BqNeg + trackK))) (Nat.zero_add _).le

omit [DecidableEq Pt] [SampleableType Pt] in
private theorem haltedStepFuel_core {Btop Bprep Binl Btrk Bfin BTr0 BCh0 BRt0 : ℕ}
    (K u k_sh m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt)))
    (hTop : TopFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btop)
    (hPrep : PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bprep)
    (hInl : InlFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Binl)
    (hTrk : TrackFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btrk)
    (hFin : FinFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bfin)
    (hTrA : ∀ Γ P (gsE : Expr MAO Γ (gsAtomicTy ℓ Pt)) (shE : Expr MAO Γ (sessHTy ℓ Pt))
      (argE : Expr MAO Γ (trArgAtomicTy ℓ Pt)),
      KE17 P (.pair gsE (.pair shE argE)) (fun _ x => ArmShpIn3 ℓ K u k_sh x.1 x.2.1) 0 →
      KC17 P (haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qSup (2 + 1)
          (stepQepC qSup qep) gsE shE argE) (fun _ _ => True) (0 + BTr0))
    (hChA : ∀ Γ P (gsE : Expr MAO Γ (gsAtomicTy ℓ Pt)) (shE : Expr MAO Γ (sessHTy ℓ Pt))
      (argE : Expr MAO Γ (chArgAtomicTy ℓ Pt)),
      KE17 P (.pair gsE (.pair shE argE)) (fun _ x => ArmShpIn3 ℓ K u k_sh x.1 x.2.1) 0 →
      KC17 P (haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl qSup (2 + 1)
          (stepQepC qSup qep) gsE shE argE) (fun _ _ => True) (0 + BCh0))
    (hRtA : ∀ Γ P (gsE : Expr MAO Γ (gsAtomicTy ℓ Pt)) (shE : Expr MAO Γ (sessHTy ℓ Pt))
      (tailE : Expr MAO Γ (smRecvTailTy ℓ Pt)),
      KE17 P (.pair (.pair gsE shE) tailE)
        (fun _ x => ArmShpIn3 ℓ K u k_sh x.1.1 x.1.2 ∧ GsTransWF ℓ x.1.1 ∧
          RecvTailCtLe ℓ Pt nIO x.2) 0 →
      KC17 P (haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl qSup
          (stepQepC qSup qep) gsE shE tailE) (fun _ _ => True) (0 + BRt0))
    (hH : GlueHyps (Pt := Pt) ℓ qep w n b qStart qs) (hGs : ∀ s, G s → GsAllWF S ℓ s)
    (hCt : RecvTailCtPre S ℓ MP qep w n b qStart qs G)
    (hShpP : ∀ ρ : Env (stepCtx S ℓ Pt Γ'), StepPre S ℓ qep w n b qStart qs G m ρ →
      StepShpPre3 S ℓ Pt K u k_sh (envHd (envTl ρ))) :
    KC17 (StepPre S ℓ qep w n b qStart qs G m (Γ' := Γ'))
      (haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ (MPA).P (MPA).sp.C (MPA).sp.K
          (MPA).sp.decT (MPA).sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qSup qep
        .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True) (asmB Btop Bprep Binl Btrk Bfin BTr0 BCh0 BRt0) := by
  have hGsP : ∀ ρ : Env (stepCtx S ℓ Pt Γ'), StepPre S ℓ qep w n b qStart qs G m ρ →
      GsAllWF S ℓ (envHd (envTl ρ)) := fun | .cons _ (.cons _ _), ⟨_, hG⟩ => hGs _ hG
  refine KCOK.bind (Qa := fun ρ y => y = (topE (MP := MPA) Γ').eval ρ)
    (KCOK.ret (hTop hH m Γ')) ?_
  refine KCOK.bind (Qa := fun ρ y => y = (prepE (MP := MPA) Γ' (onlineClampedBudget b) qStart).eval ρ)
    (KCOK.ret (hPrep hH m Γ')) ?_
  refine KCOK.caseSum_pure (by trivial) (Qe := fun ρ y => envHd ρ = y) (Be := 0)
    (KEOK.struct _ rfl fun | .cons _ _, _ => rfl)
    (KCOK.ret (KEOK.mono (hInl hH m Γ') (le_max_left _ _))) ?_
  refine kcMono (KCOK.bind (Qa := fun _ sh => SessArmOK ℓ k_sh sh)
    (KCOK.ret (KEOK.conseq (KEOK.post_and_ksupp (hTrk hH m Γ')
      (kSupp_of_nf (trackE_shp_step3 (MP := MPA) (cap := 2 ^ 17) hWin
        (onlineClampedBudget b) qStart K u k_sh (StepPre S ℓ qep w n b qStart qs G m) hShpP)))
      (fun _ h _ => h) (fun _ _ _ _ h => h.2) le_rfl)) ?_) (le_max_right _ _)
  refine KCOK.bind (Qa := fun _ _ => True) ?_ (KCOK.ret (KEOK.conseq (hFin hH m Γ')
    (fun _ h _ => ⟨h.1.1, trivial⟩) (fun _ _ _ _ _ => trivial) le_rfl))
  refine KCOK.caseSum_pure (by trivial) (Qe := fun ρ y => (tagE (MP := MPA) Γ').eval ρ = y) (Be := 0)
    (KEOK.struct _ rfl fun _ _ => rfl) ?_ ?_
  · exact kcMono (hTrA _ _ (.fst .v2) .v1 .v0 (KEOK.struct _ rfl fun
        | .cons _ (.cons sh (.cons act ρ3)), h =>
          armShpIn3_of_stepArmPre (MP := MPA) (onlineClampedBudget b) qStart K u k_sh _ hShpP
            (.cons sh (.cons act ρ3)) h.1)) (by rw [Nat.zero_add]; exact le_max_left _ _)
  refine kcMono (KCOK.caseSum_pure (by trivial) (Qe := fun ρ y => envHd ρ = y) (Be := 0)
    (KEOK.struct _ rfl fun | .cons _ _, _ => rfl) ?_ ?_) (le_max_right _ _)
  · exact kcMono (hChA _ _ (.fst .v3) .v2 .v0 (KEOK.struct _ rfl fun
        | .cons _ (.cons _ (.cons sh (.cons act ρ3))), h =>
          armShpIn3_of_stepArmPre (MP := MPA) (onlineClampedBudget b) qStart K u k_sh _ hShpP
            (.cons sh (.cons act ρ3)) h.1.1)) (by rw [Nat.zero_add]; exact le_max_left _ _)
  · exact kcMono (hRtA _ _ (.fst .v3) .v2 .v0 (KEOK.struct _ rfl fun
        | .cons tl (.cons _ (.cons sh (.cons act ρ3))), ⟨⟨hA, htag⟩, htl⟩ =>
          ⟨armShpIn3_of_stepArmPre (MP := MPA) (onlineClampedBudget b) qStart K u k_sh _ hShpP
            (.cons sh (.cons act ρ3)) hA,
           gsTrans_of_stepArmPre (onlineClampedBudget b) qStart _ (fun _ sh => SessArmOK ℓ k_sh sh)
            hGsP (.cons sh (.cons act ρ3)) hA,
           hCt m Γ' (.cons sh (.cons act ρ3)) ⟨hA.1, trivial⟩ tl
            (htag.trans (congrArg Sum.inr htl))⟩)) (by rw [Nat.zero_add]; exact le_max_right _ _)

omit [DecidableEq Pt] [SampleableType Pt] in
theorem haltedStepFuel_decoupled_of_parts {Btop Bprep Binl Btrk Bfin : ℕ}
    {BTr BCh : ℕ → ℕ → ℕ → ℕ} {BRt : ℕ → ℕ → ℕ → ℕ → ℕ} (K u k_sh : ℕ)
    (hTop : TopFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btop)
    (hPrep : PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bprep)
    (hInl : InlFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Binl)
    (hTrk : TrackFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btrk)
    (hFin : FinFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bfin)
    (hTrA : TrArmKCOK3 S ℓ Pt MPA w hWin (2 ^ 17) qc Q_dom BTr)
    (hChA : ChArmKCOK3 S ℓ Pt MPA w hWin (2 ^ 17) qc Q_dom BCh)
    (hRtA : RecvTailKCOK3 S ℓ Pt MPA w hWin (2 ^ 17) qc Q_dom BRt)
    (hH : GlueHyps (Pt := Pt) ℓ qep w n b qStart qs) (hGs : ∀ s, G s → GsAllWF S ℓ s)
    (hCt : RecvTailCtPre S ℓ MP qep w n b qStart qs G)
    (huK : u ≤ K) (hk_sh : k_sh ≤ K) (hu144 : u + 1 ≤ 2 ^ 144) (hk_sh144 : k_sh + 1 ≤ 2 ^ 144)
    (hFq : Fits w (qSup + stepQepC qSup qep + K + 2 ^ 34))
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23)))
    (m : ℕ) (Γ' : List (Ty (atomicSig ℓ Pt)))
    (hShpP : ∀ ρ : Env (stepCtx S ℓ Pt Γ'), StepPre S ℓ qep w n b qStart qs G m ρ →
      StepShpPre3 S ℓ Pt K u k_sh (envHd (envTl ρ))) :
    KC17 (StepPre S ℓ qep w n b qStart qs G m (Γ' := Γ'))
      (haltedStepLocalSmGenC (S := S) (haltedDrStepOps (Pt := Pt) ℓ (MPA).P (MPA).sp.C (MPA).sp.K
          (MPA).sp.decT (MPA).sp.encT)
        (e2eKeyIndTargetIface S ℓ Pt) rfl (onlineClampedBudget b) qStart qSup qep
        .v1 (.fst .v0) (.snd .v0))
      (fun _ _ => True)
      (asmB Btop Bprep Binl Btrk Bfin
        (BTr ℓ qSup (stepQepC qSup qep)) (BCh ℓ qSup (stepQepC qSup qep))
        (BRt ℓ qSup (stepQepC qSup qep) nIO)) :=
  haltedStepFuel_core S ℓ MP qep w n hWin b qStart qs qc Q_dom G K u k_sh m Γ'
    hTop hPrep hInl hTrk hFin
    (fun Γ P gsE shE argE hin =>
      hTrA K u k_sh _ _ le_rfl huK hk_sh hu144 hk_sh144 hFq Γ P gsE shE argE 0 hin)
    (fun Γ P gsE shE argE hin =>
      hChA K u k_sh _ _ le_rfl huK hk_sh hu144 hk_sh144 hFq Γ P gsE shE argE 0 hin)
    (fun Γ P gsE shE tailE hin =>
      hRtA K u k_sh _ _ _ le_rfl huK hk_sh hu144 (by bound_solve [Fits]) hFw
        Γ P gsE shE tailE 0 hin)
    hH hGs hCt hShpP

section CertGSec
attribute [local irreducible] wireEval gsupp haltedStepLocalSmGenC

omit [DecidableEq Pt] [SampleableType Pt] in
theorem haltedStepCertG_of_parts {Btop Bprep Binl Btrk Bfin : ℕ} {BTr BCh : ℕ → ℕ → ℕ → ℕ}
    {BRt : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hShp : KindStepShp S ℓ MP qep w n hWin b qStart qs)
    (hSem : KindStepSem S ℓ MP qep w n hWin b qStart qs)
    (hTop : TopFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btop)
    (hPrep : PrepFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bprep)
    (hInl : InlFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Binl)
    (hTrk : TrackFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Btrk)
    (hFin : FinFuel S ℓ MP qep w n hWin b qStart qs qc Q_dom G Bfin)
    (hTrA : TrArmKCOK S ℓ Pt MPA w hWin (2 ^ 17) qc Q_dom BTr)
    (hChA : ChArmKCOK S ℓ Pt MPA w hWin (2 ^ 17) qc Q_dom BCh)
    (hRtA : RecvTailKCOK S ℓ Pt MPA w hWin (2 ^ 17) qc Q_dom BRt)
    (hH : GlueHyps (Pt := Pt) ℓ qep w n b qStart qs) (hGs : ∀ s, G s → GsAllWF S ℓ s)
    (hCt : RecvTailCtPre S ℓ MP qep w n b qStart qs G)
    (hk : kindQTot b qStart qs ≤ 2 ^ 144)
    (hFq : ∀ k ≤ kindQTot b qStart qs, Fits w (qSup + stepQepC qSup qep + k + 2 ^ 34))
    (hFw : Fits w (16 * w * (nIO + 4 * ℓ + 2 ^ 23))) :
    HaltedStepCertG S ℓ w (2 ^ 17) Pt MPA hWin qc Q_dom b nIO qStart qSup qep
      (kindQTot b qStart qs) G
      (asmB Btop Bprep Binl Btrk Bfin
        (BTr ℓ qSup (stepQepC qSup qep)) (BCh ℓ qSup (stepQepC qSup qep))
        (BRt ℓ qSup (stepQepC qSup qep) nIO)) := by
  intro m Γ'
  let k := kindQTot b qStart qs - (m + 1)
  have hkle : k ≤ kindQTot b qStart qs := Nat.sub_le _ _
  have hk1 : k + 1 ≤ 2 ^ 144 := by
    rcases Nat.lt_or_ge m (kindQTot b qStart qs) with h | h
    · exact Nat.le_trans (by dsimp only [k]; omega) hk
    · dsimp only [k]; rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.one_le_two_pow
  have hFuel := haltedStepFuel_core S ℓ MP qep w n hWin b qStart qs qc Q_dom G k k k m Γ'
    hTop hPrep hInl hTrk hFin
    (fun Γ P gsE shE argE hin => hTrA k _ _ le_rfl hk1 (hFq _ hkle) Γ P gsE shE argE 0 hin)
    (fun Γ P gsE shE argE hin => hChA k _ _ le_rfl hk1 (hFq _ hkle) Γ P gsE shE argE 0 hin)
    (fun Γ P gsE shE tailE hin =>
      hRtA k _ _ _ le_rfl hk1 (by have := hFq _ hkle; bound_solve [Fits]) hFw Γ P gsE shE tailE 0 hin)
    hH hGs hCt fun
      | .cons _ (.cons _ _), ⟨⟨_, hR, _⟩, _⟩ =>
        let hR' := (kindReach_iff _ _ _ _ _ _ _ _).1 hR; stepShpPre_of_reach hR'.1 hR'.2
  have hS := hShp m Γ'; have hM := hSem m Γ'; rw [p6SmStep_stepC_eq] at hS hM
  exact KindOK.conseq (KindOK.post_and hFuel _ fun ρ hp _ y hy =>
    (kindReach_iff _ _ _ _ _ _ _ _).2
      ⟨hS ρ ⟨hp.1.1, hp.1.2.1, hp.1.2.2⟩ y hy,
       hM ρ ⟨hp.1.1, ((kindReach_iff _ _ _ _ _ _ _ _).1 hp.1.2.1).2, hp.1.2.2⟩ y hy⟩)
    (fun _ hp => hp) (fun _ _ _ ⟨_, h⟩ => h) le_rfl

end CertGSec
end P6

theorem recvTailCtPre_holds {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt)
    (qep w n : ℕ) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (G : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote → Prop) :
    RecvTailCtPre S ℓ MP qep w n b qStart qs G := by
  intro m Γ' ρ4 hpre tail htag
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨⟨⟨-, -, t, ht, hq⟩, -⟩, htop, hpo, hinr, -⟩ :=
    (stepArmPre_cons (MP := mpArgsOfBundle MP) _ _ _ _ sh act po top ρ).1 hpre
  subst htop
  refine tag_recvTailCtLe_of_prep_inr (onlineClampedBudget b) qStart ρ act (hpo.symm.trans hinr) _
    (fun tail0 h0 => ?_) tail htag
  obtain ⟨h1, h2⟩ := recvTail_ctLe_of_qenc t ht (by rw [hq, ← h0])
  rcases tail0 with x | x | _
  · exact h1 x rfl
  · exact h2 x rfl
  · trivial

section S_H7AsmInst
@[expose] def negInitBudget17 : ℕ := 600000000

@[expose] def dlArmBudget17 (w ℓ : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  dlArmB w (drReceiveBudget17 ℓ) (fun q => dlPostB ℓ q (BqBraid17 ℓ (dlBraidW ℓ)))

theorem recvTailKCOK3_xq17 (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 17)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    RecvTailKCOK3 S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17) := by
  let qc := compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)
  have hSpqr := spqrRecvKCOK S ℓ w cap Pt MP hWin qc (fun _ _ => True)
  exact recvTailKCOK3_xq17_of_dl S ℓ Pt MP w hWin cap hℓ hPt
    (dlArmKCOK3_close hPt (by omega) (drReceiveBudget17 ℓ) (BqBraid17 ℓ (dlBraidW ℓ))
      (drReceiveKCOK_xq17 S ℓ w cap Pt MP hWin hℓ (hcap.trans (by decide)) hPt hSpqr)
      (spqrQryOK_braidRecv_xq17 S ℓ w Pt MP hWin (dlBraidW ℓ))) hSpqr

theorem recvTailKCOK_xq17 (S : Setup) (ℓ : ℕ) (Pt : Type)
    [BitCodec Pt] [DecidableEq Pt] [Inhabited Pt] [Zero Pt]
    (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hWin : RAMWordWindow w) (cap : ℕ)
    (hℓ : ℓ ≤ 999999) (hcap : cap ≤ 2 ^ 17)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) :
    RecvTailKCOK S ℓ Pt MP w hWin cap
      (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)) (fun _ _ => True)
      (recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17) :=
  fun k q qep Wc hcap' hk hFq hFc Γ P gsE shE tailE Bin hin =>
    recvTailKCOK3_xq17 S ℓ Pt MP w hWin cap hℓ hcap hPt k k k q qep Wc
      hcap' le_rfl le_rfl hk hFq hFc Γ P gsE shE tailE Bin hin

theorem recvTailBudget_xq17_close_le {w ℓ q qep Wc : ℕ} (hw : 35 ≤ w) (hℓ : ℓ ≤ 999999) :
    recvTailBudget (dlArmBudget17 w ℓ) ijArmBudget17 crArmBudget17 ℓ q qep Wc ≤
      51000 * (346 * q + 4275000) + 255 * Wc := by
  refine recvTailBudget17_close_le hℓ ?_
  unfold dlArmBudget17; rw [dlArmB_eq]
  have h1 := dlCBw_mono w (show 2 * ℓ + 130000 ≤ 2 * 999999 + 130000 by bound_solve)
  have h2 := Nat.div_le_div_left hw (by decide : 0 < 35) (a := 9 * (2 * 999999 + 130000) + 1)
  have h4 : 2 * dlCBw w (2 * ℓ + 130000) + 100 ≤ 14240708 := by bound_solve [dlCBw]
  have h5 := Nat.mul_le_mul_left q h4
  have h6 := dlPostB_le (q := q) (Bq := BqBraid17 ℓ (dlBraidW ℓ)) hℓ
  bound_solve [drReceiveBudget17, BqBraid17, dlBraidW]

end S_H7AsmInst

section S_QencFits
section Qenc
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] {w : ℕ}

theorem smQenc_valFitsW (sq : (CryptoVerification.E2E.RAM.SessG ℓ).Domain)
    (hf : Fits w (BitCodec.encode sq).length) :
    ValFitsW w (aEnc ℓ Pt) (_root_.ReductionDsl.smQT (ℓ := ℓ) (Pt := Pt))
      (smQenc (ℓ := ℓ) (Pt := Pt) sq) := by
  have hbits := congrArg List.length (smQ_bits_eq (ℓ := ℓ) (Pt := Pt) sq)
  rw [List.length_append] at hbits
  exact valFitsW_of_noNatListTag (aEnc ℓ Pt) (smQTagLay ℓ Pt) rfl _ (fits_mono hf (by bound_solve))

private theorem bhQenc_valFitsW (t : (BhG S ℓ).Domain) (hf : Fits w (BitCodec.encode t).length) :
    ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (e2eTargetGameCodecSat S ℓ Pt w).Q
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) := by
  have hki : ∀ (v0 : (Ty.sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S)).denote)
      (t0 : (BhG S ℓ).Domain), (bhGame S ℓ).encQ t0 = false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0 →
      Fits w (BitCodec.encode t0).length →
      ValFitsW w (@sEnc (atomicSig ℓ Pt) _) (e2eTargetGameCodecSat S ℓ Pt w).Q (Sum.inl v0) :=
    fun v0 _ hbs hf' => valFitsW_of_noNatList (aEnc ℓ Pt) (kiOrCtlLayA S) (kiOrCtlLayA_noNatList S)
      v0 (fits_mono (show Fits w (false :: layEnc (aEnc ℓ Pt) (kiOrCtlLayA S) v0).length by
        rw [← hbs]; exact hf') (by list_solve))
  rcases t with (kq | cq) | ⟨i, sq⟩
  · exact hki (.inl (keyIndQenc kq)) _ (by rw [kiOrCtlLayA, layEnc_sum_inl, keyIndQLayA_layEnc]; rfl) hf
  · cases cq with
    | startDR sid =>
      exact hki (.inr (sidV sid)) _ (by rw [kiOrCtlLayA, layEnc_sum_inr, sidLayA_layEnc]; rfl) hf
  · have hf' : Fits w (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length := hf
    simp only [List.length_cons, List.length_append] at hf'
    have hi2 : 2 ≤ (BitCodec.encode i).length := by
      change 2 ≤ (((MainSecurity.natToBits i).flatMap fun b => [true, b]) ++ [false, false]).length
      list_solve
    have hw2 : 2 ≤ w := by
      by_contra hlt; have h4 : 2 ^ w ≤ 2 := by interval_cases w <;> simp
      unfold Fits at hf'; omega
    exact ⟨lt_of_le_of_lt (min_le_right _ _) (Nat.pow_lt_pow_right (by decide) (by omega)),
      smQenc_valFitsW sq (fits_mono hf' (by bound_solve))⟩

end Qenc

theorem fits_of_ramWidthOK {w T n : ℕ} (hW : MainSecurity.RAMWidthOK w T n) : Fits w n := by
  have hlt := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2)
    (Nat.mul_ne_zero (by omega) (by omega))).mp (Nat.lt_of_succ_le hW)
  have h1 : n ≤ (T + n + 1) * (w + 1) :=
    le_trans (by omega : n ≤ T + n + 1) (Nat.le_mul_of_pos_right _ (by omega))
  bound_solve [Fits]

section Kind
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
  (twoOps : TwoUncoveredInlineOps ℓ Pt w)
  (qcs : CompKindQueryCodecSpec S ℓ (mpArgsOfBundle MP) w (hwPos hWin) (sessionIOBound ℓ qep n))

omit [DecidableEq Pt] [SampleableType Pt] [Inhabited Pt] in
theorem kindStep_envFitsW_of_ramWidthOK {T k : ℕ} {snap : RAMSnapshot numRegs}
    {s : (haltedPureKindRedSat S ℓ (mpArgsOfBundle MP) qep w hWin b qStart
      (∑ i ∈ Finset.range qStart, qs i) (Finset.sup (Finset.range qStart) qs)).σ.denote}
    (hW : MainSecurity.RAMWidthOK w T (sessionIOBound ℓ qep n))
    (t : (BhG S ℓ).Domain) (ht : (BitCodec.encode t).length ≤ sessionIOBound ℓ qep n)
    (hInv : kindInvN S ℓ MP qep w n hWin b qStart qs twoOps qcs k snap s) :
    EnvFitsW w (@sEnc (atomicSig ℓ Pt) _)
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) :=
  ⟨Computational.Proofs.WordRAM.Compile.Phase.Repr_valFitsW w _ _ _ _ _ s _ hInv.2.2,
    bhQenc_valFitsW t (fits_mono (fits_of_ramWidthOK hW) ht), trivial⟩

end Kind
end S_QencFits

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindH7Asm
