/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2  -- proof-setup: allow-public-import redFSAuthDFShiftedPaperMultiGenProg appears in exported signature
public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS  -- proof-setup: allow-public-import redFSAuthDFPaperMulti* appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs  -- proof-setup: allow-public-import ckaCoinBranchDFRed appears in exported signature
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine  -- proof-setup: allow-public-import MultiFsSrcBoundsSharp appears in exported signatures
meta import Lean
meta import Computational.Proofs.WordRAM.Compile.Auto.AstTactic

/-!
# Zero-Heartbeat `MultiFsSrcBoundsSharp` Bounds for `OuterDF` Stage-2 Multi-FS Programs

**Not trusted** (`Computational/Proofs/` only, `0` edits to `Specifications/` or `Theorems/`).

Consolidates the 5 `TightAdviceOuterDFFs{Engine,Paper,Shifted,BucketT,BucketF}` modules into one
compact module with **zero heartbeat overrides** by decomposing each program into per-metric
and per-branch `auto_ast` sub-lemmas.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoVerification.E2E (Bytes)
open ReductionDsl (Comp CostedReduction Expr Iface Ops Sig Ty Var)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.WordRAM.Compile.Auto.AstMetric (AstCostSpec astCompM astCompM_renameM_le
  astCompQF astCompQF_anyM_le astCompQF_anyM_true_le astCompQF_caseOpt_le astCompQF_caseOpt_true_le
  astCompQF_caseSum_le astCompQF_caseSum_true_le astCompQF_consumeFirstM_le
  astCompQF_consumeFirstM_true_le astCompQF_findM_le astCompQF_findM_true_le astCompQF_foldM_le
  astCompQF_foldM_true_le astCompQF_ite_le astCompQF_ite_true_le astCompQF_iter_le
  astCompQF_iter_true_le astCompQF_mapM_le astCompQF_mapM_true_le astCompQF_renameM_le astExprM
  astExprM_renameM_le astExprQF astExprQF_of_qFree_le astExprQF_renameM_le exprQFree_and2_true
  exprQFree_and3_true exprQFree_cond_true exprQFree_ite_true exprQFree_op_true
  exprQFree_renameM_true loopCtrlSpec macroLenSpec metric_bool_casesOn_le metric_cond_le
  metric_dite_le metric_ite_le metric_option_casesOn_le metric_sum_casesOn_le nat_add1_le
  nat_add2_le nat_add3_le opWSpec qWeightSpec smallCtrlSpec sqWeightSpec tightLenSpec varCountSpec)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compOpW)
open Computational.Proofs.WordRAM.Session.DynIdBase (defaultIdOf)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEngine (MultiFsDFRed MultiFsSrcBoundsSharp
  ckaCoinBranchDFRed_multiFsSharp)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeTightFig8Core (addSpec ckaOpL ckaOpW ckaQOp
  ckaTOpL ckaTOpL_le_ckaOpL6 ckaVarC compLoopCtrlNodes compLoopCtrlNodes_eq_ast compOpW_eq_ast
  compQWeight_eq_ast compSQWeight_eq_ast compSmallCtrlNodes compSmallCtrlNodes_eq_ast
  compVarOpQ_eq_ast qfCompLen qfCompLen_eq_ast varOpQSpec zipSpec)
open Computational.Proofs.WordRAM.Session.TightAdviceMacro (compQWeight compSQWeight compVarCount)
open Computational.Proofs.WordRAM.Session.TightAdviceRouterMacros (routerQLenCapSharpVal
  routerQOpWCap)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeEngineDF

/-! ## §0. Private Fast Zero-`brecOn` / `letE`-Hoisted AST Tactic -/

section FastAst

private abbrev QFreeFn := @Computational.Proofs.WordRAM.Compile.Auto.AstMetric.exprQFree

private theorem nat_nle_of_ble {a b : Nat} (h : Nat.ble a b = true) : Nat.le a b := Nat.le_of_ble_eq_true h
private theorem nat_nle_trans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c := Nat.le_trans h1 h2
private theorem nat_nle_add {a b c d : Nat} (h1 : Nat.le a b) (h2 : Nat.le c d) : Nat.le (Nat.add a c) (Nat.add b d) := Nat.add_le_add h1 h2
private theorem nat_nle_add_right {a b : Nat} (h : Nat.le a b) (c : Nat) : Nat.le (Nat.add a c) (Nat.add b c) := Nat.add_le_add_right h c
private theorem nat_nle_zero_add (a : Nat) : Nat.le (Nat.add 0 a) a := Nat.le_of_eq (Nat.zero_add a)
private theorem nat_nle_add_zero (a : Nat) : Nat.le (Nat.add a 0) a := Nat.le_of_eq (Nat.add_zero a)

section FastAstLemmas
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {sp : AstCostSpec S O I}

private theorem astExprM_qWeightSpec_zero (qW : I.Tag → Nat) {Γ t} (e : Expr O Γ t) :
    Nat.le (astExprM (qWeightSpec I qW) e) 0 :=
  Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)
private theorem astExprM_sqWeightSpec_zero (sW : I.smp.Samp → Nat) (qW : I.Tag → Nat) {Γ t} (e : Expr O Γ t) :
    Nat.le (astExprM (sqWeightSpec I sW qW) e) 0 :=
  Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)
private theorem astExprM_smallCtrlSpec_zero {Γ t} (e : Expr O Γ t) :
    Nat.le (astExprM (smallCtrlSpec S O I) e) 0 :=
  Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)
private theorem astExprM_loopCtrlSpec_zero {Γ t} (e : Expr O Γ t) :
    Nat.le (astExprM (loopCtrlSpec S O I) e) 0 :=
  Nat.le_of_eq (by induction e <;> simp only [astExprM, *, Nat.add_zero] <;> rfl)

private theorem astExprM_var_nle {Γ t} (v : Var Γ t) {n} (h : Nat.le sp.cVar n) : Nat.le (astExprM sp (.var v)) n := h
private theorem astExprM_unit_nle {Γ} {n} (h : Nat.le sp.cUnit n) : Nat.le (astExprM sp (.unit (O := O) (Γ := Γ))) n := h
private theorem astExprM_bool_nle {Γ} (b : Bool) {n} (h : Nat.le sp.cBool n) : Nat.le (astExprM sp (.bool (O := O) (Γ := Γ) b)) n := h
private theorem astExprM_nat_nle {Γ} (k : Nat) {n} (h : Nat.le (sp.cNat k) n) : Nat.le (astExprM sp (.nat (O := O) (Γ := Γ) k)) n := h
private theorem astExprM_none_nle {Γ t} {n} (h : Nat.le sp.cNone n) : Nat.le (astExprM sp (.none (O := O) (Γ := Γ) (t := t))) n := h
private theorem astExprM_nil_nle {Γ t} {n} (h : Nat.le sp.cNil n) : Nat.le (astExprM sp (.nil (O := O) (Γ := Γ) (t := t))) n := h
private theorem astExprM_op_nle {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) {nc na n} (hc : Nat.le (sp.cOp o) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.op o a)) n := nat_add1_le hc ha hs
private theorem astExprM_not_nle {Γ} (a : Expr O Γ .bool) {nc na n} (hc : Nat.le sp.cNot nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.not a)) n := nat_add1_le hc ha hs
private theorem astExprM_fst_nle {Γ t u} (a : Expr O Γ (.prod t u)) {nc na n} (hc : Nat.le sp.cFst nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.fst a)) n := nat_add1_le hc ha hs
private theorem astExprM_snd_nle {Γ t u} (a : Expr O Γ (.prod t u)) {nc na n} (hc : Nat.le sp.cSnd nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.snd a)) n := nat_add1_le hc ha hs
private theorem astExprM_inl_nle {Γ t u} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cInl nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.inl (u := u) a)) n := nat_add1_le hc ha hs
private theorem astExprM_inr_nle {Γ t u} (a : Expr O Γ u) {nc na n} (hc : Nat.le sp.cInr nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.inr (t := t) a)) n := nat_add1_le hc ha hs
private theorem astExprM_some_nle {Γ t} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cSome nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.some a)) n := nat_add1_le hc ha hs
private theorem astExprM_len_nle {Γ t} (a : Expr O Γ (.list t)) {nc na n} (hc : Nat.le sp.cLen nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.len a)) n := nat_add1_le hc ha hs
private theorem astExprM_tconst_nle {Γ t} (a : Expr O Γ t) {nc na n} (hc : Nat.le sp.cTconst nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.tconst a)) n := nat_add1_le hc ha hs
private theorem astExprM_mulK_nle {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cMulK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.mulK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_divK_nle {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cDivK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.divK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_modK_nle {Γ} (k : Nat) (a : Expr O Γ .nat) {nc na n} (hc : Nat.le (sp.cModK k) nc) (ha : Nat.le (astExprM sp a) na) (hs : Nat.le (Nat.add nc na) n) : Nat.le (astExprM sp (.modK k a)) n := nat_add1_le hc ha hs
private theorem astExprM_add_nle {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cAdd nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.add a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_sub_nle {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cSub nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.sub a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_lt_nle {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cLt nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.lt a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_eqN_nle {Γ} (a b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cEqN nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.eqN a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_and_nle {Γ} (a b : Expr O Γ .bool) {nc na nb n} (hc : Nat.le sp.cAnd nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.and a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_pair_nle {Γ t u} (a : Expr O Γ t) (b : Expr O Γ u) {nc na nb n} (hc : Nat.le sp.cPair nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.pair a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_cons_nle {Γ t} (a : Expr O Γ t) (b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le sp.cCons nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.cons a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_take_nle {Γ t} (a : Expr O Γ .nat) (b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le sp.cTake nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.take a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_tget_nle {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) {nc na nb n} (hc : Nat.le sp.cTget nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.tget a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_letE_nle {Γ t u} (a : Expr O Γ t) (b : Expr O (t :: Γ) u) {nc na nb n} (hc : Nat.le sp.cLetE nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.letE a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_appendL_nle {Γ t} (k : Nat) (a b : Expr O Γ (.list t)) {nc na nb n} (hc : Nat.le (sp.cAppendL k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.appendL k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_findB_nle {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) {nc na nb n} (hc : Nat.le (sp.cFindB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.findB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_anyB_nle {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) {nc na nb n} (hc : Nat.le (sp.cAnyB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.anyB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_mapB_nle {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) u) {nc na nb n} (hc : Nat.le (sp.cMapB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc na) nb) n) : Nat.le (astExprM sp (.mapB k a b)) n := nat_add2_le hc ha hb hs
private theorem astExprM_ite_nle {Γ t} (a : Expr O Γ .bool) (b c : Expr O Γ t) {nc na nb nd n} (hc : Nat.le sp.cIte nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.ite a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_caseOpt_nle {Γ t u} (a : Expr O Γ (.opt t)) (b : Expr O Γ u) (c : Expr O (t :: Γ) u) {nc na nb nd n} (hc : Nat.le sp.cCaseOpt nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.caseOpt a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_caseSum_nle {Γ t₁ t₂ u} (a : Expr O Γ (.sum t₁ t₂)) (b : Expr O (t₁ :: Γ) u) (c : Expr O (t₂ :: Γ) u) {nc na nb nd n} (hc : Nat.le sp.cCaseSum nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.caseSum a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_tset_nle {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t) {nc na nb nd n} (hc : Nat.le sp.cTset nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.tset a b c)) n := nat_add3_le hc ha hb hd hs
private theorem astExprM_foldrB_nle {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O Γ u) (c : Expr O (t :: u :: Γ) u) {nc na nb nd n} (hc : Nat.le (sp.cFoldrB k) nc) (ha : Nat.le (astExprM sp a) na) (hb : Nat.le (astExprM sp b) nb) (hd : Nat.le (astExprM sp c) nd) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc na) nb) nd) n) : Nat.le (astExprM sp (.foldrB k a b c)) n := nat_add3_le hc ha hb hd hs

private theorem astCompM_ret_nle {Γ t} (e : Expr O Γ t) {nc ne n} (hc : Nat.le sp.cRet nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.ret e)) n := nat_add1_le hc he hs
private theorem astCompM_sample_nle {Γ} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {nc ne n} (hc : Nat.le (sp.cSample s) nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.sample s e)) n := nat_add1_le hc he hs
private theorem astCompM_query_nle {Γ} (g : I.Tag) (e : Expr O Γ (I.dom g)) {nc ne n} (hc : Nat.le (sp.cQuery g) nc) (he : Nat.le (astExprM sp e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompM sp (.query g e)) n := nat_add1_le hc he hs
private theorem astCompM_bind_nle {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {nc n1 n2 n} (hc : Nat.le sp.cBind nc) (h1 : Nat.le (astCompM sp c) n1) (h2 : Nat.le (astCompM sp k) n2) (hs : Nat.le (Nat.add (Nat.add nc n1) n2) n) : Nat.le (astCompM sp (.bind c k)) n := nat_add2_le hc h1 h2 hs
private theorem astCompM_ite_nle {Γ t} (e : Expr O Γ .bool) (c1 c2 : Comp O I Γ t) {nc ne n1 n2 n} (hc : Nat.le sp.cCIte nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.ite e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_caseOpt_nle {Γ t u} (e : Expr O Γ (.opt t)) (c1 : Comp O I Γ u) (c2 : Comp O I (t :: Γ) u) {nc ne n1 n2 n} (hc : Nat.le sp.cCCaseOpt nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.caseOpt e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_caseSum_nle {Γ t₁ t₂ u} (e : Expr O Γ (.sum t₁ t₂)) (c1 : Comp O I (t₁ :: Γ) u) (c2 : Comp O I (t₂ :: Γ) u) {nc ne n1 n2 n} (hc : Nat.le sp.cCCaseSum nc) (he : Nat.le (astExprM sp e) ne) (h1 : Nat.le (astCompM sp c1) n1) (h2 : Nat.le (astCompM sp c2) n2) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc ne) n1) n2) n) : Nat.le (astCompM sp (.caseSum e c1 c2)) n := nat_add3_le hc he h1 h2 hs
private theorem astCompM_iter_nle {Γ t} (k : Nat) (e : Expr O Γ t) (b : Comp O I (t :: Γ) t) {nc ne nb n} (hc : Nat.le (sp.cIter k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.iter k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_findM_nle {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) {nc ne nb n} (hc : Nat.le (sp.cFindM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.findM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_anyM_nle {Γ t} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) .bool) {nc ne nb n} (hc : Nat.le (sp.cAnyM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.anyM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_mapM_nle {Γ t u} (k : Nat) (e : Expr O Γ (.list t)) (b : Comp O I (t :: Γ) u) {nc ne nb n} (hc : Nat.le (sp.cMapM k) nc) (he : Nat.le (astExprM sp e) ne) (hb : Nat.le (astCompM sp b) nb) (hs : Nat.le (Nat.add (Nat.add nc ne) nb) n) : Nat.le (astCompM sp (.mapM k e b)) n := nat_add2_le hc he hb hs
private theorem astCompM_consumeFirstM_nle {Γ t} (k : Nat) (l : Expr O Γ (.list t)) (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) {nc nl np nm n} (hc : Nat.le (sp.cConsumeFirstM k) nc) (hl : Nat.le (astExprM sp l) nl) (hp : Nat.le (astCompM sp p) np) (hm : Nat.le (astExprM sp mk) nm) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) np) nm) n) : Nat.le (astCompM sp (.consumeFirstM k l p mk)) n := nat_add3_le hc hl hp hm hs
private theorem astCompM_foldM_nle {Γ t u} (k : Nat) (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u) {nc nl nz nf n} (hc : Nat.le (sp.cFoldM k) nc) (hl : Nat.le (astExprM sp l) nl) (hz : Nat.le (astExprM sp z) nz) (hf : Nat.le (astCompM sp f) nf) (hs : Nat.le (Nat.add (Nat.add (Nat.add nc nl) nz) nf) n) : Nat.le (astCompM sp (.foldM k l z f)) n := nat_add3_le hc hl hz hf hs

private theorem astCompQF_ret_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ t} (e : Expr O Γ t) {nc ne n} (hc : Nat.le spM.cRet nc) (he : Nat.le (astExprQF qOp spT spM e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompQF qOp spT spM (.ret e)) n := nat_add1_le hc he hs
private theorem astCompQF_sample_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) {nc ne n} (hc : Nat.le (spM.cSample s) nc) (he : Nat.le (astExprQF qOp spT spM e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompQF qOp spT spM (.sample s e)) n := nat_add1_le hc he hs
private theorem astCompQF_query_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ} (g : I.Tag) (e : Expr O Γ (I.dom g)) {nc ne n} (hc : Nat.le (spM.cQuery g) nc) (he : Nat.le (astExprQF qOp spT spM e) ne) (hs : Nat.le (Nat.add nc ne) n) : Nat.le (astCompQF qOp spT spM (.query g e)) n := nat_add1_le hc he hs
private theorem astCompQF_bind_nle {qOp : O.Op → Bool} {spT spM : AstCostSpec S O I} {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) {nc n1 n2 n} (hc : Nat.le spM.cBind nc) (h1 : Nat.le (astCompQF qOp spT spM c) n1) (h2 : Nat.le (astCompQF qOp spT spM k) n2) (hs : Nat.le (Nat.add (Nat.add nc n1) n2) n) : Nat.le (astCompQF qOp spT spM (.bind c k)) n := nat_add2_le hc h1 h2 hs

private theorem qf_var_t (qOp : O.Op → Bool) {Γ t} (v : Var Γ t) : QFreeFn qOp (.var v) = true := rfl
private theorem qf_unit_t (qOp : O.Op → Bool) {Γ} : QFreeFn qOp (.unit (O := O) (Γ := Γ)) = true := rfl
private theorem qf_bool_t (qOp : O.Op → Bool) {Γ} (b : Bool) : QFreeFn qOp (.bool (O := O) (Γ := Γ) b) = true := rfl
private theorem qf_nat_t (qOp : O.Op → Bool) {Γ} (k : Nat) : QFreeFn qOp (.nat (O := O) (Γ := Γ) k) = true := rfl
private theorem qf_none_t (qOp : O.Op → Bool) {Γ t} : QFreeFn qOp (.none (O := O) (Γ := Γ) (t := t)) = true := rfl
private theorem qf_nil_t (qOp : O.Op → Bool) {Γ t} : QFreeFn qOp (.nil (O := O) (Γ := Γ) (t := t)) = true := rfl
private theorem qf_op_t (qOp : O.Op → Bool) {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) (ho : qOp o = false) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.op o a) = true := exprQFree_op_true ho ha
private theorem qf_not_t (qOp : O.Op → Bool) {Γ} (a : Expr O Γ .bool) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.not a) = true := ha
private theorem qf_fst_t (qOp : O.Op → Bool) {Γ t u} (a : Expr O Γ (.prod t u)) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.fst a) = true := ha
private theorem qf_snd_t (qOp : O.Op → Bool) {Γ t u} (a : Expr O Γ (.prod t u)) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.snd a) = true := ha
private theorem qf_inl_t (qOp : O.Op → Bool) {Γ t u} (a : Expr O Γ t) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.inl (u := u) a) = true := ha
private theorem qf_inr_t (qOp : O.Op → Bool) {Γ t u} (a : Expr O Γ u) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.inr (t := t) a) = true := ha
private theorem qf_some_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ t) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.some a) = true := ha
private theorem qf_len_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ (.list t)) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.len a) = true := ha
private theorem qf_tconst_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ t) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.tconst a) = true := ha
private theorem qf_mulK_t (qOp : O.Op → Bool) {Γ} (k : Nat) (a : Expr O Γ .nat) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.mulK k a) = true := ha
private theorem qf_divK_t (qOp : O.Op → Bool) {Γ} (k : Nat) (a : Expr O Γ .nat) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.divK k a) = true := ha
private theorem qf_modK_t (qOp : O.Op → Bool) {Γ} (k : Nat) (a : Expr O Γ .nat) (ha : QFreeFn qOp a = true) : QFreeFn qOp (.modK k a) = true := ha
private theorem qf_add_t (qOp : O.Op → Bool) {Γ} (a b : Expr O Γ .nat) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.add a b) = true := exprQFree_and2_true ha hb
private theorem qf_sub_t (qOp : O.Op → Bool) {Γ} (a b : Expr O Γ .nat) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.sub a b) = true := exprQFree_and2_true ha hb
private theorem qf_lt_t (qOp : O.Op → Bool) {Γ} (a b : Expr O Γ .nat) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.lt a b) = true := exprQFree_and2_true ha hb
private theorem qf_eqN_t (qOp : O.Op → Bool) {Γ} (a b : Expr O Γ .nat) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.eqN a b) = true := exprQFree_and2_true ha hb
private theorem qf_and_t (qOp : O.Op → Bool) {Γ} (a b : Expr O Γ .bool) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.and a b) = true := exprQFree_and2_true ha hb
private theorem qf_pair_t (qOp : O.Op → Bool) {Γ t u} (a : Expr O Γ t) (b : Expr O Γ u) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.pair a b) = true := exprQFree_and2_true ha hb
private theorem qf_cons_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ t) (b : Expr O Γ (.list t)) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.cons a b) = true := exprQFree_and2_true ha hb
private theorem qf_take_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ .nat) (b : Expr O Γ (.list t)) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.take a b) = true := exprQFree_and2_true ha hb
private theorem qf_tget_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.tget a b) = true := exprQFree_and2_true ha hb
private theorem qf_letE_t (qOp : O.Op → Bool) {Γ t u} (a : Expr O Γ t) (b : Expr O (t :: Γ) u) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.letE a b) = true := exprQFree_and2_true ha hb
private theorem qf_appendL_t (qOp : O.Op → Bool) {Γ t} (k : Nat) (a b : Expr O Γ (.list t)) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.appendL k a b) = true := exprQFree_and2_true ha hb
private theorem qf_findB_t (qOp : O.Op → Bool) {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.findB k a b) = true := exprQFree_and2_true ha hb
private theorem qf_anyB_t (qOp : O.Op → Bool) {Γ t} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) .bool) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.anyB k a b) = true := exprQFree_and2_true ha hb
private theorem qf_mapB_t (qOp : O.Op → Bool) {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O (t :: Γ) u) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) : QFreeFn qOp (.mapB k a b) = true := exprQFree_and2_true ha hb
private theorem qf_ite_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ .bool) (b c : Expr O Γ t) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) (hc : QFreeFn qOp c = true) : QFreeFn qOp (.ite a b c) = true := exprQFree_and3_true ha hb hc
private theorem qf_caseOpt_t (qOp : O.Op → Bool) {Γ t u} (a : Expr O Γ (.opt t)) (b : Expr O Γ u) (c : Expr O (t :: Γ) u) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) (hc : QFreeFn qOp c = true) : QFreeFn qOp (.caseOpt a b c) = true := exprQFree_and3_true ha hb hc
private theorem qf_caseSum_t (qOp : O.Op → Bool) {Γ t₁ t₂ u} (a : Expr O Γ (.sum t₁ t₂)) (b : Expr O (t₁ :: Γ) u) (c : Expr O (t₂ :: Γ) u) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) (hc : QFreeFn qOp c = true) : QFreeFn qOp (.caseSum a b c) = true := exprQFree_and3_true ha hb hc
private theorem qf_tset_t (qOp : O.Op → Bool) {Γ t} (a : Expr O Γ (.tbl t)) (b : Expr O Γ .nat) (c : Expr O Γ t) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) (hc : QFreeFn qOp c = true) : QFreeFn qOp (.tset a b c) = true := exprQFree_and3_true ha hb hc
private theorem qf_foldrB_t (qOp : O.Op → Bool) {Γ t u} (k : Nat) (a : Expr O Γ (.list t)) (b : Expr O Γ u) (c : Expr O (t :: u :: Γ) u) (ha : QFreeFn qOp a = true) (hb : QFreeFn qOp b = true) (hc : QFreeFn qOp c = true) : QFreeFn qOp (.foldrB k a b c) = true := exprQFree_and3_true ha hb hc

end FastAstLemmas

private def flatVarOpQSpec {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (qW : I.Tag → Nat) : AstCostSpec S O I where
  cVar := 1; cOp := opW; cQuery := qW

private theorem varOpQSpec_eq_flat {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} (I : Iface S T)
    (opW : O.Op → Nat) (qW : I.Tag → Nat) : varOpQSpec I opW qW = flatVarOpQSpec I opW qW := by
  have h1 : (fun o => 0 + opW o + 0) = opW := funext fun _ => by omega
  have h2 : (fun g => 0 + 0 + qW g) = qW := funext fun _ => by omega
  unfold varOpQSpec addSpec zipSpec varCountSpec opWSpec qWeightSpec flatVarOpQSpec
  dsimp only []; rw [h1, h2]

section FastAstMeta

open Lean Meta Elab Tactic
open Computational.Proofs.WordRAM.Compile.Auto.AstTactic (AstM MetricKind canHoist combineMax2
  decKnownBool? evalNat? exprCtorMeta? hoistProof initAstState isRawExprCtor mkAppQF mkAppQFLe
  mkExprLeOfCompLe mkLeRefl mkQFreeProp natLit? normForOmega parseMetricApp unfoldHeadOne?
  whnfNatLit? withBranchArity withLatestCtx)

private meta def wrapHoistedLet (hoisted : Array (FVarId × Name × Lean.Expr × Lean.Expr)) (body : Lean.Expr) : Lean.Expr :=
  if hoisted.isEmpty then body
  else Id.run do
    let allFVars := hoisted.map fun (fvId, _, _, _) => mkFVar fvId
    let mut acc := body.abstract allFVars
    let n := hoisted.size
    for idx in [:n] do
      let k := n - 1 - idx; let (_, nm, prop, prf) := hoisted[k]!
      acc := Lean.Expr.letE nm prop (prf.abstractRange k allFVars) acc true
    return acc

private meta def mkNleProp (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Nat.le) a b
private meta def mkNleBle (a b : Nat) : Lean.Expr :=
  mkApp3 (mkConst ``nat_nle_of_ble) (mkRawNatLit a) (mkRawNatLit b)
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
private meta def mkNAdd (a b : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Nat.add) a b

private meta def combineNAdd2 (e1 e2 : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? e1, natLit? e2 with
  | some n1, some n2 => let s := mkRawNatLit (n1 + n2); return (s, mkLeRefl s)
  | some 0, none => return (e2, mkApp (mkConst ``nat_nle_zero_add) e2)
  | none, some 0 => return (e1, mkApp (mkConst ``nat_nle_add_zero) e1)
  | _, _ => let s := mkNAdd e1 e2; return (s, mkLeRefl s)

private meta def combineNAdd3 (c a b : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? c, natLit? a, natLit? b with
  | some nc, some na, some nb => let s := mkRawNatLit (nc + na + nb); return (s, mkLeRefl s)
  | _, _, _ =>
      let (ab, hab) ← combineNAdd2 c a; let (res, hres) ← combineNAdd2 ab b
      return (res, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (mkNAdd c a) b, mkNAdd ab b, res,
        mkAppN (mkConst ``nat_nle_add_right) #[mkNAdd c a, ab, hab, b], hres])

private meta def combineNAdd4 (c a b d : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  match natLit? c, natLit? a, natLit? b, natLit? d with
  | some nc, some na, some nb, some nd => let s := mkRawNatLit (nc + na + nb + nd); return (s, mkLeRefl s)
  | _, _, _, _ =>
      let (cab, hcab) ← combineNAdd3 c a b; let (res, hres) ← combineNAdd2 cab d
      return (res, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (mkNAdd (mkNAdd c a) b) d, mkNAdd cab d, res,
        mkAppN (mkConst ``nat_nle_add_right) #[mkNAdd (mkNAdd c a) b, cab, hcab, d], hres])

private meta def evalSpecFieldFast (sp : Lean.Expr) (projName : Name) (extraArg? : Option Lean.Expr := none) :
    AstM (Lean.Expr × Lean.Expr) := do
  let base ← mkAppM projName #[sp]
  let cExpr := match extraArg? with | some a => mkApp base a | none => base
  if let some hit := (← get).costMemo.get? cExpr then return hit
  if let some hit := (← get).localBounds.get? cExpr then
    modify fun s => { s with costMemo := s.costMemo.insert cExpr hit }; return hit
  let mkLit (n : Nat) : AstM (Lean.Expr × Lean.Expr) := do
    let l := mkRawNatLit n
    if (projName == ``AstCostSpec.cOp || projName == ``AstCostSpec.cNat ||
        projName == ``AstCostSpec.cSample || projName == ``AstCostSpec.cQuery) && (← canHoist cExpr) then
      let fv ← hoistProof (mkNleProp cExpr l) (mkLeRefl l)
      return (l, fv)
    return (l, mkLeRefl l)
  let res ← do
    if let some n ← evalNat? cExpr then mkLit n
    else
      let w ← withTransparency .default (whnf cExpr)
      if let some n := natLit? w then mkLit n
      else if let some hit := (← get).localBounds.get? w then pure hit
      else
        try
          let (r, _) ← dsimp w (← Simp.mkContext)
          if let some n := natLit? r then mkLit n
          else if let some hit := (← get).localBounds.get? r then pure hit
          else pure (r, mkLeRefl r)
        catch _ => pure (w, mkLeRefl w)
  modify fun s => { s with costMemo := s.costMemo.insert cExpr res }
  return res

private meta def exprMCtorLem? : Name → Option Name
  | ``ReductionDsl.Expr.op => some ``astExprM_op_nle | ``ReductionDsl.Expr.not => some ``astExprM_not_nle
  | ``ReductionDsl.Expr.fst => some ``astExprM_fst_nle | ``ReductionDsl.Expr.snd => some ``astExprM_snd_nle
  | ``ReductionDsl.Expr.inl => some ``astExprM_inl_nle | ``ReductionDsl.Expr.inr => some ``astExprM_inr_nle
  | ``ReductionDsl.Expr.some => some ``astExprM_some_nle | ``ReductionDsl.Expr.len => some ``astExprM_len_nle
  | ``ReductionDsl.Expr.tconst => some ``astExprM_tconst_nle | ``ReductionDsl.Expr.mulK => some ``astExprM_mulK_nle
  | ``ReductionDsl.Expr.divK => some ``astExprM_divK_nle | ``ReductionDsl.Expr.modK => some ``astExprM_modK_nle
  | ``ReductionDsl.Expr.add => some ``astExprM_add_nle | ``ReductionDsl.Expr.sub => some ``astExprM_sub_nle
  | ``ReductionDsl.Expr.lt => some ``astExprM_lt_nle | ``ReductionDsl.Expr.eqN => some ``astExprM_eqN_nle
  | ``ReductionDsl.Expr.and => some ``astExprM_and_nle | ``ReductionDsl.Expr.pair => some ``astExprM_pair_nle
  | ``ReductionDsl.Expr.cons => some ``astExprM_cons_nle | ``ReductionDsl.Expr.take => some ``astExprM_take_nle
  | ``ReductionDsl.Expr.tget => some ``astExprM_tget_nle | ``ReductionDsl.Expr.letE => some ``astExprM_letE_nle
  | ``ReductionDsl.Expr.appendL => some ``astExprM_appendL_nle | ``ReductionDsl.Expr.findB => some ``astExprM_findB_nle
  | ``ReductionDsl.Expr.anyB => some ``astExprM_anyB_nle | ``ReductionDsl.Expr.mapB => some ``astExprM_mapB_nle
  | ``ReductionDsl.Expr.ite => some ``astExprM_ite_nle | ``ReductionDsl.Expr.caseOpt => some ``astExprM_caseOpt_nle
  | ``ReductionDsl.Expr.caseSum => some ``astExprM_caseSum_nle | ``ReductionDsl.Expr.tset => some ``astExprM_tset_nle
  | ``ReductionDsl.Expr.foldrB => some ``astExprM_foldrB_nle | _ => none

private meta def qfCtorLem? : Name → Option (Name × Nat)
  | ``ReductionDsl.Expr.var => some (``qf_var_t, 0) | ``ReductionDsl.Expr.unit => some (``qf_unit_t, 0)
  | ``ReductionDsl.Expr.bool => some (``qf_bool_t, 0) | ``ReductionDsl.Expr.nat => some (``qf_nat_t, 0)
  | ``ReductionDsl.Expr.none => some (``qf_none_t, 0) | ``ReductionDsl.Expr.nil => some (``qf_nil_t, 0)
  | ``ReductionDsl.Expr.not => some (``qf_not_t, 1) | ``ReductionDsl.Expr.fst => some (``qf_fst_t, 1)
  | ``ReductionDsl.Expr.snd => some (``qf_snd_t, 1) | ``ReductionDsl.Expr.inl => some (``qf_inl_t, 1)
  | ``ReductionDsl.Expr.inr => some (``qf_inr_t, 1) | ``ReductionDsl.Expr.some => some (``qf_some_t, 1)
  | ``ReductionDsl.Expr.len => some (``qf_len_t, 1) | ``ReductionDsl.Expr.tconst => some (``qf_tconst_t, 1)
  | ``ReductionDsl.Expr.mulK => some (``qf_mulK_t, 1) | ``ReductionDsl.Expr.divK => some (``qf_divK_t, 1)
  | ``ReductionDsl.Expr.modK => some (``qf_modK_t, 1)
  | ``ReductionDsl.Expr.add => some (``qf_add_t, 2) | ``ReductionDsl.Expr.sub => some (``qf_sub_t, 2)
  | ``ReductionDsl.Expr.lt => some (``qf_lt_t, 2) | ``ReductionDsl.Expr.eqN => some (``qf_eqN_t, 2)
  | ``ReductionDsl.Expr.and => some (``qf_and_t, 2) | ``ReductionDsl.Expr.pair => some (``qf_pair_t, 2)
  | ``ReductionDsl.Expr.cons => some (``qf_cons_t, 2) | ``ReductionDsl.Expr.take => some (``qf_take_t, 2)
  | ``ReductionDsl.Expr.tget => some (``qf_tget_t, 2) | ``ReductionDsl.Expr.letE => some (``qf_letE_t, 2)
  | ``ReductionDsl.Expr.appendL => some (``qf_appendL_t, 2) | ``ReductionDsl.Expr.findB => some (``qf_findB_t, 2)
  | ``ReductionDsl.Expr.anyB => some (``qf_anyB_t, 2) | ``ReductionDsl.Expr.mapB => some (``qf_mapB_t, 2)
  | ``ReductionDsl.Expr.ite => some (``qf_ite_t, 3) | ``ReductionDsl.Expr.caseOpt => some (``qf_caseOpt_t, 3)
  | ``ReductionDsl.Expr.caseSum => some (``qf_caseSum_t, 3) | ``ReductionDsl.Expr.tset => some (``qf_tset_t, 3)
  | ``ReductionDsl.Expr.foldrB => some (``qf_foldrB_t, 3) | _ => none

private meta def getIndElimInfo?' (nm : Name) (args : Array Lean.Expr) :
    MetaM (Option (InductiveVal × Bool × Nat × Nat × Nat × Nat)) := do
  let sfx := nm.getString!
  if sfx != "casesOn" && sfx != "rec" then return none
  let isRec := sfx == "rec"
  let some (.inductInfo indInfo) := (← getEnv).find? nm.getPrefix | return none
  let numParams := indInfo.numParams; let numMinors := indInfo.ctors.length
  if (!isRec || !indInfo.isRec) && indInfo.numIndices == 0 && numMinors ≥ 1 &&
      args.size == numParams + 1 + numMinors + 1 then
    return some (indInfo, isRec, numParams, numMinors,
      if isRec then numParams + 1 + numMinors else numParams + 1,
      if isRec then numParams + 1 else numParams + 2)
  return none

private meta def mkIndElimProof' (fn : Lean.Expr) (nm : Name) (args : Array Lean.Expr)
    (isRec : Bool) (numParams majorIdx : Nat) (motive : Lean.Expr) (prfMinors : Array Lean.Expr) : Lean.Expr :=
  let lvls := fn.constLevels!
  let lvlsProp := if lvls.isEmpty then lvls else Level.zero :: lvls.tail!
  mkAppN (mkConst nm lvlsProp) ((args[:numParams].toArray).push motive ++
    if isRec then prfMinors.push args[majorIdx]! else #[args[majorIdx]!] ++ prfMinors)

private meta def abstractFVars' (fvs : Array (FVarId × Name × Lean.Expr)) (e : Lean.Expr) : Lean.Expr :=
  fvs.reverse.foldl (init := e) fun acc (fvId, bName, bTy) => Lean.Expr.lam bName bTy (acc.abstract #[mkFVar fvId]) .default

private meta def withBranchBinders' {α : Type} (n : Nat) (fnExpr : Lean.Expr) (f : Lean.Expr → AstM α) :
    AstM (Array (FVarId × Name × Lean.Expr) × α) := do
  let mut cur := fnExpr.consumeMData; let mut fvs : Array (FVarId × Name × Lean.Expr) := #[]
  for _ in [:n] do
    let fvId ← mkFreshFVarId
    let (bName, bTy, next) ← if cur.isLambda then
      pure (cur.bindingName!, cur.bindingDomain!, (cur.bindingBody!.instantiate1 (mkFVar fvId)).consumeMData)
    else withLatestCtx do
      let ty ← withTransparency .default (whnf (← inferType cur))
      pure (ty.bindingName!, ty.bindingDomain!, mkApp cur (mkFVar fvId))
    fvs := fvs.push (fvId, bName, bTy)
    modify fun s => { s with branchDecls := s.branchDecls.push (fvId, bName, bTy) }
    cur := next
  let res ← f cur
  modify fun s => { s with branchDecls := s.branchDecls.shrink (s.branchDecls.size - fvs.size) }
  return (fvs, res)

private meta partial def fastSynthQFree (S O qOp e : Lean.Expr) : AstM (Option Lean.Expr) := withLatestCtx do
  let e := e.consumeMData
  if let some hit := (← get).qfMemo.get? e then return hit
  if let some prf := (← get).localQF.get? e then return some prf
  let mut cur := e; let mut steps := 0; let mut res : Option Lean.Expr := none
  while steps < 64 do
    steps := steps + 1
    if cur.isLet then
      let val := cur.letValue!.consumeMData
      if cur.letType!.isAppOf ``ReductionDsl.Expr && ((← get).qfMemo.get? val).isNone then
        if let some vPrf ← fastSynthQFree S O qOp val then
          if ← canHoist val then
            let fv ← withLatestCtx (do hoistProof (← mkQFreeProp S O qOp val) vPrf)
            modify fun s => { s with qfMemo := s.qfMemo.insert val (some fv) }
      cur := (cur.letBody!.instantiate1 cur.letValue!).consumeMData; continue
    let fn := cur.getAppFn; let args := cur.getAppArgs
    match fn.constName? with
    | some ``ReductionDsl.Expr.op =>
        let (o, a) := (args[args.size - 2]!, args[args.size - 1]!)
        if (← withTransparency .default (whnf (mkApp qOp o))).isConstOf ``Bool.false then
          if let some ha ← fastSynthQFree S O qOp a then
            let ho := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
            res := some (mkAppN (mkConst ``qf_op_t) (#[S, O, qOp] ++ args[2:].toArray ++ #[ho, ha]))
        break
    | some ``ReductionDsl.Expr.renameM =>
        let (rDelta, rFn, rInner) := (args[args.size - 4]!, args[args.size - 3]!, args[args.size - 1]!)
        if let some ha ← fastSynthQFree S O qOp rInner then
          res := some (← withLatestCtx do mkAppOptM ``exprQFree_renameM_true #[some S, some O, some qOp, none, some rDelta, some rFn, none, some rInner, some ha])
        break
    | some ``ite =>
        if args.size == 5 then
          match ← decKnownBool? args[2]! with
          | some true => cur := args[3]!; continue | some false => cur := args[4]!; continue | none => pure ()
          if let some h1 ← fastSynthQFree S O qOp args[3]! then
            if let some h2 ← fastSynthQFree S O qOp args[4]! then
              res := some (← withLatestCtx do mkAppOptM ``exprQFree_ite_true #[some S, some O, some qOp, none, none, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some h1, some h2])
        break
    | some ``cond =>
        if args.size == 4 then
          let cWhnf ← withTransparency .default (whnf args[1]!)
          if cWhnf.isConstOf ``Bool.true then cur := args[2]!; continue
          if cWhnf.isConstOf ``Bool.false then cur := args[3]!; continue
          if let some h1 ← fastSynthQFree S O qOp args[2]! then
            if let some h2 ← fastSynthQFree S O qOp args[3]! then
              res := some (← withLatestCtx do mkAppOptM ``exprQFree_cond_true #[some S, some O, some qOp, none, none, some args[1]!, some args[2]!, some args[3]!, some h1, some h2])
        break
    | some nm =>
        if let some (lem, ar) := qfCtorLem? nm then
          match ar with
          | 0 => res := some (mkAppN (mkConst lem) (#[S, O, qOp] ++ args[2:].toArray))
          | 1 => if let some ha ← fastSynthQFree S O qOp args.back! then res := some (mkAppN (mkConst lem) (#[S, O, qOp] ++ args[2:].toArray ++ #[ha]))
          | 2 => if let some ha ← fastSynthQFree S O qOp args[args.size - 2]! then if let some hb ← fastSynthQFree S O qOp args.back! then res := some (mkAppN (mkConst lem) (#[S, O, qOp] ++ args[2:].toArray ++ #[ha, hb]))
          | 3 => if let some ha ← fastSynthQFree S O qOp args[args.size - 3]! then if let some hb ← fastSynthQFree S O qOp args[args.size - 2]! then if let some hc ← fastSynthQFree S O qOp args.back! then res := some (mkAppN (mkConst lem) (#[S, O, qOp] ++ args[2:].toArray ++ #[ha, hb, hc]))
          | _ => unreachable!
          break
        let sfx := nm.getString!
        if sfx == "rec" || sfx == "casesOn" then
          let curReduced ← withTransparency .default (whnfCore cur)
          if curReduced != cur then cur := curReduced; continue
          if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ← getIndElimInfo?' nm args then
            let env ← getEnv; let mut prfMinors : Array Lean.Expr := #[]; let mut allOk := true
            for i in [:numMinors] do
              let numFields := match env.find? indInfo.ctors[i]! with | some (.ctorInfo ci) => ci.numFields | _ => 0
              let (fvs, r) ← withBranchBinders' numFields args[minorStart + i]! (fastSynthQFree S O qOp)
              match r with | some h => prfMinors := prfMinors.push (abstractFVars' fvs h) | none => allOk := false; break
            if allOk then
              res := some (← withLatestCtx do
                let majorTy ← inferType args[majorIdx]!
                let motive ← withLocalDeclD `_v majorTy fun v => do mkLambdaFVars #[v] (← mkQFreeProp S O qOp (mkAppN fn (args.set! majorIdx v)))
                return mkIndElimProof' fn nm args isRec numParams majorIdx motive prfMinors)
          break
        if let some cur' ← unfoldHeadOne? cur then cur := cur' else break
    | _ => if let some cur' ← unfoldHeadOne? cur then cur := cur' else break
  if ← canHoist e then
    if let some prf := res then
      if e != cur then
        let fv ← withLatestCtx (do hoistProof (← mkQFreeProp S O qOp e) prf)
        res := some fv
    modify fun s => { s with qfMemo := s.qfMemo.insert e res }
  return res

private meta def mkDirectExpr (lvls : List Level) (lem : Name) (hdr : Array Lean.Expr) (sp : Lean.Expr) (ctorArgs natArgs prfArgs : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ #[sp] ++ ctorArgs[2:].toArray ++ natArgs ++ prfArgs)
private meta def mkDirectComp (lvls : List Level) (lem : Name) (hdr : Array Lean.Expr) (sp : Lean.Expr) (ctorArgs natArgs prfArgs : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ #[sp] ++ ctorArgs[5:].toArray ++ natArgs ++ prfArgs)
private meta def mkDirectQFComp (lvls : List Level) (lem : Name) (hdr : Array Lean.Expr) (qOp spT spM : Lean.Expr) (ctorArgs natArgs prfArgs : Array Lean.Expr) : Lean.Expr :=
  mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ #[qOp, spT, spM] ++ ctorArgs[5:].toArray ++ natArgs ++ prfArgs)

private meta def tryZeroExprSpec? (lvls : List Level) (hdr : Array Lean.Expr) (sp ast : Lean.Expr) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let spFn := sp.getAppFn; let spArgs := sp.getAppArgs
  let lem? : Option (Name × Array Lean.Expr) :=
    if spFn.isConstOf ``qWeightSpec && spArgs.size == 6 then some (``astExprM_qWeightSpec_zero, #[spArgs[5]!])
    else if spFn.isConstOf ``sqWeightSpec && spArgs.size == 7 then some (``astExprM_sqWeightSpec_zero, #[spArgs[5]!, spArgs[6]!])
    else if spFn.isConstOf ``smallCtrlSpec && spArgs.size == 5 then some (``astExprM_smallCtrlSpec_zero, #[])
    else if spFn.isConstOf ``loopCtrlSpec && spArgs.size == 5 then some (``astExprM_loopCtrlSpec_zero, #[])
    else none
  let some (lem, extra) := lem? | return none
  let astTy ← withTransparency .reducible (whnf (← inferType ast))
  unless astTy.isAppOfArity ``ReductionDsl.Expr 4 do return none
  return some (mkRawNatLit 0, mkAppN (mkConst lem lvls) (hdr[:5].toArray ++ extra ++ #[astTy.getArg! 2, astTy.getArg! 3, ast]))

private meta partial def fastSynthMetric (lvls : List Level) (k : MetricKind) (ast : Lean.Expr) :
    AstM (Lean.Expr × Lean.Expr) := withLatestCtx do
  if let .exprM hdr sp := k then
    if let some z ← tryZeroExprSpec? lvls hdr sp ast then return z
  modify fun s => { s with visitCount := s.visitCount + 1 }
  let ast := ast.consumeMData; let key := k.memoKey ast
  if let some hit := (← get).memo.get? key then return hit
  if !(← get).localBounds.isEmpty then
    if let some hit := (← get).localBounds.get? (← k.mkAppOn ast) then return hit
  if let some headNm := ast.getAppFn.constName? then
    if let some cands := (← get).localPolyBounds.get? headNm then
      let mApp ← k.mkAppOn ast
      for (hypExpr, isEq) in cands do
        let saved ← Meta.saveState
        let matched? ← do
          let (mvars, _, body) ← forallMetaTelescopeReducing (← inferType hypExpr)
          let (lhs, rhs) := if isEq then (body.getArg! 1, body.getArg! 2) else (body.getArg! 2, body.getArg! 3)
          if ← withTransparency .reducible (isDefEq lhs mApp) then
            if ← mvars.allM (·.mvarId!.isAssigned) then
              let prf0 ← instantiateMVars (mkAppN hypExpr mvars)
              let prf ← if isEq then mkAppM ``Nat.le_of_eq #[prf0] else pure prf0
              pure (some (← instantiateMVars rhs, prf))
            else pure none
          else pure none
        if let some (rhs', prf) := matched? then
          let rFn := rhs'.getAppFn; let rArgs := rhs'.getAppArgs
          let sub? : Option (MetricKind × Lean.Expr) :=
            if rArgs.size ≥ 9 then
              let h := rArgs[0:5].toArray; let sp := rArgs[5]!; let sub := rArgs.back!
              if rFn.isConstOf ``astExprM then some (.exprM h sp, sub)
              else if rFn.isConstOf ``astCompM then some (.compM h sp, sub) else none
            else none
          if let some (kSub, astSub) := sub? then
            let (bSub, prfSub) ← fastSynthMetric lvls kSub astSub
            return ← withLatestCtx do return (bSub, ← mkAppM ``Nat.le_trans #[prf, prfSub])
          return (rhs', prf)
        else saved.restore
  let letParts? : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
    if ast.isLet then some (ast.letValue!.consumeMData, ast.letType!.consumeMData, ast.letBody!.instantiate1 ast.letValue!)
    else if ast.isAppOfArity ``letFun 4 then
      let val := (ast.getArg! 2).consumeMData; some (val, (ast.getArg! 0).consumeMData, (mkApp (ast.getArg! 3) val).headBeta)
    else none
  if let some (val, valTy, body) := letParts? then
    let vArgs := valTy.getAppArgs
    let valKind? : Option MetricKind ←
      if valTy.isAppOfArity ``ReductionDsl.Expr 4 then pure (if ← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!) then some k.toExprKind else none)
      else if k.isComp && valTy.isAppOfArity ``ReductionDsl.Comp 7 then
        if (← withTransparency .reducible (isDefEq vArgs[1]! k.header[1]!)) && (← withTransparency .reducible (isDefEq vArgs[4]! k.header[4]!)) then pure (some k) else pure none
      else pure none
    if let some vk := valKind? then
      if ((← get).memo.get? (vk.memoKey val)).isNone && (← canHoist val) then
        let v0 := (← get).visitCount; let (vb, vPrf) ← fastSynthMetric lvls vk val
        if (← get).visitCount - v0 ≥ 16 then
          let fv ← withLatestCtx (do hoistProof (mkNleProp (← vk.mkAppOn val) vb) vPrf)
          modify fun s => { s with memo := s.memo.insert (vk.memoKey val) (vb, fv) }
    return ← fastSynthMetric lvls k body
  if let .exprQF hdr qOp spT spM _ := k then
    if let some hqf ← fastSynthQFree hdr[0]! hdr[1]! qOp ast then
      let v0 := (← get).visitCount; let (b, ht) ← fastSynthMetric lvls (.exprM hdr spT) ast
      let v1 := (← get).visitCount
      let prf ← withLatestCtx do
        mkAppOptM ``astExprQF_of_qFree_le #[some hdr[0]!, some hdr[1]!, some hdr[2]!, some hdr[3]!, some hdr[4]!, some qOp, some spT, some spM, none, none, some ast, some b, some hqf, some ht]
      if v1 - v0 ≥ 8 && !(← isRawExprCtor ast) && (← canHoist ast) then
        let fv ← withLatestCtx (do hoistProof (mkNleProp (← k.mkAppOn ast) b) prf)
        modify fun s => { s with memo := s.memo.insert key (b, fv) }; return (b, fv)
      return (b, prf)
  let fn := ast.getAppFn; let args := ast.getAppArgs
  if fn.isConstOf ``ReductionDsl.Expr.renameM || fn.isConstOf ``ReductionDsl.Comp.renameM then
    let (rDelta, rFn, inner) := (args[args.size - 4]!, args[args.size - 3]!, args[args.size - 1]!)
    let (b, h) ← fastSynthMetric lvls k inner
    return ← withLatestCtx do
      let pfx := k.header[:5].toArray.map some; let tail := #[none, some rDelta, some rFn, none, some inner, some b, some h]
      let prf ← match k with
        | .exprM _ sp => mkAppOptM ``astExprM_renameM_le (pfx ++ #[some sp] ++ tail)
        | .exprQF _ qOp spT spM _ => mkAppOptM ``astExprQF_renameM_le (pfx ++ #[some qOp, some spT, some spM] ++ tail)
        | .compM _ sp => mkAppOptM ``astCompM_renameM_le (pfx ++ #[some sp] ++ tail)
        | .compQF _ qOp spT spM _ => mkAppOptM ``astCompQF_renameM_le (pfx ++ #[some qOp, some spT, some spM] ++ tail)
        | _ => unreachable!
      return (b, prf)
  if fn.isConstOf ``ite && args.size == 5 then
    match ← decKnownBool? args[2]! with
    | some true => return ← fastSynthMetric lvls k args[3]! | some false => return ← fastSynthMetric lvls k args[4]! | none => pure ()
  if fn.isConstOf ``dite && args.size == 5 then
    if (← decKnownBool? args[2]!).isSome then
      if let some ast' ← unfoldDefinition? ast then
        let ast'' ← withTransparency .default (whnfCore ast')
        if ast'' != ast then return ← fastSynthMetric lvls k ast''
  if fn.isConstOf ``cond && args.size == 4 then
    let cWhnf ← withTransparency .default (whnf args[1]!)
    if cWhnf.isConstOf ``Bool.true then return ← fastSynthMetric lvls k args[2]!
    if cWhnf.isConstOf ``Bool.false then return ← fastSynthMetric lvls k args[3]!
  if fn.isConstOf ``ite || fn.isConstOf ``dite || fn.isConstOf ``cond ||
      (fn.constName?.map (fun n => n.getString! == "casesOn" || n.getString! == "rec") |>.getD false) then
    let astReduced ← withTransparency .default (whnfCore ast)
    if astReduced != ast then return ← fastSynthMetric lvls k astReduced
  let synthBranch2 (lem : Name) (tyPfx midArgs : Array Lean.Expr) (a1 a2 : Lean.Expr) (ar1 ar2 : Nat) : AstM (Lean.Expr × Lean.Expr) := do
    let (b1, h1) ← if ar1 == 0 then fastSynthMetric lvls k a1 else withBranchArity ar1 a1 (fastSynthMetric lvls k)
    let (b2, h2) ← if ar2 == 0 then fastSynthMetric lvls k a2 else withBranchArity ar2 a2 (fastSynthMetric lvls k)
    withLatestCtx do
      let astTy ← inferType ast
      let fLam ← withLocalDeclD `_x astTy fun x => do mkLambdaFVars #[x] (← k.mkAppOn x)
      let (bm, hm1, hm2) ← combineMax2 b1 b2
      return (bm, ← mkAppOptM lem ((tyPfx ++ #[astTy, fLam] ++ midArgs ++ #[a1, a2, b1, b2, bm, h1, h2, hm1, hm2]).map some))
  if fn.isConstOf ``ite && args.size == 5 then return ← synthBranch2 ``metric_ite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 0 0
  if fn.isConstOf ``dite && args.size == 5 then return ← synthBranch2 ``metric_dite_le #[] #[args[1]!, args[2]!] args[3]! args[4]! 1 1
  if fn.isConstOf ``cond && args.size == 4 then return ← synthBranch2 ``metric_cond_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Bool.casesOn && args.size == 4 then
    let mWhnf ← withTransparency .reducible (whnf args[1]!)
    if mWhnf.isConstOf ``Bool.false then return ← fastSynthMetric lvls k args[2]!
    if mWhnf.isConstOf ``Bool.true then return ← fastSynthMetric lvls k args[3]!
    return ← synthBranch2 ``metric_bool_casesOn_le #[] #[args[1]!] args[2]! args[3]! 0 0
  if fn.isConstOf ``Option.casesOn && args.size == 5 then
    let mWhnf ← withTransparency .reducible (whnf args[2]!)
    if mWhnf.isAppOf ``Option.none then return ← fastSynthMetric lvls k args[3]!
    if mWhnf.isAppOfArity ``Option.some 2 then return ← fastSynthMetric lvls k (mkApp args[4]! (mWhnf.getArg! 1)).headBeta
    return ← synthBranch2 ``metric_option_casesOn_le #[args[0]!] #[args[2]!] args[3]! args[4]! 0 1
  if fn.isConstOf ``Sum.casesOn && args.size == 6 then
    return ← synthBranch2 ``metric_sum_casesOn_le #[args[0]!, args[1]!] #[args[3]!] args[4]! args[5]! 1 1
  if let some nm := fn.constName? then
    if let some (indInfo, isRec, numParams, numMinors, majorIdx, minorStart) ← getIndElimInfo?' nm args then
      let major := args[majorIdx]!
      let majorWhnf ← withTransparency .reducible (whnf major)
      if majorWhnf != major then
        let ast' ← withTransparency .default (whnfCore (mkAppN fn (args.set! majorIdx majorWhnf)))
        if ast' != ast then return ← fastSynthMetric lvls k ast'
      let majorTy ← inferType major; let env ← getEnv
      let mut branchRes : Array (Nat × Lean.Expr × Lean.Expr) := #[]
      for i in [:numMinors] do
        let numFields := match env.find? indInfo.ctors[i]! with | some (.ctorInfo ci) => ci.numFields | _ => 0
        let (b, hLam) ← withBranchArity numFields args[minorStart + i]! (fastSynthMetric lvls k)
        branchRes := branchRes.push (numFields, b, hLam)
      return ← withLatestCtx do
        let mut bm := branchRes[0]!.2.1; let mut branchHles : Array Lean.Expr := #[mkLeRefl bm]
        for i in [1:branchRes.size] do
          let (bm', hm1, hm2) ← combineMax2 bm branchRes[i]!.2.1
          if bm' == bm then branchHles := branchHles.push hm2
          else branchHles := (← branchHles.mapM fun hPrev => mkAppM ``Nat.le_trans #[hPrev, hm1]).push hm2
          bm := bm'
        let motive ← withLocalDeclD `_v majorTy fun v => do mkLambdaFVars #[v] (mkNleProp (← k.mkAppOn (mkAppN fn (args.set! majorIdx v))) bm)
        let mut prfMinors : Array Lean.Expr := #[]
        for i in [:branchRes.size] do
          let (numFields, b, hLam) := branchRes[i]!
          let hle := match natLit? b, natLit? bm with | some nb, some nmVal => mkNleBle nb nmVal | _, _ => if b == bm then mkLeRefl b else branchHles[i]!
          let mut cur := hLam; let mut fvs : Array (FVarId × Name × Lean.Expr) := #[]
          for _ in [:numFields] do
            let fvId ← mkFreshFVarId; fvs := fvs.push (fvId, cur.bindingName!, cur.bindingDomain!); cur := cur.bindingBody!.instantiate1 (mkFVar fvId)
          let h' ← withLCtx (fvs.foldl (init := ← getLCtx) fun lc (id, n, t) => lc.mkLocalDecl id n t) (← getLocalInstances) (mkAppM ``Nat.le_trans #[cur, hle])
          prfMinors := prfMinors.push (abstractFVars' fvs h')
        return (bm, mkIndElimProof' fn nm args isRec numParams majorIdx motive prfMinors)
  let sp := k.specForNode; let hdr := k.header; let isExprQF := match k with | .exprQF _ _ _ _ _ => true | _ => false
  let evalLeaf (lem projNm : Name) (extraArg? : Option Lean.Expr := none) : AstM (Lean.Expr × Lean.Expr) := do
    let (nc, hc) ← evalSpecFieldFast sp projNm extraArg?; return (nc, mkDirectExpr lvls lem hdr sp args #[nc] #[hc])
  match fn.constName? with
  | some ``ReductionDsl.Expr.var => return ← evalLeaf ``astExprM_var_nle ``AstCostSpec.cVar
  | some ``ReductionDsl.Expr.unit => return ← evalLeaf ``astExprM_unit_nle ``AstCostSpec.cUnit
  | some ``ReductionDsl.Expr.bool => return ← evalLeaf ``astExprM_bool_nle ``AstCostSpec.cBool
  | some ``ReductionDsl.Expr.nat => return ← evalLeaf ``astExprM_nat_nle ``AstCostSpec.cNat (some args.back!)
  | some ``ReductionDsl.Expr.none => return ← evalLeaf ``astExprM_none_nle ``AstCostSpec.cNone
  | some ``ReductionDsl.Expr.nil => return ← evalLeaf ``astExprM_nil_nle ``AstCostSpec.cNil
  | some nm =>
      if let some (projNm, qfLem, extraArg?, children) := exprCtorMeta? nm args then
        let (nc, hc) ← evalSpecFieldFast sp projNm extraArg?; let ek := k.toExprKind
        let qfPre := if nm == ``ReductionDsl.Expr.inl || nm == ``ReductionDsl.Expr.inr then #[args[args.size - 3]!, args[args.size - 2]!] else #[]
        let qfAstArgs := qfPre ++ (match extraArg? with | some a => #[a] ++ children | none => children)
        let mkQF (nB : Nat) (exps : Array Lean.Expr) : MetaM Lean.Expr := do
          let .exprQF hdr qOp spT spM hTM := ek | unreachable!
          mkAppQFLe qfLem hdr qOp spT spM (← mkExprLeOfCompLe hTM) qfAstArgs nB exps
        let some lem := exprMCtorLem? nm | unreachable!
        match children.size with
        | 1 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd2 nc n1
            return (ntot, ← if isExprQF then mkQF 3 #[hc, h1, hs] else pure (mkDirectExpr lvls lem hdr sp args #[nc, n1, ntot] #[hc, h1, hs]))
        | 2 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; let (n2, h2) ← fastSynthMetric lvls ek children[1]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd3 nc n1 n2
            return (ntot, ← if isExprQF then mkQF 4 #[hc, h1, h2, hs] else pure (mkDirectExpr lvls lem hdr sp args #[nc, n1, n2, ntot] #[hc, h1, h2, hs]))
        | 3 => let (n1, h1) ← fastSynthMetric lvls ek children[0]!; let (n2, h2) ← fastSynthMetric lvls ek children[1]!; let (n3, h3) ← fastSynthMetric lvls ek children[2]!; return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd4 nc n1 n2 n3
            return (ntot, ← if isExprQF then mkQF 5 #[hc, h1, h2, h3, hs] else pure (mkDirectExpr lvls lem hdr sp args #[nc, n1, n2, n3, ntot] #[hc, h1, h2, h3, hs]))
        | _ => unreachable!
      let a (i : Nat) := args[args.size - i]!
      match nm with
      | ``ReductionDsl.Comp.ret | ``ReductionDsl.Comp.sample | ``ReductionDsl.Comp.query =>
          let (projNm, lemM, lemQF, extra?) := match nm with
            | ``ReductionDsl.Comp.ret => (``AstCostSpec.cRet, ``astCompM_ret_nle, ``astCompQF_ret_nle, none)
            | ``ReductionDsl.Comp.sample => (``AstCostSpec.cSample, ``astCompM_sample_nle, ``astCompQF_sample_nle, some (a 2))
            | _ => (``AstCostSpec.cQuery, ``astCompM_query_nle, ``astCompQF_query_nle, some (a 2))
          let (nc, hc) ← evalSpecFieldFast sp projNm extra?; let (ne, he) ← fastSynthMetric lvls k.toExprKind (a 1)
          return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd2 nc ne
            match k with
            | .compQF _ qOp spT spM _ => return (ntot, mkDirectQFComp lvls lemQF hdr qOp spT spM args #[nc, ne, ntot] #[hc, he, hs])
            | _ => return (ntot, mkDirectComp lvls lemM hdr sp args #[nc, ne, ntot] #[hc, he, hs])
      | ``ReductionDsl.Comp.bind =>
          let (nc, hc) ← evalSpecFieldFast sp ``AstCostSpec.cBind
          let (n1, h1) ← fastSynthMetric lvls k (a 2); let (n2, h2) ← fastSynthMetric lvls k (a 1)
          return ← withLatestCtx do
            let (ntot, hs) ← combineNAdd3 nc n1 n2
            match k with
            | .compQF _ qOp spT spM _ => return (ntot, mkDirectQFComp lvls ``astCompQF_bind_nle hdr qOp spT spM args #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
            | _ => return (ntot, mkDirectComp lvls ``astCompM_bind_nle hdr sp args #[nc, n1, n2, ntot] #[hc, h1, h2, hs])
      | ``ReductionDsl.Comp.ite | ``ReductionDsl.Comp.caseOpt | ``ReductionDsl.Comp.caseSum =>
          let (e, c1, c2) := (a 3, a 2, a 1)
          let (projNm, lemM, qfTrueLem, qfLem) := match nm with
            | ``ReductionDsl.Comp.ite => (``AstCostSpec.cCIte, ``astCompM_ite_nle, ``astCompQF_ite_true_le, ``astCompQF_ite_le)
            | ``ReductionDsl.Comp.caseOpt => (``AstCostSpec.cCCaseOpt, ``astCompM_caseOpt_nle, ``astCompQF_caseOpt_true_le, ``astCompQF_caseOpt_le)
            | _ => (``AstCostSpec.cCCaseSum, ``astCompM_caseSum_nle, ``astCompQF_caseSum_true_le, ``astCompQF_caseSum_le)
          let (n1, h1) ← fastSynthMetric lvls k c1; let (n2, h2) ← fastSynthMetric lvls k c2
          match k with
          | .compQF hdr qOp spT spM hTM =>
              let hqf? ← fastSynthQFree hdr[0]! hdr[1]! qOp e
              let (spUse, ekUse) := if hqf?.isSome then (spT, .exprM hdr spT) else (spM, k.toExprKind)
              let (nk, hk) ← evalSpecFieldFast spUse projNm; let (ne, he) ← fastSynthMetric lvls ekUse e
              return ← withLatestCtx do
                let (ntot, hs) ← combineNAdd4 nk ne n1 n2
                let prf ← match hqf? with
                  | some hqf => mkAppQF qfTrueLem hdr qOp spT spM #[e, c1, c2] 5 #[hqf, hk, he, h1, h2, hs]
                  | none => mkAppQFLe qfLem hdr qOp spT spM hTM #[e, c1, c2] 5 #[hk, he, h1, h2, hs]
                return (ntot, prf)
          | _ =>
              let (nk, hk) ← evalSpecFieldFast sp projNm; let (ne, he) ← fastSynthMetric lvls k.toExprKind e
              return ← withLatestCtx do
                let (ntot, hs) ← combineNAdd4 nk ne n1 n2
                return (ntot, mkDirectComp lvls lemM hdr sp args #[nk, ne, n1, n2, ntot] #[hk, he, h1, h2, hs])
      | ``ReductionDsl.Comp.iter | ``ReductionDsl.Comp.findM | ``ReductionDsl.Comp.anyM | ``ReductionDsl.Comp.mapM =>
          let (kArg, e, b) := (a 3, a 2, a 1)
          let (projNm, lemM, qfTrueLem, qfLem) := match nm with
            | ``ReductionDsl.Comp.iter => (``AstCostSpec.cIter, ``astCompM_iter_nle, ``astCompQF_iter_true_le, ``astCompQF_iter_le)
            | ``ReductionDsl.Comp.findM => (``AstCostSpec.cFindM, ``astCompM_findM_nle, ``astCompQF_findM_true_le, ``astCompQF_findM_le)
            | ``ReductionDsl.Comp.anyM => (``AstCostSpec.cAnyM, ``astCompM_anyM_nle, ``astCompQF_anyM_true_le, ``astCompQF_anyM_le)
            | _ => (``AstCostSpec.cMapM, ``astCompM_mapM_nle, ``astCompQF_mapM_true_le, ``astCompQF_mapM_le)
          let (nb, hb) ← fastSynthMetric lvls k b
          match k with
          | .compQF hdr qOp spT spM hTM =>
              let hqf? ← fastSynthQFree hdr[0]! hdr[1]! qOp e
              let (spUse, ekUse) := if hqf?.isSome then (spT, .exprM hdr spT) else (spM, k.toExprKind)
              let (nk, hk) ← evalSpecFieldFast spUse projNm (some kArg); let (ne, he) ← fastSynthMetric lvls ekUse e
              return ← withLatestCtx do
                let (ntot, hs) ← combineNAdd3 nk ne nb
                let prf ← match hqf? with
                  | some hqf => mkAppQF qfTrueLem hdr qOp spT spM #[kArg, e, b] 4 #[hqf, hk, he, hb, hs]
                  | none => mkAppQFLe qfLem hdr qOp spT spM hTM #[kArg, e, b] 4 #[hk, he, hb, hs]
                return (ntot, prf)
          | _ =>
              let (nk, hk) ← evalSpecFieldFast sp projNm (some kArg); let (ne, he) ← fastSynthMetric lvls k.toExprKind e
              return ← withLatestCtx do
                let (ntot, hs) ← combineNAdd3 nk ne nb
                return (ntot, mkDirectComp lvls lemM hdr sp args #[nk, ne, nb, ntot] #[hk, he, hb, hs])
      | ``ReductionDsl.Comp.consumeFirstM | ``ReductionDsl.Comp.foldM =>
          let isCfm := nm == ``ReductionDsl.Comp.consumeFirstM
          let (kArg, l, x2, x3) := (a 4, a 3, a 2, a 1)
          let (projNm, lemM, qfTrueLem, qfLem, e2, cArg) :=
            if isCfm then (``AstCostSpec.cConsumeFirstM, ``astCompM_consumeFirstM_nle, ``astCompQF_consumeFirstM_true_le, ``astCompQF_consumeFirstM_le, x3, x2)
            else (``AstCostSpec.cFoldM, ``astCompM_foldM_nle, ``astCompQF_foldM_true_le, ``astCompQF_foldM_le, x2, x3)
          let (nc, hc) ← fastSynthMetric lvls k cArg
          match k with
          | .compQF hdr qOp spT spM hTM =>
              let qfBoth? ← do match (← fastSynthQFree hdr[0]! hdr[1]! qOp l), (← fastSynthQFree hdr[0]! hdr[1]! qOp e2) with | some hql, some hq2 => pure (some (hql, hq2)) | _, _ => pure none
              let (spUse, ekUse) := if qfBoth?.isSome then (spT, .exprM hdr spT) else (spM, k.toExprKind)
              let (nk, hk) ← evalSpecFieldFast spUse projNm (some kArg); let (nl, hl) ← fastSynthMetric lvls ekUse l; let (ne2, he2) ← fastSynthMetric lvls ekUse e2
              return ← withLatestCtx do
                let (ntot, hs) ← if isCfm then combineNAdd4 nk nl nc ne2 else combineNAdd4 nk nl ne2 nc
                let mid := if isCfm then #[hk, hl, hc, he2, hs] else #[hk, hl, he2, hc, hs]
                let prf ← match qfBoth? with
                  | some (hql, hq2) => mkAppQF qfTrueLem hdr qOp spT spM #[kArg, l, x2, x3] 5 (#[hql, hq2] ++ mid)
                  | none => mkAppQFLe qfLem hdr qOp spT spM hTM #[kArg, l, x2, x3] 5 mid
                return (ntot, prf)
          | _ =>
              let (nk, hk) ← evalSpecFieldFast sp projNm (some kArg); let (nl, hl) ← fastSynthMetric lvls k.toExprKind l; let (ne2, he2) ← fastSynthMetric lvls k.toExprKind e2
              return ← withLatestCtx do
                let (ntot, hs) ← if isCfm then combineNAdd4 nk nl nc ne2 else combineNAdd4 nk nl ne2 nc
                let nats := if isCfm then #[nk, nl, nc, ne2, ntot] else #[nk, nl, ne2, nc, ntot]
                let mid := if isCfm then #[hk, hl, hc, he2, hs] else #[hk, hl, he2, hc, hs]
                return (ntot, mkDirectComp lvls lemM hdr sp args nats mid)
      | _ => pure ()
  | none => pure ()
  if let some ast' ← unfoldHeadOne? ast then
    let v0 := (← get).visitCount; let (b, prf) ← fastSynthMetric lvls k ast'
    if (← get).visitCount - v0 ≥ 32 && (← canHoist ast) then
      let fv ← withLatestCtx (do hoistProof (mkNleProp (← k.mkAppOn ast) b) prf)
      modify fun s => { s with memo := s.memo.insert key (b, fv) }; return (b, fv)
    return (b, prf)
  let mApp ← k.mkAppOn ast; return (mApp, mkLeRefl mApp)

private meta def findLeProofFast (spT spM : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let tgtComp ← mkAppM ``AstCostSpec.CompLe #[spT, spM]; let tgtExpr ← mkAppM ``AstCostSpec.ExprLe #[spT, spM]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isDefEq ty tgtComp) || (← isDefEq ty tgtExpr) then return some d.toExpr
  let spT' ← withTransparency .reducible (whnf spT); let spM' ← withTransparency .reducible (whnf spM)
  if spT'.isAppOf ``tightLenSpec && spM'.isAppOf ``macroLenSpec then
    let (aT, aM) := (spT'.getAppArgs, spM'.getAppArgs)
    if aT.size == 8 && aM.size == 8 then
      let hopTy ← withLocalDeclD `_o (mkApp2 (mkConst ``Ops.Op) aT[0]! aT[1]!) fun o => do
        mkForallFVars #[o] (← mkAppM ``LE.le #[mkApp aT[5]! o, mkApp aM[5]! o])
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let saved ← saveState
        if ← isDefEq (← instantiateMVars d.type) hopTy then
          let cand := mkAppN (mkConst ``Computational.Proofs.WordRAM.Compile.Auto.AstMetric.tightLenSpec_compLe_macroLenSpec spT'.getAppFn.constLevels!)
            #[aT[0]!, aT[1]!, aT[2]!, aT[3]!, aT[4]!, aT[5]!, aM[5]!, aT[6]!, aM[6]!, aT[7]!, aM[7]!, d.toExpr]
          if ← isDefEq (← inferType cand) tgtComp then return some cand
        restoreState saved
  return none

private meta partial def fastSynthLhs (lhs : Lean.Expr) (hTMOpt : Option Lean.Expr) : AstM (Lean.Expr × Lean.Expr) := withLatestCtx do
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``HAdd.hAdd 6 then
    let (na, ha) ← fastSynthLhs (lhs.getArg! 4) hTMOpt; let (nb, hb) ← fastSynthLhs (lhs.getArg! 5) hTMOpt
    return ← withLatestCtx do
      let (ntot, hs) ← combineNAdd2 na nb
      return (ntot, mkAppN (mkConst ``nat_nle_trans) #[mkNAdd (lhs.getArg! 4) (lhs.getArg! 5), mkNAdd na nb, ntot,
        mkAppN (mkConst ``nat_nle_add) #[lhs.getArg! 4, na, lhs.getArg! 5, nb, ha, hb], hs])
  if lhs.isAppOfArity ``HMul.hMul 6 then
    let (kExpr, a) := (lhs.getArg! 4, lhs.getArg! 5); let (na, ha) ← fastSynthLhs a hTMOpt
    return ← withLatestCtx do
      let prf0 ← mkAppM ``Nat.mul_le_mul_left #[kExpr, ha]
      match (← whnfNatLit? kExpr), natLit? na with
      | some kv, some nv => let lit := mkRawNatLit (kv * nv); return (lit, ← mkAppM ``Nat.le_trans #[prf0, mkLeRefl lit])
      | _, _ => return (← mkAppM ``HMul.hMul #[kExpr, na], prf0)
  let hOpt ← match hTMOpt with
    | some h => pure (some h)
    | none =>
        let fn := lhs.getAppFn; let args := lhs.getAppArgs
        if args.size ≥ 11 && (fn.isConstOf ``astExprQF || fn.isConstOf ``astCompQF) then findLeProofFast args[6]! args[7]! else pure none
  if let some (mk, ast) ← parseMetricApp lhs hOpt then return ← fastSynthMetric lhs.getAppFn.constLevels! mk ast
  if let some n ← whnfNatLit? lhs then let lit := mkRawNatLit n; return (lit, mkLeRefl lit)
  return (lhs, mkLeRefl lhs)

private meta partial def runFastAst (hTMOpt : Option Lean.Expr) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ty0 := (← instantiateMVars (← g.getType)).consumeMData
    let ty ← if ty0.isAppOfArity ``LE.le 4 || ty0.isAppOfArity ``Eq 3 then pure ty0 else pure (← whnfR ty0).consumeMData
    if ty.isAppOfArity ``Eq 3 then
      if let some 0 ← whnfNatLit? (ty.getArg! 2) then
        let [g'] ← g.apply (mkConst ``Nat.eq_zero_of_le_zero) | throwError "fast_ast: eq_zero failed"
        setGoals [g']; runFastAst hTMOpt; return
    let (lhs, rhs) := (ty.getArg! 2, ty.getArg! 3)
    let ((b, prf), st) ← (fastSynthLhs lhs hTMOpt).run (← initAstState g)
    let closed ← withLCtx st.hoistLCtx (← getLocalInstances) do
      match (← whnfNatLit? b), (← whnfNatLit? rhs) with
      | some nb, some nr =>
          if nb ≤ nr then
            g.assign (wrapHoistedLet st.hoisted (mkAppN (mkConst ``nat_nle_trans) #[lhs, b, rhs, prf, mkNleBle nb nr]))
            return true
          throwError "fast_ast: bound {nb} > {nr}"
      | _, _ => return false
    if closed then setGoals []; return
    let bNorm ← normForOmega b
    let m ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[bNorm, rhs])
    g.assign (wrapHoistedLet st.hoisted (← withLCtx st.hoistLCtx (← getLocalInstances) (mkAppM ``Nat.le_trans #[prf, m])))
    setGoals [m.mvarId!]; evalTactic (← `(tactic| omega))

end FastAstMeta
end FastAst

local macro "fast_ast" : tactic => `(tactic| run_tac runFastAst none)

/-! ## §1. Polymorphic Zero-HB Sub-Lemmas & `MultiFsSrcBoundsSharp` Generator -/

section PolyMultiFs

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "PO" =>
  CryptoGames.PRFPRNG.prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE

local notation "PI" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E
    sampKR sampKC sampCCoins sampI sampK

local notation "PolyDFRed" =>
  CostedReduction PO PI
    (CryptoGames.SM.specDF (CryptoGames.SM.Construction.PartyState Γ T RSt SS RS) M CCoins
      (Header T × E))
    (CryptoGames.PRFPRNG.prngSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E)
    Ty.unit Ty.unit Ty.bool Ty.bool

set_option maxRecDepth 4096 in
private theorem fsMulti_deliver_qf (L B Δcka maxSkip : ℕ) (mo moCfg : CryptoGames.SM.Construction.Mode)
    (la : Bool) ⦃t1 t2 u Γ'⦄ :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverEC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L maxSkip
        (CryptoGames.SM.Engine.modeCfgEC PO moCfg)
        (Γ' := _ :: t1 :: t2 :: .prod _ u :: Γ') (.fst .v3) .v0) ≤ 90000 := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; fast_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_inject_qf (L B Δcka qep : ℕ) (mo moCfg : CryptoGames.SM.Construction.Mode)
    (la : Bool) ⦃t1 u Γ'⦄ :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.injectEC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep
        (CryptoGames.SM.Engine.modeCfgEC PO moCfg)
        (Γ' := _ :: t1 :: .prod _ u :: Γ') (.fst .v2) .v0) ≤ 94000 := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; fast_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_deliverForge_qf (L B Δcka qep : ℕ) (mo moCfg : CryptoGames.SM.Construction.Mode)
    (la : Bool) ⦃u Γ'⦄ :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverForgeEC
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep
        (CryptoGames.SM.Engine.modeCfgEC PO moCfg)
        (Γ' := _ :: .prod _ u :: Γ') (.fst .v1) .v0) ≤ 100000 := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; fast_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_injectGen_qf (b1 : Bool) (L B Δcka qep tStar : ℕ)
    (mo moCfg : CryptoGames.SM.Construction.Mode) (la : Bool) ⦃t1 u Γ'⦄ :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.injectECGen b1
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep tStar
        (CryptoGames.SM.Engine.modeCfgEC PO moCfg)
        (Γ' := _ :: t1 :: .prod _ u :: Γ') (.fst .v2) .v0) ≤ 96000 := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; fast_ast

set_option maxRecDepth 4096 in
private theorem fsMulti_deliverForgeGen_qf (b1 : Bool) (L B Δcka qep tStar : ℕ)
    (mo moCfg : CryptoGames.SM.Construction.Mode) (la : Bool) ⦃u Γ'⦄ :
    let spT := tightLenSpec (O := PO) PI ckaTOpL (fun _ => 210 + 6) (fun _ => 115 + 6)
    let spM := macroLenSpec (O := PO) PI (fun o => ckaOpL o + 6) (fun _ => 210 + 6) (fun _ => 115 + 6)
    astCompQF (fun o => !ckaQOp o) spT spM
      (CryptoGames.SM.Engine.deliverForgeECGen b1
        (CryptoGames.SM.Construction.hooksFSMultiC L B Δcka mo false la) L (2 + Δcka) qep tStar
        (CryptoGames.SM.Engine.modeCfgEC PO moCfg)
        (Γ' := _ :: .prod _ u :: Γ') (.fst .v1) .v0) ≤ 102000 := by
  intro spT spM; have _ := ckaTOpL_le_ckaOpL6; fast_ast

/-- Emit 9 polymorphic per-metric `fast_ast` lemmas. -/
local macro "mk_df_multi_poly" nm:ident params:bracketedBinder* " => "
    prog:term "," lIf:num "," lH:num "," w:num "," ql:num "," qw:num "," v:num ","
    sc:num "," sq:num "," lc:num : command => do
  let nQfIf := Lean.mkIdent (nm.getId.appendAfter "_qfIf")
  let nQfH := Lean.mkIdent (nm.getId.appendAfter "_qfH")
  let nOp := Lean.mkIdent (nm.getId.appendAfter "_opW")
  let nQl := Lean.mkIdent (nm.getId.appendAfter "_qLen")
  let nQw := Lean.mkIdent (nm.getId.appendAfter "_qOpW")
  let nVr := Lean.mkIdent (nm.getId.appendAfter "_varC")
  let nSc := Lean.mkIdent (nm.getId.appendAfter "_sc")
  let nSq := Lean.mkIdent (nm.getId.appendAfter "_sq")
  let nLc := Lean.mkIdent (nm.getId.appendAfter "_lc")
  let c1a ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQfIf $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115) R₀.init +
          qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
            R₀.finish ≤ $lIf := by
      intro R₀; simp only [qfCompLen_eq_ast]; have _ := ckaTOpL_le_ckaOpL6; fast_ast)
  let c1b ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQfH $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        qfCompLen ckaQOp ckaTOpL ckaOpL (fun _ : CKASamp => 210) (fun _ : FSHdrTag => 115)
          R₀.handle ≤ $lH := by
      intro R₀
      have hDel := fsMulti_deliver_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      have hInj := fsMulti_inject_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      have hDf := fsMulti_deliverForge_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      have hInjG := fsMulti_injectGen_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      have hDfG := fsMulti_deliverForgeGen_qf (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK)
      dsimp only at hDel hInj hDf hInjG hDfG
      simp only [qfCompLen_eq_ast]; have _ := ckaTOpL_le_ckaOpL6; fast_ast)
  let c2 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nOp $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compOpW ckaOpW R₀.init + compOpW ckaOpW R₀.handle + compOpW ckaOpW R₀.finish ≤ $w := by
      intro R₀; simp only [compOpW_eq_ast]; fast_ast)
  let c3 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQl $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compQWeight routerQLenCapSharpVal R₀.init + compQWeight routerQLenCapSharpVal R₀.handle +
          compQWeight routerQLenCapSharpVal R₀.finish ≤ $ql := by
      intro R₀; simp only [compQWeight_eq_ast]; fast_ast)
  let c4 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nQw $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compQWeight routerQOpWCap R₀.init + compQWeight routerQOpWCap R₀.handle +
          compQWeight routerQOpWCap R₀.finish ≤ $qw := by
      intro R₀; simp only [compQWeight_eq_ast]; fast_ast)
  let c5 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nVr $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        (compVarCount R₀.init + compOpW ckaVarC R₀.init +
            compQWeight (fun _ : FSHdrTag => 1) R₀.init) +
          (compVarCount R₀.handle + compOpW ckaVarC R₀.handle +
            compQWeight (fun _ : FSHdrTag => 1) R₀.handle) +
          (compVarCount R₀.finish + compOpW ckaVarC R₀.finish +
            compQWeight (fun _ : FSHdrTag => 1) R₀.finish) ≤ $v := by
      intro R₀; simp only [compVarOpQ_eq_ast, varOpQSpec_eq_flat]; fast_ast)
  let c6 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nSc $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        2 * compSmallCtrlNodes R₀.init + compSmallCtrlNodes R₀.handle +
          compSmallCtrlNodes R₀.finish ≤ $sc := by
      intro R₀; simp only [compSmallCtrlNodes_eq_ast]; fast_ast)
  let c7 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nSq $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        2 * compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.init +
          compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.handle +
          compSQWeight (fun _ : CKASamp => 1) (fun _ : FSHdrTag => 1) R₀.finish ≤ $sq := by
      intro R₀; simp only [compSQWeight_eq_ast]; fast_ast)
  let c8 ← `(command|
    set_option maxRecDepth 4096 in
    private theorem $nLc $params:bracketedBinder* :
        let R₀ : PolyDFRed := $prog
        compLoopCtrlNodes R₀.init + compLoopCtrlNodes R₀.handle +
          compLoopCtrlNodes R₀.finish ≤ $lc := by
      intro R₀; simp only [compLoopCtrlNodes_eq_ast]; fast_ast)
  return ⟨Lean.mkNullNode #[c1a.raw, c1b.raw, c2.raw, c3.raw, c4.raw, c5.raw, c6.raw, c7.raw, c8.raw]⟩

mk_df_multi_poly redFSAuthDFPaperMultiProg_multiFsSharp_poly
    (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t,
    51100, 598900, 325000, 1215000, 4680000, 8400, 660, 50, 1

mk_df_multi_poly redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp_poly
    (L B Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) =>
    Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      L B Δcka qep maxSkip l tStar authH la,
    51100, 613900, 325000, 1215000, 4680000, 8700, 660, 50, 1

mk_df_multi_poly redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip true la tL par,
    57000, 372000, 253800, 1012000, 3720000, 5680, 500, 33, 1

mk_df_multi_poly redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip false la tL par,
    57000, 452000, 253800, 1012000, 3720000, 6230, 540, 36, 1

end PolyMultiFs

/-! ## §2. Exported `MultiFsSrcBoundsSharp` Instantiations -/

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [SampleableType Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

private theorem add3_le_of_if_h {a b c m n k : Nat} (h1 : a + c ≤ m) (h2 : b ≤ n) (h3 : m + n ≤ k) :
    a + b + c ≤ k := by omega

local macro "mk_df_multi_inst" nm:ident poly:ident params:bracketedBinder* " | " args:ident* " => "
    prog:term "," b0:term "," lSum:num "," w:num "," ql:num "," qw:num "," v:num ","
    sc:num "," sq:num "," lc:num : command => do
  let nQfIf := Lean.mkIdent (poly.getId.appendAfter "_qfIf")
  let nQfH := Lean.mkIdent (poly.getId.appendAfter "_qfH")
  let nOp := Lean.mkIdent (poly.getId.appendAfter "_opW")
  let nQl := Lean.mkIdent (poly.getId.appendAfter "_qLen")
  let nQw := Lean.mkIdent (poly.getId.appendAfter "_qOpW")
  let nVr := Lean.mkIdent (poly.getId.appendAfter "_varC")
  let nSc := Lean.mkIdent (poly.getId.appendAfter "_sc")
  let nSq := Lean.mkIdent (poly.getId.appendAfter "_sq")
  let nLc := Lean.mkIdent (poly.getId.appendAfter "_lc")
  `(command|
    theorem $nm $params:bracketedBinder* :
        MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
          (encT := encT) (lam := lam) $b0 $lSum $w $ql $qw $v $sc $sq $lc ($prog) :=
      ⟨add3_le_of_if_h ($nQfIf $args*) ($nQfH $args*) (by omega),
        $nOp $args*, $nQl $args*, $nQw $args*, $nVr $args*, $nSc $args*, $nSq $args*, $nLc $args*⟩)

mk_df_multi_inst redFSAuthDFPaperMultiProg_multiFsSharp redFSAuthDFPaperMultiProg_multiFsSharp_poly
    (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) |
    L B Δcka qep maxSkip la tL t =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t,
    B, 650000, 325000, 1215000, 4680000, 8400, 660, 50, 1

mk_df_multi_inst redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp redFSAuthDFShiftedPaperMultiGenProg_multiFsSharp_poly
    (L B Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) |
    L B Δcka qep maxSkip l tStar authH la =>
    Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2.redFSAuthDFShiftedPaperMultiGenProg
      L B Δcka qep maxSkip l tStar authH la,
    B, 665000, 325000, 1215000, 4680000, 8700, 660, 50, 1

mk_df_multi_inst redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) |
    L B Δcka Δbucket qep maxSkip la tL par =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip true la tL par,
    B, 429000, 253800, 1012000, 3720000, 5680, 500, 33, 1

mk_df_multi_inst redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp_poly
    (L B Δcka Δbucket qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (par : Bool) |
    L B Δcka Δbucket qep maxSkip la tL par =>
    CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProgGen
      L B Δcka Δbucket qep maxSkip false la tL par,
    B, 509000, 253800, 1012000, 3720000, 6230, 540, 36, 1

/-- Concrete `MultiFsSrcBoundsSharp` for the coin-branched `B_fs_u` shallow program. -/
theorem redFSAuthDFPaperMultiBucketCoin_multiFsSharp [Zero Pt] (L B Δcka Δbucket qep maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (par : Bool) :
    MultiFsSrcBoundsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
      (lam := lam) B 938900 507600 2024000 7440000 11930 1060 71 2
      (Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs.ckaCoinBranchDFRed
        ℓ Pt C Dh encPt encT defaultIdOf lam B
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip true la tL par)
        (CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep
          maxSkip false la tL par)) :=
  ckaCoinBranchDFRed_multiFsSharp (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) B _ _
    (redFSAuthDFPaperMultiBucketModeProgGen_true_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)
    (redFSAuthDFPaperMultiBucketModeProgGen_false_multiFsSharp L B Δcka Δbucket qep maxSkip la tL par)

end Computational.Proofs.WordRAM.Session.DynSpkRegimeEngineDF
