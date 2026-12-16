/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqMFNodesAuth2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscPqTight
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Tight `256 * descBits ≤ 2 ^ 38` Bounds for Canonicalized Macro-Free `Auth` Transducers (`PqMFTightAuth`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMFTightAuth

open OracleSpec
open CodeSize (compLitW compNodes exprNodes wideSum)
open CodeSizeCompile (GenW)
open CodeSizeCompile.ExtL (anyB findB foldrB mapB op)
open CodeSizeDepth (compOpW exprOpW)
open CodeSizeReq (compReq_le_nodes)
open CompCompile (ExtCodeC compLen compReq compileComp)
open CompGen (codePrim)
open CompileRed (PhaseCode RedCode compilePhase)
open CompileRed2 (RedCode2)
open CompileSim (compileRedB)
open CompileSim2 (compileRed2B)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy exprRename mapComp tlAuthPrim
  tlPrfHmac tlPrfMk)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (authQueryAtomicTy
  dispatchAuthQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (aeadCpa1KeyKindProgH
  cpaKindHandlePostC cpaKindHandlePreC cpaRecvArmC liftAuthPrim1 liftPrfHmac1 liftPrfMk1
  prfCk1KeyKindProgH prfCkKindHandleC prfHmac1KeyKindProgH prfHmacKindHandleC prfMkKindHandleC
  prfMsgKeys1KeyKindProgH shcrAuth1KeyKindProgH shcrKindHandlePostC shcrKindHandlePreC
  shcrKindInitC shcrKindResumeC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1g2KindInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindHandleH
  a1g2KindProgH a1s2KindHandleH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapH (shadowArmC
  shadowBind2C shadowBindC shadowFstC shadowInitC)
open ExprCompile (Gen exprLen)
open Form1.KindFuel (withKindFuels withKindFuels2)
open Form1.Pqxdh.CanonComp (CanonWidths PBT canonAuthPTagQuery canonAuthPrimC canonAuthPrimR
  canonAuthPrimR2 canonAuthSigDdhC canonAuthSigDdhQuery canonPrfHmacC canonPrfHmacQuery
  canonPrfHmacR canonPrfMkC canonPrfMkQuery canonPrfMkR canonSaltE castPB fit32VarE mapQueryComp
  querySerReSamp widenAeadDom widenDmkDom widenPBE widenSigDom widenSpqrRecvDom zero32E)
open Form1.Pqxdh.Desc (compQueries compSamps isPqMFTbl0Op natFieldBits_le_386_of_lt_w192
  pqMFTbl0_covers_of_isPqMFTbl0Op redQueries1 redQueries2 redSamps1 redSamps2)
open Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim pqECNatPrfHmac pqECNatPrfMk pqECNatReSamp
  pqECNatReSamp_extRC)
open Form1.Pqxdh.Link (pqBaseSampFn)
open Form1.Pqxdh.PqCanonClampIn (clampExprSize clampExprTightLen clampExprTightLen_mono
  clampFixedE clampIn1 clampIn2 clampPhase1 clampPhase3 compNodes_clampPhase1_le
  compNodes_clampPhase3_le compQueries_clampPhase1 compQueries_clampPhase3 compSamps_clampPhase1
  compSamps_clampPhase3 renClamp1 renClamp3)
open InlineBlobEq (inlineE)
open InlineOps (InlineTbl withInlineE_opLen_none withInlineE_opLen_some)
open LoopBaseExt (loopBase)
open Native.PqAnsBridge (PqIfaceAnsBridge)
open Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer)
open PqAuthMFTable (pqAuthEMF pqAuthEMF_extR pqAuthEMF_extWOp_1954 pqAuthExtraOpB pqAuthExtraTbl
  pqAuthExtraTbl_bnd_1000 pqAuthMFTbl)
open PqMFNodesAuth1 (ckH_finish_nb ckH_handle_nb ckH_init_nb hmH_finish_nb hmH_handle_nb
  hmH_init_nb mkH_finish_nb mkH_handle_nb mkH_init_nb)
open PqMFNodesAuth2 (cpaH_chDone_nb cpaH_finish_nb cpaH_handlePost_nb cpaH_handlePre_nb
  cpaH_init_nb cpaH_resume_nb shcrAH_chDone_nb shcrAH_finish_nb shcrAH_handlePost_nb
  shcrAH_handlePre_nb shcrAH_init_nb shcrAH_resume_nb)
open PqMFNodesKeyInd (compNB compNodes_le_of_nb)
open PqMFTable (pqEMF pqEMF_extL pqMFTbl pqMFTbl0 pqMFTbl0_bnd)
open PqSampR (atomicSampCodeR_L64 pqSampR)
open ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open UnifSamp (wordCap)
open UnifSampRandAtomic (atomicSampCodeR)
open _root_.MainSecurity (natFieldBits ramProgramBits)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops PTag Sig
  TwoStageCostedReduction Ty Var pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Costed.FirstMsgPTag (aeadDec aeadEnc chainKdfNext chainKdfSeed
  deriveMsgKeys rootCreateChain spqrInitRecv spqrInitSend)
open _root_.SignalPqxdh.LegacyCosted (pqPrimIface pqSig pqxdhOps)

/-! ## 1. Tight Static Instruction-Count Counter for `(pqAuthEMF w, pqECNatReSamp …)` -/

section TightAuthLen

/-- Tight per-operator instruction overhead for `pqAuthEMF w`. -/
@[expose] def pqAuthTightOpLen (o : AtomicPureOp) : Nat :=
  if isPqMFTbl0Op o then 48 else if pqAuthExtraOpB o then 1060 else 98

private theorem pqAuthTightOpLen_ge_98 {o : AtomicPureOp} (h : isPqMFTbl0Op o = false) :
    98 ≤ pqAuthTightOpLen o := by
  unfold pqAuthTightOpLen; simp only [h, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> decide

private theorem pqAuthExtraOpB_of_some {w : Nat} {o : AtomicPureOp}
    {io : Computational.Proofs.WordRAM.Compile.InlineOps.InlineOp pqAtomicOps o}
    (h : pqAuthExtraTbl w o = some io) : pqAuthExtraOpB o = true := by
  cases o <;> first | rfl | simp [pqAuthExtraTbl, InlineTbl.orElse,
    InlineSpqrAssemble.atomicSpqrAssembleTbl, InlineSpqrPreamble.atomicSpqrPreambleTbl,
    InlineWrapPreKey.atomicWrapPreKeyTbl, InlineWireInner.atomicWireInnerTbl,
    InlineParsePreKey.atomicParsePreKeyTbl] at h

theorem pqAuthEMF_opLen_tight {w : Nat} (hw : 64 ≤ w) (o : AtomicPureOp) (la : Nat) :
    (pqAuthEMF w).opLen o la ≤ la + pqAuthTightOpLen o := by
  by_cases h0 : isPqMFTbl0Op o = true
  · have hCov := pqMFTbl0_covers_of_isPqMFTbl0Op w h0
    cases hm0 : pqMFTbl0 w o with
    | none => exact absurd hm0 hCov
    | some io =>
      have hAuth : pqAuthMFTbl w o = some io := by simp [pqAuthMFTbl, pqMFTbl, InlineTbl.orElse, hm0]
      unfold pqAuthEMF inlineE pqAuthTightOpLen; simp only [h0, ↓reduceIte]
      rw [withInlineE_opLen_some (loopBase pqAtomicOps) (pqAuthMFTbl w) hAuth]
      exact (pqMFTbl0_bnd w hw (N := w) (by omega) le_rfl).len_le o io hm0 la
  · have h0f : isPqMFTbl0Op o = false := Bool.eq_false_iff.mpr h0
    have h98 := pqAuthTightOpLen_ge_98 h0f
    cases hm : pqMFTbl w o with
    | some io =>
      have hAuth : pqAuthMFTbl w o = some io := by simp [pqAuthMFTbl, InlineTbl.orElse, hm]
      have hEq : (pqAuthEMF w).opLen o la = (pqEMF w).opLen o la := by
        unfold pqAuthEMF pqEMF inlineE
        rw [withInlineE_opLen_some _ _ hAuth, withInlineE_opLen_some _ _ hm]
      have hBase := (pqEMF_extL w hw (C := 98) le_rfl).op o la; omega
    | none =>
      have hAuthEq : pqAuthMFTbl w o = pqAuthExtraTbl w o := by simp [pqAuthMFTbl, InlineTbl.orElse, hm]
      cases hx : pqAuthExtraTbl w o with
      | some io =>
        have hex := pqAuthExtraOpB_of_some hx; rw [hx] at hAuthEq
        unfold pqAuthEMF inlineE pqAuthTightOpLen
        simp only [h0f, hex, Bool.false_eq_true, ↓reduceIte]
        rw [withInlineE_opLen_some _ _ hAuthEq]
        exact (pqAuthExtraTbl_bnd_1000 w hw (N := w) (by omega) le_rfl).len_le o io hx la
      | none =>
        rw [hx] at hAuthEq; unfold pqAuthEMF inlineE
        rw [withInlineE_opLen_none _ _ hAuthEq]; change la ≤ la + pqAuthTightOpLen o; omega

/-- Static `w`-independent upper bound on `exprLen (pqAuthEMF w) e`. -/
@[expose] def pqAuthTightExprLen : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → Nat
  | _, _, .var _ => 6
  | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none => 4
  | _, _, .add a b | _, _, .sub a b | _, _, .and a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 10
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a => pqAuthTightExprLen a + 8
  | _, _, .lt a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 11
  | _, _, .eqN a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 15
  | _, _, .ite c a b => pqAuthTightExprLen c + pqAuthTightExprLen a + pqAuthTightExprLen b + 6
  | _, _, .pair a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 18
  | _, _, .fst a | _, _, .snd a => pqAuthTightExprLen a + 9
  | _, _, .inl a | _, _, .inr a | _, _, .some a => pqAuthTightExprLen a + 16
  | _, _, .caseOpt e n s => pqAuthTightExprLen e + pqAuthTightExprLen n + pqAuthTightExprLen s + 21
  | _, _, .caseSum e l r => pqAuthTightExprLen e + pqAuthTightExprLen l + pqAuthTightExprLen r + 39
  | _, _, .letE x b => pqAuthTightExprLen x + pqAuthTightExprLen b + 6
  | _, _, .op o a => pqAuthTightExprLen a + pqAuthTightOpLen o
  | _, _, .nil => 11
  | _, _, .cons x l => pqAuthTightExprLen x + pqAuthTightExprLen l + 28
  | _, _, .len l => pqAuthTightExprLen l + 5
  | _, _, .take n l => pqAuthTightExprLen n + pqAuthTightExprLen l + 19
  | _, _, .appendL _ a b => pqAuthTightExprLen a + pqAuthTightExprLen b + 37
  | _, _, .findB _ l q | _, _, .anyB _ l q | _, _, .mapB _ l q => pqAuthTightExprLen l + pqAuthTightExprLen q + 98
  | _, _, .foldrB _ l z f => pqAuthTightExprLen l + pqAuthTightExprLen z + pqAuthTightExprLen f + 98
  | _, _, .tconst a => pqAuthTightExprLen a + 13
  | _, _, .tget m i => pqAuthTightExprLen m + pqAuthTightExprLen i + 26
  | _, _, .tset m i a => pqAuthTightExprLen m + pqAuthTightExprLen i + pqAuthTightExprLen a + 52

theorem exprLen_pqAuthEMF_le {w : Nat} (hw : 64 ≤ w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t),
      exprLen (pqAuthEMF w) e ≤ pqAuthTightExprLen e := by
  have hL := LoopBaseW.loopBase_extL pqAtomicOps (C := 98) (by decide)
  intro Γ t e
  induction e with
  | op o a ih =>
    have := pqAuthEMF_opLen_tight hw o (exprLen (pqAuthEMF w) a)
    simp only [exprLen, pqAuthTightExprLen]; omega
  | findB K l p iha ihb =>
    have := hL.findB K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) p)
    change (loopBase pqAtomicOps).findBLen K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) p) ≤
      pqAuthTightExprLen l + pqAuthTightExprLen p + 98; omega
  | anyB K l p iha ihb =>
    have := hL.anyB K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) p)
    change (loopBase pqAtomicOps).anyBLen K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) p) ≤
      pqAuthTightExprLen l + pqAuthTightExprLen p + 98; omega
  | mapB K l f iha ihb =>
    have := hL.mapB K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) f)
    change (loopBase pqAtomicOps).mapBLen K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) f) ≤
      pqAuthTightExprLen l + pqAuthTightExprLen f + 98; omega
  | foldrB K l z f iha ihb ihc =>
    have := hL.foldrB K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) z) (exprLen (pqAuthEMF w) f)
    change (loopBase pqAtomicOps).foldrBLen K (exprLen (pqAuthEMF w) l) (exprLen (pqAuthEMF w) z)
      (exprLen (pqAuthEMF w) f) ≤
      pqAuthTightExprLen l + pqAuthTightExprLen z + pqAuthTightExprLen f + 98; omega
  | _ => simp only [exprLen, pqAuthTightExprLen] at *; omega

/-- Static `w`-independent upper bound on `compLen (pqAuthEMF w) (pqECNatReSamp …) cm`. -/
@[expose] def pqAuthTightCompLen {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Comp pqAtomicOps I Γ t → Nat
  | _, _, .ret e => pqAuthTightExprLen e
  | _, _, .bind c k => pqAuthTightCompLen c + pqAuthTightCompLen k + 6
  | _, _, .ite b c d => pqAuthTightExprLen b + pqAuthTightCompLen c + pqAuthTightCompLen d + 6
  | _, _, .caseOpt e n s => pqAuthTightExprLen e + pqAuthTightCompLen n + pqAuthTightCompLen s + 21
  | _, _, .caseSum e l r => pqAuthTightExprLen e + pqAuthTightCompLen l + pqAuthTightCompLen r + 39
  | _, _, .sample _ e => pqAuthTightExprLen e + 47
  | _, _, .query _ e => pqAuthTightExprLen e + 1145
  | _, _, .iter _ e b => pqAuthTightExprLen e + pqAuthTightCompLen b + 28
  | _, _, .findM _ e b | _, _, .anyM _ e b | _, _, .mapM _ e b => pqAuthTightExprLen e + pqAuthTightCompLen b + 52
  | _, _, .consumeFirstM _ l p mk => pqAuthTightExprLen l + pqAuthTightCompLen p + pqAuthTightExprLen mk + 104
  | _, _, .foldM _ l z f => pqAuthTightExprLen l + pqAuthTightExprLen z + pqAuthTightCompLen f + 47

/-- Total `pqAuthTightCompLen` across all 3 phases of a 1-stage reduction. -/
@[expose] def pqAuthTightRed1Len {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) : Nat :=
  pqAuthTightCompLen R.init + pqAuthTightCompLen R.handle + pqAuthTightCompLen R.finish

/-- Total `pqAuthTightCompLen` across all 6 phases of a 2-stage reduction. -/
@[expose] def pqAuthTightRed2Len {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  pqAuthTightCompLen R.init + pqAuthTightCompLen R.handlePre + pqAuthTightCompLen R.chDone +
    pqAuthTightCompLen R.resume + pqAuthTightCompLen R.handlePost + pqAuthTightCompLen R.finish

private theorem pqAuthTightCompLen_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t) :
    pqAuthTightCompLen cm = AutoCompileMiscPqTight.tightCompLenOf pqAuthTightExprLen 47 1145 cm := by
  induction cm <;> simp [pqAuthTightCompLen, AutoCompileMiscPqTight.tightCompLenOf, *]

theorem compLen_pqECNatReSamp_le {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w cap : Nat} (hw : 64 ≤ w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      compLen (pqAuthEMF w) (pqECNatReSamp w (by omega) f hI Sr cap) cm ≤ pqAuthTightCompLen cm := by
  intro Γ t cm
  have hSmp := atomicSampCodeR_L64 (I := reSampI I f) (C := 47) hw le_rfl hI
  have hQry := (querySerReSamp Sr f).queryL (by omega) cap
  have h := AutoCompileMiscPqTight.compLen_asmExtCodeC_gen (pqAuthEMF w)
    (atomicSampCodeR w (by omega) hI) ((querySerReSamp Sr f).nativeQueryCode (by omega) cap)
    pqAuthTightExprLen 47 1145 0 (fun e => exprLen_pqAuthEMF_le hw e) (fun s => hSmp.1 s)
    (fun g => by have := hQry.len_le g; omega) cm
  rw [← pqAuthTightCompLen_eq] at h; dsimp only [pqECNatReSamp]; omega

end TightAuthLen

/-! ## 2. Two-Threshold `GenW N₀` Shift & Arbitrary-`PhaseCode` `descBits` Dischargers -/

section TightAuthGenWAndPhase

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [MainSecurity.BitCodec W.Domain] [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
  {B : PqIfaceAnsBridge I W}

local notation "ECN(" w "," f "," hI "," Sr "," cap ")" => pqECNatReSamp w (by omega) f hI Sr cap

theorem genW_pqECNatQuery_shift {N₀ N w cap : Nat} (hw : 0 < w) (hN₀ : 15 ≤ N₀) (hwN₀ : w ≤ N₀)
    (hNN : N₀ ≤ N) (hcap : cap ≤ N) (Sr : PqIfaceQuerySer B w) (g : I.Tag)
    {gE : Gen} {lE rE La : Nat} (hE : GenW N₀ gE lE rE La) :
    let qc := Sr.nativeQueryCode hw cap
    GenW N₀ (codePrim gE lE (qc.gQ g))
      (lE + qc.lQ g + 6) (max 3 (max (rE + 1) (qc.rQ g + 2))) (La + 5 * natFieldBits N) :=
  AutoCompileMiscPqTight.genW_pqNatQuery_shift_core hw hN₀ hwN₀ hNN hcap Sr g hE

private theorem exprOpW_le_41_tightLen {wOp : AtomicPureOp → Nat}
    (hw : ∀ o, wOp o ≤ 1954) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : exprOpW wOp e ≤ 41 * pqAuthTightExprLen e := by
  induction e with
  | op o a ih =>
    have ho := hw o
    have h48 : 48 ≤ pqAuthTightOpLen o := by unfold pqAuthTightOpLen; split_ifs <;> decide
    simp only [exprOpW, pqAuthTightExprLen, Nat.mul_add]; omega
  | _ => simp only [exprOpW, pqAuthTightExprLen, Nat.mul_add] at *; omega

theorem compOpW_le_41_tightLen {wOp : AtomicPureOp → Nat}
    (hw : ∀ o, wOp o ≤ 1954) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) : compOpW wOp cm ≤ 41 * pqAuthTightCompLen cm := by
  induction cm with
  | ret e | sample _ e | query _ e =>
    have := exprOpW_le_41_tightLen hw e; simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | bind _ _ ihc ihk => simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := exprOpW_le_41_tightLen hw b; simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    have := exprOpW_le_41_tightLen hw e; simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega
  | consumeFirstM _ l _ mk ih | foldM _ l mk _ ih =>
    have := exprOpW_le_41_tightLen hw l; have := exprOpW_le_41_tightLen hw mk
    simp only [compOpW, pqAuthTightCompLen, Nat.mul_add]; omega

theorem compOpW_1954_le_tightLen {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) : compOpW (fun _ => 1954) cm ≤ 41 * pqAuthTightCompLen cm :=
  compOpW_le_41_tightLen (fun _ => le_rfl) cm

theorem compileComp_pqECNatReSamp_genW_shift {N₀ N w cap : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps (reSampI I f) Γ t),
      GenW N₀ (compileComp w (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compLen (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compReq (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compLitW cm + compOpW (fun _ => 1954) cm +
          compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N)) :=
  AutoCompileMiscPqTight.compileComp_asmExtCodeC_atomicSmp_genW (pqAuthEMF w) (fun _ => 1954) hw
    (by omega) hN₀ hwN₀ hNN hwc (pqAuthEMF_extWOp_1954 w hw hw192 (by omega) hwN₀) f hI
    ((querySerReSamp Sr f).nativeQueryCode (by omega) cap)
    (fun g _ _ _ _ hE => genW_pqECNatQuery_shift (by omega) (by omega) hwN₀ hNN hcap
      (querySerReSamp Sr f) g hE)

structure PhaseShiftOK (N₀ cP Wpc lB rB : Nat) (pc : PhaseCode) : Prop where
  len_le : pc.pre.length + pc.suf.length ≤ cP
  wide_le : wideSum N₀ pc.pre + wideSum N₀ pc.suf ≤ Wpc
  offs_le : ∀ k ∈ pc.offs, k ≤ N₀
  req_le : pc.dst + rB ≤ N₀
  pre_body_le : pc.pre.length + lB ≤ N₀

structure RedCodeShiftOK {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (E : ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I) (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out)
    (N₀ cP Wpc : Nat) (rc : RedCode) : Prop where
  init : PhaseShiftOK N₀ cP Wpc (compLen E EC R.init) (compReq E EC R.init) rc.init
  step : PhaseShiftOK N₀ cP Wpc (compLen E EC R.handle) (compReq E EC R.handle) rc.step
  fin : PhaseShiftOK N₀ cP Wpc (compLen E EC R.finish) (compReq E EC R.finish) rc.fin

structure RedCode2ShiftOK {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (E : ExprCompile.ExtCode pqAtomicOps)
    (EC : ExtCodeC pqAtomicOps I)
    (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out)
    (N₀ cP Wpc : Nat) (rc : RedCode2) : Prop where
  init : PhaseShiftOK N₀ cP Wpc (compLen E EC R.init) (compReq E EC R.init) rc.init
  pre : PhaseShiftOK N₀ cP Wpc (compLen E EC R.handlePre) (compReq E EC R.handlePre) rc.pre
  cd : PhaseShiftOK N₀ cP Wpc (compLen E EC R.chDone) (compReq E EC R.chDone) rc.cd
  res : PhaseShiftOK N₀ cP Wpc (compLen E EC R.resume) (compReq E EC R.resume) rc.res
  post : PhaseShiftOK N₀ cP Wpc (compLen E EC R.handlePost) (compReq E EC R.handlePost) rc.post
  fin : PhaseShiftOK N₀ cP Wpc (compLen E EC R.finish) (compReq E EC R.finish) rc.fin

theorem compilePhase_pqAuth_bits_shift {N₀ N w cap cP Wpc : Nat}
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀) (hNN : N₀ ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (pc : PhaseCode) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (reSampI I f) Γ t)
    (hpc : PhaseShiftOK N₀ cP Wpc (compLen (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm)
      (compReq (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm) pc) :
    ramProgramBits (compilePhase w (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) pc cm) ≤
      12 + natFieldBits (N₀ + cP + 1) +
        (cP + compLen (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm + 1) * (44 + natFieldBits N₀) +
        Wpc + 4 * cm.size + 41 * pqAuthTightCompLen cm +
        compSamps cm * (47 * natFieldBits N) + compQueries cm * (5 * natFieldBits N) := by
  have := AutoCompileMiscPqTight.compilePhase_bits_of_genW (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) pc cm
    (by omega) hpc.len_le hpc.wide_le hpc.offs_le hpc.req_le hpc.pre_body_le
    (compileComp_pqECNatReSamp_genW_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr cm)
  have := AutoCompileMiscPqTight.compLitW_le_4_size cm
  have := compOpW_1954_le_tightLen cm; omega

theorem res1_descBits_le_pqAuthECNat_tight {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    {N₀ N w cap cP Wpc : Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀)
    (hNN : N₀ ≤ N) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : CostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut out) (rc : RedCode) (ks : List Nat)
    (hrc : RedCodeShiftOK (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) R N₀ cP Wpc rc) :
    (withKindFuels (compileRedB Bm w (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) R rc) ks).descBits ≤
      3 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        pqAuthTightRed1Len R * (85 + natFieldBits N₀) +
        4 * R.size + redSamps1 R * (47 * 386) + redQueries1 R * (5 * 386) := by
  have hnfbN := natFieldBits_le_386_of_lt_w192 hNw hw192
  have hP := fun (pc : PhaseCode) {Γ t} (cm : Comp pqAtomicOps (reSampI I f) Γ t)
      (hpc : PhaseShiftOK N₀ cP Wpc (compLen (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compReq (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm) pc) =>
    compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr pc cm hpc
  have hL := fun {Γ t} (cm : Comp pqAtomicOps (reSampI I f) Γ t) => compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr cm
  exact AutoCompileMiscPqTight.red1_descBits_of_phases (cOp := 41)
    (hP rc.init R.init hrc.init) (hP rc.step R.handle hrc.step) (hP rc.fin R.finish hrc.fin)
    (hL R.init) (hL R.handle) (hL R.finish) (Nat.mul_le_mul_left 47 hnfbN) (Nat.mul_le_mul_left 5 hnfbN)

theorem res2_descBits_le_pqAuthECNat_tight {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    {N₀ N w cap cP Wpc : Nat} (Bm : Nat)
    (hw : 64 ≤ w) (hw192 : w ≤ 192) (hN₀ : 512 ≤ N₀) (hwN₀ : w ≤ N₀)
    (hNN : N₀ ≤ N) (hNw : N < 2 ^ w) (hwc : wordCap w ≤ N) (hcap : cap ≤ N)
    (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w (by omega)) (Sr : PqIfaceQuerySer B w)
    (R : TwoStageCostedReduction pqAtomicOps (reSampI I f) G Cd rIn aIn aOut ch rIn2 out)
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (hrc : RedCode2ShiftOK (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) R N₀ cP Wpc rc) :
    (withKindFuels2 (compileRed2B Bm w (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) R rc) ksPre ksPost).descBits ≤
      6 * (12 + natFieldBits (N₀ + cP + 1) + (cP + 1) * (44 + natFieldBits N₀) + Wpc) +
        pqAuthTightRed2Len R * (85 + natFieldBits N₀) +
        4 * R.size + redSamps2 R * (47 * 386) + redQueries2 R * (5 * 386) := by
  have hnfbN := natFieldBits_le_386_of_lt_w192 hNw hw192
  have hP := fun (pc : PhaseCode) {Γ t} (cm : Comp pqAtomicOps (reSampI I f) Γ t)
      (hpc : PhaseShiftOK N₀ cP Wpc (compLen (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm)
        (compReq (pqAuthEMF w) (ECN(w, f, hI, Sr, cap)) cm) pc) =>
    compilePhase_pqAuth_bits_shift hw hw192 hN₀ hwN₀ hNN hwc hcap f hI Sr pc cm hpc
  have hL := fun {Γ t} (cm : Comp pqAtomicOps (reSampI I f) Γ t) => compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr cm
  exact AutoCompileMiscPqTight.red2_descBits_of_phases (cOp := 41)
    (hP rc.init R.init hrc.init) (hP rc.pre R.handlePre hrc.pre) (hP rc.cd R.chDone hrc.cd)
    (hP rc.res R.resume hrc.res) (hP rc.post R.handlePost hrc.post) (hP rc.fin R.finish hrc.fin)
    (hL R.init) (hL R.handlePre) (hL R.chDone) (hL R.resume) (hL R.handlePost) (hL R.finish)
    (Nat.mul_le_mul_left 47 hnfbN) (Nat.mul_le_mul_left 5 hnfbN)

theorem two_pow_22_le_of_wordCap {w N : Nat} (hw : 64 ≤ w) (hwc : wordCap w ≤ N) : 2 ^ 22 ≤ N := by
  unfold wordCap at hwc
  have : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have : (2 : Nat) ^ 22 ≤ 2 ^ 64 - 1 := by norm_num
  omega

end TightAuthGenWAndPhase

/-! ## 3. Additive `reSampC` & `canon*C` Transfer Lemmas -/

section ReSampAndCanonTransfer

@[simp] theorem pqAuthTightCompLen_reSampC {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (f : SampFn I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) : pqAuthTightCompLen (reSampC f c) = pqAuthTightCompLen c := by
  induction c <;> simp_all [reSampC, pqAuthTightCompLen] <;> rfl

@[simp] theorem compSamps_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSamps (reSampC f c) = compSamps c := by induction c <;> simp_all [reSampC, compSamps]

@[simp] theorem compQueries_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compQueries (reSampC f c) = compQueries c := by induction c <;> simp_all [reSampC, compQueries]

@[simp] theorem compNodes_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compNodes (reSampC f c) = compNodes c := by induction c <;> simp_all [reSampC, compNodes] <;> rfl

theorem compSamps_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compSamps (fQ g e) = 0) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compSamps (mapQueryComp @fQ c) = compSamps c := by
  intro Γ t c; induction c with | query g e => exact hfQ g e | _ => simp [mapQueryComp, compSamps, *]

theorem compQueries_mapQueryComp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compQueries (fQ g e) = 1) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compQueries (mapQueryComp @fQ c) = compQueries c := by
  intro Γ t c; induction c with | query g e => exact hfQ g e | _ => simp [mapQueryComp, compQueries, *]

local macro "mqc_add_proof" fn:ident "," f:ident "," h:ident : tactic => `(tactic| (
  intro Γ t c
  induction c with
  | ret _ | sample _ _ => simp [mapQueryComp, $fn:term, compQueries]
  | query g e => have := $h g e; simp only [mapQueryComp, $fn:term, compQueries, Nat.mul_one]; omega
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [mapQueryComp, $fn:term, compQueries, Nat.mul_add]
      rw [show (fun {Γ} => @$f Γ) = @$f from rfl]; omega
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      simp only [mapQueryComp, $fn:term, compQueries]
      rw [show (fun {Γ} => @$f Γ) = @$f from rfl]; omega))

theorem size_mapQueryComp_add {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {K : Nat}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      (fQ g e).size ≤ e.size + 1 + K) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      (mapQueryComp @fQ c).size ≤ c.size + K * compQueries c := by mqc_add_proof Comp.size, fQ, hfQ

theorem compNodes_mapQueryComp_add {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {K : Nat}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compNodes (fQ g e) ≤ exprNodes e + 1 + K) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      compNodes (mapQueryComp @fQ c) ≤ compNodes c + K * compQueries c := by
  mqc_add_proof compNodes, fQ, hfQ

theorem pqAuthTightCompLen_mapQueryComp_add {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {K : Nat}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      pqAuthTightCompLen (fQ g e) ≤ pqAuthTightExprLen e + 1145 + K) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t),
      pqAuthTightCompLen (mapQueryComp @fQ c) ≤ pqAuthTightCompLen c + K * compQueries c := by
  mqc_add_proof pqAuthTightCompLen, fQ, hfQ

private theorem mapQueryComp_stats5 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Ksz Kn Kl : Nat}
    (fQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag),
      Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    (hfQ : ∀ {Γ : List (Ty pqAtomicSig)} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)),
      compSamps (fQ g e) = 0 ∧ compQueries (fQ g e) = 1 ∧
      (fQ g e).size ≤ e.size + 1 + Ksz ∧ compNodes (fQ g e) ≤ exprNodes e + 1 + Kn ∧
      pqAuthTightCompLen (fQ g e) ≤ pqAuthTightExprLen e + 1145 + Kl)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    compSamps (mapQueryComp @fQ c) = compSamps c ∧ compQueries (mapQueryComp @fQ c) = compQueries c ∧
      (mapQueryComp @fQ c).size ≤ c.size + Ksz * compQueries c ∧
      compNodes (mapQueryComp @fQ c) ≤ compNodes c + Kn * compQueries c ∧
      pqAuthTightCompLen (mapQueryComp @fQ c) ≤ pqAuthTightCompLen c + Kl * compQueries c :=
  ⟨compSamps_mapQueryComp _ (fun g e => (hfQ g e).1) c,
   compQueries_mapQueryComp _ (fun g e => (hfQ g e).2.1) c,
   size_mapQueryComp_add _ (fun g e => (hfQ g e).2.2.1) c,
   compNodes_mapQueryComp_add _ (fun g e => (hfQ g e).2.2.2.1) c,
   pqAuthTightCompLen_mapQueryComp_add _ (fun g e => (hfQ g e).2.2.2.2) c⟩

/-! ### Per-query bounds on `widenPBE`, `widen*Dom`, `canonSaltE`, `canonAuthPTagQuery` -/

@[simp] private theorem exprNodes_castPB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+} (h : a = b)
    (e : Expr pqAtomicOps Γ (PBT a)) : exprNodes (castPB h e) = exprNodes e := by cases h; rfl

@[simp] private theorem pqAuthTightExprLen_castPB {Γ : List (Ty pqAtomicSig)} {a b : ℕ+}
    (h : a = b) (e : Expr pqAtomicOps Γ (PBT a)) :
    pqAuthTightExprLen (castPB h e) = pqAuthTightExprLen e := by cases h; rfl

local macro "tri_o" : tactic => `(tactic| exact ⟨by omega, by omega, by omega⟩)
local macro "ptag_o" : tactic => `(tactic| exact ⟨trivial, trivial, by omega, by omega, by omega⟩)

private theorem widenPBE_stats (k M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (PBT k)) :
    (widenPBE k M e).size ≤ e.size + 1 ∧ exprNodes (widenPBE k M e) ≤ exprNodes e + 1 ∧
      pqAuthTightExprLen (widenPBE k M e) ≤ pqAuthTightExprLen e + 98 := by
  unfold widenPBE
  split_ifs <;>
    simp only [Form1.Pqxdh.CanonComp.castPB_size, exprNodes_castPB, pqAuthTightExprLen_castPB,
      Expr.size, exprNodes, pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, pqAuthExtraOpB,
      pqAtomicOps, ReductionDsl.atomicPureOps, AtomicPureOp.opSize, Bool.false_eq_true, ↓reduceIte] <;>
    tri_o

local macro "widen_dom_tac " d:ident a:ident b:ident e:ident arg:term : tactic => `(tactic| (
  by_cases h : $a = $b
  · subst h; rw [show $d $a $a $e = $e by unfold $d; simp]; tri_o
  · obtain ⟨h1, h2, h3⟩ := widenPBE_stats $a $b $arg
    unfold $d; simp only [h, ↓reduceDIte, Expr.size, exprNodes, pqAuthTightExprLen] at h1 h2 h3 ⊢; tri_o))

private theorem widenSigDom_stats (m M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.prod (PBT m) (PBT 64)))) :
    (widenSigDom m M e).size ≤ e.size + 12 ∧ exprNodes (widenSigDom m M e) ≤ exprNodes e + 12 ∧
      pqAuthTightExprLen (widenSigDom m M e) ≤ pqAuthTightExprLen e + 220 := by
  widen_dom_tac widenSigDom m M e (.fst (.snd (.var .zero)) : Expr pqAtomicOps (_ :: Γ) (PBT m))

private theorem widenSpqrRecvDom_stats (c M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (PBT c))) :
    (widenSpqrRecvDom c M e).size ≤ e.size + 7 ∧ exprNodes (widenSpqrRecvDom c M e) ≤ exprNodes e + 7 ∧
      pqAuthTightExprLen (widenSpqrRecvDom c M e) ≤ pqAuthTightExprLen e + 170 := by
  widen_dom_tac widenSpqrRecvDom c M e (.snd (.var .zero) : Expr pqAtomicOps (_ :: Γ) (PBT c))

private theorem widenDmkDom_stats (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod (PBT 32) (.opt (PBT s)))) :
    (widenDmkDom s M e).size ≤ e.size + 11 ∧ exprNodes (widenDmkDom s M e) ≤ exprNodes e + 11 ∧
      pqAuthTightExprLen (widenDmkDom s M e) ≤ pqAuthTightExprLen e + 220 := by
  widen_dom_tac widenDmkDom s M e (.var .zero : Expr pqAtomicOps (PBT s :: _ :: Γ) (PBT s))

private theorem widenAeadDom_stats (a b A B : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.prod SignalPqxdh.Costed.msgKeysT (.prod (PBT a) (PBT b)))) :
    (widenAeadDom a b A B e).size ≤ e.size + 13 ∧ exprNodes (widenAeadDom a b A B e) ≤ exprNodes e + 13 ∧
      pqAuthTightExprLen (widenAeadDom a b A B e) ≤ pqAuthTightExprLen e + 320 := by
  by_cases h : a = A ∧ b = B
  · obtain ⟨rfl, rfl⟩ := h; rw [show widenAeadDom a b a b e = e by simp [widenAeadDom]]; tri_o
  · obtain ⟨s1, n1, l1⟩ := widenPBE_stats a A (.fst (.snd (.var .zero)) : Expr pqAtomicOps (_ :: Γ) (PBT a))
    obtain ⟨s2, n2, l2⟩ := widenPBE_stats b B (.snd (.snd (.var .zero)) : Expr pqAtomicOps (_ :: Γ) (PBT b))
    simp only [widenAeadDom, h, ↓reduceDIte, Expr.size, exprNodes, pqAuthTightExprLen] at s1 n1 l1 s2 n2 l2 ⊢
    tri_o

private theorem canonSaltE_stats (s M : ℕ+) {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Γ (.opt (PBT s))) :
    (canonSaltE s M e).size ≤ e.size + 77 ∧ exprNodes (canonSaltE s M e) ≤ exprNodes e + 13 ∧
      pqAuthTightExprLen (canonSaltE s M e) ≤ pqAuthTightExprLen e + 675 := by
  unfold canonSaltE
  obtain ⟨s1, n1, l1⟩ := widenPBE_stats 32 M (zero32E (Γ := Γ))
  obtain ⟨s2, n2, l2⟩ := widenPBE_stats 32 M (fit32VarE s (Γ := Γ))
  simp only [zero32E, fit32VarE, Expr.size, exprNodes, pqAuthTightExprLen, pqAuthTightOpLen,
    isPqMFTbl0Op, pqAuthExtraOpB, pqAtomicOps, ReductionDsl.atomicPureOps, AtomicPureOp.opSize,
    List.length_replicate, Bool.false_eq_true, ↓reduceIte] at s1 n1 l1 s2 n2 l2 ⊢; tri_o

private theorem canonAuthPTagQuery_stats {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (inj : ∀ (t : AuthPTag), Expr pqAtomicOps Γ t.dom → Comp pqAtomicOps I Γ t.cod)
    (hS : ∀ t e, compSamps (inj t e) = 0) (hQ : ∀ t e, compQueries (inj t e) = 1)
    (hSz : ∀ t e, (inj t e).size = e.size + 1)
    (hN : ∀ t e, compNodes (inj t e) = exprNodes e + 1)
    (hL : ∀ t e, pqAuthTightCompLen (inj t e) = pqAuthTightExprLen e + 1145)
    (t : AuthPTag) (e : Expr pqAtomicOps Γ t.dom) :
    compSamps (canonAuthPTagQuery W inj t e) = 0 ∧ compQueries (canonAuthPTagQuery W inj t e) = 1 ∧
      (canonAuthPTagQuery W inj t e).size ≤ e.size + 1 + 30 ∧
      compNodes (canonAuthPTagQuery W inj t e) ≤ exprNodes e + 1 + 25 ∧
      pqAuthTightCompLen (canonAuthPTagQuery W inj t e) ≤ pqAuthTightExprLen e + 1145 + 500 := by
  rcases t with t | t
  · cases t with
    | sigSign m | sigVerify m =>
      dsimp only [AuthPTag.dom, PTag.dom] at e; obtain ⟨_, _, _⟩ := widenSigDom_stats m W.sig e
      simp only [canonAuthPTagQuery, hS, hQ, hSz, hN, hL]; ptag_o
    | hkdfDerive96 m =>
      dsimp only [AuthPTag.dom, PTag.dom] at e; obtain ⟨_, _, _⟩ := widenPBE_stats m W.hkdf e
      simp only [canonAuthPTagQuery, hS, hQ, hSz, hN, hL]; ptag_o
    | _ => simp only [canonAuthPTagQuery, hS, hQ, hSz, hN, hL]; ptag_o
  · cases t with
    | rootCreateChain | chainKdfSeed | chainKdfNext =>
      simp only [canonAuthPTagQuery, hS, hQ, hSz, hN, hL]; ptag_o
    | deriveMsgKeys s =>
      dsimp only [AuthPTag.dom, SignalPqxdh.Costed.FirstMsgPTag.dom] at e
      obtain ⟨_, _, _⟩ := widenDmkDom_stats s W.dmk e
      simp only [canonAuthPTagQuery, hS, hQ, hSz, hN, hL]; ptag_o
    | spqrInitSend p c =>
      dsimp only [AuthPTag.dom, SignalPqxdh.Costed.FirstMsgPTag.dom] at e
      by_cases h : p = W.spqrP ∧ c = W.spqrC
      · obtain ⟨rfl, rfl⟩ := h
        simp only [canonAuthPTagQuery, and_self, ↓reduceDIte, hS, hQ, hSz, hN, hL]; ptag_o
      · obtain ⟨s1, n1, l1⟩ := widenPBE_stats W.spqrP p (.fst (.var .zero) : Expr pqAtomicOps (_ :: _ :: Γ) (PBT W.spqrP))
        obtain ⟨s2, n2, l2⟩ := widenPBE_stats W.spqrC c (.snd (.snd (.var .zero)) : Expr pqAtomicOps (_ :: _ :: Γ) (PBT W.spqrC))
        simp only [canonAuthPTagQuery, h, ↓reduceDIte, Comp.size, Expr.size, compSamps, compQueries,
          compNodes, exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hS, hQ, hSz, hN, hL] at s1 n1 l1 s2 n2 l2 ⊢; ptag_o
    | spqrInitRecv p c =>
      dsimp only [AuthPTag.dom, SignalPqxdh.Costed.FirstMsgPTag.dom] at e
      obtain ⟨_, _, _⟩ := widenSpqrRecvDom_stats c W.spqrRecvC e
      by_cases hp : p = W.spqrP
      · subst hp; simp only [canonAuthPTagQuery, ↓reduceDIte, hS, hQ, hSz, hN, hL]; ptag_o
      · obtain ⟨s1, n1, l1⟩ := widenPBE_stats W.spqrP p (.fst (.var .zero) : Expr pqAtomicOps (_ :: _ :: Γ) (PBT W.spqrP))
        simp only [canonAuthPTagQuery, hp, ↓reduceDIte, Comp.size, Expr.size, compSamps, compQueries,
          compNodes, exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hS, hQ, hSz, hN, hL] at s1 n1 l1 ⊢; ptag_o
    | aeadEnc a m c =>
      dsimp only [AuthPTag.dom, SignalPqxdh.Costed.FirstMsgPTag.dom] at e
      obtain ⟨_, _, _⟩ := widenAeadDom_stats a m W.encA W.encM e
      by_cases hc : c = W.encC
      · subst hc; simp only [canonAuthPTagQuery, ↓reduceDIte, hS, hQ, hSz, hN, hL]; ptag_o
      · obtain ⟨s1, n1, l1⟩ := widenPBE_stats W.encC c (.var .zero : Expr pqAtomicOps (PBT W.encC :: Γ) (PBT W.encC))
        simp only [canonAuthPTagQuery, hc, ↓reduceDIte, Comp.size, Expr.size, compSamps, compQueries,
          compNodes, exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hS, hQ, hSz, hN, hL] at s1 n1 l1 ⊢; ptag_o
    | aeadDec a c m =>
      dsimp only [AuthPTag.dom, SignalPqxdh.Costed.FirstMsgPTag.dom] at e
      obtain ⟨_, _, _⟩ := widenAeadDom_stats a c W.decA W.decC e
      by_cases hm : m = W.decM
      · subst hm; simp only [canonAuthPTagQuery, ↓reduceDIte, hS, hQ, hSz, hN, hL]; ptag_o
      · obtain ⟨s1, n1, l1⟩ := widenPBE_stats W.decM m (.var .zero : Expr pqAtomicOps (PBT W.decM :: _ :: Γ) (PBT W.decM))
        simp only [canonAuthPTagQuery, hm, ↓reduceDIte, Comp.size, Expr.size, compSamps, compQueries,
          compNodes, exprNodes, pqAuthTightCompLen, pqAuthTightExprLen, hS, hQ, hSz, hN, hL] at s1 n1 l1 ⊢; ptag_o

theorem canonAuthPrimC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ t) :
    compSamps (canonAuthPrimC W c) = compSamps c ∧ compQueries (canonAuthPrimC W c) = compQueries c ∧
      (canonAuthPrimC W c).size ≤ c.size + 30 * compQueries c ∧
      compNodes (canonAuthPrimC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonAuthPrimC W c) ≤ pqAuthTightCompLen c + 500 * compQueries c :=
  mapQueryComp_stats5 _ (fun g e => canonAuthPTagQuery_stats W
    (fun t' e' => Comp.query (I := pqAuthPrimIface) t' e') (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => by simp only [compNodes]; omega) (fun _ _ => rfl) g e) c

theorem canonAuthSigDdhC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compSamps (canonAuthSigDdhC W c) = compSamps c ∧ compQueries (canonAuthSigDdhC W c) = compQueries c ∧
      (canonAuthSigDdhC W c).size ≤ c.size + 30 * compQueries c ∧
      compNodes (canonAuthSigDdhC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonAuthSigDdhC W c) ≤ pqAuthTightCompLen c + 500 * compQueries c :=
  mapQueryComp_stats5 _ (fun g e => by
    rcases g with t0 | (m | ⟨⟩)
    · exact canonAuthPTagQuery_stats W (fun t' e' => Comp.query (I := pqAuthSigAndDdhIface) (.inl t') e')
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by simp only [compNodes]; omega)
        (fun _ _ => rfl) t0 e
    · dsimp only [canonAuthSigDdhQuery, pqAuthSigAndDdhIface, SignalPqxdh.Costed.sigAndDdhOracle] at e ⊢
      obtain ⟨_, _, _⟩ := widenPBE_stats m W.sig e
      simp only [compSamps, compQueries, Comp.size, compNodes, pqAuthTightCompLen]; ptag_o
    · simp only [canonAuthSigDdhQuery, compSamps, compQueries, Comp.size, compNodes, pqAuthTightCompLen]; ptag_o) c

theorem canonPrfMkC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfMkIface Γ t) :
    compSamps (canonPrfMkC W c) = compSamps c ∧ compQueries (canonPrfMkC W c) = compQueries c ∧
      (canonPrfMkC W c).size ≤ c.size + 77 * compQueries c ∧
      compNodes (canonPrfMkC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonPrfMkC W c) ≤ pqAuthTightCompLen c + 675 * compQueries c :=
  mapQueryComp_stats5 _ (fun g e => by
    rcases g with t0 | s
    · dsimp only [canonPrfMkQuery]
      obtain ⟨h1, h2, h3, h4, h5⟩ := canonAuthPTagQuery_stats W
        (fun t' e' => Comp.query (I := pqPrfMkIface) (.inl t') e') (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ _ => by simp only [compNodes]; omega) (fun _ _ => rfl) t0 e
      exact ⟨h1, h2, by omega, h4, by omega⟩
    · dsimp only [canonPrfMkQuery, pqPrfMkIface, SignalPqxdh.Costed.msgKeyPrfOracle] at e ⊢
      obtain ⟨_, _, _⟩ := canonSaltE_stats s W.prfMk e
      simp only [compSamps, compQueries, Comp.size, compNodes, pqAuthTightCompLen]; ptag_o) c

theorem canonPrfHmacC_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrfHmacIface Γ t) :
    compSamps (canonPrfHmacC W c) = compSamps c ∧ compQueries (canonPrfHmacC W c) = compQueries c ∧
      (canonPrfHmacC W c).size ≤ c.size + 30 * compQueries c ∧
      compNodes (canonPrfHmacC W c) ≤ compNodes c + 25 * compQueries c ∧
      pqAuthTightCompLen (canonPrfHmacC W c) ≤ pqAuthTightCompLen c + 500 * compQueries c :=
  mapQueryComp_stats5 _ (fun g e => by
    rcases g with t0 | m
    · exact canonAuthPTagQuery_stats W (fun t' e' => Comp.query (I := pqPrfHmacIface) (.inl t') e')
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => by simp only [compNodes]; omega)
        (fun _ _ => rfl) t0 e
    · dsimp only [canonPrfHmacQuery, pqPrfHmacIface, SignalPqxdh.Costed.hmacPrfOracle] at e ⊢
      obtain ⟨_, _, _⟩ := widenPBE_stats m W.hmac e
      simp only [compSamps, compQueries, Comp.size, compNodes, pqAuthTightCompLen]; ptag_o) c

end ReSampAndCanonTransfer

/-! ## 4. Boolean `(pqAuthTightCompLen, compSamps, compQueries)` Checker & Per-Phase Bounds -/

section AuthPhaseChecker

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)}

@[expose] def exprLenB (L : Nat) {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) : Bool :=
  Nat.ble (pqAuthTightExprLen e) L

@[expose] def authPhaseB (L S Q : Nat) {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) : Bool :=
  Nat.ble (pqAuthTightCompLen c) L && Nat.ble (compSamps c) S && Nat.ble (compQueries c) Q

theorem of_exprLenB {L : Nat} {t : Ty pqAtomicSig} {e : Expr pqAtomicOps Γ t}
    (h : exprLenB L e = true) : pqAuthTightExprLen e ≤ L := Nat.le_of_ble_eq_true h

theorem of_authPhaseB {L S Q : Nat} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    (h : authPhaseB L S Q c = true) : pqAuthTightCompLen c ≤ L ∧ compSamps c ≤ S ∧ compQueries c ≤ Q := by
  simp only [authPhaseB, Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2, Nat.le_of_ble_eq_true h.2⟩

private theorem mk_authPhaseB {L S Q : Nat} {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t}
    (hL : pqAuthTightCompLen c ≤ L) (hS : compSamps c ≤ S) (hQ : compQueries c ≤ Q) :
    authPhaseB L S Q c = true := by
  simp only [authPhaseB, Bool.and_eq_true]
  exact ⟨⟨Nat.ble_eq_true_of_le hL, Nat.ble_eq_true_of_le hS⟩, Nat.ble_eq_true_of_le hQ⟩

theorem authPhaseB_mono {L L' S S' Q Q' : Nat} (hL : L ≤ L') (hS : S ≤ S') (hQ : Q ≤ Q')
    {t : Ty pqAtomicSig} {c : Comp pqAtomicOps I Γ t} (hc : authPhaseB L S Q c = true) :
    authPhaseB L' S' Q' c = true := by
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc; exact mk_authPhaseB (cL.trans hL) (cS.trans hS) (cQ.trans hQ)

theorem pqAuthTightExprLen_rename {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      pqAuthTightExprLen (exprRename ξ e) = pqAuthTightExprLen e := by
  induction e <;> intro Δ ξ <;> simp [exprRename, pqAuthTightExprLen, *]

theorem pqAuthTightCompLen_rename {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t) :
    ∀ {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      pqAuthTightCompLen (compRename ξ c) = pqAuthTightCompLen c := by
  induction c <;> intro Δ ξ <;> simp [compRename, pqAuthTightCompLen, pqAuthTightExprLen_rename, *]

theorem compSamps_rename {S : Sig} {O : Ops S} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compSamps (compRename ξ c) = compSamps c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compSamps, *]

theorem compQueries_rename {S : Sig} {O : Ops S} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : ∀ {Δ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a),
      compQueries (compRename ξ c) = compQueries c := by
  induction c <;> intro Δ ξ <;> simp [compRename, compQueries, *]

theorem authPhaseB_rename (L S Q : Nat) {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    {Δ : List (Ty pqAtomicSig)} (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    authPhaseB L S Q (compRename ξ c) = authPhaseB L S Q c := by
  simp [authPhaseB, pqAuthTightCompLen_rename]

theorem pqAuthTightExprLen_clampFixedE_le (t : Ty pqAtomicSig) (e : Expr pqAtomicOps Γ t) :
    pqAuthTightExprLen (clampFixedE t e) ≤ clampExprTightLen (pqAuthTightExprLen e) t := by
  induction t with
  | base s => cases s <;> exact le_rfl
  | prod a b iha ihb =>
    have ha := le_trans (iha (.fst e)) (clampExprTightLen_mono (L₂ := pqAuthTightExprLen e + 13)
      (by dsimp only [pqAuthTightExprLen]; omega) a)
    have hb := le_trans (ihb (.snd e)) (clampExprTightLen_mono (L₂ := pqAuthTightExprLen e + 13)
      (by dsimp only [pqAuthTightExprLen]; omega) b)
    dsimp only [clampFixedE, clampExprTightLen, pqAuthTightExprLen] at ha hb ⊢; omega
  | _ => exact le_rfl

theorem authPhaseB_clampPhase1 {L S Q : Nat} {rIn out : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I [rIn] out} (hc : authPhaseB L S Q c = true) :
    authPhaseB (L + clampExprTightLen 6 rIn + 6) S Q (clampPhase1 c) = true := by
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  have hS := compSamps_clampPhase1 c; have hQ := compQueries_clampPhase1 c
  have hL : pqAuthTightCompLen (clampPhase1 c) ≤ pqAuthTightCompLen c + clampExprTightLen 6 rIn + 6 := by
    unfold clampPhase1; split_ifs
    · have hv := pqAuthTightExprLen_clampFixedE_le (Γ := [rIn]) rIn (.var .zero)
      have hren := pqAuthTightCompLen_rename c renClamp1
      dsimp only [pqAuthTightCompLen, pqAuthTightExprLen] at hv ⊢; omega
    · omega
  exact mk_authPhaseB (by omega) (by omega) (by omega)

theorem authPhaseB_clampPhase3 {L S Q : Nat} {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I [t₀, t₁, rIn2] out} (hc : authPhaseB L S Q c = true) :
    authPhaseB (L + clampExprTightLen 6 rIn2 + 6) S Q (clampPhase3 c) = true := by
  obtain ⟨cL, cS, cQ⟩ := of_authPhaseB hc
  have hS := compSamps_clampPhase3 c; have hQ := compQueries_clampPhase3 c
  have hL : pqAuthTightCompLen (clampPhase3 c) ≤ pqAuthTightCompLen c + clampExprTightLen 6 rIn2 + 6 := by
    unfold clampPhase3; split_ifs
    · have hv := pqAuthTightExprLen_clampFixedE_le (Γ := [t₀, t₁, rIn2]) rIn2 (.var (.succ (.succ .zero)))
      have hren := pqAuthTightCompLen_rename c renClamp3
      dsimp only [pqAuthTightCompLen, pqAuthTightExprLen] at hv ⊢; omega
    · omega
  exact mk_authPhaseB (by omega) (by omega) (by omega)

theorem compNB_clampPhase1 {N : Nat} {rIn out : Ty pqAtomicSig} {c : Comp pqAtomicOps I [rIn] out}
    (hc : compNB N c = true) : compNB (N + clampExprSize 1 rIn + 2) (clampPhase1 c) = true :=
  Nat.ble_eq_true_of_le (by have := compNodes_le_of_nb hc; have := compNodes_clampPhase1_le c; omega)

theorem compNB_clampPhase3 {N : Nat} {t₀ t₁ rIn2 out : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I [t₀, t₁, rIn2] out} (hc : compNB N c = true) :
    compNB (N + clampExprSize 1 rIn2 + 2) (clampPhase3 c) = true :=
  Nat.ble_eq_true_of_le (by have := compNodes_le_of_nb hc; have := compNodes_clampPhase3_le c; omega)

local macro "mk_pb_simp" "[]" : tactic => `(tactic|
  exact mk_authPhaseB
    (by simp only [pqAuthTightCompLen, pqAuthTightExprLen, pqAuthTightCompLen_rename]; omega)
    (by simp only [compSamps, compSamps_rename]; omega)
    (by simp only [compQueries, compQueries_rename]; omega))

local macro "mk_pb_simp" "[" ds:Lean.Parser.Tactic.simpLemma,+ "]" : tactic => `(tactic|
  exact mk_authPhaseB
    (by simp only [$ds,*, pqAuthTightCompLen, pqAuthTightExprLen, pqAuthTightCompLen_rename]; omega)
    (by simp only [$ds,*, compSamps, compSamps_rename]; omega)
    (by simp only [$ds,*, compQueries, compQueries_rename]; omega))

theorem authPhaseB_bind {L1 S1 Q1 L2 S2 Q2 : Nat} {a t : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ a} {k : Comp pqAtomicOps I (a :: Γ) t}
    (hc : authPhaseB L1 S1 Q1 c = true) (hk : authPhaseB L2 S2 Q2 k = true) :
    authPhaseB (L1 + L2 + 6) (S1 + S2) (Q1 + Q2) (.bind c k) = true := by
  obtain ⟨_, _, _⟩ := of_authPhaseB hc; obtain ⟨_, _, _⟩ := of_authPhaseB hk; mk_pb_simp []

theorem authPhaseB_caseOpt {L0 L1 S1 Q1 L2 S2 Q2 : Nat} {a t : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ (.opt a)} {n : Comp pqAtomicOps I Γ t} {s : Comp pqAtomicOps I (a :: Γ) t}
    (he : exprLenB L0 e = true) (hn : authPhaseB L1 S1 Q1 n = true) (hs : authPhaseB L2 S2 Q2 s = true) :
    authPhaseB (L0 + L1 + L2 + 21) (S1 + S2) (Q1 + Q2) (.caseOpt e n s) = true := by
  have := of_exprLenB he; obtain ⟨_, _, _⟩ := of_authPhaseB hn; obtain ⟨_, _, _⟩ := of_authPhaseB hs; mk_pb_simp []

theorem authPhaseB_shadowArmC {L S Q : Nat} {a σR sh r : Ty pqAtomicSig}
    {arm : Comp pqAtomicOps I (a :: σR :: Γ) (.prod r σR)} (h : authPhaseB L S Q arm = true) :
    authPhaseB (L + 120) S Q (shadowArmC (sh := sh) arm) = true := by
  obtain ⟨_, _, _⟩ := of_authPhaseB h; mk_pb_simp [shadowArmC]

theorem authPhaseB_shadowFstC {L S Q : Nat} {σR sh r : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I (σR :: Γ) r} (h : authPhaseB L S Q c = true) :
    authPhaseB (L + 25) S Q (shadowFstC (sh := sh) c) = true := by
  obtain ⟨_, _, _⟩ := of_authPhaseB h; mk_pb_simp [shadowFstC]

theorem authPhaseB_shadowInitC {L S Q L0 : Nat} {u σR sh : Ty pqAtomicSig}
    {c : Comp pqAtomicOps I Γ (.prod u σR)} {sh0 : Expr pqAtomicOps (.prod u σR :: Γ) sh}
    (h : authPhaseB L S Q c = true) (h0 : exprLenB L0 sh0 = true) :
    authPhaseB (L + L0 + 80) S Q (shadowInitC c sh0) = true := by
  obtain ⟨_, _, _⟩ := of_authPhaseB h; have := of_exprLenB h0; mk_pb_simp [shadowInitC]

theorem authPhaseB_shadowBindC {L1 S1 Q1 L2 S2 Q2 : Nat} {a σR sh t r : Ty pqAtomicSig}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post : Comp pqAtomicOps I (t :: a :: σR :: Γ) (.prod r σR)}
    (h1 : authPhaseB L1 S1 Q1 pre = true) (h2 : authPhaseB L2 S2 Q2 post = true) :
    authPhaseB (L1 + L2 + 160) (S1 + S2) (Q1 + Q2) (shadowBindC pre post) = true := by
  obtain ⟨_, _, _⟩ := of_authPhaseB h1; obtain ⟨_, _, _⟩ := of_authPhaseB h2; mk_pb_simp [shadowBindC]

theorem authPhaseB_shadowBind2C {L1 S1 Q1 L2 S2 Q2 L3 S3 Q3 : Nat} {a σR sh t r₁ r : Ty pqAtomicSig}
    {pre : Comp pqAtomicOps I (a :: σR :: sh :: Γ) (.prod t sh)}
    {post1 : Comp pqAtomicOps I (t :: a :: σR :: Γ) r₁}
    {post2 : Comp pqAtomicOps I (r₁ :: a :: σR :: Γ) (.prod r σR)}
    (h1 : authPhaseB L1 S1 Q1 pre = true) (h2 : authPhaseB L2 S2 Q2 post1 = true)
    (h3 : authPhaseB L3 S3 Q3 post2 = true) :
    authPhaseB (L1 + L2 + L3 + 170) (S1 + S2 + S3) (Q1 + Q2 + Q3) (shadowBind2C pre post1 post2) = true := by
  obtain ⟨_, _, _⟩ := of_authPhaseB h1; obtain ⟨_, _, _⟩ := of_authPhaseB h2
  obtain ⟨_, _, _⟩ := of_authPhaseB h3; mk_pb_simp [shadowBind2C]

private theorem authPhaseB_bindRetRen {L S Q Le : Nat} {a r : Ty pqAtomicSig}
    {e : Expr pqAtomicOps Γ a} {c : Comp pqAtomicOps I [a] r} {ξ : ∀ {u}, Var [a] u → Var (a :: Γ) u}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q c = true) :
    authPhaseB (L + Le + 10) S Q (.bind (.ret e) (compRename ξ c)) = true :=
  authPhaseB_mono (by omega) (by omega) (by omega)
    (authPhaseB_bind (L1 := Le) (S1 := 0) (Q1 := 0) (L2 := L) (S2 := S) (Q2 := Q)
      (mk_authPhaseB (of_exprLenB he) le_rfl le_rfl) ((authPhaseB_rename L S Q c ξ).trans hc))

theorem authPhaseB_liftAuthPrim1 {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps pqPrimIface [a] r} {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tlAuthPrim c) = true) :
    authPhaseB (L + Le + 10) S Q (liftAuthPrim1 c e) = true := authPhaseB_bindRetRen he hc

theorem authPhaseB_liftPrfMk1 {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfMkIface [a] r}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tlPrfMk c) = true) :
    authPhaseB (L + Le + 10) S Q (liftPrfMk1 c e) = true := authPhaseB_bindRetRen he hc

theorem authPhaseB_liftPrfHmac1 {L S Q Le : Nat} {a r : Ty pqSig}
    {c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrfHmacIface [a] r}
    {e : Expr pqAtomicOps Γ (embedTy a)}
    (he : exprLenB Le e = true) (hc : authPhaseB L S Q (mapComp tlPrfHmac c) = true) :
    authPhaseB (L + Le + 10) S Q (liftPrfHmac1 c e) = true := authPhaseB_bindRetRen he hc

private theorem authPhaseB_dispatchAuthQ_spk (Ls Ss Qs L3 S3 Q3 Lsd Ssd Qsd Lrv Srv Qrv : Nat)
    {out : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Comp pqAtomicOps I _ out} (hq : exprLenB 30 qE = true)
    (h1 : authPhaseB Ls Ss Qs a1 = true) (h2 : authPhaseB Ls Ss Qs a2 = true)
    (h3 : authPhaseB L3 S3 Q3 a3 = true) (h4 : authPhaseB Ls Ss Qs a4 = true)
    (h5 : authPhaseB Lsd Ssd Qsd a5 = true) (h6 : authPhaseB Lsd Ssd Qsd a6 = true)
    (h7 : authPhaseB Lrv Srv Qrv a7 = true) (h8 : authPhaseB Lrv Srv Qrv a8 = true)
    (h9 : authPhaseB Ls Ss Qs a9 = true) (h10 : authPhaseB Ls Ss Qs a10 = true)
    (h11 : authPhaseB Ls Ss Qs a11 = true) (h12 : authPhaseB Ls Ss Qs a12 = true) :
    authPhaseB (7 * Ls + L3 + 2 * Lsd + 2 * Lrv + 550)
      (7 * Ss + S3 + 2 * Ssd + 2 * Srv) (7 * Qs + Q3 + 2 * Qsd + 2 * Qrv)
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true := by
  have := of_exprLenB hq
  obtain ⟨_, _, _⟩ := of_authPhaseB h1; obtain ⟨_, _, _⟩ := of_authPhaseB h2
  obtain ⟨_, _, _⟩ := of_authPhaseB h3; obtain ⟨_, _, _⟩ := of_authPhaseB h4
  obtain ⟨_, _, _⟩ := of_authPhaseB h5; obtain ⟨_, _, _⟩ := of_authPhaseB h6
  obtain ⟨_, _, _⟩ := of_authPhaseB h7; obtain ⟨_, _, _⟩ := of_authPhaseB h8
  obtain ⟨_, _, _⟩ := of_authPhaseB h9; obtain ⟨_, _, _⟩ := of_authPhaseB h10
  obtain ⟨_, _, _⟩ := of_authPhaseB h11; obtain ⟨_, _, _⟩ := of_authPhaseB h12
  mk_pb_simp [dispatchAuthQ, Expr.v0]

theorem authPhaseB_dispatchAuthQ (Ls Ss Qs Lsd Ssd Qsd Lrv Srv Qrv : Nat)
    {out : Ty pqAtomicSig} {qE : Expr pqAtomicOps Γ authQueryAtomicTy}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Comp pqAtomicOps I _ out} (hq : exprLenB 30 qE = true)
    (h1 : authPhaseB Ls Ss Qs a1 = true) (h2 : authPhaseB Ls Ss Qs a2 = true)
    (h3 : authPhaseB Ls Ss Qs a3 = true) (h4 : authPhaseB Ls Ss Qs a4 = true)
    (h5 : authPhaseB Lsd Ssd Qsd a5 = true) (h6 : authPhaseB Lsd Ssd Qsd a6 = true)
    (h7 : authPhaseB Lrv Srv Qrv a7 = true) (h8 : authPhaseB Lrv Srv Qrv a8 = true)
    (h9 : authPhaseB Ls Ss Qs a9 = true) (h10 : authPhaseB Ls Ss Qs a10 = true)
    (h11 : authPhaseB Ls Ss Qs a11 = true) (h12 : authPhaseB Ls Ss Qs a12 = true) :
    authPhaseB (8 * Ls + 2 * Lsd + 2 * Lrv + 550)
      (8 * Ss + 2 * Ssd + 2 * Srv) (8 * Qs + 2 * Qsd + 2 * Qrv)
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) = true :=
  authPhaseB_mono (by omega) (by omega) (by omega)
    (authPhaseB_dispatchAuthQ_spk Ls Ss Qs Ls Ss Qs Lsd Ssd Qsd Lrv Srv Qrv hq
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)

/-! ### 4a. Per-reduction `authPhaseB` certificates -/

local macro "pb_rfl" : tactic => `(tactic| (as_aux_lemma => kernel_rfl))
local macro "pb_arm " L:term:max S:term:max Q:term:max : tactic =>
  `(tactic| (refine authPhaseB_shadowArmC (L := $L) (S := $S) (Q := $Q) ?_; pb_rfl))
local macro "pb_b " L1:term:max S1:term:max Q1:term:max L2:term:max S2:term:max Q2:term:max : tactic =>
  `(tactic| refine authPhaseB_bind (L1 := $L1) (S1 := $S1) (Q1 := $Q1) (L2 := $L2) (S2 := $S2) (Q2 := $Q2) ?_ ?_)
local macro "pb_l1 " L:term:max S:term:max Q:term:max : tactic =>
  `(tactic| (refine authPhaseB_liftAuthPrim1 (L := $L) (S := $S) (Q := $Q) (Le := 300) ?_ ?_ <;> pb_rfl))
local macro "pb_bindLift " fn:ident L1:term:max S1:term:max Q1:term:max L:term:max Le:term:max
    L2:term:max S2:term:max Q2:term:max : tactic =>
  `(tactic| (
    refine authPhaseB_shadowBindC (L1 := $L1) (S1 := $S1) (Q1 := $Q1)
      (L2 := $L2) (S2 := $S2) (Q2 := $Q2) ?_ (by pb_rfl)
    refine $fn (L := $L) (S := $S1) (Q := $Q1) (Le := $Le) ?_ ?_ <;> pb_rfl))
local macro "pb_bind2Lift " L1:term:max S1:term:max Q1:term:max L:term:max
    L2:term:max S2:term:max Q2:term:max L3:term:max S3:term:max Q3:term:max : tactic =>
  `(tactic| (
    refine authPhaseB_shadowBind2C (L1 := $L1) (S1 := $S1) (Q1 := $Q1)
      (L2 := $L2) (S2 := $S2) (Q2 := $Q2) (L3 := $L3) (S3 := $S3) (Q3 := $Q3) ?_ (by pb_rfl) (by pb_rfl)
    pb_l1 $L $S1 $Q1))
local macro "pb_4224 " tS:tactic " | " tSd:tactic " | " tRv:tactic : tactic =>
  `(tactic| (
    (· $tS; done); (· $tS; done); (· $tS; done); (· $tS; done)
    (· $tSd; done); (· $tSd; done); (· $tRv; done); (· $tRv; done)
    (· $tS; done); (· $tS; done); (· $tS; done); (· $tS; done)))

theorem mkH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (15000 + 200 + 80) 15 15 (prfMsgKeys1KeyKindProgH S b).init = true := by
  simp only [prfMsgKeys1KeyKindProgH]; exact authPhaseB_shadowInitC (by pb_rfl) rfl

theorem mkH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (15000 + 25) 5 5 (prfMsgKeys1KeyKindProgH S b).finish = true := by
  simp only [prfMsgKeys1KeyKindProgH]; exact authPhaseB_shadowFstC (by pb_rfl)

theorem mkH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 30000 + 2 * 290000 + 2 * 1090000 + 550)
      (8 * 10 + 2 * 40 + 2 * 70) (8 * 5 + 2 * 120 + 2 * 565)
      (prfMsgKeys1KeyKindProgH S b).handle = true := by
  simp only [prfMsgKeys1KeyKindProgH, prfMkKindHandleC]
  refine authPhaseB_dispatchAuthQ 30000 10 5 290000 40 120 1090000 70 565 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  pb_4224 pb_arm 29880 10 5
    | pb_bindLift authPhaseB_liftPrfMk1 259840 35 115 259630 200 30000 5 5
    | pb_bindLift authPhaseB_liftPrfMk1 1059840 65 560 1059630 200 30000 5 5

theorem a1s2H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 30 30 (a1s2KindProgH S b).init = true := by pb_rfl

theorem a1s2H_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 350000 + 2 * 350000 + 550)
      (8 * 15 + 2 * 40 + 2 * 40) (8 * 15 + 2 * 120 + 2 * 120)
      (a1s2KindProgH S b).handle = true := by
  show authPhaseB _ _ _ (a1s2KindHandleH S b) = true
  refine authPhaseB_dispatchAuthQ 50000 15 15 350000 40 120 350000 40 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals pb_rfl

theorem a1s2H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 10 10 (a1s2KindProgH S b).finish = true := by pb_rfl

theorem a1g2H_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 30000 30 30 (a1g2KindProgH S b).init = true := by
  simp only [a1g2KindProgH, a1g2KindInit,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.a1g2InitDsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.fgInit2Dsl,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleRole2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.sampleSpkPair2C,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bernoulliRatioC,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.bindV]
  repeat' split
  all_goals pb_rfl

theorem a1g2H_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 350000 + 2 * 350000 + 550)
      (8 * 15 + 2 * 40 + 2 * 40) (8 * 15 + 2 * 120 + 2 * 120)
      (a1g2KindProgH S b).handle = true := by
  show authPhaseB _ _ _ (a1g2KindHandleH S b) = true
  refine authPhaseB_dispatchAuthQ 50000 15 15 350000 40 120 350000 40 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals pb_rfl

theorem a1g2H_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 250000 60 150 (a1g2KindProgH S b).finish = true := by pb_rfl

theorem ckH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfCk1KeyKindProgH S b).init = true := by
  simp only [prfCk1KeyKindProgH]; exact authPhaseB_shadowInitC (by pb_rfl) rfl

theorem ckH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 10 10 (prfCk1KeyKindProgH S b).finish = true := by
  simp only [prfCk1KeyKindProgH]; exact authPhaseB_shadowFstC (by pb_rfl)

theorem ckH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 510000 + 2 * 760000 + 550)
      (8 * 15 + 2 * 50 + 2 * 95) (8 * 10 + 2 * 200 + 2 * 320)
      (prfCk1KeyKindProgH S b).handle = true := by
  simp only [prfCk1KeyKindProgH, prfCkKindHandleC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 510000 50 200 760000 95 320 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  pb_4224 pb_arm 49880 15 10
    | pb_bind2Lift 450310 40 180 450000 40000 5 15 19520 5 5
    | pb_bind2Lift 700310 85 300 700000 40000 5 15 19520 5 5

theorem hmH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (prfHmac1KeyKindProgH S b).init = true := by
  simp only [prfHmac1KeyKindProgH]; exact authPhaseB_shadowInitC (by pb_rfl) rfl

theorem hmH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 10 10 (prfHmac1KeyKindProgH S b).finish = true := by
  simp only [prfHmac1KeyKindProgH]; exact authPhaseB_shadowFstC (by pb_rfl)

theorem hmH_handle_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 490000 + 2 * 490000 + 550)
      (8 * 15 + 2 * 55 + 2 * 55) (8 * 10 + 2 * 115 + 2 * 115)
      (prfHmac1KeyKindProgH S b).handle = true := by
  simp only [prfHmac1KeyKindProgH, prfHmacKindHandleC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 490000 55 115 490000 55 115 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  pb_4224 pb_arm 49880 15 10
    | pb_bindLift authPhaseB_liftPrfHmac1 450310 45 100 450000 300 39530 10 15
    | pb_bindLift authPhaseB_liftPrfHmac1 450310 45 100 450000 300 39530 10 15

theorem shcrAH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (25000 + 5000 + 6) (25 + 5) (20 + 5) (shcrAuth1KeyKindProgH S b).init = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindInitC, _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.shcrInit1KeyC]
  pb_b 25000 25 20 5000 5 5
  · split <;> pb_rfl
  · pb_rfl

theorem shcrAH_chDone_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 10000 5 5 (shcrAuth1KeyKindProgH S b).chDone = true := by pb_rfl

theorem shcrAH_resume_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (250310 + 40000 + 6) (30 + 10) (80 + 15) (shcrAuth1KeyKindProgH S b).resume = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindResumeC]
  pb_b 250310 30 80 40000 10 15
  · pb_l1 250000 30 80
  · pb_rfl

theorem shcrAH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 10000 5 5 (shcrAuth1KeyKindProgH S b).finish = true := by pb_rfl

theorem shcrAH_handlePre_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (7 * 50000 + 250000 + 2 * 480000 + 2 * 480000 + 550)
      (7 * 15 + 70 + 2 * 60 + 2 * 60) (7 * 10 + 140 + 2 * 180 + 2 * 180)
      (shcrAuth1KeyKindProgH S b).handlePre = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePreC]
  refine authPhaseB_dispatchAuthQ_spk 50000 15 10 250000 70 140 480000 60 180 480000 60 180 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  pb_4224 pb_rfl
    | (pb_b 210310 30 80 269684 30 100
       · pb_l1 210000 30 80
       · refine authPhaseB_caseOpt (L0 := 30) (L1 := 264633) (S1 := 28) (Q1 := 98)
           (L2 := 5000) (S2 := 2) (Q2 := 2) rfl ?_ (by pb_rfl)
         pb_b 263627 27 97 1000 1 1
         · pb_b 220310 20 85 43311 7 12
           · pb_l1 220000 20 85
           · pb_rfl
         · pb_rfl)
    | (pb_b 478994 59 179 1000 1 1
       · pb_b 430310 50 165 48678 9 14
         · pb_l1 430000 50 165
         · pb_rfl
       · pb_rfl)

theorem shcrAH_handlePost_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (7 * 50000 + 250000 + 2 * 480000 + 2 * 480000 + 550)
      (7 * 15 + 70 + 2 * 60 + 2 * 60) (7 * 10 + 140 + 2 * 180 + 2 * 180)
      (shcrAuth1KeyKindProgH S b).handlePost = true := by
  simp only [shcrAuth1KeyKindProgH, shcrKindHandlePostC]
  refine authPhaseB_dispatchAuthQ_spk 50000 15 10 250000 70 140 480000 60 180 480000 60 180 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  pb_4224 pb_rfl
    | (pb_b 430310 50 165 49684 10 15
       · pb_l1 430000 50 165
       · pb_rfl)
    | (pb_b 430310 50 165 49684 10 15
       · pb_l1 430000 50 165
       · pb_rfl)

theorem cpaH_init_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 200 + 80) 20 20 (aeadCpa1KeyKindProgH S b).init = true := by
  simp only [aeadCpa1KeyKindProgH]; exact authPhaseB_shadowInitC (by pb_rfl) rfl

theorem cpaH_chDone_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (10000 + 25) 5 5 (aeadCpa1KeyKindProgH S b).chDone = true := by
  simp only [aeadCpa1KeyKindProgH]; exact authPhaseB_shadowFstC (by pb_rfl)

theorem cpaH_resume_pb (S : Setup) (b : QueryBudget) :
    authPhaseB 60000 30 30 (aeadCpa1KeyKindProgH S b).resume = true := by pb_rfl

theorem cpaH_finish_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (20000 + 25) 5 5 (aeadCpa1KeyKindProgH S b).finish = true := by
  simp only [aeadCpa1KeyKindProgH]; exact authPhaseB_shadowFstC (by pb_rfl)

theorem cpaH_handlePre_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550)
      (8 * 15 + 2 * 60 + 2 * 60) (8 * 10 + 2 * 120 + 2 * 120)
      (aeadCpa1KeyKindProgH S b).handlePre = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePreC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  pb_4224 (pb_b 48994 14 9 1000 1 1
           · pb_arm 48874 14 9
           · pb_rfl)
    | (pb_b 1000 1 1 478994 59 119
       · pb_rfl
       · pb_b 1000 1 1 477988 58 118
         · pb_rfl
         · pb_b 420310 48 105 57672 10 13
           · pb_l1 420000 48 105
           · pb_rfl)
    | (pb_b 478994 59 119 1000 1 1
       · unfold cpaRecvArmC; pb_bind2Lift 420310 48 105 420000 40000 8 10 18514 3 4
       · pb_rfl)

theorem cpaH_handlePost_pb (S : Setup) (b : QueryBudget) :
    authPhaseB (8 * 50000 + 2 * 480000 + 2 * 480000 + 550)
      (8 * 15 + 2 * 60 + 2 * 60) (8 * 10 + 2 * 120 + 2 * 120)
      (aeadCpa1KeyKindProgH S b).handlePost = true := by
  simp only [aeadCpa1KeyKindProgH, cpaKindHandlePostC]
  refine authPhaseB_dispatchAuthQ 50000 15 10 480000 60 120 480000 60 120 rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  pb_4224 pb_arm 49880 15 10
    | pb_bindLift authPhaseB_liftAuthPrim1 430310 50 105 430000 300 49530 10 15
    | (unfold cpaRecvArmC; pb_bind2Lift 420310 48 105 420000 40000 8 10 19520 4 5)

end AuthPhaseChecker

/-! ## 5. Reduction-Independent `PhaseCodeSmall22` & Per-Phase `< 2 ^ 22` Bounds -/

section TightAuthClosers

structure PhaseCodeSmall22 (cP Wpc : Nat) (pc : PhaseCode) : Prop where
  len_le : pc.pre.length + pc.suf.length ≤ cP
  wide_le : wideSum (2 ^ 22) pc.pre + wideSum (2 ^ 22) pc.suf ≤ Wpc
  offs_le : ∀ k ∈ pc.offs, k ≤ 2 ^ 22
  dst_le : pc.dst ≤ 2 ^ 21

structure RedCodeSmall22 (cP Wpc : Nat) (rc : RedCode) : Prop where
  init : PhaseCodeSmall22 cP Wpc rc.init
  step : PhaseCodeSmall22 cP Wpc rc.step
  fin : PhaseCodeSmall22 cP Wpc rc.fin

structure RedCode2Small22 (cP Wpc : Nat) (rc : RedCode2) : Prop where
  init : PhaseCodeSmall22 cP Wpc rc.init
  pre : PhaseCodeSmall22 cP Wpc rc.pre
  cd : PhaseCodeSmall22 cP Wpc rc.cd
  res : PhaseCodeSmall22 cP Wpc rc.res
  post : PhaseCodeSmall22 cP Wpc rc.post
  fin : PhaseCodeSmall22 cP Wpc rc.fin

theorem PhaseCodeSmall22.toShiftOK {cP Wpc lB rB : Nat} {pc : PhaseCode}
    (h : PhaseCodeSmall22 cP Wpc pc) (hcP : cP ≤ 12000) (hl : lB ≤ 4150000) (hr : rB ≤ 2000000) :
    PhaseShiftOK (2 ^ 22) cP Wpc lB rB pc :=
  ⟨h.len_le, h.wide_le, h.offs_le, by have := h.dst_le; omega, by have := h.len_le; omega⟩

private theorem generic_phase_le {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [MainSecurity.BitCodec W.Domain]
    [MainSecurity.BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w cap Klen L0 S0 Q0 N0 Lcap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) (f : SampFn I) (hI : (reSampI I f).smp = pqSampR w hw0)
    (Sr : PqIfaceQuerySer B w) {Γ₀ Γ₁ : List (Ty pqAtomicSig)} {t₀ t₁ : Ty pqAtomicSig}
    (c0 : Comp pqAtomicOps I Γ₀ t₀) (c1 : Comp pqAtomicOps I Γ₁ t₁)
    (hN : compNodes c1 ≤ compNodes c0 + 25 * compQueries c0)
    (hT : pqAuthTightCompLen c1 ≤ pqAuthTightCompLen c0 + Klen * compQueries c0)
    (hPB : authPhaseB L0 S0 Q0 c0 = true) (hNB : compNB N0 c0 = true)
    (hLcap : L0 + Klen * Q0 ≤ Lcap := by decide) (hRcap : 7 * (N0 + 25 * Q0) ≤ 2000000 := by decide) :
    compLen (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap) (reSampC f c1) ≤ Lcap ∧
      compReq (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap) (reSampC f c1) ≤ 2000000 := by
  obtain ⟨pL, _, pQ⟩ := of_authPhaseB hPB; have mN := compNodes_le_of_nb hNB
  have cL := compLen_pqECNatReSamp_le (cap := cap) hw f hI Sr (reSampC f c1)
  have cR := compReq_le_nodes (pqAuthEMF w) (pqECNatReSamp w hw0 f hI Sr cap) (by decide)
    (pqAuthEMF_extR w hw) (pqECNatReSamp_extRC w hw0 f hI Sr cap) (reSampC f c1)
  simp only [pqAuthTightCompLen_reSampC] at cL; simp only [compNodes_reSampC] at cR
  have := Nat.mul_le_mul_left Klen pQ; have := Nat.mul_le_mul_left 25 pQ
  exact ⟨by omega, by omega⟩

private theorem authPrim_phase_le (W : CanonWidths) {w cap : Nat} (hw : 64 ≤ w) (hw0 : 0 < w)
    {Γ t L0 S0 Q0 N0 Lcap} (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (pb : authPhaseB L0 S0 Q0 c = true) (nb : compNB N0 c = true)
    (hL : L0 + 500 * Q0 ≤ Lcap := by decide) (hR : 7 * (N0 + 25 * Q0) ≤ 2000000 := by decide) :
    compLen (pqAuthEMF w) (pqECNatAuthPrim w hw0 cap) (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC W c)) ≤ Lcap ∧
      compReq (pqAuthEMF w) (pqECNatAuthPrim w hw0 cap) (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC W c)) ≤ 2000000 := by
  dsimp only [pqECNatAuthPrim]
  exact generic_phase_le (cap := cap) hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0)
    c _ (canonAuthPrimC_stats W c).2.2.2.1 (canonAuthPrimC_stats W c).2.2.2.2 pb nb hL hR

theorem ckH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR (pqBaseSampFn w hw0) (canonAuthPrimR W (clampIn1 (prfCk1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handle ≤ 3600000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨authPrim_phase_le W hw hw0 _ (authPhaseB_clampPhase1 (ckH_init_pb S b)) (compNB_clampPhase1 (ckH_init_nb S b)),
   authPrim_phase_le W hw hw0 _ (ckH_handle_pb S b) (ckH_handle_nb S b),
   authPrim_phase_le W hw hw0 _ (ckH_finish_pb S b) (ckH_finish_nb S b)⟩

private theorem prfMk_phase_le (W : CanonWidths) {w cap : Nat} (hw : 64 ≤ w) (hw6 : 6 ≤ w) (hw0 : 0 < w)
    {Γ t L0 S0 Q0 N0 Lcap} (c : Comp pqAtomicOps pqPrfMkIface Γ t)
    (pb : authPhaseB L0 S0 Q0 c = true) (nb : compNB N0 c = true)
    (hL : L0 + 675 * Q0 ≤ Lcap := by decide) (hR : 7 * (N0 + 25 * Q0) ≤ 2000000 := by decide) :
    compLen (pqAuthEMF w) (pqECNatPrfMk w hw6 cap) (reSampC (pqBaseSampFn w hw0) (canonPrfMkC W c)) ≤ Lcap ∧
      compReq (pqAuthEMF w) (pqECNatPrfMk w hw6 cap) (reSampC (pqBaseSampFn w hw0) (canonPrfMkC W c)) ≤ 2000000 := by
  dsimp only [pqECNatPrfMk]
  exact generic_phase_le (cap := cap) hw hw0 (pqBaseSampFn w hw0) rfl (pqPrfMkQuerySer hw6) c _
    (canonPrfMkC_stats W c).2.2.2.1 (canonPrfMkC_stats W c).2.2.2.2 pb nb hL hR

private theorem prfHmac_phase_le (W : CanonWidths) {w cap : Nat} (hw : 64 ≤ w) (hw0 : 0 < w)
    {Γ t L0 S0 Q0 N0 Lcap} (c : Comp pqAtomicOps pqPrfHmacIface Γ t)
    (pb : authPhaseB L0 S0 Q0 c = true) (nb : compNB N0 c = true)
    (hL : L0 + 500 * Q0 ≤ Lcap := by decide) (hR : 7 * (N0 + 25 * Q0) ≤ 2000000 := by decide) :
    compLen (pqAuthEMF w) (pqECNatPrfHmac w hw0 cap) (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC W c)) ≤ Lcap ∧
      compReq (pqAuthEMF w) (pqECNatPrfHmac w hw0 cap) (reSampC (pqBaseSampFn w hw0) (canonPrfHmacC W c)) ≤ 2000000 := by
  dsimp only [pqECNatPrfHmac]
  exact generic_phase_le (cap := cap) hw hw0 (pqBaseSampFn w hw0) rfl (pqPrfHmacQuerySer hw0) c _
    (canonPrfHmacC_stats W c).2.2.2.1 (canonPrfHmacC_stats W c).2.2.2.2 pb nb hL hR

theorem mkH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw6 : 6 ≤ w) (hw0 : 0 < w) :
    let R := reSampR (pqBaseSampFn w hw0) (canonPrfMkR W (prfMsgKeys1KeyKindProgH S b))
    let EC := pqECNatPrfMk w hw6 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handle ≤ 4150000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨prfMk_phase_le W hw hw6 hw0 _ (mkH_init_pb S b) (mkH_init_nb S b),
   prfMk_phase_le W hw hw6 hw0 _ (mkH_handle_pb S b) (mkH_handle_nb S b),
   prfMk_phase_le W hw hw6 hw0 _ (mkH_finish_pb S b) (mkH_finish_nb S b)⟩

theorem hmH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR (pqBaseSampFn w hw0) (canonPrfHmacR W (prfHmac1KeyKindProgH S b))
    let EC := pqECNatPrfHmac w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handle ≤ 2700000 ∧ compReq (pqAuthEMF w) EC R.handle ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨prfHmac_phase_le W hw hw0 _ (hmH_init_pb S b) (hmH_init_nb S b),
   prfHmac_phase_le W hw hw0 _ (hmH_handle_pb S b) (hmH_handle_nb S b),
   prfHmac_phase_le W hw hw0 _ (hmH_finish_pb S b) (hmH_finish_nb S b)⟩

private theorem shcrAH_phases_pre_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (clampIn2 (shcrAuth1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePre ≤ 3000000 ∧ compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) := by
  intro R EC; let P0 := clampIn2 (shcrAuth1KeyKindProgH S b); let P1 := canonAuthPrimR2 W P0
  exact ⟨generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.init P1.init
      (canonAuthPrimC_stats W P0.init).2.2.2.1 (canonAuthPrimC_stats W P0.init).2.2.2.2
      (authPhaseB_clampPhase1 (shcrAH_init_pb S b)) (compNB_clampPhase1 (shcrAH_init_nb S b)),
    generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.handlePre P1.handlePre
      (canonAuthPrimC_stats W P0.handlePre).2.2.2.1 (canonAuthPrimC_stats W P0.handlePre).2.2.2.2
      (shcrAH_handlePre_pb S b) (shcrAH_handlePre_nb S b),
    generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.chDone P1.chDone
      (canonAuthPrimC_stats W P0.chDone).2.2.2.1 (canonAuthPrimC_stats W P0.chDone).2.2.2.2
      (shcrAH_chDone_pb S b) (shcrAH_chDone_nb S b)⟩

private theorem shcrAH_phases_post_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (clampIn2 (shcrAuth1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.resume ≤ 350000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePost ≤ 3000000 ∧ compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) := by
  intro R EC; let P0 := clampIn2 (shcrAuth1KeyKindProgH S b); let P1 := canonAuthPrimR2 W P0
  have pb4 := authPhaseB_clampPhase3 (shcrAH_resume_pb S b)
  have pb6 := authPhaseB_clampPhase3 (shcrAH_finish_pb S b)
  have nb4 := compNB_clampPhase3 (shcrAH_resume_nb S b)
  have nb6 := compNB_clampPhase3 (shcrAH_finish_nb S b)
  exact ⟨generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.resume P1.resume
      (canonAuthPrimC_stats W P0.resume).2.2.2.1 (canonAuthPrimC_stats W P0.resume).2.2.2.2 pb4 nb4,
    generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.handlePost P1.handlePost
      (canonAuthPrimC_stats W P0.handlePost).2.2.2.1 (canonAuthPrimC_stats W P0.handlePost).2.2.2.2
      (shcrAH_handlePost_pb S b) (shcrAH_handlePost_nb S b),
    generic_phase_le hw hw0 (pqBaseSampFn w hw0) rfl (pqAuthPrimQuerySer hw0) P0.finish P1.finish
      (canonAuthPrimC_stats W P0.finish).2.2.2.1 (canonAuthPrimC_stats W P0.finish).2.2.2.2 pb6 nb6⟩

theorem shcrAH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (clampIn2 (shcrAuth1KeyKindProgH S b)))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePre ≤ 3000000 ∧ compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.resume ≤ 350000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePost ≤ 3000000 ∧ compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  let h1 := shcrAH_phases_pre_le S b W hw hw0; let h2 := shcrAH_phases_post_le S b W hw hw0
  ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2⟩

theorem cpaH_phases_le (S : Setup) (b : QueryBudget) (W : CanonWidths) {w cap : Nat}
    (hw : 64 ≤ w) (hw0 : 0 < w) :
    let R := reSampR2 (pqBaseSampFn w hw0) (canonAuthPrimR2 W (aeadCpa1KeyKindProgH S b))
    let EC := pqECNatAuthPrim w hw0 cap
    (compLen (pqAuthEMF w) EC R.init ≤ 50000 ∧ compReq (pqAuthEMF w) EC R.init ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePre ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePre ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.chDone ≤ 20000 ∧ compReq (pqAuthEMF w) EC R.chDone ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.resume ≤ 80000 ∧ compReq (pqAuthEMF w) EC R.resume ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.handlePost ≤ 2650000 ∧ compReq (pqAuthEMF w) EC R.handlePost ≤ 2000000) ∧
      (compLen (pqAuthEMF w) EC R.finish ≤ 30000 ∧ compReq (pqAuthEMF w) EC R.finish ≤ 2000000) :=
  ⟨authPrim_phase_le W hw hw0 _ (cpaH_init_pb S b) (cpaH_init_nb S b),
   authPrim_phase_le W hw hw0 _ (cpaH_handlePre_pb S b) (cpaH_handlePre_nb S b),
   authPrim_phase_le W hw hw0 _ (cpaH_chDone_pb S b) (cpaH_chDone_nb S b),
   authPrim_phase_le W hw hw0 _ (cpaH_resume_pb S b) (cpaH_resume_nb S b),
   authPrim_phase_le W hw hw0 _ (cpaH_handlePost_pb S b) (cpaH_handlePost_nb S b),
   authPrim_phase_le W hw hw0 _ (cpaH_finish_pb S b) (cpaH_finish_nb S b)⟩

end TightAuthClosers

end Computational.Proofs.WordRAM.Compile.PqMFTightAuth
