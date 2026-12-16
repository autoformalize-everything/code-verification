/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Touched.WireFormats97  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Inline.SignalMsgParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Samplers  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe

/-!
# Closed `memOK` (`touched < bankSize`) & `RAMPhaseHaltsStepAt` Assembly for Session (`SessionTouchedClose`)

**Not trusted.** Discharges `ExtOKOnT`/`GenOKCHT`, `DesOKT`, `SampCodeOKHT`, `PrimOKCHT`,
`QueryCodeOKOnHT`, challenger-level `nativeRC`/`nativeRC2` `< B` touched closers, `bankSize`
headroom, and the Regime-A `w = 64` satisfiability witness.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.SessionTouchedClose

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.E2E (Bytes fsRatchetCostBudgetN ratchetCostBudgetN
  ratchetFsAdapterBudgetN spkHopBudgetN spkLeakRedUBudgetN)
open CryptoVerification.E2E.Abstract (PtPrfGA SessGA SessPrimBundle ptPrfAnsBudget
  sessPrimAnsBudget sessionWireMin)
open CryptoVerification.E2E.RAM (PtPrfG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open SessionPrim (sessPrimImpl sessPrimSpec)
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMData RAMInstr RAMMacros
  RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMWidthOK RAMWordWindow ShortAnsAt packBits
  ramQueryIOK ramRunPhase ramTime ramTime0 ramTimeK wordBits wordsFor writeWords)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface
  Ops Sig TwoStageCostedReduction Ty atomicFsOps atomicPureOps atomicSessionOps atomicSig)
open RamLib.Instr (queryCfg queryIn)
open RamLib.Spec (BlockAt blockAt_append)
open Compile.CodeSizeDepth (CompOps ExprOps)
open Compile.Codec (desPrologue)
open Compile.CompCompile (CompXB ExtCodeC compileComp compLen compReq)
open Compile.CompCompileOn (QueriesIn)
open Compile.CompileCodec (CodecCode)
open Compile.CompileCodec2 (Inv1N Inv2N InvPN)
open Compile.CompileRed (DesSerOK PhaseCode compilePhase phaseProg)
open Compile.CompileSim (DesSerOKG compileRedB)
open Compile.CompileSim2 (compileRed2B)
open Compile.CompMFTable (compEMF compMFOpB compMFOpB_covers compMFTbl compSz)
open Compile.ExprCompile (ExtCode blockAt_cast compileExpr exprExtra exprLen exprReq)
open Compile.InlineBlobEq (inlineE)
open Compile.InlineOps (InlineTbl)
open Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_covers_signalMsgParse)
open Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl atomicSpqrStateSplitTbl_OK
  atomicSpqrStateSplitTbl_bnd0 atomicSpqrStateSplitTbl_covers_spqrStateSplit)
open Compile.Interface (AnsPred Repr Slots gsupp numRegs regFp regHp wireEval wireSpec)
open Compile.MacroWord.Ser (sEnc)
open Compile.Phase (DesPre Hmax InOK InvN LayoutOK fits_mono pairLoadCode regC regSt regT regX
  serPreCode)
open Compile.PqQueryCodes (pqLenGuardBlk pqLenGuardBlk_length)
open Compile.Prims (Safe SafeAll exec execs loadSlot storeSlot straight_spec)
open Compile.QueryG (TailPre aEnc envHead envHead_cons framePre_head qEnc qSeg1 qSeg1_exec
  qSeg1_length qSeg1_safe queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  unpackWords_writeWords_take wordsAt_writeWords)
open Compile.QueryGN (DesFPreN codeQueryN qSeg3N)
open Compile.Spec (FramePre compFitsW)
open Compile.Templates.Common (block_mono det_seq)
open Compile.UnifSampRand (unifSamplersR)
open Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open DslWordCodecProofs (packBits_length packBits_length_le packBits_spec)
open Native.DesCost (ndesTD ndesTD_mono)
open Native.DesSlope (keep_regSt)
open Native.Layout (layEnc)
open Native.PqAnsBridge (nwRegs_regC_regQ regX_ne_regHp)
open Native.PqPhaseCodec (NatWidthOK)
open Native.SerI (NSerI nwSerCode nwSerCode_length serKeepN_regFp_regQ)
open Native.SessAnsBridge (adm_noTbl)
open Native.SessLay (adm)
open Native.SessLayPt (ptBitsOf sLayPt sLayPtDesCode sLayPtDesCode_length sLayPtDesLen
  sLayPt_layOK sLayPt_layW)
open Native.SessQuerySer (layNoNatTag regQ_ge13 sEnc_eq_aEnc valFitsW_of_layNoNatTag)
open Form1.RestrictSupport (supportWhere)
open Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff supportWhere_wireIso_subset)
open Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Abstract.ShortAnsWitness (ptPrf_shortAnsAt_all sessPrimImpl_shortAnsAt)
open FsAssembly (fsPadIface)
open FsCodeDefs (nativeRC2)
open FsExtCode (fsAdvSampCode fsCoinSampCode fsEMF fsEMF0 fsOpB fsOpB0 fsPureOpB)
open FsReSamp (fsCoinPadIfaceR)
open OuterDFSimRedOps (pureOkOpB sessSpqrExtCode)
open SpkExtCode (nativeRC sLayPtPhaseDesCode sLayPtPhaseDesLen sLayPt_phaseDesOK_of_fits
  sessLiftOpPred sessPureExtCode)
open SpkOuterCoinSim (SpqrStateSplitInline)
open SpkSessQuery (nativeQueryPrimOKNPt_cap spkOpCap spkSessDelta spkSessDst spkSessFB spkSessHB
  spkSessTS)
open WireTransport (WireIso ramRunPhase_transport)
open Compile.Touched.Basic (BlockExitsTouched BlockTouched GenOKT InlineTbl.orElse_OKT
  InstrTouchedBelow InstrsTouchedBelow blockExitsTouched_of_det blockExitsTouched_seq_of_left
  isSimpleAll simple_blockExitsTouched)
open Compile.Touched.RunOrHalt (BlockExitsHaltTouchedWhere BlockHaltTouchedWhere CompOKGHT
  ExtOKCHaltOn GenOKCHT PrimOKCHT blockExitsHaltTouchedWhere_of_det blockExitsHaltTouchedWhere_seq
  simple_blockExitsHaltTouchedWhere)
open Compile.Touched.CompLoops (SampCodeOKHT)
open Compile.Touched.ExprComp (compEMF_extOKOnT_opB_closed compileExpr_okOnT inlineE_extOKOnT)
open Compile.Touched.MacroWord (DesOKT SerFOKT)
open Compile.Touched.Native (DesFOKNT NSerIT ndes_desFOKNT' nwSer_serFOKT)
open Compile.Touched.Queries (AGuardTagHT lenGuardTagOK_HT queryAfterHead_exitsHT
  queryTailN_exitsHT sLayPt_desFOKNT_of_fits)
open Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Compile.Touched.Inline.MFTables (compMFTbl_OKT extOKOnT_mono_pred)
open Compile.Touched.Inline.SignalMsgParse (atomicSignalMsgParseTbl_OKT)
open Compile.Touched.Inline.SpqrStateSplitOKT (atomicSpqrStateSplitTbl_OKT)
open Compile.Touched.NativePhase (SerNatOKPT cdPCN_touched_where fin2PCN_touched_where
  finishPCN_touched_where handlePCN_touched_where initPCN_touched_where prePCN_touched_where
  ramRunHaltsAt_mono_post resPCN_touched_where)
open Compile.Touched.WireFormats97 (compileComp_of_exprGenHT compileComp_sessPureExtCode_okHT
  compileComp_sessSpqrExtCode_okHT compileExpr_sumInl_genOKT sessSpqrExtCode_extOKOnT)

local notation "PqAEnc" => _root_.Computational.Proofs.WordRAM.Native.PqLay.aEnc

private theorem hw_35 {w : ℕ} (hWin : RAMWordWindow w) : 23 * w + 30 ≤ 128 * 35 := by
  have := hWin.2; omega

/-! ## §1. Closed Inline Pure-Op Tables & `ExtOKOnT` / `GenOKT` / `GenOKCHT` -/

section SessionExtCodes

theorem sessSpqrExtCode_genOKT_35 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hWin : RAMWordWindow w) (M : RAMMacros)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t)
    (he : ExprOps (sessLiftOpPred (fun o => pureOkOpB o = true)) e) :
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    GenOKT w M (PqAEnc ℓ Pt) 35 (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e :=
  sessSpqrExtCode_extOKOnT hWin.1 (by decide) (hw_35 hWin) e he

theorem compileComp_sessPureExtCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hWin : RAMWordWindow w) {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I)
    (hEC : ExtOKCHaltOn P Uq w M (PqAEnc ℓ Pt) A 35
      (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => compMFOpB o = true)) cm) (hQ : QueriesIn Uq cm) :
    let E := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    GenOKCHT P w M (PqAEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) X cm :=
  compileComp_sessPureExtCode_okHT P EC hEC hWin.1 (by decide) (hw_35 hWin) hX hO hQ

theorem compileComp_sessSpqrExtCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (hWin : RAMWordWindow w) {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (EC : ExtCodeC (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I)
    (hEC : ExtOKCHaltOn P Uq w M (PqAEnc ℓ Pt) A 35
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) EC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) EC cm X)
    (hO : CompOps (sessLiftOpPred (fun o => pureOkOpB o = true)) cm) (hQ : QueriesIn Uq cm) :
    let E := sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)
    GenOKCHT P w M (PqAEnc ℓ Pt) A 35 (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) X cm :=
  compileComp_sessSpqrExtCode_okHT P (atomicSpqrStateSplitTbl ℓ Pt w)
    (atomicSpqrStateSplitTbl_OKT ℓ Pt w 35 hWin.1)
    (atomicSpqrStateSplitTbl_covers_spqrStateSplit ℓ Pt w)
    EC hEC hWin.1 (by decide) (hw_35 hWin) hX hO hQ

theorem compileExpr_fsEMF0_okT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {M : RAMMacros}
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (he : ExprOps fsOpB0 e) :
    let E := fsEMF0 ℓ Pt C encT w
    GenOKT w M (PqAEnc ℓ Pt) B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact compileExpr_sumInl_genOKT (compEMF ℓ Pt w)
    (fun e₀ he₀ => compileExpr_okOnT (compEMF ℓ Pt w)
      (compEMF_extOKOnT_opB_closed ℓ Pt w B hw64 hB M) hB hw e₀ he₀) e he

theorem compileExpr_fsEMF97_okT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {M : RAMMacros}
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (he : ExprOps fsOpB e) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    GenOKT w M (PqAEnc ℓ Pt) B (compileExpr w E e) (exprLen E e) (exprReq E e) (exprExtra E e) e := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  have hExt := extOKOnT_mono_pred
    (inlineE_extOKOnT (M := M) ((compMFTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w))
      (InlineTbl.orElse_OKT (compMFTbl_OKT ℓ Pt w B hw64)
        (atomicSignalMsgParseTbl_OKT ℓ Pt w B hw64)) hB)
    (fun o (hp : fsPureOpB o = true) => by
      cases o with
      | signalMsgParse => exact InlineTbl.orElse_covers (.inr (atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w))
      | _ => exact InlineTbl.orElse_covers (.inl (compMFOpB_covers ℓ Pt w hw64 _ hp)))
  exact compileExpr_sumInl_genOKT _ (fun e₀ he₀ => compileExpr_okOnT _ hExt hB hw e₀ he₀) e he

theorem compileComp_fsEMF97_okHT {ℓ w B : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {M : RAMMacros} {A : AnsPred I} {Uq : I.Tag → Prop}
    (hw64 : 64 ≤ w) (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (EC : ExtCodeC (atomicFsOps ℓ Pt C encT) I)
    (hEC : ExtOKCHaltOn P Uq w M (PqAEnc ℓ Pt) A B
      (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {cm : Comp (atomicFsOps ℓ Pt C encT) I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) EC cm X)
    (hO : CompOps fsOpB cm) (hQ : QueriesIn Uq cm) :
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    GenOKCHT P w M (PqAEnc ℓ Pt) A B (compileComp w E EC cm) (compLen E EC cm)
      (compReq E EC cm) X cm :=
  compileComp_of_exprGenHT P _ EC (fun e he => compileExpr_fsEMF97_okT hw64 hB hw e he)
    hEC hB hX hO hQ

end SessionExtCodes

/-! ## §2. Session Deserializer, Sampler, & Sharp Per-Tag `QueryCode` Touched Closers -/

section SessionDesSampQueries

theorem sLayPt_phaseDesOKT_of_fits {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] (hw : 0 < w)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (t : Ty (atomicSig ℓ Pt)) (ha : adm ℓ Pt t = true)
    (hno : layNoNatTag (sLayPt ℓ Pt t (adm_noTbl t ha)) = true)
    {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] (M : RAMMacros) (p : RAMProgram numRegs)
    (o HB T : ℕ) (In : List Bool → t.denote → Prop)
    (hIn : ∀ bs v, In bs v →
      bs = layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧
      Fits w bs.length ∧ 4 + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length ≤ T)
    (hT3 : 3 ≤ T) (hc : BlockAt p o (sLayPtPhaseDesCode ℓ Pt w hw t (adm_noTbl t ha) o)) :
    DesOKT (spec := spec) w M (PqAEnc ℓ Pt) p o (sLayPtPhaseDesLen ℓ Pt w hw t (adm_noTbl t ha))
      HB T t In := by
  refine ⟨sLayPt_phaseDesOK_of_fits hw hPt t ha hno M p o HB T In hIn hT3 hc, fun bs v hin => ?_⟩
  have hTb := (hIn bs v hin).2.2
  have hpro0 : BlockAt p o desPrologue := hc.left
  have hrest : BlockAt p (o + 3)
      ([.const regQ 0] ++ sLayPtDesCode w hw t (adm_noTbl t ha) (o + 4)) := by
    simpa [desPrologue] using hc.right
  have hD : BlockAt p (o + 4) (sLayPtDesCode w hw t (adm_noTbl t ha) (o + 4)) := by
    simpa [Nat.add_assoc] using hrest.right
  have hproQ : BlockAt p o (desPrologue ++ [RAMInstr.const regQ 0]) := fun i hi => by
    by_cases hlt : i < 3
    · rw [hpro0 i hlt, List.getElem?_append_left hlt]
    · have : i = 3 := by simp [desPrologue] at hi; omega
      subst this; simpa [desPrologue] using hrest.left 0 (by simp)
  have hFOKNT := ndes_desFOKNT' (spec := spec) (sLayPt ℓ Pt t (adm_noTbl t ha))
    (sLayPt_layW w t (adm_noTbl t ha)) hw M p (o + 4) HB regC regQ regT regX (· = regSt)
    (fun bs' v' => bs' = layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v' ∧
      Fits w bs'.length)
    nwRegs_regC_regQ regX_ne_regHp keep_regSt
    (fun _ u ⟨hbs, hf⟩ => ⟨hbs, sLayPt_layOK hPt t (adm_noTbl t ha) ha u,
      valFitsW_of_layNoNatTag _ hno u (hbs ▸ hf)⟩) hD
  have hS1 := block_mono (straight_spec (spec := spec) w M p
      (desPrologue ++ [RAMInstr.const regQ 0]) o hproQ)
    (Pre' := DesPre w HB T bs) (fun c _ hc' => by
      have h1 : Fits w 1 := fits_mono (show 1 ≤ c.data.regs regHp + T by omega) hc'.2.2.2.2
      have h0f : Fits w 0 := fits_mono (Nat.zero_le 1) h1
      simp +decide [desPrologue, SafeAll, Safe, h0f, h1]) (fun _ _ _ _ _ h' => h') le_rfl
  have hT1 : BlockTouched (spec := spec) w M p o 4 (DesPre w HB T bs)
      (fun c => c.data.regs regHp + T) := by
    simpa [show (desPrologue ++ [RAMInstr.const regQ 0]).length = 4 from rfl] using
      (simple_blockExitsTouched (spec := spec) (w := w) (M := M) (p := p)
        (desPrologue ++ [RAMInstr.const regQ 0])
        (Pre := DesPre w HB T bs) (B := fun c => c.data.regs regHp + T) hproQ rfl
        (fun c _ hc' => by
          have := hc'.2.2.1; have := hc'.2.2.2.1
          simp [desPrologue, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
            Function.update, regC, regT, regQ]; omega)).toBlockTouched
  have hin0 : bs = layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt t (adm_noTbl t ha)) v ∧ Fits w bs.length :=
    ⟨(hIn bs v hin).1, (hIn bs v hin).2.1⟩
  obtain ⟨g2, hg2⟩ := hFOKNT.1 [] bs v hin0
  have hT2 : BlockExitsTouched (spec := spec) w M p (o + 4)
      (sLayPtDesLen w hw t (adm_noTbl t ha))
      (DesFPreN w HB regC regQ regT
        (ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length) [] bs)
      (fun d => d.data.regs regHp + ndesTD (sLayPt ℓ Pt t (adm_noTbl t ha)) w bs.length) :=
    blockExitsTouched_of_det hg2
      (fun d hpc hd => (hFOKNT.2 [] bs v hin0) (d.time + _) d (g2 d) ⟨hpc, hd⟩
        (by rw [hg2.run d ⟨hpc, hd⟩ _ le_rfl]; simp))
  have hSeq := (blockExitsTouched_seq_of_left hS1 hT1 hT2 (fun _ _ _ => le_rfl) (by
    rintro c _ _ ⟨hm, hpk, h0pos, hHB, hF⟩ _ h'; rw [h']
    have hE : (execs (desPrologue ++ [.const regQ 0]) c).data.regs regC = 1 ∧
        (execs (desPrologue ++ [.const regQ 0]) c).data.regs regT = c.data.mem 0 ∧
        (execs (desPrologue ++ [.const regQ 0]) c).data.regs regQ = 0 ∧
        (execs (desPrologue ++ [.const regQ 0]) c).data.regs regHp = c.data.regs regHp ∧
        (execs (desPrologue ++ [.const regQ 0]) c).data.mem = c.data.mem := by
      simp [desPrologue, execs, exec, RAMData.set, Function.update, regC, regT, regQ, regHp]
    obtain ⟨hC, hTr, hQ0, hHp, hmem⟩ := hE
    refine ⟨⟨hQ0, by rw [hTr, hm 0 (by omega)]; rfl, fun k hk => ?_,
      by simp only [List.nil_append]; rw [hC, hHp]; omega, h0pos, by rw [hHp]; exact hHB,
      by rw [hHp]; exact fits_mono (by omega) hF⟩, by rw [hHp]; omega⟩
    simp only [List.nil_append] at hk ⊢
    rw [hmem, hC, Nat.add_comm, hm (k + 1) (by omega)]; simp [List.getElem?_eq_getElem hk])).toBlockTouched
  rw [show sLayPtPhaseDesLen ℓ Pt w hw t (adm_noTbl t ha) =
    4 + sLayPtDesLen w hw t (adm_noTbl t ha) by simp [sLayPtPhaseDesLen]; omega]
  exact hSeq

theorem fsAdvSampCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey}
    {ιW : Type} (W : OracleSpec ιW) {J : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    [BitCodec (Σ g : (fsPadIface ℓ Pt C encT W J).Tag, ((fsPadIface ℓ Pt C encT W J).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (fsPadIface ℓ Pt C encT W J).Tag,
      ((fsPadIface ℓ Pt C encT W J).dom g).denote), (wireSpec (fsPadIface ℓ Pt C encT W J)).Range q)]
    (hw64 : 64 ≤ w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (fsPadIface ℓ Pt C encT W J)).Domain, (wireSpec _).Range q → Prop)
    (A : AnsPred (fsPadIface ℓ Pt C encT W J))
    (hJ : J.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w (by omega)) := by rfl) :
    SampCodeOKHT (O := atomicFsOps ℓ Pt C encT) P (w := w) (M := M) (enc := PqAEnc ℓ Pt) (A := A) 35
      (fsAdvSampCode ℓ Pt C encT W w (by omega) hJ) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT' (O := atomicFsOps ℓ Pt C encT) (M := M) P A hw64 hJ

theorem fsCoinSampCode_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    {C : Crypto} {encT : Pt → PublicKey} {hw0 : 0 < w}
    [BitCodec (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote)]
    [BitCodec (Σ q : (Σ g : (fsCoinPadIfaceR ℓ Pt C encT w hw0).Tag,
      ((fsCoinPadIfaceR ℓ Pt C encT w hw0).dom g).denote),
      (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Range q)]
    (hw64 : 64 ≤ w) (M : RAMMacros)
    (P : ∀ q : (wireSpec (fsCoinPadIfaceR ℓ Pt C encT w hw0)).Domain, (wireSpec _).Range q → Prop)
    (A : AnsPred (fsCoinPadIfaceR ℓ Pt C encT w hw0)) :
    SampCodeOKHT (O := atomicFsOps ℓ Pt C encT) P (w := w) (M := M) (enc := PqAEnc ℓ Pt) (A := A) 35
      (fsCoinSampCode ℓ Pt C encT w hw0) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT' (O := atomicFsOps ℓ Pt C encT) (M := M) P A hw64 rfl

theorem sessAtomicSampCodeR_ok35HT {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {hw0 : 0 < w} (hw64 : 64 ≤ w) (M : RAMMacros)
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop) (A : AnsPred I)
    (hsmp : I.smp = unifSamplersR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw0) := by rfl) :
    SampCodeOKHT (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) P (w := w) (M := M)
      (enc := PqAEnc ℓ Pt) (A := A) 35 (atomicSampCodeR (I := I) w hw0 hsmp) := by
  rw [← sEnc_eq_aEnc ℓ Pt]
  exact atomicSampCodeR_ok35HT'
    (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (M := M) P A hw64 hsmp

open Classical in
theorem codeQueryN_haltTouched_cap {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    {serC guardC desC : ℕ → List (RAMInstr numRegs)} {lS lG lD : ℕ}
    (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
    (hlD : ∀ o, (desC o).length = lD)
    {tS L : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : ℕ → List ℕ → (I.dom g).denote → Prop}
    {p : RAMProgram numRegs} {offs : Slots} {dst room o hb : ℕ} (hroom : 1 ≤ room)
    (hblk : BlockAt p o (codeQueryN serC guardC desC lS lG offs dst o))
    {Δ : List (Ty S)} (x : (I.dom g).denote) (ρ' : Env Δ) (Y : ℕ)
    (hSer : SerFOKT (spec := wireSpec I) w M enc p (o + 4) lS hb regX regC regQ KeepS
      (I.dom g) tS OutS)
    (hOutX : ∀ n ws, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
        ((ws.flatMap (wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : AGuardTagHT P w M A g p (o + (4 + lS) + 1) lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKNT (spec := wireSpec I) w M enc p (o + (4 + lS) + 1 + (lG + 4)) lD hb
      regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ cap ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ y, A g x y → (aEnc I g x y).length ≤ L x) (hmD : Monotone tD)
    (hY : 2 * tS x + L x + tG (L x) + tD cap + 12 ≤ Y) :
    BlockHaltTouchedWhere (spec := wireSpec I) P w M p o (lS + lG + lD + 12)
      (fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
      (fun c => c.data.regs regHp + Y) := by
  have hoG : o + 4 + lS + 1 = o + (4 + lS) + 1 := by omega
  simp only [codeQueryN] at hblk; rw [hoG] at hblk
  have hB1 : BlockAt p o (qSeg1 (offs.headD 0)) := hblk.left.left.left.left.left.left
  have hBQ : BlockAt p (o + (4 + lS)) [.query regHp regQ regC regT] := blockAt_cast _
    hblk.left.left.left.left.right (by simp [qSeg1, loadSlot, hlS]; omega)
  have hB3 : BlockAt p (o + (4 + lS) + 1 + lG) qSeg3N := blockAt_cast _
    hblk.left.left.right (by simp [qSeg1, loadSlot, hlS, hlG]; omega)
  have hB4 : BlockAt p (o + (4 + lS) + 1 + (lG + 4 + lD)) (storeSlot regX regD dst) :=
    blockAt_cast _ hblk.right (by simp [qSeg1, qSeg3N, loadSlot, hlS, hlG, hlD]; omega)
  have hIQ : p[o + (4 + lS)]? = some (.query regHp regQ regC regT) := by simpa using hBQ 0 (by simp)
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧ bs.length ≤ cap ∧
      aEnc I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have hH1 := straight_spec (spec := wireSpec I) w M p (qSeg1 (offs.headD 0)) o hB1
  rw [qSeg1_length] at hH1
  have hH1M := block_mono hH1 (Pre' := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (Post' := fun c c' => c' = execs (qSeg1 (offs.headD 0)) c ∧
      FramePre w enc (.cons x ρ') offs hb dst room Y c)
    (fun c _ hc => by
      obtain ⟨-, _⟩ := framePre_head hc; obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
      exact qSeg1_safe _ c (fits_mono (by omega) hfit))
    (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  obtain ⟨gS, hSB⟩ := hSer.1 x
  have hStepS : ∀ c, FramePre w enc (.cons x ρ') offs hb dst room Y c →
      let c₁ := execs (qSeg1 (offs.headD 0)) c
      Repr w enc hb (c₁.data.regs regHp) c₁.data.mem (I.dom g) x (c₁.data.regs regX) ∧
      c₁.data.regs regHp ≤ c₁.data.regs regC ∧
      Fits w (c₁.data.regs regC + tS x) ∧ c₁.data.regs regC + tS x ≤ c.data.regs regHp + Y := fun c hc => by
    obtain ⟨hR, -⟩ := framePre_head hc; obtain ⟨-, -, -, -, -, hfit, -⟩ := hc
    obtain ⟨hX, hC, hHp, -, hM⟩ := qSeg1_exec (offs.headD 0) c
    exact ⟨by rw [hX, hHp, hM]; exact hR, by rw [hC, hHp],
      by rw [hC]; exact fits_mono (by omega) hfit, by rw [hC]; omega⟩
  have hH_spec := det_seq hH1M hSB (fun c _ hc _ _ => let h := hStepS c hc; ⟨h.1, h.2.1, h.2.2.1⟩)
  have hB1_tch := simple_blockExitsHaltTouchedWhere (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (qSeg1 (offs.headD 0))
    (Pre := FramePre w enc (.cons x ρ') offs hb dst room Y)
    (B := fun c => c.data.regs regHp + Y) hB1 rfl (fun c _ hc => by
      obtain ⟨-, hk⟩ := framePre_head hc; obtain ⟨-, -, _, hwin, hbhp, _, -⟩ := hc
      dsimp only [List.headD] at hk ⊢
      simp [qSeg1, loadSlot, InstrsTouchedBelow, InstrTouchedBelow, exec, RAMData.set,
        RAMBinOp.eval, Function.update, regD, regFp, regHp] at hk hwin hbhp ⊢; omega)
  have hH_tch := blockExitsHaltTouchedWhere_seq hH1M hB1_tch.toBlockHaltTouchedWhere
    (blockExitsHaltTouchedWhere_of_det (P := P) hSB (hSer.2 x) (fun _ _ h => h))
    (fun _ _ h => h) (fun _ _ _ => le_rfl)
    (fun c _ _ hc _ _ ⟨e1, _⟩ => by subst e1; let h := hStepS c hc; exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩)
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧ c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = (qEnc I g x).length ∧
    c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
    (packBits w (qEnc I g x)).length ≤ tS x ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
    c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y)
  have hne : ∀ (c : RAMCfg numRegs) (a : (I.cod g).denote) (i : Fin numRegs), i ≠ regT →
      (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ hi => queryCfg_regs_ne hi
  have hQH := queryAfterHead_exitsHT (PreQ := PreQ) (B := fun c => c.data.regs regHp + Y) x
    (by omega) hIQ
    (fun c ⟨_, hQ, _, hle, _, _, _, hF⟩ => by
      rw [hQ, ← packBits_length hw]; exact fits_mono (by omega) hF)
    (fun c ⟨⟨_, ws, hO, hm⟩, hQ, _⟩ => by
      obtain ⟨hwsl, _, rest, hdec⟩ := hOutX _ _ hO
      refine ⟨rest, ?_⟩; unfold queryIn
      rw [hm, unpackWords_writeWords_take _ _ _ (by rw [hQ, ← packBits_length hw, hwsl])]; exact hdec)
    (fun _ hc => hc.2.1) hG
    (fun a hPa ha => queryTailN_exitsHT hw g x a hPa ha hG hB3 hKD hD hB4 (bsf a)
      (hbsf a ha).1 (hbsf a ha).2.2)
    (fun c a _ ⟨_, hQ, hC, hle, _⟩ _ ha => by
      have := hL a ha; have := packBits_length_le hw (aEnc I g x a)
      rw [hQ, ← packBits_length hw, hC]; exact ⟨by omega, by omega⟩)
    (fun c a _ ⟨_, hQ, hC, hle, h0, hbhp, hfd, hF⟩ _ ha => by
      have := hL a ha; have := packBits_length_le hw (aEnc I g x a)
      have := hmD (hbsf a ha).2.1
      refine ⟨⟨⟨queryCfg_regs_outLen, ?_, ?_⟩, ?_, ?_, h0, ?_, ?_, ?_⟩, ?_⟩
      · rw [hne c a regC (by decide)]; exact wordsAt_writeWords _ _ _
      · rw [hne c a regC (by decide)]
        exact fits_mono (show c.data.regs regC + (packBits w (aEnc I g x a)).length ≤ _ by omega) hF
      · rw [hne c a regQ (by decide)]; exact hQ
      · rw [hne c a regC (by decide), hne c a regHp (by decide)]; exact hC
      · rw [hne c a regHp (by decide)]; exact hbhp
      · rw [hne c a regFp (by decide)]; exact hfd
      · rw [hne c a regC (by decide)]
        exact fits_mono (show c.data.regs regC + (aEnc I g x a).length + tD (bsf a).length ≤ _ by omega) hF
      · rw [hne c a regC (by decide)]; omega)
  have hAll := blockExitsHaltTouchedWhere_seq
    (PreA := fun c => FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
      compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ'))
    hH_spec (hH_tch.toBlockHaltTouchedWhere.mono (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl))
    hQH (fun _ _ hc => hc.1) (fun _ _ _ => le_rfl)
    (fun c _ _ ⟨hFP, _⟩ _ _ ⟨⟨_, _⟩, e2, ws, hO, hwsl, hm, hcur, hhp, _, hKp⟩ => by
      subst e2; obtain ⟨-, hk⟩ := framePre_head hFP
      obtain ⟨-, -, h0, hwin, hbhp, hfit, -⟩ := hFP
      obtain ⟨_, hC1, hHp1, hFp1, hM1⟩ := qSeg1_exec (offs.headD 0) c
      obtain ⟨hwslen, hn, -⟩ := hOutX _ _ hO
      have hfp : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
        rw [hKp _ hKS2, hFp1]
      have hhp' : (gS (execs (qSeg1 (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp := by
        rw [hhp, hHp1]
      exact ⟨⟨⟨c.data.mem, ws, hO, by rw [hm, hC1, hM1, hhp']⟩, hn,
        by rw [hcur, hC1, hhp', hwslen], by rw [← hwslen]; exact hwsl, h0,
        by rw [hhp']; exact hbhp, by rw [hfp]; omega, by rw [hhp']; exact hfit⟩, by rw [hhp']⟩)
  rw [show lS + lG + lD + 12 = (4 + lS) + (1 + (lG + 4 + lD + 3)) by omega]
  exact hAll.toBlockHaltTouchedWhere

theorem nativeQueryPrimOKNPt_cap_HT {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    {O : Ops (atomicSig ℓ Pt)} {ιT : Type} {T : OracleSpec ιT} {I : Iface (atomicSig ℓ Pt) T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} (hw : 0 < w) (capf : I.Tag → ℕ) (g : I.Tag) (hcap : Fits w (capf g))
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hadm : ∀ g' : I.Tag, adm ℓ Pt (I.cod g') = true)
    (hno : layNoNatTag (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) = true)
    (S0 : NSerI w (PqAEnc ℓ Pt) regQ (I.dom g) []) (hS0 : NSerIT S0)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hsplit : ∀ g' x y,
      BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g'' : I.Tag, (I.dom g'').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g', x⟩ : Σ g'' : I.Tag, (I.dom g'').denote) ++
          layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y)
    (hPA : ∀ x y, P ⟨g, x⟩ y →
      (layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y).length ≤
        capf g) :
    PrimOKCHT (O := O) P w M (PqAEnc ℓ Pt)
      (fun g' _ y =>
        (layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
          capf g')
      (codeQueryN (nwSerCode S0 regX) (pqLenGuardBlk (capf g))
        (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))) (5 + S0.len + 5) 5)
      ((5 + S0.len + 5) + 5 + sLayPtDesLen w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)) + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x =>
        let Lx := (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
        2 * (5 + S0.time x + 5) + Lx + 4 +
          ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12) := by
  let A : AnsPred I := fun g' _ y =>
    (layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤ capf g'
  refine PrimOKCHT.of_primOKC
    (nativeQueryPrimOKNPt_cap (O := O) hw capf g hcap hPt hadm hno S0 hbits hdec hsplit)
    (fun Δ => ⟨fun ρ =>
      let Lx := (BitCodec.encode (⟨g, envHead ρ⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g
      2 * (5 + S0.time (envHead ρ) + 5) + Lx + 4 +
        ndesTD (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w (capf g) + 12,
      fun _ _ => le_rfl, ?_⟩)
  rintro p offs dst room o hroom hblk (_ | ⟨x, ρ'⟩) hb
  simp only [envHead_cons]
  have hoG : o + 4 + (5 + S0.len + 5) + 1 = o + (4 + (5 + S0.len + 5)) + 1 := by omega
  have hb' := hblk; simp only [codeQueryN] at hb'; rw [hoG] at hb'
  have hBS : BlockAt p (o + 4) (nwSerCode S0 regX (o + 4)) := blockAt_cast _
    hblk.left.left.left.left.left.right (by simp [qSeg1, loadSlot])
  have hBG : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1)
      (pqLenGuardBlk (capf g) (o + (4 + (5 + S0.len + 5)) + 1)) :=
    blockAt_cast _ hb'.left.left.left.right (by simp [qSeg1, loadSlot, nwSerCode_length]; omega)
  have hBD : BlockAt p (o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4))
      (sLayPtDesCode w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g))
        (o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4)) :=
    blockAt_cast _ hb'.left.right
      (by simp [qSeg1, qSeg3N, loadSlot, nwSerCode_length, pqLenGuardBlk_length]; omega)
  rw [show o + (4 + (5 + S0.len + 5)) + 1 + 5 + 4 =
    o + (4 + (5 + S0.len + 5)) + 1 + (5 + 4) by omega] at hBD
  have hGuard₀ : AGuardTagHT P w M
      (fun g' _ y =>
        (layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length ≤
          capf g) g p (o + (4 + (5 + S0.len + 5)) + 1) 5 regQ regC regT (fun _ => 4) :=
    lenGuardTagOK_HT (I := I) P
      (fun g' _ y =>
        (layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g') (adm_noTbl (I.cod g') (hadm g'))) y).length)
      (fun _ _ _ => Iff.rfl)
      (fun g' x' y' => by unfold aEnc qEnc; rw [hsplit g' x' y', List.length_append])
      hcap hBG (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ hPA
  exact codeQueryN_haltTouched_cap (A := A) (cap := capf g) (KeepD := (· = regFp)) P hw g
    (nwSerCode_length S0 regX) (pqLenGuardBlk_length (capf g))
    (sLayPtDesCode_length w hw (I.cod g) (adm_noTbl (I.cod g) (hadm g)))
    serKeepN_regFp_regQ rfl hroom hblk x ρ' _
    (nwSer_serFOKT hw regQ_ge13 S0 hS0 M p (o + 4) hb regX hBS)
    (fun n ws ⟨hws, hn⟩ => by
      rw [hbits x] at hws hn; obtain ⟨_, -, he⟩ := packBits_spec hw (qEnc I g x)
      refine ⟨congrArg List.length hws, hn, [], ?_⟩
      rw [hws, hn, show BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) = qEnc I g x
        from rfl, he]; simpa using hdec x)
    (hGuard₀.iff_tag (fun _ _ => Iff.rfl))
    (sLayPt_desFOKNT_of_fits hw hPt (I.cod g) (hadm g) hno M p _ hb hBD)
    (fun y hy => ⟨layEnc (PqAEnc ℓ Pt) (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) y,
      ⟨rfl, fits_mono hy hcap⟩, hy, hsplit g x y⟩)
    (L := fun z => (BitCodec.encode (⟨g, z⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capf g)
    (tG := fun _ => 4)
    (fun y hy => by unfold aEnc; rw [hsplit g x y, List.length_append]; exact Nat.add_le_add_left hy _)
    (ndesTD_mono (sLayPt ℓ Pt (I.cod g) (adm_noTbl (I.cod g) (hadm g))) w) le_rfl

theorem compilePhase_compOKGHT_of_genOKCHT_sess {S₀ : Sig} {O : Ops S₀} {ι : Type}
    {T : OracleSpec ι} {I : Iface S₀ T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {w B : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} (pc : PhaseCode)
    {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hg : GenOKCHT P w M enc A B (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm) X cm)
    (hroom : compReq E EC cm ≤ pc.room) :
    (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length = compLen E EC cm ∧
    ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ B * cm.cost + X ρ) ∧
      CompOKGHT P w M enc A (compilePhase w E EC pc cm) pc.pre.length (compLen E EC cm) cm
        pc.offs pc.dst pc.room time := by
  obtain ⟨hlen, time, htime, hok⟩ := hg
  have hblk : BlockAt (compilePhase w E EC pc cm) pc.pre.length
      (compileComp w E EC cm pc.offs pc.dst pc.pre.length) := by
    unfold compilePhase phaseProg; exact blockAt_append pc.pre _ (pc.suf ++ [.halt pc.ptr pc.len])
  exact ⟨hlen pc.offs pc.dst pc.pre.length, time, htime,
    hok (compilePhase w E EC pc cm) pc.offs pc.dst pc.room pc.pre.length hroom hblk⟩

theorem touched_wireIso_sess {ιS ιW : Type} {S₀ : OracleSpec ιS} {W : OracleSpec ιW}
    [BitCodec S₀.Domain] [BitCodec (Σ q : S₀.Domain, S₀.Range q)]
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso S₀ W) (ansW : W.Domain → ℕ) {r w B : ℕ} {M : RAMMacros}
    {p : RAMProgram r} {fuel : ℕ} {snap : RAMSnapshot r} {bs : List Bool}
    (hTch : ∀ {out : List Bool} {c_end : RAMCfg r},
      some (out, c_end) ∈ supportWhere (ShortAnsAt S₀ (ansW ∘ e.toQ))
        (ramRunPhase (spec := S₀) w M p fuel snap bs) → ∀ a ∈ c_end.touched, a < B)
    {out : List Bool} {c_end : RAMCfg r}
    (hmem : some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
      (ramRunPhase (spec := W) w M p fuel snap bs)) :
    ∀ a ∈ c_end.touched, a < B := by
  rw [ramRunPhase_transport e] at hmem
  exact hTch (supportWhere_wireIso_subset e (ShortAnsAt S₀ (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
    (fun q a => (shortAnsAt_wireIso_iff e ansW q a).1) _ hmem)

theorem ramPhaseHaltsStepAt_mono_post_sess {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T Q S : ℕ} {p : RAMProgram r} {ansBudget : spec.Domain → ℕ} {memOK : Finset ℕ → Prop}
    {post post' : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (himp : ∀ out snap', post out snap' → post' out snap')
    (h : RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post snap bs) :
    RAMPhaseHaltsStepAt spec w p T Q S ansBudget memOK post' snap bs :=
  let ⟨c₀, hload, hrun⟩ := h; ⟨c₀, hload, ramRunHaltsAt_mono_post spec himp hrun⟩

theorem shortAnsNonemptyAt_sessPrim {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAnsBudget ℓ) := fun pq =>
  let ⟨a, ha⟩ := OracleComp.support_nonempty
    (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam pq)
  ⟨a, sessPrimImpl_shortAnsAt ℓ Pt hPt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam pq a ha⟩

theorem shortAnsNonemptyAt_ptPrf {Pt : Type} [BitCodec Pt] :
    ShortAnsNonemptyAt (PtPrfGA Pt) ptPrfAnsBudget :=
  fun q => ⟨0#256, ptPrf_shortAnsAt_all q 0#256⟩

theorem shortAnsNonemptyAt_sessGA (ℓ : ℕ) {nAns : ℕ} (hnAns : 1 ≤ nAns) :
    ShortAnsNonemptyAt (SessGA ℓ) (fun _ => nAns) := by
  rintro ((((q | q) | q) | q) | q) <;> (
    refine ⟨none, ?_⟩
    unfold Computational.Proofs.WordRAM.Link.NativePhaseReloc.ShortAnsAt
    simp only [BitCodec.encode, List.length_cons, List.length_append, List.length_nil]
    omega)

@[expose] def InvSessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ qFuel B : ℕ) (σ : Ty S₀) (n : ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  InvN w enc HB Δ qFuel σ n snap s ∧ ∀ a ∈ snap.touched, a < B

@[expose] def Inv1SessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ q₁ q₂ B : ℕ) (σ : Ty S₀) (n : ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  Inv1N w enc HB Δ q₁ q₂ σ n snap s ∧ ∀ a ∈ snap.touched, a < B

@[expose] def Inv2SessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ q₁ q₂ B : ℕ) (σ : Ty S₀) (n : ℕ) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  Inv2N w enc HB Δ q₁ q₂ σ n snap s ∧ ∀ a ∈ snap.touched, a < B

@[expose] def InvPSessT {S₀ : Sig} (w : ℕ) (enc : (b : S₀.Base) → S₀.den b → List Bool)
    (HB Δ q₁ q₂ B : ℕ) (π σ : Ty S₀) (snap : RAMSnapshot numRegs) (pv : π.denote)
    (s : σ.denote) : Prop :=
  InvPN w enc HB Δ q₁ q₂ π σ snap pv s ∧ ∀ a ∈ snap.touched, a < B

/-! ## §3. Challenger-Level `< B` Touched Closers (`nativeRC` & `nativeRC2`) -/

private theorem hb_add_le_hmax {HB Δ m a b : ℕ} (hΔ : a + b ≤ Δ) :
    HB + a + b ≤ Hmax HB Δ m := by
  have : Δ ≤ (m + 2) * Δ := Nat.le_mul_of_pos_left _ (by omega)
  change HB + a + b ≤ HB + (m + 2) * Δ; omega

private theorem hp_add_le_hmax {HB Δ m k hp a b : ℕ}
    (hHp : hp ≤ HB + (m - k + 1) * Δ) (hk : k ≤ m) (hΔ : a + b ≤ Δ) :
    hp + a + b ≤ Hmax HB Δ m := by
  have : (m - k + 1) * Δ + Δ ≤ (m + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  change hp + a + b ≤ HB + (m + 2) * Δ; omega

private theorem hp_add2_le_hmax {HB Δ m k hp a b : ℕ}
    (hHp : hp ≤ HB + (m - k + 1) * Δ) (hk : k ≤ m) (hΔ : a + b + 2 ≤ Δ) :
    hp + a + b + 2 ≤ Hmax HB Δ m := by
  have : (m - k + 1) * Δ + Δ ≤ (m + 2) * Δ := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  change hp + a + b + 2 ≤ HB + (m + 2) * Δ; omega

section NativeRC1Touched

variable {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
  {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
  {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut out : Ty S₀}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
  (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
  {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
  {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
  (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S₀)
  (FB HB dst xI xS xF Δ qFuel : ℕ)

local notation "RC1" => nativeRC E EC R cc FB HB dst xI xS xF

theorem nativeRC_init_touched_lt
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B) (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.init)) (hΔ : cc.tD + (B_mul * R.init.cost + xI) ≤ Δ)
    {x : rIn.denote} {bs : List Bool} {β : Type} {mapOut : (Ty.prod aIn R.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOK I w M enc (RC1).init (compilePhase w E EC (RC1).init R.init) (compLen E EC R.init)
      (B_mul * R.init.cost + xI) (RAMSnapshot.empty numRegs) bs (.prod aIn R.σ) (.cons x .nil)
      mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → rIn.denote → Prop} (hx : InD bs x)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC1).init R.init) 1
      (cc.desLen rIn) HB cc.tD rIn InD)
    {Pser : aIn.denote → Prop} {Out : List Bool → aIn.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.init (.cons x .nil)), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC1).init R.init)
      (1 + cc.desLen rIn + 5 + compLen E EC R.init + 7 + 2) (cc.serLen aIn) 0
      (Hmax HB Δ qFuel) cc.tS aIn Pser (fun _ => True) Out)
    {XI : Env [rIn] → ℕ} (hXI : XI (.cons x .nil) ≤ xI)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) XI R.init)
    (hfits : compFitsW w enc Ans R.init (.cons x .nil))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRedB B_mul w E EC R RC1).initP
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC1).init hgen le_rfl
  exact initPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) cc FB HB dst
    (compReq E EC R.init) (Hmax HB Δ qFuel) xI (compLen E EC R.init) (B_mul * R.init.cost + xI)
    hB _ hlB R.init hDS hWH hL (hb_add_le_hmax hΔ)
    hin hx hDes hPG hser ((htime _).trans (Nat.add_le_add_left hXI _)) hfits hok fuel hdstB hmem'

theorem nativeRC_handle_touched_lt
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B) (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.handle))
    (hΔ : cc.tD + (B_mul * R.handle.cost + xS) ≤ Δ)
    {n : ℕ} (hn : n < qFuel) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R.σ.denote}
    (hinvT : InvSessT w enc HB Δ qFuel B R.σ (n + 1) snap s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (RC1).step (compilePhase w E EC (RC1).step R.handle)
      (compLen E EC R.handle) (B_mul * R.handle.cost + xS) snap bs R.handle (.cons s (.cons q .nil))
      mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC1).step R.handle) 0
      (cc.desLen Cd.Q) HB cc.tD Cd.Q InD)
    {Pser : Cd.R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → Cd.R.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.handle (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC1).step R.handle)
      (cc.desLen Cd.Q + 5 + compLen E EC R.handle + 7 + 2) (cc.serLen Cd.R) 0
      (Hmax HB Δ qFuel) cc.tS Cd.R Pser Extra Out)
    {XS : Env [R.σ, Cd.Q] → ℕ} (hXS : XS (.cons s (.cons q .nil)) ≤ xS)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.handle) (compLen E EC R.handle) (compReq E EC R.handle) XS R.handle)
    (hfits : compFitsW w enc Ans R.handle (.cons s (.cons q .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRedB B_mul w E EC R RC1).handleP fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC1).step hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  exact handlePCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) cc FB HB dst
    (compReq E EC R.handle) (Hmax HB Δ qFuel) xS (compLen E EC R.handle) (B_mul * R.handle.cost + xS)
    hB _ hlB R.handle hDS hsnap_tch hWH hL hHp1 (hp_add_le_hmax hHp2 (by omega) hΔ)
    hin hq hDes hExtra_pre hExtra_load hPG hser
    ((htime _).trans (Nat.add_le_add_left hXS _)) hfits hok fuel hdstB hmem'

theorem nativeRC_finish_touched_lt
    (hB : Hmax HB Δ qFuel + cc.tS ≤ B) (hWH : Fits w (Hmax HB Δ qFuel + cc.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R.finish))
    (hΔ : cc.tD + (B_mul * R.finish.cost + xF) ≤ Δ)
    {n : ℕ} (hn : n ≤ qFuel) {snap : RAMSnapshot numRegs} {s : R.σ.denote} {b : aOut.denote}
    (hinvT : InvSessT w enc HB Δ qFuel B R.σ n snap s)
    {bs : List Bool} {β : Type} {mapOut : out.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (RC1).fin (compilePhase w E EC (RC1).fin R.finish)
      (compLen E EC R.finish) (B_mul * R.finish.cost + xF) snap bs R.finish (.cons s (.cons b .nil))
      mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → aOut.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC1).fin R.finish) 0
      (cc.desLen aOut) HB cc.tD aOut InD)
    {Pser : out.denote → Prop} {Out : List Bool → out.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R.finish (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC1).fin R.finish)
      (cc.desLen aOut + 5 + compLen E EC R.finish + 3 + 2) (cc.serLen out) 0
      (Hmax HB Δ qFuel) cc.tS out Pser (fun _ => True) Out)
    {XF : Env [R.σ, aOut] → ℕ} (hXF : XF (.cons s (.cons b .nil)) ≤ xF)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R.finish) (compLen E EC R.finish) (compReq E EC R.finish) XF R.finish)
    (hfits : compFitsW w enc Ans R.finish (.cons s (.cons b .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRedB B_mul w E EC R RC1).finishP fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC1).fin hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  exact finishPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) cc FB HB dst
    (compReq E EC R.finish) (Hmax HB Δ qFuel) xF (compLen E EC R.finish) (B_mul * R.finish.cost + xF)
    hB _ hlB R.finish hDS hsnap_tch hWH hL hHp1 (hp_add_le_hmax hHp2 hn hΔ)
    hin hb_in hDes hPG hser ((htime _).trans (Nat.add_le_add_left hXF _)) hfits hok fuel hdstB hmem'

end NativeRC1Touched

section NativeRC2Touched

variable {S₀ : Sig} {O : Ops S₀} {ι ιW κ : Type}
  {T : OracleSpec ι} {I : Iface S₀ T} {W_chal : OracleSpec ιW}
  {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn aIn aOut ch rIn2 out : Ty S₀}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
  (e : WireIso (wireSpec I) W_chal) (ansW : W_chal.Domain → ℕ)
  {B_mul B w : ℕ} {M : RAMMacros} {enc : (b : S₀.Base) → S₀.den b → List Bool}
  {Ans : AnsPred I} (E : ExtCode O) (EC : ExtCodeC O I)
  (R₂ : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
  (ccI ccP ccC ccR ccO ccF : CodecCode S₀)
  (FB HB dst xI xP xC xR xO xF Δ q₁ q₂ : ℕ)

local notation "RC2" => nativeRC2 E EC R₂ ccI ccP ccC ccR ccO ccF FB HB dst xI xP xC xR xO xF
local notation "H2" => Hmax HB Δ (q₁ + q₂ + 1)

theorem nativeRC2_init_touched_lt
    (hB : H2 + ccI.tS ≤ B) (hWH : Fits w (H2 + ccI.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.init)) (hΔ : ccI.tD + (B_mul * R₂.init.cost + xI) ≤ Δ)
    {x : rIn.denote} {bs : List Bool} {β : Type} {mapOut : (Ty.prod aIn R₂.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOK I w M enc (RC2).init (compilePhase w E EC (RC2).init R₂.init) (compLen E EC R₂.init)
      (B_mul * R₂.init.cost + xI) (RAMSnapshot.empty numRegs) bs (.prod aIn R₂.σ) (.cons x .nil)
      mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → rIn.denote → Prop} (hx : InD bs x)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).init R₂.init)
      1 (ccI.desLen rIn) HB ccI.tD rIn InD)
    {Pser : aIn.denote → Prop} {Out : List Bool → aIn.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.init (.cons x .nil)), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).init R₂.init)
      (1 + ccI.desLen rIn + 5 + compLen E EC R₂.init + 7 + 2) (ccI.serLen aIn) 0
      H2 ccI.tS aIn Pser (fun _ => True) Out)
    {XI : Env [rIn] → ℕ} (hXI : XI (.cons x .nil) ≤ xI)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.init) (compLen E EC R₂.init) (compReq E EC R₂.init) XI R₂.init)
    (hfits : compFitsW w enc Ans R₂.init (.cons x .nil))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRed2B B_mul w E EC R₂ RC2).initP
          fuel (RAMSnapshot.empty numRegs) bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC2).init hgen le_rfl
  exact initPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccI FB HB dst
    (compReq E EC R₂.init) H2 xI (compLen E EC R₂.init) (B_mul * R₂.init.cost + xI)
    hB _ hlB R₂.init hDS hWH hL (hb_add_le_hmax hΔ)
    hin hx hDes hPG hser ((htime _).trans (Nat.add_le_add_left hXI _)) hfits hok fuel hdstB hmem'

theorem nativeRC2_pre_touched_lt
    (hB : H2 + ccP.tS ≤ B) (hWH : Fits w (H2 + ccP.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.handlePre))
    (hΔ : ccP.tD + (B_mul * R₂.handlePre.cost + xP) + 2 ≤ Δ)
    {n : ℕ} (hn : n < q₁) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R₂.σ.denote}
    (hinvT : Inv1SessT w enc HB Δ q₁ q₂ B R₂.σ (n + 1) snap s)
    {bs : List Bool} {β : Type}
    {mapOut : (Ty.sum (.prod Cd.R R₂.σ) (.prod ch (.prod R₂.π R₂.σ))).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (RC2).pre (compilePhase w E EC (RC2).pre R₂.handlePre)
      (compLen E EC R₂.handlePre) (B_mul * R₂.handlePre.cost + xP) snap bs R₂.handlePre
      (.cons s (.cons q .nil)) mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).pre R₂.handlePre)
      0 (ccP.desLen Cd.Q) HB ccP.tD Cd.Q InD)
    {Pser : (Ty.sum Cd.R ch).denote → Prop} {Out : List Bool → (Ty.sum Cd.R ch).denote → Prop}
    (hPGL : ∀ r s',
      .inl (r, s') ∈ gsupp I Ans (wireEval R₂.handlePre (.cons s (.cons q .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s',
      .inr (c, pv, s') ∈ gsupp I Ans (wireEval R₂.handlePre (.cons s (.cons q .nil))) →
        Pser (.inr c))
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).pre R₂.handlePre)
      (ccP.desLen Cd.Q + 5 + compLen E EC R₂.handlePre + 15 + 2)
      (ccP.serLen (.sum Cd.R ch)) 0 H2 ccP.tS (.sum Cd.R ch) Pser (fun _ => True) Out)
    {XP : Env [R₂.σ, Cd.Q] → ℕ} (hXP : XP (.cons s (.cons q .nil)) ≤ xP)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.handlePre) (compLen E EC R₂.handlePre) (compReq E EC R₂.handlePre)
      XP R₂.handlePre)
    (hfits : compFitsW w enc Ans R₂.handlePre (.cons s (.cons q .nil))) (fuel : ℕ) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRed2B B_mul w E EC R₂ RC2).handlePreP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC2).pre hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  exact prePCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccP FB HB dst
    (compReq E EC R₂.handlePre) H2 xP (compLen E EC R₂.handlePre) (B_mul * R₂.handlePre.cost + xP)
    hB _ hlB R₂.handlePre hDS hsnap_tch hWH hL hHp1 (hp_add2_le_hmax hHp2 (by omega) hΔ)
    hin hq hDes hPGL hPGR hser ((htime _).trans (Nat.add_le_add_left hXP _)) hfits hok fuel hmem'

theorem nativeRC2_cd_touched_lt
    (hB : H2 + ccC.tS ≤ B) (hWH : Fits w (H2 + ccC.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.chDone))
    (hΔ : ccC.tD + (B_mul * R₂.chDone.cost + xC) ≤ Δ)
    {n : ℕ} (hn : n ≤ q₁) {snap : RAMSnapshot numRegs} {s : R₂.σ.denote} {b : aOut.denote}
    (hinvT : Inv1SessT w enc HB Δ q₁ q₂ B R₂.σ n snap s)
    {bs : List Bool} {β : Type} {mapOut : ch.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (RC2).cd (compilePhase w E EC (RC2).cd R₂.chDone)
      (compLen E EC R₂.chDone) (B_mul * R₂.chDone.cost + xC) snap bs R₂.chDone
      (.cons s (.cons b .nil)) mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → aOut.denote → Prop} (hb_in : InD bs b)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).cd R₂.chDone)
      0 (ccC.desLen aOut) HB ccC.tD aOut InD)
    {Pser : ch.denote → Prop} {Out : List Bool → ch.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.chDone (.cons s (.cons b .nil))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).cd R₂.chDone)
      (ccC.desLen aOut + 5 + compLen E EC R₂.chDone + 4 + 2) (ccC.serLen ch) 0
      H2 ccC.tS ch Pser (fun _ => True) Out)
    {XC : Env [R₂.σ, aOut] → ℕ} (hXC : XC (.cons s (.cons b .nil)) ≤ xC)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.chDone) (compLen E EC R₂.chDone) (compReq E EC R₂.chDone) XC R₂.chDone)
    (hfits : compFitsW w enc Ans R₂.chDone (.cons s (.cons b .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRed2B B_mul w E EC R₂ RC2).chDoneP fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC2).cd hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  exact cdPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccC FB HB dst
    (compReq E EC R₂.chDone) H2 xC (compLen E EC R₂.chDone) (B_mul * R₂.chDone.cost + xC)
    hB _ hlB R₂.chDone hDS hsnap_tch hWH hL hHp1 (hp_add_le_hmax hHp2 (by omega) hΔ)
    hin hb_in hDes hPG hser ((htime _).trans (Nat.add_le_add_left hXC _)) hfits hok fuel hdstB hmem'

theorem nativeRC2_res_touched_lt
    (hB : H2 + ccR.tS ≤ B) (hWH : Fits w (H2 + ccR.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.resume)) (hdst : 2 < dst)
    (hΔ : ccR.tD + (B_mul * R₂.resume.cost + xR) ≤ Δ)
    {snap : RAMSnapshot numRegs} {pv : R₂.π.denote} {s : R₂.σ.denote} {y : rIn2.denote}
    (hinvT : InvPSessT w enc HB Δ q₁ q₂ B R₂.π R₂.σ snap pv s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R₂.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (RC2).res (compilePhase w E EC (RC2).res R₂.resume)
      (compLen E EC R₂.resume) (B_mul * R₂.resume.cost + xR) snap bs R₂.resume
      (.cons s (.cons pv (.cons y .nil))) mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → rIn2.denote → Prop} (hy : InD bs y)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).res R₂.resume)
      0 (ccR.desLen rIn2) HB ccR.tD rIn2 InD)
    {Pser : Cd.R.denote → Prop} {Out : List Bool → Cd.R.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.resume (.cons s (.cons pv (.cons y .nil)))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).res R₂.resume)
      (ccR.desLen rIn2 + 11 + compLen E EC R₂.resume + 7 + 2) (ccR.serLen Cd.R) 0
      H2 ccR.tS Cd.R Pser (fun _ => True) Out)
    {XR : Env [R₂.σ, R₂.π, rIn2] → ℕ} (hXR : XR (.cons s (.cons pv (.cons y .nil))) ≤ xR)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.resume) (compLen E EC R₂.resume) (compReq E EC R₂.resume) XR R₂.resume)
    (hfits : compFitsW w enc Ans R₂.resume (.cons s (.cons pv (.cons y .nil))))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRed2B B_mul w E EC R₂ RC2).resumeP fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC2).res hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _, _, hSt2, _, _⟩, hsnap_tch⟩ := hinvT
  have hH := hp_add_le_hmax hHp2 (by omega) hΔ
  exact resPCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccR FB HB dst
    (compReq E EC R₂.resume) H2 xR (compLen E EC R₂.resume) (B_mul * R₂.resume.cost + xR)
    hB _ hlB R₂.resume hDS hsnap_tch hWH hL hdst hHp1 (by omega) hH
    hin hy hDes hPG hser ((htime _).trans (Nat.add_le_add_left hXR _)) hfits hok fuel hdstB hmem'

theorem nativeRC2_post_touched_lt
    (hB : H2 + ccO.tS ≤ B) (hWH : Fits w (H2 + ccO.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.handlePost))
    (hΔ : ccO.tD + (B_mul * R₂.handlePost.cost + xO) ≤ Δ)
    {n : ℕ} (hn : n < q₂) {q : Cd.Q.denote} {snap : RAMSnapshot numRegs} {s : R₂.σ.denote}
    (hinvT : Inv2SessT w enc HB Δ q₁ q₂ B R₂.σ (n + 1) snap s)
    {bs : List Bool} {β : Type} {mapOut : (Ty.prod Cd.R R₂.σ).denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (RC2).post (compilePhase w E EC (RC2).post R₂.handlePost)
      (compLen E EC R₂.handlePost) (B_mul * R₂.handlePost.cost + xO) snap bs R₂.handlePost
      (.cons s (.cons q .nil)) mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → Cd.Q.denote → Prop} (hq : InD bs q)
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).post R₂.handlePost)
      0 (ccO.desLen Cd.Q) HB ccO.tD Cd.Q InD)
    {Pser : Cd.R.denote → Prop} {Extra : RAMCfg numRegs → Prop}
    {Out : List Bool → Cd.R.denote → Prop}
    (hExtra_pre : ∀ c, Extra c → Extra (execs serPreCode c))
    (hExtra_load : ∀ c, Repr w enc HB (c.data.regs regHp) c.data.mem Cd.Q q (c.data.mem (FB + 1)) →
      HB ≤ c.data.regs regHp → Extra (execs (pairLoadCode dst) c))
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.handlePost (.cons s (.cons q .nil))), Pser v.1)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).post R₂.handlePost)
      (ccO.desLen Cd.Q + 5 + compLen E EC R₂.handlePost + 7 + 2) (ccO.serLen Cd.R) 0
      H2 ccO.tS Cd.R Pser Extra Out)
    {XO : Env [R₂.σ, Cd.Q] → ℕ} (hXO : XO (.cons s (.cons q .nil)) ≤ xO)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.handlePost) (compLen E EC R₂.handlePost) (compReq E EC R₂.handlePost)
      XO R₂.handlePost)
    (hfits : compFitsW w enc Ans R₂.handlePost (.cons s (.cons q .nil)))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRed2B B_mul w E EC R₂ RC2).handlePostP
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC2).post hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  exact handlePCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccO FB HB dst
    (compReq E EC R₂.handlePost) H2 xO (compLen E EC R₂.handlePost) (B_mul * R₂.handlePost.cost + xO)
    hB _ hlB R₂.handlePost hDS hsnap_tch hWH hL hHp1 (hp_add_le_hmax hHp2 (by omega) hΔ)
    hin hq hDes hExtra_pre hExtra_load hPG hser
    ((htime _).trans (Nat.add_le_add_left hXO _)) hfits hok fuel hdstB hmem'

theorem nativeRC2_fin_touched_lt
    (hB : H2 + ccF.tS ≤ B) (hWH : Fits w (H2 + ccF.tS))
    (hL : LayoutOK FB HB dst (compReq E EC R₂.finish)) (hdst : 2 < dst)
    (hΔ : ccF.tD + (B_mul * R₂.finish.cost + xF) ≤ Δ)
    {n : ℕ} (hn : n ≤ q₂) {snap : RAMSnapshot numRegs} {s : R₂.σ.denote}
    {b : aOut.denote} {y : rIn2.denote}
    (hinvT : Inv2SessT w enc HB Δ q₁ q₂ B R₂.σ n snap s)
    {bs : List Bool} {β : Type} {mapOut : out.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hDS : DesSerOKG I w M enc Ans (RC2).fin (compilePhase w E EC (RC2).fin R₂.finish)
      (compLen E EC R₂.finish) (B_mul * R₂.finish.cost + xF) snap bs R₂.finish
      (.cons s (.cons b (.cons y .nil))) mapOut Rel)
    (hin : InOK w HB bs) {InD : List Bool → (Ty.prod aOut rIn2).denote → Prop} (hby : InD bs (b, y))
    (hDes : DesOKT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).fin R₂.finish)
      0 (ccF.desLen (.prod aOut rIn2)) HB ccF.tD (.prod aOut rIn2) InD)
    {Pser : out.denote → Prop} {Out : List Bool → out.denote → Prop}
    (hPG : ∀ v ∈ gsupp I Ans (wireEval R₂.finish (.cons s (.cons b (.cons y .nil)))), Pser v)
    (hser : SerNatOKPT (spec := wireSpec I) w M enc (compilePhase w E EC (RC2).fin R₂.finish)
      (ccF.desLen (.prod aOut rIn2) + 11 + compLen E EC R₂.finish + 3 + 2)
      (ccF.serLen out) 0 H2 ccF.tS out Pser (fun _ => True) Out)
    {XF : Env [R₂.σ, aOut, rIn2] → ℕ} (hXF : XF (.cons s (.cons b (.cons y .nil))) ≤ xF)
    (hgen : GenOKCHT (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) w M enc Ans B_mul
      (compileComp w E EC R₂.finish) (compLen E EC R₂.finish) (compReq E EC R₂.finish) XF R₂.finish)
    (hfits : compFitsW w enc Ans R₂.finish (.cons s (.cons b (.cons y .nil))))
    (fuel : ℕ) (hdstB : FB + dst < B := by omega) :
    ∀ {outBits : List Bool} {c_end : RAMCfg numRegs},
      some (outBits, c_end) ∈ supportWhere (ShortAnsAt W_chal ansW)
        (ramRunPhase (spec := W_chal) w M (compileRed2B B_mul w E EC R₂ RC2).finishP fuel snap bs) →
      ∀ a ∈ c_end.touched, a < B := fun hmem => by
  apply touched_wireIso_sess e ansW (fun hmem' => ?_) hmem
  obtain ⟨hlB, time, htime, hok⟩ := compilePhase_compOKGHT_of_genOKCHT_sess (RC2).fin hgen le_rfl
  obtain ⟨⟨hHp1, hHp2, _⟩, hsnap_tch⟩ := hinvT
  exact fin2PCN_touched_where (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) ccF FB HB dst
    (compReq E EC R₂.finish) H2 xF (compLen E EC R₂.finish) (B_mul * R₂.finish.cost + xF)
    hB _ hlB R₂.finish hDS hsnap_tch hWH hL hdst hHp1 (hp_add_le_hmax hHp2 (by omega) hΔ)
    hin hby hDes hPG hser ((htime _).trans (Nat.add_le_add_left hXF _)) hfits hok fuel hdstB hmem'

end NativeRC2Touched

@[expose] def sessionBankSize (w : ℕ) : ℕ := 2 ^ (w - 4)

theorem sessionRAMTimeMax_four_mul_lt_bankSize {ℓ w n qep q : ℕ}
    (hw64 : 64 ≤ w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    4 * (2 * sessionRAMTimeMax ℓ qep q n + n + 2) < sessionBankSize w := by
  unfold RAMWidthOK at hW
  have hp : (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) < 2 ^ w :=
    Nat.lt_pow_of_log_lt (by decide : 1 < 2) (by omega)
  have h1024 : 1024 ≤ sessionRAMTimeMax ℓ qep q n := by
    unfold sessionRAMTimeMax ramTime ramTimeK ramQueryIOK ramTime0; omega
  have hM : 65 * (2 * sessionRAMTimeMax ℓ qep q n + n + 1) ≤
      (2 * sessionRAMTimeMax ℓ qep q n + n + 1) * (w + 1) := by
    rw [Nat.mul_comm 65]; exact Nat.mul_le_mul_left _ (by omega)
  have hpow : 2 ^ w = 16 * sessionBankSize w := by
    unfold sessionBankSize; rw [show w = (w - 4) + 4 by omega, Nat.pow_add, Nat.mul_comm]; rfl
  omega

end SessionDesSampQueries

/-! ## §4. Machine-Checked Regime A (`w = 64, q = 138`) `> 4×` Slack Witness -/

section SatisfiabilityWitnesses

theorem sessionTouched_witness_regimeA_w64 :
    let w := 64
    let ℓ := 1024
    let qep := 138
    let q := 138
    let n := 2 ^ 20
    let B := Hmax (spkSessHB n) (spkSessDelta ℓ q n) q + spkSessTS ℓ
    let S_sess := 2 * sessionRAMTimeMax ℓ qep q n + n + 2
    RAMWordWindow w ∧ q = 138 ∧ 2 * (q + 1) + 25002 < 2 ^ 32 ∧ sessionWireMin ≤ n ∧
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n ∧
    LayoutOK spkSessFB (spkSessHB n) spkSessDst 1024 ∧
    NatWidthOK w (spkSessHB n) (spkSessDelta ℓ q n) q (spkSessTS ℓ) ∧
    4 * B < S_sess ∧ 4 * S_sess < sessionBankSize w ∧ 16 * B < sessionBankSize w := by
  have hl139 : Nat.log 2 139 = 7 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).2 ⟨by decide, by decide⟩
  have hl138 : Nat.log 2 138 = 7 :=
    (Nat.log_eq_iff (Or.inr ⟨by decide, by decide⟩)).2 ⟨by decide, by decide⟩
  have hMax_eq : sessionRAMTimeMax 1024 138 138 (2 ^ 20) =
      ramTime (2 ^ 12 * 141 ^ 2 * (25000 + (7 + 1)) +
        (2 ^ 24 * 141 + 2 ^ 10 * 141 ^ 2 + 2 ^ 12 * 141 * (7 + 1)) +
        min (2 ^ 12 * 141 ^ 2 * (25000 + (7 + 1)))
          (2 ^ 14 * 141 ^ 2 + 2 ^ 15 * 141 * (25000 + (7 + 1))) +
        min (2 ^ 10 * 139 ^ 2 + 2 ^ 9 * 25000 * 139 + 2 ^ 8 * 139 * (7 + 1))
          (139 * (64 * (1024 + 512) + 64 * (7 + 1) + 64 * (7 + 1) + 2 ^ 9 * 25000)) +
        16 * 140) 140 (2 ^ 20) := by
    unfold sessionRAMTimeMax fsRatchetCostBudgetN ratchetCostBudgetN ratchetFsAdapterBudgetN
      spkHopBudgetN spkLeakRedUBudgetN maxForwardJumps
    rw [show 138 + 2 + 1 = 141 from rfl, show 138 + 1 = 139 from rfl,
      show 138 + 2 = 140 from rfl, hl139, hl138]
  have hW : RAMWidthOK 64 (2 * sessionRAMTimeMax 1024 138 138 (2 ^ 20)) (2 ^ 20) := by
    unfold RAMWidthOK; rw [hMax_eq]; unfold ramTime ramTimeK ramQueryIOK ramTime0
    exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (by decide) (by decide))
  refine ⟨⟨by decide, by decide⟩, rfl, by decide, by unfold sessionWireMin; decide, hW,
    ⟨by decide, by unfold spkSessHB; decide, by unfold spkSessFB spkSessDst spkSessHB; decide⟩,
    ⟨by decide, by
      unfold Fits Hmax spkSessHB spkSessDelta spkSessTS
        Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessRespCap
      decide⟩,
    by
      rw [hMax_eq]
      unfold ramTime ramTimeK ramQueryIOK ramTime0 Hmax spkSessHB spkSessDelta spkSessTS
        Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessRespCap
      decide,
    sessionRAMTimeMax_four_mul_lt_bankSize (by decide : 64 ≤ 64) hW,
    by
      unfold sessionBankSize Hmax spkSessHB spkSessDelta spkSessTS
        Computational.Proofs.WordRAM.Session.SpkSessQuery.spkSessRespCap
      decide⟩

end SatisfiabilityWitnesses

end Computational.Proofs.WordRAM.Session.SessionTouchedClose
