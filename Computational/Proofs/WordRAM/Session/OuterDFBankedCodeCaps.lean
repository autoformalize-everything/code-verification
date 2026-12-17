/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Link.TransducerLink2  -- proof-setup: allow-public-import advQuerySitesAux appears in OuterDFTransducerCodeCaps
public import Computational.Proofs.WordRAM.Native.SessLayPt  -- proof-setup: allow-public-import ptBitsOf appears in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import compileDynFig8Red, dynFig8CompiledReds, and dynSessionRAMReds appear in exported signatures
public import Computational.Proofs.WordRAM.Session.PrependConstIds  -- proof-setup: allow-public-import prependDescBitsCap appears in OuterDFTransducerCodeCaps.descBits_prepend_lt
public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes appears in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.OuterDFRedNodes  -- proof-setup: allow-public-import SrcNodesLe bounds appear in exported code-cap theorems
public import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps  -- proof-setup: allow-public-import pureCodeCapB, fsCodeCapOpB, and fig8CodeCapOpB appear in exported theorems
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble
import Computational.Proofs.WordRAM.Compile.CodeSizeComp
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.CompileSimOn
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSamp
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.FsExtCode
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase
import Computational.Proofs.WordRAM.Session.OuterDFSliceInst
import Computational.Proofs.WordRAM.Session.SessCoinCapsLib
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SessStaticOKGeneric
import Computational.Proofs.WordRAM.Session.SimDynCodeSums
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# `OuterDF` (DeliverForge) Transducer Code Caps (`Session/OuterDFBankedCodeCaps`)

**Not trusted.** Structural code-size, `descBits`, register, and query-site caps for the
seven compiled dynamic `OuterDF` reduction families (`#53–#59`) of `dynOuterDFCompiled`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (Fig8DFG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec OracleRAMTransducer RAMInstr RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec IdKey Iface Ops Sig Ty Var
  atomicCurveCheckOps atomicFig8Ops atomicPtDecOps atomicPureOps atomicSessionOps atomicSig
  atomicSpqrKemOps bits ckaTargetIface fig8SmCodecDF fig8SmIfaceDF fsaeadHeaderIface
  prngTargetIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps

export Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (pureCodeCapB fsCodeCapOpB
  fig8CodeCapOpB)

open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed WireBij guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum sessTbl sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps ExtWOp RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CompCompile (compReq)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compEMF_extWOp_K compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryL QueryR QueryW
  asmExtLC asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (advQuerySitesAux)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT defaultIdKey dynExtOps dynInTy
  elimDynComp elimDynExpr elimDynRed instDynComp instDynExpr instDynRed pureOpLiftFig8)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynBCka dynBCkaU dynBPrng dynBPrngU
  dynChallSimDF dynFig8SingleRed dynPureAuxBind dynPureAuxInit mkInitOnlyDynRed
  redOps_dynFig8SingleRed)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynBFs dynBFsExt_inst dynBFsU
  dynBFsUExt_inst redOps_elimDynRed_of_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (compileDynOuterDFRed
  dynFig8SmDFCodecCode dynOuterDFCompiled mkDynOuterDFRedParams)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compNodes_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbFig8)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (dfChalQC fig8CapNat fsCapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv compileRedB_reSampR
  compileSessAdv dropSamplePtC fig8ToSessOps inlOpsC inlOpsE isSamplePt liftSessBaseRed noSamp
  ptStbl reSampEC sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessQueryCodeOfChal mkSessRedParams
  reSampEC_sessBaseExtCodeC_eq reSampQC sessBaseExtCodeC sessBaseSampCode_L sessBaseSampCode_W
  sessPureExtCode sessPureExtCode_extL)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_dropSamplePtC_eq'
  compNodes_reSampC_eq exprNodes_inlOpsE_eq fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (aSortDesLen ckaSessQueryCode_queryL
  ckaSessQueryCode_queryR ckaSessQueryCode_queryW clampQueryCode clampQueryCode_queryW
  compileComp_clampQueryCode_eq compileRedB_clampQueryCode_eq compReq_clampQueryCode_eq
  dfSessQueryCode_queryL dfSessQueryCode_queryW fig8SmDFCodecCode_small fig8SmDFDesLen_le
  fig8SmSerLen_le fig8SmallHmacOpB nativeRC_pcCaps prngSessQueryCode_queryL
  prngSessQueryCode_queryR prngSessQueryCode_queryW reSamp_liftFig8_queriesIn_small
  sLayPtDesLen_eq sLayPtPlainLen sessSmallTag sp_fig8SmDFQDesCode sp_phaseDesCode)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8HB fig8TS fig8_hWidth
  fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fsSessQueryCode_tight
  fsSessQueryCode_tight_queryL fsSessQueryCode_tight_queryR fsSessQueryCode_tight_queryW)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaWireBij fig8SmDFWireBij prngWireBij)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFAnsCap fsAnsCap sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitPhase (nativeRC_reSampR)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps (
  v1SessionRedsHaltedClamped_B_cka_capOps v1SessionRedsHaltedClamped_B_cka_u_capOps
  v1SessionRedsHaltedClamped_B_fs_capOps v1SessionRedsHaltedClamped_B_fs_u_capOps
  v1SessionRedsHaltedClamped_B_prng_capOps v1SessionRedsHaltedClamped_B_prng_u_capOps
  v1SessionRedsHaltedClamped_challSimDF_capOps)
open Computational.Proofs.WordRAM.Session.OuterDFSliceInst (dfSessQueryCode_opCap_queryR
  outerDFDelta outerDFTD outerDFTS outerDFXF outerDFXI outerDFXS outerDF_hWidth outerDst outerFB
  outerHB outerPhaseCostCap)
open Computational.Proofs.WordRAM.Session.PrependConstIds (prependDescBitsCap)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_liftC_le compLitW_reSampC
  compLitW_renameM sessTbl_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (ckaPrngAnsCap ckaSessQueryCode_opCap
  dfSessQueryCode_opCap fsSessQueryCode_opCap mkSessQueryCodeOfChal_opCap prngSessQueryCode_opCap
  sessOpAnsCap sessOpAnsCap_le_primCap sessOpOfBaseTag)
open Computational.Proofs.WordRAM.Session.SessStaticOKGeneric (compileRedB_sessStaticOK_of)
open Computational.Proofs.WordRAM.Session.SimDynCodeSums (compLitW_dropSamplePtC_f8
  compNodes_guardQ_le_local compNodes_liftC_renameM compNodes_liftE_op_le gRedBounded_src_sums
  sessTbl_post_nodes_le4)
open Computational.Proofs.WordRAM.Session.SpkExtCode (nativeRC)

/-! ## §1. Transducer Code-Size, `descBits`, & Query-Site Caps -/

/-- Complete structural `SessAdv1Spec` code-size, description-bit, register, and
query-site caps for a compiled dynamic `Fig8` `OracleRAMTransducer`. -/
structure OuterDFTransducerCodeCaps (T : OracleRAMTransducer) : Prop where
  r_eq : T.r = 16
  r_bounds : 6 ≤ T.r ∧ T.r ≤ 256
  progLen_le : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42
  descBits_le : T.descBits ≤ 2 ^ 55
  descBits_lt_dComp : T.descBits < 2 ^ 58
  descBits_prepend_lt : 6 * T.descBits + prependDescBitsCap < 2 ^ 64
  querySites_lt :
    (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
    (advQuerySitesAux 0 T.finishP).length < 2 ^ 64

/-- Build `OuterDFTransducerCodeCaps` from the four primitive caps. -/
theorem OuterDFTransducerCodeCaps.mk' {T : OracleRAMTransducer} (hr : T.r = 16)
    (hp : T.initP.length + T.handleP.length + T.finishP.length ≤ 2 ^ 42)
    (hd : T.descBits ≤ 2 ^ 55)
    (hq : (advQuerySitesAux 0 T.initP).length < 2 ^ 64 ∧
      (advQuerySitesAux 0 T.handleP).length < 2 ^ 64 ∧
      (advQuerySitesAux 0 T.finishP).length < 2 ^ 64) : OuterDFTransducerCodeCaps T := by
  have hpc : prependDescBitsCap = 65536 := rfl
  exact ⟨hr, ⟨by omega, by omega⟩, hp, hd, by omega, by rw [hpc]; omega, hq⟩

/-- `advQuerySitesAux` never exceeds the instruction count of `xs`. -/
theorem advQuerySitesAux_length_le {r : ℕ} :
    ∀ (pc : ℕ) (xs : List (RAMInstr r)), (advQuerySitesAux pc xs).length ≤ xs.length
  | _, [] => le_rfl
  | pc, i :: rest => by
      have ih := advQuerySitesAux_length_le (pc + 1) rest
      cases i <;> simp only [advQuerySitesAux, List.length_cons] <;> omega

/-! ### §1.1 Syntactic Pure-Cost + Small-HMAC Operator Corollaries -/

private theorem pureCodeCapB_cost_le {ℓ : ℕ} {Pt : Type} (hℓ : ℓ < 10 ^ 6)
    {p : AtomicPureOp} (hp : pureCodeCapB p = true) :
    (atomicPureOps ℓ Pt).cost p ≤ 74500 := by
  have hℓ' : ℓ < 1000000 := by norm_num at hℓ; exact hℓ
  cases p with
  | pbytesLen w | bytesLen w =>
      simp only [pureCodeCapB, decide_eq_true_eq] at hp
      have hb : bits (w : ℕ) ≤ 8 := bits_le_of_lt_two_pow (by decide) (by omega)
      dsimp only [atomicPureOps, AtomicPureOp.cost]; omega
  | spqrStateSplit | encodeSessionRecord => simp [pureCodeCapB, compMFOpB] at hp
  | _ =>
      simp only [pureCodeCapB, decide_eq_true_eq, compLitK] at hp
      dsimp only [atomicPureOps, AtomicPureOp.cost]; omega

private theorem fig8CodeCapOpB_imp_smallHmac {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (ho : fig8CodeCapOpB o = true) : fig8SmallHmacOpB o = true := by
  rcases o with (_ | (_ | o)) | _
  · rfl
  · rfl
  · cases o <;> exact ho
  · rfl

private theorem dynBFs_capOps_of_inst {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} {R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) .unit .unit .bool .bool}
    (h : RedOps (fun o => fig8CodeCapOpB o = true)
      (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext)) :
    RedOps (fun o => fig8CodeCapOpB o = true)
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext) :=
  redOps_elimDynRed_of_inst (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
    (by rintro p (rfl | rfl) <;> exact ⟨rfl, trivial⟩) (fun _ _ hx => hx.2) defaultIdKey defaultIdKey h

/-! ### §1.2 Cost-Light `sessPureOpWK` and Lifted `RedOps` -/

/-- Cost-light `.op` wide-bit bound (`6922 + 2 * cost`) lifted along `.inl` to `atomicSessionOps`. -/
@[expose] def sessPureOpWK (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (fun _ => 0)) (fun _ => 0)) (fun _ => 0)) (fun _ => 0)

private theorem exprOps_inlOps_vac {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) (h : ExprOps P e) : ExprOps Q (e.inlOps (O₂ := O₂)) := by
  induction e with | op _ _ ih => exact ⟨hPQ _ h.1, ih h.2⟩ | _ => simp_all [Expr.inlOps, ExprOps]

private theorem exprOps_inrOps_vac {S : Sig} {O₁ O₂ : Ops S} {P : O₂.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inr o)) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₂ Γ t) (h : ExprOps P e) : ExprOps Q (e.inrOps (O₁ := O₁)) := by
  induction e with | op _ _ ih => exact ⟨hPQ _ h.1, ih h.2⟩ | _ => simp_all [Expr.inrOps, ExprOps]

private theorem opQTbl_sum_tblPostOps {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {P : (Ops.sum O₁ O₂).Op → Prop} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : TblPostOps (fun o => P (.inl o)) t₁) (h₂ : TblPostOps (fun o => P (.inr o)) t₂) :
    TblPostOps P (OpQTbl.sum t₁ t₂)
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      have h1 := h₁ o ho
      dsimp only [OpQTbl.sum] at h ⊢; revert h ho h1; cases t₁ o with
      | none => intro h; exact nomatch h
      | some io => intro _ _ h1; exact exprOps_inlOps_vac (fun _ hx => hx) io.post h1
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      have h2 := h₂ o ho
      dsimp only [OpQTbl.sum] at h ⊢; revert h ho h2; cases t₂ o with
      | none => intro h; exact nomatch h
      | some io => intro _ _ h2; exact exprOps_inrOps_vac (fun _ hx => hx) io.post h2

private theorem exprOps_inlOpsE_local {S : Sig} {O₁ O₂ : Ops S} {P : O₁.Op → Prop}
    {Q : (Ops.sum O₁ O₂).Op → Prop} (hPQ : ∀ o, P o → Q (.inl o)) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) (h : ExprOps P e) : ExprOps Q (inlOpsE (O₂ := O₂) e) := by
  induction e with | op _ _ ih => exact ⟨hPQ _ h.1, ih h.2⟩ | _ => simp_all [inlOpsE, ExprOps]

private theorem compOps_inlOpsC_local {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O₁.Op → Prop} {Q : (Ops.sum O₁ O₂).Op → Prop}
    (hPQ : ∀ o, P o → Q (.inl o)) {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t)
    (h : CompOps P c) : CompOps Q (inlOpsC (O₂ := O₂) c) := by
  induction c <;> simp_all [inlOpsC, CompOps, exprOps_inlOpsE_local hPQ]

private theorem compOps_dropSamplePtC_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      CompOps P c → CompOps P (dropSamplePtC c h)
  | _, _, .ret _, _, hc | _, _, .query _ _, _, hc => hc
  | _, _, .sample s _, h, hc => by rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact hc | exact nomatch h
  | _, _, .bind c k, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨compOps_dropSamplePtC_local c h.1 hc.1, compOps_dropSamplePtC_local k h.2 hc.2⟩
  | _, _, .ite _ c d, h, hc | _, _, .caseOpt _ c d, h, hc | _, _, .caseSum _ c d, h, hc => by
      simp only [noSamp, Bool.and_eq_true] at h
      exact ⟨hc.1, compOps_dropSamplePtC_local c h.1 hc.2.1, compOps_dropSamplePtC_local d h.2 hc.2.2⟩
  | _, _, .iter _ _ b, h, hc | _, _, .findM _ _ b, h, hc
  | _, _, .anyM _ _ b, h, hc | _, _, .mapM _ _ b, h, hc => ⟨hc.1, compOps_dropSamplePtC_local b h hc.2⟩
  | _, _, .consumeFirstM _ _ p _, h, hc => ⟨hc.1, compOps_dropSamplePtC_local p h hc.2.1, hc.2.2⟩
  | _, _, .foldM _ _ _ fn, h, hc => ⟨hc.1, hc.2.1, compOps_dropSamplePtC_local fn h hc.2.2⟩

private theorem reSamp_liftFig8_opWK_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hℓ : ℓ < 10 ^ 6) {ιW : Type} {W : OracleSpec ιW} {C : Crypto}
    {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd rIn aIn aOut out}
    (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀) :
    RedOps (fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o ≤ 160000)
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))) := by
  let P_sess : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    fun o => sessPureOpWK ℓ Pt (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) o ≤ 160000
  have hTbl : TblPostOps P_sess (sessTblL ℓ Pt W C K Dh encPt encT decT lam) :=
    opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _ (opQTbl_sum_tblPostOps _ _
      (opQTbl_sum_tblPostOps _ _ (fun _ h => nomatch h)
        (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
      (fun o _ => by cases o <;> trivial))
      (opQTbl_sum_tblPostOps _ _ (fun o _ => by cases o; trivial) (fun o _ => by cases o <;> trivial)))
      (fun o _ => by cases o <;> trivial)
  have hStep : ∀ {Γ t} (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) (hNS),
      CompOps (fun o => fig8CodeCapOpB o = true) c → CompOps P_sess (reSampC f (dropSamplePtC
        (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ hNS)) := fun c hNS hc => by
    refine (compOps_reSampC f P_sess _).2 (compOps_dropSamplePtC_local _ hNS (compOps_liftC hTbl _
      (CompOps.mono (fun _ hx => Or.inr hx) _ (compOps_inlOpsC_local (P := fun o => P_sess (.inl o))
        (fun _ hx => hx) _ (compOps_inlOpsC_local (fun o ho => ?_) c hc)))))
    rcases o with (p | _) | _
    · have hp := pureCodeCapB_cost_le (Pt := Pt) hℓ ho
      change 6922 + 2 * (atomicPureOps ℓ Pt).cost p ≤ 160000; omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  exact ⟨hStep R₀.init _ hOps.1, hStep R₀.handle _ hOps.2.1, hStep R₀.finish _ hOps.2.2⟩

/-! ### §1.3 `CodecSmall`, `cP = 5700`, & Unified `Fig8BaseQCCaps` -/

private theorem dynFig8SmDFCodecCode_small {ℓ w tD tS N : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N)
    (hℓN : 8 * ℓ ≤ N) :
    CodecSmall (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS) N := by
  refine ⟨fun t o ho => ?_, (fig8SmDFCodecCode_small (tD := tD) (tS := tS) hw0 hwN h512 hPtN hℓN).2⟩
  dsimp only [dynFig8SmDFCodecCode] at ho ⊢; split
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .unit trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN .bool trivial o ho
  · exact sp_phaseDesCode hw0 hwN h512 hPtN hℓN (dynInTy .unit) ⟨⟨trivial, trivial⟩, trivial⟩ o ho
  · split at ho <;> first | contradiction | exact sp_fig8SmDFQDesCode hw0 hwN h512 hPtN hℓN o ho

private theorem dynFig8SmDFCodecCode_desLen_le {ℓ w tD tS : ℕ} {Pt : Type} [BitCodec Pt]
    [Zero Pt] (hw0 : 0 < w) (t : Ty (atomicSig ℓ Pt)) :
    (dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS).desLen t ≤ 3600 := by
  dsimp only [dynFig8SmDFCodecCode]; split
  · exact (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .unit trivial)).le.trans
      (by dsimp only [sLayPtPlainLen]; omega)
  · exact (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 .bool trivial)).le.trans
      (by dsimp only [sLayPtPlainLen]; omega)
  · exact (congrArg (4 + ·) (sLayPtDesLen_eq (ℓ := ℓ) (Pt := Pt) hw0 (dynInTy .unit)
      ⟨⟨trivial, trivial⟩, trivial⟩)).le.trans
      (by dsimp only [dynInTy, IdsT, IdKey, sLayPtPlainLen, aSortDesLen]; omega)
  · exact fig8SmDFDesLen_le (ℓ := ℓ) (Pt := Pt) hw0 (.sum .unit .unit)

/-- Bundled `QueryW (2 ^ 192)`, `QueryL 4225` (on `clampQueryCode sessSmallTag qc`),
and `QueryR 32` hypotheses on `qc : QueryCode (sessBaseIface …)`. -/
structure Fig8BaseQCCaps {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw0 : 0 < w) {ιW : Type} {W : OracleSpec ιW} {C : Crypto}
    {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {lam : Pt} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) : Prop where
  qW : QueryW (2 ^ 192) (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)
  qL : QueryL 4225 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (clampQueryCode sessSmallTag qc))
  qR : QueryR 32 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) qc)

private theorem fig8_hWidth_fsAns {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ g₀, fsAnsCap ℓ q n g₀ ≤ 2 ^ 192 := by
  have htot : Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8TS ℓ w n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (fig8_hWidth hWin hℓ hW) (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hHB_hmax : fig8HB ℓ n ≤ Hmax (fig8HB ℓ n) (fig8Delta ℓ w n q) q := by unfold Hmax; exact Nat.le_add_right _ _
  have hQM : sessQueryMaxF8 ℓ n ≤ fig8HB ℓ n := (Nat.le_add_right _ 64).trans (Nat.le_add_right _ _)
  have hTS : 48 * ℓ + 2 ^ 28 * (q + 2) ≤ fig8TS ℓ w n q :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.add_pos_right (9 * w) (by decide)))).trans
      ((Nat.le_add_left _ (192 * n)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2048)))
  have hBound : sessQueryMaxF8 ℓ n + (48 * ℓ + 2 ^ 28 * (q + 2)) ≤ 2 ^ 192 :=
    (Nat.add_le_add hQM hTS).trans ((Nat.add_le_add_right hHB_hmax _).trans htot)
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  intro g₀; refine le_trans ?_ hBound; clear hWin hW htot hHB_hmax hQM hTS hBound
  cases g₀ <;> dsimp only [fsAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem outerDF_hWidth_consequences {ℓ w n qep q : ℕ} (hWin : RAMWordWindow w)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    outerFB ℓ n ≤ 2 ^ 192 ∧ outerHB ℓ n ≤ 2 ^ 192 ∧ (∀ g₀, fig8DFAnsCap ℓ q n g₀ ≤ 2 ^ 192) := by
  have htot : Hmax (outerHB ℓ n) (outerDFDelta ℓ n q) q + outerDFTS ℓ n q ≤ 2 ^ 192 :=
    (Nat.lt_of_lt_of_le (outerDF_hWidth (qep := qep) hWin hℓ hW) (Nat.pow_le_pow_right (by decide) hWin.2)).le
  have hD : outerDFDelta ℓ n q ≤ (q + 2) * outerDFDelta ℓ n q := Nat.le_mul_of_pos_left _ (by omega)
  have hHD : outerHB ℓ n + outerDFDelta ℓ n q ≤ 2 ^ 192 := by unfold Hmax at htot; omega
  have hDl : 4096 * ℓ + 35 * (2 ^ 40 * (q + 2)) ≤ outerDFDelta ℓ n q := by
    dsimp only [outerDFDelta, outerDFTD, outerPhaseCostCap]; omega
  have hHB : outerHB ℓ n ≤ 2 ^ 192 := le_trans (Nat.le_add_right _ _) hHD
  refine ⟨le_trans (by dsimp only [outerHB]; omega) hHB, hHB, fun g₀ => ?_⟩
  have hBound : sessQueryMaxF8 ℓ n + (4096 * ℓ + 35 * (2 ^ 40 * (q + 2))) ≤ 2 ^ 192 :=
    (Nat.add_le_add (by dsimp only [outerHB, outerFB]; omega) hDl).trans hHD
  refine le_trans ?_ hBound; clear hWin hW htot hD hHD hDl hHB hBound
  cases g₀ <;> dsimp only [fig8DFAnsCap, sessQueryMaxF8] <;> simp only [Nat.reducePow] <;> omega

private theorem qc_width_bounds {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) :
    w ≤ 2 ^ 192 ∧ 512 ≤ 2 ^ 192 ∧ ptBitsOf Pt ≤ 2 ^ 192 ∧ 8 * ℓ ≤ 2 ^ 192 := by
  have h512 : 512 ≤ 2 ^ 192 := by norm_num
  have h8 : 8 * 10 ^ 6 ≤ 2 ^ 192 := by norm_num
  exact ⟨hWin.2.trans (by norm_num), h512, hPt.trans h512, by omega⟩

section QCCaps
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hPt : ptBitsOf Pt ≤ 512) (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt)

local notation "sBaseI" W:max I:max => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" W:max I:max => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)
local notation "mkQC" => mkSessQueryCodeOfChal (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
local notation "mkQCOp" => mkSessQueryCodeOfChal_opCap (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private def capForOf {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (capChal : I.Tag → ℕ) : (sBaseI W I).Tag → ℕ
  | .inr (.inr g₀) => capChal g₀
  | g => match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0

private theorem mkBaseQCCaps_of_pointwise {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (qc : QueryCode (sBaseI W I)) (qcAt : (sBaseI W I).Tag → QueryCode (sBaseI W I))
    (hEq : ∀ g, qc.gQ g = (qcAt g).gQ g ∧ qc.lQ g = (qcAt g).lQ g ∧ qc.rQ g = (qcAt g).rQ g)
    (hW : ∀ g, QueryW (2 ^ 192) (reSampQC (sReFn W I) (qcAt g)))
    (hL : ∀ g, QueryL 4225 (reSampQC (sReFn W I) (clampQueryCode sessSmallTag (qcAt g))))
    (hR : QueryR 32 (reSampQC (sReFn W I) qc)) : Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc :=
  ⟨⟨fun g => by obtain ⟨hg, hl, hr⟩ := hEq g; have h := (hW g).primW g; dsimp only [reSampQC] at h ⊢; rwa [hg, hl, hr]⟩,
   ⟨fun g => by obtain ⟨_, hl, _⟩ := hEq g; have h := (hL g).len_le g; dsimp only [reSampQC, clampQueryCode] at h ⊢; rwa [hl]⟩,
   hR⟩

omit [BitCodec Pt] in
include hℓ in
private theorem capAt_le_192 {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (g : (sBaseI W I).Tag) :
    (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) ≤ 2 ^ 192 := by
  cases sessOpOfBaseTag g with
  | none => exact Nat.zero_le _
  | some o =>
      dsimp only; have := sessOpAnsCap_le_primCap ℓ o
      have : 18 * 10 ^ 6 + 2 ^ 23 ≤ 2 ^ 192 := by norm_num
      omega

private theorem mkSessQueryCodeOfChal_opCap_fields {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capChal : I.Tag → ℕ)
    (chalOp : QueryCode I) (chalAt : ℕ → QueryCode I)
    (hChal : ∀ g₀, chalOp.gQ g₀ = (chalAt (capChal g₀)).gQ g₀ ∧
      chalOp.lQ g₀ = (chalAt (capChal g₀)).lQ g₀ ∧ chalOp.rQ g₀ = (chalAt (capChal g₀)).rQ g₀)
    (g : (sBaseI W I).Tag) :
    (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp).gQ g =
      (mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
        (chalAt (capForOf C K Dh encPt encT decT lam capChal g))).gQ g ∧
    (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp).lQ g =
      (mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
        (chalAt (capForOf C K Dh encPt encT decT lam capChal g))).lQ g ∧
    (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp).rQ g =
      (mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
        (chalAt (capForOf C K Dh encPt encT decT lam capChal g))).rQ g := by
  rcases g with ⟨(((p | (⟨⟩ | o)) | o) | (⟨⟩ | o)) | o, hh⟩ | (⟨s, hh⟩ | g₀)
  · exact nomatch hh
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · cases o <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rcases s with _ | _ | (_ | _ | _ | _) <;> exact ⟨rfl, rfl, rfl⟩
  · exact hChal g₀

include hℓ in
private theorem mkOpCapQCCaps {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capChal : I.Tag → ℕ)
    (hCapChal : ∀ g₀, capChal g₀ ≤ 2 ^ 192) (chalOp : QueryCode I) (chalAt : ℕ → QueryCode I)
    (hChal : ∀ g₀, chalOp.gQ g₀ = (chalAt (capChal g₀)).gQ g₀ ∧
      chalOp.lQ g₀ = (chalAt (capChal g₀)).lQ g₀ ∧ chalOp.rQ g₀ = (chalAt (capChal g₀)).rQ g₀)
    (hW : ∀ c ≤ 2 ^ 192, QueryW (2 ^ 192) (reSampQC (sReFn W I) (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c))))
    (hL : ∀ c, QueryL 4225 (reSampQC (sReFn W I) (clampQueryCode sessSmallTag (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c)))))
    (hR : QueryR 32 (reSampQC (sReFn W I) (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp))) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp) := by
  have hcapFor : ∀ g, capForOf C K Dh encPt encT decT lam capChal g ≤ 2 ^ 192 := fun g => by
    rcases g with g₁ | (g₂ | g₀)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inl g₁)
    · exact capAt_le_192 hℓ C K Dh encPt encT decT lam (.inr (.inl g₂))
    · exact hCapChal g₀
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _
    (fun g => mkQC hI w (pos_of_ramWordWindow hWin) (capForOf C K Dh encPt encT decT lam capChal g)
      (chalAt (capForOf C K Dh encPt encT decT lam capChal g)))
    (mkSessQueryCodeOfChal_opCap_fields hWin C K Dh encPt encT decT lam hI capChal chalOp chalAt hChal)
    (fun g => hW _ (hcapFor g)) (fun g => hL _) hR

include hℓ in
private theorem mkOpCapQCCaps_of_pointwiseR {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain]
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I) (capChal : I.Tag → ℕ)
    (hCapChal : ∀ g₀, capChal g₀ ≤ 2 ^ 192) (chalOp : QueryCode I) (chalAt : ℕ → QueryCode I)
    (hChal : ∀ g₀, chalOp.gQ g₀ = (chalAt (capChal g₀)).gQ g₀ ∧
      chalOp.lQ g₀ = (chalAt (capChal g₀)).lQ g₀ ∧ chalOp.rQ g₀ = (chalAt (capChal g₀)).rQ g₀)
    (hW : ∀ c ≤ 2 ^ 192, QueryW (2 ^ 192) (reSampQC (sReFn W I) (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c))))
    (hL : ∀ c, QueryL 4225 (reSampQC (sReFn W I) (clampQueryCode sessSmallTag (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c)))))
    (hR : ∀ c, QueryR 32 (reSampQC (sReFn W I) (mkQC hI w (pos_of_ramWordWindow hWin) c (chalAt c)))) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) (mkQCOp hI w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) chalOp) :=
  mkOpCapQCCaps hWin hℓ C K Dh encPt encT decT lam hI capChal hCapChal chalOp chalAt hChal hW hL
    ⟨fun g => by
      obtain ⟨_, _, hr⟩ := mkSessQueryCodeOfChal_opCap_fields hWin C K Dh encPt encT decT lam hI capChal chalOp chalAt hChal g
      dsimp only [reSampQC]; rw [hr]; exact (hR (capForOf C K Dh encPt encT decT lam capChal g)).req_le g⟩

include hℓ hPt in
private theorem ckaOpCapQC_caps [Inhabited Pt] :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  exact mkOpCapQCCaps_of_pointwiseR hWin hℓ C K Dh encPt encT decT lam (ckaWireBij ℓ Pt)
    (fun _ => ckaPrngAnsCap) (fun _ => by change 2048 ≤ 2 ^ 192; norm_num) _ _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ hc => ckaSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _ hwN h512 hPtN hℓN hc)
    (fun c => ckaSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ le_rfl)
    (fun c => ckaSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ (by decide : 3 ≤ 32))

include hℓ hPt in
private theorem prngQC_caps :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin)) := by
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  exact mkOpCapQCCaps_of_pointwiseR hWin hℓ C K Dh encPt encT decT lam (prngWireBij ℓ Pt)
    (fun _ => ckaPrngAnsCap) (fun _ => by change 2048 ≤ 2 ^ 192; norm_num) _ _ (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun _ hc => prngSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) _ hwN h512 hPtN hℓN hc)
    (fun c => prngSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ le_rfl)
    (fun c => prngSessQueryCode_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) _ (by decide : 3 ≤ 32))

include hℓ hPt in
private theorem fsQC_caps {n qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  have hfsCap : fsCapNat ≤ 2 ^ 192 := by dsimp only [fsCapNat]; norm_num
  have hfsAns := fig8_hWidth_fsAns hWin hℓ hW
  exact mkBaseQCCaps_of_pointwise hWin C K Dh encPt encT decT lam _
    (fun g => fsSessQueryCode_tight (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      w hw0 (match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0) (fsAnsCap ℓ q n) fsCapNat)
    (fun _ => ⟨rfl, rfl, rfl⟩)
    (fun g => fsSessQueryCode_tight_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      hw0 hwN h512 hPtN hℓN (capAt_le_192 hℓ C K Dh encPt encT decT lam g) hfsAns hfsCap)
    (fun g => fsSessQueryCode_tight_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (capPrim := _) (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat) hw0 le_rfl)
    ⟨fun g => (fsSessQueryCode_tight_queryR (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
      (capPrim := match sessOpOfBaseTag g with | some o => sessOpAnsCap ℓ o | none => 0)
      (capTag := fsAnsCap ℓ q n) (capNat := fsCapNat) hw0 (by decide : 3 ≤ 32)).req_le g⟩

include hℓ hPt in
private theorem dfQC_caps [Inhabited Pt] {n qep q : ℕ} (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin)
      (dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
        (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n) fig8CapNat) := by
  let hw0 := pos_of_ramWordWindow hWin
  obtain ⟨hwN, h512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  have hf8Cap : fig8CapNat ≤ 2 ^ 192 := by dsimp only [fig8CapNat]; norm_num
  obtain ⟨_, _, hdfAns⟩ := outerDF_hWidth_consequences (qep := qep) hWin hℓ hW
  exact mkOpCapQCCaps hWin hℓ C K Dh encPt encT decT lam (fig8SmDFWireBij ℓ Pt)
    (fig8DFAnsCap ℓ q n) hdfAns
    (Computational.Proofs.WordRAM.Session.SessOpAnsCap.dfChalQC_tight (ℓ := ℓ) (Pt := Pt) w hw0 (fig8DFAnsCap ℓ q n) fig8CapNat)
    (fun cap => dfChalQC (ℓ := ℓ) (Pt := Pt) w hw0 cap fig8CapNat) (fun g₀ => by cases g₀ <;> exact ⟨rfl, rfl, rfl⟩)
    (fun _ hc => dfSessQueryCode_queryW (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) hw0 hwN h512 hPtN hℓN hc hf8Cap)
    (fun c => dfSessQueryCode_queryL (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) (cap := c) (capNat := fig8CapNat) hw0 le_rfl)
    (dfSessQueryCode_opCap_queryR hw0 le_rfl _ _)

end QCCaps

/-! ### §1.4 Sum-of-3-Phases `compNodes` & `compLitW` -/

private theorem exprLitW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) : exprLitW (inlOpsE (O₂ := O₂) e) = exprLitW e := by
  induction e with | op _ _ ih => exact ih | _ => simp only [inlOpsE, exprLitW, *]

private theorem compLitW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    compLitW (inlOpsC (O₂ := O₂) c) = compLitW c := by
  induction c <;> simp only [inlOpsC, compLitW, exprLitW_inlOpsE, *]

private theorem inlOpsC_renameM_comm {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O₁ I Γ t) :
    inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ := by
  have he : ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O₁ Γ t),
      inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
    intro Γ Δ ξ t e; induction e generalizing Δ with
    | op o _ ih => exact congrArg (Expr.op (O := Ops.sum O₁ O₂) (.inl o)) (ih _)
    | _ => simp only [Expr.renameM, inlOpsE, *]
  induction c generalizing Δ <;> simp only [Comp.renameM, inlOpsC, *]

section ElimDynSums
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

local notation "sSig" => atomicSig ℓ Pt
local notation "LiftF8" => pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
local notation "F8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

private theorem compLitW_reSamp_drop_lift_le [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {K : MlKem} {decT : PublicKey → Option Pt} {I : Iface sSig (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp F8Ops (withAtomicSmp I) Γ t)
    (h : noSamp isSamplePt (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) c))) = true) :
    compLitW (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) _ h)) ≤
      3 * compLitW c := by
  rw [compLitW_reSampC]
  exact (le_of_eq_of_le (compLitW_dropSamplePtC_f8 _ h)
    ((compLitW_liftC_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans
      (by rw [compLitW_inlOpsC, compLitW_inlOpsC])))

private theorem dynFig8SingleRed_lifted_sums {w n qep q qep' : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {K : MlKem} {decT : PublicKey → Option Pt}
    {I : Iface sSig (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec sSig G}
    {R_stat : CostedReduction F8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded R_stat wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (dynFig8SingleRed R_stat)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes := by
  intro hw0 f R_re
  have hInitN : ∀ {t : Ty sSig} (c : Comp F8Ops (withAtomicSmp I) [.unit] t),
      compNodes (dynPureAuxInit c) ≤ compNodes c + 9 := by
    intro _ c; cases c with
    | bind c₁ _ => cases c₁ with
      | ret _ => dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
                 split <;> (simp only [compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega)
      | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega
    | _ => simp only [dynPureAuxInit, compNodes, exprNodes, Expr.v0, compNodes_renameM]; omega
  have hInitL : ∀ {t : Ty sSig} (c : Comp F8Ops (withAtomicSmp I) [.unit] t),
      compLitW (dynPureAuxInit c) ≤ compLitW c := by
    intro _ c; cases c with
    | bind c₁ _ => cases c₁ with
      | ret _ => dsimp only [dynPureAuxInit]; unfold dynPureAuxBind
                 split <;> (simp only [compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega)
      | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
    | _ => simp only [dynPureAuxInit, compLitW, exprLitW, Expr.v0, compLitW_renameM]; omega
  have hInitN₀ := hInitN R_stat.init; have hInitL₀ := hInitL R_stat.init
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0 (dynFig8SingleRed R_stat)
  have hLI : compLitW R_re.init ≤ 3 * compLitW R_stat.init :=
    (compLitW_reSamp_drop_lift_le f _ _).trans (Nat.mul_le_mul_left 3 hInitL₀)
  have hLH : compLitW R_re.handle ≤ 3 * compLitW R_stat.handle := compLitW_reSamp_drop_lift_le f _ _
  have hLF : compLitW R_re.finish ≤ 3 * compLitW R_stat.finish := compLitW_reSamp_drop_lift_le f _ _
  dsimp only [R_re, f, dynFig8SingleRed, mkInitOnlyDynRed] at hNI hNH hNF hLI hLH hLF ⊢
  exact ⟨by omega, by omega⟩

private theorem exprNodes_elimDynExpr_le (idA idB : IdentityKey) {Γ : List (Ty sSig)} {t : Ty sSig}
    (e : Expr (dynExtOps F8Ops) Γ t) :
    exprNodes (elimDynExpr LiftF8 e) ≤ 9 * exprNodes (instDynExpr LiftF8 idA idB e) :=
  Computational.Proofs.WordRAM.Session.ElimDynTransferEval.exprNodes_elimDynExpr_le
    (pureOpEmbFig8 ℓ Pt C Dh encPt encT lam) idA idB e

private theorem exprLitW_elimDynExpr_eq (idA idB : IdentityKey) {Γ : List (Ty sSig)} {t : Ty sSig}
    (e : Expr (dynExtOps F8Ops) Γ t) :
    exprLitW (elimDynExpr LiftF8 e) = exprLitW (instDynExpr LiftF8 idA idB e) := by
  have hmk : ∀ {Γ' : List (Ty sSig)} (p : (atomicPureOps ℓ Pt).Op)
      (x : Expr F8Ops Γ' ((atomicPureOps ℓ Pt).dom p)), exprLitW ((LiftF8).mkPure p x) = exprLitW x := fun _ _ => rfl
  induction e with
  | op o a ih =>
      rcases o with _ | (isB | odd)
      · exact ih
      · cases isB <;> ·
          dsimp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true]
          rw [hmk, hmk]; change exprLitW (elimDynExpr LiftF8 a) + 0 = _; exact (Nat.add_zero _).trans ih
      · cases odd <;> ·
          dsimp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true]
          rw [hmk]; change exprLitW (elimDynExpr LiftF8 a) + (0 + 0) = _; exact (Nat.add_zero _).trans ih
  | _ => simp only [elimDynExpr, instDynExpr, exprLitW, *]

private theorem compLitW_elimDynComp_eq {ι : Type} {T : OracleSpec ι} {I : Iface sSig T}
    (idA idB : IdentityKey) {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp (dynExtOps F8Ops) I Γ t) :
    compLitW (elimDynComp LiftF8 c) = compLitW (instDynComp LiftF8 idA idB c) := by
  induction c <;> simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_eq idA idB, *]

private theorem compNodes_liftE_elimDynExpr_le [SampleableType Pt] {ιW : Type}
    (W : OracleSpec ιW) (K : MlKem) (decT : PublicKey → Option Pt) (I : Iface sSig (unifSpec + W))
    (idA idB : IdentityKey) {Γ : List (Ty sSig)} {t : Ty sSig} (e : Expr (dynExtOps F8Ops) Γ t) :
    compNodes (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynExpr LiftF8 e)))) ≤ 16 * exprNodes (instDynExpr LiftF8 idA idB e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      simp [elimDynExpr, instDynExpr, inlOpsE, liftE, compNodes, exprNodes]
  | op o a iha =>
      have hexa := exprNodes_elimDynExpr_le idA idB a
      have hinl : exprNodes (inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
          (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
            (elimDynExpr LiftF8 a))) = exprNodes (elimDynExpr LiftF8 a) :=
        (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
      have hmkN : ∀ {Γ' : List (Ty sSig)} (p : (atomicPureOps ℓ Pt).Op)
          (x : Expr F8Ops Γ' ((atomicPureOps ℓ Pt).dom p)), exprNodes ((LiftF8).mkPure p x) = 1 + exprNodes x := fun _ _ => rfl
      rcases o with o | (isB | odd)
      · have hpost := sessTbl_post_nodes_le4 (TEmbed.primL (sessPrimSpec ℓ Pt) W) C K Dh encPt encT decT lam
        change _ ≤ 16 * (1 + exprNodes (instDynExpr LiftF8 idA idB a)); dsimp only [elimDynExpr, inlOpsE]
        exact (compNodes_liftE_op_le (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) hpost _ _).trans
          (Nat.max_le.mpr ⟨(Nat.add_le_add_left (hinl.le.trans hexa) 2).trans (by omega),
            (Nat.add_le_add_right iha 9).trans (by omega)⟩)
      · cases isB <;> ·
          simp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true]
          conv_lhs => dsimp only [inlOpsE, liftE]
          refine (compNodes_guardQ_le_local _ _ _).trans ?_
          simp only [guardQ, qFree, ↓reduceIte, compNodes, exprNodes, hmkN]; omega
      · cases odd <;> ·
          simp only [elimDynExpr, instDynExpr, hmkN, ↓reduceIte, Bool.false_eq_true]
          conv_lhs => dsimp only [pureOpLiftFig8, inlOpsE, liftE]
          refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
          · dsimp only [exprNodes]
            exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left (hinl.le.trans hexa) 1) _) 1).trans (by omega)
          · dsimp only [compNodes]; refine (Nat.add_le_add (Nat.add_le_add_left iha 1) (?_ : _ ≤ 9)).trans (by omega)
            simp only [guardQ, qFree, sessTblL, sessTbl, Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
              Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl, Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
              OpQTbl.sum, Option.map, Option.isSome, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
              Bool.not_false, Bool.and_self, compNodes, exprNodes]; omega
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      have := exprNodes_elimDynExpr_le idA idB a; dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_; simp [compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb | tget a b iha ihb
  | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      have := exprNodes_elimDynExpr_le idA idB a; have := exprNodes_elimDynExpr_le idA idB b
      dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      have := exprNodes_elimDynExpr_le idA idB a; have := exprNodes_elimDynExpr_le idA idB b
      have := exprNodes_elimDynExpr_le idA idB c; dsimp only [elimDynExpr, instDynExpr, inlOpsE, liftE]
      refine (compNodes_guardQ_le_local _ _ _).trans ?_
      simp [Comp.wk1, Comp.wk2, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq]; omega

private theorem compNodes_liftC_elimDynComp_le [SampleableType Pt] {ιW : Type}
    (W : OracleSpec ιW) (K : MlKem) (decT : PublicKey → Option Pt) (I : Iface sSig (unifSpec + W))
    (idA idB : IdentityKey) {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp (dynExtOps F8Ops) (withAtomicSmp I) Γ t) :
    compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (O₂ := atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT))
          (elimDynComp LiftF8 c)))) ≤ 32 * compNodes (instDynComp LiftF8 idA idB c) := by
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl stbl
  have hAtom : ∀ {Γ' : List (Ty sSig)} {u v : Ty sSig} (e : Expr (dynExtOps F8Ops) Γ' u)
      (mk : ∀ {Δ}, Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Δ u →
        Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J Δ v)
      (_ : ∀ {Δ} (x : Expr _ Δ u), compNodes (mk x) = 1 + exprNodes x),
      let e' := inlOpsE (O₂ := atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (atomicPtDecOps ℓ decT) (atomicCurveCheckOps ℓ decT encT)) (elimDynExpr LiftF8 e))
      compNodes (if qFree tbl e' then mk e' else .bind (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) tbl stbl e') (mk .v0)) ≤
        32 * (1 + exprNodes (instDynExpr LiftF8 idA idB e)) := by
    intro _ _ _ e mk hmk e'
    have he := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
    have hexe := exprNodes_elimDynExpr_le idA idB e
    have hinl : exprNodes e' = exprNodes (elimDynExpr LiftF8 e) := (exprNodes_inlOpsE_eq _).trans (exprNodes_inlOpsE_eq _)
    split_ifs
    · rw [hmk, hinl]; omega
    · simp only [compNodes, hmk, exprNodes, Expr.v0, e', tbl, stbl]; omega
  induction c with
  | ret e =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB e
      simp only [elimDynComp, instDynComp, inlOpsC, liftC, compNodes]; omega
  | bind _ _ ih1 ih2 => simp only [elimDynComp, instDynComp, inlOpsC, liftC, compNodes]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB b; have := exprNodes_elimDynExpr_le idA idB b
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC
      split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | sample s e =>
      dsimp only [elimDynComp, instDynComp, inlOpsC, liftC]
      by_cases hs : (stbl s).isSome = true
      · rw [dite_eq_left_of_eq_true (eq_true hs)]
        exact hAtom e (fun x => Comp.query (I := J) (Sum.inr (Sum.inl ⟨s, hs⟩)) x) (fun _ => rfl)
      · rw [dite_eq_right_of_eq_false (eq_false hs)]
        exact hAtom e (fun x => Comp.sample (I := J) s x) (fun _ => rfl)
  | query g e =>
      dsimp only [elimDynComp, instDynComp, inlOpsC, liftC]
      exact hAtom e (fun x => Comp.query (I := J) (Sum.inr (Sum.inr g)) x) (fun _ => rfl)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB e; have := exprNodes_elimDynExpr_le idA idB e
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC
      split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | consumeFirstM _ l _ mk ih =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB l; have := exprNodes_elimDynExpr_le idA idB l
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB mk; have := exprNodes_elimDynExpr_le idA idB mk
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC
      split_ifs <;> simp [compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega
  | foldM _ l z _ ih =>
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB l; have := exprNodes_elimDynExpr_le idA idB l
      have := compNodes_liftE_elimDynExpr_le W K decT I idA idB z; have := exprNodes_elimDynExpr_le idA idB z
      dsimp only [elimDynComp, instDynComp, inlOpsC]; unfold liftC
      split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes, exprNodes_inlOpsE_eq] <;> omega

private theorem elimDynRed_lifted_sums {w n qep q qep' : ℕ} [BitCodec Pt] [SampleableType Pt]
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {K : MlKem} {decT : PublicKey → Option Pt}
    {I : Iface sSig (unifSpec + W)} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec sSig G}
    (idA idB : IdentityKey) {R_ext : CostedReduction (dynExtOps F8Ops) (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded (instDynRed LiftF8 idA idB R_ext) wT wS q qOut (ratchetCostBudget q qep')) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed LiftF8 R_ext)))
    compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes := by
  intro hw0 f R_re
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  dsimp only [instDynRed] at hnSum hlSum
  have hNI_c := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.init
  have hNH_c := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.handle
  have hNF_c := compNodes_liftC_elimDynComp_le W K decT I idA idB R_ext.finish
  have hN : compNodes R_re.init ≤ 19 + 32 * compNodes (instDynComp LiftF8 idA idB R_ext.init) ∧
      compNodes R_re.handle ≤ 22 + 32 * compNodes (instDynComp LiftF8 idA idB R_ext.handle) ∧
      compNodes R_re.finish ≤ 12 + 32 * compNodes (instDynComp LiftF8 idA idB R_ext.finish) := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, elimDynRed,
        Computational.Proofs.ReductionDsl.OpQuery.liftRed, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      rw [compNodes_reSampC_eq]; refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
      change compNodes (I := Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
        (TEmbed.mid (sessPrimSpec ℓ Pt) W) (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)) _ ≤ _
      simp only [inlOpsC, liftC, liftE, guardQ, qFree, inlOpsE, Bool.and_self, ↓reduceIte,
        inlOpsC_renameM_comm, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
      rw [compNodes_liftC_renameM]; omega)
  have hL : compLitW R_re.init ≤ 3 * compLitW (instDynComp LiftF8 idA idB R_ext.init) ∧
      compLitW R_re.handle ≤ 3 * compLitW (instDynComp LiftF8 idA idB R_ext.handle) ∧
      compLitW R_re.finish ≤ 3 * compLitW (instDynComp LiftF8 idA idB R_ext.finish) := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      dsimp only [R_re, reSampR, liftSessBaseRed, fig8ToSessOps, elimDynRed,
        Computational.Proofs.ReductionDsl.OpQuery.liftRed, Computational.Proofs.WordRAM.Session.Fig8Compile.inlOpsRed]
      refine (compLitW_reSamp_drop_lift_le f _ _).trans ?_
      simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, Expr.v3,
        compLitW_renameM, compLitW_elimDynComp_eq idA idB]; omega)
  exact ⟨by omega, by omega⟩

end ElimDynSums

/-! ### §1.5 Master Generic `compileDynOuterDFRed_codeCaps` -/

/-- **Generic `OuterDFTransducerCodeCaps` theorem for `compileDynOuterDFRed`**
(`cP = 5700`, `dynFig8SmDFCodecCode`, frozen `outerFB`/`outerHB`/`outerDst`). -/
theorem compileDynOuterDFRed_codeCaps {ℓ w n_red qep q : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hOps : RedOps (fun o => fig8CodeCapOpB o = true) R₀)
    (hSums : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀))
      compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 32 * (fig8SrcNodes + 9) ∧
      compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 12 * fig8SrcNodes) :
    Fig8BaseQCCaps (pos_of_ramWordWindow hWin) qc →
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam I w
      (pos_of_ramWordWindow hWin) n_red q qc R₀) := by
  intro hQC; let hw0 := pos_of_ramWordWindow hWin; let N : ℕ := 2 ^ 192
  have hw64 : 64 ≤ w := hWin.1
  obtain ⟨hwN, hN512, hPtN, hℓN⟩ := qc_width_bounds hWin hℓ hPt
  have hN15 : 15 ≤ N := by dsimp only [N]; norm_num
  have hcap : wordCap w ≤ N := by
    dsimp only [wordCap, N]; have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hWin.2; omega
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
  let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R₀)
  let R_re := reSampR f RL; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
  let qcC := clampQueryCode sessSmallTag qc; let EC_c := reSampEC f (sessBaseExtCodeC w hw0 qcC)
  let cc := dynFig8SmDFCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (outerDFTD ℓ n_red) (outerDFTS ℓ n_red q)
  let rc := nativeRC E_sess EC_re R_re cc (outerFB ℓ n_red) (outerHB ℓ n_red) outerDst
    (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF
  have hSmHmac : RedOps (fun o => fig8SmallHmacOpB o = true) R₀ :=
    ⟨CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.init hOps.1,
     CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.handle hOps.2.1,
     CompOps.mono fig8CodeCapOpB_imp_smallHmac R₀.finish hOps.2.2⟩
  have hSmall := reSamp_liftFig8_queriesIn_small f hSmHmac
  have hTeq : compileDynOuterDFRed C K Dh encPt encT decT lam I w hw0 n_red q qc R₀ =
      compileRedB 35 w E_sess EC_c R_re rc := by
    dsimp only [compileDynOuterDFRed, compileFig8Adv, compileSessAdv, mkDynOuterDFRedParams, mkSessRedParams]
    rw [← nativeRC_reSampR f E_sess (sessBaseExtCodeC w hw0 qc) RL cc (outerFB ℓ n_red)
      (outerHB ℓ n_red) outerDst (outerDFXI ℓ q) (outerDFXS ℓ n_red q) outerDFXF,
      ← compileRedB_reSampR f 35 w E_sess (sessBaseExtCodeC w hw0 qc) RL rc]
    exact compileRedB_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re rc hSmall
  rw [hTeq]; obtain ⟨hnSum, hlSum⟩ := hSums
  have hEW : ExtWOp N (sessPureOpWK ℓ Pt) E_sess :=
    sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (compEMF_extWOp_K ℓ Pt w hw64 hN15 hwN))))
  have hEL := sessPureExtCode_extL ℓ Pt C K Dh encPt encT decT lam w hw64 (C_L := 4225) le_rfl
  have hECW : ExtWC N EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtWC _ _ concreteCompMapCfmCode (by omega)
      (sessBaseSampCode_W hw0 (by omega) hcap hN512) (clampQueryCode_queryW sessSmallTag _ hQC.qW)
      (concreteCompMapCfmCode_W (by omega))
  have hECL : ExtLC 4225 EC_c := by
    dsimp only [EC_c]; rw [reSampEC_sessBaseExtCodeC_eq w hw0 qcC]
    exact asmExtLC _ _ concreteCompMapCfmCode (by decide)
      (sessBaseSampCode_L (by omega) (by decide)) hQC.qL (concreteCompMapCfmCode_L (by decide))
  have hLenI_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.init
  have hLenH_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.handle
  have hLenF_c := compLen_le_nodes E_sess EC_c (by decide) hEL hECL R_re.finish
  have hLenI_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.init hSmall.init).1
  have hLenH_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.handle hSmall.handle).1
  have hLenF_eq := (compileComp_clampQueryCode_eq hw0 sessSmallTag qc E_sess R_re.finish hSmall.finish).1
  have hReqC : ∀ {Γ t} (c : Comp _ _ Γ t), compReq E_sess EC_c c ≤ 32 * compNodes c := fun c => by
    rw [← compReq_clampQueryCode_eq hw0 sessSmallTag qc E_sess c]
    exact sess_compReq_le_nodes hw64 (by decide : 7 ≤ 32) qc hQC.qR c
  have hReqI_c := hReqC R_re.init; have hReqH_c := hReqC R_re.handle; have hReqF_c := hReqC R_re.finish
  obtain ⟨hFB, hHB, _⟩ := outerDF_hWidth_consequences hWin hℓ hW
  have hSrcVal : fig8SrcNodes = 17563648 := by dsimp only [fig8SrcNodes]; norm_num
  have hNSumNum : compNodes R_re.init + compNodes R_re.handle + compNodes R_re.finish ≤ 562037024 := by
    rw [hSrcVal] at hnSum; omega
  have hLSumNum : compLitW R_re.init + compLitW R_re.handle + compLitW R_re.finish ≤ 210763776 := by
    rw [hSrcVal] at hlSum; omega
  have hDesLe : ∀ t, cc.desLen t ≤ 3600 := fun t => dynFig8SmDFCodecCode_desLen_le hw0 t
  have hSerLe : ∀ t, cc.serLen t ≤ 2000 := fun t => fig8SmSerLen_le (ℓ := ℓ) (Pt := Pt) (w := w) t
  have hpcCaps := nativeRC_pcCaps (cP := 5700) (dst := outerDst) (xI := outerDFXI ℓ q)
    (xS := outerDFXS ℓ n_red q) (xF := outerDFXF) hN15 E_sess EC_re R_re cc
    (dynFig8SmDFCodecCode_small hw0 hwN hN512 hPtN hℓN) hFB hHB (by change 4 ≤ 2 ^ 192; norm_num)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; linarith)
    (by have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R; linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; linarith)
    (by have := hDesLe (dynInTy .unit); have := hSerLe .unit; rw [hLenI_eq]
        have : 1 + 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
    (by have := hDesLe (fig8SmCodecDF ℓ Pt).Q; have := hSerLe (fig8SmCodecDF ℓ Pt).R; rw [hLenH_eq]
        have : 3600 + 5 + 4225 * 562037024 + 7 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
    (by have := hDesLe .bool; have := hSerLe .bool; rw [hLenF_eq]
        have : 3600 + 5 + 4225 * 562037024 + 3 + 2 + 2000 ≤ N := by dsimp only [N]; norm_num
        linarith)
  have hOpW := reSamp_liftFig8_opWK_le (K := K) (decT := decT) (W := W) hℓ f hOps
  obtain ⟨hDesc, hLen⟩ := compileRedB_sessStaticOK_of (B := 35) (w := w) (N := N) (C := 4225)
    (cP := 5700) (D := 4) (Qr := 32) (Nn := 562037024) (Lw := 210763776) (Wop := 160000)
    E_sess EC_c R_re rc hN15 (by dsimp only [N]; norm_num) hwN (by decide) hEW hECW hEL hECL
    (fun pc hpc => hpcCaps pc (by simpa [rc] using hpc)) ⟨le_rfl, le_rfl, le_rfl⟩
    ⟨hReqI_c, hReqH_c, hReqF_c⟩ hOpW hNSumNum hLSumNum
    (by dsimp only [N]; norm_num) (by dsimp only [N]; norm_num) (by norm_num) (by norm_num)
  have h42_64 : (2 : ℕ) ^ 42 < 2 ^ 64 := by norm_num
  have hqi := advQuerySitesAux_length_le 0 (compileRedB 35 w E_sess EC_c R_re rc).initP
  have hqh := advQuerySitesAux_length_le 0 (compileRedB 35 w E_sess EC_c R_re rc).handleP
  have hqf := advQuerySitesAux_length_le 0 (compileRedB 35 w E_sess EC_c R_re rc).finishP
  exact OuterDFTransducerCodeCaps.mk' rfl hLen hDesc ⟨by omega, by omega, by omega⟩

/-! ## §2. Concrete `OuterDFTransducerCodeCaps` & `DynOuterDFCodeCapsPkg` -/

/-- Admissible `(tL, t)` index pairs of `B_cka` / `B_prng` / `B_fs`. -/
@[expose] def DFBankIdx (qep : ℕ) (tL : Option ℕ) (t : ℕ) : Prop :=
  (t ∈ Finset.Ico 2 ((qep + 1) + 2) ∧ tL = some (t - 2)) ∨
    (t ∈ Finset.Ico 3 ((qep + 1) + 2) ∧ tL = some (t - 3))

section ConcreteDynOuterDF
variable {ℓ w n_red qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
  [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n_red) n_red) (hPt : ptBitsOf Pt ≤ 512)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

include hℓ hW hPt

local notation "v1Def" =>
  v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
local notation "v1DefB" =>
  v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q
local notation "ckaQCOp" =>
  ckaSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "prngQCOp" =>
  prngSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin) (sessOpAnsCap ℓ) ckaPrngAnsCap
local notation "fsQCOp" =>
  fsSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
    (sessOpAnsCap ℓ) (fsAnsCap ℓ q n_red) fsCapNat
local notation "dfQCOp" =>
  dfSessQueryCode_opCap (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) w (pos_of_ramWordWindow hWin)
    (sessOpAnsCap ℓ) (fig8DFAnsCap ℓ q n_red) fig8CapNat

/-- **`challSimDF` `OuterDFTransducerCodeCaps`** (`dynOuterDFCompiled.challSimDF`). -/
theorem dynChallSimDF_codeCaps :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
      w hw0 n_red q dfQCOp (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_challSimDF_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (v1DefB).2.2.2.2.2.2.2.1)
    (dfQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

/-- **`B_cka tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx qep tL t`). -/
theorem dynBCka_codeCaps (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n_red q ckaQCOp (dynBCka (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (by
      rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      · exact ((v1DefB).2.2.2.2.2.2.2.2.1 t ht).1
      · exact ((v1DefB).2.2.2.2.2.2.2.2.2.1 t ht).1))
    (ckaOpCapQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_prng tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx qep tL t`). -/
theorem dynBPrng_codeCaps (tL : Option ℕ) (t : ℕ) (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n_red q prngQCOp (dynBPrng (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL t)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (by
      rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
      · exact ((v1DefB).2.2.2.2.2.2.2.2.1 t ht).2.1
      · exact ((v1DefB).2.2.2.2.2.2.2.2.2.1 t ht).2.1))
    (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

private theorem dynFsExt_codeCaps
    {R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool}
    {R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8DFG Pt ℓ) (fig8SmCodecDF ℓ Pt)
      .unit .unit .bool .bool}
    (hInst : instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext =
      R_stat)
    (hCap : RedOps (fun o => fig8CodeCapOpB o = true) R_stat)
    (hB : GRedBounded R_stat (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q (qep + 1))) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt) w hw0 n_red q fsQCOp
      (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (dynBFs_capOps_of_inst (hInst ▸ hCap))
    (elimDynRed_lifted_sums le_rfl hWin hW defaultIdKey defaultIdKey (hInst ▸ hB))
    (fsQC_caps hWin hℓ hPt C K Dh encPt encT decT lam hW)

/-- **`B_fs stage la j tL t` `OuterDFTransducerCodeCaps`** (`DFBankIdx`, `j < q`). -/
theorem dynBFs_codeCaps (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ) (t : ℕ)
    (hidx : DFBankIdx qep tL t) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 n_red q fsQCOp (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)) :=
  dynFsExt_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam
    (dynBFsExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t)
    (v1SessionRedsHaltedClamped_B_fs_capOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q stage la j tL t)
    (by rcases hidx with ⟨ht, rfl⟩ | ⟨ht, rfl⟩
        · exact ((v1DefB).2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la
        · exact ((v1DefB).2.2.2.2.2.2.2.2.2.1 t ht).2.2 j hj stage la)

/-- **`B_cka_u tL par` `OuterDFTransducerCodeCaps`**. -/
theorem dynBCkaU_codeCaps (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1))
    (par : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (ckaTargetIface ℓ Pt)
      w hw0 n_red q ckaQCOp (dynBCkaU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_cka_u_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL par))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW ((v1DefB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).1)
    (ckaOpCapQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_prng_u tL par t` `OuterDFTransducerCodeCaps`**. -/
theorem dynBPrngU_codeCaps (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1))
    (par : Bool) (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (prngTargetIface ℓ Pt)
      w hw0 n_red q prngQCOp (dynBPrngU (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q tL par t)) :=
  compileDynOuterDFRed_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam _ _ _
    (redOps_dynFig8SingleRed (v1SessionRedsHaltedClamped_B_prng_u_capOps C K defaultIdKey
      defaultIdKey Dh encPt encT decT lam qep q tL par t))
    (dynFig8SingleRed_lifted_sums le_rfl hWin hW (((v1DefB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).1)
    (prngQC_caps hWin hℓ hPt C K Dh encPt encT decT lam)

/-- **`B_fs_u stage la j tL par t` `OuterDFTransducerCodeCaps`**. -/
theorem dynBFsU_codeCaps (stage la : Bool) (j : ℕ) (hj : j < q) (tL : Option ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1)) (par : Bool) (t : ℕ)
    (ht : t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2)) :
    let hw0 := pos_of_ramWordWindow hWin
    OuterDFTransducerCodeCaps (compileDynOuterDFRed C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      w hw0 n_red q fsQCOp (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t)) :=
  dynFsExt_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam
    (dynBFsUExt_inst ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL par t)
    (v1SessionRedsHaltedClamped_B_fs_u_capOps C K defaultIdKey defaultIdKey Dh encPt encT decT lam
      qep q stage la j tL par t)
    ((((v1DefB).2.2.2.2.2.2.2.2.2.2.1 tL htL par).2 t ht).2 j hj stage la)

end ConcreteDynOuterDF

/-- **Code caps for all 7 compiled dynamic OuterDF fields of `dynOuterDFCompiled`**. -/
structure DynOuterDFCodeCapsPkg (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (n qep q : ℕ) : Prop where
  challSimDF : OuterDFTransducerCodeCaps
    (dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).challSimDF
  B_cka : ∀ tL t, DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_cka tL t)
  B_prng : ∀ tL t, DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_prng tL t)
  B_fs : ∀ stage la j tL t, j < q → DFBankIdx qep tL t → OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_fs stage la j tL t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par, OuterDFTransducerCodeCaps
    ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), OuterDFTransducerCodeCaps
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_prng_u tL par t)
  B_fs_u : ∀ stage la j, j < q → ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), OuterDFTransducerCodeCaps
      ((dynOuterDFCompiled ℓ Pt C K Dh encPt encT decT lam w hw0 n qep q).B_fs_u stage la j tL par t)

/-- **`DynOuterDFCodeCapsPkg` from the session width premises**. -/
theorem dynOuterDFCodeCapsPkg {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hPt : ptBitsOf Pt ≤ 512)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    DynOuterDFCodeCapsPkg ℓ Pt C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n qep q where
  challSimDF := dynChallSimDF_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam
  B_cka tL t h := dynBCka_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL t h
  B_prng tL t h := dynBPrng_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL t h
  B_fs stage la j tL t hj h := dynBFs_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL t h
  B_cka_u tL htL par := dynBCkaU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL par
  B_prng_u tL htL par t ht := dynBPrngU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam tL htL par t ht
  B_fs_u stage la j hj tL htL par t ht := dynBFsU_codeCaps hWin hℓ hW hPt C K Dh encPt encT decT lam stage la j hj tL htL par t ht

end Computational.Proofs.WordRAM.Session.OuterDFBankedCodeCaps
