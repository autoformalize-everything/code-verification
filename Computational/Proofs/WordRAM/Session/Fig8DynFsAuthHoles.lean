/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LibsignalCli.HeadlineSession  -- proof-setup: allow-public-import FsG, Fig8G, advWire, gameOf, and sessionRAMTimeMax appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import CompXB appears in public signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, and wireEval appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampI and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Compile.Spec  -- proof-setup: allow-public-import compFitsW appears in public signatures
public import Computational.Proofs.WordRAM.Native.PqLay  -- proof-setup: allow-public-import aEnc appears in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynFig8RedFSAuth and defaultIdKey appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsTransducers  -- proof-setup: allow-public-import dynFig8SmCodecCode, dynFig8HB, dynFig8XI, and dynFig8XS appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, reSampEC, sessBaseIface, sessReSampFn, and sessReSampWireBij appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessBaseExtCodeC and sessPureExtCode appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import Fig8RMatch appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst  -- proof-setup: allow-public-import fig8Delta, fig8Dst, fig8FB, fig8XF, and fsQC appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimAssembler  -- proof-setup: allow-public-import fig8QinOf appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimBridge  -- proof-setup: allow-public-import Fig8ROutBound, fig8StepTD, and fig8StepTS appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg  -- proof-setup: allow-public-import fsCertAns appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsaeadHeaderWireBij appears in public signatures
public import Computational.Proofs.WordRAM.Session.LiftCompile  -- proof-setup: allow-public-import wireBridgeT appears in public signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC appears in wireEval_liftReC_elimDynComp_eq
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in public signatures
public import Computational.Proofs.WordRAM.Session.SpkExtCode  -- proof-setup: allow-public-import NatCodecHolesRB appears in public signatures
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.CompileRed
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineKeySerOps
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.ElimDynTransfer
import Computational.Proofs.WordRAM.Session.Fig8AstOps
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.Fig8PhaseCost
import Computational.Proofs.WordRAM.Session.Fig8RedNodes
import Computational.Proofs.WordRAM.Session.Fig8SimHCost
import Computational.Proofs.WordRAM.Session.Fig8TightCodecs
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.NatFieldsFit
import Computational.Proofs.WordRAM.Session.RedFSAuthAdapters
import Computational.Proofs.WordRAM.Session.RedFSAuthInst
import Computational.Proofs.WordRAM.Session.SessOpAnsCap

/-!
# Dynamic `#47` (`dynFig8RedFSAuth`) `NatCodecHolesRB` Closer (`Session/Fig8DynFsAuthHoles`)

**Not trusted.** Transfers `RedFSAuthInst.redFSAuth_fig8SimPkg` along `elimDynRed` via
`ElimDynTransfer` + `Fig8DynFsAuthNoLIds.noLIdsRed_dynFig8RedFSAuthExt` (`maxLIdsC = 0`, so `+ 0`
extra time and `+ 0` inner phase cost) + `QueryR 7` on `fsQC`, closing
`dynRedFSAuth_natCodecHolesRB` with the exact same 6-tuple shape as `Fig8DynSingleHoles` (`#40–#46,
#48–#49`).

LEAVES: none (infrastructure for `#22` `s3` `BankedSessionSpecsFig8`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (Fig8G FsG advWire gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec OracleRangeCodec RAMMacros RAMWidthOK
  RAMWordWindow TransducerWireSpec nativeGameCodecR)
open MainSecurity.RAMBound (nativeGameCodec nativeWire)
open ReductionDsl (AtomicUnifBase Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty
  UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSamplers atomicSig fig8SmCodec
  fsaeadHeaderIface liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles

open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bool_length encode_unit_length
  lawfulBitCodec_bool)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_prod_len)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1 run_simulateQ_ansGuard_inl
  run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode QueryR)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (encode_idKey_length)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW ansGuard exprFitsW
  gsupp wireCoins wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (Hmax LayoutOK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length_le)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.DynIdBase (IdsT appendEnv defaultIdKey dynExtOps
  dynInTy elimDynComp elimDynExpr elimDynRed instDynComp instDynExpr instDynRed noLIdsC noLIdsE
  pureOpLiftFig8 pureOpLiftSession ren2 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (valFitsW_idsT)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuthExt
  dynFig8RedFSAuthExt_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8HB dynFig8RedFSAuth_gen_session
  dynFig8SmCodecCode dynFig8XI dynFig8XS phaseDesCode_dynInUnit_desOK)
open Computational.Proofs.WordRAM.Session.ElimDynTransfer (compFitsW_liftC_elimDynComp
  exactX_liftC_elimDynComp_le)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compFitsW_renameM_iff
  compNodes_renameM exactX_le_of_compXB exactX_renameM_eq nat_sSup_le reSampC_elimDynComp
  reSampC_instDynComp wireEval_renameM_eq)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (compNodes_liftC_elimDynComp_le
  cost_liftC_elimDynComp_le maxLIdsC maxLIdsC_eq_zero_of_noLIds pureOpEmbSession
  wireEval_liftC_elimDynComp_eq)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sess_compReq_le_nodes)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtC_cost
  fig8ToSessOps inlOpsC inlOpsE isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl reSampEC
  sessBaseIface sessPtIface sessReSampFn sessReSampWireBij withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthNoLIds (noLIdsRed_dynFig8RedFSAuthExt)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessBaseExtCodeC sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (fig8_lifted_compNodes_le)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch fig8SmR_decR_eq_rdec
  fig8SmRTSer fig8SmSer_bool_serNatOKP fig8SmSer_unit_serNatOKP nativeWire_decodeOut_eq
  phaseDesCode_bool_desOK)
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (compNodes_phases_le_fig8SrcNodes_of_le
  fig8SrcNodes)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fig8Delta fig8Dst fig8FB fig8HB
  fig8PhaseCostCap fig8TS_ge_142 fig8XF fig8XI fig8XS fig8_hLayHB fig8_hQMaxFit fig8_hWidth
  fig8_hΔ fig8_htD fig8_htS fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf fig8QinOf_hQin)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (Fig8ROutBound Fig8SimPkg fig8StepTD
  fig8StepTS fig8SmRSerCode_serNatOKP_outBound')
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.Fig8TightCodecs (fig8SmCodecCode_step_desOK_tight)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxF8)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (natFieldsFit)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthInst (redFSAuth_fig8SimPkg)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (mkSessQueryCodeOfChal_opCap_queryR)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB blockAt_finN_des
  blockAt_finN_ser blockAt_initN_des blockAt_initN_ser blockAt_stepN_des blockAt_stepN_ser
  nativeRC sessInlineExtCode_extOKOn_false)


/-! ## §1. `inlOpsExtE` / `inlOpsExtC` & Extended `.pt` Sampler Commutation -/

section InlOpsExt
variable {ℓ : ℕ} {Pt : Type} {O₁ O₂ : Ops (atomicSig ℓ Pt)}

private def inlOpsExtE : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O₁) Γ t → Expr (dynExtOps (Ops.sum O₁ O₂)) Γ t
  | _, _, .var v => .var v | _, _, .unit => .unit | _, _, .bool b => .bool b | _, _, .nat n => .nat n
  | _, _, .add a b => .add (inlOpsExtE a) (inlOpsExtE b) | _, _, .sub a b => .sub (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .mulK k a => .mulK k (inlOpsExtE a) | _, _, .divK k a => .divK k (inlOpsExtE a) | _, _, .modK k a => .modK k (inlOpsExtE a)
  | _, _, .lt a b => .lt (inlOpsExtE a) (inlOpsExtE b) | _, _, .eqN a b => .eqN (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .not a => .not (inlOpsExtE a) | _, _, .and a b => .and (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .ite c a b => .ite (inlOpsExtE c) (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .pair a b => .pair (inlOpsExtE a) (inlOpsExtE b) | _, _, .fst a => .fst (inlOpsExtE a) | _, _, .snd a => .snd (inlOpsExtE a)
  | _, _, .inl a => .inl (inlOpsExtE a) | _, _, .inr a => .inr (inlOpsExtE a)
  | _, _, .none => .none | _, _, .some a => .some (inlOpsExtE a)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtE n) (inlOpsExtE s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtE l) (inlOpsExtE r)
  | _, _, .letE e b => .letE (inlOpsExtE e) (inlOpsExtE b)
  | _, _, .op (Sum.inl o) a => @Expr.op (atomicSig ℓ Pt) (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inl (Sum.inl o)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.idKey isB)) a => @Expr.op (atomicSig ℓ Pt) (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.idKey isB)) (inlOpsExtE a)
  | _, _, .op (Sum.inr (.lIds66 odd)) a => @Expr.op (atomicSig ℓ Pt) (dynExtOps (Ops.sum O₁ O₂)) _ (Sum.inr (.lIds66 odd)) (inlOpsExtE a)
  | _, _, .nil => .nil | _, _, .cons x l => .cons (inlOpsExtE x) (inlOpsExtE l) | _, _, .len l => .len (inlOpsExtE l)
  | _, _, .take n l => .take (inlOpsExtE n) (inlOpsExtE l) | _, _, .appendL K a b => .appendL K (inlOpsExtE a) (inlOpsExtE b)
  | _, _, .findB K l p => .findB K (inlOpsExtE l) (inlOpsExtE p) | _, _, .anyB K l p => .anyB K (inlOpsExtE l) (inlOpsExtE p)
  | _, _, .mapB K l f => .mapB K (inlOpsExtE l) (inlOpsExtE f) | _, _, .foldrB K l z f => .foldrB K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtE f)
  | _, _, .tconst a => .tconst (inlOpsExtE a) | _, _, .tget m i => .tget (inlOpsExtE m) (inlOpsExtE i) | _, _, .tset m i a => .tset (inlOpsExtE m) (inlOpsExtE i) (inlOpsExtE a)

private def inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O₁) I Γ t → Comp (dynExtOps (Ops.sum O₁ O₂)) I Γ t
  | _, _, .ret e => .ret (inlOpsExtE e) | _, _, .bind c k => .bind (inlOpsExtC c) (inlOpsExtC k)
  | _, _, .ite b c d => .ite (inlOpsExtE b) (inlOpsExtC c) (inlOpsExtC d)
  | _, _, .caseOpt e n s => .caseOpt (inlOpsExtE e) (inlOpsExtC n) (inlOpsExtC s)
  | _, _, .caseSum e l r => .caseSum (inlOpsExtE e) (inlOpsExtC l) (inlOpsExtC r)
  | _, _, .sample s e => .sample s (inlOpsExtE e) | _, _, .query g e => .query g (inlOpsExtE e)
  | _, _, .iter n e body => .iter n (inlOpsExtE e) (inlOpsExtC body)
  | _, _, .findM K l p => .findM K (inlOpsExtE l) (inlOpsExtC p) | _, _, .anyM K l p => .anyM K (inlOpsExtE l) (inlOpsExtC p)
  | _, _, .mapM K l f => .mapM K (inlOpsExtE l) (inlOpsExtC f) | _, _, .consumeFirstM K l p mk => .consumeFirstM K (inlOpsExtE l) (inlOpsExtC p) (inlOpsExtE mk)
  | _, _, .foldM K l z f => .foldM K (inlOpsExtE l) (inlOpsExtE z) (inlOpsExtC f)

private theorem noLIdsE_inlOpsExtE : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O₁) Γ t),
    noLIdsE (inlOpsExtE (O₂ := O₂) e) = noLIdsE e := by
  intro Γ t e; induction e with
  | op o _ ih => rcases o with _ | (_ | _) <;> [exact ih; exact ih; rfl]
  | _ => simp only [inlOpsExtE, noLIdsE, *]

private theorem noLIdsC_inlOpsExtC {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O₁) I Γ t),
      noLIdsC (inlOpsExtC (O₂ := O₂) c) = noLIdsC c := by
  intro Γ t c; induction c <;> simp only [inlOpsExtC, noLIdsC, noLIdsE_inlOpsExtE, *]

end InlOpsExt

section Fig8ExtToSessExt
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} (K : MlKem) {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} (decT : PublicKey → Option Pt) {lam : Pt}

private theorem fig8ToSess_elimDynExpr : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
    inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
      (inlOpsE (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
        (elimDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) e)) =
    elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (inlOpsExtE (inlOpsExtE e)) := by
  intro Γ t e; induction e with
  | op o _ ih =>
    rcases o with o | (isB | odd)
    · exact congrArg (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) ih
    · cases isB <;> simp only [inlOpsExtE, elimDynExpr, inlOpsE, Bool.false_eq_true, ↓reduceIte, ih]
    · cases odd <;> (dsimp only [inlOpsExtE, elimDynExpr, inlOpsE]; rw [ih]; rfl)
  | _ => simp only [inlOpsExtE, elimDynExpr, inlOpsE, *]

private theorem fig8ToSess_instDynExpr (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ t),
      inlOpsE (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsE (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (instDynExpr (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB e)) =
      instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (inlOpsExtE (inlOpsExtE e)) := by
  intro Γ t e; induction e with
  | op o _ ih =>
    rcases o with o | (isB | odd)
    · exact congrArg (Expr.op (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (Sum.inl (Sum.inl o))) ih
    · cases isB <;> (simp only [inlOpsExtE, instDynExpr, ← ih]; rfl)
    · cases odd <;> (simp only [inlOpsExtE, instDynExpr, ← ih]; rfl)
  | _ => simp only [inlOpsExtE, instDynExpr, inlOpsE, *]

private theorem fig8ToSess_elimDynComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)) =
      elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) (inlOpsExtC (inlOpsExtC c)) := by
  intro Γ t c; induction c <;> simp only [inlOpsExtC, elimDynComp, inlOpsC, fig8ToSess_elimDynExpr, *]

private theorem fig8ToSess_instDynComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) I Γ t),
      inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
        (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT))
          (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)) =
      instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB (inlOpsExtC (inlOpsExtC c)) := by
  intro Γ t c; induction c <;> simp only [inlOpsExtC, instDynComp, inlOpsC, fig8ToSess_instDynExpr, *]

end Fig8ExtToSessExt

section DropSamplePtBridge

private def extPtSampFn {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I₀ : Iface (atomicSig ℓ Pt) T} {J : Iface (atomicSig ℓ Pt) T'}
    (f : SampFn (withBaseSmp J)) : SampFn (withAtomicSmp I₀)
  | .bool, x => f .bool x | .index n, x => f (.index n) x | .base .bv128, x => f (.base .bv128) x
  | .base .bv256, x => f (.base .bv256) x | .base .bv512, x => f (.base .bv512) x
  | .base .pt, x => (atomicSamplers ℓ Pt).samp (.base .pt) x

private def reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') : SampQTbl (reSampI I f) T' :=
  fun s => match stbl s with | none => none | some sq => some { q := sq.q, dec := sq.dec }

private theorem isSome_reSampStbl {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} (f : SampFn I) (stbl : SampQTbl I T') (s : I.smp.Samp) :
    (reSampStbl f stbl s).isSome = (stbl s).isSome := by
  dsimp only [reSampStbl]; cases stbl s <;> rfl

section ToLiftF
variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₀ : Iface (atomicSig ℓ Pt) T}
  (fPt : SampFn (withAtomicSmp I₀)) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl (withAtomicSmp I₀) T')

private def toLiftF : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t →
    Comp O (withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) Γ t
  | _, _, .ret e => .ret e | _, _, .bind c k => .bind (toLiftF c) (toLiftF k)
  | _, _, .ite b c d => .ite b (toLiftF c) (toLiftF d) | _, _, .caseOpt e n s => .caseOpt e (toLiftF n) (toLiftF s)
  | _, _, .caseSum e l r => .caseSum e (toLiftF l) (toLiftF r)
  | _, _, .sample s e => .sample (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) s e
  | _, _, .query qg e => match qg with
    | Sum.inl g => .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) (Sum.inl g) e
    | Sum.inr (Sum.inl ⟨s, hs⟩) => .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl fPt stbl s).trans hs⟩)) e
    | Sum.inr (Sum.inr g) => .query (I := withOpQ (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl)) (Sum.inr (Sum.inr g)) e
  | _, _, .iter n e body => .iter n e (toLiftF body) | _, _, .findM K l p => .findM K l (toLiftF p)
  | _, _, .anyM K l p => .anyM K l (toLiftF p) | _, _, .mapM K l g => .mapM K l (toLiftF g)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K l (toLiftF p) mk | _, _, .foldM K l z g => .foldM K l z (toLiftF g)

private theorem toLiftF_renameM : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (d : Comp O (withOpQ (withAtomicSmp I₀) Emb tbl stbl) Γ t),
    toLiftF fPt Emb tbl stbl (d.renameM ξ) = (toLiftF fPt Emb tbl stbl d).renameM ξ := by
  intro Γ Δ ξ t d; induction d generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query qg _ => rcases qg with _ | (⟨_, _⟩ | _) <;> rfl
  | _ => simp only [Comp.renameM, toLiftF, *]

private theorem toLiftF_liftE : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t),
    toLiftF fPt Emb tbl stbl (liftE (withAtomicSmp I₀) Emb tbl stbl e) =
      liftE (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a ih =>
    dsimp only [liftE]; split_ifs with h
    · dsimp only [toLiftF]; rw [ih]; rfl
    · unfold guardQ; split_ifs <;> simp [toLiftF, ih]
  | _ => dsimp only [liftE, guardQ]; split_ifs <;> simp [toLiftF, Comp.wk1, Comp.wk2, toLiftF_renameM, *]

omit [SampleableType Pt] in
private theorem liftC_sample_eq {I : Iface (atomicSig ℓ Pt) T} (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ : List (Ty (atomicSig ℓ Pt))} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) :
    (∀ (hs : (stbl s).isSome = true),
      (qFree tbl e = true → liftC I Emb tbl stbl (.sample s e) = .query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) e) ∧
      (¬ qFree tbl e = true → liftC I Emb tbl stbl (.sample s e) = .bind (liftE I Emb tbl stbl e) (.query (I := withOpQ I Emb tbl stbl) (.inr (.inl ⟨s, hs⟩)) (.var .zero)))) ∧
    (∀ (_ : ¬ (stbl s).isSome = true),
      (qFree tbl e = true → liftC I Emb tbl stbl (.sample s e) = .sample (I := withOpQ I Emb tbl stbl) s e) ∧
      (¬ qFree tbl e = true → liftC I Emb tbl stbl (.sample s e) = .bind (liftE I Emb tbl stbl e) (.sample (I := withOpQ I Emb tbl stbl) s (.var .zero)))) :=
  ⟨fun hs => ⟨fun hq => by dsimp only [liftC, guardQ]; rw [dite_eq_left_of_eq_true (eq_true hs)]; simp only [hq, ↓reduceIte]; rfl,
      fun hq => by dsimp only [liftC, guardQ]; rw [dite_eq_left_of_eq_true (eq_true hs)]; simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]⟩,
   fun hs => ⟨fun hq => by dsimp only [liftC, guardQ]; rw [dite_eq_right_of_eq_false (eq_false hs)]; simp only [hq, ↓reduceIte]; rfl,
      fun hq => by dsimp only [liftC, guardQ]; rw [dite_eq_right_of_eq_false (eq_false hs)]; simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]⟩⟩

omit [SampleableType Pt] in
private theorem liftC_query_eq {I : Iface (atomicSig ℓ Pt) T} (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ : List (Ty (atomicSig ℓ Pt))} (g : I.Tag) (e : Expr O Γ (I.dom g)) :
    (qFree tbl e = true → liftC I Emb tbl stbl (.query g e) = .query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) e) ∧
    (¬ qFree tbl e = true → liftC I Emb tbl stbl (.query g e) = .bind (liftE I Emb tbl stbl e) (.query (I := withOpQ I Emb tbl stbl) (.inr (.inr g)) (.var .zero))) :=
  ⟨fun hq => by dsimp only [liftC, guardQ]; simp only [hq, ↓reduceIte]; rfl,
   fun hq => by dsimp only [liftC, guardQ]; simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]⟩

private theorem toLiftF_liftC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O (withAtomicSmp I₀) Γ t),
    toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl c) =
      liftC (reSampI (withAtomicSmp I₀) fPt) Emb tbl (reSampStbl fPt stbl) (reSampC fPt c) := by
  intro Γ t c; induction c with
  | ret e => exact toLiftF_liftE fPt Emb tbl stbl e
  | bind _ _ ih1 ih2 => simp [reSampC, liftC, toLiftF, ih1, ih2]
  | sample s e =>
    let I_re := reSampI (withAtomicSmp I₀) fPt
    let s' : I_re.smp.Samp := s; let e' : Expr O _ (I_re.smp.sDom s') := e
    change toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl (.sample s e)) =
      liftC I_re Emb tbl (reSampStbl fPt stbl) (Comp.sample (I := I_re) s' e')
    by_cases hs : (stbl s).isSome = true
    · have hs' : (reSampStbl fPt stbl s').isSome = true := (isSome_reSampStbl fPt stbl s).trans hs
      by_cases hq : qFree tbl e = true
      · rw [(liftC_sample_eq Emb tbl stbl s e).1 hs |>.1 hq, (liftC_sample_eq Emb tbl (reSampStbl fPt stbl) s' e').1 hs' |>.1 hq]; rfl
      · rw [(liftC_sample_eq Emb tbl stbl s e).1 hs |>.2 hq, (liftC_sample_eq Emb tbl (reSampStbl fPt stbl) s' e').1 hs' |>.2 hq]
        dsimp only [toLiftF]; rw [toLiftF_liftE]; rfl
    · have hs' : ¬ (reSampStbl fPt stbl s').isSome = true := by rwa [isSome_reSampStbl fPt stbl s]
      by_cases hq : qFree tbl e = true
      · rw [(liftC_sample_eq Emb tbl stbl s e).2 hs |>.1 hq, (liftC_sample_eq Emb tbl (reSampStbl fPt stbl) s' e').2 hs' |>.1 hq]; rfl
      · rw [(liftC_sample_eq Emb tbl stbl s e).2 hs |>.2 hq, (liftC_sample_eq Emb tbl (reSampStbl fPt stbl) s' e').2 hs' |>.2 hq]
        dsimp only [toLiftF]; rw [toLiftF_liftE]; rfl
  | query g e =>
    let I_re := reSampI (withAtomicSmp I₀) fPt
    let g' : I_re.Tag := g; let e' : Expr O _ (I_re.dom g') := e
    change toLiftF fPt Emb tbl stbl (liftC (withAtomicSmp I₀) Emb tbl stbl (.query g e)) =
      liftC I_re Emb tbl (reSampStbl fPt stbl) (Comp.query (I := I_re) g' e')
    by_cases hq : qFree tbl e = true
    · rw [(liftC_query_eq Emb tbl stbl g e).1 hq, (liftC_query_eq Emb tbl (reSampStbl fPt stbl) g' e').1 hq]; rfl
    · rw [(liftC_query_eq Emb tbl stbl g e).2 hq, (liftC_query_eq Emb tbl (reSampStbl fPt stbl) g' e').2 hq]
      dsimp only [toLiftF]; rw [toLiftF_liftE]; rfl
  | _ => dsimp only [reSampC, liftC]; split_ifs <;> simp [toLiftF, Comp.wk1, toLiftF_liftE, toLiftF_renameM, *]

private theorem cost_toLiftF_eq : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t),
    (toLiftF fPt Emb tbl stbl d).cost = d.cost := by
  intro Γ t d; induction d with
  | ret _ | sample _ _ => rfl
  | query g _ => rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | _ => simp only [toLiftF, Comp.cost, *]

end ToLiftF

section TagFwd
variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {O : Ops (atomicSig ℓ Pt)}
  {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} {I₀ : Iface (atomicSig ℓ Pt) T}
  {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl (withAtomicSmp I₀) T'}

private abbrev SrcIf (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :=
  withOpQ (reSampI (withAtomicSmp I₀) (extPtSampFn (I₀ := I₀) f)) Emb tbl (reSampStbl (extPtSampFn (I₀ := I₀) f) stbl)
private abbrev DstIf (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :=
  reSampI (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) f

private def mapTagF (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f).Tag →
    (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f).Tag
  | Sum.inl g => Sum.inl g
  | Sum.inr (Sum.inl ⟨s, hs⟩) => Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)
  | Sum.inr (Sum.inr g) => Sum.inr (Sum.inr g)

private def ansLiftF (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) :
    AnsPred (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f) :=
  fun qg x y => match qg, x, y with
    | Sum.inl g, x, y => Ans (Sum.inl g) x y
    | Sum.inr (Sum.inl ⟨s, hs⟩), x, y => Ans (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) x y
    | Sum.inr (Sum.inr g), x, y => Ans (Sum.inr (Sum.inr g)) x y

private def liftPtEC' (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (EC : ExtCodeC O (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) :
    ExtCodeC O (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f) where
  ite := EC.ite; iteLen := EC.iteLen; iteReq := EC.iteReq
  caseOpt := EC.caseOpt; caseOptLen := EC.caseOptLen; caseOptReq := EC.caseOptReq
  caseSum := EC.caseSum; caseSumLen := EC.caseSumLen; caseSumReq := EC.caseSumReq
  sample s ge le := match s with
    | .bool => EC.sample .bool ge le | .index n => EC.sample (.index n) ge le
    | .base .bv128 => EC.sample (.base .bv128) ge le | .base .bv256 => EC.sample (.base .bv256) ge le
    | .base .bv512 => EC.sample (.base .bv512) ge le | .base .pt => fun _ _ _ => []
  sampleLen s le := match s with
    | .bool => EC.sampleLen .bool le | .index n => EC.sampleLen (.index n) le
    | .base .bv128 => EC.sampleLen (.base .bv128) le | .base .bv256 => EC.sampleLen (.base .bv256) le
    | .base .bv512 => EC.sampleLen (.base .bv512) le | .base .pt => 0
  sampleReq s re := match s with
    | .bool => EC.sampleReq .bool re | .index n => EC.sampleReq (.index n) re
    | .base .bv128 => EC.sampleReq (.base .bv128) re | .base .bv256 => EC.sampleReq (.base .bv256) re
    | .base .bv512 => EC.sampleReq (.base .bv512) re | .base .pt => 0
  query g ge le := match g with
    | Sum.inl g => EC.query (Sum.inl g) ge le
    | Sum.inr (Sum.inl ⟨s, hs⟩) => EC.query (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) ge le
    | Sum.inr (Sum.inr g) => EC.query (Sum.inr (Sum.inr g)) ge le
  queryLen g le := match g with
    | Sum.inl g => EC.queryLen (Sum.inl g) le
    | Sum.inr (Sum.inl ⟨s, hs⟩) => EC.queryLen (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) le
    | Sum.inr (Sum.inr g) => EC.queryLen (Sum.inr (Sum.inr g)) le
  queryReq g re := match g with
    | Sum.inl g => EC.queryReq (Sum.inl g) re
    | Sum.inr (Sum.inl ⟨s, hs⟩) => EC.queryReq (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) re
    | Sum.inr (Sum.inr g) => EC.queryReq (Sum.inr (Sum.inr g)) re
  iter := EC.iter; iterLen := EC.iterLen; iterReq := EC.iterReq
  findM := EC.findM; findMLen := EC.findMLen; findMReq := EC.findMReq
  anyM := EC.anyM; anyMLen := EC.anyMLen; anyMReq := EC.anyMReq
  mapM := EC.mapM; mapMLen := EC.mapMLen; mapMReq := EC.mapMReq
  consumeFirstM := EC.consumeFirstM; consumeFirstMLen := EC.consumeFirstMLen; consumeFirstMReq := EC.consumeFirstMReq
  foldM := EC.foldM; foldMLen := EC.foldMLen; foldMReq := EC.foldMReq
  sampX s x := match s with
    | .bool => EC.sampX .bool x | .index n => EC.sampX (.index n) x
    | .base .bv128 => EC.sampX (.base .bv128) x | .base .bv256 => EC.sampX (.base .bv256) x
    | .base .bv512 => EC.sampX (.base .bv512) x | .base .pt => 0
  queryX g x := match g, x with
    | Sum.inl g, x => EC.queryX (Sum.inl g) x
    | Sum.inr (Sum.inl ⟨s, hs⟩), x => EC.queryX (Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)) x
    | Sum.inr (Sum.inr g), x => EC.queryX (Sum.inr (Sum.inr g)) x

private def tagFwd (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    QueryImpl (unifSpec + wireSpec (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f))
      (OracleComp (unifSpec + wireSpec (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)))
  | Sum.inl u => liftM ((unifSpec + wireSpec (DstIf f)).query (Sum.inl u))
  | Sum.inr ⟨qg, x⟩ => match qg, x with
    | Sum.inl g, x => liftM ((unifSpec + wireSpec (DstIf f)).query (Sum.inr ⟨Sum.inl g, x⟩))
    | Sum.inr (Sum.inl ⟨s, hs⟩), x => liftM ((unifSpec + wireSpec (DstIf f)).query
        (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩), x⟩))
    | Sum.inr (Sum.inr g), x => liftM ((unifSpec + wireSpec (DstIf f)).query (Sum.inr ⟨Sum.inr (Sum.inr g), x⟩))

private theorem support_tagFwd_eq (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    {β : Type} (M : OracleComp (unifSpec + wireSpec (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) β) :
    support (simulateQ (tagFwd (O := O) f) M) = support M := by
  have hmem : ∀ {ιQ : Type} {S : OracleSpec ιQ} (q₀ : S.Domain) (a : S.Range q₀),
      a ∈ support (liftM (OracleSpec.query q₀) : OracleComp S _) := fun _ a => by rw [support_liftM]; exact ⟨a, rfl⟩
  induction M using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q mx ih =>
    rcases q with u | ⟨g | (⟨s, hs⟩ | g), x⟩ <;> (
      simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd]
      ext z; rw [mem_support_bind_iff, mem_support_bind_iff]
      exact ⟨fun ⟨a, _, ha⟩ => ⟨a, hmem _ a, (ih a) ▸ ha⟩, fun ⟨a, _, ha⟩ => ⟨a, hmem _ a, (ih a).symm ▸ ha⟩⟩)

open Classical in
private theorem ansGuard_tagFwd_run (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) α) :
    (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f) oa)).run =
      simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard _ (ansLiftF f Ans)) oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [OptionT.run_pure]
  | query_bind q mx ih =>
    rcases q with u | ⟨g | (⟨s, hs⟩ | g), x⟩
    · have hL : (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f)
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inl u)) >>= mx))).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inl u)) >>=
            fun y => (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f) (mx y))).run := by
        have ht : simulateQ (tagFwd (O := O) f) (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inl u)) >>= mx) =
            liftM ((unifSpec + wireSpec (DstIf f)).query (.inl u)) >>= fun y => simulateQ (tagFwd (O := O) f) (mx y) := by
          simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd]; rfl
        rw [ht]; exact run_simulateQ_ansGuard_inl Ans u _
      have hR : simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans))
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inl u)) >>= mx)).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inl u)) >>=
            fun y => simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans)) (mx y)).run := by
        rw [run_simulateQ_ansGuard_inl]; simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd]; rfl
      exact hL.trans ((bind_congr ih).trans hR.symm)
    · have hL : (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f)
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inl g, x⟩)) >>= mx))).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨Sum.inl g, x⟩)) >>=
            fun y => if Ans (Sum.inl g) x y then (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f) (mx y))).run else pure none := by
        have ht : simulateQ (tagFwd (O := O) f) (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inl g, x⟩)) >>= mx) =
            liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨Sum.inl g, x⟩)) >>= fun y => simulateQ (tagFwd (O := O) f) (mx y) := by
          simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd]; rfl
        rw [ht]; exact run_simulateQ_ansGuard_inr Ans (Sum.inl g) x _
      have hR : simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans))
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inl g, x⟩)) >>= mx)).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨Sum.inl g, x⟩)) >>=
            fun y => simulateQ (tagFwd (O := O) f) (if ansLiftF f Ans (Sum.inl g) x y then (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans)) (mx y)).run else pure none) :=
        (congrArg (simulateQ (tagFwd (O := O) f)) (run_simulateQ_ansGuard_inr (ansLiftF f Ans) (Sum.inl g) x mx)).trans
          (by simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd]; rfl)
      refine hL.trans ((bind_congr fun y => ?_).trans hR.symm)
      by_cases hA : Ans (Sum.inl g) x y
      · simp only [ansLiftF, hA, ↓reduceIte]; exact ih y
      · simp only [ansLiftF, hA, ↓reduceIte, simulateQ_pure]
    · let g_dst : (DstIf f).Tag := Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl (extPtSampFn (I₀ := I₀) f) stbl s).symm.trans hs⟩)
      have hL : (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f)
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inr (Sum.inl ⟨s, hs⟩), x⟩)) >>= mx))).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨g_dst, x⟩)) >>=
            fun y => if Ans g_dst x y then (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f) (mx y))).run else pure none := by
        have ht : simulateQ (tagFwd (O := O) f) (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inr (Sum.inl ⟨s, hs⟩), x⟩)) >>= mx) =
            liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨g_dst, x⟩)) >>= fun y => simulateQ (tagFwd (O := O) f) (mx y) := by
          simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd, g_dst]; rfl
        rw [ht]; exact run_simulateQ_ansGuard_inr Ans g_dst x _
      have hR : simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans))
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inr (Sum.inl ⟨s, hs⟩), x⟩)) >>= mx)).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨g_dst, x⟩)) >>=
            fun y => simulateQ (tagFwd (O := O) f) (if ansLiftF f Ans (Sum.inr (Sum.inl ⟨s, hs⟩)) x y then (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans)) (mx y)).run else pure none) :=
        (congrArg (simulateQ (tagFwd (O := O) f)) (run_simulateQ_ansGuard_inr (ansLiftF f Ans) (Sum.inr (Sum.inl ⟨s, hs⟩)) x mx)).trans
          (by simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd, g_dst]; rfl)
      refine hL.trans ((bind_congr fun y => ?_).trans hR.symm)
      by_cases hA : Ans g_dst x y
      · simp only [ansLiftF, g_dst, hA, ↓reduceIte]; exact ih y
      · simp only [ansLiftF, g_dst, hA, ↓reduceIte, simulateQ_pure]
    · have hL : (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f)
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>= mx))).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>=
            fun y => if Ans (Sum.inr (Sum.inr g)) x y then (simulateQ (ansGuard (DstIf f) Ans) (simulateQ (tagFwd (O := O) f) (mx y))).run else pure none := by
        have ht : simulateQ (tagFwd (O := O) f) (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>= mx) =
            liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>= fun y => simulateQ (tagFwd (O := O) f) (mx y) := by
          simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd]; rfl
        rw [ht]; exact run_simulateQ_ansGuard_inr Ans (Sum.inr (Sum.inr g)) x _
      have hR : simulateQ (tagFwd (O := O) f) (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans))
          (liftM ((unifSpec + wireSpec (SrcIf f)).query (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>= mx)).run =
          liftM ((unifSpec + wireSpec (DstIf f)).query (.inr ⟨Sum.inr (Sum.inr g), x⟩)) >>=
            fun y => simulateQ (tagFwd (O := O) f) (if ansLiftF f Ans (Sum.inr (Sum.inr g)) x y then (simulateQ (ansGuard (SrcIf f) (ansLiftF f Ans)) (mx y)).run else pure none) :=
        (congrArg (simulateQ (tagFwd (O := O) f)) (run_simulateQ_ansGuard_inr (ansLiftF f Ans) (Sum.inr (Sum.inr g)) x mx)).trans
          (by simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, tagFwd]; rfl)
      refine hL.trans ((bind_congr fun y => ?_).trans hR.symm)
      by_cases hA : Ans (Sum.inr (Sum.inr g)) x y
      · simp only [ansLiftF, hA, ↓reduceIte]; exact ih y
      · simp only [ansLiftF, hA, ↓reduceIte, simulateQ_pure]

private theorem gsupp_tagFwd_eq (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) α) :
    gsupp (DstIf f) Ans (simulateQ (tagFwd (O := O) f) oa) = gsupp _ (ansLiftF f Ans) oa := by
  dsimp only [gsupp]; rw [ansGuard_tagFwd_run, support_tagFwd_eq]

private theorem ansLiftF_finiteAll (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    {Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)}
    (hfin : GsuppFiniteAll (DstIf f) Ans) : GsuppFiniteAll (SrcIf f) (ansLiftF f Ans) := fun oa => by
  rw [← gsupp_tagFwd_eq f Ans oa]; exact hfin (simulateQ (tagFwd f) oa)

private theorem wireCoins_tagFwd (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    {α : Type} (p : ProbComp α) :
    simulateQ (wireCoins (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) p =
      simulateQ (tagFwd (O := O) f) (simulateQ (wireCoins (SrcIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) p) := by
  rw [← QueryImpl.simulateQ_compose]; congr 1

private theorem wireEval_dropSamplePt_eq_tagFwd (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true) (ρ : Env Γ),
      wireEval (reSampC f (dropSamplePtC d hd)) ρ =
        simulateQ (tagFwd (O := O) f) (wireEval (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ) := by
  intro Γ t d; induction d with
  | ret _ => intros; simp [dropSamplePtC, reSampC, toLiftF, wireEval]
  | query g e =>
    intro _ ρ
    rcases g with g | (⟨s, hs⟩ | g)
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd f) (Sum.inr ⟨Sum.inl g, e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd f)
        (Sum.inr ⟨Sum.inr (Sum.inl ⟨s, (isSome_reSampStbl _ stbl s).trans hs⟩), e.eval ρ⟩)).symm
    · dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
      exact (simulateQ_HasQuery_query (impl := tagFwd f)
        (Sum.inr ⟨Sum.inr (Sum.inr g), e.eval ρ⟩)).symm
  | sample s _ =>
    intro hd _; rcases s with _ | _ | (_ | _ | _ | _)
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact wireCoins_tagFwd f _
    · exact nomatch hd
  | bind c k ihc ihk =>
    intro hd ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval, ihc _ ρ, simulateQ_bind]
    exact bind_congr fun x => ihk _ (.cons x ρ)
  | ite b c d ihc ihd => intro hd ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e n s ihn ihs => intro hd ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e l r ihl ihr => intro hd ρ; simp only [dropSamplePtC, reSampC, toLiftF, wireEval]; cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter n e body ih =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    generalize e.eval ρ = a; induction n generalizing a with
    | zero => simp [ReductionDsl.iterM]
    | succ n ihn => simp only [ReductionDsl.iterM, ih hd (.cons a ρ), simulateQ_bind]; exact bind_congr (ihn hd)
  | findM K l p ih =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    generalize (l.eval ρ).take K = xs; induction xs with
    | nil => simp [ReductionDsl.findML]
    | cons x xs ihx => simp only [ReductionDsl.findML, ih hd (.cons x ρ), simulateQ_bind]; refine bind_congr fun b => ?_; cases b <;> simp [ihx]
  | anyM K l p ih =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    generalize (l.eval ρ).take K = xs; induction xs with
    | nil => simp [ReductionDsl.anyML]
    | cons x xs ihx => simp only [ReductionDsl.anyML, ih hd (.cons x ρ), simulateQ_bind]; refine bind_congr fun b => ?_; cases b <;> simp [ihx]
  | mapM K l g ih =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    generalize (l.eval ρ).take K = xs; induction xs with
    | nil => simp [ReductionDsl.mapML]
    | cons x xs ihx => simp only [ReductionDsl.mapML, ih hd (.cons x ρ), simulateQ_bind]; exact bind_congr fun _ => by simp [ihx]
  | consumeFirstM K l p mk ih =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    generalize (l.eval ρ).take K = xs; induction xs with
    | nil => simp [ReductionDsl.consumeFirstML]
    | cons x xs ihx =>
      simp only [ReductionDsl.consumeFirstML, ih hd (.cons x ρ), simulateQ_bind]
      refine bind_congr fun b => ?_; cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ihx, simulateQ_bind]; exact bind_congr fun _ => by simp
      · simp
  | foldM K l z g ih =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval]
    generalize (l.eval ρ).take K = xs; generalize z.eval ρ = z0; induction xs generalizing z0 with
    | nil => simp [ReductionDsl.foldML]
    | cons x xs ihx => simp only [ReductionDsl.foldML, ih hd (.cons x (.cons z0 ρ)), simulateQ_bind]; exact bind_congr ihx

private theorem gsupp_iterM_tagFwd (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t)
    (body : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) (t :: Γ) t)
    (hd : noSamp isSamplePt body = true) (ρ : Env Γ) (j : ℕ) :
    gsupp _ Ans (ReductionDsl.iterM (fun a => wireEval (reSampC f (dropSamplePtC body hd)) (.cons a ρ)) j (e.eval ρ)) =
      gsupp _ (ansLiftF f Ans) (ReductionDsl.iterM (fun a => wireEval (toLiftF _ Emb tbl stbl body) (.cons a ρ)) j (e.eval ρ)) := by
  have hw := wireEval_dropSamplePt_eq_tagFwd f (.iter j e body) hd ρ
  dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval] at hw; rw [hw, gsupp_tagFwd_eq f Ans]

private theorem gsupp_foldML_tagFwd (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f))
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (l : Expr O Γ (.list a)) (z : Expr O Γ b)
    (g : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) (a :: b :: Γ) b)
    (hd : noSamp isSamplePt g = true) (ρ : Env Γ) (j : ℕ) :
    gsupp _ Ans (ReductionDsl.foldML (fun x acc => wireEval (reSampC f (dropSamplePtC g hd)) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) =
      gsupp _ (ansLiftF f Ans) (ReductionDsl.foldML (fun x acc => wireEval (toLiftF _ Emb tbl stbl g) (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)) := by
  have hw := wireEval_dropSamplePt_eq_tagFwd f (.foldM j (.take (.nat j) l) z g) hd ρ
  dsimp only [dropSamplePtC, reSampC, toLiftF, wireEval, Expr.eval] at hw
  simp only [List.take_take, min_self] at hw; rw [hw, gsupp_tagFwd_eq f Ans]

private theorem compFitsW_dropSamplePt_iff_toLiftF {w : ℕ}
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true) (ρ : Env Γ),
      compFitsW w enc Ans (reSampC f (dropSamplePtC d hd)) ρ ↔
        compFitsW w enc (ansLiftF f Ans) (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  intro Γ t d; induction d with
  | ret _ => intros; exact Iff.rfl
  | query g _ => intro _ _; rcases g with _ | (⟨_, _⟩ | _) <;> exact Iff.rfl
  | sample s _ => intro hd _; rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | exact nomatch hd
  | bind c k ihc ihk =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]
    rw [wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]
    exact and_congr (ihc _ ρ) (forall_congr' fun x => imp_congr_right fun _ => and_congr_right fun _ => ihk _ (.cons x ρ))
  | ite b c d ihc ihd => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]; refine and_congr_right fun _ => ?_; split_ifs <;> [exact ihc _ ρ; exact ihd _ ρ]
  | caseOpt e n s ihn ihs => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]; refine and_congr_right fun _ => ?_; cases e.eval ρ <;> [exact ihn _ ρ; exact ihs _ _]
  | caseSum e l r ihl ihr => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]; refine and_congr_right fun _ => ?_; cases e.eval ρ <;> [exact ihl _ _; exact ihr _ _]
  | iter n e body ih => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]; simp only [gsupp_iterM_tagFwd f Ans e body hd ρ, ih hd]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]; simp only [ih hd]
  | foldM _ l z g ih => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, compFitsW]; simp only [gsupp_foldML_tagFwd f Ans l z g hd ρ, ih hd]

private theorem exactX_dropSamplePt_eq_toLiftF (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)))
    (Ans : AnsPred (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f))
    (E : ExtCode O) (EC : ExtCodeC O (DstIf (O := O) (Emb := Emb) (tbl := tbl) (stbl := stbl) f)) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t)
      (hd : noSamp isSamplePt d = true) (ρ : Env Γ),
      exactX Ans E EC (reSampC f (dropSamplePtC d hd)) ρ =
        exactX (ansLiftF f Ans) E (liftPtEC' f EC) (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) ρ := by
  intro Γ t d; induction d with
  | ret _ => intros; rfl
  | query g _ => intro _ _; rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | sample s _ => intro hd _; rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch hd
  | bind c k ihc ihk =>
    intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]
    rw [ihc _ ρ, wireEval_dropSamplePt_eq_tagFwd f c (Bool.and_eq_true_iff.mp hd).1 ρ, gsupp_tagFwd_eq f Ans]; simp only [ihk]
  | ite _ c d ihc ihd => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; rw [ihc _ ρ, ihd _ ρ]
  | caseOpt e _ _ ihn ihs => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; cases e.eval ρ <;> simp only [Option.elim_none, Option.elim_some, ihn _ ρ, ihs]
  | caseSum e _ _ ihl ihr => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; cases e.eval ρ <;> simp only [Sum.elim_inl, Sum.elim_inr, ihl, ihr]
  | iter _ e body ih => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; simp only [gsupp_iterM_tagFwd f Ans e body hd ρ, ih hd]
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; simp only [ih hd]
  | foldM _ l z g ih => intro hd ρ; dsimp only [dropSamplePtC, reSampC, toLiftF, exactX]; simp only [gsupp_foldML_tagFwd f Ans l z g hd ρ, ih hd]

private theorem compNodes_dropSamplePt_eq_toLiftF (f : SampFn (withBaseSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl))) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withAtomicSmp (withOpQ (withAtomicSmp I₀) Emb tbl stbl)) Γ t) (hd : noSamp isSamplePt d = true),
      compNodes (reSampC f (dropSamplePtC d hd)) = compNodes (toLiftF (extPtSampFn (I₀ := I₀) f) Emb tbl stbl d) := by
  intro Γ t d; induction d with
  | ret _ => intros; rfl
  | query g _ => intro _; rcases g with _ | (⟨_, _⟩ | _) <;> rfl
  | sample s _ => intro hd; rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch hd
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro hd; simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    intro hd; simp only [dropSamplePtC, reSampC, toLiftF, compNodes, ih hd]

end TagFwd

private theorem maxLIdsC_reSampC_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (f : SampFn I) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      maxLIdsC (reSampC f c) = maxLIdsC c := by
  intro Γ t c; induction c <;> simp only [reSampC, maxLIdsC, *] <;> rfl

end DropSamplePtBridge

/-! ## §3. Unified `liftReC` Transfers for `elimDynComp` (`noLIdsC = true`) -/

section LiftReElimDyn
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

theorem wireEval_liftReC_elimDynComp_eq
    (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t)
    (ρ : Env Γ) :
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c))
      (appendEnv ρ (.cons (idA, idB) .nil)) =
    wireEval (liftReC C K Dh encPt encT decT lam I hw0 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)) ρ := by
  let L_s := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
  let fPt : SampFn (withAtomicSmp I) := extPtSampFn (I₀ := I) f
  let I_f := reSampI (withAtomicSmp I) fPt
  let stbl_f := reSampStbl fPt stbl
  let c_f : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I_f Γ t :=
    reSampC fPt (inlOpsExtC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
      (inlOpsExtC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c))
  let d_elim := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)))
  let hd_elim := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) c)))
  let d_inst := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)))
  let hd_inst := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB c)))
  change wireEval (reSampC f (dropSamplePtC (J := J) d_elim hd_elim)) _ =
    wireEval (reSampC f (dropSamplePtC (J := J) d_inst hd_inst)) _
  rw [wireEval_dropSamplePt_eq_tagFwd f d_elim hd_elim _, wireEval_dropSamplePt_eq_tagFwd f d_inst hd_inst _]
  have hE : toLiftF fPt Emb tbl stbl d_elim = liftC I_f Emb tbl stbl_f (elimDynComp L_s c_f) := by
    dsimp only [d_elim, c_f]; rw [fig8ToSess_elimDynComp K decT c, toLiftF_liftC, reSampC_elimDynComp]
  have hI : toLiftF fPt Emb tbl stbl d_inst = liftC I_f Emb tbl stbl_f (instDynComp L_s idA idB c_f) := by
    dsimp only [d_inst, c_f]; rw [fig8ToSess_instDynComp K decT idA idB c, toLiftF_liftC, reSampC_instDynComp]
  rw [hE, hI, wireEval_liftC_elimDynComp_eq emb I_f Emb tbl stbl_f (fun _ => rfl) idA idB c_f ρ]

private theorem liftReC_elimDynComp_transfers (hWin : RAMWordWindow w)
    (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) Γ t) (hno : noLIdsC c = true) :
    let LiftF := pureOpLiftFig8 ℓ Pt C Dh encPt encT lam
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let c_elim := liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp LiftF c)
    let c_inst := liftReC C K Dh encPt encT decT lam I hw0 (instDynComp LiftF idA idB c)
    (∀ ρ : Env Γ, wireEval c_elim (appendEnv ρ (.cons (idA, idB) .nil)) = wireEval c_inst ρ) ∧
    (∀ ρ : Env Γ, compFitsW w (aEnc ℓ Pt) Ans c_inst ρ → compFitsW w (aEnc ℓ Pt) Ans c_elim (appendEnv ρ (.cons (idA, idB) .nil))) ∧
    (∀ ρ : Env Γ, exactX Ans E_sess EC_re c_elim (appendEnv ρ (.cons (idA, idB) .nil)) ≤ exactX Ans E_sess EC_re c_inst ρ) ∧
    compNodes c_elim ≤ 9 * compNodes c_inst ∧ c_elim.cost ≤ c_inst.cost := by
  intro LiftF f E_sess EC_re c_elim c_inst
  let L_s := pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  let Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W
  let tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam
  let stbl := ptStbl ℓ Pt W I
  let J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
  let fPt : SampFn (withAtomicSmp I) := extPtSampFn (I₀ := I) f
  let I_f := reSampI (withAtomicSmp I) fPt
  let stbl_f := reSampStbl fPt stbl
  let c_f : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I_f Γ t :=
    reSampC fPt (inlOpsExtC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
      (inlOpsExtC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT) (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c))
  have hmax0 : maxLIdsC c_f = 0 := by
    rw [maxLIdsC_reSampC_eq]; apply maxLIdsC_eq_zero_of_noLIds; rw [noLIdsC_inlOpsExtC, noLIdsC_inlOpsExtC]; exact hno
  let d_elim := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let hd_elim := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (elimDynComp LiftF c)))
  let d_inst := liftC (withAtomicSmp I) Emb tbl stbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  let hd_inst := noSamplePt_liftC W I tbl (inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K) (inlOpsC (instDynComp LiftF idA idB c)))
  have hElimEq : toLiftF fPt Emb tbl stbl d_elim = liftC I_f Emb tbl stbl_f (elimDynComp L_s c_f) := by
    dsimp only [d_elim, c_f]; rw [fig8ToSess_elimDynComp K decT c, toLiftF_liftC, reSampC_elimDynComp]
  have hInstEq : toLiftF fPt Emb tbl stbl d_inst = liftC I_f Emb tbl stbl_f (instDynComp L_s idA idB c_f) := by
    dsimp only [d_inst, c_f]; rw [fig8ToSess_instDynComp K decT idA idB c, toLiftF_liftC, reSampC_instDynComp]
  have hc_elim : c_elim = reSampC f (dropSamplePtC (J := J) d_elim hd_elim) := rfl
  have hc_inst : c_inst = reSampC f (dropSamplePtC (J := J) d_inst hd_inst) := rfl
  refine ⟨wireEval_liftReC_elimDynComp_eq C K Dh encPt encT decT lam I hw0 idA idB c, ?_, ?_, ?_, ?_⟩
  · intro ρ hfit
    rw [hc_inst, compFitsW_dropSamplePt_iff_toLiftF (aEnc ℓ Pt) f Ans d_inst hd_inst ρ, hInstEq] at hfit
    rw [hc_elim, compFitsW_dropSamplePt_iff_toLiftF (aEnc ℓ Pt) f Ans d_elim hd_elim _, hElimEq]
    exact compFitsW_liftC_elimDynComp emb hWin I_f Emb tbl stbl_f (fun _ => rfl) (ansLiftF f Ans) idA idB c_f ρ hfit
  · intro ρ
    rw [hc_elim, hc_inst, exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_elim hd_elim _,
      exactX_dropSamplePt_eq_toLiftF f Ans E_sess EC_re d_inst hd_inst _, hElimEq, hInstEq]
    have hle := exactX_liftC_elimDynComp_le emb I_f Emb tbl stbl_f (fun _ => rfl) (ansLiftF f Ans) (ansLiftF_finiteAll f hfin) E_sess (liftPtEC' f EC_re) idA idB c_f ρ
    rw [hmax0, Nat.mul_zero, Nat.add_zero] at hle; exact hle
  · rw [hc_elim, hc_inst, compNodes_dropSamplePt_eq_toLiftF f d_elim hd_elim, compNodes_dropSamplePt_eq_toLiftF f d_inst hd_inst, hElimEq, hInstEq]
    exact compNodes_liftC_elimDynComp_le emb I_f Emb tbl stbl_f (fun _ => rfl) idA idB c_f
  · rw [hc_elim, hc_inst, cost_reSampC, cost_reSampC, dropSamplePtC_cost (J := J) d_elim hd_elim, dropSamplePtC_cost (J := J) d_inst hd_inst,
      ← cost_toLiftF_eq fPt Emb tbl stbl d_elim, ← cost_toLiftF_eq fPt Emb tbl stbl d_inst, hElimEq, hInstEq]
    have hle := cost_liftC_elimDynComp_le emb I_f Emb tbl stbl_f (fun _ => rfl) idA idB c_f
    rw [hmax0, Nat.mul_zero, Nat.add_zero] at hle; exact hle

end LiftReElimDyn

/-! ## §4. Layout, Phase Cost, and Concrete `#47` `NatCodecHolesRB` Closer -/

private theorem comp_renameM_cost {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (cm : Comp O I Γ u),
      (cm.renameM ξ).cost = cm.cost := by
  have he : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (ξ : ∀ ⦃v⦄, Var Γ v → Var Δ v) (e : Expr O Γ u),
      (e.renameM ξ).cost = e.cost := by
    intro Γ Δ u ξ e; induction e generalizing Δ <;> simp only [Expr.renameM, Expr.cost, *]
  intro Γ Δ u ξ cm; induction cm generalizing Δ <;> simp only [Comp.renameM, Comp.cost, *]

section WrapPhases
variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}

private def wrapInit {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    Comp O J [dynInTy .unit] (Ty.prod .unit (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.fst .v0)) (.bind (.ret (.snd .v1)) (.bind (c.renameM ren2) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))

private def wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    Comp O J [Ty.prod σ (IdsT ℓ Pt), Q] (Ty.prod R (Ty.prod σ (IdsT ℓ Pt))) :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (.bind (c.renameM ren3) (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))

private def wrapFin {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    Comp O J [Ty.prod σ (IdsT ℓ Pt), .bool] .bool :=
  .bind (.ret (.snd .v0)) (.bind (.ret .v2) (.bind (.ret (.fst .v2)) (c.renameM ren3)))

private theorem ren2_get (idA idB : IdentityKey) (ρTail : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit])
    ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [.unit, IdsT ℓ Pt] u) :
    (Env.cons () (.cons (idA, idB) ρTail)).get (ren2 v) = (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | v⟩ <;> first | rfl | exact nomatch v

private theorem ren3_get {σ bTy : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (s₀ : σ.denote) (qv : bTy.denote)
    (ρTail : Env [Ty.prod σ (IdsT ℓ Pt), bTy]) ⦃u : Ty (atomicSig ℓ Pt)⦄ (v : Var [σ, bTy, IdsT ℓ Pt] u) :
    (Env.cons s₀ (.cons qv (.cons (idA, idB) ρTail))).get (ren3 v) =
      (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)).get v := by
  rcases v with _ | ⟨_ | ⟨_ | v⟩⟩ <;> first | rfl | exact nomatch v

private theorem env_get_zero {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl
private theorem env_get_succ {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)} (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

private theorem wrapInit_props {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    compNodes (wrapInit c) ≤ compNodes c + 32 ∧ (wrapInit c).cost ≤ c.cost + 32 :=
  ⟨by dsimp only [wrapInit, dynInTy, compNodes, exprNodes, Expr.v0, Expr.v1, Expr.v2]; rw [compNodes_renameM]; omega,
   by dsimp only [wrapInit, dynInTy, Comp.cost, Expr.cost, Expr.v0, Expr.v1, Expr.v2]; rw [comp_renameM_cost]; omega⟩

private theorem wrapHdl_props {σ Q R : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) :
    compNodes (wrapHdl c) ≤ compNodes c + 32 ∧ (wrapHdl c).cost ≤ c.cost + 32 :=
  ⟨by dsimp only [wrapHdl, compNodes, exprNodes, Expr.v0, Expr.v2, Expr.v3]; rw [compNodes_renameM]; omega,
   by dsimp only [wrapHdl, Comp.cost, Expr.cost, Expr.v0, Expr.v2, Expr.v3]; rw [comp_renameM_cost]; omega⟩

private theorem wrapFin_props {σ : Ty (atomicSig ℓ Pt)} (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) :
    compNodes (wrapFin c) ≤ compNodes c + 32 ∧ (wrapFin c).cost ≤ c.cost + 32 :=
  ⟨by dsimp only [wrapFin, compNodes, exprNodes, Expr.v0, Expr.v2]; rw [compNodes_renameM]; omega,
   by dsimp only [wrapFin, Comp.cost, Expr.cost, Expr.v0, Expr.v2]; rw [comp_renameM_cost]; omega⟩

private theorem wireEval_wrapInit {σ : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    wireEval (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) =
      (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) >>= fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapInit, wireEval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, env_get_zero, env_get_succ, pure_bind]
  rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)]

private theorem wireEval_wrapHdl {σ Q R : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) :
    wireEval (wrapHdl c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) =
      (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) >>= fun v => pure (v.1, (v.2, (idA, idB)))) := by
  simp only [wrapHdl, wireEval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, env_get_zero, env_get_succ, pure_bind]
  rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)]

private theorem compFitsW_wrapInit {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J) {σ : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ))
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil))), ValFitsW w (aEnc ℓ Pt) σ v.2) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) := by
  dsimp only [wrapInit, compFitsW, exprFitsW]
  refine ⟨trivial, fun _ hx₁ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁; cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun _ hx₂ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v1, env_get_zero, env_get_succ] at hx₂; cases mem_gsupp_pure hx₂
  refine ⟨trivial, by rwa [compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren2 c (ren2_get idA idB _)], fun v hv => ?_⟩
  rw [wireEval_renameM_eq ren2 c (ren2_get idA idB _)] at hv; exact ⟨⟨trivial, hOut v hv⟩, ⟨trivial, trivial, trivial⟩⟩

private theorem compFitsW_wrapHdl {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J) {σ Q R : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote)
    (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀) (hqVal : ValFitsW w (aEnc ℓ Pt) Q qv)
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)))
    (hOut : ∀ v ∈ gsupp J Ans (wireEval c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil))), ValFitsW w (aEnc ℓ Pt) (Ty.prod R σ) v) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapHdl c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) := by
  dsimp only [wrapHdl, compFitsW, exprFitsW]
  refine ⟨trivial, fun _ hx₁ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁; cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun _ hx₂ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₂; cases mem_gsupp_pure hx₂
  refine ⟨hqVal, trivial, fun _ hx₃ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₃; cases mem_gsupp_pure hx₃
  refine ⟨hsVal, by rwa [compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ qv _)], fun v hv => ?_⟩
  rw [wireEval_renameM_eq ren3 c (ren3_get idA idB s₀ qv _)] at hv; exact ⟨hOut v hv, ⟨trivial, trivial, trivial⟩⟩

private theorem compFitsW_wrapFin {w : ℕ} [BitCodec Pt] (hw9 : 9 ≤ w) (Ans : AnsPred J) {σ : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool)
    (hsVal : ValFitsW w (aEnc ℓ Pt) σ s₀)
    (hc : compFitsW w (aEnc ℓ Pt) Ans c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil))) :
    compFitsW w (aEnc ℓ Pt) Ans (wrapFin c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) := by
  dsimp only [wrapFin, compFitsW, exprFitsW]
  refine ⟨trivial, fun _ hx₁ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v0, env_get_zero] at hx₁; cases mem_gsupp_pure hx₁
  refine ⟨valFitsW_idsT hw9 idA idB, trivial, fun _ hx₂ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₂; cases mem_gsupp_pure hx₂
  refine ⟨trivial, trivial, fun _ hx₃ => ?_⟩; simp only [wireEval, Expr.eval, Expr.v2, env_get_zero, env_get_succ] at hx₃; cases mem_gsupp_pure hx₃
  refine ⟨hsVal, by rwa [compFitsW_renameM_iff w (aEnc ℓ Pt) Ans ren3 c (ren3_get idA idB s₀ b _)]⟩

private theorem exactX_bind_ret_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} (e : Expr O Γ a) (k : Comp O J (a :: Γ) u) (ρ : Env Γ) (he : exprExtra E e ρ = 0) :
    exactX Ans E EC (.bind (.ret e) k) ρ ≤ exactX Ans E EC k (.cons (e.eval ρ) ρ) := by
  dsimp only [exactX]; rw [he, Nat.zero_add]; refine nat_sSup_le ?_; rintro _ ⟨x, hx, rfl⟩; simp only [wireEval] at hx; cases mem_gsupp_pure hx; exact le_rfl

private theorem exactX_bind_ret_tail_zero (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)} (c : Comp O J Γ a) (e : Expr O (a :: Γ) u) (ρ : Env Γ) (he : ∀ x, exprExtra E e (.cons x ρ) = 0) :
    exactX Ans E EC (.bind c (.ret e)) ρ ≤ exactX Ans E EC c ρ := by
  have hsup0 : sSup ((fun x => exprExtra E e (.cons x ρ)) '' gsupp J Ans (wireEval c ρ)) ≤ 0 := nat_sSup_le (by rintro _ ⟨x, _, rfl⟩; exact (he x).le)
  dsimp only [exactX]; omega

private theorem exactX_wrapInit_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J) {σ : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (c : Comp O J [.unit, IdsT ℓ Pt] (Ty.prod .unit σ)) :
    exactX Ans E EC (wrapInit c) (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil) ≤
      exactX Ans E EC c (appendEnv (.cons () .nil) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] := Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil
  refine (exactX_bind_ret_zero Ans E EC (.fst .v0) _ ρ0 rfl).trans ((exactX_bind_ret_zero Ans E EC (.snd .v1) _ _ rfl).trans ?_)
  dsimp only [ρ0]; simp only [Expr.eval, Expr.v0, Expr.v1, env_get_zero, env_get_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_; rw [exactX_renameM_eq Ans E EC ren2 c (ren2_get idA idB ρ0)]

private theorem exactX_wrapHdl_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J) {σ Q R : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (c : Comp O J [σ, Q, IdsT ℓ Pt] (Ty.prod R σ)) (s₀ : σ.denote) (qv : Q.denote) :
    exactX Ans E EC (wrapHdl c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons qv .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), Q] := Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := Q) qv .nil)
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans ((exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ((exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_))
  dsimp only [ρ0]; simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
  refine (exactX_bind_ret_tail_zero Ans E EC _ _ _ (fun _ => rfl)).trans ?_; rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ qv ρ0)]

private theorem exactX_wrapFin_le (Ans : AnsPred J) (E : ExtCode O) (EC : ExtCodeC O J) {σ : Ty (atomicSig ℓ Pt)}
    (idA idB : IdentityKey) (c : Comp O J [σ, .bool, IdsT ℓ Pt] .bool) (s₀ : σ.denote) (b : Bool) :
    exactX Ans E EC (wrapFin c) (Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)) ≤
      exactX Ans E EC c (appendEnv (.cons s₀ (.cons b .nil)) (.cons (idA, idB) .nil)) := by
  let ρ0 : Env [Ty.prod σ (IdsT ℓ Pt), .bool] := Env.cons (t := Ty.prod σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil)
  refine (exactX_bind_ret_zero Ans E EC (.snd .v0) _ ρ0 rfl).trans ((exactX_bind_ret_zero Ans E EC .v2 _ _ rfl).trans ((exactX_bind_ret_zero Ans E EC (.fst .v2) _ _ rfl).trans ?_))
  dsimp only [ρ0]; simp only [Expr.eval, Expr.v0, Expr.v2, env_get_zero, env_get_succ]
  rw [exactX_renameM_eq Ans E EC ren3 c (ren3_get idA idB s₀ b ρ0)]

end WrapPhases

section PhaseAndHoles
variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

private theorem elimDynRed_liftReC_phases_gen (hw0 : 0 < w)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool) :
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    R_re.init = wrapInit (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
    R_re.handle = wrapHdl (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
    R_re.finish = wrapFin (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) := by
  have h1 : ∀ {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}, liftReC C K Dh encPt encT decT lam I hw0 (Comp.ret (Γ := Ty.prod a b :: Γ) (.fst .v0)) = .ret (.fst .v0) := rfl
  have h2 : ∀ {a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}, liftReC C K Dh encPt encT decT lam I hw0 (Comp.ret (Γ := Ty.prod a b :: Γ) (.snd .v0)) = .ret (.snd .v0) := rfl
  have h3 : ∀ {u₀ a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}, liftReC C K Dh encPt encT decT lam I hw0 (Comp.ret (Γ := u₀ :: Ty.prod a b :: Γ) (.snd .v1)) = .ret (.snd .v1) := rfl
  have h4 : ∀ {u₀ u₁ a : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}, liftReC C K Dh encPt encT decT lam I hw0 (Comp.ret (Γ := u₀ :: u₁ :: a :: Γ) .v2) = .ret .v2 := rfl
  have h5 : ∀ {u₀ u₁ a b : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}, liftReC C K Dh encPt encT decT lam I hw0 (Comp.ret (Γ := u₀ :: u₁ :: Ty.prod a b :: Γ) (.fst .v2)) = .ret (.fst .v2) := rfl
  have h6 : ∀ {a b u₁ c : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}, liftReC C K Dh encPt encT decT lam I hw0 (Comp.ret (Γ := Ty.prod a b :: u₁ :: c :: Γ) (.pair (.fst .v0) (.pair (.snd .v0) .v2))) = .ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)) := rfl
  have h7 : ∀ {a b u₁ u₂ c : Ty (atomicSig ℓ Pt)} {Γ : List (Ty (atomicSig ℓ Pt))}, liftReC C K Dh encPt encT decT lam I hw0 (Comp.ret (Γ := Ty.prod a b :: u₁ :: u₂ :: c :: Γ) (.pair (.fst .v0) (.pair (.snd .v0) .v3))) = .ret (.pair (.fst .v0) (.pair (.snd .v0) .v3)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · change liftReC C K Dh encPt encT decT lam I hw0 (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init = _
    dsimp only [elimDynRed, wrapInit]; rw [LiftReC.liftReC_bind, LiftReC.liftReC_bind, LiftReC.liftReC_bind, h1, h3, liftReC_renameM, h6]
  · change liftReC C K Dh encPt encT decT lam I hw0 (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle = _
    dsimp only [elimDynRed, wrapHdl]; rw [LiftReC.liftReC_bind, LiftReC.liftReC_bind, LiftReC.liftReC_bind, LiftReC.liftReC_bind, h2, h4, h5, liftReC_renameM, h7]
  · change liftReC C K Dh encPt encT decT lam I hw0 (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish = _
    dsimp only [elimDynRed, wrapFin]; rw [LiftReC.liftReC_bind, LiftReC.liftReC_bind, LiftReC.liftReC_bind, h2, h4, h5, liftReC_renameM]

private theorem elimDynRed_hLay3_gen {n : ℕ} (hWin : RAMWordWindow w)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (hqc : QueryR 7 (reSampQC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) qc))
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hI : compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ≤
      9 * compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.init)))
    (hH : compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ≤
      9 * compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.handle)))
    (hF : compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) ≤
      9 * compNodes (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext.finish)))
    (hSrcDef : let R_def := instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext
      compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) := by
  intro hw0 f E_sess EC_re R_re
  have hFits7 : 7 * (9 * (32 * fig8SrcNodes) + 32) + 4 ≤ 2 ^ 36 := by simp only [fig8SrcNodes]; norm_num
  obtain ⟨hNI, hNH, hNF⟩ := fig8_lifted_compNodes_le (K := K) (decT := decT) (W := W) hw0 (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext)
  dsimp only [reSampR, liftSessBaseRed, fig8ToSessOps, instDynRed] at hNI hNH hNF
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_gen (K := K) (decT := decT) hw0 R_ext
  have hIRen : compNodes R_re.init ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhI]; exact (wrapInit_props _).1.trans (Nat.add_le_add_right (hI.trans (Nat.mul_le_mul_left 9 (hNI.trans (Nat.mul_le_mul_left 32 hSrcDef.1)))) 32)
  have hHRen : compNodes R_re.handle ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhH]; exact (wrapHdl_props _).1.trans (Nat.add_le_add_right (hH.trans (Nat.mul_le_mul_left 9 (hNH.trans (Nat.mul_le_mul_left 32 hSrcDef.2.1)))) 32)
  have hFRen : compNodes R_re.finish ≤ 9 * (32 * fig8SrcNodes) + 32 := by
    rw [hPhF]; exact (wrapFin_props _).1.trans (Nat.add_le_add_right (hF.trans (Nat.mul_le_mul_left 9 (hNF.trans (Nat.mul_le_mul_left 32 hSrcDef.2.2)))) 32)
  have hIB : compReq E_sess EC_re R_re.init + 4 ≤ 2 ^ 36 := Nat.add_le_add_right ((sess_compReq_le_nodes hWin.1 le_rfl qc hqc R_re.init).trans (Nat.mul_le_mul_left 7 hIRen)) 4 |>.trans hFits7
  have hHB : compReq E_sess EC_re R_re.handle + 4 ≤ 2 ^ 36 := Nat.add_le_add_right ((sess_compReq_le_nodes hWin.1 le_rfl qc hqc R_re.handle).trans (Nat.mul_le_mul_left 7 hHRen)) 4 |>.trans hFits7
  have hFB : compReq E_sess EC_re R_re.finish + 4 ≤ 2 ^ 36 := Nat.add_le_add_right ((sess_compReq_le_nodes hWin.1 le_rfl qc hqc R_re.finish).trans (Nat.mul_le_mul_left 7 hFRen)) 4 |>.trans hFits7
  have h36pos : 0 < (2 : ℕ) ^ 36 := by decide
  refine ⟨⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩, ⟨by decide, ?_, ?_⟩⟩ <;> dsimp only [dynFig8HB, fig8HB, fig8Dst] <;> omega

private theorem fsAuth_dyn_cost_le_cap {n qep q : ℕ} [Inhabited Pt]
    (hWin : RAMWordWindow w) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (hcI : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost)
    (hcH : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost)
    (hcF : (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost) :
    let hw0 := pos_of_ramWordWindow hWin
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
      (fig8ToSessOps K decT (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)))
    R_re.init.cost ≤ fig8PhaseCostCap q ∧ R_re.handle.cost ≤ fig8PhaseCostCap q ∧ R_re.finish.cost ≤ fig8PhaseCostCap q := by
  intro hw0 f R_re
  let R_ext := dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
  have hq : q < 2 ^ 192 := Fig8PhaseCost.fig8_q_lt_of_slice hWin hW
  obtain ⟨hi, hh, hf⟩ := Fig8SimHCost.clamped_redFSAuth_phaseLe ℓ C K idA idB Dh encPt encT decT lam qep q stage la j tL t htL
  have hSlack : 20 * (12 * Fig8PhaseCost.fig8SrcCap q) + 32 ≤ fig8PhaseCostCap q := by
    have hb : ReductionDsl.bits (q + 5) ≤ 2 ^ 20 := (ReductionDsl.bits_le_of_lt (k := 193) (by omega) (by omega)).trans (by norm_num)
    unfold Fig8PhaseCost.fig8SrcCap Computational.Proofs.ReductionDsl.Fig8WeightedParts.fig8AtomicStepBound fig8PhaseCostCap
    dsimp only; have hm : maxForwardJumps = 25000 := rfl; rw [hm]
    generalize ReductionDsl.bits (q + 5) = b at hb ⊢
    have h1 := Nat.mul_le_mul_left (q + 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hb) 60); norm_num at h1 ⊢; nlinarith
  have hPhaseB : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
      (cm : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ u),
      cm.cost ≤ 12 * Fig8PhaseCost.fig8SrcCap q →
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 cm).cost ≤ 20 * (12 * Fig8PhaseCost.fig8SrcCap q) := fun cm hcm => by
    have hc := Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.atomicSessionOps_cost_pos (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
    have hP := Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped.postLe_sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
    have e := Computational.Proofs.ReductionDsl.OpQuery.liftC_cost_le (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (E := TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ)) (stbl := ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt)) hc hP (inlOpsC (inlOpsC cm))
    simp only [Fig8Compile.inlOpsC_cost] at e
    change (reSampC f (dropSamplePtC _ _)).cost ≤ _; rw [cost_reSampC]
    exact (dropSamplePtC_cost _ _).trans_le (e.trans (Nat.mul_le_mul_left 20 hcm))
  have hInstEq := dynFig8RedFSAuthExt_inst ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t
  have hBI := hPhaseB _ hi; have hBH := hPhaseB _ hh; have hBF := hPhaseB _ hf
  rw [← hInstEq] at hBI hBH hBF
  obtain ⟨hPhI, hPhH, hPhF⟩ := elimDynRed_liftReC_phases_gen (I := fsaeadHeaderIface ℓ Pt) (K := K) (decT := decT) hw0 R_ext
  refine ⟨?_, ?_, ?_⟩
  · rw [hPhI]; exact (wrapInit_props _).2.trans ((Nat.add_le_add_right (hcI.trans hBI) 32).trans hSlack)
  · rw [hPhH]; exact (wrapHdl_props _).2.trans ((Nat.add_le_add_right (hcH.trans hBH) 32).trans hSlack)
  · rw [hPhF]; exact (wrapFin_props _).2.trans ((Nat.add_le_add_right (hcF.trans hBF) 32).trans hSlack)

private theorem natCodecHolesRB_of_abstract_R_re [Inhabited Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (Reach_dyn : ℕ → R_re.σ.denote → Prop)
    (hGen : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLayI : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.init))
    (hLayS : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.handle))
    (hLayF : LayoutOK FB HB dst (compReq (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.finish))
    (hHBq : sessQueryMaxF8 ℓ n + 4 ≤ HB) (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔI : tD + (35 * R_re.init.cost + xI) ≤ Δ) (hΔS : tD + (35 * R_re.handle.cost + xS) ≤ Δ) (hΔF : tD + (35 * R_re.finish.cost + xF) ≤ Δ)
    (hXInit : ∃ XI, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ xI)
    (hXStep : ∃ XS, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS)
    (hXFin : ∃ XF, CompXB Ans (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)) (sessBaseExtCodeC w (pos_of_ramWordWindow hWin) qc)) R_re.finish XF ∧ ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF)
    (hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_re.init (.cons ((idA, idB), ()) .nil))
    (hFitsStepFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)))
    (hFitsFinFree : ∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil)))
    (hOutFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))), Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1)
    (hReachInit : ∀ v ∈ gsupp _ Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)), Reach_dyn qFuel v.2)
    (hReachStep : ∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq → ∀ v ∈ gsupp _ Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))), Reach_dyn k v.2) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
      E_sess EC_re R_re cc FB HB dst xI xS xF Δ
      ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
      Reach_dyn ((idA, idB), ()) qFuel := by
  intro hw0 f J_re BR E_sess EC_re cc; let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨XI, hXI, hbI⟩ := hXInit; obtain ⟨XS, hXS, hbS⟩ := hXStep; obtain ⟨XF, hXF, hbF⟩ := hXFin
  have htD_ge : w + 2 ^ 19 ≤ tD := by dsimp only [fig8StepTD, sessQueryMaxF8] at htD; omega
  have hHB20 : 2 ^ 20 ≤ HB := by dsimp only [sessQueryMaxF8] at hHBq; omega
  refine
    { hw0 := hw0
      extOK := sessInlineExtCode_extOKOn_false (compMFTbl ℓ Pt w) (by decide)
      gen := fun _ _ => hGen
      xInit := ⟨XI, hXI, hbI⟩
      xStep := ⟨XS, hXS, fun k tq _ s hk htq _ hR => hbS k tq s hk htq hR⟩
      xFin := ⟨XF, hXF, fun k _ s b hk _ hR => hbF k s b hk hR⟩
      layInit := hLayI
      layStep := hLayS
      layFin := hLayF
      width := hWidth
      ΔInit := hΔI
      ΔStep := hΔS
      ΔFin := hΔF
      desInit := ?_
      desStep := ?_
      desFin := ?_
      serInit := ?_
      serStep := ?_
      serFin := ?_
      fitsInit := hFitsInit
      fitsStep := fun k tq _ s hk htq _ hR => hFitsStepFree k tq s hk htq hR
      fitsFin := fun k _ s b hk _ hR => hFitsFinFree k s b hk hR
      reachInit := hReachInit
      reachStep := hReachStep }
  · refine ⟨fun bs v => bs = BitCodec.encode v, phaseDesCode_dynInUnit_desOK (spec := wireSpec J_re) hw0 hWin.1 hPt RAMMacros.none
      (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).init R_re.init) 1 HB tD htD_ge
      (blockAt_initN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), rfl, ?_⟩
    have hlen : (BitCodec.encode ((idA, idB), ())).length = 512 := by rw [encode_prod_len, encode_prod_len, encode_idKey_length, encode_idKey_length, encode_unit_length]
    have hpk := packBits_length_le hw0 (BitCodec.encode ((idA, idB), ())); rw [hlen] at hpk
    have hdiv : 512 / w ≤ 8 := Nat.div_le_of_le_mul (by have := hWin.1; omega)
    exact ⟨by unfold Fits; simp only [advWire, nativeWire, TransducerWireSpec.withBridge, hlen]; exact lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1),
      by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs vR => ∃ tq : (Fig8G Pt ℓ).Domain, Q_in tq ∧ bs = BitCodec.encode tq ∧ vR = (fig8SmCodec ℓ Pt).qenc tq,
      fig8SmCodecCode_step_desOK_tight (spec := wireSpec J_re) hw0 hPt RAMMacros.none
        (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).step R_re.handle) 0 HB tD tS Q_in
        (fun tq htq => let ⟨hnf, hlen⟩ := hQin tq htq; ⟨hnf, lt_of_le_of_lt hlen hQMaxFit, by have := Nat.mul_le_mul_left 67 hlen; dsimp only [fig8StepTD] at htD; omega⟩)
        (by omega) (blockAt_stepN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), fun tq htq => ?_⟩
    obtain ⟨_, hlen⟩ := hQin tq htq; have hpk := packBits_length_le hw0 (BitCodec.encode tq)
    exact ⟨⟨tq, htq, rfl, rfl⟩,
      by unfold Fits; simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]; exact lt_of_le_of_lt hlen hQMaxFit,
      by simp only [advWire, gameOf, nativeGameCodecR, nativeGameCodec, TransducerWireSpec.withBridge]; omega⟩
  · refine ⟨fun bs v => bs = BitCodec.encode v, phaseDesCode_bool_desOK (spec := wireSpec J_re) hw0 hPt RAMMacros.none
      (compilePhase w E_sess EC_re (nativeRC E_sess EC_re R_re cc FB HB dst xI xS xF).fin R_re.finish) 0 HB tD (by omega)
      (blockAt_finN_des w E_sess EC_re R_re cc FB HB dst xI xS xF), fun b => ⟨rfl, ?_⟩⟩
    have hpk := packBits_length_le hw0 (BitCodec.encode b); rw [encode_bool_length] at hpk
    have h2w : 2 ≤ 2 ^ w := Nat.le_trans (by decide : 2 ^ 1 ≤ 2 ^ 64) (Nat.pow_le_pow_right (by decide) hWin.1)
    exact ⟨by unfold Fits; simp only [advWire, nativeWire, TransducerWireSpec.withBridge, encode_bool_length]; omega,
      by simp only [advWire, nativeWire, TransducerWireSpec.withBridge]; omega⟩
  · exact ⟨fun bs v => bs = BitCodec.encode v, fig8SmSer_unit_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 (by omega)
      (blockAt_initN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF ((hGen.init hXI).1 [1] dst (1 + cc.desLen (dynInTy .unit) + 5))), fun _ r _ => by cases r; rfl⟩
  · intro k tq s hk htq hR
    exact ⟨fun r => Fig8RMatch tq r ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q r, fun bs r => bs = (fig8SmRTSer (ℓ := ℓ) (Pt := Pt) w).bits r,
      fun v hv => hOutFree k tq s hk htq hR v hv,
      fig8SmRSerCode_serNatOKP_outBound' (spec := wireSpec J_re) hw0 (fun _ h => h.2) (htS (by omega))
        (blockAt_stepN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF ((hGen.handle hXS).1 [0, 1] dst (cc.desLen (fig8SmCodec ℓ Pt).Q + 5))),
      fun bs v hv hbs => by subst hbs; exact fig8SmR_decR_eq_rdec hLawfulPt w tq v.1 (hOutFree k tq s hk htq hR v hv).1⟩
  · intro _ _ _ _ _
    exact ⟨fun _ => True, fun bs v => bs = BitCodec.encode v, fun _ _ => trivial,
      fig8SmSer_bool_serNatOKP (spec := wireSpec J_re) (tS := tS) hw0 htS_min
        (blockAt_finN_ser w E_sess EC_re R_re cc FB HB dst xI xS xF ((hGen.finish hXF).1 [0, 1] dst (cc.desLen .bool + 5))),
      fun bs v _ hbs => by subst hbs; exact nativeWire_decodeOut_eq lawfulBitCodec_bool false v⟩

private theorem elimDynRed_to_natCodecHolesRB_with_outMatch [Inhabited Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    (hI : WireBij W I) {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (R_init : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) [dynInTy .unit] (Ty.prod .unit (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_hdl : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) [Ty.prod R_ext.σ (IdsT ℓ Pt), (fig8SmCodec ℓ Pt).Q] (Ty.prod (fig8SmCodec ℓ Pt).R (Ty.prod R_ext.σ (IdsT ℓ Pt))))
    (R_fin : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) [Ty.prod R_ext.σ (IdsT ℓ Pt), .bool] .bool)
    (hPh : let hw0 := pos_of_ramWordWindow hWin
      R_init = wrapInit (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
      R_hdl = wrapHdl (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
      R_fin = wrapFin (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)))
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in qFuel xI xS xF (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext))
    (hGen : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
        { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc)) R_re)
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      LayoutOK FB HB dst (compReq E_sess EC_re R_init) ∧ LayoutOK FB HB dst (compReq E_sess EC_re R_hdl) ∧ LayoutOK FB HB dst (compReq E_sess EC_re R_fin) ∧ sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔOfCosts :
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      tD + (35 * R_init.cost + xI) ≤ Δ ∧ tD + (35 * R_hdl.cost + xS) ≤ Δ ∧ tD + (35 * R_fin.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f; let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w; let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J_re (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool :=
      { σ := Ty.prod R_ext.σ (IdsT ℓ Pt), init := R_init, handle := R_hdl, finish := R_fin }
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in
        E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))), Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧ ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧ ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  intro hw0 f J_re BR E_sess EC_re R_re cc
  have hw9 : 9 ≤ w := by have := hWin.1; omega
  obtain ⟨hWI, hFI, hXI_le, _, hcI⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.init hNo.1
  obtain ⟨hWH, hFH, hXH_le, _, hcH⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.handle hNo.2.1
  obtain ⟨_, hFF, hXF_le, _, hcF⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam I hw0 hWin Ans hfin qc idA idB R_ext.finish hNo.2.2
  obtain ⟨hLayI, hLayS, hLayF, hHBq⟩ := hLay; obtain ⟨hΔI, hΔS, hΔF⟩ := hΔOfCosts hcI hcH hcF; obtain ⟨hPhI', hPhH', hPhF'⟩ := hPh
  let Reach_dyn : ℕ → R_re.σ.denote → Prop := fun k (s : R_ext.σ.denote × (IdentityKey × IdentityKey)) => pkg.Reach k s.1 ∧ s.2 = (idA, idB)
  let c_id_init := liftReC C K Dh encPt encT decT lam I hw0 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)
  let c_id_hdl := liftReC C K Dh encPt encT decT lam I hw0 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)
  let c_id_fin := liftReC C K Dh encPt encT decT lam I hw0 (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)
  have hWireInit : wireEval R_re.init (.cons ((idA, idB), ()) .nil) = (wireEval c_id_init (.cons () .nil) >>= fun v => pure (v.1, (v.2, (idA, idB)))) :=
    (congrArg (fun c => wireEval c (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI').trans ((wireEval_wrapInit idA idB _).trans (by rw [hWI (.cons () .nil)]))
  have hWireHdl : ∀ (s₀ : R_ext.σ.denote) (qv : (fig8SmCodec ℓ Pt).Q.denote),
      wireEval R_re.handle (.cons (s₀, (idA, idB)) (.cons qv .nil) : Env [R_re.σ, (fig8SmCodec ℓ Pt).Q]) =
        (wireEval c_id_hdl (.cons s₀ (.cons qv .nil)) >>= fun v => pure (v.1, (v.2, (idA, idB)))) := fun s₀ qv =>
    (congrArg (fun c => wireEval c (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := (fig8SmCodec ℓ Pt).Q) qv .nil))) hPhH').trans
      ((wireEval_wrapHdl idA idB _ s₀ qv).trans (by rw [hWH (.cons s₀ (.cons qv .nil))]))
  have hOutFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
        Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1 := by
    rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩ v hv; rw [hWireHdl] at hv; obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hvEq
    exact pkg.outMatch k tq s₀ hk htq hs₀ (pkg.reachVal (k + 1) s₀ (by omega) hs₀) (pkg.qinVal tq htq) w₀ hw₀
  have hFitsInit : compFitsW w (aEnc ℓ Pt) Ans R_init (.cons ((idA, idB), ()) .nil) :=
    hPhI'.symm ▸ compFitsW_wrapInit hw9 Ans idA idB _ (hFI (.cons () .nil) pkg.fitsInit) (fun v hv => by rw [hWI (.cons () .nil)] at hv; exact pkg.reachVal qFuel v.2 le_rfl (pkg.reachInit v hv))
  have hFitsStepFree : ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
      compFitsW w (aEnc ℓ Pt) Ans R_hdl (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) := by
    rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩; let qv := (fig8SmCodec ℓ Pt).qenc tq
    have hsVal := pkg.reachVal (k + 1) s₀ (by omega) hs₀; have hqVal := pkg.qinVal tq htq; have hIdFits := pkg.fitsStep k tq s₀ hk htq hs₀ hsVal hqVal
    exact hPhH'.symm ▸ compFitsW_wrapHdl hw9 Ans idA idB _ s₀ qv hsVal hqVal (hFH (.cons s₀ (.cons qv .nil)) hIdFits)
      (fun v hv => by rw [hWH (.cons s₀ (.cons qv .nil))] at hv; exact compFitsW_val w (aEnc ℓ Pt) Ans c_id_hdl (.cons s₀ (.cons qv .nil)) ⟨hsVal, hqVal, trivial⟩ hIdFits v hv)
  have hFitsFinFree : ∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_fin (.cons s (.cons b .nil)) := by
    rintro k ⟨s₀, _⟩ b hk ⟨hs₀, rfl⟩; have hsVal := pkg.reachVal k s₀ hk hs₀
    exact hPhF'.symm ▸ compFitsW_wrapFin hw9 Ans idA idB _ s₀ b hsVal (hFF (.cons s₀ (.cons b .nil)) (pkg.fitsFin k s₀ b hk hs₀ hsVal))
  obtain ⟨XI_id, hXI_id, hbI_id⟩ := pkg.xInit; obtain ⟨XS_id, hXS_id, hbS_id⟩ := pkg.xStep; obtain ⟨XF_id, hXF_id, hbF_id⟩ := pkg.xFin
  have hXInitEx : ∃ XI, CompXB Ans E_sess EC_re R_re.init XI ∧ XI (.cons ((idA, idB), ()) .nil) ≤ xI :=
    ⟨exactX Ans E_sess EC_re R_re.init, compXB_exactX Ans E_sess EC_re hfin R_re.init,
      (le_of_eq_of_le (congrArg (fun c => exactX Ans E_sess EC_re c (Env.cons (t := dynInTy .unit) ((idA, idB), ()) .nil)) hPhI')
        ((exactX_wrapInit_le Ans E_sess EC_re idA idB _).trans (hXI_le (.cons () .nil)))).trans ((exactX_le_of_compXB hXI_id _).trans hbI_id)⟩
  have hXStepEx : ∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
      ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS := by
    refine ⟨exactX Ans E_sess EC_re R_re.handle, compXB_exactX Ans E_sess EC_re hfin R_re.handle, ?_⟩
    rintro k tq ⟨s₀, _⟩ hk htq ⟨hs₀, rfl⟩; let qv := (fig8SmCodec ℓ Pt).qenc tq
    exact (le_of_eq_of_le (congrArg (fun c => exactX Ans E_sess EC_re c (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := (fig8SmCodec ℓ Pt).Q) qv .nil))) hPhH')
      ((exactX_wrapHdl_le Ans E_sess EC_re idA idB _ s₀ qv).trans (hXH_le (.cons s₀ (.cons qv .nil))))).trans
      ((exactX_le_of_compXB hXS_id _).trans (hbS_id k tq s₀ hk htq hs₀ (pkg.reachVal (k + 1) s₀ (by omega) hs₀) (pkg.qinVal tq htq)))
  have hXFinEx : ∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
      ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF := by
    refine ⟨exactX Ans E_sess EC_re R_re.finish, compXB_exactX Ans E_sess EC_re hfin R_re.finish, ?_⟩
    rintro k ⟨s₀, _⟩ b hk ⟨hs₀, rfl⟩
    exact (le_of_eq_of_le (congrArg (fun c => exactX Ans E_sess EC_re c (Env.cons (t := Ty.prod R_ext.σ (IdsT ℓ Pt)) (s₀, (idA, idB)) (Env.cons (t := .bool) b .nil))) hPhF')
      ((exactX_wrapFin_le Ans E_sess EC_re idA idB _ s₀ b).trans (hXF_le (.cons s₀ (.cons b .nil))))).trans
      ((exactX_le_of_compXB hXF_id _).trans (hbF_id k s₀ b hk hs₀ (pkg.reachVal k s₀ hk hs₀)))
  have hReachInit : ∀ v ∈ gsupp J_re Ans (wireEval R_re.init (.cons ((idA, idB), ()) .nil)), Reach_dyn qFuel v.2 := fun v hv => by
    rw [hWireInit] at hv; obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hvEq; exact ⟨pkg.reachInit w₀ hw₀, rfl⟩
  have hReachStep : ∀ k s, k < qFuel → Reach_dyn (k + 1) s → ∀ tq, Q_in tq →
      ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))), Reach_dyn k v.2 := by
    rintro k ⟨s₀, _⟩ hk ⟨hs₀, rfl⟩ tq htq v hv; rw [hWireHdl] at hv; obtain ⟨w₀, hw₀, hvEq⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hvEq
    exact ⟨pkg.reachStep k s₀ hk hs₀ tq htq w₀ hw₀, rfl⟩
  exact ⟨Reach_dyn, natCodecHolesRB_of_abstract_R_re hWin hLawfulPt hPt hI qc idA idB R_re Reach_dyn hGen
    hQin hQMaxFit htD htS_min htS hLayI hLayS hLayF hHBq hWidth hΔI hΔS hΔF
    hXInitEx hXStepEx hXFinEx hFitsInit hFitsStepFree hFitsFinFree hOutFree hReachInit hReachStep,
    hOutFree, hXStepEx, hXFinEx, hFitsStepFree, hFitsFinFree⟩

private theorem elimDynRed_to_natCodecHolesRB_of_R_dyn {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    {n q tD tS FB HB dst xI xS xF Δ qFuel : ℕ}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin))) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {Q_in : (Fig8G Pt ℓ).Domain → Prop} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
      (withAtomicSmp I) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (hR_dyn : R_dyn = elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (pkg : Fig8SimPkg C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin) n q Ans qc Q_in
      qFuel xI xS xF (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext))
    (hGen : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
      @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ J_re _ _ _ _ _ _ _
        BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt) Ans
        (sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w) (reSampEC f (sessBaseExtCodeC w hw0 qc))
        (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))))
    (hQin : ∀ t, Q_in t → natFieldsFit w (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc t ∧ (BitCodec.encode t).length ≤ sessQueryMaxF8 ℓ n)
    (hQMaxFit : Fits w (sessQueryMaxF8 ℓ n)) (htD : fig8StepTD ℓ w n ≤ tD) (htS_min : 142 ≤ tS) (htS : 0 < qFuel → fig8StepTS ℓ w n q ≤ tS)
    (hLay : let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.init) ∧ LayoutOK FB HB dst (compReq E_sess EC_re R_re.handle) ∧
      LayoutOK FB HB dst (compReq E_sess EC_re R_re.finish) ∧ sessQueryMaxF8 ℓ n + 4 ≤ HB)
    (hWidth : Fits w (Hmax HB Δ qFuel + tS))
    (hΔOfCosts :
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.init)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.handle)).cost →
      (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)).cost ≤
        (liftReC C K Dh encPt encT decT lam I (pos_of_ramWordWindow hWin) (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB R_ext.finish)).cost →
      let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
      tD + (35 * R_re.init.cost + xI) ≤ Δ ∧ tD + (35 * R_re.handle.cost + xS) ≤ Δ ∧ tD + (35 * R_re.finish.cost + xF) ≤ Δ) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f
    let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hw0 hI
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 tD tS
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans Q_in E_sess EC_re R_re cc FB HB dst xI xS xF Δ
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) qFuel ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
          Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ xS) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ qFuel → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ xF) ∧
      (∀ k tq s, k < qFuel → Q_in tq → Reach_dyn (k + 1) s → compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ qFuel → Reach_dyn k s → compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  rcases R_dyn with ⟨σ_d, i_d, h_d, f_d⟩
  have hσ : σ_d = Ty.prod R_ext.σ (IdsT ℓ Pt) := congrArg CostedReduction.σ hR_dyn
  subst hσ
  have hmk : i_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).init ∧
      h_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).handle ∧
      f_d = (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext).finish := by
    injection hR_dyn with _ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hPh : let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT (CostedReduction.mk (Ty.prod R_ext.σ (IdsT ℓ Pt)) i_d h_d f_d)))
      R_re.init = wrapInit (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.init)) ∧
      R_re.handle = wrapHdl (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.handle)) ∧
      R_re.finish = wrapFin (liftReC C K Dh encPt encT decT lam I hw0 (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext.finish)) := by
    rcases hmk with ⟨rfl, rfl, rfl⟩
    exact elimDynRed_liftReC_phases_gen (K := K) (decT := decT) (pos_of_ramWordWindow hWin) R_ext
  exact elimDynRed_to_natCodecHolesRB_with_outMatch (Δ := Δ) hWin hLawfulPt hPt hI hfin qc idA idB R_ext _ _ _
    hPh hNo pkg hGen hQin hQMaxFit htD htS_min htS hLay hWidth hΔOfCosts

private theorem fsAuth_hLay_closed {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (_hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (R_ext : CostedReduction (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    (hNo : noLIdsC R_ext.init = true ∧ noLIdsC R_ext.handle = true ∧ noLIdsC R_ext.finish = true)
    (hSrcDef : let R_def := instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) defaultIdKey defaultIdKey R_ext
      compNodes R_def.init ≤ fig8SrcNodes ∧ compNodes R_def.handle ≤ fig8SrcNodes ∧ compNodes R_def.finish ≤ fig8SrcNodes) :
    let hw0 := pos_of_ramWordWindow hWin; let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT (elimDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) R_ext)))
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.init) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.handle) ∧
    LayoutOK (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst (compReq E_sess EC_re R_re.finish) ∧
    sessQueryMaxF8 ℓ n + 4 ≤ dynFig8HB ℓ n := by
  intro hw0 f E_sess EC_re R_re
  let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
  have hfin := @fsCertAns_gsuppFiniteAll ℓ w n q Pt _ _ _ _ hw0 hLaw C K Dh encPt encT decT lam
  have hqc7 : QueryR 7 (reSampQC f qc) :=
    mkSessQueryCodeOfChal_opCap_queryR (C_R := 7) hw0 (by decide) (fsaeadHeaderWireBij ℓ Pt) _ (fun _ => by change 1 + 2 ≤ 7; omega)
  obtain ⟨_, _, _, hNI, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin _ hfin qc defaultIdKey defaultIdKey R_ext.init hNo.1
  obtain ⟨_, _, _, hNH, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin _ hfin qc defaultIdKey defaultIdKey R_ext.handle hNo.2.1
  obtain ⟨_, _, _, hNF, _⟩ := liftReC_elimDynComp_transfers C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 hWin _ hfin qc defaultIdKey defaultIdKey R_ext.finish hNo.2.2
  obtain ⟨h1, h2, h3⟩ := elimDynRed_hLay3_gen (K := K) (decT := decT) (n := n) hWin qc hqc7 R_ext hNI hNH hNF hSrcDef
  exact ⟨h1, h2, h3, fig8_hLayHB ℓ n⟩

end PhaseAndHoles

/-- **`#47` (`dynFig8RedFSAuth stage la j tL t`)**: closed `NatCodecHolesRB` + `outMatch` +
`InvN`-free step/finish witnesses at `xS := dynFig8XS ℓ n q`, matching the exact 6-tuple shape of
`Fig8DynSingleHoles.dynRedFSPriv_natCodecHolesRB`. -/
theorem dynRedFSAuth_natCodecHolesRB {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt]
    [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hLaw : LawfulBitCodec Pt) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (tL : Option ℕ) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (t : ℕ) (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (j : ℕ) (hj : j < q + 1) (stage la : Bool) :
    let hw0 := pos_of_ramWordWindow hWin
    let R_dyn := dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
    let J_re := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)) f
    let BR := sessReSampWireBij ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0 (fsaeadHeaderWireBij ℓ Pt)
    let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT lam w
    let EC_re := reSampEC f (sessBaseExtCodeC w hw0 (fsQC C K Dh encPt encT decT lam w hw0 n q))
    let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R_dyn))
    let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
    let Ans : AnsPred J_re := fsCertAns C K Dh encPt encT decT lam w n q
    ∃ Reach_dyn : ℕ → R_re.σ.denote → Prop,
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec
        35 w RAMMacros.none (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n)
        E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n) fig8Dst
        (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt (FsG Pt ℓ) (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q ∧
      (∀ k tq s, k < q → fig8QinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
        ∀ v ∈ gsupp J_re Ans (wireEval R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))),
          Fig8RMatch tq v.1 ∧ Fig8ROutBound (ℓ := ℓ) (Pt := Pt) w n q v.1) ∧
      (∃ XS, CompXB Ans E_sess EC_re R_re.handle XS ∧
        ∀ k tq s, k < q → fig8QinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
          XS (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil)) ≤ dynFig8XS ℓ n q) ∧
      (∃ XF, CompXB Ans E_sess EC_re R_re.finish XF ∧
        ∀ k s b, k ≤ q → Reach_dyn k s → XF (.cons s (.cons b .nil)) ≤ fig8XF) ∧
      (∀ k tq s, k < q → fig8QinOf Pt ℓ w n tq → Reach_dyn (k + 1) s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.handle (.cons s (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))) ∧
      (∀ k s b, k ≤ q → Reach_dyn k s →
        compFitsW w (aEnc ℓ Pt) Ans R_re.finish (.cons s (.cons b .nil))) := by
  obtain ⟨_, hPt⟩ := ptBitsOf_spec hPtF
  have hPkg0 := redFSAuth_fig8SimPkg hWin hℓ hW hLaw hPtF C K idA idB Dh encPt encT decT lam tL htL t ht j hj stage la
  have hInstEq := dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K idA idB decT qep q stage la j tL t
  have hInstDef := dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT lam K defaultIdKey defaultIdKey decT qep q stage la j tL t
  have hSrcDef0 := compNodes_phases_le_fig8SrcNodes_of_le le_rfl hWin hW
    ((v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K defaultIdKey defaultIdKey Dh encPt encT decT lam qep q).2.1.2.2.2.2.1 tL htL t ht j hj stage la)
  have hNo : noLIdsC (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init = true ∧
      noLIdsC (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle = true ∧
      noLIdsC (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish = true :=
    noLIdsRed_dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t
  have hPkg : Fig8SimPkg C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w (pos_of_ramWordWindow hWin) n q
      (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF
      (instDynRed (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
        (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)) := by
    rwa [hInstEq]
  have hGen := dynFig8RedFSAuth_gen_session hWin hLaw hPtF hℓ hq32 hW C K Dh encPt encT decT lam stage la j tL t
  have hLay := fsAuth_hLay_closed hWin hLaw hW C K Dh encPt encT decT lam _ hNo
    (by change compNodes (instDynRed _ _ _ _).init ≤ _ ∧ compNodes (instDynRed _ _ _ _).handle ≤ _ ∧ compNodes (instDynRed _ _ _ _).finish ≤ _; rwa [hInstDef])
  have hΔ :
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).init)).cost →
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).handle)).cost →
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (elimDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam)
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost ≤
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (pos_of_ramWordWindow hWin)
        (instDynComp (pureOpLiftFig8 ℓ Pt C Dh encPt encT lam) idA idB
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t).finish)).cost →
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0
      let R_re := reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
        (fig8ToSessOps K decT (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)))
      fig8StepTD ℓ w n + (35 * R_re.init.cost + dynFig8XI ℓ q) ≤ fig8Delta ℓ w n q ∧
      fig8StepTD ℓ w n + (35 * R_re.handle.cost + dynFig8XS ℓ n q) ≤ fig8Delta ℓ w n q ∧
      fig8StepTD ℓ w n + (35 * R_re.finish.cost + fig8XF) ≤ fig8Delta ℓ w n q :=
    fun hcI hcH hcF =>
      let ⟨hC1, hC2, hC3⟩ := fsAuth_dyn_cost_le_cap hWin hW C K idA idB Dh encPt encT decT lam stage la j tL t htL hcI hcH hcF
      fig8_hΔ (ℓ := ℓ) (w := w) (n := n) hC1 hC2 hC3
  have htS_min : 142 ≤ fig8StepTS ℓ w n q := fig8TS_ge_142 ℓ w n q
  have hWidth : Fits w (Hmax (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q + fig8StepTS ℓ w n q) := fig8_hWidth hWin hℓ hW
  with_reducible
    exact elimDynRed_to_natCodecHolesRB_of_R_dyn
      (tD := fig8StepTD ℓ w n) (tS := fig8StepTS ℓ w n q) (xI := dynFig8XI ℓ q) (xS := dynFig8XS ℓ n q)
      (Δ := fig8Delta ℓ w n q) hWin hLaw hPt (fsaeadHeaderWireBij ℓ Pt)
      (@fsCertAns_gsuppFiniteAll ℓ w n q Pt _ _ _ _ (pos_of_ramWordWindow hWin) hLaw C K Dh encPt encT decT lam)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q) idA idB
      (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) rfl hNo
      hPkg hGen
      fig8QinOf_hQin (fig8_hQMaxFit hWin hℓ hW) le_rfl htS_min (fun _ => le_rfl)
      hLay hWidth hΔ

end Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles
