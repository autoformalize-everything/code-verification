/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`KEOK`, `KCOK`, `KindReach` appear in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr
-- proof-setup: allow-public-import (`gsAtomicTy`, `sessHTy`, `haltedDrTrStepC`, `haltedDrChStepC`, `haltedDrRecvTailC` appear in exported signatures)
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.MacroWordAtomic
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# `KEOK` / `KCOK` Renaming, Cast-Free Pure Lifter, & Domain-Specific Rules (`HaltedKindDrSimSOKD`)

Untrusted, proofs only (`Computational/Proofs/`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD

open _root_.MainSecurity (BitCodec Fits RAMWordWindow)
open _root_.SignalPqxdh (Primitives Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (E2EPureOp e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort B BV256 BV512 Comp Env Expr
  GhostStT Iface Ops PB PK PU32 Sig Ty U8 U32 U64 UniformSamplerTag Var atomicE2EOps
  atomicPureOps atomicSig bits e2eKeyIndTargetIface e2ePartneredInnerBytes ghostPartsT
  ghostStBlocks hdrOfV hdrT liftRen signalHdrT signalParsedT spqrChainT spqrDirT spqrEpochLinkT
  spqrJoinEval spqrParamsT spqrPrevEntryT spqrSplitEval spqrStatePartsT spqrVnT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy emptyTargetE2EIface
  liftE2ECoinComp liftE2EExpr liftE2EExpr_cost liftE2EOp_cod liftE2EOp_dom liftPureOp)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC appLiftE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (stepAIface)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renComp renExpr wk1Ren)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQ OpQTbl TEmbed guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (compOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWordAtomic (pk_len)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat OpHooks Sat Shp aExpr valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred
  compKindQueryCode compKindQueryCode_XQ_static_le e2eOpCod_adm e2eOpCod_layK_le e2eOpGuardCap
  e2eOpRawExt isDynAnsE2EOp isPow8E2EOp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compPureCw compPureGateHooks)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase (ramWordWindow_ge64)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (KindOK
  compOps_isPure_liftE_kind inlR_renameM lowerKindC lowerKindC_bind lowerKindC_caseSum_pure
  lowerKindC_iter_pure lowerKindC_ret lowerKindC_sample_pure lowerKindE lowerKindE_pure
  pureifyComp pureifyComp_congr_renameM pureifyComp_eq_of_eq pureifyExpr pureifyExpr_eval
  rkPureOpW rkPureOpW_le_1600 rkSiteD)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (KCOK KEOK KindOK_conseq_fits
  compKindQueryCode17 isPureE2EOp_of_qFree kindOK_ret_of_all kindOK_ret_unpack xq17_op_eq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsPureE2EOp compUnInl exprUnInl)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn)
open Computational.Proofs.WordRAM.Native.DesCost (layK)
open Computational.Proofs.WordRAM.Native.Layout (layEnc layEncList)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLay (sLay)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (hdrConstShp outerPureHooks_sound
  spqrStatePartsConstShp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW ghostJoinEval_wfW_and_fits
  ghostJoinPartsShpW ghostSnapPartsShpW ghostSnapWFW_ioW_split ghostSnapWFW_pq_enc_len_le
  ghostSnapWFW_sat_parts ghostSnapWFW_valFitsW_parts)

/-! ## §1. Cast-Free Pure Lifter `liftPureAtomicExpr` & `pureifyExpr_liftE2EExpr` -/

section SessionToolkit

theorem castExprTy_eq_self {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O Γ t) : castExprTy h e = e := by cases h; rfl

@[expose] def IsInlE2EOp {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → Prop
  | .inl _ => True
  | .inr _ => False

private theorem exprOps_castExprTy {S₀ : Sig} {O : Ops S₀} {P : O.Op → Prop}
    {Γ : List (Ty S₀)} {t u : Ty S₀} (h : t = u) (e : Expr O Γ t) :
    ExprOps P (castExprTy h e) ↔ ExprOps P e := by cases h; exact Iff.rfl

theorem isPure_liftE2E {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      ExprOps IsInlE2EOp e → ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | op o _ iha =>
      intro h; dsimp only [liftE2EExpr]; rw [exprOps_castExprTy]
      exact ⟨by rcases o with _ | _ <;> [trivial; exact nomatch h.1], by rw [exprOps_castExprTy]; exact iha h.2⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => intro h; exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => intro h; exact ⟨iha h.1, ihb h.2.1, ihc h.2.2⟩

@[expose] def mkPureOp {ℓ : ℕ} {Pt : Type} {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : AtomicPureOp) (e : Expr (atomicPureOps ℓ Pt) Γ (o.dom ℓ Pt)) :
    Expr (atomicPureOps ℓ Pt) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (atomicPureOps ℓ Pt) Γ o e

@[expose] def liftPureAtomicOp {ℓ : ℕ} {Pt : Type} {Γ : List (Ty (atomicSig ℓ Pt))} :
    (o : E2EPureOp) →
    Expr (atomicPureOps ℓ Pt) Γ (liftTy (Pt := Pt) (o.dom ℓ)) →
    Expr (atomicPureOps ℓ Pt) Γ (liftTy (Pt := Pt) (o.cod ℓ))
  | .pbytesLit w v, e => mkPureOp (.pbytesLit w v) e
  | .pbytesCat m n, e => mkPureOp (.pbytesCat m n) e
  | .pbytesCons b w, e => mkPureOp (.pbytesCons b w) e
  | .pbytesWiden w d, e => mkPureOp (.pbytesWiden w d) e
  | .pbytesTakeK w k, e => mkPureOp (.pbytesTakeK w k) e
  | .pbytesTake w, e => mkPureOp (.pbytesTake w) e
  | .pbytesDrop w, e => mkPureOp (.pbytesDrop w) e
  | .pbytesLen w, e => mkPureOp (.pbytesLen w) e
  | .pbytesEq m n, e => mkPureOp (.pbytesEq m n) e
  | .bytesLit w v, e => mkPureOp (.bytesLit w v) e
  | .bytesCat m n, e => mkPureOp (.bytesCat m n) e
  | .bytesCons b w, e => mkPureOp (.bytesCons b w) e
  | .bytesWiden w d, e => mkPureOp (.bytesWiden w d) e
  | .bytesTakeK w k, e => mkPureOp (.bytesTakeK w k) e
  | .bytesTake w, e => mkPureOp (.bytesTake w) e
  | .bytesDrop w, e => mkPureOp (.bytesDrop w) e
  | .bytesLen w, e => mkPureOp (.bytesLen w) e
  | .bytesEq m n, e => mkPureOp (.bytesEq m n) e
  | .bytesLtOp m n, e => mkPureOp (.bytesLtOp m n) e
  | .pbytesToBytes w, e => mkPureOp (.pbytesToBytes w) e
  | .bytesToPbytes w, e => mkPureOp (.bytesToPbytes w) e
  | .pu32Lit k, e => mkPureOp (.pu32Lit k) e
  | .pu32OfNat, e => mkPureOp .pu32OfNat e
  | .pu32ToNat, e => mkPureOp .pu32ToNat e
  | .pu32Eq, e => mkPureOp .pu32Eq e
  | .pu32ToU32, e => mkPureOp .pu32ToU32 e
  | .u32ToPu32, e => mkPureOp .u32ToPu32 e
  | .u8Lit v, e => mkPureOp (.u8Lit v) e
  | .u8OfNat, e => mkPureOp .u8OfNat e
  | .u8ToNat, e => mkPureOp .u8ToNat e
  | .u8Eq, e => mkPureOp .u8Eq e
  | .u8Lt, e => mkPureOp .u8Lt e
  | .u32Lit v, e => mkPureOp (.u32Lit v) e
  | .u32OfNat, e => mkPureOp .u32OfNat e
  | .u32ToNat, e => mkPureOp .u32ToNat e
  | .u32Eq, e => mkPureOp .u32Eq e
  | .u32Lt, e => mkPureOp .u32Lt e
  | .u32Add, e => mkPureOp .u32Add e
  | .u32Sub, e => mkPureOp .u32Sub e
  | .u32BeBytes, e => mkPureOp .u32BeBytes e
  | .u64Lit v, e => mkPureOp (.u64Lit v) e
  | .u64OfNat, e => mkPureOp .u64OfNat e
  | .u64ToNat, e => mkPureOp .u64ToNat e
  | .u64Eq, e => mkPureOp .u64Eq e
  | .u64Lt, e => mkPureOp .u64Lt e
  | .u64Add, e => mkPureOp .u64Add e
  | .u64Sub, e => mkPureOp .u64Sub e
  | .u64Trunc8, e => mkPureOp .u64Trunc8 e
  | .finVal n, e => mkPureOp (.finVal n) e
  | .finEq n, e => mkPureOp (.finEq n) e
  | .bv128Eq, e => mkPureOp .bv128Eq e
  | .bv256Lit v, e => mkPureOp (.bv256Lit v) e
  | .bv256Eq, e => mkPureOp .bv256Eq e
  | .bv256ToPbytes32, e => mkPureOp .bv256ToPbytes32 e
  | .pbytesToBv256, e => mkPureOp .pbytesToBv256 e
  | .bv256ToBytes32, e => mkPureOp .bv256ToBytes32 e
  | .bytesToBv256, e => mkPureOp .bytesToBv256 e
  | .bv512Lit v, e => mkPureOp (.bv512Lit v) e
  | .bv512ToBytes64, e => mkPureOp .bv512ToBytes64 e
  | .idKeyOfPbytes, e => mkPureOp .idKeyOfPbytes e
  | .idKeySerialize, e => mkPureOp .idKeySerialize e
  | .idKeyEq, e => mkPureOp .idKeyEq e
  | .pkOfPbytes, e => mkPureOp .pkOfPbytes e
  | .pkDeserialize, e => mkPureOp .pkDeserialize e
  | .pkSerialize, e => mkPureOp .pkSerialize e
  | .pkEq, e => mkPureOp .pkEq e
  | .plainDefault, e => mkPureOp .plainDefault e
  | .plainToBytes, e => mkPureOp .plainToBytes e
  | .bytesToPlain, e => mkPureOp .bytesToPlain e
  | .plainEq, e => mkPureOp .plainEq e
  | .checkShortCiphertext, e => mkPureOp .checkShortCiphertext e
  | .parsePreKeyWire, e => mkPureOp .parsePreKeyWire e
  | .partneredInnerBytes, e => mkPureOp .partneredInnerBytes e
  | .wireInnerBytes, e => mkPureOp .wireInnerBytes e
  | .splitWhisperWire, e => mkPureOp .splitWhisperWire e
  | .isValidSignalWire, e => mkPureOp .isValidSignalWire e
  | .signalMsgParse, e => mkPureOp .signalMsgParse e
  | .wrapWhisperWire, e => mkPureOp .wrapWhisperWire e
  | .wrapPreKeyWire, e => mkPureOp .wrapPreKeyWire e
  | .spqrParsePreamble, e => mkPureOp .spqrParsePreamble e
  | .spqrAssembleMsg, e => mkPureOp .spqrAssembleMsg e
  | .spqrStateSplit, e => mkPureOp .spqrStateSplit e
  | .spqrStateJoin, e => mkPureOp .spqrStateJoin e
  | .ghostStateSplit, e => mkPureOp .ghostStateSplit e
  | .ghostStateJoin, e => mkPureOp .ghostStateJoin e
  | .encodeSessionRecord, e => mkPureOp .encodeSessionRecord e

@[expose] def liftPureAtomicExpr {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} →
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) → ExprOps IsInlE2EOp e →
    Expr (atomicPureOps ℓ Pt) (liftCtx (Pt := Pt) Γ) (liftTy (Pt := Pt) t)
  | _, _, .var v, _ => .var (liftVar v)
  | _, _, .unit, _ => .unit
  | _, _, .bool b, _ => .bool b
  | _, _, .nat n, _ => .nat n
  | _, _, .add a b, h => .add (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .sub a b, h => .sub (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .mulK k a, h => .mulK k (liftPureAtomicExpr a h)
  | _, _, .divK k a, h => .divK k (liftPureAtomicExpr a h)
  | _, _, .modK k a, h => .modK k (liftPureAtomicExpr a h)
  | _, _, .lt a b, h => .lt (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .eqN a b, h => .eqN (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .not a, h => .not (liftPureAtomicExpr a h)
  | _, _, .and a b, h => .and (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .ite c a b, h => .ite (liftPureAtomicExpr c h.1) (liftPureAtomicExpr a h.2.1) (liftPureAtomicExpr b h.2.2)
  | _, _, .pair a b, h => .pair (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .fst a, h => .fst (liftPureAtomicExpr a h)
  | _, _, .snd a, h => .snd (liftPureAtomicExpr a h)
  | _, _, .inl a, h => .inl (liftPureAtomicExpr a h)
  | _, _, .inr a, h => .inr (liftPureAtomicExpr a h)
  | _, _, .none, _ => .none
  | _, _, .some a, h => .some (liftPureAtomicExpr a h)
  | _, _, .caseOpt e n s, h => .caseOpt (liftPureAtomicExpr e h.1) (liftPureAtomicExpr n h.2.1) (liftPureAtomicExpr s h.2.2)
  | _, _, .caseSum e l r, h => .caseSum (liftPureAtomicExpr e h.1) (liftPureAtomicExpr l h.2.1) (liftPureAtomicExpr r h.2.2)
  | _, _, .letE a b, h => .letE (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .op (Sum.inl o) a, h => liftPureAtomicOp o (liftPureAtomicExpr a h.2)
  | _, _, .op (Sum.inr _) _, h => nomatch h.1
  | _, _, .nil, _ => .nil
  | _, _, .cons x xs, h => .cons (liftPureAtomicExpr x h.1) (liftPureAtomicExpr xs h.2)
  | _, _, .len xs, h => .len (liftPureAtomicExpr xs h)
  | _, _, .take n xs, h => .take (liftPureAtomicExpr n h.1) (liftPureAtomicExpr xs h.2)
  | _, _, .appendL K a b, h => .appendL K (liftPureAtomicExpr a h.1) (liftPureAtomicExpr b h.2)
  | _, _, .findB K l p, h => .findB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr p h.2)
  | _, _, .anyB K l p, h => .anyB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr p h.2)
  | _, _, .mapB K l f, h => .mapB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr f h.2)
  | _, _, .foldrB K l z f, h => .foldrB K (liftPureAtomicExpr l h.1) (liftPureAtomicExpr z h.2.1) (liftPureAtomicExpr f h.2.2)
  | _, _, .tconst d, h => .tconst (liftPureAtomicExpr d h)
  | _, _, .tget m i, h => .tget (liftPureAtomicExpr m h.1) (liftPureAtomicExpr i h.2)
  | _, _, .tset m i v, h => .tset (liftPureAtomicExpr m h.1) (liftPureAtomicExpr i h.2.1) (liftPureAtomicExpr v h.2.2)

private theorem pureifyExpr_castExprTy {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t u : Ty (atomicSig ℓ Pt)} (h : t = u)
    (e : Expr (atomicE2EOps ℓ P C K decT encT) Γ t)
    (h₁ : ExprOps IsPureE2EOp (castExprTy h e)) (h₂ : ExprOps IsPureE2EOp e) :
    pureifyExpr (castExprTy h e) h₁ = castExprTy h (pureifyExpr e h₂) := by cases h; rfl

private theorem cast_mkPureOp_eq {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Δ : List (Ty (atomicSig ℓ Pt))}
    (o : E2EPureOp) (x : Expr (atomicPureOps ℓ Pt) Δ (liftTy (Pt := Pt) (o.dom ℓ))) :
    castExprTy (liftE2EOp_cod (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      (Sum.inl o : (e2eOps ℓ P C K decT encT).Op))
      (mkPureOp (liftPureOp o)
        (castExprTy (liftE2EOp_dom (Pt := Pt) (P := P) (C := C) (K := K) (decT := decT)
          (encT := encT) (Sum.inl o : (e2eOps ℓ P C K decT encT).Op)).symm x)) =
      liftPureAtomicOp o x := by
  cases o <;> exact (by
    dsimp only [liftPureAtomicOp, liftPureOp]
    exact (castExprTy_eq_self _ _).trans (congrArg (mkPureOp _) (castExprTy_eq_self _ _)))

theorem pureifyExpr_liftE2EExpr {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t)
      (hp : ExprOps IsInlE2EOp e) (hp' : ExprOps IsPureE2EOp (liftE2EExpr (Pt := Pt) e)),
      pureifyExpr (liftE2EExpr (Pt := Pt) e) hp' = liftPureAtomicExpr (Pt := Pt) e hp := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op o a iha =>
      rcases o with o | _
      · intro hp hp'
        let oE : (e2eOps ℓ P C K decT encT).Op := Sum.inl o
        have hpArg := (exprOps_castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm (liftE2EExpr (Pt := Pt) a)).2
          (isPure_liftE2E a hp.2)
        have h1 := pureifyExpr_castExprTy (liftE2EOp_cod (Pt := Pt) oE)
          (@Expr.op _ (atomicE2EOps ℓ P C K decT encT) _ (Sum.inl (Sum.inl (liftPureOp o))) _) hp' ⟨trivial, hpArg⟩
        have h2 := (pureifyExpr_castExprTy (liftE2EOp_dom (Pt := Pt) oE).symm _ hpArg (isPure_liftE2E a hp.2)).trans
          (congrArg _ (iha hp.2 (isPure_liftE2E a hp.2)))
        exact (h1.trans (congrArg (fun z => castExprTy _ (mkPureOp _ z)) h2)).trans (cast_mkPureOp_eq o _)
      · intro hp _; exact nomatch hp.1
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro hp hp'; simp only [liftE2EExpr, liftPureAtomicExpr, pureifyExpr, exprUnInl]; exact congrArg _ (ih hp hp')
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      intro hp hp'; simp only [liftE2EExpr, liftPureAtomicExpr, pureifyExpr, exprUnInl]
      exact congrArg₂ _ (iha hp.1 hp'.1) (ihb hp.2 hp'.2)
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro hp hp'; dsimp only [liftE2EExpr, liftPureAtomicExpr]
      have hA := iha hp.1 hp'.1; have hB := ihb hp.2.1 hp'.2.1; have hC := ihc hp.2.2 hp'.2.2
      dsimp only [pureifyExpr, exprUnInl] at hA hB hC ⊢; rw [hA, hB, hC]

theorem KEOK.liftPure_aExpr_cost {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (L G Nb K C : ℕ) (H : OpHooks (atomicPureOps ℓ Pt)) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {P : Env (liftCtx (Pt := Pt) Γ) → Prop} (ε : AEnv (liftCtx (Pt := Pt) Γ))
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ t)
    (hp : ExprOps IsInlE2EOp e)
    {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hok : (aExpr w (compPureGateHooks w L G Nb K H) ε (liftPureAtomicExpr (Pt := Pt) e hp)).2)
    (hcw : ExprOps (fun o => compPureCw ℓ Pt L G Nb K o ≤ C * (atomicPureOps ℓ Pt).cost o)
      (liftPureAtomicExpr (Pt := Pt) e hp))
    (hcost : C * e.cost ≤ B)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) t)
        (aExpr w (compPureGateHooks w L G Nb K H) ε (liftPureAtomicExpr (Pt := Pt) e hp)).1
        ((liftPureAtomicExpr (Pt := Pt) e hp).eval ρ) →
      Q ρ ((liftE2EExpr (Pt := Pt) e).eval ρ)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (liftE2EExpr (Pt := Pt) e) Q B := by
  have hp' := isPure_liftE2E (Pt := Pt) e hp
  have heq := pureifyExpr_liftE2EExpr (Pt := Pt) e hp hp'
  exact KEOK.pure_aExpr_cost hWin L G Nb K C H hH ε (liftE2EExpr (Pt := Pt) e) hp' henv
    (by rw [heq]; exact hok) (by rw [heq]; exact hcw) (by rw [liftE2EExpr_cost]; exact hcost)
    (fun ρ hp0 hρ hs => by
      rw [heq] at hs; rw [← pureifyExpr_eval _ hp' ρ, heq] at hs; exact hpost ρ hp0 hρ hs)

/-! ### Renaming Commutation (`renExpr`, `renComp`, `lowerKindE`, `lowerKindC`) -/

section RenamingComm
variable {S₀ : Sig} {O : Ops S₀}

private theorem liftRen_comp {Γ Δ Ξ : List (Ty S₀)} {a : Ty S₀}
    (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) => liftRen g (liftRen f v)) =
      liftRen (fun ⦃_⦄ v => g (f v)) := by funext _ v; cases v <;> rfl

private theorem expr_renameM_renameM :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (e.renameM f).renameM g = e.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t e
  induction e generalizing Δ Ξ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _; rfl
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro f g; simp only [Expr.renameM, ih f g]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => intro f g; simp only [Expr.renameM, iha f g, ihb f g]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      intro f g; simp only [Expr.renameM, iha f g, ihb (liftRen f) (liftRen g), liftRen_comp]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => intro f g; simp only [Expr.renameM, iha f g, ihb f g, ihc f g]
  | caseOpt _ _ _ iha ihb ihc =>
      intro f g; simp only [Expr.renameM, iha f g, ihb f g, ihc (liftRen f) (liftRen g), liftRen_comp]
  | caseSum _ _ _ iha ihb ihc =>
      intro f g; simp only [Expr.renameM, iha f g, ihb (liftRen f) (liftRen g), ihc (liftRen f) (liftRen g), liftRen_comp]
  | foldrB _ _ _ _ iha ihb ihc =>
      intro f g; simp only [Expr.renameM, iha f g, ihb f g, ihc (liftRen (liftRen f)) (liftRen (liftRen g)), liftRen_comp]

private theorem comp_renameM_renameM {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ Δ Ξ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t)
      (f : ∀ ⦃u⦄, Var Γ u → Var Δ u) (g : ∀ ⦃u⦄, Var Δ u → Var Ξ u),
      (c.renameM f).renameM g = c.renameM (fun ⦃_⦄ v => g (f v)) := by
  intro Γ Δ Ξ t c
  induction c generalizing Δ Ξ with
  | ret _ | sample _ _ | query _ _ => intro f g; simp only [Comp.renameM, expr_renameM_renameM]
  | bind _ _ ihc ihk => intro f g; simp only [Comp.renameM, ihc f g, ihk (liftRen f) (liftRen g), liftRen_comp]
  | ite _ _ _ ihc ihd => intro f g; simp only [Comp.renameM, expr_renameM_renameM, ihc f g, ihd f g]
  | caseOpt _ _ _ ihn ihs =>
      intro f g; simp only [Comp.renameM, expr_renameM_renameM, ihn f g, ihs (liftRen f) (liftRen g), liftRen_comp]
  | caseSum _ _ _ ihl ihr =>
      intro f g; simp only [Comp.renameM, expr_renameM_renameM, ihl (liftRen f) (liftRen g), ihr (liftRen f) (liftRen g), liftRen_comp]
  | iter _ _ _ ihb | findM _ _ _ ihb | anyM _ _ _ ihb | mapM _ _ _ ihb | consumeFirstM _ _ _ _ ihb =>
      intro f g; simp only [Comp.renameM, expr_renameM_renameM, ihb (liftRen f) (liftRen g), liftRen_comp]
  | foldM _ _ _ _ ihb =>
      intro f g; simp only [Comp.renameM, expr_renameM_renameM, ihb (liftRen (liftRen f)) (liftRen (liftRen g)), liftRen_comp]

private theorem bridgeLiftRen_eq {Γ Δ : List (Ty S₀)} {a : Ty S₀} (f : ∀ {u}, Var Γ u → Var Δ u) :
    (fun ⦃_⦄ (v : Var (a :: Γ) _) =>
      Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f v) =
      liftRen (fun ⦃_⦄ v => f v) := by funext _ v; cases v <;> rfl

theorem renExpr_eq_renameM :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr O Γ t),
      renExpr f e = e.renameM (fun ⦃_⦄ v => f v) := by
  intro Γ Δ t f e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op _ _ ih | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [renExpr, Expr.renameM, ih f]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => simp only [renExpr, Expr.renameM, iha f, ihb f]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      simp only [renExpr, Expr.renameM, iha f]; rw [ihb, bridgeLiftRen_eq]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc => simp only [renExpr, Expr.renameM, iha f, ihb f, ihc f]
  | caseOpt _ _ _ iha ihb ihc => simp only [renExpr, Expr.renameM, iha f, ihb f]; rw [ihc, bridgeLiftRen_eq]
  | caseSum _ _ _ iha ihb ihc => simp only [renExpr, Expr.renameM, iha f]; rw [ihb, ihc, bridgeLiftRen_eq, bridgeLiftRen_eq]
  | foldrB _ _ _ _ iha ihb ihc => simp only [renExpr, Expr.renameM, iha f, ihb f]; rw [ihc, bridgeLiftRen_eq, bridgeLiftRen_eq]

theorem renComp_eq_renameM {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      renComp f c = c.renameM (fun ⦃_⦄ v => f v) := by
  intro Γ Δ t f c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => simp only [renComp, Comp.renameM, renExpr_eq_renameM]
  | bind _ _ ihc ihk => simp only [renComp, Comp.renameM, ihc f]; rw [ihk, bridgeLiftRen_eq]
  | ite _ _ _ ihc ihd => simp only [renComp, Comp.renameM, renExpr_eq_renameM, ihc f, ihd f]
  | caseOpt _ _ _ ihn ihs => simp only [renComp, Comp.renameM, renExpr_eq_renameM, ihn f]; rw [ihs, bridgeLiftRen_eq]
  | caseSum _ _ _ ihl ihr =>
      simp only [renComp, Comp.renameM, renExpr_eq_renameM]; rw [ihl, ihr, bridgeLiftRen_eq, bridgeLiftRen_eq]
  | iter _ _ _ ihb | findM _ _ _ ihb | anyM _ _ _ ihb | mapM _ _ _ ihb | consumeFirstM _ _ _ _ ihb =>
      simp only [renComp, Comp.renameM, renExpr_eq_renameM]; rw [ihb, bridgeLiftRen_eq]
  | foldM _ _ _ _ ihb =>
      simp only [renComp, Comp.renameM, renExpr_eq_renameM]; rw [ihb, bridgeLiftRen_eq, bridgeLiftRen_eq]

private theorem qFree_renameM {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op _ _ ih => intro ξ; dsimp only [Expr.renameM, qFree]; rw [ih ξ]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro ξ; exact ih ξ
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb => intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ]
  | letE _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb (liftRen ξ)]
  | ite _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc ξ]
  | caseOpt _ _ _ iha ihb ihc => intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc (liftRen ξ)]
  | caseSum _ _ _ iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb (liftRen ξ), ihc (liftRen ξ)]
  | foldrB _ _ _ _ iha ihb ihc =>
      intro ξ; dsimp only [Expr.renameM, qFree]; rw [iha ξ, ihb ξ, ihc (liftRen (liftRen ξ))]

section CompRenComm
variable {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

private theorem wk1_renameM_liftRen {Γ Δ : List (Ty S₀)} {a t : Ty S₀}
    (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Comp.wk1 (a := a) c).renameM (liftRen ξ) = Comp.wk1 (a := a) (c.renameM ξ) := by
  dsimp only [Comp.wk1]; rw [comp_renameM_renameM, comp_renameM_renameM]; rfl

private theorem wk2_renameM_liftRen2 {Γ Δ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (Comp.wk2 (a := a) (b := b) c).renameM (liftRen (liftRen ξ)) = Comp.wk2 (a := a) (b := b) (c.renameM ξ) := by
  dsimp only [Comp.wk2]; rw [comp_renameM_renameM, comp_renameM_renameM]; rfl

private theorem liftRen_succ_comm {Γ Δ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O I (a :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := b) v))).renameM (liftRen (liftRen ξ)) =
    (c.renameM (liftRen ξ)).renameM (liftRen (fun ⦃_⦄ (v : Var Δ _) => Var.succ (u := b) v)) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]; congr 1; funext _ v; cases v <;> rfl

private theorem liftRen_succ3_comm {Γ Δ : List (Ty S₀)} {a b d e t : Ty S₀}
    (c : Comp O I (a :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (fun ⦃_⦄ (v : Var Γ _) =>
        Var.succ (u := b) (Var.succ (u := d) (Var.succ (u := e) v))))).renameM
      (liftRen (liftRen (liftRen (liftRen ξ)))) =
    (c.renameM (liftRen ξ)).renameM (liftRen (fun ⦃_⦄ (v : Var Δ _) =>
        Var.succ (u := b) (Var.succ (u := d) (Var.succ (u := e) v)))) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]; congr 1; funext _ v; cases v <;> rfl

private theorem liftRen2_succ2_comm {Γ Δ : List (Ty S₀)} {a b d e t : Ty S₀}
    (c : Comp O I (a :: b :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (liftRen (fun ⦃_⦄ (v : Var Γ _) => Var.succ (u := d) (Var.succ (u := e) v))))).renameM
      (liftRen (liftRen (liftRen (liftRen ξ)))) =
    (c.renameM (liftRen (liftRen ξ))).renameM
      (liftRen (liftRen (fun ⦃_⦄ (v : Var Δ _) => Var.succ (u := d) (Var.succ (u := e) v)))) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]; congr 1; funext _ v; rcases v with _ | ⟨_ | v⟩ <;> rfl

private theorem liftRen2_succ3_comm {Γ Δ : List (Ty S₀)} {a b d e f t : Ty S₀}
    (c : Comp O I (a :: b :: Γ) t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (c.renameM (liftRen (liftRen (fun ⦃_⦄ (v : Var Γ _) =>
        Var.succ (u := d) (Var.succ (u := e) (Var.succ (u := f) v)))))).renameM
      (liftRen (liftRen (liftRen (liftRen (liftRen ξ))))) =
    (c.renameM (liftRen (liftRen ξ))).renameM (liftRen (liftRen (fun ⦃_⦄ (v : Var Δ _) =>
        Var.succ (u := d) (Var.succ (u := e) (Var.succ (u := f) v))))) := by
  rw [comp_renameM_renameM, comp_renameM_renameM]; congr 1; funext _ v; rcases v with _ | ⟨_ | v⟩ <;> rfl

private theorem postE_renameM_eq {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (io : OpQ O T' o) {Γ Δ : List (Ty S₀)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (io.postE Γ).renameM (liftRen (liftRen ξ)) = io.postE Δ := by
  dsimp only [OpQ.postE]; rw [expr_renameM_renameM]
  congr 1; funext _ v; rcases v with _ | ⟨_ | v⟩ <;> first | rfl | exact nomatch v

private theorem liftE_renameM {ι' : Type} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftE I E tbl (noStbl I) (e.renameM ξ) = (liftE I E tbl (noStbl I) e).renameM ξ := by
  intro Γ Δ t e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; rfl
  | op o a iha =>
      intro ξ; dsimp only [Expr.renameM, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, Comp.renameM, Expr.renameM, withOpQ, Sum.elim, liftRen, iha ξ, postE_renameM_eq]
      · simp only [Bool.eq_false_iff.2 ho, Bool.false_eq_true, ↓reduceDIte, guardQ, qFree,
          qFree_renameM, Bool.not_false, Bool.true_and]
        by_cases hqa : qFree tbl a = true <;>
          simp only [hqa, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen, iha ξ]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih
  | inl a ih | inr a ih | some a ih | len a ih | tconst a ih =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : qFree tbl a = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen, ih ξ]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl a && qFree tbl b) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          iha ξ, ihb ξ, wk1_renameM_liftRen]
  | letE a b iha ihb =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl a && qFree tbl b) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, iha ξ, ihb (liftRen ξ)]
  | findB _ l p ihl ihp | anyB _ l p ihl ihp | mapB _ l p ihl ihp =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl p) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl ξ, ihp (liftRen ξ), liftRen_succ_comm]
  | ite c a b ihc iha ihb | tset c a b ihc iha ihb =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl c && qFree tbl a && qFree tbl b) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihc ξ, iha ξ, ihb ξ, wk1_renameM_liftRen, wk2_renameM_liftRen2]
  | caseOpt e n s ihe ihn ihs =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl e && qFree tbl n && qFree tbl s) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihe ξ, ihn ξ, ihs (liftRen ξ), wk1_renameM_liftRen, liftRen_succ_comm]
  | caseSum e l r ihe ihl ihr =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl e && qFree tbl l && qFree tbl r) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihe ξ, ihl (liftRen ξ), ihr (liftRen ξ), liftRen_succ_comm]
  | foldrB _ l z f ihl ihz ihf =>
      intro ξ; simp only [Expr.renameM, liftE, guardQ, qFree, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl z && qFree tbl f) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl ξ, ihz ξ, ihf (liftRen (liftRen ξ)), wk2_renameM_liftRen2, liftRen2_succ3_comm]

private theorem reSampC_renameM (sf : SampFn I) :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      reSampC sf (c.renameM ξ) = (reSampC sf c).renameM ξ := by
  intro Γ Δ t c
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => intro _; rfl
  | bind _ _ ihc ihk | caseOpt _ _ _ ihc ihk => intro ξ; simp only [Comp.renameM, reSampC, ihc ξ, ihk (liftRen ξ)]
  | ite _ _ _ ihc ihd => intro ξ; simp only [Comp.renameM, reSampC, ihc ξ, ihd ξ]
  | caseSum _ _ _ ihl ihr => intro ξ; simp only [Comp.renameM, reSampC, ihl (liftRen ξ), ihr (liftRen ξ)]
  | iter _ _ _ ihb | findM _ _ _ ihb | anyM _ _ _ ihb | mapM _ _ _ ihb | consumeFirstM _ _ _ _ ihb =>
      intro ξ; simp only [Comp.renameM, reSampC, ihb (liftRen ξ)]
  | foldM _ _ _ _ ihb => intro ξ; simp only [Comp.renameM, reSampC, ihb (liftRen (liftRen ξ))]

private theorem liftC_renameM {ι' : Type} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      liftC I E tbl (noStbl I) (c.renameM ξ) = (liftC I E tbl (noStbl I) c).renameM ξ := by
  intro Γ Δ t c
  induction c generalizing Δ with
  | ret e => intro ξ; exact liftE_renameM I E tbl e ξ
  | sample _ e =>
      intro ξ; dsimp only [Comp.renameM, liftC, noStbl, Option.isSome]
      simp only [Bool.false_eq_true, ↓reduceDIte, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, withOpQ, liftRen, liftE_renameM I E tbl e ξ]
  | query _ e =>
      intro ξ; simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        (simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftE_renameM I E tbl e ξ]; rfl)
  | bind _ _ ihc ihk => intro ξ; exact congrArg₂ Comp.bind (ihc ξ) (ihk (liftRen ξ))
  | ite b _ _ ihc ihd =>
      intro ξ; simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl b = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihc ξ, ihd ξ, liftE_renameM I E tbl b ξ, wk1_renameM_liftRen]
  | caseOpt e _ _ ihn ihs =>
      intro ξ; simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihn ξ, ihs (liftRen ξ), liftE_renameM I E tbl e ξ, wk1_renameM_liftRen, liftRen_succ_comm]
  | caseSum e _ _ ihl ihr =>
      intro ξ; simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihl (liftRen ξ), ihr (liftRen ξ), liftE_renameM I E tbl e ξ, liftRen_succ_comm]
  | iter _ e _ ihb | findM _ e _ ihb | anyM _ e _ ihb | mapM _ e _ ihb =>
      intro ξ; simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihb (liftRen ξ), liftE_renameM I E tbl e ξ, liftRen_succ_comm]
  | consumeFirstM _ l _ mk ihp =>
      intro ξ; simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl mk) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihp (liftRen ξ), liftE_renameM I E tbl l ξ, liftE_renameM I E tbl mk (liftRen ξ),
          liftRen_succ_comm, liftRen_succ3_comm]
  | foldM _ l z _ ihb =>
      intro ξ; simp only [Comp.renameM, liftC, qFree_renameM]
      by_cases hq : (qFree tbl l && qFree tbl z) = true <;>
        simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM, Expr.renameM, liftRen,
          ihb (liftRen (liftRen ξ)), liftE_renameM I E tbl l ξ, liftE_renameM I E tbl z ξ,
          wk1_renameM_liftRen, liftRen2_succ2_comm]

end CompRenComm
end RenamingComm

section LowerRenLaws
variable (S : Setup) (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
  (w : ℕ) (hw : 0 < w)

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KiIf" => e2eKeyIndTargetIface S ℓ Pt
local notation "KIR" => e2eKeyIndTargetIfaceR S ℓ Pt w hw
local notation "ME" => modelE ℓ Pt (keyIndSpec S)
local notation "MT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

theorem lowerKindE_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr E2EO Γ t) :
    lowerKindE S ℓ MP w hw (e.renameM ξ) = (lowerKindE S ℓ MP w hw e).renameM ξ :=
  pureifyComp_congr_renameM ξ (by rw [liftE_renameM, inlR_renameM]) _ _

theorem lowerKindC_renameM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp E2EO KiIf Γ t) :
    lowerKindC S ℓ MP w hw (c.renameM ξ) = (lowerKindC S ℓ MP w hw c).renameM ξ :=
  pureifyComp_congr_renameM ξ (by rw [reSampC_renameM, liftC_renameM, inlR_renameM]) _ _

theorem lowerKindE_caseSum_nq {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (ee : Expr E2EO Γ (.sum a b)) (el : Expr E2EO (a :: Γ) t) (er : Expr E2EO (b :: Γ) t)
    (hq : qFree MT (.caseSum ee el er) = false) :
    lowerKindE S ℓ MP w hw (.caseSum ee el er) =
      .bind (lowerKindE S ℓ MP w hw ee)
        (.caseSum (.var .zero)
          ((lowerKindE S ℓ MP w hw el).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
          ((lowerKindE S ℓ MP w hw er).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  let liftEK := fun {Δ u} (e : Expr E2EO Δ u) =>
    Comp.inlR (withOpQ KIR ME MT (noStbl KIR)) (e2eRest ℓ Pt (keyIndSpec S))
      (liftE KIR ME MT (noStbl KIR) e)
  refine (pureifyComp_eq_of_eq (c₂ := .bind (liftEK ee)
    (.caseSum (.var .zero) ((liftEK el).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      ((liftEK er).renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
    (by dsimp only [liftEK, liftE, guardQ]; simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.inlR, inlR_renameM])
    _ ⟨compOps_isPure_liftE_kind S ℓ MP w hw ee, trivial,
       (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw el),
       (compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw er)⟩).trans ?_
  exact congrArg (Comp.bind _) (congrArg₂ (Comp.caseSum (.var .zero))
    (pureifyComp_congr_renameM _ rfl ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw el))
      (compOps_isPure_liftE_kind S ℓ MP w hw el))
    (pureifyComp_congr_renameM _ rfl ((compOps_renameM _ _).2 (compOps_isPure_liftE_kind S ℓ MP w hw er))
      (compOps_isPure_liftE_kind S ℓ MP w hw er)))

end LowerRenLaws

/-! ### Core `KEOK` and `KCOK` Combinators -/

section CoreCombinators
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KiIf" => e2eKeyIndTargetIface S ℓ Pt
local notation "MT" => modelRawTbl ℓ Pt (keyIndSpec S) MP

theorem KEOK.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {e : Expr E2EO Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    KEOK S ℓ w cap MP hWin qc Q_dom P' e Q' B' := KindOK_conseq_fits h hP hQ hB

theorem KCOK.conseq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P P' : Env Γ → Prop} {c : Comp E2EO KiIf Γ t} {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : KCOK S ℓ w cap MP hWin qc Q_dom P c Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    KCOK S ℓ w cap MP hWin qc Q_dom P' c Q' B' := KindOK_conseq_fits h hP hQ hB

theorem KCOK.ret {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr E2EO Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.ret e) Q B := he

theorem KCOK.bind {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp E2EO KiIf Γ a} {k : Comp E2EO KiIf (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom P c Qa Bc)
    (hk : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y) Bk) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.bind c k) Qb (Bc + Bk) := hc.bind hk

theorem KEOK.renExpr {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop} {e : Expr E2EO Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    KEOK S ℓ w cap MP hWin qc Q_dom P' (renExpr f e) Q' B := by
  unfold KEOK; rw [renExpr_eq_renameM, lowerKindE_renameM]; exact he.renameM (fun ⦃_⦄ v => f v) hpull

theorem KCOK.renComp {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (f : ∀ {u}, Var Γ u → Var Δ u) {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp E2EO KiIf Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom P c Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w (aEnc ℓ Pt) ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (f v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    KCOK S ℓ w cap MP hWin qc Q_dom P' (renComp f c) Q' B := by
  unfold KCOK; rw [renComp_eq_renameM, lowerKindC_renameM]; exact hc.renameM (fun ⦃_⦄ v => f v) hpull

theorem KEOK.appLiftE {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {f : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) [a] b}
    {argE : Expr E2EO Γ (liftTy (Pt := Pt) a)}
    {Qa : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Qb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q : Env Γ → (liftTy (Pt := Pt) b).denote → Prop} {Ba Bf : ℕ}
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom P argE Qa Ba)
    (hf : KEOK S ℓ w cap MP hWin qc Q_dom (fun ρ1 => ∃ ρ, P ρ ∧ Qa ρ (envHd ρ1))
      (liftE2EExpr (Pt := Pt) f) Qb Bf)
    (hq : ∀ ρ x y, P ρ → Qa ρ x → Qb (.cons x .nil) y → Q ρ y) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (appLiftE f argE) Q (Ba + Bf) :=
  KEOK.letE harg (KEOK.renExpr wk1Ren hf fun ρ' ⟨hP, hQa⟩ hρ' => by
    match ρ' with
    | .cons x ρ => exact ⟨.cons x .nil, ⟨ρ, hP, hQa⟩, ⟨hρ'.1, trivial⟩,
        (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v'), fun y => hq ρ x y hP hQa⟩)

theorem KCOK.appLiftC {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {c : Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (stepAIface ℓ (emptyTargetE2EIface ℓ)) [a] b}
    {argE : Expr E2EO Γ (liftTy (Pt := Pt) a)}
    {Qa : Env Γ → (liftTy (Pt := Pt) a).denote → Prop}
    {Qb : Env [liftTy (Pt := Pt) a] → (liftTy (Pt := Pt) b).denote → Prop}
    {Q : Env Γ → (liftTy (Pt := Pt) b).denote → Prop} {Ba Bc : ℕ}
    (harg : KEOK S ℓ w cap MP hWin qc Q_dom P argE Qa Ba)
    (hc : KCOK S ℓ w cap MP hWin qc Q_dom (fun ρ1 => ∃ ρ, P ρ ∧ Qa ρ (envHd ρ1))
      (liftE2ECoinComp (Pt := Pt) KiIf rfl c) Qb Bc)
    (hq : ∀ ρ x y, P ρ → Qa ρ x → Qb (.cons x .nil) y → Q ρ y) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (appLiftC KiIf rfl c argE) Q (Ba + Bc) :=
  KCOK.bind (KCOK.ret harg) (KCOK.renComp wk1Ren hc fun ρ' ⟨hP, hQa⟩ hρ' => by
    match ρ' with
    | .cons x ρ => exact ⟨.cons x .nil, ⟨ρ, hP, hQa⟩, ⟨hρ'.1, trivial⟩,
        (fun _ v => by cases v with | zero => rfl | succ v' => exact nomatch v'), fun y => hq ρ x y hP hQa⟩)

theorem KEOK.ite {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {ec : Expr E2EO Γ .bool} {ea eb : Expr E2EO Γ t}
    {Qc : Env Γ → Bool → Prop} {Qa Qb Q : Env Γ → t.denote → Prop} {Bc Bbody : ℕ}
    (hc : KEOK S ℓ w cap MP hWin qc Q_dom P ec Qc Bc)
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P ea Qa Bbody)
    (hb : KEOK S ℓ w cap MP hWin qc Q_dom P eb Qb Bbody)
    (hQ : ∀ ρ y, P ρ → ((Qc ρ true → Qa ρ y → Q ρ y) ∧ (Qc ρ false → Qb ρ y → Q ρ y))) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.ite ec ea eb) Q (Bc + Bbody) := by
  by_cases hq : qFree MT (.ite ec ea eb) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.ite ec ea eb) hq
    unfold KEOK at hc ha hb ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ec hp.1] at hc
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ea hp.2.1] at ha
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) eb hp.2.2] at hb
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.ite ec ea eb) hp]
    refine kindOK_ret_of_all _ _ _ fun ρ hP hρ => ?_
    obtain ⟨hfc, hqc, hwc⟩ := kindOK_ret_unpack hc ρ hP hρ
    obtain ⟨hfa, hqa, hwa⟩ := kindOK_ret_unpack ha ρ hP hρ
    obtain ⟨hfb, hqb, hwb⟩ := kindOK_ret_unpack hb ρ hP hρ
    rw [pureifyExpr_eval] at hqc hqa hqb
    change exprFitsW w (aEnc ℓ Pt) (.ite (pureifyExpr ec hp.1) (pureifyExpr ea hp.2.1) (pureifyExpr eb hp.2.2)) ρ ∧
      Q ρ (Expr.eval (.ite (pureifyExpr ec hp.1) (pureifyExpr ea hp.2.1) (pureifyExpr eb hp.2.2)) ρ) ∧
      exprWork (rkPureOpW ℓ Pt w) (.ite (pureifyExpr ec hp.1) (pureifyExpr ea hp.2.1) (pureifyExpr eb hp.2.2)) ρ ≤ _
    dsimp only [exprFitsW, Expr.eval, exprWork]
    rw [pureifyExpr_eval ec hp.1 ρ, pureifyExpr_eval ea hp.2.1 ρ, pureifyExpr_eval eb hp.2.2 ρ]
    refine ⟨⟨hfc, by cases ec.eval ρ <;> [exact hfb; exact hfa]⟩, ?_, Nat.add_le_add hwc (Nat.max_le.2 ⟨hwa, hwb⟩)⟩
    cases hx : ec.eval ρ <;> rw [hx] at hqc
    · simpa only [Bool.false_eq_true, ↓reduceIte] using (hQ ρ _ hP).2 hqc hqb
    · simpa only [↓reduceIte] using (hQ ρ _ hP).1 hqc hqa
  · exact KEOK.ite_nq (Bool.eq_false_iff.2 hq) hc
      (KEOK.conseq ha (fun _ h _ => h.1) (fun ρ y ⟨hP, hct⟩ _ hqa => (hQ ρ y hP).1 hct hqa) le_rfl)
      (KEOK.conseq hb (fun _ h _ => h.1) (fun ρ y ⟨hP, hcf⟩ _ hqb => (hQ ρ y hP).2 hcf hqb) le_rfl)

theorem KEOK.caseSum {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {ee : Expr E2EO Γ (.sum a b)}
    {el : Expr E2EO (a :: Γ) t} {er : Expr E2EO (b :: Γ) t}
    {Qe : Env Γ → a.denote ⊕ b.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P ee Qe Be)
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) el (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) er (fun ρ' z => Q (envTl ρ') z) Bbody) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.caseSum ee el er) Q (Be + Bbody) := by
  by_cases hq : qFree MT (.caseSum ee el er) = true
  · have hp := isPureE2EOp_of_qFree (keyIndSpec S) MP (.caseSum ee el er) hq
    unfold KEOK at he hl hr ⊢
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) ee hp.1] at he
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) el hp.2.1] at hl
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) er hp.2.2] at hr
    rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.caseSum ee el er) hp]
    refine kindOK_ret_of_all _ _ _ fun ρ hP hρ => ?_
    obtain ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack he ρ hP hρ
    have hve := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfe
    rw [pureifyExpr_eval] at hqe hve
    change exprFitsW w (aEnc ℓ Pt) (.caseSum (pureifyExpr ee hp.1) (pureifyExpr el hp.2.1) (pureifyExpr er hp.2.2)) ρ ∧
      Q ρ (Expr.eval (.caseSum (pureifyExpr ee hp.1) (pureifyExpr el hp.2.1) (pureifyExpr er hp.2.2)) ρ) ∧
      exprWork (rkPureOpW ℓ Pt w) (.caseSum (pureifyExpr ee hp.1) (pureifyExpr el hp.2.1) (pureifyExpr er hp.2.2)) ρ ≤ _
    dsimp only [exprFitsW, Expr.eval, exprWork]; rw [pureifyExpr_eval ee hp.1 ρ]
    cases hx : ee.eval ρ with
    | inl x =>
        rw [hx] at hqe hve; obtain ⟨hfl, hql, hwl⟩ := kindOK_ret_unpack hl (.cons x ρ) ⟨hP, hqe⟩ ⟨hve, hρ⟩
        exact ⟨⟨hfe, hfl⟩, hql, Nat.add_le_add hwe hwl⟩
    | inr y =>
        rw [hx] at hqe hve; obtain ⟨hfr, hqr, hwr⟩ := kindOK_ret_unpack hr (.cons y ρ) ⟨hP, hqe⟩ ⟨hve, hρ⟩
        exact ⟨⟨hfe, hfr⟩, hqr, Nat.add_le_add hwe hwr⟩
  · unfold KEOK; rw [lowerKindE_caseSum_nq S ℓ MP w (hwPos hWin) ee el er (Bool.eq_false_iff.2 hq)]
    exact (he.bind (KindOK.caseSum (e := .var .zero) (Be := 0) (Bbody := Bbody)
      (Qa := fun ρ' x => Qe (envTl ρ') (.inl x)) (Qb := fun ρ' y => Qe (envTl ρ') (.inr y))
      (fun ρ' ⟨_, hqe⟩ _ => ⟨trivial, le_rfl,
        fun _ hx => by rcases ρ' with _ | ⟨_, _⟩; cases hx; exact hqe,
        fun _ hy => by rcases ρ' with _ | ⟨_, _⟩; cases hy; exact hqe⟩)
      (hl.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hinl⟩ hρ'' => by
        rcases ρ'' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
        exact ⟨.cons x ρ, ⟨hP, hinl⟩, ⟨hρ''.1, hρ''.2.2⟩, fun ⦃_⦄ v => by cases v <;> rfl, fun _ h => h⟩))
      (hr.renameM (liftRen (fun ⦃_⦄ v => .succ v)) (fun ρ'' ⟨⟨hP, _⟩, hinr⟩ hρ'' => by
        rcases ρ'' with _ | ⟨y, _ | ⟨_, ρ⟩⟩
        exact ⟨.cons y ρ, ⟨hP, hinr⟩, ⟨hρ''.1, hρ''.2.2⟩, fun ⦃_⦄ v => by cases v <;> rfl, fun _ h => h⟩)))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KCOK.caseSum_pure {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {e : Expr E2EO Γ (.sum a b)}
    {l : Comp E2EO KiIf (a :: Γ) t} {r : Comp E2EO KiIf (b :: Γ) t} (hpe : ExprOps IsPureE2EOp e)
    {Qe : Env Γ → a.denote ⊕ b.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e Qe Be)
    (hl : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) l (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) r (fun ρ' z => Q (envTl ρ') z) Bbody) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.caseSum e l r) Q (Be + Bbody) := by
  unfold KEOK at he; rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hpe] at he
  unfold KCOK; rw [lowerKindC_caseSum_pure S ℓ MP w (hwPos hWin) e l r hpe]
  exact KindOK.caseSum (Qa := fun ρ x => Qe ρ (.inl x)) (Qb := fun ρ y => Qe ρ (.inr y))
    (fun ρ hP hρ => let ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack he ρ hP hρ
      ⟨hfe, hwe, fun _ hx => hx ▸ hqe, fun _ hy => hy ▸ hqe⟩) hl hr

theorem KCOK.iter_pure {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (n : ℕ) {e : Expr E2EO Γ t} {body : Comp E2EO KiIf (t :: Γ) t}
    (hpe : ExprOps IsPureE2EOp e) (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ} (hn : Fits w n)
    (he : KEOK S ℓ w cap MP hWin qc Q_dom P e (fun ρ x => Inv ρ 0 x) Be)
    (hb : ∀ j < n, KCOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      body (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    KCOK S ℓ w cap MP hWin qc Q_dom P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb) := by
  unfold KEOK at he; rw [lowerKindE_pure S ℓ MP w (hwPos hWin) e hpe] at he
  unfold KCOK; rw [lowerKindC_iter_pure S ℓ MP w (hwPos hWin) n e body hpe]
  exact KindOK.iter n (pureifyExpr e hpe) _ Inv hn
    (fun ρ hP hρ => let ⟨hfe, hqe, hwe⟩ := kindOK_ret_unpack he ρ hP hρ; ⟨hfe, hwe, hqe⟩) hb

end CoreCombinators

theorem KEOK.foldrB_pure {S : Setup} {ℓ w cap K M : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    {l : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.list a)}
    {z : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ b}
    {f : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: b :: Γ) b}
    (hpl : ExprOps IsPureE2EOp l) (hpz : ExprOps IsPureE2EOp z) (hpf : ExprOps IsPureE2EOp f)
    (hK : Fits w K) {ElemP : Env Γ → a.denote → Prop} {AccP : Env Γ → ℕ → b.denote → Prop}
    {Bl Bz Bf : ℕ}
    (hl : KEOK S ℓ w cap MP hWin qc Q_dom P l
      (fun ρ xs => min K xs.length ≤ M ∧ ∀ x ∈ xs, ElemP ρ x) Bl)
    (hz : KEOK S ℓ w cap MP hWin qc Q_dom P z (fun ρ acc => AccP ρ 0 acc) Bz)
    (hf : ∀ m < M, KEOK S ℓ w cap MP hWin qc Q_dom
      (fun ρ2 => P (envTl (envTl ρ2)) ∧ ElemP (envTl (envTl ρ2)) (envHd ρ2) ∧
        AccP (envTl (envTl ρ2)) m (envHd (envTl ρ2)))
      f (fun ρ2 acc' => AccP (envTl (envTl ρ2)) (m + 1) acc') Bf) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (.foldrB K l z f)
      (fun ρ acc => ∃ m ≤ M, AccP ρ m acc) (Bl + Bz + M * Bf) := by
  have hp : ExprOps IsPureE2EOp (.foldrB K l z f) := ⟨hpl, hpz, hpf⟩
  unfold KEOK at hl hz hf ⊢
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) l hpl] at hl
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) z hpz] at hz
  have hf' := fun m hm => (lowerKindE_pure S ℓ MP w (hwPos hWin) f hpf) ▸ hf m hm
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (.foldrB K l z f) hp]
  refine kindOK_ret_of_all _ _ _ fun ρ hP hρ => ?_
  have hind : ∀ (z₀ : b.denote), AccP ρ 0 z₀ → ValFitsW w (aEnc ℓ Pt) b z₀ →
      ∀ (xs : List a.denote), xs.length ≤ M →
      (∀ x ∈ xs, ElemP ρ x ∧ ValFitsW w (aEnc ℓ Pt) a x) →
      let step := fun x acc => (pureifyExpr f hpf).eval (.cons x (.cons acc ρ))
      let wrk := fun x acc => exprWork (rkPureOpW ℓ Pt w) (pureifyExpr f hpf) (.cons x (.cons acc ρ))
      AccP ρ xs.length (xs.foldr step z₀) ∧ ValFitsW w (aEnc ℓ Pt) b (xs.foldr step z₀) ∧
      (∀ (j : ℕ) (x : a.denote), xs[j]? = some x →
        exprFitsW w (aEnc ℓ Pt) (pureifyExpr f hpf) (.cons x (.cons ((xs.drop (j + 1)).foldr step z₀) ρ))) ∧
      foldrX step wrk xs z₀ ≤ xs.length * Bf := by
    intro z₀ hzA hzF xs
    induction xs with
    | nil => intro _ _; exact ⟨hzA, hzF, fun _ _ hj => by simp at hj, Nat.zero_le _⟩
    | cons x xs ih =>
        intro hxsM hxs
        have hx0 := hxs x List.mem_cons_self
        have hlt : xs.length < M := by simp only [List.length_cons] at hxsM; omega
        obtain ⟨hAccT, hValT, hFitsT, hWrkT⟩ := ih (Nat.le_of_lt hlt) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        let ρ2 : Env (a :: b :: Γ) := .cons x (.cons (xs.foldr (fun y acc => (pureifyExpr f hpf).eval (.cons y (.cons acc ρ))) z₀) ρ)
        obtain ⟨hfH, hAccH, hwH⟩ := kindOK_ret_unpack (hf' xs.length hlt) ρ2 ⟨hP, hx0.1, hAccT⟩ ⟨hx0.2, hValT, hρ⟩
        refine ⟨hAccH, exprFitsW_val w (aEnc ℓ Pt) _ ρ2 ⟨hx0.2, hValT, hρ⟩ hfH, fun j y hj => ?_, ?_⟩
        · cases j with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; simpa [ρ2, pureifyExpr_eval] using hfH
          | succ j' => simp only [List.getElem?_cons_succ, List.drop_succ_cons] at hj ⊢; exact hFitsT j' y hj
        · dsimp only [rkSiteD] at hwH
          change exprWork (rkPureOpW ℓ Pt w) (pureifyExpr f hpf) ρ2 + foldrX _ _ xs z₀ ≤ _
          simp only [List.length_cons, Nat.succ_mul]; omega
  obtain ⟨hfl, ⟨hlenM, helem⟩, hwl⟩ := kindOK_ret_unpack hl ρ hP hρ
  obtain ⟨hfz, hz0, hwz⟩ := kindOK_ret_unpack hz ρ hP hρ
  have hvl := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfl
  have hvz := exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfz
  rw [pureifyExpr_eval] at hlenM helem
  have hxsM : (((pureifyExpr l hpl).eval ρ).take K).length ≤ M := by rw [pureifyExpr_eval, List.length_take]; exact hlenM
  obtain ⟨hAcc, _, hFits, hWrk⟩ := hind _ hz0 hvz _ hxsM fun x hx =>
    ⟨helem x (by rw [pureifyExpr_eval] at hx; exact List.mem_of_mem_take hx), hvl.2 x (List.mem_of_mem_take hx)⟩
  dsimp only [rkSiteD] at hwl hwz ⊢
  have htr := hWrk.trans (Nat.mul_le_mul_right Bf hxsM)
  refine ⟨⟨hK, hfl, hfz, hFits⟩, ⟨_, hxsM, hAcc⟩, ?_⟩
  change exprWork (rkPureOpW ℓ Pt w) (pureifyExpr l hpl) ρ + exprWork (rkPureOpW ℓ Pt w) (pureifyExpr z hpz) ρ +
    foldrX (fun x acc => (pureifyExpr f hpf).eval (.cons x (.cons acc ρ)))
      (fun x acc => exprWork (rkPureOpW ℓ Pt w) (pureifyExpr f hpf) (.cons x (.cons acc ρ)))
      (((pureifyExpr l hpl).eval ρ).take K) ((pureifyExpr z hpz).eval ρ) ≤ _
  omega

section SampleRules
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  (hWin : RAMWordWindow w) {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
  {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
    ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
  {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}

private theorem KCOK.sample_bv_aux
    (tag : AtomicBaseUnif) {s : Shp ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag))}
    (hsat : ∀ y : ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)).denote,
      Sat (aEnc ℓ Pt) ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)) s y)
    (hcap : Caps w ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)) s) :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (UniformSamplerTag.base tag) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) ((e2eKeyIndTargetIface S ℓ Pt).smp.sTy (.base tag)) s y) 6 := by
  let uE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .unit := .unit
  unfold KCOK; rw [lowerKindC_sample_pure S ℓ MP w (hwPos hWin) (UniformSamplerTag.base tag) uE trivial]
  exact (KindOK.sample (Be := 0) (Bs := 6) _ Q_dom (rkSiteD S ℓ Pt MP w (hwPos hWin) qc)
    (UniformSamplerTag.base tag) (.unit : Expr (atomicPureOps ℓ Pt) Γ .unit)
    (fun _ _ _ => ⟨trivial, le_rfl, le_rfl⟩)
    (fun _ _ _ y _ => ⟨valFitsW_of_sat (aEnc ℓ Pt) w _ s y hcap (hsat y), hsat y⟩)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem KCOK.sample_bv256 :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (UniformSamplerTag.base .bv256) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) BV256 (1, 256) y) 6 :=
  KCOK.sample_bv_aux hWin .bv256 (s := (1, 256))
    (fun (y : BitVec 256) => ⟨le_rfl, by change (BitCodec.encode y).length ≤ 256; rw [encode_bv_length]⟩)
    (lt_of_lt_of_le (by decide : 256 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1))

theorem KCOK.sample_bv512 :
    KCOK S ℓ w cap MP hWin qc Q_dom P
      (Comp.sample (I := e2eKeyIndTargetIface S ℓ Pt) (UniformSamplerTag.base .bv512) .unit)
      (fun _ y => Sat (aEnc ℓ Pt) BV512 (2, 512) y) 6 :=
  KCOK.sample_bv_aux hWin .bv512 (s := (2, 512))
    (fun (y : BitVec 512) => ⟨le_rfl, by change (BitCodec.encode y).length ≤ 512; rw [encode_bv_length]⟩)
    (lt_of_lt_of_le (by decide : 512 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1))

end SampleRules

@[expose, reducible] def atomicPureOpE {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto}
    {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (atomicSig ℓ Pt))} (o : AtomicPureOp)
    (a : Expr (atomicE2EOps ℓ P C K decT encT) Γ (o.dom ℓ Pt)) :
    Expr (atomicE2EOps ℓ P C K decT encT) Γ (o.cod ℓ Pt) :=
  @Expr.op (atomicSig ℓ Pt) (atomicE2EOps ℓ P C K decT encT) Γ (Sum.inl (Sum.inl o)) a

/-! ### Domain-Specific `KEOK` Rules & Static `XQ + 6` Bounds -/

private theorem fits_of_64 {w k : ℕ} (hWin : RAMWordWindow w) (hk : k < 2 ^ 64) : Fits w k :=
  lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (ramWordWindow_ge64 hWin).1)

private theorem fits_opFitsK_const {w ioMax : ℕ} (hWin : RAMWordWindow w)
    (h : 16 * 192 * (ioMax + 1) < 2 ^ 64) : Fits w (opFitsK * w * (ioMax + 1)) :=
  lt_of_le_of_lt (Nat.mul_le_mul_right (ioMax + 1) (Nat.mul_le_mul_left 16 (ramWordWindow_ge64 hWin).2))
    (fits_of_64 hWin h)

private theorem fits_Lbit_of {w Lbit pad : ℕ} (hWin : RAMWordWindow w)
    (hFit : Fits w (16 * w * (Lbit + pad))) : Fits w Lbit := by
  have := (ramWordWindow_ge64 hWin).1
  exact lt_of_le_of_lt (by have := Nat.mul_le_mul_right (Lbit + pad) (show 1 ≤ 16 * w by omega); omega) hFit

private theorem fits_bv {w n : ℕ} (hWin : RAMWordWindow w) (hn : n < 2 ^ 64) (v : BitVec n) :
    (BitCodec.encode v).length < 2 ^ w := by rw [encode_bv_length]; exact fits_of_64 hWin hn

private theorem KEOK.atomicPureOp_of {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop} (o : AtomicPureOp)
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (o.dom ℓ Pt)}
    (hpa : ExprOps IsPureE2EOp a)
    {Qa : Env Γ → (o.dom ℓ Pt).denote → Prop} {Q : Env Γ → (o.cod ℓ Pt).denote → Prop}
    {Ba B ioMax : ℕ} (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a Qa Ba)
    (hstep : ∀ ρ x, P ρ → Qa ρ x →
      ValFitsW w (aEnc ℓ Pt) (o.cod ℓ Pt) (o.eval ℓ Pt x) ∧
      (atomicPureOps ℓ Pt).ioW o x ≤ ioMax ∧ Q ρ (o.eval ℓ Pt x))
    (hFit : Fits w (opFitsK * w * (ioMax + 1)))
    (hsz : ∀ x, compSz ℓ Pt w o x = (atomicPureOps ℓ Pt).ioW o x)
    (hB : Ba + 1600 * o.cost ℓ + 1600 * ioMax ≤ B) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE o a) Q B := by
  have hop : pureifyExpr (atomicPureOpE o a) ⟨trivial, hpa⟩ =
      Expr.op (O := atomicPureOps ℓ Pt) o (pureifyExpr a hpa) := rfl
  unfold KEOK at ha ⊢
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) a hpa] at ha
  rw [lowerKindE_pure S ℓ MP w (hwPos hWin) (atomicPureOpE o a) ⟨trivial, hpa⟩, hop]
  refine kindOK_ret_of_all _ _ _ fun ρ hP hρ => ?_
  obtain ⟨hfa, hqa, hwa⟩ := kindOK_ret_unpack ha ρ hP hρ
  rw [pureifyExpr_eval] at hqa
  obtain ⟨hv, hio, hq⟩ := hstep ρ (a.eval ρ) hP hqa
  have hrk := rkPureOpW_le_1600 ℓ Pt w o (a.eval ρ); rw [hsz] at hrk
  have hcost : (atomicPureOps ℓ Pt).cost o = o.cost ℓ := rfl; rw [hcost] at hrk
  dsimp only [rkSiteD] at hwa ⊢; dsimp only [exprFitsW, Expr.eval, exprWork]
  rw [pureifyExpr_eval a hpa ρ]
  exact ⟨⟨hfa, hv, lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio 1)) hFit⟩,
    hq, by have := Nat.mul_le_mul_left 1600 hio; omega⟩

theorem KEOK.ghostStateSplit {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (hep144 : epMax ≤ 2 ^ 144) (hepFit : Fits w epMax)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ GhostStT}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ g => GhostSnapWFW epMax g) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .ghostStateSplit a)
      (fun _ y => Sat (aEnc ℓ Pt) ghostPartsT (ghostSnapPartsShpW epMax) y) (Ba + 6800000000) := by
  obtain ⟨hw64, hw192⟩ := ramWordWindow_ge64 hWin
  exact KEOK.atomicPureOp_of .ghostStateSplit hpa (ioMax := 2 ^ 22) ha
    (fun _ _ _ hga => ⟨ghostSnapWFW_valFitsW_parts (ℓ := ℓ) (Pt := Pt) hw64 hepFit hga,
      (ghostSnapWFW_ioW_split (ℓ := ℓ) (Pt := Pt) hw64 hw192 hep144 hga).1, ghostSnapWFW_sat_parts hga⟩)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by change Ba + 1600 * 16 + 1600 * 2 ^ 22 ≤ _; omega)

private theorem foldr_max_le {α : Type} (f : α → ℕ) (B : ℕ) :
    ∀ (xs : List α) {z : ℕ}, z ≤ B → (∀ x ∈ xs, f x ≤ B) →
      xs.foldr (fun x acc => max acc (f x)) z ≤ B
  | [], _, hz, _ => hz
  | x :: xs, _, hz, hx =>
      Nat.max_le.2 ⟨foldr_max_le f B xs hz (fun y hy => hx y (List.mem_cons_of_mem _ hy)), hx x List.mem_cons_self⟩

private theorem bits_le_145_of_le_144 {n : ℕ} (hn : n ≤ 2 ^ 144) : bits n ≤ 145 := by
  unfold bits; rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have := Nat.log_lt_of_lt_pow (b := 2) hpos.ne' (lt_of_le_of_lt hn (by norm_num : 2 ^ 144 < 2 ^ 145)); omega

theorem ghostSnapWFW_sat_ghostSt {ℓ epMax : ℕ} {Pt : Type} [BitCodec Pt]
    (hep144 : epMax ≤ 2 ^ 144) {g : GhostState Bytes} (hg : GhostSnapWFW epMax g) :
    Sat (aEnc ℓ Pt) GhostStT (2 ^ 20, 2 ^ 25) g := by
  obtain ⟨_, hpqBytes⟩ := ghostSnapWFW_pq_enc_len_le (ℓ := ℓ) (Pt := Pt) hg
  have hrc : g.session.receiverChains.foldr (fun rc acc => max acc (rc.messageKeys.foldr
      (fun mk m => max m ((mk.seed.length + 31) / 32)) rc.messageKeys.length))
      g.session.receiverChains.length ≤ 2 ^ 20 :=
    foldr_max_le _ (2 ^ 20) _ (by have := hg.1.1; omega) fun rc hrc =>
      foldr_max_le _ (2 ^ 20) _ (by have := (hg.1.2 rc hrc).1; omega) fun mk hmk => by
        have := (hg.1.2 rc hrc).2 mk hmk; omega
  have hce : g.chainEpochs.foldr (fun e acc => max acc (bits e)) g.chainEpochs.length ≤ 2 ^ 20 :=
    foldr_max_le _ (2 ^ 20) _ (by have := hg.2.2.2.1; omega) fun e he => by
      have := bits_le_145_of_le_144 ((hg.2.2.1 e he).trans hep144); omega
  have hep := bits_le_145_of_le_144 (hg.2.1.trans hep144)
  refine ⟨?_, hg.2.2.2.2⟩
  show ghostStBlocks g ≤ 2 ^ 20; unfold ghostStBlocks
  exact Nat.max_le.2 ⟨by norm_num, Nat.max_le.2 ⟨by omega, Nat.max_le.2 ⟨hrc, Nat.max_le.2 ⟨hce, by omega⟩⟩⟩⟩

theorem KEOK.ghostStateJoin {S : Setup} {ℓ w cap epMax : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w)
    {qc : QueryCode (compKindIface S ℓ Pt MP w (hwPos hWin))}
    {Q_dom : ∀ g : (compKindIface S ℓ Pt MP w (hwPos hWin)).Tag,
      ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom g).denote → Prop}
    (hep144 : epMax ≤ 2 ^ 144) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ ghostPartsT}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ p => Sat (aEnc ℓ Pt) ghostPartsT (ghostJoinPartsShpW epMax) p) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .ghostStateJoin a)
      (fun _ g => GhostSnapWFW epMax g ∧ Sat (aEnc ℓ Pt) GhostStT (2 ^ 20, 2 ^ 25) g)
      (Ba + 1700000000) := by
  obtain ⟨hw64, hw192⟩ := ramWordWindow_ge64 hWin
  exact KEOK.atomicPureOp_of .ghostStateJoin hpa (ioMax := 2 ^ 20) ha
    (fun _ _ _ hpa0 =>
      let ⟨hgWF, hvFit, hioLe, _⟩ := ghostJoinEval_wfW_and_fits (ℓ := ℓ) (Pt := Pt) hw64 hw192 hep144 hpa0
      ⟨hvFit, hioLe, hgWF, ghostSnapWFW_sat_ghostSt hep144 hgWF⟩)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by change Ba + 1600 * 16 + 1600 * 2 ^ 20 ≤ _; omega)

section LayIoHelpers
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

private theorem ty_io_list_cons {S₀ : Sig} {t : Ty S₀} (x : t.denote) (xs : List t.denote) :
    (Ty.list t).io (x :: xs) = t.io x + (Ty.list t).io xs := by
  simp only [Ty.io, List.map_cons, List.sum_cons]; omega

private theorem layEnc_sLay_list_nil {t : Ty (atomicSig ℓ Pt)} (htL : (Ty.list t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) htL) []).length = 1 := by simp [sLay, layEnc, layEncList]

private theorem layEnc_sLay_opt_none {t : Ty (atomicSig ℓ Pt)} (htO : (Ty.opt t).NoTbl) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) htO) none).length = 1 := by simp [sLay, layEnc]

private theorem layEnc_sLay_base {b : (atomicSig ℓ Pt).Base} (h : (Ty.base b).NoTbl)
    (v : (atomicSig ℓ Pt).den b) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.base b) h) v).length = (aEnc ℓ Pt b v).length := by simp [sLay, layEnc]

private theorem layEnc_sLay_list_cons {t : Ty (atomicSig ℓ Pt)} (htL : (Ty.list t).NoTbl) (ht : t.NoTbl)
    (x : t.denote) (xs : List t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) htL) (x :: xs)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) x).length +
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list t) htL) xs).length := by
  have hprf : htL = ht := Subsingleton.elim _ _; subst hprf
  simp only [sLay, layEnc, layEncList, List.length_cons, List.length_append]; omega

private theorem layEnc_sLay_opt_some {t : Ty (atomicSig ℓ Pt)} (htO : (Ty.opt t).NoTbl) (ht : t.NoTbl)
    (a : t.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt t) htO) (some a)).length =
      1 + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length := by
  have hprf : htO = ht := Subsingleton.elim _ _; subst hprf
  simp only [sLay, layEnc, List.length_cons]; omega

private theorem layEnc_sLay_prod {t u : Ty (atomicSig ℓ Pt)} (hp : (Ty.prod t u).NoTbl)
    (ht : t.NoTbl) (hu : u.NoTbl) (a : t.denote) (b : u.denote) :
    (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.prod t u) hp) (a, b)).length =
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt t ht) a).length + (layEnc (aEnc ℓ Pt) (sLay ℓ Pt u hu) b).length := by
  simp only [sLay, layEnc, List.length_append]

private theorem bytes_io_le_aEnc (m : ℕ+) (bs : Bytes) :
    AtomicSort.io ℓ Pt (.bytes m) bs ≤ (aEnc ℓ Pt (.bytes m) bs).length := by
  dsimp only [AtomicSort.io]; rw [aEnc_bytes_length]; omega

private theorem bytes_io_le_of_aEnc_le {Lbit : ℕ} {bs : Bytes} (h : (aEnc ℓ Pt (.bytes 32) bs).length ≤ Lbit) :
    AtomicSort.io ℓ Pt (.bytes 32) bs ≤ Lbit / 288 + 2 := by
  have := aEnc_bytes_length ℓ Pt 32 bs; dsimp only [AtomicSort.io]; omega

private theorem bytes_sub_bounds {w Lbit : ℕ} (hLfit : Fits w Lbit) {c ys : Bytes}
    (hcL : (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) (hys : ys.length ≤ c.length) :
    (aEnc ℓ Pt (.bytes 32) ys).length ≤ Lbit ∧ (aEnc ℓ Pt (.bytes 32) ys).length < 2 ^ w ∧
      AtomicSort.io ℓ Pt (.bytes 32) ys ≤ Lbit / 288 + 2 := by
  have := aEnc_bytes_length ℓ Pt 32 c; have := aEnc_bytes_length ℓ Pt 32 ys
  have hyL : (aEnc ℓ Pt (.bytes 32) ys).length ≤ Lbit := by omega
  exact ⟨hyL, lt_of_le_of_lt hyL hLfit, bytes_io_le_of_aEnc_le hyL⟩

private theorem b32_sat_of_len {Lbit : ℕ} {c : Bytes} (h : (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) :
    Sat (aEnc ℓ Pt) (B 32) (Lbit / 288 + 1, Lbit) c :=
  ⟨by have := aEnc_bytes_length ℓ Pt 32 c; show (c.length + 31) / 32 ≤ Lbit / 288 + 1; omega, h⟩

omit [BitCodec Pt] in
private theorem spqrParams_opt_io_le (p? : Option (spqrParamsT (ℓ := ℓ) (Pt := Pt)).denote) :
    (Ty.opt (spqrParamsT (ℓ := ℓ) (Pt := Pt))).io p? ≤ 4 := by
  cases p? <;> [change 1 ≤ 4; change 1 + (1 + 1 + 1) ≤ 4] <;> omega

private theorem spqrPrevEntries_io_le_layEnc :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es ≤
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) es).length
  | [] => by rw [layEnc_sLay_list_nil]; exact le_rfl
  | (u, k) :: rest => by
      have ih := spqrPrevEntries_io_le_layEnc rest
      have hu : (aEnc ℓ Pt .u32 u).length = 32 := encode_bv_length _
      have hk : (aEnc ℓ Pt .bv256 k).length = 256 := encode_bv_length _
      rw [ty_io_list_cons, layEnc_sLay_list_cons _ (adm_noTbl _ rfl),
        layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl), layEnc_sLay_base, layEnc_sLay_base]
      change 3 + _ ≤ 1 + ((aEnc ℓ Pt .u32 u).length + (aEnc ℓ Pt .bv256 k).length) + _; omega

private theorem spqrDirOpt_io_le_layEnc (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote) :
    (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io d? ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) d?).length := by
  rcases d? with _ | ⟨ctr, next, es, tail⟩
  · rw [layEnc_sLay_opt_none]; exact le_rfl
  · have hc : (aEnc ℓ Pt .u32 ctr).length = 32 := encode_bv_length _
    have hn := bytes_io_le_aEnc (ℓ := ℓ) (Pt := Pt) 32 next
    have he := spqrPrevEntries_io_le_layEnc (ℓ := ℓ) (Pt := Pt) es
    have ht := bytes_io_le_aEnc (ℓ := ℓ) (Pt := Pt) 35 tail
    rw [layEnc_sLay_opt_some _ (adm_noTbl _ rfl),
      layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl),
      layEnc_sLay_base, layEnc_sLay_base, layEnc_sLay_base]
    change 1 + (1 + 1 + (1 + AtomicSort.io ℓ Pt (.bytes 32) next +
        (1 + (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es + AtomicSort.io ℓ Pt (.bytes 35) tail))) ≤
      1 + ((aEnc ℓ Pt .u32 ctr).length + ((aEnc ℓ Pt (.bytes 32) next).length +
        ((layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) es).length +
          (aEnc ℓ Pt (.bytes 35) tail).length)))
    omega

private theorem spqrLinks_io_le_layEnc :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks ≤
        (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))) (adm_noTbl _ rfl)) lks).length
  | [] => by rw [layEnc_sLay_list_nil]; exact le_rfl
  | (s?, r?) :: rest => by
      have hs := spqrDirOpt_io_le_layEnc (ℓ := ℓ) (Pt := Pt) s?
      have hr := spqrDirOpt_io_le_layEnc (ℓ := ℓ) (Pt := Pt) r?
      have ih := spqrLinks_io_le_layEnc rest
      rw [ty_io_list_cons, layEnc_sLay_list_cons _ (adm_noTbl _ rfl),
        layEnc_sLay_prod _ (adm_noTbl _ rfl) (adm_noTbl _ rfl)]
      change (1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s? + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r?) + _ ≤ _
      omega

theorem spqrChainT_io_le_layEnc (ch : (spqrChainT (ℓ := ℓ) (Pt := Pt)).denote) :
    (spqrChainT (ℓ := ℓ) (Pt := Pt)).io ch ≤
      (layEnc (aEnc ℓ Pt) (sLay ℓ Pt (spqrChainT (ℓ := ℓ) (Pt := Pt)) (adm_noTbl _ rfl)) ch).length + 20 := by
  rcases ch with ⟨dir, curEp, lks, nextRoot, sendEp, params?⟩
  have hl := spqrLinks_io_le_layEnc (ℓ := ℓ) (Pt := Pt) lks
  have hr := bytes_io_le_aEnc (ℓ := ℓ) (Pt := Pt) 32 nextRoot
  have hd : (aEnc ℓ Pt .u32 dir).length = 32 := encode_bv_length _
  have hc : (aEnc ℓ Pt .u64 curEp).length = 64 := encode_bv_length _
  have hs : (aEnc ℓ Pt .u64 sendEp).length = 64 := encode_bv_length _
  have hp := spqrParams_opt_io_le (ℓ := ℓ) (Pt := Pt) params?
  have h1 : AtomicSort.io ℓ Pt .u32 dir = 1 := rfl
  have h2 : AtomicSort.io ℓ Pt .u64 curEp = 1 := rfl
  have h3 : AtomicSort.io ℓ Pt .u64 sendEp = 1 := rfl
  simp only [spqrChainT, U32, U64, B, Ty.io, sLay, layEnc, List.length_append] at hl hp ⊢
  rw [h1, h2, h3]; omega

end LayIoHelpers

private theorem xq17_static_op_of {S : Setup} {ℓ w Kmax capMax rawMax qMax B : ℕ} {Pt : Type}
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hk : layK (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))) ≤ Kmax)
    (hcap : e2eOpGuardCap ℓ o ≤ capMax) (hraw : e2eOpRawExt ℓ o 0 ≤ rawMax)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨o, ho⟩)) x)).length ≤ qMax)
    (hB : 321 * qMax + 2 * rawMax + (Kmax + 1) * (capMax + 1) + 10 * 192 + 5506 ≤ B) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ B := by
  have hw192 : w ≤ 192 := (ramWordWindow_ge64 hWin).2
  rw [xq17_op_eq S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) ⟨o, ho⟩ x]
  have h1 := compKindQueryCode_XQ_static_le S ℓ w (2 ^ 20) Pt MP (hwPos hWin) (hwFour hWin) o ho hdynF hpowF x
  dsimp only at h1
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcap 1)
  change (compKindQueryCode S ℓ Pt MP w (hwPos hWin) (hwFour hWin) (2 ^ 20)).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
    321 * (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      _ + _ + 10 * w + 5500 at h1
  omega

theorem xq17_spqrChainAddEpoch_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP (.inr (.inr (.inr (.inl .spqrChainAddEpoch))))).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrChainAddEpoch))), ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrChainAddEpoch))), ho⟩)) x)).length ≤ 6100000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ
      (.inl (.inl ⟨.inr (.inr (.inr (.inl .spqrChainAddEpoch))), ho⟩)) x + 6 ≤ 62500000000 :=
  xq17_static_op_of (Kmax := 10000) (capMax := 6000000) (rawMax := 2 ^ 23) MP hWin _ ho rfl rfl
    (e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) _ ho) le_rfl le_rfl x hqlen (by decide)

theorem xq17_medium_static_op_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hcap20 : e2eOpGuardCap ℓ o ≤ 2 ^ 20) (hraw20 : e2eOpRawExt ℓ o 0 ≤ 2 ^ 20)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ 6200000) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 12500000000 :=
  xq17_static_op_of MP hWin o ho hdynF hpowF
    (e2eOpCod_layK_le MP (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho) hcap20 hraw20 x hqlen (by decide)

theorem xq17_tiny_static_op_le (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (hdynF : isDynAnsE2EOp o = false) (hpowF : isPow8E2EOp o = false)
    (hk50 : layK (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP
      (e2eKeyIndTargetIfaceR S ℓ Pt w (hwPos hWin)) o ho))) ≤ 50)
    (hcap : e2eOpGuardCap ℓ o ≤ 1024) (hraw : e2eOpRawExt ℓ o 0 ≤ 4096)
    (x : ((compKindIface S ℓ Pt MP w (hwPos hWin)).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (hqlen : (BitCodec.encode ((compKindBij S ℓ Pt MP w (hwPos hWin)).toQ (.inl (.inl ⟨o, ho⟩)) x)).length ≤ 1024) :
    (compKindQueryCode17 S ℓ Pt MP w (hwPos hWin) (hwFour hWin)).XQ (.inl (.inl ⟨o, ho⟩)) x + 6 ≤ 450000 :=
  xq17_static_op_of MP hWin o ho hdynF hpowF hk50 hcap hraw x hqlen (by decide)

theorem caps_spqrStatePartsConstShp {ℓ w : ℕ} {Pt : Type} (hw64 : 64 ≤ w) :
    Caps w (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp := by
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)
  dsimp only [spqrStatePartsT, spqrVnT, spqrChainT, spqrEpochLinkT, spqrDirT, spqrPrevEntryT,
    spqrParamsT, U32, U64, BV256, B, spqrStatePartsConstShp, Caps]
  repeat first | exact hf _ (by decide) | constructor

section SpqrIoOfSat
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

omit [BitCodec Pt] in
private theorem prevEntries_io_le_of_sat :
    ∀ es : List (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt)).denote,
      (Ty.list (spqrPrevEntryT (ℓ := ℓ) (Pt := Pt))).io es = 1 + 3 * es.length
  | [] => rfl
  | (u, k) :: rest => by
      have ih := prevEntries_io_le_of_sat rest; rw [ty_io_list_cons]
      change 3 + _ = _; simp only [List.length_cons]; omega

private theorem spqrDirOpt_io_le_of_sat (d? : Option (spqrDirT (ℓ := ℓ) (Pt := Pt)).denote)
    (hs : Sat (aEnc ℓ Pt) (.opt (spqrDirT (ℓ := ℓ) (Pt := Pt)))
      ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))) d?) :
    (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io d? ≤ 8820 := by
  rcases d? with _ | ⟨ctr, next, es, tail⟩
  · change 1 ≤ 8820; omega
  · have hn : (next.length + 31) / 32 ≤ 2 := hs.2.1.1
    have he : es.length ≤ 2201 := hs.2.2.1.1
    have ht : (tail.length + 34) / 35 ≤ 1 := hs.2.2.2.1
    have hpe := prevEntries_io_le_of_sat (ℓ := ℓ) (Pt := Pt) es
    have hu : AtomicSort.io ℓ Pt .u32 ctr = 1 := rfl
    have hnb : AtomicSort.io ℓ Pt (.bytes 32) next = (next.length + 31) / 32 + 1 := rfl
    have htb : AtomicSort.io ℓ Pt (.bytes 35) tail = (tail.length + 31) / 32 + 1 := rfl
    dsimp only [spqrDirT, U32, B, Ty.io] at hpe ⊢; rw [hu, hnb, htb]; omega

private theorem spqrLinks_io_le_of_sat :
    ∀ lks : List (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt)).denote,
      (∀ lk ∈ lks, Sat (aEnc ℓ Pt) (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))
        (((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316)))),
         ((1, 32), ((2, 577), ((2201, ((1, 32), (1, 256))), (1, 316))))) lk) →
      (Ty.list (spqrEpochLinkT (ℓ := ℓ) (Pt := Pt))).io lks ≤ 1 + 17642 * lks.length
  | [], _ => le_rfl
  | (s?, r?) :: rest, h => by
      have h0 := h (s?, r?) List.mem_cons_self
      have hs := spqrDirOpt_io_le_of_sat (ℓ := ℓ) (Pt := Pt) s? h0.1
      have hr := spqrDirOpt_io_le_of_sat (ℓ := ℓ) (Pt := Pt) r? h0.2
      have ih := spqrLinks_io_le_of_sat rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
      rw [ty_io_list_cons]
      change (1 + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io s? + (Ty.opt (spqrDirT (ℓ := ℓ) (Pt := Pt))).io r?) + _ ≤ _
      simp only [List.length_cons]; omega

private theorem spqrStateParts_io_le_of_constShp
    (y : Option (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).denote)
    (hy : Sat (aEnc ℓ Pt) (.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))) spqrStatePartsConstShp y) :
    (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io y ≤ 80000 := by
  rcases y with _ | ⟨v1?, vn?, ch?⟩
  · change 1 ≤ 80000; omega
  · have hv1 : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io v1? ≤ 2002 := by
      cases v1? with
      | none => change 1 ≤ 2002; omega
      | some v1 => have : (v1.length + 31) / 32 ≤ 2000 := hy.1.1; dsimp only [B, Ty.io, AtomicSort.io]; omega
    have hvn : (Ty.opt (spqrVnT (ℓ := ℓ) (Pt := Pt))).io vn? ≤ 20 := by
      rcases vn? with _ | ⟨ak, u1, u2, pr?⟩
      · change 1 ≤ 20; omega
      · have : (ak.length + 31) / 32 ≤ 2 := hy.2.1.1.1
        have := spqrParams_opt_io_le (ℓ := ℓ) (Pt := Pt) pr?
        have hb : AtomicSort.io ℓ Pt (.bytes 32) ak = (ak.length + 31) / 32 + 1 := rfl
        have h1 : AtomicSort.io ℓ Pt .u32 u1 = 1 := rfl
        have h2 : AtomicSort.io ℓ Pt .u32 u2 = 1 := rfl
        dsimp only [spqrVnT, U32, B, Ty.io]; rw [hb, h1, h2]; omega
    have hch : (Ty.opt (spqrChainT (ℓ := ℓ) (Pt := Pt))).io ch? ≤ 71000 := by
      rcases ch? with _ | ⟨d0, e0, lks, nr, se0, pr?⟩
      · change 1 ≤ 71000; omega
      · have hlL : lks.length ≤ 4 := hy.2.2.2.2.1.1
        have hlIo := spqrLinks_io_le_of_sat (ℓ := ℓ) (Pt := Pt) lks hy.2.2.2.2.1.2
        have : (nr.length + 31) / 32 ≤ 2 := hy.2.2.2.2.2.1.1
        have := spqrParams_opt_io_le (ℓ := ℓ) (Pt := Pt) pr?
        have hb : AtomicSort.io ℓ Pt (.bytes 32) nr = (nr.length + 31) / 32 + 1 := rfl
        have h1 : AtomicSort.io ℓ Pt .u32 d0 = 1 := rfl
        have h2 : AtomicSort.io ℓ Pt .u64 e0 = 1 := rfl
        have h3 : AtomicSort.io ℓ Pt .u64 se0 = 1 := rfl
        dsimp only [spqrChainT, U32, U64, B, Ty.io] at hlIo ⊢; rw [hb, h1, h2, h3]; omega
    dsimp only [spqrStatePartsT, Ty.io]; omega

end SpqrIoOfSat

section DomainPureRules
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  (hWin : RAMWordWindow w)

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => compKindIface S ℓ Pt MP w (hwPos hWin)

theorem KEOK.spqrStateSplit
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {qc : QueryCode KI} {Q_dom : ∀ g : (KI).Tag, ((KI).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr E2EO Γ (B 32)} (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ bs => bs.length ≤ 2 ^ 22) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .spqrStateSplit a)
      (fun _ y => Sat (aEnc ℓ Pt) (.opt spqrStatePartsT) spqrStatePartsConstShp y ∧
        (Ty.opt (spqrStatePartsT (ℓ := ℓ) (Pt := Pt))).io y ≤ 80000) (Ba + 400000000) := by
  refine KEOK.atomicPureOp_of .spqrStateSplit hpa (ioMax := 212000) ha (fun _ bs _ hbs => ?_)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by change Ba + 1600 * 11200 + 1600 * 212000 ≤ _; omega)
  have hbsSat : Sat (aEnc ℓ Pt) (B 32) (2 ^ 17, 9 * 2 ^ 22 + 1) bs :=
    ⟨by show (bs.length + 31) / 32 ≤ 2 ^ 17; omega,
     by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ 9 * 2 ^ 22 + 1; rw [aEnc_bytes_length]; omega⟩
  have hy := (outerPureHooks_sound ℓ Pt hPt .spqrStateSplit (2 ^ 17, 9 * 2 ^ 22 + 1) bs hbsSat).1
  have hioY := spqrStateParts_io_le_of_constShp (spqrSplitEval bs) hy
  have hdomIo : (B (ℓ := ℓ) (Pt := Pt) 32).io bs ≤ 131073 := by show (bs.length + 31) / 32 + 1 ≤ 131073; omega
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt spqrStatePartsT) spqrStatePartsConstShp _
      (caps_spqrStatePartsConstShp (ramWordWindow_ge64 hWin).1) hy,
    by change (B 32).io bs + (Ty.opt spqrStatePartsT).io (spqrSplitEval bs) ≤ 212000; omega, hy, hioY⟩

theorem KEOK.spqrStateJoin
    {qc : QueryCode KI} {Q_dom : ∀ g : (KI).Tag, ((KI).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr E2EO Γ spqrStatePartsT} (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ p => (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io p ≤ 6300000) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .spqrStateJoin a)
      (fun _ bs => Sat (aEnc ℓ Pt) (B 32) (11000, 9 * 352000 + 1) bs ∧ bs.length ≤ 352000)
      (Ba + 10200000000) := by
  refine KEOK.atomicPureOp_of .spqrStateJoin hpa (ioMax := 6311001) ha (fun _ p _ hpio => ?_)
    (fits_opFitsK_const hWin (by decide)) (fun _ => rfl)
    (by change Ba + 1600 * 11200 + 1600 * 6311001 ≤ _; omega)
  have hlen : (spqrJoinEval p).length ≤ 352000 := List.length_take_le (32 * 11000) _
  have hs2 : (aEnc ℓ Pt (.bytes 32) (spqrJoinEval p)).length ≤ 9 * 352000 + 1 := by
    rw [aEnc_bytes_length]; omega
  have hcio : (B (ℓ := ℓ) (Pt := Pt) 32).io (spqrJoinEval p) ≤ 11001 := by
    show ((spqrJoinEval p).length + 31) / 32 + 1 ≤ 11001; omega
  exact ⟨lt_of_le_of_lt hs2 (fits_of_64 hWin (by decide)),
    by change (spqrStatePartsT (ℓ := ℓ) (Pt := Pt)).io p + (B 32).io (spqrJoinEval p) ≤ 6311001; omega,
    ⟨by show ((spqrJoinEval p).length + 31) / 32 ≤ 11000; omega, hs2⟩, hlen⟩

end DomainPureRules

section LbitPureRules
variable {S : Setup} {ℓ w cap Lbit : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  (hWin : RAMWordWindow w)

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => compKindIface S ℓ Pt MP w (hwPos hWin)

theorem KEOK.signalMsgParse (hFit : Fits w (16 * w * (Lbit + 32)))
    {qc : QueryCode KI} {Q_dom : ∀ g : (KI).Tag, ((KI).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr E2EO Γ (B 32)} (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .signalMsgParse a)
      (fun _ y => ∀ p, y = some p →
        Sat (aEnc ℓ Pt) PK (2, 256) p.1.2.1 ∧ (aEnc ℓ Pt (.bytes 32) p.2.1).length ≤ Lbit ∧
        (aEnc ℓ Pt (.bytes 32) p.2.2.1).length ≤ Lbit ∧
        (∀ ad, p.2.2.2 = some ad → (aEnc ℓ Pt (.bytes 32) ad).length ≤ Lbit))
      (Ba + 23 * Lbit + 64 * ℓ + 100000) := by
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .signalMsgParse hpa (ioMax := 4 * (Lbit / 288) + 22) ha
    (fun _ c _ hcL => ?_) (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit)
    (fun _ => rfl) (by change Ba + 1600 * (ℓ / 32 + 18) + _ ≤ _; omega)
  have hcio := (bytes_sub_bounds hLfit hcL (le_refl _)).2.2
  have hsub := fun (ys : Bytes) (hys : ys.length ≤ c.length) => bytes_sub_bounds hLfit hcL hys
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [AtomicPureOp.eval]; split
    · rename_i m _
      refine ⟨⟨fits_bv hWin (by decide) _, ⟨by change (BitCodec.encode _).length < 2 ^ w; rw [pk_len]; exact fits_of_64 hWin (by decide),
          ⟨fits_bv hWin (by decide) _, fits_bv hWin (by decide) _⟩⟩⟩,
        ⟨(hsub _ (List.length_take_le _ _)).2.1, ⟨(hsub _ (List.length_take_le _ _)).2.1, ?_⟩⟩⟩
      cases m.addresses with | none => exact trivial | some _ => exact (hsub _ (List.length_take_le _ _)).2.1
    · exact trivial
  · have hcodIo : (Ty.opt (signalParsedT (ℓ := ℓ) (Pt := Pt))).io
        (AtomicPureOp.eval ℓ Pt .signalMsgParse c) ≤ 3 * (Lbit / 288) + 20 := by
      dsimp only [AtomicPureOp.eval]; split
      · rename_i m _
        have h1 := (hsub _ (List.length_take_le _ m.ciphertext)).2.2
        have h2 := (hsub _ (List.length_take_le _ m.pqRatchet)).2.2
        have h3 : (Ty.opt (Ty.base (S := atomicSig ℓ Pt) (.bytes 32))).io (m.addresses.map (·.take c.length)) ≤
            Lbit / 288 + 3 := by
          cases m.addresses with
          | none => change 1 ≤ Lbit / 288 + 3; omega
          | some ad => have := (hsub _ (List.length_take_le _ ad)).2.2; dsimp only [Option.map, Ty.io]; omega
        have hu8 : AtomicSort.io ℓ Pt .u8 m.messageVersion = 1 := rfl
        have hpk : AtomicSort.io ℓ Pt .pk m.senderRatchetKey = 2 := rfl
        have hc1 : AtomicSort.io ℓ Pt .u32 m.counter = 1 := rfl
        have hc2 : AtomicSort.io ℓ Pt .u32 m.previousCounter = 1 := rfl
        dsimp only [signalParsedT, signalHdrT, U8, U32, PK, B, Ty.io]; rw [hu8, hpk, hc1, hc2]; omega
      · change 1 ≤ 3 * (Lbit / 288) + 20; omega
    change AtomicSort.io ℓ Pt (.bytes 32) c +
      (Ty.opt signalParsedT).io (AtomicPureOp.eval ℓ Pt .signalMsgParse c) ≤ _; omega
  · intro p hp; dsimp only [AtomicPureOp.eval] at hp; split at hp
    · rename_i m _; injection hp with hp'; subst hp'
      refine ⟨⟨le_rfl, by change (BitCodec.encode _).length ≤ 256; rw [pk_len]⟩,
        (hsub _ (List.length_take_le _ _)).1, (hsub _ (List.length_take_le _ _)).1, fun ad had => ?_⟩
      dsimp only at had
      cases hm_ad : m.addresses <;> rw [hm_ad] at had
      · cases had
      · injection had with had'; subst had'; exact (hsub _ (List.length_take_le _ _)).1
    · cases hp

theorem KEOK.spqrParsePreamble (hFit : Fits w (16 * w * (Lbit + 32)))
    {qc : QueryCode KI} {Q_dom : ∀ g : (KI).Tag, ((KI).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr E2EO Γ (B 32)} (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ b => (aEnc ℓ Pt (.bytes 32) b).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .spqrParsePreamble a)
      (fun _ y => ∀ p, y = some p → (aEnc ℓ Pt (.bytes 32) p.2.2.2).length ≤ Lbit)
      (Ba + 12 * Lbit + 50000) := by
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .spqrParsePreamble hpa (ioMax := 2 * (Lbit / 288) + 12) ha
    (fun _ b _ hbL => ?_) (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit)
    (fun _ => rfl) (by change Ba + 1600 * 4 + _ ≤ _; omega)
  have hbio := (bytes_sub_bounds hLfit hbL (le_refl _)).2.2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [AtomicPureOp.eval]; split
    · exact ⟨fits_bv hWin (by decide) _, fits_bv hWin (by decide) _, fits_bv hWin (by decide) _,
        (bytes_sub_bounds hLfit hbL (List.length_take_le _ _)).2.1⟩
    · exact trivial
  · have hcodIo : (Ty.opt (.prod U8 (.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 32))))).io
        (AtomicPureOp.eval ℓ Pt .spqrParsePreamble b) ≤ Lbit / 288 + 10 := by
      dsimp only [AtomicPureOp.eval]; split
      · rename_i pr _
        have h1 := (bytes_sub_bounds hLfit hbL (List.length_take_le _ pr.remaining)).2.2
        have hv : AtomicSort.io ℓ Pt .u8 pr.version = 1 := rfl
        have he : AtomicSort.io ℓ Pt .u64 pr.epoch = 1 := rfl
        have hi : AtomicSort.io ℓ Pt .u32 pr.index = 1 := rfl
        dsimp only [U8, U64, U32, B, Ty.io]; rw [hv, he, hi]; omega
      · change 1 ≤ Lbit / 288 + 10; omega
    change AtomicSort.io ℓ Pt (.bytes 32) b +
      (Ty.opt (.prod U8 (.prod U64 (.prod U32 (B (ℓ := ℓ) (Pt := Pt) 32))))).io
        (AtomicPureOp.eval ℓ Pt .spqrParsePreamble b) ≤ _; omega
  · intro p hp; dsimp only [AtomicPureOp.eval] at hp; split at hp
    · injection hp with hp'; subst hp'; exact (bytes_sub_bounds hLfit hbL (List.length_take_le _ _)).1
    · cases hp

end LbitPureRules

private theorem caps_hdrConstShp {ℓ w : ℕ} {Pt : Type} (hw64 : 64 ≤ w) :
    Caps w (hdrT (ℓ := ℓ) (Pt := Pt)) hdrConstShp := by
  have hf : ∀ k, k < 2 ^ 64 → Fits w k := fun _ hk => lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) hw64)
  dsimp only [hdrT, PB, PU32, hdrConstShp, Caps]
  repeat first | exact hf _ (by decide) | constructor

private theorem hdrT_io_le_of_sat {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    (h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote)
    (hs : Sat (aEnc ℓ Pt) (hdrT (ℓ := ℓ) (Pt := Pt)) hdrConstShp h) :
    (hdrT (ℓ := ℓ) (Pt := Pt)).io h ≤ 70 := by
  rcases h with ⟨ik, ek, spk, opk?, pqspk, ct⟩
  have : (ik.length + 31) / 32 ≤ 1 := hs.1.1
  have : (ek.length + 31) / 32 ≤ 1 := hs.2.1.1
  have : (ct.length + 1567) / 1568 ≤ 1 := hs.2.2.2.2.2.1
  have : (Ty.opt (PU32 (ℓ := ℓ) (Pt := Pt))).io opk? ≤ 2 := by
    cases opk? <;> [change 1 ≤ 2; change 1 + 1 ≤ 2] <;> omega
  dsimp only [hdrT, PB, Ty.io, atomicSig, AtomicSort.io]; omega

section WirePureRules
variable {S : Setup} {ℓ w cap Lbit : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  (hWin : RAMWordWindow w)

local notation "E2EO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => compKindIface S ℓ Pt MP w (hwPos hWin)

theorem KEOK.parsePreKeyWire
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hFit : Fits w (16 * w * (Lbit + 128)))
    {qc : QueryCode KI} {Q_dom : ∀ g : (KI).Tag, ((KI).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr E2EO Γ (B 32)} (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a (fun _ c => (aEnc ℓ Pt (.bytes 32) c).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .parsePreKeyWire a)
      (fun _ y => ∀ p, y = some p →
        Sat (aEnc ℓ Pt) U32 (1, 32) p.1 ∧ Sat (aEnc ℓ Pt) hdrT hdrConstShp p.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ Lbit)
      (Ba + 12 * Lbit + 350000) := by
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .parsePreKeyWire hpa (ioMax := 2 * (Lbit / 288) + 82) ha
    (fun _ c _ hcL => ?_) (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit)
    (fun _ => rfl) (by change Ba + 1600 * 96 + _ ≤ _; omega)
  have hySat : Sat (aEnc ℓ Pt) (.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32))))
      ((1, 32), (hdrConstShp, (Lbit / 288 + 1, Lbit))) (AtomicPureOp.eval ℓ Pt .parsePreKeyWire c) :=
    (outerPureHooks_sound ℓ Pt hPt .parsePreKeyWire (Lbit / 288 + 1, Lbit) c (b32_sat_of_len hcL)).1
  have hcio := bytes_io_le_of_aEnc_le hcL
  have hcodIo : (Ty.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
      (AtomicPureOp.eval ℓ Pt .parsePreKeyWire c) ≤ Lbit / 288 + 80 := by
    rcases hres : AtomicPureOp.eval ℓ Pt .parsePreKeyWire c with _ | ⟨r, h, inn⟩
    · change 1 ≤ Lbit / 288 + 80; omega
    · rw [hres] at hySat
      have hhio := hdrT_io_le_of_sat h hySat.2.1
      have hiIo := bytes_io_le_of_aEnc_le (show (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit from hySat.2.2.2)
      have hr1 : AtomicSort.io ℓ Pt .u32 r = 1 := rfl
      change 1 + (1 + AtomicSort.io ℓ Pt .u32 r +
        (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io h + AtomicSort.io ℓ Pt (.bytes 32) inn)) ≤ _; rw [hr1]; omega
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt (.prod U32 (.prod hdrT (B 32))))
      ((1, 32), (hdrConstShp, (Lbit / 288 + 1, Lbit))) _
      ⟨fits_of_64 hWin (show 32 < 2 ^ 64 by decide), caps_hdrConstShp (ramWordWindow_ge64 hWin).1, hLfit⟩ hySat,
    by change AtomicSort.io ℓ Pt (.bytes 32) c +
         (Ty.opt (.prod U32 (.prod (hdrT (ℓ := ℓ) (Pt := Pt)) (B 32)))).io
           (AtomicPureOp.eval ℓ Pt .parsePreKeyWire c) ≤ _; omega,
    fun _ hp => by rw [hp] at hySat; exact ⟨hySat.1, hySat.2.1, hySat.2.2.2⟩⟩

theorem KEOK.partneredInnerBytes
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768) (hFit : Fits w (16 * w * (Lbit + 128)))
    {qc : QueryCode KI} {Q_dom : ∀ g : (KI).Tag, ((KI).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr E2EO Γ (.prod .bool (.prod U32 (.prod hdrT (B 32))))}
    (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ x => Sat (aEnc ℓ Pt) hdrT hdrConstShp x.2.2.1 ∧
        (aEnc ℓ Pt (.bytes 32) x.2.2.2).length ≤ Lbit) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .partneredInnerBytes a)
      (fun _ y => ∀ inn, y = some inn → (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit)
      (Ba + 12 * Lbit + 400000) := by
  have hLfit : Fits w Lbit := fits_Lbit_of hWin hFit
  refine KEOK.atomicPureOp_of .partneredInnerBytes hpa (ioMax := 2 * (Lbit / 288) + 83) ha
    (fun _ ⟨ba, reg, hdr, c⟩ _ ⟨hhSat, hcL⟩ => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit) (fun _ => rfl)
    (by change Ba + 1600 * 128 + _ ≤ _; omega)
  dsimp only at hhSat hcL
  have hySat : Sat (aEnc ℓ Pt) (.opt (B 32)) (Lbit / 288 + 1, Lbit)
      (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) :=
    (outerPureHooks_sound ℓ Pt hPt .partneredInnerBytes
      ((), ((1, 32), (hdrConstShp, (Lbit / 288 + 1, Lbit))))
      (ba, (reg, (hdr, c))) ⟨trivial, ⟨le_rfl, by change (BitCodec.encode reg).length ≤ 32; rw [encode_bv_length]⟩,
        hhSat, b32_sat_of_len hcL⟩).1
  have hhio := hdrT_io_le_of_sat hdr hhSat
  have hcio := bytes_io_le_of_aEnc_le hcL
  have hcodIo : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤
      Lbit / 288 + 3 := by
    cases hres : e2ePartneredInnerBytes ba reg (hdrOfV hdr) c with
    | none => change 1 ≤ Lbit / 288 + 3; omega
    | some inn =>
        rw [hres] at hySat
        have := bytes_io_le_of_aEnc_le (show (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit from hySat.2)
        dsimp only [B, Ty.io]; omega
  have hr1 : AtomicSort.io ℓ Pt .u32 reg = 1 := rfl
  exact ⟨valFitsW_of_sat (aEnc ℓ Pt) w (.opt (B 32)) (Lbit / 288 + 1, Lbit) _ hLfit hySat,
    by change (1 + 1 + (1 + AtomicSort.io ℓ Pt .u32 reg +
        (1 + (hdrT (ℓ := ℓ) (Pt := Pt)).io hdr + AtomicSort.io ℓ Pt (.bytes 32) c))) +
        (Ty.opt (B 32)).io (e2ePartneredInnerBytes ba reg (hdrOfV hdr) c) ≤ _; rw [hr1]; omega,
    fun _ hinn => by change e2ePartneredInnerBytes ba reg (hdrOfV hdr) c = some _ at hinn; rw [hinn] at hySat; exact hySat.2⟩

theorem KEOK.checkShortCiphertext (hFit : Fits w (16 * w * (Lbit + 32)))
    {qc : QueryCode KI} {Q_dom : ∀ g : (KI).Tag, ((KI).dom g).denote → Prop}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {a : Expr E2EO Γ (.prod (B 32) (.opt (B 32)))} (hpa : ExprOps IsPureE2EOp a) {Ba : ℕ}
    (ha : KEOK S ℓ w cap MP hWin qc Q_dom P a
      (fun _ x => (aEnc ℓ Pt (.bytes 32) x.1).length ≤ Lbit ∧
        (∀ inn, x.2 = some inn → (aEnc ℓ Pt (.bytes 32) inn).length ≤ Lbit)) Ba) :
    KEOK S ℓ w cap MP hWin qc Q_dom P (atomicPureOpE .checkShortCiphertext a)
      (fun _ _ => True) (Ba + 12 * Lbit + 50000) := by
  refine KEOK.atomicPureOp_of .checkShortCiphertext hpa (ioMax := 2 * (Lbit / 288) + 7) ha
    (fun _ ⟨c, inn?⟩ _ ⟨hcL, hiL⟩ => ?_)
    (lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (by omega)) hFit) (fun _ => rfl)
    (by change Ba + 1600 * 4 + _ ≤ _; omega)
  dsimp only at hcL hiL
  have hcio := bytes_io_le_of_aEnc_le hcL
  have hiio : (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32)).io inn? ≤ Lbit / 288 + 3 := by
    cases inn? with
    | none => change 1 ≤ Lbit / 288 + 3; omega
    | some inn => have := bytes_io_le_of_aEnc_le (hiL inn rfl); dsimp only [B, Ty.io]; omega
  exact ⟨trivial, by change (1 + AtomicSort.io ℓ Pt (.bytes 32) c + (Ty.opt (B 32)).io inn?) + 1 ≤ _; omega, trivial⟩

end WirePureRules

end SessionToolkit

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
