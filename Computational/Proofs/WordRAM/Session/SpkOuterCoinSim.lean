/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import TblBnd appears in exported SpqrStateSplitInline
public import Computational.Proofs.WordRAM.Session.ChainLink  -- proof-setup: allow-public-import v1SpkHaltedTier1 appears in exported runtime bundles and simulation assemblers
public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import spkLeakRedUParams appears in exported mkSpkRedParamsTier1
public import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps  -- proof-setup: allow-public-import SpkOuterCoinRedOps RedOps/size/cost/wOpSamp bridges appear in exported simulation assemblers
public import Computational.Proofs.WordRAM.Session.SpkSessQuery  -- proof-setup: allow-public-import SpkSessQuery query codes, AnsPreds, and fuel constants appear in exported Spqr parameter constructors and runtime bundles
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub
import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.InlineBlobEq
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Compile.LoopBaseExt
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps

/-!
# Tier-1 SPK & Outer-Coin Simulation Assembly (`Session/SpkOuterCoinSim`)

**Not trusted.** Core Spqr-enabled inline-op contract, `RedGenOK1 35`, concrete `Spqr` params,
unconditional `spkLeakRed` game-query bound, and `Hop2InlinePtEqTier1` interface bundle.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes evalSpkSwapPrfHybrid evalSpkSwapPrgHybrid spkHopBudgetN
  spkSwapHybridCount)
open CryptoVerification.E2E.RAM (PtPrfG SessG SessPrimArgs gameOf sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction GameCodec Iface Ops Sig Ty atomicPureOps atomicSessionOps
  atomicSig coinOnlyIface e2eSessionCodec extractPtPrfBaseIface extractPtPrfIface)
open SessionPrim (sessPrimSpec)

open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProg (spkLeakRedHaltedTier1
  spkLeakRedRInProgHaltedReal)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgStep (spkStepHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkLeakProgSub (spkInitHaltedC_queries)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (dummyBoolSessionRed_totalQueries)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.SessionCostedHalt (mkSpkCostedRedsHalted_spkLeakRed)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn QueryCodeOKOn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFOpB compMFOpB_covers compMFTbl
  compMFTbl_bnd compOpW compSz)
open Computational.Proofs.WordRAM.Compile.CompileSim (RedGenOK1)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCodeOK
  asmExtCodeC concreteCompMapCfmCode concreteCompMapCfmCode_ok)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_opTableOKSize_covers)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_liftC)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn compOps_reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_ok35')
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf)
open Computational.Proofs.WordRAM.Native.SessQuerySer (sEnc_eq_aEnc)
open Computational.Proofs.WordRAM.Session.ChainLink (v1SpkHaltedTier1)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (reSampQC sessPureOpSz)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (dropSamplePtC liftSessBaseRed
  liftSessCoinBaseRed ptStbl reSampEC sessBaseIface sessBaseReSampFn sessBaseReSampWireBij
  sessCoinBaseIface sessCoinBaseReSampFn sessCoinBaseReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessionClassesAbs)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq PrgEq)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (compileExpr_sessSpqrExtCode_ok
  pureOkOpB sessOkOpB sessSpqrExtCode)
open Computational.Proofs.WordRAM.Session.SpkCompile (SessBaseRedParams SessCoinBaseRedParams
  extractPtPrfBaseWireBij)
open Computational.Proofs.WordRAM.Session.SpkExtCode (gen_of_exprGen_asmOn nativeRC
  preReSampAtomicSampCode reSampEC_sessBase_eq reSampEC_sessCoinBase_eq sessLiftOpPred)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinCapRedOps (compOps_dropSamplePtC_coin_cap)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (reSamp_liftSessCoinBaseRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (sessGameCodecCode)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (sessBasePtPrfAnsPred
  sessBasePtPrfQueryCode sessBasePtPrfQueryCode_ok sessCoinBaseAnsPred sessCoinBaseQueryCode
  sessCoinBaseQueryCode_ok spkSessDst spkSessFB spkSessHB spkSessTD spkSessTS spkSessXF spkSessXI
  spkSessXS)

namespace Computational.Proofs.WordRAM.Session.SpkOuterCoinSim

/-! ## §1. Spqr Inline Contract, `OpTableOKSize`, `RedGenOK1 35`, & Concrete Params -/

section SpqrReducers

/-- Witness of a macro-free `InlineTbl (atomicPureOps ℓ Pt)` covering `.spqrStateSplit` with
generous `(κc := 16384, κw := 16384, R := 32, L := 32768)` bounds (`64 ≤ w ≤ 192`, `B = 35`). -/
structure SpqrStateSplitInline (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) where
  tbl : InlineTbl (atomicPureOps ℓ Pt)
  ok : tbl.OK w (@sEnc (atomicSig ℓ Pt) _) 35
  covers : tbl.Covers .spqrStateSplit
  bnd : TblBnd tbl
    (fun o v => 16384 * (atomicPureOps ℓ Pt).cost o + 16384 * compSz ℓ Pt w o v)
    32 32768 w (fun o => 2 ^ 16 + 1024 * (atomicPureOps ℓ Pt).cost o)

theorem sessSpqrExtCode_opTableOKSize {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (hw64 : 64 ≤ w) (hSpqr : SpqrStateSplitInline ℓ Pt w) :
    OpTableOKSize (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl).opX
      (sessLiftOpPred (fun o => pureOkOpB o = true)) 16384 16384 (sessPureOpSz ℓ Pt w) := by
  have hbnd : TblBnd ((compMFTbl ℓ Pt w).orElse hSpqr.tbl)
      (fun o v => 16384 * (atomicPureOps ℓ Pt).cost o + 16384 * compSz ℓ Pt w o v)
      32 32768 w (fun o => 2 ^ 16 + 1024 * (atomicPureOps ℓ Pt).cost o) :=
    TblBnd.orElse ((compMFTbl_bnd ℓ Pt w hw64 (N := w) (by omega) le_rfl).mono
      (fun _ _ => Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 16384))
        (Nat.mul_le_mul_right _ (by decide : 1377 ≤ 16384)))
      (by decide : 7 ≤ 32) (by decide : 4221 ≤ 32768) (fun _ => by dsimp only [compOpW]; omega))
      hSpqr.bnd
  have h0 : OpTableOKSize
      (Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE
        ((compMFTbl ℓ Pt w).orElse hSpqr.tbl)).opX
      (fun o => pureOkOpB o = true) 16384 16384 (compSz ℓ Pt w) := by
    have hcov := withInlineE_opTableOKSize_covers (loopBase (atomicPureOps ℓ Pt)) _ hbnd
    intro o hp x
    refine hcov o ?_ x
    by_cases hs : o = .spqrStateSplit
    · subst hs; exact InlineTbl.orElse_covers (Or.inr hSpqr.covers)
    · exact InlineTbl.orElse_covers (Or.inl (compMFOpB_covers ℓ Pt w hw64 o
        (by cases o <;> first | exact absurd rfl hs | exact hp)))
  rintro ((((o₁ | _) | _) | _) | _) ho x
  · exact h0 o₁ ho x
  all_goals exact ho.elim

private theorem queriesIn_true' {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), QueriesIn (fun _ : I.Tag => True) c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_true' c, queriesIn_true' k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_true' b

theorem reSamp_liftSessBaseRedPt_redOps_spqrSplit {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    {R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out}
    (h : RedOps (fun o => sessOkOpB o = true) R) :
    RedOps (sessLiftOpPred (fun o => pureOkOpB o = true))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) := by
  let P_pure : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → Prop :=
    sessLiftOpPred (fun o => pureOkOpB o = true)
  have hPost : TblPostOps P_pure (sessTblL ℓ Pt W C K Dh encPt encT decT lam) := by
    rintro ((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o) ho
    · exact nomatch ho
    all_goals trivial
  have hOr : ∀ o, sessOkOpB o = true →
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true ∨ P_pure o := by
    rintro ((((p | (⟨⟩ | _)) | _) | (⟨⟩ | (_ | _))) | _) hQ
    · exact Or.inr hQ
    all_goals exact Or.inl rfl
  have hlift := fun {Γ t} (c : Comp _ (withAtomicSmp I) Γ t) hc =>
    compOps_liftC (I := withAtomicSmp I) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := sessTblL ℓ Pt W C K Dh encPt encT decT lam) (stbl := ptStbl ℓ Pt W I)
      hPost c (CompOps.mono hOr c hc)
  have hb : RedOps P_pure (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R) :=
    ⟨compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.init h.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.handle h.2.1),
      compOps_dropSamplePtC_coin_cap P_pure _ _ (hlift R.finish h.2.2)⟩
  exact ⟨(compOps_reSampC f P_pure _).mpr hb.1, (compOps_reSampC f P_pure _).mpr hb.2.1,
    (compOps_reSampC f P_pure _).mpr hb.2.2⟩

private theorem spqr_redGenOK1_core {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {ι κ : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (f : SampFn J)
    [qc : BitCodec (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote)]
    [ac : BitCodec (Σ q : (Σ g : (reSampI J f).Tag, ((reSampI J f).dom g).denote),
      (Computational.Proofs.WordRAM.Compile.Interface.wireSpec (reSampI J f)).Range q)]
    (A_re : Computational.Proofs.WordRAM.Compile.Interface.AnsPred (reSampI J f))
    (hJsmp : J.smp = ReductionDsl.atomicBaseSamplers ℓ Pt)
    (hsmp : (reSampI J f).smp = Computational.Proofs.WordRAM.Compile.UnifSampRand.unifSamplersR
      ReductionDsl.AtomicBaseUnif.cost
      (Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic.atomicBaseRand ℓ Pt w (by omega)))
    (qcode : QueryCode J)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (reSampI J f)
      G Cd rIn aIn aOut out)
    (hEC : reSampEC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) f
        (asmExtCodeC (preReSampAtomicSampCode (J := J) hJsmp w (by omega)) qcode
          concreteCompMapCfmCode) =
      asmExtCodeC (atomicSampCodeR (I := reSampI J f) w (by omega) hsmp) (reSampQC f qcode)
        concreteCompMapCfmCode)
    (hQOK : QueryCodeOKOn (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := reSampI J f)
      w RAMMacros.none (aEnc ℓ Pt) A_re 35 (fun _ => True) (reSampQC f qcode))
    (hOps : RedOps (sessLiftOpPred (fun o => pureOkOpB o = true)) R) :
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _ (reSampI J f) _ _ _ _ _ _ _
      qc ac 35 w RAMMacros.none (aEnc ℓ Pt) A_re
      (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode (J := J) hJsmp w (by omega)) qcode
        concreteCompMapCfmCode))
      R := by
  have hsamp : SampCodeOK (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (I := reSampI J f)
      w RAMMacros.none (aEnc ℓ Pt) A_re 35 (atomicSampCodeR (I := reSampI J f) w (by omega) hsmp) := by
    rw [← sEnc_eq_aEnc ℓ Pt]
    exact atomicSampCodeR_ok35' (I := reSampI J f) (qc := qc) (ac := ac) A_re hw64 hsmp
  rw [hEC]
  exact gen_of_exprGen_asmOn (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
    (atomicSampCodeR (I := reSampI J f) w (by omega) hsmp) (reSampQC f qcode)
    concreteCompMapCfmCode (fun _ => True) R
    (P := sessLiftOpPred (fun o => pureOkOpB o = true))
    (fun e he => compileExpr_sessSpqrExtCode_ok hw64 (by decide) (by omega)
      hSpqr.tbl hSpqr.ok hSpqr.covers e he)
    hsamp hQOK (concreteCompMapCfmCode_ok le_rfl) hOps
    ⟨queriesIn_true' _, queriesIn_true' _, queriesIn_true' _⟩ (by decide)

theorem sessBasePtPrf_spqr_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessBaseReSampFn ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0
    let BR := sessBaseReSampWireBij ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt) w hw0 (extractPtPrfBaseWireBij ℓ Pt)
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessBaseIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt)) f) _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
        (extractPtPrfBaseIface ℓ Pt) R)) := by
  intro hw0 f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  exact spqr_redGenOK1_core hw64 hw192 hSpqr f
    (sessBasePtPrfAnsPred ℓ Pt C K Dh encPt encT decT lam) rfl rfl
    (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0) _
    (reSampEC_sessBase_eq w hw0 _)
    (sessBasePtPrfQueryCode_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (reSamp_liftSessBaseRedPt_redOps_spqrSplit f hOps)

theorem sessCoinBase_spqr_redGenOK1 {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (hLaw : LawfulBitCodec Pt)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptBitsOf Pt)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hcap : Fits w (64 * ℓ + 2 ^ 26))
    (hSpqr : SpqrStateSplitInline ℓ Pt w)
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) G Cd rIn aIn aOut out)
    (hOps : RedOps (fun o => sessOkOpB o = true) R) :
    let hw0 : 0 < w := by omega
    let f := sessCoinBaseReSampFn ℓ Pt C K Dh encPt encT decT lam w hw0
    let BR := sessCoinBaseReSampWireBij ℓ Pt C K Dh encPt encT decT lam w hw0
    @RedGenOK1 _ (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _ _
      (reSampI (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam) f) _ _ _ _ _ _ _
      BR.domCodec BR.pairCodec 35 w RAMMacros.none (aEnc ℓ Pt)
      (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam)
      (sessSpqrExtCode C K Dh encPt encT decT lam w hSpqr.tbl)
      (reSampEC f (asmExtCodeC (preReSampAtomicSampCode rfl w hw0)
        (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
        concreteCompMapCfmCode))
      (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)) := by
  intro hw0 f BR
  let _ := BR.domCodec; let _ := BR.pairCodec
  exact spqr_redGenOK1_core hw64 hw192 hSpqr f
    (sessCoinBaseAnsPred ℓ Pt C K Dh encPt encT decT lam) rfl rfl
    (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0) _
    (reSampEC_sessCoinBase_eq w hw0 _)
    (sessCoinBaseQueryCode_ok ℓ Pt hLaw hPt C K Dh encPt encT decT lam hw0 hcap RAMMacros.none)
    (reSamp_liftSessCoinBaseRed_redOps_spqrSplit f hOps)

@[expose] def mkSpkSessBaseParamsSpqr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (n q : ℕ)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (extractPtPrfBaseIface ℓ Pt)) (SessG ℓ) (e2eSessionCodec ℓ Pt)
      rIn .unit .bool .bool) :
    SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) :=
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessBasePtPrfQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  { B := 35, E := E, EC := EC,
    rc := nativeRC E EC
      (liftSessBaseRed ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam (extractPtPrfBaseIface ℓ Pt) R)
      (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

@[expose] def mkSpkSessCoinParamsSpqr (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w) (extraTbl : InlineTbl (atomicPureOps ℓ Pt)) (n q : ℕ)
    {rIn : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (coinOnlyIface ℓ Pt) (SessG ℓ) (e2eSessionCodec ℓ Pt) rIn .unit .bool .bool) :
    SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam :=
  let E := sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl
  let EC := asmExtCodeC (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (preReSampAtomicSampCode rfl w hw0)
    (sessCoinBaseQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0)
    concreteCompMapCfmCode
  { B := 35, E := E, EC := EC,
    rc := nativeRC E EC (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)
      (sessGameCodecCode ℓ Pt spkSessFB w hw0 (spkSessTD ℓ n) (spkSessTS ℓ))
      spkSessFB (spkSessHB n) spkSessDst (spkSessXI ℓ q n) (spkSessXS ℓ q n) (spkSessXF ℓ q n) }

end SpqrReducers

/-! ## §2. `spkLeakRed` Game-Query Bound & `Hop2InlinePtEqTier1` Bundle -/

theorem v1SpkHaltedTier1_spkLeakRed_gameQueries_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) :
    (v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).spkLeakRed.totalQueries
      (fun _ => 1) (fun _ => 0) q ≤ q + 1 := by
  dsimp only [v1SpkHaltedTier1]; rw [mkSpkCostedRedsHalted_spkLeakRed]
  change (spkLeakRedHaltedTier1 (Pt := Pt) C K Dh encPt encT decT idA idB lam ℓ q
    (Computational.Proofs.SessionCostedHalt.qepClamp qep q)).totalQueries
    (I := extractPtPrfIface ℓ Pt) (fun _ => 1) (fun _ => 0) q ≤ q + 1
  unfold spkLeakRedHaltedTier1
  split_ifs with hℓ
  · simp only [spkLeakRedRInProgHaltedReal, CostedReduction.totalQueries,
      spkInitHaltedC_queries, spkStepHaltedC_queries, Comp.queries]; omega
  · rw [dummyBoolSessionRed_totalQueries]; omega

/-- **Tier-1 `hop2PrgRedK` & `hop2PrfRedK` compiled parameter and `PrgEq`/`AdvEq` bundle.** -/
structure Hop2InlinePtEqTier1 {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (ℓ w n : ℕ) (_hWin : RAMWordWindow w) where
  hop2PrgRedK : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) →
    (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) → (encT : Pt → PublicKey) →
    (decT : PublicKey → Option Pt) → (lam : Pt) → (qep q : ℕ) →
    ℕ → SessCoinBaseRedParams ℓ Pt C K Dh encPt encT decT lam
  hop2PrfRedK : (C : Crypto) → (K : MlKem) → (idA idB : IdentityKey) →
    (Dh : DHFun (BitVec 256) Pt) → (encPt : Pt → Bytes) → (encT : Pt → PublicKey) →
    (decT : PublicKey → Option Pt) → (lam : Pt) → (qep q : ℕ) →
    ℕ → SessBaseRedParams ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (extractPtPrfBaseIface ℓ Pt)
  agree_hop2Prg : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
          PrgEq
            (fun rc =>
              CryptoVerification.E2E.RAM.runCoin
                (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
                (gameOf (SessG ℓ)) ((0 : BitVec 256), rc) () w q (spkHopBudgetN q qep ℓ)
                (Computational.Proofs.WordRAM.Session.SpkCompile.compileSessCoinBase w
                  (hop2PrgRedK C K idA idB Dh encPt encT decT 0 qep q j) (R_spk.hop2PrgRedK j))
                (fun _ => X) (s, rc))
            (evalSpkSwapPrgHybrid (R_spk.hop2PrgRedK j) s X)
  agree_hop2Prf : LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    sessionWireMin ≤ n →
    ∀ C K idA idB Dh encPt encT decT qep q,
      ℓ < 10 ^ 6 → 2 * (q + 1) + 25002 < 2 ^ 32 →
      RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
        let R_spk := v1SpkHaltedTier1 (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
        ∀ j < spkSwapHybridCount, ∀ s X, (sessionClassesAbs Pt ℓ w n q).sess X →
          AdvEq
            (CryptoVerification.E2E.RAM.runAdv
              (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt)
              (PtPrfG Pt) (gameOf (SessG ℓ)) (0 : BitVec 256) () w q q (spkHopBudgetN q qep ℓ)
              (Computational.Proofs.WordRAM.Session.SpkCompile.compileSessBaseAdv
                (extractPtPrfBaseWireBij ℓ Pt) w
                (hop2PrfRedK C K idA idB Dh encPt encT decT 0 qep q j) (R_spk.hop2PrfRedK j))
              (fun _ => X) s)
            (evalSpkSwapPrfHybrid (R_spk.hop2PrfRedK j) s X)

end Computational.Proofs.WordRAM.Session.SpkOuterCoinSim
