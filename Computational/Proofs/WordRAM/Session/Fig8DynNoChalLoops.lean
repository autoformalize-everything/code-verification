/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import Fig8G and FsG appear in public signatures
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import QueriesIn appears in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynFig8ChallSim, dynFig8PrivRedB, dynFig8RedFSPriv, and dynFig8RedFSPrivCoin appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynFig8RedFSAuth appears in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, sessBaseIface, and withAtomicSmp appear in public signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.E2E.SessionAuthBridge
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySessBij
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Session.DynIdBase

/-!
# Challenger-Freeness Inside Loops for `#22` `s3` Dynamic Reductions (`Session/Fig8DynNoChalLoops`)

**Not trusted.** Proves `LoopQueriesIn` / `RedLoopQueriesIn` challenger-freeness
(`fun g => ¬ (g matches .inr (.inr _))`) across all three phases (`init`, `handle`, `finish`) of the
lifted and resampled reductions `R_re` for the 5 clamped `s3` reductions (`#40`, `#41`, `#47`,
`#48`, `#49`), together with the polymorphic transfer theorem
`loopQueriesIn_reSampR_liftSessBaseRed_of_source` (reusable for `#54, #56, #59` in `s4`).

LEAVES: none (infrastructure for `#22` `s3` `BankedSessionSpecsFig8`; `std3` axioms only).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (CKASort DHFun ckaOps ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (challSimProg privRedBProg simChallC simCorrC simDeliverC simHandleC simInitC
  simInjectC simSendC simTransmitC)
open CryptoGames.SM.Construction (Mode fsCommitC fsFsRecvC fsFsSendC fsRevealC fsStartRecvC
  fsStartSendC hooksFSC implUniEC initFSEStateC lookupFC rangeListC redFSPrivUniCoinProg
  redFSPrivUniProg rootFSC)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy challEC commitEC corrEC deliverEC implEC
  injectEC transmitEC vRecvC vRecvStep1C vSendC vSendStep1C)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_eq
  v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction Expr GameCodec IdKey Iface Ops OTCCATag Sig Ty
  UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops atomicFsOps atomicSessionOps atomicSig
  coinOnlyBaseIface fig8SmCodec fig8SmIface fsaeadHeaderIface slotOtccaTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthCommitC
  fsMultiBucketAuthFsRecvC fsMultiBucketAuthFsSendC fsMultiBucketAuthRevealC
  fsMultiBucketAuthStartRecvC fsMultiBucketAuthStartSendC hooksFSMultiBucketAuthC
  initFSMultiBucketAuthEStateC lookupMultiBucketFC rangeListBucketC redFSAuthMultiBucketProg
  rootFSMultiBucketAuthC)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux guardRed mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (compileFsAtomic compileSmAtomic
  fig8CkaOpsShallow fsPureAuxBundle fsSampMacro smPureAuxBundle smSampMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 envSwapFst2
  fsMultiPureAuxBundle fsMultiSampMacro fsaeadMultiAtomicIface realCrStep routerStTy slotCrStep
  substNoQueryComp substQueryComp substQueryRed toFsTag)
open Computational.Proofs.SessionCostedHalt (clampFig8CostedReds clampSessionCostedReductionFamily
  clampSessionCostedReductions dummyFig8CostedReds dummyFig8SmRed)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdOf dynExtOps dynInTy
  elimDynComp elimDynRed liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8ChallSim dynFig8PrivRedB
  dynFig8RedFSPriv dynFig8RedFSPrivCoin dynFig8SingleRed dynPureAuxBind dynPureAuxInit)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (ckaDFToFig8AdaptersExt ckaToFig8AdaptersExt
  compileFsMultiAtomicExt compileFsMultiDFAtomicExt compilePureAuxRedLift dynFig8RedFSAuth
  dynFig8RedFSAuthExt ensureSessInitExt fig8RedFSAuthRawExt initRealSessCompExt initSlotSessCompExt
  liftBaseSampExt liftFsCoinCompExt liftNoQuerySlotCompExt liftSlotHybStepExt realChStepExt
  realCsStepExt realDlStepExt realIjStepExt realTrStepExt routerQueryMacroExt runLazyPubSessExt
  slotChStepExt slotCsStepExt slotDlStepExt slotIjStepExt slotOtccaImplExt slotTrStepExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC dropSamplePtSamp fig8ToSessOps
  inlOpsC isSamplePt liftSessBaseRed noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface
  withAtomicSmp withBaseSmp)

namespace Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops

/-! ## §1. `LoopQueriesIn` & `RedLoopQueriesIn` Definitions and Structural Preservation -/

/-- Every query node strictly inside a loop construct (`.iter`, `.findM`, `.anyM`, `.mapM`,
`.consumeFirstM`, `.foldM`) of `cm` has its tag in `U_eq` (matching `NoChalInLoops`). -/
@[expose] def LoopQueriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (U_eq : I.Tag → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => True
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      LoopQueriesIn U_eq c ∧ LoopQueriesIn U_eq k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => QueriesIn U_eq b

/-- Phase-wise `LoopQueriesIn` across `(init, handle, finish)` of a `CostedReduction`. -/
@[expose] def RedLoopQueriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (U_eq : I.Tag → Prop)
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop :=
  LoopQueriesIn U_eq R.init ∧ LoopQueriesIn U_eq R.handle ∧ LoopQueriesIn U_eq R.finish

theorem LoopQueriesIn.of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U_eq : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t},
      QueriesIn U_eq cm → LoopQueriesIn U_eq cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind _ _, h | _, _, .ite _ _ _, h | _, _, .caseOpt _ _ _, h | _, _, .caseSum _ _ _, h =>
      ⟨LoopQueriesIn.of_queriesIn h.1, LoopQueriesIn.of_queriesIn h.2⟩
  | _, _, .iter _ _ _, h | _, _, .findM _ _ _, h | _, _, .anyM _ _ _, h | _, _, .mapM _ _ _, h
  | _, _, .consumeFirstM _ _ _ _, h | _, _, .foldM _ _ _ _, h => h

theorem LoopQueriesIn.mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      LoopQueriesIn U cm → LoopQueriesIn V cm
  | _, _, .ret _, _ | _, _, .sample _ _, _ | _, _, .query _ _, _ => trivial
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
      ⟨LoopQueriesIn.mono hUV c h.1, LoopQueriesIn.mono hUV k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => QueriesIn.mono hUV b h

theorem RedLoopQueriesIn.mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {U V : I.Tag → Prop} (hUV : ∀ g, U g → V g)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (h : RedLoopQueriesIn U R) : RedLoopQueriesIn V R :=
  ⟨LoopQueriesIn.mono hUV R.init h.1,
    LoopQueriesIn.mono hUV R.handle h.2.1,
    LoopQueriesIn.mono hUV R.finish h.2.2⟩

/-- Mode-indexed query predicate unifying `QueriesIn` (`true`) and `LoopQueriesIn` (`false`). -/
private abbrev GenQueriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} : Bool → (I.Tag → Prop) → {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | true, U, _, _, c => QueriesIn U c
  | false, U, _, _, c => LoopQueriesIn U c

private theorem GenQueriesIn.of_queriesIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} (b : Bool) {Γ : List (Ty S)} {t : Ty S}
    {c : Comp O I Γ t} (h : QueriesIn U c) : GenQueriesIn b U c := by
  cases b
  · exact LoopQueriesIn.of_queriesIn h
  · exact h

private theorem GenQueriesIn.mono {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U V : I.Tag → Prop} (b : Bool) (hUV : ∀ g, U g → V g)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    GenQueriesIn b U c → GenQueriesIn b V c := by
  cases b
  · exact LoopQueriesIn.mono hUV c
  · exact QueriesIn.mono hUV c

private theorem genQueriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} (b : Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      GenQueriesIn b U (c.renameM ξ) ↔ GenQueriesIn b U c
  | _, _, _, _, .ret _ | _, _, _, _, .sample _ _ | _, _, _, _, .query _ _ => by
      cases b <;> exact Iff.rfl
  | _, _, _, _, .bind c k | _, _, _, _, .ite _ c k | _, _, _, _, .caseOpt _ c k
  | _, _, _, _, .caseSum _ c k => by
      cases b
      · exact and_congr (genQueriesIn_renameM_iff false _ c) (genQueriesIn_renameM_iff false _ k)
      · exact and_congr (genQueriesIn_renameM_iff true _ c) (genQueriesIn_renameM_iff true _ k)
  | _, _, _, _, .iter _ _ body | _, _, _, _, .findM _ _ body | _, _, _, _, .anyM _ _ body
  | _, _, _, _, .mapM _ _ body | _, _, _, _, .consumeFirstM _ _ body _
  | _, _, _, _, .foldM _ _ _ body => by
      cases b <;> exact genQueriesIn_renameM_iff true _ body

theorem loopQueriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      LoopQueriesIn U (c.renameM ξ) ↔ LoopQueriesIn U c :=
  genQueriesIn_renameM_iff false

private theorem queriesIn_renameM_iff {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      QueriesIn U (c.renameM ξ) ↔ QueriesIn U c :=
  genQueriesIn_renameM_iff true

private theorem genQueriesIn_inlOpsC_iff {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} (b : Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      GenQueriesIn b U (inlOpsC (O₂ := O₂) c) ↔ GenQueriesIn b U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => by cases b <;> exact Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      cases b
      · exact and_congr (genQueriesIn_inlOpsC_iff false c) (genQueriesIn_inlOpsC_iff false k)
      · exact and_congr (genQueriesIn_inlOpsC_iff true c) (genQueriesIn_inlOpsC_iff true k)
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => by
      cases b <;> exact genQueriesIn_inlOpsC_iff true body

private theorem genQueriesIn_liftStaticC_iff {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} {U : I.Tag → Prop} (b : Bool) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp O I Γ t),
      GenQueriesIn b U (liftStaticC c) ↔ GenQueriesIn b U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => by cases b <;> exact Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      cases b
      · exact and_congr (genQueriesIn_liftStaticC_iff false c) (genQueriesIn_liftStaticC_iff false k)
      · exact and_congr (genQueriesIn_liftStaticC_iff true c) (genQueriesIn_liftStaticC_iff true k)
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => by
      cases b <;> exact genQueriesIn_liftStaticC_iff true body

private theorem genQueriesIn_elimDynComp_iff {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {U : I.Tag → Prop} (b : Bool) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t),
      GenQueriesIn b U (elimDynComp L c) ↔ GenQueriesIn b U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => by cases b <;> exact Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k => by
      cases b
      · exact and_congr (genQueriesIn_elimDynComp_iff L false c) (genQueriesIn_elimDynComp_iff L false k)
      · exact and_congr (genQueriesIn_elimDynComp_iff L true c) (genQueriesIn_elimDynComp_iff L true k)
  | _, _, .iter _ _ body | _, _, .findM _ _ body | _, _, .anyM _ _ body | _, _, .mapM _ _ body
  | _, _, .consumeFirstM _ _ body _ | _, _, .foldM _ _ _ body => by
      cases b <;> exact genQueriesIn_elimDynComp_iff L true body

/-! ## §2. Transfer Across `fig8ToSessOps` → `liftSessBaseRed` → `reSampR` -/

private theorem queriesIn_guardQ {S : Sig} {O : Ops S} {ι₀ ι' : Type}
    {T₀ : OracleSpec ι₀} {T' : OracleSpec ι'} {I' : Iface S T₀} {tbl : OpQTbl O T'}
    {U : I'.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t)
    (hc : QueriesIn U c) : QueriesIn U (guardQ tbl e c) := by
  dsimp only [guardQ]; split_ifs
  · exact trivial
  · exact hc

private theorem queriesIn_liftE {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      QueriesIn (I := withOpQ I E tbl stbl)
        (fun g => ¬ (g matches .inr (.inr _))) (liftE I E tbl stbl e)
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => trivial
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      queriesIn_guardQ _ _ ⟨queriesIn_liftE I E tbl stbl a, trivial⟩
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl a,
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl b), trivial⟩
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl c,
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl a),
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl b)⟩
  | _, _, .letE e b =>
      queriesIn_guardQ _ _ ⟨queriesIn_liftE I E tbl stbl e, queriesIn_liftE I E tbl stbl b⟩
  | _, _, .op _ a => by
      dsimp only [liftE]; split_ifs
      · exact ⟨queriesIn_liftE I E tbl stbl a, (fun h' => by cases h'), trivial⟩
      · exact queriesIn_guardQ _ _ ⟨queriesIn_liftE I E tbl stbl a, trivial⟩
  | _, _, .findB _ l p | _, _, .anyB _ l p | _, _, .mapB _ l p =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl l,
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl p)⟩
  | _, _, .foldrB _ l z f =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl l, trivial,
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl z),
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl f)⟩
  | _, _, .tset m i a =>
      queriesIn_guardQ _ _
        ⟨queriesIn_liftE I E tbl stbl m,
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl i),
          (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl a), trivial⟩

private theorem genQueriesIn_liftC_of_source {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (b : Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      GenQueriesIn b (fun _ => False) c →
      GenQueriesIn b (I := withOpQ I E tbl stbl)
        (fun g => ¬ (g matches .inr (.inr _))) (liftC I E tbl stbl c)
  | _, _, .ret e, _ => GenQueriesIn.of_queriesIn b (queriesIn_liftE I E tbl stbl e)
  | _, _, .bind c k, h => by
      cases b
      · exact ⟨genQueriesIn_liftC_of_source I E tbl stbl false c h.1,
          genQueriesIn_liftC_of_source I E tbl stbl false k h.2⟩
      · exact ⟨genQueriesIn_liftC_of_source I E tbl stbl true c h.1,
          genQueriesIn_liftC_of_source I E tbl stbl true k h.2⟩
  | _, _, .ite e c d, h | _, _, .caseOpt e c d, h | _, _, .caseSum e c d, h => by
      cases b
      · dsimp only [liftC]; split_ifs
        · exact ⟨genQueriesIn_liftC_of_source I E tbl stbl false c h.1,
            genQueriesIn_liftC_of_source I E tbl stbl false d h.2⟩
        · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e),
            (genQueriesIn_renameM_iff false _ _).2 (genQueriesIn_liftC_of_source I E tbl stbl false c h.1),
            (genQueriesIn_renameM_iff false _ _).2 (genQueriesIn_liftC_of_source I E tbl stbl false d h.2)⟩
      · dsimp only [liftC]; split_ifs
        · exact ⟨genQueriesIn_liftC_of_source I E tbl stbl true c h.1,
            genQueriesIn_liftC_of_source I E tbl stbl true d h.2⟩
        · exact ⟨queriesIn_liftE I E tbl stbl e,
            (genQueriesIn_renameM_iff true _ _).2 (genQueriesIn_liftC_of_source I E tbl stbl true c h.1),
            (genQueriesIn_renameM_iff true _ _).2 (genQueriesIn_liftC_of_source I E tbl stbl true d h.2)⟩
  | _, _, .sample s e, _ => by
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true <;> by_cases hq : qFree tbl e = true <;>
        simp only [hs, hq, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte] <;> cases b
      · exact trivial
      · exact fun h' => by cases h'
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e), trivial⟩
      · exact ⟨queriesIn_liftE I E tbl stbl e, fun h' => by cases h'⟩
      · exact trivial
      · exact trivial
      · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e), trivial⟩
      · exact ⟨queriesIn_liftE I E tbl stbl e, trivial⟩
  | _, _, .query _ e, h => by
      cases b
      · dsimp only [liftC]; by_cases hq : qFree tbl e = true <;>
          simp only [hq, Bool.false_eq_true, ↓reduceIte]
        · exact trivial
        · exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e), trivial⟩
      · exact nomatch h
  | _, _, .iter _ e body, h | _, _, .findM _ e body, h | _, _, .anyM _ e body, h
  | _, _, .mapM _ e body, h => by
      cases b <;> dsimp only [liftC] <;> split_ifs <;> first
        | exact genQueriesIn_liftC_of_source I E tbl stbl true body h
        | exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl e),
            (genQueriesIn_renameM_iff true _ _).2 (genQueriesIn_liftC_of_source I E tbl stbl true body h)⟩
        | exact ⟨queriesIn_liftE I E tbl stbl e,
            (genQueriesIn_renameM_iff true _ _).2 (genQueriesIn_liftC_of_source I E tbl stbl true body h)⟩
  | _, _, .consumeFirstM _ l p mk, h => by
      cases b <;> dsimp only [liftC] <;> split_ifs <;> first
        | exact genQueriesIn_liftC_of_source I E tbl stbl true p h
        | exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl l),
            ⟨(genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl mk), trivial⟩,
            ⟨trivial, (genQueriesIn_renameM_iff true _ _).2
              (genQueriesIn_liftC_of_source I E tbl stbl true p h)⟩, trivial⟩
        | exact ⟨queriesIn_liftE I E tbl stbl l,
            ⟨(genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl mk), trivial⟩,
            ⟨trivial, (genQueriesIn_renameM_iff true _ _).2
              (genQueriesIn_liftC_of_source I E tbl stbl true p h)⟩, trivial⟩
  | _, _, .foldM _ l z f, h => by
      cases b <;> dsimp only [liftC] <;> split_ifs <;> first
        | exact genQueriesIn_liftC_of_source I E tbl stbl true f h
        | exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_liftE I E tbl stbl l),
            LoopQueriesIn.of_queriesIn
              ((genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl z)),
            (genQueriesIn_renameM_iff true _ _).2
              (genQueriesIn_liftC_of_source I E tbl stbl true f h)⟩
        | exact ⟨queriesIn_liftE I E tbl stbl l,
            (genQueriesIn_renameM_iff true _ _).2 (queriesIn_liftE I E tbl stbl z),
            (genQueriesIn_renameM_iff true _ _).2
              (genQueriesIn_liftC_of_source I E tbl stbl true f h)⟩

private theorem genQueriesIn_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {U : J.Tag → Prop} (b : Bool) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (hs : noSamp isSamplePt c = true),
      GenQueriesIn b (I := withAtomicSmp J) U c →
      GenQueriesIn b (I := withBaseSmp J) U (dropSamplePtC c hs)
  | _, _, .ret _, _, _ => by cases b <;> exact trivial
  | _, _, .query _ _, _, h => by cases b <;> [exact trivial; exact h]
  | _, _, .sample s _, hs, _ => by
      cases b <;> (rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact trivial | exact nomatch hs)
  | _, _, .bind c k, _, h | _, _, .ite _ c k, _, h | _, _, .caseOpt _ c k, _, h
  | _, _, .caseSum _ c k, _, h => by
      cases b
      · exact ⟨genQueriesIn_dropSamplePtC false c _ h.1, genQueriesIn_dropSamplePtC false k _ h.2⟩
      · exact ⟨genQueriesIn_dropSamplePtC true c _ h.1, genQueriesIn_dropSamplePtC true k _ h.2⟩
  | _, _, .iter _ _ body, _, h | _, _, .findM _ _ body, _, h | _, _, .anyM _ _ body, _, h
  | _, _, .mapM _ _ body, _, h | _, _, .consumeFirstM _ _ body _, _, h
  | _, _, .foldM _ _ _ body, _, h => by
      cases b <;> exact genQueriesIn_dropSamplePtC true body _ h

theorem loopQueriesIn_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      LoopQueriesIn (I := reSampI I f) U (reSampC f c) ↔ LoopQueriesIn U c
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => Iff.rfl
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      and_congr (loopQueriesIn_reSampC f U c) (loopQueriesIn_reSampC f U k)
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_reSampC f U b

private theorem genQueriesIn_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (b : Bool) (f : SampFn I) (U : I.Tag → Prop)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    GenQueriesIn b (I := reSampI I f) U (reSampC f c) ↔ GenQueriesIn b U c := by
  cases b
  · exact loopQueriesIn_reSampC f U c
  · exact queriesIn_reSampC f U c

section LiftSessTransfer
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}

private theorem genQueriesIn_reSampR_liftSessBaseRed_phase {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop}
    (h1 : ∀ a, U (.inl a)) (h2 : ∀ b, U (.inr (.inl b))) (b : Bool)
    {Γ t} (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t)
    (hc : GenQueriesIn b (fun _ => False) c) :
    GenQueriesIn b (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) U
      (reSampC f (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
        (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)
        (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c))) :=
  (genQueriesIn_reSampC b f _ _).2
    (genQueriesIn_dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) b _ _
      (GenQueriesIn.mono b (by rintro (a | (x | _)) h; exact h1 a; exact h2 x; exact False.elim (h rfl)) _
        (genQueriesIn_liftC_of_source (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) b c hc)))

/-- Polymorphic `atomicSessionOps` source-to-`R_re` `LoopQueriesIn` transfer across
`liftSessBaseRed` + `reSampR`. -/
theorem loopQueriesIn_reSampR_liftSessBaseRed_sess {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop}
    (h1 : ∀ a, U (.inl a)) (h2 : ∀ b, U (.inr (.inl b)))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) U
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)) :=
  ⟨genQueriesIn_reSampR_liftSessBaseRed_phase W I f h1 h2 false R.init hR.1,
   genQueriesIn_reSampR_liftSessBaseRed_phase W I f h1 h2 false R.handle hR.2.1,
   genQueriesIn_reSampR_liftSessBaseRed_phase W I f h1 h2 false R.finish hR.2.2⟩

theorem queriesIn_reSampR_liftSessBaseRed_sess_initFin {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {U : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag → Prop}
    (h1 : ∀ a, U (.inl a)) (h2 : ∀ b, U (.inr (.inl b)))
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hI : QueriesIn (fun _ => False) R.init) (hF : QueriesIn (fun _ => False) R.finish) :
    let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R)
    QueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) U R_re.init ∧
    QueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f) U R_re.finish :=
  ⟨genQueriesIn_reSampR_liftSessBaseRed_phase W I f h1 h2 true R.init hI,
   genQueriesIn_reSampR_liftSessBaseRed_phase W I f h1 h2 true R.finish hF⟩

/-- **Polymorphic source-to-`R_re` loop-query transfer theorem**: any `atomicFig8Ops` reduction `R`
with zero `Comp.query` inside loop bodies (`RedLoopQueriesIn (fun _ => False) R`) lifts and
resamples to `RedLoopQueriesIn (fun g => ¬ (g matches .inr (.inr _)))` on `R_re`. -/
theorem loopQueriesIn_reSampR_liftSessBaseRed_of_source {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
        (fig8ToSessOps K decT R))) :=
  loopQueriesIn_reSampR_liftSessBaseRed_sess W I f (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fig8ToSessOps K decT R)
    ⟨(genQueriesIn_inlOpsC_iff false _).2 ((genQueriesIn_inlOpsC_iff false _).2 hR.1),
     (genQueriesIn_inlOpsC_iff false _).2 ((genQueriesIn_inlOpsC_iff false _).2 hR.2.1),
     (genQueriesIn_inlOpsC_iff false _).2 ((genQueriesIn_inlOpsC_iff false _).2 hR.2.2)⟩

theorem loopQueriesIn_reSampR_liftSessBaseRed_fig8Sm
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8SmIface ℓ Pt)
      G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam
        (fig8SmIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
        (fig8ToSessOps K decT R))) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_of_source (Fig8G Pt ℓ) (fig8SmIface ℓ Pt) f R hR)

theorem loopQueriesIn_reSampR_liftSessBaseRed_fsHdr
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      G Cd rIn aIn aOut out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn
      (I := reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt)) f)
      (fun g => ¬ (g matches .inr (.inr _)))
      (reSampR f (liftSessBaseRed ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt) (fig8ToSessOps K decT R))) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_of_source (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) f R hR)

end LiftSessTransfer

/-! ## §3. Compiler & Dynamic-Lift Preservation of `LoopQueriesIn (fun _ => False)` -/

private theorem genQueriesIn_false_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s))
    (b : Bool) (hQuery : b = false → ∀ g, LoopQueriesIn (fun _ => False) (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t),
      GenQueriesIn b (fun _ => False) c →
      GenQueriesIn b (fun _ => False) (compilePureAuxComp M c)
  | _, _, .ret _, _ => by cases b <;> exact trivial
  | _, _, .sample s _, _ => by
      cases b
      · exact ⟨trivial, LoopQueriesIn.of_queriesIn ((genQueriesIn_renameM_iff true _ _).2 (hSamp s))⟩
      · exact ⟨trivial, (genQueriesIn_renameM_iff true _ _).2 (hSamp s)⟩
  | _, _, .query g _, h => by
      cases b
      · exact ⟨trivial, (loopQueriesIn_renameM_iff _ _).2 (hQuery rfl g)⟩
      · exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      cases b
      · exact ⟨genQueriesIn_false_compilePureAuxComp M hSamp false hQuery c h.1,
          genQueriesIn_false_compilePureAuxComp M hSamp false hQuery k h.2⟩
      · exact ⟨genQueriesIn_false_compilePureAuxComp M hSamp true hQuery c h.1,
          genQueriesIn_false_compilePureAuxComp M hSamp true hQuery k h.2⟩
  | _, _, .iter _ _ body, h | _, _, .findM _ _ body, h | _, _, .anyM _ _ body, h
  | _, _, .mapM _ _ body, h | _, _, .consumeFirstM _ _ body _, h
  | _, _, .foldM _ _ _ body, h => by
      cases b <;> exact genQueriesIn_false_compilePureAuxComp M hSamp true (by intro x; cases x) body h

private theorem redLoopQueriesIn_false_compilePureAuxRed {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι κ : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ}
    {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G} {auxT : Ty S₂}
    {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (hSamp : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s))
    (hQuery : ∀ g, LoopQueriesIn (fun _ => False) (M.queryMacro g))
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compilePureAuxRed M A R) := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop2, Comp.wkTop3]
    exact ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2
        (genQueriesIn_false_compilePureAuxComp M hSamp false (fun _ => hQuery) _
          (by first | exact hR.1 | exact hR.2.1 | exact hR.2.2)),
      trivial⟩)

private theorem redLoopQueriesIn_false_guardRed {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (P : Prop) [Decidable P]
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (aDef : Expr O [] aIn) (rDef : Expr O [] Cd.R) (outDef : Expr O [] out)
    (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (guardRed P R aDef rDef outDef) := by
  dsimp only [guardRed]; split_ifs
  · exact hR
  · exact ⟨trivial, trivial, trivial⟩

private theorem loopQueriesIn_dynPureAuxInit {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ : Type} {T₂ : OracleSpec ι₂}
    {I₂ : Iface (atomicSig ℓ Pt) T₂} {U : I₂.Tag → Prop}
    {t : Ty (atomicSig ℓ Pt)} (c : Comp O₂ I₂ [.unit] t) (hc : LoopQueriesIn U c) :
    LoopQueriesIn U (dynPureAuxInit c) := by
  have hDef : LoopQueriesIn U
      (Comp.bind (.ret (.snd .v0)) (c.renameM (fun _ v => match v with | .zero => .zero)) :
        Comp O₂ I₂ [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] t) :=
    ⟨trivial, (loopQueriesIn_renameM_iff _ c).2 hc⟩
  cases c with
  | bind c₁ tail =>
    cases c₁ with
    | ret _ =>
      dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
      · exact ⟨trivial, trivial, (loopQueriesIn_renameM_iff _ _).2 hc.2⟩
      · exact hDef
    | _ => exact hDef
  | _ => exact hDef

private theorem redLoopQueriesIn_dynFig8SingleRed {ℓ : ℕ} {Pt : Type}
    {O₂ : Ops (atomicSig ℓ Pt)} {ι₂ κ : Type} {T₂ : OracleSpec ι₂}
    {I₂ : Iface (atomicSig ℓ Pt) T₂} {G : OracleSpec κ}
    {C₂ : GameCodec (atomicSig ℓ Pt) G} {aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
    {U : I₂.Tag → Prop} (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂)
    (hR : RedLoopQueriesIn U R₀) : RedLoopQueriesIn U (dynFig8SingleRed R₀) :=
  ⟨loopQueriesIn_dynPureAuxInit R₀.init hR.1, hR.2.1, hR.2.2⟩

private theorem redLoopQueriesIn_false_dummyFig8SmRed {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    {ιT : Type} {T : OracleSpec ιT} (I : Iface (atomicSig ℓ Pt) T) :
    RedLoopQueriesIn (fun _ => False) (dummyFig8SmRed ℓ C Dh encPt encT lam I) :=
  ⟨trivial, trivial, trivial⟩

/-! ## §4. Source Proofs for `#40`, `#41`, `#48`, `#49` -/

section SmProgLoopFree
variable {Key St St₂ Msg Coins RCoins Ct : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × Ct)}
  {receive : St → Ct → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : Ct → Ct → Bool}
  {blank : Msg → Msg} {injOK : Ct → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

private theorem redLoopQueriesIn_false_challSimProg (K Δ qep : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@challSimProg Key St St₂ Msg Coins RCoins Ct init send receive eqMsg eqCt blank injOK stOK φ
        stSort sampKey sampCoins sampRCoins K Δ qep) := by
  refine ⟨⟨trivial, trivial⟩, ?_, trivial⟩
  dsimp only [challSimProg, simHandleC, simTransmitC, simChallC, simSendC, simDeliverC,
    simInjectC, simCorrC, LoopQueriesIn]; trivial

private theorem redLoopQueriesIn_false_privRedBProg (K Δ qep i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@privRedBProg Key St St₂ Msg Coins RCoins Ct init send receive eqMsg eqCt blank injOK stOK φ
        stSort sampKey sampCoins sampRCoins K Δ qep i) := by
  refine ⟨⟨trivial, trivial⟩, ?_, trivial⟩
  dsimp only [privRedBProg, simHandleC, simTransmitC, simChallC, simSendC, simDeliverC,
    simInjectC, simCorrC, LoopQueriesIn]; trivial

end SmProgLoopFree

private theorem redLoopQueriesIn_false_compileSmAtomic
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (R) (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compileSmAtomic ℓ Pt C Dh encPt encT idOf lam R) :=
  redLoopQueriesIn_false_guardRed _ _ _ _ _
    (redLoopQueriesIn_false_compilePureAuxRed (smPureAuxBundle ℓ Pt C Dh encPt encT lam) _
      (fun s => by cases s <;> simp [smPureAuxBundle, smSampMacro, QueriesIn])
      (fun g => by cases g <;> simp [LoopQueriesIn]) R hR)

section EngineModular

variable {KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀ : Type}
  {ckaIA ckaIB : KC → Γ₀} {ckaS : Γ₀ → CCoins → Γ₀ × T₀ × I₀} {ckaR : Γ₀ → T₀ → Γ₀ × I₀}
  {pI : KR → RSt} {pU : RSt → I₀ → RSt × K₀} {fsIS : K₀ → SS} {fsIR : K₀ → RS}
  {fsS : SS → CryptoGames.SM.Construction.Header T₀ → M₀ → SS × E₀}
  {fsR : RS → CryptoGames.SM.Construction.Header T₀ → E₀ → Option (RS × ℕ × M₀)}
  {eqT : T₀ → T₀ → Bool} {eqI : I₀ → I₀ → Bool} {eqM : M₀ → M₀ → Bool} {eqE : E₀ → E₀ → Bool}
  {lam₀ : I₀} {dE : E₀}

local notation "SCKA" => ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
local notation "OCKA" =>
  ckaOps ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE

private abbrev HooksLoopFree {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) : Prop :=
  (∀ {Γ'} h ctx p t γ σ r, LoopQueriesIn (fun _ => False) (hk.startSend (Γ' := Γ') h ctx p t γ σ r)) ∧
  (∀ {Γ'} h ctx p t γ σ tn, LoopQueriesIn (fun _ => False) (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn)) ∧
  (∀ {Γ'} h ctx p t v hdr m pair, LoopQueriesIn (fun _ => False) (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair)) ∧
  (∀ {Γ'} h ctx p t v hdr ct rec_, LoopQueriesIn (fun _ => False) (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_)) ∧
  (∀ {Γ'} h ctx p old new, LoopQueriesIn (fun _ => False) (hk.commit (Γ' := Γ') h ctx p old new)) ∧
  (∀ {Γ'} h ctx p st, LoopQueriesIn (fun _ => False) (hk.reveal (Γ' := Γ') h ctx p st))

private theorem loopQueriesIn_false_vSendC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA} (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hH : HooksLoopFree hk) {Γ'} (h ctx p s m pair r) :
    LoopQueriesIn (fun _ => False) (vSendC hk (Γ' := Γ') h ctx p s m pair r) := by
  dsimp only [vSendC, vSendStep1C, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨trivial, ⟨⟨hH.1 _ _ _ _ _ _ _, ⟨trivial, trivial⟩⟩, trivial⟩⟩,
    ⟨trivial, trivial, ⟨hH.2.2.1 _ _ _ _ _ _ _ _, ⟨trivial, trivial⟩⟩⟩⟩⟩

private theorem loopQueriesIn_false_vRecvC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA} (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hH : HooksLoopFree hk) {Γ'} (h ctx p s c rec_) :
    LoopQueriesIn (fun _ => False) (vRecvC hk (Γ' := Γ') h ctx p s c rec_) := by
  dsimp only [vRecvC, vRecvStep1C, LoopQueriesIn]
  exact ⟨trivial, trivial,
    ⟨⟨trivial, ⟨⟨trivial, hH.2.1 _ _ _ _ _ _ _, trivial, trivial, trivial⟩, trivial⟩⟩,
      trivial, trivial, trivial, ⟨hH.2.2.2.1 _ _ _ _ _ _ _ _, trivial, trivial, trivial⟩⟩⟩

private theorem loopQueriesIn_false_commitEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA} (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hH : HooksLoopFree hk) (L : ℕ) {Γ'} (es s p old new pos) :
    LoopQueriesIn (fun _ => False) (commitEC hk L (Γ' := Γ') es s p old new pos) := by
  dsimp only [commitEC, LoopQueriesIn]; exact ⟨trivial, hH.2.2.2.2.1 _ _ _ _ _, trivial, trivial⟩

private theorem loopQueriesIn_false_deliverEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA} (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hH : HooksLoopFree hk) (L maxSkip : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (deliverEC hk L maxSkip cfg (Γ' := Γ') es arg) := by
  dsimp only [deliverEC, LoopQueriesIn]
  exact ⟨trivial, trivial, trivial,
    ⟨loopQueriesIn_false_vRecvC hk hH _ _ _ _ _ _, trivial, trivial,
      ⟨loopQueriesIn_false_commitEC hk hH L _ _ _ _ _ _, trivial, trivial⟩⟩⟩

private theorem loopQueriesIn_false_injectEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA} (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hH : HooksLoopFree hk) (L Δ qep : ℕ) (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LoopQueriesIn (fun _ => False) (injectEC hk L Δ qep cfg (Γ' := Γ') es arg) := by
  dsimp only [injectEC, LoopQueriesIn]
  exact ⟨trivial, trivial,
    ⟨loopQueriesIn_false_vRecvC hk hH _ _ _ _ _ _, trivial, trivial, trivial,
      ⟨⟨loopQueriesIn_false_commitEC hk hH L _ _ _ _ _ _, trivial, trivial⟩, trivial⟩⟩⟩

private theorem loopQueriesIn_false_implEC
    {ι : Type} {TSpec : OracleSpec.{0, 0} ι} {I' : Iface SCKA (unifSpec + TSpec)}
    {γvT svT ssvT rsvT hsT : Ty SCKA} (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT)
    (hH : HooksLoopFree hk) (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OCKA) (π : Policy)
    {Γ'} (es q) :
    LoopQueriesIn (fun _ => False) (implEC hk L Δ qep maxSkip cfg π (Γ' := Γ') es q) := by
  have hTr : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (transmitEC hk L Δ qep π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [transmitEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hH _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCh : ∀ {Γ''} es' arg', LoopQueriesIn (fun _ => False)
      (challEC hk L Δ qep cfg π (Γ' := Γ'') es' arg') := fun _ _ => by
    dsimp only [challEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, trivial, trivial,
      ⟨loopQueriesIn_false_vSendC hk hH _ _ _ _ _ _ _, trivial, trivial⟩⟩
  have hCr : ∀ {Γ''} es' p', LoopQueriesIn (fun _ => False)
      (corrEC hk L π (Γ' := Γ'') es' p') := fun _ _ => by
    dsimp only [corrEC, LoopQueriesIn]
    exact ⟨trivial, trivial, trivial, ⟨hH.2.2.2.2.2 _ _ _ _, trivial, trivial⟩⟩
  dsimp only [implEC, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨⟨⟨hTr _ _, trivial⟩, ⟨hCh _ _, trivial⟩⟩,
    ⟨loopQueriesIn_false_deliverEC hk hH L maxSkip cfg _ _, trivial⟩⟩,
    ⟨loopQueriesIn_false_injectEC hk hH L Δ qep cfg _ _, trivial⟩⟩, ⟨hCr _ _, trivial⟩⟩

section FsProgs
variable {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I₀} {sampK : ProbComp K₀}

private theorem hooksLoopFree_hooksFSC (L B Δcka : ℕ) (mo : Mode) (j : ℕ) :
    HooksLoopFree (@hooksFSC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
      ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
      sampKR sampKC sampCCoins sampI sampK L B Δcka mo j) :=
  ⟨fun _ _ _ _ _ _ _ => by simp only [hooksFSC, fsStartSendC, rootFSC, lookupFC, LoopQueriesIn, and_self],
   fun _ _ _ _ _ _ _ => by simp only [hooksFSC, fsStartRecvC, lookupFC, LoopQueriesIn, and_self],
   fun _ _ _ _ _ _ _ _ => by simp only [hooksFSC, fsFsSendC, LoopQueriesIn, and_self],
   fun _ _ _ _ _ _ _ _ => by simp only [hooksFSC, fsFsRecvC, LoopQueriesIn, and_self],
   fun _ _ _ _ _ => by simp only [hooksFSC, fsCommitC, LoopQueriesIn],
   fun _ _ _ _ => by simp only [hooksFSC, fsRevealC, rangeListC, LoopQueriesIn, QueriesIn, and_self]⟩

private theorem redLoopQueriesIn_false_redFSPrivUni_both (L B Δcka qep maxSkip t : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSPrivUniProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip t) ∧
    RedLoopQueriesIn (fun _ => False)
      (@redFSPrivUniCoinProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip t) := by
  have hH := hooksLoopFree_hooksFSC (ckaIA := ckaIA) (ckaIB := ckaIB) (ckaS := ckaS) (ckaR := ckaR)
    (pI := pI) (pU := pU) (fsIS := fsIS) (fsIR := fsIR) (fsS := fsS) (fsR := fsR)
    (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam₀ := lam₀) (dE := dE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
    (sampK := sampK) L B Δcka ⟨false, none, t⟩ 0
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, trivial⟩⟩
  · dsimp only [redFSPrivUniProg, initFSEStateC, rootFSC, lookupFC, LoopQueriesIn]; trivial
  · dsimp only [redFSPrivUniProg, implUniEC]
    exact loopQueriesIn_false_implEC _ hH L (2 + Δcka) qep maxSkip _ _ _ _
  · dsimp only [redFSPrivUniProg, LoopQueriesIn]; trivial
  · dsimp only [redFSPrivUniCoinProg, initFSEStateC, rootFSC, lookupFC, LoopQueriesIn]; trivial
  · dsimp only [redFSPrivUniCoinProg, implUniEC]
    exact loopQueriesIn_false_implEC _ hH L (2 + Δcka) qep maxSkip _ _ _ _

private theorem redLoopQueriesIn_false_redFSAuthMultiBucketProg
    (L B Δcka qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    RedLoopQueriesIn (fun _ => False)
      (@redFSAuthMultiBucketProg KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
        ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
        sampKR sampKC sampCCoins sampI sampK L B Δcka qep maxSkip gMain la tL par) := by
  let hk := @hooksFSMultiBucketAuthC KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀
    ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE
    sampKR sampKC sampCCoins sampI sampK L B Δcka qep gMain tL par la
  have hH : HooksLoopFree hk :=
    ⟨fun _ _ _ _ _ _ _ => by
       simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthStartSendC,
         rootFSMultiBucketAuthC, lookupMultiBucketFC, LoopQueriesIn, and_self],
     fun _ _ _ _ _ _ _ => by
       simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthStartRecvC,
         lookupMultiBucketFC, LoopQueriesIn, and_self],
     fun _ _ _ _ _ _ _ _ => by
       simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthFsSendC, LoopQueriesIn, and_self],
     fun _ _ _ _ _ _ _ _ => by
       simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthFsRecvC, LoopQueriesIn, and_self],
     fun _ _ _ _ _ => by
       simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthCommitC, LoopQueriesIn],
     fun _ _ _ _ => by
       simp only [hk, hooksFSMultiBucketAuthC, fsMultiBucketAuthRevealC, rangeListBucketC,
         LoopQueriesIn, QueriesIn, and_self]⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [redFSAuthMultiBucketProg, initFSMultiBucketAuthEStateC,
      rootFSMultiBucketAuthC, lookupMultiBucketFC, LoopQueriesIn, and_self]
  · dsimp only [redFSAuthMultiBucketProg, LoopQueriesIn]
    exact ⟨trivial,
      ⟨⟨⟨⟨trivial, trivial, trivial, ⟨loopQueriesIn_false_vSendC hk hH _ _ _ _ _ _ _, trivial, trivial⟩⟩,
          trivial⟩,
        ⟨loopQueriesIn_false_deliverEC hk hH L maxSkip _ _ _, trivial⟩⟩,
        ⟨loopQueriesIn_false_injectEC hk hH L (2 + Δcka) qep _ _ _, trivial⟩⟩,
      ⟨trivial, ⟨by simp only [fsMultiBucketAuthRevealC, rangeListBucketC, LoopQueriesIn,
        QueriesIn, and_self], trivial, trivial⟩⟩⟩
  · simp only [redFSAuthMultiBucketProg, LoopQueriesIn, and_self]

end FsProgs
end EngineModular

private theorem redLoopQueriesIn_false_compileFsAtomic
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ)
    (R) (hR : RedLoopQueriesIn (fun _ => False) R) :
    RedLoopQueriesIn (fun _ => False) (compileFsAtomic ℓ Pt C Dh encPt encT idOf lam B0 R) :=
  redLoopQueriesIn_false_guardRed _ _ _ _ _
    (redLoopQueriesIn_false_compilePureAuxRed
      (fsPureAuxBundle ℓ Pt C Dh encPt encT idOf lam B0 ($ᵗ (BitVec 256))) _
      (fun s => by cases s <;> simp [fsPureAuxBundle, fsSampMacro, QueriesIn])
      (fun g => by cases g <;> simp [LoopQueriesIn]) R hR)

/-! ## §5. Multi-Session Router `routerQueryMacroExt` & `compileFsMulti{,DF}AtomicExt` (`#47`) -/

private theorem queriesIn_false_substNoQueryComp {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), QueriesIn (fun _ => False) (mapSamp s e)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (c : Comp O I₁ Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0),
      QueriesIn (fun _ => False) (substNoQueryComp mapSamp envMap c hc)
  | _, _, _, _, .ret _, _ => trivial
  | _, _, _, _, .bind c k, _ | _, _, _, _, .ite _ c k, _ | _, _, _, _, .caseOpt _ c k, _
  | _, _, _, _, .caseSum _ c k, _ =>
      ⟨queriesIn_false_substNoQueryComp mapSamp hSamp _ c _,
        queriesIn_false_substNoQueryComp mapSamp hSamp _ k _⟩
  | _, _, _, _, .sample s _, _ => hSamp s _
  | _, _, _, _, .query _ _, hc => by simp [Comp.queries] at hc
  | _, _, _, _, .iter 0 _ _, _ | _, _, _, _, .foldM 0 _ _ _, _ | _, _, _, _, .findM 0 _ _, _
  | _, _, _, _, .anyM 0 _ _, _ | _, _, _, _, .mapM 0 _ _, _
  | _, _, _, _, .consumeFirstM 0 _ _ _, _ => trivial
  | _, _, _, _, .iter (_ + 1) _ b, _ | _, _, _, _, .foldM (_ + 1) _ _ b, _
  | _, _, _, _, .findM (_ + 1) _ b, _ | _, _, _, _, .anyM (_ + 1) _ b, _
  | _, _, _, _, .mapM (_ + 1) _ b, _ | _, _, _, _, .consumeFirstM (_ + 1) _ b _, _ =>
      queriesIn_false_substNoQueryComp mapSamp hSamp _ b _

private theorem genQueriesIn_false_substQueryComp {S : Sig} {O : Ops S}
    {ι₁ ι₂ : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {I₁ : Iface S T₁} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ s {Δ} (e : Expr O Δ _), QueriesIn (fun _ => False) (mapSamp s e))
    (b useSrc : Bool)
    (hQ : useSrc = false → ∀ g, QueriesIn (fun _ => False) (qImpl g))
    (hQL : b = false → ∀ g, LoopQueriesIn (fun _ => False) (qImpl g)) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
      (rExpr : Expr O Δ rStTy) (c : Comp O I₁ Γ t),
      (useSrc = true → GenQueriesIn b (fun _ => False) c) →
      GenQueriesIn b (fun _ => False) (substQueryComp mapSamp qImpl envMap rExpr c)
  | _, _, _, _, _, .ret _, _ => by cases b <;> exact trivial
  | _, _, _, _, _, .bind c k, h | _, _, _, _, _, .ite _ c k, h | _, _, _, _, _, .caseOpt _ c k, h
  | _, _, _, _, _, .caseSum _ c k, h => by
      cases b
      · exact ⟨genQueriesIn_false_substQueryComp mapSamp qImpl hSamp false useSrc hQ hQL _ _ c
            (fun hu => (h hu).1),
          genQueriesIn_false_substQueryComp mapSamp qImpl hSamp false useSrc hQ hQL _ _ k
            (fun hu => (h hu).2)⟩
      · exact ⟨genQueriesIn_false_substQueryComp mapSamp qImpl hSamp true useSrc hQ hQL _ _ c
            (fun hu => (h hu).1),
          genQueriesIn_false_substQueryComp mapSamp qImpl hSamp true useSrc hQ hQL _ _ k
            (fun hu => (h hu).2)⟩
  | _, _, _, _, _, .sample s _, _ => by
      cases b
      · exact ⟨LoopQueriesIn.of_queriesIn (hSamp s _), trivial⟩
      · exact ⟨hSamp s _, trivial⟩
  | _, _, _, _, _, .query g _, h => by
      cases b
      · exact ⟨trivial, trivial, trivial, (loopQueriesIn_renameM_iff _ (qImpl g)).2 (hQL rfl g)⟩
      · cases useSrc
        · exact ⟨trivial, trivial, trivial, (genQueriesIn_renameM_iff true _ (qImpl g)).2 (hQ rfl g)⟩
        · exact nomatch (h rfl)
  | _, _, _, _, _, .iter _ _ body, h | _, _, _, _, _, .foldM _ _ _ body, h => by
      cases b <;> exact genQueriesIn_false_substQueryComp mapSamp qImpl hSamp true useSrc hQ
        (by intro x; cases x) _ _ body h
  | _, _, _, _, _, .findM 0 _ _, _ | _, _, _, _, _, .anyM 0 _ _, _
  | _, _, _, _, _, .mapM 0 _ _, _ | _, _, _, _, _, .consumeFirstM 0 _ _ _, _ => by
      cases b <;> exact trivial
  | _, _, _, envMap, _, .findM (_ + 1) _ p, h => by
      cases b <;> dsimp only [substQueryComp] <;> split_ifs with hc0 <;> first
        | exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0),
            trivial⟩
        | exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
        | exact ⟨⟨genQueriesIn_false_substQueryComp mapSamp qImpl hSamp true useSrc hQ
            (by intro x; cases x) _ _ p h, trivial⟩, trivial⟩
  | _, _, _, envMap, _, .anyM (_ + 1) _ p, h => by
      cases b <;> dsimp only [substQueryComp] <;> split_ifs with hc0 <;> first
        | exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0),
            trivial⟩
        | exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
        | exact ⟨trivial, genQueriesIn_false_substQueryComp mapSamp qImpl hSamp true useSrc hQ
            (by intro x; cases x) _ _ p h⟩
  | _, _, _, envMap, _, .mapM (_ + 1) _ f, h => by
      cases b <;> dsimp only [substQueryComp] <;> split_ifs with hc0 <;> first
        | exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0),
            trivial⟩
        | exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
        | exact ⟨⟨genQueriesIn_false_substQueryComp mapSamp qImpl hSamp true useSrc hQ
            (by intro x; cases x) _ _ f h, trivial⟩, trivial, trivial⟩
  | _, _, _, envMap, _, .consumeFirstM (_ + 1) _ p _, h => by
      cases b <;> dsimp only [substQueryComp] <;> split_ifs with hc0 <;> first
        | exact ⟨LoopQueriesIn.of_queriesIn (queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0),
            trivial⟩
        | exact ⟨queriesIn_false_substNoQueryComp mapSamp hSamp envMap _ hc0, trivial⟩
        | exact ⟨⟨trivial, genQueriesIn_false_substQueryComp mapSamp qImpl hSamp true useSrc hQ
            (by intro x; cases x) _ _ p h, trivial, trivial⟩, trivial, trivial⟩

section MultiRouterExt
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)

private theorem queriesIn_false_liftBaseSampExt {Γ : List (Ty (atomicSig ℓ Pt))}
    (s : UniformSamplerTag ReductionDsl.AtomicBaseUnif)
    (e : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) Γ
      ((atomicBaseSamplers ℓ Pt).sDom s)) :
    QueriesIn (fun _ => False) (liftBaseSampExt ℓ Pt C Dh encPt encT lam s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> exact trivial

private theorem queriesIn_false_liftFsCoinCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (coinOnlyBaseIface ℓ Pt) Γ t),
      QueriesIn (fun _ => False) (liftFsCoinCompExt ℓ Pt C Dh encPt encT lam c)
  | _, _, .ret _ => trivial
  | _, _, .sample s _ => queriesIn_false_liftBaseSampExt C Dh encPt encT lam s _
  | _, _, .query g _ => nomatch g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_false_liftFsCoinCompExt c, queriesIn_false_liftFsCoinCompExt k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_false_liftFsCoinCompExt b

private theorem queriesIn_false_liftNoQuerySlotCompExt :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt) Γ t),
      QueriesIn (fun _ => False) (liftNoQuerySlotCompExt ℓ Pt C Dh encPt encT lam .none .none c)
  | _, _, .ret _ => trivial
  | _, _, .sample s _ => queriesIn_false_liftBaseSampExt C Dh encPt encT lam s _
  | _, _, .query g _ => by cases g <;> exact trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      ⟨queriesIn_false_liftNoQuerySlotCompExt c, queriesIn_false_liftNoQuerySlotCompExt k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => queriesIn_false_liftNoQuerySlotCompExt b

private theorem queriesIn_false_liftSlotHybStepExt {qTy rTy} (nf : Bool) (qSim : ℕ)
    (c : Comp (dynExtOps (atomicFsOps ℓ Pt C encT)) (slotOtccaTargetIface ℓ Pt)
      [qTy, _] (.prod rTy _)) :
    QueriesIn (fun _ => False) (liftSlotHybStepExt ℓ Pt C Dh encPt encT lam nf qSim c) := by
  have hQ : ∀ g : OTCCATag,
      QueriesIn (fun _ => False) (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim g) := fun g => by
    cases g <;>
      exact ⟨trivial, ⟨(queriesIn_renameM_iff _ _).2
        (queriesIn_false_liftNoQuerySlotCompExt C Dh encPt encT lam _), trivial⟩⟩
  have hSub : QueriesIn (fun _ => False)
      (substQueryComp (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
        (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim) envSwapFst2 (.snd (.var (.succ .zero)))
        (Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)) :=
    genQueriesIn_false_substQueryComp
      (fun s {_} e => liftBaseSampExt ℓ Pt C Dh encPt encT lam s e)
      (slotOtccaImplExt ℓ Pt C Dh encPt encT lam nf qSim)
      (fun s {_} e => queriesIn_false_liftBaseSampExt C Dh encPt encT lam s e)
      true false (fun _ => hQ) (by intro x; cases x)
      envSwapFst2 (.snd (.var (.succ .zero)))
      (Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftFsSlotCompExt ℓ Pt C Dh encPt encT lam c)
      (by intro x; cases x)
  simp only [liftSlotHybStepExt, QueriesIn, hSub, and_self]

private theorem loopQueriesIn_false_routerQueryMacroExt
    (stage la : Bool) (j qR : ℕ) (g : FSHdrTag) :
    LoopQueriesIn (fun _ => False)
      (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR g) := by
  have hLazy : ∀ {sTy} {mk trS chS csS crS dlS ijS},
      QueriesIn (fun _ => False) mk → QueriesIn (fun _ => False) trS →
      QueriesIn (fun _ => False) chS → QueriesIn (fun _ => False) csS →
      QueriesIn (fun _ => False) crS → QueriesIn (fun _ => False) dlS →
      QueriesIn (fun _ => False) ijS → ∀ fg,
      LoopQueriesIn (fun _ => False)
        (runLazyPubSessExt (sTy := sTy) ℓ Pt C Dh encPt encT lam mk trS chS csS crS dlS ijS fg) :=
    fun hmk htr hch hcs hcr hdl hij fg => by
      apply LoopQueriesIn.of_queriesIn
      cases fg <;> simp only [runLazyPubSessExt, ensureSessInitExt, QueriesIn,
        queriesIn_renameM_iff, hmk, htr, hch, hcs, hcr, hdl, hij, and_self]
  have hRealAll (jP mS : ℕ) : LoopQueriesIn (fun _ => False)
      (runLazyPubSessExt ℓ Pt C Dh encPt encT lam
        (initRealSessCompExt ℓ Pt C Dh encPt encT lam)
        (realTrStepExt ℓ Pt C Dh encPt encT lam jP mS)
        (realChStepExt ℓ Pt C Dh encPt encT lam jP mS)
        (realCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la)
        (liftStaticC (realCrStep ℓ Pt C Dh encPt encT lam))
        (realDlStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la)
        (realIjStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) jP mS la) (toFsTag g)) :=
    hLazy (by simp only [initRealSessCompExt, QueriesIn, and_self])
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (by simp only [realCrStep, liftStaticC, QueriesIn])
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _)
      (queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _) _
  have hSlotAll (st : Bool) : LoopQueriesIn (fun _ => False)
      (runLazyPubSessExt ℓ Pt C Dh encPt encT lam
        (initSlotSessCompExt ℓ Pt C Dh encPt encT lam)
        (slotTrStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la))
        (slotChStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la))
        (slotCsStepExt ℓ Pt C Dh encPt encT lam (2 * qR + 4) la)
        (liftStaticC (slotCrStep ℓ Pt C Dh encPt encT lam))
        (slotDlStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la) la)
        (slotIjStepExt ℓ Pt C Dh encPt encT lam st (2 * qR + 4)
          (authHopCutoff maxForwardJumps qR la) la) (toFsTag g)) :=
    hLazy (by simp only [initSlotSessCompExt, QueriesIn, and_self])
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _)
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _)
      (by dsimp only [slotCsStepExt, realCsStepExt]; simp only [QueriesIn, queriesIn_renameM_iff]
          exact ⟨trivial, queriesIn_false_liftFsCoinCompExt C Dh encPt encT lam _, trivial⟩)
      (by simp only [slotCrStep, liftStaticC, QueriesIn])
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _)
      (queriesIn_false_liftSlotHybStepExt C Dh encPt encT lam _ _ _) _
  unfold routerQueryMacroExt
  cases stage <;> simp only [Bool.false_eq_true, ↓reduceIte, LoopQueriesIn,
    loopQueriesIn_renameM_iff, hRealAll, hSlotAll, and_self]

private theorem redLoopQueriesIn_false_compileFsMulti_core
    {κ : Type} {G : OracleSpec κ}
    {C₁ : GameCodec (ckaSig (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) G}
    {C₂ : GameCodec (atomicSig ℓ Pt) G}
    (stage la : Bool) (j qep qR B0 : ℕ)
    (rInit : Expr (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam)) [.unit] (routerStTy ℓ Pt))
    (A : PureAuxAdapters
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
      (dynExtOps (atomicFig8Ops ℓ Pt C Dh encPt encT lam))
      C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _ G C₁
      .unit .unit .bool .bool)
    (hR₀ : RedLoopQueriesIn (fun _ => False) R₀) :
    let M₀ := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT defaultIdOf lam qep qR B0 ($ᵗ (BitVec 256))
    RedLoopQueriesIn (fun _ => False)
      (substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (rStTy := routerStTy ℓ Pt) rInit
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
        (compilePureAuxRedLift (I₂ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          ℓ Pt C Dh encPt encT lam M₀.fSort A R₀.σ
          (compilePureAuxComp M₀ R₀.init)
          (compilePureAuxComp M₀ R₀.handle)
          (compilePureAuxComp M₀ R₀.finish))) := by
  intro M₀
  have hSampM : ∀ s, QueriesIn (fun _ => False) (M₀.sampMacro s) := fun s => by
    cases s <;> simp [M₀, fsMultiPureAuxBundle, fsMultiSampMacro, QueriesIn]
  have hQueryM : ∀ g, LoopQueriesIn (fun _ => False) (M₀.queryMacro g) := fun g => by
    cases g <;> simp [M₀, fsMultiPureAuxBundle, LoopQueriesIn]
  have hLift : ∀ {Γ t} (c : Comp _ _ Γ t), LoopQueriesIn (fun _ => False) c →
      LoopQueriesIn (fun _ => False) (liftStaticC (compilePureAuxComp M₀ c)) := fun c hc =>
    (genQueriesIn_liftStaticC_iff false _).2
      (genQueriesIn_false_compilePureAuxComp M₀ hSampM false (fun _ => hQueryM) c hc)
  have hSub : ∀ {Γ Δ t} (envMap : ∀ ⦃u⦄, Var Γ u → Expr _ Δ u)
      (rE : Expr _ Δ (routerStTy ℓ Pt))
      (c : Comp _ (fsaeadMultiAtomicIface ℓ Pt qep qR B0) Γ t),
      LoopQueriesIn (fun _ => False) c →
      LoopQueriesIn (fun _ => False)
        (substQueryComp (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0)
          (I₂ := fsaeadHeaderIface ℓ Pt)
          (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
          (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR) envMap rE c) :=
    fun envMap rE c hc =>
      genQueriesIn_false_substQueryComp
        (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := fsaeadHeaderIface ℓ Pt)
        (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
        (routerQueryMacroExt ℓ Pt C Dh encPt encT lam stage la j qR)
        (fun _ {_} _ => trivial) false true (by intro x; cases x)
        (fun _ => loopQueriesIn_false_routerQueryMacroExt C Dh encPt encT lam stage la j qR)
        envMap rE c (fun _ => hc)
  refine ⟨?_, ?_, ?_⟩ <;> (
    dsimp only [substQueryRed, compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, LoopQueriesIn]
    refine ⟨hSub _ _ _ ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2
        (hLift _ (by first | exact hR₀.1 | exact hR₀.2.1 | exact hR₀.2.2)), trivial⟩, trivial⟩)

theorem redLoopQueriesIn_false_compileFsMultiAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hR₀ : RedLoopQueriesIn (fun _ => False) R₀) :
    RedLoopQueriesIn (fun _ => False)
      (compileFsMultiAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) := by
  dsimp only [compileFsMultiAtomicExt]; split_ifs
  · exact redLoopQueriesIn_false_compileFsMulti_core C Dh encPt encT lam stage la j qep qR B0 _
      (ckaToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀ hR₀
  · exact ⟨trivial, trivial, trivial⟩

theorem redLoopQueriesIn_false_compileFsMultiDFAtomicExt (stage la : Bool) (j qep qR B0 : ℕ)
    (R₀ : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT defaultIdOf lam B0) _
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool)
    (hR₀ : RedLoopQueriesIn (fun _ => False) R₀) :
    RedLoopQueriesIn (fun _ => False)
      (compileFsMultiDFAtomicExt ℓ Pt C Dh encPt encT lam stage la j qep qR B0 R₀) := by
  dsimp only [compileFsMultiDFAtomicExt]; split_ifs
  · exact redLoopQueriesIn_false_compileFsMulti_core C Dh encPt encT lam stage la j qep qR B0 _
      (ckaDFToFig8AdaptersExt ℓ Pt C Dh encPt encT lam) R₀ hR₀
  · exact ⟨trivial, trivial, trivial⟩

end MultiRouterExt

/-! ## §6. Exported Source & `R_re` `RedLoopQueriesIn` Theorems (`#40`, `#41`, `#47`, `#48`, `#49`) -/

local macro "clamped_loop_tac " pf:term : tactic => `(tactic| (
  apply redLoopQueriesIn_dynFig8SingleRed
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs <;> rw [v1SessionRedsHaltedRaw_eq]
  · exact $pf
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds, dummyFig8CostedReds]
    split_ifs <;> [exact $pf; exact redLoopQueriesIn_false_dummyFig8SmRed _ _ _ _ _ _]))

/-- Source `#47`: `dynFig8RedFSAuth` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8RedFSAuth_loopQueriesIn {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  have hExt : RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
    dsimp only [dynFig8RedFSAuthExt, fig8RedFSAuthRawExt]; split_ifs
    · exact redLoopQueriesIn_false_compileFsMultiAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
        (redLoopQueriesIn_false_redFSAuthMultiBucketProg _ _ _ _ _ _ _ _ _)
    · exact redLoopQueriesIn_false_compileFsMultiAtomicExt C Dh encPt encT lam stage la _ _ _ _ _
        (redLoopQueriesIn_false_redFSAuthMultiBucketProg _ _ _ _ _ _ _ _ _)
    · dsimp only [Computational.Proofs.WordRAM.Session.DynIdsFsSim.liftStaticRed, RedLoopQueriesIn]
      exact ⟨(genQueriesIn_liftStaticC_iff false _).2 trivial,
        (genQueriesIn_liftStaticC_iff false _).2 trivial,
        (genQueriesIn_liftStaticC_iff false _).2 trivial⟩
  dsimp only [dynFig8RedFSAuth, elimDynRed, RedLoopQueriesIn, LoopQueriesIn]
  exact ⟨⟨trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((genQueriesIn_elimDynComp_iff _ false _).2 hExt.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((genQueriesIn_elimDynComp_iff _ false _).2 hExt.2.1), trivial⟩,
    ⟨trivial, trivial, trivial,
      (loopQueriesIn_renameM_iff _ _).2 ((genQueriesIn_elimDynComp_iff _ false _).2 hExt.2.2)⟩⟩

section ExportedNoChalLoops
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- Source `#40`: `dynFig8ChallSim` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8ChallSim_loopQueriesIn (qep q : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  apply redLoopQueriesIn_dynFig8SingleRed
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs <;> rw [v1SessionRedsHaltedRaw_eq]
  · exact redLoopQueriesIn_false_compileSmAtomic C Dh encPt encT _ lam _
      (redLoopQueriesIn_false_challSimProg _ _ _)
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    exact redLoopQueriesIn_false_compileSmAtomic C Dh encPt encT _ lam _
      (redLoopQueriesIn_false_challSimProg _ _ _)

/-- Source `#41`: `dynFig8PrivRedB` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8PrivRedB_loopQueriesIn (qep q i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  clamped_loop_tac (redLoopQueriesIn_false_compileSmAtomic C Dh encPt encT _ lam _
    (redLoopQueriesIn_false_privRedBProg _ _ _ _))

/-- Source `#48`: `dynFig8RedFSPriv` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8RedFSPriv_loopQueriesIn (qep q i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  clamped_loop_tac (redLoopQueriesIn_false_compileFsAtomic C Dh encPt encT _ lam _ _
    (redLoopQueriesIn_false_redFSPrivUni_both _ _ _ _ _ _).1)

/-- Source `#49`: `dynFig8RedFSPrivCoin` has zero `Comp.query` inside loop constructs. -/
theorem dynFig8RedFSPrivCoin_loopQueriesIn (qep q i : ℕ) :
    RedLoopQueriesIn (fun _ => False)
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) := by
  clamped_loop_tac (redLoopQueriesIn_false_compileFsAtomic C Dh encPt encT _ lam _ _
    (redLoopQueriesIn_false_redFSPrivUni_both _ _ _ _ _ _).2)

/-- Shared lifted-`R_re` `RedLoopQueriesIn` statement for dynamic `Fig8` reductions. -/
abbrev DynFig8ReLoopQueriesIn {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    (R : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool) : Prop :=
  RedLoopQueriesIn (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I) f)
    (fun g => ¬ (g matches .inr (.inr _)))
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I (fig8ToSessOps K decT R)))

/-- **`#40` (`dynFig8ChallSim`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8ChallSim_re_loopQueriesIn (qep q : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    DynFig8ReLoopQueriesIn C K Dh encPt encT decT lam (Fig8G Pt ℓ) (fig8SmIface ℓ Pt) f
      (dynFig8ChallSim (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_fig8Sm f _
      (dynFig8ChallSim_loopQueriesIn C K Dh encPt encT decT lam qep q))

/-- **`#41` (`dynFig8PrivRedB`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8PrivRedB_re_loopQueriesIn (qep q i : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) :
    DynFig8ReLoopQueriesIn C K Dh encPt encT decT lam (Fig8G Pt ℓ) (fig8SmIface ℓ Pt) f
      (dynFig8PrivRedB (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_fig8Sm f _
      (dynFig8PrivRedB_loopQueriesIn C K Dh encPt encT decT lam qep q i))

/-- **`#47` (`dynFig8RedFSAuth`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8RedFSAuth_re_loopQueriesIn
    (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    DynFig8ReLoopQueriesIn C K Dh encPt encT decT lam (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) f
      (dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
      (dynFig8RedFSAuth_loopQueriesIn C Dh encPt encT lam qep q stage la j tL t))

/-- **`#48` (`dynFig8RedFSPriv`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8RedFSPriv_re_loopQueriesIn (qep q i : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    DynFig8ReLoopQueriesIn C K Dh encPt encT decT lam (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) f
      (dynFig8RedFSPriv (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
      (dynFig8RedFSPriv_loopQueriesIn C K Dh encPt encT decT lam qep q i))

/-- **`#49` (`dynFig8RedFSPrivCoin`) `R_re` challenger-freeness inside loops.** -/
theorem dynFig8RedFSPrivCoin_re_loopQueriesIn (qep q i : ℕ)
    (f : SampFn (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))) :
    DynFig8ReLoopQueriesIn C K Dh encPt encT decT lam (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) f
      (dynFig8RedFSPrivCoin (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q i) :=
  RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _
      (dynFig8RedFSPrivCoin_loopQueriesIn C K Dh encPt encT decT lam qep q i))

end ExportedNoChalLoops

end Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops
