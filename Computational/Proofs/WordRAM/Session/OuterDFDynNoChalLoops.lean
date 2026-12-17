/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Session.HeadlineRAM  -- proof-setup: allow-public-import CkaG, Fig8DFG, FsG, and PrngG appear in public signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn, reSampI, and reSampR appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsCompile  -- proof-setup: allow-public-import dynChallSimDF, dynBCka, dynBPrng, dynBCkaU, and dynBPrngU appear in public signatures
public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynBFs and dynBFsU appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import fig8ToSessOps, liftSessBaseRed, and sessBaseIface appear in public signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops  -- proof-setup: allow-public-import LoopQueriesIn and RedLoopQueriesIn appear in public signatures
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperSim
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Session.DynIdBase

/-!
# Challenger-Freeness Inside Loops for `#22` `s4` Dynamic `Fig8DFG` Reductions

**Not trusted.** Proves `RedLoopQueriesIn` challenger-freeness
(`fun g => ¬ (g matches .inr (.inr _))`) for `dynChallSimDF`, `dynBFs`, and `dynBFsU` (`#53/#56/#59`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun ckaOps ckaSig)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (challSimDF'PaperProg simChallC'DFPaper simCorrCDFPaper simDeliverCDF
  simDeliverForgeCDF simHandleC'DFPaper simInjectCDF simTransmitC'DFPaper)
open CryptoGames.SM.Construction (Mode bucketModeHandleDFPaperC fsMultiCommitC
  fsMultiDFBucketCommitC fsMultiDFBucketForgedHdrRevealC fsMultiDFBucketFsSendC
  fsMultiDFBucketModeRevealC fsMultiDFBucketPaperFsRecvC fsMultiDFBucketPaperMainStartRecvC
  fsMultiDFBucketPaperModeStartRecvC fsMultiDFBucketPaperStartRecvC fsMultiDFBucketPaperStartSendC
  fsMultiDFBucketRevealC fsMultiFsRecvC fsMultiFsSendC fsMultiRevealC fsMultiStartRecvC
  fsMultiStartSendC hooksFSMultiC hooksFSMultiDFBucketPaperModeC initFSMultiDFBucketPaperEStateC
  initFSMultiEStateC lookupMultiDFBucketFC lookupMultiFC rangeListC
  redFSAuthDFPaperMultiBucketModeProgGen redFSAuthDFPaperMultiProg rootFSMultiC
  rootFSMultiDFBucketPaperC)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy challEC commitEC corrECPaper corrECShiftedPaper
  deliverEC deliverForgeEC deliverForgeECB1 deliverForgeECGen implECDFPaper implECDFShiftedPaperGen
  implECPaper implECShiftedPaperGen injectEC injectECB1 injectECGen transmitEC vRecvC vRecvStep1C
  vSendC vSendStep1C)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq)
open CryptoVerification.E2E.RAM (Fig8DFG FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty Var atomicSig
  fig8SmIfaceDF fsaeadHeaderIface)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
  (redFSAuthDFShiftedPaperMultiGenProg)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (smDFPureAuxBundle smDFSampMacro)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed coinBranchRed)
open Computational.Proofs.SessionCostedHalt (clampSessionCostedReductionFamily)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdOf dynExtOps dynInTy
  elimDynComp elimDynRed liftStaticC)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynChallSimDF dynFig8SingleRed
  dynPureAuxBind dynPureAuxInit)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (bFsURawExt compilePureAuxRedLift
  dummyFsStage2AtomicProgExt dynBFs dynBFsExt dynBFsU dynBFsUExt
  redFSAuthDFCasePaperMultiAtomicProgExt)
open Computational.Proofs.WordRAM.Session.Fig8Compile (fig8ToSessOps liftSessBaseRed sessBaseIface)
open Computational.Proofs.WordRAM.Session.Fig8DynNoChalLoops (LoopQueriesIn RedLoopQueriesIn
  loopQueriesIn_reSampR_liftSessBaseRed_fsHdr loopQueriesIn_reSampR_liftSessBaseRed_of_source
  redLoopQueriesIn_false_compileFsMultiDFAtomicExt)

namespace Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops

/-! ## §1. Structural Preservation Helpers -/

section Structural

variable {ℓ : ℕ} {Pt : Type} {ι κ : Type} {T : OracleSpec ι} {G : OracleSpec κ}
local notation "sSig" => atomicSig ℓ Pt
local notation "LQ0" => LoopQueriesIn (fun _ => False)
local notation "RLQ0" => RedLoopQueriesIn (fun _ => False)

private theorem qi_ren {S : Sig} {O : Ops S} {I : Iface S T} {U : I.Tag → Prop}
    {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    QueriesIn U (c.renameM ξ) ↔ QueriesIn U c := by
  induction c generalizing Δ <;> simp_all [Comp.renameM, QueriesIn]

private theorem lq_ren {S : Sig} {O : Ops S} {I : Iface S T} {U : I.Tag → Prop}
    {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    LoopQueriesIn U (c.renameM ξ) ↔ LoopQueriesIn U c := by
  induction c generalizing Δ <;> simp_all [Comp.renameM, LoopQueriesIn, qi_ren]

private theorem lq_liftStatic {O : Ops sSig} {I : Iface sSig T} {U : I.Tag → Prop}
    {Γ t} (c : Comp O I Γ t) : LoopQueriesIn U (liftStaticC c) ↔ LoopQueriesIn U c := by
  have hq : ∀ {Γ t} (c : Comp O I Γ t), QueriesIn U (liftStaticC c) ↔ QueriesIn U c := fun c => by
    induction c <;> simp_all [liftStaticC, QueriesIn]
  induction c <;> simp_all [liftStaticC, LoopQueriesIn]

private theorem lq_elimDyn {O : Ops sSig} (L : PureOpLift ℓ Pt O)
    {I : Iface sSig T} {U : I.Tag → Prop} {Γ t} (c : Comp (dynExtOps O) I Γ t) :
    LoopQueriesIn U (elimDynComp L c) ↔ LoopQueriesIn U c := by
  have hq : ∀ {Γ t} (c : Comp (dynExtOps O) I Γ t), QueriesIn U (elimDynComp L c) ↔ QueriesIn U c :=
    fun c => by induction c <;> simp_all [elimDynComp, QueriesIn]
  induction c <;> simp_all [elimDynComp, LoopQueriesIn]

private theorem lq_pureAux {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂} (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (hS : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s)) (hQ : ∀ g, LQ0 (M.queryMacro g))
    {Γ t} (c : Comp O₁ I₁ Γ t) (h : LQ0 c) : LQ0 (compilePureAuxComp M c) := by
  have hq : ∀ {Γ t} (c : Comp O₁ I₁ Γ t), QueriesIn (fun _ => False) c →
      QueriesIn (fun _ => False) (compilePureAuxComp M c) := fun c hc => by
    induction c with
    | sample s _ => exact ⟨trivial, (qi_ren _ _).2 (hS s)⟩
    | query _ _ => exact nomatch hc
    | _ => simp_all [compilePureAuxComp, QueriesIn]
  induction c with
  | sample s _ => exact ⟨trivial, .of_queriesIn ((qi_ren _ _).2 (hS s))⟩
  | query g _ => exact ⟨trivial, (lq_ren _ _).2 (hQ g)⟩
  | ret _ | bind _ _ | ite _ _ _ | caseOpt _ _ _ | caseSum _ _ _ =>
      simp_all [compilePureAuxComp, LoopQueriesIn]
  | iter _ _ b | findM _ _ b | anyM _ _ b | mapM _ _ b | consumeFirstM _ _ b _
  | foldM _ _ _ b => exact hq b h

private theorem rlq_pureAux {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
    {auxT rIn₂ aIn₂ aOut₂ out₂ : Ty S₂} {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT)
    (A : PureAuxAdapters M.fSort O₂ C₁ C₂ auxT rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
    (hS : ∀ s, QueriesIn (fun _ => False) (M.sampMacro s)) (hQ : ∀ g, LQ0 (M.queryMacro g))
    (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁) (hR : RLQ0 R) :
    RLQ0 (compilePureAuxRed M A R) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [compilePureAuxRed, LoopQueriesIn, Comp.wkTop2, Comp.wkTop3]
     exact ⟨trivial, trivial, trivial, (lq_ren _ _).2
       (lq_pureAux M hS hQ _ (by first | exact hR.1 | exact hR.2.1 | exact hR.2.2)), trivial⟩)

private theorem rlq_guard {S : Sig} {O : Ops S} {I : Iface S T} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (P : Prop) [Decidable P] (R : CostedReduction O I G Cd rIn aIn aOut out)
    (aDef : Expr O [] aIn) (rDef : Expr O [] Cd.R) (outDef : Expr O [] out) (hR : RLQ0 R) :
    RLQ0 (guardRed P R aDef rDef outDef) := by
  dsimp only [guardRed]; split_ifs <;> [exact hR; exact ⟨trivial, trivial, trivial⟩]

private theorem rlq_elimDyn {O : Ops sSig} (L : PureOpLift ℓ Pt O)
    {I : Iface sSig T} {Cd : GameCodec sSig G} {aIn aOut out : Ty sSig} {U : I.Tag → Prop}
    {R : CostedReduction (dynExtOps O) I G Cd .unit aIn aOut out} (hR : RedLoopQueriesIn U R) :
    RedLoopQueriesIn U (elimDynRed L R) :=
  ⟨⟨trivial, trivial, (lq_ren _ _).2 ((lq_elimDyn L _).2 hR.1), trivial⟩,
   ⟨trivial, trivial, trivial, (lq_ren _ _).2 ((lq_elimDyn L _).2 hR.2.1), trivial⟩,
   ⟨trivial, trivial, trivial, (lq_ren _ _).2 ((lq_elimDyn L _).2 hR.2.2)⟩⟩

private theorem rlq_dynSingle {O₂ : Ops sSig} {I₂ : Iface sSig T}
    {C₂ : GameCodec sSig G} {aIn₂ aOut₂ out₂ : Ty sSig} {U : I₂.Tag → Prop}
    (R₀ : CostedReduction O₂ I₂ G C₂ .unit aIn₂ aOut₂ out₂) (hR : RedLoopQueriesIn U R₀) :
    RedLoopQueriesIn U (dynFig8SingleRed R₀) := by
  have hInit : ∀ {t} (c : Comp O₂ I₂ [.unit] t), LoopQueriesIn U c → LoopQueriesIn U (dynPureAuxInit c) := by
    intro t c hc
    have hDef : LoopQueriesIn U (Comp.bind (.ret (.snd .v0))
        (c.renameM (fun _ v => match v with | .zero => .zero)) :
        Comp O₂ I₂ [dynInTy (ℓ := ℓ) (Pt := Pt) .unit] t) :=
      ⟨trivial, (lq_ren _ c).2 hc⟩
    cases c with
    | bind c₁ _ =>
      cases c₁ with
      | ret _ => dsimp only [dynPureAuxInit]; unfold dynPureAuxBind; split
                 · exact ⟨trivial, trivial, (lq_ren _ _).2 hc.2⟩
                 · exact hDef
      | _ => exact hDef
    | _ => exact hDef
  exact ⟨hInit R₀.init hR.1, hR.2.1, hR.2.2⟩

private theorem rlq_dummyFs [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    RLQ0 (dummyFsStage2AtomicProgExt ℓ C Dh encPt encT lam) := by
  dsimp only [dummyFsStage2AtomicProgExt]; apply rlq_guard
  refine ⟨?_, ?_, ?_⟩ <;>
    (dsimp only [compilePureAuxRedLift, Comp.wkTop2, Comp.wkTop3, LoopQueriesIn]
     exact ⟨trivial, trivial, trivial,
       (lq_ren _ _).2 ((lq_liftStatic _).2 (by simp [LoopQueriesIn])), trivial⟩)

private theorem rlq_coinBranch [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) (B0 : ℕ) (R₁ R₂) (h₁ : RLQ0 R₁) (h₂ : RLQ0 R₂) :
    RLQ0 (ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 R₁ R₂) := by
  unfold ckaCoinBranchDFRed coinBranchRed
  exact ⟨⟨trivial, ⟨(lq_ren _ _).2 h₁.1, trivial⟩, ⟨(lq_ren _ _).2 h₂.1, trivial⟩⟩,
    ⟨⟨(lq_ren _ _).2 h₁.2.1, trivial⟩, ⟨(lq_ren _ _).2 h₂.2.1, trivial⟩⟩,
    ⟨(lq_ren _ _).2 h₁.2.2, (lq_ren _ _).2 h₂.2.2⟩⟩

end Structural

/-! ## §2. Engine & FS Multi-Session Source Proofs (`HooksNoLoopQ`) -/

section EngineDFModular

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
local notation "LQ0" => LoopQueriesIn (fun _ => False)
local notation "RLQ0" => RedLoopQueriesIn (fun _ => False)

private structure HooksNoLoopQ {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface SCKA (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty SCKA}
    (hk : HooksC OCKA I' γvT svT ssvT rsvT hsT) : Prop where
  ss : ∀ {Γ'} h ctx p t γ σ r, LQ0 (hk.startSend (Γ' := Γ') h ctx p t γ σ r)
  sr : ∀ {Γ'} h ctx p t γ σ tn, LQ0 (hk.startRecv (Γ' := Γ') h ctx p t γ σ tn)
  fs : ∀ {Γ'} h ctx p t v hdr m pair, LQ0 (hk.fsSend (Γ' := Γ') h ctx p t v hdr m pair)
  fr : ∀ {Γ'} h ctx p t v hdr ct rec_, LQ0 (hk.fsRecv (Γ' := Γ') h ctx p t v hdr ct rec_)
  cm : ∀ {Γ'} h ctx p old new, LQ0 (hk.commit (Γ' := Γ') h ctx p old new)
  rv : ∀ {Γ'} h ctx p st, LQ0 (hk.reveal (Γ' := Γ') h ctx p st)

section HooksComb

variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ₀ CCoins T₀ I₀ KR RSt K₀ SS RS M₀ E₀)}
  {hk : HooksC (ckaOps ckaIA ckaIB ckaS ckaR pI pU fsIS fsIR fsS fsR eqT eqI eqM eqE lam₀ dE)
    I' γvT svT ssvT rsvT hsT}

private theorem lq_vSendC (hh : HooksNoLoopQ hk) {Γ'} (h ctx p s m pair r) :
    LQ0 (vSendC hk (Γ' := Γ') h ctx p s m pair r) := by
  dsimp only [vSendC, vSendStep1C, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨trivial, ⟨⟨hh.ss _ _ _ _ _ _ _, trivial, trivial⟩, trivial⟩⟩,
    trivial, trivial, hh.fs _ _ _ _ _ _ _ _, trivial, trivial⟩⟩

private theorem lq_vRecvC (hh : HooksNoLoopQ hk) {Γ'} (h ctx p s c rec_) :
    LQ0 (vRecvC hk (Γ' := Γ') h ctx p s c rec_) := by
  dsimp only [vRecvC, vRecvStep1C, LoopQueriesIn]
  exact ⟨trivial, trivial,
    ⟨⟨trivial, ⟨⟨trivial, hh.sr _ _ _ _ _ _ _, trivial, trivial, trivial⟩, trivial⟩⟩,
      trivial, trivial, trivial, hh.fr _ _ _ _ _ _ _ _, trivial, trivial, trivial⟩⟩

private theorem lq_deliverEC (hh : HooksNoLoopQ hk) (L maxSkip : ℕ) (cfg : ConfigEC OCKA)
    {Γ'} (es arg) : LQ0 (deliverEC hk L maxSkip cfg (Γ' := Γ') es arg) := by
  dsimp only [deliverEC, commitEC, LoopQueriesIn]
  exact ⟨trivial, trivial, trivial, lq_vRecvC hh _ _ _ _ _ _, trivial, trivial,
    ⟨trivial, hh.cm _ _ _ _ _, trivial, trivial⟩, trivial, trivial⟩

private theorem lq_injectECGen (hh : HooksNoLoopQ hk) (b1 : Bool) (L Δ qep tStar : ℕ)
    (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LQ0 (injectECGen b1 hk L Δ qep tStar cfg (Γ' := Γ') es arg) := by
  cases b1 <;> dsimp only [injectECGen, injectEC, injectECB1, commitEC, LoopQueriesIn] <;>
    exact ⟨trivial, trivial, lq_vRecvC hh _ _ _ _ _ _, trivial, trivial, trivial,
      ⟨⟨trivial, hh.cm _ _ _ _ _, trivial, trivial⟩, trivial, trivial⟩, trivial⟩

private theorem lq_deliverForgeECGen (hh : HooksNoLoopQ hk) (b1 : Bool) (L Δ qep tStar : ℕ)
    (cfg : ConfigEC OCKA) {Γ'} (es arg) :
    LQ0 (deliverForgeECGen b1 hk L Δ qep tStar cfg (Γ' := Γ') es arg) := by
  cases b1 <;> dsimp only [deliverForgeECGen, deliverForgeEC, deliverForgeECB1, commitEC, LoopQueriesIn] <;>
    exact ⟨trivial, trivial, trivial, trivial, lq_vRecvC hh _ _ _ _ _ _, trivial, trivial, trivial,
      ⟨⟨trivial, hh.cm _ _ _ _ _, trivial, trivial⟩, trivial, trivial⟩, trivial⟩

local macro "close_impl_ec" hh:term "," L:term "," Δ:term "," qep:term "," ms:term "," cfg:term ","
    b1:term "," tS:term : tactic =>
  `(tactic| exact ⟨trivial, ⟨⟨trivial, ⟨⟨⟨⟨⟨trivial, trivial, trivial, trivial,
    lq_vSendC $hh _ _ _ _ _ _ _, trivial, trivial⟩, trivial⟩,
    ⟨⟨trivial, trivial, trivial, trivial, trivial, lq_vSendC $hh _ _ _ _ _ _ _,
      trivial, trivial⟩, trivial⟩⟩,
    lq_deliverEC $hh $L $ms $cfg _ _, trivial⟩,
    lq_injectECGen $hh $b1 $L $Δ $qep $tS $cfg _ _, trivial⟩,
    ⟨⟨trivial, trivial, trivial, ($hh).rv _ _ _ _, trivial, trivial⟩, trivial⟩⟩, trivial⟩,
    lq_deliverForgeECGen $hh $b1 $L $Δ $qep $tS $cfg _ _, trivial⟩)

private theorem lq_implPaper (hh : HooksNoLoopQ hk) (L Δ qep maxSkip : ℕ) (cfg : ConfigEC OCKA)
    (π : Policy) {Γ'} (es q) : LQ0 (implECDFPaper hk L Δ qep maxSkip cfg π (Γ' := Γ') es q) := by
  dsimp only [implECDFPaper, implECPaper, transmitEC, challEC, corrECPaper, LoopQueriesIn]
  close_impl_ec hh, L, Δ, qep, maxSkip, cfg, false, 0

private theorem lq_implShifted (hh : HooksNoLoopQ hk) (b1 : Bool) (L l Δ qep maxSkip tStar : ℕ)
    (cfg : ConfigEC OCKA) (π : Policy) {Γ'} (es q) :
    LQ0 (implECDFShiftedPaperGen b1 hk L l Δ qep maxSkip tStar cfg π (Γ' := Γ') es q) := by
  dsimp only [implECDFShiftedPaperGen, implECShiftedPaperGen, transmitEC, challEC,
    corrECShiftedPaper, LoopQueriesIn]
  close_impl_ec hh, L, Δ, qep, maxSkip, cfg, b1, tStar

end HooksComb

section FsSources

variable {sampKR : ProbComp KR} {sampKC : ProbComp KC}
  {sampCCoins : ProbComp CCoins} {sampI : ProbComp I₀} {sampK : ProbComp K₀}

set_option quotPrecheck false in
local notation "withCka" f:arg =>
  f (KC := KC) (Γ := Γ₀) (CCoins := CCoins) (T := T₀) (I := I₀) (KR := KR) (RSt := RSt)
    (K := K₀) (SS := SS) (RS := RS) (M := M₀) (E := E₀) (ckaInitA := ckaIA) (ckaInitB := ckaIB)
    (ckaSend := ckaS) (ckaReceive := ckaR) (prngInit := pI) (prngUp := pU)
    (fsInitSender := fsIS) (fsInitReceiver := fsIR) (fsSend := fsS) (fsReceive := fsR)
    (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE) (lam := lam₀) (defaultE := dE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins) (sampI := sampI)
    (sampK := sampK)

private theorem hooksFs_noLoopQ (L B Δcka : ℕ) (mo : Mode) (gMain la : Bool) :
    HooksNoLoopQ ((withCka hooksFSMultiC) L B Δcka mo gMain la) where
  ss _ _ _ _ _ _ _ := by
    simp only [hooksFSMultiC, fsMultiStartSendC, rootFSMultiC, lookupMultiFC, LoopQueriesIn, and_self]
  sr _ _ _ _ _ _ _ := by
    simp only [hooksFSMultiC, fsMultiStartRecvC, lookupMultiFC, LoopQueriesIn, and_self]
  fs _ _ _ _ _ _ _ _ := by
    cases la <;> simp only [hooksFSMultiC, fsMultiFsSendC, Bool.false_eq_true, ↓reduceIte,
      LoopQueriesIn, and_self]
  fr _ _ _ _ _ _ _ _ := by
    cases la <;> simp only [hooksFSMultiC, fsMultiFsRecvC, Bool.false_eq_true, ↓reduceIte,
      LoopQueriesIn, and_self]
  cm _ _ _ _ _ := by simp only [hooksFSMultiC, fsMultiCommitC, LoopQueriesIn]
  rv _ _ _ _ := by
    cases la <;> simp only [hooksFSMultiC, fsMultiRevealC, rangeListC, Bool.false_eq_true,
      ↓reduceIte, LoopQueriesIn, QueriesIn, and_self]

private theorem rlq_fsShifted (L B Δcka qep maxSkip l tStar : ℕ) (authH la : Bool) :
    RLQ0 ((withCka redFSAuthDFShiftedPaperMultiGenProg) L B Δcka qep maxSkip l tStar authH la) :=
  ⟨by simp only [redFSAuthDFShiftedPaperMultiGenProg, initFSMultiEStateC, rootFSMultiC,
        lookupMultiFC, LoopQueriesIn, and_self],
   by exact lq_implShifted (hooksFs_noLoopQ L B Δcka ⟨authH, some (l - 1), tStar⟩ false la)
        _ L l (2 + Δcka) qep maxSkip tStar _ _ _ _,
   trivial⟩

private theorem rlq_fsPaper (L B Δcka qep maxSkip : ℕ) (la : Bool) (tL : Option ℕ) (t : ℕ) :
    RLQ0 ((withCka redFSAuthDFPaperMultiProg) L B Δcka qep maxSkip la tL t) :=
  ⟨by simp only [redFSAuthDFPaperMultiProg, initFSMultiEStateC, rootFSMultiC, lookupMultiFC,
        LoopQueriesIn, and_self],
   by exact lq_implPaper (hooksFs_noLoopQ L B Δcka ⟨true, tL, t⟩ false la)
        L (2 + Δcka) qep maxSkip _ _ _ _,
   trivial⟩

private theorem rlq_fsBucket (L B Δcka Δbucket qep maxSkip : ℕ) (gMain la : Bool)
    (tL : Option ℕ) (par : Bool) :
    RLQ0 ((withCka redFSAuthDFPaperMultiBucketModeProgGen)
      L B Δcka Δbucket qep maxSkip gMain la tL par) := by
  have hh : HooksNoLoopQ
      ((withCka hooksFSMultiDFBucketPaperModeC) L B Δcka Δbucket qep gMain tL par la) :=
    { ss := fun _ _ _ _ _ _ _ => by
        simp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperStartSendC,
          rootFSMultiDFBucketPaperC, lookupMultiDFBucketFC, LoopQueriesIn, and_self]
      sr := fun _ _ _ _ _ _ _ => by
        cases gMain <;> simp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperModeStartRecvC,
          fsMultiDFBucketPaperMainStartRecvC, fsMultiDFBucketPaperStartRecvC, lookupMultiDFBucketFC,
          Bool.false_eq_true, ↓reduceIte, LoopQueriesIn, and_self]
      fs := fun _ _ _ _ _ _ _ _ => by
        simp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketFsSendC, LoopQueriesIn, and_self]
      fr := fun _ _ _ _ _ _ _ _ => by
        simp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketPaperFsRecvC, LoopQueriesIn, and_self]
      cm := fun _ _ _ _ _ => by
        simp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketCommitC, LoopQueriesIn]
      rv := fun _ _ _ _ => by
        cases gMain <;> simp only [hooksFSMultiDFBucketPaperModeC, fsMultiDFBucketModeRevealC,
          fsMultiDFBucketForgedHdrRevealC, fsMultiDFBucketRevealC, rangeListC, Bool.false_eq_true,
          ↓reduceIte, LoopQueriesIn, QueriesIn, and_self] }
  refine ⟨by simp only [redFSAuthDFPaperMultiBucketModeProgGen, initFSMultiDFBucketPaperEStateC,
        rootFSMultiDFBucketPaperC, lookupMultiDFBucketFC, LoopQueriesIn, and_self], ?_,
    by simp only [redFSAuthDFPaperMultiBucketModeProgGen, LoopQueriesIn, and_self]⟩
  dsimp only [redFSAuthDFPaperMultiBucketModeProgGen, bucketModeHandleDFPaperC, LoopQueriesIn]
  exact ⟨trivial, ⟨⟨⟨⟨⟨trivial, trivial, trivial, lq_vSendC hh _ _ _ _ _ _ _, trivial, trivial⟩,
      trivial⟩, lq_deliverEC hh L maxSkip _ _ _, trivial⟩,
      lq_injectECGen hh false L (2 + Δcka) qep 0 _ _ _, trivial⟩,
      trivial, hh.rv _ _ _ _, trivial, trivial⟩,
    lq_deliverForgeECGen hh false L (2 + Δcka) qep 0 _ _ _, trivial⟩

end FsSources
end EngineDFModular

/-! ## §3. Exported `R_re` `RedLoopQueriesIn` Theorems (`#53, #56, #59`) -/

section Exports

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "sBase" W:arg J:arg => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam J
local notation "reLQ" W:arg J:arg f:arg R:arg =>
  RedLoopQueriesIn (I := reSampI (sBase W J) f) (fun g => ¬ (g matches .inr (.inr _)))
    (reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam J (fig8ToSessOps K decT R)))
local notation:max "withF" f:arg => f C Dh encPt encT lam
local notation "RLQ0" => RedLoopQueriesIn (fun _ => False)

/-- **`#53` (`dynChallSimDF`) `R_re` challenger-freeness inside loops.** -/
theorem dynChallSimDF_re_loopQueriesIn (qep q : ℕ)
    (f : SampFn (sBase (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt))) :
    reLQ (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) f
      (dynChallSimDF (Pt := Pt) ℓ C K Dh encPt encT decT lam qep q) := by
  refine RedLoopQueriesIn.mono (by rintro (_ | (_ | _)) h <;> exact h) _
    (loopQueriesIn_reSampR_liftSessBaseRed_of_source (Fig8DFG Pt ℓ) (fig8SmIfaceDF ℓ Pt) f _ ?_)
  apply rlq_dynSingle
  rw [v1SessionRedsHaltedClamped_eq]; unfold clampSessionCostedReductionFamily
  split_ifs <;> (
    rw [v1SessionRedsHaltedRaw_eq]
    refine rlq_guard _ _ _ _ _
      (rlq_pureAux (smDFPureAuxBundle ℓ Pt C Dh encPt encT lam) _
        (fun s => by cases s <;> simp [smDFPureAuxBundle, smDFSampMacro, QueriesIn])
        (fun g => by cases g <;> simp [LoopQueriesIn]) _ ⟨⟨trivial, trivial⟩, ?_, trivial⟩)
    dsimp only [challSimDF'PaperProg, simHandleC'DFPaper, simTransmitC'DFPaper, simChallC'DFPaper,
      simDeliverCDF, simInjectCDF, simCorrCDFPaper, simDeliverForgeCDF, LoopQueriesIn]
    trivial)

theorem dynBFs_re_loopQueriesIn (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (f : SampFn (sBase (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))) :
    reLQ (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) f
      (dynBFs (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL t) := by
  refine loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _ (rlq_elimDyn _ ?_)
  have hRaw : ∀ qR qepR, RLQ0
      (redFSAuthDFCasePaperMultiAtomicProgExt ℓ C Dh encPt encT lam stage la j qR q qepR tL t) :=
    fun _ _ => by
      dsimp only [redFSAuthDFCasePaperMultiAtomicProgExt]; split_ifs <;> first
        | exact withF redLoopQueriesIn_false_compileFsMultiDFAtomicExt stage la _ _ _ _ _
            (rlq_fsShifted _ _ _ _ _ _ _ _ _)
        | exact withF redLoopQueriesIn_false_compileFsMultiDFAtomicExt stage la _ _ _ _ _
            (rlq_fsPaper _ _ _ _ _ _ _ _)
        | exact withF rlq_dummyFs
  dsimp only [dynBFsExt]; split_ifs
  · exact hRaw _ _
  · exact hRaw _ _
  · exact ⟨(lq_liftStatic _).2 trivial, (lq_liftStatic _).2 trivial, (lq_liftStatic _).2 trivial⟩

theorem dynBFsU_re_loopQueriesIn (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ)
    (par : Bool) (t : ℕ) (f : SampFn (sBase (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))) :
    reLQ (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt) f
      (dynBFsU (Pt := Pt) ℓ C Dh encPt encT lam qep q stage la j tL par t) := by
  refine loopQueriesIn_reSampR_liftSessBaseRed_fsHdr f _ (rlq_elimDyn _ ?_)
  have hRaw : ∀ qepR, RLQ0 (bFsURawExt ℓ C Dh encPt encT lam qepR q stage la j tL par t) :=
    fun _ => by
      dsimp only [bFsURawExt]; split_ifs <;> first
        | exact withF redLoopQueriesIn_false_compileFsMultiDFAtomicExt stage la _ _ _ _ _
            (rlq_coinBranch C Dh encPt encT defaultIdOf lam _ _ _
              (rlq_fsBucket _ _ _ _ _ _ _ _ _ _) (rlq_fsBucket _ _ _ _ _ _ _ _ _ _))
        | exact withF rlq_dummyFs
  dsimp only [dynBFsUExt]; split_ifs
  · exact hRaw _
  · exact hRaw _
  · exact ⟨(lq_liftStatic _).2 trivial, (lq_liftStatic _).2 trivial, (lq_liftStatic _).2 trivial⟩

end Exports

end Computational.Proofs.WordRAM.Session.OuterDFDynNoChalLoops
