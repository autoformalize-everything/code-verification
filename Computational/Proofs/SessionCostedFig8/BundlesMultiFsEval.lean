/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
import Computational.Proofs.LegacySpec.Session.StatementComposed
import Computational.Proofs.HeadlineV1.Stage2RouterHelpers
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.HybridInv
import Computational.Proofs.ReductionDsl.FSAEAD.HybridRedBase
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWire
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.E2E.SessionAuthQueries
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.ReductionDsl.AtomicTablesHonest
import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Var Env Expr Comp Ops Iface GameCodec CostedReduction
  UniformSamplerTag AtomicSort AtomicBaseUnif atomicBaseSamplers unifSamplers
  FSAEADTag atomicSig atomicFsOps atomicFig8Ops atomicSamplers
  coinOnlyBaseIface slotOtccaTargetIface fsaeadHeaderIface
  BV256 IdKey PlainT fig8HdrT fig8PubAdT lpubT wireSaltCtT lctT slotAdT
  fsSendStT fsRecvStT fsRrT
  salt32V salt32OfV wireSignalHdrOfV wireSignalHdrV lpubV lpubOfV
  wireSaltCtV wireSaltCtOfV lctV lctOfV fig8PubAdV fig8PubAdOfV
  slotAdOfV fsSendStV fsSendStOfV fsRecvStV fsRecvStOfV fsRrEnc fsRrDec
  iterM findML anyML mapML consumeFirstML foldML)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASamp)
open CryptoGames.PRFPRNG (prngSMCodec prngSMCodecDF fsaeadHeaderAdIface FSHdrTag)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState encBadMsg pubRedImpl withPub
  transmitQuery challengeQuery corruptSenderQuery corruptReceiverQuery deliverQuery injectQuery
  ReceiveResult)
open CryptoGames.FSAEAD.Costed (fsSig bt rrTy rrDecM rssTy rssDec fsStateSampleSort)
open CryptoGames.FSAEAD.Thm5 (hp HSt HState HInv SpecialOps DG genUpTo genN genStep multiKind kind
  multiDecIdx decIdx multiEncIdxWith encIdxWith multiReceiveH receiveH multiOraclesWith oraclesWith
  multiTransmitHWith transmitHWith multiChallengeHWith challengeHWith multiDeliverH deliverH
  multiInjectH injectH corruptSenderH corruptReceiverH senderKey reveal getH modifyH onH sampleH
  hInit slotLift slotLift_inl slotLift_inr slotLiftOtcca otOpsWith multiImplWith_inv
  qb_bind0 qb_bind_r qb_getH qb_modifyH qb_pure qb_genUpTo qb_multiEncIdx_at)
open CryptoGames.FSAEAD.Thm5.Costed (stTy encSt initHSE initHSE_eval liftP_withSamp
  samp_withSamp_inl prgIface_liftP otccaIface_liftP SampleIdealRel SpecialEncRel SpecialDecRel
  transmitBody_eval challengeBody_eval corruptSenderBody_eval deliverBody_eval injectBody_eval
  bind_congr')
open CryptoGames.AEAD.Costed (slotOtccaIface saltWireOps saltWireSig SaltWireSort slotAdTy lctTy
  wireTagTy slotKeySort libsignalAeadKeyIndexedAd wireOps)
open CryptoGames.OTCCA.Costed (otccaOps otccaIface idealSamplers OtccaTag)
open CryptoGames.AEADScheme (otccaSpec otEncBad)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lPubOf lChainPRG lAeadR lAeadK lIdeal SaltSlotSt slotSaltImpl slotSaltImplNF)
open CryptoGames.Ratchet.LibsignalInst.Costed (encSaltSlotSt slotSaltEncC slotSaltEncC_eval
  slotSaltDecC slotSaltDecC_false_eval slotSaltDecC_true_eval slotSaltImpl_support_length
  slotSaltImplNF_support_length)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt FsAdv pubToAD)
open CryptoVerification.E2E.Signed.SessionFS (fsSpec fsInit fsImpl fsSlotInit fsSlotImpl)
open CryptoVerification.E2E.Signed.SessionFSMix (lSessAdv)
open CryptoVerification.E2E.Signed.SessionWire (lWireSessAdv)
open CryptoVerification.E2E.Signed.SessionRouter (fwd lazyInit sessRedImpl)
open CryptoVerification.E2E.Signed.SessionQueries (fsEncQ qb_multiOraclesWith_step)
open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff MultiSessFsAdv MultiSessPubFsAdv
  multiSessPubToAD RouterAdvCompat)
open Computational.Proofs.HeadlineV1.Stage2RouterHelpers (lPubSessAdv lPubWireSessAdv
  pubToAD_lPubSessAdv_eq pubToAD_lPubWireSessAdv_eq wrapPubImpl wrapTrImpl)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (coinSimEquiv_liftP compilePureAuxRed
  compilePureAuxRed_coinSimEquiv PureAuxAdapters)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec lPubOfExpr
  lPubOfExpr_eval env_get_zero env_get_succ chainGenExpr_eval lIdeal_clamped_eq
  lAeadR_clamped_enc_eq lAeadR_clamped_dec_eq lAeadK_clamped_enc_eq lAeadK_clamped_dec_eq
  eqFig8PubAdExpr_eval eqSlotAdExpr_eval eqPlainExpr_eval eqWireSaltCtExpr_eval eqSaltExpr_eval
  aeadKEncExpr_eval aeadKDecExpr_eval aeadREncExpr_eval aeadRDecExpr_eval
  saltOfSlotAdExpr_eval lIdsExpr_eval lHeaderExpr_eval eqWireSignalHdrExpr_eval fitPlainExpr_eval
  sampleIdealComp_coinSimEquiv sampleMsgKeyComp_coinSimEquiv)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (CoinSimEquiv atomicShortB compilePureComp
  mapPureEnv compilePureExpr_eval compilePureComp_coinSimEquiv ValidCoinSim PureMacroBundle
  fsRrDec_fsRrEnc compCoinImpl simulateQ_compCoinImpl_run evalDistEq_simulateQ_liftP
  salt32OfV_salt32V wireSignalHdrOfV_wireSignalHdrV
  wireSaltCtOfV_wireSaltCtV wireSaltCtV_wireSaltCtOfV
  lpubV_lpubOfV lpubOfV_lpubV lctOfV_lctV lctV_lctOfV
  fig8PubAdOfV_fig8PubAdV fig8PubAdV_fig8PubAdOfV
  fsSendStOfV_fsSendStV fsSendStV_fsSendStOfV fsRecvStOfV_fsRecvStV fsRecvStV_fsRecvStOfV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy swBaseTy prgZeroMacroBundle
  multiMacroBundle slotSwMacroBundle hybToDen swToDen hybOpMacro swOpMacro)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA toDenCKA
  ckaToFig8Adapters ckaDFToFig8Adapters fig8SplitIn_eval fig8AdaptQ_eval_cka
  fig8AdaptR_eval_cka fig8AdaptQDF_eval_cka fig8AdaptRDF_eval_cka)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow
  sampBV256Atomic sampBV256Atomic_evalDistEq ckaOpMacro_eval)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (
  exprWk1 renEmpty renId1 renId2 renSwap2 renUnit2 envSwapFst2
  substQueryComp substQueryRed evalEnvMap exprWk1_eval
  stateT_run_lift substQueryComp_eval substQueryRed_eval
  liftFsExpr liftBaseSamp liftFsCoinComp liftFsSlotComp liftNoQuerySlotComp
  liftFsExpr_eval liftFsCoinComp_eval coinSimEquiv_liftP_pure
  coinSimEquiv_liftP_bind_of_support coinSimEquiv_liftP_map_bind_of_support
  hybSessStTy saltSlotStAtomTy initHybSessStExpr realTrStep realChStep realCsStep realCrStep
  realDlStep realIjStep slotOtccaImpl slotSessStTy liftSlotHybStep
  slotTrStep slotChStep slotCsStep slotCrStep slotDlStep slotIjStep
  routerStTy initRouterStExpr ensureSessInit initRealSessComp initSlotSessComp
  mapRrWithPubExpr runLazyPubSess toFsTag routerQueryMacro fsaeadMultiAtomicIface
  fsMultiPureAuxBundle compileFsMultiAtomic compileFsMultiDFAtomic)

namespace Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval

section RouterDSL

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "IfaceF" => (fsaeadHeaderIface ℓ Pt)
local notation "AeadRC" => (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
local notation "AeadRP" => (lAeadR C protoSignalCodec ℓ encT idOf)
local notation "IdealC" => (lIdeal C clampedProtoSignalCodec ℓ encT)
local notation "IdealP" => (lIdeal C protoSignalCodec ℓ encT)
local notation "CPrg" => (lChainPRG C.F)
local notation "HybToV" => (toVal (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (hybToDen (Pt := Pt) (ℓ := ℓ)))
local notation "SwToV" => (toVal (swBaseTy (Pt := Pt) (ℓ := ℓ)) (swToDen (Pt := Pt) (ℓ := ℓ)))
local notation "CkaToV" => (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt))
local notation "FsEncBadP" =>
  (encBadMsg (SS := RatchetSenderState (BitVec 256))
    (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (AD := Header Pt) (C := ℕ × LCt)
    (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB (Prod.fst m)))
local notation "OtEncBadP" =>
  (otEncBad (M := Plain ℓ) (C := LCt)
    (fun ia : ℕ × (Header Pt × LibsignalMsgPublicPart) => atomicShortB (Prod.snd (Prod.snd ia))))

abbrev FsPubSpec :=
  CryptoGames.FSAEAD.spec
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev FsSpecP :=
  fsSpec (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCt
private abbrev HStP :=
  HSt (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCt
private abbrev OtccaSpecP :=
  unifSpec + otccaSpec
    (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt
private abbrev PubRedP :=
  pubRedImpl (SS := RatchetSenderState (BitVec 256))
    (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (AD := Header Pt) (M := Plain ℓ)
    (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2)
private abbrev MultiHdrIfaceS (sampBV : ProbComp (BitVec 256)) :=
  fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    sampBV sampBV sampBV ($ᵗ Pt) sampBV

private theorem renEmpty_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I [] t) (ρ : Env Γ) :
    (c.renameM renEmpty).eval ρ = c.eval .nil :=
  c.renameM_eval (fun _ v => nomatch v)

private theorem renId1_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a : Ty S} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I [a] t) (x : a.denote) (ρ : Env Γ) :
    (c.renameM renId1).eval (.cons x ρ) = c.eval (.cons x .nil) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl)

private theorem renId2_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I [a, b] t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (c.renameM renId2).eval (.cons x (.cons y ρ)) = c.eval (.cons x (.cons y .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem renUnit2_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I [.unit, a] t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (c.renameM renUnit2).eval (.cons x (.cons y (.cons () ρ))) =
      c.eval (.cons () (.cons x .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem renSwap2_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {a b : Ty S} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I [a, b] t) (y : b.denote) (x : a.denote) (ρ : Env Γ) :
    (c.renameM renSwap2).eval (.cons y (.cons x ρ)) = c.eval (.cons x (.cons y .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem coinSimEquiv_simulateQ_run {κ ι σ₁ α : Type}
    {G : OracleSpec.{0, 0} κ} {T : OracleSpec.{0, 0} ι}
    (fwdU : (n : ℕ) → OracleComp T (Fin (n + 1)))
    (h : QueryImpl (unifSpec + G) (StateT σ₁ (OracleComp T)))
    (hInl : ∀ (n : ℕ) (s₁ : σ₁), (h (.inl n)).run s₁ = (fwdU n >>= fun u => pure (u, s₁)))
    {oa₁ oa₂ : OracleComp (unifSpec + G) α}
    (hoa : CoinSimEquiv (fun n => query (spec := unifSpec + G) (.inl n)) oa₁ oa₂) (s₁ : σ₁) :
    CoinSimEquiv fwdU ((simulateQ h oa₁).run s₁) ((simulateQ h oa₂).run s₁) := ⟨by
  intro σ₂ impl himpl s₂
  have hv : ValidCoinSim (fun n => query (spec := unifSpec + G) (.inl n)) (compCoinImpl h impl) :=
    ⟨fun n ⟨s₁', s₂'⟩ => by
      rw [simulateQ_HasQuery_query]
      change ((simulateQ impl ((h (.inl n)).run s₁')).run s₂' >>= fun z => pure (z.1.1, (z.1.2, z.2))) =ᵈ _
      rw [hInl n s₁', simulateQ_bind, StateT.run_bind]
      refine (((himpl.coin_eq n s₂').bind fun _ => by
        simp only [simulateQ_pure, StateT.run_pure]; exact EvalDistEq.rfl).bind fun _ => EvalDistEq.rfl).trans ?_
      simp only [bind_assoc, pure_bind]; exact EvalDistEq.rfl⟩
  rw [simulateQ_compCoinImpl_run h impl oa₁ s₁ s₂, simulateQ_compCoinImpl_run h impl oa₂ s₁ s₂]
  exact (hoa.run_eq _ hv (s₁, s₂)).map _⟩

private lemma simulateQ_liftP_of_fwdU {S₁ S₂ : Sig} {ι₁ ι₂ σ : Type}
    {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂}
    (I₁ : Iface S₁ T₁) (I₂ : Iface S₂ T₂) (impl : QueryImpl T₁ (StateT σ (OracleComp T₂)))
    (hfwd : ∀ n st, (simulateQ impl (I₁.fwdU n)).run st = (I₂.fwdU n >>= fun u => pure (u, st)))
    {α : Type} (p : ProbComp α) (st : σ) :
    (simulateQ impl (I₁.liftP p)).run st = (I₂.liftP p >>= fun a => pure (a, st)) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp only [Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind n _ ih =>
    simp only [Iface.liftP, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    change ((simulateQ impl (I₁.fwdU n)).run st >>= fun q => (simulateQ impl (I₁.liftP _)).run q.2) = _
    rw [hfwd n st]; simp only [bind_assoc, pure_bind]; exact bind_congr ih

private theorem ensureSessInit_coinSimEquiv {sTy : Ty SigA} {σ : Type}
    (encS : σ → sTy.denote) (init : ProbComp σ) (mkInit : Comp OpsF IfaceF [] sTy)
    (hInit : CoinSimEquiv (IfaceF).fwdU (mkInit.eval .nil) ((IfaceF).liftP (encS <$> init)))
    (os : Option σ) :
    CoinSimEquiv (IfaceF).fwdU
      ((ensureSessInit ℓ Pt C Dh encPt encT lam mkInit).eval (.cons (os.map encS) .nil))
      ((IfaceF).liftP (encS <$> (match os with | some s => pure s | none => init))) := by
  cases os with
  | none =>
    dsimp only [ensureSessInit, Option.map, Comp.eval, Expr.eval, Env.get]
    rw [renEmpty_eval]; exact hInit
  | some s =>
    dsimp only [ensureSessInit, Option.map, Comp.eval, Expr.eval, Env.get]
    rw [map_pure]; exact coinSimEquiv_liftP_pure IfaceF (encS s)

omit [SampleableType Pt] in
private theorem mapRrWithPubExpr_eval {Γ : List (Ty SigA)}
    (optRrE : Expr OpsF Γ (.opt (fsRrT PlainT))) (pubE : Expr OpsF Γ lpubT) (ρ : Env Γ)
    (optRr : Option (ReceiveResult (Plain ℓ))) (p : LibsignalMsgPublicPart)
    (hrr : optRrE.eval ρ = optRr.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := PlainT) id))
    (hp : pubE.eval ρ = lpubV (ℓ := ℓ) (Pt := Pt) p) :
    (mapRrWithPubExpr ℓ Pt C Dh encPt encT lam optRrE pubE).eval ρ =
      (optRr.map (withPub p)).map
        (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          fun (p', m) => (lpubV (ℓ := ℓ) (Pt := Pt) p', m)) := by
  dsimp only [mapRrWithPubExpr, Expr.eval]; rw [hrr]
  rcases optRr with _ | (⟨⟩ | ⟨_, _ | _⟩) <;> try rfl
  simp only [Option.map, fsRrEnc, withPub, Env.get, exprWk1_eval, hp, id_eq]

omit [DecidableEq Pt] [Zero Pt] in
private theorem pubRedImpl_lazyInit_step {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl (FsSpecP ℓ Pt) (StateT σ ProbComp)) (endedPub : Bool) (os : Option σ) :
    (∀ hdr pv m, (simulateQ (fwd (lazyInit init impl))
        ((PubRedP ℓ Pt ((IfaceF).enc .tr (hdr, (pv, m)))).run endedPub)).run os =
      ((match os with | some s => pure s | none => init) >>= fun s0 =>
        (impl (.inl (.inl (.inl (.inl (.inl ((hdr, lpubOfV pv), m))))))).run s0 >>=
          fun r => pure ((r.1, endedPub), some r.2))) ∧
    (∀ hdr pv0 m0 pv1 m1, (simulateQ (fwd (lazyInit init impl))
        ((PubRedP ℓ Pt ((IfaceF).enc .ch (hdr, ((pv0, m0), (pv1, m1))))).run endedPub)).run os =
      ((match os with | some s => pure s | none => init) >>= fun s0 =>
        (impl (.inl (.inl (.inl (.inl (.inr ((hdr, lpubOfV pv0), m0, m1))))))).run s0 >>=
          fun r => pure ((r.1, endedPub), some r.2))) ∧
    ((simulateQ (fwd (lazyInit init impl)) ((PubRedP ℓ Pt ((IfaceF).enc .cs ())).run endedPub)).run os =
      ((match os with | some s => pure s | none => init) >>= fun s0 =>
        (impl (.inl (.inl (.inl (.inr ()))))).run s0 >>= fun r => pure ((r.1, endedPub), some r.2))) ∧
    ((simulateQ (fwd (lazyInit init impl)) ((PubRedP ℓ Pt ((IfaceF).enc .cr ())).run endedPub)).run os =
      ((match os with | some s => pure s | none => init) >>= fun s0 =>
        (impl (.inl (.inl (.inr ())))).run s0 >>=
          fun r => pure ((r.1, if r.1.isSome then true else endedPub), some r.2))) ∧
    (∀ hdr cv p, lPubOf protoSignalCodec (lctOfV cv).2 = some p →
      (simulateQ (fwd (lazyInit init impl)) ((PubRedP ℓ Pt ((IfaceF).enc .dl (hdr, cv))).run endedPub)).run os =
        ((match os with | some s => pure s | none => init) >>= fun s0 =>
          (impl (.inl (.inr ((hdr, p), lctOfV cv)))).run s0 >>=
            fun r => pure ((r.1.map (withPub p), endedPub), some r.2))) ∧
    (∀ hdr cv p, lPubOf protoSignalCodec (lctOfV cv).2 = some p →
      (simulateQ (fwd (lazyInit init impl)) ((PubRedP ℓ Pt ((IfaceF).enc .ij (hdr, cv))).run endedPub)).run os =
        ((match os with | some s => pure s | none => init) >>= fun s0 =>
          (impl (.inr ((hdr, p), lctOfV cv))).run s0 >>=
            fun r => pure ((r.1.map (withPub p), endedPub), some r.2))) := by
  refine ⟨fun _ _ _ => ?_, fun _ _ _ _ _ => ?_, ?_, ?_, fun _ _ _ hp => ?_, fun _ _ _ hp => ?_⟩
  · cases os <;> simp [fsaeadHeaderIface, pubRedImpl,
      transmitQuery, StateT.run_lift, map_eq_bind_pure_comp]
  · cases os <;> simp [fsaeadHeaderIface, pubRedImpl,
      challengeQuery, StateT.run_lift, map_eq_bind_pure_comp]
  · cases os <;> simp [fsaeadHeaderIface, pubRedImpl,
      corruptSenderQuery, StateT.run_lift, map_eq_bind_pure_comp]
  · cases os <;> (
      simp [fsaeadHeaderIface, pubRedImpl,
        corruptReceiverQuery, StateT.run_lift, map_eq_bind_pure_comp]
      try exact bind_congr fun _ => bind_congr fun ⟨r1, _⟩ => by cases r1 <;> simp
      try exact bind_congr fun ⟨r1, _⟩ => by cases r1 <;> simp)
  · cases os <;> simp [fsaeadHeaderIface, pubRedImpl,
      deliverQuery, hp, StateT.run_lift, map_eq_bind_pure_comp]
  · cases os <;> simp [fsaeadHeaderIface, pubRedImpl,
      injectQuery, hp, StateT.run_lift, map_eq_bind_pure_comp]

private theorem runLazyPubSess_coinSimEquiv {sTy : Ty SigA} {σ : Type}
    (encS : σ → sTy.denote) (Inv : σ → Prop) (init : ProbComp σ)
    (impl : QueryImpl (FsSpecP ℓ Pt) (StateT σ ProbComp))
    (mkInit : Comp OpsF IfaceF [] sTy)
    (trS : Comp OpsF IfaceF [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy))
    (chS : Comp OpsF IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy))
    (csS : Comp OpsF IfaceF [.unit, sTy] (.prod (.opt fsSendStT) sTy))
    (crS : Comp OpsF IfaceF [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy))
    (dlS ijS : Comp OpsF IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (g : FSAEADTag) (payload : ((IfaceF).dom g).denote) (endedPub : Bool) (os : Option σ)
    (hInit : CoinSimEquiv (IfaceF).fwdU (mkInit.eval .nil) ((IfaceF).liftP (encS <$> init)))
    (hInitInv : ∀ s ∈ support init, Inv s) (hos : ∀ s, os = some s → Inv s)
    (hTr : ∀ (hdr : Header Pt) (pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) (m : Plain ℓ),
      g = .tr → HEq payload (hdr, (pv, m)) → ∀ s, Inv s →
        CoinSimEquiv (IfaceF).fwdU (trS.eval (.cons ((hdr, pv), m) (.cons (encS s) .nil)))
          ((IfaceF).liftP (Prod.map (Option.map lctV) encS <$>
            (impl (.inl (.inl (.inl (.inl (.inl ((hdr, lpubOfV pv), m))))))).run s)))
    (hCh : ∀ (hdr : Header Pt) (pv0 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) (m0 : Plain ℓ)
        (pv1 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote) (m1 : Plain ℓ),
      g = .ch → HEq payload (hdr, ((pv0, m0), (pv1, m1))) → ∀ s, Inv s →
        CoinSimEquiv (IfaceF).fwdU (chS.eval (.cons ((hdr, pv0), (m0, m1)) (.cons (encS s) .nil)))
          ((IfaceF).liftP (Prod.map (Option.map lctV) encS <$>
            (impl (.inl (.inl (.inl (.inl (.inr ((hdr, lpubOfV pv0), m0, m1))))))).run s)))
    (hCs : g = .cs → ∀ s, Inv s →
      CoinSimEquiv (IfaceF).fwdU (csS.eval (.cons () (.cons (encS s) .nil)))
        ((IfaceF).liftP (Prod.map (Option.map fsSendStV) encS <$>
          (impl (.inl (.inl (.inl (.inr ()))))).run s)))
    (hCr : g = .cr → ∀ s, Inv s →
      CoinSimEquiv (IfaceF).fwdU (crS.eval (.cons () (.cons (encS s) .nil)))
        ((IfaceF).liftP (Prod.map (Option.map fun (ss, rs) => (fsSendStV ss, fsRecvStV rs)) encS <$>
          (impl (.inl (.inl (.inr ())))).run s)))
    (hDl : ∀ (hdr : Header Pt) (cv : (lctT (ℓ := ℓ) (Pt := Pt)).denote) (p : LibsignalMsgPublicPart),
      g = .dl → HEq payload (hdr, cv) → lPubOf protoSignalCodec (lctOfV cv).2 = some p →
        ∀ s, Inv s →
          CoinSimEquiv (IfaceF).fwdU (dlS.eval (.cons ((hdr, lpubV p), cv) (.cons (encS s) .nil)))
            ((IfaceF).liftP (Prod.map (Option.map (fsRrEnc (msgT := PlainT) id)) encS <$>
              (impl (.inl (.inr ((hdr, p), lctOfV cv)))).run s)))
    (hIj : ∀ (hdr : Header Pt) (cv : (lctT (ℓ := ℓ) (Pt := Pt)).denote) (p : LibsignalMsgPublicPart),
      g = .ij → HEq payload (hdr, cv) → lPubOf protoSignalCodec (lctOfV cv).2 = some p →
        ∀ s, Inv s →
          CoinSimEquiv (IfaceF).fwdU (ijS.eval (.cons ((hdr, lpubV p), cv) (.cons (encS s) .nil)))
            ((IfaceF).liftP (Prod.map (Option.map (fsRrEnc (msgT := PlainT) id)) encS <$>
              (impl (.inr ((hdr, p), lctOfV cv))).run s))) :
    CoinSimEquiv (IfaceF).fwdU
      ((runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g).eval
        (.cons payload (.cons (endedPub, os.map encS) .nil)))
      ((IfaceF).liftP ((fun z => ((IfaceF).dec g payload z.1.1, (z.1.2, z.2.map encS))) <$>
        (simulateQ (fwd (lazyInit init impl))
          ((PubRedP ℓ Pt ((IfaceF).enc g payload)).run endedPub)).run os)) := by
  have ⟨hLtr, hLch, hLcs, hLcr, hLdl, hLij⟩ := pubRedImpl_lazyInit_step ℓ Pt init impl endedPub os
  have hGetInv : ∀ s0 ∈ support (match os with | some s => pure s | none => init), Inv s0 := by
    intro s0 hs0
    cases os with
    | none => exact hInitInv s0 hs0
    | some s => simp only [support_pure, Set.mem_singleton_iff] at hs0; subst s0; exact hos s rfl
  have hEns := ensureSessInit_coinSimEquiv ℓ Pt C Dh encPt encT lam encS init mkInit hInit os
  cases g with
  | tr =>
    rcases payload with ⟨hdr, ⟨pv, m⟩⟩
    rw [hLtr]; simp only [map_bind, map_pure]
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, fsaeadHeaderIface]
    rw [pure_bind, renId1_eval]
    refine coinSimEquiv_liftP_map_bind_of_support IfaceF encS hEns fun s0 hs0 => ?_
    dsimp only [Expr.eval, Env.get]; rw [pure_bind, renId2_eval]
    exact coinSimEquiv_liftP_map_bind_of_support IfaceF (Prod.map (Option.map lctV) encS)
      (hTr hdr pv m rfl HEq.rfl s0 (hGetInv s0 hs0)) fun _ _ => coinSimEquiv_liftP_pure IfaceF _
  | ch =>
    rcases payload with ⟨hdr, ⟨⟨pv0, m0⟩, ⟨pv1, m1⟩⟩⟩
    rw [hLch]; simp only [map_bind, map_pure]
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, fsaeadHeaderIface]
    rw [pure_bind, renId1_eval]
    refine coinSimEquiv_liftP_map_bind_of_support IfaceF encS hEns fun s0 hs0 => ?_
    dsimp only [Expr.eval, Env.get]; rw [pure_bind, renId2_eval]
    exact coinSimEquiv_liftP_map_bind_of_support IfaceF (Prod.map (Option.map lctV) encS)
      (hCh hdr pv0 m0 pv1 m1 rfl HEq.rfl s0 (hGetInv s0 hs0))
      fun _ _ => coinSimEquiv_liftP_pure IfaceF _
  | cs =>
    cases payload; rw [hLcs]; simp only [map_bind, map_pure]
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, fsaeadHeaderIface]
    rw [pure_bind, renId1_eval]
    refine coinSimEquiv_liftP_map_bind_of_support IfaceF encS hEns fun s0 hs0 => ?_
    rw [renUnit2_eval]
    exact coinSimEquiv_liftP_map_bind_of_support IfaceF (Prod.map (Option.map fsSendStV) encS)
      (hCs rfl s0 (hGetInv s0 hs0)) fun _ _ => coinSimEquiv_liftP_pure IfaceF _
  | cr =>
    cases payload; rw [hLcr]; simp only [map_bind, map_pure]
    dsimp only [runLazyPubSess, Comp.eval, Expr.eval, Env.get, fsaeadHeaderIface]
    rw [pure_bind, renId1_eval]
    refine coinSimEquiv_liftP_map_bind_of_support IfaceF encS hEns fun s0 hs0 => ?_
    rw [renUnit2_eval]
    refine coinSimEquiv_liftP_map_bind_of_support IfaceF
      (Prod.map (Option.map fun (ss, rs) => (fsSendStV ss, fsRecvStV rs)) encS)
      (hCr rfl s0 (hGetInv s0 hs0)) fun ⟨r1, _⟩ _ => by
        rcases r1 with _ | ⟨_, _⟩ <;> exact coinSimEquiv_liftP_pure IfaceF _
  | dl | ij =>
    rcases payload with ⟨hdr, cv⟩
    dsimp only [runLazyPubSess, Comp.eval]
    have hpub : (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (lPubOfExpr ℓ Pt C encT (Γ := [(.prod fig8HdrT lctT), .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))))).eval
        (.cons (t := .prod fig8HdrT lctT) (hdr, cv)
          (.cons (t := .prod .bool (.opt sTy)) (endedPub, os.map encS) .nil)) =
        (lPubOf protoSignalCodec (lctOfV cv).2).map lpubV := by
      rw [liftFsExpr_eval, lPubOfExpr_eval]; rfl
    erw [hpub]
    cases hp : lPubOf protoSignalCodec (lctOfV cv).2 with
    | none =>
      rw [Option.map_none]
      dsimp only [Comp.eval, Expr.eval, Env.get, fsaeadHeaderIface, PubRedP,
        pubRedImpl, deliverQuery,
        injectQuery]
      try (simpa [hp, StateT.run_pure, simulateQ_pure, Iface.liftP] using
        coinSimEquiv_liftP_pure IfaceF ((none : ((IfaceF).cod .dl).denote), (endedPub, os.map encS)))
      try (cases endedPub <;>
        simpa [hp, StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure,
          fsRrEnc, Iface.liftP] using coinSimEquiv_liftP_pure IfaceF _)
    | some p =>
      (try rw [hLdl _ _ _ hp]); (try rw [hLij _ _ _ hp])
      simp only [Option.map_some, map_bind, map_pure]
      dsimp only [Comp.eval, Expr.eval, Env.get, fsaeadHeaderIface]
      rw [pure_bind, renId1_eval]
      refine coinSimEquiv_liftP_map_bind_of_support IfaceF encS hEns fun s0 hs0 => ?_
      dsimp only [Expr.eval, Env.get]; rw [pure_bind, renId2_eval]
      refine coinSimEquiv_liftP_map_bind_of_support IfaceF
        (Prod.map (Option.map (fsRrEnc (msgT := PlainT) id)) encS)
        (by first | exact hDl hdr cv p rfl HEq.rfl hp s0 (hGetInv s0 hs0)
                  | exact hIj hdr cv p rfl HEq.rfl hp s0 (hGetInv s0 hs0))
        fun r _ => ?_
      dsimp only [Prod.map, Comp.eval, Expr.eval, Env.get]
      rw [pure_bind, mapRrWithPubExpr_eval ℓ Pt C Dh encPt encT lam
        (.var .zero) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))) _ r.1 p rfl rfl]
      exact coinSimEquiv_liftP_pure IfaceF _

omit [DecidableEq Pt] [Zero Pt] in
private theorem lazyPubSess_support_step {σ : Type} {P_pre P_post : Option σ → Prop} {Q : σ → Prop}
    (init : ProbComp σ) (impl : QueryImpl (FsSpecP ℓ Pt) (StateT σ ProbComp))
    (g : FSAEADTag) (payload : ((IfaceF).dom g).denote) (endedPub : Bool) (os : Option σ)
    (hpre : P_pre os) (hKeep : P_pre os → P_post os)
    (hInit : P_pre none → ∀ s0 ∈ support init, Q s0) (hSome : ∀ s, os = some s → P_pre (some s) → Q s)
    (hStep : ∀ q0 s0, Q s0 → ∀ r ∈ support ((impl q0).run s0), P_post (some r.2)) :
    ∀ z ∈ support ((simulateQ (fwd (lazyInit init impl))
        ((PubRedP ℓ Pt ((IfaceF).enc g payload)).run endedPub)).run os), P_post z.2 := by
  have ⟨hLtr, hLch, hLcs, hLcr, hLdl, hLij⟩ := pubRedImpl_lazyInit_step ℓ Pt init impl endedPub os
  have hGetQ : ∀ s0 ∈ support (match os with | some s => pure s | none => init), Q s0 := by
    intro s0 hs0
    cases os with
    | none => exact hInit hpre s0 hs0
    | some s => simp only [support_pure, Set.mem_singleton_iff] at hs0; subst s0; exact hSome s rfl hpre
  have closeBind : ∀ {α : Type} {q0} {f : _ → α},
      ∀ z ∈ support ((match os with | some s => pure s | none => init) >>= fun s0 =>
        (impl q0).run s0 >>= fun r => pure (f r, some r.2)), P_post z.2 := by
    intro _ _ _ z hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨s0, hs0, r, hr, rfl⟩ := hz; exact hStep _ s0 (hGetQ s0 hs0) r hr
  intro z hz
  cases g with
  | tr => rcases payload with ⟨_, ⟨_, _⟩⟩; rw [hLtr] at hz; exact closeBind z hz
  | ch => rcases payload with ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rw [hLch] at hz; exact closeBind z hz
  | cs => cases payload; rw [hLcs] at hz; exact closeBind z hz
  | cr => cases payload; rw [hLcr] at hz; exact closeBind z hz
  | dl | ij =>
    rcases payload with ⟨_, cv⟩
    cases hp : lPubOf protoSignalCodec (lctOfV cv).2 with
    | none =>
      dsimp only [fsaeadHeaderIface, PubRedP, pubRedImpl,
        deliverQuery, injectQuery] at hz
      simp [hp, StateT.run_get, StateT.run_pure, simulateQ_pure] at hz; subst hz; exact hKeep hpre
    | some p =>
      (try rw [hLdl _ _ _ hp] at hz); (try rw [hLij _ _ _ hp] at hz); exact closeBind z hz

/-! ### Real-side (`fsImpl` / `fsInit`) session handler soundness -/

private abbrev realFsSig :=
  fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt
private abbrev realStTy :=
  stTy (CK := BitVec 256) (MK := BitVec 256)
    (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
private abbrev realHybO :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := realFsSig ℓ Pt)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (CPrg pw.1).gen pw.2) 1)
    (otccaOps (S := realFsSig ℓ Pt)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      AeadRC 1 .unit (fun _ => ()))
private abbrev realHybI0 :=
  Iface.withSamp (CryptoGames.PRG.Costed.prgIface (realFsSig ℓ Pt))
    (idealSamplers
      (.prod .nat (bt .ad))
      (bt .ct) IdealC 1)
private abbrev realHybI :=
  (realHybI0 ℓ Pt C encT).withSamp
    (unifSamplers fsStateSampleSort (fun _ => 1))

private def realHybSIdeal {Δ}
    (ia : Expr (realHybO ℓ Pt C encT idOf) Δ (.prod .nat (bt .ad))) :
    Comp (realHybO ℓ Pt C encT idOf) (realHybI ℓ Pt C encT) Δ (bt .ct) :=
  Comp.sample (I := realHybI ℓ Pt C encT) (Sum.inl (Sum.inr ())) ia

private def realHybOpsC :
    Option (SpecialOps
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LCt ProbComp) :=
  some { enc := fun ia _ => IdealC ia, dec := fun _ _ => pure none }

omit [Zero Pt] [SampleableType Pt] in
private lemma sampleIdeal_base_coinSimEquiv {ι : Type} {T : OracleSpec.{0, 0} ι} (I : Iface SigA T)
    (sampU : ∀ {Γ : List (Ty SigA)} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty SigA)} (b : AtomicBaseUnif) (ρ : Env Γ),
      (sampU b).eval ρ = I.liftP ($ᵗ ((atomicSig ℓ Pt).den b.sort)))
    (i : ℕ) (a : Header Pt × LibsignalMsgPublicPart) :
    CoinSimEquiv I.fwdU
      ((Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT sampU).eval
        (.cons (i, fig8PubAdV a) .nil))
      (wireSaltCtV <$> I.liftP (IdealC (i, a))) := by
  refine (sampleIdealComp_coinSimEquiv ℓ Pt C encT sampU hU (i, fig8PubAdV a)).trans (.of_eq ?_)
  have hsl : slotAdOfV (ℓ := ℓ) (Pt := Pt) (i, fig8PubAdV a) = (i, a) := by
    simp [slotAdOfV, fig8PubAdOfV_fig8PubAdV]
  rw [hsl]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma hybLct_map (r : Option (ℕ × LCt)) :
    HybToV (.opt (.prod .nat (bt .ct))) r = Option.map lctV r := by
  rcases r with _ | ⟨_, _⟩ <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma hybRr_map (r : Option (rrTy (bt .msg)).denote) :
    HybToV (.opt (rrTy (bt .msg))) r =
      Option.map (fsRrEnc (msgT := PlainT) id) (Option.map rrDecM r) := by
  rcases r with _ | (⟨⟩ | ⟨_, _ | _⟩) <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma hybRecvArg_eq (hdr : Header Pt) (cv : (lctT (ℓ := ℓ) (Pt := Pt)).denote)
    (p : LibsignalMsgPublicPart) :
    HybToV (.prod (bt .ad) (.prod .nat (bt .ct))) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2)) =
      ((hdr, lpubV p), cv) := by
  rcases cv with ⟨i, wv⟩
  change ((hdr, lpubV p), (i, wireSaltCtV (wireSaltCtOfV wv))) = _; rw [wireSaltCtV_wireSaltCtOfV]

omit [DecidableEq Pt] [Zero Pt] in
private lemma not_encBadMsg_short_tr {hdr : Header Pt} {pv : (lpubT (ℓ := ℓ) (Pt := Pt)).denote}
    {m : Plain ℓ} (h : ¬ FsEncBadP ((IfaceF).enc .tr (hdr, (pv, m))) = true) :
    atomicShortB (lpubOfV pv) = true := by
  simpa [fsaeadHeaderIface, encBadMsg] using h

omit [DecidableEq Pt] [Zero Pt] in
private lemma not_encBadMsg_short_ch {hdr : Header Pt}
    {pv0 pv1 : (lpubT (ℓ := ℓ) (Pt := Pt)).denote} {m0 m1 : Plain ℓ}
    (h : ¬ FsEncBadP ((IfaceF).enc .ch (hdr, ((pv0, m0), (pv1, m1)))) = true) :
    atomicShortB (lpubOfV pv0) = true := by
  dsimp only [fsaeadHeaderIface, encBadMsg] at h
  rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr h) with ⟨h0, -⟩
  revert h0; cases atomicShortB (lpubOfV pv0) <;> decide

omit [Zero Pt] [SampleableType Pt] in
private theorem hybOpMacro_eval_local (hinj : Function.Injective encT) (o) (x) :
    (hybOpMacro (Pt := Pt) C ℓ encT idOf o).eval (.cons (HybToV _ x) .nil) =
      HybToV _ ((realHybO ℓ Pt C encT idOf).eval o x) := by
  cases o with
  | inl o =>
    cases o; rcases x with ⟨p, ck⟩
    dsimp only [hybOpMacro, hybBaseTy, hybToDen, mapTy, toVal, realHybO, Ops.sum, Sum.elim,
      CryptoGames.PRG.Costed.prgOps, bt]
    exact chainGenExpr_eval ℓ Pt C encT (.snd (.var .zero))
      (.cons (t := .prod .nat (BV256 (ℓ := ℓ) (Pt := Pt))) (p, ck) .nil) p
  | inr o =>
    cases o with
    | saltOf => rfl
    | eqSalt => rcases x with ⟨_, _⟩; rfl
    | enc =>
      rcases x with ⟨_, ⟨_, _⟩, _⟩
      dsimp only [hybOpMacro, hybBaseTy, hybToDen, mapTy, toVal, realHybO, Ops.sum, Sum.elim, otccaOps, bt, id]
      rw [aeadREncExpr_eval]; simp [slotAdOfV, fig8PubAdOfV_fig8PubAdV]
    | dec =>
      rcases x with ⟨seed, ⟨i, a⟩, e⟩
      dsimp only [hybOpMacro, hybBaseTy, hybToDen, mapTy, toVal, realHybO, Ops.sum, Sum.elim, otccaOps, bt, id]
      rw [aeadRDecExpr_eval]
      have hsl : slotAdOfV (ℓ := ℓ) (Pt := Pt) (i, fig8PubAdV a) = (i, a) := by
        simp [slotAdOfV, fig8PubAdOfV_fig8PubAdV]
      simp only [hsl, wireSaltCtOfV_wireSaltCtV]; cases (AeadRC).dec seed (i, a) e <;> rfl
    | eqAD =>
      rcases x with ⟨a₁, a₂⟩
      dsimp only [hybOpMacro, hybBaseTy, hybToDen, mapTy, toVal, realHybO, Ops.sum, Sum.elim, otccaOps, bt]
      rw [eqFig8PubAdExpr_eval ℓ Pt C encT hinj]
      simp only [Expr.eval, env_get_zero, fig8PubAdOfV_fig8PubAdV]; by_cases h : a₁ = a₂ <;> simp [h]
    | eqM =>
      rcases x with ⟨m₁, m₂⟩
      dsimp only [hybOpMacro, hybBaseTy, hybToDen, mapTy, toVal, realHybO, Ops.sum, Sum.elim, otccaOps, bt]
      rw [eqPlainExpr_eval]
      simp only [Expr.eval, env_get_zero]; by_cases h : m₁ = m₂ <;> simp [h]
    | eqC =>
      rcases x with ⟨c₁, c₂⟩
      dsimp only [hybOpMacro, hybBaseTy, hybToDen, mapTy, toVal, realHybO, Ops.sum, Sum.elim, otccaOps, bt]
      rw [eqWireSaltCtExpr_eval]
      simp only [Expr.eval, env_get_zero, wireSaltCtOfV_wireSaltCtV]; by_cases h : c₁ = c₂ <;> simp [h]

private theorem liftFsCoinComp_prgZero_coinSimEquiv (hinj : Function.Injective encT)
    {Γ : List (Ty (realFsSig ℓ Pt))} {t : Ty (realFsSig ℓ Pt)}
    (c : Comp (realHybO ℓ Pt C encT idOf) (realHybI ℓ Pt C encT) Γ t) (ρ : Env Γ) :
    CoinSimEquiv (IfaceF).fwdU
      ((liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c)).eval
        (mapPureEnv (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (hybToDen (Pt := Pt) (ℓ := ℓ)) ρ))
      ((IfaceF).liftP (HybToV t <$> c.eval ρ)) := by
  have hpure := compilePureComp_coinSimEquiv (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
    (hybOpMacro_eval_local ℓ Pt C encT idOf hinj)
    (fun s x => by
      rcases s with (e | ⟨⟩) | (_ | N | (_ | _))
      · exact nomatch e
      · rcases x with ⟨i, a⟩
        exact sampleIdeal_base_coinSimEquiv ℓ Pt C encT (coinOnlyBaseIface ℓ Pt)
          (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)
          (fun b _ => by cases b <;> rfl) i a
      · exact .of_eq rfl
      · exact .of_eq (by
          dsimp only [prgZeroMacroBundle, coinOnlyBaseIface, Iface.withSamp, ReductionDsl.Samplers.sum,
            Sum.elim, CryptoGames.PRG.Costed.prgIface, Iface.liftP, unifSamplers, fsStateSampleSort,
            fsSig, Comp.eval, atomicBaseSamplers, AtomicBaseUnif.sort, AtomicSort.den, toVal,
            hybToDen, hybBaseTy, mapTy]
          exact (id_map _).symm)
      · exact .of_eq rfl
      · exact .of_eq rfl)
    (fun g => nomatch g) c ρ
  exact (CoinSimEquiv.of_eq (liftFsCoinComp_eval (Dh := Dh) (encPt := encPt) (lam := lam)
    (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) c) _)).trans
    (Computational.Proofs.ReductionDsl.FsAtomicMacros.coinSimEquiv_liftP IfaceF hpure.evalDistEq_unifSpec)

private def encHybSessSt (s : HStP ℓ Pt) : (hybSessStTy ℓ Pt).denote :=
  HybToV (realStTy ℓ Pt) (encSt s)

omit [SampleableType Pt] in
private theorem initHybSessStExpr_eval (hinj : Function.Injective encT) (b : Bool) :
    (initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam).eval (.cons (t := .bool) b .nil) =
      encHybSessSt ℓ Pt (hInit b .unknown) := by
  dsimp only [initHybSessStExpr, encHybSessSt]
  refine (liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) _ _).trans ?_
  have he := compilePureExpr_eval (t := realStTy ℓ Pt)
    (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) (hybOpMacro_eval_local ℓ Pt C encT idOf hinj)
    (.pair (initHSE (CK := BitVec 256) (MK := BitVec 256)
      (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) (.var .zero)) (.inl .unit))
    (.cons (t := .bool) b .nil)
  exact he.trans (congrArg (HybToV (realStTy ℓ Pt))
    (Prod.ext (initHSE_eval (.cons (t := .bool) b .nil) (.var .zero)) rfl))

private theorem initRealSessComp_coinSimEquiv (hinj : Function.Injective encT) :
    CoinSimEquiv (IfaceF).fwdU
      ((initRealSessComp ℓ Pt C Dh encPt encT idOf lam).eval .nil)
      ((IfaceF).liftP (encHybSessSt ℓ Pt <$> (fsInit : ProbComp (HStP ℓ Pt)))) := by
  refine .of_eq ?_
  dsimp only [initRealSessComp, Comp.eval, fsInit]
  have hmap : (encHybSessSt ℓ Pt <$> (($ᵗ Bool : ProbComp Bool) >>= fun b =>
      pure (hInit b .unknown))) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        pure (encHybSessSt ℓ Pt (hInit b .unknown))) := by simp
  rw [hmap]; simp only [Iface.liftP, simulateQ_bind]
  exact bind_congr fun b => by rw [initHybSessStExpr_eval ℓ Pt C Dh encPt encT idOf lam hinj b]; rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem fsInit_hInv :
    ∀ s ∈ support (fsInit : ProbComp (HStP ℓ Pt)), HInv maxForwardJumps 0 s.1 := by
  intro s hs
  simp only [fsInit, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
  obtain ⟨b, -, rfl⟩ := hs; exact HInv.init b

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem genUpTo_j_eq {CK MK AD M C : Type} {m : Type → Type} [Monad m]
    [MonadLiftT ProbComp m] [SampleableType MK]
    (G : ℕ → PRGScheme CK (CK × MK)) (P₁ P₂ : CryptoGames.FSAEAD.Thm5.Params)
    (D : ℕ → ProbComp (CK × MK)) (hj : P₁.j = P₂.j) :
    genUpTo (m := m) (AD := AD) (M := M) (C := C) G P₁ D =
      genUpTo (m := m) (AD := AD) (M := M) (C := C) G P₂ D := by
  have hN : ∀ n, genN (m := m) (AD := AD) (M := M) (C := C) G P₁ D n =
      genN (m := m) (AD := AD) (M := M) (C := C) G P₂ D n := fun n => by
    induction n with
    | zero => rfl
    | succ _ ih => simp only [genN, genStep, hj, ih]
  funext i; unfold genUpTo; simp only [hN]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiKind_specialIdeal {CK MK AD M C : Type}
    (ideal : ℕ × AD → ProbComp C) (mSlot : ℕ) (la : Bool)
    (h : HState CK MK AD M C) (i : ℕ) :
    let sp : Option (SpecialOps AD M C ProbComp) :=
      some { enc := fun ia _ => ideal ia, dec := fun _ _ => pure none }
    let mk := multiKind ((hp mSlot 0 la).t.getD 0) mSlot sp h i
    let kk := kind (hp mSlot mSlot la)
      (none : Option (SpecialOps AD M C ProbComp)) h i
    (mk = .special ∧ kk = .ideal) ∨ (mk = .ideal ∧ kk = .ideal) ∨ (mk = .real ∧ kk = .real) := by
  dsimp only [multiKind, kind, hp, Option.getD,
    Option.all, Option.isSome]
  by_cases hc : h.isCompromised i = true
  · simp [hc]
  · have hcF : h.isCompromised i = false := Bool.eq_false_iff.mpr hc
    by_cases hi0 : i ≤ 0
    · have him : i ≤ mSlot := by omega
      simp [hcF, hi0, him]
    · by_cases him : i ≤ mSlot <;> simp [hcF, hi0, him]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem multiOraclesWith_specialIdeal_eq_fsImpl {CK MK AD M C : Type}
    [SampleableType MK] [SampleableType CK] [DecidableEq AD] [DecidableEq M] [DecidableEq C]
    (ideal : ℕ × AD → ProbComp C) (ae : CryptoGames.AEADScheme MK (ℕ × AD) M C)
    (G : ℕ → PRGScheme CK (CK × MK)) (maxSkip mSlot : ℕ) (la : Bool) :
    multiOraclesWith ideal ae G maxSkip (hp mSlot 0 la) mSlot (DG G)
      (some ({ enc := fun ia _ => ideal ia, dec := fun _ _ => pure none } : SpecialOps AD M C ProbComp)) =
      fsImpl ideal ae G maxSkip (hp mSlot mSlot la) := by
  let sp : Option (SpecialOps AD M C ProbComp) :=
    some { enc := fun ia _ => ideal ia, dec := fun _ _ => pure none }
  have hDec : multiDecIdx ae ((hp mSlot 0 la).t.getD 0) mSlot sp =
      decIdx (CK := CK) ae (hp mSlot mSlot la) none := by
    funext hint i a e; apply StateT.ext; intro ⟨h, sl⟩
    cases hint with
    | some _ => rfl
    | none =>
      dsimp only [multiDecIdx, decIdx, getH, onH, sp]
      rcases multiKind_specialIdeal (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
        ideal mSlot la h i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hEnc : multiEncIdxWith ideal ae ((hp mSlot 0 la).t.getD 0) mSlot sp =
      encIdxWith (CK := CK) ideal ae (hp mSlot mSlot la) none := by
    funext i a msg; apply StateT.ext; intro ⟨h, sl⟩
    dsimp only [multiEncIdxWith, encIdxWith, getH, onH, sampleH, sp]
    rcases multiKind_specialIdeal (CK := CK) (MK := MK) (AD := AD) (M := M) (C := C)
      ideal mSlot la h i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hGen := genUpTo_j_eq (m := ProbComp) (AD := AD) (M := M) (C := C) G
    (hp mSlot 0 la) (hp mSlot mSlot la) (DG G) rfl
  have hRecv : multiReceiveH ae G maxSkip (hp mSlot 0 la) mSlot (DG G) sp =
      receiveH ae G maxSkip (hp mSlot mSlot la) (DG G) none := by
    funext hint a ⟨i, e⟩; unfold multiReceiveH receiveH; rw [hDec, hGen]
    refine bind_congr' _ fun _ => ?_; split
    · exact bind_congr' _ fun r => by cases r <;> rfl
    · split <;> rfl
  unfold multiOraclesWith fsImpl oraclesWith
  have htx : multiTransmitHWith ideal ae G (hp mSlot 0 la) mSlot (DG G) sp =
      transmitHWith ideal ae G (hp mSlot mSlot la) (DG G) none := by
    funext _; unfold multiTransmitHWith transmitHWith; rw [hGen, hEnc]
  have hch : multiChallengeHWith ideal ae G (hp mSlot 0 la) mSlot (DG G) sp =
      challengeHWith ideal ae G (hp mSlot mSlot la) (DG G) none := by
    funext _; unfold multiChallengeHWith challengeHWith; rw [hGen, hEnc]
  have hdl : multiDeliverH ae G maxSkip (hp mSlot 0 la) mSlot (DG G) sp =
      deliverH ae G maxSkip (hp mSlot mSlot la) (DG G) none := by
    funext q; unfold multiDeliverH deliverH; rw [hRecv]; refine bind_congr' _ fun st => ?_; split
    · rfl
    · cases st.inTransit.find? (fun r => r.ad == q.1 && r.ct == q.2) with
      | none => rfl
      | some _ => exact bind_congr' _ fun res => by cases res <;> rfl
  have hinj : multiInjectH ae G maxSkip (hp mSlot 0 la) mSlot (DG G) sp =
      injectH ae G maxSkip (hp mSlot mSlot la) (DG G) none := by
    funext _; unfold multiInjectH injectH; rw [hRecv]; refine bind_congr' _ fun _ => ?_; split
    · rfl
    · exact bind_congr' _ fun res => by cases res <;> rfl
  rw [htx, hch, hdl, hinj]; rfl

omit [Zero Pt] [SampleableType Pt] in
private theorem fsImpl_clamped_eq (P : CryptoGames.FSAEAD.Thm5.Params)
    (q : (FsSpecP ℓ Pt).Domain)
    (hshort : match q with
      | .inl (.inl (.inl (.inl (.inl (a, _))))) => atomicShortB a.2 = true
      | .inl (.inl (.inl (.inl (.inr (a, _, _))))) => atomicShortB a.2 = true
      | _ => True) :
    fsImpl IdealC AeadRC CPrg maxForwardJumps P q =
      fsImpl IdealP AeadRP CPrg maxForwardJumps P q := by
  have hEnc : ∀ (a : Header Pt × LibsignalMsgPublicPart), atomicShortB a.2 = true → ∀ i msg,
      encIdxWith (m := ProbComp) (CK := BitVec 256) IdealC AeadRC P none i a msg =
        encIdxWith (m := ProbComp) (CK := BitVec 256) IdealP AeadRP P none i a msg := by
    intro a ha i msg; unfold encIdxWith
    simp only [lIdeal_clamped_eq C ℓ encT (i, a) ha,
      lAeadR_clamped_enc_eq C ℓ encT idOf _ (i, a) msg ha]
  have hDec : decIdx (CK := BitVec 256) AeadRC P
      (none : Option (SpecialOps _ _ _ ProbComp)) =
      decIdx (CK := BitVec 256) AeadRP P none := by
    funext _ _ _ _; unfold decIdx
    simp only [lAeadR_clamped_dec_eq]
  rcases q with (((((⟨a, m⟩ | ⟨a, m₀, m₁⟩) | ⟨⟩) | ⟨⟩) | q) | q)
  · change transmitHWith (m := ProbComp) _ _ _ _ _ none (a, m) =
      transmitHWith (m := ProbComp) _ _ _ _ _ none (a, m)
    unfold transmitHWith; simp only [hEnc a hshort]
  · change challengeHWith (m := ProbComp) _ _ _ _ _ none (a, m₀, m₁) =
      challengeHWith (m := ProbComp) _ _ _ _ _ none (a, m₀, m₁)
    unfold challengeHWith; simp only [hEnc a hshort]
  · change corruptSenderH (m := ProbComp) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) CPrg P () =
      corruptSenderH (m := ProbComp) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) CPrg P ()
    rfl
  · change corruptReceiverH (m := ProbComp) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) (MK := BitVec 256) CPrg P () =
      corruptReceiverH (m := ProbComp) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) (MK := BitVec 256) CPrg P ()
    rfl
  · change deliverH (m := ProbComp) _ _ _ _ _ none q =
      deliverH (m := ProbComp) _ _ _ _ _ none q
    unfold deliverH receiveH; rw [hDec]
  · change injectH (m := ProbComp) _ _ _ _ _ none q =
      injectH (m := ProbComp) _ _ _ _ _ none q
    unfold injectH receiveH; rw [hDec]

private theorem realHyb_hliftP {α : Type} (p : ProbComp α) :
    (realHybI0 ℓ Pt C encT).liftP p = (liftM p : ProbComp α) :=
  (liftP_withSamp _ _ p).trans
    (prgIface_liftP p)

private theorem realStep_of_body_coinSimEquiv (hinj : Function.Injective encT)
    {argT resT : Ty (realFsSig ℓ Pt)}
    (body : Comp (realHybO ℓ Pt C encT idOf) (realHybI ℓ Pt C encT)
      [.prod argT (realStTy ℓ Pt), argT, realStTy ℓ Pt] (.prod resT (realStTy ℓ Pt)))
    (argV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) argT).denote) (arg : argT.denote)
    (harg : HybToV argT arg = argV) (s : HStP ℓ Pt) (mSlot : ℕ) (la : Bool)
    (q : (FsSpecP ℓ Pt).Domain)
    (hshort : match q with
      | .inl (.inl (.inl (.inl (.inl (a, _))))) => atomicShortB a.2 = true
      | .inl (.inl (.inl (.inl (.inr (a, _, _))))) => atomicShortB a.2 = true
      | _ => True)
    (encR : (FsSpecP ℓ Pt).Range q → (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) resT).denote)
    (decR : resT.denote → (FsSpecP ℓ Pt).Range q)
    (hmap : ∀ r : resT.denote, HybToV resT r = encR (decR r))
    (hbody : Prod.map decR id <$>
        body.eval (.cons (arg, encSt s)
          (.cons arg (.cons (encSt s) .nil))) =
      Prod.map id encSt <$>
        (multiOraclesWith IdealC AeadRC CPrg maxForwardJumps
          (hp mSlot 0 la) mSlot (DG CPrg) (realHybOpsC ℓ Pt C encT) q).run s) :
    CoinSimEquiv (IfaceF).fwdU
      ((liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))).eval
        (.cons argV (.cons (encHybSessSt ℓ Pt s) .nil)))
      ((IfaceF).liftP (Prod.map encR (encHybSessSt ℓ Pt) <$>
        (fsImpl IdealP AeadRP CPrg maxForwardJumps (hp mSlot mSlot la) q).run s)) := by
  let ρ_src : Env [argT, realStTy ℓ Pt] := .cons arg (.cons (encSt s) .nil)
  have hρ : mapPureEnv (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (hybToDen (Pt := Pt) (ℓ := ℓ)) ρ_src =
      .cons argV (.cons (encHybSessSt ℓ Pt s) .nil) := by
    change Env.cons (HybToV argT arg) (Env.cons (encHybSessSt ℓ Pt s) .nil) = _; rw [harg]
  erw [← hρ]
  refine (liftFsCoinComp_prgZero_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj _ ρ_src).trans
    (.of_eq (congrArg (IfaceF).liftP ?_))
  have hm : ∀ p : ProbComp (resT.denote × (realStTy ℓ Pt).denote),
      HybToV (.prod resT (realStTy ℓ Pt)) <$> p =
      Prod.map encR (HybToV (realStTy ℓ Pt)) <$> (Prod.map decR id <$> p) := fun p => by
    rw [Functor.map_map]; refine congrFun (congrArg Functor.map ?_) p
    funext ⟨r1, _⟩; exact Prod.ext (hmap r1) rfl
  change HybToV _ <$> ((Comp.bind (.ret _) body).eval ρ_src) = _
  dsimp only [Comp.eval]; rw [pure_bind]; erw [hm, hbody]; rw [Functor.map_map]
  have hor := congrFun (multiOraclesWith_specialIdeal_eq_fsImpl (CK := BitVec 256)
    IdealC AeadRC CPrg maxForwardJumps mSlot la) q
  dsimp only [realHybOpsC]; rw [hor, fsImpl_clamped_eq ℓ Pt C encT idOf (hp mSlot mSlot la) q hshort]
  refine congrFun (congrArg Functor.map ?_) _; funext ⟨_, _⟩; rfl

private theorem realCsStep_coinSimEquiv (hinj : Function.Injective encT) (qSim mSlot : ℕ) (la : Bool)
    (s : HStP ℓ Pt) (hsent : s.1.lastSentIdx ≤ qSim) :
    CoinSimEquiv (IfaceF).fwdU
      ((realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la).eval
        (.cons () (.cons (encHybSessSt ℓ Pt s) .nil)))
      ((IfaceF).liftP (Prod.map (Option.map fsSendStV) (encHybSessSt ℓ Pt) <$>
        (fsImpl IdealP AeadRP CPrg maxForwardJumps (hp mSlot mSlot la)
          (.inl (.inl (.inl (.inr ()))))).run s)) := by
  let ρ_src : Env [.unit, realStTy ℓ Pt] := .cons () (.cons (encSt s) .nil)
  dsimp only [realCsStep]
  refine (liftFsCoinComp_prgZero_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj _ ρ_src).trans
    (.of_eq (congrArg (IfaceF).liftP ?_))
  have hbody := corruptSenderBody_eval
    (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) AeadRC CPrg 1 1
    (realHyb_hliftP ℓ Pt C encT) ρ_src qSim (hp mSlot mSlot la) s hsent
  have hmap (p : ProbComp _) :
      HybToV (.prod (.opt rssTy) (realStTy ℓ Pt)) <$> p =
      Prod.map (Option.map fsSendStV) (HybToV (realStTy ℓ Pt)) <$>
        (Prod.map (Option.map rssDec) id <$> p) := by
    rw [Functor.map_map]; refine congrFun (congrArg Functor.map ?_) p
    funext ⟨r1, _⟩; rcases r1 with _ | ⟨_, _⟩ <;> rfl
  change HybToV _ <$> ((Comp.bind (.ret _) _).eval ρ_src) = _
  dsimp only [Comp.eval]; rw [pure_bind, hmap]; erw [hbody, Functor.map_map]
  refine congrFun (congrArg Functor.map ?_) _; funext ⟨_, _⟩; rfl

private def RealOptInv (n : ℕ) (os : Option (HStP ℓ Pt)) : Prop :=
  match os with | none => True | some s => HInv maxForwardJumps n s.1

private theorem realStep_coinSimEquiv (hinj : Function.Injective encT) (stage la : Bool) (qR : ℕ)
    (g : FSAEADTag) (payload : ((IfaceF).dom g).denote) (endedPub : Bool) (os : Option (HStP ℓ Pt))
    (n : ℕ) (hn : n < 2 * qR + 4) (hInv : RealOptInv ℓ Pt n os) (hNoCr : g ≠ .cr)
    (hShort : ¬ FsEncBadP ((IfaceF).enc g payload) = true) :
    let N := authHopCutoff maxForwardJumps qR la
    let qSim := 2 * qR + 4
    let mSlotR := if stage then N else 0
    CoinSimEquiv (IfaceF).fwdU
      ((runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
        (realTrStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR)
        (realChStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR)
        (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la) (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim mSlotR mSlotR la)
        (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim mSlotR mSlotR la) g).eval
        (.cons payload (.cons (endedPub, os.map (encHybSessSt ℓ Pt)) .nil)))
      ((IfaceF).liftP ((fun z => ((IfaceF).dec g payload z.1.1, (z.1.2, z.2.map (encHybSessSt ℓ Pt)))) <$>
        (simulateQ (fwd (lazyInit fsInit
          (fsImpl IdealP AeadRP CPrg maxForwardJumps (hp mSlotR mSlotR la))))
          ((PubRedP ℓ Pt ((IfaceF).enc g payload)).run endedPub)).run os)) := by
  intro N qSim mSlotR
  have hIdeal : SampleIdealRel AeadRC CPrg 1 1 (realHybSIdeal ℓ Pt C encT idOf) IdealC :=
    fun {_} _ _ => realHyb_hliftP ℓ Pt C encT _
  have hEnc : SpecialEncRel (I := realHybI ℓ Pt C encT) AeadRC CPrg 1 1
      (some (fun x => realHybSIdeal ℓ Pt C encT idOf (.fst x))) (realHybOpsC ℓ Pt C encT) :=
    fun {_} _ _ => realHyb_hliftP ℓ Pt C encT _
  have hDec : SpecialDecRel (I := realHybI ℓ Pt C encT) AeadRC CPrg 1 1
      (some (fun _ => .ret .none)) (realHybOpsC ℓ Pt C encT) := fun {_} _ _ => rfl
  refine runLazyPubSess_coinSimEquiv ℓ Pt C Dh encPt encT lam (encHybSessSt ℓ Pt)
    (fun s => HInv maxForwardJumps n s.1) fsInit
    (fsImpl IdealP AeadRP CPrg maxForwardJumps (hp mSlotR mSlotR la))
    _ _ _ _ _ _ _ g payload endedPub os (initRealSessComp_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj)
    (fun s hs => (fsInit_hInv ℓ Pt s hs).mono (Nat.zero_le n)) (fun s hos => by subst hos; exact hInv)
    ?_ ?_ ?_ (fun hg => (hNoCr hg).elim) ?_ ?_
  · intro hdr pv m hg hpay s hs; subst hg; cases hpay; unfold realTrStep
    refine realStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
      (argT := .prod (bt .ad) (bt .msg)) (resT := .opt (.prod .nat (bt .ct)))
      _ ((hdr, pv), m) ((hdr, lpubOfV pv), m)
      (by change ((hdr, lpubV (lpubOfV pv)), m) = _; rw [lpubV_lpubOfV]) s mSlotR la
      (.inl (.inl (.inl (.inl (.inl ((hdr, lpubOfV pv), m))))))
      (not_encBadMsg_short_tr ℓ Pt hShort) (Option.map lctV) id (hybLct_map ℓ Pt) ?_
    rw [Prod.map_id, id_map]
    exact transmitBody_eval AeadRC CPrg 1 1 (realHyb_hliftP ℓ Pt C encT) _ maxForwardJumps mSlotR
      (hp mSlotR 0 la) rfl IdealC (realHybSIdeal ℓ Pt C encT idOf) hIdeal _ (realHybOpsC ℓ Pt C encT) (fun {_} => hEnc)
      (hdr, lpubOfV pv) m s hs.keys_sent
  · intro hdr pv0 m0 pv1 m1 hg hpay s hs; subst hg; cases hpay; unfold realChStep
    refine realStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
      (argT := .prod (bt .ad) (.prod (bt .msg) (bt .msg))) (resT := .opt (.prod .nat (bt .ct)))
      _ ((hdr, pv0), (m0, m1)) ((hdr, lpubOfV pv0), (m0, m1))
      (by change ((hdr, lpubV (lpubOfV pv0)), (m0, m1)) = _; rw [lpubV_lpubOfV]) s mSlotR la
      (.inl (.inl (.inl (.inl (.inr ((hdr, lpubOfV pv0), m0, m1))))))
      (not_encBadMsg_short_ch ℓ Pt hShort) (Option.map lctV) id (hybLct_map ℓ Pt) ?_
    rw [Prod.map_id, id_map]
    exact challengeBody_eval AeadRC CPrg 1 1 (realHyb_hliftP ℓ Pt C encT) _ maxForwardJumps mSlotR
      (hp mSlotR 0 la) rfl IdealC (realHybSIdeal ℓ Pt C encT idOf) hIdeal _ (realHybOpsC ℓ Pt C encT) (fun {_} => hEnc)
      (hdr, lpubOfV pv0) m0 m1 s hs.keys_sent
  · intro _ s hs
    exact realCsStep_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj qSim mSlotR la s
      (hs.sent_le.trans (Nat.le_of_lt hn))
  · intro hdr cv p _ _ _ s hs; unfold realDlStep
    refine realStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
      (argT := .prod (bt .ad) (.prod .nat (bt .ct))) (resT := .opt (rrTy (bt .msg)))
      _ ((hdr, lpubV p), cv) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2)) (hybRecvArg_eq ℓ Pt hdr cv p)
      s mSlotR la (.inl (.inr ((hdr, p), lctOfV cv))) trivial
      (Option.map (fsRrEnc (msgT := PlainT) id)) (Option.map rrDecM) (hybRr_map ℓ Pt) ?_
    exact deliverBody_eval AeadRC CPrg 1 1 (realHyb_hliftP ℓ Pt C encT)
      (.cons (t := .prod (bt .ad) (.prod .nat (bt .ct))) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2))
        (.cons (encSt s) .nil))
      maxForwardJumps qSim mSlotR (hp mSlotR 0 la) rfl (some fun _ => .ret .none)
      (realHybOpsC ℓ Pt C encT) hDec (hdr, p) (lctOfV cv).1 (lctOfV cv).2 s hs.keys_recv
      (hs.transit_len.trans (Nat.le_of_lt hn)) (hs.chal_len.trans (Nat.le_of_lt hn))
  · intro hdr cv p _ _ _ s hs; unfold realIjStep
    refine realStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
      (argT := .prod (bt .ad) (.prod .nat (bt .ct))) (resT := .opt (rrTy (bt .msg)))
      _ ((hdr, lpubV p), cv) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2)) (hybRecvArg_eq ℓ Pt hdr cv p)
      s mSlotR la (.inr ((hdr, p), lctOfV cv)) trivial
      (Option.map (fsRrEnc (msgT := PlainT) id)) (Option.map rrDecM) (hybRr_map ℓ Pt) ?_
    exact injectBody_eval AeadRC CPrg 1 1 (realHyb_hliftP ℓ Pt C encT)
      (.cons (t := .prod (bt .ad) (.prod .nat (bt .ct))) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2))
        (.cons (encSt s) .nil))
      maxForwardJumps qSim mSlotR (hp mSlotR 0 la) rfl (some fun _ => .ret .none)
      (realHybOpsC ℓ Pt C encT) hDec (hdr, p) (lctOfV cv).1 (lctOfV cv).2 s hs.keys_recv
      (hs.transit_len.trans (Nat.le_of_lt hn)) (hs.chal_len.trans (Nat.le_of_lt hn))

omit [Zero Pt] in
private theorem realStep_support_step (stage la : Bool) (qR : ℕ)
    (g : FSAEADTag) (payload : ((IfaceF).dom g).denote) (endedPub : Bool) (os : Option (HStP ℓ Pt))
    (n : ℕ) (hInv : RealOptInv ℓ Pt n os) :
    let mSlotR := if stage then authHopCutoff maxForwardJumps qR la else 0
    ∀ z ∈ support ((simulateQ (fwd (lazyInit fsInit
        (fsImpl IdealP AeadRP CPrg maxForwardJumps (hp mSlotR mSlotR la))))
        ((PubRedP ℓ Pt ((IfaceF).enc g payload)).run endedPub)).run os),
      RealOptInv ℓ Pt (n + 1) z.2 := by
  intro mSlotR
  refine lazyPubSess_support_step ℓ Pt (P_pre := RealOptInv ℓ Pt n) (P_post := RealOptInv ℓ Pt (n + 1))
    (Q := fun s => HInv maxForwardJumps n s.1)
    fsInit _ g payload endedPub os hInv
    (fun hpre => by cases os with | none => trivial | some _ => exact hpre.mono (Nat.le_succ n))
    (fun _ s0 hs0 => (fsInit_hInv ℓ Pt s0 hs0).mono (Nat.zero_le n)) (fun _ _ hpre => hpre)
    (fun q0 s0 hQ r hr => ?_)
  rw [← multiOraclesWith_specialIdeal_eq_fsImpl IdealP AeadRP CPrg maxForwardJumps mSlotR la] at hr
  exact multiImplWith_inv (T := unifSpec) IdealP AeadRP CPrg
    (hp mSlotR 0 la) mSlotR (DG CPrg)
    (some { enc := fun ia _ => IdealP ia, dec := fun _ _ => pure none }) (.inr q0) s0 hQ r hr

/-! ### Slot-side (`fsSlotImpl` / `fsSlotInit`) session handler soundness -/

section SlotSideEval

private abbrev encSaltSlotAtom (st : SaltSlotSt Pt) : (saltSlotStAtomTy ℓ Pt).denote :=
  SwToV _ (encSaltSlotSt ℓ st)

private abbrev encSlotTbl (σ : ℕ → SaltSlotSt Pt) : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote :=
  fun i => encSaltSlotAtom ℓ Pt (σ i)

private abbrev encSlotSessSt (p : HStP ℓ Pt × (ℕ → SaltSlotSt Pt)) : (slotSessStTy ℓ Pt).denote :=
  (encHybSessSt ℓ Pt p.1, encSlotTbl ℓ Pt p.2)

private lemma liftBaseSamp_eval_slot {Γ : List (Ty SigA)}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr OpsF Γ ((atomicBaseSamplers ℓ Pt).sDom s)) (ρ : Env Γ) :
    (liftBaseSamp (Dh := Dh) (encPt := encPt) (lam := lam) s e).eval ρ =
      (IfaceF).liftP ((atomicBaseSamplers ℓ Pt).samp s (e.eval ρ)) := by
  rcases s with _ | N | (_ | _ | _) <;> rfl

private def hasNoQuery {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    hasNoQuery c && hasNoQuery k
  | _, _, .iter _ _ p | _, _, .findM _ _ p | _, _, .anyM _ _ p | _, _, .mapM _ _ p
  | _, _, .consumeFirstM _ _ p _ | _, _, .foldM _ _ _ p => hasNoQuery p

private def retagSlotToI2 : QueryImpl (OtccaSpecP ℓ Pt) (OracleComp (unifSpec + FsPubSpec ℓ Pt))
  | .inl n => (IfaceF).fwdU n
  | .inr (.inl _) => pure none
  | .inr (.inr _) => pure none

private lemma simulateQ_retagSlotToI2_liftP {α : Type} (p : ProbComp α) :
    simulateQ (retagSlotToI2 ℓ Pt) ((slotOtccaTargetIface ℓ Pt).liftP p) = (IfaceF).liftP p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih =>
    simp only [Iface.liftP, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    exact bind_congr ih

section SimQLoops
variable {ι₁ ι₂ : Type} {S₁ : OracleSpec.{0, 0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
  (impl : QueryImpl S₁ (OracleComp S₂))

private lemma simulateQ_iterM {α : Type} (f : α → OracleComp S₁ α) (n : ℕ) (a : α) :
    simulateQ impl (iterM f n a) = iterM (fun x => simulateQ impl (f x)) n a := by
  induction n generalizing a with
  | zero => rfl
  | succ _ ih => simp only [iterM, simulateQ_bind]; exact bind_congr ih

private lemma simulateQ_findML {α : Type} (p : α → OracleComp S₁ Bool) (xs : List α) :
    simulateQ impl (findML p xs) = findML (fun x => simulateQ impl (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [findML, simulateQ_bind]; exact bind_congr fun b => by cases b <;> simp [ih]

private lemma simulateQ_anyML {α : Type} (p : α → OracleComp S₁ Bool) (xs : List α) :
    simulateQ impl (anyML p xs) = anyML (fun x => simulateQ impl (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [anyML, simulateQ_bind]; exact bind_congr fun b => by cases b <;> simp [ih]

private lemma simulateQ_mapML {α β : Type} (f : α → OracleComp S₁ β) (xs : List α) :
    simulateQ impl (mapML f xs) = mapML (fun x => simulateQ impl (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [mapML, simulateQ_bind]; exact bind_congr fun _ => by simp [ih]

private lemma simulateQ_consumeFirstML {α : Type} (p : α → OracleComp S₁ Bool) (mk : α → α) (xs : List α) :
    simulateQ impl (consumeFirstML p mk xs) = consumeFirstML (fun x => simulateQ impl (p x)) mk xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [consumeFirstML, simulateQ_bind]; exact bind_congr fun b => by cases b <;> simp [ih]

private lemma simulateQ_foldML {α β : Type} (f : α → β → OracleComp S₁ β) (xs : List α) (b : β) :
    simulateQ impl (foldML f b xs) = foldML (fun x acc => simulateQ impl (f x acc)) b xs := by
  induction xs generalizing b with
  | nil => rfl
  | cons _ _ ih => simp only [foldML, simulateQ_bind]; exact bind_congr ih

end SimQLoops

private lemma liftNoQuerySlotComp_eval_eq_retag
    (dflt : Expr OpsF [] (.opt wireSaltCtT)) (dfltM : Expr OpsF [] (.opt PlainT))
    {Γ : List (Ty SigA)} {t : Ty SigA}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hno : hasNoQuery c = true) (ρ : Env Γ) :
    (liftNoQuerySlotComp (Dh := Dh) (encPt := encPt) (lam := lam) dflt dfltM c).eval ρ =
      simulateQ (retagSlotToI2 ℓ Pt) (c.eval ρ) := by
  induction c with
  | ret _ => simp [liftNoQuerySlotComp, Comp.eval, liftFsExpr_eval]
  | bind _ _ ihc ihk =>
    simp only [hasNoQuery, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, simulateQ_bind, ihc hno.1 ρ]
    exact bind_congr fun _ => ihk hno.2 _
  | ite b _ _ ihc ihd =>
    simp only [hasNoQuery, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, liftFsExpr_eval]; cases b.eval ρ <;> simp [ihc hno.1, ihd hno.2]
  | caseOpt e _ _ ihn ihs =>
    simp only [hasNoQuery, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, liftFsExpr_eval]; cases e.eval ρ <;> simp [ihn hno.1, ihs hno.2]
  | caseSum e _ _ ihl ihr =>
    simp only [hasNoQuery, Bool.and_eq_true] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, liftFsExpr_eval]; cases e.eval ρ <;> simp [ihl hno.1, ihr hno.2]
  | sample _ _ => simp only [liftNoQuerySlotComp, liftBaseSamp_eval_slot, Comp.eval, simulateQ_retagSlotToI2_liftP]
  | query _ _ => simp [hasNoQuery] at hno
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [hasNoQuery] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, liftFsExpr_eval, simulateQ_iterM, simulateQ_findML,
      simulateQ_anyML, simulateQ_mapML, simulateQ_consumeFirstML]
    congr 1; funext _; exact ih hno _
  | foldM _ _ _ _ ih =>
    simp only [hasNoQuery] at hno
    simp only [liftNoQuerySlotComp, Comp.eval, simulateQ_foldML, liftFsExpr_eval]; congr 1; funext _ _; exact ih hno _

private lemma simulateQ_comp {ι₁ ι₂ : Type} {S₁ : OracleSpec.{0, 0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (f₂ : QueryImpl S₂ m) (f₁ : QueryImpl S₁ (OracleComp S₂)) {α : Type} (oa : OracleComp S₁ α) :
    simulateQ f₂ (simulateQ f₁ oa) = simulateQ (fun i => simulateQ f₂ (f₁ i)) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih => simp [simulateQ_bind, simulateQ_query, ih]

private lemma retagSlotToI2_coinSimEquiv_liftP {α : Type}
    (oa : OracleComp (OtccaSpecP ℓ Pt) α) (p : ProbComp α)
    (h : CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU oa ((slotOtccaTargetIface ℓ Pt).liftP p)) :
    CoinSimEquiv (IfaceF).fwdU (simulateQ (retagSlotToI2 ℓ Pt) oa) ((IfaceF).liftP p) := by
  refine ⟨fun {σ} impl hv s => ?_⟩
  let implSlot : QueryImpl (OtccaSpecP ℓ Pt) (StateT σ ProbComp)
    | .inl n => impl (.inl n) | .inr (.inl _) => pure none | .inr (.inr _) => pure none
  have hcomp : ∀ oa' : OracleComp (OtccaSpecP ℓ Pt) α,
      simulateQ impl (simulateQ (retagSlotToI2 ℓ Pt) oa') = simulateQ implSlot oa' := fun oa' => by
    rw [simulateQ_comp]; congr 1; funext q; rcases q with _ | (_ | _) <;> simp [retagSlotToI2, implSlot]
  rw [hcomp, ← simulateQ_retagSlotToI2_liftP ℓ Pt p, hcomp]
  exact h.run_eq implSlot ⟨hv.coin_eq⟩ s

private theorem liftFsSlotComp_eval {Γ : List (Ty SigA)} {t : Ty SigA}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) (ρ : Env Γ) :
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c).eval ρ = c.eval ρ := by
  induction c with
  | ret _ | sample _ _ => simp only [liftFsSlotComp, Comp.eval, liftFsExpr_eval]
  | query _ _ => simp only [liftFsSlotComp, Comp.eval]; rw [liftFsExpr_eval]
  | bind _ _ ihc ihk => simp only [liftFsSlotComp, Comp.eval, ihc]; exact bind_congr fun _ => ihk _
  | ite b _ _ ihc ihd =>
    simp only [liftFsSlotComp, Comp.eval, liftFsExpr_eval]; cases b.eval ρ <;> simp [ihc, ihd]
  | caseOpt e _ _ ihn ihs =>
    simp only [liftFsSlotComp, Comp.eval, liftFsExpr_eval]; cases e.eval ρ <;> simp [ihn, ihs]
  | caseSum e _ _ ihl ihr =>
    simp only [liftFsSlotComp, Comp.eval, liftFsExpr_eval]; cases e.eval ρ <;> simp [ihl, ihr]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [liftFsSlotComp, Comp.eval, liftFsExpr_eval]; congr 1; funext _; exact ih _
  | foldM _ _ _ _ ih =>
    simp only [liftFsSlotComp, Comp.eval, liftFsExpr_eval]; congr 1; funext _ _; exact ih _

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma slotOtccaTargetIface_liftP_eq_liftM {α : Type} (p : ProbComp α) :
    (slotOtccaTargetIface ℓ Pt).liftP p = (liftM p : OracleComp (OtccaSpecP ℓ Pt) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ ih =>
    simp only [Iface.liftP, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, monadLift_bind]
    exact bind_congr ih

private lemma iface_liftP_map {S : Sig} {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I : Iface S T) {α β : Type} (f : α → β) (p : ProbComp α) :
    f <$> I.liftP p = I.liftP (f <$> p) := by
  simp only [Iface.liftP, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure]

private lemma iface_liftP_bind {S : Sig} {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I : Iface S T) {α β : Type} (p : ProbComp α) (k : α → ProbComp β) :
    (I.liftP p >>= fun a => I.liftP (k a)) = I.liftP (p >>= k) := by
  simp only [Iface.liftP, simulateQ_bind]

private lemma hasNoQuery_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    hasNoQuery (Comp.renameM ξ c) = hasNoQuery c := by
  induction c generalizing Δ <;> simp [Comp.renameM, hasNoQuery, *]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma noQuerySlot_compilePureComp {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (OtccaSpecP ℓ Pt)}
    (M : PureMacroBundle
      O₁ (atomicFsOps ℓ Pt C encT) I₁ (slotOtccaTargetIface ℓ Pt))
    (hsamp : ∀ s, hasNoQuery (M.sampMacro s) = true) {Γ : List (Ty S₁)} {t : Ty S₁}
    (c : Comp O₁ I₁ Γ t) (hc : hasNoQuery c = true) :
    hasNoQuery (compilePureComp M c) = true := by
  induction c with
  | ret _ => rfl
  | query _ _ => simp [hasNoQuery] at hc
  | sample s _ => simp [compilePureComp, hasNoQuery, hasNoQuery_renameM, hsamp s]
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [hasNoQuery, Bool.and_eq_true] at hc; simp [compilePureComp, hasNoQuery, ih1 hc.1, ih2 hc.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp [compilePureComp, hasNoQuery, ih hc]

omit [Zero Pt] [SampleableType Pt] in
private lemma swOpMacro_eval' (hinj : Function.Injective encT) (o) (x) :
    (swOpMacro (Pt := Pt) C ℓ encT idOf o).eval
      (.cons (SwToV _ x) .nil) =
    SwToV _ ((saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1).eval o x) := by
  have hsl : ∀ (i : ℕ) (a : Header Pt × LibsignalMsgPublicPart),
      slotAdOfV (ℓ := ℓ) (Pt := Pt) (i, fig8PubAdV a) = (i, a) :=
    fun _ _ => by simp [slotAdOfV, fig8PubAdOfV_fig8PubAdV]
  have hct : ∀ e : LCt, wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) ((e.1.1, e.1.2), salt32V e.2) = e :=
    fun ⟨⟨_, _⟩, _⟩ => by simp [wireSaltCtOfV, salt32OfV_salt32V]
  rcases o with (_ | _ | _ | _ | _ | _ | _) | ((_ | _ | _ | _ | _ | _ | _) | (_ | _ | _ | _))
  all_goals dsimp only [swOpMacro, swBaseTy, swToDen,
    mapTy, toVal, saltWireOps, slotAdTy,
    lctTy, wireTagTy, Ops.sum, Sum.elim,
    otccaOps, libsignalAeadKeyIndexedAd,
    wireOps, id]
  · rcases x with ⟨_, ⟨_, _⟩, _⟩; rw [aeadKEncExpr_eval]; simp [slotAdOfV, fig8PubAdOfV_fig8PubAdV, wireSaltCtV, salt32V]
  · rcases x with ⟨mk, ⟨i, a⟩, e⟩; rw [aeadKDecExpr_eval]; simp only [hsl, hct]
    cases (lAeadK C clampedProtoSignalCodec ℓ encT idOf).dec mk ((i, a.1), a.2) e <;> rfl
  · rcases x with ⟨_, _⟩; rw [saltOfSlotAdExpr_eval]; simp [Expr.eval, slotAdOfV, fig8PubAdOfV_fig8PubAdV, salt32V]
  · rcases x with ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩; rw [eqSlotAdExpr_eval ℓ Pt C encT hinj]
    simp only [Expr.eval, env_get_zero, slotAdOfV, fig8PubAdOfV_fig8PubAdV]; by_cases h : (i₁, a₁) = (i₂, a₂) <;> simp [h]
  · rcases x with ⟨m₁, m₂⟩; rw [eqPlainExpr_eval]; simp only [Expr.eval, env_get_zero]; by_cases h : m₁ = m₂ <;> simp [h]
  · rcases x with ⟨c₁, c₂⟩; rw [eqWireSaltCtExpr_eval]; simp only [Expr.eval, env_get_zero, hct]; by_cases h : c₁ = c₂ <;> simp [h]
  · rcases x with ⟨_, _⟩; rw [eqSaltExpr_eval]; simp [Expr.eval, salt32OfV_salt32V]
  · rcases x with ⟨_, ⟨_, _⟩, _⟩; rw [aeadREncExpr_eval]; simp [slotAdOfV, fig8PubAdOfV_fig8PubAdV, wireSaltCtV, salt32V]
  · rcases x with ⟨seed, ⟨i, a⟩, e⟩; rw [aeadRDecExpr_eval]; simp only [hsl, hct]; cases (AeadRC).dec seed (i, a) e <;> rfl
  · rcases x with ⟨_, _⟩; rw [saltOfSlotAdExpr_eval]; simp [Expr.eval, slotAdOfV, fig8PubAdOfV_fig8PubAdV, salt32V]
  · rcases x with ⟨⟨i₁, a₁⟩, ⟨i₂, a₂⟩⟩; rw [eqSlotAdExpr_eval ℓ Pt C encT hinj]
    simp only [Expr.eval, env_get_zero, slotAdOfV, fig8PubAdOfV_fig8PubAdV]; by_cases h : (i₁, a₁) = (i₂, a₂) <;> simp [h]
  · rcases x with ⟨m₁, m₂⟩; rw [eqPlainExpr_eval]; simp only [Expr.eval, env_get_zero]; by_cases h : m₁ = m₂ <;> simp [h]
  · rcases x with ⟨c₁, c₂⟩; rw [eqWireSaltCtExpr_eval]; simp only [Expr.eval, env_get_zero, hct]; by_cases h : c₁ = c₂ <;> simp [h]
  · rcases x with ⟨_, _⟩; rw [eqSaltExpr_eval]; simp [Expr.eval, salt32OfV_salt32V]
  · rcases x with ⟨_, ⟨_, _⟩, _⟩; dsimp only [fig8PubAdV]; rw [lIdsExpr_eval]; simp [Expr.eval]
  · rcases x with ⟨_, _⟩; rw [lHeaderExpr_eval]; simp [Expr.eval, slotAdOfV, fig8PubAdOfV_fig8PubAdV]
  · rcases x with ⟨_, _⟩; rw [eqWireSignalHdrExpr_eval]; simp only [Expr.eval, env_get_zero, wireSignalHdrOfV_wireSignalHdrV]
  · rw [fitPlainExpr_eval]; rfl

omit [Zero Pt] [SampleableType Pt] in
private lemma slotSwSamp_coinSimEquiv' (s) (x) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).eval
        (.cons (SwToV ((slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).smp.sDom s) x) .nil))
      (SwToV ((slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).smp.sTy s) <$>
        (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).liftP
          ((slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).smp.samp s x)) := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · rcases x with ⟨i, a⟩
    exact sampleIdeal_base_coinSimEquiv ℓ Pt C encT (slotOtccaTargetIface ℓ Pt)
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun b _ => by cases b <;> rfl) i a
  · exact .of_eq (by simp [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface, otccaIface,
      Iface.withSamp, ReductionDsl.Samplers.sum, Iface.liftP, unifSamplers, Comp.eval,
      atomicBaseSamplers, AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
  · exact .of_eq (by simp [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface, otccaIface,
      Iface.withSamp, ReductionDsl.Samplers.sum, Iface.liftP, unifSamplers, Comp.eval,
      atomicBaseSamplers, AtomicBaseUnif.sort, swBaseTy, mapTy, toVal])
  · exact (sampleMsgKeyComp_coinSimEquiv ℓ Pt C encT (I := slotOtccaTargetIface ℓ Pt)
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun b _ => by cases b <;> rfl) _).trans (.of_eq rfl)
  · exact .of_eq (by
      dsimp only [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface, saltWireSig,
        SaltWireSort.den, otccaIface, Iface.withSamp, ReductionDsl.Samplers.sum, Sum.elim,
        Iface.liftP, unifSamplers, slotKeySort, Comp.eval, atomicBaseSamplers, AtomicBaseUnif.sort,
        AtomicSort.den, swBaseTy, mapTy, toVal, swToDen]
      simp only [id_map]; rfl)

omit [Zero Pt] [SampleableType Pt] in
private lemma slotSwQuery_coinSimEquiv' (g) (x) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).queryMacro g).eval
        (.cons (SwToV ((slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).dom g) x) .nil))
      (SwToV ((slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).cod g) <$>
        ((slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).dec g x <$>
          liftM ((OtccaSpecP ℓ Pt).query
            ((slotOtccaIface C clampedProtoSignalCodec ℓ encT 1).enc g x)))) := by
  cases g <;> (
    apply CoinSimEquiv.of_eq
    dsimp only [slotSwMacroBundle, slotOtccaTargetIface, slotOtccaIface,
      saltWireSig, SaltWireSort.den,
      slotAdTy, lctTy, wireTagTy,
      Iface.withSamp, otccaIface, Ty.denote, Comp.eval, Expr.eval,
      swBaseTy, mapTy, toVal, swToDen, slotAdOfV, wireSaltCtOfV, id] at x ⊢)
  · rcases x with ⟨⟨_, _⟩, _⟩; simp only [env_get_zero, Functor.map_map]; rw [fig8PubAdOfV_fig8PubAdV]; congr 1
  · rcases x with ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩; simp only [env_get_zero, Functor.map_map]
    rw [fig8PubAdOfV_fig8PubAdV, salt32OfV_salt32V]; congr 1; funext r; cases r <;> rfl

private abbrev slotSaltByCodec (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec) (nf : Bool) :
    QueryImpl (OtccaSpecP ℓ Pt) (StateT (SaltSlotSt Pt) ProbComp) :=
  if nf then slotSaltImplNF C codec ℓ encT idOf false
  else slotSaltImpl C codec ℓ encT idOf false

private abbrev slotSaltImplByNf (nf : Bool) := slotSaltByCodec ℓ Pt C encT idOf clampedProtoSignalCodec nf
private abbrev slotSaltProtoByNf (nf : Bool) := slotSaltByCodec ℓ Pt C encT idOf protoSignalCodec nf

omit [Zero Pt] [SampleableType Pt] in
private lemma slotSaltByCodec_support_length (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (nf : Bool) (t : (OtccaSpecP ℓ Pt).Domain) (σ : ℕ → SaltSlotSt Pt) :
    ∀ z ∈ support ((slotLift (slotSaltByCodec ℓ Pt C encT idOf codec nf) t).run σ),
      ∀ i, (z.2 i).table.length ≤ (σ i).table.length + (if t.isRight then 1 else 0) := by
  intro z hz i
  rcases t with _ | q
  · simp only [slotLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
      StateT.run_monadLift, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨_, -, rfl⟩ := hz; simp
  · simp only [slotLift_inr, Sum.isRight_inr, ↓reduceIte] at hz ⊢
    rcases q with ⟨h, m⟩ | ⟨h, e⟩ <;> (
      simp only [slotLiftOtcca, StateT.run_mk, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨⟨r, s'⟩, hs', rfl⟩ := hz
      by_cases hi : i = h.1
      · subst hi; simp only [Function.update_self]; cases nf
        · exact slotSaltImpl_support_length C codec ℓ encT idOf false _ (σ h.1) (r, s') hs'
        · exact slotSaltImplNF_support_length C codec ℓ encT idOf false _ (σ h.1) (r, s') hs'
      · simp [Function.update_of_ne hi])

private def qSlotRaw (nf : Bool) (qSim : ℕ) :
    QueryImpl (OtccaSpecP ℓ Pt)
      (StateT ((Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) (OracleComp (unifSpec + FsPubSpec ℓ Pt)))
  | .inl n => StateT.lift ((IfaceF).fwdU n)
  | .inr (.inl (h, m)) => StateT.mk fun tbl =>
      Prod.map (Option.map (wireSaltCtOfV (ℓ := ℓ) (Pt := Pt))) id <$>
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim .enc).eval
          (.cons ((h.1, fig8PubAdV (ℓ := ℓ) (Pt := Pt) h.2), m) (.cons tbl .nil))
  | .inr (.inr (h, e)) => StateT.mk fun tbl =>
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim .dec).eval
        (.cons ((h.1, fig8PubAdV (ℓ := ℓ) (Pt := Pt) h.2), wireSaltCtV (ℓ := ℓ) (Pt := Pt) e)
          (.cons tbl .nil))

private theorem slotOtccaImpl_coinSimEquiv (hinj : Function.Injective encT) (nf : Bool) (qSim : ℕ)
    (σ : ℕ → SaltSlotSt Pt) (hσ : ∀ i, (σ i).table.length ≤ qSim)
    (q : (otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt).Domain) :
    CoinSimEquiv (IfaceF).fwdU
      ((qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim (.inr q)).run (encSlotTbl ℓ Pt σ))
      ((IfaceF).liftP (Prod.map id (encSlotTbl ℓ Pt) <$>
        (slotLift (slotSaltImplByNf ℓ Pt C encT idOf nf) (.inr q)).run σ)) := by
  have hNoSamp : ∀ s, hasNoQuery ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) = true :=
    fun s => by rcases s with ⟨⟩ | (_ | _ | (_ | _)) <;> rfl
  have hPipe : ∀ {aT rT : Ty (saltWireSig Pt ℓ)} {R : Type}
      (c : Comp (saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1)
        (slotOtccaIface C clampedProtoSignalCodec ℓ encT 1)
        [CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ, aT]
        (.prod rT (CryptoGames.Ratchet.LibsignalInst.Costed.saltSlotStTy (Pt := Pt) ℓ)))
      (hcNo : hasNoQuery c = true) (i : ℕ) (a : aT.denote) (aV : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) aT).denote)
      (haV : SwToV aT a = aV) (decR : (mapTy (swBaseTy (Pt := Pt) (ℓ := ℓ)) rT).denote → R)
      (encR : R → rT.denote) (hR : ∀ r, decR (SwToV rT (encR r)) = r)
      (m : ProbComp (R × SaltSlotSt Pt))
      (heval : c.eval (.cons (encSaltSlotSt ℓ (σ i)) (.cons a .nil)) =
        (slotOtccaTargetIface ℓ Pt).liftP (Prod.map encR (encSaltSlotSt ℓ) <$> m)),
      CoinSimEquiv (IfaceF).fwdU
        (Prod.map decR id <$>
          (((liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
            (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c)).renameM renId2).eval
            (.cons (encSlotTbl ℓ Pt σ i) (.cons aV (.cons (encSlotTbl ℓ Pt σ) .nil))) >>=
          fun res => pure (res.1, fun j => if j = i then res.2 else encSlotTbl ℓ Pt σ j)))
        ((IfaceF).liftP (Prod.map id (encSlotTbl ℓ Pt) <$>
          (m >>= fun x => pure (x.1, Function.update σ i x.2)))) := by
    intro aT rT R c hcNo i a aV haV decR encR hR m heval
    subst haV
    have hren := renId2_eval
      (liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam) .none .none
        (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c))
      (encSaltSlotAtom ℓ Pt (σ i)) (SwToV aT a) (.cons (encSlotTbl ℓ Pt σ) .nil)
    erw [hren, liftNoQuerySlotComp_eval_eq_retag ℓ Pt C Dh encPt encT lam .none .none _
      (noQuerySlot_compilePureComp ℓ Pt C encT (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) hNoSamp c hcNo)]
    have hcomp := (compilePureComp_coinSimEquiv
      (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) (swOpMacro_eval' ℓ Pt C encT idOf hinj)
      (slotSwSamp_coinSimEquiv' ℓ Pt C encT idOf) (slotSwQuery_coinSimEquiv' ℓ Pt C encT idOf)
      c (.cons (encSaltSlotSt ℓ (σ i)) (.cons a .nil))).trans (.of_eq (by rw [heval, iface_liftP_map]))
    refine (CoinSimEquiv.map _ (CoinSimEquiv.bind (retagSlotToI2_coinSimEquiv_liftP ℓ Pt _ _ hcomp)
      fun _ => .refl _)).trans (.of_eq ?_)
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    have hlp : ∀ {α : Type} (x : α), (pure x : OracleComp (unifSpec + FsPubSpec ℓ Pt) α) = (IfaceF).liftP (pure x) := fun _ => rfl
    conv_lhs => arg 2; ext x; rw [hlp]
    rw [iface_liftP_bind]; congr 1; simp only [bind_assoc, pure_bind]
    refine bind_congr fun ⟨r, s'⟩ => ?_; congr 1
    refine Prod.ext (hR r) (funext fun j => ?_)
    by_cases hj : j = i <;> simp [hj, Prod.map, slotSwMacroBundle, encSlotTbl, encSaltSlotAtom, toVal]
  rcases q with ⟨h, m⟩ | ⟨h, e⟩
  · dsimp only [qSlotRaw, slotOtccaImpl, StateT.run_mk, Comp.eval, Expr.eval]
    simp only [env_get_zero, env_get_succ, pure_bind, slotLift_inr, slotLiftOtcca]
    refine hPipe (slotSaltEncC (Γ := []) C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim) rfl
      h.1 (h, m) ((h.1, fig8PubAdV h.2), m) rfl (Option.map wireSaltCtOfV) id
      (fun r => by
        rcases r with _ | ⟨⟨_, _⟩, _⟩
        · rfl
        · change some ((_, _), salt32OfV (salt32V _)) = _; rw [salt32OfV_salt32V]; rfl)
      ((slotSaltImplByNf ℓ Pt C encT idOf nf (.inr (.inl (h, m)))).run (σ h.1)) ?_
    have henc : (slotSaltImplByNf ℓ Pt C encT idOf nf (.inr (.inl (h, m)))).run (σ h.1) =
        (slotSaltImpl C clampedProtoSignalCodec ℓ encT idOf false (.inr (.inl (h, m)))).run (σ h.1) := by
      cases nf <;> rfl
    rw [slotSaltEncC_eval C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim (σ h.1) (hσ h.1) h m .nil,
      ← henc, ← slotOtccaTargetIface_liftP_eq_liftM ℓ Pt]
  · dsimp only [qSlotRaw, slotOtccaImpl, StateT.run_mk, Comp.eval, Expr.eval]
    simp only [env_get_zero, env_get_succ, pure_bind, slotLift_inr, slotLiftOtcca]
    have h := hPipe (slotSaltDecC (Γ := []) C clampedProtoSignalCodec ℓ encT idOf 1 1 nf false qSim) rfl
      h.1 (h, e) ((h.1, fig8PubAdV h.2), wireSaltCtV e) rfl id id (fun r => by cases r <;> rfl)
      ((slotSaltImplByNf ℓ Pt C encT idOf nf (.inr (.inr (h, e)))).run (σ h.1)) (by
        cases nf
        · rw [slotSaltDecC_false_eval C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim (σ h.1) (hσ h.1) h e .nil,
            ← slotOtccaTargetIface_liftP_eq_liftM ℓ Pt]; rfl
        · rw [slotSaltDecC_true_eval C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim (σ h.1) (hσ h.1) h e .nil,
            ← slotOtccaTargetIface_liftP_eq_liftM ℓ Pt]; rfl)
    rw [Prod.map_id, id_map] at h; exact h

private lemma substQueryComp_slot_eval (nf : Bool) (qSim : ℕ)
    {Γ Δ : List (Ty SigA)} {t : Ty SigA}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr OpsF Δ u)
    (rExpr : Expr OpsF Δ (.tbl (saltSlotStAtomTy ℓ Pt)))
    (c : Comp OpsF (slotOtccaTargetIface ℓ Pt) Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hρ : ∀ ⦃u⦄ (v : Var Γ u), (envMap v).eval ρ₂ = ρ₁.get v) :
    (substQueryComp (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := IfaceF)
      (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      envMap rExpr c).eval ρ₂ =
    (simulateQ (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
      (c.eval ρ₁)).run (rExpr.eval ρ₂) := by
  have he : ∀ {Γ' : List (Ty SigA)} (em : ∀ ⦃u⦄, Var Γ' u → Expr OpsF Δ u) (r₁ : Env Γ'),
      (∀ ⦃u⦄ (v : Var Γ' u), (em v).eval ρ₂ = r₁.get v) → r₁ = evalEnvMap em ρ₂ := by
    intro Γ' em r₁ hr
    induction r₁ with
    | nil => rfl
    | cons _ _ ih => simp only [evalEnvMap]; exact congrArg₂ Env.cons (hr .zero).symm (ih _ (fun _ v => hr v.succ))
  rw [he envMap ρ₁ hρ]
  exact substQueryComp_eval (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := IfaceF)
    (fun s {_} e => liftBaseSamp s e)
    (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    (fun s {_} e ρ r => by
      rw [liftBaseSamp_eval_slot, simulateQ_liftP_of_fwdU (slotOtccaTargetIface ℓ Pt) IfaceF _
        (fun n st => by dsimp only [slotOtccaTargetIface, qSlotRaw]; rw [simulateQ_HasQuery_query]; exact stateT_run_lift _ st)])
    (fun g x r => by
      cases g with
      | enc =>
        rcases x with ⟨⟨i, aV⟩, m⟩
        dsimp only [slotOtccaTargetIface, qSlotRaw, slotAdOfV]
        rw [fig8PubAdV_fig8PubAdOfV, StateT.run_map, StateT.run_mk, Functor.map_map]; symm
        calc _ = id <$> _ := by
              congr 1; funext ⟨res, _⟩; cases res <;> simp [Prod.map, wireSaltCtV_wireSaltCtOfV]
          _ = _ := id_map _
      | dec =>
        rcases x with ⟨⟨i, aV⟩, eV⟩
        dsimp only [slotOtccaTargetIface, qSlotRaw, slotAdOfV]
        rw [fig8PubAdV_fig8PubAdOfV, wireSaltCtV_wireSaltCtOfV, StateT.run_map, StateT.run_mk]
        exact (id_map _).symm)
    envMap rExpr c ρ₂

private lemma qSlotRaw_coinSimEquiv_trans (nf : Bool) (qSim : ℕ) {α : Type}
    {oa₁ oa₂ : OracleComp (OtccaSpecP ℓ Pt) α}
    (h : CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU oa₁ oa₂)
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) :
    CoinSimEquiv (IfaceF).fwdU
      ((simulateQ (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim) oa₁).run tbl)
      ((simulateQ (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim) oa₂).run tbl) :=
  coinSimEquiv_simulateQ_run (IfaceF).fwdU
    (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    (fun _ _ => stateT_run_lift _ _) h tbl

private theorem simulateQ_qSlotRaw_of_bound (hinj : Function.Injective encT)
    (nf : Bool) (qSim : ℕ) {α : Type} (oa : OracleComp (OtccaSpecP ℓ Pt) α) :
    ∀ (m : ℕ), oa.IsQueryBoundP (fun t => t.isRight = true) m →
      ∀ (σ : ℕ → SaltSlotSt Pt) (n : ℕ), (∀ i, (σ i).table.length ≤ n) → n + m ≤ qSim →
        CoinSimEquiv (IfaceF).fwdU
          ((simulateQ (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim) oa).run
            (encSlotTbl ℓ Pt σ))
          ((IfaceF).liftP (Prod.map id (encSlotTbl ℓ Pt) <$>
            (simulateQ (slotLift (slotSaltImplByNf ℓ Pt C encT idOf nf)) oa).run σ)) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _; exact .of_eq rfl
  | query_bind t k ih =>
    intro m hb σ n hσ hnm
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [simulateQ_query_bind, monadLift_self, OracleQuery.input_query,
      OracleQuery.cont_query, StateT.run_bind, map_bind]
    rcases t with u | q
    · have hstep : (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim (.inl u)).run
          (encSlotTbl ℓ Pt σ) =
          (IfaceF).liftP (Prod.map id (encSlotTbl ℓ Pt) <$>
            (slotLift (slotSaltImplByNf ℓ Pt C encT idOf nf) (.inl u)).run σ) := by
        dsimp only [qSlotRaw, fsaeadHeaderIface]
        simp only [slotLift_inl, QueryImpl.liftTarget_apply,
          QueryImpl.ofLift_apply, StateT.run_lift, StateT.run_monadLift, Iface.liftP,
          map_eq_bind_pure_comp, Function.comp_def, monadLift_self, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, simulateQ_pure, Prod.map, id_eq,
          bind_assoc, pure_bind]; rfl
      rw [hstep, ← iface_liftP_map]; simp only [bind_map_left]
      refine coinSimEquiv_liftP_bind_of_support IfaceF (.refl _) fun z hz => ?_
      have hpres := slotSaltByCodec_support_length ℓ Pt C encT idOf clampedProtoSignalCodec nf (.inl u) σ z hz
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpres
      have hbu := hb.2 z.1; simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte] at hbu
      exact ih z.1 m hbu z.2 n (fun i => (hpres i).trans (hσ i)) hnm
    · have hm : 0 < m := hb.1.resolve_left (by simp)
      refine (CoinSimEquiv.bind (slotOtccaImpl_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj nf qSim σ
        (fun i => (hσ i).trans (by omega)) q) fun _ => .refl _).trans ?_
      rw [← iface_liftP_map]; simp only [bind_map_left]
      refine coinSimEquiv_liftP_bind_of_support IfaceF (.refl _) fun z hz => ?_
      have hpres := slotSaltByCodec_support_length ℓ Pt C encT idOf clampedProtoSignalCodec nf (.inr q) σ z hz
      simp only [Sum.isRight_inr, ↓reduceIte] at hpres
      have hbu := hb.2 z.1; simp only [Sum.isRight_inr, ↓reduceIte] at hbu
      exact ih z.1 (m - 1) hbu z.2 (n + 1)
        (fun i => (hpres i).trans (Nat.add_le_add_right (hσ i) 1)) (by omega)

private theorem liftSlotHybStep_coinSimEquiv (hinj : Function.Injective encT)
    {qTy rTy : Ty SigA} {R : Type} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
    (qV : qTy.denote) (s : HStP ℓ Pt) (σ : ℕ → SaltSlotSt Pt) (encRes : R → rTy.denote)
    (oa : OracleComp (OtccaSpecP ℓ Pt) (R × HStP ℓ Pt))
    (hc : CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (c.eval (.cons qV (.cons (encHybSessSt ℓ Pt s) .nil)))
      ((fun z => (encRes z.1, encHybSessSt ℓ Pt z.2)) <$> oa))
    {m n : ℕ} (hbound : oa.IsQueryBoundP (fun t => t.isRight = true) m)
    (hσ : ∀ i, (σ i).table.length ≤ n) (hnm : n + m ≤ qSim) :
    CoinSimEquiv (IfaceF).fwdU
      ((liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c).eval
        (.cons qV (.cons (encSlotSessSt ℓ Pt (s, σ)) .nil)))
      ((IfaceF).liftP ((fun z => (encRes z.1.1, encSlotSessSt ℓ Pt (z.1.2, z.2))) <$>
        (simulateQ (slotLift (slotSaltImplByNf ℓ Pt C encT idOf nf)) oa).run σ)) := by
  dsimp only [liftSlotHybStep, Comp.eval]
  rw [substQueryComp_slot_eval ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim
    envSwapFst2 (.snd (.var (.succ .zero))) (liftFsSlotComp c)
    (ρ₁ := .cons qV (.cons (encHybSessSt ℓ Pt s) .nil))
    (ρ₂ := .cons qV (.cons (encSlotSessSt ℓ Pt (s, σ)) .nil))
    (fun ⦃_⦄ v => by rcases v with _ | (_ | v) <;> first | rfl | exact nomatch v),
    liftFsSlotComp_eval]
  dsimp only [Expr.eval, encSlotSessSt]; simp only [env_get_zero, env_get_succ]
  refine (CoinSimEquiv.bind (qSlotRaw_coinSimEquiv_trans ℓ Pt C Dh encPt encT (idOf := idOf)
    (lam := lam) nf qSim hc _) fun _ => .refl _).trans ?_
  have hmap_run :
      (simulateQ (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
        ((fun z => (encRes z.1, encHybSessSt ℓ Pt z.2)) <$> oa)).run (encSlotTbl ℓ Pt σ) =
      Prod.map (fun z => (encRes z.1, encHybSessSt ℓ Pt z.2)) id <$>
        (simulateQ (qSlotRaw ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim) oa).run
          (encSlotTbl ℓ Pt σ) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, Prod.map, id_eq]
  rw [hmap_run, bind_map_left]
  refine (CoinSimEquiv.bind (simulateQ_qSlotRaw_of_bound ℓ Pt C Dh encPt encT idOf lam hinj nf qSim oa
    m hbound σ n hσ hnm) fun _ => .refl _).trans (.of_eq ?_)
  rw [← iface_liftP_map]; simp only [bind_map_left, Prod.map, id_eq]
  have hpure : ∀ z : (R × HStP ℓ Pt) × (ℕ → SaltSlotSt Pt),
      (pure (encRes z.1.1, (encHybSessSt ℓ Pt z.1.2, encSlotTbl ℓ Pt z.2)) :
        OracleComp (unifSpec + FsPubSpec ℓ Pt) _) =
      (IfaceF).liftP (pure (encRes z.1.1, encSlotSessSt ℓ Pt (z.1.2, z.2))) := fun _ => rfl
  conv_lhs => arg 2; ext z; rw [hpure z]
  rw [iface_liftP_bind]; simp only [map_eq_bind_pure_comp, Function.comp_def]

private def SlotOptInv (n : ℕ) (os : Option (HStP ℓ Pt × (ℕ → SaltSlotSt Pt))) : Prop :=
  match os with
  | none => True
  | some (s, tbl) => HInv maxForwardJumps n s.1 ∧ ∀ i, (tbl i).table.length ≤ n

private lemma fst_mem_support_simulateQ_run {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (oa : OracleComp spec α) :
    ∀ st, ∀ z ∈ support ((simulateQ impl oa).run st), z.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
    intro _ _ hz; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; simp
  | query_bind t _ ih =>
    intro _ _ hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r, -, hz'⟩ := hz
    exact (mem_support_bind_iff _ _ _).2 ⟨r.1, mem_support_query t r.1, ih r.1 r.2 _ hz'⟩

omit [Zero Pt] [SampleableType Pt] in
private lemma fsSlotInit_inv (n : ℕ) :
    ∀ s ∈ support (fsSlotInit (pure fun _ => ({} : SaltSlotSt Pt)) :
        ProbComp (HStP ℓ Pt × (ℕ → SaltSlotSt Pt))),
      HInv maxForwardJumps n s.1.1 ∧ ∀ i, (s.2 i).table.length ≤ n := by
  intro s hs
  simp only [fsSlotInit, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hs
  obtain ⟨b, -, rfl⟩ := hs
  exact ⟨(HInv.init b).mono (Nat.zero_le n), fun _ => Nat.zero_le n⟩

omit [Zero Pt] [SampleableType Pt] in
private lemma slotSaltImplByNf_proto_eq_of_not_otEncBad (nf : Bool) (t : (OtccaSpecP ℓ Pt).Domain)
    (ht : ¬ OtEncBadP t = true) :
    slotSaltImplByNf ℓ Pt C encT idOf nf t = slotSaltProtoByNf ℓ Pt C encT idOf nf t := by
  rcases t with _ | (⟨⟨i, a⟩, m⟩ | ⟨_, _⟩)
  · cases nf <;> simp [slotSaltImplByNf, slotSaltProtoByNf, slotSaltByCodec,
      slotSaltImpl, slotSaltImplNF]
  · have ha : atomicShortB a.2 = true := by simpa [otEncBad] using ht
    have henc : ∀ mk, (lAeadK C clampedProtoSignalCodec ℓ encT idOf).enc mk ((i, a.1), a.2) m =
        (lAeadK C protoSignalCodec ℓ encT idOf).enc mk ((i, a.1), a.2) m :=
      fun mk => lAeadK_clamped_enc_eq C ℓ encT idOf mk ((i, a.1), a.2) m ha
    cases nf <;> simp only [slotSaltImplByNf, slotSaltProtoByNf, slotSaltByCodec, ↓reduceIte,
      Bool.false_eq_true, slotSaltImpl,
      slotSaltImplNF, henc]
  · cases nf <;> simp [slotSaltImplByNf, slotSaltProtoByNf, slotSaltByCodec,
      slotSaltImpl, slotSaltImplNF,
      lAeadK_clamped_dec_eq]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma run_simulateQ_eq_of_dis_slot {κ : Type} {spec : OracleSpec.{0, 0} κ} {α σ : Type}
    {impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)} {dis : κ → Prop} [DecidablePred dis]
    (oa : OracleComp spec α) (hoa : oa.IsQueryBoundP dis 0) (s : σ)
    (hstep : ∀ t s, ¬dis t → (impl₁ t).run s = (impl₂ t).run s) :
    (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => rfl
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hoa
    have hndis : ¬dis t := by simpa using hoa.1
    have hk := hoa.2; simp only [hndis, ↓reduceIte] at hk
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [hstep t s hndis]; exact bind_congr fun z => ih z.1 (hk z.1) z.2

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma slot_multiEncIdxWith_clamped_eq (N i : ℕ)
    (a : Header Pt × LibsignalMsgPublicPart) (msg : Plain ℓ) (ha : atomicShortB a.2 = true) :
    multiEncIdxWith (m := OracleComp (OtccaSpecP ℓ Pt)) (CK := BitVec 256)
      IdealC AeadRC 0 N (some (otOpsWith IdealC)) i a msg =
    multiEncIdxWith (m := OracleComp (OtccaSpecP ℓ Pt)) (CK := BitVec 256)
      IdealP AeadRP 0 N (some (otOpsWith IdealP)) i a msg := by
  unfold multiEncIdxWith
  refine congrArg (Bind.bind getH) (funext fun st => ?_)
  have hk : multiKind 0 N (some (otOpsWith IdealC)) st i =
      multiKind 0 N (some (otOpsWith IdealP)) st i := rfl
  rw [hk]; generalize multiKind 0 N _ st i = κ
  have hid := lIdeal_clamped_eq C ℓ encT (i, a) ha
  have hkeys : ∀ K, (AeadRC).enc K (i, a) msg = (AeadRP).enc K (i, a) msg :=
    fun K => lAeadR_clamped_enc_eq C ℓ encT idOf K (i, a) msg ha
  cases κ <;> simp only [otOpsWith, hid, hkeys]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma slotMultiReceiveH_clamped_eq (N : ℕ) (la : Bool)
    (hint : Option (Plain ℓ)) (a : Header Pt × LibsignalMsgPublicPart) (c : ℕ × LCt) :
    multiReceiveH AeadRC CPrg maxForwardJumps (hp N 0 la) N
      (DG CPrg) (some (otOpsWith IdealC)) hint a c =
    multiReceiveH AeadRP CPrg maxForwardJumps (hp N 0 la) N
      (DG CPrg) (some (otOpsWith IdealP)) hint a c := by
  have hDec : ∀ h' i a' e,
      multiDecIdx (m := OracleComp (OtccaSpecP ℓ Pt)) (CK := BitVec 256)
        AeadRC 0 N (some (otOpsWith IdealC)) h' i a' e =
      multiDecIdx (m := OracleComp (OtccaSpecP ℓ Pt)) (CK := BitVec 256)
        AeadRP 0 N (some (otOpsWith IdealP)) h' i a' e := by
    intro h' i a' e; unfold multiDecIdx
    cases h' with
    | some _ => rfl
    | none =>
      refine congrArg (Bind.bind getH) (funext fun st => ?_)
      have hk : multiKind 0 N (some (otOpsWith IdealC)) st i =
          multiKind 0 N (some (otOpsWith IdealP)) st i := rfl
      rw [hk, lAeadR_clamped_dec_eq]
      generalize multiKind 0 N _ st i = κ; cases κ <;> rfl
  unfold multiReceiveH; dsimp only [hp, Option.getD]; simp only [hDec]; rfl

omit [Zero Pt] [SampleableType Pt] in
private lemma slot_multiOraclesWith_qb_one
    (ideal : ℕ × (Header Pt × LibsignalMsgPublicPart) → ProbComp LCt)
    (ae : CryptoGames.AEADScheme (BitVec 256) (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt)
    (N : ℕ) (la : Bool) (t : (FsSpecP ℓ Pt).Domain) (s : HStP ℓ Pt) :
    ((multiOraclesWith ideal ae CPrg maxForwardJumps (hp N 0 la) N
      (DG CPrg) (some (otOpsWith ideal)) t).run s).IsQueryBoundP
      (fun q => q.isRight = true) 1 := by
  refine (qb_multiOraclesWith_step
    ideal ae CPrg maxForwardJumps (Q := fun q => q.isRight = true)
    (fun _ => by simp) N la 1 1 (fun _ _ _ _ _ _ => Nat.zero_lt_one)
    (fun _ _ _ _ _ _ => Nat.zero_lt_one) t s).mono ?_
  split_ifs <;> omega

private abbrev slotHybI0 :=
  otccaIface (S := realFsSig ℓ Pt)
    (.prod .nat (bt .ad))
    (bt .msg) (bt .ct) IdealC 1
private abbrev slotHybIm :=
  (slotHybI0 ℓ Pt C encT).withSamp
    (unifSamplers fsStateSampleSort (fun _ => 1))

private def slotHybSIdeal {Δ}
    (ia : Expr (realHybO ℓ Pt C encT idOf) Δ (.prod .nat (bt .ad))) :
    Comp (realHybO ℓ Pt C encT idOf) (slotHybIm ℓ Pt C encT) Δ (bt .ct) :=
  Comp.sample (I := slotHybIm ℓ Pt C encT) (Sum.inl ()) ia

private def slotHybSEnc {Δ}
    (iam : Expr (realHybO ℓ Pt C encT idOf) Δ
      (.prod (.prod .nat (bt .ad)) (bt .msg))) :
    Comp (realHybO ℓ Pt C encT idOf) (slotHybIm ℓ Pt C encT) Δ (bt .ct) :=
  .bind (Comp.query (I := slotHybIm ℓ Pt C encT) OtccaTag.enc iam)
    (.caseOpt (.var .zero) (slotHybSIdeal ℓ Pt C encT idOf (.fst (exprWk1 iam))) (.ret (.var .zero)))

private def slotHybSDec {Δ}
    (iae : Expr (realHybO ℓ Pt C encT idOf) Δ
      (.prod (.prod .nat (bt .ad)) (bt .ct))) :
    Comp (realHybO ℓ Pt C encT idOf) (slotHybIm ℓ Pt C encT) Δ (.opt (bt .msg)) :=
  Comp.query (I := slotHybIm ℓ Pt C encT) OtccaTag.dec iae

omit [Zero Pt] [SampleableType Pt] in
private theorem compilePureComp_multi_coinSimEquiv (hinj : Function.Injective encT)
    {Γ : List (Ty (realFsSig ℓ Pt))} {t : Ty (realFsSig ℓ Pt)}
    (c : Comp (realHybO ℓ Pt C encT idOf) (slotHybIm ℓ Pt C encT) Γ t) (ρ : Env Γ) :
    CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      ((compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c).eval
        (mapPureEnv (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (hybToDen (Pt := Pt) (ℓ := ℓ)) ρ))
      (HybToV t <$> c.eval ρ) :=
  compilePureComp_coinSimEquiv (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
    (hybOpMacro_eval_local ℓ Pt C encT idOf hinj)
    (fun s x => by
      rcases s with ⟨⟩ | (_ | N | (_ | _))
      · rcases x with ⟨i, a⟩
        exact sampleIdeal_base_coinSimEquiv ℓ Pt C encT (slotOtccaTargetIface ℓ Pt)
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
          (fun b _ => by cases b <;> rfl) i a
      · exact .of_eq rfl
      · exact .of_eq (by
          dsimp only [multiMacroBundle, slotOtccaTargetIface, Iface.withSamp, ReductionDsl.Samplers.sum,
            Sum.elim, otccaIface, Iface.liftP, unifSamplers, fsStateSampleSort, fsSig, Comp.eval,
            atomicBaseSamplers, AtomicBaseUnif.sort, AtomicSort.den, toVal, hybToDen, hybBaseTy, mapTy]
          exact (id_map _).symm)
      · exact .of_eq rfl
      · exact .of_eq rfl)
    (fun g x => by
      cases g <;> (
        apply CoinSimEquiv.of_eq
        dsimp only [multiMacroBundle, slotOtccaTargetIface, Iface.withSamp, otccaIface, fsSig, bt,
          Ty.denote, Comp.eval, Expr.eval, hybBaseTy, mapTy, toVal, hybToDen, slotAdOfV, id] at x ⊢)
      · rcases x with ⟨⟨_, _⟩, _⟩; simp only [env_get_zero, Functor.map_map]; rw [fig8PubAdOfV_fig8PubAdV]
      · rcases x with ⟨⟨_, _⟩, _⟩; simp only [env_get_zero, Functor.map_map]
        rw [fig8PubAdOfV_fig8PubAdV, wireSaltCtOfV_wireSaltCtV]; congr 1; funext r; cases r <;> rfl)
    c ρ

private theorem initSlotSessComp_coinSimEquiv (hinj : Function.Injective encT) :
    CoinSimEquiv (IfaceF).fwdU
      ((initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)).eval .nil)
      ((IfaceF).liftP (encSlotSessSt ℓ Pt <$> fsSlotInit (pure fun _ => ({} : SaltSlotSt Pt)))) := by
  refine .of_eq ?_
  dsimp only [initSlotSessComp, Comp.eval, fsSlotInit]
  have hmap : (encSlotSessSt ℓ Pt <$> (do
      let σ ← (pure fun _ => ({} : SaltSlotSt Pt))
      let b ← ($ᵗ Bool : ProbComp Bool)
      pure (hInit b .unknown, σ))) =
      (($ᵗ Bool : ProbComp Bool) >>= fun b =>
        pure (encSlotSessSt ℓ Pt (hInit b .unknown, fun _ => {}))) := by simp
  rw [hmap]; simp only [Iface.liftP, simulateQ_bind]
  exact bind_congr fun b => by
    dsimp only [Expr.eval]; rw [initHybSessStExpr_eval ℓ Pt C Dh encPt encT idOf lam hinj b]; rfl

omit [Zero Pt] [SampleableType Pt] in
private lemma slot_fsSlotImpl_cs_eq (nf la : Bool) (N : ℕ) (s : HStP ℓ Pt) (σ : ℕ → SaltSlotSt Pt) :
    (fsSlotImpl IdealP AeadRP CPrg maxForwardJumps N la (slotSaltProtoByNf ℓ Pt C encT idOf nf)
      (.inl (.inl (.inl (.inr ()))))).run (s, σ) =
    (fun r => (r.1, (r.2, σ))) <$>
      (fsImpl IdealP AeadRP CPrg maxForwardJumps (hp 0 0 la) (.inl (.inl (.inl (.inr ()))))).run s := by
  change (do
      let r ← (simulateQ (slotLift (slotSaltProtoByNf ℓ Pt C encT idOf nf))
        ((corruptSenderH (m := OracleComp (OtccaSpecP ℓ Pt))
          (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
          CPrg (hp N 0 la) ()).run s)).run σ
      return (r.1.1, (r.1.2, r.2))) =
    (fun r => (r.1, (r.2, σ))) <$>
      (corruptSenderH (m := ProbComp)
        (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
        CPrg (hp 0 0 la) ()).run s
  rcases s with ⟨st, sl⟩
  unfold corruptSenderH senderKey
    reveal
  dsimp only [hp, getH, modifyH,
    onH]
  simp only [StateT.run_bind, StateT.run_mk, StateT.run_get, map_pure, pure_bind]
  cases st.ended
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases la
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_mk, pure_bind]
      rcases st.senderCorruptedAt with _ | _ <;> rcases st.corrKey with _ | _ <;> rcases sl with ⟨_⟩ | _ | _ <;>
        simp [StateT.run_bind, StateT.run_pure, StateT.run_mk, StateT.run_modify,
          simulateQ_bind, simulateQ_pure, CryptoVerification.E2E.Signed.SessionFS.slotLift_liftM_run,
          map_eq_bind_pure_comp]
    · simp [StateT.run_pure, StateT.run_mk, StateT.run_modify, simulateQ_pure]
  · simp [StateT.run_pure, simulateQ_pure]

private theorem slotHyb_hliftP {α : Type} (p : ProbComp α) :
    (slotHybI0 ℓ Pt C encT).liftP p = (liftM p : OracleComp (OtccaSpecP ℓ Pt) α) :=
  otccaIface_liftP _ _ _ IdealC 1 p

private theorem slotStep_of_body_coinSimEquiv (hinj : Function.Injective encT)
    {argT resT : Ty (realFsSig ℓ Pt)} (nf la : Bool) (qSim N n : ℕ)
    (body : Comp (realHybO ℓ Pt C encT idOf) (slotHybIm ℓ Pt C encT)
      [.prod argT (realStTy ℓ Pt), argT, realStTy ℓ Pt] (.prod resT (realStTy ℓ Pt)))
    (argV : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) argT).denote) (arg : argT.denote)
    (harg : HybToV argT arg = argV) (s : HStP ℓ Pt) (σ : ℕ → SaltSlotSt Pt)
    (q : (FsSpecP ℓ Pt).Domain)
    (encR : (FsSpecP ℓ Pt).Range q → (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) resT).denote)
    (decR : resT.denote → (FsSpecP ℓ Pt).Range q)
    (hmap : ∀ r : resT.denote, HybToV resT r = encR (decR r))
    (hbody : Prod.map decR id <$>
        body.eval (.cons (arg, encSt s)
          (.cons arg (.cons (encSt s) .nil))) =
      Prod.map id encSt <$>
        (multiOraclesWith IdealP AeadRP CPrg maxForwardJumps (hp N 0 la) N
          (DG CPrg) (some (otOpsWith IdealP)) q).run s)
    (hBad : ((multiOraclesWith IdealP AeadRP CPrg maxForwardJumps (hp N 0 la) N
        (DG CPrg) (some (otOpsWith IdealP)) q).run s).IsQueryBoundP
      (fun t => OtEncBadP t = true) 0)
    (hσ : ∀ i, (σ i).table.length ≤ n) (hn1 : n + 1 ≤ qSim) :
    CoinSimEquiv (IfaceF).fwdU
      ((liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
          (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body))).eval
        (.cons argV (.cons (encSlotSessSt ℓ Pt (s, σ)) .nil)))
      ((IfaceF).liftP (Prod.map encR (encSlotSessSt ℓ Pt) <$>
        (fsSlotImpl IdealP AeadRP CPrg maxForwardJumps N la
          (slotSaltProtoByNf ℓ Pt C encT idOf nf) q).run (s, σ))) := by
  let ρ_src : Env [argT, realStTy ℓ Pt] := .cons arg (.cons (encSt s) .nil)
  have hρ : mapPureEnv (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (hybToDen (Pt := Pt) (ℓ := ℓ)) ρ_src =
      .cons argV (.cons (encHybSessSt ℓ Pt s) .nil) := by
    change Env.cons (HybToV argT arg) (Env.cons (encHybSessSt ℓ Pt s) .nil) = _; rw [harg]
  let oa_p := (multiOraclesWith IdealP AeadRP CPrg maxForwardJumps
    (hp N 0 la) N (DG CPrg)
    (some (otOpsWith IdealP)) q).run s
  let src := Comp.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body
  let c_hyb := compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) src
  have hc : CoinSimEquiv (slotOtccaTargetIface ℓ Pt).fwdU
      (c_hyb.eval (.cons argV (.cons (encHybSessSt ℓ Pt s) .nil)))
      ((fun z => (encR z.1, encHybSessSt ℓ Pt z.2)) <$> oa_p) := by
    erw [← hρ]
    refine (compilePureComp_multi_coinSimEquiv ℓ Pt C encT idOf hinj src ρ_src).trans (.of_eq ?_)
    have hm : ∀ p : OracleComp (OtccaSpecP ℓ Pt) (resT.denote × (realStTy ℓ Pt).denote),
        HybToV (.prod resT (realStTy ℓ Pt)) <$> p =
        Prod.map encR (HybToV (realStTy ℓ Pt)) <$> (Prod.map decR id <$> p) := fun p => by
      rw [Functor.map_map]; refine congrFun (congrArg Functor.map ?_) p
      funext ⟨r1, _⟩; exact Prod.ext (hmap r1) rfl
    dsimp only [src, Comp.eval]; rw [pure_bind]; erw [hm, hbody]; rw [Functor.map_map]
    refine congrFun (congrArg Functor.map ?_) _; funext ⟨_, _⟩; rfl
  refine (liftSlotHybStep_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj nf qSim c_hyb
    argV s σ encR oa_p hc (slot_multiOraclesWith_qb_one ℓ Pt C IdealP AeadRP N la q s) hσ hn1).trans
    (.of_eq (congrArg (IfaceF).liftP ?_))
  have hLiftEq : ∀ t st, ¬ OtEncBadP t = true →
      (slotLift (slotSaltImplByNf ℓ Pt C encT idOf nf) t).run st =
        (slotLift (slotSaltProtoByNf ℓ Pt C encT idOf nf) t).run st := by
    intro t st ht
    rcases t with _ | (⟨h, m⟩ | ⟨h, e⟩)
    · simp only [slotLift_inl]
    · simp only [slotLift_inr, slotLiftOtcca]
      rw [slotSaltImplByNf_proto_eq_of_not_otEncBad ℓ Pt C encT idOf nf (.inr (.inl (h, m))) ht]
    · simp only [slotLift_inr, slotLiftOtcca]
      rw [slotSaltImplByNf_proto_eq_of_not_otEncBad ℓ Pt C encT idOf nf (.inr (.inr (h, e))) ht]
  rw [run_simulateQ_eq_of_dis_slot oa_p hBad σ hLiftEq]
  dsimp only [fsSlotImpl, StateT.run_mk, oa_p]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map]

private theorem slotStep_coinSimEquiv (hinj : Function.Injective encT) (stage la : Bool) (qR : ℕ)
    (g : FSAEADTag) (payload : ((IfaceF).dom g).denote) (endedPub : Bool)
    (os : Option (HStP ℓ Pt × (ℕ → SaltSlotSt Pt))) (n : ℕ) (hn : n < 2 * qR + 4)
    (hInv : SlotOptInv ℓ Pt n os) (hNoCr : g ≠ .cr)
    (hShort : ¬ FsEncBadP ((IfaceF).enc g payload) = true) :
    let N := authHopCutoff maxForwardJumps qR la
    let qSim := 2 * qR + 4
    CoinSimEquiv (IfaceF).fwdU
      ((runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
        (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
        (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) g).eval
        (.cons payload (.cons (endedPub, os.map (encSlotSessSt ℓ Pt)) .nil)))
      ((IfaceF).liftP ((fun z => ((IfaceF).dec g payload z.1.1, (z.1.2, z.2.map (encSlotSessSt ℓ Pt)))) <$>
        (simulateQ (fwd (lazyInit (fsSlotInit (pure fun _ => ({} : SaltSlotSt Pt)))
          (fsSlotImpl IdealP AeadRP CPrg maxForwardJumps N la
            (slotSaltProtoByNf ℓ Pt C encT idOf stage))))
          ((PubRedP ℓ Pt ((IfaceF).enc g payload)).run endedPub)).run os)) := by
  intro N qSim
  have hIdeal : SampleIdealRel (I := slotHybIm ℓ Pt C encT)
      AeadRC CPrg 1 1 (slotHybSIdeal ℓ Pt C encT idOf) IdealC := fun {_} _ _ => by
    dsimp only [slotHybSIdeal, Comp.eval, liftP_withSamp,
      samp_withSamp_inl, otccaIface,
      idealSamplers]
    exact slotHyb_hliftP ℓ Pt C encT _
  have hEnc : SpecialEncRel (I := slotHybIm ℓ Pt C encT)
      AeadRC CPrg 1 1 (some (slotHybSEnc ℓ Pt C encT idOf))
      (some (otOpsWith IdealC)) := fun {_} ρ' iam => by
    dsimp only [slotHybSEnc, otOpsWith, Comp.eval]
    change ((id <$> query (spec := OtccaSpecP ℓ Pt) (.inr (.inl (iam.eval ρ')))) >>= _) = _
    rw [id_map]; refine bind_congr fun r => ?_
    cases r with
    | none =>
      exact (hIdeal (Env.cons (t := .opt (bt .ct)) none ρ')
        (.fst (exprWk1 iam))).trans (by dsimp only [Expr.eval]; erw [exprWk1_eval])
    | some _ => rfl
  have hDec : SpecialDecRel (I := slotHybIm ℓ Pt C encT)
      AeadRC CPrg 1 1 (some (slotHybSDec ℓ Pt C encT idOf))
      (some (otOpsWith IdealC)) := fun {_} ρ' iae => by
    change id <$> query (spec := OtccaSpecP ℓ Pt) (.inr (.inr (iae.eval ρ'))) = _; exact id_map _
  have hQu : ∀ u, ¬ OtEncBadP (.inl u) = true := fun _ => by simp [otEncBad]
  have hNonEncBad : ∀ t, fsEncQ t = false → ∀ s,
      ((multiOraclesWith IdealP AeadRP CPrg maxForwardJumps (hp N 0 la) N
        (DG CPrg) (some (otOpsWith IdealP)) t).run s).IsQueryBoundP
        (fun q => OtEncBadP q = true) 0 := fun t hno s => by
    refine (qb_multiOraclesWith_step
      IdealP AeadRP CPrg maxForwardJumps (Q := fun q => OtEncBadP q = true) hQu N la 1 0
      (fun _ _ _ _ _ _ => Nat.zero_lt_one)
      (fun _ _ _ _ _ h => by simp [otEncBad] at h) t s).mono ?_
    simp [hno]
  have hQbEncStep : ∀ (a : Header Pt × LibsignalMsgPublicPart) (ha : atomicShortB a.2 = true)
      (m : Plain ℓ) (k : ℕ) (f : LCt → StateT (HStP ℓ Pt) (OracleComp (OtccaSpecP ℓ Pt)) (Option (ℕ × LCt))),
      (∀ c, CryptoGames.FSAEAD.Thm5.QB (fun q => OtEncBadP q = true) (f c) 0) →
      CryptoGames.FSAEAD.Thm5.QB (fun q => OtEncBadP q = true)
        (genUpTo CPrg (hp N 0 la) (DG CPrg) k >>= fun _ =>
          multiEncIdxWith IdealP AeadRP 0 N (some (otOpsWith IdealP)) k a m >>= f) 0 :=
    fun a ha m _ _ hf => qb_bind0 (qb_genUpTo hQu CPrg (hp N 0 la) (DG CPrg) _) fun _ =>
      qb_bind_r (qb_multiEncIdx_at IdealP AeadRP hQu N _ a m (fun _ _ => by simp [otEncBad, ha])) hf
  refine runLazyPubSess_coinSimEquiv ℓ Pt C Dh encPt encT lam (encSlotSessSt ℓ Pt)
    (fun st => HInv maxForwardJumps n st.1.1 ∧ ∀ i, (st.2 i).table.length ≤ n)
    _ _ _ _ _ _ _ _ _ g payload endedPub os
    (initSlotSessComp_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj)
    (fun s hs => fsSlotInit_inv ℓ Pt n s hs) (fun ⟨_, _⟩ hos => by subst hos; exact hInv)
    ?_ ?_ ?_ (fun hg => (hNoCr hg).elim) ?_ ?_
  · intro hdr pv m hg hpay ⟨s, σ⟩ ⟨hs, hσ⟩; subst hg; cases hpay; unfold slotTrStep
    have hsh := not_encBadMsg_short_tr ℓ Pt hShort
    refine slotStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la qSim N n
      (argT := .prod (bt .ad) (bt .msg)) (resT := .opt (.prod .nat (bt .ct)))
      _ ((hdr, pv), m) ((hdr, lpubOfV pv), m)
      (by change ((hdr, lpubV (lpubOfV pv)), m) = _; rw [lpubV_lpubOfV]) s σ
      (.inl (.inl (.inl (.inl (.inl ((hdr, lpubOfV pv), m)))))) (Option.map lctV) id (hybLct_map ℓ Pt) ?_ ?_ hσ hn
    · rw [Prod.map_id, id_map]
      refine (transmitBody_eval AeadRC CPrg 1 1 (slotHyb_hliftP ℓ Pt C encT) _ maxForwardJumps N
        (hp N 0 la) rfl IdealC (slotHybSIdeal ℓ Pt C encT idOf) hIdeal
        (some (slotHybSEnc ℓ Pt C encT idOf)) (some (otOpsWith IdealC)) hEnc
        (hdr, lpubOfV pv) m s hs.keys_sent).trans (congrArg (Functor.map _) ?_)
      change (multiTransmitHWith _ _ _ _ _ _ _ _).run s = (multiTransmitHWith _ _ _ _ _ _ _ _).run s
      simp only [multiTransmitHWith, hp, Option.getD,
        slot_multiEncIdxWith_clamped_eq ℓ Pt C encT idOf N _ (hdr, lpubOfV pv) m hsh]
    · change ((multiTransmitHWith IdealP AeadRP CPrg (hp N 0 la) N (DG CPrg)
        (some (otOpsWith IdealP)) ((hdr, lpubOfV pv), m)).run s).IsQueryBoundP _ 0
      unfold multiTransmitHWith
      refine (qb_bind0 qb_getH fun _ => ?_) s; split_ifs
      · exact qb_pure _ _
      · exact hQbEncStep (hdr, lpubOfV pv) hsh m _ _ fun _ => qb_bind0 (qb_modifyH _) fun _ => qb_pure _ _
  · intro hdr pv0 m0 pv1 m1 hg hpay ⟨s, σ⟩ ⟨hs, hσ⟩; subst hg; cases hpay; unfold slotChStep
    have hsh := not_encBadMsg_short_ch ℓ Pt hShort
    refine slotStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la qSim N n
      (argT := .prod (bt .ad) (.prod (bt .msg) (bt .msg))) (resT := .opt (.prod .nat (bt .ct)))
      _ ((hdr, pv0), (m0, m1)) ((hdr, lpubOfV pv0), (m0, m1))
      (by change ((hdr, lpubV (lpubOfV pv0)), (m0, m1)) = _; rw [lpubV_lpubOfV]) s σ
      (.inl (.inl (.inl (.inl (.inr ((hdr, lpubOfV pv0), m0, m1)))))) (Option.map lctV) id (hybLct_map ℓ Pt) ?_ ?_ hσ hn
    · rw [Prod.map_id, id_map]
      refine (challengeBody_eval AeadRC CPrg 1 1 (slotHyb_hliftP ℓ Pt C encT) _ maxForwardJumps N
        (hp N 0 la) rfl IdealC (slotHybSIdeal ℓ Pt C encT idOf) hIdeal
        (some (slotHybSEnc ℓ Pt C encT idOf)) (some (otOpsWith IdealC)) hEnc
        (hdr, lpubOfV pv0) m0 m1 s hs.keys_sent).trans (congrArg (Functor.map _) ?_)
      change (multiChallengeHWith _ _ _ _ _ _ _ _).run s = (multiChallengeHWith _ _ _ _ _ _ _ _).run s
      simp only [multiChallengeHWith, hp, Option.getD,
        slot_multiEncIdxWith_clamped_eq ℓ Pt C encT idOf N _ (hdr, lpubOfV pv0) _ hsh]
    · change ((multiChallengeHWith IdealP AeadRP CPrg (hp N 0 la) N (DG CPrg)
        (some (otOpsWith IdealP)) ((hdr, lpubOfV pv0), m0, m1)).run s).IsQueryBoundP _ 0
      unfold multiChallengeHWith
      refine (qb_bind0 qb_getH fun _ => ?_) s; split_ifs
      · exact qb_pure _ _
      all_goals
        exact hQbEncStep (hdr, lpubOfV pv0) hsh _ _ _ fun _ => qb_bind0 (qb_modifyH _) fun _ => qb_pure _ _
  · intro _ ⟨s, σ⟩ ⟨hs, _⟩
    dsimp only [slotCsStep, Comp.eval, Expr.eval, encSlotSessSt]; simp only [env_get_zero, env_get_succ, pure_bind]
    rw [renSwap2_eval, slot_fsSlotImpl_cs_eq ℓ Pt C encT idOf stage la N s σ, Functor.map_map, map_eq_bind_pure_comp]
    exact coinSimEquiv_liftP_map_bind_of_support IfaceF (Prod.map (Option.map fsSendStV) (encHybSessSt ℓ Pt))
      (realCsStep_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj qSim 0 la s (hs.sent_le.trans (Nat.le_of_lt hn)))
      fun ⟨_, _⟩ _ => coinSimEquiv_liftP_pure IfaceF _
  · intro hdr cv p _ _ _ ⟨s, σ⟩ ⟨hs, hσ⟩; unfold slotDlStep
    refine slotStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la qSim N n
      (argT := .prod (bt .ad) (.prod .nat (bt .ct))) (resT := .opt (rrTy (bt .msg)))
      _ ((hdr, lpubV p), cv) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2)) (hybRecvArg_eq ℓ Pt hdr cv p) s σ
      (.inl (.inr ((hdr, p), lctOfV cv))) (Option.map (fsRrEnc (msgT := PlainT) id))
      (Option.map rrDecM) (hybRr_map ℓ Pt) ?_ (hNonEncBad (.inl (.inr ((hdr, p), lctOfV cv))) rfl s) hσ hn
    refine (deliverBody_eval AeadRC CPrg 1 1 (slotHyb_hliftP ℓ Pt C encT)
      (.cons (t := .prod (bt .ad) (.prod .nat (bt .ct))) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2))
        (.cons (encSt s) .nil))
      maxForwardJumps qSim N (hp N 0 la) rfl
      (some (slotHybSDec ℓ Pt C encT idOf)) (some (otOpsWith IdealC)) hDec
      (hdr, p) (lctOfV cv).1 (lctOfV cv).2 s
      hs.keys_recv (hs.transit_len.trans (Nat.le_of_lt hn)) (hs.chal_len.trans (Nat.le_of_lt hn))).trans
      (congrArg (Functor.map _) ?_)
    change (multiDeliverH _ _ _ _ _ _ _ _).run s = (multiDeliverH _ _ _ _ _ _ _ _).run s
    simp only [multiDeliverH, slotMultiReceiveH_clamped_eq ℓ Pt C encT idOf N la]
  · intro hdr cv p _ _ _ ⟨s, σ⟩ ⟨hs, hσ⟩; unfold slotIjStep
    refine slotStep_of_body_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la qSim N n
      (argT := .prod (bt .ad) (.prod .nat (bt .ct))) (resT := .opt (rrTy (bt .msg)))
      _ ((hdr, lpubV p), cv) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2)) (hybRecvArg_eq ℓ Pt hdr cv p) s σ
      (.inr ((hdr, p), lctOfV cv)) (Option.map (fsRrEnc (msgT := PlainT) id))
      (Option.map rrDecM) (hybRr_map ℓ Pt) ?_ (hNonEncBad (.inr ((hdr, p), lctOfV cv)) rfl s) hσ hn
    refine (injectBody_eval AeadRC CPrg 1 1 (slotHyb_hliftP ℓ Pt C encT)
      (.cons (t := .prod (bt .ad) (.prod .nat (bt .ct))) ((hdr, p), ((lctOfV cv).1, (lctOfV cv).2))
        (.cons (encSt s) .nil))
      maxForwardJumps qSim N (hp N 0 la) rfl
      (some (slotHybSDec ℓ Pt C encT idOf)) (some (otOpsWith IdealC)) hDec
      (hdr, p) (lctOfV cv).1 (lctOfV cv).2 s
      hs.keys_recv (hs.transit_len.trans (Nat.le_of_lt hn)) (hs.chal_len.trans (Nat.le_of_lt hn))).trans
      (congrArg (Functor.map _) ?_)
    change (multiInjectH _ _ _ _ _ _ _ _).run s = (multiInjectH _ _ _ _ _ _ _ _).run s
    simp only [multiInjectH, slotMultiReceiveH_clamped_eq ℓ Pt C encT idOf N la]

omit [Zero Pt] [SampleableType Pt] in
private lemma simulateQ_slotLift_proto_support_length (nf : Bool) {α : Type}
    (oa : OracleComp (OtccaSpecP ℓ Pt) α) (m : ℕ) (hb : oa.IsQueryBoundP (fun t => t.isRight = true) m)
    (σ : ℕ → SaltSlotSt Pt) (n : ℕ) (hσ : ∀ i, (σ i).table.length ≤ n) :
    ∀ z ∈ support ((simulateQ (slotLift (slotSaltProtoByNf ℓ Pt C encT idOf nf)) oa).run σ),
      ∀ i, (z.2 i).table.length ≤ n + m := by
  induction oa using OracleComp.inductionOn generalizing m σ n with
  | pure _ =>
    intro _ hz i; simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact (hσ i).trans (Nat.le_add_right n m)
  | query_bind t _ ih =>
    intro z hz i; rw [isQueryBoundP_query_bind_iff] at hb
    simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨r, hr, hz'⟩ := hz
    have hpres := slotSaltByCodec_support_length ℓ Pt C encT idOf protoSignalCodec nf t σ r hr
    cases t with
    | inl _ =>
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpres hb
      exact ih r.1 m (hb.2 r.1) r.2 n (fun j => (hpres j).trans (hσ j)) z hz' i
    | inr _ =>
      have hm : 0 < m := hb.1.resolve_left (by simp)
      simp only [Sum.isRight_inr, ↓reduceIte] at hpres hb
      have := ih r.1 (m - 1) (hb.2 r.1) r.2 (n + 1)
        (fun j => (hpres j).trans (Nat.add_le_add_right (hσ j) 1)) z hz' i
      omega

omit [Zero Pt] in
private theorem slotStep_support_step (stage la : Bool) (qR : ℕ)
    (g : FSAEADTag) (payload : ((IfaceF).dom g).denote) (endedPub : Bool)
    (os : Option (HStP ℓ Pt × (ℕ → SaltSlotSt Pt))) (n : ℕ) (hInv : SlotOptInv ℓ Pt n os) :
    let N := authHopCutoff maxForwardJumps qR la
    ∀ z ∈ support ((simulateQ (fwd (lazyInit (fsSlotInit (pure fun _ => ({} : SaltSlotSt Pt)))
        (fsSlotImpl IdealP AeadRP CPrg maxForwardJumps N la
          (slotSaltProtoByNf ℓ Pt C encT idOf stage))))
        ((PubRedP ℓ Pt ((IfaceF).enc g payload)).run endedPub)).run os),
      SlotOptInv ℓ Pt (n + 1) z.2 := by
  intro N
  refine lazyPubSess_support_step ℓ Pt (P_pre := SlotOptInv ℓ Pt n) (P_post := SlotOptInv ℓ Pt (n + 1))
    (Q := fun st => HInv maxForwardJumps n st.1.1 ∧ ∀ i, (st.2 i).table.length ≤ n)
    _ _ g payload endedPub os hInv
    (fun hpre => by cases os with | none => trivial | some _ => exact ⟨hpre.1.mono (Nat.le_succ n), fun i => (hpre.2 i).trans (Nat.le_succ n)⟩)
    (fun _ s0 hs0 => fsSlotInit_inv ℓ Pt n s0 hs0) (fun _ _ hpre => hpre) (fun q0 ⟨s, σ⟩ ⟨hs, hσ⟩ r hr => ?_)
  dsimp only [fsSlotImpl, StateT.run_mk] at hr
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨z, hz, rfl⟩ := hr
  refine ⟨multiImplWith_inv (T := OtccaSpecP ℓ Pt) IdealP AeadRP CPrg
      (hp N 0 la) N (DG CPrg)
      (some (otOpsWith IdealP)) (.inr q0) s hs z.1
      (fst_mem_support_simulateQ_run _ _ σ z hz),
    simulateQ_slotLift_proto_support_length ℓ Pt C encT idOf stage _ 1
      (slot_multiOraclesWith_qb_one ℓ Pt C IdealP AeadRP N la q0 s) σ n hσ z hz⟩

end SlotSideEval

/-! ### `dslRouterImpl` & pure-aux multi-session simulation bridge -/

private theorem fsMultiPureAuxBundle_query_eval (qep qR B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (MultiHdrIfaceS ℓ Pt sampBV).Tag)
    (z : ((MultiHdrIfaceS ℓ Pt sampBV).dom g).denote) :
    ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 sampBV).queryMacro g).eval
      (.cons (CkaToV _ z) (.cons (idOf .A, idOf .B) .nil)) =
      CkaToV _ <$> ((MultiHdrIfaceS ℓ Pt sampBV).dec g z <$>
        (liftM (OracleSpec.query (spec := unifSpec + OracleSpec.sigma (fun _ : ℕ => FsPubSpec ℓ Pt))
          ((MultiHdrIfaceS ℓ Pt sampBV).enc g z)) :
          OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsPubSpec ℓ Pt)) _)) := by
  have hqv : ∀ {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι} {I : Iface S T}
      {Γ : List (Ty S)} (g' : I.Tag) (x : (I.dom g').denote) (ρ : Env Γ),
      (Comp.query (O := O) (I := I) g' (.var .zero)).eval (.cons x ρ) =
        I.dec g' x <$> liftM (OracleSpec.query (I.enc g' x)) := fun _ _ _ => rfl
  cases g with
  | tr =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, pub, m⟩ <;> (
      dsimp only [fsMultiPureAuxBundle]; erw [hqv]
      dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, MultiHdrIfaceS,
        fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
      rw [lpubOfV_lpubV]; erw [Functor.map_map])
  | ch =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, ⟨pub0, m0⟩, ⟨pub1, m1⟩⟩ <;> (
      dsimp only [fsMultiPureAuxBundle]; erw [hqv]
      dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, MultiHdrIfaceS,
        fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
      rw [lpubOfV_lpubV pub0, lpubOfV_lpubV pub1]; erw [Functor.map_map])
  | cs | cr =>
    rcases z with ⟨sIdx, ⟨⟩⟩
    dsimp only [fsMultiPureAuxBundle]; erw [hqv]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, MultiHdrIfaceS,
      fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
    erw [Functor.map_map]
  | dl | ij =>
    rcases z with ⟨sIdx, ⟨ep, _ | T⟩, c⟩ <;> (
      dsimp only [fsMultiPureAuxBundle]; erw [hqv]
      dsimp only [Option.map, fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, MultiHdrIfaceS,
        fsaeadMultiHeaderAdIface, fsaeadHeaderAdIface, toVal, toDenCKA]
      rw [lctOfV_lctV, Functor.map_map]
      congr 1; funext r; rcases r with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> rfl)

private theorem fsMultiPureAuxBundle_samp_coinSimEquiv (qep qR B0 : ℕ) (s : CKASamp)
    (z : ((MultiHdrIfaceS ℓ Pt ($ᵗ (BitVec 256))).smp.sDom s).denote) :
    Computational.Proofs.ReductionDsl.PureAuxMacroLift.CoinSimEquiv
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU
      (((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).sampMacro s).eval
        (.cons (CkaToV _ z) (.cons (idOf .A, idOf .B) .nil)))
      (CkaToV ((MultiHdrIfaceS ℓ Pt ($ᵗ (BitVec 256))).smp.sTy s) <$>
        (MultiHdrIfaceS ℓ Pt ($ᵗ (BitVec 256))).liftP
          ((MultiHdrIfaceS ℓ Pt ($ᵗ (BitVec 256))).smp.samp s z)) := by
  have hlp : ∀ {α : Type} (p : ProbComp α),
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0).liftP p = (MultiHdrIfaceS ℓ Pt ($ᵗ (BitVec 256))).liftP p :=
    fun _ => rfl
  cases s with
  | bit | i => exact .of_eq ((hlp _).trans (id_map _).symm)
  | kr | kc | ccoins | k =>
    change Computational.Proofs.ReductionDsl.PureAuxMacroLift.CoinSimEquiv
      (fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).liftP sampBV256Atomic) (id <$> _)
    rw [id_map, ← hlp]
    exact coinSimEquiv_liftP (fsaeadMultiAtomicIface ℓ Pt qep qR B0) sampBV256Atomic_evalDistEq

@[expose] def dslRouterImpl (stage la : Bool) (j qR : ℕ) :
    QueryImpl
      (unifSpec + OracleSpec.sigma (fun _ : ℕ => CryptoGames.FSAEAD.spec
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)))
      (StateT (routerStTy ℓ Pt).denote
        (OracleComp (unifSpec + CryptoGames.FSAEAD.spec
          (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
          (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))))
  | .inl n => StateT.lift ((IfaceF).fwdU n)
  | .inr ⟨sIdx, q⟩ =>
    match q with
    | .inl (.inl (.inl (.inl (.inl (hdr, (pub, m)))))) =>
      StateT.mk fun r =>
        Prod.map (Option.map (lctOfV (ℓ := ℓ) (Pt := Pt))) id <$>
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .tr).eval
            (.cons (sIdx, (hdr, (lpubV (ℓ := ℓ) (Pt := Pt) pub, m))) (.cons r .nil))
    | .inl (.inl (.inl (.inl (.inr (hdr, ((pub0, m0), (pub1, m1))))))) =>
      StateT.mk fun r =>
        Prod.map (Option.map (lctOfV (ℓ := ℓ) (Pt := Pt))) id <$>
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .ch).eval
            (.cons (sIdx, (hdr, ((lpubV (ℓ := ℓ) (Pt := Pt) pub0, m0),
              (lpubV (ℓ := ℓ) (Pt := Pt) pub1, m1)))) (.cons r .nil))
    | .inl (.inl (.inl (.inr ()))) =>
      StateT.mk fun r =>
        Prod.map (Option.map (fsSendStOfV (ℓ := ℓ) (Pt := Pt))) id <$>
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .cs).eval
            (.cons (sIdx, ()) (.cons r .nil))
    | .inl (.inl (.inr ())) =>
      StateT.mk fun r =>
        Prod.map (Option.map (Prod.map (fsSendStOfV (ℓ := ℓ) (Pt := Pt))
          (fsRecvStOfV (ℓ := ℓ) (Pt := Pt)))) id <$>
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .cr).eval
            (.cons (sIdx, ()) (.cons r .nil))
    | .inl (.inr (hdr, c)) =>
      StateT.mk fun r =>
        Prod.map (Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          (fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)))) id <$>
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .dl).eval
            (.cons (sIdx, (hdr, lctV (ℓ := ℓ) (Pt := Pt) c)) (.cons r .nil))
    | .inr (hdr, c) =>
      StateT.mk fun r =>
        Prod.map (Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          (fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)))) id <$>
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR .ij).eval
            (.cons (sIdx, (hdr, lctV (ℓ := ℓ) (Pt := Pt) c)) (.cons r .nil))

private theorem dslRouterImpl_hQuery (stage la : Bool) (j qep qR B0 : ℕ)
    (g : FSHdrTag) (sx : ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g).denote)
    (r : (routerStTy ℓ Pt).denote) :
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
      (.cons sx (.cons r .nil)) =
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dec g sx <$>
        dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).enc g sx)).run r := by
  have hRrId : ∀ x : (fsRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote,
      fsRrEnc (msgT := .prod lpubT PlainT) (fun pm => (lpubV pm.1, pm.2))
        (fsRrDec (msgT := .prod lpubT PlainT) (fun pm => (lpubOfV pm.1, pm.2)) x) = x := by
    rintro (⟨⟩ | ⟨_, _ | ⟨_, _⟩⟩) <;> try rfl
    dsimp only [fsRrDec, fsRrEnc, Option.map]; rw [lpubV_lpubOfV]
  rcases sx with ⟨sIdx, x⟩
  cases g <;> (
    try rcases x with ⟨hdr, pv, m⟩
    try rcases x with ⟨hdr, ⟨pv0, m0⟩, ⟨pv1, m1⟩⟩
    try rcases x with ⟨⟩
    try rcases x with ⟨hdr, cv⟩
    conv_lhs => rw [← id_map ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR _).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, dslRouterImpl]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lpubV_lpubOfV, lctV_lctOfV]
    congr 1; funext ⟨o, _⟩
    cases o <;> simp [Prod.map, lctV_lctOfV, fsSendStV_fsSendStOfV, fsRecvStV_fsRecvStOfV, hRrId])

private theorem coinSimEquiv_pubToAD {M₁ M₂ : FsAdv Pt ℓ}
    (h : CoinSimEquiv (IfaceF).fwdU M₁ M₂) :
    CoinSimEquiv (fun n => query (spec := unifSpec + FsSpecP ℓ Pt) (.inl n))
      (pubToAD protoSignalCodec M₁) (pubToAD protoSignalCodec M₂) :=
  (coinSimEquiv_simulateQ_run (fun n => query (spec := unifSpec + FsSpecP ℓ Pt) (.inl n))
    (PubRedP ℓ Pt) (fun _ _ => rfl) h false).map Prod.fst

/-! ### Router simulation equivalence against `lPubSessAdv` / `lPubWireSessAdv` -/

private def fsDomTag : (FsPubSpec ℓ Pt).Domain → FSHdrTag
  | .inl (.inl (.inl (.inl (.inl _)))) => .tr
  | .inl (.inl (.inl (.inl (.inr _)))) => .ch
  | .inl (.inl (.inl (.inr _))) => .cs
  | .inl (.inl (.inr _)) => .cr
  | .inl (.inr _) => .dl
  | .inr _ => .ij

private def fsDomPayload :
    (q : (FsPubSpec ℓ Pt).Domain) → ((IfaceF).dom (toFsTag (fsDomTag ℓ Pt q))).denote
  | .inl (.inl (.inl (.inl (.inl (hdr, (pub, m)))))) => (hdr, (lpubV pub, m))
  | .inl (.inl (.inl (.inl (.inr (hdr, ((pub0, m0), (pub1, m1))))))) =>
    (hdr, ((lpubV pub0, m0), (lpubV pub1, m1)))
  | .inl (.inl (.inl (.inr ()))) | .inl (.inl (.inr ())) => ()
  | .inl (.inr (hdr, c)) | .inr (hdr, c) => (hdr, lctV c)

private def fsDomRetDec :
    (q : (FsPubSpec ℓ Pt).Domain) →
      ((IfaceF).cod (toFsTag (fsDomTag ℓ Pt q))).denote → (FsPubSpec ℓ Pt).Range q
  | .inl (.inl (.inl (.inl (.inl _)))) | .inl (.inl (.inl (.inl (.inr _)))) =>
    Option.map (lctOfV (ℓ := ℓ) (Pt := Pt))
  | .inl (.inl (.inl (.inr ()))) => Option.map (fsSendStOfV (ℓ := ℓ) (Pt := Pt))
  | .inl (.inl (.inr ())) =>
    Option.map (Prod.map (fsSendStOfV (ℓ := ℓ) (Pt := Pt)) (fsRecvStOfV (ℓ := ℓ) (Pt := Pt)))
  | .inl (.inr _) | .inr _ =>
    Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
      (fun pm => (lpubOfV pm.1, pm.2)))

private theorem dslRouterImpl_inr_eq (stage la : Bool) (j qR sIdx : ℕ)
    (q : (FsPubSpec ℓ Pt).Domain) (r : (routerStTy ℓ Pt).denote) :
    (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, q⟩)).run r =
      Prod.map (fsDomRetDec ℓ Pt q) id <$>
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
          (fsDomTag ℓ Pt q)).eval (.cons (sIdx, fsDomPayload ℓ Pt q) (.cons r .nil)) := by
  rcases q with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> rfl

private theorem dslRouterImpl_inr_same (stage la : Bool) (j qR : ℕ)
    (q : (FsPubSpec ℓ Pt).Domain) (r : (routerStTy ℓ Pt).denote) :
    (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨j, q⟩)).run r =
      (query (spec := unifSpec + FsPubSpec ℓ Pt) (.inr q) >>= fun res => pure (res, r)) := by
  rw [dslRouterImpl_inr_eq]
  have hsame : ∀ (g : FSHdrTag) (pay : ((IfaceF).dom (toFsTag g)).denote),
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (j, pay) (.cons r .nil)) =
      (((IfaceF).dec (toFsTag g) pay <$> query ((IfaceF).enc (toFsTag g) pay)) >>= fun v => pure (v, r)) := by
    intro g pay; dsimp only [routerQueryMacro]
    change (if decide (j = j) = true then _ else _) = _; simp only [decide_true, ↓reduceIte]; rfl
  rw [hsame]
  have hRr : ∀ x : ReceiveResult (LibsignalMsgPublicPart × Plain ℓ),
      fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) (fun pm => (lpubOfV pm.1, pm.2))
        (fsRrEnc (msgT := .prod lpubT PlainT) (fun pm => (lpubV pm.1, pm.2)) x) = x :=
    fsRrDec_fsRrEnc _ _ (fun ⟨_, _⟩ => by simp)
  rcases q with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩)
  all_goals
    dsimp only [fsDomTag, fsDomPayload, fsDomRetDec, toFsTag, fsaeadHeaderIface]
    repeat rw [lpubOfV_lpubV]
    repeat rw [lctOfV_lctV]
    simp only [map_bind, bind_map_left, map_pure]
    refine bind_congr fun res => ?_
    cases res with
    | none => rfl
    | some _ =>
      simp only [Prod.map, Option.map, id_eq]
      try rw [lctOfV_lctV]
      try rw [fsSendStOfV_fsSendStV]
      try rw [fsRecvStOfV_fsRecvStV]
      try rw [hRr]
      try exact congrArg (fun x => pure (some x, r)) Prod.eta.symm

private theorem ite_eq_update {α : Type} (f : ℕ → α) (i : ℕ) (v : α) :
    (fun k => if k = i then v else f k) = Function.update f i v :=
  funext fun k => by by_cases hk : k = i <;> simp [Function.update, hk]

private abbrev RealEntryDom := Option (HStP ℓ Pt) × Bool
private abbrev SlotEntryDom := Option (HStP ℓ Pt × (ℕ → SaltSlotSt Pt)) × Bool
private def encRealEntry (e : RealEntryDom ℓ Pt) : (Ty.prod .bool (Ty.opt (hybSessStTy ℓ Pt))).denote :=
  (e.2, e.1.map (encHybSessSt ℓ Pt))
private def encSlotEntry (e : SlotEntryDom ℓ Pt) : (Ty.prod .bool (Ty.opt (slotSessStTy ℓ Pt))).denote :=
  (e.2, e.1.map (encSlotSessSt ℓ Pt))
private def encRouterTbls (tReal : ℕ → RealEntryDom ℓ Pt) (tSlot : ℕ → SlotEntryDom ℓ Pt) :
    (routerStTy ℓ Pt).denote :=
  (fun s => encRealEntry ℓ Pt (tReal s), fun s => encSlotEntry ℓ Pt (tSlot s))

private abbrev realWrapPubImpl (stage la : Bool) (qR : ℕ) :
    QueryImpl (FsPubSpec ℓ Pt) (StateT (RealEntryDom ℓ Pt) ProbComp) :=
  let mSlotR := if stage then authHopCutoff maxForwardJumps qR la else 0
  wrapPubImpl (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2)
    (lazyInit fsInit (fsImpl IdealP AeadRP CPrg maxForwardJumps (hp mSlotR mSlotR la)))

private abbrev slotWrapPubImpl (stage la : Bool) (qR : ℕ) :
    QueryImpl (FsPubSpec ℓ Pt) (StateT (SlotEntryDom ℓ Pt) ProbComp) :=
  wrapPubImpl (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2)
    (lazyInit (fsSlotInit (pure fun _ => ({} : SaltSlotSt Pt)))
      (fsSlotImpl IdealP AeadRP CPrg maxForwardJumps (authHopCutoff maxForwardJumps qR la) la
        (slotSaltProtoByNf ℓ Pt C encT idOf stage)))

private def qNotCr : (FsPubSpec ℓ Pt).Domain → Prop
  | .inl (.inl (.inr _)) => False
  | _ => True

private theorem evalDistEq_probComp_bind_of_support_local {α β : Type} (p : ProbComp α)
    {g₁ g₂ : α → ProbComp β} (hg : ∀ a ∈ support p, g₁ a =ᵈ g₂ a) :
    (p >>= g₁) =ᵈ (p >>= g₂) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hg a (by simp)
  | query_bind _ _ ih =>
    simp only [bind_assoc]
    exact EvalDistEq.rfl.bind fun u => ih u fun a ha =>
      hg a (by simp only [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)

private theorem coinSimEquiv_liftP_map_bind_liftM_of_support
    {S : Sig} {κ α β₁ β₂ γ : Type} {H : OracleSpec.{0, 0} κ}
    (I : Iface S (unifSpec + H)) (hFwd : I.fwdU = fun n => query (spec := unifSpec + H) (.inl n))
    (p : ProbComp α) (f₁ : α → β₁) (f₂ : α → β₂)
    (D₁ : β₁ → OracleComp (unifSpec + H) γ) (D₂ : β₂ → OracleComp (unifSpec + H) γ)
    (hD : ∀ a ∈ support p, CoinSimEquiv I.fwdU (D₁ (f₁ a)) (D₂ (f₂ a))) :
    CoinSimEquiv I.fwdU (I.liftP (f₁ <$> p) >>= D₁)
      ((f₂ <$> (liftM p : OracleComp (unifSpec + H) α)) >>= D₂) := by
  rw [← iface_liftP_map]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  refine ⟨fun {σ} impl hv s => ?_⟩
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  have hL := evalDistEq_simulateQ_liftP I impl hv p s
  have hR : ∀ (p' : ProbComp α) (s' : σ),
      (simulateQ impl (liftM p' : OracleComp (unifSpec + H) α)).run s' =ᵈ (p' >>= fun a => pure (a, s')) := by
    intro p'; induction p' using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind n k ih =>
      intro s'
      change (simulateQ impl ((query (spec := unifSpec + H) (.inl n)) >>= fun u =>
        (liftM (k u) : OracleComp (unifSpec + H) α))).run s' =ᵈ _
      rw [simulateQ_bind, StateT.run_bind]
      refine (((hFwd ▸ hv).coin_eq n s').bind fun z => ih z.1 z.2).trans ?_
      simp only [bind_assoc, pure_bind]; exact EvalDistEq.rfl
  refine ((hL.bind fun _ => EvalDistEq.rfl).trans ?_).trans (((hR p s).bind fun _ => EvalDistEq.rfl).symm)
  simp only [bind_assoc, pure_bind]
  exact evalDistEq_probComp_bind_of_support_local p fun a ha => (hD a ha).run_eq impl hv s

private theorem wrapPubImpl_lazyInit_eq {σ : Type} (init : ProbComp σ)
    (impl : QueryImpl (FsSpecP ℓ Pt) (StateT σ ProbComp))
    (q : (FsPubSpec ℓ Pt).Domain) (endedPub : Bool) (os : Option σ) :
    ((fun z => (fsDomRetDec ℓ Pt q ((IfaceF).dec (toFsTag (fsDomTag ℓ Pt q)) (fsDomPayload ℓ Pt q) z.1.1),
        (z.2, z.1.2))) <$>
      (simulateQ (fwd (lazyInit init impl))
        ((PubRedP ℓ Pt ((IfaceF).enc (toFsTag (fsDomTag ℓ Pt q)) (fsDomPayload ℓ Pt q))).run endedPub)).run os) =
    (wrapPubImpl (fun c : ℕ × LCt => lPubOf protoSignalCodec c.2) (lazyInit init impl) q).run (os, endedPub) := by
  have hRr : ∀ x : ReceiveResult (LibsignalMsgPublicPart × Plain ℓ),
      fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT) (fun pm => (lpubOfV pm.1, pm.2))
        (fsRrEnc (msgT := .prod lpubT PlainT) (fun pm => (lpubV pm.1, pm.2)) x) = x :=
    fsRrDec_fsRrEnc _ _ (fun ⟨_, _⟩ => by simp)
  rcases q with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩)
  all_goals
    dsimp only [fsDomTag, fsDomPayload, fsDomRetDec, toFsTag, fsaeadHeaderIface,
      wrapPubImpl, wrapTrImpl, StateT.run_mk]
    repeat rw [lpubOfV_lpubV]
    repeat rw [lctOfV_lctV]
    simp only [map_eq_bind_pure_comp, Function.comp_def]
    refine bind_congr fun ⟨⟨res, b'⟩, s'⟩ => ?_
    cases res with
    | none => rfl
    | some _ =>
      simp only [Option.map, Prod.map]
      try rw [lctOfV_lctV]
      try rw [fsSendStOfV_fsSendStV]
      try rw [fsRecvStOfV_fsRecvStV]
      try rw [hRr]
      try exact congrArg (fun x => pure (some x, s', b')) Prod.eta.symm

omit [DecidableEq Pt] [Zero Pt] in
private lemma fsDom_enc_eq (q : (FsPubSpec ℓ Pt).Domain) :
    (IfaceF).enc (toFsTag (fsDomTag ℓ Pt q)) (fsDomPayload ℓ Pt q) = .inr q := by
  rcases q with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;>
    simp [fsDomTag, fsDomPayload, toFsTag]

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private lemma fsDom_tag_ne_cr {q : (FsPubSpec ℓ Pt).Domain} (hNoCr : qNotCr ℓ Pt q) :
    toFsTag (fsDomTag ℓ Pt q) ≠ .cr := by
  rcases q with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;>
    simp [qNotCr, fsDomTag, toFsTag] at hNoCr ⊢

private theorem dslRouter_realBranch_coinSimEquiv (hinj : Function.Injective encT)
    (stage la : Bool) (j qR sIdx : ℕ) (q : (FsPubSpec ℓ Pt).Domain)
    (tReal : ℕ → RealEntryDom ℓ Pt) (tSlot : ℕ → SlotEntryDom ℓ Pt)
    (hBranch : (stage = false ∧ j < sIdx) ∨ (stage = true ∧ sIdx < j))
    (n : ℕ) (hn : n < 2 * qR + 4) (hInv : RealOptInv ℓ Pt n (tReal sIdx).1)
    (hNoCr : qNotCr ℓ Pt q) (hShort : ¬ FsEncBadP (.inr q) = true) :
    CoinSimEquiv (IfaceF).fwdU
      ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, q⟩)).run
        (encRouterTbls ℓ Pt tReal tSlot))
      ((IfaceF).liftP
        ((fun w => (w.1, encRouterTbls ℓ Pt (Function.update tReal sIdx w.2) tSlot)) <$>
          (realWrapPubImpl ℓ Pt C encT idOf stage la qR q).run (tReal sIdx))) := by
  let mSlotR := if stage then authHopCutoff maxForwardJumps qR la else 0
  have hMac : (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      (fsDomTag ℓ Pt q)).eval (.cons (sIdx, fsDomPayload ℓ Pt q) (.cons (encRouterTbls ℓ Pt tReal tSlot) .nil)) =
      (fun z => (z.1, (Function.update (encRouterTbls ℓ Pt tReal tSlot).1 sIdx z.2,
        (encRouterTbls ℓ Pt tReal tSlot).2))) <$>
      (runLazyPubSess ℓ Pt C Dh encPt encT lam (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
        (realTrStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR)
        (realChStep ℓ Pt C Dh encPt encT idOf lam mSlotR mSlotR)
        (realCsStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) la) (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) mSlotR mSlotR la)
        (realIjStep ℓ Pt C Dh encPt encT idOf lam (2 * qR + 4) mSlotR mSlotR la)
        (toFsTag (fsDomTag ℓ Pt q))).eval
          (.cons (fsDomPayload ℓ Pt q) (.cons ((encRouterTbls ℓ Pt tReal tSlot).1 sIdx) .nil)) := by
    rcases hBranch with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (
      dsimp only [routerQueryMacro, mSlotR]
      change (if decide (sIdx = j) = true then _ else _) = _; rw [decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (if decide (sIdx < j) = true then _ else _) = _
      try rw [decide_eq_false (by omega : ¬ sIdx < j)]
      try rw [decide_eq_true (by omega : sIdx < j)]
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
        renId2_eval, ite_eq_update, map_eq_bind_pure_comp, Function.comp_def])
  rw [dslRouterImpl_inr_eq, hMac]; simp only [Functor.map_map]
  refine ((realStep_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la qR
    (toFsTag (fsDomTag ℓ Pt q)) (fsDomPayload ℓ Pt q) (tReal sIdx).2 (tReal sIdx).1
    n hn hInv (fsDom_tag_ne_cr ℓ Pt hNoCr) (by rw [fsDom_enc_eq]; exact hShort)).map
    (fun y => (fsDomRetDec ℓ Pt q y.1,
      (Function.update (encRouterTbls ℓ Pt tReal tSlot).1 sIdx y.2,
        (encRouterTbls ℓ Pt tReal tSlot).2)))).trans (.of_eq ?_)
  rw [iface_liftP_map, show tReal sIdx = ((tReal sIdx).1, (tReal sIdx).2) from rfl,
    ← wrapPubImpl_lazyInit_eq ℓ Pt]
  simp only [Functor.map_map]; congr 2; funext z
  exact Prod.ext rfl (Prod.ext (funext fun s => by by_cases h : s = sIdx <;> simp [encRouterTbls, encRealEntry, h]) rfl)

private theorem dslRouter_slotBranch_coinSimEquiv (hinj : Function.Injective encT)
    (stage la : Bool) (j qR sIdx : ℕ) (q : (FsPubSpec ℓ Pt).Domain)
    (tReal : ℕ → RealEntryDom ℓ Pt) (tSlot : ℕ → SlotEntryDom ℓ Pt)
    (hBranch : (stage = false ∧ sIdx < j) ∨ (stage = true ∧ j < sIdx))
    (n : ℕ) (hn : n < 2 * qR + 4) (hInv : SlotOptInv ℓ Pt n (tSlot sIdx).1)
    (hNoCr : qNotCr ℓ Pt q) (hShort : ¬ FsEncBadP (.inr q) = true) :
    CoinSimEquiv (IfaceF).fwdU
      ((dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inr ⟨sIdx, q⟩)).run
        (encRouterTbls ℓ Pt tReal tSlot))
      ((IfaceF).liftP
        ((fun w => (w.1, encRouterTbls ℓ Pt tReal (Function.update tSlot sIdx w.2))) <$>
          (slotWrapPubImpl ℓ Pt C encT idOf stage la qR q).run (tSlot sIdx))) := by
  let N := authHopCutoff maxForwardJumps qR la
  have hMac : (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      (fsDomTag ℓ Pt q)).eval (.cons (sIdx, fsDomPayload ℓ Pt q) (.cons (encRouterTbls ℓ Pt tReal tSlot) .nil)) =
      (fun z => (z.1, ((encRouterTbls ℓ Pt tReal tSlot).1,
        Function.update (encRouterTbls ℓ Pt tReal tSlot).2 sIdx z.2))) <$>
      (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N)
        (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) (2 * qR + 4) la)
        (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N la)
        (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage (2 * qR + 4) N la)
        (toFsTag (fsDomTag ℓ Pt q))).eval
          (.cons (fsDomPayload ℓ Pt q) (.cons ((encRouterTbls ℓ Pt tReal tSlot).2 sIdx) .nil)) := by
    rcases hBranch with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> (
      dsimp only [routerQueryMacro, N]
      change (if decide (sIdx = j) = true then _ else _) = _; rw [decide_eq_false (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (if decide (sIdx < j) = true then _ else _) = _
      try rw [decide_eq_false (by omega : ¬ sIdx < j)]
      try rw [decide_eq_true (by omega : sIdx < j)]
      simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
        renId2_eval, ite_eq_update, map_eq_bind_pure_comp, Function.comp_def])
  rw [dslRouterImpl_inr_eq, hMac]; simp only [Functor.map_map]
  refine ((slotStep_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la qR
    (toFsTag (fsDomTag ℓ Pt q)) (fsDomPayload ℓ Pt q) (tSlot sIdx).2 (tSlot sIdx).1
    n hn hInv (fsDom_tag_ne_cr ℓ Pt hNoCr) (by rw [fsDom_enc_eq]; exact hShort)).map
    (fun y => (fsDomRetDec ℓ Pt q y.1,
      ((encRouterTbls ℓ Pt tReal tSlot).1,
        Function.update (encRouterTbls ℓ Pt tReal tSlot).2 sIdx y.2)))).trans (.of_eq ?_)
  rw [iface_liftP_map, show tSlot sIdx = ((tSlot sIdx).1, (tSlot sIdx).2) from rfl,
    ← wrapPubImpl_lazyInit_eq ℓ Pt]
  simp only [Functor.map_map]; congr 2; funext z
  exact Prod.ext rfl (Prod.ext rfl (funext fun s => by by_cases h : s = sIdx <;> simp [encRouterTbls, encSlotEntry, h]))

private def qOnSess (s : ℕ) : (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsPubSpec ℓ Pt)).Domain → Bool
  | .inl _ => false
  | .inr ⟨s', _⟩ => decide (s' = s)

private def qIsCr : (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsPubSpec ℓ Pt)).Domain → Bool
  | .inr ⟨_, .inl (.inl (.inr _))⟩ => true
  | _ => false

private def qIsShortBad (s : ℕ) :
    (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsPubSpec ℓ Pt)).Domain → Bool
  | .inl _ => false
  | .inr ⟨s', q⟩ => decide (s' = s) && FsEncBadP (.inr q)

private theorem dslRouter_run_coinSimEquiv (hinj : Function.Injective encT)
    (stage la : Bool) (j qR : ℕ) {α : Type}
    (M : OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => FsPubSpec ℓ Pt)) α) :
    ∀ (rem used : ℕ → ℕ) (tReal : ℕ → RealEntryDom ℓ Pt) (tSlot : ℕ → SlotEntryDom ℓ Pt),
      (∀ s ≠ j, M.IsQueryBoundP (fun t => qOnSess ℓ Pt s t = true) (rem s)) →
      M.IsQueryBoundP (fun t => qIsCr ℓ Pt t = true) 0 →
      (∀ s ≠ j, M.IsQueryBoundP (fun t => qIsShortBad ℓ Pt s t = true) 0) →
      (∀ s ≠ j, used s + rem s ≤ 2 * qR + 4) →
      (∀ s ≠ j, RealOptInv ℓ Pt (used s) (tReal s).1) →
      (∀ s ≠ j, SlotOptInv ℓ Pt (used s) (tSlot s).1) →
      CoinSimEquiv (IfaceF).fwdU
        ((simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) M).run
          (encRouterTbls ℓ Pt tReal tSlot))
        (if stage then
          Prod.map id (fun p => encRouterTbls ℓ Pt p.2 p.1) <$>
            (simulateQ (sessRedImpl (slotWrapPubImpl ℓ Pt C encT idOf true la qR)
              (realWrapPubImpl ℓ Pt C encT idOf true la qR) j) M).run (tSlot, tReal)
        else
          Prod.map id (fun p => encRouterTbls ℓ Pt p.1 p.2) <$>
            (simulateQ (sessRedImpl (realWrapPubImpl ℓ Pt C encT idOf false la qR)
              (slotWrapPubImpl ℓ Pt C encT idOf false la qR) j) M).run (tReal, tSlot)) := by
  have hqb0 : ∀ {ι β : Type} {S : OracleSpec ι} {t : S.Domain} {k : S.Range t → OracleComp S β}
      {P : S.Domain → Bool}, (liftM (OracleSpec.query t) >>= k).IsQueryBoundP (fun x => P x = true) 0 →
      P t = false ∧ ∀ u, (k u).IsQueryBoundP (fun x => P x = true) 0 := by
    intro _ _ _ _ _ _ h; rw [isQueryBoundP_query_bind_iff] at h
    have ht : _ = false := Bool.eq_false_iff.mpr (h.1.resolve_right (Nat.not_lt_zero 0))
    exact ⟨ht, fun u => by have hu := h.2 u; rw [ht] at hu; simpa using hu⟩
  have hqbF : ∀ {ι β : Type} {S : OracleSpec ι} {t : S.Domain} {k : S.Range t → OracleComp S β}
      {P : S.Domain → Bool} {b : ℕ},
      (liftM (OracleSpec.query t) >>= k).IsQueryBoundP (fun x => P x = true) b → P t = false →
      ∀ u, (k u).IsQueryBoundP (fun x => P x = true) b := by
    intro _ _ _ _ _ _ _ h ht u; rw [isQueryBoundP_query_bind_iff] at h
    have hu := h.2 u; rw [ht] at hu; simpa using hu
  have hqbT : ∀ {ι β : Type} {S : OracleSpec ι} {t : S.Domain} {k : S.Range t → OracleComp S β}
      {P : S.Domain → Bool} {b : ℕ}, P t = true →
      (liftM (OracleSpec.query t) >>= k).IsQueryBoundP (fun x => P x = true) b →
      0 < b ∧ ∀ u, (k u).IsQueryBoundP (fun x => P x = true) (b - 1) := by
    intro _ _ _ _ _ _ _ ht h; rw [isQueryBoundP_query_bind_iff] at h
    exact ⟨h.1.resolve_left (by simp [ht]), fun u => by have hu := h.2 u; rw [ht] at hu; simpa using hu⟩
  have hQueryBind : ∀ {β : Type} (t : (unifSpec + FsPubSpec ℓ Pt).Domain)
      (k₁ k₂ : (unifSpec + FsPubSpec ℓ Pt).Range t → OracleComp (unifSpec + FsPubSpec ℓ Pt) β),
      (∀ u, CoinSimEquiv (IfaceF).fwdU (k₁ u) (k₂ u)) →
      CoinSimEquiv (IfaceF).fwdU (query t >>= k₁) (query t >>= k₂) := fun t k₁ k₂ hk => ⟨by
    intro σ impl hv s
    rw [simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind,
      simulateQ_bind, simulateQ_HasQuery_query, StateT.run_bind]
    exact EvalDistEq.rfl.bind fun z => (hk z.1).run_eq impl hv z.2⟩
  have hRealMono : ∀ {n m : ℕ}, n ≤ m → ∀ {os : Option (HStP ℓ Pt)},
      RealOptInv ℓ Pt n os → RealOptInv ℓ Pt m os := by
    intro _ _ hnm os h; cases os with | none => trivial | some _ => exact h.mono hnm
  have hSlotMono : ∀ {n m : ℕ}, n ≤ m → ∀ {os : Option (HStP ℓ Pt × (ℕ → SaltSlotSt Pt))},
      SlotOptInv ℓ Pt n os → SlotOptInv ℓ Pt m os := by
    intro _ _ hnm os h; rcases os with _ | ⟨_, _⟩
    · trivial
    · exact ⟨h.1.mono hnm, fun i => (h.2 i).trans hnm⟩
  induction M using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _ _ _ _ _ _; cases stage <;> exact .of_eq (by simp [Prod.map])
  | query_bind t k ih =>
    intro rem used tReal tSlot hRem hCr hSh hSum hReal hSlot
    obtain ⟨h0Cr, hCrK⟩ := hqb0 hCr
    simp only [simulateQ_query_bind, monadLift_self, OracleQuery.input_query,
      OracleQuery.cont_query, StateT.run_bind]
    rcases t with n | ⟨sIdx, q⟩
    · have hInl : (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR (.inl n)).run
          (encRouterTbls ℓ Pt tReal tSlot) =
          (query (spec := unifSpec + FsPubSpec ℓ Pt) (.inl n) >>=
            fun u => pure (u, encRouterTbls ℓ Pt tReal tSlot)) := stateT_run_lift _ _
      rw [hInl]; cases stage <;> (
        try simp only [Bool.false_eq_true]
        simp only [↓reduceIte, map_bind]
        change CoinSimEquiv _ _ ((query (spec := unifSpec + FsPubSpec ℓ Pt) (.inl n) >>= fun a => pure _) >>= _)
        simp only [bind_assoc, pure_bind]
        exact hQueryBind (.inl n) _ _ fun u =>
          ih u rem used tReal tSlot (fun s hs => hqbF (hRem s hs) rfl u) (hCrK u)
            (fun s hs => hqbF (hSh s hs) rfl u) hSum hReal hSlot)
    · by_cases hEq : sIdx = j
      · subst hEq; rw [dslRouterImpl_inr_same]; cases stage <;> (
          try simp only [Bool.false_eq_true]
          simp only [↓reduceIte, map_bind, sessRedImpl, StateT.run_lift]
          simp only [bind_assoc, pure_bind]
          exact hQueryBind (.inr q) _ _ fun u =>
            ih u rem used tReal tSlot
              (fun s hs => hqbF (hRem s hs) (decide_eq_false (Ne.symm hs)) u) (hCrK u)
              (fun s hs => hqbF (hSh s hs) (by simp [qIsShortBad, decide_eq_false (Ne.symm hs)]) u)
              hSum hReal hSlot)
      · have hNotCr : qNotCr ℓ Pt q := by
          rcases q with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;>
            simp [qIsCr, qNotCr] at h0Cr ⊢
        have hNotBad : ¬ FsEncBadP (.inr q) = true := by simpa [qIsShortBad] using (hqb0 (hSh sIdx hEq)).1
        have hShK : ∀ u s, s ≠ j → (k u).IsQueryBoundP (fun t' => qIsShortBad ℓ Pt s t' = true) 0 :=
          fun u s hs => (hqb0 (hSh s hs)).2 u
        obtain ⟨hPos, hRemIdxK⟩ := hqbT (by simp [qOnSess]) (hRem sIdx hEq)
        have hn : used sIdx < 2 * qR + 4 := by have := hSum sIdx hEq; omega
        let rem' := Function.update rem sIdx (rem sIdx - 1)
        let used' := Function.update used sIdx (used sIdx + 1)
        have hRemK : ∀ u s, s ≠ j → (k u).IsQueryBoundP (fun t' => qOnSess ℓ Pt s t' = true) (rem' s) :=
          fun u s hs => by
            by_cases hss : s = sIdx
            · subst hss; simpa [rem'] using hRemIdxK u
            · simpa [rem', hss] using hqbF (hRem s hs) (decide_eq_false (Ne.symm hss)) u
        have hSum' : ∀ s ≠ j, used' s + rem' s ≤ 2 * qR + 4 := fun s hs => by
          by_cases hss : s = sIdx
          · subst hss; simp only [used', rem', Function.update_self]; have := hSum s hs; omega
          · simp only [used', rem', Function.update_of_ne hss]; exact hSum s hs
        have hUpd : ∀ {β : Type} (P : ℕ → β → Prop) (f : ℕ → β) (v : β),
            (∀ s ≠ j, P (used s) (f s)) → (∀ {n m x}, n ≤ m → P n x → P m x) →
            P (used sIdx + 1) v →
            (∀ s ≠ j, P (used' s) (f s)) ∧ (∀ s ≠ j, P (used' s) (Function.update f sIdx v s)) :=
          fun P f v hf hmono hv =>
            ⟨fun s hs => by
               by_cases hss : s = sIdx
               · subst hss; simpa [used'] using hmono (Nat.le_succ _) (hf s hs)
               · simpa [used', Function.update_of_ne hss] using hf s hs,
             fun s hs => by
               by_cases hss : s = sIdx
               · subst hss; simpa [used'] using hv
               · simpa [used', Function.update_of_ne hss] using hf s hs⟩
        have hRealStep : ∀ w ∈ support ((realWrapPubImpl ℓ Pt C encT idOf stage la qR q).run (tReal sIdx)),
            RealOptInv ℓ Pt (used sIdx + 1) w.2.1 := fun w hw => by
          rw [show tReal sIdx = ((tReal sIdx).1, (tReal sIdx).2) from rfl, ← wrapPubImpl_lazyInit_eq ℓ Pt] at hw
          simp only [support_map, Set.mem_image] at hw; rcases hw with ⟨z, hz, rfl⟩
          exact realStep_support_step ℓ Pt C encT idOf stage la qR (toFsTag (fsDomTag ℓ Pt q))
            (fsDomPayload ℓ Pt q) (tReal sIdx).2 (tReal sIdx).1 (used sIdx) (hReal sIdx hEq) z hz
        have hSlotStep : ∀ w ∈ support ((slotWrapPubImpl ℓ Pt C encT idOf stage la qR q).run (tSlot sIdx)),
            SlotOptInv ℓ Pt (used sIdx + 1) w.2.1 := fun w hw => by
          rw [show tSlot sIdx = ((tSlot sIdx).1, (tSlot sIdx).2) from rfl, ← wrapPubImpl_lazyInit_eq ℓ Pt] at hw
          simp only [support_map, Set.mem_image] at hw; rcases hw with ⟨z, hz, rfl⟩
          exact slotStep_support_step ℓ Pt C encT idOf stage la qR (toFsTag (fsDomTag ℓ Pt q))
            (fsDomPayload ℓ Pt q) (tSlot sIdx).2 (tSlot sIdx).1 (used sIdx) (hSlot sIdx hEq) z hz
        have hRealKeep : ∀ s ≠ j, RealOptInv ℓ Pt (used' s) (tReal s).1 :=
          (hUpd (fun n (e : RealEntryDom ℓ Pt) => RealOptInv ℓ Pt n e.1) tReal (tReal sIdx) hReal
            (fun hle => hRealMono hle) (hRealMono (Nat.le_succ _) (hReal sIdx hEq))).1
        have hSlotKeep : ∀ s ≠ j, SlotOptInv ℓ Pt (used' s) (tSlot s).1 :=
          (hUpd (fun n (e : SlotEntryDom ℓ Pt) => SlotOptInv ℓ Pt n e.1) tSlot (tSlot sIdx) hSlot
            (fun hle => hSlotMono hle) (hSlotMono (Nat.le_succ _) (hSlot sIdx hEq))).1
        have hRealUpd : ∀ w ∈ support ((realWrapPubImpl ℓ Pt C encT idOf stage la qR q).run (tReal sIdx)),
            ∀ s ≠ j, RealOptInv ℓ Pt (used' s) (Function.update tReal sIdx w.2 s).1 := fun w hw =>
          (hUpd (fun n (e : RealEntryDom ℓ Pt) => RealOptInv ℓ Pt n e.1) tReal w.2 hReal
            (fun hle => hRealMono hle) (hRealStep w hw)).2
        have hSlotUpd : ∀ w ∈ support ((slotWrapPubImpl ℓ Pt C encT idOf stage la qR q).run (tSlot sIdx)),
            ∀ s ≠ j, SlotOptInv ℓ Pt (used' s) (Function.update tSlot sIdx w.2 s).1 := fun w hw =>
          (hUpd (fun n (e : SlotEntryDom ℓ Pt) => SlotOptInv ℓ Pt n e.1) tSlot w.2 hSlot
            (fun hle => hSlotMono hle) (hSlotStep w hw)).2
        by_cases hLt : sIdx < j
        · cases stage
          · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, sessRedImpl, hEq, hLt, StateT.run_mk, liftM_map]
            refine (CoinSimEquiv.bind (dslRouter_slotBranch_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
              false la j qR sIdx q tReal tSlot (Or.inl ⟨rfl, hLt⟩) (used sIdx) hn (hSlot sIdx hEq) hNotCr hNotBad)
              fun _ => .refl _).trans ?_
            exact coinSimEquiv_liftP_map_bind_liftM_of_support IfaceF rfl _ _ _ _ _ fun w hw =>
              ih w.1 rem' used' tReal (Function.update tSlot sIdx w.2) (hRemK w.1) (hCrK w.1) (hShK w.1)
                hSum' hRealKeep (hSlotUpd w hw)
          · simp only [↓reduceIte, map_bind, sessRedImpl, hEq, hLt, StateT.run_mk, liftM_map]
            refine (CoinSimEquiv.bind (dslRouter_realBranch_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
              true la j qR sIdx q tReal tSlot (Or.inr ⟨rfl, hLt⟩) (used sIdx) hn (hReal sIdx hEq) hNotCr hNotBad)
              fun _ => .refl _).trans ?_
            exact coinSimEquiv_liftP_map_bind_liftM_of_support IfaceF rfl _ _ _ _ _ fun w hw =>
              ih w.1 rem' used' (Function.update tReal sIdx w.2) tSlot (hRemK w.1) (hCrK w.1) (hShK w.1)
                hSum' (hRealUpd w hw) hSlotKeep
        · have hGt : j < sIdx := Nat.lt_of_le_of_ne (Nat.not_lt.mp hLt) (Ne.symm hEq)
          cases stage
          · simp only [Bool.false_eq_true, ↓reduceIte, map_bind, sessRedImpl, hEq, hLt, StateT.run_mk, liftM_map]
            refine (CoinSimEquiv.bind (dslRouter_realBranch_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
              false la j qR sIdx q tReal tSlot (Or.inl ⟨rfl, hGt⟩) (used sIdx) hn (hReal sIdx hEq) hNotCr hNotBad)
              fun _ => .refl _).trans ?_
            exact coinSimEquiv_liftP_map_bind_liftM_of_support IfaceF rfl _ _ _ _ _ fun w hw =>
              ih w.1 rem' used' (Function.update tReal sIdx w.2) tSlot (hRemK w.1) (hCrK w.1) (hShK w.1)
                hSum' (hRealUpd w hw) hSlotKeep
          · simp only [↓reduceIte, map_bind, sessRedImpl, hEq, hLt, StateT.run_mk, liftM_map]
            refine (CoinSimEquiv.bind (dslRouter_slotBranch_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj
              true la j qR sIdx q tReal tSlot (Or.inr ⟨rfl, hGt⟩) (used sIdx) hn (hSlot sIdx hEq) hNotCr hNotBad)
              fun _ => .refl _).trans ?_
            exact coinSimEquiv_liftP_map_bind_liftM_of_support IfaceF rfl _ _ _ _ _ fun w hw =>
              ih w.1 rem' used' tReal (Function.update tSlot sIdx w.2) (hRemK w.1) (hCrK w.1) (hShK w.1)
                hSum' hRealKeep (hSlotUpd w hw)

local notation "QSimPred" s:max =>
  (fun t => (match t with | Sum.inl _ => false | Sum.inr ⟨s', _⟩ => decide (s' = s)) = true)
local notation "QNoCrPred" =>
  (fun t => (match t with | Sum.inr ⟨_, Sum.inl (Sum.inl (Sum.inr _))⟩ => true | _ => false) = true)
local notation "QShortPred" s:max =>
  (fun t => (match t with | Sum.inl _ => false | Sum.inr ⟨s', q⟩ => decide (s' = s) && FsEncBadP (Sum.inr q)) = true)

private theorem compileFsMultiGen_coinSimEquiv {κ : Type} {G : OracleSpec.{0, 0} κ}
    {C₁ : GameCodec _ G} {C₂ : GameCodec SigA G}
    (hinj : Function.Injective encT) (stage la : Bool) (j qep qR B0 : ℕ)
    (Ad : PureAuxAdapters
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
      OpsF C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hSplit : Ad.splitIn.eval (.cons () .nil) = ((), (idOf .A, idOf .B)))
    (hQ : ∀ q, Ad.adaptQ.eval (.cons (C₂.qenc q) .nil) = CkaToV C₁.Q (C₁.qenc q))
    (hR : ∀ q r, C₂.rdec q (Ad.adaptR.eval (.cons (CkaToV C₁.R r) (.cons (C₂.qenc q) .nil))) = C₁.rdec q r)
    (hAOut : ∀ b, Ad.adaptAOut.eval (.cons b .nil) = b) (hOut : ∀ b, Ad.adaptOut.eval (.cons b .nil) = b)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiHdrIfaceS ℓ Pt ($ᵗ (BitVec 256))) G C₁ .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + G) Bool)
    (hSimQ : ∀ s ≠ j, (R.eval (fun _ => A) ()).IsQueryBoundP (QSimPred s) (2 * qR + 4))
    (hNoCr : (R.eval (fun _ => A) ()).IsQueryBoundP QNoCrPred 0)
    (hShort : ∀ s ≠ j, (R.eval (fun _ => A) ()).IsQueryBoundP (QShortPred s) 0) :
    let Adv : Unit → MultiSessFsAdv Pt ℓ := fun _ => multiSessPubToAD protoSignalCodec (R.eval (fun _ => A) ())
    let cut := authHopCutoff maxForwardJumps qR la
    CoinSimEquiv (fun n => query (spec := unifSpec + FsSpecP ℓ Pt) (.inl n))
      (pubToAD protoSignalCodec
        ((substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := IfaceF)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (O := OpsF) (I := IfaceF) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
            Ad R)).eval (fun _ => A) ()))
      (if stage then
        lWireSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv (hp cut cut la) () j
      else
        lSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv () j) := by
  intro Adv cut
  let M : MultiSessPubFsAdv Pt ℓ := R.eval (fun _ => A) ()
  have hAux : CoinSimEquiv (fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU
      ((compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
        Ad R).eval (fun _ => A) ()) M := by
    have h := compilePureAuxRed_coinSimEquiv
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
      Ad R (toDenCKA ℓ Pt) () () (idOf .A, idOf .B) hSplit (fun _ => rfl)
      (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
      (fsMultiPureAuxBundle_samp_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam qep qR B0)
      (fun g z => .of_eq (fsMultiPureAuxBundle_query_eval ℓ Pt C Dh encPt encT idOf lam qep qR B0 _ g z))
      hQ hR (fun _ => A) (fun _ => A) id (fun _ => .of_eq (id_map A).symm) hAOut (outEq := id) hOut
    rw [id_map] at h; exact ⟨fun impl himpl s => h.run_eq impl ⟨himpl.coin_eq⟩ s⟩
  have hFwd : ∀ n r, (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU n)).run r =
      ((IfaceF).fwdU n >>= fun u => pure (u, r)) := fun _ _ => by
    dsimp only [fsaeadMultiAtomicIface, dslRouterImpl]; rw [simulateQ_HasQuery_query]; exact stateT_run_lift _ _
  have h₁ : CoinSimEquiv (IfaceF).fwdU
      ((substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := IfaceF)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (O := OpsF) (I := IfaceF) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
          Ad R)).eval (fun _ => A) ())
      (Prod.fst <$> (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) M).run
        ((fun _ => (false, none), fun _ => (false, none)))) := by
    rw [substQueryRed_eval (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := IfaceF)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun s {_} e => Comp.sample (O := OpsF) (I := IfaceF) s e)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) hFwd
        (fun s _ e ρ r => (simulateQ_liftP_of_fwdU (fsaeadMultiAtomicIface ℓ Pt qep qR B0) IfaceF _ hFwd
          ((atomicSamplers ℓ Pt).samp s (e.eval ρ)) r).symm)
        (dslRouterImpl_hQuery ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0)]
    exact (coinSimEquiv_simulateQ_run (IfaceF).fwdU
      (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR)
      (fun _ _ => stateT_run_lift _ _) hAux _).map Prod.fst
  have hrun := (dslRouter_run_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la j qR M
    (fun _ => 2 * qR + 4) (fun _ => 0) (fun _ => (none, false)) (fun _ => (none, false))
    (fun s hs => (hSimQ s hs).of_imp (by rintro (_ | ⟨_, _⟩) h <;> exact h))
    (hNoCr.of_imp (by rintro (_ | ⟨_, ((_ | _) | _) | _⟩) h <;> exact h))
    (fun s hs => (hShort s hs).of_imp (by rintro (_ | ⟨_, _⟩) h <;> exact h))
    (fun _ _ => by simp) (fun _ _ => trivial) (fun _ _ => trivial)).map Prod.fst
  have h₂ : CoinSimEquiv (IfaceF).fwdU
      (Prod.fst <$> (simulateQ (dslRouterImpl ℓ Pt C Dh encPt encT idOf lam stage la j qR) M).run
        ((fun _ => (false, none), fun _ => (false, none))))
      (if stage then
        lPubWireSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la (fun _ => M) (hp cut cut la) () j
      else
        lPubSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la (fun _ => M) () j) := by
    cases stage <;> exact hrun.trans (.of_eq (by simp only [Functor.map_map, Bool.false_eq_true, ↓reduceIte]; rfl))
  have h₃ : pubToAD protoSignalCodec
      (if stage then
        lPubWireSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la (fun _ => M) (hp cut cut la) () j
      else
        lPubSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la (fun _ => M) () j) =
      (if stage then
        lWireSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv (hp cut cut la) () j
      else
        lSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv () j) := by
    cases stage
    · exact pubToAD_lPubSessAdv_eq C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la (fun _ => M) () j
    · exact pubToAD_lPubWireSessAdv_eq C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la (fun _ => M) (hp cut cut la) () j
  exact (coinSimEquiv_pubToAD ℓ Pt (h₁.trans h₂)).trans (.of_eq h₃)

/-! ### Public `CoinSimEquiv` and `RouterAdvCompat` theorems (`SM` and `SM.specDF`) -/

local notation "MultiHdrIfaceP" =>
  (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
    ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
local notation "SmSpecP" =>
  (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
local notation "SmSpecDFP" =>
  (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
local notation "PrngCodecP" =>
  (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "PrngCodecDFP" =>
  (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))

theorem compileFsMultiAtomic_coinSimEquiv
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT) (stage la : Bool) (j qep qR B0 : ℕ)
    (hj : j ≤ (qep + 2) * B0 + B0 * B0) (hqR : qR ≤ B0)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      MultiHdrIfaceP SmSpecP PrngCodecP .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecP) Bool)
    (hSimQ : ∀ s ≠ j, (R.eval (fun _ => A) ()).IsQueryBoundP (QSimPred s) (2 * qR + 4))
    (hNoCr : (R.eval (fun _ => A) ()).IsQueryBoundP QNoCrPred 0)
    (hShort : ∀ s ≠ j, (R.eval (fun _ => A) ()).IsQueryBoundP (QShortPred s) 0) :
    let Adv : Unit → MultiSessFsAdv Pt ℓ := fun _ => multiSessPubToAD protoSignalCodec (R.eval (fun _ => A) ())
    let cut := authHopCutoff maxForwardJumps qR la
    CoinSimEquiv
      (fun n => query (spec := unifSpec + fsSpec (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (.inl n))
      (pubToAD protoSignalCodec
        ((compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()))
      (if stage then
        lWireSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv (hp cut cut la) () j
      else
        lSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv () j) := by
  unfold compileFsMultiAtomic; simp only [hℓ, hj, hqR, and_self, ↓reduceIte]
  exact compileFsMultiGen_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la j qep qR B0
    (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => rfl) (fun _ => rfl) R A hSimQ hNoCr hShort

theorem compileFsMultiDFAtomic_coinSimEquiv
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT) (stage la : Bool) (j qep qR B0 : ℕ)
    (hj : j ≤ (qep + 2) * B0 + B0 * B0) (hqR : qR ≤ B0)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      MultiHdrIfaceP SmSpecDFP PrngCodecDFP .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecDFP) Bool)
    (hSimQ : ∀ s ≠ j, (R.eval (fun _ => A) ()).IsQueryBoundP (QSimPred s) (2 * qR + 4))
    (hNoCr : (R.eval (fun _ => A) ()).IsQueryBoundP QNoCrPred 0)
    (hShort : ∀ s ≠ j, (R.eval (fun _ => A) ()).IsQueryBoundP (QShortPred s) 0) :
    let Adv : Unit → MultiSessFsAdv Pt ℓ := fun _ => multiSessPubToAD protoSignalCodec (R.eval (fun _ => A) ())
    let cut := authHopCutoff maxForwardJumps qR la
    CoinSimEquiv
      (fun n => query (spec := unifSpec + fsSpec (BitVec 256) (BitVec 256)
        (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32) (.inl n))
      (pubToAD protoSignalCodec
        ((compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()))
      (if stage then
        lWireSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv (hp cut cut la) () j
      else
        lSessAdv C protoSignalCodec ℓ encT (fun _ => idOf) maxForwardJumps cut la Adv () j) := by
  unfold compileFsMultiDFAtomic; simp only [hℓ, hj, hqR, and_self, ↓reduceIte]
  exact compileFsMultiGen_coinSimEquiv ℓ Pt C Dh encPt encT idOf lam hinj stage la j qep qR B0
    (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => rfl) (fun _ => rfl) R A hSimQ hNoCr hShort

theorem compileFsMultiAtomic_routerAdvCompat {α : Type}
    (oa : ProbComp α) (idOfF : α → Party → IdentityKey) (lamF : α → Pt)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT) (qep qR M B0 : ℕ)
    (hMB0 : M ≤ (qep + 2) * B0 + B0 * B0 + 1) (hqR : qR ≤ B0)
    (R : Bool → α → (o : α) →
      CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idOfF o) (lamF o) B0)
        MultiHdrIfaceP SmSpecP PrngCodecP .unit .unit .bool .bool)
    (A : α → OracleComp (unifSpec + SmSpecP) Bool)
    (hSimQ : ∀ la o, o ∈ support oa → ∀ s, ((R la o o).eval (fun _ => A o) ()).IsQueryBoundP (QSimPred s) (2 * qR + 4))
    (hNoCr : ∀ la o, o ∈ support oa → ((R la o o).eval (fun _ => A o) ()).IsQueryBoundP QNoCrPred 0)
    (hShort : ∀ la o, o ∈ support oa → ∀ s, ((R la o o).eval (fun _ => A o) ()).IsQueryBoundP (QShortPred s) 0) :
    RouterAdvCompat C protoSignalCodec ℓ encT oa idOfF maxForwardJumps qR M
      (fun la o => multiSessPubToAD protoSignalCodec ((R la o o).eval (fun _ => A o) ()))
      (fun stage la j o =>
        (compileFsMultiAtomic ℓ Pt C Dh encPt encT (idOfF o) (lamF o) stage la j qep qR B0
          (R la o o)).eval (fun _ => A o) ()) :=
  let h := fun (st la : Bool) (j : ℕ) (hj : j < M) (o : α) (ho : o ∈ support oa) =>
    compileFsMultiAtomic_coinSimEquiv ℓ Pt C Dh encPt encT (idOfF o) (lamF o)
      hℓ hinj st la j qep qR B0 (by omega) hqR (R la o o) (A o)
      (fun s _ => hSimQ la o ho s) (hNoCr la o ho) (fun s _ => hShort la o ho s)
  ⟨h false, h true⟩

theorem compileFsMultiDFAtomic_routerAdvCompat {α : Type}
    (oa : ProbComp α) (idOfF : α → Party → IdentityKey) (lamF : α → Pt)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT) (qep qR M B0 : ℕ)
    (hMB0 : M ≤ (qep + 2) * B0 + B0 * B0 + 1) (hqR : qR ≤ B0)
    (R : Bool → α → (o : α) →
      CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT (idOfF o) (lamF o) B0)
        MultiHdrIfaceP SmSpecDFP PrngCodecDFP .unit .unit .bool .bool)
    (A : α → OracleComp (unifSpec + SmSpecDFP) Bool)
    (hSimQ : ∀ la o, o ∈ support oa → ∀ s, ((R la o o).eval (fun _ => A o) ()).IsQueryBoundP (QSimPred s) (2 * qR + 4))
    (hNoCr : ∀ la o, o ∈ support oa → ((R la o o).eval (fun _ => A o) ()).IsQueryBoundP QNoCrPred 0)
    (hShort : ∀ la o, o ∈ support oa → ∀ s, ((R la o o).eval (fun _ => A o) ()).IsQueryBoundP (QShortPred s) 0) :
    RouterAdvCompat C protoSignalCodec ℓ encT oa idOfF maxForwardJumps qR M
      (fun la o => multiSessPubToAD protoSignalCodec ((R la o o).eval (fun _ => A o) ()))
      (fun stage la j o =>
        (compileFsMultiDFAtomic ℓ Pt C Dh encPt encT (idOfF o) (lamF o) stage la j qep qR B0
          (R la o o)).eval (fun _ => A o) ()) :=
  let h := fun (st la : Bool) (j : ℕ) (hj : j < M) (o : α) (ho : o ∈ support oa) =>
    compileFsMultiDFAtomic_coinSimEquiv ℓ Pt C Dh encPt encT (idOfF o) (lamF o)
      hℓ hinj st la j qep qR B0 (by omega) hqR (R la o o) (A o)
      (fun s _ => hSimQ la o ho s) (hNoCr la o ho) (fun s _ => hShort la o ho s)
  ⟨h false, h true⟩

end RouterDSL

end Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval
