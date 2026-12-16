/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.BundlesAdapters
import Computational.Proofs.SessionCostedFig8.BundlesCompilers
import Computational.Proofs.SessionCostedFig8.BundlesAuxSize
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.PureAuxMacroLift
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
import Computational.Proofs.IntermediateSpecs.ReductionDsl.Samplers
import PolyFun.Control.Monad.Support
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.OracleComp.SimSemantics.StateT.Basic

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open ReductionDsl (Sig Ty Var Env Expr Comp Ops Iface GameCodec CostedReduction
  UniformSamplerTag OTCCATag FSAEADTag atomicSig atomicFsOps atomicFig8Ops atomicSamplers
  coinOnlyBaseIface slotOtccaTargetIface fsaeadHeaderIface fig8SmCodec fig8SmCodecDF
  BV256 IdKey PlainT fig8PubAdT lpubT wireSaltCtT lctT slotAdT fsSendStT fsRecvStT fsRrT
  lpubV lpubOfV lctV lctOfV fsSendStV fsSendStOfV fsRecvStV fsRecvStOfV fsRrEnc fsRrDec)
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun CKASamp)
open CryptoGames.PRFPRNG (prngSMCodec prngSMCodecDF fsaeadHeaderAdIface FSHdrTag)
open CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState)
open CryptoGames.SM.Construction (Header fsaeadMultiHeaderAdIface)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lChainPRG lAeadR lIdeal)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec)
open Computational.Proofs.ReductionDsl.MacroLift (toVal)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters compilePureAuxRed)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec env_get_zero)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (compilePureExpr compilePureComp
  lpubOfV_lpubV lpubV_lpubOfV lctOfV_lctV lctV_lctOfV fsSendStOfV_fsSendStV
  fsSendStV_fsSendStOfV fsRecvStOfV_fsRecvStV fsRecvStV_fsRecvStOfV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy prgZeroMacroBundle
  multiMacroBundle slotSwMacroBundle)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (fSortCKA toDenCKA
  ckaToFig8Adapters ckaDFToFig8Adapters fig8SplitIn_eval fig8AdaptQ_eval_cka
  fig8AdaptR_eval_cka fig8AdaptQDF_eval_cka fig8AdaptRDF_eval_cka)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow ckaOpMacro_eval)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (exprWk1 liftEnv1 liftEnvFst
  substExpr substNoQueryComp callBinaryComp substQueryComp substQueryRed substExpr_eval
  comp_renameM_eval stateT_run_lift substQueryRed_eval liftFsExpr liftBaseSamp liftFsCoinComp
  liftFsSlotComp liftNoQuerySlotComp liftFsExpr_eval hybSessStTy saltSlotStAtomTy realTrStep
  realChStep realCsStep realCrStep realDlStep realIjStep slotOtccaImpl slotSessStTy
  liftSlotHybStep slotTrStep slotChStep slotCsStep slotCrStep slotDlStep slotIjStep routerStTy
  initRouterStExpr initRealSessComp initSlotSessComp runLazyPubSess toFsTag routerQueryMacro
  fsaeadMultiAtomicIface fsMultiPureAuxBundle compileFsMultiAtomic compileFsMultiDFAtomic)

namespace Computational.Proofs.SessionCostedFig8.BundlesMultiFsSlot

section RouterDSL

variable (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "SigA" => (atomicSig ℓ Pt)
local notation "OpsF" => (atomicFig8Ops ℓ Pt C Dh encPt encT lam)
local notation "IfaceF" => (fsaeadHeaderIface ℓ Pt)
local notation "FsSpecS" =>
  (CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
    (RatchetReceiverState (BitVec 256) (BitVec 256))
    (Header Pt) (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LCt))
local notation "MultiAdIfaceS" =>
  (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "SmSpecS" =>
  (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
local notation "SmSpecDFS" =>
  (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
local notation "PrngCodecS" =>
  (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "PrngCodecDFS" =>
  (prngSMCodecDF (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "FsSigH" =>
  (CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
local notation "SlotIfaceH" =>
  (Iface.withSamp
    (CryptoGames.OTCCA.Costed.otccaIface (S := FsSigH)
      (Ty.prod Ty.nat (CryptoGames.FSAEAD.Costed.bt CryptoGames.FSAEAD.Costed.FSort.ad))
      (CryptoGames.FSAEAD.Costed.bt CryptoGames.FSAEAD.Costed.FSort.msg)
      (CryptoGames.FSAEAD.Costed.bt CryptoGames.FSAEAD.Costed.FSort.ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    (ReductionDsl.unifSamplers (S := FsSigH) CryptoGames.FSAEAD.Costed.fsStateSampleSort
      (fun _ => 1)))

/-! ### Query-Subsumption and Router-Subsumption Helpers -/

private inductive CoinOnly {κ : Type} {G : OracleSpec.{0, 0} κ} :
    {α : Type} → OracleComp (unifSpec + G) α → Prop where
  | ret {α : Type} (a : α) : CoinOnly (pure a)
  | coin {α : Type} (n : ℕ) (k : Fin (n + 1) → OracleComp (unifSpec + G) α) :
      (∀ u, CoinOnly (k u)) →
      CoinOnly (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= k)

private theorem CoinOnly.bind {κ : Type} {G : OracleSpec.{0, 0} κ} {α β : Type}
    {oa : OracleComp (unifSpec + G) α} {k : α → OracleComp (unifSpec + G) β}
    (hoa : CoinOnly oa) (hk : ∀ a, CoinOnly (k a)) :
    CoinOnly (oa >>= k) := by
  induction hoa with
  | ret a => rw [pure_bind]; exact hk a
  | coin n _ _ ih => rw [bind_assoc]; exact .coin n _ ih

private theorem CoinOnly.liftP {S : Sig} {κ : Type} {G : OracleSpec.{0, 0} κ}
    (I : Iface S (unifSpec + G))
    (hFwd : ∀ n, I.fwdU n = liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)))
    {α : Type} (p : ProbComp α) :
    CoinOnly (I.liftP p) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp only [Iface.liftP, simulateQ_pure]; exact .ret a
  | query_bind n _ ih => rw [Iface.liftP, simulateQ_bind, simulateQ_query, hFwd]; exact .coin n _ ih

private theorem CoinOnly.iterM {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    (f : α → OracleComp (unifSpec + G) α) (hf : ∀ a, CoinOnly (f a)) :
    ∀ (n : ℕ) (a : α), CoinOnly (ReductionDsl.iterM f n a)
  | 0, a => .ret a
  | n + 1, a => (hf a).bind (CoinOnly.iterM f hf n)

private theorem CoinOnly.findML {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    (p : α → OracleComp (unifSpec + G) Bool) (hp : ∀ a, CoinOnly (p a)) :
    ∀ xs : List α, CoinOnly (ReductionDsl.findML p xs)
  | [] => .ret none
  | x :: xs => (hp x).bind fun b => by cases b <;> [exact CoinOnly.findML p hp xs; exact .ret (some x)]

private theorem CoinOnly.anyML {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    (p : α → OracleComp (unifSpec + G) Bool) (hp : ∀ a, CoinOnly (p a)) :
    ∀ xs : List α, CoinOnly (ReductionDsl.anyML p xs)
  | [] => .ret false
  | x :: xs => (hp x).bind fun b => by cases b <;> [exact CoinOnly.anyML p hp xs; exact .ret true]

private theorem CoinOnly.mapML {κ : Type} {G : OracleSpec.{0, 0} κ} {α β : Type}
    (f : α → OracleComp (unifSpec + G) β) (hf : ∀ a, CoinOnly (f a)) :
    ∀ xs : List α, CoinOnly (ReductionDsl.mapML f xs)
  | [] => .ret []
  | x :: xs => (hf x).bind fun y => (CoinOnly.mapML f hf xs).bind fun ys => .ret (y :: ys)

private theorem CoinOnly.consumeFirstML {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    (p : α → OracleComp (unifSpec + G) Bool) (mark : α → α) (hp : ∀ a, CoinOnly (p a)) :
    ∀ xs : List α, CoinOnly (ReductionDsl.consumeFirstML p mark xs)
  | [] => .ret (false, [])
  | x :: xs => (hp x).bind fun b => by
    cases b
    · exact (CoinOnly.consumeFirstML p mark hp xs).bind fun r => .ret (r.1, x :: r.2)
    · exact .ret (true, mark x :: xs)

private theorem CoinOnly.foldML {κ : Type} {G : OracleSpec.{0, 0} κ} {α β : Type}
    (f : α → β → OracleComp (unifSpec + G) β) (hf : ∀ a b, CoinOnly (f a b)) :
    ∀ (b : β) (xs : List α), CoinOnly (ReductionDsl.foldML f b xs)
  | b, [] => .ret b
  | b, x :: xs => (hf x b).bind fun b' => CoinOnly.foldML f hf b' xs

private theorem CoinOnly.isQueryBoundP {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    {oa : OracleComp (unifSpec + G) α} (hoa : CoinOnly oa)
    {p : (unifSpec + G).Domain → Prop} [DecidablePred p]
    (hp : ∀ n, ¬ p (.inl n)) (k : ℕ) :
    oa.IsQueryBoundP p k := by
  induction hoa with
  | ret _ => trivial
  | coin n _ _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hp n), fun u => by simp only [hp n, ↓reduceIte]; exact ih u⟩

private theorem CoinOnly.guardedSafePost {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    {RespOk : (t : (unifSpec + G).Domain) → (unifSpec + G).Range t → Prop}
    {Q : (unifSpec + G).Domain → Prop} (hQu : ∀ n, ¬ Q (.inl n))
    {oa : OracleComp (unifSpec + G) α} (hoa : CoinOnly oa) :
    CryptoGames.GuardedSafe.GuardedSafePost RespOk Q (fun _ => True) oa := by
  induction hoa with
  | ret _ => exact .pure trivial
  | coin n _ _ ih => exact .query_bind (hQu n) fun u _ => ih u

private theorem dummyRed_eval_coinOnly {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec.{0, 0} κ₁} {I : Iface S (unifSpec + G₁)}
    {G₂ : OracleSpec.{0, 0} κ₂} {Cg : GameCodec S G₂} {rIn aIn aOut out : Ty S}
    (hFwd : ∀ n, I.fwdU n = liftM (OracleSpec.query (spec := unifSpec + G₁) (.inl n)))
    (dfltAIn : Expr O [rIn] aIn) (dfltR : Expr O [.unit, Cg.Q] Cg.R)
    (dfltOut : Expr O [.unit, aOut] out)
    (adv : aIn.denote → OracleComp (unifSpec + G₂) aOut.denote) (x : rIn.denote) :
    CoinOnly (({
      σ := .unit
      init := .ret (.pair dfltAIn .unit)
      handle := .ret (.pair dfltR .unit)
      finish := .ret dfltOut } :
        CostedReduction O I G₂ Cg rIn aIn aOut out).eval adv x) := by
  let R₀ : CostedReduction O I G₂ Cg rIn aIn aOut out :=
    { σ := .unit, init := .ret (.pair dfltAIn .unit),
      handle := .ret (.pair dfltR .unit), finish := .ret dfltOut }
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + G₂) α) (st : Ty.unit.denote),
      CoinOnly ((simulateQ R₀.impl oa).run st) := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure b => intro st; simp only [simulateQ_pure, StateT.run_pure]; exact .ret (b, st)
    | query_bind q k ih =>
      intro st
      cases q with
      | inl n =>
        simp only [R₀, simulateQ_bind, simulateQ_query, CostedReduction.impl,
          ReductionDsl.handlerImpl, StateT.run_bind, hFwd]
        exact .coin n _ fun u => ih u st
      | inr t =>
        simp only [R₀, simulateQ_bind, simulateQ_query, CostedReduction.impl,
          ReductionDsl.handlerImpl, Comp.eval, Expr.eval, StateT.run_bind, pure_bind]
        exact ih _ ()
  simp only [CostedReduction.eval, Comp.eval, pure_bind]
  exact (hSim _ ()).bind fun _ => .ret _

private def Comp.NoQuery {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ => True
  | _, _, .query _ _ => False
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    Comp.NoQuery c ∧ Comp.NoQuery k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => Comp.NoQuery b

private theorem Comp.NoQuery.renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u) {c : Comp O I Γ t} (hc : Comp.NoQuery c) :
    Comp.NoQuery (c.renameM ren) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => trivial
  | query _ _ => exact hc
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
    exact ⟨ihc _ hc.1, ihk _ hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih _ hc

private theorem Comp.NoQuery.eval_coinOnly {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I : Iface S (unifSpec + G)}
    (hFwd : ∀ n, I.fwdU n = liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)))
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} (hc : Comp.NoQuery c) (ρ : Env Γ) :
    CoinOnly (c.eval ρ) := by
  induction c with
  | ret _ => exact .ret _
  | bind _ _ ihc ihk => exact (ihc hc.1 ρ).bind fun x => ihk hc.2 (.cons x ρ)
  | ite _ _ _ ihc ihd => dsimp only [Comp.eval]; split_ifs <;> [exact ihc hc.1 ρ; exact ihd hc.2 ρ]
  | caseOpt e _ _ ihn ihs =>
    dsimp only [Comp.eval]; cases e.eval ρ <;> [exact ihn hc.1 ρ; exact ihs hc.2 (.cons _ ρ)]
  | caseSum e _ _ ihl ihr =>
    dsimp only [Comp.eval]; cases e.eval ρ <;> [exact ihl hc.1 (.cons _ ρ); exact ihr hc.2 (.cons _ ρ)]
  | sample _ _ => exact CoinOnly.liftP I hFwd _
  | query _ _ => exact False.elim hc
  | iter n e _ ih => exact CoinOnly.iterM _ (fun a => ih hc (.cons a ρ)) n (e.eval ρ)
  | findM K l _ ih => exact CoinOnly.findML _ (fun a => ih hc (.cons a ρ)) ((l.eval ρ).take K)
  | anyM K l _ ih => exact CoinOnly.anyML _ (fun a => ih hc (.cons a ρ)) ((l.eval ρ).take K)
  | mapM K l _ ih => exact CoinOnly.mapML _ (fun a => ih hc (.cons a ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l _ _ ih =>
    exact CoinOnly.consumeFirstML _ _ (fun a => ih hc (.cons a ρ)) ((l.eval ρ).take K)
  | foldM K l z _ ih =>
    exact CoinOnly.foldML _ (fun a b => ih hc (.cons a (.cons b ρ))) (z.eval ρ) ((l.eval ρ).take K)

private theorem liftBaseSamp_noQuery {Γ : List (Ty SigA)}
    (s : UniformSamplerTag ReductionDsl.AtomicBaseUnif)
    (e : Expr OpsF Γ ((ReductionDsl.atomicBaseSamplers ℓ Pt).sDom s)) :
    Comp.NoQuery (liftBaseSamp s e) := by
  rcases s with _ | _ | (_ | _ | _) <;> trivial

private theorem liftFsCoinComp_noQuery {Γ : List (Ty SigA)} {t : Ty SigA}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) :
    Comp.NoQuery (liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c) := by
  induction c with
  | ret _ => trivial
  | sample s _ => exact liftBaseSamp_noQuery ℓ Pt C Dh encPt encT lam s _
  | query g _ => nomatch g
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem liftNoQuerySlotComp_noQuery {Γ : List (Ty SigA)} {t : Ty SigA}
    (dflt : Expr OpsF [] (.opt wireSaltCtT)) (dfltM : Expr OpsF [] (.opt PlainT))
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) :
    Comp.NoQuery (liftNoQuerySlotComp dflt dfltM c) := by
  induction c with
  | ret _ => trivial
  | sample s _ => exact liftBaseSamp_noQuery ℓ Pt C Dh encPt encT lam s _
  | query g _ => cases g <;> trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1, ih2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih

private theorem substNoQueryComp_noQuery {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (hSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)), Comp.NoQuery (mapSamp s e))
    {Γ Δ : List (Ty S)} {t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (c : Comp O I₁ Γ t) (hc : c.queries (fun _ => 1) (fun _ => 0) = 0) :
    Comp.NoQuery (substNoQueryComp mapSamp envMap c hc) := by
  induction c generalizing Δ with
  | ret _ => trivial
  | sample s _ => exact hSamp s _
  | query _ _ => exfalso; simp [Comp.queries] at hc
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1 _ (by simp [Comp.queries] at hc; omega), ih2 _ (by simp [Comp.queries] at hc; omega)⟩
  | iter K _ _ ih | foldM K _ _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih
  | consumeFirstM K _ _ _ ih =>
    cases K with
    | zero => trivial
    | succ K => exact ih _ (by simp [Comp.queries] at hc; omega)

private theorem substQueryComp_noQuery {S : Sig} {O : Ops S}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface S T₁}
    {ι₂ : Type} {T₂ : OracleSpec ι₂} {I₂ : Iface S T₂} {rStTy : Ty S}
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty S)},
      Expr O Δ (I₁.smp.sDom s) → Comp O I₂ Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp O I₂ [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (hSamp : ∀ s {Δ} (e : Expr O Δ (I₁.smp.sDom s)), Comp.NoQuery (mapSamp s e))
    (hQ : ∀ g, Comp.NoQuery (qImpl g))
    {Γ Δ : List (Ty S)} {t : Ty S}
    (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u) (rExpr : Expr O Δ rStTy)
    (c : Comp O I₁ Γ t) :
    Comp.NoQuery (substQueryComp mapSamp qImpl envMap rExpr c) := by
  induction c generalizing Δ with
  | ret _ => trivial
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨ih1 _ _, ih2 _ _⟩
  | sample s _ => exact ⟨hSamp s _, trivial⟩
  | query g _ => exact ⟨trivial, trivial, trivial, (hQ g).renameM _⟩
  | iter _ _ _ ih | foldM _ _ _ _ ih => exact ih _ _
  | findM K _ _ ih =>
    cases K with
    | zero => trivial
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact ⟨substNoQueryComp_noQuery mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨ih _ _, trivial⟩, trivial⟩
  | anyM K _ _ ih =>
    cases K with
    | zero => trivial
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact ⟨substNoQueryComp_noQuery mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨trivial, ih _ _⟩
  | mapM K _ _ ih =>
    cases K with
    | zero => trivial
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact ⟨substNoQueryComp_noQuery mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨ih _ _, trivial⟩, trivial, trivial⟩
  | consumeFirstM K _ _ _ ih =>
    cases K with
    | zero => trivial
    | succ K =>
      dsimp only [substQueryComp]; split_ifs with hc0
      · exact ⟨substNoQueryComp_noQuery mapSamp hSamp envMap _ hc0, trivial⟩
      · exact ⟨⟨trivial, ih _ _, trivial, trivial⟩, trivial, trivial⟩

private theorem liftSlotHybStep_noQuery {qTy rTy : Ty SigA} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt))) :
    Comp.NoQuery (liftSlotHybStep ℓ Pt C Dh encPt encT idOf lam nf qSim c) :=
  ⟨substQueryComp_noQuery _ _
    (fun s {_} e => liftBaseSamp_noQuery ℓ Pt C Dh encPt encT lam s e)
    (fun g => by
      cases g <;> exact ⟨trivial, (liftNoQuerySlotComp_noQuery ℓ Pt C Dh encPt encT lam _ _ _).renameM _, trivial⟩)
    _ _ _, trivial⟩

private theorem runLazyPubSess_noQuery {sTy : Ty SigA}
    {mkInit : Comp OpsF IfaceF [] sTy}
    {trS : Comp OpsF IfaceF [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy)}
    {chS : Comp OpsF IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy)}
    {csS : Comp OpsF IfaceF [.unit, sTy] (.prod (.opt fsSendStT) sTy)}
    {crS : Comp OpsF IfaceF [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy)}
    {dlS : Comp OpsF IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)}
    {ijS : Comp OpsF IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)}
    (hInit : Comp.NoQuery mkInit) (hTr : Comp.NoQuery trS) (hCh : Comp.NoQuery chS)
    (hCs : Comp.NoQuery csS) (hCr : Comp.NoQuery crS)
    (hDl : Comp.NoQuery dlS) (hIj : Comp.NoQuery ijS) (g : FSAEADTag) :
    Comp.NoQuery (runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS g) := by
  have hEns : Comp.NoQuery (BundlesMultiFsBase.ensureSessInit ℓ Pt C Dh encPt encT lam mkInit) :=
    ⟨hInit.renameM _, trivial⟩
  cases g with
  | tr => exact ⟨trivial, hEns.renameM _, trivial, hTr.renameM _, trivial⟩
  | ch => exact ⟨trivial, hEns.renameM _, trivial, hCh.renameM _, trivial⟩
  | cs => exact ⟨trivial, hEns.renameM _, hCs.renameM _, trivial⟩
  | cr => exact ⟨trivial, hEns.renameM _, hCr.renameM _, trivial⟩
  | dl => exact ⟨trivial, trivial, hEns.renameM _, trivial, hDl.renameM _, trivial, trivial⟩
  | ij => exact ⟨trivial, trivial, hEns.renameM _, trivial, hIj.renameM _, trivial, trivial⟩

private def fsEncQuery_qsub : (g : FSAEADTag) → ((IfaceF).dom g).denote → (FsSpecS).Domain
  | .tr, (h, (pv, m)) => .inl (.inl (.inl (.inl (.inl (h, (lpubOfV pv, m))))))
  | .ch, (h, ((pv0, m0), (pv1, m1))) =>
    .inl (.inl (.inl (.inl (.inr (h, ((lpubOfV pv0, m0), (lpubOfV pv1, m1)))))))
  | .cs, () => .inl (.inl (.inl (.inr ())))
  | .cr, () => .inl (.inl (.inr ()))
  | .dl, (h, cv) => .inl (.inr (h, lctOfV cv))
  | .ij, (h, cv) => .inr (h, lctOfV cv)

private def fsInvDec :
    (g : FSAEADTag) → {x : ((IfaceF).dom g).denote} →
      ((IfaceF).cod g).denote → (FsSpecS).Range (fsEncQuery_qsub ℓ Pt g x)
  | .tr, _, r | .ch, _, r => r.map lctOfV
  | .cs, _, r => r.map fsSendStOfV
  | .cr, _, r => r.map fun (ss, rs) => (fsSendStOfV ss, fsRecvStOfV rs)
  | .dl, _, r | .ij, _, r => r.map (fsRrDec (msgT := .prod lpubT PlainT) fun (pv, m) => (lpubOfV pv, m))

private theorem fsMultiPureAuxBundle_query_eval_qsub (qep qR B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    (g : (MultiAdIfaceS sampBV sampBV sampBV ($ᵗ Pt) sampBV).Tag)
    (z : ((MultiAdIfaceS sampBV sampBV sampBV ($ᵗ Pt) sampBV).dom g).denote) :
    ((fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 sampBV).queryMacro g).eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ z) (.cons (idOf .A, idOf .B) .nil)) =
      toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) _ <$>
        ((MultiAdIfaceS sampBV sampBV sampBV ($ᵗ Pt) sampBV).dec g z <$>
          (liftM (OracleSpec.query (spec := unifSpec + multiSessSpec FsSpecS)
            ((MultiAdIfaceS sampBV sampBV sampBV ($ᵗ Pt) sampBV).enc g z)) :
            OracleComp (unifSpec + multiSessSpec FsSpecS) _)) := by
  rw [Functor.map_map]
  cases g with
  | tr =>
    rcases z with ⟨_, ⟨_, _ | _⟩, _, _⟩ <;>
      (dsimp only [fsMultiPureAuxBundle, Comp.eval, Expr.eval, env_get_zero, Option.map,
        fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, fsaeadMultiHeaderAdIface,
        fsaeadHeaderAdIface, toVal, toDenCKA, Function.comp_def]; rw [lpubOfV_lpubV])
  | ch =>
    rcases z with ⟨_, ⟨_, _ | _⟩, ⟨p0, _⟩, ⟨p1, _⟩⟩ <;>
      (dsimp only [fsMultiPureAuxBundle, Comp.eval, Expr.eval, env_get_zero, Option.map,
        fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, fsaeadMultiHeaderAdIface,
        fsaeadHeaderAdIface, toVal, toDenCKA, Function.comp_def]
       rw [lpubOfV_lpubV p0, lpubOfV_lpubV p1])
  | cs | cr => rcases z with ⟨_, ⟨⟩⟩; rfl
  | dl | ij =>
    rcases z with ⟨_, ⟨_, _ | _⟩, _⟩ <;>
      (dsimp only [fsMultiPureAuxBundle, Comp.eval, Expr.eval, env_get_zero, Option.map,
        fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, fsaeadMultiHeaderAdIface,
        fsaeadHeaderAdIface, toVal, toDenCKA, Function.comp_def]
       rw [lctOfV_lctV]; congr 1; funext r; rcases r with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> rfl)

private theorem compilePureAuxRed_fsMultiGen_querySubsumes (qep qR B0 : ℕ)
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C₁ : GameCodec _ G} {C₂ : GameCodec SigA G}
    (Ad : PureAuxAdapters
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
      OpsF C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hSplit : Ad.splitIn.eval (.cons () .nil) = ((), (idOf .A, idOf .B)))
    (hQ : ∀ q, Ad.adaptQ.eval (.cons (C₂.qenc q) .nil) = toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) C₁.Q (C₁.qenc q))
    (hR : ∀ q r, C₂.rdec q (Ad.adaptR.eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) C₁.R r) (.cons (C₂.qenc q) .nil))) = C₁.rdec q r)
    (hAOut : ∀ b, Ad.adaptAOut.eval (.cons b .nil) = b) (hOut : ∀ b, Ad.adaptOut.eval (.cons b .nil) = b)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G C₁ .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + G) Bool) :
    QuerySubsumes
      ((compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
        Ad R).eval (fun _ => A) ()) (R.eval (fun _ => A) ()) := by
  have h := QuerySubsumes.compilePureAuxRed_querySubsumes
    (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256)))
    Ad R (toDenCKA ℓ Pt) () () (idOf .A, idOf .B) hSplit
    (ckaOpMacro_eval ℓ Pt C Dh encPt encT idOf lam B0)
    (fun s _ => by
      cases s <;> exact BundlesAuxSize.querySubsumes_liftP_of_support_subset
        (fsaeadMultiAtomicIface ℓ Pt qep qR B0)
        (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
        (fun _ => rfl) (fun _ => rfl) (fun _ hx => hx))
    (fun g z => .of_eq (fsMultiPureAuxBundle_query_eval_qsub ℓ Pt C Dh encPt encT idOf lam qep qR B0 _ g z))
    (fun _ => rfl) (fun _ => rfl) hQ hR (fun _ => A) (fun _ => A) id
    (fun _ => .of_eq (id_map A).symm) hAOut (outEq := id) hOut
  rwa [id_map] at h

private inductive RouterSubsumesR {κ : Type} {G : OracleSpec.{0, 0} κ}
    (j : ℕ) (RespSimOk : (q : κ) → G.Range q → Prop) {α β : Type} (Rel : α → β → Prop) :
    OracleComp (unifSpec + G) α → OracleComp (unifSpec + multiSessSpec G) β → Prop where
  | ret {a : α} {b : β} : Rel a b → RouterSubsumesR j RespSimOk Rel (pure a) (pure b)
  | coin_l (n : ℕ) (k : Fin (n + 1) → OracleComp (unifSpec + G) α)
      (oa₂ : OracleComp (unifSpec + multiSessSpec G) β) :
      (∀ u, RouterSubsumesR j RespSimOk Rel (k u) oa₂) →
      RouterSubsumesR j RespSimOk Rel
        (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= k) oa₂
  | coin_r (oa₁ : OracleComp (unifSpec + G) α) (n : ℕ)
      (k : Fin (n + 1) → OracleComp (unifSpec + multiSessSpec G) β) (u : Fin (n + 1)) :
      RouterSubsumesR j RespSimOk Rel oa₁ (k u) →
      RouterSubsumesR j RespSimOk Rel oa₁
        (liftM (OracleSpec.query (spec := unifSpec + multiSessSpec G) (.inl n)) >>= k)
  | sess_eq (q : κ) (k₁ : (unifSpec + G).Range (.inr q) → OracleComp (unifSpec + G) α)
      (k₂ : (unifSpec + multiSessSpec G).Range (.inr ⟨j, q⟩) → OracleComp (unifSpec + multiSessSpec G) β) :
      (∀ r, RouterSubsumesR j RespSimOk Rel (k₁ r) (k₂ r)) →
      RouterSubsumesR j RespSimOk Rel
        (liftM (OracleSpec.query (spec := unifSpec + G) (.inr q)) >>= k₁)
        (liftM (OracleSpec.query (spec := unifSpec + multiSessSpec G) (.inr ⟨j, q⟩)) >>= k₂)
  | sess_ne (s : ℕ) (hs : s ≠ j) (q : κ)
      (r : (unifSpec + multiSessSpec G).Range (.inr ⟨s, q⟩)) (hr : RespSimOk q r)
      (oa₁ : OracleComp (unifSpec + G) α)
      (k₂ : (unifSpec + multiSessSpec G).Range (.inr ⟨s, q⟩) → OracleComp (unifSpec + multiSessSpec G) β) :
      RouterSubsumesR j RespSimOk Rel oa₁ (k₂ r) →
      RouterSubsumesR j RespSimOk Rel oa₁
        (liftM (OracleSpec.query (spec := unifSpec + multiSessSpec G) (.inr ⟨s, q⟩)) >>= k₂)

private theorem RouterSubsumesR.isQueryBoundP {κ : Type} {G : OracleSpec.{0, 0} κ}
    {j : ℕ} {RespSimOk : (q : κ) → G.Range q → Prop}
    {α β : Type} {Rel : α → β → Prop}
    {oa₁ : OracleComp (unifSpec + G) α} {oa₂ : OracleComp (unifSpec + multiSessSpec G) β}
    (hsub : RouterSubsumesR j RespSimOk Rel oa₁ oa₂) (P : G.Domain → Bool) {k : ℕ}
    (hb : oa₂.IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s, q⟩ => decide (s = j) && P q) = true) k) :
    oa₁.IsQueryBoundP (fun t => (match t with | .inl _ => false | .inr q => P q) = true) k := by
  induction hsub generalizing k with
  | ret _ => trivial
  | coin_l n _ _ _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simp only [Bool.false_eq_true, ↓reduceIte]; exact ih u hb⟩
  | coin_r _ n _ u _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    have hbu := hb.2 u; simp only [Bool.false_eq_true, ↓reduceIte] at hbu; exact ih hbu
  | sess_eq q _ _ _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hb ⊢
    simp only [decide_true, Bool.true_and] at hb; exact ⟨hb.1, fun r => ih r (hb.2 r)⟩
  | sess_ne s hs q r _ _ _ _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    have hbr := hb.2 r
    simp only [decide_eq_false hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hbr
    exact ih hbr

private theorem guardedSafePost_inv_query_bind_local {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    {RespOk : (t : (unifSpec + G).Domain) → (unifSpec + G).Range t → Prop}
    {Q : (unifSpec + G).Domain → Prop} {P : α → Prop}
    {t : (unifSpec + G).Domain} {k : (unifSpec + G).Range t → OracleComp (unifSpec + G) α}
    (h : CryptoGames.GuardedSafe.GuardedSafePost RespOk Q P
      (liftM (OracleSpec.query (spec := unifSpec + G) t) >>= k)) :
    ¬ Q t ∧ ∀ u, RespOk t u → CryptoGames.GuardedSafe.GuardedSafePost RespOk Q P (k u) := by
  generalize heq : (liftM (OracleSpec.query (spec := unifSpec + G) t) >>= k) = oa at h
  cases h with
  | pure _ => have hd := congrArg (OracleComp.isPure (spec := unifSpec + G)) heq; simp at hd
  | query_bind hQt hcont =>
    let headQ : OracleComp (unifSpec + G) α →
        Option (Sigma fun t : (unifSpec + G).Domain => (unifSpec + G).Range t → OracleComp (unifSpec + G) α) :=
      OracleComp.construct (fun _ => none) (fun t mx _ => some ⟨t, mx⟩)
    have hd := congrArg headQ heq
    simp only [headQ, OracleComp.construct_query_bind, Option.some.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩; exact ⟨hQt, hcont⟩

private theorem RouterSubsumesR.guardedFSInjectShort {CK MK AD Msg α β : Type}
    {j : ℕ} {Rel : α → β → Prop}
    {oa₁ : OracleComp (unifSpec + CryptoGames.FSAEAD.spec
      (RatchetSenderState CK) (RatchetReceiverState CK MK) AD Msg (ℕ × LCt)) α}
    {oa₂ : OracleComp (unifSpec + multiSessSpec (CryptoGames.FSAEAD.spec
      (RatchetSenderState CK) (RatchetReceiverState CK MK) AD Msg (ℕ × LCt))) β}
    (hsub : RouterSubsumesR j
      (fun q r => CryptoGames.Ratchet.LibsignalInst.fsRespShort
        (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK) (.inr q) r) Rel oa₁ oa₂)
    (h₂ : CryptoVerification.E2E.Signed.SessionWireQueries.GuardedMultiInjectShort oa₂) :
    CryptoGames.GuardedSafe.GuardedSafePost
      (CryptoGames.Ratchet.LibsignalInst.fsRespShort (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK))
      (CryptoGames.Ratchet.LibsignalInst.fsInjectLong (SS := RatchetSenderState CK) (RS := RatchetReceiverState CK MK))
      (fun _ => True) oa₁ := by
  induction hsub with
  | ret _ => exact .pure trivial
  | coin_l _ _ _ _ ih => exact .query_bind not_false fun u _ => ih u h₂
  | coin_r _ _ _ u _ ih => exact ih ((guardedSafePost_inv_query_bind_local h₂).2 u trivial)
  | sess_eq _ _ _ _ ih =>
    obtain ⟨hQt, hcont⟩ := guardedSafePost_inv_query_bind_local h₂
    exact .query_bind hQt fun r hr => ih r (hcont r hr)
  | sess_ne _ _ _ r hr _ _ _ ih => exact ih ((guardedSafePost_inv_query_bind_local h₂).2 r hr)

private def fsTagOf : (FsSpecS).Domain → FSHdrTag
  | .inl (.inl (.inl (.inl (.inl _)))) => .tr
  | .inl (.inl (.inl (.inl (.inr _)))) => .ch
  | .inl (.inl (.inl (.inr _))) => .cs
  | .inl (.inl (.inr _)) => .cr
  | .inl (.inr _) => .dl
  | .inr _ => .ij

private def fsPayOf : (q : (FsSpecS).Domain) → ((IfaceF).dom (toFsTag (fsTagOf ℓ Pt q))).denote
  | .inl (.inl (.inl (.inl (.inl (hdr, (pub, m)))))) => (hdr, (lpubV pub, m))
  | .inl (.inl (.inl (.inl (.inr (hdr, ((p0, m0), (p1, m1))))))) => (hdr, ((lpubV p0, m0), (lpubV p1, m1)))
  | .inl (.inl (.inl (.inr ()))) | .inl (.inl (.inr ())) => ()
  | .inl (.inr (hdr, c)) | .inr (hdr, c) => (hdr, lctV c)

private def fsRetDecOf : (q : (FsSpecS).Domain) →
    ((IfaceF).cod (toFsTag (fsTagOf ℓ Pt q))).denote → (FsSpecS).Range q
  | .inl (.inl (.inl (.inl (.inl _)))) => Option.map lctOfV
  | .inl (.inl (.inl (.inl (.inr _)))) => Option.map lctOfV
  | .inl (.inl (.inl (.inr _))) => Option.map fsSendStOfV
  | .inl (.inl (.inr _)) => Option.map (Prod.map fsSendStOfV fsRecvStOfV)
  | .inl (.inr _) => Option.map (fsRrDec (msgT := .prod lpubT PlainT) fun pm => (lpubOfV pm.1, pm.2))
  | .inr _ => Option.map (fsRrDec (msgT := .prod lpubT PlainT) fun pm => (lpubOfV pm.1, pm.2))

private def qImplRouterImpl {rStTy : Ty SigA}
    (qImpl : (g : FSHdrTag) → Comp OpsF IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), rStTy]
      (.prod ((IfaceF).cod (toFsTag g)) rStTy)) :
    QueryImpl (unifSpec + multiSessSpec FsSpecS) (StateT rStTy.denote (OracleComp (unifSpec + FsSpecS)))
  | .inl n => StateT.lift ((IfaceF).fwdU n)
  | .inr ⟨sIdx, q⟩ => StateT.mk fun r =>
      Prod.map (fsRetDecOf ℓ Pt q) id <$>
        (qImpl (fsTagOf ℓ Pt q)).eval (.cons (sIdx, fsPayOf ℓ Pt q) (.cons r .nil))

private theorem simulateQ_qImplRouterImpl_liftP (qep qR B0 : ℕ) {rStTy : Ty SigA}
    (qImpl : (g : FSHdrTag) → Comp OpsF IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), rStTy]
      (.prod ((IfaceF).cod (toFsTag g)) rStTy))
    {α : Type} (p : ProbComp α) (r : rStTy.denote) :
    (simulateQ (qImplRouterImpl ℓ Pt C Dh encPt encT lam qImpl)
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).liftP p)).run r =
      ((IfaceF).liftP p >>= fun x => pure (x, r)) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp only [Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
  | query_bind n _ ih =>
    dsimp only [Iface.liftP]
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    have hstep : (simulateQ (qImplRouterImpl ℓ Pt C Dh encPt encT lam qImpl)
        ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).fwdU n)).run r = ((IfaceF).fwdU n >>= fun u => pure (u, r)) := by
      dsimp only [fsaeadMultiAtomicIface]; erw [simulateQ_query]; exact stateT_run_lift ((IfaceF).fwdU n) r
    rw [hstep]; simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u

private theorem qImplRouterImpl_hQuery (qep qR B0 : ℕ) {rStTy : Ty SigA}
    (qImpl : (g : FSHdrTag) → Comp OpsF IfaceF [.prod .nat ((IfaceF).dom (toFsTag g)), rStTy]
      (.prod ((IfaceF).cod (toFsTag g)) rStTy))
    (g : FSHdrTag) (sx : ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g).denote) (r : rStTy.denote) :
    (qImpl g).eval (.cons sx (.cons r .nil)) =
      ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dec g sx <$>
        qImplRouterImpl ℓ Pt C Dh encPt encT lam qImpl
          ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).enc g sx)).run r := by
  rcases sx with ⟨sIdx, x⟩
  have hRr : ∀ (o : Option (fsRrT (ℓ := ℓ) (Pt := Pt) (.prod lpubT PlainT)).denote),
      Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
        fun pm => (lpubV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))
        (Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)) o) = o := by
    intro o; rcases o with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> simp [fsRrEnc, fsRrDec, lpubV_lpubOfV]
  cases g with
  | tr =>
    rcases x with ⟨_, _, _⟩; conv_lhs => rw [← id_map ((qImpl .tr).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, qImplRouterImpl, fsTagOf, fsPayOf, fsRetDecOf]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lpubV_lpubOfV]
    congr 1; funext ⟨o, _⟩; cases o <;> simp [Prod.map, lctV_lctOfV]
  | ch =>
    rcases x with ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩; conv_lhs => rw [← id_map ((qImpl .ch).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, qImplRouterImpl, fsTagOf, fsPayOf, fsRetDecOf]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lpubV_lpubOfV]
    congr 1; funext ⟨o, _⟩; cases o <;> simp [Prod.map, lctV_lctOfV]
  | cs =>
    rcases x with ⟨⟩; conv_lhs => rw [← id_map ((qImpl .cs).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, qImplRouterImpl, fsTagOf, fsPayOf, fsRetDecOf]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
    congr 1; funext ⟨o, _⟩; cases o <;> simp [Prod.map, fsSendStV_fsSendStOfV]
  | cr =>
    rcases x with ⟨⟩; conv_lhs => rw [← id_map ((qImpl .cr).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, qImplRouterImpl, fsTagOf, fsPayOf, fsRetDecOf]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map]
    congr 1; funext ⟨o, _⟩; rcases o with _ | ⟨_, _⟩ <;> simp [Prod.map, fsSendStV_fsSendStOfV, fsRecvStV_fsRecvStOfV]
  | dl | ij =>
    rcases x with ⟨_, _⟩; conv_lhs => rw [← id_map ((qImpl _).eval _)]
    dsimp only [fsaeadMultiAtomicIface, toFsTag, fsaeadHeaderIface, qImplRouterImpl, fsTagOf, fsPayOf, fsRetDecOf]
    simp only [StateT.run_map, StateT.run_mk, Functor.map_map, lctV_lctOfV]
    congr 1; funext ⟨o, _⟩; simp [Prod.map, hRr]

private theorem fsEnc_fsPayOf_eq (q : (FsSpecS).Domain) :
    fsEncQuery_qsub ℓ Pt (toFsTag (fsTagOf ℓ Pt q)) (fsPayOf ℓ Pt q) = q := by
  rcases q with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;>
    simp [fsEncQuery_qsub, toFsTag, fsTagOf, fsPayOf, lpubOfV_lpubV, lctOfV_lctV]

private theorem substQueryRed_routerSubsumes (qep qR B0 j : ℕ)
    (RespSimOk : (q : (FsSpecS).Domain) → (FsSpecS).Range q → Prop)
    {κ : Type} {G_sm : OracleSpec.{0, 0} κ} {C_game : GameCodec SigA G_sm}
    {rIn aIn aOut out rStTy : Ty SigA} (rInit : Expr OpsF [rIn] rStTy)
    (qImpl : (g : FSHdrTag) → Comp OpsF IfaceF
      [(fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g, rStTy]
      (.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g) rStTy))
    (hQuery : ∀ (g : FSHdrTag) (s : ℕ) (payload : ((IfaceF).dom (toFsTag g)).denote) (rSt : rStTy.denote),
      (s = j → (qImpl g).eval (.cons (s, payload) (.cons rSt .nil)) =
        ((IfaceF).dec (toFsTag g) payload <$>
          (liftM (OracleSpec.query (spec := unifSpec + _) ((IfaceF).enc (toFsTag g) payload)) : OracleComp _ _)) >>=
          fun v => pure (v, rSt)) ∧
      (s ≠ j → CoinOnly ((qImpl g).eval (.cons (s, payload) (.cons rSt .nil))) ∧
        ∀ p ∈ support ((qImpl g).eval (.cons (s, payload) (.cons rSt .nil))),
          RespSimOk (fsEncQuery_qsub ℓ Pt (toFsTag g) payload)
            (fsInvDec ℓ Pt (toFsTag g) (x := payload) p.1)))
    (R : CostedReduction OpsF (fsaeadMultiAtomicIface ℓ Pt qep qR B0) G_sm C_game rIn aIn aOut out)
    (adv : aIn.denote → OracleComp (unifSpec + G_sm) aOut.denote) (x : rIn.denote) :
    RouterSubsumesR j RespSimOk Eq
      ((substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := IfaceF)
        rInit (fun s {_} e => Comp.sample (O := OpsF) (I := IfaceF) s e) qImpl R).eval adv x)
      (R.eval adv x) := by
  let sim := qImplRouterImpl ℓ Pt C Dh encPt encT lam qImpl
  have hCoinBind : ∀ {α₁ α₂ α₃ β : Type} {Rel : α₃ → β → Prop}
      {m : OracleComp _ α₁} {f : α₁ → α₂} {k : α₂ → OracleComp _ α₃} {oa₂ : OracleComp _ β},
      CoinOnly m → (∀ p ∈ support m, RouterSubsumesR j RespSimOk Rel (k (f p)) oa₂) →
      RouterSubsumesR j RespSimOk Rel ((f <$> m) >>= k) oa₂ := by
    intro _ _ _ _ _ m f k oa₂ hc hk
    rw [map_eq_bind_pure_comp, bind_assoc]
    induction hc with
    | ret a => simp only [pure_bind, Function.comp_def]; exact hk a (by simp)
    | coin n _ _ ih =>
      rw [bind_assoc]
      exact .coin_l n _ _ fun u => ih u fun a ha => hk a (by rw [mem_support_bind_iff]; exact ⟨u, by simp, ha⟩)
  rw [substQueryRed_eval (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := IfaceF)
      rInit (fun s {_} e => Comp.sample (O := OpsF) (I := IfaceF) s e) qImpl sim
      (fun n r => by dsimp only [fsaeadMultiAtomicIface, sim, qImplRouterImpl]; rw [simulateQ_HasQuery_query]; exact stateT_run_lift _ _)
      (fun s _ e ρ r => (simulateQ_qImplRouterImpl_liftP ℓ Pt C Dh encPt encT lam qep qR B0 qImpl
        ((atomicSamplers ℓ Pt).samp s (e.eval ρ)) r).symm)
      (qImplRouterImpl_hQuery ℓ Pt C Dh encPt encT lam qep qR B0 qImpl)]
  have hSim : ∀ {α : Type} (oa : OracleComp (unifSpec + multiSessSpec FsSpecS) α) (rSt : rStTy.denote),
      RouterSubsumesR j RespSimOk (fun (vr : α × rStTy.denote) v => vr.1 = v)
        ((simulateQ sim oa).run rSt) oa := by
    intro α oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro rSt; simp only [simulateQ_pure, StateT.run_pure]; exact .ret rfl
    | query_bind q k ih =>
      intro rSt
      rw [simulateQ_bind]; erw [simulateQ_query]
      simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
      cases q with
      | inl n =>
        dsimp only [sim, qImplRouterImpl]; rw [stateT_run_lift, bind_assoc]; simp only [pure_bind]
        exact .coin_l n _ _ fun u => .coin_r _ n _ u (ih u rSt)
      | inr sq =>
        rcases sq with ⟨sIdx, fq⟩
        have hRrInv : ∀ (o : Option (CryptoGames.FSAEAD.ReceiveResult (LibsignalMsgPublicPart × Plain ℓ))),
            Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
              fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))
              (Option.map (fsRrEnc (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
                fun pm => (lpubV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)) o) = o := by
          intro o; rcases o with _ | (_ | ⟨_, _ | ⟨_, _⟩⟩) <;> simp [fsRrEnc, fsRrDec, lpubOfV_lpubV]
        by_cases hs : sIdx = j
        · subst hs
          dsimp only [sim, qImplRouterImpl, StateT.run_mk]
          erw [(hQuery (fsTagOf ℓ Pt fq) sIdx (fsPayOf ℓ Pt fq) rSt).1 rfl]
          have hStep : (Prod.map (fsRetDecOf ℓ Pt fq) id <$>
                (((IfaceF).dec (toFsTag (fsTagOf ℓ Pt fq)) (fsPayOf ℓ Pt fq) <$>
                  (liftM (OracleSpec.query (spec := unifSpec + FsSpecS)
                    ((IfaceF).enc (toFsTag (fsTagOf ℓ Pt fq)) (fsPayOf ℓ Pt fq))) : OracleComp _ _)) >>=
                  fun v => pure (v, rSt))) =
              ((liftM (OracleSpec.query (spec := unifSpec + FsSpecS) (.inr fq)) :
                OracleComp (unifSpec + FsSpecS) _) >>= fun r => pure (r, rSt)) := by
            rcases fq with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;>
              (dsimp only [fsRetDecOf, fsaeadHeaderIface, toFsTag, fsTagOf, fsPayOf]
               try rw [lpubOfV_lpubV]
               try rw [lpubOfV_lpubV]
               try rw [lctOfV_lctV]
               simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
               refine bind_congr fun r => congrArg (fun x => pure (x, rSt)) ?_)
            · cases r <;> simp [lctOfV_lctV]
            · cases r <;> simp [lctOfV_lctV]
            · cases r <;> simp [fsSendStOfV_fsSendStV]
            · rcases r with _ | ⟨_, _⟩ <;> simp [fsSendStOfV_fsSendStV, fsRecvStOfV_fsRecvStV]
            · exact hRrInv r
            · exact hRrInv r
          have hGoal : (Prod.map (fsRetDecOf ℓ Pt fq) id <$>
                (((IfaceF).dec (toFsTag (fsTagOf ℓ Pt fq)) (fsPayOf ℓ Pt fq) <$>
                  (liftM (OracleSpec.query (spec := unifSpec + FsSpecS)
                    ((IfaceF).enc (toFsTag (fsTagOf ℓ Pt fq)) (fsPayOf ℓ Pt fq))) : OracleComp _ _)) >>=
                  fun v => pure (v, rSt))) >>= (fun p => (simulateQ sim (k p.1)).run p.2) =
              ((liftM (OracleSpec.query (spec := unifSpec + FsSpecS) (.inr fq)) :
                OracleComp (unifSpec + FsSpecS) _) >>= fun r => (simulateQ sim (k r)).run rSt) := by
            rw [hStep, bind_assoc]; exact bind_congr fun _ => pure_bind _ _
          exact Eq.mp (congrArg (fun x => RouterSubsumesR sIdx RespSimOk (fun vr v => vr.1 = v) x _) hGoal.symm)
            (.sess_eq fq _ _ fun r => ih r rSt)
        · obtain ⟨hc, hok⟩ := (hQuery (fsTagOf ℓ Pt fq) sIdx (fsPayOf ℓ Pt fq) rSt).2 hs
          dsimp only [sim, qImplRouterImpl, StateT.run_mk]
          refine hCoinBind hc fun v hv => .sess_ne sIdx hs fq (fsRetDecOf ℓ Pt fq v.1) ?_ _ _ (ih _ v.2)
          have hr := hok v hv
          rcases fq with (((((⟨_, _, _⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩)
          · dsimp only [fsTagOf, fsPayOf, toFsTag, fsEncQuery_qsub, fsInvDec, fsRetDecOf] at hr ⊢
            rwa [lpubOfV_lpubV] at hr
          · dsimp only [fsTagOf, fsPayOf, toFsTag, fsEncQuery_qsub, fsInvDec, fsRetDecOf] at hr ⊢
            rwa [lpubOfV_lpubV, lpubOfV_lpubV] at hr
          · exact hr
          · dsimp only [fsTagOf, fsPayOf, toFsTag, fsEncQuery_qsub, fsInvDec, fsRetDecOf] at hr ⊢
            rcases v with ⟨_ | ⟨_, _⟩, _⟩ <;> exact hr
          · dsimp only [fsTagOf, fsPayOf, toFsTag, fsEncQuery_qsub, fsInvDec, fsRetDecOf] at hr ⊢
            rwa [lctOfV_lctV] at hr
          · dsimp only [fsTagOf, fsPayOf, toFsTag, fsEncQuery_qsub, fsInvDec, fsRetDecOf] at hr ⊢
            rwa [lctOfV_lctV] at hr
  rw [map_eq_bind_pure_comp]
  have hBindPure : ∀ {α β : Type} {Rel : α → β → Prop} {oa₁ : OracleComp _ α} {oa₂ : OracleComp _ β},
      RouterSubsumesR j RespSimOk Rel oa₁ oa₂ → ∀ {γ : Type} (f : α → γ) {Rel' : γ → β → Prop},
      (∀ a b, Rel a b → Rel' (f a) b) →
      RouterSubsumesR j RespSimOk Rel' (oa₁ >>= fun a => pure (f a)) oa₂ := by
    intro _ _ _ _ _ h
    induction h with
    | ret hab => intro _ _ _ hf; simp only [pure_bind]; exact .ret (hf _ _ hab)
    | coin_l n _ _ _ ih => intro _ _ _ hf; rw [bind_assoc]; exact .coin_l n _ _ fun u => ih u _ hf
    | coin_r _ n _ u _ ih => intro _ _ _ hf; exact .coin_r _ n _ u (ih _ hf)
    | sess_eq q _ _ _ ih => intro _ _ _ hf; rw [bind_assoc]; exact .sess_eq q _ _ fun r => ih r _ hf
    | sess_ne s hs q r hr _ _ _ ih => intro _ _ _ hf; exact .sess_ne s hs q r hr _ _ (ih _ hf)
  exact hBindPure (hSim (R.eval adv x) (rInit.eval (.cons x .nil))) Prod.fst fun _ _ h => h

private theorem routerQueryMacro_hQuery_true (stage la : Bool) (j _qep qR _B0 : ℕ)
    (g : FSHdrTag) (s : ℕ) (payload : ((IfaceF).dom (toFsTag g)).denote) (rSt : (routerStTy ℓ Pt).denote) :
    (s = j → (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (s, payload) (.cons rSt .nil)) =
      ((IfaceF).dec (toFsTag g) payload <$>
        (liftM (OracleSpec.query (spec := unifSpec + _) ((IfaceF).enc (toFsTag g) payload)) : OracleComp _ _)) >>=
        fun v => pure (v, rSt)) ∧
    (s ≠ j → CoinOnly ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (s, payload) (.cons rSt .nil))) ∧
      ∀ p ∈ support ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (s, payload) (.cons rSt .nil))),
        (fun _ _ => True) (fsEncQuery_qsub ℓ Pt (toFsTag g) payload)
          (fsInvDec ℓ Pt (toFsTag g) (x := payload) p.1)) := by
  have hRealNoQ : ∀ jPosR mSlotR qSim,
      Comp.NoQuery (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initRealSessComp ℓ Pt C Dh encPt encT idOf lam)
        (realTrStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realChStep ℓ Pt C Dh encPt encT idOf lam jPosR mSlotR)
        (realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la)
        (realCrStep ℓ Pt C Dh encPt encT lam)
        (realDlStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la)
        (realIjStep ℓ Pt C Dh encPt encT idOf lam qSim jPosR mSlotR la) (toFsTag g)) := by
    intro _ _ _
    refine runLazyPubSess_noQuery ℓ Pt C Dh encPt encT lam ?_ ?_ ?_ ?_ ?_ ?_ ?_ (toFsTag g)
    · exact ⟨trivial, trivial⟩
    · exact liftFsCoinComp_noQuery ℓ Pt C Dh encPt encT lam _
    · exact liftFsCoinComp_noQuery ℓ Pt C Dh encPt encT lam _
    · exact liftFsCoinComp_noQuery ℓ Pt C Dh encPt encT lam _
    · trivial
    · exact liftFsCoinComp_noQuery ℓ Pt C Dh encPt encT lam _
    · exact liftFsCoinComp_noQuery ℓ Pt C Dh encPt encT lam _
  have hSlotNoQ : ∀ qSim N,
      Comp.NoQuery (runLazyPubSess ℓ Pt C Dh encPt encT lam
        (initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam))
        (slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N)
        (slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la)
        (slotCrStep ℓ Pt C Dh encPt encT lam)
        (slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la)
        (slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la) (toFsTag g)) := by
    intro _ _
    refine runLazyPubSess_noQuery ℓ Pt C Dh encPt encT lam ?_ ?_ ?_ ?_ ?_ ?_ ?_ (toFsTag g)
    · exact ⟨trivial, trivial⟩
    · exact liftSlotHybStep_noQuery ℓ Pt C Dh encPt encT idOf lam stage _ _
    · exact liftSlotHybStep_noQuery ℓ Pt C Dh encPt encT idOf lam stage _ _
    · exact ⟨trivial, (liftFsCoinComp_noQuery ℓ Pt C Dh encPt encT lam _).renameM _, trivial⟩
    · trivial
    · exact liftSlotHybStep_noQuery ℓ Pt C Dh encPt encT idOf lam stage _ _
    · exact liftSlotHybStep_noQuery ℓ Pt C Dh encPt encT idOf lam stage _ _
  refine ⟨fun hs => ?_, fun hs => ⟨?_, fun _ _ => trivial⟩⟩
  · subst hs; rw [routerQueryMacro, Comp.eval]
    have hCond : (Expr.eqN (O := OpsF) (.fst (.var .zero)) (.nat s)).eval (.cons (s, payload) (.cons rSt .nil)) = true := by
      simp [Expr.eval]
    simp only [hCond, ↓reduceIte]; rfl
  · rw [routerQueryMacro, Comp.eval]
    have hCond : ¬ ((Expr.eqN (O := OpsF) (.fst (.var .zero)) (.nat j)).eval (.cons (s, payload) (.cons rSt .nil)) = true) := by
      simp [Expr.eval, hs]
    simp only [hCond]
    refine Comp.NoQuery.eval_coinOnly (I := IfaceF) (fun _ => rfl) ?_ _
    cases stage
    · exact ⟨⟨trivial, trivial, (hSlotNoQ _ _).renameM _, trivial⟩, ⟨trivial, trivial, (hRealNoQ _ _ _).renameM _, trivial⟩⟩
    · exact ⟨⟨trivial, trivial, (hRealNoQ _ _ _).renameM _, trivial⟩, ⟨trivial, trivial, (hSlotNoQ _ _).renameM _, trivial⟩⟩

private theorem isQueryBoundP_congr_local {ι α : Type} {spec : OracleSpec.{0, 0} ι}
    {oa : OracleComp spec α} {P Q : spec.Domain → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ t, P t ↔ Q t) {k : ℕ} (h : oa.IsQueryBoundP P k) : oa.IsQueryBoundP Q k := by
  induction oa using OracleComp.inductionOn generalizing k with
  | pure _ => trivial
  | query_bind t _ ih =>
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1.imp_left (mt (hPQ t).mpr), fun u => ?_⟩
    have h2 := h.2 u
    by_cases hPt : P t
    · have hQt : Q t := (hPQ t).mp hPt
      simp only [hPt, ↓reduceIte] at h2; simp only [hQt, ↓reduceIte]; exact ih u h2
    · have hQt : ¬ Q t := mt (hPQ t).mpr hPt
      simp only [hPt, ↓reduceIte] at h2; simp only [hQt, ↓reduceIte]; exact ih u h2

private theorem compileFsMultiGen_isQueryBoundP (stage la : Bool) (j qep qR B0 : ℕ)
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C₁ : GameCodec _ G} {C₂ : GameCodec SigA G}
    {dfltR : Expr OpsF [.unit, C₂.Q] C₂.R}
    (Ad : PureAuxAdapters
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
      OpsF C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hSplit : Ad.splitIn.eval (.cons () .nil) = ((), (idOf .A, idOf .B)))
    (hQ : ∀ q, Ad.adaptQ.eval (.cons (C₂.qenc q) .nil) = toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) C₁.Q (C₁.qenc q))
    (hR : ∀ q r, C₂.rdec q (Ad.adaptR.eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) C₁.R r) (.cons (C₂.qenc q) .nil))) = C₁.rdec q r)
    (hAOut : ∀ b, Ad.adaptAOut.eval (.cons b .nil) = b) (hOut : ∀ b, Ad.adaptOut.eval (.cons b .nil) = b)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G C₁ .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + G) Bool) (P : (FsSpecS).Domain → Bool) (k : ℕ)
    (hP : (R.eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s, q⟩ => decide (s = j) && P q) = true) k) :
    ((if ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 then
        substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := IfaceF)
          (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (fun s {_} e => Comp.sample (O := OpsF) (I := IfaceF) s e)
          (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
          (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) Ad R)
      else { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair dfltR .unit),
             finish := .ret (.bool false) }).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr q => P q) = true) k := by
  split_ifs with hG
  · have hMid := (compilePureAuxRed_fsMultiGen_querySubsumes ℓ Pt C Dh encPt encT idOf lam
      qep qR B0 Ad hSplit hQ hR hAOut hOut R A).isQueryBoundP (fun _ => by simp) hP
    exact isQueryBoundP_congr_local (fun t => by cases t <;> rfl)
      ((substQueryRed_routerSubsumes ℓ Pt C Dh encPt encT lam qep qR B0 j (fun _ _ => True)
        (initRouterStExpr ℓ Pt C Dh encPt encT lam)
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
        (routerQueryMacro_hQuery_true ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0)
        (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) Ad R)
        (fun _ => A) ()).isQueryBoundP P (isQueryBoundP_congr_local (fun t => by cases t <;> rfl) hMid))
  · exact (dummyRed_eval_coinOnly (O := OpsF) (I := IfaceF) (Cg := C₂)
      (rIn := .unit) (aIn := .unit) (aOut := .bool) (out := .bool)
      (fun _ => rfl) .unit dfltR (.bool false) (fun _ => A) ()).isQueryBoundP
      (fun _ => Bool.false_ne_true) k

theorem compileFsMultiAtomic_isQueryBoundP (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecS PrngCodecS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecS) Bool) (P : (FsSpecS).Domain → Bool) (k : ℕ)
    (hP : (R.eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s, q⟩ => decide (s = j) && P q) = true) k) :
    ((compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval
      (fun _ => A) ()).IsQueryBoundP (fun t => (match t with | .inl _ => false | .inr q => P q) = true) k := by
  unfold compileFsMultiAtomic
  exact compileFsMultiGen_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0
    (C₂ := fig8SmCodec ℓ Pt) (dfltR := .inl .none) (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => rfl) (fun _ => rfl) R A P k hP

theorem compileFsMultiDFAtomic_isQueryBoundP (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecDFS PrngCodecDFS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecDFS) Bool) (P : (FsSpecS).Domain → Bool) (k : ℕ)
    (hP : (R.eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s, q⟩ => decide (s = j) && P q) = true) k) :
    ((compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval
      (fun _ => A) ()).IsQueryBoundP (fun t => (match t with | .inl _ => false | .inr q => P q) = true) k := by
  unfold compileFsMultiDFAtomic
  exact compileFsMultiGen_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0
    (C₂ := fig8SmCodecDF ℓ Pt) (dfltR := .inl .none) (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => rfl) (fun _ => rfl) R A P k hP

theorem compileFsMultiAtomic_makesAtMostQueries (stage la : Bool) (j qep qR B0 qSess : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecS PrngCodecS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecS) Bool)
    (hQ : (R.eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true) qSess) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval
        (fun _ => A) ()) qSess :=
  isQueryBoundP_congr_local (fun t => by cases t <;> simp)
    (compileFsMultiAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R A
      (fun _ => true) qSess (by simpa only [Bool.and_true] using hQ))

theorem compileFsMultiDFAtomic_makesAtMostQueries (stage la : Bool) (j qep qR B0 qSess : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecDFS PrngCodecDFS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecDFS) Bool)
    (hQ : (R.eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s, _⟩ => decide (s = j)) = true) qSess) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval
        (fun _ => A) ()) qSess :=
  isQueryBoundP_congr_local (fun t => by cases t <;> simp)
    (compileFsMultiDFAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R A
      (fun _ => true) qSess (by simpa only [Bool.and_true] using hQ))

theorem compileFsMultiAtomic_encMsgsOk (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecS PrngCodecS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecS) Bool) (Pmsg : LibsignalMsgPublicPart × Plain ℓ → Bool)
    (hOk : (R.eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with
        | .inl _ => false
        | .inr ⟨s, q⟩ => decide (s = j) &&
            CryptoGames.FSAEAD.encBadMsg (SS := RatchetSenderState (BitVec 256))
              (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
              (AD := Header Pt) (C := ℕ × LCt) Pmsg (.inr q)) = true) 0) :
    CryptoGames.FSAEAD.EncMsgsOk Pmsg
      ((compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()) :=
  isQueryBoundP_congr_local (fun t => by cases t <;> simp [CryptoGames.FSAEAD.encBadMsg])
    (compileFsMultiAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R A
      (fun q => CryptoGames.FSAEAD.encBadMsg (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (C := ℕ × LCt) Pmsg (.inr q)) 0 hOk)

theorem compileFsMultiDFAtomic_encMsgsOk (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecDFS PrngCodecDFS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecDFS) Bool) (Pmsg : LibsignalMsgPublicPart × Plain ℓ → Bool)
    (hOk : (R.eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with
        | .inl _ => false
        | .inr ⟨s, q⟩ => decide (s = j) &&
            CryptoGames.FSAEAD.encBadMsg (SS := RatchetSenderState (BitVec 256))
              (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
              (AD := Header Pt) (C := ℕ × LCt) Pmsg (.inr q)) = true) 0) :
    CryptoGames.FSAEAD.EncMsgsOk Pmsg
      ((compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()) :=
  isQueryBoundP_congr_local (fun t => by cases t <;> simp [CryptoGames.FSAEAD.encBadMsg])
    (compileFsMultiDFAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R A
      (fun q => CryptoGames.FSAEAD.encBadMsg (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (AD := Header Pt) (C := ℕ × LCt) Pmsg (.inr q)) 0 hOk)

/-! ### Wire-Ciphertext Length Bound (`WireCtShort`) for Simulated Sessions (`s ≠ j`, `ℓ < 10 ^ 6`) -/

private def WireCtShort (w : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  w.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)

private theorem opSym_signalMsgEncode_len_le {Γ : List (Ty SigA)}
    (arg : Expr (atomicFsOps ℓ Pt C encT) Γ (ReductionDsl.AtomicSymOp.signalMsgEncode.dom ℓ Pt)) (ρ : Env Γ) :
    ((Computational.Proofs.ReductionDsl.FsAtomicOps.opSym ℓ Pt C encT .signalMsgEncode arg).eval ρ).length ≤
      32 * (2 * (ℓ / 32) + 24) := by
  rw [Computational.Proofs.ReductionDsl.FsAtomicOps.opSym_eval]
  exact List.length_take_le _ _

private theorem bytesTake_letE_len_le {Γ : List (Ty SigA)}
    (raw : Expr (atomicFsOps ℓ Pt C encT) Γ (ReductionDsl.B 32))
    (n : Expr (atomicFsOps ℓ Pt C encT) (ReductionDsl.B 32 :: Γ) .nat) (ρ : Env Γ)
    (hraw : (raw.eval ρ).length ≤ 32 * (2 * (ℓ / 32) + 24)) :
    ((Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT (.bytesTake 32)
      (.pair n (.var .zero))).eval (.cons (raw.eval ρ) ρ)).length ≤ 32 * (2 * (ℓ / 32) + 24) := by
  rw [Computational.Proofs.ReductionDsl.FsAtomicOps.opPure_eval]
  dsimp only [Expr.eval, env_get_zero, ReductionDsl.AtomicPureOp.eval]
  rw [List.length_take]; exact (Nat.min_le_right _ _).trans hraw

private theorem expr_letE_eval_slot {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O Γ a) (body : Expr O (a :: Γ) b) (ρ : Env Γ) :
    (Expr.letE e body).eval ρ = body.eval (.cons (e.eval ρ) ρ) := rfl

private theorem aeadKEncExpr_wireCtShort (ρ : Env [.prod ReductionDsl.derivedMsgKeysT (.prod slotAdT PlainT)]) :
    WireCtShort ℓ Pt ((Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr ℓ Pt C encT idOf).eval ρ) := by
  have hlet : ∀ (raw : Expr (atomicFsOps ℓ Pt C encT) _ (ReductionDsl.B 32))
      (n : Expr (atomicFsOps ℓ Pt C encT) _ .nat)
      (tag : Expr (atomicFsOps ℓ Pt C encT) _ ReductionDsl.U64)
      (salt : Expr (atomicFsOps ℓ Pt C encT) _ BV256),
      (raw.eval ρ).length ≤ 32 * (2 * (ℓ / 32) + 24) →
      WireCtShort ℓ Pt ((Expr.letE raw (.pair (.pair
        (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT (.bytesTake 32) (.pair n (.var .zero)))
        tag) salt)).eval ρ) := fun raw n _ _ hraw => by
    dsimp only [WireCtShort]; rw [expr_letE_eval_slot]
    exact bytesTake_letE_len_le ℓ Pt C encT raw n ρ hraw
  exact hlet _ _ _ _ (opSym_signalMsgEncode_len_le ℓ Pt C encT _ ρ)

private theorem aeadREncExpr_wireCtShort (ρ : Env [.prod BV256 (.prod slotAdT PlainT)]) :
    WireCtShort ℓ Pt ((Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr ℓ Pt C encT idOf).eval ρ) := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr, Expr.eval]
  rw [Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1_eval]
  exact aeadKEncExpr_wireCtShort ℓ Pt C encT idOf _

private theorem signalEncodeSerOnlyExpr_len_le (ρ : Env [.prod ReductionDsl.wireSignalHdrT (ReductionDsl.B 32)]) :
    ((Computational.Proofs.ReductionDsl.FsAtomicOps.signalEncodeSerOnlyExpr ℓ Pt C encT).eval ρ).length ≤
      32 * (2 * (ℓ / 32) + 24) := by
  have hlet : ∀ (raw : Expr (atomicFsOps ℓ Pt C encT) _ (ReductionDsl.B 32))
      (n : Expr (atomicFsOps ℓ Pt C encT) _ .nat),
      (raw.eval ρ).length ≤ 32 * (2 * (ℓ / 32) + 24) →
      ((Expr.letE raw (Computational.Proofs.ReductionDsl.FsAtomicOps.opPure ℓ Pt C encT (.bytesTake 32)
        (.pair n (.var .zero)))).eval ρ).length ≤ 32 * (2 * (ℓ / 32) + 24) := fun raw n hraw => by
    rw [expr_letE_eval_slot]; exact bytesTake_letE_len_le ℓ Pt C encT raw n ρ hraw
  exact hlet _ _ (opSym_signalMsgEncode_len_le ℓ Pt C encT _ ρ)

private theorem liftFsCoinComp_sampleIdeal_wireCtShort {Δ : List (Ty SigA)}
    (ren : ∀ ⦃u⦄, Var [slotAdT (ℓ := ℓ) (Pt := Pt)] u → Var Δ u) (ρ : Env Δ)
    {w : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hw : w ∈ support ((liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
      ((Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT
        (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)).renameM ren)).eval ρ)) :
    WireCtShort ℓ Pt w := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp, Comp.renameM, liftFsCoinComp, Comp.eval] at hw
  obtain ⟨_, _, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨_, _, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain rfl := ((mem_support_pure_iff _ _).mp hw).symm
  rw [liftFsExpr_eval, BundlesMultiFsBase.expr_renameM_eval]
  dsimp only [WireCtShort, Expr.eval]
  rw [Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1_eval]
  exact signalEncodeSerOnlyExpr_len_le ℓ Pt C encT _

private theorem substQueryComp_sampleIdeal_wireCtShort {Δ₁ Δ₂ : List (Ty SigA)} {rStTy : Ty SigA}
    (mapSamp : ∀ (s : (slotOtccaTargetIface ℓ Pt).smp.Samp) {Δ : List (Ty SigA)},
      Expr OpsF Δ ((slotOtccaTargetIface ℓ Pt).smp.sDom s) → Comp OpsF IfaceF Δ ((slotOtccaTargetIface ℓ Pt).smp.sTy s))
    (qImpl : (g : OTCCATag) → Comp OpsF IfaceF [(slotOtccaTargetIface ℓ Pt).dom g, rStTy]
      (.prod ((slotOtccaTargetIface ℓ Pt).cod g) rStTy))
    (envMap : ∀ ⦃u⦄, Var Δ₁ u → Expr OpsF Δ₂ u) (rExpr : Expr OpsF Δ₂ rStTy)
    (ren : ∀ ⦃u⦄, Var [slotAdT (ℓ := ℓ) (Pt := Pt)] u → Var Δ₁ u) (ρ : Env Δ₂)
    {p : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote × rStTy.denote}
    (hp : p ∈ support ((substQueryComp (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := IfaceF) mapSamp qImpl envMap rExpr
      (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
        ((Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp ℓ Pt C encT
          (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)).renameM ren))).eval ρ)) :
    WireCtShort ℓ Pt p.1 := by
  dsimp only [Computational.Proofs.ReductionDsl.FsAtomicOps.sampleIdealComp, Comp.renameM,
    liftFsSlotComp, substQueryComp, Comp.eval] at hp
  obtain ⟨_, _, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  obtain ⟨_, _, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm
  dsimp only [Expr.eval]; rw [substExpr_eval, liftFsExpr_eval, BundlesMultiFsBase.expr_renameM_eval]
  dsimp only [WireCtShort, Expr.eval]
  rw [Computational.Proofs.ReductionDsl.FsAtomicOps.exprWkTop1_eval]
  exact signalEncodeSerOnlyExpr_len_le ℓ Pt C encT _

private theorem slotOtccaImpl_enc_wireCtShort (nf : Bool) (qSim : ℕ)
    (ρ : Env [(slotOtccaTargetIface ℓ Pt).dom .enc, .tbl (saltSlotStAtomTy ℓ Pt)])
    {p : ((slotOtccaTargetIface ℓ Pt).cod .enc).denote × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hp : p ∈ support ((slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim .enc).eval ρ)) :
    ∀ w, p.1 = some w → WireCtShort ℓ Pt w := by
  dsimp only [slotOtccaImpl, slotSwMacroBundle, Comp.eval] at hp
  rw [pure_bind] at hp
  obtain ⟨res, hres, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
  obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm
  rw [comp_renameM_eval] at hres
  dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC,
    compilePureComp, liftNoQuerySlotComp, Comp.eval] at hres
  split_ifs at hres
  · obtain rfl := ((mem_support_pure_iff _ _).mp hres).symm
    intro _ hw; simp [liftFsExpr, compilePureExpr, Expr.eval] at hw
  · simp only [pure_bind] at hres
    obtain ⟨_, _, hres⟩ := (mem_support_bind_iff _ _ _).mp hres
    simp only [liftFsExpr, compilePureExpr, Expr.eval] at hres
    subst hres; intro w hw
    dsimp only [Expr.eval, liftFsExpr, compilePureExpr] at hw
    injection hw with hw'; subst hw'
    refine Eq.mp (congrArg (WireCtShort ℓ Pt) (liftFsExpr_eval _ _).symm) ?_
    dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.encKE, compilePureExpr,
      slotSwMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro, Expr.eval]
    exact Eq.mp (congrArg (WireCtShort ℓ Pt)
      (Expr.wkTop1_eval (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadKEncExpr ℓ Pt C encT idOf) _ _).symm)
      (aeadKEncExpr_wireCtShort ℓ Pt C encT idOf _)

private theorem realEncIdx_wireCtShort (mSlot : ℕ) {Γ : List (Ty FsSigH)}
    (ρ : Env (Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
      (.prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy :: Γ)))
    {ct : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hct : ct ∈ support ((liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
        (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot
          (fun a => Comp.sample (I := (Iface.withSamp (CryptoGames.PRG.Costed.prgIface FsSigH)
            (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
              (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp _)
            (Sum.inl (Sum.inr ())) a)
          (some fun x => Comp.sample (I := (Iface.withSamp (CryptoGames.PRG.Costed.prgIface FsSigH)
            (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
              (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).withSamp _)
            (Sum.inl (Sum.inr ())) x.fst)))).eval ρ)) :
    WireCtShort ℓ Pt ct := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody, prgZeroMacroBundle,
    compilePureComp, liftFsCoinComp, Comp.eval] at hct
  split_ifs at hct
  · try rw [pure_bind] at hct
    exact liftFsCoinComp_sampleIdeal_wireCtShort ℓ Pt C Dh encPt encT lam _ _ hct
  · try rw [pure_bind] at hct
    exact liftFsCoinComp_sampleIdeal_wireCtShort ℓ Pt C Dh encPt encT lam _ _ hct
  · split at hct
    · try rw [pure_bind] at hct
      exact liftFsCoinComp_sampleIdeal_wireCtShort ℓ Pt C Dh encPt encT lam _ _ hct
    · obtain rfl := ((mem_support_pure_iff _ _).mp hct).symm
      refine Eq.mp (congrArg (WireCtShort ℓ Pt) (liftFsExpr_eval _ _).symm) ?_
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.aeadEncE, compilePureExpr,
        prgZeroMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.hybOpMacro, Expr.eval]
      exact Eq.mp (congrArg (WireCtShort ℓ Pt)
        (Expr.wkTop1_eval (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr ℓ Pt C encT idOf) _ _).symm)
        (aeadREncExpr_wireCtShort ℓ Pt C encT idOf _)

private theorem mem_support_compRenameM_eval {S : Sig} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I : Iface S T} {Γ Δ : List (Ty S)} {t : Ty S}
    {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {c : Comp O I Γ t} {ρ : Env Δ} {x : t.denote}
    (hx : x ∈ support ((c.renameM ξ).eval ρ)) :
    x ∈ support (c.eval (BundlesMultiFsBase.envRen ξ ρ)) := by
  rwa [comp_renameM_eval] at hx

section SlotEncIdxWireShortIrred

attribute [local irreducible] slotOtccaImpl

private theorem slotEncIdx_wireCtShort (nf : Bool) (qSim mSlot : ℕ) (Γ : List (Ty FsSigH))
    {Δ : List (Ty SigA)}
    {envMap : ∀ ⦃u⦄, Var (Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureCtx
      (multiMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy
      (.prod (.prod .nat (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg)))
        CryptoGames.FSAEAD.Thm5.Costed.hsTy :: Γ)) u → Expr OpsF Δ u}
    {rExpr : Expr OpsF Δ (.tbl (saltSlotStAtomTy ℓ Pt))} {ρ : Env Δ}
    {p : ((wireSaltCtT (ℓ := ℓ) (Pt := Pt)).prod (.tbl (saltSlotStAtomTy ℓ Pt))).denote}
    (hp : p ∈ support ((substQueryComp (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := IfaceF)
      (fun s {_} e => liftBaseSamp s e)
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim) envMap rExpr
      (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
        (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
          (CryptoGames.FSAEAD.Thm5.Costed.encIdxBody (I := SlotIfaceH) (Γ := Γ)
            (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 mSlot
            (fun a => Comp.sample (I := SlotIfaceH) (Sum.inl ()) a)
            (some fun iam => .bind (Comp.query (I := SlotIfaceH) CryptoGames.OTCCA.Costed.OtccaTag.enc iam)
              (.caseOpt (.var .zero) (Comp.sample (I := SlotIfaceH) (Sum.inl ()) (.fst (exprWk1 iam)))
                (.ret (.var .zero)))))))).eval ρ)) :
    WireCtShort ℓ Pt p.1 := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.encIdxBody, compilePureComp, liftFsSlotComp,
    substQueryComp, Comp.eval] at hp
  split_ifs at hp
  · dsimp only [multiMacroBundle] at hp; rw [pure_bind] at hp
    exact substQueryComp_sampleIdeal_wireCtShort ℓ Pt C Dh encPt encT lam _ _ _ _ _ _ hp
  · dsimp only [multiMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicMacros.compWkTop1,
      Comp.renameM, callBinaryComp, liftFsSlotComp, substQueryComp, Comp.eval] at hp
    simp only [pure_bind] at hp
    obtain ⟨⟨qOpt, rSt'⟩, hqRes, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
    have hqShort := slotOtccaImpl_enc_wireCtShort ℓ Pt C Dh encPt encT idOf lam nf qSim _
      (mem_support_compRenameM_eval hqRes)
    dsimp only [substExpr, liftEnv1, liftEnvFst, liftFsExpr, compilePureExpr,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar, Expr.eval, Env.get] at hp
    cases qOpt with
    | none => exact substQueryComp_sampleIdeal_wireCtShort ℓ Pt C Dh encPt encT lam _ _ _ _ _ _ hp
    | some w => obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm; exact hqShort w rfl
  · split at hp
    · dsimp only [multiMacroBundle] at hp; rw [pure_bind] at hp
      exact substQueryComp_sampleIdeal_wireCtShort ℓ Pt C Dh encPt encT lam _ _ _ _ _ _ hp
    · obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm
      dsimp only [Expr.eval]; rw [substExpr_eval, liftFsExpr_eval]
      dsimp only [CryptoGames.FSAEAD.Thm5.Costed.aeadEncE, compilePureExpr,
        multiMacroBundle, Computational.Proofs.ReductionDsl.FsAtomicBundles.hybOpMacro, Expr.eval]
      exact Eq.mp (congrArg (WireCtShort ℓ Pt)
        (Expr.wkTop1_eval (Computational.Proofs.ReductionDsl.FsAtomicOps.aeadREncExpr ℓ Pt C encT idOf) _ _).symm)
        (aeadREncExpr_wireCtShort ℓ Pt C encT idOf _)

end SlotEncIdxWireShortIrred

section StepWireShortIrred

attribute [local irreducible]
  CryptoGames.FSAEAD.Thm5.Costed.genUpToC
  CryptoGames.FSAEAD.Thm5.Costed.encIdxBody
  slotOtccaImpl

private theorem realTrChStep_wireCtShort (jPos mSlot : ℕ) :
    (∀ ρ {p : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × (hybSessStTy ℓ Pt).denote},
      p ∈ support ((realTrStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot).eval ρ) →
      ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2) ∧
    (∀ ρ {p : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × (hybSessStTy ℓ Pt).denote},
      p ∈ support ((realChStep ℓ Pt C Dh encPt encT idOf lam jPos mSlot).eval ρ) →
      ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2) := by
  constructor <;> (
    intro ρ p hp
    dsimp only [realTrStep, realChStep, CryptoGames.FSAEAD.Thm5.Costed.transmitBody,
      CryptoGames.FSAEAD.Thm5.Costed.challengeBody, CryptoGames.FSAEAD.Thm5.Costed.callC,
      compilePureComp, liftFsCoinComp, Comp.eval] at hp
    rw [pure_bind] at hp
    split_ifs at hp
    · obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm
      intro _ hcv; simp [liftFsExpr, compilePureExpr, Expr.eval] at hcv
    · simp only [pure_bind] at hp
      obtain ⟨_, _, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
      obtain ⟨ct, hct, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
      have hctShort := realEncIdx_wireCtShort ℓ Pt C Dh encPt encT idOf lam mSlot _ hct
      obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm
      intro cv hcv
      dsimp only [liftFsExpr, compilePureExpr, Expr.eval, Env.get,
        Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar] at hcv
      injection hcv with hcv'; subst hcv'; exact hctShort)

private theorem slotTrStep_wireCtShort (nf : Bool) (qSim N : ℕ)
    (ρ : Env [.prod fig8PubAdT PlainT, slotSessStTy ℓ Pt])
    {p : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × (slotSessStTy ℓ Pt).denote}
    (hp : p ∈ support ((slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N).eval ρ)) :
    ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2 := by
  dsimp only [slotTrStep, liftSlotHybStep, CryptoGames.FSAEAD.Thm5.Costed.transmitBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, liftFsSlotComp, substQueryComp, Comp.eval] at hp
  rw [mem_support_bind_iff] at hp; obtain ⟨res, hres, hp⟩ := hp
  rw [mem_support_pure_iff] at hp; subst hp
  rw [pure_bind] at hres
  split_ifs at hres
  · rw [mem_support_pure_iff] at hres; subst hres
    intro _ hcv; simp [substExpr, liftFsExpr, compilePureExpr, Expr.eval] at hcv
  · simp only [pure_bind] at hres
    rw [mem_support_bind_iff] at hres; obtain ⟨_, _, hres⟩ := hres
    rw [mem_support_bind_iff] at hres; obtain ⟨ctP, hctP, hres⟩ := hres
    have hctShort := slotEncIdx_wireCtShort ℓ Pt C Dh encPt encT idOf lam nf qSim N
      [CryptoGames.FSAEAD.Thm5.Costed.stTy,
       .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg))
         CryptoGames.FSAEAD.Thm5.Costed.stTy,
       .prod (CryptoGames.FSAEAD.Costed.bt .ad) (CryptoGames.FSAEAD.Costed.bt .msg),
       CryptoGames.FSAEAD.Thm5.Costed.stTy] hctP
    rw [mem_support_pure_iff] at hres; subst hres
    intro cv hcv
    dsimp only [substExpr, liftEnvFst, liftFsExpr, compilePureExpr, Expr.eval, Env.get,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar] at hcv
    injection hcv with hcv'; subst hcv'; exact hctShort

private theorem slotChStep_wireCtShort (nf : Bool) (qSim N : ℕ)
    (ρ : Env [.prod fig8PubAdT (.prod PlainT PlainT), slotSessStTy ℓ Pt])
    {p : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × (slotSessStTy ℓ Pt).denote}
    (hp : p ∈ support ((slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim N).eval ρ)) :
    ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2 := by
  dsimp only [slotChStep, liftSlotHybStep, CryptoGames.FSAEAD.Thm5.Costed.challengeBody,
    CryptoGames.FSAEAD.Thm5.Costed.callC, compilePureComp, liftFsSlotComp, substQueryComp, Comp.eval] at hp
  rw [mem_support_bind_iff] at hp; obtain ⟨res, hres, hp⟩ := hp
  rw [mem_support_pure_iff] at hp; subst hp
  rw [pure_bind] at hres
  split_ifs at hres
  · rw [mem_support_pure_iff] at hres; subst hres
    intro _ hcv; simp [substExpr, liftFsExpr, compilePureExpr, Expr.eval] at hcv
  · simp only [pure_bind] at hres
    rw [mem_support_bind_iff] at hres; obtain ⟨_, _, hres⟩ := hres
    rw [mem_support_bind_iff] at hres; obtain ⟨ctP, hctP, hres⟩ := hres
    have hctShort := slotEncIdx_wireCtShort ℓ Pt C Dh encPt encT idOf lam nf qSim N
      [CryptoGames.FSAEAD.Thm5.Costed.stTy,
       .prod (.prod (CryptoGames.FSAEAD.Costed.bt .ad)
         (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)))
         CryptoGames.FSAEAD.Thm5.Costed.stTy,
       .prod (CryptoGames.FSAEAD.Costed.bt .ad)
         (.prod (CryptoGames.FSAEAD.Costed.bt .msg) (CryptoGames.FSAEAD.Costed.bt .msg)),
       CryptoGames.FSAEAD.Thm5.Costed.stTy] hctP
    rw [mem_support_pure_iff] at hres; subst hres
    intro cv hcv
    dsimp only [substExpr, liftEnvFst, liftFsExpr, compilePureExpr, Expr.eval, Env.get,
      Computational.Proofs.ReductionDsl.FsAtomicMacros.mapPureVar] at hcv
    injection hcv with hcv'; subst hcv'; exact hctShort

end StepWireShortIrred

private theorem runLazyPubSess_trCh_wireCtShort {sTy : Ty SigA}
    (mkInit : Comp OpsF IfaceF [] sTy)
    (trS : Comp OpsF IfaceF [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy))
    (chS : Comp OpsF IfaceF [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy))
    (csS : Comp OpsF IfaceF [.unit, sTy] (.prod (.opt fsSendStT) sTy))
    (crS : Comp OpsF IfaceF [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy))
    (dlS : Comp OpsF IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (ijS : Comp OpsF IfaceF [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy))
    (htr : ∀ ρ (p : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × sTy.denote),
      p ∈ support (trS.eval ρ) → ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2)
    (hch : ∀ ρ (p : Option (lctT (ℓ := ℓ) (Pt := Pt)).denote × sTy.denote),
      p ∈ support (chS.eval ρ) → ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2) :
    (∀ ρ {p : ((IfaceF).cod .tr).denote × (Ty.prod .bool (.opt sTy)).denote},
      p ∈ support ((runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS .tr).eval ρ) →
      ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2) ∧
    (∀ ρ {p : ((IfaceF).cod .ch).denote × (Ty.prod .bool (.opt sTy)).denote},
      p ∈ support ((runLazyPubSess ℓ Pt C Dh encPt encT lam mkInit trS chS csS crS dlS ijS .ch).eval ρ) →
      ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2) := by
  constructor <;> (
    intro ρ p hp
    dsimp only [runLazyPubSess, Comp.eval] at hp
    rw [pure_bind] at hp; obtain ⟨_, _, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
    rw [pure_bind] at hp; obtain ⟨res, hres, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
    rw [comp_renameM_eval] at hres; obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm
    first | exact htr _ res hres | exact hch _ res hres)

section RouterMacroShortIrred

attribute [local irreducible] runLazyPubSess

private theorem routerQueryMacro_hQuery_short (hℓ : ℓ < 10 ^ 6)
    (stage la : Bool) (j qep qR B0 : ℕ) (g : FSHdrTag) (s : ℕ)
    (payload : ((IfaceF).dom (toFsTag g)).denote) (rSt : (routerStTy ℓ Pt).denote) :
    (s = j → (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (s, payload) (.cons rSt .nil)) =
      ((IfaceF).dec (toFsTag g) payload <$>
        (liftM (OracleSpec.query (spec := unifSpec + _) ((IfaceF).enc (toFsTag g) payload)) : OracleComp _ _)) >>=
        fun v => pure (v, rSt)) ∧
    (s ≠ j → CoinOnly ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (s, payload) (.cons rSt .nil))) ∧
      ∀ p ∈ support ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
        (.cons (s, payload) (.cons rSt .nil))),
        CryptoGames.Ratchet.LibsignalInst.fsRespShort
          (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
          (.inr (fsEncQuery_qsub ℓ Pt (toFsTag g) payload))
          (fsInvDec ℓ Pt (toFsTag g) (x := payload) p.1)) := by
  have hBase := routerQueryMacro_hQuery_true ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 g s payload rSt
  refine ⟨hBase.1, fun hs => ⟨(hBase.2 hs).1, ?_⟩⟩
  cases g with
  | cs | cr | dl | ij => intro _ _; trivial
  | tr | ch =>
    intro p hp
    dsimp only [routerQueryMacro, toFsTag, Comp.eval, Expr.eval] at hp
    simp only [Env.get, hs, decide_false, Bool.false_eq_true, ↓reduceIte] at hp
    have hcvShort : ∀ cv, p.1 = some cv → WireCtShort ℓ Pt cv.2 := by
      cases stage <;> (
        simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, pure_bind] at hp
        split_ifs at hp <;> (
          obtain ⟨res, hres, hp⟩ := (mem_support_bind_iff _ _ _).mp hp
          obtain rfl := ((mem_support_pure_iff _ _).mp hp).symm
          rw [comp_renameM_eval] at hres; dsimp only [Expr.eval, Env.get]
          first
          | exact (runLazyPubSess_trCh_wireCtShort ℓ Pt C Dh encPt encT lam _ _ _ _ _ _ _
              (fun _ _ hp' => slotTrStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _ _ _ hp')
              (fun _ _ hp' => slotChStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _ _ _ hp')).1 _ hres
          | exact (runLazyPubSess_trCh_wireCtShort ℓ Pt C Dh encPt encT lam _ _ _ _ _ _ _
              (fun _ _ hp' => (realTrChStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _).1 _ hp')
              (fun _ _ hp' => (realTrChStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _).2 _ hp')).1 _ hres
          | exact (runLazyPubSess_trCh_wireCtShort ℓ Pt C Dh encPt encT lam _ _ _ _ _ _ _
              (fun _ _ hp' => slotTrStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _ _ _ hp')
              (fun _ _ hp' => slotChStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _ _ _ hp')).2 _ hres
          | exact (runLazyPubSess_trCh_wireCtShort ℓ Pt C Dh encPt encT lam _ _ _ _ _ _ _
              (fun _ _ hp' => (realTrChStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _).1 _ hp')
              (fun _ _ hp' => (realTrChStep_wireCtShort ℓ Pt C Dh encPt encT idOf lam _ _).2 _ hp')).2 _ hres))
    intro ie hie; dsimp only [fsInvDec] at hie
    obtain ⟨cv, hcv, rfl⟩ := Option.map_eq_some_iff.mp hie
    have hle : cv.2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24) := hcvShort cv hcv
    dsimp only [lctOfV, ReductionDsl.wireSaltCtOfV]; omega

end RouterMacroShortIrred

private theorem querySubsumes_guardedSafePost {κ : Type} {G : OracleSpec.{0, 0} κ} {α : Type}
    {RespOk : (t : (unifSpec + G).Domain) → (unifSpec + G).Range t → Prop}
    {Q : (unifSpec + G).Domain → Prop} {oa₁ oa₂ : OracleComp (unifSpec + G) α}
    (hsub : QuerySubsumes oa₁ oa₂) (hQu : ∀ n, ¬ Q (.inl n)) (hRu : ∀ n u, RespOk (.inl n) u)
    (h₂ : CryptoGames.GuardedSafe.GuardedSafePost RespOk Q (fun _ => True) oa₂) :
    CryptoGames.GuardedSafe.GuardedSafePost RespOk Q (fun _ => True) oa₁ := by
  induction hsub with
  | ret _ => exact .pure trivial
  | coin_l n _ _ _ ih => exact .query_bind (hQu n) fun u _ => ih u h₂
  | coin_r _ n _ u _ ih => exact ih ((guardedSafePost_inv_query_bind_local h₂).2 u (hRu n u))
  | game _ _ _ _ ih =>
    obtain ⟨hQt, hcont⟩ := guardedSafePost_inv_query_bind_local h₂
    exact .query_bind hQt fun r hr => ih r (hcont r hr)

private theorem compileFsMultiGen_guardedFSInjectShort (stage la : Bool) (j qep qR B0 : ℕ)
    {κ : Type} {G : OracleSpec.{0, 0} κ} {C₁ : GameCodec _ G} {C₂ : GameCodec SigA G}
    {dfltR : Expr OpsF [.unit, C₂.Q] C₂.R}
    (Ad : PureAuxAdapters
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))).fSort
      OpsF C₁ C₂ (.prod IdKey IdKey) .unit .unit .bool .bool .unit .unit .bool .bool)
    (hSplit : Ad.splitIn.eval (.cons () .nil) = ((), (idOf .A, idOf .B)))
    (hQ : ∀ q, Ad.adaptQ.eval (.cons (C₂.qenc q) .nil) = toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) C₁.Q (C₁.qenc q))
    (hR : ∀ q r, C₂.rdec q (Ad.adaptR.eval
      (.cons (toVal (fSortCKA ℓ Pt) (toDenCKA ℓ Pt) C₁.R r) (.cons (C₂.qenc q) .nil))) = C₁.rdec q r)
    (hAOut : ∀ b, Ad.adaptAOut.eval (.cons b .nil) = b) (hOut : ∀ b, Ad.adaptOut.eval (.cons b .nil) = b)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      G C₁ .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + G) Bool)
    (hG : CryptoVerification.E2E.Signed.SessionWireQueries.GuardedMultiInjectShort (R.eval (fun _ => A) ())) :
    CryptoGames.Ratchet.LibsignalInst.GuardedFSInjectShort
      ((if ℓ < 10 ^ 6 ∧ j ≤ (qep + 2) * B0 + B0 * B0 ∧ qR ≤ B0 then
          substQueryRed (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I₂ := IfaceF)
            (initRouterStExpr ℓ Pt C Dh encPt encT lam)
            (fun s {_} e => Comp.sample (O := OpsF) (I := IfaceF) s e)
            (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
            (compilePureAuxRed (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) Ad R)
        else { σ := .unit, init := .ret (.pair .unit .unit), handle := .ret (.pair dfltR .unit),
               finish := .ret (.bool false) }).eval (fun _ => A) ()) := by
  unfold CryptoGames.Ratchet.LibsignalInst.GuardedFSInjectShort
  split_ifs with hG_guard
  · let R_aux := compilePureAuxRed
      (fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))) Ad R
    have hMid : CryptoVerification.E2E.Signed.SessionWireQueries.GuardedMultiInjectShort (R_aux.eval (fun _ => A) ()) :=
      querySubsumes_guardedSafePost
        (compilePureAuxRed_fsMultiGen_querySubsumes ℓ Pt C Dh encPt encT idOf lam qep qR B0 Ad
          hSplit hQ hR hAOut hOut R A) (fun _ => not_false) (fun _ _ => trivial) hG
    exact (substQueryRed_routerSubsumes ℓ Pt C Dh encPt encT lam qep qR B0 j
      (fun q r => CryptoGames.Ratchet.LibsignalInst.fsRespShort
        (SS := RatchetSenderState (BitVec 256)) (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (.inr q) r)
      (initRouterStExpr ℓ Pt C Dh encPt encT lam)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
      (routerQueryMacro_hQuery_short ℓ Pt C Dh encPt encT idOf lam hG_guard.1 stage la j qep qR B0)
      R_aux (fun _ => A) ()).guardedFSInjectShort hMid
  · exact CoinOnly.guardedSafePost (fun _ => not_false)
      (dummyRed_eval_coinOnly (O := OpsF) (I := IfaceF) (Cg := C₂) (rIn := .unit) (aOut := .bool)
        (fun _ => rfl) .unit dfltR (.bool false) (fun _ => A) ())

theorem compileFsMultiAtomic_guardedFSInjectShort (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecS PrngCodecS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecS) Bool)
    (hG : CryptoVerification.E2E.Signed.SessionWireQueries.GuardedMultiInjectShort (R.eval (fun _ => A) ())) :
    CryptoGames.Ratchet.LibsignalInst.GuardedFSInjectShort
      ((compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()) := by
  unfold compileFsMultiAtomic
  exact compileFsMultiGen_guardedFSInjectShort ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0
    (C₂ := fig8SmCodec ℓ Pt) (dfltR := .inl .none) (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQ_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptR_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => rfl) (fun _ => rfl) R A hG

theorem compileFsMultiDFAtomic_guardedFSInjectShort (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (MultiAdIfaceS ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      SmSpecDFS PrngCodecDFS .unit .unit .bool .bool)
    (A : OracleComp (unifSpec + SmSpecDFS) Bool)
    (hG : CryptoVerification.E2E.Signed.SessionWireQueries.GuardedMultiInjectShort (R.eval (fun _ => A) ())) :
    CryptoGames.Ratchet.LibsignalInst.GuardedFSInjectShort
      ((compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()) := by
  unfold compileFsMultiDFAtomic
  exact compileFsMultiGen_guardedFSInjectShort ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0
    (C₂ := fig8SmCodecDF ℓ Pt) (dfltR := .inl .none) (ckaDFToFig8Adapters ℓ Pt C Dh encPt encT idOf lam)
    (fig8SplitIn_eval ℓ Pt C Dh encPt encT idOf lam)
    (fig8AdaptQDF_eval_cka ℓ Pt C Dh encPt encT lam) (fig8AdaptRDF_eval_cka ℓ Pt C Dh encPt encT lam)
    (fun _ => rfl) (fun _ => rfl) R A hG

end RouterDSL

end Computational.Proofs.SessionCostedFig8.BundlesMultiFsSlot
