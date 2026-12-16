/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import natFieldsFit/dslMaps/v1SessionRedsHaltedClamped appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fig8QueryFit/fig8DFQueryFit/fsQueryFit appear in public theorem signatures
import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedReds
import Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2
import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNEReds
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.ReductionDsl.SM.DeliverForge
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperCKA
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusFS
import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperTMinusSim
import Computational.Proofs.ReductionDsl.SM.DeliverForgeShifted
import Computational.Proofs.ReductionDsl.SM.Engine
import Computational.Proofs.ReductionDsl.SM.RedFS
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.BundlesEval
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsDFQueries
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsQueries
import Computational.Proofs.SessionCostedFig8.DFProgBucketBounds
import Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs
import Computational.Proofs.SessionCostedFig8.QuerySubsumes
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-!
# Shared Regime Functor for All 5 FS Stage-2 Reductions (`Fig8G` / `Fig8DFG → FsG`)
**Not trusted.** Polymorphic `FsFromFig8` target-query characterization across `SM.Engine` and all
4 FS `HooksC` bundles, bundled via `Stage2FsBundle` to project `.nat`-leaf width (`natFieldsFit`)
and encoded bit-length (`fsQueryFit`) preservation across `redFSAuth`, `redFSPriv`,
`redFSPrivCoin`, `B_fs`, and `B_fs_u` on `v1SessionRedsHaltedClamped`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun ckaHdrCtTy ckaOps ckaSMCodec ckaSMCodecDF ckaSig)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag fsaeadHeaderAdIface prngOps prngSMCodec prngSMCodecDF)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart)
open CryptoGames.Ratchet.LibsignalSim (Fig8C Fig8St)
open CryptoGames.SM (ite_eval letE_eval maxN_eval orE pGet pSet partyDec posEpoch posTy sendsInE
  sendsInE_eval)
open CryptoGames.SM.Construction (Header Mode bucketModeHandleDFPaperC fsFsRecvC fsFsSendC
  fsMultiDFBucketFsSendC fsMultiDFBucketModeRevealC fsMultiDFBucketPaperFsRecvC
  fsMultiDFBucketPaperModeStartRecvC fsMultiFsRecvC fsMultiFsSendC fsMultiRevealC
  fsaeadMultiHeaderAdIface hooksFSC hooksFSMultiC hooksFSMultiDFBucketPaperModeC
  initFSEStateC initFSMultiDFBucketPaperEStateC initFSMultiEStateC
  redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketModeProgGen
  redFSAuthDFPaperMultiProg redFSPrivUniCoinProg redFSPrivUniProg)
open CryptoGames.SM.Engine (ConfigEC HooksC Policy cAcceptE cAfterCorrE cAfterCorrShiftedE
  cDeleteE cEpMgmtE cGsB cGsChall cGsComp cGsCorrs cGsEpoch cGsIdx cGsInitE cGsLeaks cGsMaxAcc
  cGsMk cGsSetStP cGsSetWin cGsSt cGsTL cGsTrans cGsTy cGsWin cInTransitE cLeakE cRecCt cRecPos
  cRecTy cRecordE challEC commitEC corrEC corrECPaper corrECShiftedPaper deliverEC deliverForgeEC
  deliverForgeECB1 esAbort esG esH esMk esSetAbort esSetG esSetH esTy hdrCtEqE implEC implECDFPaper
  implECDFShiftedPaperGen implECPaper implECShiftedPaperGen injectEC injectECB1 mkPartiesE
  transmitEC vRecvC vRecvStep1C vSendC vSendStep1C vpId vpMk vpRoot vpSetVR vpSetVS vpTblTy
  vpTcur vpTcurNat vpVR vpVS vpΓ)
open CryptoVerification.E2E (Fig8AdvDF SessionMaps idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_eq v1SessionRedsHaltedRaw_eq v1SessionRedsHaltedRaw_fig8
  v1SessionRedsPaper)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open MainSecurity (BitCodec)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty fig8CtV fig8SmCodec
  fig8SmCodecDF fsaeadPubCodec handlerImpl lctV)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (fsMultiBucketAuthFsRecvC
  fsMultiBucketAuthFsSendC hooksFSMultiBucketAuthC initFSMultiBucketAuthEStateC
  redFSAuthMultiBucketProg)
open Computational.Proofs.HeadlineV1.DeliverForgePaperShiftedStage2 (
  redFSAuthDFShiftedPaperMultiGenProg)
open Computational.Proofs.ReductionDsl.MacroLift (guardRed)
open Computational.Proofs.SessionCostedFig8.Bundles (compileFsAtomic compileFsDFAtomic fig8RedsInst)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesEval (compileFsDFAtomic_querySubsumes
  fig8RedsInst_redFSPrivCoin_querySubsumes fig8RedsInst_redFSPriv_querySubsumes)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (compileFsMultiAtomic
  compileFsMultiDFAtomic)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsDFQueries (
  compileFsMultiDFAtomic_isQueryBoundP)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsQueries (
  compileFsMultiAtomic_isQueryBoundP)
open Computational.Proofs.SessionCostedFig8.DFProgBucketBounds (dummyFsDFShallowProg
  dummyFsStage2AtomicProg)
open Computational.Proofs.SessionCostedFig8.DFProgFsStage2Defs (ckaCoinBranchDFRed
  ckaCoinBranchDFRed_eval redFSAuthDFCasePaperMultiAtomicProg redFSAuthDFPaperMultiAtomicProg
  redFSAuthDFPaperMultiBucketAtomicProg redFSAuthDFShiftedDir2PaperMultiAtomicProg
  redFSAuthDFShiftedPaperMultiAtomicProg)
open Computational.Proofs.SessionCostedFig8.QuerySubsumes (QuerySubsumes)
open Computational.Proofs.SessionCostedHalt (clampDFFsRed clampFig8CostedReds
  clampSessionCostedReductionFamily_of_gt clampSessionCostedReductionFamily_of_le
  clampSessionCostedReductions)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_nat_len_le
  encode_option_none_len encode_option_some_len encode_party_len encode_prod_len
  encode_sum_inl_len encode_sum_inr_len encode_unit_len)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fig8DslMaps)
open Computational.Proofs.WordRAM.Session.LinkSlices (fig8DFQueryFit fig8QueryFit fsQueryFit
  sessQueryMaxF8 sessQueryMaxFs sessSendMaxF8 sessSendMaxFs)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (AllQueriesAndPost
  allGameQueries_bind allGameQueries_bind_support allGameQueries_coin allGameQueries_eval_of_zero
  allGameQueries_liftP allGameQueries_map allGameQueries_map_query_inr allGameQueries_mono
  allGameQueries_of_noQueryB allQueriesAndPost_bind allQueriesAndPost_bind_of_queries
  allQueriesAndPost_pure noQueryB)

namespace Computational.Proofs.WordRAM.Session.SessRestRegimeTargetQueryChar

/-! ## 1. `QuerySubsumes`, `IsQueryBoundP`, invariant-state `eval`, and `Comp` combinators -/
section GenericBridges
private theorem allGameQueries_of_querySubsumes {κ α : Type} {G : OracleSpec.{0, 0} κ}
    {P : G.Domain → Prop} {oa₁ oa₂ : OracleComp (unifSpec + G) α}
    (hsub : QuerySubsumes oa₁ oa₂) (h₂ : AllGameQueries P oa₂) : AllGameQueries P oa₁ := by
  induction hsub with
  | ret _ => trivial
  | coin_l _ _ _ _ ih => simp only [AllGameQueries, construct_query_bind]; exact fun u => ih u h₂
  | coin_r _ _ _ u _ ih => simp only [AllGameQueries, construct_query_bind] at h₂; exact ih (h₂ u)
  | game _ _ _ _ ih =>
    simp only [AllGameQueries, construct_query_bind] at h₂ ⊢; exact ⟨h₂.1, fun r => ih r (h₂.2 r)⟩
private theorem allGameQueries_iff_isQueryBoundP_zero {κ α : Type} {G : OracleSpec κ}
    (P : G.Domain → Bool) (oa : OracleComp (unifSpec + G) α) :
    AllGameQueries (fun q => P q = false) oa ↔
      oa.IsQueryBoundP (fun t => (match t with | .inl _ => false | .inr q => P q) = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind qy _ ih =>
    rcases qy with _ | _
    · simp only [AllGameQueries, construct_query_bind, isQueryBoundP_query_bind_iff,
        Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
      exact forall_congr' ih
    · simp only [AllGameQueries, construct_query_bind, isQueryBoundP_query_bind_iff,
        Nat.lt_irrefl, or_false, Bool.not_eq_true, Nat.zero_sub, ite_self]
      exact and_congr_right fun _ => forall_congr' ih
open Classical in
private noncomputable def badPredBool {α : Type} (Q : α → Prop) (x : α) : Bool := !decide (Q x)
private theorem isQueryBoundP_bool_congr {ι : Type} {spec : OracleSpec ι} {α : Type}
    {oa : OracleComp spec α} {f g : spec.Domain → Bool}
    (hfg : ∀ t, f t = g t) {n : ℕ} (h : oa.IsQueryBoundP (fun t => f t = true) n) :
    oa.IsQueryBoundP (fun t => g t = true) n := (funext hfg) ▸ h
private theorem allGameQueries_of_multi_isQueryBoundP {κ α β : Type} {G : OracleSpec κ}
    (j : ℕ) {oa : OracleComp (unifSpec + OracleSpec.sigma (fun _ : ℕ => G)) α}
    {ob : OracleComp (unifSpec + G) β} {Q : G.Domain → Prop}
    (hQ : AllGameQueries (fun sq => Q sq.2) oa)
    (hStep : ∀ (p : G.Domain → Bool),
      oa.IsQueryBoundP
        (fun t => (match t with | .inl _ => false | .inr ⟨s, q⟩ => decide (s = j) && p q) = true) 0 →
      ob.IsQueryBoundP (fun t => (match t with | .inl _ => false | .inr q => p q) = true) 0) :
    AllGameQueries Q ob := by
  have hIff : ∀ x, badPredBool Q x = false ↔ Q x := fun x => by
    unfold badPredBool; by_cases h : Q x <;> simp [h]
  have hQ' : AllGameQueries (fun sq => (decide (sq.1 = j) && badPredBool Q sq.2) = false) oa :=
    allGameQueries_mono (fun sq hsq => by rw [(hIff sq.2).mpr hsq, Bool.and_false]) hQ
  have hB' := isQueryBoundP_bool_congr
    (g := fun t => match t with | .inl _ => false | .inr ⟨s, q⟩ => decide (s = j) && badPredBool Q q)
    (by rintro (_ | ⟨_, _⟩) <;> rfl) ((allGameQueries_iff_isQueryBoundP_zero _ oa).mp hQ')
  exact allGameQueries_mono (fun q hq => (hIff q).mp hq)
    ((allGameQueries_iff_isQueryBoundP_zero (badPredBool Q) ob).mpr
      (isQueryBoundP_bool_congr (by rintro (_ | _) <;> rfl) (hStep (badPredBool Q) hB')))
private theorem allGameQueries_simulateQ_state_inv {κ₁ κ₂ σ α : Type}
    {G₁ : OracleSpec κ₁} {G₂ : OracleSpec κ₂} {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop}
    (Inv : σ → Prop) (impl : QueryImpl (unifSpec + G₁) (StateT σ (OracleComp (unifSpec + G₂))))
    (hCoin : ∀ n s, Inv s → AllQueriesAndPost P₂ (fun p => Inv p.2) ((impl (.inl n)).run s))
    (hGame : ∀ t s, Inv s → P₁ t → AllQueriesAndPost P₂ (fun p => Inv p.2) ((impl (.inr t)).run s))
    {oa : OracleComp (unifSpec + G₁) α} (hoa : AllGameQueries P₁ oa) :
    ∀ s : σ, Inv s → AllQueriesAndPost P₂ (fun p => Inv p.2) ((simulateQ impl oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => exact fun _ hs => allQueriesAndPost_pure hs
  | query_bind qy _ ih =>
    intro s hs; rw [simulateQ_query_bind, StateT.run_bind]
    rcases qy with n | t <;> simp only [AllGameQueries, construct_query_bind] at hoa
    · exact allQueriesAndPost_bind (hCoin n s hs) fun p hp => ih p.1 (hoa p.1) p.2 hp
    · exact allQueriesAndPost_bind (hGame t s hs hoa.1) fun p hp => ih p.1 (hoa.2 p.1) p.2 hp
private theorem allGameQueries_eval_of_inv {S : Sig} {O : Ops S} {κ₁ κ₂ : Type}
    {G₁ : OracleSpec.{0, 0} κ₁} {G₂ : OracleSpec.{0, 0} κ₂}
    {I : Iface S (unifSpec + G₂)} {Cd : GameCodec S G₁} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G₁ Cd rIn aIn aOut out}
    {A : aIn.denote → OracleComp (unifSpec + G₁) aOut.denote} {x : rIn.denote}
    {P₁ : G₁.Domain → Prop} {P₂ : G₂.Domain → Prop} (Inv : R.σ.denote → Prop)
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G₂) (.inl n))
    (hA : ∀ a, AllGameQueries P₁ (A a))
    (hInit : ∀ x₀, AllQueriesAndPost P₂ (fun as => Inv as.2) (R.init.eval (.cons x₀ .nil)))
    (hHandle : ∀ s t, Inv s → P₁ t →
      AllQueriesAndPost P₂ (fun rs => Inv rs.2) (R.handle.eval (.cons s (.cons (Cd.qenc t) .nil))))
    (hFinish : ∀ s b, Inv s → AllGameQueries P₂ (R.finish.eval (.cons s (.cons b .nil)))) :
    AllGameQueries P₂ (R.eval A x) := by
  unfold CostedReduction.eval; have h1 := hInit x
  refine allGameQueries_bind_support h1.1 fun ⟨a, s₀⟩ has₀ => ?_
  have hSim := allGameQueries_simulateQ_state_inv (P₁ := P₁) (P₂ := P₂) Inv R.impl
    (fun n s hs => by
      simp only [CostedReduction.impl, handlerImpl, StateT.run_lift, hfwd n]
      exact ⟨allGameQueries_bind (P := P₂) (allGameQueries_coin (P := P₂) n) fun _ => trivial,
        fun p hp => by obtain ⟨_, _, hp'⟩ := mem_support_bind_peel _ _ hp; exact (eq_of_mem_support_pure _ hp') ▸ hs⟩)
    (fun t s hs ht => by
      simp only [CostedReduction.impl, handlerImpl, StateT.run_mk]
      exact allQueriesAndPost_bind (hHandle s t hs ht) fun _ hrs => allQueriesAndPost_pure hrs)
    (hA a) s₀ (h1.2 (a, s₀) has₀)
  exact allGameQueries_bind_support hSim.1 fun ⟨bOut, s₁⟩ hbs₁ => hFinish s₁ bOut (hSim.2 (bOut, s₁) hbs₁)
section CompComb
variable {S : Sig} {O : Ops S} {κ : Type} {G : OracleSpec.{0, 0} κ}
  {I : Iface S (unifSpec + G)} {P : G.Domain → Prop} {Γ : List (Ty S)} {a b t : Ty S}
  {Q : t.denote → Prop} {ρ : Env Γ}
private theorem aq_ret (e : Expr O Γ t) (ρ' : Env Γ) : AllGameQueries P ((Comp.ret (I := I) e).eval ρ') := trivial
private theorem aq_bind {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b}
    (hc : AllGameQueries P (c.eval ρ)) (hk : ∀ v, AllGameQueries P (k.eval (.cons v ρ))) :
    AllGameQueries P ((Comp.bind c k).eval ρ) := allGameQueries_bind hc hk
private theorem aq_bind_ret {e : Expr O Γ a} {k : Comp O I (a :: Γ) b}
    (hk : AllGameQueries P (k.eval (.cons (e.eval ρ) ρ))) : AllGameQueries P ((Comp.bind (.ret e) k).eval ρ) := by
  dsimp only [Comp.eval]; rw [pure_bind]; exact hk
private theorem aq_ite {b0 : Expr O Γ .bool} {tr fl : Comp O I Γ t}
    (ht : AllGameQueries P (tr.eval ρ)) (hf : AllGameQueries P (fl.eval ρ)) :
    AllGameQueries P ((Comp.ite b0 tr fl).eval ρ) := by dsimp only [Comp.eval]; split_ifs <;> assumption
private theorem aq_caseOpt {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (hn : AllGameQueries P (n.eval ρ)) (hs : ∀ v, e.eval ρ = some v → AllGameQueries P (s.eval (.cons v ρ))) :
    AllGameQueries P ((Comp.caseOpt e n s).eval ρ) := by
  dsimp only [Comp.eval]; cases he : e.eval ρ <;> [exact hn; exact hs _ he]
private theorem aq_caseSum' {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    (hl : ∀ va, AllGameQueries P (l.eval (.cons va ρ))) (hr : ∀ vb, AllGameQueries P (r.eval (.cons vb ρ))) :
    AllGameQueries P ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]; cases e.eval ρ <;> [exact hl _; exact hr _]
private theorem aq_fmap_query {β : Type} (q0 : (unifSpec + G).Domain) (f : (unifSpec + G).Range q0 → β)
    (h : ∀ t₀, q0 = .inr t₀ → P t₀) : AllGameQueries P (f <$> query (spec := unifSpec + G) q0) := by
  rcases q0 with n | t₀
  · exact allGameQueries_map f (allGameQueries_coin n)
  · exact allGameQueries_map_query_inr t₀ f (h t₀ rfl)
private theorem aq_query {g : I.Tag} {e : Expr O Γ (I.dom g)}
    (ht : ∀ t₀, I.enc g (e.eval ρ) = .inr t₀ → P t₀) : AllGameQueries P ((Comp.query (I := I) g e).eval ρ) :=
  aq_fmap_query (I.enc g (e.eval ρ)) (I.dec g (e.eval ρ)) ht
private theorem aqp_ret {e : Expr O Γ t} (hq : Q (e.eval ρ)) :
    AllQueriesAndPost P Q ((Comp.ret (I := I) e).eval ρ) := allQueriesAndPost_pure hq
private theorem aqp_bind_ret {e : Expr O Γ a} {k : Comp O I (a :: Γ) t}
    (hk : AllQueriesAndPost P Q (k.eval (.cons (e.eval ρ) ρ))) :
    AllQueriesAndPost P Q ((Comp.bind (.ret e) k).eval ρ) := by dsimp only [Comp.eval]; rw [pure_bind]; exact hk
private theorem aqp_bind {R : a.denote → Prop} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    (hc : AllQueriesAndPost P R (c.eval ρ)) (hk : ∀ v, R v → AllQueriesAndPost P Q (k.eval (.cons v ρ))) :
    AllQueriesAndPost P Q ((Comp.bind c k).eval ρ) := allQueriesAndPost_bind hc hk
private theorem aqp_bind_q {c : Comp O I Γ a} {k : Comp O I (a :: Γ) t}
    (hc : AllGameQueries P (c.eval ρ)) (hk : ∀ v, AllQueriesAndPost P Q (k.eval (.cons v ρ))) :
    AllQueriesAndPost P Q ((Comp.bind c k).eval ρ) := allQueriesAndPost_bind_of_queries hc hk
private theorem aqp_ite' {b0 : Expr O Γ .bool} {tr fl : Comp O I Γ t}
    (ht : AllQueriesAndPost P Q (tr.eval ρ)) (hf : AllQueriesAndPost P Q (fl.eval ρ)) :
    AllQueriesAndPost P Q ((Comp.ite b0 tr fl).eval ρ) := by dsimp only [Comp.eval]; split_ifs <;> assumption
private theorem aqp_ite {b0 : Expr O Γ .bool} {tr fl : Comp O I Γ t}
    (ht : b0.eval ρ = true → AllQueriesAndPost P Q (tr.eval ρ))
    (hf : b0.eval ρ = false → AllQueriesAndPost P Q (fl.eval ρ)) :
    AllQueriesAndPost P Q ((Comp.ite b0 tr fl).eval ρ) := by
  dsimp only [Comp.eval]; cases hb : b0.eval ρ <;> [exact hf hb; exact ht hb]
private theorem aqp_caseOpt {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    (hn : e.eval ρ = none → AllQueriesAndPost P Q (n.eval ρ))
    (hs : ∀ v, e.eval ρ = some v → AllQueriesAndPost P Q (s.eval (.cons v ρ))) :
    AllQueriesAndPost P Q ((Comp.caseOpt e n s).eval ρ) := by
  dsimp only [Comp.eval]; cases he : e.eval ρ <;> [exact hn he; exact hs _ he]
private theorem aqp_caseSum_inl {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t}
    {r : Comp O I (b :: Γ) t} {va : a.denote} (he : e.eval ρ = .inl va)
    (hl : AllQueriesAndPost P Q (l.eval (.cons va ρ))) : AllQueriesAndPost P Q ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]; rw [he]; exact hl
private theorem aqp_caseSum_inr {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t}
    {r : Comp O I (b :: Γ) t} {vb : b.denote} (he : e.eval ρ = .inr vb)
    (hr : AllQueriesAndPost P Q (r.eval (.cons vb ρ))) : AllQueriesAndPost P Q ((Comp.caseSum e l r).eval ρ) := by
  dsimp only [Comp.eval]; rw [he]; exact hr
end CompComb
private def onlyTagsB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (okTag : I.Tag → Bool) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query g _ => okTag g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      onlyTagsB okTag c && onlyTagsB okTag k
  | _, _, c => noQueryB c
private theorem allGameQueries_of_onlyTagsB {S : Sig} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I : Iface S (unifSpec + G)}
    (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    (okTag : I.Tag → Bool) {P : G.Domain → Prop}
    (hOk : ∀ g x, okTag g = true → ∀ t₀, I.enc g x = .inr t₀ → P t₀)
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} (ρ : Env Γ) (hc : onlyTagsB okTag c = true) :
    AllGameQueries P (c.eval ρ) := by
  induction c with
  | ret _ => trivial
  | sample _ _ => exact allGameQueries_of_noQueryB hfwd ρ rfl
  | query g _ => exact aq_query (hOk g _ hc)
  | bind _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc; exact aq_bind (ih1 ρ h1) fun v => ih2 (.cons v ρ) h2
  | ite _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc; exact aq_ite (ih1 ρ h1) (ih2 ρ h2)
  | caseOpt _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc; exact aq_caseOpt (ih1 ρ h1) fun v _ => ih2 (.cons v ρ) h2
  | caseSum _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hc
    exact aq_caseSum' (fun a => ih1 (.cons a ρ) h1) (fun b => ih2 (.cons b ρ) h2)
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ =>
    exact allGameQueries_of_noQueryB hfwd ρ hc
end GenericBridges

/-! ## 2. Polymorphic `FsFromFig8` and `GsEpSync` across `SM.Engine` and FS `HooksC` -/
section PolymorphicEngine
private def Fig8PayloadOK {St M CCoins C : Type}
    (P_msg : M → Prop) (P_pair : M × M → Prop) (P_ct : C → Prop) :
    (CryptoGames.SM.spec St M CCoins C).Domain → Prop
  | .inl (.inl (.inl (.inl (_, m, _)))) => P_msg m
  | .inl (.inl (.inl (.inr (_, m₀, m₁, _)))) => P_pair (m₀, m₁)
  | .inl (.inl (.inr (_, c))) | .inl (.inr (_, c)) => P_ct c
  | .inr _ => True
private def Fig8DFPayloadOK {St M CCoins C : Type}
    (P_msg : M → Prop) (P_pair : M × M → Prop) (P_ct : C → Prop) :
    (CryptoGames.SM.specDF St M CCoins C).Domain → Prop
  | .inl q => Fig8PayloadOK (St := St) P_msg P_pair P_ct q
  | .inr (_, _, c') => P_ct c'
variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
local notation "S" => ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "F8Spec" =>
  CryptoGames.SM.spec (CryptoGames.SM.Construction.PartyState Γ T RSt SS RS) M CCoins (Header T × E)
local notation "DFSpec" =>
  CryptoGames.SM.specDF (CryptoGames.SM.Construction.PartyState Γ T RSt SS RS) M CCoins (Header T × E)
private def FsFromFig8 (qep_cap : ℕ) (P_msg : M → Prop) (P_pair : M × M → Prop)
    (P_ct : Header T × E → Prop) : (CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain → Prop
  | .inl (.inl (.inl (.inl (.inl (hdr, m))))) => hdr.1 ≤ qep_cap ∧ P_msg m
  | .inl (.inl (.inl (.inl (.inr (hdr, mp))))) => hdr.1 ≤ qep_cap ∧ P_pair mp
  | .inl (.inl (.inl (.inr ()))) | .inl (.inl (.inr ())) => True
  | .inl (.inr c) | .inr c => P_ct c
private theorem mem_foldr_cond_cons {α : Type} (keep : α → List α → Bool) :
    ∀ (xs : List α) {y : α}, y ∈ xs.foldr (fun x acc => if keep x acc then x :: acc else acc) [] → y ∈ xs
  | [], _, hy => by simp at hy
  | x :: xs, _, hy => by
    dsimp only [List.foldr] at hy; split_ifs at hy
    · exact (List.mem_cons.mp hy).elim (fun h => h ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem x (mem_foldr_cond_cons keep xs h))
    · exact List.mem_cons_of_mem x (mem_foldr_cond_cons keep xs hy)
private theorem sendsInE_eval_bool {S' : Sig} {O' : Ops S'} {Γ' : List (Ty S')}
    (p : Expr O' Γ' .bool) (t : Expr O' Γ' .nat) (ρ : Env Γ') :
    (sendsInE p t).eval ρ = (partyDec (p.eval ρ)).sendsIn (t.eval ρ) :=
  sendsInE_eval p t ρ (partyDec (p.eval ρ)) (by cases p.eval ρ <;> rfl)
local macro "peelL" : tactic => `(tactic| refine aqp_caseSum_inl rfl ?_)
local macro "peelR" : tactic => `(tactic| refine aqp_caseSum_inr rfl ?_)
local macro "wrap_arm" t:term : tactic =>
  `(tactic| exact aqp_bind $t fun _ hRes => aqp_ret (by simpa [Expr.eval, Expr.v0] using hRes))
private abbrev emptyOps : Ops S :=
  ⟨PEmpty, PEmpty.elim, PEmpty.elim, fun o => o.elim, PEmpty.elim, PEmpty.elim⟩
private abbrev vpIdVal {γvT svT ssvT rsvT : Ty S}
    (vp : (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote) : Bool :=
  (vpId (O' := emptyOps) Expr.v0).eval (.cons vp .nil)
private abbrev vpTcurVal {γvT svT ssvT rsvT : Ty S}
    (vp : (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote) : ℕ :=
  (vpTcurNat (O' := emptyOps) Expr.v0).eval (.cons vp .nil)
private abbrev gsStVal {γvT svT ssvT rsvT : Ty S}
    (g : (cGsTy (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)).denote) :=
  (cGsSt (O' := emptyOps) Expr.v0).eval (.cons g .nil)
private abbrev gsEpochVal {γvT svT ssvT rsvT : Ty S}
    (g : (cGsTy (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)).denote) : ℕ × ℕ :=
  (cGsEpoch (O' := emptyOps) Expr.v0).eval (.cons g .nil)
private abbrev gsTransVal {γvT svT ssvT rsvT : Ty S}
    (g : (cGsTy (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)).denote) :
    List (@cRecTy KC Γ CCoins T I KR RSt K SS RS M E).denote :=
  (cGsTrans (O' := emptyOps) Expr.v0).eval (.cons g .nil)
private abbrev recCtEpochVal (r : (@cRecTy KC Γ CCoins T I KR RSt K SS RS M E).denote) : ℕ :=
  ((cRecCt (O' := emptyOps) Expr.v0).eval (.cons r .nil)).1.1
private abbrev recPosEpochVal (r : (@cRecTy KC Γ CCoins T I KR RSt K SS RS M E).denote) : ℕ :=
  (posEpoch (cRecPos (O' := emptyOps) Expr.v0)).eval (.cons r .nil)
private def GsEpSync {γvT svT ssvT rsvT : Ty S}
    (g : (cGsTy (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)).denote) : Prop :=
  vpIdVal (gsStVal g).1 = false ∧ vpIdVal (gsStVal g).2 = true ∧
  vpTcurVal (gsStVal g).1 ≤ (gsEpochVal g).1 ∧ vpTcurVal (gsStVal g).2 ≤ (gsEpochVal g).2 ∧
  ∀ r ∈ gsTransVal g, recCtEpochVal r ≤ recPosEpochVal r
private theorem gsEpSync_pSet {γvT svT ssvT rsvT : Ty S}
    {sA sB s' : (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT).denote}
    {b : Bool} {epA epB : ℕ} {tr : List (@cRecTy KC Γ CCoins T I KR RSt K SS RS M E).denote}
    (hIdA : vpIdVal sA = false) (hIdB : vpIdVal sB = true)
    (hTcA : vpTcurVal sA ≤ epA) (hTcB : vpTcurVal sB ≤ epB)
    (hId : vpIdVal s' = b) (hTc : vpTcurVal s' ≤ if b then epB else epA)
    (hTr : ∀ r ∈ tr, recCtEpochVal r ≤ recPosEpochVal r) :
    let p' := if b = true then (sA, s') else (s', sB)
    vpIdVal p'.1 = false ∧ vpIdVal p'.2 = true ∧ vpTcurVal p'.1 ≤ epA ∧ vpTcurVal p'.2 ≤ epB ∧
      ∀ r ∈ tr, recCtEpochVal r ≤ recPosEpochVal r := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hId hTc ⊢ <;>
    exact ⟨by assumption, by assumption, by assumption, by assumption, hTr⟩
private theorem gsEpSync_of_eq {γvT svT ssvT rsvT : Ty S}
    {g₁ g₂ : (cGsTy (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT)).denote}
    (hSt : gsStVal g₁ = gsStVal g₂) (hEp : gsEpochVal g₁ = gsEpochVal g₂)
    (hTr : gsTransVal g₁ = gsTransVal g₂) (hs : GsEpSync g₁) : GsEpSync g₂ := by
  unfold GsEpSync at hs ⊢; rwa [← hSt, ← hEp, ← hTr]
section WithVPT
variable {γvT svT ssvT rsvT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)}
include KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
local notation "VPT" => @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
private theorem cGsInitE_mkPartiesE_sync {O' : Ops S} {Γ' : List (Ty S)}
    (γA γB : Expr O' Γ' γvT) (σ : Expr O' Γ' svT) (ssB : Expr O' Γ' ssvT) (rsA : Expr O' Γ' rsvT)
    (b : Expr O' Γ' .bool) (ρ : Env Γ') :
    GsEpSync ((cGsInitE (vpT := VPT) (.fst (mkPartiesE γA γB σ ssB rsA))
      (.snd (mkPartiesE γA γB σ ssB rsA)) b).eval ρ) :=
  ⟨rfl, rfl, Nat.le_refl 0, Nat.le_refl 0,
    fun _ hr => by simp [cGsInitE, cGsMk, gsTransVal, cGsTrans, Expr.eval, Expr.v0] at hr⟩
private theorem cGsSetWin_sync {O' : Ops S} {Γ' : List (Ty S)} {s : Expr O' Γ' (cGsTy VPT)}
    {w : Expr O' Γ' .bool} {ρ : Env Γ'} (hs : GsEpSync (s.eval ρ)) :
    GsEpSync ((cGsSetWin s w).eval ρ) :=
  gsEpSync_of_eq rfl rfl rfl hs
private theorem cAfterCorrE_sync {O' : Ops S} {Γ' : List (Ty S)} {L : ℕ}
    {s : Expr O' Γ' (cGsTy VPT)} {p : Expr O' Γ' .bool} {ρ : Env Γ'} (hs : GsEpSync (s.eval ρ)) :
    GsEpSync ((cAfterCorrE L s p).eval ρ) :=
  gsEpSync_of_eq
    (by simp [cAfterCorrE, cLeakE, cGsMk, cGsSt, gsStVal, Expr.eval, Expr.v0])
    (by simp [cAfterCorrE, cLeakE, cGsMk, cGsEpoch, gsEpochVal, Expr.eval, Expr.v0])
    (by simp [cAfterCorrE, cLeakE, cGsMk, cGsTrans, gsTransVal, Expr.eval, Expr.v0]) hs
private theorem cAfterCorrShiftedE_sync {O' : Ops S} {Γ' : List (Ty S)} {L l : ℕ}
    {s : Expr O' Γ' (cGsTy VPT)} {p : Expr O' Γ' .bool} {ρ : Env Γ'} (hs : GsEpSync (s.eval ρ)) :
    GsEpSync ((cAfterCorrShiftedE L l s p).eval ρ) :=
  gsEpSync_of_eq
    (by simp [cAfterCorrShiftedE, cLeakE, cGsMk, cGsSt, gsStVal, Expr.eval, Expr.v0])
    (by simp [cAfterCorrShiftedE, cLeakE, cGsMk, cGsEpoch, gsEpochVal, Expr.eval, Expr.v0])
    (by simp [cAfterCorrShiftedE, cLeakE, cGsMk, cGsTrans, gsTransVal, Expr.eval, Expr.v0]) hs
private theorem ite_eval_sync {O' : Ops S} {Γ' : List (Ty S)} {c : Expr O' Γ' .bool}
    {e₁ e₂ : Expr O' Γ' (cGsTy VPT)} {ρ : Env Γ'} (h₁ : GsEpSync (e₁.eval ρ))
    (h₂ : GsEpSync (e₂.eval ρ)) : GsEpSync ((Expr.ite c e₁ e₂).eval ρ) := by
  rw [ite_eval]; split_ifs <;> assumption
private theorem cEpMgmtE_some_sync {O' : Ops S} {Γ' : List (Ty S)} {Δ qep : ℕ}
    {s : Expr O' Γ' (cGsTy VPT)} {p bad : Expr O' Γ' .bool} {ρ : Env Γ'} {s1 : (cGsTy VPT).denote}
    (hm : (cEpMgmtE Δ qep s p bad).eval ρ = some s1) (hs : GsEpSync (s.eval ρ)) :
    let p0 := p.eval ρ; let ep1 := if p0 then s1.2.2.2.1.2 else s1.2.2.2.1.1
    let vp0 := if p0 then s1.1.2 else s1.1.1
    GsEpSync s1 ∧ ep1 ≤ qep ∧ vp0.1 = p0 ∧
      (vp0.2.2.2.2.2.2 < ep1 ∨ (vp0.2.2.2.2.2.2 = ep1 ∧ (partyDec p0).sendsIn (ep1 + 1) = false)) := by
  obtain ⟨hIdA, hIdB, hTcA, hTcB, hTr⟩ := hs
  dsimp only [vpIdVal, vpTcurVal, gsStVal, gsEpochVal, gsTransVal, recCtEpochVal, recPosEpochVal,
    vpId, vpTcurNat, cGsSt, cGsEpoch, cGsTrans, cRecCt, cRecPos, posEpoch, Expr.eval, Expr.v0,
    Env.get_cons_zero] at hIdA hIdB hTcA hTcB hTr
  unfold cEpMgmtE at hm; rw [letE_eval] at hm
  have hPairEq : (Expr.pair s (.pair p bad)).eval ρ = (s.eval ρ, p.eval ρ, bad.eval ρ) := rfl
  rw [hPairEq] at hm
  set ρ₁ := Env.cons (t := .prod (cGsTy VPT) (.prod .bool .bool)) (s.eval ρ, p.eval ρ, bad.eval ρ) ρ
  rw [ite_eval] at hm
  have hSends := sendsInE_eval_bool (O' := O') (.fst (.snd .v0))
    (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)) ρ₁
  cases hp : p.eval ρ <;>
  · set ep0 := if p.eval ρ then (s.eval ρ).2.2.2.1.2 else (s.eval ρ).2.2.2.1.1
    have hEp0 : (pGet (cGsEpoch (.fst (Expr.v0 (O := O')))) (.fst (.snd .v0))).eval ρ₁ = ep0 := by
      simp [ρ₁, ep0, pGet, cGsEpoch, hp, Expr.eval, Expr.v0]
    have hSendsP : (sendsInE (O' := O') (.fst (.snd .v0))
        (.add (pGet (cGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))).eval ρ₁ =
        (partyDec (p.eval ρ)).sendsIn (ep0 + 1) := by
      rw [hSends]; change (partyDec (p.eval ρ)).sendsIn (_ + 1) = _; rw [hEp0]
    cases hSend : (partyDec (p.eval ρ)).sendsIn (ep0 + 1) <;>
      (rw [hSendsP, hSend] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
       rw [ite_eval] at hm; simp only [Expr.eval, hEp0] at hm)
    · by_cases hLt : qep < ep0; · simp [hLt] at hm
      simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, ρ₁, Expr.v0, Option.some.injEq] at hm
      subst hm; dsimp only [ep0, Ty.denote] at hLt hSend ⊢
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hLt hSend ⊢
      refine ⟨⟨hIdA, hIdB, hTcA, hTcB, hTr⟩, Nat.not_lt.mp hLt, by assumption, ?_⟩
      first
      | (rcases Nat.lt_or_eq_of_le hTcA with hlt | heq <;> [exact Or.inl hlt; exact Or.inr ⟨heq, heq ▸ hSend⟩])
      | (rcases Nat.lt_or_eq_of_le hTcB with hlt | heq <;> [exact Or.inl hlt; exact Or.inr ⟨heq, heq ▸ hSend⟩])
    · by_cases hLt : qep < ep0 + 1; · simp [hLt] at hm
      simp only [hLt, decide_false, Bool.false_eq_true, ↓reduceIte, cLeakE, cGsMk, cGsSt, cGsB,
        cGsWin, cGsEpoch, cGsIdx, cGsTL, cGsTrans, cGsChall, cGsComp, cGsMaxAcc, cGsLeaks, cGsCorrs,
        pGet, pSet, letE_eval, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ,
        ρ₁, hp, Bool.false_eq_true, ↓reduceIte] at hm
      dsimp only [ep0] at hLt; simp only [hp, Bool.false_eq_true, ↓reduceIte] at hLt
      split_ifs at hm <;>
      · simp only [Option.some.injEq] at hm; subst hm
        dsimp only [GsEpSync, vpIdVal, vpTcurVal, gsStVal, gsEpochVal, gsTransVal, recCtEpochVal,
          recPosEpochVal, vpId, vpTcurNat, cGsSt, cGsEpoch, cGsTrans, cRecCt, cRecPos, posEpoch,
          Expr.eval, Expr.v0, Env.get_cons_zero, Ty.denote] at *
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨hIdA, hIdB, by omega, by omega, hTr⟩, Nat.not_lt.mp hLt, by assumption, Or.inl (by omega)⟩
private theorem cRecordE_sync {O' : Ops S} {Γ' : List (Ty S)} {L Δ : ℕ}
    {s : Expr O' Γ' (cGsTy VPT)} {p : Expr O' Γ' .bool} {st' : Expr O' Γ' VPT}
    {r : Expr O' Γ' cRecTy} {isChall : Expr O' Γ' .bool} {ρ : Env Γ'}
    (hs : GsEpSync (s.eval ρ)) (hId : (st'.eval ρ).1 = p.eval ρ)
    (hTc : (st'.eval ρ).2.2.2.2.2.2 ≤ if p.eval ρ then (s.eval ρ).2.2.2.1.2 else (s.eval ρ).2.2.2.1.1)
    (hRec : (r.eval ρ).2.2.1.1 ≤ (r.eval ρ).1.2.1) :
    GsEpSync ((cRecordE L Δ s p st' r isChall).eval ρ) := by
  obtain ⟨hIdA, hIdB, hTcA, hTcB, hTr⟩ := hs
  simp only [cRecordE, pSet, cGsMk, cGsSt, cGsEpoch, cGsTrans, GsEpSync, gsStVal, gsEpochVal,
    gsTransVal, Expr.eval, Expr.v0, Env.get_cons_zero] at hTc ⊢
  exact gsEpSync_pSet hIdA hIdB hTcA hTcB hId hTc
    (fun r0 hr0 => (List.mem_cons.mp hr0).elim (fun h => h ▸ hRec) (hTr r0))
private theorem cGsSetStP_sync {O' : Ops S} {Γ' : List (Ty S)} {s : Expr O' Γ' (cGsTy VPT)}
    {p : Expr O' Γ' .bool} {st' : Expr O' Γ' VPT} {ρ : Env Γ'} (hs : GsEpSync (s.eval ρ))
    (hId : (st'.eval ρ).1 = p.eval ρ)
    (hTc : (st'.eval ρ).2.2.2.2.2.2 ≤ if p.eval ρ then (s.eval ρ).2.2.2.1.2 else (s.eval ρ).2.2.2.1.1) :
    GsEpSync ((cGsSetStP s p st').eval ρ) := by
  obtain ⟨hIdA, hIdB, hTcA, hTcB, hTr⟩ := hs
  simp only [cGsSetStP, letE_eval, pSet, cGsMk, cGsSt, cGsEpoch, cGsTrans, GsEpSync, gsStVal,
    gsEpochVal, gsTransVal, Expr.eval, Expr.v0, Env.get_cons_zero] at hTc ⊢
  exact gsEpSync_pSet hIdA hIdB hTcA hTcB hId hTc hTr
private theorem cAcceptE_sync {O' : Ops S} {Γ' : List (Ty S)} (L : ℕ)
    (s : Expr O' Γ' (cGsTy VPT)) (p : Expr O' Γ' .bool) (st' : Expr O' Γ' VPT)
    (pos : Expr O' Γ' posTy) (ρ : Env Γ') (hs : GsEpSync (s.eval ρ)) (hId : (st'.eval ρ).1 = p.eval ρ)
    (hTc : (st'.eval ρ).2.2.2.2.2.2 ≤
      max (if p.eval ρ then (s.eval ρ).2.2.2.1.2 else (s.eval ρ).2.2.2.1.1) (pos.eval ρ).2.1) :
    let s1 := (cAcceptE L s p st' pos).eval ρ
    GsEpSync s1 ∧ (if p.eval ρ then s1.2.2.2.1.2 else s1.2.2.2.1.1) =
      max (if p.eval ρ then (s.eval ρ).2.2.2.1.2 else (s.eval ρ).2.2.2.1.1) (pos.eval ρ).2.1 := by
  obtain ⟨hIdA, hIdB, hTcA, hTcB, hTr⟩ := hs
  simp only [cAcceptE, cDeleteE, letE_eval, pSet, pGet, maxN_eval, posEpoch, cGsMk, cGsSt,
    cGsEpoch, cGsTrans, GsEpSync, gsStVal, gsEpochVal, gsTransVal, vpIdVal, vpTcurVal,
    vpId, vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero] at hIdA hIdB hTcA hTcB hTc ⊢
  by_cases hp : p.eval ρ = true
  · simp only [hp, ↓reduceIte] at hId hTc ⊢
    exact ⟨⟨hIdA, hId, hTcA, hTc,
      fun r0 hr0 => hTr r0 (List.mem_of_mem_take (mem_foldr_cond_cons _ _ hr0))⟩, trivial⟩
  · have hpF := Bool.eq_false_iff.mpr hp; simp only [hpF, Bool.false_eq_true, ↓reduceIte] at hId hTc ⊢
    exact ⟨⟨hId, hIdB, hTc, hTcB,
      fun r0 hr0 => hTr r0 (List.mem_of_mem_take (mem_foldr_cond_cons _ _ hr0))⟩, trivial⟩
end WithVPT
private def isCsOrCrTag : FSHdrTag → Bool | .cs | .cr => true | _ => false
section EngineWithOps
variable
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
include KC Γ CCoins T I KR RSt K SS RS M E ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
  fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "OO" =>
  ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
private theorem cInTransitE_some_epoch {γvT svT ssvT rsvT : Ty S} {Γ' : List (Ty S)} {L : ℕ}
    {s : Expr OO Γ' (cGsTy (@vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT))}
    {qParty : Expr OO Γ' .bool} {c : Expr OO Γ' hdrCtTy} {ρ : Env Γ'} {r1 : cRecTy.denote}
    (hFind : (cInTransitE (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) L s qParty c).eval ρ = some r1)
    (hs : GsEpSync (s.eval ρ)) : (c.eval ρ).1.1 ≤ r1.1.2.1 := by
  unfold cInTransitE at hFind; dsimp only [cGsTrans, Expr.eval, Expr.v0, Env.get] at hFind
  have hMem := List.mem_of_mem_take (List.mem_of_find?_eq_some hFind)
  have hPred := List.find?_some hFind
  dsimp only [hdrCtEqE, cRecCt, Expr.eval, Expr.v0, Env.get] at hPred
  have hNatEq : decide (r1.2.2.1.1 = (c.eval ρ).1.1) = true := by
    simp only [Bool.and_eq_true] at hPred; exact hPred.2.1.1
  exact (of_decide_eq_true hNatEq) ▸ hs.2.2.2.2 r1 hMem
private structure HooksQueryOK {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S}
    (qep_cap : ℕ) (P_msg : M → Prop) (P_pair : M × M → Prop) (P_ct : Header T × E → Prop)
    (Q_out : TSpec.Domain → Prop) (hk : HooksC OO I' γvT svT ssvT rsvT hsT) : Prop where
  startSend : ∀ {Γ'} h ctx p t γ σ r (ρ : Env Γ'), AllGameQueries Q_out ((hk.startSend h ctx p t γ σ r).eval ρ)
  startRecv : ∀ {Γ'} h ctx p t γ σ tn (ρ : Env Γ'), AllGameQueries Q_out ((hk.startRecv h ctx p t γ σ tn).eval ρ)
  fsSend : ∀ {Γ'} h ctx p t ssv hdr m pair (ρ : Env Γ'),
    (hdr.eval ρ).1 ≤ qep_cap → P_msg (m.eval ρ) → (∀ mp, pair.eval ρ = some mp → P_pair mp) →
    AllGameQueries Q_out ((hk.fsSend h ctx p t ssv hdr m pair).eval ρ)
  fsRecv : ∀ {Γ'} h ctx p t rsv hdr e rec_ (ρ : Env Γ'),
    P_ct (hdr.eval ρ, e.eval ρ) → AllGameQueries Q_out ((hk.fsRecv h ctx p t rsv hdr e rec_).eval ρ)
  commit : ∀ {Γ'} h ctx p old new (ρ : Env Γ'), (hk.commit h ctx p old new).eval ρ = pure (some (new.eval ρ), h.eval ρ)
  reveal : ∀ {Γ'} h ctx p vp (ρ : Env Γ'), AllGameQueries Q_out ((hk.reveal h ctx p vp).eval ρ)
private theorem modeCfgEC_challMsgE_ok {P_msg : M → Prop} (mo : Mode) {Γ'' : List (Ty S)}
    (ep : Expr OO Γ'' .nat) (b : Expr OO Γ'' .bool) (m₀ m₁ : Expr OO Γ'' (.base .msg))
    (ρ' : Env Γ'') (h0 : P_msg (m₀.eval ρ')) (h1 : P_msg (m₁.eval ρ')) :
    P_msg (((CryptoGames.SM.Engine.modeCfgEC OO mo).challMsgE ep b m₀ m₁).eval ρ') := by
  cases mo.auth <;> dsimp only [CryptoGames.SM.Engine.modeCfgEC, Expr.eval] <;>
    · cases b.eval ρ' <;> [exact h0; exact h1]
local macro "send_record_tail" vsOk:ident hHk:ident hqep:ident hEs:ident hS1:ident hEpLe:ident
    hVpId:ident hVpEp:ident vEs7:term:max "(" hMsgT:term ")" "(" hPairT:term ")" : tactic =>
  `(tactic| (
    refine aqp_bind ($vsOk $hHk (Nat.le_trans $hEpLe $hqep)
      (by simp only [pGet, letE_eval, ite_eval, cGsSt, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ]; exact $hVpId)
      (by simp only [pGet, letE_eval, ite_eval, cGsSt, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ]; exact $hVpEp)
      $hMsgT $hPairT) fun _ hSendPost =>
      aqp_caseOpt (fun _ => aqp_ret
        (by simpa [esMk, esG, Expr.eval, Expr.v0, Expr.v2, $vEs7:term, Env.get_cons_zero,
              Env.get_cons_succ] using $hEs)) fun sc hsc => ?_
    obtain ⟨hStId, hStEp, hCtEp⟩ := hSendPost sc.1 sc.2 hsc
    simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] at hStId
    refine aqp_ret ?_; dsimp only [esMk, Expr.eval]
    exact cRecordE_sync
      (by simpa [Expr.eval, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] using $hS1)
      (by simpa [Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] using hStId)
      (by simp only [Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get_cons_zero, Env.get_cons_succ]
          exact hStEp)
      (by simp only [pGet, letE_eval, ite_eval, cGsEpoch, Expr.eval, Expr.v0, Expr.v2, Expr.v3,
            Env.get_cons_zero, Env.get_cons_succ]; exact hCtEp)))
section WithHooks
variable {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
  {I' : Iface (ckaSig KC Γ CCoins T I KR RSt K SS RS M E) (unifSpec + TSpec)}
  {γvT svT ssvT rsvT hsT : Ty (ckaSig KC Γ CCoins T I KR RSt K SS RS M E)} {qep_cap : ℕ}
  {P_msg : M → Prop} {P_pair : M × M → Prop} {P_ct : Header T × E → Prop} {Q_out : TSpec.Domain → Prop}
  {hk : HooksC (ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE)
    I' γvT svT ssvT rsvT hsT}
include γvT svT ssvT rsvT
local notation "VPT" => @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
local notation "HkOK" => HooksQueryOK qep_cap P_msg P_pair P_ct Q_out hk
private theorem vSendStep1C_ok (hHk : HkOK)
    {Γ' : List (Ty S)} {h : Expr OO Γ' hsT} {ctx : Expr OO Γ' (cGsTy VPT)} {p : Expr OO Γ' .bool}
    {s : Expr OO Γ' VPT} {r : Expr OO Γ' (.opt (.base .ccoins))} {ρ : Env Γ'} {ep1 : ℕ}
    (hId : (s.eval ρ).1 = p.eval ρ)
    (hEp : (s.eval ρ).2.2.2.2.2.2 < ep1 ∨
      ((s.eval ρ).2.2.2.2.2.2 = ep1 ∧ (partyDec (p.eval ρ)).sendsIn (ep1 + 1) = false)) :
    AllQueriesAndPost Q_out (fun res => ∀ s1, res.1 = some s1 → s1.1 = p.eval ρ ∧ s1.2.2.2.2.2.2 ≤ ep1)
      ((vSendStep1C hk h ctx p s r).eval ρ) := by
  unfold vSendStep1C
  refine aqp_bind_ret (aqp_ite (fun hTrue => ?_) (fun _ => aqp_ret fun s1 hs1 => ?_))
  · rcases hEp with hlt | ⟨heq, hFalse⟩
    · refine aqp_bind_q (hHk.startSend _ _ _ _ _ _ _ _) fun _ =>
        aqp_caseOpt (fun _ => aqp_ret fun _ h => by cases h) fun _ _ => aqp_ret fun s1 hs1 => ?_
      simp only [vpMk, vpId, vpVR, vpTcurNat, Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero,
        Env.get_cons_succ, Option.some.injEq] at hs1
      subst hs1; dsimp only [Ty.denote] at hlt ⊢; exact ⟨hId, by omega⟩
    · rw [sendsInE_eval_bool] at hTrue
      simp only [vpId, vpTcurNat, Expr.eval, Expr.v0, Env.get_cons_zero] at hTrue
      rw [hId, heq, hFalse] at hTrue; cases hTrue
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq] at hs1
    subst hs1; dsimp only [Ty.denote] at hEp ⊢; rcases hEp with hlt | ⟨heq, _⟩ <;> exact ⟨hId, by omega⟩
private theorem vSendC_ok (hHk : HkOK)
    {Γ' : List (Ty S)} {h : Expr OO Γ' hsT} {ctx : Expr OO Γ' (cGsTy VPT)} {p : Expr OO Γ' .bool}
    {s : Expr OO Γ' VPT} {m : Expr OO Γ' (.base .msg)}
    {pair : Expr OO Γ' (.opt (.prod (.base .msg) (.base .msg)))}
    {r : Expr OO Γ' (.opt (.base .ccoins))} {ρ : Env Γ'} {ep1 : ℕ} (hep1 : ep1 ≤ qep_cap)
    (hId : (s.eval ρ).1 = p.eval ρ)
    (hEp : (s.eval ρ).2.2.2.2.2.2 < ep1 ∨
      ((s.eval ρ).2.2.2.2.2.2 = ep1 ∧ (partyDec (p.eval ρ)).sendsIn (ep1 + 1) = false))
    (hMsg : P_msg (m.eval ρ)) (hPair : ∀ mp, pair.eval ρ = some mp → P_pair mp) :
    AllQueriesAndPost Q_out
      (fun res => ∀ st' ct, res.1 = some (st', ct) → st'.1 = p.eval ρ ∧ st'.2.2.2.2.2.2 ≤ ep1 ∧ ct.1.1 ≤ ep1)
      ((vSendC hk h ctx p s m pair r).eval ρ) := by
  unfold vSendC
  refine aqp_bind_ret (aqp_bind (vSendStep1C_ok hHk hId hEp) fun _ hStep =>
    aqp_caseOpt (fun _ => aqp_ret fun _ _ hs => by cases hs) fun s1 hs1 => ?_)
  obtain ⟨hS1Id, hS1Ep⟩ := hStep s1 hs1
  refine aqp_caseOpt (fun _ => aqp_ret fun st' ct hs => ?_) fun _ _ =>
    aqp_bind_q (hHk.fsSend _ _ _ _ _ _ _ _ _ (Nat.le_trans hS1Ep hep1)
      (by simpa [Expr.eval, Expr.v3] using hMsg)
      (fun mp hmp => hPair mp (by simpa [Expr.eval, Expr.v3] using hmp))) fun _ =>
    aqp_caseOpt (fun _ => aqp_ret fun _ _ hs => by cases hs) fun _ _ => aqp_ret fun st' ct hs => ?_
  all_goals
    simp only [vpSetVS, letE_eval, vpMk, vpId, vpRoot, vpVR, vpΓ, vpTcur, vpTcurNat, Expr.eval,
      Expr.v0, Expr.v1, Expr.v3, Env.get_cons_zero, Env.get_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩; exact ⟨hS1Id, hS1Ep, hS1Ep⟩
private theorem vRecvStep1C_ok (hHk : HkOK)
    {Γ' : List (Ty S)} {h : Expr OO Γ' hsT} {ctx : Expr OO Γ' (cGsTy VPT)} {p : Expr OO Γ' .bool}
    {s : Expr OO Γ' VPT} {c : Expr OO Γ' hdrCtTy} {ρ : Env Γ'} :
    AllQueriesAndPost Q_out
      (fun res => ∀ s1, res.1 = some (some s1) →
        s1.1 = (s.eval ρ).1 ∧ s1.2.2.2.2.2.2 ≤ max (s.eval ρ).2.2.2.2.2.2 (c.eval ρ).1.1)
      ((vRecvStep1C hk h ctx p s c).eval ρ) := by
  unfold vRecvStep1C
  refine aqp_bind_ret (aqp_ite' ?_ (aqp_ret fun s1 hs => ?_))
  · refine aqp_caseOpt (fun _ => aqp_ret fun _ h => by cases h) fun _ _ =>
      aqp_bind_q (hHk.startRecv _ _ _ _ _ _ _ _) fun _ =>
      aqp_caseOpt (fun _ => aqp_ret fun _ h => by cases h) fun _ _ =>
      aqp_caseOpt (fun _ => aqp_ret fun _ h => by cases h) fun _ _ => aqp_ret fun s1 hs => ?_
    simp only [vpMk, vpId, vpVS, vpVR, vpTcur, Expr.eval, Expr.v0, Expr.v2, Expr.v4,
      Env.get_cons_zero, Env.get_cons_succ, Option.some.injEq] at hs
    subst hs; exact ⟨rfl, Nat.le_max_right _ _⟩
  · simp only [Expr.eval, Expr.v0, Env.get_cons_zero, Option.some.injEq] at hs
    subst hs; exact ⟨rfl, Nat.le_max_left _ _⟩
private theorem vRecvC_ok (hHk : HkOK)
    {Γ' : List (Ty S)} {h : Expr OO Γ' hsT} {ctx : Expr OO Γ' (cGsTy VPT)} {p : Expr OO Γ' .bool}
    {s : Expr OO Γ' VPT} {c : Expr OO Γ' hdrCtTy} {rec_ : Expr OO Γ' (.opt cRecTy)}
    {ρ : Env Γ'} (hCt : P_ct (c.eval ρ)) :
    AllQueriesAndPost Q_out
      (fun res => ∀ st' t' i' m', res.1 = some (some (st', t', i', m')) →
        st'.1 = (s.eval ρ).1 ∧ t' = (c.eval ρ).1.1 ∧
        st'.2.2.2.2.2.2 ≤ max (s.eval ρ).2.2.2.2.2.2 (c.eval ρ).1.1)
      ((vRecvC hk h ctx p s c rec_).eval ρ) := by
  unfold vRecvC
  refine aqp_bind_ret (aqp_ite' (aqp_ret fun _ _ _ _ h => by cases h)
    (aqp_bind (vRecvStep1C_ok hHk) fun _ hStep =>
    aqp_caseOpt (fun _ => aqp_ret fun _ _ _ _ h => by cases h) fun _ h1 =>
    aqp_caseOpt (fun _ => aqp_ret fun _ _ _ _ h => by cases h) fun s1 hs1 => ?_))
  have hS1 : s1.1 = (s.eval ρ).1 ∧ s1.2.2.2.2.2.2 ≤ max (s.eval ρ).2.2.2.2.2.2 (c.eval ρ).1.1 := by
    simpa [Expr.eval, Expr.v0] using hStep s1
      (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at h1 hs1; rw [h1, hs1])
  refine aqp_caseOpt (fun _ => aqp_ret fun _ _ _ _ h => by cases h) fun _ _ =>
    aqp_bind_q (hHk.fsRecv _ _ _ _ _ _ _ _ _ (by simpa [Expr.eval, Expr.v4] using hCt)) fun _ =>
    aqp_caseOpt (fun _ => aqp_ret fun _ _ _ _ h => by cases h) fun _ _ =>
    aqp_caseOpt (fun _ => aqp_ret fun _ _ _ _ h => by cases h) fun _ _ =>
    aqp_ret fun st' t' i' m' hs => ?_
  simp only [vpSetVR, letE_eval, vpMk, vpId, vpRoot, vpVS, vpVR, vpΓ, vpTcur, vpTcurNat,
    Expr.eval, Expr.v0, Expr.v4, Expr.v7, Env.get_cons_zero, Env.get_cons_succ,
    Option.some.injEq, Prod.mk.injEq] at hs
  rcases hs with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨hS1.1, rfl, hS1.2⟩
private theorem commitEC_ok (hHk : HkOK)
    {L : ℕ} {Γ' : List (Ty S)} {es : Expr OO Γ' (esTy VPT hsT)} {s : Expr OO Γ' (cGsTy VPT)}
    {p : Expr OO Γ' .bool} {old new : Expr OO Γ' VPT} {pos : Expr OO Γ' posTy} {ρ : Env Γ'}
    (hEs : GsEpSync (es.eval ρ).1) (hs : GsEpSync (s.eval ρ)) (hId : (new.eval ρ).1 = p.eval ρ)
    (hTc : (new.eval ρ).2.2.2.2.2.2 ≤
      max (if p.eval ρ then (s.eval ρ).2.2.2.1.2 else (s.eval ρ).2.2.2.1.1) (pos.eval ρ).2.1) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1 ∧ ∀ s_acc, res.1 = some s_acc → GsEpSync s_acc)
      ((commitEC hk L es s p old new pos).eval ρ) := by
  unfold commitEC
  refine aqp_bind_ret
    (aqp_bind (R := fun rh : Option (VPT).denote × hsT.denote => rh.1 = some (new.eval ρ))
      (by rw [hHk.commit]; exact allQueriesAndPost_pure (by simp [Expr.eval, Expr.v0])) fun _ hrh =>
      aqp_caseOpt (fun _ => aqp_ret ⟨by simpa [esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hEs,
        fun _ h => by cases h⟩) fun new' hnew' => ?_)
  have hNewEq : new' = new.eval ρ := by
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at hnew'
    rw [hrh, Option.some.injEq] at hnew'; exact hnew'.symm
  subst hNewEq; have ⟨hS1Sync, hS1Ep⟩ := cAcceptE_sync L s p new pos ρ hs hId hTc
  refine aqp_ret ⟨by simpa [esMk, esG, esH, esAbort, Expr.eval, Expr.v0, Expr.v1, Expr.v2] using hEs,
    fun s_acc hs_acc => ?_⟩
  simp only [Expr.eval, Expr.v0, Expr.v2, Option.some.injEq] at hs_acc; subst hs_acc
  refine cGsSetStP_sync (by simpa [Expr.eval, Expr.v2] using hS1Sync)
    (by simpa [Expr.eval, Expr.v0, Expr.v2] using hId) ?_
  cases hpb : p.eval ρ <;>
    simp only [hpb, Bool.false_eq_true, ↓reduceIte, Expr.eval, Env.get_cons_zero, Env.get_cons_succ]
      at hS1Ep hTc ⊢ <;> (rw [hS1Ep]; exact hTc)
local macro "party_id_goal" arg:ident rho:ident hR1:ident hEs:ident vG:term:max : tactic =>
  `(tactic| (
    simp only [Expr.eval, Expr.v0, $vG:term, Env.get_cons_zero, Env.get_cons_succ]
    by_cases hp : (($arg).eval $rho).1 = true
    · simp only [hp, ↓reduceIte] at $hR1 ⊢; exact ($hR1).trans ($hEs).2.1
    · have hpF := Bool.eq_false_iff.mpr hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte] at $hR1 ⊢; exact ($hR1).trans ($hEs).1))
local macro "party_tc_goal" arg:ident rho:ident hR3:ident hEs:ident extra:ident : tactic =>
  `(tactic| (
    have hEpA := ($hEs).2.2.1; have hEpB := ($hEs).2.2.2.1
    dsimp only [vpTcurVal, gsStVal, gsEpochVal, vpTcurNat, cGsSt, cGsEpoch, Expr.eval, Expr.v0,
      Env.get_cons_zero] at hEpA hEpB
    by_cases hp : (($arg).eval $rho).1 = true
    · simp only [hp, ↓reduceIte] at $hR3 ⊢; dsimp only [Ty.denote] at $hR3 $extra hEpB ⊢; omega
    · have hpF := Bool.eq_false_iff.mpr hp
      simp only [hpF, Bool.false_eq_true, ↓reduceIte] at $hR3 ⊢
      dsimp only [Ty.denote] at $hR3 $extra hEpA ⊢; omega))
local macro "ep_mgmt_step" defn:ident hEs:ident hS1:ident hEpLe:ident hVpId:ident hVpEp:ident : tactic =>
  `(tactic| (
    unfold $defn
    refine aqp_bind_ret (aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v0] using $hEs))
      (aqp_caseOpt (fun _ => aqp_ret (by simpa [Expr.eval, Expr.v0] using $hEs)) fun s1 hm => ?_))
    obtain ⟨$hS1, $hEpLe, $hVpId, $hVpEp⟩ := cEpMgmtE_some_sync hm (by simpa [esG, Expr.eval, Expr.v0] using $hEs)
    simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at $hEpLe $hVpId $hVpEp))
private theorem transmitEC_ok (hHk : HkOK)
    {L Δ qep : ℕ} {π : Policy} (hqep : qep ≤ qep_cap) {Γ' : List (Ty S)}
    {es : Expr OO Γ' (esTy VPT hsT)}
    {arg : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))}
    {ρ : Env Γ'} (hEs : GsEpSync (es.eval ρ).1) (hMsg : P_msg (arg.eval ρ).2.1) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1) ((transmitEC hk L Δ qep π es arg).eval ρ) := by
  ep_mgmt_step transmitEC hEs hS1 hEpLe hVpId hVpEp
  refine aqp_ite' (aqp_ret (by simpa [esSetAbort, letE_eval, esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hEs)) ?_
  send_record_tail vSendC_ok hHk hqep hEs hS1 hEpLe hVpId hVpEp Expr.v7
    (by simpa [Expr.eval, Expr.v1] using hMsg) (fun _ hno => by simp [Expr.eval] at hno)
private theorem challEC_ok (hHk : HkOK)
    {L Δ qep : ℕ} {cfg : ConfigEC OO} {π : Policy} (hqep : qep ≤ qep_cap)
    (hChallMsg : ∀ {Γ''} ep b m₀ m₁ (ρ' : Env Γ''),
      P_msg (m₀.eval ρ') → P_msg (m₁.eval ρ') → P_msg ((cfg.challMsgE ep b m₀ m₁).eval ρ'))
    {Γ' : List (Ty S)} {es : Expr OO Γ' (esTy VPT hsT)}
    {arg : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))}
    {ρ : Env Γ'} (hEs : GsEpSync (es.eval ρ).1) (hM0 : P_msg (arg.eval ρ).2.1)
    (hM1 : P_msg (arg.eval ρ).2.2.1) (hPair : P_pair ((arg.eval ρ).2.1, (arg.eval ρ).2.2.1)) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1) ((challEC hk L Δ qep cfg π es arg).eval ρ) := by
  ep_mgmt_step challEC hEs hS1 hEpLe hVpId hVpEp
  refine aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v1] using hEs))
    (aqp_ite' (aqp_ret (by simpa [esSetAbort, letE_eval, esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hEs)) ?_)
  send_record_tail vSendC_ok hHk hqep hEs hS1 hEpLe hVpId hVpEp Expr.v7
    (hChallMsg _ _ _ _ _ (by simpa [Expr.eval, Expr.v1] using hM0) (by simpa [Expr.eval, Expr.v1] using hM1))
    (fun mp hmp => by
      simp only [Expr.eval, Expr.v1, Env.get_cons_zero, Env.get_cons_succ, Option.some.injEq] at hmp
      exact hmp ▸ hPair)
private theorem challEC_disallowed_ok {L Δ qep : ℕ} {mo : Mode} {π : Policy} (hAuth : mo.auth = true)
    {Γ' : List (Ty S)} {es : Expr OO Γ' (esTy VPT hsT)}
    {arg : Expr OO Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))}
    {ρ : Env Γ'} (hEs : GsEpSync (es.eval ρ).1) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1)
      ((challEC hk L Δ qep (CryptoGames.SM.Engine.modeCfgEC OO mo) π es arg).eval ρ) := by
  unfold challEC
  refine aqp_bind_ret (aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v0] using hEs))
    (aqp_caseOpt (fun _ => aqp_ret (by simpa [Expr.eval, Expr.v0] using hEs)) fun _ _ =>
      aqp_ite (fun _ => aqp_ret (by simpa [Expr.eval, Expr.v1] using hEs)) fun hFalse => ?_))
  simp [CryptoGames.SM.Engine.modeCfgEC, orE, hAuth, Expr.eval] at hFalse
private theorem deliverEC_ok (hHk : HkOK)
    {L maxSkip : ℕ} {cfg : ConfigEC OO} {Γ' : List (Ty S)}
    {es : Expr OO Γ' (esTy VPT hsT)} {arg : Expr OO Γ' (.prod .bool hdrCtTy)} {ρ : Env Γ'}
    (hEs : GsEpSync (es.eval ρ).1) (hCt : P_ct (arg.eval ρ).2) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1) ((deliverEC hk L maxSkip cfg es arg).eval ρ) := by
  unfold deliverEC
  refine aqp_bind_ret (aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v0] using hEs))
    (aqp_caseOpt (fun _ => aqp_ret (by simpa [Expr.eval, Expr.v0] using hEs)) fun r1 hTr => ?_))
  have hCtEp : (arg.eval ρ).2.1.1 ≤ r1.1.2.1 := by
    simpa [Expr.eval, Expr.v0] using cInTransitE_some_epoch hTr (by simpa [esG, Expr.eval, Expr.v0] using hEs)
  refine aqp_bind (vRecvC_ok hHk (by simpa [Expr.eval, Expr.v1] using hCt)) fun _ hRecv =>
    aqp_caseOpt (fun _ => aqp_ret (by simpa [esMk, esG, Expr.eval, Expr.v0, Expr.v2] using hEs))
      fun _ h1 => aqp_caseOpt (fun _ => aqp_ret (by
        change GsEpSync ((Expr.ite (t := cGsTy VPT) _ _ _).eval _)
        exact ite_eval_sync (cGsSetWin_sync (by simpa [esG, Expr.eval, Expr.v3] using hEs))
          (by simpa [esG, Expr.eval, Expr.v3] using hEs))) fun rTup h2 => ?_
  obtain ⟨hR1, _, hR3⟩ := hRecv rTup.1 rTup.2.1 rTup.2.2.1 rTup.2.2.2
    (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at h1 h2; rw [h1, h2])
  simp only [pGet, letE_eval, cGsSt, esG, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero,
    Env.get_cons_succ] at hR1 hR3
  refine aqp_bind (commitEC_ok hHk
    (by simpa [esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, Expr.v2, Expr.v4] using hEs)
    (by simpa [esG, Expr.eval, Expr.v4] using hEs) (by party_id_goal arg ρ hR1 hEs Expr.v4)
    (by simp only [esG, cRecPos, Expr.eval, Expr.v0, Expr.v3, Expr.v4, Env.get_cons_zero, Env.get_cons_succ]
        party_tc_goal arg ρ hR3 hEs hCtEp))
    fun _ hCm => aqp_caseOpt (fun _ => aqp_ret (by simpa [Expr.eval, Expr.v0] using hCm.1))
      fun s_acc hs_acc => aqp_ret (by
        have hAcc := hCm.2 s_acc hs_acc; change GsEpSync ((Expr.ite (t := cGsTy VPT) _ _ _).eval _)
        exact ite_eval_sync (cGsSetWin_sync (by simpa [Expr.eval, Expr.v0] using hAcc))
          (by simpa [Expr.eval, Expr.v0] using hAcc))
local macro "solve_inject_tail" hHk:ident hEs:ident arg:ident rho:ident hR1:ident hR2:ident
    hR3:ident vG:term:max vH:term:max : tactic =>
  `(tactic| (
    refine aqp_ite'
      (aqp_ret (by simpa [esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, $vH:term, $vG:term] using $hEs))
      (aqp_ite' (aqp_bind (commitEC_ok $hHk
          (by simpa [esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, $vH:term, $vG:term] using $hEs)
          (by simpa [esG, Expr.eval, $vG:term] using $hEs) (by party_id_goal $arg $rho $hR1 $hEs $vG)
          (by simp only [esG, Expr.eval, Expr.v0, $vG:term, Env.get_cons_zero, Env.get_cons_succ]
              party_tc_goal $arg $rho $hR3 $hEs $hR2))
          fun _ hCm => aqp_caseOpt (fun _ => aqp_ret (by simpa [Expr.eval, Expr.v0] using hCm.1))
            (fun s_acc hs_acc => aqp_ret
              (by simpa [esSetG, letE_eval, esMk, Expr.eval, Expr.v0, Expr.v1] using hCm.2 s_acc hs_acc)))
        (aqp_ret (by
          change GsEpSync ((Expr.ite (t := cGsTy VPT) _ _ _).eval _)
          exact ite_eval_sync (cGsSetWin_sync (by simpa [esG, Expr.eval, $vG:term] using $hEs))
            (by simpa [esG, Expr.eval, $vG:term] using $hEs))))))
private theorem injectECGen_ok (hHk : HkOK)
    (b1 : Bool) {L Δ qep tStar : ℕ} {cfg : ConfigEC OO} {Γ' : List (Ty S)}
    {es : Expr OO Γ' (esTy VPT hsT)} {arg : Expr OO Γ' (.prod .bool hdrCtTy)} {ρ : Env Γ'}
    (hEs : GsEpSync (es.eval ρ).1) (hCt : P_ct (arg.eval ρ).2) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1)
      ((if b1 then injectECB1 hk L qep tStar cfg es arg else injectEC hk L Δ qep cfg es arg).eval ρ) := by
  cases b1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; first | unfold injectEC | unfold injectECB1) <;>
  · refine aqp_bind_ret (aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v0] using hEs))
      (aqp_bind (vRecvC_ok hHk (by simpa [Expr.eval, Expr.v0] using hCt)) fun _ hRecv =>
      aqp_caseOpt (fun _ => aqp_ret (by simpa [esMk, esG, Expr.eval, Expr.v0, Expr.v1] using hEs))
        fun _ h1 => aqp_caseOpt (fun _ => aqp_ret
          (by simpa [esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, Expr.v1, Expr.v2] using hEs))
          fun rTup h2 => ?_))
    obtain ⟨hR1, hR2, hR3⟩ := hRecv rTup.1 rTup.2.1 rTup.2.2.1 rTup.2.2.2
      (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at h1 h2; rw [h1, h2])
    simp only [pGet, letE_eval, cGsSt, esG, Expr.eval, Expr.v0, Env.get_cons_zero] at hR1 hR2 hR3
    solve_inject_tail hHk hEs arg ρ hR1 hR2 hR3 Expr.v3 Expr.v2
private theorem deliverForgeECGen_ok (hHk : HkOK)
    (b1 : Bool) {L Δ qep tStar : ℕ} {cfg : ConfigEC OO} {Γ' : List (Ty S)}
    {es : Expr OO Γ' (esTy VPT hsT)} {arg : Expr OO Γ' (.prod .bool (.prod hdrCtTy hdrCtTy))}
    {ρ : Env Γ'} (hEs : GsEpSync (es.eval ρ).1) (hCt : P_ct (arg.eval ρ).2.2) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1)
      ((if b1 then deliverForgeECB1 hk L qep tStar cfg es arg
        else deliverForgeEC hk L Δ qep cfg es arg).eval ρ) := by
  cases b1 <;> (simp only [Bool.false_eq_true, ↓reduceIte]; first | unfold deliverForgeEC | unfold deliverForgeECB1) <;>
  · refine aqp_bind_ret (aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v0] using hEs))
      (aqp_caseOpt (fun _ => aqp_ret (by simpa [Expr.eval, Expr.v0] using hEs)) fun _ _ =>
      aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v1] using hEs))
      (aqp_bind (vRecvC_ok hHk (by simpa [Expr.eval, Expr.v1] using hCt)) fun _ hRecv =>
      aqp_caseOpt (fun _ => aqp_ret (by simpa [esMk, esG, Expr.eval, Expr.v0, Expr.v2] using hEs))
        fun _ h1 => aqp_caseOpt (fun _ => aqp_ret
          (by simpa [esSetH, letE_eval, esMk, esG, Expr.eval, Expr.v0, Expr.v1, Expr.v3] using hEs))
          fun rTup h2 => ?_)))
    obtain ⟨hR1, hR2, hR3⟩ := hRecv rTup.1 rTup.2.1 rTup.2.2.1 rTup.2.2.2
      (by simp only [Expr.eval, Expr.v0, Env.get_cons_zero] at h1 h2; rw [h1, h2])
    simp only [pGet, letE_eval, cGsSt, esG, Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero,
      Env.get_cons_succ] at hR1 hR2 hR3
    solve_inject_tail hHk hEs arg ρ hR1 hR2 hR3 Expr.v4 Expr.v2
local macro "corr_arm" u:ident syncLem:ident hHk:ident hEs:ident : tactic =>
  `(tactic| (
    unfold $u
    refine aqp_bind_ret (aqp_ite' (aqp_ret (by simpa [Expr.eval, Expr.v0] using $hEs))
      (aqp_ite' (aqp_ret (by simpa [esSetAbort, esMk, esG, Expr.eval, Expr.v0] using $hEs))
      (aqp_bind_q (($hHk).reveal _ _ _ _ _) fun _ =>
      aqp_caseOpt (fun _ => aqp_ret (by simpa [esMk, esG, Expr.eval, Expr.v0, Expr.v1] using $hEs))
        fun _ _ => aqp_ret (by dsimp only [esMk, Expr.eval]; exact $syncLem (by simpa [esG, Expr.eval, Expr.v2] using $hEs)))))))
private theorem corrECGen_ok (hHk : HkOK)
    (kind : Fin 3) {L l : ℕ} {π : Policy} {Γ' : List (Ty S)} {es : Expr OO Γ' (esTy VPT hsT)}
    {p : Expr OO Γ' .bool} {ρ : Env Γ'} (hEs : GsEpSync (es.eval ρ).1) :
    AllQueriesAndPost Q_out (fun res : _ × (esTy VPT hsT).denote => GsEpSync res.2.1)
      ((match kind with
        | 0 => corrEC hk L π es p
        | 1 => corrECPaper hk L π es p
        | 2 => corrECShiftedPaper hk L l π es p).eval ρ) := by
  rcases kind with ⟨_ | _ | _ | _, hkLt⟩
  · corr_arm corrEC cAfterCorrE_sync hHk hEs
  · corr_arm corrECPaper cAfterCorrE_sync hHk hEs
  · corr_arm corrECShiftedPaper cAfterCorrShiftedE_sync hHk hEs
  · omega
private theorem implEC_ok_trueMsg (hHk : HkOK)
    (L Δ qep maxSkip : ℕ) (mo : Mode) (π : Policy) (hqep : qep ≤ qep_cap)
    (hChallDisallowed : mo.auth = true ∨ ∀ m₀ m₁, P_pair (m₀, m₁) → P_msg m₀ ∧ P_msg m₁)
    (es₀ : (esTy VPT hsT).denote) (qy : (F8Spec).Domain)
    (hEs : GsEpSync es₀.1) (hQy : Fig8PayloadOK P_msg P_pair P_ct qy) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1)
      ((implEC hk L Δ qep maxSkip (CryptoGames.SM.Engine.modeCfgEC OO mo) π
        .v0 (.var (.succ .zero))).eval
        (.cons es₀ (.cons ((ckaSMCodec KC Γ CCoins T I KR RSt K SS RS M E).qenc qy) .nil))) := by
  unfold implEC; refine aqp_bind_ret ?_
  rcases qy with (((⟨_, _, _⟩ | ⟨_, m₀, m₁, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
  · peelL; peelL; peelL; peelL
    wrap_arm (transmitEC_ok hHk hqep (by simpa [Expr.eval, Expr.v0, Expr.v4] using hEs)
      (by simpa [Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelL; peelL; peelL; peelR
    rcases hChallDisallowed with hAuth | hSplit
    · wrap_arm (challEC_disallowed_ok hAuth (by simpa [Expr.eval, Expr.v0, Expr.v4] using hEs))
    · obtain ⟨hM0, hM1⟩ := hSplit m₀ m₁ hQy
      wrap_arm (challEC_ok hHk hqep (fun _ _ _ _ _ => modeCfgEC_challMsgE_ok mo _ _ _ _ _)
        (by simpa [Expr.eval, Expr.v0, Expr.v4] using hEs)
        (by simpa [Expr.eval, Expr.v0] using hM0) (by simpa [Expr.eval, Expr.v0] using hM1)
        (by simpa [Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelL; peelL; peelR
    wrap_arm (deliverEC_ok hHk (by simpa [Expr.eval, Expr.v0, Expr.v3] using hEs)
      (by simpa [Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelL; peelR
    wrap_arm (injectECGen_ok hHk false (tStar := 0) (by simpa [Expr.eval, Expr.v0, Expr.v2] using hEs)
      (by simpa [Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelR; wrap_arm (corrECGen_ok hHk 0 (l := 0) (by simpa [Expr.eval, Expr.v0, Expr.v1] using hEs))
private theorem implECDFGen_auth_ok (hHk : HkOK)
    (shifted b1 : Bool) (L l Δ qep maxSkip tStar : ℕ) (mo : Mode) (π : Policy)
    (hqep : qep ≤ qep_cap) (hAuth : mo.auth = true) (es₀ : (esTy VPT hsT).denote)
    (qy : (DFSpec).Domain) (hEs : GsEpSync es₀.1) (hQy : Fig8DFPayloadOK P_msg P_pair P_ct qy) :
    AllQueriesAndPost Q_out (fun res => GsEpSync res.2.1)
      ((if shifted then implECDFShiftedPaperGen b1 hk L l Δ qep maxSkip tStar
          (CryptoGames.SM.Engine.modeCfgEC OO mo) π .v0 (.var (.succ .zero))
        else implECDFPaper hk L Δ qep maxSkip
          (CryptoGames.SM.Engine.modeCfgEC OO mo) π .v0 (.var (.succ .zero))).eval
        (.cons es₀ (.cons ((ckaSMCodecDF KC Γ CCoins T I KR RSt K SS RS M E).qenc qy) .nil))) := by
  let b1' := if shifted then b1 else false
  let ck : Fin 3 := if shifted then 2 else 1
  cases shifted <;>
    (simp only [Bool.false_eq_true, ↓reduceIte] at b1' ck ⊢
     (first | unfold implECDFPaper | unfold implECDFShiftedPaperGen)
     refine aqp_bind_ret ?_) <;>
  · rcases qy with qBase | ⟨_, _, _⟩
    · peelL; refine aqp_bind ?_ fun _ hRes => aqp_ret (by simpa [Expr.eval, Expr.v0] using hRes)
      first | unfold implECPaper | unfold implECShiftedPaperGen; refine aqp_bind_ret ?_
      rcases qBase with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
      · peelL; peelL; peelL; peelL
        wrap_arm (transmitEC_ok hHk hqep (by simpa [Expr.eval, Expr.v0, Expr.v1, Expr.v4] using hEs)
          (by simpa [Fig8DFPayloadOK, Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
      · peelL; peelL; peelL; peelR
        wrap_arm (challEC_disallowed_ok hAuth (by simpa [Expr.eval, Expr.v0, Expr.v1, Expr.v4] using hEs))
      · peelL; peelL; peelR
        wrap_arm (deliverEC_ok hHk (by simpa [Expr.eval, Expr.v0, Expr.v1, Expr.v3] using hEs)
          (by simpa [Fig8DFPayloadOK, Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
      · peelL; peelR
        wrap_arm (injectECGen_ok hHk b1' (Δ := Δ) (tStar := tStar)
          (by simpa [Expr.eval, Expr.v0, Expr.v1, Expr.v2] using hEs)
          (by simpa [Fig8DFPayloadOK, Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
      · peelR; wrap_arm (corrECGen_ok hHk ck (l := l) (by simpa [Expr.eval, Expr.v0, Expr.v1] using hEs))
    · peelR
      wrap_arm (deliverForgeECGen_ok hHk b1' (Δ := Δ) (tStar := tStar)
        (by simpa [Expr.eval, Expr.v0, Expr.v1] using hEs)
        (by simpa [Fig8DFPayloadOK, Expr.eval, Expr.v0] using hQy))
end WithHooks
section ConcreteHooks
variable {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}
  {P_msg : M → Prop} {P_pair : M × M → Prop} {P_ct : Header T × E → Prop}
include sampKR sampKC sampCCoins sampI sampK
local notation "OOp" =>
  prngOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "II" =>
  fsaeadHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local notation "IIM" =>
  fsaeadMultiHeaderAdIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
local macro "prngApp" f:ident args:term:max* : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) $args*)
local macro "aqNoQ" : term => `(allGameQueries_of_noQueryB (fun _ => rfl))
local macro "fsOK" qep:term:max : term => `(FsFromFig8 $qep P_msg P_pair P_ct)
local macro "fsOKM" qep:term:max : term =>
  `(fun sq : (OracleSpec.sigma fun _ : ℕ => CryptoGames.FSAEAD.spec SS RS (Header T) M E).Domain =>
    FsFromFig8 $qep P_msg P_pair P_ct sq.2)
private theorem allGameQueries_onlyCsCr_uni {qep_cap : ℕ} {Γ' : List (Ty S)} {t : Ty S}
    {c : Comp OOp II Γ' t} (ρ : Env Γ') (hc : onlyTagsB isCsOrCrTag c = true) :
    AllGameQueries (fsOK qep_cap) (c.eval ρ) :=
  allGameQueries_of_onlyTagsB (fun _ => rfl) isCsOrCrTag
    (fun g _ hg _ henc => by cases g <;> try cases hg <;> (cases henc; exact trivial)) ρ hc
private theorem allGameQueries_onlyCsCr_multi {qep_cap : ℕ} {Γ' : List (Ty S)} {t : Ty S}
    {c : Comp OOp IIM Γ' t} (ρ : Env Γ') (hc : onlyTagsB isCsOrCrTag c = true) :
    AllGameQueries (fsOKM qep_cap) (c.eval ρ) :=
  allGameQueries_of_onlyTagsB (fun _ => rfl) isCsOrCrTag
    (fun g _ hg _ henc => by cases g <;> try cases hg <;> (cases henc; exact trivial)) ρ hc
local macro "fs_send_inner" vPair:term:max hHdr:ident hMsg:ident hPair:ident : tactic =>
  `(tactic| (
    refine aq_ite (aq_ret _ _) (aq_bind (aq_caseOpt
      (aq_query fun _ h => by cases h; exact ⟨$hHdr, $hMsg⟩)
      (fun mp hmp => aq_query fun _ h => by
        cases h
        exact ⟨$hHdr, $hPair mp (by
          simpa [Expr.eval, $vPair:term, Env.get_cons_zero, Env.get_cons_succ] using hmp)⟩))
      (fun _ => aqNoQ _))))
local macro "fs_recv_inner" hCt:ident : tactic =>
  `(tactic| (
    refine aq_bind (aq_caseOpt (aq_query fun _ h => by cases h; exact $hCt)
      (fun _ _ => aq_query fun _ h => by cases h; exact $hCt)) (fun _ => aqNoQ _)))
local macro "fs_multi_send" hHdr:ident hMsg:ident hPair:ident : tactic =>
  `(tactic| (
    refine aq_bind_ret (aq_caseSum' (fun _ => aq_ret _ _)
      fun _ => aq_bind (allGameQueries_onlyCsCr_multi _ rfl) fun _ => ?_)
    fs_send_inner Expr.v2 $hHdr $hMsg $hPair))
local macro "fs_multi_recv" hCt:ident : tactic =>
  `(tactic| (
    refine aq_bind_ret (aq_caseSum' (fun _ => aqNoQ _)
      fun _ => aq_bind (allGameQueries_onlyCsCr_multi _ rfl) fun _ => aq_ite (aq_ret _ _) ?_)
    fs_recv_inner $hCt))
private theorem hooksFSC_queryOK (L B Δcka qep_cap : ℕ) (mo : Mode) (j : ℕ) :
    HooksQueryOK qep_cap P_msg P_pair P_ct (fsOK qep_cap) (prngApp hooksFSC L B Δcka mo j) where
  startSend _ _ _ _ _ _ _ ρ := aqNoQ ρ
  startRecv _ _ _ _ _ _ _ ρ := aqNoQ ρ
  fsSend _ _ _ _ _ _ _ _ _ hHdr hMsg hPair := by
    unfold hooksFSC fsFsSendC
    refine aq_bind_ret (aq_caseOpt
      (aq_caseOpt (aq_bind (allGameQueries_onlyCsCr_uni _ rfl) fun _ => ?_) (fun _ _ => aq_ret _ _))
      (fun _ _ => aq_ret _ _))
    fs_send_inner Expr.v1 hHdr hMsg hPair
  fsRecv _ _ _ _ _ _ _ _ _ hCt := by
    unfold hooksFSC fsFsRecvC
    refine aq_bind_ret (aq_caseOpt (aq_caseOpt ?_ (fun _ _ => aqNoQ _)) (fun _ _ => aqNoQ _))
    fs_recv_inner hCt
  commit _ _ _ _ _ _ := rfl
  reveal _ _ _ _ ρ := allGameQueries_onlyCsCr_uni ρ rfl
private theorem hooksFSMultiC_queryOK (L B Δcka qep_cap : ℕ) (mo : Mode) (gMain la : Bool) :
    HooksQueryOK qep_cap P_msg P_pair P_ct (fsOKM qep_cap)
      (prngApp hooksFSMultiC L B Δcka mo gMain la) where
  startSend _ _ _ _ _ _ _ ρ := aqNoQ ρ
  startRecv _ _ _ _ _ _ _ ρ := aqNoQ ρ
  fsSend _ _ _ _ _ _ _ _ _ hHdr hMsg hPair := by
    unfold hooksFSMultiC fsMultiFsSendC; cases la
    · dsimp only [Bool.false_eq_true, ↓reduceIte]; fs_multi_send hHdr hMsg hPair
    · dsimp only [↓reduceIte]; refine aq_bind_ret (aq_caseSum' (fun _ => aq_ret _ _) fun _ => ?_)
      fs_send_inner Expr.v1 hHdr hMsg hPair
  fsRecv _ _ _ _ _ _ _ _ _ hCt := by
    unfold hooksFSMultiC fsMultiFsRecvC; cases la
    · dsimp only [Bool.false_eq_true, ↓reduceIte]; fs_multi_recv hCt
    · dsimp only [↓reduceIte]
      refine aq_bind_ret (aq_caseSum' (fun _ => aqNoQ _) fun _ => aq_ite (aq_ret _ _) ?_)
      fs_recv_inner hCt
  commit _ _ _ _ _ _ := rfl
  reveal _ _ _ _ ρ := allGameQueries_onlyCsCr_multi ρ (by unfold hooksFSMultiC fsMultiRevealC; cases la <;> rfl)
private theorem hooksFSMultiBucketAuthC_queryOK (L B Δcka qep qep_cap : ℕ) (gMain : Bool)
    (tL : Option ℕ) (par la : Bool) :
    HooksQueryOK qep_cap P_msg P_pair P_ct (fsOKM qep_cap)
      (prngApp hooksFSMultiBucketAuthC L B Δcka qep gMain tL par la) where
  startSend _ _ _ _ _ _ _ ρ := aqNoQ ρ
  startRecv _ _ _ _ _ _ _ ρ := aqNoQ ρ
  fsSend _ _ _ _ _ _ _ _ _ hHdr hMsg hPair := by
    unfold hooksFSMultiBucketAuthC fsMultiBucketAuthFsSendC; fs_multi_send hHdr hMsg hPair
  fsRecv _ _ _ _ _ _ _ _ _ hCt := by
    unfold hooksFSMultiBucketAuthC fsMultiBucketAuthFsRecvC; fs_multi_recv hCt
  commit _ _ _ _ _ _ := rfl
  reveal _ _ _ _ ρ := allGameQueries_onlyCsCr_multi ρ rfl
private theorem hooksFSMultiDFBucketPaperModeC_queryOK (L B Δcka Δbucket qep qep_cap : ℕ)
    (gMain : Bool) (tL : Option ℕ) (par la : Bool) :
    HooksQueryOK qep_cap P_msg P_pair P_ct (fsOKM qep_cap)
      (prngApp hooksFSMultiDFBucketPaperModeC L B Δcka Δbucket qep gMain tL par la) where
  startSend _ _ _ _ _ _ _ ρ := allGameQueries_of_noQueryB (fun _ => rfl) ρ (by cases gMain <;> rfl)
  startRecv _ _ _ _ _ _ _ ρ := allGameQueries_of_noQueryB (fun _ => rfl) ρ
    (by unfold hooksFSMultiDFBucketPaperModeC fsMultiDFBucketPaperModeStartRecvC; cases gMain <;> rfl)
  fsSend _ _ _ _ _ _ _ _ _ hHdr hMsg hPair := by
    unfold hooksFSMultiDFBucketPaperModeC fsMultiDFBucketFsSendC; fs_multi_send hHdr hMsg hPair
  fsRecv _ _ _ _ _ _ _ _ _ hCt := by
    unfold hooksFSMultiDFBucketPaperModeC fsMultiDFBucketPaperFsRecvC; fs_multi_recv hCt
  commit _ _ _ _ _ _ := rfl
  reveal _ _ _ _ ρ := allGameQueries_onlyCsCr_multi ρ
    (by unfold hooksFSMultiDFBucketPaperModeC fsMultiDFBucketModeRevealC; cases gMain <;> rfl)
local macro "init_es_ok" defn:ident : tactic =>
  `(tactic| (
    refine aqp_bind ⟨aqNoQ _, fun es hes => ?_⟩ fun _ hes => aqp_ret hes
    unfold $defn at hes; dsimp only [Comp.eval] at hes; rw [pure_bind] at hes
    obtain ⟨_, _, hes⟩ := mem_support_bind_peel _ _ hes; obtain ⟨_, _, hes⟩ := mem_support_bind_peel _ _ hes
    obtain ⟨_, _, hes⟩ := mem_support_bind_peel _ _ hes
    have heq := eq_of_mem_support_pure _ hes; subst heq; exact cGsInitE_mkPartiesE_sync _ _ _ _ _ _ _))
local macro "bucket_transmit" vEs:term:max vEs7:term:max hHk:ident hqep:ident hEs:ident hQy:ident : tactic =>
  `(tactic| (
    refine aqp_bind_ret (aqp_ite'
      (aqp_ret (by simpa [Expr.eval, Expr.v0, $vEs:term, Env.get_cons_zero, Env.get_cons_succ] using $hEs))
      (aqp_caseOpt (fun _ => aqp_ret (by
        simpa [Expr.eval, Expr.v0, $vEs:term, Env.get_cons_zero, Env.get_cons_succ] using $hEs)) fun s1 hm => ?_))
    obtain ⟨hS1, hEpLe, hVpId, hVpEp⟩ := cEpMgmtE_some_sync hm
      (by simpa [esG, Expr.eval, Expr.v0, $vEs:term, Env.get_cons_zero, Env.get_cons_succ] using $hEs)
    simp only [Expr.eval, Expr.v0, $vEs:term, Env.get_cons_zero, Env.get_cons_succ] at hEpLe hVpId hVpEp
    send_record_tail vSendC_ok $hHk $hqep $hEs hS1 hEpLe hVpId hVpEp $vEs7
      (by simpa [Fig8DFPayloadOK, Fig8PayloadOK, Expr.eval, Expr.v0, Expr.v1,
            Env.get_cons_zero, Env.get_cons_succ] using $hQy)
      (fun _ hno => by simp [Expr.eval] at hno)))
local macro "bucket_corr" v1:term:max v2:term:max v3:term:max revQ:term:max hEs:ident : tactic =>
  `(tactic| (
    refine aqp_ite'
      (aqp_ret (by simpa [Expr.eval, Expr.v0, $v1:term, Env.get_cons_zero, Env.get_cons_succ] using $hEs))
      (aqp_bind_q $revQ fun _ => aqp_caseOpt (fun _ => aqp_ret
        (by simpa [esMk, esG, Expr.eval, Expr.v0, $v2:term, Env.get_cons_zero, Env.get_cons_succ] using $hEs))
        fun _ _ => aqp_ret (by
          dsimp only [esMk, Expr.eval]
          exact cAfterCorrE_sync (by simpa [esG, Expr.eval, Expr.v0, $v3:term, Env.get_cons_zero,
            Env.get_cons_succ] using $hEs)))))
private theorem redFSPrivUniGen_fsFromFig8 (isCoin : Bool) (L B Δcka qep qep_cap maxSkip t : ℕ)
    (hqep : qep ≤ qep_cap) (hSplit : ∀ m₀ m₁, P_pair (m₀, m₁) → P_msg m₀ ∧ P_msg m₁)
    (A : OracleComp (unifSpec + F8Spec) Bool) (hA : AllGameQueries (Fig8PayloadOK P_msg P_pair P_ct) A) :
    AllGameQueries (fsOK qep_cap)
      ((if isCoin then prngApp redFSPrivUniCoinProg L B Δcka qep maxSkip t
        else prngApp redFSPrivUniProg L B Δcka qep maxSkip t).eval (fun _ => A) ()) := by
  cases isCoin <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact allGameQueries_eval_of_inv (fun es => GsEpSync es.1) (fun _ => rfl) (fun _ => hA)
      (fun _ => by init_es_ok initFSEStateC)
      (fun es qy hEs hQy => implEC_ok_trueMsg (hooksFSC_queryOK L B Δcka qep_cap _ 0)
        L (2 + Δcka) qep maxSkip ⟨false, none, t⟩ _ hqep (Or.inr hSplit) es qy hEs hQy)
      (fun _ _ _ => aqNoQ _)
private theorem redFSAuthMultiBucketProg_fsFromFig8 (L B Δcka qep qep_cap maxSkip : ℕ)
    (gMain la : Bool) (tL : Option ℕ) (par : Bool) (hqep : qep ≤ qep_cap)
    (A : OracleComp (unifSpec + F8Spec) Bool) (hA : AllGameQueries (Fig8PayloadOK P_msg P_pair P_ct) A) :
    AllGameQueries (fsOKM qep_cap)
      ((prngApp redFSAuthMultiBucketProg L B Δcka qep maxSkip gMain la tL par).eval (fun _ => A) ()) := by
  have hHk : HooksQueryOK qep_cap P_msg P_pair P_ct (fsOKM qep_cap) _ :=
    (prngApp hooksFSMultiBucketAuthC_queryOK) L B Δcka qep qep_cap gMain tL par la
  refine allGameQueries_eval_of_inv (fun st => GsEpSync st.1.1) (fun _ => rfl) (fun _ => hA)
    (fun _ => by init_es_ok initFSMultiBucketAuthEStateC) (fun st qy hEs hQy => ?_)
    (fun _ _ _ => allGameQueries_of_noQueryB (fun _ => rfl) _
      (by unfold redFSAuthMultiBucketProg; cases la <;> rfl))
  dsimp only [redFSAuthMultiBucketProg] at st hEs ⊢; refine aqp_bind_ret ?_
  rcases qy with (((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _
  · peelL; peelL; peelL; peelL; bucket_transmit Expr.v5 Expr.v7 hHk hqep hEs hQy
  · peelL; peelL; peelL; peelR
    exact aqp_ret (by simpa [Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ] using hEs)
  · peelL; peelL; peelR
    wrap_arm (deliverEC_ok hHk
      (by simpa [Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] using hEs)
      (by simpa [Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelL; peelR
    wrap_arm (injectECGen_ok hHk false (tStar := 0)
      (by simpa [Expr.eval, Expr.v0, Expr.v2, Env.get_cons_zero, Env.get_cons_succ] using hEs)
      (by simpa [Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelR; bucket_corr Expr.v1 Expr.v2 Expr.v3 (allGameQueries_onlyCsCr_multi _ (by cases la <;> rfl)) hEs
private theorem redFSAuthDFPaperMultiProg_fsFromFig8 (L B Δcka qep qep_cap maxSkip : ℕ)
    (la : Bool) (tL : Option ℕ) (t : ℕ) (hqep : qep ≤ qep_cap)
    (A : OracleComp (unifSpec + DFSpec) Bool) (hA : AllGameQueries (Fig8DFPayloadOK P_msg P_pair P_ct) A) :
    AllGameQueries (fsOKM qep_cap)
      ((prngApp redFSAuthDFPaperMultiProg L B Δcka qep maxSkip la tL t).eval (fun _ => A) ()) :=
  allGameQueries_eval_of_inv (fun es => GsEpSync es.1) (fun _ => rfl) (fun _ => hA)
    (fun _ => by init_es_ok initFSMultiEStateC)
    (fun es qy hEs hQy => implECDFGen_auth_ok (hooksFSMultiC_queryOK L B Δcka qep_cap _ false la)
      false false L 0 (2 + Δcka) qep maxSkip 0 ⟨true, tL, t⟩ _ hqep rfl es qy hEs hQy)
    (fun _ _ _ => aqNoQ _)
private theorem redFSAuthDFShiftedPaperMultiGenProg_fsFromFig8
    (L B Δcka qep qep_cap maxSkip l tStar : ℕ) (authH la : Bool) (hqep : qep ≤ qep_cap)
    (A : OracleComp (unifSpec + DFSpec) Bool) (hA : AllGameQueries (Fig8DFPayloadOK P_msg P_pair P_ct) A) :
    AllGameQueries (fsOKM qep_cap)
      ((prngApp redFSAuthDFShiftedPaperMultiGenProg L B Δcka qep maxSkip l tStar authH la).eval
        (fun _ => A) ()) :=
  allGameQueries_eval_of_inv (fun es => GsEpSync es.1) (fun _ => rfl) (fun _ => hA)
    (fun _ => by init_es_ok initFSMultiEStateC)
    (fun es qy hEs hQy => implECDFGen_auth_ok (hooksFSMultiC_queryOK L B Δcka qep_cap _ false la)
      true (!authH) L l (2 + Δcka) qep maxSkip tStar ⟨true, some (l - 1), tStar⟩ _ hqep rfl es qy hEs hQy)
    (fun _ _ _ => aqNoQ _)
private theorem redFSAuthDFPaperMultiBucketModeProg_fsFromFig8
    (L B Δcka Δbucket qep qep_cap maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (hqep : qep ≤ qep_cap) (A : OracleComp (unifSpec + DFSpec) Bool)
    (hA : AllGameQueries (Fig8DFPayloadOK P_msg P_pair P_ct) A) :
    AllGameQueries (fsOKM qep_cap)
      ((prngApp redFSAuthDFPaperMultiBucketModeProg L B Δcka Δbucket qep maxSkip gMain la tL par).eval
        (fun _ => A) ()) := by
  have hHk : HooksQueryOK qep_cap P_msg P_pair P_ct (fsOKM qep_cap) _ :=
    (prngApp hooksFSMultiDFBucketPaperModeC_queryOK) L B Δcka Δbucket qep qep_cap gMain tL par la
  refine allGameQueries_eval_of_inv (fun st => GsEpSync st.1.1) (fun _ => rfl) (fun _ => hA)
    (fun _ => by init_es_ok initFSMultiDFBucketPaperEStateC) (fun st qy hEs hQy => ?_)
    (fun _ _ _ => allGameQueries_of_noQueryB (fun _ => rfl) _
      (by unfold redFSAuthDFPaperMultiBucketModeProg redFSAuthDFPaperMultiBucketModeProgGen; cases la <;> rfl))
  dsimp only [redFSAuthDFPaperMultiBucketModeProg, redFSAuthDFPaperMultiBucketModeProgGen,
    bucketModeHandleDFPaperC] at st hEs ⊢; refine aqp_bind_ret ?_
  rcases qy with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩
  · peelL; peelL; peelL; peelL; peelL; bucket_transmit Expr.v6 Expr.v7 hHk hqep hEs hQy
  · peelL; peelL; peelL; peelL; peelR
    exact aqp_ret (by simpa [Expr.eval, Expr.v0, Expr.v5, Env.get_cons_zero, Env.get_cons_succ] using hEs)
  · peelL; peelL; peelL; peelR
    wrap_arm (deliverEC_ok hHk
      (by simpa [Expr.eval, Expr.v0, Expr.v4, Env.get_cons_zero, Env.get_cons_succ] using hEs)
      (by simpa [Fig8DFPayloadOK, Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelL; peelL; peelR
    wrap_arm (injectECGen_ok hHk false (tStar := 0)
      (by simpa [Expr.eval, Expr.v0, Expr.v3, Env.get_cons_zero, Env.get_cons_succ] using hEs)
      (by simpa [Fig8DFPayloadOK, Fig8PayloadOK, Expr.eval, Expr.v0] using hQy))
  · peelL; peelR; bucket_corr Expr.v2 Expr.v3 Expr.v4 (hHk.reveal _ _ _ _ _) hEs
  · peelR; wrap_arm (deliverForgeECGen_ok hHk false (tStar := 0)
      (by simpa [Expr.eval, Expr.v0, Expr.v1, Env.get_cons_zero, Env.get_cons_succ] using hEs)
      (by simpa [Fig8DFPayloadOK, Expr.eval, Expr.v0] using hQy))
end ConcreteHooks
end EngineWithOps
end PolymorphicEngine

/-! ## 3. Bundled Regime Export for Concrete `v1SessionRedsHaltedClamped` Stage-2 Reductions -/

/-- Unified preservation bundle for all 5 FS Stage-2 reductions (`Fig8G`/`Fig8DFG → FsG`) on
a `SessionMaps Pt ℓ` bundle. -/
structure Stage2FsBundle {Pt : Type} {ℓ : ℕ}
    (P_f8 : (Fig8G Pt ℓ).Domain → Prop) (P_df : (Fig8DFG Pt ℓ).Domain → Prop)
    (P_fs : (FsG Pt ℓ).Domain → Prop) (M : SessionMaps Pt ℓ) : Prop where
  redFSAuth : ∀ stage la j tL t (X : Fig8Adv Pt ℓ), AllGameQueries P_f8 X → AllGameQueries P_fs (M.fig8.redFSAuth stage la j tL t X)
  redFSPriv : ∀ i (X : Fig8Adv Pt ℓ), AllGameQueries P_f8 X → AllGameQueries P_fs (M.fig8.redFSPriv i X)
  redFSPrivCoin : ∀ i (X : Fig8Adv Pt ℓ), AllGameQueries P_f8 X → AllGameQueries P_fs (M.fig8.redFSPrivCoin i X)
  B_fs : ∀ stage la j tL t (X : Fig8AdvDF Pt ℓ), AllGameQueries P_df X → AllGameQueries P_fs (M.B_fs stage la j tL t X)
  B_fs_u : ∀ stage la j tL par t (X : Fig8AdvDF Pt ℓ), AllGameQueries P_df X → AllGameQueries P_fs (M.B_fs_u stage la j tL par t X)
section ConcreteSessionStage2
@[local simp] private theorem natLeavesFit_opt_base {S : Sig} {w : ℕ} (b : S.Base) (x : Option (S.den b)) :
    Ty.NatLeavesFit w (.opt (.base b)) x := by cases x <;> trivial
private theorem fig8NatFit_imp_payloadOK {Pt : Type} {ℓ wNat : ℕ} (qy : (Fig8G Pt ℓ).Domain)
    (h : natFieldsFit wNat (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc qy) :
    Fig8PayloadOK (fun _ => True) (fun _ => True)
      (fun c : Header Pt × (ℕ × LCt) => c.1.1 < 2 ^ wNat ∧ c.2.1 < 2 ^ wNat) qy := by
  rcases qy with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) <;>
    first | trivial
          | (dsimp only [natFieldsFit, fig8SmCodec, fig8CtV, lctV, Ty.NatLeavesFit] at h; exact ⟨h.2.1.1, h.2.2.1⟩)
private theorem fig8DFNatFit_imp_payloadOK {Pt : Type} {ℓ wNat : ℕ} (qy : (Fig8DFG Pt ℓ).Domain)
    (h : natFieldsFit wNat (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc qy) :
    Fig8DFPayloadOK (fun _ => True) (fun _ => True)
      (fun c : Header Pt × (ℕ × LCt) => c.1.1 < 2 ^ wNat ∧ c.2.1 < 2 ^ wNat) qy := by
  rcases qy with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;>
    first | trivial
          | (dsimp only [natFieldsFit, fig8SmCodecDF, fig8CtV, lctV, Ty.NatLeavesFit] at h
             first | exact ⟨h.2.1.1, h.2.2.1⟩ | exact ⟨h.2.2.1.1, h.2.2.2.1⟩)
private theorem fsFromFig8_imp_natFit {Pt : Type} {ℓ qep_cap wNat : ℕ} (hCap : qep_cap < 2 ^ wNat)
    (t : (FsG Pt ℓ).Domain)
    (h : FsFromFig8 qep_cap (fun _ => True) (fun _ => True)
      (fun c : Header Pt × (ℕ × LCt) => c.1.1 < 2 ^ wNat ∧ c.2.1 < 2 ^ wNat) t) :
    natFieldsFit wNat (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc t := by
  rcases t with (((((⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;>
    (simp [FsFromFig8, natFieldsFit, lctV, Ty.NatLeavesFit] at h ⊢
     try first | exact Nat.lt_of_le_of_lt h hCap | exact h)
private theorem encode_header_len_le {Pt : Type} [BitCodec Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hdr : Header Pt) (hEp : hdr.1 < 2 ^ 32) : (BitCodec.encode hdr).length ≤ 581 := by
  obtain ⟨k, hk512, hkEq⟩ := hPtFixed; rw [encode_prod_len]; have h1 := encode_nat_len_le hdr.1
  have hlog : Nat.log 2 (hdr.1 + 1) ≤ 32 := by
    by_cases hlt : hdr.1 + 1 < 2 ^ 32
    · exact Nat.le_of_lt (Nat.log_lt_of_lt_pow (by positivity) hlt)
    · have heq : hdr.1 + 1 = 2 ^ 32 := by omega
      rw [heq, Nat.log_pow (by decide : 1 < 2)]
  rcases hdr with ⟨_, _ | p⟩
  · rw [encode_option_none_len]; omega
  · rw [encode_option_some_len, hkEq p]; omega
private abbrev MsgFit (ℓ : ℕ) (m : LibsignalMsgPublicPart × Plain ℓ) : Prop :=
  (BitCodec.encode m).length ≤ sessSendMaxF8 ℓ
private abbrev PairFit (ℓ : ℕ)
    (mp : (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ)) : Prop :=
  (BitCodec.encode mp).length ≤ sessSendMaxF8 ℓ
private abbrev CtFit (Pt : Type) [BitCodec Pt] (ℓ n : ℕ) (c : Header Pt × (ℕ × LCt)) : Prop :=
  (BitCodec.encode c).length ≤ sessQueryMaxF8 ℓ n
private theorem fig8QueryFit_imp_payloadOK {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (qy : (Fig8G Pt ℓ).Domain) (h : fig8QueryFit ℓ n qy) :
    Fig8PayloadOK (MsgFit ℓ) (PairFit ℓ) (CtFit Pt ℓ n) qy := by
  rcases qy with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) <;>
    first | trivial
          | (simp only [fig8QueryFit, Fig8PayloadOK, MsgFit, PairFit, CtFit, encode_sum_inl_len,
               encode_sum_inr_len, encode_prod_len, encode_party_len] at h ⊢; omega)
private theorem fig8DFQueryFit_imp_payloadOK {Pt : Type} [BitCodec Pt] {ℓ n : ℕ}
    (qy : (Fig8DFG Pt ℓ).Domain) (h : fig8DFQueryFit ℓ n qy) :
    Fig8DFPayloadOK (MsgFit ℓ) (PairFit ℓ) (CtFit Pt ℓ n) qy := by
  rcases qy with (((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) | _) | ⟨_, _, _⟩) <;>
    first | trivial
          | (simp only [fig8DFQueryFit, Fig8DFPayloadOK, Fig8PayloadOK, MsgFit, PairFit, CtFit,
               encode_sum_inl_len, encode_sum_inr_len, encode_prod_len, encode_party_len] at h ⊢; omega)
private theorem fsFromFig8_imp_fsQueryFit {Pt : Type} [BitCodec Pt] {ℓ qep_cap n : ℕ}
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hCap : qep_cap < 2 ^ 32)
    (t : (FsG Pt ℓ).Domain) (h : FsFromFig8 qep_cap (MsgFit ℓ) (PairFit ℓ) (CtFit Pt ℓ n) t) :
    fsQueryFit ℓ n t := by
  have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  have h20 : (2 : ℕ) ^ 20 = 1048576 := by norm_num
  have h22 : (2 : ℕ) ^ 22 = 4194304 := by norm_num
  rcases t with (((((⟨hdr, _⟩ | ⟨hdr, _⟩) | u) | u) | _) | _) <;>
    first
    | (have hHdr := encode_header_len_le hPtFixed hdr (Nat.lt_of_le_of_lt h.1 hCap); have hM := h.2
       simp only [fsQueryFit, MsgFit, PairFit, sessSendMaxFs, sessSendMaxF8, encode_sum_inl_len,
         encode_sum_inr_len, encode_prod_len] at hHdr hM ⊢; omega)
    | (cases u; simp only [fsQueryFit, sessQueryMaxFs, encode_sum_inl_len, encode_sum_inr_len, encode_unit_len]; omega)
    | (dsimp only [FsFromFig8, CtFit] at h
       simp only [fsQueryFit, sessQueryMaxFs, sessQueryMaxF8, encode_sum_inl_len, encode_sum_inr_len,
         encode_prod_len] at h ⊢; omega)
section WithSessionParams
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
local macro "cka12" f:ident : term =>
  `($f (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256) Pt Pt (BitVec 256)
    (BitVec 256) (BitVec 256) (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
local notation "MultiIface" =>
  (cka12 fsaeadMultiHeaderAdIface) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256))
local notation "MultiCodec" => cka12 prngSMCodec
local notation "MultiCodecDF" => cka12 prngSMCodecDF
private theorem ckaCoinBranchDFRed_allGameQueries (idOf : Party → IdentityKey) (B0 : ℕ)
    (Rtrue Rfalse : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) MultiIface
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      MultiCodecDF .unit .unit .bool .bool) (A : Unit → Fig8AdvDF Pt ℓ) (x : Unit)
    {P : (OracleSpec.sigma (fun _ : ℕ => FsG Pt ℓ)).Domain → Prop}
    (htrue : AllGameQueries P (Rtrue.eval A x)) (hfalse : AllGameQueries P (Rfalse.eval A x)) :
    AllGameQueries P ((ckaCoinBranchDFRed ℓ Pt C Dh encPt encT idOf lam B0 Rtrue Rfalse).eval A x) := by
  rw [ckaCoinBranchDFRed_eval]
  exact allGameQueries_bind (allGameQueries_liftP (fun _ => rfl) P ($ᵗ Bool))
    fun b => by cases b <;> [exact hfalse; exact htrue]
private theorem dummyFsStage2AtomicProg_allGameQueries (idOf : Party → IdentityKey)
    (Q : (FsG Pt ℓ).Domain → Prop) (X : Fig8AdvDF Pt ℓ) :
    AllGameQueries Q ((dummyFsStage2AtomicProg Dh encPt C ℓ encT idOf lam).eval (fun _ => X) ()) := by
  by_cases hℓ : ℓ < 10 ^ 6
  · exact allGameQueries_of_querySubsumes
      (compileFsDFAtomic_querySubsumes ℓ Pt C Dh encPt encT idOf lam hℓ 0
        (dummyFsDFShallowProg Dh encPt C ℓ encT idOf lam) X)
      (allGameQueries_eval_of_zero (fun _ => rfl) rfl (by simp [dummyFsDFShallowProg, Comp.queries]) rfl)
  · dsimp only [dummyFsStage2AtomicProg, compileFsDFAtomic, guardRed]; simp only [hℓ, ↓reduceIte]
    exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl
private theorem compileFsMultiAtomic_allGameQueries (idOf : Party → IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) MultiIface
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      MultiCodec .unit .unit .bool .bool) (A : Fig8Adv Pt ℓ) (Q : (FsG Pt ℓ).Domain → Prop)
    (hQ : AllGameQueries (fun sq => Q sq.2) (R.eval (fun _ => A) ())) :
    AllGameQueries Q
      ((compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()) :=
  allGameQueries_of_multi_isQueryBoundP j hQ fun p hp =>
    isQueryBoundP_bool_congr (by rintro (_ | _) <;> rfl)
      (compileFsMultiAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R A p 0
        (isQueryBoundP_bool_congr (by rintro (_ | ⟨_, _⟩) <;> rfl) hp))
private theorem compileFsMultiDFAtomic_allGameQueries (idOf : Party → IdentityKey)
    (stage la : Bool) (j qep qR B0 : ℕ)
    (R : CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0) MultiIface
      (CryptoGames.SM.specDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      MultiCodecDF .unit .unit .bool .bool) (A : Fig8AdvDF Pt ℓ) (Q : (FsG Pt ℓ).Domain → Prop)
    (hQ : AllGameQueries (fun sq => Q sq.2) (R.eval (fun _ => A) ())) :
    AllGameQueries Q
      ((compileFsMultiDFAtomic ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R).eval (fun _ => A) ()) :=
  allGameQueries_of_multi_isQueryBoundP j hQ fun p hp =>
    isQueryBoundP_bool_congr (by rintro (_ | _) <;> rfl)
      (compileFsMultiDFAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la j qep qR B0 R A p 0
        (isQueryBoundP_bool_congr (by rintro (_ | ⟨_, _⟩) <;> rfl) hp))
section Stage2Core
variable {P_msg : LibsignalMsgPublicPart × Plain ℓ → Prop}
  {P_pair : (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) → Prop}
  {P_ct : Header Pt × (ℕ × LCt) → Prop}
local macro "ClampedMaps" qep:term:max q:term:max : term =>
  `(dslMaps $q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam $qep $q))
local macro "Fs11" q:term:max : term => `(FsFromFig8 ($q + 11) P_msg P_pair P_ct)
local macro "aqZero" : tactic => `(tactic| exact allGameQueries_eval_of_zero (fun _ => rfl) rfl rfl rfl)
local macro "stage2_qep_split" qep:ident q:ident hqep:ident : tactic =>
  `(tactic| (
    rw [v1SessionRedsHaltedClamped_eq]
    by_cases $hqep : $qep ≤ $q + 4 <;>
      [rw [clampSessionCostedReductionFamily_of_le ℓ _ C K idA idB Dh encPt encT decT lam $hqep];
       rw [clampSessionCostedReductionFamily_of_gt ℓ _ C K idA idB Dh encPt encT decT lam (Nat.lt_of_not_ge $hqep)]]))
private theorem stage2_redFSAuth_of (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (X : Fig8Adv Pt ℓ) (hX : AllGameQueries (Fig8PayloadOK P_msg P_pair P_ct) X) :
    AllGameQueries (Fs11 q) ((ClampedMaps qep q).fig8.redFSAuth stage la j tL t X) := by
  have hRaw : ∀ qep0 ≤ q + 4, AllGameQueries (Fs11 q)
      (((fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep0 + 1) q).redFSAuth
        stage la j tL t).eval (fun _ => X) ()) := fun qep0 hqep0 =>
    compileFsMultiAtomic_allGameQueries C Dh encPt encT lam (idsOf idA idB) stage la _ (qep0 + 1) _ _ _ X _
      (redFSAuthMultiBucketProg_fsFromFig8 _ _ 1 (qep0 + 1) (q + 11) maxForwardJumps _ la tL _ (by omega) X hX)
  dsimp only [dslMaps, fig8DslMaps]; stage2_qep_split qep q hqep
  · rw [v1SessionRedsHaltedRaw_fig8]; exact hRaw qep hqep
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds]; split_ifs <;>
      [(rw [v1SessionRedsHaltedRaw_fig8]; exact hRaw (q + 4) (Nat.le_refl _)); aqZero]
private theorem stage2_redFSPriv_of (isCoin : Bool) (qep q i : ℕ)
    (hSplit : ∀ m₀ m₁, P_pair (m₀, m₁) → P_msg m₀ ∧ P_msg m₁)
    (X : Fig8Adv Pt ℓ) (hX : AllGameQueries (Fig8PayloadOK P_msg P_pair P_ct) X) :
    AllGameQueries (Fs11 q)
      (let m := (ClampedMaps qep q).fig8; if isCoin then m.redFSPrivCoin i X else m.redFSPriv i X) := by
  have hRaw : ∀ qep0 ≤ q + 4, AllGameQueries (Fs11 q)
      (let f := fig8RedsInst Dh encPt C protoSignalCodec ℓ encT (idsOf idA idB) lam (qep0 + 1) q
       (if isCoin then f.redFSPrivCoin i else f.redFSPriv i).eval (fun _ => X) ()) := fun qep0 hqep0 => by
    by_cases hℓ : ℓ < 10 ^ 6
    · cases isCoin <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        [exact allGameQueries_of_querySubsumes
           (fig8RedsInst_redFSPriv_querySubsumes Dh encPt C protoSignalCodec ℓ hℓ encT (idsOf idA idB) lam (qep0 + 1) q i X)
           (redFSPrivUniGen_fsFromFig8 false _ _ 1 (qep0 + 1) (q + 11) maxForwardJumps i (by omega) hSplit X hX);
         exact allGameQueries_of_querySubsumes
           (fig8RedsInst_redFSPrivCoin_querySubsumes Dh encPt C protoSignalCodec ℓ hℓ encT (idsOf idA idB) lam (qep0 + 1) q i X)
           (redFSPrivUniGen_fsFromFig8 true _ _ 1 (qep0 + 1) (q + 11) maxForwardJumps i (by omega) hSplit X hX)]
    · cases isCoin <;>
        (simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [fig8RedsInst, compileFsAtomic, guardRed]
         simp only [hℓ, ↓reduceIte]; aqZero)
  dsimp only [dslMaps, fig8DslMaps]; stage2_qep_split qep q hqep
  · rw [v1SessionRedsHaltedRaw_fig8]; cases isCoin <;> simpa using hRaw qep hqep
  · dsimp only [clampSessionCostedReductions, clampFig8CostedReds]
    cases isCoin <;> (simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;>
      [(rw [v1SessionRedsHaltedRaw_fig8]; simpa using hRaw (q + 4) (Nat.le_refl _)); aqZero])
private theorem stage2_B_fs_of (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (X : Fig8AdvDF Pt ℓ) (hX : AllGameQueries (Fig8DFPayloadOK P_msg P_pair P_ct) X) :
    AllGameQueries (Fs11 q) ((ClampedMaps qep q).B_fs stage la j tL t X) := by
  have hDum := dummyFsStage2AtomicProg_allGameQueries C Dh encPt encT lam (idsOf idA idB) (Fs11 q) X
  have hCase : ∀ qep0 ≤ q + 4, AllGameQueries (Fs11 q)
      ((redFSAuthDFCasePaperMultiAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la j
        (min (2 * q) (q + 2)) q (qep0 + 1) tL t).eval (fun _ => X) ()) := fun qep0 hqep0 => by
    dsimp only [redFSAuthDFCasePaperMultiAtomicProg]; split_ifs
    · dsimp only [redFSAuthDFShiftedDir2PaperMultiAtomicProg]; split_ifs <;>
        [exact compileFsMultiDFAtomic_allGameQueries C Dh encPt encT lam (idsOf idA idB) stage la j (qep0 + 1) _ _ _ X _
           (redFSAuthDFShiftedPaperMultiGenProg_fsFromFig8 _ _ 0 (qep0 + 1) (q + 11) maxForwardJumps (t - 1) t false la (by omega) X hX);
         exact hDum]
    · dsimp only [redFSAuthDFShiftedPaperMultiAtomicProg]; split_ifs <;>
        [exact compileFsMultiDFAtomic_allGameQueries C Dh encPt encT lam (idsOf idA idB) stage la j (qep0 + 1) _ _ _ X _
           (redFSAuthDFShiftedPaperMultiGenProg_fsFromFig8 _ _ 1 (qep0 + 1) (q + 11) maxForwardJumps (t - 2) t true la (by omega) X hX);
         exact hDum]
    · dsimp only [redFSAuthDFPaperMultiAtomicProg]; split_ifs <;>
        [exact compileFsMultiDFAtomic_allGameQueries C Dh encPt encT lam (idsOf idA idB) stage la j (qep0 + 1) _ _ _ X _
           (redFSAuthDFPaperMultiProg_fsFromFig8 _ _ 1 (qep0 + 1) (q + 11) maxForwardJumps la tL t (by omega) X hX);
         exact hDum]
  dsimp only [dslMaps]; stage2_qep_split qep q hqep
  · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; exact hCase qep hqep
  · dsimp only [clampSessionCostedReductions, clampDFFsRed]; split_ifs <;>
      [(rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; exact hCase (q + 4) (Nat.le_refl _)); aqZero]
private theorem stage2_B_fs_u_of (qep q : ℕ) (stage la : Bool) (j : ℕ) (tL : Option ℕ) (par : Bool)
    (t : ℕ) (X : Fig8AdvDF Pt ℓ) (hX : AllGameQueries (Fig8DFPayloadOK P_msg P_pair P_ct) X) :
    AllGameQueries (Fs11 q) ((ClampedMaps qep q).B_fs_u stage la j tL par t X) := by
  have hDum := dummyFsStage2AtomicProg_allGameQueries C Dh encPt encT lam (idsOf idA idB) (Fs11 q) X
  have hBkt : ∀ (j' qR' qep_in : ℕ), AllGameQueries (Fs11 q)
      ((redFSAuthDFPaperMultiBucketAtomicProg ℓ Pt C Dh encPt encT (idsOf idA idB) lam stage la
        j' qR' q qep_in tL par).eval (fun _ => X) ()) := fun j' qR' qep_in => by
    dsimp only [redFSAuthDFPaperMultiBucketAtomicProg]; split_ifs
    · exact compileFsMultiDFAtomic_allGameQueries C Dh encPt encT lam (idsOf idA idB) stage la j'
        (min qep_in (q + 11)) qR' _ _ X _
        (ckaCoinBranchDFRed_allGameQueries C Dh encPt encT lam (idsOf idA idB) _ _ _ (fun _ => X) ()
          (redFSAuthDFPaperMultiBucketModeProg_fsFromFig8 _ _ 1 4 (min qep_in (q + 11)) (q + 11)
            maxForwardJumps true la tL par (Nat.min_le_right _ _) X hX)
          (redFSAuthDFPaperMultiBucketModeProg_fsFromFig8 _ _ 1 4 (min qep_in (q + 11)) (q + 11)
            maxForwardJumps false la tL par (Nat.min_le_right _ _) X hX))
    · exact hDum
  dsimp only [dslMaps]; stage2_qep_split qep q hqep
  · rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; split_ifs <;> [exact hBkt _ _ _; exact hDum]
  · dsimp only [clampSessionCostedReductions]; split_ifs <;>
      [(rw [v1SessionRedsHaltedRaw_eq]; dsimp only [v1SessionRedsPaper]; split_ifs <;> [exact hBkt _ _ _; exact hDum]);
       aqZero]
private theorem stage2Fs_pres_of (qep q : ℕ)
    {P_f8 : (Fig8G Pt ℓ).Domain → Prop} {P_df : (Fig8DFG Pt ℓ).Domain → Prop}
    {P_fs : (FsG Pt ℓ).Domain → Prop}
    (hF8 : ∀ qy, P_f8 qy → Fig8PayloadOK P_msg P_pair P_ct qy)
    (hDF : ∀ qy, P_df qy → Fig8DFPayloadOK P_msg P_pair P_ct qy)
    (hSplit : ∀ m₀ m₁, P_pair (m₀, m₁) → P_msg m₀ ∧ P_msg m₁)
    (hOut : ∀ t, (Fs11 q) t → P_fs t) :
    Stage2FsBundle P_f8 P_df P_fs (ClampedMaps qep q) where
  redFSAuth stage la j tL t X hX := allGameQueries_mono hOut
    (stage2_redFSAuth_of C K idA idB Dh encPt encT decT lam qep q stage la j tL t X (allGameQueries_mono hF8 hX))
  redFSPriv i X hX := allGameQueries_mono hOut
    (stage2_redFSPriv_of C K idA idB Dh encPt encT decT lam false qep q i hSplit X (allGameQueries_mono hF8 hX))
  redFSPrivCoin i X hX := allGameQueries_mono hOut
    (stage2_redFSPriv_of C K idA idB Dh encPt encT decT lam true qep q i hSplit X (allGameQueries_mono hF8 hX))
  B_fs stage la j tL t X hX := allGameQueries_mono hOut
    (stage2_B_fs_of C K idA idB Dh encPt encT decT lam qep q stage la j tL t X (allGameQueries_mono hDF hX))
  B_fs_u stage la j tL par t X hX := allGameQueries_mono hOut
    (stage2_B_fs_u_of C K idA idB Dh encPt encT decT lam qep q stage la j tL par t X (allGameQueries_mono hDF hX))
end Stage2Core

/-- Bundled `.nat`-leaf (`< 2 ^ wNat`) preservation across all 5 FS Stage-2 reductions. -/
theorem stage2Fs_pres_natFit {wNat : ℕ} (qep q : ℕ) (hCap : q + 11 < 2 ^ wNat) :
    Stage2FsBundle (natFieldsFit wNat (fig8SmCodec ℓ Pt).Q (fig8SmCodec ℓ Pt).qenc)
      (natFieldsFit wNat (fig8SmCodecDF ℓ Pt).Q (fig8SmCodecDF ℓ Pt).qenc)
      (natFieldsFit wNat (fsaeadPubCodec ℓ Pt).Q (fsaeadPubCodec ℓ Pt).qenc)
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)) :=
  stage2Fs_pres_of C K idA idB Dh encPt encT decT lam qep q fig8NatFit_imp_payloadOK
    fig8DFNatFit_imp_payloadOK (fun _ _ _ => ⟨trivial, trivial⟩) (fsFromFig8_imp_natFit hCap)

/-- Bundled per-tag `queryFit` preservation across all 5 FS Stage-2 reductions. -/
theorem stage2Fs_pres_queryFit [BitCodec Pt]
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (n qep q : ℕ) (hCap : q + 11 < 2 ^ 32) :
    Stage2FsBundle (fig8QueryFit ℓ n) (fig8DFQueryFit ℓ n) (fsQueryFit ℓ n)
      (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q)) :=
  stage2Fs_pres_of C K idA idB Dh encPt encT decT lam qep q fig8QueryFit_imp_payloadOK
    fig8DFQueryFit_imp_payloadOK
    (fun _ _ hmp => by dsimp only [PairFit, MsgFit] at hmp ⊢; rw [encode_prod_len] at hmp; dsimp only at hmp; omega)
    (fsFromFig8_imp_fsQueryFit hPtFixed hCap)
end WithSessionParams
end ConcreteSessionStage2

end Computational.Proofs.WordRAM.Session.SessRestRegimeTargetQueryChar
