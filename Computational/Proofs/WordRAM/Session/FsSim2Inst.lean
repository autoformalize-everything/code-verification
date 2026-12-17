/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsCongrClose  -- proof-setup: allow-public-import FsCoin2PhaseSimRW, FsAdv2PhaseSimRW, FsPhaseSimResidual, and FsSlice appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSim2Ops  -- proof-setup: allow-public-import shared FsSim2 definitions appear in public theorem signatures
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Computational.Proofs.WordRAM.Compile.LiftOpsOn
import Computational.Proofs.WordRAM.Session.FsSimPubInst
import ProofLib.Solvers

/-!
# Concrete 2-Stage Simulation Instances (`SESS-FS-6..9`) & Unconditional `congr_fs` (`SESS-FS-10`) (`Session/FsSim2Inst`, SC2)

**Not trusted.** Discharges all five remaining `SC2` leaves (`#35–#39` in `open_hyps_v17.md`)
atomically with zero `sorry`, `std3` axioms only, zero sibling strengthening, and frozen constants:

1. **Parametric `HybridCosted` verification (`§1–§3`)**:
   * Single parametric proof over `Fs2LiftKit` + `mkHybMacroBundle` verifying `SessOK` (`compFitsW`,
     `HybStReach` state invariants, `RatchetTagMatch`/`RatchetSizeOK`, and `dynX`) and
     `CompXBSum` (`hxPre ≤ fsOtherXMax ℓ n q`) across every subroutine and all 6 phases of
     `prgRedZeroProg`, `prgRedAuthProg`, `multiRedProg`, and `multiRedAuthProg`.
2. **Closed 2-stage phase-granular & `FsInstSimRW` instances (`§4`, `#35–#38`)**:
   * `prgRedZero_phaseSimRW` & `prgRedZero_instSimRW` (`#35 SESS-FS-6`)
   * `prgRedAuth_phaseSimRW` & `prgRedAuth_instSimRW` (`#36 SESS-FS-7`)
   * `multiRed_phaseSimRW` & `multiRed_instSimRW` (`#37 SESS-FS-8`)
   * `multiRedAuth_phaseSimRW` & `multiRedAuth_instSimRW` (`#38 SESS-FS-9`)
3. **Zero-strengthening `FsSimResidual → FsCongrResidual` bridge & `FsSlice` assembly (`§5`, `#39`)**:
   * `fs_slice_congrW : FsSimResidual Pt ℓ w n hWin → FsCongrResidual Pt ℓ w n hWin` (`#39 SESS-FS-10`
     with ZERO strengthening of `FsSimResidual`)
   * `fsSliceOfSimResidual` & `fsSliceOf1Stage4`.
4. **Regime A (`w = 64, n = 2 ^ 20`) & Regime B (`w = 192, n = 2 ^ 130`) non-vacuity witnesses (`§6`)**.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.FSAEAD.Costed (FSort fsSig fsStateSampleSort ratchetCodec ratchetQ ratchetR)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.FSAEAD.Thm5.Costed (anyInTransitBody anyInTransitE anyUncompInTransitE beqBoolE
  callC callE challengeBody challsContainsBody challsContainsE chainFromBody chainFromC
  corruptReceiverDBody corruptReceiverResumeBody corruptSenderBody decIdxBody deliverBody
  encIdxBody findInTransitBody findInTransitE genStepKcBody genUpToBody genUpToC hsB hsChalls
  hsCorrAt hsCorrKey hsEnded hsInTransit hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped
  hsTy hsWin hybChDoneC hybFinishAuthC hybFinishC hybHandlePostC hybHandlePreC hybResumeC
  initHSE injectBody isCompromisedE isSomeE kcTy maxNatE mkHS multiRedProg orE otSpecialDecC
  otSpecialEncC prependNewSkippedBody prgRedZeroProg recAd recCt recIdx recMatchesE recMsg recTy
  receiveBody removeFromTransitBody removeFromTransitE revealBody senderKeyBody skippedContainsE
  skippedRemoveBody skippedRemoveE slotTy stTy transmitBody withKcE withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.OTCCA.Costed (idealSamplers otccaIface otccaOps)
open CryptoGames.PRG.Costed (prgIface prgOps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (SlotAdv idsOf)
open CryptoVerification.E2E.RAM (FsPubG SessPrimArgs SlotG fsQ gameOf sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt fsSlotCount)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicBaseUnif B BV256 Comp Env Expr Iface OTCCATag Ops PlainT Sig
  TwoStageCostedReduction Ty UniformSamplerTag Var atomicFsOps atomicSig coinOnlyBaseIface
  fig8PubAdOfV fig8PubAdT fig8PubAdV fsaeadRatchetCodec lctT lctV liftRen slotAdT
  slotOtccaTargetIface unifSamplers wireSaltCtT)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsMultiRedAtomic
  fsMultiRedAuthAtomic fsPrgRedAuthAtomic fsPrgRedZeroAtomic hybBaseTy hybOpMacro hybToDen
  multiMacroBundle prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1
  compilePureComp compilePureExpr compilePureTwoStageRed mapPureCtx mapPureVar)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKDecExpr aeadKEncExpr aeadRDecExpr
  aeadREncExpr chainGenExpr clampedProtoSignalCodec eqFig8PubAdExpr eqLpubExpr eqWireSaltCtExpr
  eqWireSignalHdrExpr idKeyLitExpr lHeaderExpr opPtEncPk opPure opSym optBytesEqExpr optPtEqExpr
  pkLitExpr saltOfSlotAdExpr sampleIdealComp sampleU64Comp signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed_pos mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR guardQ qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compLitK compMFOpB)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (asmExtCodeC concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.LiftOpsOn (CompOps.mono TblPostOps compOps_inlR
  compOps_liftC exprOps_renameM)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl)
open Computational.Proofs.WordRAM.Native.SessLayPt (sLayPt)
open Computational.Proofs.WordRAM.Native.SessQuerySer (tyFlat)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsLiftRest2 fsPadIface)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsCoinQC fsCompileCodeInst fsOtherXMax
  fsSlotAnsCap slotOtccaQC)
open Computational.Proofs.WordRAM.Session.FsExtCode (compOps_compilePureComp compOps_reSampC
  fsAdvSampCode fsCoinSampCode fsEMF fsOpB fsPreOpB fsPreOpB0 fsPureOpB multiRedAuthR_ops
  multiRedR_ops prgRedAuthR_ops prgRedZeroR_ops)
open Computational.Proofs.WordRAM.Session.FsIterSum (CompXBSum)
open Computational.Proofs.WordRAM.Session.FsLiftCost (noOpE)
open Computational.Proofs.WordRAM.Session.FsPhaseCodec (fsRatchetQL fsRatchetQLOfQ
  fsRatchetQL_adm fsRatchetQL_layEnc)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCompileCodeR fsLiftCoin2R fsSampFn
  saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR)
open Computational.Proofs.WordRAM.Session.FsSim2Base (PubQIn RatchetSizeOK RatchetTagMatch
  compXBSum_le_dynX_of_fsOpB exprWork_of_noOpE fits_of_lt_2pow64 fsQ_lt_pow31
  gsuppFiniteAll_fsSlotPadA inOK_fsHB_of_le liftE_of_qFree pubQueryFit_encode_le qFree_of_noOpE)
open Computational.Proofs.WordRAM.Session.FsSim2Ops (Fig8PubAdBound Fs2LiftKit SlotAdBound
  WireSaltCtBound coinLiftKit compXBSum_bind_of_finite eqWireSaltCtExpr_ok fig8PubAdBound_mono
  fig8PubAdBound_of_enc_len fsSiteOpX inlR_renameM pubQIn_challenge pubQIn_deliver pubQIn_inject
  pubQIn_transmit qFree_renameM sessOK_caseOpt_max sessOK_caseSum_max sessOK_drop2_top
  sessOK_ite_max sessOK_wk1 sessOK_wkTop1 slotAdBound_of_pub_enc_len slotLiftKit
  slotLiftKit_queryDec_ok slotLiftKit_queryEnc_ok valFitsW_bv256 wireSaltCtBound_24_imp_slotEnc
  wireSaltCtBound_mono wireSaltCtBound_slotEnc_ser_le wkTop1Ren)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsCoinPadA fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSimW (FsInstAdv1SimRW ReachOK2QYT)
open Computational.Proofs.WordRAM.Session.FsSliceInst (FsCongrResidual FsSimResidual)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (FsSlice sessQueryMaxPub sessQueryMaxSlot
  sessSendMaxPub sessSendMaxSlot)
open Computational.Proofs.WordRAM.Session.MapsCongr (WFits)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit)

namespace Computational.Proofs.WordRAM.Session.FsSim2Inst

/-! ## 1. `Fs2LiftKit` Combinators, `CompXBSum` Helpers, and State Invariants -/

section LiftCombinators

private theorem foldr_filter_sub {α : Type} (p : α → Bool) :
    ∀ xs : List α,
      (xs.foldr (fun y acc => if p y then y :: acc else acc) []).length ≤ xs.length ∧
      ∀ r ∈ xs.foldr (fun y acc => if p y then y :: acc else acc) [], r ∈ xs
  | [] => ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: xs => by
    obtain ⟨hlen, hmem⟩ := foldr_filter_sub p xs
    dsimp only [List.foldr]
    cases p x
    · exact ⟨hlen.trans (Nat.le_succ _), fun r hr => List.mem_cons_of_mem x (hmem r hr)⟩
    · refine ⟨Nat.succ_le_succ hlen, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (hmem r hr')

theorem noOpE_compilePureExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} {e : Expr O₁ Γ t},
      noOpE e = true → noOpE (compilePureExpr M e) = true := by
  intro Γ t e; induction e <;> simp_all [noOpE, compilePureExpr]

theorem exprExtra_of_noOpE {S : Sig} {O : Ops S} (E : ExtCode O) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (ρ : Env Γ),
      noOpE e = true → exprExtra E e ρ = 0 := by
  have hfold : ∀ {α β : Type} (step : α → β → β) (xs : List α) (acc : β),
      Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX step (fun _ _ => 0) xs acc = 0 := by
    intro α β step xs; induction xs with
    | nil => intro _; rfl
    | cons _ _ ih => intro acc; simp [Computational.Proofs.WordRAM.Compile.ExprCompile.foldrX, ih]
  have hloop : ∀ {α : Type} (k : ℕ) (xs : List α),
      Computational.Proofs.WordRAM.Compile.ExprCompile.loopX k xs (fun _ => 0) = 0 := by
    intro α k; induction k <;> intro xs <;> cases xs <;>
      simp [Computational.Proofs.WordRAM.Compile.ExprCompile.loopX, *]
  have hopt : ∀ {α : Type} (o : Option α), Option.elim o 0 (fun _ => 0) = 0 := fun o => by cases o <;> rfl
  have hsum : ∀ {α β : Type} (s : α ⊕ β), Sum.elim (fun _ => 0) (fun _ => 0) s = 0 := fun s => by cases s <;> rfl
  intro Γ t e
  induction e <;> intro ρ h <;> simp only [noOpE, Bool.and_eq_true] at h
  all_goals first
    | rfl
    | exact Bool.noConfusion h
    | simp only [exprExtra, *, max_self, Nat.add_zero]

theorem compXBSum_ret_noOpE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} (hno : noOpE e = true) :
    CompXBSum A E EC (.ret e) (fun _ => 0) :=
  .ret e _ fun ρ => by rw [exprExtra_of_noOpE E ρ hno]

theorem compXBSum_ite_noOpE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Γ : List (Ty S)} {t : Ty S} {b : Expr O Γ .bool} (hno : noOpE b = true)
    {c d : Comp O J Γ t} {Xc Xd : Env Γ → Nat}
    (hc : CompXBSum A E EC c Xc) (hd : CompXBSum A E EC d Xd) :
    CompXBSum A E EC (.ite b c d) (fun ρ => if b.eval ρ then Xc ρ else Xd ρ) :=
  .ite b c d Xc Xd _ hc hd fun ρ => by rw [exprExtra_of_noOpE E ρ hno, Nat.zero_add]

theorem compXBSum_caseOpt_noOpE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Γ : List (Ty S)} {t u : Ty S} {e : Expr O Γ (.opt t)} (hno : noOpE e = true)
    {nC : Comp O J Γ u} {sC : Comp O J (t :: Γ) u}
    {Xn : Env Γ → Nat} {Xs : Env (t :: Γ) → Nat}
    (hn : CompXBSum A E EC nC Xn) (hs : CompXBSum A E EC sC Xs) :
    CompXBSum A E EC (.caseOpt e nC sC)
      (fun ρ => Option.elim (e.eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ))) :=
  .caseOpt e nC sC Xn Xs _ hn hs fun ρ => by rw [exprExtra_of_noOpE E ρ hno, Nat.zero_add]

theorem compXBSum_caseSum_noOpE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Γ : List (Ty S)} {t u v : Ty S} {e : Expr O Γ (.sum t u)} (hno : noOpE e = true)
    {l : Comp O J (t :: Γ) v} {r : Comp O J (u :: Γ) v}
    {Xl : Env (t :: Γ) → Nat} {Xr : Env (u :: Γ) → Nat}
    (hl : CompXBSum A E EC l Xl) (hr : CompXBSum A E EC r Xr) :
    CompXBSum A E EC (.caseSum e l r)
      (fun ρ => Sum.elim (fun a => Xl (.cons a ρ)) (fun b => Xr (.cons b ρ)) (e.eval ρ)) :=
  .caseSum e l r Xl Xr _ hl hr fun ρ => by rw [exprExtra_of_noOpE E ρ hno, Nat.zero_add]

theorem compXBSum_bind_ret_noOpE {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Γ : List (Ty S)} {a b : Ty S} {e : Expr O Γ a} (hno : noOpE e = true)
    {c : Comp O J (a :: Γ) b} {Xc : Env (a :: Γ) → Nat}
    (hc : CompXBSum A E EC c Xc) :
    CompXBSum A E EC (.bind (.ret e) c) (fun ρ => Xc (.cons (e.eval ρ) ρ)) :=
  .bind (.ret e) c (fun _ => 0) Xc _ (compXBSum_ret_noOpE hno) hc fun ρ =>
    ⟨Nat.zero_le _, fun x hx => by rw [mem_gsupp_pure hx, Nat.zero_add]⟩

theorem compXBSum_bind_zero_right {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {A : AnsPred J} {E : ExtCode O} {EC : ExtCodeC O J}
    {Γ : List (Ty S)} {a b : Ty S} {c : Comp O J Γ a} {k : Comp O J (a :: Γ) b}
    {Xc : Env Γ → Nat} (hc : CompXBSum A E EC c Xc)
    (hk : CompXBSum A E EC k (fun _ => 0)) :
    CompXBSum A E EC (.bind c k) Xc :=
  .bind c k Xc (fun _ => 0) Xc hc hk fun _ => ⟨le_rfl, fun _ _ => le_rfl⟩

section KitCombinators

variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} {hw : 0 < w}
  (K : Fs2LiftKit ℓ Pt C encT w hw n)

private theorem mem_gsupp_ret_self {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) (ρ : Env Γ) :
    e.eval ρ ∈ gsupp K.padI K.A (wireEval (.ret e) ρ) := by
  simp [gsupp, wireEval]

theorem liftE_noOpE_ok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t} (hno : noOpE e = true)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ)) :
    K.ok P (K.liftE e) Q 0 :=
  K.liftE_ret_of_qFree (qFree_of_noOpE K.tbl hno) hfits hpost fun ρ _ _ => by
    rw [exprWork_of_noOpE _ ρ hno]

private theorem liftE_eq_ret_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t} (hq : qFree K.tbl e = true) :
    K.liftE e = .ret e := by
  dsimp only [Fs2LiftKit.liftE]; rw [liftE_of_qFree K.I₀R K.Emb K.tbl hq]; rfl

theorem liftE_letE_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ a}
    {body : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) b}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop}
    {Be Bb : ℕ}
    (he : K.ok P (K.liftE e) Qa Be)
    (hb : K.ok (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (K.liftE body)
      (fun ρ' y => Q (envTl ρ') y) Bb) :
    K.ok P (K.liftE (.letE e body)) Q (Be + Bb) := by
  cases hq : qFree K.tbl (.letE e body)
  · rw [K.liftE_letE_eq e body hq]; exact SessOK.bind he hb
  · have hq' := Bool.and_eq_true_iff.mp (show (qFree K.tbl e && qFree K.tbl body) = true from hq)
    rw [liftE_eq_ret_of_qFree K hq'.1] at he; rw [liftE_eq_ret_of_qFree K hq'.2] at hb
    have hE : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) e ρ ∧ EnvFitsW w (aEnc ℓ Pt) (.cons (e.eval ρ) ρ) ∧
        (P ρ ∧ Qa ρ (e.eval ρ)) := fun ρ hp hρ =>
      let hef := he.fits ρ hp hρ
      ⟨hef, ⟨exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef, hρ⟩,
        hp, he.post ρ hp hρ _ (mem_gsupp_ret_self K e ρ)⟩
    refine K.liftE_ret_of_qFree hq
      (fun ρ hp hρ => let ⟨hef, hρ', hP'⟩ := hE ρ hp hρ; ⟨hef, hb.fits (.cons (e.eval ρ) ρ) hP' hρ'⟩)
      (fun ρ hp hρ => let ⟨_, hρ', hP'⟩ := hE ρ hp hρ; hb.post (.cons (e.eval ρ) ρ) hP' hρ' _ (mem_gsupp_ret_self K body _))
      (fun ρ hp hρ => let ⟨_, hρ', hP'⟩ := hE ρ hp hρ; Nat.add_le_add (he.dyn ρ hp hρ) (hb.dyn (.cons (e.eval ρ) ρ) hP' hρ'))

theorem liftC_ite_ok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {b : Expr (atomicFsOps ℓ Pt C encT) Γ .bool}
    {c d : Comp (atomicFsOps ℓ Pt C encT) K.I₀ Γ t}
    {P Pt_t Pt_f : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bt Bf : ℕ}
    (hb : K.ok P (K.liftE b) (fun ρ v => (v = true → Pt_t ρ) ∧ (v = false → Pt_f ρ)) Bb)
    (hc : K.ok (fun ρ => P ρ ∧ Pt_t ρ) (K.liftC c) Q Bt)
    (hd : K.ok (fun ρ => P ρ ∧ Pt_f ρ) (K.liftC d) Q Bf) :
    K.ok P (K.liftC (.ite b c d)) Q (Bb + max Bt Bf) := by
  have heq : K.liftC (.ite b c d) =
      if qFree K.tbl b then .ite b (K.liftC c) (K.liftC d)
      else .bind (K.liftE b) (.ite (.var .zero) (K.liftC c).wk1 (K.liftC d).wk1) := by
    dsimp only [Fs2LiftKit.liftC, Fs2LiftKit.liftE, reSampC,
      Computational.Proofs.ReductionDsl.OpQuery.liftC]
    cases qFree K.tbl b <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]
  rw [heq]; cases hq : qFree K.tbl b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine (SessOK.bind hb (sessOK_ite_max (b := (Expr.var .zero : Expr _ (.bool :: Γ) .bool)) (Bb := 0)
        (fun _ _ _ => ⟨trivial, le_refl 0⟩)
        ((sessOK_wk1 hc).conseq (fun ρ' ⟨⟨hP, htf⟩, h⟩ => ⟨hP, htf.1 (by cases ρ'; exact h)⟩) (fun _ _ _ hy => hy) le_rfl)
        ((sessOK_wk1 hd).conseq (fun ρ' ⟨⟨hP, htf⟩, h⟩ => ⟨hP, htf.2 (by cases ρ'; exact h)⟩) (fun _ _ _ hy => hy) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ hy => hy) (by omega)
  · rw [liftE_eq_ret_of_qFree K hq] at hb
    refine ⟨fun ρ hp hρ => ⟨hb.fits ρ hp hρ, ?_⟩, fun ρ hp hρ y hy => ?_, fun ρ hp hρ => ?_⟩
    · have htf := hb.post ρ hp hρ _ (mem_gsupp_ret_self K b ρ)
      cases hbe : b.eval ρ <;> [exact hd.fits ρ ⟨hp, htf.2 hbe⟩ hρ; exact hc.fits ρ ⟨hp, htf.1 hbe⟩ hρ]
    · have htf := hb.post ρ hp hρ _ (mem_gsupp_ret_self K b ρ)
      dsimp only [wireEval] at hy
      cases hbe : b.eval ρ <;> rw [hbe] at hy <;>
        [exact hd.post ρ ⟨hp, htf.2 hbe⟩ hρ y hy; exact hc.post ρ ⟨hp, htf.1 hbe⟩ hρ y hy]
    · have htf := hb.post ρ hp hρ _ (mem_gsupp_ret_self K b ρ)
      dsimp only [dynX]
      cases hbe : b.eval ρ <;>
        [exact Nat.add_le_add (hb.dyn ρ hp hρ) ((hd.dyn ρ ⟨hp, htf.2 hbe⟩ hρ).trans (le_max_right Bt Bf));
         exact Nat.add_le_add (hb.dyn ρ hp hρ) ((hc.dyn ρ ⟨hp, htf.1 hbe⟩ hρ).trans (le_max_left Bt Bf))]

theorem liftC_caseOpt_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a)}
    {nC : Comp (atomicFsOps ℓ Pt C encT) K.I₀ Γ t}
    {sC : Comp (atomicFsOps ℓ Pt C encT) K.I₀ (a :: Γ) t}
    {P Pn : Env Γ → Prop} {Ps : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bn Bs : ℕ}
    (he : K.ok P (K.liftE e) (fun ρ v => (v = none → Pn ρ) ∧ (∀ x, v = some x → Ps ρ x)) Be)
    (hn : K.ok (fun ρ => P ρ ∧ Pn ρ) (K.liftC nC) Q Bn)
    (hs : K.ok (fun ρ' => P (envTl ρ') ∧ Ps (envTl ρ') (envHd ρ')) (K.liftC sC)
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    K.ok P (K.liftC (.caseOpt e nC sC)) Q (Be + max Bn Bs) := by
  have heq : K.liftC (.caseOpt e nC sC) =
      if qFree K.tbl e then .caseOpt e (K.liftC nC) (K.liftC sC)
      else .bind (K.liftE e) (.caseOpt (.var .zero) (K.liftC nC).wk1
        ((K.liftC sC).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [Fs2LiftKit.liftC, Fs2LiftKit.liftE, reSampC,
      Computational.Proofs.ReductionDsl.OpQuery.liftC]
    cases qFree K.tbl e <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, Comp.wk1, inlR_renameM]
  rw [heq]; cases hq : qFree K.tbl e <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine (SessOK.bind he (sessOK_caseOpt_max (e := (Expr.var .zero : Expr _ (.opt a :: Γ) (.opt a)))
        (Qa := fun ρ' x => Ps (envTl ρ') x) (Be := 0)
        (fun ρ' hp' _ => ⟨trivial, le_refl 0, fun x hx => by cases ρ'; exact hp'.2.2 x hx⟩)
        ((sessOK_wk1 hn).conseq (fun ρ' ⟨⟨hP, hns⟩, h⟩ => ⟨hP, hns.1 (by cases ρ'; exact h)⟩) (fun _ _ _ hy => hy) le_rfl)
        ((sessOK_drop2_top hs).conseq (fun ρ'' ⟨⟨hP, _⟩, h⟩ => by cases ρ'' with | cons _ ρ1 => cases ρ1; exact ⟨hP, h⟩) (fun _ _ _ hy => hy) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ hy => hy) (by omega)
  · rw [liftE_eq_ret_of_qFree K hq] at he
    have hE : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) e ρ ∧ ValFitsW w (aEnc ℓ Pt) (.opt a) (e.eval ρ) ∧
        ((e.eval ρ = none → Pn ρ) ∧ ∀ x, e.eval ρ = some x → Ps ρ x) := fun ρ hp hρ =>
      let hef := he.fits ρ hp hρ
      ⟨hef, exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef, he.post ρ hp hρ _ (mem_gsupp_ret_self K e ρ)⟩
    refine ⟨fun ρ hp hρ => ?_, fun ρ hp hρ y hy => ?_, fun ρ hp hρ => ?_⟩
    · obtain ⟨hef, hev, hns⟩ := hE ρ hp hρ; refine ⟨hef, ?_⟩
      rcases h : e.eval ρ with _ | x; · exact hn.fits ρ ⟨hp, hns.1 h⟩ hρ
      · rw [h] at hev; exact hs.fits (.cons x ρ) ⟨hp, hns.2 x h⟩ ⟨hev, hρ⟩
    · obtain ⟨_, hev, hns⟩ := hE ρ hp hρ; dsimp only [wireEval] at hy
      rcases h : e.eval ρ with _ | x <;> rw [h] at hy
      · exact hn.post ρ ⟨hp, hns.1 h⟩ hρ y hy
      · rw [h] at hev; exact hs.post (.cons x ρ) ⟨hp, hns.2 x h⟩ ⟨hev, hρ⟩ y hy
    · obtain ⟨_, hev, hns⟩ := hE ρ hp hρ; dsimp only [dynX]
      rcases h : e.eval ρ with _ | x <;> dsimp only [Option.elim]
      · exact Nat.add_le_add (he.dyn ρ hp hρ) ((hn.dyn ρ ⟨hp, hns.1 h⟩ hρ).trans (le_max_left Bn Bs))
      · rw [h] at hev; exact Nat.add_le_add (he.dyn ρ hp hρ) ((hs.dyn (.cons x ρ) ⟨hp, hns.2 x h⟩ ⟨hev, hρ⟩).trans (le_max_right Bn Bs))

theorem liftC_caseSum_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.sum a b)}
    {lC : Comp (atomicFsOps ℓ Pt C encT) K.I₀ (a :: Γ) t}
    {rC : Comp (atomicFsOps ℓ Pt C encT) K.I₀ (b :: Γ) t}
    {P : Env Γ → Prop} {Pl : Env Γ → a.denote → Prop} {Pr : Env Γ → b.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bl Br : ℕ}
    (he : K.ok P (K.liftE e)
      (fun ρ v => (∀ x, v = .inl x → Pl ρ x) ∧ (∀ y, v = .inr y → Pr ρ y)) Be)
    (hl : K.ok (fun ρ' => P (envTl ρ') ∧ Pl (envTl ρ') (envHd ρ')) (K.liftC lC)
      (fun ρ' z => Q (envTl ρ') z) Bl)
    (hr : K.ok (fun ρ' => P (envTl ρ') ∧ Pr (envTl ρ') (envHd ρ')) (K.liftC rC)
      (fun ρ' z => Q (envTl ρ') z) Br) :
    K.ok P (K.liftC (.caseSum e lC rC)) Q (Be + max Bl Br) := by
  have heq : K.liftC (.caseSum e lC rC) =
      if qFree K.tbl e then .caseSum e (K.liftC lC) (K.liftC rC)
      else .bind (K.liftE e) (.caseSum (.var .zero)
        ((K.liftC lC).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
        ((K.liftC rC).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [Fs2LiftKit.liftC, Fs2LiftKit.liftE, reSampC,
      Computational.Proofs.ReductionDsl.OpQuery.liftC]
    cases qFree K.tbl e <;> simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, inlR_renameM]
  rw [heq]; cases hq : qFree K.tbl e <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine (SessOK.bind he (sessOK_caseSum_max (e := (Expr.var .zero : Expr _ (.sum a b :: Γ) (.sum a b)))
        (Qa := fun ρ' x => Pl (envTl ρ') x) (Qb := fun ρ' y => Pr (envTl ρ') y) (Be := 0)
        (fun ρ' hp' _ => ⟨trivial, le_refl 0, fun x hx => by cases ρ'; exact hp'.2.1 x hx, fun y hy => by cases ρ'; exact hp'.2.2 y hy⟩)
        ((sessOK_drop2_top hl).conseq (fun ρ'' ⟨⟨hP, _⟩, h⟩ => by cases ρ'' with | cons _ ρ1 => cases ρ1; exact ⟨hP, h⟩) (fun _ _ _ hy => hy) le_rfl)
        ((sessOK_drop2_top hr).conseq (fun ρ'' ⟨⟨hP, _⟩, h⟩ => by cases ρ'' with | cons _ ρ1 => cases ρ1; exact ⟨hP, h⟩) (fun _ _ _ hy => hy) le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ hy => hy) (by omega)
  · rw [liftE_eq_ret_of_qFree K hq] at he
    have hE : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
        exprFitsW w (aEnc ℓ Pt) e ρ ∧ ValFitsW w (aEnc ℓ Pt) (.sum a b) (e.eval ρ) ∧
        ((∀ x, e.eval ρ = .inl x → Pl ρ x) ∧ ∀ y, e.eval ρ = .inr y → Pr ρ y) := fun ρ hp hρ =>
      let hef := he.fits ρ hp hρ
      ⟨hef, exprFitsW_val w (aEnc ℓ Pt) e ρ hρ hef, he.post ρ hp hρ _ (mem_gsupp_ret_self K e ρ)⟩
    refine ⟨fun ρ hp hρ => ?_, fun ρ hp hρ z hz => ?_, fun ρ hp hρ => ?_⟩
    · obtain ⟨hef, hev, hlr⟩ := hE ρ hp hρ; refine ⟨hef, ?_⟩
      rcases h : e.eval ρ with x | y <;> rw [h] at hev
      · exact hl.fits (.cons x ρ) ⟨hp, hlr.1 x h⟩ ⟨hev, hρ⟩
      · exact hr.fits (.cons y ρ) ⟨hp, hlr.2 y h⟩ ⟨hev, hρ⟩
    · obtain ⟨_, hev, hlr⟩ := hE ρ hp hρ; dsimp only [wireEval] at hz
      rcases h : e.eval ρ with x | y <;> rw [h] at hz hev
      · exact hl.post (.cons x ρ) ⟨hp, hlr.1 x h⟩ ⟨hev, hρ⟩ z hz
      · exact hr.post (.cons y ρ) ⟨hp, hlr.2 y h⟩ ⟨hev, hρ⟩ z hz
    · obtain ⟨_, hev, hlr⟩ := hE ρ hp hρ; dsimp only [dynX]
      rcases h : e.eval ρ with x | y <;> rw [h] at hev <;> dsimp only [Sum.elim]
      · exact Nat.add_le_add (he.dyn ρ hp hρ) ((hl.dyn (.cons x ρ) ⟨hp, hlr.1 x h⟩ ⟨hev, hρ⟩).trans (le_max_left Bl Br))
      · exact Nat.add_le_add (he.dyn ρ hp hρ) ((hr.dyn (.cons y ρ) ⟨hp, hlr.2 y h⟩ ⟨hev, hρ⟩).trans (le_max_right Bl Br))

theorem liftC_iter_of_noOpE_ok {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (fuel : ℕ) {e : Expr (atomicFsOps ℓ Pt C encT) Γ t} (hno : noOpE e = true)
    (body : Comp (atomicFsOps ℓ Pt C encT) K.I₀ (t :: Γ) t)
    {P : Env Γ → Prop} (Inv : Env Γ → ℕ → t.denote → Prop) {Bb : ℕ}
    (hfuel : Fits w fuel)
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) e ρ ∧ Inv ρ 0 (e.eval ρ))
    (hb : ∀ j < fuel,
      K.ok (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) (K.liftC body)
        (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    K.ok P (K.liftC (.iter fuel e body)) (fun ρ y => Inv ρ fuel y) (0 + fuel * Bb) := by
  have heq : K.liftC (.iter fuel e body) = .iter fuel e (K.liftC body) := by
    dsimp only [Fs2LiftKit.liftC, reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
    rw [qFree_of_noOpE K.tbl hno]; rfl
  rw [heq]
  exact SessOK.iter fuel e (K.liftC body) Inv hfuel
    (fun ρ hp hρ => ⟨(he ρ hp hρ).1, by rw [exprWork_of_noOpE _ ρ hno], (he ρ hp hρ).2⟩) hb

theorem liftE_findB_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (cap M : ℕ) {l : Expr (atomicFsOps ℓ Pt C encT) Γ (.list a)} (hl_no : noOpE l = true)
    {p : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) .bool} (hp_q : qFree K.tbl p = false)
    {P : Env Γ → Prop} {ElemOK : Env Γ → a.denote → Prop} {Bp : ℕ}
    (hcap : Fits w cap)
    (hl : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) l ρ ∧ ((l.eval ρ).take cap).length ≤ M ∧
        ∀ x ∈ (l.eval ρ).take cap, ElemOK ρ x)
    (hp : K.ok (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (K.liftE p)
      (fun _ _ => True) Bp) :
    K.ok P (K.liftE (.findB cap l p))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (0 + (0 + M * Bp)) := by
  have hqF : qFree K.tbl (.findB cap l p) = false := by
    dsimp only [qFree]; rw [qFree_of_noOpE K.tbl hl_no, hp_q]; rfl
  have heq : K.liftE (.findB cap l p) =
      .bind (K.liftE l) (.findM cap (.var .zero) ((K.liftE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
    change Comp.inlR _ _ (if qFree K.tbl (.findB cap l p) = true then _ else _) = _
    rw [hqF]; simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, inlR_renameM]
  rw [heq]
  exact SessOK.bind (Qa := fun ρ (xs : List a.denote) => (xs.take cap).length ≤ M ∧ ∀ x ∈ xs.take cap, ElemOK ρ x)
    (liftE_noOpE_ok K hl_no (fun ρ hp' hρ => (hl ρ hp' hρ).1) (fun ρ hp' hρ => (hl ρ hp' hρ).2))
    (SessOK.findM cap M (.var .zero) _ (ElemOK := fun ρ1 x => ElemOK (envTl ρ1) x) hcap
      (fun ρ1 hp1 _ => by cases ρ1; exact ⟨trivial, le_refl 0, hp1.2.1, hp1.2.2⟩)
      ((sessOK_drop2_top hp).conseq (fun ρ2 ⟨⟨hp0, _⟩, hx⟩ => by cases ρ2 with | cons _ ρ1 => cases ρ1; exact ⟨hp0, hx⟩) (fun _ _ _ _ => trivial) le_rfl))

theorem liftE_anyB_ok {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (cap M : ℕ) {l : Expr (atomicFsOps ℓ Pt C encT) Γ (.list a)} (hl_no : noOpE l = true)
    {p : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) .bool} (hp_q : qFree K.tbl p = false)
    {P : Env Γ → Prop} {ElemOK : Env Γ → a.denote → Prop} {Bp : ℕ}
    (hcap : Fits w cap)
    (hl : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) l ρ ∧ ((l.eval ρ).take cap).length ≤ M ∧
        ∀ x ∈ (l.eval ρ).take cap, ElemOK ρ x)
    (hp : K.ok (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (K.liftE p)
      (fun _ _ => True) Bp) :
    K.ok P (K.liftE (.anyB cap l p)) (fun _ _ => True) (0 + (0 + M * Bp)) := by
  have hqF : qFree K.tbl (.anyB cap l p) = false := by
    dsimp only [qFree]; rw [qFree_of_noOpE K.tbl hl_no, hp_q]; rfl
  have heq : K.liftE (.anyB cap l p) =
      .bind (K.liftE l) (.anyM cap (.var .zero) ((K.liftE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
    dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
    change Comp.inlR _ _ (if qFree K.tbl (.anyB cap l p) = true then _ else _) = _
    rw [hqF]; simp only [Bool.false_eq_true, ↓reduceIte, Comp.inlR, inlR_renameM]
  rw [heq]
  exact SessOK.bind (Qa := fun ρ (xs : List a.denote) => (xs.take cap).length ≤ M ∧ ∀ x ∈ xs.take cap, ElemOK ρ x)
    (liftE_noOpE_ok K hl_no (fun ρ hp' hρ => (hl ρ hp' hρ).1) (fun ρ hp' hρ => (hl ρ hp' hρ).2))
    (SessOK.anyM cap M (.var .zero) _ (ElemOK := fun ρ1 x => ElemOK (envTl ρ1) x) hcap
      (fun ρ1 hp1 _ => by cases ρ1; exact ⟨trivial, le_refl 0, hp1.2.1, hp1.2.2⟩)
      ((sessOK_drop2_top hp).conseq (fun ρ2 ⟨⟨hp0, _⟩, hx⟩ => by cases ρ2 with | cons _ ρ1 => cases ρ1; exact ⟨hp0, hx⟩) (fun _ _ _ _ => trivial) le_rfl))

end KitCombinators

/-! ### `ValFitsW` of `(fsaeadRatchetCodec ℓ Pt).qenc t` from `PubQIn` -/

private theorem valFitsW_of_layEnc_flat {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Zero Pt] :
    ∀ (t : Ty (atomicSig ℓ Pt)) (h : t.NoTbl), tyFlat t = true →
      ∀ v : t.denote,
        Fits w (layEnc (aEnc ℓ Pt) (sLayPt ℓ Pt t h) v).length →
        Ty.NatLeavesFit w t v →
        ValFitsW w (aEnc ℓ Pt) t v
  | .base b, _, _, v, hfit, _ => by simpa [sLayPt, layEnc, ValFitsW] using hfit
  | .unit, _, _, _, _, _ => trivial
  | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, _, hnat => hnat
  | .opt _, _, _, none, _, _ => trivial
  | .opt t, h, hf, some a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h hf a (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .prod t u, h, hf, (a, b), hfit, hnat => by
    obtain ⟨hft, hfu⟩ := Bool.and_eq_true_iff.mp hf
    exact ⟨valFitsW_of_layEnc_flat t h.1 hft a (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.1,
      valFitsW_of_layEnc_flat u h.2 hfu b (fits_mono hfit (by simp [sLayPt, layEnc])) hnat.2⟩
  | .sum t _, h, hf, .inl a, hfit, hnat =>
    valFitsW_of_layEnc_flat t h.1 (Bool.and_eq_true_iff.mp hf).1 a
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .sum _ u, h, hf, .inr b, hfit, hnat =>
    valFitsW_of_layEnc_flat u h.2 (Bool.and_eq_true_iff.mp hf).2 b
      (fits_mono hfit (by simp [sLayPt, layEnc])) hnat
  | .list _, _, hf, _, _, _ | .tbl _, _, hf, _, _, _ => Bool.noConfusion hf

theorem valFitsW_qenc_of_pubQIn {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {t : (FsPubG Pt ℓ).Domain} (ht : PubQIn Pt ℓ w n t) :
    ValFitsW w (aEnc ℓ Pt) (fsaeadRatchetCodec ℓ Pt).Q ((fsaeadRatchetCodec ℓ Pt).qenc t) := by
  have hIn : Fits w (BitCodec.encode t).length :=
    (inOK_fsHB_of_le hWin hℓ hW (pubQueryFit_encode_le ht.1)).1
  rw [← fsRatchetQL_layEnc (Pt := Pt) t] at hIn
  have hQL : ValFitsW w (aEnc ℓ Pt) (fsRatchetQL ℓ Pt) (fsRatchetQLOfQ t) :=
    valFitsW_of_layEnc_flat (fsRatchetQL ℓ Pt) (adm_noTbl _ (fsRatchetQL_adm (ℓ := ℓ) (Pt := Pt)))
      (by dsimp only [fsRatchetQL, Computational.Proofs.WordRAM.Session.FsPhaseCodec.sumL6,
            fig8PubAdT, ReductionDsl.fig8HdrT, ReductionDsl.lpubT, lctT, wireSaltCtT,
            PlainT, B, BV256, ReductionDsl.U32, ReductionDsl.U64, ReductionDsl.PtT, tyFlat]; rfl)
      (fsRatchetQLOfQ t) hIn
      (by rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact ht.2.2)
  rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact hQL

end LiftCombinators

/-! ## 2. Parametric `mkHybMacroBundle` and `HybridCosted` State Invariants -/

section ParametricHybrid

@[expose, reducible] def HSig0 (Pt : Type) (ℓ : ℕ) : Sig :=
  fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt

@[expose, reducible] def HOps0 {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) : Ops (HSig0 Pt ℓ) :=
  Ops.sum
    (prgOps (S := HSig0 Pt ℓ) (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (otccaOps (S := HSig0 Pt ℓ) (.base .rs) (.prod .nat (.base .ad)) (.base .ad)
      (.base .msg) (.base .ct) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))

@[expose, reducible] def mkHybMacroBundle {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {w : ℕ} {hw : 0 < w} {n : ℕ}
    (K : Fs2LiftKit ℓ Pt C encT w hw n)
    (I₀_hyb : Iface (HSig0 Pt ℓ) K.T)
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))) :
    PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      K.I₀ where
  baseTy := hybBaseTy
  toDen := hybToDen
  opMacro := hybOpMacro C ℓ encT idOf
  sampMacro
    | .inl s => sampL s
    | .inr .bool => Comp.sample (I := K.I₀) UniformSamplerTag.bool .unit
    | .inr (.index N) => Comp.sample (I := K.I₀) (UniformSamplerTag.index N) .unit
    | .inr (.base true) => Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv256) .unit
    | .inr (.base false) => Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv256) .unit
  queryMacro := queryM


/-- Mapped atomic state/record types of `HybridCosted`. -/
@[expose, reducible] def HybRecT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
    (recTy (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart)
      (M := Plain ℓ) (C := LCt))

@[expose, reducible] def HybSlotT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
    (slotTy (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart)
      (M := Plain ℓ) (C := LCt))

@[expose, reducible] def HybKcT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
    (kcTy (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart)
      (M := Plain ℓ) (C := LCt))

@[expose, reducible] def HybHsT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
    (hsTy (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart)
      (M := Plain ℓ) (C := LCt))

@[expose, reducible] def HybStT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
    (stTy (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart)
      (M := Plain ℓ) (C := LCt))

/-- Per-record invariant for `r ∈ hsInTransit st`. -/
@[expose] def HybRecOK (ℓ qR : ℕ) {Pt : Type} (r : (HybRecT ℓ Pt).denote) : Prop :=
  r.1 ≤ qR ∧
  Fig8PubAdBound (sessSendMaxSlot ℓ) r.2.1 ∧
  r.2.2.2.1 = r.1 ∧
  WireSaltCtBound (fsSlotAnsCap ℓ .enc) r.2.2.2.2

/-- Slot invariant: any `.mat (pos, _)` index satisfies `pos < 2 ^ 60`. -/
@[expose] def HybSlotOK {ℓ : ℕ} {Pt : Type} (sl : (HybSlotT ℓ Pt).denote) : Prop :=
  ∀ pm, sl = Sum.inr (Sum.inr pm) → pm.1 < 2 ^ 60

/-- Core `hsTy` invariant parameterized by `(maxSkip, qR, used)` (`used` = queries consumed so far). -/
@[expose] def HybHsOK (ℓ maxSkip qR used : ℕ) {Pt : Type} (st : (HybHsT ℓ Pt).denote) : Prop :=
  st.1.1.1.2 ≤ used ∧
  (∀ c ∈ st.1.1.2.1, c ≤ qR) ∧
  st.1.1.2.2 ≤ (maxSkip + 1) * used ∧
  st.2.1.1.length ≤ used ∧
  (∀ r ∈ st.2.1.1, HybRecOK ℓ qR r) ∧
  st.2.1.2.length ≤ used ∧
  (∀ idx ∈ st.2.1.2, idx ≤ qR) ∧
  st.2.2.1.1 ≤ (maxSkip + 1) * used ∧
  (∀ idx, st.2.2.2.2 idx = true → idx ≤ (maxSkip + 1) * used)

theorem HybHsOK.mono {ℓ maxSkip qR u₁ u₂ : ℕ} {Pt : Type} (hu : u₁ ≤ u₂)
    {st : (HybHsT ℓ Pt).denote} (h : HybHsOK ℓ maxSkip qR u₁ st) :
    HybHsOK ℓ maxSkip qR u₂ st := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hmul : (maxSkip + 1) * u₁ ≤ (maxSkip + 1) * u₂ := by clear * - hu; bound_solve
  exact ⟨h1.trans hu, h2, h3.trans hmul, h4.trans hu, h5, h6.trans hu, h7, h8.trans hmul,
    fun idx hidx => (h9 idx hidx).trans hmul⟩

/-- Stage-1 reachability invariant at remaining query fuel `rem ≤ qR`. -/
@[expose] def HybReach1 (ℓ w maxSkip qR : ℕ) (Pt : Type) [BitCodec Pt]
    (rem : ℕ) (s : (HybStT ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s ∧
  HybHsOK ℓ maxSkip qR (qR - rem) s.1 ∧
  HybSlotOK s.2

theorem HybReach1.step_noop {ℓ w maxSkip qR m : ℕ} {Pt : Type} [BitCodec Pt]
    {s : (HybStT ℓ Pt).denote} (h : HybReach1 ℓ w maxSkip qR Pt (m + 1) s) :
    HybReach1 ℓ w maxSkip qR Pt m s :=
  ⟨h.1, h.2.1.mono (by omega), h.2.2⟩

/-- Pause reachability invariant: `t` is a `.corruptReceiver` query and `s` satisfies `HybReach1` at `0`. -/
@[expose] def HybReachP (ℓ w maxSkip qR : ℕ) (Pt : Type) [BitCodec Pt]
    (t : (FsPubG Pt ℓ).Domain) (_pv : Unit) (s : (HybStT ℓ Pt).denote) : Prop :=
  (∃ u : Unit, t = .inl (.inl (.inr u))) ∧ HybReach1 ℓ w maxSkip qR Pt 0 s

/-- Stage-2 reachability invariant: `handlePost` and `finish` only require `ValFitsW` of `s`. -/
@[expose] def HybReach2 (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (_rem : ℕ) (s : (HybStT ℓ Pt).denote) : Prop :=
  ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s

/-! ### Generic `compilePureExpr` / `compilePureComp` Lifting Helpers -/

/-- Opaque-head wrapper around `K.ok P (K.liftE (compilePureExpr MB e)) Q B` so first-order
unification matches `P`, `e`, `Q` directly at the `HSig0` AST level without unfolding `K.liftE`
or `compilePureExpr`. -/
@[expose] def hybExprOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop)
    (e : Expr (HOps0 C ℓ encT idOf) Γ t)
    (Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop)
    (B : ℕ) : Prop :=
  K.ok P (K.liftE (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) e)) Q B

/-- Opaque-head wrapper around `K.ok P (K.liftC (compilePureComp MB c)) Q B` so first-order
unification matches `P`, `c`, `Q` directly at the `HSig0` AST level without unfolding `K.liftC`
or `compilePureComp`. -/
@[expose] def hybCompOK {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    (sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
    (queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop)
    (c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t)
    (Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop)
    (B : ℕ) : Prop :=
  K.ok P (K.liftC (compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) c)) Q B

theorem hybExprOK.weaken_B {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw : 0 < w}
    {K : Fs2LiftKit ℓ Pt C encT w hw n} {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    {sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))}
    {queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))}
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {e : Expr (HOps0 C ℓ encT idOf) Γ t}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop} {B B' : ℕ}
    (h : hybExprOK idOf K sampL queryM P e Q B) (hB : B ≤ B') :
    hybExprOK idOf K sampL queryM P e Q B' :=
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB

theorem hybCompOK.weaken_B {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw : 0 < w}
    {K : Fs2LiftKit ℓ Pt C encT w hw n} {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    {sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))}
    {queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))}
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop} {B B' : ℕ}
    (h : hybCompOK idOf K sampL queryM P c Q B) (hB : B ≤ B') :
    hybCompOK idOf K sampL queryM P c Q B' :=
  SessOK.conseq h (fun _ hp => hp) (fun _ _ _ hq => hq) hB

theorem hybCompOK.conseq {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw : 0 < w}
    {K : Fs2LiftKit ℓ Pt C encT w hw n} {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    {sampL : (s : I₀_hyb.smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))}
    {queryM : (g : I₀_hyb.Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))}
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P P' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    {Q Q' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop} {B B' : ℕ}
    (h : hybCompOK idOf K sampL queryM P c Q B)
    (hP : ∀ ρ, P' ρ → P ρ) (hQ : ∀ ρ y, P' ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    hybCompOK idOf K sampL queryM P' c Q' B' :=
  SessOK.conseq h hP hQ hB

section HybOps

variable {ℓ : ℕ} {Pt : Type} (C : Crypto) (encT : Pt → PublicKey)

private theorem fsPreOpB0_imp_fsPreOpB_local (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : fsPreOpB0 C encT o) : fsPreOpB C encT o := by
  rcases o with o₁ | _; · cases o₁ <;> first | rfl | exact h
  · trivial

private theorem exprOps_pkLit_local {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    ExprOps (fsPreOpB0 C encT) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) := by
  refine ⟨rfl, ?_, trivial⟩; show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, pk.bytes.toList_length]

private theorem exprOps_idKeyLit_local {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) := by
  refine ⟨rfl, ?_, trivial⟩; show compMFOpB (.pbytesLit 32 _) = true
  simp [compMFOpB, compLitK, CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]

private theorem exprOps_lHeader_local {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT) (ha : ExprOps (fsPreOpB0 C encT) aE) :
    ExprOps (fsPreOpB0 C encT) (lHeaderExpr ℓ Pt C encT aE) := by
  dsimp only [lHeaderExpr, opPure, opPtEncPk, ExprOps]; refine ⟨ha, ?_⟩
  repeat' first | exact exprOps_pkLit_local C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem exprOps_aeadKEnc_local (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB0 C encT) (aeadKEncExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKEncExpr, saltOfSlotAdExpr, opPure, opSym, opPtEncPk, ExprOps]
  repeat' first | exact exprOps_pkLit_local C encT _ | exact exprOps_idKeyLit_local C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem exprOps_aeadKDec_local (idOf : Party → IdentityKey) :
    ExprOps (fsPreOpB C encT) (aeadKDecExpr ℓ Pt C encT idOf) := by
  dsimp only [aeadKDecExpr, opPure, opSym, ExprOps]
  repeat' first
    | exact ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ (exprOps_idKeyLit_local C encT _)
    | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem compOps_sampleIdeal_local {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif), CompOps (fsPreOpB0 C encT) (sampU (Γ := Γ) b)) :
    CompOps (fsPreOpB0 C encT) (sampleIdealComp ℓ Pt C encT sampU) := by
  have hSer : ExprOps (fsPreOpB0 C encT) (signalEncodeSerOnlyExpr ℓ Pt C encT) := by
    dsimp only [signalEncodeSerOnlyExpr, opPure, opSym, ExprOps]
    repeat' first | exact exprOps_idKeyLit_local C encT _ | refine ⟨?_, ?_⟩ | rfl | trivial
  dsimp only [sampleIdealComp, sampleU64Comp, saltOfSlotAdExpr, opPure, CompOps, ExprOps]
  repeat' first
    | exact hU _
    | exact exprOps_lHeader_local C encT _ trivial
    | exact (exprOps_renameM (signalEncodeSerOnlyExpr ℓ Pt C encT) _).2 hSer
    | refine ⟨?_, ?_⟩ | rfl | trivial

private theorem exprOps_hybOpMacro_local [DecidableEq Pt] (idOf : Party → IdentityKey) (o) :
    ExprOps (fsPreOpB C encT) (hybOpMacro (Pt := Pt) C ℓ encT idOf o) := by
  rcases o with ⟨⟩ | (_ | _ | _ | _ | _ | _ | _)
  · refine ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ ?_
    dsimp only [hybOpMacro, chainGenExpr, opPure, opSym, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | rfl | trivial
  · refine ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ ?_
    dsimp only [hybOpMacro, aeadREncExpr, opPure, opSym, ExprOps]
    repeat' first | exact (exprOps_renameM (aeadKEncExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKEnc_local C encT idOf) | refine ⟨?_, ?_⟩ | rfl | trivial
  · dsimp only [hybOpMacro, aeadRDecExpr, opPure, opSym, ExprOps]
    repeat' first | exact (exprOps_renameM (aeadKDecExpr ℓ Pt C encT idOf) _).2 (exprOps_aeadKDec_local C encT idOf) | refine ⟨?_, ?_⟩ | rfl | trivial
  · trivial
  · refine ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ ?_
    dsimp only [hybOpMacro, eqFig8PubAdExpr, optPtEqExpr, eqLpubExpr, optBytesEqExpr, ExprOps]
    repeat' first | exact (exprOps_renameM _ _).2 trivial | refine ⟨?_, ?_⟩ | rfl | trivial
  · exact ⟨by show fsPureOpB .plainEq = true; rfl, trivial, trivial⟩
  · refine ExprOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _ ?_
    dsimp only [hybOpMacro, eqWireSaltCtExpr, ExprOps]; repeat' first | refine ⟨?_, ?_⟩ | rfl | trivial
  · trivial

end HybOps

section KitBundleHelpers

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) {hw : 0 < w}
  (K : Fs2LiftKit ℓ Pt C encT w hw n)
  {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
  (sampL : (s : I₀_hyb.smp.Samp) →
    Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s)))
  (queryM : (g : I₀_hyb.Tag) →
    Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g)))

local notation "MB" => mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
local notation "HOK" => hybCompOK idOf K sampL queryM
local notation "IHyb" => I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
local notation "EnvH" Γ:max => Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)
local notation "aeadR" => lAeadR C clampedProtoSignalCodec ℓ encT idOf
local notation "HExpr" Δ:max t:max => Expr (HOps0 C ℓ encT idOf) Δ t
local notation "HComp" Δ:max t:max => Comp (HOps0 C ℓ encT idOf) IHyb Δ t
local notation "IAFit" ia:max ρ:max =>
  exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB ia) ρ ∧
  SlotAdBound (sessSendMaxSlot ℓ) (Expr.eval (compilePureExpr MB ia) ρ)
local notation "IAMFit" iam:max ρ:max =>
  exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB iam) ρ ∧
  Prod.fst (Prod.fst (Expr.eval (compilePureExpr MB iam) ρ)) < 2 ^ 60 ∧
  List.length (BitCodec.encode (fig8PubAdOfV (Prod.snd (Prod.fst (Expr.eval (compilePureExpr MB iam) ρ))))) ≤ sessSendMaxPub ℓ
local notation "IAEFit" iae:max ρ:max =>
  exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB iae) ρ ∧
  Prod.fst (Prod.fst (Expr.eval (compilePureExpr MB iae) ρ)) < 2 ^ 60 ∧
  List.length (BitCodec.encode (fig8PubAdOfV (Prod.snd (Prod.fst (Expr.eval (compilePureExpr MB iae) ρ))))) ≤ sessQueryMaxPub ℓ n ∧
  WireSaltCtBound (sessQueryMaxPub ℓ n) (Prod.snd (Expr.eval (compilePureExpr MB iae) ρ))

private theorem wkTop1_eq_renameM {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a b : Ty S}
    (e : Expr O [a] b) :
    Expr.wkTop1 (Γ := Γ) e = e.renameM (wkTop1Ren (Γ := Γ) (a := a)) := rfl

@[simp] private theorem env_get_cons_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get .zero = x := rfl

@[simp] private theorem env_get_cons_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : t.denote) (ρ : Env Γ) (v : Var Γ u) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

@[simp] private theorem envHd_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : envHd (.cons x ρ) = x := rfl

@[simp] private theorem envTl_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : envTl (.cons x ρ) = ρ := rfl

omit [DecidableEq Pt] in
theorem weaken_B {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp (atomicFsOps ℓ Pt C encT) K.padI Γ t}
    {Q : Env Γ → t.denote → Prop} {B B' : ℕ}
    (h : K.ok P c Q B) (hB : B ≤ B') : K.ok P c Q B' :=
  h.conseq (fun _ hp => hp) (fun _ _ _ hq => hq) hB

private theorem ite_true_right {P A : Prop} [Decidable P] (ha : P → A) :
    (if P then A else True) := by
  by_cases h : P
  · simp [h, ha h]
  · simp [h]

private theorem ite_true_left {P B : Prop} [Decidable P] (hb : ¬ P → B) :
    (if P then True else B) := by
  by_cases h : P
  · simp [h]
  · simp [h, hb h]

theorem liftE_compileOp_ok {Γ : List (Ty (HSig0 Pt ℓ))}
    (o : (HOps0 C ℓ encT idOf).Op)
    (a : Expr (HOps0 C ℓ encT idOf) Γ ((HOps0 C ℓ encT idOf).dom o))
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Pa : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((HOps0 C ℓ encT idOf).dom o)).denote → Prop}
    {Q : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((HOps0 C ℓ encT idOf).cod o)).denote → Prop}
    {Ba Bo : ℕ}
    (ha : hybExprOK idOf K sampL queryM P a (fun _ x => Pa x) Ba)
    (ho : K.ok (fun ρ0 => Pa (envHd ρ0)) (K.liftE (hybOpMacro C ℓ encT idOf o))
      (fun _ y => Q y) Bo) :
    hybExprOK idOf K sampL queryM P (.op o a) (fun _ y => Q y) (Ba + Bo) := by
  dsimp only [hybExprOK, compilePureExpr, mkHybMacroBundle]
  refine liftE_letE_ok K ha ?_
  rw [wkTop1_eq_renameM, K.liftE_renameM]
  exact (sessOK_wkTop1 (P := Pa) (Q := fun _ y => Q y) ho).conseq
    (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl

theorem liftE_noOpE_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ t} (hno : noOpE e = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((compilePureExpr MB e).eval ρ)) :
    hybExprOK idOf K sampL queryM P e Q 0 :=
  liftE_noOpE_ok K (noOpE_compilePureExpr MB hno) hfits hpost

theorem liftC_ret_noOpE_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ t} (hno : noOpE e = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Q ρ ((compilePureExpr MB e).eval ρ)) :
    hybCompOK idOf K sampL queryM P (.ret e) Q 0 :=
  liftE_noOpE_hyb_ok idOf K sampL queryM hno hfits hpost

theorem liftC_ret_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ t}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop} {B : ℕ}
    (he : hybExprOK idOf K sampL queryM P e Q B) :
    hybCompOK idOf K sampL queryM P (.ret e) Q B :=
  he

theorem liftE_letE_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ a}
    {body : Expr (HOps0 C ℓ encT idOf) (a :: Γ) b}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Qa : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote → Prop} {Be Bb : ℕ}
    (he : hybExprOK idOf K sampL queryM P e Qa Be)
    (hb : hybExprOK idOf K sampL queryM
      (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (a :: Γ)) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      body (fun ρ' y => Q (envTl ρ') y) Bb) :
    hybExprOK idOf K sampL queryM P (.letE e body) Q (Be + Bb) :=
  liftE_letE_ok K he hb

theorem liftE_fst_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ (.prod a b)}
    (hq : qFree K.tbl (compilePureExpr MB e) = false)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop} {B : ℕ}
    (he : hybExprOK idOf K sampL queryM P e (fun ρ p => Q ρ p.1) B) :
    hybExprOK idOf K sampL queryM P (.fst e) Q (B + 0) := by
  dsimp only [hybExprOK, compilePureExpr] at he ⊢
  have hEq : K.liftE (.fst (compilePureExpr MB e)) =
      .bind (K.liftE (compilePureExpr MB e)) (.ret (.fst (.var .zero))) := by
    dsimp only [Fs2LiftKit.liftE, Computational.Proofs.ReductionDsl.OpQuery.liftE, guardQ]
    change Comp.inlR _ _ (if qFree K.tbl (compilePureExpr MB e) = true then _ else _) = _
    rw [hq]; rfl
  rw [hEq]
  exact SessOK.bind he
    (SessOK.ret _ _ (fun _ _ _ => trivial)
      (fun ρ' hp' _ => by cases ρ' with | cons p _ => exact hp'.2)
      (fun _ _ _ => le_refl 0))

theorem liftE_pair_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {x : Expr (HOps0 C ℓ encT idOf) Γ a} {y : Expr (HOps0 C ℓ encT idOf) Γ b}
    (hq : qFree K.tbl (.pair (compilePureExpr MB x) (compilePureExpr MB y)) = false)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Qx : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop}
    {Qy : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      ((mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote ×
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote) → Prop}
    {Bx By : ℕ}
    (hx : hybExprOK idOf K sampL queryM P x Qx Bx)
    (hy : hybExprOK idOf K sampL queryM P y Qy By)
    (hQ : ∀ ρ p, P ρ → Qx ρ p.1 → Qy ρ p.2 → Q ρ p) :
    hybExprOK idOf K sampL queryM P (.pair x y) Q (Bx + By) := by
  dsimp only [hybExprOK, compilePureExpr] at hx hy ⊢
  exact (K.liftE_pair hq hx hy).conseq (fun _ hp => hp) (fun ρ p hp hxy => hQ ρ p hp hxy.1 hxy.2) le_rfl

theorem liftE_ite_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {b : Expr (HOps0 C ℓ encT idOf) Γ .bool}
    {c d : Expr (HOps0 C ℓ encT idOf) Γ t}
    (hq : qFree K.tbl
      (.ite (compilePureExpr MB b) (compilePureExpr MB c) (compilePureExpr MB d)) = false)
    {P Pt_t Pt_f : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop} {Bb Bt Bf : ℕ}
    (hb : hybExprOK idOf K sampL queryM P b
      (fun ρ v => (v = true → Pt_t ρ) ∧ (v = false → Pt_f ρ)) Bb)
    (hc : hybExprOK idOf K sampL queryM (fun ρ => P ρ ∧ Pt_t ρ) c Q Bt)
    (hd : hybExprOK idOf K sampL queryM (fun ρ => P ρ ∧ Pt_f ρ) d Q Bf) :
    hybExprOK idOf K sampL queryM P (.ite b c d) Q (Bb + (0 + max Bt Bf)) := by
  dsimp only [hybExprOK, compilePureExpr] at hb hc hd ⊢
  rw [K.liftE_ite_eq _ _ _ hq]
  exact SessOK.bind hb
    (sessOK_ite_max (b := (.var .zero : Expr _ (.bool :: _) .bool)) (Bb := 0)
      (fun _ _ _ => ⟨trivial, le_refl 0⟩)
      ((sessOK_wk1 hc).conseq
        (fun ρ' ⟨⟨hp, htf⟩, hv⟩ => by cases ρ' with | cons _ _ => exact ⟨hp, htf.1 hv⟩)
        (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_wk1 hd).conseq
        (fun ρ' ⟨⟨hp, htf⟩, hv⟩ => by cases ρ' with | cons _ _ => exact ⟨hp, htf.2 hv⟩)
        (fun _ _ _ hy => hy) le_rfl))

theorem liftE_caseOpt_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t u : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ (.opt t)}
    {nBr : Expr (HOps0 C ℓ encT idOf) Γ u}
    {sBr : Expr (HOps0 C ℓ encT idOf) (t :: Γ) u}
    (hq : qFree K.tbl
      (.caseOpt (compilePureExpr MB e) (compilePureExpr MB nBr) (compilePureExpr MB sBr)) = false)
    {P Pn : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Ps : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) u).denote → Prop} {Be Bn Bs : ℕ}
    (he : hybExprOK idOf K sampL queryM P e
      (fun ρ v => (v = none → Pn ρ) ∧ (∀ x, v = some x → Ps ρ x)) Be)
    (hn : hybExprOK idOf K sampL queryM (fun ρ => P ρ ∧ Pn ρ) nBr Q Bn)
    (hs : hybExprOK idOf K sampL queryM
      (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (t :: Γ)) =>
        P (envTl ρ') ∧ Ps (envTl ρ') (envHd ρ'))
      sBr (fun ρ' y => Q (envTl ρ') y) Bs) :
    hybExprOK idOf K sampL queryM P (.caseOpt e nBr sBr) Q (Be + (0 + max Bn Bs)) := by
  dsimp only [hybExprOK, compilePureExpr] at he hn hs ⊢
  rw [K.liftE_caseOpt_eq _ _ _ hq]
  exact SessOK.bind he
    (sessOK_caseOpt_max (e := (.var .zero : Expr _ (.opt _ :: _) (.opt _))) (Be := 0)
      (Qa := fun ρ' x => Ps (envTl ρ') x)
      (fun ρ' ⟨_, hns⟩ _ =>
        ⟨trivial, le_refl 0, fun x hv => by cases ρ' with | cons _ _ => exact hns.2 x hv⟩)
      ((sessOK_wk1 hn).conseq
        (fun ρ' ⟨⟨hp, hns⟩, hv⟩ => by cases ρ' with | cons _ _ => exact ⟨hp, hns.1 hv⟩)
        (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_drop2_top hs).conseq
        (fun ρ' ⟨⟨hp, _⟩, hx⟩ => by
          cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact ⟨hp, hx⟩)
        (fun ρ' y _ hy => by
          cases ρ' with | cons _ ρ0 => cases ρ0 with | cons _ _ => exact hy)
        le_rfl))

theorem liftC_bind_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ a}
    {k : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (a :: Γ) b}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Qa : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote → Prop} {Bc Bk : ℕ}
    (hc : hybCompOK idOf K sampL queryM P c Qa Bc)
    (hk : hybCompOK idOf K sampL queryM
      (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (a :: Γ)) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      k (fun ρ' y => Q (envTl ρ') y) Bk) :
    hybCompOK idOf K sampL queryM P (.bind c k) Q (Bc + Bk) :=
  SessOK.bind hc hk

theorem liftC_ite_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {b : Expr (HOps0 C ℓ encT idOf) Γ .bool}
    {c d : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    {P Pt_t Pt_f : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop} {Bb Bt Bf : ℕ}
    (hb : hybExprOK idOf K sampL queryM P b
      (fun ρ v => (v = true → Pt_t ρ) ∧ (v = false → Pt_f ρ)) Bb)
    (hc : hybCompOK idOf K sampL queryM (fun ρ => P ρ ∧ Pt_t ρ) c Q Bt)
    (hd : hybCompOK idOf K sampL queryM (fun ρ => P ρ ∧ Pt_f ρ) d Q Bf) :
    hybCompOK idOf K sampL queryM P (.ite b c d) Q (Bb + max Bt Bf) :=
  liftC_ite_ok K hb hc hd

theorem liftC_caseOpt_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t u : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ (.opt t)}
    {nC : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ u}
    {sC : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (t :: Γ) u}
    {P Pn : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Ps : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) u).denote → Prop} {Be Bn Bs : ℕ}
    (he : hybExprOK idOf K sampL queryM P e
      (fun ρ v => (v = none → Pn ρ) ∧ (∀ x, v = some x → Ps ρ x)) Be)
    (hn : hybCompOK idOf K sampL queryM (fun ρ => P ρ ∧ Pn ρ) nC Q Bn)
    (hs : hybCompOK idOf K sampL queryM
      (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (t :: Γ)) =>
        P (envTl ρ') ∧ Ps (envTl ρ') (envHd ρ'))
      sC (fun ρ' y => Q (envTl ρ') y) Bs) :
    hybCompOK idOf K sampL queryM P (.caseOpt e nC sC) Q (Be + max Bn Bs) :=
  liftC_caseOpt_ok K he hn hs

theorem liftC_caseSum_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t u v : Ty (HSig0 Pt ℓ)}
    {e : Expr (HOps0 C ℓ encT idOf) Γ (.sum t u)}
    {l : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (t :: Γ) v}
    {r : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (u :: Γ) v}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Pl : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {Pr : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) u).denote → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) v).denote → Prop} {Be Bl Br : ℕ}
    (he : hybExprOK idOf K sampL queryM P e
      (fun ρ s => (∀ a, s = Sum.inl a → Pl ρ a) ∧ (∀ b, s = Sum.inr b → Pr ρ b)) Be)
    (hl : hybCompOK idOf K sampL queryM
      (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (t :: Γ)) =>
        P (envTl ρ') ∧ Pl (envTl ρ') (envHd ρ'))
      l (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : hybCompOK idOf K sampL queryM
      (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (u :: Γ)) =>
        P (envTl ρ') ∧ Pr (envTl ρ') (envHd ρ'))
      r (fun ρ' y => Q (envTl ρ') y) Br) :
    hybCompOK idOf K sampL queryM P (.caseSum e l r) Q (Be + max Bl Br) :=
  liftC_caseSum_ok K he hl hr

theorem liftC_iter_hyb_noOpE_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {fuel : ℕ} {init : Expr (HOps0 C ℓ encT idOf) Γ t} (hno : noOpE init = true)
    {body : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) (t :: Γ) t}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    (Inv : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → ℕ →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop)
    {Bs : ℕ} (hfuel : Fits w fuel)
    (hinit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB init) ρ ∧
      Inv ρ 0 ((compilePureExpr MB init).eval ρ))
    (hbody : ∀ j < fuel,
      hybCompOK idOf K sampL queryM
        (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (t :: Γ)) =>
          P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
        body (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bs)
    (hQ : ∀ ρ y, P ρ → Inv ρ fuel y → Q ρ y) :
    hybCompOK idOf K sampL queryM P (.iter fuel init body) Q (0 + fuel * Bs) :=
  (liftC_iter_of_noOpE_ok K fuel (noOpE_compilePureExpr MB hno) _ Inv hfuel hinit hbody).conseq
    (fun _ hp => hp) hQ le_rfl

theorem liftC_callC_noOpE_ok {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {arg : Expr (HOps0 C ℓ encT idOf) Γ a} (hno : noOpE arg = true)
    {body : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      (a :: Γ) b}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Qa : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) b).denote → Prop} {Bb : ℕ}
    (harg : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB arg) ρ ∧
      Qa ρ ((compilePureExpr MB arg).eval ρ))
    (hb : hybCompOK idOf K sampL queryM
      (fun ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (a :: Γ)) =>
        P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      body (fun ρ' y => Q (envTl ρ') y) Bb) :
    hybCompOK idOf K sampL queryM P (callC arg body) Q (0 + Bb) :=
  SessOK.bind
    (liftE_noOpE_ok K (noOpE_compilePureExpr MB hno)
      (fun ρ hp hρ => (harg ρ hp hρ).1) (fun ρ hp hρ => (harg ρ hp hρ).2))
    hb

omit [DecidableEq Pt] in
private theorem liftC_bind_unit_wkTop1_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    {b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) K.I₀ [.unit] b)
    (P : Env Γ → Prop) {B : ℕ}
    (hc : K.ok (fun _ : Env [.unit] => True) (K.liftC c) (fun _ _ => True) B) :
    K.ok P (K.liftC (.bind (.ret .unit) (compWkTop1 c))) (fun _ _ => True) (0 + B) := by
  have hl : K.liftC (.bind (.ret (.unit : Expr _ Γ .unit)) (compWkTop1 c)) =
      .bind (K.liftE .unit) (K.liftC (compWkTop1 c)) := rfl
  rw [hl]
  refine SessOK.bind (Qa := fun _ _ => True)
    (liftE_noOpE_ok K rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial)) ?_
  rw [K.liftC_compWkTop1]
  exact (sessOK_wkTop1 (P := fun _ : Unit => True) (Q := fun _ _ => True) hc).conseq
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) le_rfl

theorem liftC_sampleBool_hyb_ok {Γ : List (Ty (HSig0 Pt ℓ))}
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop) :
    hybCompOK idOf K sampL queryM P
      (Comp.sample (O := HOps0 C ℓ encT idOf)
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Sum.inr .bool) .unit)
      (fun _ _ => True) (0 + 6) :=
  liftC_bind_unit_wkTop1_ok K
    (Comp.sample (I := K.I₀) UniformSamplerTag.bool .unit) P
    (K.liftC_sampleBool_ok (fun _ => True))

theorem liftC_sampleBv256_hyb_ok (hWin : RAMWordWindow w) (tagB : Bool)
    {Γ : List (Ty (HSig0 Pt ℓ))}
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop) :
    hybCompOK idOf K sampL queryM P
      (Comp.sample (O := HOps0 C ℓ encT idOf)
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Sum.inr (.base tagB)) .unit)
      (fun _ _ => True) (0 + 6) := by
  dsimp only [hybCompOK]
  cases tagB <;>
    exact liftC_bind_unit_wkTop1_ok K
      (Comp.sample (I := K.I₀) (UniformSamplerTag.base .bv256) .unit) P
      (K.liftC_sampleBv256_ok hWin (fun _ => True))

/-! ### Op-Macro `SessOK` Lemmas for all 6 `HOps0` Operations -/

theorem op_prgGen_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    K.ok (fun _ : Env [.prod .nat BV256] => True)
      (K.liftE (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inl ())))
      (fun _ _ => True) 1250000 := by
  dsimp only [hybOpMacro]
  exact (K.liftE_chainGenExpr_ok hWin hℓ hW (Γ := [.prod .nat BV256])
    (.snd (.var .zero)) rfl (Bck := 0) (fun _ _ _ => ⟨trivial, le_refl 0⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem op_aeadEnc_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    K.ok (fun ρ : Env [.prod BV256 (.prod slotAdT PlainT)] =>
        SlotAdBound (sessSendMaxSlot ℓ) (envHd ρ).2.1)
      (K.liftE (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inr .enc)))
      (fun _ c => WireSaltCtBound (fsSlotAnsCap ℓ .enc) c) (20000 * ℓ + 2 ^ 29) := by
  dsimp only [hybOpMacro]
  exact (K.liftE_aeadREncExpr_ok hWin hPtF hℓ hW idOf).conseq
    (fun _ h => h) (fun _ _ _ hc => wireSaltCtBound_24_imp_slotEnc hc) le_rfl

theorem op_aeadDec_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (cap : ℕ) (hcap : cap ≤ sessQueryMaxSlot ℓ n) :
    K.ok (fun ρ : Env [.prod BV256 (.prod slotAdT wireSaltCtT)] =>
        SlotAdBound cap (envHd ρ).2.1 ∧ WireSaltCtBound cap (envHd ρ).2.2)
      (K.liftE (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inr .dec)))
      (fun _ _ => True) (350 * cap + 2000 * ℓ + 2 ^ 27) := by
  dsimp only [hybOpMacro]
  exact K.liftE_aeadRDecExpr_ok hWin hPtF hℓ hW idOf cap hcap

theorem op_eqAD_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    K.ok (fun ρ : Env [.prod fig8PubAdT fig8PubAdT] =>
        Fig8PubAdBound (sessSendMaxSlot ℓ) (envHd ρ).1 ∧
        Fig8PubAdBound (sessQueryMaxSlot ℓ n) (envHd ρ).2)
      (K.liftE (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inr .eqAD)))
      (fun _ _ => True) (500 * ℓ + 2 ^ 24) := by
  dsimp only [hybOpMacro]
  exact (K.liftE_eqFig8PubAdExpr_ok hWin hPtF hℓ hW (Γ := [.prod fig8PubAdT fig8PubAdT])
    (.fst (.var .zero)) (.snd (.var .zero))
    rfl rfl (Bx := 0) (By := 0)
    (fun ρ hp _ => ⟨trivial, le_refl 0, by cases ρ with | cons x _ => exact hp.1⟩)
    (fun ρ hp _ => ⟨trivial, le_refl 0, by cases ρ with | cons x _ => exact hp.2⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem op_eqM_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    K.ok (fun _ : Env [.prod PlainT PlainT] => True)
      (K.liftE (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inr .eqM)))
      (fun _ _ => True) (200 * ℓ + 2 ^ 16) := by
  dsimp only [hybOpMacro]
  exact (K.liftE_eqPlainExpr_ok hWin hℓ hW (Γ := [.prod PlainT PlainT])
    (.fst (.var .zero)) (.snd (.var .zero))
    rfl rfl (Bx := 0) (By := 0)
    (fun _ _ _ => ⟨trivial, le_refl 0⟩) (fun _ _ _ => ⟨trivial, le_refl 0⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem op_eqC_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    K.ok (fun ρ : Env [.prod wireSaltCtT wireSaltCtT] =>
        WireSaltCtBound (fsSlotAnsCap ℓ .enc) (envHd ρ).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2)
      (K.liftE (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inr .eqC)))
      (fun _ _ => True) (132 * ℓ + 2 ^ 25) := by
  dsimp only [hybOpMacro]
  have hEq : ∀ (ρ : Env [.prod wireSaltCtT wireSaltCtT]),
      (WireSaltCtBound (fsSlotAnsCap ℓ .enc) (envHd ρ).1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd ρ).2) →
      exprFitsW w (aEnc ℓ Pt) (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) ρ ∧
      exprWork (fsSiteOpX ℓ Pt C encT w) (eqWireSaltCtExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))) ρ ≤ 132 * ℓ + 2 ^ 25 := by
    intro ρ ⟨h1, h2⟩; cases ρ with | cons xy ρ0 => cases ρ0 with | nil =>
      change WireSaltCtBound (fsSlotAnsCap ℓ .enc) xy.1 at h1; change WireSaltCtBound (sessQueryMaxSlot ℓ n) xy.2 at h2
      have hx1 : 9 * xy.1.1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
        dsimp only [WireSaltCtBound, fsSlotAnsCap] at h1; unfold sessQueryMaxSlot; omega
      have hy1 : 9 * xy.2.1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
        dsimp only [WireSaltCtBound] at h2; omega
      have h0 := eqWireSaltCtExpr_ok hWin hℓ hW C encT (.fst (.var .zero)) (.snd (.var .zero))
        (.cons xy .nil) (6 * ℓ + 2 ^ 20) trivial trivial hx1 hy1 ((Nat.min_le_left _ _).trans (wireSaltCtBound_slotEnc_ser_le h1))
      exact ⟨h0.1, h0.2.trans (by change 0 + 0 + _ ≤ _; omega)⟩
  exact K.liftE_ret_of_qFree rfl (fun ρ hp _ => (hEq ρ hp).1) (fun _ _ _ => trivial) (fun ρ hp _ => (hEq ρ hp).2)

/-! ## 3. Parametric `SessOK` & `CompXBSum` Across All `HybridCosted` Subroutines and Phases -/

local macro "triv_t" : tactic => `(tactic| repeat' first | exact trivial | refine ⟨?_, ?_⟩)

private theorem hRetT {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {e : HExpr Γ t} (hno : noOpE e = true) {P : EnvH Γ → Prop}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB e) ρ) :
    HOK P (.ret e) (fun _ _ => True) 0 :=
  liftC_ret_noOpE_hyb_ok idOf K sampL queryM hno hfits (fun _ _ _ => trivial)

private theorem hIteT {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {b : HExpr Γ .bool} {c d : HComp Γ t} {P : EnvH Γ → Prop} {Q : EnvH Γ → _ → Prop} {Bt Bf : ℕ}
    (hno : noOpE b = true)
    (hb : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB b) ρ)
    (hc : HOK (fun ρ => P ρ ∧ True) c Q Bt) (hd : HOK (fun ρ => P ρ ∧ True) d Q Bf) :
    HOK P (.ite b c d) Q (0 + max Bt Bf) :=
  liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
    (liftE_noOpE_hyb_ok idOf K sampL queryM hno hb (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩)) hc hd

private theorem hOptT {Γ : List (Ty (HSig0 Pt ℓ))} {a t : Ty (HSig0 Pt ℓ)}
    {e : HExpr Γ (.opt a)} {nC : HComp Γ t} {sC : HComp (a :: Γ) t}
    {P : EnvH Γ → Prop} {Q : EnvH Γ → _ → Prop} {Bn Bs : ℕ}
    (hno : noOpE e = true)
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB e) ρ)
    (hn : HOK (fun ρ => P ρ ∧ True) nC Q Bn)
    (hs : HOK (fun ρ' : EnvH (a :: Γ) => P (envTl ρ') ∧ True) sC (fun ρ' y => Q (envTl ρ') y) Bs) :
    HOK P (.caseOpt e nC sC) Q (0 + max Bn Bs) :=
  liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
    (liftE_noOpE_hyb_ok idOf K sampL queryM hno he (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩)) hn hs

private theorem hSumT {Γ : List (Ty (HSig0 Pt ℓ))} {a b t : Ty (HSig0 Pt ℓ)}
    {e : HExpr Γ (.sum a b)} {lC : HComp (a :: Γ) t} {rC : HComp (b :: Γ) t}
    {P : EnvH Γ → Prop} {Q : EnvH Γ → _ → Prop} {Bl Br : ℕ}
    (hno : noOpE e = true)
    (he : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB e) ρ)
    (hl : HOK (fun ρ' : EnvH (a :: Γ) => P (envTl ρ') ∧ True) lC (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : HOK (fun ρ' : EnvH (b :: Γ) => P (envTl ρ') ∧ True) rC (fun ρ' y => Q (envTl ρ') y) Br) :
    HOK P (.caseSum e lC rC) Q (0 + max Bl Br) :=
  liftC_caseSum_hyb_ok idOf K sampL queryM (Pl := fun _ _ => True) (Pr := fun _ _ => True)
    (liftE_noOpE_hyb_ok idOf K sampL queryM hno he (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)) hl hr

/-! ### Pure `noOpE` Helpers (`isCompromisedE`, `removeFromTransitE`, `challsContainsE`, etc.) -/

private theorem exprFitsW_isCompromisedE {Γ : List (Ty (HSig0 Pt ℓ))}
    {st : HExpr Γ hsTy} {i : HExpr Γ .nat} {ρ : EnvH Γ}
    (hst : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB st) ρ)
    (hi : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB i) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (isCompromisedE st i)) ρ := by
  change exprFitsW w (aEnc ℓ Pt) (.letE (.pair (compilePureExpr MB st) (compilePureExpr MB i))
    (.caseOpt (.fst (.snd (.fst (.fst (.fst (.var .zero)))))) (.bool false) (.lt (.var .zero) (.snd (.var (.succ .zero)))))) ρ
  refine ⟨⟨hst, hi⟩, trivial, ?_⟩
  cases ((Expr.fst (Expr.snd (Expr.fst (Expr.fst (Expr.fst (.var .zero)))))).eval _) <;> [exact trivial; exact ⟨trivial, trivial⟩]

private theorem foldr_filter_fits {α : Type} (hWin : RAMWordWindow w) (qR : ℕ) (hqR : qR < 2 ^ 64)
    (p : α → Bool) (xs : List α) {j : ℕ} {x : α} (hjx : (xs.take qR)[j]? = some x) :
    Fits w ((List.foldr (fun r acc => if p r = true then r :: acc else acc) [] ((xs.take qR).drop (j + 1))).length + 1) := by
  have hj : j < (xs.take qR).length := (List.getElem?_eq_some_iff.mp hjx).1
  have htk : (xs.take qR).length ≤ qR := List.length_take_le qR xs
  have hsub := (foldr_filter_sub p ((xs.take qR).drop (j + 1))).1
  rw [List.length_drop] at hsub
  exact fits_of_lt_2pow64 hWin (by omega)

private theorem exprFitsW_removeFromTransitE (hWin : RAMWordWindow w) (qR : ℕ) (hqR : qR < 2 ^ 64)
    {Γ : List (Ty (HSig0 Pt ℓ))} {st : HExpr Γ hsTy} {i : HExpr Γ .nat} {ρ : EnvH Γ}
    (hst : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB st) ρ)
    (hi : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB i) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (removeFromTransitE qR st i)) ρ ∧
    ((compilePureExpr MB (removeFromTransitE qR st i)).eval ρ).1 = ((compilePureExpr MB st).eval ρ).1 ∧
    ((compilePureExpr MB (removeFromTransitE qR st i)).eval ρ).2.2 = ((compilePureExpr MB st).eval ρ).2.2 ∧
    ((compilePureExpr MB (removeFromTransitE qR st i)).eval ρ).2.1.1.length ≤ ((compilePureExpr MB st).eval ρ).2.1.1.length ∧
    (∀ r ∈ ((compilePureExpr MB (removeFromTransitE qR st i)).eval ρ).2.1.1, r ∈ ((compilePureExpr MB st).eval ρ).2.1.1) ∧
    ((compilePureExpr MB (removeFromTransitE qR st i)).eval ρ).2.1.2.length ≤ ((compilePureExpr MB st).eval ρ).2.1.2.length ∧
    (∀ idx ∈ ((compilePureExpr MB (removeFromTransitE qR st i)).eval ρ).2.1.2, idx ∈ ((compilePureExpr MB st).eval ρ).2.1.2) := by
  have hfitQ : Fits w qR := fits_of_lt_2pow64 hWin hqR
  let stV : (HybHsT ℓ Pt).denote := (compilePureExpr MB st).eval ρ
  let iV : ℕ := (compilePureExpr MB i).eval ρ
  have hfT : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (removeFromTransitBody (O := HOps0 C ℓ encT idOf) (Γ := Γ) qR))
      (Env.cons (t := mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (.prod hsTy .nat)) (stV, iV) ρ) := by
    dsimp only [removeFromTransitBody, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf,
      hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, recIdx, Expr.v0, Expr.v1, Expr.v2,
      compilePureExpr, mapPureCtx, mapTy, exprFitsW, Expr.eval, mapPureVar]
    refine ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩,
      ⟨⟨⟨hfitQ, trivial, trivial, fun j x hjx => ⟨⟨trivial, trivial⟩, ite_true_right fun _ => ⟨trivial, trivial, foldr_filter_fits hWin qR hqR (fun r : (HybRecT ℓ Pt).denote => !decide (r.1 = iV)) stV.2.1.1 hjx⟩⟩⟩,
        ⟨hfitQ, trivial, trivial, fun j x hjx => ⟨⟨trivial, trivial⟩, ite_true_right fun _ => ⟨trivial, trivial, foldr_filter_fits hWin qR hqR (fun c : ℕ => !decide (c = iV)) stV.2.1.2 hjx⟩⟩⟩⟩,
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩
  have hsubT := foldr_filter_sub (fun r : (HybRecT ℓ Pt).denote => !decide (r.1 = iV)) (stV.2.1.1.take qR)
  have hsubC := foldr_filter_sub (fun c : ℕ => !decide (c = iV)) (stV.2.1.2.take qR)
  refine ⟨⟨⟨hst, hi⟩, hfT⟩, rfl, rfl,
    hsubT.1.trans (by rw [List.length_take]; exact Nat.min_le_right _ _),
    fun r hr => List.mem_of_mem_take (hsubT.2 r hr),
    hsubC.1.trans (by rw [List.length_take]; exact Nat.min_le_right _ _),
    fun idx hidx => List.mem_of_mem_take (hsubC.2 idx hidx)⟩

private theorem exprFitsW_anyUncompInTransitE (hWin : RAMWordWindow w) (qR : ℕ) (hqR : qR < 2 ^ 64)
    {Γ : List (Ty (HSig0 Pt ℓ))} {st : HExpr Γ hsTy} {ρ : EnvH Γ}
    (hst : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB st) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (anyUncompInTransitE qR st)) ρ :=
  ⟨hst, fits_of_lt_2pow64 hWin hqR, trivial, fun _ _ =>
    exprFitsW_isCompromisedE idOf K sampL queryM (st := .var (.succ .zero)) (i := recIdx (.var .zero)) trivial trivial⟩

private theorem exprFitsW_challsContainsE (hWin : RAMWordWindow w) (qR : ℕ) (hqR : qR < 2 ^ 64)
    {Γ : List (Ty (HSig0 Pt ℓ))} {st : HExpr Γ hsTy} {i : HExpr Γ .nat} {ρ : EnvH Γ}
    (hst : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB st) ρ)
    (hi : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB i) ρ) :
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (challsContainsE qR st i)) ρ :=
  ⟨⟨hst, hi⟩, fits_of_lt_2pow64 hWin hqR, trivial, fun _ _ => ⟨trivial, trivial⟩⟩

/-! ### Transit Lookup Expressions (`recMatchesE`, `findInTransitE`, `anyInTransitE`) -/

private theorem qFree_recMatchesE {Γ : List (Ty (HSig0 Pt ℓ))} :
    qFree K.tbl (compilePureExpr MB (recMatchesE (CK := BitVec 256) (MK := BitVec 256)
      (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt) aeadR (lChainPRG C.F) 1 1 (Γ := Γ))) = false := by
  dsimp only [recMatchesE, CryptoGames.FSAEAD.Thm5.Costed.eqAdE, CryptoGames.FSAEAD.Thm5.Costed.eqCE,
    HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, recAd, recCt, Expr.v0, Expr.v1, compilePureExpr,
    mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
  rw [qFree_renameM]; rfl

theorem recMatchesE_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (qR : ℕ) {Γ : List (Ty (HSig0 Pt ℓ))} :
    let qryT : Ty (HSig0 Pt ℓ) := .prod (.base .ad) (.prod .nat (.base .ct))
    let e := recMatchesE (CK := BitVec 256) (MK := BitVec 256)
      (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (Γ := Γ)
    K.ok
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (recTy :: qryT :: Γ)) =>
        HybRecOK ℓ qR (envHd ρ) ∧
        Fig8PubAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧
        WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2.2)
      (K.liftE (compilePureExpr MB e))
      (fun _ _ => True)
      ((0 + (500 * ℓ + 2 ^ 24)) + (0 + (0 + (132 * ℓ + 2 ^ 25)))) := by
  intro qryT e
  let P0 : EnvH (recTy :: qryT :: Γ) → Prop := fun ρ =>
    HybRecOK ℓ qR (envHd ρ) ∧ Fig8PubAdBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) (envHd (envTl ρ)).2.2
  have hAd : K.ok P0 (K.liftE (compilePureExpr MB (CryptoGames.FSAEAD.Thm5.Costed.eqAdE aeadR (lChainPRG C.F) 1 1
      (.pair (recAd .v0) (.fst .v1)) : HExpr (recTy :: qryT :: Γ) .bool))) (fun _ _ => True) (0 + (500 * ℓ + 2 ^ 24)) :=
    liftE_compileOp_ok (P := P0) (Pa := fun xy => Fig8PubAdBound (sessSendMaxSlot ℓ) xy.1 ∧ Fig8PubAdBound (sessQueryMaxSlot ℓ n) xy.2)
      idOf K sampL queryM (.inr .eqAD) (.pair (recAd .v0) (.fst .v1))
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by cases ρ with | cons _ ρ1 => cases ρ1; exact ⟨hp.1.2.1, hp.2.1⟩))
      (op_eqAD_ok idOf K hWin hPtF hℓ hW)
  have hEqC : K.ok P0 (K.liftE (compilePureExpr MB (CryptoGames.FSAEAD.Thm5.Costed.eqCE aeadR (lChainPRG C.F) 1 1
      (.pair (.snd (recCt .v0)) (.snd (.snd .v1))) : HExpr (recTy :: qryT :: Γ) .bool))) (fun _ _ => True) (0 + (132 * ℓ + 2 ^ 25)) :=
    liftE_compileOp_ok (P := P0) (Pa := fun xy => WireSaltCtBound (fsSlotAnsCap ℓ .enc) xy.1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) xy.2)
      idOf K sampL queryM (.inr .eqC) (.pair (.snd (recCt .v0)) (.snd (.snd .v1)))
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => by cases ρ with | cons _ ρ1 => cases ρ1; exact ⟨hp.1.2.2.2, hp.2.2⟩))
      (op_eqC_ok idOf K hWin hℓ hW)
  have hqC : qFree K.tbl (compilePureExpr MB (CryptoGames.FSAEAD.Thm5.Costed.eqCE aeadR (lChainPRG C.F) 1 1
      (.pair (.snd (recCt .v0)) (.snd (.snd .v1))) : HExpr (recTy :: qryT :: Γ) .bool)) = true := by
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.eqCE, HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, recCt, Expr.v0, Expr.v1,
      compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]; rw [qFree_renameM]; rfl
  rw [liftE_eq_ret_of_qFree K hqC] at hEqC
  dsimp only [e, recMatchesE]
  exact K.liftE_and (qFree_recMatchesE idOf K sampL queryM (Γ := Γ)) hAd
    (K.liftE_ret_of_qFree (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.eqCE, HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, recCt, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]; rw [qFree_renameM]; rfl)
      (fun ρ hp hρ => ⟨⟨trivial, trivial⟩, hEqC.fits ρ hp hρ⟩) (fun _ _ _ => trivial)
      (fun ρ hp hρ => Nat.add_le_add (le_refl 0) (hEqC.dyn ρ hp hρ)))

private theorem inTransit_ok (isAny : Bool) (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (qR : ℕ) (hqR : qR < 2 ^ 64) {Γ : List (Ty (HSig0 Pt ℓ))}
    (st : HExpr Γ hsTy) (qry : HExpr Γ (.prod (.base .ad) (.prod .nat (.base .ct))))
    (hst_no : noOpE st = true) (hqry_no : noOpE qry = true)
    {P : EnvH Γ → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB st) ρ ∧ exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB qry) ρ ∧
      (∀ r ∈ ((compilePureExpr MB st).eval ρ).2.1.1, HybRecOK ℓ qR r) ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n) ((compilePureExpr MB qry).eval ρ).1 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) ((compilePureExpr MB qry).eval ρ).2.2) :
    match isAny with
    | false => hybExprOK idOf K sampL queryM P (findInTransitE aeadR (lChainPRG C.F) 1 1 qR st qry) (fun _ y => ∀ r, y = some r → HybRecOK ℓ qR r) (qR * 2 ^ 30)
    | true => hybExprOK idOf K sampL queryM P (anyInTransitE aeadR (lChainPRG C.F) 1 1 qR st qry) (fun _ _ => True) (qR * 2 ^ 30) := by
  have hqRec := qFree_recMatchesE idOf K sampL queryM (Γ := .prod hsTy (.prod (.base .ad) (.prod .nat (.base .ct))) :: Γ)
  have hRec := (recMatchesE_ok idOf K sampL queryM hWin hPtF hℓ hW qR (Γ := .prod hsTy (.prod (.base .ad) (.prod .nat (.base .ct))) :: Γ)).conseq
    (B' := 2 ^ 30) (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  cases isAny
  · dsimp only [findInTransitE, callE, findInTransitBody]
    apply hybExprOK.weaken_B
    · exact liftE_letE_hyb_ok idOf K sampL queryM
        (Qa := fun _ (p : (HybHsT ℓ Pt).denote × fig8PubAdT.denote × ℕ × wireSaltCtT.denote) =>
          (∀ r ∈ p.1.2.1.1, HybRecOK ℓ qR r) ∧ Fig8PubAdBound (sessQueryMaxSlot ℓ n) p.2.1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) p.2.2.2)
        (liftE_noOpE_hyb_ok idOf K sampL queryM (by simp only [noOpE, hst_no, hqry_no, Bool.and_self])
          (fun ρ hp hρ => ⟨(hP ρ hp hρ).1, (hP ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hP ρ hp hρ).2.2))
        (liftE_letE_hyb_ok idOf K sampL queryM
          (Qa := fun _ (qy : fig8PubAdT.denote × ℕ × wireSaltCtT.denote) =>
            Fig8PubAdBound (sessQueryMaxSlot ℓ n) qy.1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) qy.2.2)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by cases ρ1; exact hp1.2.2))
          (liftE_findB_ok K qR qR rfl hqRec (fits_of_lt_2pow64 hWin hqR) (ElemOK := fun _ r => HybRecOK ℓ qR r)
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons p _ => exact ⟨trivial, List.length_take_le qR p.1.2.1.1, fun r hr => hp2.1.2.1 r (List.mem_of_mem_take hr)⟩)
            (hRec.conseq (fun ρ3 ⟨hp2, hr⟩ => by cases ρ3 with | cons _ ρ2 => cases ρ2; exact ⟨hr, hp2.2.1, hp2.2.2⟩) (fun _ _ _ _ => trivial) le_rfl)))
    · omega
  · dsimp only [anyInTransitE, callE, anyInTransitBody]
    apply hybExprOK.weaken_B
    · exact liftE_letE_hyb_ok idOf K sampL queryM
        (Qa := fun _ (p : (HybHsT ℓ Pt).denote × fig8PubAdT.denote × ℕ × wireSaltCtT.denote) =>
          (∀ r ∈ p.1.2.1.1, HybRecOK ℓ qR r) ∧ Fig8PubAdBound (sessQueryMaxSlot ℓ n) p.2.1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) p.2.2.2)
        (liftE_noOpE_hyb_ok idOf K sampL queryM (by simp only [noOpE, hst_no, hqry_no, Bool.and_self])
          (fun ρ hp hρ => ⟨(hP ρ hp hρ).1, (hP ρ hp hρ).2.1⟩) (fun ρ hp hρ => (hP ρ hp hρ).2.2))
        (liftE_letE_hyb_ok idOf K sampL queryM
          (Qa := fun _ (qy : fig8PubAdT.denote × ℕ × wireSaltCtT.denote) =>
            Fig8PubAdBound (sessQueryMaxSlot ℓ n) qy.1 ∧ WireSaltCtBound (sessQueryMaxSlot ℓ n) qy.2.2)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by cases ρ1; exact hp1.2.2))
          (liftE_anyB_ok K qR qR rfl hqRec (fits_of_lt_2pow64 hWin hqR) (ElemOK := fun _ r => HybRecOK ℓ qR r)
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons p _ => exact ⟨trivial, List.length_take_le qR p.1.2.1.1, fun r hr => hp2.1.2.1 r (List.mem_of_mem_take hr)⟩)
            (hRec.conseq (fun ρ3 ⟨hp2, hr⟩ => by cases ρ3 with | cons _ ρ2 => cases ρ2; exact ⟨hr, hp2.2.1, hp2.2.2⟩) (fun _ _ _ _ => trivial) le_rfl)))
    · omega

theorem findInTransitE_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (qR : ℕ) (hqR : qR < 2 ^ 64) {Γ : List (Ty (HSig0 Pt ℓ))}
    (st : Expr (HOps0 C ℓ encT idOf) Γ hsTy)
    (qry : Expr (HOps0 C ℓ encT idOf) Γ (.prod (.base .ad) (.prod .nat (.base .ct))))
    (hst_no : noOpE st = true) (hqry_no : noOpE qry = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB st) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB qry) ρ ∧
      (∀ r ∈ ((compilePureExpr MB st).eval ρ).2.1.1, HybRecOK ℓ qR r) ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n) ((compilePureExpr MB qry).eval ρ).1 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) ((compilePureExpr MB qry).eval ρ).2.2) :
    hybExprOK idOf K sampL queryM P
      (findInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        qR st qry)
      (fun _ y => ∀ r, y = some r → HybRecOK ℓ qR r)
      (qR * 2 ^ 30) :=
  inTransit_ok idOf K sampL queryM false hWin hPtF hℓ hW qR hqR st qry hst_no hqry_no hP

theorem anyInTransitE_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (qR : ℕ) (hqR : qR < 2 ^ 64) {Γ : List (Ty (HSig0 Pt ℓ))}
    (st : Expr (HOps0 C ℓ encT idOf) Γ hsTy)
    (qry : Expr (HOps0 C ℓ encT idOf) Γ (.prod (.base .ad) (.prod .nat (.base .ct))))
    (hst_no : noOpE st = true) (hqry_no : noOpE qry = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB st) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB qry) ρ ∧
      (∀ r ∈ ((compilePureExpr MB st).eval ρ).2.1.1, HybRecOK ℓ qR r) ∧
      Fig8PubAdBound (sessQueryMaxSlot ℓ n) ((compilePureExpr MB qry).eval ρ).1 ∧
      WireSaltCtBound (sessQueryMaxSlot ℓ n) ((compilePureExpr MB qry).eval ρ).2.2) :
    hybExprOK idOf K sampL queryM P
      (anyInTransitE (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        qR st qry)
      (fun _ _ => True)
      (qR * 2 ^ 30) :=
  inTransit_ok idOf K sampL queryM true hWin hPtF hℓ hW qR hqR st qry hst_no hqry_no hP

/-! ### Key-Chain & Skipped-Key Subroutines (`genStepKcBody`, `genUpToC`, `revealBody`, `chainFromC`, `senderKeyBody`, `prependNewSkippedBody`, `corruptReceiverDBody`) -/

theorem genStepKcBody_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Γ : List (Ty (HSig0 Pt ℓ))} {N : ℕ} (hN : N < 2 ^ 60) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          (.prod kcTy slotTy :: .prod .nat .nat :: Γ)) =>
        (envHd ρ).1.1 ≤ N ∧ HybSlotOK (envHd ρ).2)
      (genStepKcBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ))
      (fun _ (y : (HybKcT ℓ Pt).denote × (HybSlotT ℓ Pt).denote) =>
        y.1.1 ≤ N + 1 ∧ HybSlotOK y.2)
      1300000 := by
  have h1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hAddFits : ∀ k : ℕ, k ≤ N → Fits w (k + 1) := fun k hk => fits_of_lt_2pow64 hWin (by omega)
  dsimp only [genStepKcBody]
  apply hybCompOK.weaken_B
  · exact liftC_caseSum_hyb_ok idOf K sampL queryM (Pl := fun _ _ => True)
      (Pr := fun _ (s2 : BitVec 256 ⊕ (ℕ × BitVec 256 × BitVec 256)) => ∀ pm, s2 = Sum.inr pm → pm.1 < 2 ^ 60)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial)
        (fun ρ hp _ => ⟨fun _ _ => trivial, fun s2 hs2 pm hpm => by cases ρ; exact hp.2 pm (hs2.trans (congrArg Sum.inr hpm))⟩))
      (hIteT idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (liftC_sampleBv256_hyb_ok idOf K sampL queryM hWin false _)
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons ks _ => exact ⟨⟨⟨trivial, h1, hAddFits ks.1.1 hp2.1.1.1.1⟩, ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons ks _ => exact ⟨Nat.succ_le_succ hp2.1.1.1.1, fun _ h => nomatch h⟩)))
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (liftC_sampleBv256_hyb_ok idOf K sampL queryM hWin true _)
          (liftC_ret_hyb_ok idOf K sampL queryM (liftE_letE_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
            (liftE_compileOp_ok (Pa := fun _ => True) idOf K sampL queryM (.inl ()) _
              (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)) (op_prgGen_ok idOf K hWin hℓ hW))
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons ks _ => exact ⟨⟨⟨trivial, h1, hAddFits ks.1.1 hp3.1.1.1.1.1⟩, ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
              (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons ks _ => exact ⟨Nat.succ_le_succ hp3.1.1.1.1.1, fun _ h => nomatch h⟩))))))
      (liftC_caseSum_hyb_ok idOf K sampL queryM (Pl := fun _ _ => True) (Pr := fun _ (pm : ℕ × BitVec 256 × BitVec 256) => pm.1 < 2 ^ 60)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by cases ρ1; exact ⟨fun _ _ => trivial, hp1.2⟩))
        (liftC_ret_hyb_ok idOf K sampL queryM (liftE_letE_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
          (liftE_compileOp_ok (Pa := fun _ => True) idOf K sampL queryM (.inl ()) _
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)) (op_prgGen_ok idOf K hWin hℓ hW))
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons ks _ => exact ⟨⟨⟨trivial, h1, hAddFits ks.1.1 hp3.1.1.1.1⟩, ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
            (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons ks _ => exact ⟨Nat.succ_le_succ hp3.1.1.1.1, fun _ h => nomatch h⟩))))
        (hIteT idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩)
          (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (liftC_sampleBv256_hyb_ok idOf K sampL queryM hWin false _)
            (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons ks _ => exact ⟨⟨⟨trivial, h1, hAddFits ks.1.1 hp3.1.1.1.1.1⟩, ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
              (fun ρ3 hp3 _ => by
                cases ρ3 with | cons _ _r0 => cases _r0 with | cons pm _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons ks _ =>
                  refine ⟨Nat.succ_le_succ hp3.1.1.1.1.1, fun pm' hpm' => ?_⟩
                  injection hpm' with h1'; injection h1' with h2'; subst h2'; exact hp3.1.1.2)))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons ks _ => exact ⟨⟨⟨trivial, h1, hAddFits ks.1.1 hp2.1.1.1.1⟩, ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons ks _ => exact ⟨Nat.succ_le_succ hp2.1.1.1.1, fun _ h => nomatch h⟩))))
  · omega

theorem genUpToC_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip jPos : ℕ) (hSkip : maxSkip ≤ 25000) (hjPos : jPos < 2 ^ 60)
    {Γ : List (Ty (HSig0 Pt ℓ))} {N : ℕ} (hN : N + (maxSkip + 1) < 2 ^ 60)
    (i : Expr (HOps0 C ℓ encT idOf) Γ .nat) (hi_no : noOpE i = true)
    (s : Expr (HOps0 C ℓ encT idOf) Γ stTy) (hs_no : noOpE s = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB i) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB s) ρ ∧
      ((compilePureExpr MB s).eval ρ).1.2.2.1.1 ≤ N ∧
      HybSlotOK ((compilePureExpr MB s).eval ρ).2) :
    hybCompOK idOf K sampL queryM P
      (genUpToC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos i s)
      (fun ρ (s' : (HybStT ℓ Pt).denote) =>
        s'.1.1 = (((compilePureExpr MB s).eval ρ).1).1 ∧
        s'.1.2.1 = (((compilePureExpr MB s).eval ρ).1).2.1 ∧
        s'.1.2.2.2 = (((compilePureExpr MB s).eval ρ).1).2.2.2 ∧
        s'.1.2.2.1.1 ≤ N + (maxSkip + 1) ∧
        HybSlotOK s'.2)
      ((maxSkip + 1) * 1300000 + 64) := by
  dsimp only [genUpToC, genUpToBody]
  apply hybCompOK.weaken_B
  · exact liftC_callC_noOpE_ok idOf K sampL queryM (by simp only [noOpE, hi_no, hs_no, Bool.and_self])
      (Qa := fun ρ (is : ℕ × (HybStT ℓ Pt).denote) => is.2 = (compilePureExpr MB s).eval ρ ∧ is.2.1.2.2.1.1 ≤ N ∧ HybSlotOK is.2.2)
      (fun ρ hp hρ => ⟨⟨(hP ρ hp hρ).1, (hP ρ hp hρ).2.1⟩, rfl, (hP ρ hp hρ).2.2.1, (hP ρ hp hρ).2.2.2⟩)
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
        (hRetT idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, fits_of_lt_2pow64 hWin (by omega)⟩))
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ (ks : (HybKcT ℓ Pt).denote × (HybSlotT ℓ Pt).denote) => ks.1.1 ≤ N + (maxSkip + 1) ∧ HybSlotOK ks.2)
          (liftC_iter_hyb_noOpE_ok idOf K sampL queryM rfl (fun _ j (ks : (HybKcT ℓ Pt).denote × (HybSlotT ℓ Pt).denote) => ks.1.1 ≤ N + j ∧ HybSlotOK ks.2)
            (fits_of_lt_2pow64 hWin (by omega))
            (fun ρ1 hp1 _ => by cases ρ1 with | cons _ _r0 => cases _r0 with | cons is _ => simp only [envHd_cons, envTl_cons] at hp1; dsimp only [hsNKeys, hsKeysT, Expr.v1, compilePureExpr, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]; exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hp1.1.2.2.1, hp1.1.2.2.2⟩)
            (fun j hj => hIteT idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩)
              ((genStepKcBody_ok idOf K sampL queryM hWin hℓ hW (N := N + j) (by omega)).conseq (fun _ h => h.1.2) (fun _ _ _ hy => hy) le_rfl)
              (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by cases ρ2; simp only [envHd_cons] at hp2; dsimp only [Expr.v0, compilePureExpr, Expr.eval, mapPureVar]; simp only [env_get_cons_zero]; exact ⟨hp2.1.2.1.trans (Nat.le_succ _), hp2.1.2.2⟩)))
            (fun _ _ _ hy => hy))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t)
            (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _ => simp only [envHd_cons, envTl_cons] at hp3 ⊢; dsimp only [withKcE, Expr.v0, Expr.v2, compilePureExpr, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]; have h := hp3.1.1.2.1; exact ⟨by rw [← h], by rw [← h], by rw [← h], hp3.2.1, hp3.2.2⟩))))
  · simp only [Nat.max_eq_left (Nat.zero_le _), Nat.zero_add]; omega

theorem revealBody_ok (hWin : RAMWordWindow w) {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (stTy :: Γ)) =>
        HybSlotOK (envHd ρ).2)
      (revealBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ))
      (fun ρ (ws' : BitVec 256 × (HybStT ℓ Pt).denote) =>
        ws'.2.1 = (envHd ρ).1 ∧ HybSlotOK ws'.2.2)
      64 := by
  dsimp only [revealBody]
  apply hybCompOK.weaken_B
  · exact liftC_caseSum_hyb_ok idOf K sampL queryM (Pl := fun _ _ => True)
      (Pr := fun _ (s2 : BitVec 256 ⊕ (ℕ × BitVec 256 × BitVec 256)) => ∀ pm, s2 = Sum.inr pm → pm.1 < 2 ^ 60)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ hp _ => ⟨fun _ _ => trivial, fun s2 hs2 pm hpm => by cases ρ; exact hp pm (hs2.trans (congrArg Sum.inr hpm))⟩))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (liftC_sampleBv256_hyb_ok idOf K sampL queryM hWin true _)
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t) (fun ρ2 _ _ => by cases ρ2 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _ => exact ⟨rfl, fun _ h => nomatch h⟩)))
      (hSumT idOf K sampL queryM rfl (fun _ _ _ => trivial)
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t) (fun ρ2 hp2 _ => by cases ρ2 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _ => exact ⟨rfl, hp2.1.1⟩))
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (liftC_sampleBv256_hyb_ok idOf K sampL queryM hWin true _)
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t) (fun ρ3 _ _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons _ _ => exact ⟨rfl, fun _ h => nomatch h⟩))))
  · omega

theorem chainFromC_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (fuel : ℕ) (hfuel : fuel < 2 ^ 50)
    {Γ : List (Ty (HSig0 Pt ℓ))}
    (cE : Expr (HOps0 C ℓ encT idOf) Γ .nat) (hc_no : noOpE cE = true)
    (wE : Expr (HOps0 C ℓ encT idOf) Γ (.base .ss)) (hw_no : noOpE wE = true)
    (mE : Expr (HOps0 C ℓ encT idOf) Γ .nat) (hm_no : noOpE mE = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    (hP : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB cE) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB wE) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB mE) ρ ∧
      (compilePureExpr MB cE).eval ρ < 2 ^ 50) :
    hybCompOK idOf K sampL queryM P
      (chainFromC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Γ := Γ) fuel cE wE mE)
      (fun _ _ => True)
      (fuel * 1300000 + 64) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  dsimp only [chainFromC, chainFromBody]
  apply hybCompOK.weaken_B
  · exact liftC_callC_noOpE_ok idOf K sampL queryM (by simp only [noOpE, hc_no, hw_no, hm_no, Bool.and_self])
      (Qa := fun _ (cwm : ℕ × BitVec 256 × ℕ) => cwm.1 < 2 ^ 50)
      (fun ρ hp hρ => ⟨⟨(hP ρ hp hρ).1, ⟨(hP ρ hp hρ).2.1, (hP ρ hp hρ).2.2.1⟩⟩, (hP ρ hp hρ).2.2.2⟩)
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ (step : ℕ × BitVec 256) => step.1 ≤ fuel)
        (liftC_iter_hyb_noOpE_ok idOf K sampL queryM rfl (fun _ j (step : ℕ × BitVec 256) => step.1 ≤ j) (fits_of_lt_2pow64 hWin (by omega))
          (fun _ _ _ => ⟨⟨hFit0, trivial⟩, le_rfl⟩)
          (fun j hj => by
            have hqGen : qFree K.tbl (compilePureExpr MB (CryptoGames.FSAEAD.Thm5.Costed.prgGenE aeadR (lChainPRG C.F) 1 1
                (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero))) (.snd (.var .zero))) :
                HExpr (.prod .nat (.base .ss) :: .prod .nat (.prod (.base .ss) .nat) :: Γ) (.prod (.base .ss) (.base .rs)))) = false := by
              dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgGenE, HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]
              rw [qFree_renameM]
              rfl
            exact liftC_ret_hyb_ok idOf K sampL queryM (liftE_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
              (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgGenE, HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar, Expr.v0, Expr.v1]; rw [qFree_renameM]; rfl)
              (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
              (liftE_pair_hyb_ok idOf K sampL queryM (Qx := fun _ n1 => n1 ≤ j + 1) (Qy := fun _ _ => True)
                (by dsimp only [CryptoGames.FSAEAD.Thm5.Costed.prgGenE, HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar, Expr.v0, Expr.v1]; rw [qFree_renameM]; rfl)
                (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
                  (fun ρ' hp' _ => by cases ρ' with | cons step _ => simp only [envHd_cons, envTl_cons] at hp'; have hs : step.1 ≤ j := hp'.1.2; have hs1 : Fits w (step.1 + 1) := fits_of_lt_2pow64 hWin (by omega); exact ⟨trivial, hFit1, hs1⟩)
                  (fun ρ' hp' _ => by cases ρ'; simp only [envHd_cons, envTl_cons] at hp'; exact Nat.succ_le_succ hp'.1.2))
                (liftE_fst_hyb_ok idOf K sampL queryM hqGen (liftE_compileOp_ok (Pa := fun _ => True) idOf K sampL queryM (.inl ()) _
                  (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
                    (fun ρ' hp' _ => by cases ρ' with | cons step _r0 => cases _r0 with | cons cwm _ => simp only [envHd_cons, envTl_cons] at hp'; have hc : cwm.1 < 2 ^ 50 := hp'.1.1.2; have hs : step.1 ≤ j := hp'.1.2; have hcs : Fits w (cwm.1 + step.1) := fits_of_lt_2pow64 hWin (by omega); exact ⟨⟨trivial, trivial, hcs⟩, trivial⟩)
                    (fun _ _ _ => trivial))
                  (op_prgGen_ok idOf K hWin hℓ hW)))
                (fun _ _ _ hx _ => hx))
              (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ' hp' _ => by cases ρ'; simp only [envHd_cons, envTl_cons] at hp'; exact hp'.1.2.trans (Nat.le_succ _)))))
          (fun _ _ _ hy => hy))
        (hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial)))
  · simp only [Nat.max_eq_left (Nat.zero_le _), Nat.zero_add, Nat.add_zero]; omega

theorem senderKeyBody_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (qR : ℕ) (hqR : qR < 2 ^ 50) {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (stTy :: Γ)) =>
        (∀ c ∈ (envHd ρ).1.1.1.2.1, c ≤ qR) ∧ HybSlotOK (envHd ρ).2)
      (senderKeyBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ) qR)
      (fun ρ (ws' : BitVec 256 × (HybStT ℓ Pt).denote) =>
        ws'.2.1 = (envHd ρ).1 ∧ HybSlotOK ws'.2.2)
      (qR * 1300000 + 2 ^ 18) := by
  dsimp only [senderKeyBody]
  apply hybCompOK.weaken_B
  · exact liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ (c : ℕ) => c ≤ qR)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ hp _ => ⟨fun _ => trivial, fun c hc => by cases ρ; exact hp.1 c hc⟩))
      ((revealBody_ok idOf K sampL queryM hWin).conseq (fun _ h => h.1.2) (fun _ _ _ hy => hy) le_rfl)
      (hOptT idOf K sampL queryM rfl (fun _ _ _ => trivial)
        (liftC_callC_noOpE_ok idOf K sampL queryM rfl (Qa := fun (ρ1 : EnvH (.nat :: stTy :: Γ)) (s : (HybStT ℓ Pt).denote) => s = envHd (envTl ρ1) ∧ HybSlotOK s.2)
          (fun ρ1 hp1 _ => by cases ρ1 with | cons _ _r0 => cases _r0 with | cons _ _ => exact ⟨trivial, rfl, hp1.1.1.2⟩)
          ((revealBody_ok idOf K sampL queryM hWin).conseq (fun _ h => h.2.2) (fun ρ2 _ hp2 hy => by cases ρ2; exact ⟨hy.1.trans (congrArg Prod.fst hp2.2.1), hy.2⟩) le_rfl))
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
          (chainFromC_ok idOf K sampL queryM hWin hℓ hW qR hqR (.var (.succ .zero)) rfl (.var .zero) rfl
            (.sub (hsLastSent (.fst (.var (.succ (.succ .zero))))) (.var (.succ .zero))) rfl
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ _r0 => cases _r0 with | cons c _ => exact ⟨trivial, trivial, ⟨trivial, trivial⟩, Nat.lt_of_le_of_lt hp2.1.2 hqR⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t)
            (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons _ _ => exact ⟨rfl, hp3.1.1.1.2⟩))))
  · omega

theorem prependNewSkippedBody_ok (hWin : RAMWordWindow w)
    (maxSkip B : ℕ) (hSkip : maxSkip ≤ 25000) (hB : B < 2 ^ 60) {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          (.prod .nat (.prod .nat (.tbl .bool)) :: Γ)) =>
        (envHd ρ).1 ≤ B ∧ (∀ idx, (envHd ρ).2.2 idx = true → idx ≤ B + (maxSkip + 1)))
      (prependNewSkippedBody
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Γ := Γ) maxSkip)
      (fun _ (out : ℕ → Bool) => ∀ idx, out idx = true → idx ≤ B + (maxSkip + 1)) 64 := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  dsimp only [prependNewSkippedBody]
  apply hybCompOK.weaken_B
  · exact liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ (step : ℕ × (ℕ → Bool)) => step.1 ≤ B + 1 + maxSkip ∧ (∀ idx, step.2 idx = true → idx ≤ B + (maxSkip + 1)))
        (liftC_iter_hyb_noOpE_ok idOf K sampL queryM rfl (fun _ j (step : ℕ × (ℕ → Bool)) => step.1 ≤ B + 1 + j ∧ (∀ idx, step.2 idx = true → idx ≤ B + (maxSkip + 1)))
          (fits_of_lt_2pow64 hWin (by omega))
          (fun ρ1 hp1 _ => by cases ρ1 with | cons _ _r0 => cases _r0 with | cons x _ => simp only [envHd_cons, envTl_cons] at hp1; let x1 : ℕ := x.1; have hx : x1 ≤ B := hp1.1.1; dsimp only [Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]; exact ⟨⟨⟨trivial, hFit1, fits_of_lt_2pow64 hWin (by change x1 + 1 < 2 ^ 64; omega)⟩, trivial⟩, by change x1 + 1 ≤ B + 1 + 0; omega, hp1.1.2⟩)
          (fun j hj => liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun ρ2 hp2 _ => by cases ρ2 with | cons step _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _ => simp only [envHd_cons, envTl_cons] at hp2; let s1 : ℕ := step.1; have hs : s1 ≤ B + 1 + j := hp2.2.1; dsimp only [Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]; exact ⟨⟨trivial, trivial⟩, ite_true_right fun _ => ⟨⟨trivial, hFit1, fits_of_lt_2pow64 hWin (by change s1 + 1 < 2 ^ 64; omega)⟩, ⟨trivial, trivial, trivial⟩⟩⟩)
            (fun ρ2 hp2 _ => by
              cases ρ2 with | cons _h0 _r0 => rcases _h0 with ⟨s1, tbl⟩; cases _r0 with | cons ivN _r1 => cases _r1 with | cons _ _ =>
                simp only [envHd_cons, envTl_cons] at hp2
                have hs : s1 ≤ B + 1 + j := hp2.2.1; have htbl : ∀ idx, tbl idx = true → idx ≤ B + (maxSkip + 1) := hp2.2.2
                dsimp only [Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]
                by_cases hlt : s1 < ivN
                · simp only [hlt, decide_true, ↓reduceIte]; refine ⟨by omega, fun idx hidx => ?_⟩; by_cases heq : idx = s1 <;> [exact (by omega); exact htbl idx (by simpa [heq] using hidx)]
                · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨by omega, htbl⟩))
          (fun _ _ _ hy => hy))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by cases ρ2; exact hp2.2.2)))
  · omega

theorem corruptReceiverDBody_ok (hWin : RAMWordWindow w)
    (maxSkip qR : ℕ) (hfD : (maxSkip + 1) * qR < 2 ^ 50)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun _ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (hsTy :: Γ)) => True)
      (corruptReceiverDBody
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1
        (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        (Γ := Γ) maxSkip qR)
      (fun _ (D : List (ℕ × BitVec 256)) => D.length ≤ (maxSkip + 1) * qR ∧ ∀ p ∈ D, p.1 < 2 ^ 64)
      64 := by
  let fuelD := (maxSkip + 1) * qR
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  dsimp only [corruptReceiverDBody]
  apply hybCompOK.weaken_B
  · exact hOptT idOf K sampL queryM rfl (fun _ _ _ => trivial)
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨Nat.zero_le _, fun _ h => nomatch h⟩))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (hRetT idOf K sampL queryM rfl (fun _ _ _ => by triv_t))
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ (sa : ℕ × List (ℕ × BitVec 256)) => sa.1 = fuelD ∧ sa.2.length ≤ fuelD ∧ ∀ p ∈ sa.2, p.1 < 2 ^ 64)
          (liftC_iter_hyb_noOpE_ok idOf K sampL queryM rfl (fun _ j (sa : ℕ × List (ℕ × BitVec 256)) => sa.1 = j ∧ sa.2.length ≤ j ∧ ∀ p ∈ sa.2, p.1 < 2 ^ 64)
            (fits_of_lt_2pow64 hWin (by omega))
            (fun _ _ _ => ⟨⟨hFit0, trivial⟩, rfl, le_rfl, fun _ h => nomatch h⟩)
            (fun j hj => liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun ρ3 hp3 _ => by
                cases ρ3 with | cons _h0 _r0 => rcases _h0 with ⟨s1, acc⟩; cases _r0 with | cons csk _ =>
                  simp only [envHd_cons] at hp3; have h1 : (s1 : ℕ) = j := hp3.2.1; have hlen : acc.length ≤ j := hp3.2.2.1
                  dsimp only [Expr.v0, Expr.v1, Expr.v2, compilePureExpr, exprFitsW, Expr.eval, mapPureVar]
                  refine ⟨⟨trivial, hFit1, by simp only [env_get_cons_zero]; exact fits_of_lt_2pow64 hWin (by omega)⟩, trivial, ⟨trivial, trivial⟩,
                    ite_true_right fun _ => ⟨⟨trivial, trivial⟩, ite_true_right fun _ => ⟨⟨trivial, trivial⟩, ?_⟩⟩⟩
                  simp only [env_get_cons_zero, env_get_cons_succ]
                  cases csk.2.2 s1 <;> [exact trivial; exact ⟨⟨trivial, trivial⟩, trivial, fits_of_lt_2pow64 hWin (by omega)⟩])
              (fun ρ3 hp3 _ => by
                cases ρ3 with | cons _h0 _r0 => cases _r0 with | cons _h1 ρ1 =>
                  simp only [envHd_cons] at hp3; rcases _h0 with ⟨s1, acc⟩; rcases _h1 with ⟨c1, skV, ktV⟩
                  have hj_eq : (s1 : ℕ) = j := hp3.2.1; have hlen : acc.length ≤ j := hp3.2.2.1; have hall := hp3.2.2.2
                  dsimp only [Expr.v0, Expr.v1, Expr.v2, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
                  simp only [env_get_cons_zero, env_get_cons_succ]
                  refine ⟨by omega, ?_⟩
                  by_cases hlt : c1 < s1 + 1
                  · simp only [hlt, decide_true, ↓reduceIte]
                    by_cases hsk : skV (s1 + 1) = true
                    · simp only [hsk, ↓reduceIte]
                      cases ktV s1 with
                      | none => exact ⟨hlen.trans (Nat.le_succ j), hall⟩
                      | some _ => refine ⟨Nat.succ_le_succ hlen, fun p hp => ?_⟩; rcases List.mem_cons.mp hp with rfl | hp' <;> [exact (by dsimp only; omega); exact hall p hp']
                    · simp only [hsk, Bool.false_eq_true, ↓reduceIte]; exact ⟨hlen.trans (Nat.le_succ j), hall⟩
                  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ⟨hlen.trans (Nat.le_succ j), hall⟩))
            (fun _ _ _ hy => hy))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by cases ρ3; exact ⟨hp3.2.2.1, hp3.2.2.2⟩))))
  · omega

/-! ### Decryption, Encryption, Receive, Handlers, `CompXBSum`, and 6-Phase Assembly -/

private theorem compilePureExpr_pair_eval {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    (x : Expr (HOps0 C ℓ encT idOf) Γ a) (y : Expr (HOps0 C ℓ encT idOf) Γ b)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)) :
    (compilePureExpr MB (.pair x y)).eval ρ =
      ((compilePureExpr MB x).eval ρ, (compilePureExpr MB y).eval ρ) := rfl

private theorem compilePureExpr_some_eval {Γ : List (Ty (HSig0 Pt ℓ))} {a : Ty (HSig0 Pt ℓ)}
    (x : Expr (HOps0 C ℓ encT idOf) Γ a)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)) :
    (compilePureExpr MB (.some x)).eval ρ = some ((compilePureExpr MB x).eval ρ) := rfl

private theorem compilePureExpr_inr_eval {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    (y : Expr (HOps0 C ℓ encT idOf) Γ b)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)) :
    (compilePureExpr MB (.inr (t := a) y)).eval ρ = Sum.inr ((compilePureExpr MB y).eval ρ) := rfl

private theorem compilePureExpr_mkHS_meta {Γ : List (Ty (HSig0 Pt ℓ))}
    (b : Expr (HOps0 C ℓ encT idOf) Γ .bool)
    (ls : Expr (HOps0 C ℓ encT idOf) Γ .nat)
    (ca : Expr (HOps0 C ℓ encT idOf) Γ (.opt .nat))
    (rv : Expr (HOps0 C ℓ encT idOf) Γ .nat)
    (ended win lf : Expr (HOps0 C ℓ encT idOf) Γ .bool)
    (intr : Expr (HOps0 C ℓ encT idOf) Γ (.list recTy))
    (ch : Expr (HOps0 C ℓ encT idOf) Γ (.list .nat))
    (nk : Expr (HOps0 C ℓ encT idOf) Γ .nat)
    (kt : Expr (HOps0 C ℓ encT idOf) Γ (.tbl (.opt (.base .rs))))
    (ck : Expr (HOps0 C ℓ encT idOf) Γ (.opt (.base .ss)))
    (sk : Expr (HOps0 C ℓ encT idOf) Γ (.tbl .bool))
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)) :
    ((compilePureExpr MB (mkHS b ls ca rv ended win lf intr ch nk kt ck sk)).eval ρ).1.1 =
      (((compilePureExpr MB b).eval ρ, (compilePureExpr MB ls).eval ρ),
        ((compilePureExpr MB ca).eval ρ, (compilePureExpr MB rv).eval ρ)) := rfl

private theorem compilePureExpr_mkHS_keys {Γ : List (Ty (HSig0 Pt ℓ))}
    (b : Expr (HOps0 C ℓ encT idOf) Γ .bool)
    (ls : Expr (HOps0 C ℓ encT idOf) Γ .nat)
    (ca : Expr (HOps0 C ℓ encT idOf) Γ (.opt .nat))
    (rv : Expr (HOps0 C ℓ encT idOf) Γ .nat)
    (ended win lf : Expr (HOps0 C ℓ encT idOf) Γ .bool)
    (intr : Expr (HOps0 C ℓ encT idOf) Γ (.list recTy))
    (ch : Expr (HOps0 C ℓ encT idOf) Γ (.list .nat))
    (nk : Expr (HOps0 C ℓ encT idOf) Γ .nat)
    (kt : Expr (HOps0 C ℓ encT idOf) Γ (.tbl (.opt (.base .rs))))
    (ck : Expr (HOps0 C ℓ encT idOf) Γ (.opt (.base .ss)))
    (sk : Expr (HOps0 C ℓ encT idOf) Γ (.tbl .bool))
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)) :
    ((compilePureExpr MB (mkHS b ls ca rv ended win lf intr ch nk kt ck sk)).eval ρ).2.2 =
      (((compilePureExpr MB nk).eval ρ, (compilePureExpr MB kt).eval ρ),
        ((compilePureExpr MB ck).eval ρ, (compilePureExpr MB sk).eval ρ)) := rfl

private theorem exprFitsW_maxNatE (hWin : RAMWordWindow w) {Γ : List (Ty (HSig0 Pt ℓ))}
    {a b : Expr (HOps0 C ℓ encT idOf) Γ .nat}
    {ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)}
    (ha : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB a) ρ)
    (hb : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB b) ρ)
    (hb_lt : ((compilePureExpr MB b).eval ρ : ℕ) < 2 ^ 60) :
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (maxNatE a b)) ρ ∧
    ∀ M : ℕ, ((compilePureExpr MB a).eval ρ : ℕ) ≤ M →
      ((compilePureExpr MB b).eval ρ : ℕ) ≤ M →
      ((compilePureExpr MB (maxNatE a b)).eval ρ : ℕ) ≤ M := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  let aV : ℕ := (compilePureExpr MB a).eval ρ
  let bV : ℕ := (compilePureExpr MB b).eval ρ
  have hb0 : bV < 2 ^ 60 := hb_lt
  have hb1 : bV + 1 < 2 ^ 64 := by omega
  refine ⟨⟨⟨ha, ⟨hb, hFit1, fits_of_lt_2pow64 hWin hb1⟩⟩, (by split_ifs <;> [exact hb; exact ha])⟩,
    fun M haM hbM => ?_⟩
  change (if decide (aV < bV + 1) = true then bV else aV) ≤ M
  split_ifs <;> assumption

private theorem qFree_eqME {Γ : List (Ty (HSig0 Pt ℓ))}
    (x y : Expr (HOps0 C ℓ encT idOf) Γ (.base .msg))
    (hx : noOpE x = true) (hy : noOpE y = true) :
    qFree K.tbl (compilePureExpr MB
      (CryptoGames.FSAEAD.Thm5.Costed.eqME
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (.pair x y))) = true := by
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.eqME, compilePureExpr, qFree, Expr.wkTop1]
  rw [qFree_of_noOpE K.tbl (noOpE_compilePureExpr MB hx),
    qFree_of_noOpE K.tbl (noOpE_compilePureExpr MB hy)]
  dsimp only [HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, mkHybMacroBundle, hybOpMacro]
  rw [qFree_renameM]
  rfl

private theorem exprFitsWork_eqME (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Γ : List (Ty (HSig0 Pt ℓ))}
    (x y : Expr (HOps0 C ℓ encT idOf) Γ (.base .msg))
    (hx_no : noOpE x = true) (hy_no : noOpE y = true)
    {ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)}
    (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    (hx : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB x) ρ)
    (hy : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB y) ρ) :
    exprFitsW w (aEnc ℓ Pt)
      (compilePureExpr MB
        (CryptoGames.FSAEAD.Thm5.Costed.eqME
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (.pair x y))) ρ ∧
    exprWork (fsSiteOpX ℓ Pt C encT w)
      (compilePureExpr MB
        (CryptoGames.FSAEAD.Thm5.Costed.eqME
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (.pair x y))) ρ ≤
        200 * ℓ + 2 ^ 16 := by
  let P0 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop := fun ρ' => ρ' = ρ
  have hOK : K.ok P0
      (K.liftE (compilePureExpr MB
        (CryptoGames.FSAEAD.Thm5.Costed.eqME
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (.pair x y))))
      (fun _ _ => True) (0 + (200 * ℓ + 2 ^ 16)) :=
    liftE_compileOp_ok (Pa := fun _ => True) idOf K sampL queryM (.inr .eqM) (.pair x y)
      (liftE_noOpE_hyb_ok idOf K sampL queryM
        (by simp only [noOpE, hx_no, hy_no, Bool.and_self])
        (fun _ h _ => h ▸ ⟨hx, hy⟩) (fun _ _ _ => trivial))
      (op_eqM_ok idOf K hWin hℓ hW)
  have hRet : K.liftE (compilePureExpr MB
      (CryptoGames.FSAEAD.Thm5.Costed.eqME
        (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (.pair x y))) =
      .ret (compilePureExpr MB
        (CryptoGames.FSAEAD.Thm5.Costed.eqME
          (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 (.pair x y))) := by
    dsimp only [Fs2LiftKit.liftE]
    rw [liftE_of_qFree K.I₀R K.Emb K.tbl (qFree_eqME idOf K sampL queryM x y hx_no hy_no)]; rfl
  rw [hRet] at hOK
  exact ⟨hOK.fits ρ rfl hρ, (hOK.dyn ρ rfl hρ).trans (by omega)⟩

theorem decIdxBody_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      HComp Δ (.opt (.base .msg)))) (hsDec : ∀ sDec, specialDec = some sDec → ∀ {Δ}
      (iae : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), noOpE iae = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAEFit iae ρ) → HOK P (sDec iae)
      (fun _ _ => True) (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (.prod (.opt (Ty.base FSort.msg))
          (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ) =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
        WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2.2)
      (decIdxBody aeadR (lChainPRG C.F) 1 1 (I := IHyb) (Γ := Γ) mSlot specialDec)
      (fun _ _ => True) (360 * sessQueryMaxPub ℓ n + 4000 * ℓ + 2 ^ 28) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitM : Fits w mSlot := fits_of_lt_2pow64 hWin (by omega)
  have hFitM1 : Fits w (mSlot + 1) := fits_of_lt_2pow64 hWin (by omega)
  have hcap : sessQueryMaxPub ℓ n ≤ sessQueryMaxSlot ℓ n := by dsimp only [sessQueryMaxPub, sessQueryMaxSlot]; omega
  let P0 : EnvH (.prod (.prod (.opt (Ty.base FSort.msg)) (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ) → Prop :=
    fun ρ => (envHd ρ).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
      WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2.2
  have hReal : ∀ {P' : EnvH (.prod (.prod (.opt (Ty.base FSort.msg)) (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.ct)))) hsTy :: Γ) → Prop}, (∀ ρ, P' ρ → P0 ρ) →
      HOK P' (.ret (.caseOpt (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.snd (.fst (.var .zero)))) (.nat 1)))
        .none (.op (O := HOps0 C ℓ encT idOf) (.inr .dec)
          (.pair (.var .zero) (.pair (.pair (.fst (.snd (.fst (.var (.succ .zero))))) (.fst (.snd (.snd (.fst (.var (.succ .zero))))))) (.snd (.snd (.snd (.fst (.var (.succ .zero)))))))))))
        (fun _ _ => True) (350 * sessQueryMaxPub ℓ n + 2000 * ℓ + 2 ^ 27) := fun hP' => by
    apply hybCompOK.weaken_B
    · exact liftC_ret_hyb_ok idOf K sampL queryM (liftE_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
        (by dsimp only [HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, hsKeysT, compilePureExpr, mkHybMacroBundle, hybOpMacro, qFree, Expr.wkTop1, mapPureVar]; rw [qFree_renameM]; rfl)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial, hFit1⟩) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        (liftE_compileOp_ok (Pa := fun x => SlotAdBound (sessQueryMaxPub ℓ n) x.2.1 ∧ WireSaltCtBound (sessQueryMaxPub ℓ n) x.2.2) idOf K sampL queryM (.inr .dec) _
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t)
            (fun ρ1 hp1 _ => by cases ρ1 with | cons _ ρ0 => have hp0 := hP' ρ0 hp1.1; cases ρ0; dsimp only [P0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hp0 ⊢; simp only [env_get_cons_zero, env_get_cons_succ]; exact ⟨fig8PubAdBound_of_enc_len _ hp0.2.1, hp0.2.2⟩))
          (op_aeadDec_ok idOf K hWin hPtF hℓ hW (sessQueryMaxPub ℓ n) hcap)))
    · omega
  dsimp only [decIdxBody, CryptoGames.FSAEAD.Thm5.Costed.aeadDecE, Expr.v0, Expr.v1]; change HOK P0 _ _ _
  apply hybCompOK.weaken_B
  · refine hOptT idOf K sampL queryM (Bn := 0 + max 0 (350 * sessQueryMaxPub ℓ n + 2000 * ℓ + 2 ^ 27)) (Bs := 0) rfl (fun _ _ _ => trivial)
      (hIteT idOf K sampL queryM (Bt := 0) (Bf := 350 * sessQueryMaxPub ℓ n + 2000 * ℓ +
        2 ^ 27) rfl (fun _ _ _ => ⟨⟨trivial, hFit0⟩, exprFitsW_isCompromisedE idOf K sampL queryM trivial trivial⟩)
        (hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial)) ?_)
      (hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial))
    cases hSpec : specialDec with
    | none => exact (hReal (fun _ h => h.1.1)).weaken_B (by omega)
    | some sDec =>
      dsimp only
      apply hybCompOK.weaken_B
      · exact hIteT idOf K sampL queryM rfl (fun _ _ _ => ⟨⟨trivial, hFitM, hFit1, hFitM1⟩, exprFitsW_isCompromisedE idOf K sampL queryM trivial trivial⟩)
          (hsDec sDec hSpec _ rfl (fun ρ hp _ => by have hp0 := hp.1.1.1; cases ρ; exact ⟨by triv_t, hp0.1, hp0.2.1, hp0.2.2⟩))
          (hReal (fun _ h => h.1.1.1))
      · omega
  · omega

theorem encIdxBody_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (mSlot : ℕ) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdeal : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → HOK P (sampleIdeal ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ {P : EnvH Δ → Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) → HOK P (sEnc iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.msg))) hsTy :: Γ) =>
        (envHd ρ).1.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ sessSendMaxPub ℓ)
      (encIdxBody aeadR (lChainPRG C.F) 1 1 (I := IHyb) (Γ := Γ) mSlot sampleIdeal specialEnc)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 45) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitM : Fits w mSlot := fits_of_lt_2pow64 hWin (by omega)
  have hFitM1 : Fits w (mSlot + 1) := fits_of_lt_2pow64 hWin (by omega)
  let P0 : EnvH (.prod (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.msg))) hsTy :: Γ) → Prop :=
    fun ρ => (envHd ρ).1.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ sessSendMaxPub ℓ
  have hReal : ∀ {P' : EnvH (.prod (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.msg))) hsTy :: Γ) → Prop}, (∀ ρ, P' ρ → P0 ρ) →
      HOK P' (.caseOpt (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.fst (.var .zero))) (.nat 1)))
        (sampleIdeal (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))))
        (.ret (.op (O := HOps0 C ℓ encT idOf) (.inr .enc)
          (.pair (.var .zero) (.pair (.pair (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.snd (.snd (.fst (.var (.succ .zero))))))))))
        (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44 + 2 ^ 32) := fun hP' => by
    apply hybCompOK.weaken_B
    · exact hOptT idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial, hFit1⟩)
        (hIdeal _ rfl (fun ρ hp _ => by have hp0 := hP' ρ hp.1; cases ρ; dsimp only [P0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hp0 ⊢; simp only [env_get_cons_zero]; exact ⟨⟨trivial, trivial⟩, slotAdBound_of_pub_enc_len _ _ hp0.2⟩))
        (liftC_ret_hyb_ok idOf K sampL queryM (liftE_compileOp_ok (Pa := fun x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) idOf K sampL queryM (.inr .enc) _
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t)
            (fun ρ1 hp1 _ => by cases ρ1 with | cons _ ρ0 => have hp0 := hP' ρ0 hp1.1; cases ρ0; dsimp only [P0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hp0 ⊢; simp only [env_get_cons_zero, env_get_cons_succ]; exact slotAdBound_of_pub_enc_len _ _ hp0.2))
          (op_aeadEnc_ok idOf K hWin hPtF hℓ hW)))
    · omega
  dsimp only [encIdxBody, CryptoGames.FSAEAD.Thm5.Costed.aeadEncE, Expr.v0, Expr.v1]; change HOK P0 _ _ _
  apply hybCompOK.weaken_B
  · refine hIteT idOf K sampL queryM (Bt := 2 ^ 44) (Bf := 2 ^ 44 +
    2 ^ 32) rfl (fun _ _ _ => ⟨⟨trivial, hFit0⟩, exprFitsW_isCompromisedE idOf K sampL queryM trivial trivial⟩)
      (hIdeal _ rfl (fun ρ hp _ => by have hp0 := hp.1; cases ρ; exact ⟨⟨trivial, trivial⟩, slotAdBound_of_pub_enc_len _ _ hp0.2⟩)) ?_
    cases hSpec : specialEnc with
    | none => exact (hReal (fun _ h => h.1)).weaken_B (by omega)
    | some sEnc =>
      dsimp only
      apply hybCompOK.weaken_B
      · exact hIteT idOf K sampL queryM rfl (fun _ _ _ => ⟨⟨trivial, hFitM, hFit1, hFitM1⟩, exprFitsW_isCompromisedE idOf K sampL queryM trivial trivial⟩)
          (hsEnc sEnc hSpec _ rfl (fun ρ hp _ => by have hp0 := hp.1.1; cases ρ; exact ⟨by triv_t, hp0.1, hp0.2⟩))
          (hReal (fun _ h => h.1.1))
      · omega
  · omega

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem hybHsOK_of_genUpTo {maxSkip qR u : ℕ} {st0 st1 : (HybHsT ℓ Pt).denote}
    (hst0 : HybHsOK ℓ maxSkip qR u st0) (h1 : st1.1 = st0.1) (h2 : st1.2.1 = st0.2.1)
    (h3 : st1.2.2.1.1 ≤ (maxSkip + 1) * (u + 1)) (hsk : ∀ idx, st1.2.2.2.2 idx = true → idx ≤ (maxSkip + 1) * (u + 1)) :
    HybHsOK ℓ maxSkip qR (u + 1) st1 := by
  have hmul : (maxSkip + 1) * u ≤ (maxSkip + 1) * (u + 1) := by clear * -; bound_solve
  exact ⟨by rw [h1]; exact hst0.1.trans (Nat.le_succ u), by rw [h1]; exact hst0.2.1, by rw [h1]; exact hst0.2.2.1.trans hmul,
    by rw [h2]; exact hst0.2.2.2.1.trans (Nat.le_succ u), by rw [h2]; exact hst0.2.2.2.2.1, by rw [h2]; exact hst0.2.2.2.2.2.1.trans (Nat.le_succ u),
    by rw [h2]; exact hst0.2.2.2.2.2.2.1, h3, hsk⟩

theorem receiveBody_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u jPos mSlot : ℕ) (la : Bool)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      HComp Δ (.opt (.base .msg)))) (hsDec : ∀ sDec, specialDec = some sDec → ∀ {Δ}
      (iae : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), noOpE iae = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAEFit iae ρ) → HOK P (sDec iae)
      (fun _ _ => True) (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (.prod (.opt (Ty.base FSort.msg))
          (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)))) stTy :: Γ) =>
        (envHd ρ).1.2.2.1 < 2 ^ 60 ∧
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
        WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2.2 ∧
        HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
      (receiveBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot la specialDec)
      (fun ρ (y : Option (ℕ × Plain ℓ) × (HybStT ℓ Pt).denote) =>
        (∀ im, y.1 = some im → im.1 = (envHd ρ).1.2.2.1 ∧ im.1 ≤ (maxSkip + 1) * (u + 1)) ∧
        HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2)
      (360 * sessQueryMaxPub ℓ n + 4000 * ℓ + (2 ^ 35 + 2 ^ 28)) := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hFitSkip : Fits w maxSkip := fits_of_lt_2pow64 hWin (by omega)
  have hNu : (maxSkip + 1) * u + (maxSkip + 1) < 2 ^ 60 := by nlinarith
  have hBu : (maxSkip + 1) * u < 2 ^ 60 := by nlinarith
  let inTy : Ty (HSig0 Pt ℓ) := .prod (.prod (.opt (.base .msg)) (.prod (.base .ad) (.prod .nat (.base .ct)))) stTy
  let P0 : EnvH (inTy :: Γ) → Prop := fun ρ => (envHd ρ).1.2.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
    WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2.2 ∧
    HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2
  let Q0 : EnvH (inTy :: Γ) → Option (ℕ × Plain ℓ) × (HybStT ℓ Pt).denote → Prop := fun ρ y =>
    (∀ im, y.1 = some im → im.1 = (envHd ρ).1.2.2.1 ∧ im.1 ≤ (maxSkip + 1) * (u + 1)) ∧
    HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2
  let PtBound : EnvH (inTy :: Γ) → Prop := fun ρ => (envHd ρ).1.2.2.1 ≤ (maxSkip + 1) * (u + 1)
  have hSkipBr : HOK (fun ρ => P0 ρ ∧ PtBound ρ)
      (Comp.bind (callC (.pair (.pair (.fst (.fst .v0)) (.pair (.fst (.snd (.snd (.fst .v0))))
            (.pair (.fst (.snd (.fst .v0))) (.snd (.snd (.snd (.fst .v0))))))) (.fst (.snd .v0)))
          (decIdxBody aeadR (lChainPRG C.F) 1 1 mSlot specialDec))
        (.caseOpt .v0 (.ret (.pair .none (.snd .v1)))
          (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v2)))) .v0))
            (.pair (skippedRemoveE (.fst (.snd .v2)) (.fst (.snd (.snd (.fst .v2))))) (.snd (.snd .v2)))))))
      Q0 ((0 + (360 * sessQueryMaxPub ℓ n + 4000 * ℓ + 2 ^ 28)) + (0 + max 0 0)) :=
    liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
      (liftC_callC_noOpE_ok idOf K sampL queryM rfl
        (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × (HybHsT ℓ Pt).denote) =>
          arg.1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
          WireSaltCtBound (sessQueryMaxPub ℓ n) arg.1.2.2.2)
        (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [P0, PtBound, envHd] at hp; exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩, hp.1.1, hp.1.2.1, hp.1.2.2.1⟩)
        ((decIdxBody_ok idOf K sampL queryM hWin hPtF hℓ hW mSlot hmSlot specialDec hsDec).conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
      (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ1 hp1 _ => by
          cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons x _ =>
            simp only [envTl_cons] at hp1; dsimp only [P0, envHd, Expr.v1, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hp1 ⊢
            simp only [env_get_cons_zero, env_get_cons_succ]; exact ⟨(fun _ h => by cases h), hp1.1.1.1.2.2.2.1.mono (by omega), hp1.1.1.1.2.2.2.2⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩⟩⟩⟩, trivial⟩⟩)
          (fun ρ2 hp2 _ => by
            cases ρ2 with | cons msg ρ1 => cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons x _ =>
              simp only [envTl_cons] at hp2; dsimp only [P0, PtBound, envHd] at hp2
              have hst := hp2.1.1.1.2.2.2.1.mono (Nat.le_succ u)
              dsimp only [Q0, envTl, envHd, skippedRemoveE, callE, skippedRemoveBody, withSkippedE, hsSkipped,
                Expr.v0, Expr.v2, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
              simp only [env_get_cons_zero, env_get_cons_succ]
              refine ⟨fun im him => by injection him with him'; subst him'; exact ⟨rfl, hp2.1.1.2⟩,
                ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1,
                  fun idx hidx => by dsimp only at hidx; by_cases heq : idx = x.1.2.2.1 <;> simp [heq] at hidx; exact hst.2.2.2.2.2.2.2.2 idx hidx⟩,
                hp2.1.1.1.2.2.2.2⟩)))
  let QaGen : EnvH (inTy :: Γ) → (HybStT ℓ Pt).denote → Prop := fun ρ s' =>
    s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧ s'.1.2.2.2 = (envHd ρ).2.1.2.2.2 ∧
    s'.1.2.2.1.1 ≤ (maxSkip + 1) * (u + 1) ∧ HybSlotOK s'.2
  let PGen : EnvH (inTy :: Γ) → Prop := fun ρ => ((P0 ρ ∧ True) ∧ PtBound ρ) ∧ True
  have hGenBr : HOK PGen
      (Comp.bind (genUpToC aeadR (lChainPRG C.F) 1 1 maxSkip jPos (.fst (.snd (.snd (.fst .v0)))) (.snd .v0))
        (Comp.bind (callC (.pair (.pair (.fst (.fst .v1)) (.pair (.fst (.snd (.snd (.fst .v1))))
              (.pair (.fst (.snd (.fst .v1))) (.snd (.snd (.snd (.fst .v1))))))) (.fst .v0))
            (decIdxBody aeadR (lChainPRG C.F) 1 1 mSlot specialDec))
          (.caseOpt .v0 (.ret (.pair .none .v1))
            (Comp.bind (callC (.pair (hsRecvIdx (.fst (.snd .v3))) (.pair (.fst (.snd (.snd (.fst .v3)))) (hsSkipped (.fst .v2))))
                (prependNewSkippedBody aeadR (lChainPRG C.F) 1 1 maxSkip))
              (.ret (.pair (.some (.pair (.fst (.snd (.snd (.fst .v4)))) .v1)) (.pair (withSkippedE (.fst .v3) .v0) (.snd .v3))))))))
      Q0 (((maxSkip + 1) * 1300000 + 2 ^ 20) + ((0 + (360 * sessQueryMaxPub ℓ n + 4000 * ℓ + 2 ^ 28)) + (0 + max 0 ((0 + ((maxSkip + 1) * 512 + 2 ^ 16)) + 0)))) :=
    liftC_bind_hyb_ok idOf K sampL queryM (Qa := QaGen)
      ((genUpToC_ok idOf K sampL queryM hWin hℓ hW maxSkip jPos hSkip hjPos (N := (maxSkip + 1) * u) hNu
        (.fst (.snd (.snd (.fst .v0)))) rfl (.snd .v0) rfl
        (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [PGen, P0, envHd] at hp; exact ⟨trivial, trivial, hp.1.1.1.2.2.2.1.2.2.2.2.2.2.2.1, hp.1.1.1.2.2.2.2⟩)).conseq
        (fun _ h => h)
        (fun ρ s' _ hs' => by
          cases ρ with | cons x _ =>
            dsimp only [QaGen, envHd]; dsimp only [Expr.v0, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hs'
            exact ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1.trans (by ring_nf; exact le_rfl), hs'.2.2.2.2⟩) (by omega))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
        (liftC_callC_noOpE_ok idOf K sampL queryM rfl
          (Qa := fun _ (arg : (Option (Plain ℓ) × ℕ × fig8PubAdT.denote × wireSaltCtT.denote) × (HybHsT ℓ Pt).denote) =>
            arg.1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
            WireSaltCtBound (sessQueryMaxPub ℓ n) arg.1.2.2.2)
          (fun ρ1 hp1 _ => by cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ => simp only [envTl_cons] at hp1; dsimp only [PGen, P0, envHd] at hp1; exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, trivial⟩, hp1.1.1.1.1.1, hp1.1.1.1.1.2.1, hp1.1.1.1.1.2.2.1⟩)
          ((decIdxBody_ok idOf K sampL queryM hWin hPtF hℓ hW mSlot hmSlot specialDec hsDec).conseq (fun _ h => h.2) (fun _ _ _ _ => trivial) le_rfl))
        (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ _ => True)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ2 hp2 _ => by
            cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
              dsimp only [PGen, P0, QaGen, Q0] at hp2 ⊢; simp only [envHd_cons, envTl_cons] at hp2 ⊢
              dsimp only [Expr.v1, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]
              have hs' := hp2.1.1.2; have hst0 := hp2.1.1.1.1.1.1.2.2.2.1
              exact ⟨(fun _ h => by cases h), hybHsOK_of_genUpTo hst0 hs'.1 hs'.2.1 hs'.2.2.2.1 (fun idx hidx => by
                rw [congrArg Prod.snd hs'.2.2.1] at hidx; exact (hst0.2.2.2.2.2.2.2.2 idx hidx).trans (Nat.mul_le_mul_left _ (by omega))), hs'.2.2.2.2⟩))
          (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ (sk' : ℕ → Bool) => ∀ idx, sk' idx = true → idx ≤ (maxSkip + 1) * (u + 1))
            (liftC_callC_noOpE_ok idOf K sampL queryM rfl
              (Qa := fun _ (arg : ℕ × ℕ × (ℕ → Bool)) => arg.1 ≤ (maxSkip + 1) * u ∧ (∀ idx, arg.2.2 idx = true → idx ≤ (maxSkip + 1) * u + (maxSkip + 1)))
              (fun ρ3 hp3 _ => by
                cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
                  dsimp only [PGen, P0, PtBound, QaGen] at hp3; simp only [envHd_cons, envTl_cons] at hp3
                  dsimp only [hsRecvIdx, hsSkipped, Expr.v2, Expr.v3, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
                  simp only [env_get_cons_zero, env_get_cons_succ]
                  exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, hp3.1.1.1.1.1.1.2.2.2.1.2.2.1, fun idx hidx => by
                    rw [congrArg Prod.snd hp3.1.1.2.2.2.1] at hidx; exact (hp3.1.1.1.1.1.1.2.2.2.1.2.2.2.2.2.2.2.2 idx hidx).trans (Nat.le_add_right _ _)⟩)
              ((prependNewSkippedBody_ok idOf K sampL queryM hWin maxSkip ((maxSkip + 1) * u) hSkip hBu).conseq
                (fun _ h => h.2) (fun _ _ _ hsk idx hidx => (hsk idx hidx).trans (by ring_nf; exact le_rfl)) (by omega)))
            (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun _ _ _ => ⟨⟨trivial, trivial⟩, ⟨⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩)
              (fun ρ4 hp4 _ => by
                cases ρ4 with | cons sk' ρ3 => cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons s' ρ0 => cases ρ0 with | cons x _ =>
                  dsimp only [PGen, P0, PtBound, QaGen, Q0] at hp4 ⊢; simp only [envHd_cons, envTl_cons] at hp4 ⊢
                  dsimp only [withSkippedE, Expr.v0, Expr.v1, Expr.v3, Expr.v4, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
                  simp only [env_get_cons_zero, env_get_cons_succ]
                  have hs' := hp4.1.1.1.2; have hst0 := hp4.1.1.1.1.1.1.1.2.2.2.1
                  exact ⟨fun im him => by injection him with him'; subst him'; exact ⟨rfl, hp4.1.1.1.1.1.2⟩,
                    hybHsOK_of_genUpTo hst0 hs'.1 hs'.2.1 hs'.2.2.2.1 hp4.2, hs'.2.2.2.2⟩)))))
  dsimp only [receiveBody]
  apply hybCompOK.weaken_B
  · exact liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := PtBound) (Pt_f := fun _ => True)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun ρ hp _ => ⟨fun hsk => by
        cases ρ with | cons x _ =>
          dsimp only [P0, PtBound, envHd] at hp ⊢
          dsimp only [skippedContainsE, hsSkipped, Expr.v0, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hsk
          exact (hp.2.2.2.1.2.2.2.2.2.2.2.2 x.1.2.2.1 hsk).trans (Nat.mul_le_mul_left (maxSkip + 1) (by omega)), fun _ => trivial⟩))
      (hSkipBr.weaken_B (B' := 360 * sessQueryMaxPub ℓ n + 4000 * ℓ + 2 ^ 29) (by generalize sessQueryMaxPub ℓ n = M; omega))
      (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := PtBound)
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
          (fun ρ hp _ => by
            cases ρ with | cons x _ =>
              dsimp only [P0, envHd] at hp; let rIdx : ℕ := x.2.1.1.1.2.2; have hr : rIdx ≤ (maxSkip + 1) * u := hp.1.2.2.2.1.2.2.1
              exact ⟨⟨trivial, ⟨trivial, hFit1, fits_of_lt_2pow64 hWin (by change rIdx + 1 < 2 ^ 64; omega)⟩⟩, ite_true_left fun _ => ⟨hFitSkip, ⟨⟨trivial, trivial⟩, hFit1⟩⟩⟩)
          (fun ρ hp _ => ⟨fun _ => trivial, fun hfalse => by
            cases ρ with | cons x _ =>
              dsimp only [P0, PtBound, envHd] at hp ⊢
              let iN : ℕ := x.1.2.2.1; let rIdx : ℕ := x.2.1.1.1.2.2; have hr : rIdx ≤ (maxSkip + 1) * u := hp.1.2.2.2.1.2.2.1
              change (if decide (iN < rIdx + 1) = true then true else decide (maxSkip < iN - rIdx - 1)) = false at hfalse
              by_cases hlt : iN < rIdx + 1 <;> simp [hlt] at hfalse; change iN ≤ (maxSkip + 1) * (u + 1); nlinarith⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hp _ => by
          cases ρ with | cons x _ => dsimp only [P0, Q0, envHd, Expr.v0, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hp ⊢; exact ⟨(fun _ h => by cases h), hp.1.1.2.2.2.1.mono (by omega), hp.1.1.2.2.2.2⟩))
        (liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, exprFitsW_isCompromisedE idOf K sampL queryM trivial trivial⟩)
            (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hp _ => by
            cases ρ with | cons x _ => dsimp only [P0, Q0, envHd, Expr.v0, compilePureExpr, Expr.eval, mapPureVar, Env.get] at hp ⊢; exact ⟨(fun _ h => by cases h), hp.1.1.1.2.2.2.1.mono (by omega), hp.1.1.1.2.2.2.2⟩))
          (hGenBr.weaken_B (B' := 360 * sessQueryMaxPub ℓ n + 4000 * ℓ + 2 ^ 35) (by generalize sessQueryMaxPub ℓ n = M; omega))))
  · generalize sessQueryMaxPub ℓ n = M; omega

theorem corruptSenderBody_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u : ℕ) (la : Bool) (hu : u < qR) (hqR : qR < 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (stTy :: Γ)) =>
        HybHsOK ℓ maxSkip qR u (envHd ρ).1 ∧ HybSlotOK (envHd ρ).2)
      (corruptSenderBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ) qR la)
      (fun _ (y : Option (BitVec 256 × ℕ) × (HybStT ℓ Pt).denote) =>
        (∀ ws, y.1 = some ws → ws.2 < 2 ^ 64) ∧
        HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧
        HybSlotOK y.2.2)
      (qR * 1300000 + 2 ^ 20) := by
  dsimp only [corruptSenderBody]
  apply hybCompOK.weaken_B
  · exact hIteT idOf K sampL queryM rfl (fun _ _ _ => trivial)
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t) (fun ρ hp _ => by cases ρ; exact ⟨(fun _ h => nomatch h), hp.1.1.mono (by omega), hp.1.2⟩))
      (hIteT idOf K sampL queryM rfl (fun _ _ _ => trivial)
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t) (fun ρ hp _ => by cases ρ; exact ⟨(fun _ h => nomatch h), hp.1.1.1.mono (by omega), hp.1.1.2⟩))
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun (ρ : EnvH (stTy :: Γ)) (ws' : BitVec 256 × (HybStT ℓ Pt).denote) => ws'.2.1 = (envHd ρ).1 ∧ HybSlotOK ws'.2.2)
          ((senderKeyBody_ok idOf K sampL queryM hWin hℓ hW qR (by omega)).conseq (fun _ h => ⟨h.1.1.1.2.1, h.1.1.2⟩) (fun _ _ _ hy => hy) le_rfl)
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun ρ1 _ _ => by cases ρ1 with | cons _ _r0 => cases _r0 with | cons s _ => dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]; refine ⟨⟨trivial, trivial⟩, ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨⟨trivial, ?_⟩, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, ?_⟩, trivial⟩⟩⟩⟩, trivial⟩⟩ <;> [cases s.1.1.1.2.1 <;> exact trivial; cases s.1.2.2.2.1 <;> exact trivial])
            (fun ρ1 hp1 _ => by
              cases ρ1 with | cons _ _r0 => cases _r0 with | cons s _ =>
                simp only [envHd_cons, envTl_cons] at hp1
                have hst := hp1.1.1.1.1.mono (u₂ := u + 1) (by omega); let lsN : ℕ := s.1.1.1.1.2; have hls : lsN ≤ u + 1 := hst.1
                dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
                simp only [env_get_cons_zero, env_get_cons_succ]
                refine ⟨fun ws hws => by injection hws with hws'; subst hws'; change lsN < 2 ^ 64; omega, ?_, hp1.2.2⟩
                rw [hp1.2.1]
                refine ⟨hst.1, ?_, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2⟩
                cases hcorr : s.1.1.1.2.1 with
                | none => intro c hc; injection hc with hc'; subst hc'; change lsN ≤ qR; omega
                | some c0 => intro c hc; injection hc with hc'; subst hc'; exact hst.2.1 c0 (by simp [hcorr])))))
  · omega

theorem corruptReceiverResumeBody_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR : ℕ) (la : Bool) (hSkip : maxSkip ≤ 25000) (hqR : qR < 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (stTy :: Γ)) =>
        HybHsOK ℓ maxSkip qR qR (envHd ρ).1 ∧ HybSlotOK (envHd ρ).2)
      (corruptReceiverResumeBody (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) (Γ := Γ) maxSkip qR la)
      (fun _ (y : (fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) =>
        (∃ o, y.1 = .inr (.inr (.inl o))) ∧
        (∀ o, y.1 = .inr (.inr (.inl (some o))) →
          o.1.2 < 2 ^ 64 ∧ o.2.2.1 < 2 ^ 64 ∧
          o.2.2.2.length ≤ (maxSkip + 1) * qR ∧ ∀ p ∈ o.2.2.2, p.1 < 2 ^ 64))
      (((maxSkip + 1) * qR + qR) * 1300000 + 2 ^ 20) := by
  have hfB : (maxSkip + 1) * qR < 2 ^ 50 := by nlinarith
  dsimp only [corruptReceiverResumeBody]
  apply hybCompOK.weaken_B
  · exact hIteT idOf K sampL queryM rfl (fun _ _ _ => trivial)
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t) (fun _ _ _ => ⟨⟨none, rfl⟩, fun _ h => nomatch h⟩))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun (ρ : EnvH (stTy :: Γ)) (ws' : BitVec 256 × (HybStT ℓ Pt).denote) => ws'.2.1 = (envHd ρ).1 ∧ HybSlotOK ws'.2.2)
        ((senderKeyBody_ok idOf K sampL queryM hWin hℓ hW qR (by omega)).conseq (fun _ h => ⟨h.1.1.2.1, h.1.2⟩) (fun _ _ _ hy => hy) le_rfl)
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True)
          (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ (c : ℕ) => c ≤ qR)
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => ⟨fun _ => trivial, fun c hc => by
              cases ρ1 with | cons _ _r0 => cases _r0 with | cons _ _ => simp only [envHd_cons, envTl_cons] at hp1; dsimp only [hsCorrAt, Expr.v0, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hc; simp only [env_get_cons_zero] at hc; rw [hp1.2.1] at hc; exact hp1.1.1.1.2.1 c hc⟩))
            (hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial))
            (hOptT idOf K sampL queryM rfl (fun _ _ _ => trivial) (hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial))
              (chainFromC_ok idOf K sampL queryM hWin hℓ hW ((maxSkip + 1) * qR) hfB (.var (.succ .zero)) rfl (.var .zero) rfl
                (.sub (hsRecvIdx (.fst (.snd (.var (.succ (.succ .zero)))))) (.var (.succ .zero))) rfl
                (fun ρ3 hp3 _ => by cases ρ3 with | cons _ _r0 => cases _r0 with | cons c _ => simp only [envHd_cons, envTl_cons] at hp3; let cN : ℕ := c; have hc : cN ≤ qR := hp3.1.2; dsimp only [compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]; simp only [env_get_cons_zero, env_get_cons_succ]; exact ⟨trivial, trivial, ⟨trivial, trivial⟩, by change cN < 2 ^ 50; omega⟩))))
          (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ (D : List (ℕ × BitVec 256)) => D.length ≤ (maxSkip + 1) * qR ∧ ∀ p ∈ D, p.1 < 2 ^ 64)
            (liftC_callC_noOpE_ok idOf K sampL queryM rfl (Qa := fun _ _ => True) (fun _ _ _ => ⟨trivial, trivial⟩)
              ((corruptReceiverDBody_ok idOf K sampL queryM hWin maxSkip qR hfB).conseq (fun _ _ => trivial) (fun _ _ _ hy => hy) le_rfl))
            (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t)
              (fun ρ3 hp3 _ => by
                cases ρ3 with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _r2 => cases _r2 with | cons s _ =>
                  simp only [envHd_cons, envTl_cons] at hp3
                  have hst := hp3.1.1.1.1.1; let lsN : ℕ := s.1.1.1.1.2; let rvN : ℕ := s.1.1.1.2.2; have hls : lsN ≤ qR := hst.1; have hrv : rvN ≤ (maxSkip + 1) * qR := hst.2.2.1
                  dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, Expr.v0, Expr.v1, Expr.v2, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
                  simp only [env_get_cons_zero, env_get_cons_succ]; rw [hp3.1.1.2.1]
                  refine ⟨⟨some _, rfl⟩, fun o ho => ?_⟩
                  injection ho with ho'; injection ho' with ho''; injection ho'' with ho3; injection ho3 with ho4; subst ho4
                  exact ⟨by change lsN < 2 ^ 64; omega, by change rvN < 2 ^ 64; omega, hp3.2.1, hp3.2.2⟩)))))
  · omega

private theorem hybHsOK_removeFromTransit_mkHS (hWin : RAMWordWindow w)
    {maxSkip qR u : ℕ} (hqR64 : qR < 2 ^ 64) {Γ' : List (Ty (HSig0 Pt ℓ))}
    (stE : HExpr Γ' hsTy) (endE winE lfE : HExpr Γ' .bool) (iE idxE : HExpr Γ' .nat) (ρ : EnvH Γ')
    (hst : HybHsOK ℓ maxSkip qR (u + 1) ((compilePureExpr MB stE).eval ρ))
    (hi60 : (compilePureExpr MB iE).eval ρ < 2 ^ 60) (hiLe : (compilePureExpr MB iE).eval ρ ≤ (maxSkip + 1) * (u + 1))
    (hfSt : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB stE) ρ) (hfI : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB iE) ρ)
    (hfIdx : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB idxE) ρ) (hfEnd : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB endE) ρ)
    (hfWin : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB winE) ρ) (hfLf : exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB lfE) ρ) :
    let stUpdE : HExpr Γ' hsTy := mkHS (hsB stE) (hsLastSent stE) (hsCorrAt stE) (maxNatE (hsRecvIdx stE) iE)
      endE winE lfE (hsInTransit stE) (hsChalls stE) (hsNKeys stE) (hsKeysT stE) (hsCorrKey stE) (hsSkipped stE)
    exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (removeFromTransitE qR stUpdE idxE)) ρ ∧
    HybHsOK ℓ maxSkip qR (u + 1) ((compilePureExpr MB (removeFromTransitE qR stUpdE idxE)).eval ρ) := by
  intro stUpdE
  have hMax := exprFitsW_maxNatE idOf K sampL queryM hWin (a := hsRecvIdx stE) (b := iE) (ρ := ρ) hfSt hfI hi60
  have hRem := exprFitsW_removeFromTransitE idOf K sampL queryM hWin qR hqR64 (st := stUpdE) (i := idxE) (ρ := ρ)
    ⟨⟨⟨⟨hfSt, hfSt⟩, ⟨hfSt, hMax.1⟩⟩, ⟨hfEnd, ⟨hfWin, hfLf⟩⟩⟩, ⟨⟨hfSt, hfSt⟩, ⟨⟨hfSt, hfSt⟩, ⟨hfSt, hfSt⟩⟩⟩⟩ hfIdx
  have hMeta := (congrArg Prod.fst hRem.2.1).trans (compilePureExpr_mkHS_meta idOf K sampL queryM _ _ _ _ _ _ _ _ _ _ _ _ _ ρ)
  have hKeys := hRem.2.2.1.trans (compilePureExpr_mkHS_keys idOf K sampL queryM _ _ _ _ _ _ _ _ _ _ _ _ _ ρ)
  exact ⟨hRem.1, by rw [congrArg (fun p => p.1.2) hMeta]; exact hst.1, by rw [congrArg (fun p => p.2.1) hMeta]; exact hst.2.1,
    by rw [congrArg (fun p => p.2.2) hMeta]; exact hMax.2 _ hst.2.2.1 hiLe, hRem.2.2.2.1.trans hst.2.2.2.1,
    fun r0 hr0 => hst.2.2.2.2.1 r0 (hRem.2.2.2.2.1 r0 hr0), hRem.2.2.2.2.2.1.trans hst.2.2.2.2.2.1,
    fun idx hidx => hst.2.2.2.2.2.2.1 idx (hRem.2.2.2.2.2.2 idx hidx),
    by rw [congrArg (fun p => p.1.1) hKeys]; exact hst.2.2.2.2.2.2.2.1, by rw [congrArg (fun p => p.2.2) hKeys]; exact hst.2.2.2.2.2.2.2.2⟩

private theorem trChBody_ok (isCh : Bool) (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u jPos mSlot : ℕ) (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdeal : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → HOK P (sampleIdeal ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ {P : EnvH Δ → Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) → HOK P (sEnc iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    match isCh with
    | false => HOK (fun ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (Ty.base FSort.msg)) stTy :: Γ) => (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧ HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
        (transmitBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc)
        (fun _ (y : Option (ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) => (∀ ic, y.1 = some ic →
          ic.1 < 2 ^ 64 ∧ ic.2.1.1.length ≤ 6 * ℓ + 2 ^ 20) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧
          HybSlotOK y.2.2) (2 ^ 46)
    | true => HOK (fun ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (.prod (Ty.base FSort.msg) (Ty.base FSort.msg))) stTy :: Γ) => (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧ HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
        (challengeBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc)
        (fun _ (y : Option (ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) => (∀ ic, y.1 = some ic → ic.1 < 2 ^ 64 ∧ ic.2.1.1.length ≤ 6 * ℓ + 2 ^ 20) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2) (2 ^ 46) := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hNu : (maxSkip + 1) * u + (maxSkip + 1) < 2 ^ 60 := by nlinarith
  cases isCh <;> (
    dsimp only [transmitBody, challengeBody]
    apply hybCompOK.weaken_B
    · refine hIteT idOf K sampL queryM (Bt := 0) (Bf := ((maxSkip + 1) * 1300000 + 64) + ((0 + 2 ^ 45) + 0)) rfl
        (fun ρ _ _ => by first | exact trivial | (cases ρ with | cons x _ => dsimp only [isSomeE, hsCorrAt, Expr.v0, compilePureExpr, mkHybMacroBundle, exprFitsW, Expr.eval, mapPureVar]; simp only [env_get_cons_zero]; exact ⟨trivial, ite_true_left fun _ => ⟨trivial, by cases x.2.1.1.1.2.1 <;> exact trivial⟩⟩))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by triv_t) (fun ρ hp _ => by cases ρ; simp only [envHd_cons] at hp; dsimp only [Expr.v0, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]; simp only [env_get_cons_zero]; exact ⟨(fun _ h => nomatch h), hp.1.2.1.mono (by omega), hp.1.2.2⟩))
        ?_
      refine liftC_bind_hyb_ok idOf K sampL queryM (Γ := .prod (.prod (Ty.base FSort.ad) _) stTy :: Γ) (Qa := fun ρ (s' : (HybStT ℓ Pt).denote) =>
          s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧ s'.1.2.2.2 = (envHd ρ).2.1.2.2.2 ∧ s'.1.2.2.1.1 ≤ (maxSkip + 1) * (u + 1) ∧ HybSlotOK s'.2)
        ((genUpToC_ok idOf K sampL queryM hWin hℓ hW maxSkip jPos hSkip hjPos (N :=
          (maxSkip + 1) * u) hNu (.add (hsLastSent (.fst (.snd .v0))) (.nat 1)) rfl (.snd .v0) rfl
          (fun ρ hp _ => by cases ρ with | cons x _ => simp only [envHd_cons] at hp; let lsN : ℕ := x.2.1.1.1.1.2; have hls : lsN ≤ u := hp.1.2.1.1; exact ⟨⟨trivial, hFit1, fits_of_lt_2pow64 hWin (by change lsN + 1 < 2 ^ 64; omega)⟩, trivial, hp.1.2.1.2.2.2.2.2.2.2.1, hp.1.2.2⟩)).conseq
          (fun _ h => h) (fun ρ _ _ hs' => by cases ρ; simp only [envHd_cons]; dsimp only [Expr.v0, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hs'; simp only [env_get_cons_zero] at hs'; exact ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1.trans (by ring_nf; exact le_rfl), hs'.2.2.2.2⟩) le_rfl)
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ (ct : wireSaltCtT.denote) => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct)
          (liftC_callC_noOpE_ok idOf K sampL queryM rfl (Qa :=
            fun _ (arg : (ℕ × fig8PubAdT.denote × Plain ℓ) × (HybHsT ℓ Pt).denote) => arg.1.1 < 2 ^ 60 ∧
            (BitCodec.encode (fig8PubAdOfV arg.1.2.1)).length ≤ sessSendMaxPub ℓ)
            (fun ρ1 hp1 _ => by
              cases ρ1 with | cons _ _r0 => cases _r0 with | cons x _ =>
                simp only [envHd_cons, envTl_cons] at hp1; let lsN : ℕ := x.2.1.1.1.1.2; have hls : lsN ≤ u := hp1.1.1.2.1.1
                dsimp only [hsLastSent, hsB, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW, Expr.eval, mapPureVar]
                simp only [env_get_cons_zero, env_get_cons_succ]
                have hls1 : Fits w (lsN + 1) := fits_of_lt_2pow64 hWin (by omega)
                exact ⟨by first | exact ⟨⟨⟨trivial, hFit1, hls1⟩, trivial⟩, trivial⟩ | exact ⟨⟨⟨trivial, hFit1, hls1⟩, ⟨trivial, trivial, ite_true_left fun _ => trivial⟩⟩, trivial⟩, by change lsN + 1 < 2 ^ 60; omega, hp1.1.1.1⟩)
            ((encIdxBody_ok idOf K sampL queryM hWin hPtF hℓ hW mSlot hmSlot sampleIdeal specialEnc hIdeal hsEnc).conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
            (fun ρ2 hp2 _ => by
              cases ρ2 with | cons _ _r0 => cases _r0 with | cons s' _r1 => cases _r1 with | cons x _ =>
                simp only [envHd_cons, envTl_cons] at hp2; have hst0 := hp2.1.1.1.2.1; have hs' := hp2.1.2; let lsN : ℕ := x.2.1.1.1.1.2; have hls : lsN ≤ u := hst0.1
                have hls1 : Fits w (lsN + 1) := fits_of_lt_2pow64 hWin (by omega)
                have hlenT : s'.1.2.1.1.length ≤ u := by rw [hs'.2.1]; exact hst0.2.2.2.1
                have hlenT1 : Fits w (s'.1.2.1.1.length + 1) := fits_of_lt_2pow64 hWin (by omega)
                have hlenC : s'.1.2.1.2.length ≤ u := by rw [hs'.2.1]; exact hst0.2.2.2.2.2.1
                have hlenC1 : Fits w (s'.1.2.1.2.length + 1) := fits_of_lt_2pow64 hWin (by omega)
                dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, Expr.v0, Expr.v1, Expr.v2, compilePureExpr, mkHybMacroBundle, exprFitsW, Expr.eval, mapPureVar]
                simp only [env_get_cons_zero, env_get_cons_succ]
                first
                | exact ⟨⟨⟨trivial, hFit1, hls1⟩, trivial⟩, ⟨⟨⟨⟨⟨trivial, ⟨trivial, hFit1, hls1⟩⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨⟨⟨⟨⟨trivial, hFit1, hls1⟩, ⟨trivial, ⟨trivial, ⟨trivial, hFit1, hls1⟩, trivial⟩⟩⟩, trivial, hlenT1⟩, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩
                | exact ⟨⟨⟨trivial, hFit1, hls1⟩, trivial⟩, ⟨⟨⟨⟨⟨trivial, ⟨trivial, hFit1, hls1⟩⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨⟨⟨⟨⟨trivial, hFit1, hls1⟩, ⟨trivial, ⟨⟨trivial, ite_true_left fun _ => trivial⟩, ⟨trivial, hFit1, hls1⟩, trivial⟩⟩⟩, trivial, hlenT1⟩, ⟨⟨trivial, hFit1, hls1⟩, trivial, hlenC1⟩⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩)
            (fun ρ2 hp2 _ => by
              cases ρ2 with | cons _ _r0 => cases _r0 with | cons s' _r1 => cases _r1 with | cons x _ =>
                simp only [envHd_cons, envTl_cons] at hp2; have hst0 := hp2.1.1.1.2.1; have hs' := hp2.1.2; let lsN : ℕ := x.2.1.1.1.1.2; have hls : lsN ≤ u := hst0.1
                have hmul := Nat.mul_le_mul_left (maxSkip + 1) (Nat.le_succ u); have hlsMu : lsN + 1 ≤ qR := by omega
                dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, Expr.v0, Expr.v1, Expr.v2, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar]
                simp only [env_get_cons_zero, env_get_cons_succ]
                refine ⟨fun ic hic => by injection hic with hic'; subst hic'; exact ⟨by change lsN + 1 < 2 ^ 64; omega, wireSaltCtBound_slotEnc_ser_le hp2.2⟩,
                  ⟨by change lsN + 1 ≤ u + 1; omega, by rw [hs'.1]; exact hst0.2.1, by rw [hs'.1]; exact hst0.2.2.1.trans hmul,
                   by rw [List.length_cons, hs'.2.1]; exact Nat.succ_le_succ hst0.2.2.2.1,
                   fun r hr => by rcases List.mem_cons.mp hr with rfl | hr' <;> [exact ⟨hlsMu, slotAdBound_of_pub_enc_len 0 x.1.1 hp2.1.1.1.1, rfl, hp2.2⟩; (rw [hs'.2.1] at hr'; exact hst0.2.2.2.2.1 r hr')],
                   ?_, ?_, hs'.2.2.2.1, fun idx hidx => by dsimp only at hidx; rw [congrArg Prod.snd hs'.2.2.1] at hidx; exact (hst0.2.2.2.2.2.2.2.2 idx hidx).trans hmul⟩,
                  hs'.2.2.2.2⟩
                · first | (rw [hs'.2.1]; exact hst0.2.2.2.2.2.1.trans (by omega)) | (rw [List.length_cons, hs'.2.1]; exact Nat.succ_le_succ hst0.2.2.2.2.2.1)
                · first | (rw [hs'.2.1]; exact hst0.2.2.2.2.2.2.1) | (intro idx hidx; rcases List.mem_cons.mp hidx with rfl | hidx' <;> [exact hlsMu; (rw [hs'.2.1] at hidx'; exact hst0.2.2.2.2.2.2.1 idx hidx')]))))
    · clear * - hSkip; omega)

theorem transmitBody_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u jPos mSlot : ℕ)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdeal : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → HOK P (sampleIdeal ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ {P : EnvH Δ → Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) → HOK P (sEnc iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (Ty.base FSort.msg)) stTy :: Γ) =>
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧
        HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
      (transmitBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc)
      (fun _ (y : Option (ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) =>
        (∀ ic, y.1 = some ic → ic.1 < 2 ^ 64 ∧ ic.2.1.1.length ≤ 6 * ℓ + 2 ^ 20) ∧
        HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2) (2 ^ 46) :=
  trChBody_ok idOf K sampL queryM false hWin hPtF hℓ hW maxSkip qR u jPos mSlot hSkip hu hqR hjPos hmSlot sampleIdeal specialEnc hIdeal hsEnc

theorem challengeBody_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u jPos mSlot : ℕ)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdeal : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → HOK P (sampleIdeal ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ {P : EnvH Δ → Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) → HOK P (sEnc iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (.prod (Ty.base FSort.msg) (Ty.base FSort.msg))) stTy :: Γ) =>
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧
        HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
      (challengeBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc)
      (fun _ (y : Option (ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) =>
        (∀ ic, y.1 = some ic → ic.1 < 2 ^ 64 ∧ ic.2.1.1.length ≤ 6 * ℓ + 2 ^ 20) ∧
        HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2) (2 ^ 46) :=
  trChBody_ok idOf K sampL queryM true hWin hPtF hℓ hW maxSkip qR u jPos mSlot hSkip hu hqR hjPos hmSlot sampleIdeal specialEnc hIdeal hsEnc

private theorem deliverSomeBr_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u : ℕ) (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    let inTy : Ty (HSig0 Pt ℓ) := .prod (.prod (.base .ad) (.prod .nat (.base .ct))) stTy
    let rcTy : Ty (HSig0 Pt ℓ) := recTy
    let resTy : Ty (HSig0 Pt ℓ) := .prod (.opt (.prod .nat (.base .msg))) stTy
    let imTy : Ty (HSig0 Pt ℓ) := .prod .nat (.base .msg)
    HOK
      (fun ρ3 : EnvH (imTy :: resTy :: rcTy :: inTy :: Γ) =>
        ((((((envHd (envTl (envTl (envTl ρ3)))).1.2.1 < 2 ^ 60 ∧
              (BitCodec.encode (fig8PubAdOfV (envHd (envTl (envTl (envTl ρ3)))).1.1)).length ≤ sessQueryMaxPub ℓ n ∧
              WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd (envTl (envTl (envTl ρ3)))).1.2.2 ∧
              HybHsOK ℓ maxSkip qR u (envHd (envTl (envTl (envTl ρ3)))).2.1 ∧
              HybSlotOK (envHd (envTl (envTl (envTl ρ3)))).2.2) ∧ True) ∧
            HybRecOK ℓ qR (envHd (envTl (envTl ρ3)))) ∧
          ((∀ im, (envHd (envTl ρ3)).1 = some im → im.1 ≤ (maxSkip + 1) * (u + 1)) ∧
            HybHsOK ℓ maxSkip qR (u + 1) (envHd (envTl ρ3)).2.1 ∧ HybSlotOK (envHd (envTl ρ3)).2.2)) ∧
        (envHd ρ3).1 ≤ (maxSkip + 1) * (u + 1)))
      (.ret (.pair (.some ((.inr (.pair (.fst (.var .zero))
          (.ite (challsContainsE qR (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (recIdx (.var (.succ (.succ .zero)))))
            .none (.some (.snd (.var .zero))))) : Expr _ _ (.sum .unit _))))
        (.pair (removeFromTransitE qR
            (mkHS (hsB (.fst (.snd (.var (.succ .zero))))) (hsLastSent (.fst (.snd (.var (.succ .zero)))))
              (hsCorrAt (.fst (.snd (.var (.succ .zero))))) (maxNatE (hsRecvIdx (.fst (.snd (.var (.succ .zero))))) (.fst (.var .zero)))
              (hsEnded (.fst (.snd (.var (.succ .zero)))))
              (orE (hsWin (.fst (.snd (.var (.succ .zero)))))
                (.and (.and (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (recIdx (.var (.succ (.succ .zero))))))
                    (.lt (recIdx (.var (.succ (.succ .zero))))
                      (.add (.add (hsRecvIdx (.fst (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat maxSkip)) (.nat 2))))
                  (orE (.not (.eqN (.fst (.var .zero)) (recIdx (.var (.succ (.succ .zero))))))
                    (.not (CryptoGames.FSAEAD.Thm5.Costed.eqME aeadR (lChainPRG C.F) 1 1
                      (.pair (.snd (.var .zero)) (recMsg (.var (.succ (.succ .zero))))))))))
              (hsLf (.fst (.snd (.var (.succ .zero))))) (hsInTransit (.fst (.snd (.var (.succ .zero)))))
              (hsChalls (.fst (.snd (.var (.succ .zero))))) (hsNKeys (.fst (.snd (.var (.succ .zero)))))
              (hsKeysT (.fst (.snd (.var (.succ .zero))))) (hsCorrKey (.fst (.snd (.var (.succ .zero)))))
              (hsSkipped (.fst (.snd (.var (.succ .zero))))))
            (recIdx (.var (.succ (.succ .zero))))) (.snd (.snd (.var (.succ .zero)))))))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (Plain ℓ))) × (HybStT ℓ Pt).denote) =>
        (∀ io, y.1 = some (.inr io) → io.1 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2)
      (200 * ℓ + 2 ^ 18) := by
  have hqR64 : qR < 2 ^ 64 := by omega
  have hNu : (maxSkip + 1) * (u + 1) < 2 ^ 60 := by
    have := Nat.mul_le_mul (show maxSkip + 1 ≤ 25001 by omega) (show u + 1 ≤ 2 ^ 32 by omega); omega
  have hFitSkip : Fits w maxSkip := fits_of_lt_2pow64 hWin (by omega)
  have hFit2 : Fits w 2 := fits_of_lt_2pow64 hWin (by decide)
  intro inTy rcTy resTy imTy
  let winE : Expr (HOps0 C ℓ encT idOf) (imTy :: resTy :: rcTy :: inTy :: Γ) .bool :=
    orE (hsWin (.fst (.snd (.var (.succ .zero)))))
      (.and (.and (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (recIdx (.var (.succ (.succ .zero))))))
          (.lt (recIdx (.var (.succ (.succ .zero))))
            (.add (.add (hsRecvIdx (.fst (.snd (.var (.succ (.succ (.succ .zero))))))) (.nat maxSkip)) (.nat 2))))
        (orE (.not (.eqN (.fst (.var .zero)) (recIdx (.var (.succ (.succ .zero))))))
          (.not (CryptoGames.FSAEAD.Thm5.Costed.eqME aeadR (lChainPRG C.F) 1 1
            (.pair (.snd (.var .zero)) (recMsg (.var (.succ (.succ .zero)))))))))
  let stUpdE : Expr (HOps0 C ℓ encT idOf) (imTy :: resTy :: rcTy :: inTy :: Γ) hsTy :=
    mkHS (hsB (.fst (.snd (.var (.succ .zero))))) (hsLastSent (.fst (.snd (.var (.succ .zero)))))
      (hsCorrAt (.fst (.snd (.var (.succ .zero))))) (maxNatE (hsRecvIdx (.fst (.snd (.var (.succ .zero))))) (.fst (.var .zero)))
      (hsEnded (.fst (.snd (.var (.succ .zero))))) winE (hsLf (.fst (.snd (.var (.succ .zero)))))
      (hsInTransit (.fst (.snd (.var (.succ .zero))))) (hsChalls (.fst (.snd (.var (.succ .zero)))))
      (hsNKeys (.fst (.snd (.var (.succ .zero))))) (hsKeysT (.fst (.snd (.var (.succ .zero)))))
      (hsCorrKey (.fst (.snd (.var (.succ .zero))))) (hsSkipped (.fst (.snd (.var (.succ .zero)))))
  have hStep : ∀ (im : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) imTy).denote)
      (res : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) resTy).denote)
      (r : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) rcTy).denote)
      (x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) inTy).denote) (ρt : EnvH Γ),
      let ρCur : EnvH (imTy :: resTy :: rcTy :: inTy :: Γ) := .cons im (.cons res (.cons r (.cons x ρt)))
      EnvFitsW w (aEnc ℓ Pt) ρCur → HybHsOK ℓ maxSkip qR u x.2.1 → HybHsOK ℓ maxSkip qR (u + 1) res.2.1 →
      im.1 ≤ (maxSkip + 1) * (u + 1) →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (removeFromTransitE qR stUpdE (recIdx (.var (.succ (.succ .zero)))))) ρCur ∧
      HybHsOK ℓ maxSkip qR (u + 1) ((compilePureExpr MB (removeFromTransitE qR stUpdE (recIdx (.var (.succ (.succ .zero)))))).eval ρCur) := by
    intro im res r x ρt ρCur hρ3 hstX hst hi'
    have hrv : x.2.1.1.1.2.2 ≤ (maxSkip + 1) * u := hstX.2.2.1
    have hEqM := exprFitsWork_eqME idOf K sampL queryM hWin hℓ hW (Γ := imTy :: resTy :: rcTy :: inTy :: Γ)
      (.snd (.var .zero)) (recMsg (.var (.succ (.succ .zero)))) rfl rfl hρ3 trivial trivial
    have hComp := exprFitsW_isCompromisedE idOf K sampL queryM (Γ := imTy :: resTy :: rcTy :: inTy :: Γ)
      (st := .fst (.snd (.var (.succ (.succ (.succ .zero)))))) (i := recIdx (.var (.succ (.succ .zero)))) (ρ := ρCur) trivial trivial
    exact hybHsOK_removeFromTransit_mkHS idOf K sampL queryM hWin hqR64
      (.fst (.snd (.var (.succ .zero)))) (hsEnded (.fst (.snd (.var (.succ .zero))))) winE
      (hsLf (.fst (.snd (.var (.succ .zero))))) (.fst (.var .zero)) (recIdx (.var (.succ (.succ .zero)))) ρCur
      hst (Nat.lt_of_le_of_lt hi' hNu) hi' trivial trivial trivial trivial
      ⟨trivial, ite_true_left fun _ => by
        let rIdx : ℕ := x.2.1.1.1.2.2; have hr : rIdx ≤ (maxSkip + 1) * u := hstX.2.2.1
        have hmu : (maxSkip + 1) * u ≤ (maxSkip + 1) * (u + 1) := Nat.mul_le_mul_left _ (Nat.le_succ u)
        exact ⟨⟨hComp, ⟨trivial, ⟨⟨trivial, hFitSkip, fits_of_lt_2pow64 hWin (by change rIdx + maxSkip < 2 ^ 64; omega)⟩, hFit2, fits_of_lt_2pow64 hWin (by change rIdx + maxSkip + 2 < 2 ^ 64; omega)⟩⟩⟩, ⟨⟨trivial, trivial⟩, ite_true_left fun _ => hEqM.1⟩⟩⟩ trivial
  refine liftC_ret_hyb_ok idOf K sampL queryM (K.liftE_ret_of_qFree ?_ ?_ ?_ ?_)
  · dsimp only [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped,
      orE, maxNatE, removeFromTransitE, callE, challsContainsE, challsContainsBody, recIdx, recMsg, compilePureExpr, qFree]
    rw [qFree_of_noOpE K.tbl (noOpE_compilePureExpr MB (e := removeFromTransitBody qR) rfl),
      qFree_of_noOpE K.tbl (noOpE_compilePureExpr MB (e := isCompromisedE (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (.fst (.var (.succ (.succ .zero))))) rfl)]
    dsimp only [CryptoGames.FSAEAD.Thm5.Costed.eqME, HOps0, Ops.sum, prgOps, otccaOps, Sum.elim, mkHybMacroBundle, hybOpMacro, compilePureExpr, qFree, Expr.wkTop1]
    rw [qFree_renameM]; rfl
  · intro ρ3 hp3 hρ3
    cases ρ3 with | cons im ρ2 => cases ρ2 with | cons res ρ1 => cases ρ1 with | cons r ρb => cases ρb with | cons x ρt =>
      simp only [envHd_cons, envTl_cons] at hp3
      have hChC := exprFitsW_challsContainsE idOf K sampL queryM hWin qR hqR64 (Γ := imTy :: resTy :: rcTy :: inTy :: Γ)
        (st := .fst (.snd (.var (.succ (.succ (.succ .zero)))))) (i :=
          recIdx (.var (.succ (.succ .zero)))) (ρ := .cons im (.cons res (.cons r (.cons x ρt)))) trivial trivial
      exact ⟨⟨trivial, ⟨hChC, ite_true_left fun _ => trivial⟩⟩, ⟨(hStep im res r x ρt hρ3 hp3.1.1.1.1.2.2.2.1 hp3.1.2.2.1 hp3.2).1, trivial⟩⟩
  · intro ρ3 hp3 hρ3
    cases ρ3 with | cons im ρ2 => cases ρ2 with | cons res ρ1 => cases ρ1 with | cons r ρb => cases ρb with | cons x ρt =>
      simp only [envHd_cons, envTl_cons] at hp3
      have hS := hStep im res r x ρt hρ3 hp3.1.1.1.1.2.2.2.1 hp3.1.2.2.1 hp3.2
      rw [compilePureExpr_pair_eval, compilePureExpr_pair_eval]
      refine ⟨fun io hio => by
          rw [compilePureExpr_some_eval, compilePureExpr_inr_eval, compilePureExpr_pair_eval] at hio
          rcases Sum.inr.inj (Option.some.inj hio) with rfl; exact Nat.lt_trans (Nat.lt_of_le_of_lt hp3.2 hNu) (by decide),
        hS.2, by dsimp only [compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]; exact hp3.1.2.2.2⟩
  · intro ρ3 _ hρ3
    cases ρ3 with | cons im ρ2 => cases ρ2 with | cons res ρ1 => cases ρ1 with | cons r ρb => cases ρb with | cons x ρt =>
      let ρCur : EnvH (imTy :: resTy :: rcTy :: inTy :: Γ) := .cons im (.cons res (.cons r (.cons x ρt)))
      have hEqM := exprFitsWork_eqME idOf K sampL queryM hWin hℓ hW (Γ := imTy :: resTy :: rcTy :: inTy :: Γ)
        (.snd (.var .zero)) (recMsg (.var (.succ (.succ .zero)))) rfl rfl hρ3 trivial trivial
      have hEqMW : exprWork (fsSiteOpX ℓ Pt C encT w)
          (compilePureExpr MB (CryptoGames.FSAEAD.Thm5.Costed.eqME aeadR (lChainPRG C.F) 1 1
            (.pair (.snd (.var .zero)) (recMsg (.var (.succ (.succ .zero))))))) ρCur ≤ 200 * ℓ + 2 ^ 16 := hEqM.2
      let leftE : Expr (HOps0 C ℓ encT idOf) (imTy :: resTy :: rcTy :: inTy :: Γ) (.opt (.sum .unit (.prod .nat (.opt (Ty.base FSort.msg))))) :=
        .some (.inr (.pair (.fst (.var .zero)) (.ite (challsContainsE qR (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (recIdx (.var (.succ (.succ .zero))))) .none (.some (.snd (.var .zero))))))
      have hLeftW : exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB leftE) ρCur = 0 := exprWork_of_noOpE _ ρCur (noOpE_compilePureExpr MB rfl)
      have hRemW : exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB (removeFromTransitBody (O := HOps0 C ℓ encT idOf) (Γ := imTy :: resTy :: rcTy :: inTy :: Γ) qR))
          (.cons ((compilePureExpr MB (.pair stUpdE (recIdx (.var (.succ (.succ .zero)))))).eval ρCur) ρCur) = 0 := exprWork_of_noOpE _ _ (noOpE_compilePureExpr MB rfl)
      have hCompW : exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB (isCompromisedE (O := HOps0 C ℓ encT idOf) (Γ := imTy :: resTy :: rcTy :: inTy :: Γ)
          (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (recIdx (.var (.succ (.succ .zero)))))) ρCur = 0 := exprWork_of_noOpE _ ρCur (noOpE_compilePureExpr MB rfl)
      have hWinW : exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB winE) ρCur ≤ 200 * ℓ + 2 ^ 17 := by
        change 0 + max 0 ((exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB (isCompromisedE (.fst (.snd (.var (.succ (.succ (.succ .zero)))))) (recIdx (.var (.succ (.succ .zero)))))) ρCur + (0 + ((0 + 0) + 0))) +
          (0 + max 0 (exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB (CryptoGames.FSAEAD.Thm5.Costed.eqME aeadR (lChainPRG C.F) 1 1 (.pair (.snd (.var .zero)) (recMsg (.var (.succ (.succ .zero))))))) ρCur))) ≤ _
        omega
      change exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB leftE) ρCur +
        (((((((0 + 0) + (0 + (0 + (0 + 0) + max 0 0))) + (0 + (exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB winE) ρCur + 0))) + ((0 + 0) + ((0 + 0) + (0 + 0)))) + 0) +
          exprWork (fsSiteOpX ℓ Pt C encT w) (compilePureExpr MB (removeFromTransitBody (O := HOps0 C ℓ encT idOf) (Γ := imTy :: resTy :: rcTy :: inTy :: Γ) qR))
            (.cons ((compilePureExpr MB (.pair stUpdE (recIdx (.var (.succ (.succ .zero)))))).eval ρCur) ρCur)) + 0) ≤ _
      omega

theorem deliverBody_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u jPos mSlot : ℕ) (la : Bool)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      HComp Δ (.opt (.base .msg)))) (hsDec : ∀ sDec, specialDec = some sDec → ∀ {Δ}
      (iae : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), noOpE iae = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAEFit iae ρ) → HOK P (sDec iae)
      (fun _ _ => True) (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct))) stTy :: Γ) =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessQueryMaxPub ℓ n ∧
        WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2 ∧
        HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
      (deliverBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip qR jPos mSlot la specialDec)
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (Plain ℓ))) × (HybStT ℓ Pt).denote) =>
        (∀ io, y.1 = some (.inr io) → io.1 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2)
      (qR * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 36)) := by
  have hqR64 : qR < 2 ^ 64 := by omega
  have hmax : sessQueryMaxPub ℓ n ≤ sessQueryMaxSlot ℓ n := by dsimp only [sessQueryMaxPub, sessQueryMaxSlot]; omega
  have hFitSkip : Fits w maxSkip := fits_of_lt_2pow64 hWin (by omega)
  have hFit2 : Fits w 2 := fits_of_lt_2pow64 hWin (by decide)
  let inTy : Ty (HSig0 Pt ℓ) := .prod (.prod (.base .ad) (.prod .nat (.base .ct))) stTy
  let rcTy : Ty (HSig0 Pt ℓ) := recTy
  let resTy : Ty (HSig0 Pt ℓ) := .prod (.opt (.prod .nat (.base .msg))) stTy
  let PIn : EnvH (inTy :: Γ) → Prop := fun ρ => (envHd ρ).1.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessQueryMaxPub ℓ n ∧
    WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2 ∧ HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2
  let QOut : EnvH (inTy :: Γ) → Option (Unit ⊕ (ℕ × Option (Plain ℓ))) × (HybStT ℓ Pt).denote → Prop := fun _ y =>
    (∀ io, y.1 = some (.inr io) → io.1 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2
  let QaRes : EnvH (rcTy :: inTy :: Γ) → Option (ℕ × Plain ℓ) × (HybStT ℓ Pt).denote → Prop := fun _ res =>
    (∀ im, res.1 = some im → im.1 ≤ (maxSkip + 1) * (u + 1)) ∧ HybHsOK ℓ maxSkip qR (u + 1) res.2.1 ∧ HybSlotOK res.2.2
  dsimp only [deliverBody]
  apply hybCompOK.weaken_B
  · exact liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hp _ => by
        cases ρ with | cons x _ => have hp0 := hp.1; dsimp only [PIn, envHd] at hp0; dsimp only [QOut, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]; exact ⟨(fun _ h => by cases h), hp0.2.2.2.1.mono (Nat.le_succ u), hp0.2.2.2.2⟩))
      (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ r => HybRecOK ℓ qR r)
        ((findInTransitE_ok idOf K sampL queryM hWin hPtF hℓ hW qR hqR64 (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl
          (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [PIn, envHd] at hp; exact ⟨trivial, trivial, hp.1.2.2.2.1.2.2.2.2.1, fig8PubAdBound_mono hmax (fig8PubAdBound_of_enc_len _ hp.1.2.1), wireSaltCtBound_mono hmax hp.1.2.2.1⟩)).conseq
          (fun _ h => h) (fun _ _ _ hy => ⟨fun _ => trivial, hy⟩) le_rfl)
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hp _ => by
          cases ρ with | cons x _ => have hp0 := hp.1.1; dsimp only [PIn, envHd] at hp0; dsimp only [QOut, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]; exact ⟨(fun _ h => by cases h), hp0.2.2.2.1.mono (Nat.le_succ u), hp0.2.2.2.2⟩))
        (liftC_bind_hyb_ok idOf K sampL queryM (Qa := QaRes)
          (liftC_callC_noOpE_ok idOf K sampL queryM rfl
            (Qa := fun _ (arg : (Option (Plain ℓ) × fig8PubAdT.denote × ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) =>
              arg.1.2.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
              WireSaltCtBound (sessQueryMaxPub ℓ n) arg.1.2.2.2 ∧ HybHsOK ℓ maxSkip qR u arg.2.1 ∧ HybSlotOK arg.2.2)
            (fun ρ1 hp1 _ => by cases ρ1 with | cons r ρ0 => cases ρ0 with | cons x _ => dsimp only [PIn, envHd, envTl] at hp1; exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hp1.1.1.1, hp1.1.1.2.1, hp1.1.1.2.2.1, hp1.1.1.2.2.2.1, hp1.1.1.2.2.2.2⟩)
            ((receiveBody_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR u jPos mSlot la hSkip hu hqR hjPos hmSlot specialDec hsDec).conseq
              (fun _ h => h.2) (fun _ _ _ hy => ⟨fun im him => (hy.1 im him).2, hy.2⟩) le_rfl))
          (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ (im : ℕ × Plain ℓ) => im.1 ≤ (maxSkip + 1) * (u + 1))
            (Bs := 200 * ℓ + 2 ^ 18)
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => ⟨fun _ => trivial, fun im him => by
              cases ρ2 with | cons res _ => have hqa := hp2.2; dsimp only [QaRes, envHd] at hqa; dsimp only [compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at him; exact hqa.1 im him⟩))
            (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
              (fun ρ2 hp2 _ => by
                cases ρ2 with | cons res ρ1 => cases ρ1 with | cons r ρb => cases ρb with | cons x ρt =>
                  dsimp only [PIn, QaRes, envHd, envTl] at hp2; let rIdx : ℕ := x.2.1.1.1.2.2; have hrv : rIdx ≤ (maxSkip + 1) * u := hp2.1.1.1.1.2.2.2.1.2.2.1
                  have hNu : (maxSkip + 1) * u < 2 ^ 60 := by have := Nat.mul_le_mul (show maxSkip + 1 ≤ 25001 by omega) (show u ≤ 2 ^ 32 by omega); omega
                  have hComp := exprFitsW_isCompromisedE idOf K sampL queryM (Γ := resTy :: rcTy :: inTy :: Γ)
                    (st := .fst (.snd (.var (.succ (.succ .zero))))) (i := recIdx (.var (.succ .zero))) (ρ := .cons res (.cons r (.cons x ρt))) trivial trivial
                  exact ⟨trivial, ⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨⟨trivial, ite_true_left fun _ => ⟨hComp, ⟨trivial, ⟨⟨trivial, hFitSkip, fits_of_lt_2pow64 hWin (by change rIdx + maxSkip < 2 ^ 64; omega)⟩, hFit2, fits_of_lt_2pow64 hWin (by change rIdx + maxSkip + 2 < 2 ^ 64; omega)⟩⟩⟩⟩, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩)
              (fun ρ2 hp2 _ => by
                cases ρ2 with | cons res ρ1 => cases ρ1 with | cons r ρb => cases ρb with | cons x _ =>
                  have hqa := hp2.1.2; dsimp only [QaRes, envHd] at hqa; have hst := hqa.2.1
                  dsimp only [QOut, mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, orE, recIdx, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]
                  exact ⟨(fun _ h => by cases h), ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2⟩, hqa.2.2⟩))
            (deliverSomeBr_ok idOf K sampL queryM hWin hℓ hW maxSkip qR u hSkip hu hqR (Γ := Γ)))))
  · generalize sessQueryMaxPub ℓ n = M; omega

private theorem injectSomeBr_ok (hWin : RAMWordWindow w)
    (maxSkip qR u : ℕ) (la : Bool) (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    let inTy : Ty (HSig0 Pt ℓ) := .prod (.prod (.base .ad) (.prod .nat (.base .ct))) stTy
    let resTy : Ty (HSig0 Pt ℓ) := .prod (.opt (.prod .nat (.base .msg))) stTy
    let imTy : Ty (HSig0 Pt ℓ) := .prod .nat (.base .msg)
    HOK
      (fun ρ2 : EnvH (imTy :: resTy :: inTy :: Γ) =>
        ((((envHd (envTl (envTl ρ2))).1.2.1 < 2 ^ 60 ∧
            (BitCodec.encode (fig8PubAdOfV (envHd (envTl (envTl ρ2))).1.1)).length ≤ sessQueryMaxPub ℓ n ∧
            WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd (envTl (envTl ρ2))).1.2.2 ∧
            HybHsOK ℓ maxSkip qR u (envHd (envTl (envTl ρ2))).2.1 ∧ HybSlotOK (envHd (envTl (envTl ρ2))).2.2) ∧ True) ∧
          ((∀ im, (envHd (envTl ρ2)).1 = some im → im.1 ≤ (maxSkip + 1) * (u + 1)) ∧
            HybHsOK ℓ maxSkip qR (u + 1) (envHd (envTl ρ2)).2.1 ∧ HybSlotOK (envHd (envTl ρ2)).2.2)) ∧
        (envHd ρ2).1 ≤ (maxSkip + 1) * (u + 1))
      (.ret (.pair (.some ((.inr (.pair (.fst (.var .zero)) (.some (.snd (.var .zero))))) : Expr _ _ (.sum .unit _)))
        (.pair (removeFromTransitE qR
            (mkHS (hsB (.fst (.snd (.var (.succ .zero))))) (hsLastSent (.fst (.snd (.var (.succ .zero)))))
              (hsCorrAt (.fst (.snd (.var (.succ .zero))))) (maxNatE (hsRecvIdx (.fst (.snd (.var (.succ .zero))))) (.fst (.var .zero)))
              (orE (hsEnded (.fst (.snd (.var (.succ .zero)))))
                (.and (.bool la) (.and (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero))))
                    (.lt (hsLastSent (.fst (.snd (.var (.succ (.succ .zero)))))) (.fst (.var .zero))))))
              (orE (hsWin (.fst (.snd (.var (.succ .zero))))) (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero)))))
              (orE (hsLf (.fst (.snd (.var (.succ .zero)))))
                (.and (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero))))
                  (.lt (hsLastSent (.fst (.snd (.var (.succ (.succ .zero)))))) (.fst (.var .zero)))))
              (hsInTransit (.fst (.snd (.var (.succ .zero))))) (hsChalls (.fst (.snd (.var (.succ .zero)))))
              (hsNKeys (.fst (.snd (.var (.succ .zero))))) (hsKeysT (.fst (.snd (.var (.succ .zero)))))
              (hsCorrKey (.fst (.snd (.var (.succ .zero))))) (hsSkipped (.fst (.snd (.var (.succ .zero))))))
            (.fst (.var .zero))) (.snd (.snd (.var (.succ .zero)))))))
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (Plain ℓ))) × (HybStT ℓ Pt).denote) =>
        (∀ io, y.1 = some (.inr io) → io.1 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2) 0 := by
  have hqR64 : qR < 2 ^ 64 := by omega
  have hNu : (maxSkip + 1) * (u + 1) < 2 ^ 60 := by
    have := Nat.mul_le_mul (show maxSkip + 1 ≤ 25001 by omega) (show u + 1 ≤ 2 ^ 32 by omega); omega
  intro inTy resTy imTy
  let endedE : Expr (HOps0 C ℓ encT idOf) (imTy :: resTy :: inTy :: Γ) .bool :=
    orE (hsEnded (.fst (.snd (.var (.succ .zero))))) (.and (.bool la)
      (.and (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero))))
      (.lt (hsLastSent (.fst (.snd (.var (.succ (.succ .zero)))))) (.fst (.var .zero)))))
  let winE : Expr (HOps0 C ℓ encT idOf) (imTy :: resTy :: inTy :: Γ) .bool :=
    orE (hsWin (.fst (.snd (.var (.succ .zero))))) (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero))))
  let lfE : Expr (HOps0 C ℓ encT idOf) (imTy :: resTy :: inTy :: Γ) .bool :=
    orE (hsLf (.fst (.snd (.var (.succ .zero))))) (.and (.not (isCompromisedE (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero))))
      (.lt (hsLastSent (.fst (.snd (.var (.succ (.succ .zero)))))) (.fst (.var .zero))))
  have hStep : ∀ (im : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) imTy).denote)
      (res : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) resTy).denote)
      (x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) inTy).denote) (ρt : EnvH Γ),
      let ρCur : EnvH (imTy :: resTy :: inTy :: Γ) := .cons im (.cons res (.cons x ρt))
      HybHsOK ℓ maxSkip qR (u + 1) res.2.1 → im.1 ≤ (maxSkip + 1) * (u + 1) →
      let stUpdE := mkHS (hsB (.fst (.snd (.var (.succ .zero))))) (hsLastSent (.fst (.snd (.var (.succ .zero)))))
        (hsCorrAt (.fst (.snd (.var (.succ .zero))))) (maxNatE (hsRecvIdx (.fst (.snd (.var (.succ .zero))))) (.fst (.var .zero)))
        endedE winE lfE (hsInTransit (.fst (.snd (.var (.succ .zero))))) (hsChalls (.fst (.snd (.var (.succ .zero)))))
        (hsNKeys (.fst (.snd (.var (.succ .zero))))) (hsKeysT (.fst (.snd (.var (.succ .zero)))))
        (hsCorrKey (.fst (.snd (.var (.succ .zero))))) (hsSkipped (.fst (.snd (.var (.succ .zero)))))
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr MB (removeFromTransitE qR stUpdE (.fst (.var .zero)))) ρCur ∧
      HybHsOK ℓ maxSkip qR (u + 1) ((compilePureExpr MB (removeFromTransitE qR stUpdE (.fst (.var .zero)))).eval ρCur) := by
    intro im res x ρt ρCur hst hi'
    have hComp := exprFitsW_isCompromisedE idOf K sampL queryM (Γ := imTy :: resTy :: inTy :: Γ)
      (st := .fst (.snd (.var (.succ (.succ .zero))))) (i := .fst (.var .zero)) (ρ := ρCur) trivial trivial
    exact hybHsOK_removeFromTransit_mkHS idOf K sampL queryM hWin hqR64
      (.fst (.snd (.var (.succ .zero)))) endedE winE lfE (.fst (.var .zero)) (.fst (.var .zero)) ρCur
      hst (Nat.lt_of_le_of_lt hi' hNu) hi' trivial trivial trivial
      ⟨trivial, ite_true_left fun _ => ⟨trivial, ⟨hComp, ⟨trivial, trivial⟩⟩⟩⟩
      ⟨trivial, ite_true_left fun _ => hComp⟩
      ⟨trivial, ite_true_left fun _ => ⟨hComp, ⟨trivial, trivial⟩⟩⟩
  refine liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
    (fun ρ2 hp2 _ => by cases ρ2 with | cons im ρ1 => cases ρ1 with | cons res ρ0 => cases ρ0 with | cons x ρt => simp only [envHd_cons, envTl_cons] at hp2; exact ⟨⟨trivial, trivial⟩, ⟨(hStep im res x ρt hp2.1.2.2.1 hp2.2).1, trivial⟩⟩)
    (fun ρ2 hp2 _ => by
      cases ρ2 with | cons im ρ1 => cases ρ1 with | cons res ρ0 => cases ρ0 with | cons x ρt =>
        simp only [envHd_cons, envTl_cons] at hp2
        have hS := hStep im res x ρt hp2.1.2.2.1 hp2.2
        rw [compilePureExpr_pair_eval, compilePureExpr_pair_eval]
        exact ⟨fun io hio => by rw [compilePureExpr_some_eval, compilePureExpr_inr_eval, compilePureExpr_pair_eval] at hio; rcases Sum.inr.inj (Option.some.inj hio) with rfl; exact Nat.lt_trans (Nat.lt_of_le_of_lt hp2.2 hNu) (by decide),
          hS.2, by dsimp only [compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]; exact hp2.1.2.2.2⟩)

theorem injectBody_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR u jPos mSlot : ℕ) (la : Bool)
    (hSkip : maxSkip ≤ 25000) (hu : u < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      HComp Δ (.opt (.base .msg)))) (hsDec : ∀ sDec, specialDec = some sDec → ∀ {Δ}
      (iae : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), noOpE iae = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAEFit iae ρ) → HOK P (sDec iae)
      (fun _ _ => True) (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24))
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct))) stTy :: Γ) =>
        (envHd ρ).1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessQueryMaxPub ℓ n ∧
        WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2 ∧
        HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
      (injectBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip qR jPos mSlot la specialDec)
      (fun _ (y : Option (Unit ⊕ (ℕ × Option (Plain ℓ))) × (HybStT ℓ Pt).denote) =>
        (∀ io, y.1 = some (.inr io) → io.1 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2)
      (qR * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 36)) := by
  have hqR64 : qR < 2 ^ 64 := by omega
  have hmax : sessQueryMaxPub ℓ n ≤ sessQueryMaxSlot ℓ n := by dsimp only [sessQueryMaxPub, sessQueryMaxSlot]; omega
  let inTy : Ty (HSig0 Pt ℓ) := .prod (.prod (.base .ad) (.prod .nat (.base .ct))) stTy
  let PIn : EnvH (inTy :: Γ) → Prop := fun ρ => (envHd ρ).1.2.1 < 2 ^ 60 ∧
    (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessQueryMaxPub ℓ n ∧
    WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).1.2.2 ∧ HybHsOK ℓ maxSkip qR u (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2
  let QOut : EnvH (inTy :: Γ) → Option (Unit ⊕ (ℕ × Option (Plain ℓ))) × (HybStT ℓ Pt).denote → Prop := fun _ y =>
    (∀ io, y.1 = some (.inr io) → io.1 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (u + 1) y.2.1 ∧ HybSlotOK y.2.2
  let QaRes : EnvH (inTy :: Γ) → Option (ℕ × Plain ℓ) × (HybStT ℓ Pt).denote → Prop := fun _ res =>
    (∀ im, res.1 = some im → im.1 ≤ (maxSkip + 1) * (u + 1)) ∧ HybHsOK ℓ maxSkip qR (u + 1) res.2.1 ∧ HybSlotOK res.2.2
  dsimp only [injectBody]
  have hqAny : qFree K.tbl (compilePureExpr MB (orE (hsEnded (.fst (.snd (.var .zero))))
      (anyInTransitE aeadR (lChainPRG C.F) 1 1 qR (.fst (.snd (.var .zero))) (.fst (.var .zero))) :
      Expr (HOps0 C ℓ encT idOf) (inTy :: Γ) .bool)) = false := by
    dsimp only [orE, hsEnded, anyInTransitE, callE, anyInTransitBody, hsInTransit, Expr.v0, Expr.v1, compilePureExpr, qFree]
    rw [qFree_recMatchesE idOf K sampL queryM]; rfl
  apply hybCompOK.weaken_B
  · exact liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      ((liftE_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True) hqAny
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun _ _ _ => trivial))
        ((anyInTransitE_ok idOf K sampL queryM hWin hPtF hℓ hW qR hqR64 (.fst (.snd (.var .zero))) (.fst (.var .zero)) rfl rfl
          (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [PIn, envHd] at hp; exact ⟨trivial, trivial, hp.2.2.2.1.2.2.2.2.1, fig8PubAdBound_mono hmax (fig8PubAdBound_of_enc_len _ hp.2.1), wireSaltCtBound_mono hmax hp.2.2.1⟩)).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)).conseq (fun _ h => h) (fun _ _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩) le_rfl)
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ hp _ => by
        cases ρ with | cons x _ => have hp0 := hp.1; dsimp only [PIn, envHd] at hp0; dsimp only [QOut, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]; exact ⟨(fun _ h => by cases h), hp0.2.2.2.1.mono (Nat.le_succ u), hp0.2.2.2.2⟩))
      (liftC_bind_hyb_ok idOf K sampL queryM (Qa := QaRes)
        (liftC_callC_noOpE_ok idOf K sampL queryM rfl
          (Qa := fun _ (arg : (Option (Plain ℓ) × fig8PubAdT.denote × ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) =>
            arg.1.2.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.2.1)).length ≤ sessQueryMaxPub ℓ n ∧
            WireSaltCtBound (sessQueryMaxPub ℓ n) arg.1.2.2.2 ∧ HybHsOK ℓ maxSkip qR u arg.2.1 ∧ HybSlotOK arg.2.2)
          (fun ρ hp _ => by cases ρ with | cons x _ => have hp0 := hp.1; dsimp only [PIn, envHd] at hp0; exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩)
          ((receiveBody_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR u jPos mSlot la hSkip hu hqR hjPos hmSlot specialDec hsDec).conseq
            (fun _ h => h.2) (fun _ _ _ hy => ⟨fun im him => (hy.1 im him).2, hy.2⟩) le_rfl))
        (liftC_caseOpt_hyb_ok idOf K sampL queryM (Pn := fun _ => True) (Ps := fun _ (im : ℕ × Plain ℓ) => im.1 ≤ (maxSkip + 1) * (u + 1)) (Bs := 0)
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => ⟨fun _ => trivial, fun im him => by
            cases ρ1 with | cons res _ => have hqa := hp1.2; dsimp only [QaRes, envHd] at hqa; dsimp only [compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at him; exact hqa.1 im him⟩))
          (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ1 hp1 _ => by
            cases ρ1 with | cons res _ => have hqa := hp1.1.2; dsimp only [QaRes, envHd] at hqa; dsimp only [QOut, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get]; exact ⟨(fun _ h => by cases h), hqa.2.1, hqa.2.2⟩))
          (injectSomeBr_ok idOf K sampL queryM hWin maxSkip qR u la hSkip hu hqR (Γ := Γ))))
  · generalize sessQueryMaxPub ℓ n = M; omega

/-! ### 6-Phase `hybHandlePreC`, `CompXBSum`, `init`/`chDone`/`resume`/`handlePost`/`finish`, and `ReachOK2QYT` -/

@[expose] def HybPrePost (maxSkip qR m : ℕ) (t : (FsPubG Pt ℓ).Domain)
    (y : ((fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) ⊕
      (Unit × Unit × (HybStT ℓ Pt).denote)) : Prop :=
  Sum.elim
    (fun u =>
      (RatchetTagMatch t u.1 ∧ RatchetSizeOK ℓ qR u.1) ∧
      HybHsOK ℓ maxSkip qR (qR - m) u.2.1 ∧
      HybSlotOK u.2.2)
    (fun u =>
      (∃ u0 : Unit, t = .inl (.inl (.inr u0))) ∧
      HybHsOK ℓ maxSkip qR qR u.2.2.1 ∧
      HybSlotOK u.2.2.2)
    y

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem ratchetSizeOK_tr (qR : ℕ) {ro : Option (ℕ × wireSaltCtT (ℓ := ℓ) (Pt := Pt).denote)}
    (hro : ∀ ic, ro = some ic → ic.1 < 2 ^ 64 ∧ ic.2.1.1.length ≤ 6 * ℓ + 2 ^ 20) :
    RatchetSizeOK (Pt := Pt) ℓ qR (.inl ro) := by
  rcases h : ro with _ | ⟨idx, ⟨⟨ser, tag⟩, salt⟩⟩
  · trivial
  · exact hro _ h

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem ratchetSizeOK_cs (qR : ℕ) {ro : Option (BitVec 256 × ℕ)}
    (hro : ∀ ws, ro = some ws → ws.2 < 2 ^ 64) :
    RatchetSizeOK (Pt := Pt) ℓ qR (.inr (.inl ro)) := by
  rcases h : ro with _ | ⟨w0, sIdx⟩
  · trivial
  · exact hro _ h

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem ratchetSizeOK_dl (qR : ℕ) {ro : Option (Unit ⊕ (ℕ × Option (Plain ℓ)))}
    (hro : ∀ io, ro = some (.inr io) → io.1 < 2 ^ 64) :
    RatchetSizeOK (Pt := Pt) ℓ qR (.inr (.inr (.inr ro))) := by
  rcases h : ro with _ | (_ | ⟨idx, om⟩)
  · trivial
  · trivial
  · exact hro _ h

private theorem trArm_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR m jPos mSlot : ℕ) (hSkip : maxSkip ≤ 25000) (hm : m < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdeal : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → HOK P (sampleIdeal ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ {P : EnvH Δ → Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) → HOK P (sEnc iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (Ty.base FSort.ad) (Ty.base FSort.msg) :: stTy :: Γ) =>
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1)).length ≤ sessSendMaxPub ℓ ∧
        HybHsOK ℓ maxSkip qR (qR - (m + 1)) (envHd (envTl ρ)).1 ∧ HybSlotOK (envHd (envTl ρ)).2)
      (.bind (callC (.pair .v0 .v1) (transmitBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) maxSkip jPos mSlot sampleIdeal specialEnc))
        (.ret (.inl (.pair (.inl (.fst .v0)) (.snd .v0)) : Expr (HOps0 C ℓ encT idOf) (_ :: _) (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))))
      (fun _ y => ∀ qTr, HybPrePost maxSkip qR m (.inl (.inl (.inl (.inl (.inl qTr))))) y) (2 ^ 47) := by
  have hu : qR - (m + 1) < qR := by omega
  have hSub : qR - (m + 1) + 1 = qR - m := by omega
  apply hybCompOK.weaken_B
  · exact liftC_bind_hyb_ok idOf K sampL queryM
      (Qa := fun _ (rs : Option (ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) =>
        (∀ ic, rs.1 = some ic → ic.1 < 2 ^ 64 ∧ ic.2.1.1.length ≤ 6 * ℓ + 2 ^ 20) ∧ HybHsOK ℓ maxSkip qR (qR - (m + 1) + 1) rs.2.1 ∧ HybSlotOK rs.2.2)
      (liftC_callC_noOpE_ok idOf K sampL queryM rfl
        (Qa := fun _ (arg : (fig8PubAdT.denote × Plain ℓ) × (HybStT ℓ Pt).denote) =>
          (BitCodec.encode (fig8PubAdOfV arg.1.1)).length ≤ sessSendMaxPub ℓ ∧ HybHsOK ℓ maxSkip qR (qR - (m + 1)) arg.2.1 ∧ HybSlotOK arg.2.2)
        (fun ρ1 hp1 _ => by cases ρ1 with | cons v ρ0 => cases ρ0 with | cons s _ => dsimp only [envHd, envTl, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp1 ⊢; exact ⟨⟨trivial, trivial⟩, hp1.1, hp1.2.1, hp1.2.2⟩)
        ((transmitBody_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR (qR - (m + 1)) jPos mSlot hSkip hu hqR hjPos hmSlot sampleIdeal specialEnc hIdeal hsEnc).conseq (fun _ h => h.2)
          (fun _ _ _ hy => hy) le_rfl))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ2 hp2 _ => by
        cases ρ2 with | cons rs _ => have hrs := hp2.2; dsimp only [envHd] at hrs; intro qTr; exact ⟨⟨Or.inr ⟨rs.1, rfl⟩, ratchetSizeOK_tr qR hrs.1⟩, hSub ▸ hrs.2.1, hrs.2.2⟩))
  · omega

private theorem chArm_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR m jPos mSlot : ℕ) (hSkip : maxSkip ≤ 25000) (hm : m < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdeal : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → HOK P (sampleIdeal ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ {P : EnvH Δ → Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) → HOK P (sEnc iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
    {t1 : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (Ty.base FSort.ad) (.prod (Ty.base FSort.msg) (Ty.base FSort.msg)) :: t1 :: stTy :: Γ) =>
        (BitCodec.encode (fig8PubAdOfV (envHd ρ).1)).length ≤ sessSendMaxPub ℓ ∧
        HybHsOK ℓ maxSkip qR (qR - (m + 1)) (envHd (envTl (envTl ρ))).1 ∧ HybSlotOK (envHd (envTl (envTl ρ))).2)
      (.bind (callC (.pair .v0 .v2) (challengeBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) maxSkip jPos mSlot sampleIdeal specialEnc))
        (.ret (.inl (.pair (.inl (.fst .v0)) (.snd .v0)) : Expr (HOps0 C ℓ encT idOf) (_ :: _) (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))))
      (fun _ y => ∀ qCh, HybPrePost maxSkip qR m (.inl (.inl (.inl (.inl (.inr qCh))))) y) (2 ^ 47) := by
  have hu : qR - (m + 1) < qR := by omega
  have hSub : qR - (m + 1) + 1 = qR - m := by omega
  apply hybCompOK.weaken_B
  · exact liftC_bind_hyb_ok idOf K sampL queryM
      (Qa := fun _ (rs : Option (ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) =>
        (∀ ic, rs.1 = some ic → ic.1 < 2 ^ 64 ∧ ic.2.1.1.length ≤ 6 * ℓ + 2 ^ 20) ∧ HybHsOK ℓ maxSkip qR (qR - (m + 1) + 1) rs.2.1 ∧ HybSlotOK rs.2.2)
      (liftC_callC_noOpE_ok idOf K sampL queryM rfl
        (Qa := fun _ (arg : (fig8PubAdT.denote × Plain ℓ × Plain ℓ) × (HybStT ℓ Pt).denote) =>
          (BitCodec.encode (fig8PubAdOfV arg.1.1)).length ≤ sessSendMaxPub ℓ ∧ HybHsOK ℓ maxSkip qR (qR - (m + 1)) arg.2.1 ∧ HybSlotOK arg.2.2)
        (fun ρ2 hp2 _ => by cases ρ2 with | cons v ρ1 => cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons s _ => dsimp only [envHd, envTl, Expr.v0, Expr.v2, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp2 ⊢; exact ⟨⟨trivial, trivial⟩, hp2.1, hp2.2.1, hp2.2.2⟩)
        ((challengeBody_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR (qR - (m + 1)) jPos mSlot hSkip hu hqR hjPos hmSlot sampleIdeal specialEnc hIdeal hsEnc).conseq (fun _ h => h.2)
          (fun _ _ _ hy => hy) le_rfl))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ3 hp3 _ => by
        cases ρ3 with | cons rs _ => have hrs := hp3.2; dsimp only [envHd] at hrs; intro qCh; exact ⟨⟨Or.inr ⟨rs.1, rfl⟩, ratchetSizeOK_tr qR hrs.1⟩, hSub ▸ hrs.2.1, hrs.2.2⟩))
  · omega

private theorem csArm_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR m : ℕ) (la : Bool) (hm : m < qR) (hqR : qR < 2 ^ 32)
    {t1 t2 : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.unit :: t2 :: t1 :: stTy :: Γ) =>
        HybHsOK ℓ maxSkip qR (qR - (m + 1)) (envHd (envTl (envTl (envTl ρ)))).1 ∧ HybSlotOK (envHd (envTl (envTl (envTl ρ)))).2)
      (.bind (callC .v3 (corruptSenderBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) qR la))
        (.ret (.inl (.pair (.inr (.inl (.fst .v0))) (.snd .v0)) : Expr (HOps0 C ℓ encT idOf) (_ :: _) (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))))
      (fun _ y => ∀ uCs, HybPrePost maxSkip qR m (.inl (.inl (.inl (.inr uCs)))) y) (qR * 1300000 + 2 ^ 21) := by
  have hu : qR - (m + 1) < qR := by omega
  have hSub : qR - (m + 1) + 1 = qR - m := by omega
  apply hybCompOK.weaken_B
  · exact liftC_bind_hyb_ok idOf K sampL queryM
      (Qa := fun _ (rs : Option (BitVec 256 × ℕ) × (HybStT ℓ Pt).denote) =>
        (∀ ws, rs.1 = some ws → ws.2 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (qR - (m + 1) + 1) rs.2.1 ∧ HybSlotOK rs.2.2)
      (liftC_callC_noOpE_ok idOf K sampL queryM rfl
        (Qa := fun _ (stV : (HybStT ℓ Pt).denote) => HybHsOK ℓ maxSkip qR (qR - (m + 1)) stV.1 ∧ HybSlotOK stV.2)
        (fun ρ3 hp3 _ => by cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons s _ => dsimp only [envHd, envTl, Expr.v3, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp3 ⊢; exact ⟨trivial, hp3.1, hp3.2⟩)
        ((corruptSenderBody_ok idOf K sampL queryM hWin hℓ hW maxSkip qR (qR - (m + 1)) la hu hqR).conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ4 hp4 _ => by
        cases ρ4 with | cons rs _ => have hrs := hp4.2; dsimp only [envHd] at hrs; intro uCs; exact ⟨⟨Or.inr ⟨rs.1, rfl⟩, ratchetSizeOK_cs qR hrs.1⟩, hSub ▸ hrs.2.1, hrs.2.2⟩))
  · omega

private theorem crArm_ok (hWin : RAMWordWindow w) (maxSkip qR m : ℕ) (hm : m < qR) (hqR : qR < 2 ^ 32)
    {t1 t2 t3 : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.unit :: t3 :: t2 :: t1 :: stTy :: Γ) =>
        HybHsOK ℓ maxSkip qR (qR - (m + 1)) (envHd (envTl (envTl (envTl (envTl ρ))))).1 ∧ HybSlotOK (envHd (envTl (envTl (envTl (envTl ρ))))).2)
      (.ite (orE (hsEnded (.fst .v4)) (orE (.lt (.nat 0) (.len (hsChalls (.fst .v4)))) (anyUncompInTransitE qR (.fst .v4))))
        (.ret (.inl (.pair (.inl .none) .v4) : Expr (HOps0 C ℓ encT idOf) _ (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy)))))
        (.ret (.inr (.pair .unit (.pair .unit .v4)) : Expr (HOps0 C ℓ encT idOf) _ (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))))
      (fun _ y => ∀ uCr, HybPrePost maxSkip qR m (.inl (.inl (.inr uCr))) y) 64 := by
  have hqR64 : qR < 2 ^ 64 := by omega
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  apply hybCompOK.weaken_B
  · exact liftC_ite_hyb_ok idOf K sampL queryM (Pt_t := fun _ => True) (Pt_f := fun _ => True)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl
        (fun ρ4 _ _ => by
          cases ρ4 with | cons v ρ3 => cases ρ3 with | cons r3 ρ2 => cases ρ2 with | cons r2 ρ1 => cases ρ1 with | cons r1 ρ0 => cases ρ0 with | cons s ρt =>
            have hAny := exprFitsW_anyUncompInTransitE idOf K sampL queryM hWin qR hqR64 (st :=
              .fst .v4) (ρ := .cons v (.cons r3 (.cons r2 (.cons r1 (.cons s ρt))))) trivial
            dsimp only [orE, hsEnded, hsChalls, Expr.v4, compilePureExpr, mkHybMacroBundle, exprFitsW]
            repeat' first | exact trivial | exact hFit0 | exact hAny | refine ⟨?_, ?_⟩ | split)
        (fun _ _ _ => ⟨fun _ => trivial, fun _ => trivial⟩))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ4 hp4 _ => by
        cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons s _ =>
          have hs := hp4.1; dsimp only [envHd, envTl] at hs; intro uCr; exact ⟨⟨Or.inl rfl, trivial⟩, hs.1.mono (by omega), hs.2⟩))
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial, trivial⟩) (fun ρ4 hp4 _ => by
        cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons s _ =>
          have hs := hp4.1; dsimp only [envHd, envTl] at hs; intro uCr; exact ⟨⟨uCr, rfl⟩, hs.1.mono (by omega), hs.2⟩))
  · omega

private theorem dlIjArm_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR m jPos mSlot : ℕ) (la isIj : Bool)
    (hSkip : maxSkip ≤ 25000) (hm : m < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (specialDec : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      HComp Δ (.opt (.base .msg)))) (hsDec : ∀ sDec, specialDec = some sDec → ∀ {Δ}
      (iae : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), noOpE iae = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAEFit iae ρ) → HOK P (sDec iae)
      (fun _ _ => True) (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24))
    {t1 t2 t3 t4 : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))} :
    HOK
      (fun ρ : EnvH (.prod (Ty.base FSort.ad) (.prod .nat (Ty.base FSort.ct)) :: t4 :: t3 :: t2 :: t1 :: stTy :: Γ) =>
        (envHd ρ).2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1)).length ≤ sessQueryMaxPub ℓ n ∧
        WireSaltCtBound (sessQueryMaxPub ℓ n) (envHd ρ).2.2 ∧
        HybHsOK ℓ maxSkip qR (qR - (m + 1)) (envHd (envTl (envTl (envTl (envTl (envTl ρ)))))).1 ∧
        HybSlotOK (envHd (envTl (envTl (envTl (envTl (envTl ρ)))))).2)
      (.bind (callC (.pair .v0 .v5)
          (if isIj then injectBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) maxSkip qR jPos mSlot la specialDec
           else deliverBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) maxSkip qR jPos mSlot la specialDec))
        (.ret (.inl (.pair (.inr (.inr (.inr (.fst .v0)))) (.snd .v0)) :
          Expr (HOps0 C ℓ encT idOf) (_ :: _) (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))))
      (fun _ y => ∀ qD, HybPrePost maxSkip qR m (if isIj then .inr qD else .inl (.inr qD)) y)
      (qR * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + (2 ^ 36 + 2 ^ 20))) := by
  have hu : qR - (m + 1) < qR := by omega
  have hSub : qR - (m + 1) + 1 = qR - m := by omega
  cases isIj <;> (
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply hybCompOK.weaken_B
    · exact liftC_bind_hyb_ok idOf K sampL queryM
        (Qa := fun _ (rs : Option (Unit ⊕ (ℕ × Option (Plain ℓ))) × (HybStT ℓ Pt).denote) =>
          (∀ io, rs.1 = some (.inr io) → io.1 < 2 ^ 64) ∧ HybHsOK ℓ maxSkip qR (qR - (m + 1) + 1) rs.2.1 ∧ HybSlotOK rs.2.2)
        (liftC_callC_noOpE_ok idOf K sampL queryM rfl
          (Qa := fun _ (arg : (fig8PubAdT.denote × ℕ × wireSaltCtT.denote) × (HybStT ℓ Pt).denote) =>
            arg.1.2.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV arg.1.1)).length ≤ sessQueryMaxPub ℓ n ∧
            WireSaltCtBound (sessQueryMaxPub ℓ n) arg.1.2.2 ∧ HybHsOK ℓ maxSkip qR (qR - (m + 1)) arg.2.1 ∧ HybSlotOK arg.2.2)
          (fun ρ5 hp5 _ => by
            cases ρ5 with | cons v ρ4 => cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons s _ =>
              dsimp only [envHd, envTl, Expr.v0, Expr.v5, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp5 ⊢
              exact ⟨⟨trivial, trivial⟩, hp5.1, hp5.2.1, hp5.2.2.1, hp5.2.2.2.1, hp5.2.2.2.2⟩)
          (by first
            | exact (deliverBody_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR (qR - (m + 1)) jPos mSlot la hSkip hu hqR hjPos hmSlot specialDec hsDec).conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl
            | exact (injectBody_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR (qR - (m + 1)) jPos mSlot la hSkip hu hqR hjPos hmSlot specialDec hsDec).conseq (fun _ h => h.2) (fun _ _ _ hy => hy) le_rfl))
        (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => by exact ⟨trivial, trivial⟩) (fun ρ6 hp6 _ => by
          cases ρ6 with | cons rs _ => have hrs := hp6.2; dsimp only [envHd] at hrs; intro qD; exact ⟨⟨Or.inr ⟨rs.1, rfl⟩, ratchetSizeOK_dl qR hrs.1⟩, hSub ▸ hrs.2.1, hrs.2.2⟩))
    · generalize sessQueryMaxPub ℓ n = M; omega)

theorem hybHandlePreC_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (maxSkip qR m jPos mSlot : ℕ) (la : Bool)
    (hSkip : maxSkip ≤ 25000) (hm : m < qR) (hqR : qR < 2 ^ 32)
    (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct))) (specialDec : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      HComp Δ (.opt (.base .msg))))
    (hIdeal : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → HOK P (sampleIdeal ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ {P : EnvH Δ → Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) → HOK P (sEnc iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44))
      (hsDec : ∀ sDec, specialDec = some sDec → ∀ {Δ}
      (iae : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), noOpE iae = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAEFit iae ρ) → HOK P (sDec iae)
      (fun _ _ => True) (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24))
    (t : (FsPubG Pt ℓ).Domain) (ht : PubQIn Pt ℓ w n t) (s : (HybStT ℓ Pt).denote)
    (hs : HybHsOK ℓ maxSkip qR (qR - (m + 1)) s.1 ∧ HybSlotOK s.2) :
    HOK
      (fun ρ : EnvH [stTy, ratchetQ] => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))
      (hybHandlePreC aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) maxSkip qR jPos mSlot la sampleIdeal specialEnc specialDec)
      (fun _ y => HybPrePost maxSkip qR m t y)
      (qR * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 47)) := by
  dsimp only [hybHandlePreC]
  apply hybCompOK.weaken_B
  · exact liftC_caseSum_hyb_ok idOf K sampL queryM
      (Pl := fun _ v => ∃ qTr, t = .inl (.inl (.inl (.inl (.inl qTr)))) ∧ v = (fig8PubAdV qTr.1, qTr.2))
      (Pr := fun _ r1 => (fsaeadRatchetCodec ℓ Pt).qenc t = .inr r1)
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ hp _ => by
        subst hp; refine ⟨fun v hv => ?_, fun _ hr1 => hr1⟩
        rcases t with (((((qTr | _) | _) | _) | _) | _); exact ⟨qTr, rfl, Sum.inl.inj hv.symm⟩; all_goals cases hv))
      ((trArm_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR m jPos mSlot hSkip hm hqR hjPos hmSlot sampleIdeal specialEnc hIdeal hsEnc).conseq
        (fun ρ1 hp1 => by cases ρ1 with | cons v ρ0 => rcases hp1 with ⟨rfl, qTr, rfl, rfl⟩; exact ⟨(pubQIn_transmit ht).1, hs.1, hs.2⟩)
        (fun _ _ hp1 hy => by rcases hp1.2 with ⟨qTr, rfl, _⟩; exact hy qTr) le_rfl)
      (liftC_caseSum_hyb_ok idOf K sampL queryM
        (Pl := fun _ v => ∃ qCh, t = .inl (.inl (.inl (.inl (.inr qCh)))) ∧ v = (fig8PubAdV qCh.1, qCh.2))
        (Pr := fun _ r2 => (fsaeadRatchetCodec ℓ Pt).qenc t = .inr (.inr r2))
        (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by
          cases ρ1 with
          | cons r1 _ =>
            rcases hp1 with ⟨_, hq1⟩
            refine ⟨fun v hv => ?_, fun r2 hr2 => hq1.trans (congrArg Sum.inr hr2)⟩
            have h := hq1.trans (congrArg Sum.inr (hv : r1 = Sum.inl v))
            rcases t with (((((_ | qCh) | _) | _) | _) | _); rotate_left 1
            · exact ⟨qCh, rfl, Sum.inl.inj (Sum.inr.inj h.symm)⟩
            all_goals cases h))
        ((chArm_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR m jPos mSlot hSkip hm hqR hjPos hmSlot sampleIdeal specialEnc hIdeal hsEnc).conseq
          (fun ρ2 hp2 => by cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ _ => rcases hp2 with ⟨⟨rfl, _⟩, qCh, rfl, rfl⟩; simp only [envHd_cons, envTl_cons]; exact ⟨(pubQIn_challenge ht).1, hs.1, hs.2⟩)
          (fun _ _ hp2 hy => by rcases hp2.2 with ⟨qCh, rfl, _⟩; exact hy qCh) le_rfl)
        (liftC_caseSum_hyb_ok idOf K sampL queryM
          (Pl := fun _ _ => ∃ uCs, t = .inl (.inl (.inl (.inr uCs))))
          (Pr := fun _ r3 => (fsaeadRatchetCodec ℓ Pt).qenc t = .inr (.inr (.inr r3)))
          (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ2 hp2 _ => by
            cases ρ2 with
            | cons r2 _ =>
              rcases hp2 with ⟨_, hq2⟩
              refine ⟨fun v hv => ?_, fun r3 hr3 => hq2.trans (congrArg (fun z => Sum.inr (Sum.inr z)) hr3)⟩
              have h := hq2.trans (congrArg (fun z => Sum.inr (Sum.inr z)) (hv : r2 = Sum.inl v))
              rcases t with (((((_ | _) | uCs) | _) | _) | _); rotate_left 2
              · exact ⟨uCs, rfl⟩
              all_goals cases h))
          ((csArm_ok idOf K sampL queryM hWin hℓ hW maxSkip qR m la hm hqR).conseq
            (fun ρ3 hp3 => by cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ _ => rcases hp3 with ⟨⟨⟨rfl, _⟩, _⟩, _⟩; simp only [envHd_cons, envTl_cons]; exact hs)
            (fun _ _ hp3 hy => by rcases hp3.2 with ⟨uCs, rfl⟩; exact hy uCs) le_rfl)
          (liftC_caseSum_hyb_ok idOf K sampL queryM
            (Pl := fun _ _ => ∃ uCr, t = .inl (.inl (.inr uCr)))
            (Pr := fun _ r4 => (fsaeadRatchetCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inr r4))))
            (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by
              cases ρ3 with
              | cons r3 _ =>
                rcases hp3 with ⟨_, hq3⟩
                refine ⟨fun v hv => ?_, fun r4 hr4 => hq3.trans (congrArg (fun z => Sum.inr (Sum.inr (Sum.inr z))) hr4)⟩
                have h := hq3.trans (congrArg (fun z => Sum.inr (Sum.inr (Sum.inr z))) (hv : r3 = Sum.inl v))
                rcases t with (((((_ | _) | _) | uCr) | _) | _); rotate_left 3
                · exact ⟨uCr, rfl⟩
                all_goals cases h))
            ((crArm_ok idOf K sampL queryM hWin maxSkip qR m hm hqR).conseq
              (fun ρ4 hp4 => by cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ _ => rcases hp4 with ⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩; simp only [envHd_cons, envTl_cons]; exact hs)
              (fun _ _ hp4 hy => by rcases hp4.2 with ⟨uCr, rfl⟩; exact hy uCr) le_rfl)
            (liftC_caseSum_hyb_ok idOf K sampL queryM
              (Pl := fun _ v => ∃ qDl, t = .inl (.inr qDl) ∧ v = (fig8PubAdV qDl.1, lctV qDl.2))
              (Pr := fun _ v => ∃ qIj, t = .inr qIj ∧ v = (fig8PubAdV qIj.1, lctV qIj.2))
              (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => trivial) (fun ρ4 hp4 _ => by
                cases ρ4 with | cons r4 _ =>
                  rcases hp4 with ⟨_, hq4⟩
                  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
                  · have h := hq4.trans (congrArg (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))) (hv : r4 = Sum.inl v))
                    rcases t with (((((_ | _) | _) | _) | qDl) | _); rotate_left 4
                    · exact ⟨qDl, rfl, Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h.symm))))⟩
                    all_goals cases h
                  · have h := hq4.trans (congrArg (fun z => Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))) (hv : r4 = Sum.inr v))
                    rcases t with (((((_ | _) | _) | _) | _) | qIj); rotate_left 5
                    · exact ⟨qIj, rfl, Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h.symm))))⟩
                    all_goals cases h))
              ((dlIjArm_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR m jPos mSlot la false hSkip hm hqR hjPos hmSlot specialDec hsDec).conseq
                (fun ρ5 hp5 => by cases ρ5 with | cons _ ρ4 => cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ _ => rcases hp5 with ⟨⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩, qDl, rfl, rfl⟩; simp only [envHd_cons, envTl_cons]; have hq := pubQIn_deliver ht; exact ⟨hq.1, by have := hq.2.2.1; omega, by dsimp only [WireSaltCtBound]; have := hq.2.2.1; omega, hs.1, hs.2⟩)
                (fun _ _ hp5 hy => by rcases hp5.2 with ⟨qDl, rfl, _⟩; exact hy qDl) le_rfl)
              ((dlIjArm_ok idOf K sampL queryM hWin hPtF hℓ hW maxSkip qR m jPos mSlot la true hSkip hm hqR hjPos hmSlot specialDec hsDec).conseq
                (fun ρ5 hp5 => by cases ρ5 with | cons _ ρ4 => cases ρ4 with | cons _ ρ3 => cases ρ3 with | cons _ ρ2 => cases ρ2 with | cons _ ρ1 => cases ρ1 with | cons _ _ => rcases hp5 with ⟨⟨⟨⟨⟨rfl, _⟩, _⟩, _⟩, _⟩, qIj, rfl, rfl⟩; simp only [envHd_cons, envTl_cons]; have hq := pubQIn_inject ht; exact ⟨hq.1, by have := hq.2.2.1; omega, by dsimp only [WireSaltCtBound]; have := hq.2.2.1; omega, hs.1, hs.2⟩)
                (fun _ _ hp5 hy => by rcases hp5.2 with ⟨qIj, rfl, _⟩; exact hy qIj) le_rfl)))))
  · clear * -; generalize sessQueryMaxPub ℓ n = M; simp only [Nat.zero_add, Nat.max_le]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! #### `CompXBSum` for `encIdxBody`, `transmitBody`, `challengeBody`, and `hybHandlePreC` -/

omit [DecidableEq Pt] in
private theorem tblPostOps_kit {P : (atomicFsOps ℓ Pt C encT).Op → Prop} :
    TblPostOps P K.tbl := by
  rintro (o | o | o) h
  · exact nomatch h
  · cases o; trivial
  · cases o <;> trivial

omit [DecidableEq Pt] in
private theorem fsPreOpB_to_kit (o : (atomicFsOps ℓ Pt C encT).Op) (h : fsPreOpB C encT o) :
    (K.tbl o).isSome = true ∨ fsOpB o := by
  rcases o with o₁ | (⟨⟩ | o₃)
  · exact Or.inr h
  · exact Or.inl rfl
  · cases o₃ <;> exact Or.inl rfl

private theorem compOps_liftC_hyb
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t) :
    CompOps fsOpB (K.liftC (compilePureComp MB c)) :=
  (compOps_inlR _ K.Rt _).2
    (compOps_liftC (I := K.I₀R) (Emb := K.Emb) (tbl := K.tbl) (stbl := noStbl K.I₀R)
      (tblPostOps_kit K) _
      (CompOps.mono (fsPreOpB_to_kit K) _
        (compOps_reSampC (fsSampFn ℓ Pt w hw) _
          (compOps_compilePureComp MB (exprOps_hybOpMacro_local C encT idOf)
            (fun s => by
              rcases s with s₀ | (_ | _ | (_ | _))
              · exact hSampOps s₀
              all_goals trivial)
            hQueryOps c))))

@[expose] def hybGsupp {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t)
    (ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)) :
    Set (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote :=
  gsupp K.padI K.A (wireEval (K.liftC (compilePureComp MB c)) ρ)

private theorem hybCompOK_valFitsW {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {B : ℕ}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    (hok : hybCompOK idOf K sampL queryM P c Q B)
    {ρ : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)}
    (hp : P ρ) (hρ : EnvFitsW w (aEnc ℓ Pt) ρ)
    {x : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote}
    (hx : x ∈ hybGsupp idOf K sampL queryM c ρ) :
    ValFitsW w (aEnc ℓ Pt) (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t) x :=
  compFitsW_val w (aEnc ℓ Pt) K.A (K.liftC (compilePureComp MB c)) ρ hρ (hok.fits ρ hp hρ) x hx

@[expose] def hybCompXBSum {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t)
    (X : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Nat) : Prop :=
  CompXBSum K.A (fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)) K.EC
    (K.liftC (compilePureComp MB c)) X

local notation "HXBS" => hybCompXBSum idOf K sampL queryM

private theorem exists_hybCompXBSum_of_ok {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (hw64 : 64 ≤ w)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {B : Nat}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    (hok : hybCompOK idOf K sampL queryM P c Q B)
    (hOps : CompOps fsOpB (K.liftC (compilePureComp MB c))) :
    ∃ X, hybCompXBSum idOf K sampL queryM c X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ B :=
  ⟨_, compXBSum_le_dynX_of_fsOpB hw64 K.A K.hfin K.EC _ hOps,
    fun ρ hp hρ => hok.dyn ρ hp hρ⟩

private theorem exists_hybCompXBSum_of_ok_hyb {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (hw64 : 64 ≤ w)
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop}
    {Q : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) →
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) t).denote → Prop}
    {B : Nat}
    {c : Comp (HOps0 C ℓ encT idOf)
      (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Γ t}
    (hok : hybCompOK idOf K sampL queryM P c Q B) :
    ∃ X, hybCompXBSum idOf K sampL queryM c X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ B :=
  exists_hybCompXBSum_of_ok idOf K sampL queryM hw64 hok
    (compOps_liftC_hyb idOf K sampL queryM hSampOps hQueryOps c)

private theorem liftC_ret_noOpE_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {e : HExpr Γ t} (hno : noOpE e = true) : HXBS (.ret e) (fun _ => 0) := by
  have hnoC := noOpE_compilePureExpr MB hno
  dsimp only [hybCompXBSum, compilePureComp, Fs2LiftKit.liftC, reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
  rw [liftE_of_qFree K.I₀R K.Emb K.tbl (qFree_of_noOpE K.tbl hnoC)]; exact compXBSum_ret_noOpE hnoC

private theorem liftC_bind_ret_noOpE_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {c : HComp Γ a} {Xc : EnvH Γ → Nat} (hc : HXBS c Xc) {e : HExpr (a :: Γ) b} (hno : noOpE e = true) :
    HXBS (.bind c (.ret e)) Xc :=
  compXBSum_bind_zero_right hc (liftC_ret_noOpE_hyb_sum idOf K sampL queryM hno)

private theorem liftC_callC_noOpE_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {arg : HExpr Γ a} (hno : noOpE arg = true) {body : HComp (a :: Γ) b} {Xb : EnvH (a :: Γ) → Nat} (hb : HXBS body Xb) :
    HXBS (callC arg body) (fun ρ => Xb (.cons ((compilePureExpr MB arg).eval ρ) ρ)) := by
  have hnoC := noOpE_compilePureExpr MB hno
  dsimp only [hybCompXBSum, callC, compilePureComp, Fs2LiftKit.liftC, reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC, Comp.inlR]
  rw [liftE_of_qFree K.I₀R K.Emb K.tbl (qFree_of_noOpE K.tbl hnoC)]; exact compXBSum_bind_ret_noOpE hnoC hb

private theorem liftC_ite_noOpE_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {b : HExpr Γ .bool} (hno : noOpE b = true) {c d : HComp Γ t} {Xc Xd : EnvH Γ → Nat} (hc : HXBS c Xc) (hd : HXBS d Xd) :
    HXBS (.ite b c d) (fun ρ => if (compilePureExpr MB b).eval ρ then Xc ρ else Xd ρ) := by
  have hnoC := noOpE_compilePureExpr MB hno
  dsimp only [hybCompXBSum, compilePureComp, Fs2LiftKit.liftC, reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
  rw [qFree_of_noOpE K.tbl hnoC]; exact compXBSum_ite_noOpE hnoC hc hd

private theorem liftC_caseOpt_noOpE_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {a t : Ty (HSig0 Pt ℓ)}
    {e : HExpr Γ (.opt a)} (hno : noOpE e = true) {nC : HComp Γ t} {sC : HComp (a :: Γ) t}
    {Xn : EnvH Γ → Nat} {Xs : EnvH (a :: Γ) → Nat} (hn : HXBS nC Xn) (hs : HXBS sC Xs) :
    HXBS (.caseOpt e nC sC) (fun ρ => Option.elim ((compilePureExpr MB e).eval ρ) (Xn ρ) (fun v => Xs (.cons v ρ))) := by
  have hnoC := noOpE_compilePureExpr MB hno
  dsimp only [hybCompXBSum, compilePureComp, Fs2LiftKit.liftC, reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
  rw [qFree_of_noOpE K.tbl hnoC]; exact compXBSum_caseOpt_noOpE hnoC hn hs

private theorem liftC_caseSum_noOpE_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {a b t : Ty (HSig0 Pt ℓ)}
    {e : HExpr Γ (.sum a b)} (hno : noOpE e = true) {lC : HComp (a :: Γ) t} {rC : HComp (b :: Γ) t}
    {Xl : EnvH (a :: Γ) → Nat} {Xr : EnvH (b :: Γ) → Nat} (hl : HXBS lC Xl) (hr : HXBS rC Xr) :
    HXBS (.caseSum e lC rC) (fun ρ => Sum.elim (fun x => Xl (.cons x ρ)) (fun y => Xr (.cons y ρ)) ((compilePureExpr MB e).eval ρ)) := by
  have hnoC := noOpE_compilePureExpr MB hno
  dsimp only [hybCompXBSum, compilePureComp, Fs2LiftKit.liftC, reSampC, Computational.Proofs.ReductionDsl.OpQuery.liftC]
  rw [qFree_of_noOpE K.tbl hnoC]; exact compXBSum_caseSum_noOpE hnoC hl hr

private theorem liftC_callC_noOpE_hyb_sum_eq {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {body : HComp (a :: Γ) b} {Xb : EnvH (a :: Γ) → Nat} (hb : HXBS body Xb)
    (arg : HExpr Γ a) (hno : noOpE arg = true) (ev : EnvH Γ → _) (hev : ∀ ρ, (compilePureExpr MB arg).eval ρ = ev ρ) :
    HXBS (callC arg body) (fun ρ => Xb (.cons (ev ρ) ρ)) := by
  have h := liftC_callC_noOpE_hyb_sum idOf K sampL queryM hno hb
  rwa [show (fun ρ => Xb (.cons ((compilePureExpr MB arg).eval ρ) ρ)) = fun ρ => Xb (.cons (ev ρ) ρ) from funext fun ρ => by rw [hev ρ]] at h

private theorem liftC_ite_zero_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    {b : HExpr Γ .bool} (hno : noOpE b = true) {c d : HComp Γ t} (hc : HXBS c (fun _ => 0)) (hd : HXBS d (fun _ => 0)) :
    HXBS (.ite b c d) (fun _ => 0) := by
  have h := liftC_ite_noOpE_hyb_sum idOf K sampL queryM hno hc hd
  rwa [show (fun ρ : EnvH Γ => if (compilePureExpr MB b).eval ρ then 0 else 0) = fun _ => 0 from funext fun _ => by split_ifs <;> rfl] at h

private theorem liftC_caseSum_v1_hyb_sum {sT a b t : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))}
    {lC : HComp (a :: sT :: .sum a b :: Γ) t} {rC : HComp (b :: sT :: .sum a b :: Γ) t}
    {Xl : EnvH (a :: sT :: .sum a b :: Γ) → Nat} {Xr : EnvH (b :: sT :: .sum a b :: Γ) → Nat}
    (hl : HXBS lC Xl) (hr : HXBS rC Xr) :
    HXBS (.caseSum .v1 lC rC) (fun ρ => Sum.elim (fun x => Xl (.cons x ρ)) (fun y => Xr (.cons y ρ)) (envHd (envTl ρ))) := by
  have h := liftC_caseSum_noOpE_hyb_sum (e := .v1) idOf K sampL queryM rfl hl hr
  rwa [show (fun ρ : EnvH (sT :: .sum a b :: Γ) => Sum.elim (fun x => Xl (.cons x ρ)) (fun y => Xr (.cons y ρ)) ((compilePureExpr MB (.v1 : HExpr _ _)).eval ρ)) =
      (fun ρ => Sum.elim (fun x => Xl (.cons x ρ)) (fun y => Xr (.cons y ρ)) (envHd (envTl ρ))) from
    funext fun ρ => by cases ρ with | cons _ _r0 => cases _r0 with | cons _ _ => dsimp only [Expr.v1, compilePureExpr, Expr.eval, mapPureVar, envHd, envTl]; simp only [env_get_cons_zero, env_get_cons_succ]] at h

private theorem liftC_caseSum_v0_hyb_sum {a b t : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))}
    {lC : HComp (a :: .sum a b :: Γ) t} {rC : HComp (b :: .sum a b :: Γ) t}
    {Xl : EnvH (a :: .sum a b :: Γ) → Nat} {Xr : EnvH (b :: .sum a b :: Γ) → Nat}
    (hl : HXBS lC Xl) (hr : HXBS rC Xr) :
    HXBS (.caseSum .v0 lC rC) (fun ρ => Sum.elim (fun x => Xl (.cons x ρ)) (fun y => Xr (.cons y ρ)) (envHd ρ)) := by
  have h := liftC_caseSum_noOpE_hyb_sum (e := .v0) idOf K sampL queryM rfl hl hr
  rwa [show (fun ρ : EnvH (.sum a b :: Γ) => Sum.elim (fun x => Xl (.cons x ρ)) (fun y => Xr (.cons y ρ)) ((compilePureExpr MB (.v0 : HExpr _ _)).eval ρ)) =
      (fun ρ => Sum.elim (fun x => Xl (.cons x ρ)) (fun y => Xr (.cons y ρ)) (envHd ρ)) from
    funext fun ρ => by cases ρ; dsimp only [Expr.v0, compilePureExpr, Expr.eval, mapPureVar, envHd]; simp only [env_get_cons_zero]] at h

private theorem liftC_callC_pair01_hyb_sum {a sT b : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))}
    {body : HComp (.prod a sT :: a :: sT :: Γ) b} {Xb : EnvH (.prod a sT :: a :: sT :: Γ) → Nat} (hb : HXBS body Xb) :
    HXBS (callC (.pair .v0 .v1) body) (fun ρ => Xb (.cons (envHd ρ, envHd (envTl ρ)) ρ)) :=
  liftC_callC_noOpE_hyb_sum_eq idOf K sampL queryM hb (.pair .v0 .v1) rfl _ (fun ρ => by cases ρ with | cons _ _r0 => cases _r0 with | cons _ _ => rfl)

private theorem liftC_callC_pair02_hyb_sum {a mT sT b : Ty (HSig0 Pt ℓ)} {Γ : List (Ty (HSig0 Pt ℓ))}
    {body : HComp (.prod a sT :: a :: mT :: sT :: Γ) b} {Xb : EnvH (.prod a sT :: a :: mT :: sT :: Γ) → Nat} (hb : HXBS body Xb) :
    HXBS (callC (.pair .v0 .v2) body) (fun ρ => Xb (.cons (envHd ρ, envHd (envTl (envTl ρ))) ρ)) :=
  liftC_callC_noOpE_hyb_sum_eq idOf K sampL queryM hb (.pair .v0 .v2) rfl _ (fun ρ => by cases ρ with | cons _ _r0 => cases _r0 with | cons _ _r1 => cases _r1 with | cons _ _ => rfl)

theorem encIdxBody_compXBSum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    (mSlot : ℕ) (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdealSum : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ (P : EnvH Δ →
      Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → ∃ X, HXBS (sampleIdeal ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30)
      (hsEncSum : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ (P : EnvH Δ → Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) →
      ∃ X, HXBS (sEnc iam) X ∧ ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    ∃ X, HXBS (encIdxBody aeadR (lChainPRG C.F) 1 1 (I := IHyb) (Γ := Γ) mSlot sampleIdeal specialEnc) X ∧
      ∀ ρ : EnvH (.prod (.prod .nat (.prod (Ty.base FSort.ad) (Ty.base FSort.msg))) hsTy :: Γ),
        ((envHd ρ).1.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ sessSendMaxPub ℓ) →
        EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1220000 * ℓ + 2 ^ 33 := by
  let inTy : Ty (HSig0 Pt ℓ) := .prod (.prod .nat (.prod (.base FSort.ad) (.base FSort.msg))) hsTy
  let P0 : EnvH (inTy :: Γ) → Prop := fun ρ => (envHd ρ).1.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.2.1)).length ≤ sessSendMaxPub ℓ
  let someArm : Comp (HOps0 C ℓ encT idOf) IHyb (.base FSort.rs :: inTy :: Γ) (.base FSort.ct) :=
    .ret (.op (O := HOps0 C ℓ encT idOf) (.inr .enc)
      (.pair (.var .zero) (.pair (.pair (.fst (.fst (.var (.succ .zero)))) (.fst (.snd (.fst (.var (.succ .zero)))))) (.snd (.snd (.fst (.var (.succ .zero))))))))
  have hSomeOK : HOK (fun ρ1 : EnvH (.base FSort.rs :: inTy :: Γ) => P0 (envTl ρ1)) someArm (fun _ _ => True) (0 + (20000 * ℓ + 2 ^ 29)) :=
    liftC_ret_hyb_ok idOf K sampL queryM (liftE_compileOp_ok (Pa := fun x => SlotAdBound (sessSendMaxSlot ℓ) x.2.1) idOf K sampL queryM (.inr .enc) _
      (liftE_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩) (fun ρ1 hp1 _ => by
        cases ρ1 with | cons _ ρ0 => cases ρ0 with | cons x _ => dsimp only [P0, envHd, envTl, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp1 ⊢; exact slotAdBound_of_pub_enc_len _ _ hp1.2))
      ((op_aeadEnc_ok idOf K hWin hPtF hℓ hW).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl))
  obtain ⟨Xid, hIdSum, hIdLe⟩ := hIdealSum (Δ := inTy :: Γ) (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))) rfl P0
    (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [P0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp ⊢; exact ⟨⟨trivial, trivial⟩, slotAdBound_of_pub_enc_len _ _ hp.2⟩)
  obtain ⟨Xsome, hSomeSum, hSomeLe⟩ := exists_hybCompXBSum_of_ok_hyb idOf K sampL queryM hWin.1 hSampOps hQueryOps hSomeOK
  have hRealSum : ∃ Xr, HXBS (.caseOpt (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.fst (.var .zero))) (.nat 1)))
        (sampleIdeal (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero)))))) someArm) Xr ∧
      ∀ ρ, P0 ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Xr ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
    refine ⟨_, liftC_caseOpt_noOpE_hyb_sum idOf K sampL queryM rfl hIdSum hSomeSum, fun ρ hp hρ => ?_⟩
    let kOpt := (compilePureExpr MB (.tget (hsKeysT (.snd (.var .zero))) (.sub (.fst (.fst (.var .zero))) (.nat 1)) : Expr (HOps0 C ℓ encT idOf) (inTy :: Γ) (.opt (.base FSort.rs)))).eval ρ
    change Option.elim kOpt (Xid ρ) (fun v => Xsome (.cons v ρ)) ≤ _
    rcases kOpt with _ | kv
    · exact hIdLe ρ hp hρ
    · exact (hSomeLe (.cons kv ρ) hp ⟨valFitsW_bv256 hWin kv, hρ⟩).trans (by clear * -; omega)
  obtain ⟨Xr, hRealSum0, hRealLe⟩ := hRealSum
  revert hsEncSum
  cases specialEnc with
  | none =>
      intro _; dsimp only [encIdxBody]
      refine ⟨_, liftC_ite_noOpE_hyb_sum idOf K sampL queryM rfl hIdSum hRealSum0, fun ρ hp hρ => ?_⟩
      split <;> [exact (hIdLe ρ hp hρ).trans (by clear * -; omega); exact (hRealLe ρ hp hρ).trans (by clear * -; omega)]
  | some sEnc =>
      intro hsEncSum; dsimp only [encIdxBody]
      obtain ⟨Xs, hsSum, hsLe⟩ := hsEncSum sEnc rfl (Δ := inTy :: Γ)
        (.pair (.pair (.fst (.fst (.var .zero))) (.fst (.snd (.fst (.var .zero))))) (.snd (.snd (.fst (.var .zero))))) rfl P0
        (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [P0, envHd, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Env.get] at hp ⊢; exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, hp.1, hp.2⟩)
      refine ⟨_, liftC_ite_noOpE_hyb_sum idOf K sampL queryM rfl hIdSum (liftC_ite_noOpE_hyb_sum idOf K sampL queryM rfl hsSum hRealSum0), fun ρ hp hρ => ?_⟩
      split
      · exact (hIdLe ρ hp hρ).trans (by clear * -; omega)
      · split <;> [exact (hsLe ρ hp hρ).trans (by clear * -; omega); exact (hRealLe ρ hp hρ).trans (by clear * -; omega)]

private theorem exists_compXBSum_ite_ret_bind {Γ : List (Ty (HSig0 Pt ℓ))} {a cTy t : Ty (HSig0 Pt ℓ)}
    {b : Expr (HOps0 C ℓ encT idOf) Γ .bool} {e₀ : Expr (HOps0 C ℓ encT idOf) Γ t}
    {c₁ : Comp (HOps0 C ℓ encT idOf) IHyb Γ a} {c₂ : Comp (HOps0 C ℓ encT idOf) IHyb (a :: Γ) cTy}
    {e₁ : Expr (HOps0 C ℓ encT idOf) (cTy :: a :: Γ) t} {P : EnvH Γ → Prop} {B : Nat}
    (Q : EnvH Γ → (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop) (B₂ : Nat)
    (hb_no : noOpE b = true) (he₀_no : noOpE e₀ = true) (he₁_no : noOpE e₁ = true)
    {X₁ : EnvH Γ → Nat} {X₂ : EnvH (a :: Γ) → Nat} (hc₁ : HXBS c₁ X₁) (hc₂ : HXBS c₂ X₂)
    (hsupp : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ x ∈ hybGsupp idOf K sampL queryM c₁ ρ, Q ρ x)
    (hX₂ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ x, Q ρ x → X₂ (.cons x ρ) ≤ B₂)
    (hX₁ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X₁ ρ + B₂ ≤ B) :
    ∃ X, HXBS (.ite b (.ret e₀) (.bind c₁ (.bind c₂ (.ret e₁)))) X ∧ ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ B := by
  have hComb := compXBSum_bind_of_finite K.hfin hc₁ (liftC_bind_ret_noOpE_hyb_sum idOf K sampL queryM hc₂ he₁_no)
    (fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ) Q (fun _ => B₂) (fun ρ hp x hx => hsupp ρ hp.1 hp.2 x hx) (fun ρ hp x hq => hX₂ ρ hp.1 hp.2 x hq)
  refine ⟨_, liftC_ite_noOpE_hyb_sum idOf K sampL queryM hb_no (liftC_ret_noOpE_hyb_sum idOf K sampL queryM he₀_no) hComb.1, fun ρ hp hρ => ?_⟩
  split_ifs; · exact Nat.zero_le _
  · rw [hComb.2 ρ ⟨hp, hρ⟩]; exact hX₁ ρ hp hρ

private theorem liftC_bind_hyb_sum {Γ : List (Ty (HSig0 Pt ℓ))} {a b : Ty (HSig0 Pt ℓ)}
    {c₁ : HComp Γ a} {c₂ : HComp (a :: Γ) b} {X₁ : EnvH Γ → Nat} {X₂ : EnvH (a :: Γ) → Nat}
    {P : EnvH Γ → Prop} (Q : EnvH Γ → (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) a).denote → Prop)
    (B₂ : Nat) (hc₁ : HXBS c₁ X₁) (hc₂ : HXBS c₂ X₂)
    (hsupp : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ x ∈ hybGsupp idOf K sampL queryM c₁ ρ, Q ρ x)
    (hX₂ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → ∀ x, Q ρ x → X₂ (.cons x ρ) ≤ B₂) :
    ∃ X, HXBS (.bind c₁ c₂) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ = X₁ ρ + B₂ := by
  have hComb := compXBSum_bind_of_finite K.hfin hc₁ hc₂
    (fun ρ => P ρ ∧ EnvFitsW w (aEnc ℓ Pt) ρ) Q (fun _ => B₂)
    (fun ρ hp x hx => hsupp ρ hp.1 hp.2 x hx) (fun ρ hp x hq => hX₂ ρ hp.1 hp.2 x hq)
  exact ⟨_, hComb.1, fun ρ hp hρ => hComb.2 ρ ⟨hp, hρ⟩⟩

private theorem hybCompXBSum_any {Γ : List (Ty (HSig0 Pt ℓ))} {t : Ty (HSig0 Pt ℓ)}
    (hw64 : 64 ≤ w) (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g)) (c : Comp (HOps0 C ℓ encT idOf) IHyb Γ t) :
    ∃ X, HXBS c X :=
  ⟨_, compXBSum_le_dynX_of_fsOpB hw64 K.A K.hfin K.EC _ (compOps_liftC_hyb idOf K sampL queryM hSampOps hQueryOps c)⟩

section IrredHybSum

attribute [local irreducible] hybCompXBSum hybGsupp

private theorem trChBody_compXBSum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    (maxSkip qR jPos mSlot : ℕ) (isCh : Bool)
    (hSkip : maxSkip ≤ 25000) (hqR : qR < 2 ^ 32) (hjPos : jPos < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdealSum : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ (P : EnvH Δ →
      Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → ∃ X, HXBS (sampleIdeal ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30)
      (hsEncSum : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ (P : EnvH Δ → Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) →
      ∃ X, HXBS (sEnc iam) X ∧ ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32)
    {Γ : List (Ty (HSig0 Pt ℓ))} :
    match isCh with
    | false =>
      ∃ X, HXBS (transmitBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc) X ∧
        ∀ ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (Ty.base FSort.msg)) stTy :: Γ),
          ((BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧
            HybHsOK ℓ maxSkip qR (qR - 1) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2) →
          EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1220000 * ℓ + 2 ^ 36
    | true =>
      ∃ X, HXBS (challengeBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc) X ∧
        ∀ ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (.prod (Ty.base FSort.msg) (Ty.base FSort.msg))) stTy :: Γ),
          ((BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧
            HybHsOK ℓ maxSkip qR (qR - 1) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2) →
          EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1220000 * ℓ + 2 ^ 36 := by
  have hFit1 : Fits w 1 := fits_of_lt_2pow64 hWin (by decide)
  have hNu : (maxSkip + 1) * (qR - 1) + (maxSkip + 1) < 2 ^ 60 := by
    have := Nat.mul_le_mul (show maxSkip + 1 ≤ 25001 by omega) (show qR - 1 ≤ 2 ^ 32 by omega); omega
  let inTy : Ty (HSig0 Pt ℓ) := if isCh then .prod (.prod (Ty.base FSort.ad)
    (.prod (Ty.base FSort.msg) (Ty.base FSort.msg))) stTy else .prod (.prod (Ty.base FSort.ad)
    (Ty.base FSort.msg)) stTy
  cases isCh <;> (
    dsimp only [transmitBody, challengeBody, inTy, Bool.false_eq_true, ↓reduceIte]
    have hGenOK := genUpToC_ok idOf K sampL queryM hWin hℓ hW maxSkip jPos hSkip hjPos (N := (maxSkip + 1) * (qR - 1)) hNu
      (P := fun ρ : EnvH (inTy :: Γ) => (BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧
        HybHsOK ℓ maxSkip qR (qR - 1) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2)
      (.add (hsLastSent (.fst (.snd .v0))) (.nat 1)) rfl (.snd .v0) rfl
      (fun ρ hp _ => by cases ρ with | cons x _ => dsimp only [envHd] at hp; let lsN : ℕ := x.2.1.1.1.1.2; have hls : lsN ≤ qR - 1 := hp.2.1.1; exact ⟨⟨trivial, hFit1, fits_of_lt_2pow64 hWin (by change lsN + 1 < 2 ^ 64; omega)⟩, trivial, hp.2.1.2.2.2.2.2.2.2.1, hp.2.2⟩)
    obtain ⟨Xgen, hGenSum, hGenLe⟩ := exists_hybCompXBSum_of_ok_hyb idOf K sampL queryM hWin.1 hSampOps hQueryOps hGenOK
    obtain ⟨Xenc, hEncSum, hEncLe⟩ := encIdxBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW hSampOps hQueryOps mSlot sampleIdeal specialEnc hIdealSum hsEncSum (Γ :=
      stTy :: _ :: Γ)
    refine exists_compXBSum_ite_ret_bind idOf K sampL queryM (fun _ s' => ValFitsW w (aEnc ℓ Pt) (HybStT ℓ Pt) s')
      (1220000 * ℓ + 2 ^ 33) rfl rfl rfl hGenSum (liftC_callC_noOpE_hyb_sum idOf K sampL queryM rfl hEncSum)
      (fun _ hp hρ _ hs' => hybCompOK_valFitsW idOf K sampL queryM hGenOK hp hρ hs') ?_
      (fun ρ hp hρ => (Nat.add_le_add_right (hGenLe ρ hp hρ) _).trans (by clear * - hSkip; omega))
    intro ρ hp hρ s' hs'Fit
    cases ρ with | cons x ρt =>
      dsimp only [envHd, hsLastSent, hsB, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar] at hp ⊢
      simp only [env_get_cons_zero, env_get_cons_succ]
      let lsN : ℕ := x.2.1.1.1.1.2
      have hls : lsN ≤ qR - 1 := hp.2.1.1
      have hls1 : Fits w (lsN + 1) := fits_of_lt_2pow64 hWin (by omega)
      refine hEncLe _ ⟨by change lsN + 1 < 2 ^ 60; omega, hp.1⟩ ?_
      first | exact ⟨⟨⟨hls1, hρ.1.1⟩, hs'Fit.1⟩, hs'Fit, hρ⟩
            | exact ⟨⟨⟨hls1, hρ.1.1.1, by let b0 : Bool := x.2.1.1.1.1.1; change ValFitsW _ _ _ (if b0 = true then x.1.2.2 else x.1.2.1); cases b0 <;> [exact hρ.1.1.2.1; exact hρ.1.1.2.2]⟩, hs'Fit.1⟩, hs'Fit, hρ⟩)

theorem transmitBody_compXBSum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    (maxSkip qR jPos mSlot : ℕ) (hSkip : maxSkip ≤ 25000) (hqR : qR < 2 ^ 32) (hjPos : jPos < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdealSum : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ (P : EnvH Δ →
      Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → ∃ X, HXBS (sampleIdeal ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30)
      (hsEncSum : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ (P : EnvH Δ → Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) →
      ∃ X, HXBS (sEnc iam) X ∧ ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32)
      {Γ : List (Ty (HSig0 Pt ℓ))} :
    ∃ X, HXBS (transmitBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc) X ∧
      ∀ ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (Ty.base FSort.msg)) stTy :: Γ),
        ((BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧
          HybHsOK ℓ maxSkip qR (qR - 1) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2) →
        EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1220000 * ℓ + 2 ^ 36 :=
  trChBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW hSampOps hQueryOps maxSkip qR jPos mSlot false hSkip hqR hjPos sampleIdeal specialEnc hIdealSum hsEncSum

theorem challengeBody_compXBSum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    (maxSkip qR jPos mSlot : ℕ) (hSkip : maxSkip ≤ 25000) (hqR : qR < 2 ^ 32) (hjPos : jPos < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct)))
    (hIdealSum : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ (P : EnvH Δ →
      Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → ∃ X, HXBS (sampleIdeal ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30)
      (hsEncSum : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ (P : EnvH Δ → Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) →
      ∃ X, HXBS (sEnc iam) X ∧ ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32)
      {Γ : List (Ty (HSig0 Pt ℓ))} :
    ∃ X, HXBS (challengeBody aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) (Γ := Γ) maxSkip jPos mSlot sampleIdeal specialEnc) X ∧
      ∀ ρ : EnvH (.prod (.prod (Ty.base FSort.ad) (.prod (Ty.base FSort.msg) (Ty.base FSort.msg))) stTy :: Γ),
        ((BitCodec.encode (fig8PubAdOfV (envHd ρ).1.1)).length ≤ sessSendMaxPub ℓ ∧
          HybHsOK ℓ maxSkip qR (qR - 1) (envHd ρ).2.1 ∧ HybSlotOK (envHd ρ).2.2) →
        EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1220000 * ℓ + 2 ^ 36 :=
  trChBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW hSampOps hQueryOps maxSkip qR jPos mSlot true hSkip hqR hjPos sampleIdeal specialEnc hIdealSum hsEncSum

theorem hybHandlePreC_compXBSum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (hSampOps : ∀ s, CompOps (fsPreOpB C encT) (sampL s))
    (hQueryOps : ∀ g, CompOps (fsPreOpB C encT) (queryM g))
    (jPos mSlot : ℕ) (la : Bool) (hjPos : jPos < 2 ^ 60) (hmSlot : mSlot < 2 ^ 60)
    (sampleIdeal : ∀ {Δ}, HExpr Δ (.prod .nat (.base .ad)) → HComp Δ (.base .ct))
      (specialEnc : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      HComp Δ (.base .ct))) (specialDec : Option (∀ {Δ}, HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      HComp Δ (.opt (.base .msg))))
    (hIdealSum : ∀ {Δ} (ia : HExpr Δ (.prod .nat (.base .ad))), noOpE ia = true → ∀ (P : EnvH Δ →
      Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAFit ia ρ) → ∃ X, HXBS (sampleIdeal ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30)
      (hsEncSum : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ}
      (iam : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .msg))), noOpE iam = true →
      ∀ (P : EnvH Δ → Prop), (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAMFit iam ρ) →
      ∃ X, HXBS (sEnc iam) X ∧ ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32)
      (hsDec : ∀ sDec, specialDec = some sDec → ∀ {Δ}
      (iae : HExpr Δ (.prod (.prod .nat (.base .ad)) (.base .ct))), noOpE iae = true → ∀ {P : EnvH Δ →
      Prop}, (∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → IAEFit iae ρ) → HOK P (sDec iae)
      (fun _ _ => True) (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24)) :
    ∃ XP, HXBS (hybHandlePreC aeadR (lChainPRG C.F) 1 1 (I₀ := I₀_hyb) maxForwardJumps (fsQ q) jPos mSlot la sampleIdeal specialEnc specialDec) XP ∧
      ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (m + 1) s →
        XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q := by
  by_cases hqRpos : 0 < fsQ q
  · have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
    let trQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.base FSort.msg)
    let chQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod (.base FSort.msg) (.base FSort.msg))
    let dlQTy : Ty (HSig0 Pt ℓ) := .prod (.base FSort.ad) (.prod .nat (.base FSort.ct))
    let r1Ty : Ty (HSig0 Pt ℓ) := .sum chQTy (.sum .unit (.sum .unit (.sum dlQTy dlQTy)))
    let r2Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum .unit (.sum dlQTy dlQTy))
    let r3Ty : Ty (HSig0 Pt ℓ) := .sum .unit (.sum dlQTy dlQTy)
    let r4Ty : Ty (HSig0 Pt ℓ) := .sum dlQTy dlQTy
    dsimp only [hybHandlePreC]
    obtain ⟨Xtr, hTrBodySum, hTrLe⟩ := transmitBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW hSampOps hQueryOps maxForwardJumps (fsQ q) jPos mSlot le_rfl hqR32 hjPos sampleIdeal specialEnc hIdealSum hsEncSum (Γ :=
      [trQTy, stTy, ratchetQ])
    obtain ⟨Xch, hChBodySum, hChLe⟩ := challengeBody_compXBSum idOf K sampL queryM hWin hPtF hℓ hW hSampOps hQueryOps maxForwardJumps (fsQ q) jPos mSlot le_rfl hqR32 hjPos sampleIdeal specialEnc hIdealSum hsEncSum (Γ :=
      [chQTy, r1Ty, stTy, ratchetQ])
    obtain ⟨Xcs, hCsArmSum, hCsLe⟩ := exists_hybCompXBSum_of_ok_hyb idOf K sampL queryM hWin.1 hSampOps hQueryOps
      (csArm_ok (qep := qep) (q := q) (n := n) idOf K sampL queryM hWin hℓ hW maxForwardJumps (fsQ q) 0 la hqRpos hqR32 (t1 := r1Ty) (t2 := r2Ty) (Γ := [ratchetQ]))
    obtain ⟨Xdl, hDlArmSum, hDlLe⟩ := exists_hybCompXBSum_of_ok_hyb idOf K sampL queryM hWin.1 hSampOps hQueryOps
      (dlIjArm_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW maxForwardJumps (fsQ q) 0 jPos mSlot la false le_rfl hqRpos hqR32 hjPos hmSlot specialDec hsDec (t1 :=
        r1Ty) (t2 := r2Ty) (t3 := r3Ty) (t4 := r4Ty) (Γ := [ratchetQ]))
    obtain ⟨Xij, hIjArmSum, hIjLe⟩ := exists_hybCompXBSum_of_ok_hyb idOf K sampL queryM hWin.1 hSampOps hQueryOps
      (dlIjArm_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW maxForwardJumps (fsQ q) 0 jPos mSlot la true le_rfl hqRpos hqR32 hjPos hmSlot specialDec hsDec (t1 :=
        r1Ty) (t2 := r2Ty) (t3 := r3Ty) (t4 := r4Ty) (Γ := [ratchetQ]))
    refine ⟨_, liftC_caseSum_v1_hyb_sum idOf K sampL queryM
        (liftC_bind_ret_noOpE_hyb_sum idOf K sampL queryM (liftC_callC_pair01_hyb_sum idOf K sampL queryM hTrBodySum) rfl)
        (liftC_caseSum_v0_hyb_sum idOf K sampL queryM
          (liftC_bind_ret_noOpE_hyb_sum idOf K sampL queryM (liftC_callC_pair02_hyb_sum idOf K sampL queryM hChBodySum) rfl)
          (liftC_caseSum_v0_hyb_sum idOf K sampL queryM hCsArmSum
            (liftC_caseSum_v0_hyb_sum idOf K sampL queryM
              (liftC_ite_zero_hyb_sum idOf K sampL queryM rfl (liftC_ret_noOpE_hyb_sum idOf K sampL queryM rfl) (liftC_ret_noOpE_hyb_sum idOf K sampL queryM rfl))
              (liftC_caseSum_v0_hyb_sum idOf K sampL queryM hDlArmSum hIjArmSum)))),
      fun m t s ht hm hs => ?_⟩
    have hEnv : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) := ⟨hs.1, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩
    have hHs1 : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q - 1) s.1 := hs.2.1.mono (by omega)
    rcases t with (((((⟨_, _⟩ | ⟨_, _, _⟩) | ⟨⟩) | ⟨⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> (dsimp only [fsaeadRatchetCodec] at hEnv ⊢; simp only [envHd_cons, envTl_cons, Sum.elim])
    · refine Nat.le_trans (hTrLe _ ⟨(pubQIn_transmit ht).1, hHs1, hs.2.2⟩ ⟨⟨hEnv.2.1, hs.1⟩, hEnv.2.1, hEnv⟩) (by clear * -; dsimp only [fsOtherXMax]; omega)
    · refine Nat.le_trans (hChLe _ ⟨(pubQIn_challenge ht).1, hHs1, hs.2.2⟩ ⟨⟨hEnv.2.1, hs.1⟩, hEnv.2.1, hEnv.2.1, hEnv⟩) (by clear * -; dsimp only [fsOtherXMax]; omega)
    · refine Nat.le_trans (hCsLe _ ⟨hHs1, hs.2.2⟩ ⟨hEnv.2.1, hEnv.2.1, hEnv.2.1, hEnv⟩) (by clear * -; dsimp only [fsOtherXMax]; omega)
    · exact Nat.zero_le _
    · have hq := pubQIn_deliver ht; have h1 := hq.1; have h23 := hq.2.2.1
      refine Nat.le_trans (hDlLe _ (by simp only [envHd_cons, envTl_cons]; exact ⟨h1, by omega, by dsimp only [WireSaltCtBound]; omega, hHs1, hs.2.2⟩) ⟨hEnv.2.1, hEnv.2.1, hEnv.2.1, hEnv.2.1, hEnv.2.1, hEnv⟩) (by clear * -; dsimp only [fsOtherXMax, sessQueryMaxPub]; omega)
    · have hq := pubQIn_inject ht; have h1 := hq.1; have h23 := hq.2.2.1
      refine Nat.le_trans (hIjLe _ (by simp only [envHd_cons, envTl_cons]; exact ⟨h1, by omega, by dsimp only [WireSaltCtBound]; omega, hHs1, hs.2.2⟩) ⟨hEnv.2.1, hEnv.2.1, hEnv.2.1, hEnv.2.1, hEnv.2.1, hEnv⟩) (by clear * -; dsimp only [fsOtherXMax, sessQueryMaxPub]; omega)
  · obtain ⟨XP, hXP⟩ := hybCompXBSum_any idOf K sampL queryM hWin.1 hSampOps hQueryOps _
    exact ⟨XP, hXP, fun m _ _ _ hm _ => absurd (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) hqRpos⟩

end IrredHybSum

/-! #### Remaining 5 Phases (`prgInit_ok`, `multiInit_ok`, `hybChDoneC_ok`, `hybResumeC_ok`, `hybHandlePostC_ok`, `hybFinishC_ok`, `hybFinishAuthC_ok`) & `hyb_reachOK2QYT` -/

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
private theorem hybHsOK_init {maxSkip qR : ℕ} (b : Bool) :
    HybHsOK (Pt := Pt) ℓ maxSkip qR 0 ((((b, 0), (none, 0)), (false, false, false)), (([], []), ((0, fun _ => none), (none, fun _ => false)))) :=
  ⟨le_rfl, (fun _ h => nomatch h), le_rfl, le_rfl, (fun _ h => nomatch h), le_rfl, (fun _ h => nomatch h), le_rfl, fun _ h => Bool.noConfusion h⟩

theorem prgInit_ok (hWin : RAMWordWindow w) (maxSkip qR j : ℕ) (hj : j / 2 < 2 ^ 60)
    (rc : BitVec 256 × BitVec 256) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          [.prod (.base FSort.ss) (.base FSort.rs)]) => ρ = .cons rc .nil)
      (.bind (Comp.sample (O := HOps0 C ℓ encT idOf)
          (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
          (Sum.inr .bool) .unit)
        (.ret (.pair .unit (.pair (initHSE .v0) (.inr (.inr (.pair (.nat (j / 2)) .v1)))))))
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
        HybHsOK ℓ maxSkip qR 0 y.2.1 ∧ HybSlotOK y.2.2)
      (fsOtherXMax ℓ n q) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  have hFitJ : Fits w (j / 2) := fits_of_lt_2pow64 hWin (by omega)
  apply hybCompOK.weaken_B
  · exact liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (liftC_sampleBool_hyb_ok idOf K sampL queryM _)
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
        (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, ⟨hFitJ, trivial⟩⟩⟩)
        (fun ρ1 _ _ => by cases ρ1 with | cons b _r0 => cases _r0 with | cons _ _ => exact ⟨hybHsOK_init b, fun pm hpm => by injection hpm with h1; injection h1 with h2; subst h2; exact hj⟩))
  · dsimp only [fsOtherXMax]; omega

theorem multiInit_ok (hWin : RAMWordWindow w) (maxSkip qR : ℕ) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [.unit]) =>
        ρ = .cons () .nil)
      (.bind (Comp.sample (O := HOps0 C ℓ encT idOf)
          (I := I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
          (Sum.inr .bool) .unit)
        (.ret (.pair .unit (.pair (initHSE .v0) (.inl .unit)))))
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
        HybHsOK ℓ maxSkip qR 0 y.2.1 ∧ HybSlotOK y.2.2)
      (fsOtherXMax ℓ n q) := by
  have hFit0 : Fits w 0 := fits_of_lt_2pow64 hWin (by decide)
  apply hybCompOK.weaken_B
  · exact liftC_bind_hyb_ok idOf K sampL queryM (Qa := fun _ _ => True) (liftC_sampleBool_hyb_ok idOf K sampL queryM _)
      (liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl
        (fun _ _ _ => ⟨trivial, ⟨⟨⟨⟨⟨trivial, hFit0⟩, ⟨trivial, hFit0⟩⟩, ⟨trivial, ⟨trivial, trivial⟩⟩⟩, ⟨⟨trivial, trivial⟩, ⟨⟨hFit0, trivial⟩, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩⟩)
        (fun ρ1 _ _ => by cases ρ1 with | cons b _ => exact ⟨hybHsOK_init b, fun _ h => nomatch h⟩))
  · dsimp only [fsOtherXMax]; omega

theorem hybChDoneC_ok (s : (HybStT ℓ Pt).denote) (b : Bool) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ)) [stTy, .bool]) =>
        ρ = .cons s (.cons b .nil))
      (hybChDoneC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)
      (fun _ _ => True)
      (fsOtherXMax ℓ n q) := by
  dsimp only [hybChDoneC]; apply hybCompOK.weaken_B; · exact hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial)
  · exact Nat.zero_le _

theorem hybResumeC_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool) (t : (FsPubG Pt ℓ).Domain) (pv y : Unit) (s : (HybStT ℓ Pt).denote)
    (hp : HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          [stTy, .unit, .unit]) =>
        ρ = .cons s (.cons pv (.cons y .nil)))
      (hybResumeC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (I₀ := I₀_hyb) maxForwardJumps (fsQ q) la)
      (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1)
      (fsOtherXMax ℓ n q) := by
  obtain ⟨⟨uCr, rfl⟩, _, hHs, hSl⟩ := hp
  have hHsQ : HybHsOK ℓ maxForwardJumps (fsQ q) (fsQ q) s.1 := by simpa using hHs
  exact (corruptReceiverResumeBody_ok idOf K sampL queryM hWin hℓ hW maxForwardJumps (fsQ q) la le_rfl (lt_trans (fsQ_lt_pow31 hq32).1 (by decide)) (Γ := [.unit, .unit])).conseq
    (fun ρ hρ => by subst hρ; exact ⟨hHsQ, hSl⟩)
    (fun _ v _ ⟨⟨o, ho⟩, hsz⟩ => ⟨Or.inr ⟨o, ho⟩, by rw [ho]; cases h : o with | none => exact trivial | some _ => exact hsz _ (ho.trans (by rw [h]))⟩)
    (by have : maxForwardJumps = 25000 := rfl; rw [this]; dsimp only [fsOtherXMax]; omega)

theorem hybHandlePostC_ok (t : (FsPubG Pt ℓ).Domain) (s : (HybStT ℓ Pt).denote) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          [stTy, ratchetQ]) =>
        ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))
      (hybHandlePostC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)
      (fun _ v => v.1 = .inl none)
      (fsOtherXMax ℓ n q) := by
  dsimp only [hybHandlePostC]; apply hybCompOK.weaken_B
  · exact liftC_ret_noOpE_hyb_ok idOf K sampL queryM rfl (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl)
  · exact Nat.zero_le _

theorem hybFinishC_ok (la : Bool) (s : (HybStT ℓ Pt).denote) (b : Bool) (y : Unit) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          [stTy, .bool, .unit]) =>
        ρ = .cons s (.cons b (.cons y .nil)))
      (hybFinishC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1 la)
      (fun _ _ => True)
      (fsOtherXMax ℓ n q) := by
  dsimp only [hybFinishC]
  exact (hRetT idOf K sampL queryM rfl (fun _ _ _ => by dsimp only [orE, beqBoolE, hsLf, hsB, hsWin, Expr.v0, Expr.v1, compilePureExpr, mkHybMacroBundle, exprFitsW]; repeat' first | exact trivial | refine ⟨?_, ?_⟩ | split)).weaken_B (Nat.zero_le _)

theorem hybFinishAuthC_ok (s : (HybStT ℓ Pt).denote) (b : Bool) (y : Unit) :
    hybCompOK idOf K sampL queryM
      (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
          [stTy, .bool, .unit]) =>
        ρ = .cons s (.cons b (.cons y .nil)))
      (hybFinishAuthC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1)
      (fun _ _ => True)
      (fsOtherXMax ℓ n q) := by
  dsimp only [hybFinishAuthC]; apply hybCompOK.weaken_B; · exact hRetT idOf K sampL queryM rfl (fun _ _ _ => trivial)
  · exact Nat.zero_le _

omit [DecidableEq Pt] in
theorem hyb_reachOK2QYT
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {rIn : Ty (atomicSig ℓ Pt)} {x : rIn.denote}
    (hx_fit : ValFitsW w (aEnc ℓ Pt) rIn x)
    (cInit : Comp (atomicFsOps ℓ Pt C encT) K.padI [rIn] (.prod .unit (HybStT ℓ Pt)))
    (cPre : Comp (atomicFsOps ℓ Pt C encT) K.padI
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))
        (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (cCD : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .bool] .unit)
    (cRes : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cPost : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (cFin : Comp (atomicFsOps ℓ Pt C encT) K.padI [HybStT ℓ Pt, .bool, .unit] .bool)
    {Bi : ℕ} (Bp : (FsPubG Pt ℓ).Domain → ℕ) {Br Bo : ℕ}
    (hInit : K.ok (fun ρ => ρ = .cons x .nil) cInit
      (fun _ y => HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2) Bi)
    (hPre : ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (m + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) cPre
        (fun _ y => HybPrePost maxForwardJumps (fsQ q) m t y) (Bp t))
    (hRes : ∀ t pv s y, PubQIn Pt ℓ w n t →
      HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
      K.ok (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) cRes
        (fun _ v => RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1) Br)
    (hPost : ∀ m t s, PubQIn Pt ℓ w n t → m < fsQ q → HybReach2 ℓ w Pt (m + 1) s →
      K.ok (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) cPost
        (fun _ v => v.1 = .inl none) Bo) :
    ReachOK2QYT
      ({ σ := HybStT ℓ Pt, π := .unit,
         init := cInit, handlePre := cPre, chDone := cCD,
         resume := cRes, handlePost := cPost, finish := cFin } :
        TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) K.padI (FsPubG Pt ℓ)
          (fsaeadRatchetCodec ℓ Pt) rIn .unit .bool .unit .unit .bool)
      K.A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt)
      (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps (fsQ q) Pt)
      (fsQ q) (fsQ q) x where
  rInit v hv := by
    have hρ : EnvFitsW w (aEnc ℓ Pt) (.cons x .nil) := ⟨hx_fit, trivial⟩
    have hvF := compFitsW_val w (aEnc ℓ Pt) K.A cInit (.cons x .nil) hρ
      (hInit.fits _ rfl hρ) v hv
    have hvP := hInit.post _ rfl hρ v hv
    exact ⟨hvF.2, by simpa using hvP.1, hvP.2⟩
  rPre m s hm hs t ht v hv := by
    have hρ : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) :=
      ⟨hs.1, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩
    have ok := hPre m t s ht hm hs
    have hvF := compFitsW_val w (aEnc ℓ Pt) K.A cPre _ hρ (ok.fits _ rfl hρ) v hv
    have hvP := ok.post _ rfl hρ v hv
    rcases v with u | u
    · exact ⟨hvF.2, hvP.2.1, hvP.2.2⟩
    · exact ⟨hvP.1, hvF.2.2, by simpa using hvP.2.1, hvP.2.2⟩
  rCD _ _ _ hs := hs.1
  rRes t pv s ht hs y _ v hv := by
    have hρ : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons pv (.cons y .nil))) :=
      ⟨hs.2.1, trivial, trivial, trivial⟩
    have ok := hRes t pv s y ht hs
    exact (compFitsW_val w (aEnc ℓ Pt) K.A cRes _ hρ (ok.fits _ rfl hρ) v hv).2
  rPost m s hm hs t ht v hv := by
    have hρ : EnvFitsW w (aEnc ℓ Pt) (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) :=
      ⟨hs, valFitsW_qenc_of_pubQIn hWin hℓ hW ht, trivial⟩
    have ok := hPost m t s ht hm hs
    exact (compFitsW_val w (aEnc ℓ Pt) K.A cPost _ hρ (ok.fits _ rfl hρ) v hv).2

end KitBundleHelpers

/-! ### Concrete Callbacks for `coinLiftKit` and `slotLiftKit` -/

section ConcreteCallbacks

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {encT : Pt → PublicKey} (idOf : Party → IdentityKey) (hw : 0 < w)

@[expose, reducible] def prgSampL :
    (s : (Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).smp.Samp) →
    Comp (atomicFsOps ℓ Pt C encT) (coinLiftKit ℓ Pt C encT w hw n).I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).smp.sTy s))
  | .inl e => nomatch e
  | .inr () => sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (UniformSamplerTag.base b) .unit)

@[expose, reducible] def prgQueryM :
    (g : (Iface.withSamp (prgIface (HSig0 Pt ℓ))
      (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).Tag) →
    Comp (atomicFsOps ℓ Pt C encT) (coinLiftKit ℓ Pt C encT w hw n).I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((Iface.withSamp (prgIface (HSig0 Pt ℓ))
          (idealSamplers (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
            (lIdeal C clampedProtoSignalCodec ℓ encT) 1)).cod g)) :=
  fun g => nomatch g

@[expose, reducible] def slotSampL :
    (s : (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1).smp.Samp) →
    Comp (atomicFsOps ℓ Pt C encT) (slotLiftKit ℓ Pt C encT w hw n).I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).smp.sTy s))
  | () => sampleIdealComp ℓ Pt C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)

@[expose, reducible] def slotQueryM :
    (g : (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1).Tag) →
    Comp (atomicFsOps ℓ Pt C encT) (slotLiftKit ℓ Pt C encT w hw n).I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ))
        ((otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1).cod g))
  | .enc => Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero)
  | .dec => Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero)

private theorem sampleIdeal_ok_gen {K : Fs2LiftKit ℓ Pt C encT w hw n}
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    {sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))}
    {queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))} (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad))) (hno : noOpE ia = true)
    (c : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ (.base .ct))
    (hc : compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) c =
      .bind (.ret (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia))
        (compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit))))
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop} {B : ℕ} (hB : 2 ^ 43 ≤ B)
    (hia : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia) ρ ∧
      SlotAdBound (sessSendMaxSlot ℓ) ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia).eval ρ)) :
    hybCompOK idOf K sampL queryM P c (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) B := by
  let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
  have hnb : nBlocks ℓ ≤ 62501 := by unfold nBlocks; omega
  dsimp only [hybCompOK]; rw [hc]
  change K.ok P (.bind (K.liftE (compilePureExpr MB ia))
    (K.liftC (compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit))))) _ _
  rw [K.liftC_compWkTop1]
  refine (SessOK.bind (Qa := fun _ (x : slotAdT.denote) => SlotAdBound (sessSendMaxSlot ℓ) x)
    (liftE_noOpE_ok K (noOpE_compilePureExpr MB hno) (fun ρ hp hρ => (hia ρ hp hρ).1) (fun ρ hp hρ => (hia ρ hp hρ).2))
    ((sessOK_wkTop1 (P := SlotAdBound (sessSendMaxSlot ℓ)) (Q := fun _ c => WireSaltCtBound (24 * ℓ + 2 ^ 16) c)
      (K.liftC_sampleIdealComp_ok hWin hPtF hℓ hW)).conseq (fun _ h => h.2) (fun _ _ _ hc => wireSaltCtBound_24_imp_slotEnc hc) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by nlinarith)

private theorem sampleIdeal_sum_gen {K : Fs2LiftKit ℓ Pt C encT w hw n}
    {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    {sampL : (s : I₀_hyb.smp.Samp) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sDom s)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.smp.sTy s))}
    {queryM : (g : I₀_hyb.Tag) → Comp (atomicFsOps ℓ Pt C encT) K.I₀
      [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.dom g)]
      (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀_hyb.cod g))}
    (hWin : RAMWordWindow w) (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))} (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad))) (hno : noOpE ia = true)
    (c : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) Δ (.base .ct))
    (hc : compilePureComp (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) c =
      .bind (.ret (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia))
        (compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit))))
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop)
    (hia : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt) (compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia) ρ ∧
      SlotAdBound (sessSendMaxSlot ℓ) ((compilePureExpr (mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM) ia).eval ρ)) :
    ∃ X, hybCompXBSum idOf K sampL queryM c X ∧ ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30 := by
  let MB := mkHybMacroBundle C encT idOf K I₀_hyb sampL queryM
  have hnoC := noOpE_compilePureExpr MB hno
  obtain ⟨Xwk, hWkSum, hWkLe⟩ := K.compXBSum_compWkTop1_sampleIdealComp (Γ := mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) hWin hPtF hℓ hW
  dsimp only [hybCompXBSum]; rw [hc]
  change ∃ X, CompXBSum K.A _ K.EC (.bind (K.liftE (compilePureExpr MB ia))
    (K.liftC (compWkTop1 (sampleIdealComp ℓ Pt C encT (fun b => Comp.sample (I := K.I₀) (UniformSamplerTag.base b) .unit))))) X ∧ _
  rw [liftE_eq_ret_of_qFree K (qFree_of_noOpE K.tbl hnoC)]
  exact ⟨_, compXBSum_bind_ret_noOpE hnoC hWkSum, fun ρ hp hρ =>
    let ⟨hfitE, hsa⟩ := hia ρ hp hρ; hWkLe _ hsa (exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfitE)⟩

theorem coinSampleIdeal_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
    (hno : noOpE ia = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (hia : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (coinLiftKit ℓ Pt C encT w hw n) _
          (prgSampL (Pt := Pt) hw) (prgQueryM (Pt := Pt) hw)) ia) ρ ∧
      SlotAdBound (sessSendMaxSlot ℓ)
        ((compilePureExpr (mkHybMacroBundle C encT idOf (coinLiftKit ℓ Pt C encT w hw n) _
          (prgSampL (Pt := Pt) hw) (prgQueryM (Pt := Pt) hw)) ia).eval ρ)) :
    hybCompOK idOf (coinLiftKit ℓ Pt C encT w hw n)
      (prgSampL (Pt := Pt) hw) (prgQueryM (Pt := Pt) hw) P
      (Comp.sample (O := HOps0 C ℓ encT idOf)
        (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44) :=
  sampleIdeal_ok_gen idOf hw hWin hPtF hℓ hW ia hno _ rfl (by decide) hia

theorem coinSampleIdeal_sum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
    (hno : noOpE ia = true)
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop)
    (hia : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (coinLiftKit ℓ Pt C encT w hw n) _
          (prgSampL (Pt := Pt) hw) (prgQueryM (Pt := Pt) hw)) ia) ρ ∧
      SlotAdBound (sessSendMaxSlot ℓ)
        ((compilePureExpr (mkHybMacroBundle C encT idOf (coinLiftKit ℓ Pt C encT w hw n) _
          (prgSampL (Pt := Pt) hw) (prgQueryM (Pt := Pt) hw)) ia).eval ρ)) :
    ∃ X, hybCompXBSum idOf (coinLiftKit ℓ Pt C encT w hw n)
        (prgSampL (Pt := Pt) hw) (prgQueryM (Pt := Pt) hw)
        (Comp.sample (O := HOps0 C ℓ encT idOf)
          (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30 :=
  sampleIdeal_sum_gen idOf hw hWin hPtF hℓ hW ia hno _ rfl P hia

theorem slotSampleIdeal_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
    (hno : noOpE ia = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (hia : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) ia) ρ ∧
      SlotAdBound (sessSendMaxSlot ℓ)
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) ia).eval ρ)) :
    hybCompOK idOf (slotLiftKit ℓ Pt C encT w hw n)
      (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw) P
      (Comp.sample (O := HOps0 C ℓ encT idOf)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44) :=
  sampleIdeal_ok_gen idOf hw hWin hPtF hℓ hW ia hno _ rfl (by decide) hia

theorem slotSampleIdeal_sum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (ia : Expr (HOps0 C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
    (hno : noOpE ia = true)
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop)
    (hia : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) ia) ρ ∧
      SlotAdBound (sessSendMaxSlot ℓ)
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) ia).eval ρ)) :
    ∃ X, hybCompXBSum idOf (slotLiftKit ℓ Pt C encT w hw n)
        (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)
        (Comp.sample (O := HOps0 C ℓ encT idOf)
          (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1210000 * ℓ + 2 ^ 30 :=
  sampleIdeal_sum_gen idOf hw hWin hPtF hℓ hW ia hno _ rfl P hia

private theorem otQueryEnc_ok_aux (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) {Δ : List (Ty (HSig0 Pt ℓ))}
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop} :
    let K := slotLiftKit ℓ Pt C encT w hw n
    let reqT : Ty (HSig0 Pt ℓ) := .prod (.prod .nat (.base .ad)) (.base .msg)
    hybCompOK idOf K (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)
      (fun ρ1 : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (reqT :: Δ)) =>
        P (envTl ρ1) ∧ (envHd ρ1).1.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ1).1.2)).length ≤ sessSendMaxPub ℓ)
      (Comp.query (O := HOps0 C ℓ encT idOf)
        (I := Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
          (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
        CryptoGames.OTCCA.Costed.OtccaTag.enc .v0)
      (fun _ oc => ∀ c, oc = some c → WireSaltCtBound (fsSlotAnsCap ℓ .enc) c)
      (0 + (8000 * ℓ + 2 ^ 31)) := by
  intro K reqT
  dsimp only [hybCompOK, compilePureComp, mkHybMacroBundle, slotQueryM]
  change K.ok _ (.bind (K.liftE (.var .zero))
    (K.liftC (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.enc (.var .zero))))) _ _
  rw [K.liftC_compWkTop1]
  exact slotLiftKit_queryEnc_ok hWin hℓ hW C encT hw
    (e := (.var .zero : Expr (atomicFsOps ℓ Pt C encT) (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (reqT :: Δ)) (.prod slotAdT PlainT)))
    (liftE_noOpE_ok K rfl (fun _ _ _ => trivial) (fun ρ1 hp1 _ => by
      cases ρ1; exact ⟨lt_trans hp1.2.1 (by omega : (2 : ℕ) ^ 60 < 2 ^ 64), hp1.2.2⟩))

theorem otSpecialEncC_ok (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (iam : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
    (hno : noOpE iam = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (hiam : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iam) ρ ∧
      ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
        (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iam).eval ρ).1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iam).eval ρ).1.2)).length ≤
        sessSendMaxPub ℓ) :
    hybCompOK idOf (slotLiftKit ℓ Pt C encT w hw n)
      (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw) P
      (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam)
      (fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct) (2 ^ 44) := by
  let K := slotLiftKit ℓ Pt C encT w hw n
  dsimp only [otSpecialEncC]
  apply hybCompOK.weaken_B
  · exact liftC_callC_noOpE_ok idOf K (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw) hno
      (Qa := fun _ (x : (ℕ × fig8PubAdT.denote) × Plain ℓ) =>
        x.1.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV x.1.2)).length ≤ sessSendMaxPub ℓ)
      (fun ρ hp hρ => ⟨(hiam ρ hp hρ).1, (hiam ρ hp hρ).2⟩)
      (liftC_bind_hyb_ok idOf K _ _ (otQueryEnc_ok_aux idOf hw hWin hℓ hW (P := P))
        (liftC_caseOpt_hyb_ok idOf K _ _ (Pn := fun _ => True)
          (Ps := fun _ ct => WireSaltCtBound (fsSlotAnsCap ℓ .enc) ct)
          (liftE_noOpE_hyb_ok idOf K _ _ rfl (fun _ _ _ => trivial)
            (fun ρ2 hp2 _ => ⟨fun _ => trivial, fun ct hct => by cases ρ2; exact hp2.2 ct hct⟩))
          (sampleIdeal_ok_gen idOf hw hWin hPtF hℓ hW (.fst .v1) rfl _ rfl (B := 2 ^ 43) le_rfl
            (fun ρ2 hp2 _ => by cases ρ2 with | cons _ ρ1 => cases ρ1; simp only [envHd_cons, envTl_cons] at hp2; exact ⟨trivial, slotAdBound_of_pub_enc_len _ _ hp2.1.1.2.2⟩))
          (liftC_ret_noOpE_hyb_ok idOf K _ _ rfl (fun _ _ _ => trivial) (fun ρ3 hp3 _ => by cases ρ3; exact hp3.2))))
  · omega

section
attribute [local irreducible] wireEval

theorem otSpecialEncC_sum (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (iam : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
    (hno : noOpE iam = true)
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop)
    (hiam : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iam) ρ ∧
      ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
        (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iam).eval ρ).1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iam).eval ρ).1.2)).length ≤
        sessSendMaxPub ℓ) :
    ∃ X, hybCompXBSum idOf (slotLiftKit ℓ Pt C encT w hw n)
        (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)
        (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam) X ∧
      ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → X ρ ≤ 1218000 * ℓ + 2 ^ 32 := by
  let K := slotLiftKit ℓ Pt C encT w hw n
  let sL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw
  let qM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw
  let reqT : Ty (HSig0 Pt ℓ) := .prod (.prod .nat (.base .ad)) (.base .msg)
  let Preq : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (reqT :: Δ)) → Prop := fun ρ1 =>
    P (envTl ρ1) ∧ (envHd ρ1).1.1 < 2 ^ 60 ∧ (BitCodec.encode (fig8PubAdOfV (envHd ρ1).1.2)).length ≤ sessSendMaxPub ℓ
  have hQueryOK := (otQueryEnc_ok_aux (C := C) (encT := encT) idOf hw hWin hℓ hW (P := P)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl
  obtain ⟨Xq, hQuerySum, hQueryLe⟩ := exists_hybCompXBSum_of_ok idOf K sL qM hWin.1 hQueryOK ⟨trivial, trivial⟩
  obtain ⟨Xid, hIdSum, hIdLe⟩ := slotSampleIdeal_sum (C := C) (encT := encT) idOf hw hWin hPtF hℓ hW
    (Δ := .opt (.base .ct) :: reqT :: Δ) (.fst .v1) rfl (fun ρ2 => Preq (envTl ρ2))
    (fun ρ2 hp2 _ => by cases ρ2 with | cons _ ρ1 => cases ρ1; exact ⟨trivial, slotAdBound_of_pub_enc_len _ _ hp2.2.2⟩)
  have hCaseSum := liftC_caseOpt_noOpE_hyb_sum idOf K sL qM
    (e := (.v0 : Expr (HOps0 C ℓ encT idOf) (.opt (.base .ct) :: reqT :: Δ) (.opt (.base .ct))))
    rfl hIdSum (liftC_ret_noOpE_hyb_sum idOf K sL qM (e := (.v0 : Expr (HOps0 C ℓ encT idOf) (.base .ct :: .opt (.base .ct) :: reqT :: Δ) (.base .ct))) rfl)
  obtain ⟨Xb, hBindSum, hBindEq⟩ := liftC_bind_hyb_sum idOf K sL qM (a := .opt (.base .ct)) (P := Preq)
    (fun _ (oc : (Ty.opt wireSaltCtT).denote) => ValFitsW w (aEnc ℓ Pt) (.opt wireSaltCtT) oc) (1210000 * ℓ + 2 ^ 30)
    hQuerySum hCaseSum
    (fun ρ1 hp1 hρ1 oc hoc => compFitsW_val w (aEnc ℓ Pt) K.A _ ρ1 hρ1 (hQueryOK.fits ρ1 hp1 hρ1) oc hoc)
    (fun ρ1 hp1 hρ1 oc _ => by
      rcases oc with _ | ct
      · exact hIdLe (.cons none ρ1) hp1 ⟨trivial, hρ1⟩
      · simp only [Expr.v0, compilePureExpr, mkHybMacroBundle, Expr.eval, mapPureVar, Option.elim]; exact Nat.zero_le _)
  dsimp only [otSpecialEncC]
  refine ⟨_, liftC_callC_noOpE_hyb_sum idOf K sL qM hno hBindSum, fun ρ hp hρ => ?_⟩
  obtain ⟨hfitE, hi, had⟩ := hiam ρ hp hρ
  let ρ1 := Env.cons ((compilePureExpr (mkHybMacroBundle C encT idOf K _ sL qM) iam).eval ρ) ρ
  have hp1 : Preq ρ1 := ⟨hp, hi, had⟩
  have hρ1 : EnvFitsW w (aEnc ℓ Pt) ρ1 := ⟨exprFitsW_val w (aEnc ℓ Pt) _ ρ hρ hfitE, hρ⟩
  rw [hBindEq ρ1 hp1 hρ1]
  exact (Nat.add_le_add_right (hQueryLe ρ1 hp1 hρ1) _).trans (by clear * -; omega)

end

theorem otSpecialDecC_ok (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {Δ : List (Ty (HSig0 Pt ℓ))}
    (iae : Expr (HOps0 C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
    (hno : noOpE iae = true)
    {P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ) → Prop}
    (hiae : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      exprFitsW w (aEnc ℓ Pt)
        (compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae) ρ ∧
      ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
        (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).1.1 < 2 ^ 60 ∧
      (BitCodec.encode (fig8PubAdOfV
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).1.2)).length ≤
        sessQueryMaxPub ℓ n ∧
      WireSaltCtBound (sessQueryMaxPub ℓ n)
        ((compilePureExpr (mkHybMacroBundle C encT idOf (slotLiftKit ℓ Pt C encT w hw n) _
          (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)) iae).eval ρ).2) :
    hybCompOK idOf (slotLiftKit ℓ Pt C encT w hw n)
      (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw) P
      (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae)
      (fun _ _ => True)
      (200 * sessQueryMaxPub ℓ n + 1000 * ℓ + 2 ^ 24) := by
  let K := slotLiftKit ℓ Pt C encT w hw n
  let MB := mkHybMacroBundle C encT idOf K _ (slotSampL (Pt := Pt) hw) (slotQueryM (Pt := Pt) hw)
  dsimp only [otSpecialDecC, hybCompOK, compilePureComp, mkHybMacroBundle, slotQueryM]
  change K.ok P (.bind (K.liftE (compilePureExpr MB iae))
    (K.liftC (compWkTop1 (Comp.query (I := slotOtccaTargetIface ℓ Pt) OTCCATag.dec (.var .zero))))) _ _
  rw [K.liftC_compWkTop1]
  refine (slotLiftKit_queryDec_ok (Lad := sessQueryMaxPub ℓ n) (Lser := sessQueryMaxPub ℓ n / 9) hWin hℓ hW C encT hw
    (liftE_noOpE_ok K (noOpE_compilePureExpr MB hno) (fun ρ hp hρ => (hiae ρ hp hρ).1) fun ρ hp hρ => by
      obtain ⟨_, hi0, had, hct0⟩ := hiae ρ hp hρ
      rcases h : (compilePureExpr MB iae).eval ρ with ⟨⟨idx, ad⟩, ct⟩; rw [h] at hi0 had hct0
      dsimp only at hi0 had hct0 ⊢
      have hi : (idx : ℕ) < 2 ^ 60 := hi0; have hct : 9 * ct.1.1.length + 1 ≤ sessQueryMaxPub ℓ n := hct0
      exact ⟨lt_trans hi (by decide : (2 : ℕ) ^ 60 < 2 ^ 64), had, (Nat.le_div_iff_mul_le (by decide : 0 < 9)).mpr (by omega)⟩)).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by have := Nat.mul_div_le (sessQueryMaxPub ℓ n) 9; sess_work_arith)

omit [DecidableEq Pt] in
theorem prgSampOps (s) :
    CompOps (fsPreOpB (ℓ := ℓ) C encT)
      (prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw s) := by
  rcases s with e | ⟨⟩
  · exact nomatch e
  · exact CompOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _
      (compOps_sampleIdeal_local C encT _ fun _ => trivial)

omit [DecidableEq Pt] in
theorem prgQueryOps (g) :
    CompOps (fsPreOpB (ℓ := ℓ) C encT)
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw g) :=
  nomatch g

omit [DecidableEq Pt] in
theorem slotSampOps (s) :
    CompOps (fsPreOpB (ℓ := ℓ) C encT)
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw s) := by
  cases s
  exact CompOps.mono (fsPreOpB0_imp_fsPreOpB_local C encT) _
    (compOps_sampleIdeal_local C encT _ fun _ => trivial)

omit [DecidableEq Pt] in
theorem slotQueryOps (g) :
    CompOps (fsPreOpB (ℓ := ℓ) C encT)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw g) := by
  cases g <;> exact True.intro

end ConcreteCallbacks

end ParametricHybrid

/-! ## 4. Closed 2-Stage Simulation Instances (`#35–#38`: `SESS-FS-6..9`) -/

section Sim2Instances


private theorem lift_twoStage_phases_of_mb {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {hw : 0 < w}
    (K : Fs2LiftKit ℓ Pt C encT w hw n) {I₀_hyb : Iface (HSig0 Pt ℓ) K.T}
    {s₁ s₂ : (s : (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).smp.Samp) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).smp.sDom s)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).smp.sTy s))}
    {q₁ q₂ : (g : (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).Tag) →
      Comp (atomicFsOps ℓ Pt C encT) K.I₀
        [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).dom g)]
        (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))).cod g))}
    (hs : s₁ = s₂) (hq : q₁ = q₂) {rIn : Ty (HSig0 Pt ℓ)}
    (pInit : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [rIn] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S :=
      HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, ratchetQ] (.sum (.prod ratchetR stTy)
      (.prod .unit (.prod .unit stTy))))
    (pCD : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf) (I₀_hyb.withSamp (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool) :
    let M₁ : PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT) _ K.I₀ :=
      ⟨hybBaseTy, hybToDen, hybOpMacro C ℓ encT idOf, s₁, q₁⟩
    let M₂ : PureMacroBundle (HOps0 C ℓ encT idOf) (atomicFsOps ℓ Pt C encT) _ K.I₀ :=
      ⟨hybBaseTy, hybToDen, hybOpMacro C ℓ encT idOf, s₂, q₂⟩
    K.liftC (compilePureComp M₁ pInit) = K.liftC (compilePureComp M₂ pInit) ∧
    K.liftC (compilePureComp M₁ pPre) = K.liftC (compilePureComp M₂ pPre) ∧
    K.liftC (compilePureComp M₁ pCD) = K.liftC (compilePureComp M₂ pCD) ∧
    K.liftC (compilePureComp M₁ pRes) = K.liftC (compilePureComp M₂ pRes) ∧
    K.liftC (compilePureComp M₁ pPost) = K.liftC (compilePureComp M₂ pPost) ∧
    K.liftC (compilePureComp M₁ pFin) = K.liftC (compilePureComp M₂ pFin) := by
  subst hs; subst hq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem coin2_lift_phases {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w)
    (pInit : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ)) (idealSamplers (S :=
        HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [.prod (.base FSort.ss) (.base FSort.rs)] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ)) (idealSamplers (S :=
        HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (pCD : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ)) (idealSamplers (S :=
        HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ)) (idealSamplers (S :=
        HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ)) (idealSamplers (S :=
        HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (Iface.withSamp (prgIface (HSig0 Pt ℓ)) (idealSamplers (S :=
        HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .ct)
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool) :
    let K := coinLiftKit ℓ Pt C encT w hw n
    let MB := mkHybMacroBundle C encT idOf K _
      (prgSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
      (prgQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
    let RL := fsLiftCoin2R ℓ Pt C encT w hw
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .prod (.base FSort.ss) (.base FSort.rs))
          (fsaeadRatchetCodec ℓ Pt) (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
          { σ := stTy, π := .unit, init := pInit, handlePre := pPre, chDone := pCD, resume := pRes, handlePost := pPost, finish := pFin }))
    RL.init = K.liftC (compilePureComp MB pInit) ∧ RL.handlePre = K.liftC (compilePureComp MB pPre) ∧
    RL.chDone = K.liftC (compilePureComp MB pCD) ∧ RL.resume = K.liftC (compilePureComp MB pRes) ∧
    RL.handlePost = K.liftC (compilePureComp MB pPost) ∧ RL.finish = K.liftC (compilePureComp MB pFin) :=
  lift_twoStage_phases_of_mb (coinLiftKit ℓ Pt C encT w hw n)
    (funext fun s => by rcases s with (e | ⟨⟩) | (_ | _ | ⟨_ | _⟩); exact nomatch e; all_goals rfl)
    (funext fun g => by exact nomatch g) pInit pPre pCD pRes pPost pFin

private theorem slot2_lift_phases {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (hw : 0 < w)
    (pInit : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [.unit] (.prod .unit stTy))
    (pPre : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, ratchetQ] (.sum (.prod ratchetR stTy) (.prod .unit (.prod .unit stTy))))
    (pCD : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool] .unit)
    (pRes : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .unit, .unit] (.prod ratchetR stTy))
    (pPost : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, ratchetQ] (.prod ratchetR stTy))
    (pFin : Comp (HOps0 C ℓ encT idOf)
      (Iface.withSamp (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))) [stTy, .bool, .unit] .bool) :
    let K := slotLiftKit ℓ Pt C encT w hw n
    let MB := mkHybMacroBundle C encT idOf K _
      (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
      (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw)
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        (compilePureTwoStageRed (C₁ := ratchetCodec) (rIn₁ := .unit)
          (fsaeadRatchetCodec ℓ Pt) (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
          { σ := stTy, π := .unit, init := pInit, handlePre := pPre, chDone := pCD, resume := pRes, handlePost := pPost, finish := pFin }))
    RL.init = K.liftC (compilePureComp MB pInit) ∧ RL.handlePre = K.liftC (compilePureComp MB pPre) ∧
    RL.chDone = K.liftC (compilePureComp MB pCD) ∧ RL.resume = K.liftC (compilePureComp MB pRes) ∧
    RL.handlePost = K.liftC (compilePureComp MB pPost) ∧ RL.finish = K.liftC (compilePureComp MB pFin) :=
  lift_twoStage_phases_of_mb (slotLiftKit ℓ Pt C encT w hw n)
    (funext fun s => by rcases s with ⟨⟩ | (_ | _ | ⟨_ | _⟩) <;> rfl)
    (funext fun g => by cases g <;> rfl) pInit pPre pCD pRes pPost pFin

section Adv2Split
attribute [local irreducible] hybGsupp

theorem adv2_phases_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w)
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool)
    (pFin : Comp (HOps0 C ℓ encT (idsOf idA idB))
      (Iface.withSamp
        (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
          (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
        (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1)))
      [stTy, .bool, .unit] .bool)
    (hFinOK : ∀ s b y,
      hybCompOK (idsOf idA idB) (slotLiftKit ℓ Pt C encT w (pos_of_ramWordWindow hWin) n)
        (slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n)
          (pos_of_ramWordWindow hWin))
        (slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n)
          (pos_of_ramWordWindow hWin))
        (fun ρ : Env (mapPureCtx (S₁ := HSig0 Pt ℓ) (hybBaseTy (Pt := Pt) (ℓ := ℓ))
            [stTy, .bool, .unit]) =>
          ρ = .cons s (.cons b (.cons y .nil)))
        pFin (fun _ _ => True) (fsOtherXMax ℓ n q))
    (rInit : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [.unit] (.prod .unit (HybStT ℓ Pt)))
    (rPre : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.sum (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt))
        (.prod .unit (.prod .unit (HybStT ℓ Pt)))))
    (rCD : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [HybStT ℓ Pt, .bool] .unit)
    (rRes : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) [HybStT ℓ Pt, .unit, .unit]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (rPost : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, (fsaeadRatchetCodec ℓ Pt).Q]
      (.prod (fsaeadRatchetCodec ℓ Pt).R (HybStT ℓ Pt)))
    (rFin : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [HybStT ℓ Pt, .bool, .unit] .bool)
    (hr_eq :
      let N := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
      let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT (idsOf idA idB))
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1
        (fsQ q) maxForwardJumps N la
      let R_src := compilePureTwoStageRed (fsaeadRatchetCodec ℓ Pt)
        (multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB))
        { P0 with finish := pFin }
      rInit = R_src.init ∧ rPre = R_src.handlePre ∧ rCD = R_src.chDone ∧
      rRes = R_src.resume ∧ rPost = R_src.handlePost ∧ rFin = R_src.finish) :
    let hw0 := pos_of_ramWordWindow hWin
    let J := fsPadIface ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
    let A := fsSlotPadA ℓ Pt C encT w hw0 n
    let E := fsEMF ℓ Pt C encT w (atomicSignalMsgParseTbl ℓ Pt w)
    let EC : ExtCodeC (atomicFsOps ℓ Pt C encT) J :=
      asmExtCodeC (fsAdvSampCode ℓ Pt C encT (SlotG Pt ℓ) w hw0)
        (slotOtccaQC ℓ Pt C encT w hw0 n) concreteCompMapCfmCode
    let SD := Computational.Proofs.WordRAM.Session.FsSim2Base.fsSiteD (w := w) EC
    let R_atom : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) .unit .unit .bool .unit .unit .bool :=
      ⟨HybStT ℓ Pt, .unit, rInit, rPre, rCD, rRes, rPost, rFin⟩
    let RL := fsLiftRest2 ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (reSampR2 (fsSampFn ℓ Pt w hw0) R_atom)
    SessOK w (aEnc ℓ Pt) A SD (fun ρ => ρ = .cons () .nil) RL.init
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
        HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2)
      (fsOtherXMax ℓ n q) ∧
    (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      SessOK w (aEnc ℓ Pt) A SD
        (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL.handlePre
        (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y)
        (fsQ q * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 47))) ∧
    (∀ s b, SessOK w (aEnc ℓ Pt) A SD (fun ρ => ρ = .cons s (.cons b .nil)) RL.chDone
      (fun _ _ => True) (fsOtherXMax ℓ n q)) ∧
    (∀ t pv s y, PubQIn Pt ℓ w n t →
      HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
      SessOK w (aEnc ℓ Pt) A SD (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL.resume
        (fun _ (v : (fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) =>
          RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1)
        (fsOtherXMax ℓ n q)) ∧
    (∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach2 ℓ w Pt (k + 1) s →
      SessOK w (aEnc ℓ Pt) A SD
        (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL.handlePost
        (fun _ (v : (fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) =>
          v.1 = .inl none) (fsOtherXMax ℓ n q)) ∧
    (∀ s b y, SessOK w (aEnc ℓ Pt) A SD
      (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL.finish (fun _ _ => True)
      (fsOtherXMax ℓ n q)) ∧
    (∃ XP, CompXBSum A E EC RL.handlePre XP ∧
      ∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q →
        HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
        XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q) ∧
    ReachOK2QYT
      RL A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt) (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps (fsQ q) Pt) (fsQ q) (fsQ q) () := by
  intro hw0 J A E EC SD R_atom RL
  have hqR32 : fsQ q < 2 ^ 32 := lt_trans (fsQ_lt_pow31 hq32).1 (by decide)
  let N := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
  have hN60 : N < 2 ^ 60 := by
    dsimp only [N]
    have hSkipEq : maxForwardJumps = 25000 := rfl
    split_ifs <;> omega
  let idOf := idsOf idA idB
  let K := slotLiftKit ℓ Pt C encT w hw0 n
  let sampL := slotSampL (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw0
  let queryM := slotQueryM (ℓ := ℓ) (Pt := Pt) (C := C) (encT := encT) (n := n) hw0
  let P0 := multiRedProg (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
    (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1
    (fsQ q) maxForwardJumps N la
  let MB := mkHybMacroBundle C encT idOf K _ sampL queryM
  let I_slot := (otccaIface (S := HSig0 Pt ℓ) (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1).withSamp
    (unifSamplers (S := HSig0 Pt ℓ) fsStateSampleSort (fun _ => 1))
  have ok_eq : ∀ {Γ t P Q B} {c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) J Γ t},
      c₁ = c₂ → SessOK w (aEnc ℓ Pt) A SD P c₂ Q B → SessOK w (aEnc ℓ Pt) A SD P c₁ Q B := by
    intro _ _ _ _ _ _ _ hc h; exact hc ▸ h
  have sum_eq : ∀ {Γ t XP} {c₁ c₂ : Comp (atomicFsOps ℓ Pt C encT) J Γ t},
      c₁ = c₂ → CompXBSum A E EC c₂ XP → CompXBSum A E EC c₁ XP := by
    intro _ _ _ _ _ hc h; exact hc ▸ h
  have hPh0 := slot2_lift_phases (w := w) (n := n) C encT idOf hw0
    P0.init P0.handlePre P0.chDone P0.resume P0.handlePost pFin
  have hPh :
      RL.init = K.liftC (compilePureComp MB P0.init) ∧
      RL.handlePre = K.liftC (compilePureComp MB P0.handlePre) ∧
      RL.chDone = K.liftC (compilePureComp MB P0.chDone) ∧
      RL.resume = K.liftC (compilePureComp MB P0.resume) ∧
      RL.handlePost = K.liftC (compilePureComp MB P0.handlePost) ∧
      RL.finish = K.liftC (compilePureComp MB pFin) :=
    ⟨(congrArg K.liftC hr_eq.1).trans hPh0.1,
     (congrArg K.liftC hr_eq.2.1).trans hPh0.2.1,
     (congrArg K.liftC hr_eq.2.2.1).trans hPh0.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.1).trans hPh0.2.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.2.1).trans hPh0.2.2.2.2.1,
     (congrArg K.liftC hr_eq.2.2.2.2.2).trans hPh0.2.2.2.2.2⟩
  have hInitOK : SessOK w (aEnc ℓ Pt) A SD (fun ρ => ρ = .cons () .nil) RL.init
      (fun _ (y : Unit × (HybStT ℓ Pt).denote) =>
        HybHsOK ℓ maxForwardJumps (fsQ q) 0 y.2.1 ∧ HybSlotOK y.2.2)
      (fsOtherXMax ℓ n q) :=
    ok_eq hPh.1 (multiInit_ok (n := n) (q := q) idOf K sampL queryM hWin maxForwardJumps (fsQ q))
  have hPreOK : ∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q →
      HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
      SessOK w (aEnc ℓ Pt) A SD
        (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL.handlePre
        (fun _ y => HybPrePost maxForwardJumps (fsQ q) k t y)
        (fsQ q * 2 ^ 30 + (360 * sessQueryMaxPub ℓ n + 5000 * ℓ + 2 ^ 47)) := by
    intro k t s ht hk hs
    exact ok_eq hPh.2.1 (hybHandlePreC_ok (qep := qep) (q := q) idOf K sampL queryM hWin hPtF hℓ hW
      maxForwardJumps (fsQ q) k N N la le_rfl hk hqR32 hN60 hN60
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_slot)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (fun ia hno _ hia => slotSampleIdeal_ok idOf hw0 hWin hPtF hℓ hW ia hno hia)
      (fun sEnc hsEq => by
        injection hsEq with hsEq; subst hsEq
        intro _ iam hno _ hiam
        exact otSpecialEncC_ok idOf hw0 hWin hPtF hℓ hW iam hno hiam)
      (fun sDec hsEq => by
        injection hsEq with hsEq; subst hsEq
        intro _ iae hno _ hiae
        exact otSpecialDecC_ok idOf hw0 hWin hℓ hW iae hno hiae)
      t ht s ⟨hs.2.1, hs.2.2⟩)
  have hCDOK : ∀ s b,
      SessOK w (aEnc ℓ Pt) A SD (fun ρ => ρ = .cons s (.cons b .nil)) RL.chDone
        (fun _ _ => True) (fsOtherXMax ℓ n q) := fun s b =>
    ok_eq hPh.2.2.1 (hybChDoneC_ok (n := n) (q := q) idOf K sampL queryM s b)
  have hResOK : ∀ t pv s y, PubQIn Pt ℓ w n t →
      HybReachP ℓ w maxForwardJumps (fsQ q) Pt t pv s →
      SessOK w (aEnc ℓ Pt) A SD (fun ρ => ρ = .cons s (.cons pv (.cons y .nil))) RL.resume
        (fun _ (v : (fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) =>
          RatchetTagMatch t v.1 ∧ RatchetSizeOK ℓ (fsQ q) v.1)
        (fsOtherXMax ℓ n q) := fun t pv s y _ hp =>
    ok_eq hPh.2.2.2.1 (hybResumeC_ok idOf K sampL queryM hWin hℓ hq32 hW la t pv y s hp)
  have hPostOK : ∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q → HybReach2 ℓ w Pt (k + 1) s →
      SessOK w (aEnc ℓ Pt) A SD
        (fun ρ => ρ = .cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) RL.handlePost
        (fun _ (v : (fsaeadRatchetCodec ℓ Pt).R.denote × (HybStT ℓ Pt).denote) =>
          v.1 = .inl none) (fsOtherXMax ℓ n q) := fun _ t s _ _ _ =>
    ok_eq hPh.2.2.2.2.1 (hybHandlePostC_ok (n := n) (q := q) idOf K sampL queryM t s)
  have hFinOK' : ∀ s b y,
      SessOK w (aEnc ℓ Pt) A SD (fun ρ => ρ = .cons s (.cons b (.cons y .nil))) RL.finish
        (fun _ _ => True) (fsOtherXMax ℓ n q) := fun s b y =>
    ok_eq hPh.2.2.2.2.2 (hFinOK s b y)
  have hxPre : ∃ XP, CompXBSum A E EC RL.handlePre XP ∧
      ∀ k t s, PubQIn Pt ℓ w n t → k < fsQ q →
        HybReach1 ℓ w maxForwardJumps (fsQ q) Pt (k + 1) s →
        XP (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)) ≤ fsOtherXMax ℓ n q := by
    obtain ⟨XP, hSum, hLe⟩ := hybHandlePreC_compXBSum idOf K sampL queryM hWin hPtF hℓ hq32 hW
      (slotSampOps hw0) (slotQueryOps hw0) N N la hN60 hN60
      (fun ia => Comp.sample (O := HOps0 C ℓ encT idOf) (I := I_slot)
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia)
      (some (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (some (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf)
        (lChainPRG C.F) 1 1 (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
      (fun ia hno P hia => slotSampleIdeal_sum idOf hw0 hWin hPtF hℓ hW ia hno P hia)
      (fun sEnc hsEq => by
        injection hsEq with hsEq; subst hsEq
        exact fun iam hno P hiam => otSpecialEncC_sum idOf hw0 hWin hPtF hℓ hW iam hno P hiam)
      (fun sDec hsEq => by
        injection hsEq with hsEq; subst hsEq
        intro _ iae hno _ hiae
        exact otSpecialDecC_ok idOf hw0 hWin hℓ hW iae hno hiae)
    exact ⟨XP, sum_eq hPh.2.1 hSum, hLe⟩
  have hReach : ReachOK2QYT
      RL A (PubQIn Pt ℓ w n) (fun _ : Unit => True)
      (HybReach1 ℓ w maxForwardJumps (fsQ q) Pt) (HybReach2 ℓ w Pt)
      (HybReachP ℓ w maxForwardJumps (fsQ q) Pt) (fsQ q) (fsQ q) () :=
    hyb_reachOK2QYT K hWin hℓ hW (rIn := .unit) (x := ()) trivial
      RL.init RL.handlePre RL.chDone RL.resume RL.handlePost
      RL.finish _ hInitOK hPreOK hResOK hPostOK
  exact ⟨hInitOK, hPreOK, hCDOK, hResOK, hPostOK, hFinOK', hxPre, hReach⟩

end Adv2Split

end Sim2Instances

end Computational.Proofs.WordRAM.Session.FsSim2Inst
