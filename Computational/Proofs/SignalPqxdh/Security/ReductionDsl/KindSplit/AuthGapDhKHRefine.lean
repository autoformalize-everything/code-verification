/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.StepSim -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase -- proof-setup: allow-public-import

/-!
# Refinement `a1g2KindProgH ≈ a1g2KindProg`, `a1s2KindProgH ≈ a1s2KindProg` (E8/B5 Auth refine)

Under `primElimL sigAndDdhSpec P` and `CryptoWellFormedPrimitivesδ P`, the hoisted one-key `Auth`
programs (`a1g2KindProgH`, `a1s2KindProgH`) refine their unhoisted counterparts (`a1g2KindProg`,
`a1s2KindProg`) via `AuthCoinDropRel` on challenger base-point inputs:
* `a1sSendCheckLegCH` agrees with `a1sSendCheckLegC` via `extract_elim`;
* `a1gGenSpk2LegCH` agrees with `a1gGenSpk2LegC` because `spkPk` (`x25519Base`) has length `32`
  and `(P.kemKeyGen seed).1` has length `1568`;
* `fgSend2ShadowCH` agrees with `fgSend2ShadowC` when `sendBundleOkB5E` holds, and rejects with
  `aNone` when `sendBundleOkB5E` fails (matching `fgSend2ShadowC` up to dropping the four unused
  `sampleBytes32C` draws before `sigVerify` / `kemEncaps` rejection).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine

open OracleSpec OracleComp
open _root_.SignalPqxdh (Bytes Primitives CryptoWellFormedPrimitivesδ PrimBaseSpec PrimQuery Setup
  QueryBudget AuthQuery authSpec sigAndDdhSpec gapDhOracleSpec xeddsaVerifyRef)
open _root_.ReductionDsl (Sig Ty Var Expr Comp Env Ops Iface GameCodec CostedReduction handlerImpl
  pqAtomicSig pqAtomicOps PB)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface pqGapDhIface pqSigAndDdhIface
  gapDhDdhOracle sigAndDdhOracle ChallengerOracle pqChalIface B PTag PSamp)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface authCodec)
open _root_.SignalPqxdh.Security (embedPrim)
open _root_.SignalPqxdh.Security.FgGapDh1Key (liftGdhToSign)
open _root_.SignalPqxdh.Security.ReductionDsl (authStateTy authRespTy preKeyBundleTy drKeyTy fgPosTy fgPatchEntryTy authSessionEntryTy
  sessionIdTy preKeyMsgTy handshakeHdrTy principalEntryTy spkBundleEntryTy)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (liftBase)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_eval
  liftGdhToSign_bind liftGdhToSign_query_inl liftGdhToSign_query_inr sigChalQ_dsl)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthHs (
  Ext v letV bindV caseOptV findMV anyMV eAny eFind eMap eCaseOpt eCaseSum
  natEq nat2Eq nat3Eq sidEq isSomeE sendGuardE encEC encKEM
  stPrin stSpks stOpks stSess stUsedS stUsedO stUsedN stKyb stAdv stUpd
  peMk peUpd peIkAPk peSecIKAsign peCorrupted
  sbMk sbSpkPk oeMk oeOpkPk oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  aNone aBundle aInitPrin aPk rs
  fgSimTy sendQTy recvQTy a1gParams2Ty a1g2StTy a1sStTy a1sRS
  rootEntryTy patchKeyTy gs2Ty respRecTy foldMV mapMV
  fsBase fsL fsRootL fsRaw fsLog fsResp fsPows fsUpd pa2U pa2V pa2Role pa2TS pa2Dh1
  mkSecretPosC mkPairPosC twoSideC twoSideOptC ddhEqC entryMatchesC lookupSpkSkC koskSenderOkPowsC
  logScan2C findMap2C initDh1Cand2C respCand2C
  reRk rePos reRk1 reCk feDk pkP1 pkP2 pkP3 pkP4 pkSs
  a1sG a1sTp a1sTpk a1sFg a1sMk a1sBase a1sCaseAPa2 emptySimE emptyAuthStE
  findHonestC findHonestHC isGameSpkC isGameOpkC isAdvPowsC
  koskBundleOkPowsC koskBundleOkPowsHC resolveSigPkC resolveSigPkHC extractB5C extractHC
  corruptB genOpkB onBaseF fgRegisterC fgGenSpk2C a1gInitPrin2C a1gGenSpk2C
  a1g2InitDsl a1sInit2Dsl sampleRole2C sampleSpkPair2C fgInit2Dsl
  q4 peSecIKA0 sbSpkSk sbPqspkPk hdMk hdIkAPk hdEkAPk pmHdr pmEphAPk pmPqMsg pmAeadCt
  firstMsgADE stSecb optFst optSnd seMk aSendUnfresh aSendFresh aRecvUnfresh aRecvHonest)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  embedTy embedVal projVal embedVal_projVal projVal_embedVal embedEnv
  exprRename exprRename_eval compRename compRename_eval
  mapExpr mapExpr_eval mapComp mapComp_eval comp_queries_zero_of_zero tlAuthSigDdh)
open Computational.Proofs.ReductionDsl.QueryEmul (CRel CElim)
open Computational.Proofs.ReductionDsl.StepSim (mem_support_simulateQ)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primVal primElim0 primElimL)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndHoistRefine
  (simulateQ_findML simulateQ_anyML qPow8_eval_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeHoistRefine
  (findHonest_elim koskBundleOkPows_elim resolveSigPk_elim extract_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK
  (AuthKindFuels wk1 wk2 liftExpr1 liftExpr2 dispatchAuthQ
   authQueryAtomicTy authSendQAtomicTy authRecvQAtomicTy authRespAtomicTy aNoneAtomicE aRootKdfAtomicE extractKC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKSimBase
  (dispatchAuthQEval dispatchAuthQ_eval_qenc)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (
  sessAuxLegTy fgAuthShadowAuxTy a1g2ShadowStTy a1s2ShadowStTy fgCoreOutTy
  auxSessSliceE auxPutSessSliceE emptyFgAuthShadowAuxE
  liftCs1 liftGdh1 fgSend2ShadowC fgRecvShadowC fgRecvShadowB
  a1gInitPrin2LegC fgCorruptLegC a1gGenSpk2LegC fgGenOpkLegC fgRegisterLegC a1sSendCheckLegC
  a1gHaltGuard2E simPrependLogE simPrependRawAndLogE simPrependFgAndLogE simPrependRootE
  fgCoreArm_roQuery fgCoreArm_roRootQuery fgCoreArm_initPrin fgCoreArm_corrupt
  fgCoreArm_genSPK fgCoreArm_genOPK fgCoreArm_send fgCoreArm_recv
  fgCoreArm_revealDh fgCoreArm_registerKey
  a1gWrapCoreArm a1sIsFrozenE a1sCaseAPa2AtomicE a1sSimAtomicE a1sSigBAtomicE a1sPutSimSigBE
  a1sDelegateCoreArm a1sWrapNonSendArm
  a1gArm_initPrin a1gArm_corrupt a1gArm_genSPK a1gArm_genOPK a1gArm_send a1gArm_recv
  a1gArm_roQuery a1gArm_roRootQuery a1gArm_revealDh a1gArm_registerKey
  a1sArm_initPrin a1sArm_corrupt a1sArm_genSPK a1sArm_genOPK a1sArm_send a1sArm_recv
  a1sArm_roQuery a1sArm_roRootQuery a1sArm_revealDh a1sArm_registerKey
  seqFgEntryTy seqRootEntryTy patchWithShadowC rootPatchWithShadowC rootSessScanC sampleRootPair64LegC
  roParsedPrePosC fgSessScanC saFgSess saFgCtr saRootSess saRootCtr
  auxFgSessE auxFgCtrE auxFgRoAvlE auxFgRootSessE auxFgRootCtrE auxFgRootRoAvlE auxRawAvlE
  fgAuxMkE liftGdh0 fgExtract2K
  a1g2KindInit a1g2KindHandle a1g2KindFinish a1g2KindProg
  a1s2KindInit a1s2KindHandle a1s2KindFinish a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (
  sendBundleOkB5E fgGenSpk2CH a1gGenSpk2CH a1gGenSpk2LegCH
  fgSend2ShadowCH a1sSendCheckLegCH
  fgCoreArm_genSPKH a1gArm_genSPKH a1sArm_genSPKH
  fgCoreArm_sendH a1gArm_sendH a1sArm_sendH
  roRootBoth32E fgCoreArm_roRootQueryH a1gArm_roRootQueryH a1sArm_roRootQueryH
  a1g2KindHandleH a1s2KindHandleH a1g2KindProgH a1s2KindProgH)

/-! ## 1. Coin-drop relation and query-bound transfer -/

@[expose] def coinImplX {ι : Type} (X : OracleSpec.{0, 0} ι) :
    QueryImpl unifSpec (OracleComp (PrimBaseSpec + X)) :=
  fun n => query (spec := PrimBaseSpec + X) (.inl (.inl n))

/-- Relational refinement allowing the right-hand (unhoisted) computation to draw unused uniform
coins via `coinImplX X` before returning the same result as the left-hand (hoisted) computation. -/
inductive AuthCoinDropRel {ι : Type} {X : OracleSpec.{0, 0} ι} :
    {α : Type} → OracleComp (PrimBaseSpec + X) α → OracleComp (PrimBaseSpec + X) α → Prop
  | refl {α : Type} (m : OracleComp (PrimBaseSpec + X) α) : AuthCoinDropRel m m
  | dropUnif {α β : Type} (u : ProbComp β) (m₁ m₂ : OracleComp (PrimBaseSpec + X) α) :
      AuthCoinDropRel m₁ m₂ → AuthCoinDropRel m₁ (simulateQ (coinImplX X) u >>= fun _ => m₂)
  | bind {α β : Type} (c : OracleComp (PrimBaseSpec + X) β)
      (k₁ k₂ : β → OracleComp (PrimBaseSpec + X) α) :
      (∀ x ∈ support c, AuthCoinDropRel (k₁ x) (k₂ x)) →
      AuthCoinDropRel (c >>= k₁) (c >>= k₂)
  | trans {α : Type} (m₁ m₂ m₃ : OracleComp (PrimBaseSpec + X) α) :
      AuthCoinDropRel m₁ m₂ → AuthCoinDropRel m₂ m₃ → AuthCoinDropRel m₁ m₃

theorem AuthCoinDropRel.of_eq {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : m₁ = m₂) : AuthCoinDropRel m₁ m₂ :=
  h ▸ AuthCoinDropRel.refl m₁

theorem AuthCoinDropRel.map {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type} (f : α → β)
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (h : AuthCoinDropRel m₁ m₂) :
    AuthCoinDropRel (f <$> m₁) (f <$> m₂) := by
  induction h with
  | refl m => exact .refl (f <$> m)
  | dropUnif u m₁ m₂ _ ih => rw [map_bind]; exact .dropUnif u (f <$> m₁) (f <$> m₂) ih
  | bind c k₁ k₂ _ ih => rw [map_bind, map_bind]; exact .bind c _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem AuthCoinDropRel.bind_left {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    {c₁ c₂ : OracleComp (PrimBaseSpec + X) β}
    (hc : AuthCoinDropRel c₁ c₂) (k : β → OracleComp (PrimBaseSpec + X) α) :
    AuthCoinDropRel (c₁ >>= k) (c₂ >>= k) := by
  induction hc with
  | refl c => exact .refl (c >>= k)
  | dropUnif u m₁ m₂ _ ih => rw [bind_assoc]; exact .dropUnif u _ _ ih
  | bind c g₁ g₂ _ ih => rw [bind_assoc, bind_assoc]; exact .bind c _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem isQueryBoundP_dropUnif {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n)))
    (u : ProbComp β) (m : OracleComp (PrimBaseSpec + X) α) (N : ℕ)
    (h : IsQueryBoundP (simulateQ (coinImplX X) u >>= fun _ => m) p N) :
    IsQueryBoundP m p N := by
  induction u using OracleComp.inductionOn generalizing N with
  | pure b => simpa using h
  | query_bind k mx ih =>
    simp only [simulateQ_bind, simulateQ_query, coinImplX, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, bind_assoc] at h
    rw [show query (spec := PrimBaseSpec + X) (Sum.inl (Sum.inl k)) =
        liftM (OracleSpec.query (Sum.inl (Sum.inl k))) from rfl,
      isQueryBoundP_query_bind_iff] at h
    have h0 := h.2 (0 : Fin (k + 1))
    simp only [hp k, ↓reduceIte] at h0
    exact ih (0 : Fin (k + 1)) N h0

private theorem isQueryBoundP_bind_rel {ι : Type} {X : OracleSpec.{0, 0} ι} {α β : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (c : OracleComp (PrimBaseSpec + X) β)
    (k₁ k₂ : β → OracleComp (PrimBaseSpec + X) α)
    (hk : ∀ x ∈ support c, ∀ n, IsQueryBoundP (k₂ x) p n → IsQueryBoundP (k₁ x) p n) :
    ∀ N, IsQueryBoundP (c >>= k₂) p N → IsQueryBoundP (c >>= k₁) p N := by
  induction c using OracleComp.inductionOn with
  | pure x =>
    intro N h
    simp only [pure_bind] at h ⊢
    exact hk x (by simp) N h
  | query_bind q mx ih =>
    intro N h
    simp only [bind_assoc] at h ⊢
    rw [isQueryBoundP_query_bind_iff] at h ⊢
    refine ⟨h.1, fun u => ih u (fun x hx => hk x ?_) _ (h.2 u)⟩
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, hx⟩

/-- `AuthCoinDropRel` transfers any query bound whose predicate ignores uniform coin queries. -/
theorem isQueryBoundP_of_authCoinDropRel {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    (p : (PrimBaseSpec + X).Domain → Prop) [DecidablePred p]
    (hp : ∀ n : ℕ, ¬ p (.inl (.inl n)))
    {m₁ m₂ : OracleComp (PrimBaseSpec + X) α} (hRel : AuthCoinDropRel m₁ m₂)
    {N : ℕ} (hBound : IsQueryBoundP m₂ p N) : IsQueryBoundP m₁ p N := by
  induction hRel generalizing N with
  | refl _ => exact hBound
  | dropUnif u _ _ _ ih => exact ih (isQueryBoundP_dropUnif p hp u _ N hBound)
  | bind c k₁ k₂ _ ih => exact isQueryBoundP_bind_rel p c k₁ k₂ (fun x hx n hb => ih x hx hb) N hBound
  | trans _ _ _ _ _ ih1 ih2 => exact ih1 (ih2 hBound)

/-! ## 2. Interface and expression bridges -/

private theorem embedPrim_query_bind' {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (q : PrimBaseSpec.Domain) (k : PrimBaseSpec.Range q → OracleComp PrimBaseSpec α) :
    embedPrim (spec := spec) (liftM (OracleSpec.query q) >>= k) =
      (liftM (OracleSpec.query (spec := PrimBaseSpec + spec) (Sum.inl q)) >>=
        fun u => embedPrim (spec := spec) (k u)) := rfl

theorem embedPrim_elim {ι : Type} {X : OracleSpec.{0, 0} ι} (P : Primitives) {α : Type}
    (x : OracleComp PrimBaseSpec α) :
    simulateQ (primElimL X P) (embedPrim (spec := X) x) =
      embedPrim (spec := X) (simulateQ (primElim0 P) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [embedPrim_query_bind']
    rcases t with n | q
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL, primElim0, ih]
      rfl
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        monadLift_self, primElimL, primElim0, pure_bind, ih]

theorem liftGdhToSign_elim (P : Primitives) {α : Type}
    (x : OracleComp _root_.SignalPqxdh.Security.FgGapDh.GdhSimSpec α) :
    simulateQ (primElimL sigAndDdhSpec P) (liftGdhToSign x) =
      liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P) x) := by
  induction x using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rcases t with (n | q) | dq
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inl, simulateQ_bind, ih]
      congr 1
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inl, simulateQ_bind, ih]
      rfl
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inr, simulateQ_bind, ih]
      congr 1

theorem mem_support_liftGdhToSign {α : Type}
    {c : OracleComp _root_.SignalPqxdh.Security.FgGapDh.GdhSimSpec α} {x : α}
    (hx : x ∈ support (liftGdhToSign c)) : x ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa [liftGdhToSign] using hx
  | query_bind t k ih =>
    rcases t with bq | dq
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inl, mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, mem_support_query _ u, ih u hx'⟩
    · simp only [liftGdhToSign_bind, liftGdhToSign_query_inr, mem_support_bind_iff] at hx ⊢
      obtain ⟨u, _, hx'⟩ := hx
      exact ⟨u, mem_support_query _ u, ih u hx'⟩

private theorem mem_support_embedPrim {ι : Type} {X : OracleSpec.{0, 0} ι} {α : Type}
    {c : OracleComp PrimBaseSpec α} {x : α}
    (hx : x ∈ support (embedPrim (spec := X) c)) : x ∈ support c := by
  induction c using OracleComp.inductionOn with
  | pure a => simpa [embedPrim] using hx
  | query_bind t k ih =>
    rw [embedPrim_query_bind', mem_support_bind_iff] at hx
    obtain ⟨u, _, hx'⟩ := hx
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query _ u, ih u hx'⟩

private theorem mem_support_map_iff' {ι : Type} {Sp : OracleSpec ι} {α β : Type}
    (f : α → β) (mx : OracleComp Sp α) {y : β} :
    y ∈ support (f <$> mx) ↔ ∃ x ∈ support mx, f x = y := by
  rw [map_eq_bind_pure_comp, mem_support_bind_iff]
  simp [Function.comp, eq_comm]

private theorem liftGdhToSign_coinImplX {β : Type} (u : ProbComp β) :
    liftGdhToSign (simulateQ (coinImplX gapDhOracleSpec) u) =
      simulateQ (coinImplX sigAndDdhSpec) u := by
  induction u using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind n k ih =>
    simp only [simulateQ_bind, simulateQ_query, coinImplX, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    rw [show query (spec := PrimBaseSpec + gapDhOracleSpec) (Sum.inl (Sum.inl n)) =
        liftM (OracleSpec.query (Sum.inl (Sum.inl n))) from rfl,
      show query (spec := PrimBaseSpec + sigAndDdhSpec) (Sum.inl (Sum.inl n)) =
        liftM (OracleSpec.query (Sum.inl (Sum.inl n))) from rfl,
      liftGdhToSign_bind, liftGdhToSign_query_inl]
    exact congrArg _ (funext ih)

private theorem liftGdhToSign_coinDropRel {α : Type}
    {m₁ m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) α}
    (h : AuthCoinDropRel m₁ m₂) :
    AuthCoinDropRel (liftGdhToSign m₁) (liftGdhToSign m₂) := by
  induction h with
  | refl m => exact .refl _
  | dropUnif u m₁ m₂ _ ih =>
    rw [liftGdhToSign_bind, liftGdhToSign_coinImplX]
    exact .dropUnif u _ _ ih
  | bind c k₁ k₂ _ ih =>
    rw [liftGdhToSign_bind, liftGdhToSign_bind]
    exact .bind (liftGdhToSign c) _ _ fun x hx => ih x (mem_support_liftGdhToSign hx)
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

private theorem liftBase_eq_liftChal {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    liftBase (C := C) c = Comp.liftChal (C := C) c := by
  induction c <;> simp only [liftBase, Comp.liftChal, *]
  all_goals rfl

private theorem liftCs1_eval {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftCs1 c argE).eval ρ =
      embedVal out <$> c.eval (.cons (projVal a (argE.eval ρ)) .nil) := by
  simp only [liftCs1, Comp.eval, pure_bind]
  refine (compRename_eval (mapComp tlAuthSigDdh c) wk1
    (embedEnv (.cons (projVal a (argE.eval ρ)) .nil)) (.cons (argE.eval ρ) ρ) ?_).trans ?_
  · intro _ vr
    cases vr with
    | zero => exact (embedVal_projVal a (argE.eval ρ)).symm
    | succ v' => nomatch v'
  · exact mapComp_eval tlAuthSigDdh c (comp_queries_zero_of_zero (fun _ => rfl) c) _

theorem liftGdh1_eval {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [a] out)
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftGdh1 c argE).eval ρ =
      embedVal out <$> liftGdhToSign (c.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftGdh1, liftCs1_eval, liftGdhComp_eval]
  rfl

private theorem liftExpr1_eval {a b : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a] b) (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ) :
    (liftExpr1 e argE).eval ρ =
      embedVal b (e.eval (.cons (projVal a (argE.eval ρ)) .nil)) := by
  simp only [liftExpr1, Expr.eval]
  rw [exprRename_eval (mapExpr e) wk1 (.cons (argE.eval ρ) .nil) (.cons (argE.eval ρ) ρ)
    (fun v => by cases v with | zero => rfl | succ w => cases w)]
  have hx : argE.eval ρ = embedVal a (projVal a (argE.eval ρ)) :=
    (embedVal_projVal a (argE.eval ρ)).symm
  conv_lhs => rw [hx]
  exact mapExpr_eval e (.cons (projVal a (argE.eval ρ)) .nil)

private theorem liftExpr2_eval {a b c : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (e : Expr pqxdhOps [a, b] c)
    (arg0 : Expr pqAtomicOps Γ (embedTy a))
    (arg1 : Expr pqAtomicOps Γ (embedTy b)) (ρ : Env Γ) :
    (liftExpr2 e arg0 arg1).eval ρ =
      embedVal c (e.eval (.cons (projVal a (arg0.eval ρ))
        (.cons (projVal b (arg1.eval ρ)) .nil))) := by
  simp only [liftExpr2, Expr.eval]
  have harg0 : (exprRename Var.succ arg0).eval (.cons (arg1.eval ρ) ρ) = arg0.eval ρ :=
    exprRename_eval arg0 Var.succ ρ (.cons (arg1.eval ρ) ρ) (fun _ => rfl)
  rw [harg0]
  rw [exprRename_eval (mapExpr e) wk2 (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) .nil))
    (.cons (arg0.eval ρ) (.cons (arg1.eval ρ) ρ))
    (fun v => by
      cases v with
      | zero => rfl
      | succ w => cases w with | zero => rfl | succ u => cases u)]
  have hx0 : arg0.eval ρ = embedVal a (projVal a (arg0.eval ρ)) :=
    (embedVal_projVal a (arg0.eval ρ)).symm
  have hx1 : arg1.eval ρ = embedVal b (projVal b (arg1.eval ρ)) :=
    (embedVal_projVal b (arg1.eval ρ)).symm
  conv_lhs => rw [hx0, hx1]
  exact mapExpr_eval e (.cons (projVal a (arg0.eval ρ)) (.cons (projVal b (arg1.eval ρ)) .nil))

private theorem exprRename_succ_eval {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (x : a.denote) (ρ : Env Γ) :
    (exprRename Var.succ e).eval (.cons x ρ) = e.eval ρ :=
  exprRename_eval e Var.succ ρ (.cons x ρ) (fun _ => rfl)

private theorem compRename_succ_eval {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Γ : List (Ty pqAtomicSig)} {a t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I Γ t) (x : a.denote) (ρ : Env Γ) :
    (compRename Var.succ c).eval (.cons x ρ) = c.eval ρ :=
  compRename_eval c Var.succ ρ (.cons x ρ) (fun _ => rfl)

theorem liftChal_celim {C : ChallengerOracle} (P : Primitives) {Γ : List (Ty pqSig)} {t : Ty pqSig}
    {c' c : Comp pqxdhOps pqPrimIface Γ t}
    (h : ∀ ρ, simulateQ (primElim0 P) (c'.eval ρ) = simulateQ (primElim0 P) (c.eval ρ)) :
    CElim (I := pqChalIface C) (primElimL C.spec P)
      (Comp.liftChal (C := C) c') (Comp.liftChal (C := C) c) :=
  .atom fun ρ => by
    rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim, h ρ]

theorem liftCs1_celim (P : Primitives) {a out : Ty pqSig} {Δ : List (Ty pqAtomicSig)}
    {c' c : Comp pqxdhOps pqSigAndDdhIface [a] out} (h : CElim (primElimL sigAndDdhSpec P) c' c)
    (argE : Expr pqAtomicOps Δ (embedTy a)) :
    CElim (primElimL sigAndDdhSpec P) (liftCs1 c' argE) (liftCs1 c argE) :=
  .atom fun ρ => by
    change simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c' argE).eval ρ) =
      simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c argE).eval ρ)
    rw [liftCs1_eval, liftCs1_eval, simulateQ_map, simulateQ_map, h.eval _]

theorem a1sSendCheckLeg_celim (S : Setup) (F : AuthKindFuels) (P : Primitives) :
    CElim (primElimL sigAndDdhSpec P) (a1sSendCheckLegCH S F) (a1sSendCheckLegC S F) := by
  unfold a1sSendCheckLegCH a1sSendCheckLegC
  repeat' (first
    | with_reducible exact CElim.refl _
    | (rw [liftBase_eq_liftChal, liftBase_eq_liftChal]
       exact liftChal_celim (C := sigAndDdhOracle) P fun ρ => extract_elim S _ P _ _ _ _ ρ)
    | apply CElim.bind)

/-! ## 3. Base-point invariants and primitive-elimination helpers -/

@[expose] def AuthBaseStInv (P : Primitives) (st : authStateTy.denote) : Prop :=
  (∀ kv ∈ st.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk) ∧
  (∀ kv ∈ st.2.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk) ∧
  (∀ kv ∈ st.2.2.2.2.1, ∃ sk, kv.2.2.1 = P.x25519Base sk)

@[expose] def AuthSimBaseInv (P : Primitives) (sim : fgSimTy.denote) : Prop :=
  AuthBaseStInv P sim.1 ∧
  ∀ wp ∈ sim.2.2.2.2.2.2, ∃ sk, wp.2 = P.pow8 (P.x25519Base sk)

@[expose] def AuthParamsBaseInv (P : Primitives) (pa : a1gParams2Ty.denote) : Prop :=
  (∃ sk, pa.1 = P.x25519Base sk) ∧ (∃ sk, pa.2.1 = P.x25519Base sk)

@[expose] def A1gShadowInv (P : Primitives) (s : a1g2ShadowStTy.denote) : Prop :=
  AuthParamsBaseInv P (projVal a1gParams2Ty s.1.1.1) ∧
  AuthSimBaseInv P (projVal fgSimTy s.1.1.2)

@[expose] def A1sShadowInv (P : Primitives) (s : a1s2ShadowStTy.denote) : Prop :=
  (∃ sk, s.1.2.2.1 = P.x25519Base sk) ∧
  AuthSimBaseInv P (projVal fgSimTy s.1.1.1.2)

private theorem env_get_cons_step {τ σ : Ty pqSig} {Γ₀ Δ₀ : List (Ty pqSig)} [h : Ext Γ₀ Δ₀]
    (x : Var Γ₀ τ) (a : σ.denote) (ρ : Env Δ₀) :
    Env.get (.cons a ρ) ((@Ext.step Γ₀ Δ₀ σ h).wk x) = Env.get ρ (h.wk x) := rfl

private theorem v_eval_cons {τ σ : Ty pqSig} {Γ₀ Δ₀ : List (Ty pqSig)} [h : Ext Γ₀ Δ₀]
    (x : Var Γ₀ τ) (a : σ.denote) (ρ : Env Δ₀) :
    (@v Γ₀ (σ :: Δ₀) τ (@Ext.step Γ₀ Δ₀ σ h) x).eval (.cons a ρ) =
      (@v Γ₀ Δ₀ τ h x).eval ρ := rfl

private theorem v_zero_eval {τ : Ty pqSig} {Δ₀ : List (Ty pqSig)}
    (a : τ.denote) (ρ : Env Δ₀) :
    (@v (τ :: Δ₀) (τ :: Δ₀) τ (@Ext.refl (τ :: Δ₀)) .zero).eval (.cons a ρ) = a := rfl

private theorem eval_bytesBeq32 {Γ₀ : List (Ty pqSig)}
    (a b : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) :
    (Expr.bytesBeq a b).eval ρ = (a.eval ρ == b.eval ρ) := rfl

private theorem eval_encEC_take32' {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B 32)) (ρ : Env Γ₀) (h : (e.eval ρ).length = 32) :
    (encEC (.bytesTakeK 32 e)).eval ρ = (encEC e).eval ρ :=
  congrArg (_root_.SignalPqxdh.TAG_EC_DJB :: ·) (List.take_of_length_le h.le)

private theorem eval_encKEM_take1568' {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B 1568)) (ρ : Env Γ₀) (h : (e.eval ρ).length = 1568) :
    (encKEM (.bytesTakeK 1568 e)).eval ρ = (encKEM e).eval ρ :=
  congrArg (_root_.SignalPqxdh.TAG_KYBER_1024 :: ·) (List.take_of_length_le h.le)

private theorem query_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} (g : I.Tag) (e₁ e₂ : Expr pqxdhOps Γ₀ (I.dom g)) (ρ : Env Γ₀)
    (h : e₁.eval ρ = e₂.eval ρ) :
    (Comp.query g e₁).eval ρ = (Comp.query g e₂).eval ρ := by
  dsimp only [Comp.eval]
  rw [h]

private theorem queryPrimC_primElimL (P : Primitives) {C : ChallengerOracle} {Γ₀ : List (Ty pqSig)}
    (g : PTag) (e : Expr pqxdhOps Γ₀ g.dom) (ρ : Env Γ₀) :
    simulateQ (primElimL C.spec P) ((Comp.queryPrimC (C := C) g e).eval ρ) =
      pure (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) := by
  simp [Comp.queryPrimC, Comp.eval, pqChalIface, primElimL]

private theorem queryPrimC_gdh_elim (P : Primitives) {Γ₀ : List (Ty pqSig)}
    (g : PTag) (e : Expr pqxdhOps Γ₀ g.dom) (ρ : Env Γ₀) :
    simulateQ (primElimL gapDhOracleSpec P) ((Comp.queryPrimC (C := gapDhDdhOracle) g e).eval ρ) =
      pure (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) :=
  queryPrimC_primElimL P (C := gapDhDdhOracle) g e ρ

private theorem queryPrimC_sig_elim (P : Primitives) {Γ₀ : List (Ty pqSig)}
    (g : PTag) (e : Expr pqxdhOps Γ₀ g.dom) (ρ : Env Γ₀) :
    simulateQ (primElimL sigAndDdhSpec P) ((Comp.queryPrimC (C := sigAndDdhOracle) g e).eval ρ) =
      pure (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) :=
  queryPrimC_primElimL P (C := sigAndDdhOracle) g e ρ

private theorem queryPrim_primElim0 (P : Primitives) {Γ₀ : List (Ty pqSig)}
    (g : PTag) (e : Expr pqxdhOps Γ₀ g.dom) (ρ : Env Γ₀) :
    simulateQ (primElim0 P) ((Comp.queryPrim g e).eval ρ) =
      pure (g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ)))) := by
  simp [Comp.queryPrim, Comp.eval, pqPrimIface, primElim0]

private theorem sampleBytes32C_primElimL (P : Primitives) {C : ChallengerOracle}
    {Γ₀ : List (Ty pqSig)} (ρ : Env Γ₀) :
    simulateQ (primElimL C.spec P) ((Comp.sampleBytes32C (C := C)).eval ρ) =
      simulateQ (coinImplX C.spec) (pqPrimIface.smp.samp PSamp.bytes32 ()) := by
  simp only [Comp.sampleBytes32C, Comp.eval, Expr.eval]
  change simulateQ (primElimL C.spec P)
      (simulateQ (pqChalIface C).fwdU (pqPrimIface.smp.samp PSamp.bytes32 ())) = _
  generalize pqPrimIface.smp.samp PSamp.bytes32 () = u
  induction u using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n k ih =>
    simp only [simulateQ_bind, pqChalIface, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, coinImplX]
    exact congrArg _ (funext ih)

private theorem sampleBytes32C_gdh_elim (P : Primitives) {Γ₀ : List (Ty pqSig)} (ρ : Env Γ₀) :
    simulateQ (primElimL gapDhOracleSpec P) ((Comp.sampleBytes32C (C := gapDhDdhOracle)).eval ρ) =
      simulateQ (coinImplX gapDhOracleSpec) (pqPrimIface.smp.samp PSamp.bytes32 ()) :=
  sampleBytes32C_primElimL P (C := gapDhDdhOracle) ρ

private theorem sigVerify_len_64 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {pk msg sig : Bytes} (hv : P.sigVerify pk msg sig = true) : sig.length = 64 := by
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv
  unfold xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  split_ifs at hv with hif
  exact hif.1.2

private theorem findML_pure_eval {α : Type} (g : α → Bool) :
    ∀ l : List α,
      _root_.ReductionDsl.findML (m := OracleComp PrimBaseSpec) (fun x => pure (g x)) l =
        pure (l.find? g)
  | [] => by simp [_root_.ReductionDsl.findML]
  | x :: xs => by
    simp only [_root_.ReductionDsl.findML, pure_bind, List.find?]
    cases g x
    · exact findML_pure_eval g xs
    · rfl

private theorem anyML_pure_eval {α : Type} (g : α → Bool) :
    ∀ l : List α,
      _root_.ReductionDsl.anyML (m := OracleComp PrimBaseSpec) (fun x => pure (g x)) l =
        pure (l.any g)
  | [] => by simp [_root_.ReductionDsl.anyML]
  | x :: xs => by
    simp only [_root_.ReductionDsl.anyML, pure_bind, List.any_cons]
    cases g x
    · simpa using anyML_pure_eval g xs
    · simp

private theorem findML_eq_pure {α : Type} {f : α → OracleComp PrimBaseSpec Bool} (g : α → Bool)
    (hf : ∀ x, f x = pure (g x)) (l : List α) :
    _root_.ReductionDsl.findML f l = pure (l.find? g) := by
  rw [show f = fun x => pure (g x) from funext hf]
  exact findML_pure_eval g l

private theorem anyML_eq_pure {α : Type} {f : α → OracleComp PrimBaseSpec Bool} (g : α → Bool)
    (hf : ∀ x, f x = pure (g x)) (l : List α) :
    _root_.ReductionDsl.anyML f l = pure (l.any g) := by
  rw [show f = fun x => pure (g x) from funext hf]
  exact anyML_pure_eval g l

theorem findHonestC_primElim0 (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ authStateTy) (ik : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    simulateQ (primElim0 P) ((findHonestC S K st ik).eval ρ) =
      pure ((((v st).eval ρ).2.2.1.take (min K S.N_dh)).find?
        fun e => P.pow8 (ik.eval ρ) == P.pow8 e.2.2.1) := by
  simp only [findHonestC, letV, bindV, findMV, Comp.letC, Comp.findBoundedM, Comp.eval,
    pure_bind, simulateQ_bind, simulateQ_findML, stPrin, peIkAPk]
  exact findML_eq_pure _ (fun e => by
    rw [queryPrim_primElim0, pure_bind, queryPrim_primElim0, pure_bind, simulateQ_pure]
    simp only [PTag.dec, PTag.enc, primVal, eval_bytesBeq32, v, Expr.eval, env_get_cons_step]
    rfl) _

theorem resolveSigPkC_primElimL (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ authStateTy) (ik : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    ∃ spk : Bytes,
      simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkC S K st ik)).eval ρ) = pure spk := by
  rw [Comp.eval_liftChal, embedPrim_elim]
  simp only [resolveSigPkC, letV, bindV, Comp.letC, Comp.eval, pure_bind, simulateQ_bind]
  rw [findHonestC_primElim0, pure_bind, simulateQ_pure]
  exact ⟨_, rfl⟩

private theorem isAdvPowsC_primElim0 (P : Primitives) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (pows : Var Γ₁ (.list (.prod (B 32) (B 32)))) (pk : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    simulateQ (primElim0 P) ((isAdvPowsC K pows pk).eval ρ) =
      pure ((((v pows).eval ρ).take K).any fun kv => kv.2 == P.pow8 (pk.eval ρ)) := by
  simp only [isAdvPowsC, bindV, Comp.eval, simulateQ_bind, simulateQ_pure,
    eAny, Expr.anyBounded, eval_bytesBeq32, v, Expr.eval, env_get_cons_step]
  rfl

private theorem isGameSpkC_primElim0 (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ authStateTy) (pk : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    simulateQ (primElim0 P) ((isGameSpkC S K st pk).eval ρ) =
      pure ((((v st).eval ρ).2.2.2.1.take (min K S.N_dh)).any
        fun e => P.pow8 e.2.2.1 == P.pow8 (pk.eval ρ)) := by
  simp only [isGameSpkC, letV, bindV, anyMV, Comp.letC, Comp.anyBoundedM, Comp.eval,
    pure_bind, simulateQ_bind, simulateQ_anyML, stSpks, sbSpkPk]
  exact anyML_eq_pure _ (fun e => by
    rw [queryPrim_primElim0, pure_bind, queryPrim_primElim0, pure_bind, simulateQ_pure]
    simp only [PTag.dec, PTag.enc, primVal, eval_bytesBeq32, v, Expr.eval, env_get_cons_step]
    rfl) _

private theorem isGameOpkC_primElim0 (P : Primitives) (S : Setup) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    (st : Var Γ₁ authStateTy) (pk : Expr pqxdhOps Δ₀ (B 32)) (ρ : Env Δ₀) :
    simulateQ (primElim0 P) ((isGameOpkC S K st pk).eval ρ) =
      pure ((((v st).eval ρ).2.2.2.2.1.take (min K S.N_dh)).any
        fun e => P.pow8 e.2.2.1 == P.pow8 (pk.eval ρ)) := by
  simp only [isGameOpkC, letV, bindV, anyMV, Comp.letC, Comp.anyBoundedM, Comp.eval,
    pure_bind, simulateQ_bind, simulateQ_anyML, stOpks, oeOpkPk]
  exact anyML_eq_pure _ (fun e => by
    rw [queryPrim_primElim0, pure_bind, queryPrim_primElim0, pure_bind, simulateQ_pure]
    simp only [PTag.dec, PTag.enc, primVal, eval_bytesBeq32, v, Expr.eval, env_get_cons_step]
    rfl) _

private theorem boolAnd_eval {Γ₀ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ₀ .bool) (ρ : Env Γ₀) :
    (Expr.boolAnd a b).eval ρ = (a.eval ρ && b.eval ρ) := by
  simp only [Expr.eval]

private theorem boolOr_eval {Γ₀ : List (Ty pqSig)} (a b : Expr pqxdhOps Γ₀ .bool) (ρ : Env Γ₀) :
    (Expr.boolOr a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  simp only [Expr.eval]
  cases a.eval ρ <;> rfl

private theorem isSomeE_eval {τ : Ty pqSig} {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (.opt τ)) (ρ : Env Γ₀) :
    (isSomeE e).eval ρ = (e.eval ρ).isSome := by
  simp only [isSomeE, Expr.eval]
  cases e.eval ρ <;> rfl

theorem koskBundleOkPowsC_primElimL {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀] [Ext Γ₂ Δ₀] [Ext Γ₃ Δ₀]
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32))))
    (bu : Var Γ₃ preKeyBundleTy) (ρ : Env Δ₀)
    (hSt : AuthBaseStInv P ((v st).eval ρ))
    (hPows : ∀ wp ∈ (v pows).eval ρ, ∃ sk, wp.2 = P.pow8 (P.x25519Base sk)) :
    ∃ ok : Bool,
      simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsC S K st pows bu)).eval ρ) =
          pure ok ∧
      (ok = true →
        ((v bu).eval ρ).1.length = 32 ∧
        ((v bu).eval ρ).2.2.1.length = 32 ∧
        ∀ o, ((v bu).eval ρ).2.2.2.2.1 = some o → o.2.length = 32) := by
  rw [Comp.eval_liftChal, embedPrim_elim]
  have hAdvLen : ∀ {pk : Bytes},
      (((v pows).eval ρ).take K).any (fun kv => kv.2 == P.pow8 pk) = true → pk.length = 32 := by
    intro pk hAny
    obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hAny
    obtain ⟨sk, hsk⟩ := hPows kv (List.mem_of_mem_take hmem)
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact (beq_iff_eq.mp heq).symm)
  have hPrinLen : ∀ {pk : Bytes}
      {e : (Ty.nat.prod _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy).denote},
      (((v st).eval ρ).2.2.1.take (min K S.N_dh)).find?
        (fun e => P.pow8 pk == P.pow8 e.2.2.1) = some e → pk.length = 32 := by
    intro pk e hFind
    obtain ⟨sk, hsk⟩ := hSt.1 _ (List.mem_of_mem_take (List.mem_of_find?_eq_some hFind))
    have hp : (P.pow8 pk == P.pow8 e.2.2.1) = true :=
      List.find?_some (p := fun x : (Ty.nat.prod _root_.SignalPqxdh.Security.ReductionDsl.principalEntryTy).denote =>
        P.pow8 pk == P.pow8 x.2.2.1) hFind
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact beq_iff_eq.mp hp)
  have hSpkLen : ∀ {pk : Bytes},
      (((v st).eval ρ).2.2.2.1.take (min K S.N_dh)).any
        (fun e => P.pow8 e.2.2.1 == P.pow8 pk) = true → pk.length = 32 := by
    intro pk hAny
    obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hAny
    obtain ⟨sk, hsk⟩ := hSt.2.1 kv (List.mem_of_mem_take hmem)
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact (beq_iff_eq.mp heq).symm)
  have hOpkLen : ∀ {pk : Bytes},
      (((v st).eval ρ).2.2.2.2.1.take (min K S.N_dh)).any
        (fun e => P.pow8 e.2.2.1 == P.pow8 pk) = true → pk.length = 32 := by
    intro pk hAny
    obtain ⟨kv, hmem, heq⟩ := List.any_eq_true.mp hAny
    obtain ⟨sk, hsk⟩ := hSt.2.2 kv (List.mem_of_mem_take hmem)
    exact hP.pow8_base_len pk sk (by rw [← hsk]; exact (beq_iff_eq.mp heq).symm)
  simp only [koskBundleOkPowsC, bindV, caseOptV, Comp.caseOptC, Comp.eval, simulateQ_bind]
  rw [findHonestC_primElim0, pure_bind, isAdvPowsC_primElim0, pure_bind, isGameSpkC_primElim0,
    pure_bind, isAdvPowsC_primElim0, pure_bind]
  conv in (buOpkB (v bu)).eval _ => change (Env.get ρ (Ext.wk bu)).2.2.2.2.1
  cases hOpt : (Env.get ρ (Ext.wk bu)).2.2.2.2.1 with
  | none =>
    rw [simulateQ_pure]
    refine ⟨_, rfl, fun hok => ?_⟩
    simp only [boolAnd_eval, boolOr_eval, isSomeE_eval] at hok
    simp only [v, Expr.eval, env_get_cons_step, Bool.and_eq_true, Bool.or_eq_true] at hok
    refine ⟨?_, ?_, fun o ho => by simp [v, Expr.eval, hOpt] at ho⟩
    · rcases hok.1.1 with hF | hA
      · obtain ⟨e, hf⟩ := Option.isSome_iff_exists.mp hF; exact hPrinLen hf
      · exact hAdvLen hA
    · rcases hok.1.2 with hG | hA
      · exact hSpkLen hG
      · exact hAdvLen hA
  | some oVal =>
    simp only [simulateQ_bind]
    rw [isGameOpkC_primElim0, pure_bind, isAdvPowsC_primElim0, pure_bind, simulateQ_pure]
    refine ⟨_, rfl, fun hok => ?_⟩
    simp only [boolAnd_eval, boolOr_eval, isSomeE_eval] at hok
    simp only [v, Expr.eval, env_get_cons_step, Bool.and_eq_true, Bool.or_eq_true] at hok
    refine ⟨?_, ?_, fun o ho => ?_⟩
    · rcases hok.1.1 with hF | hA
      · obtain ⟨e, hf⟩ := Option.isSome_iff_exists.mp hF; exact hPrinLen hf
      · exact hAdvLen hA
    · rcases hok.1.2 with hG | hA
      · exact hSpkLen hG
      · exact hAdvLen hA
    · simp only [v, Expr.eval, hOpt, Option.some.injEq] at ho
      subst ho
      rcases hok.2 with hG | hA
      · exact hOpkLen hG
      · exact hAdvLen hA

/-! ## 4. Leg-level refinements (`a1gGenSpk2LegCH`, `fgSend2ShadowCH`) -/

private theorem letV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (e : Expr pqxdhOps Γ₀ τ₁) (a : τ₁.denote) {ρ : Env Γ₀} (ha : e.eval ρ = a)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) :
    (letV e k).eval ρ = (k .zero).eval (.cons a ρ) := by
  dsimp only [letV, Comp.letC, Comp.eval]
  rw [pure_bind, ha]

private theorem bindV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (c : Comp pqxdhOps I Γ₀ τ₁)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (bindV c k).eval ρ = (c.eval ρ >>= fun a => (k .zero).eval (.cons a ρ)) := rfl

private theorem iteC_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    (b : Expr pqxdhOps Γ₀ .bool) (t e : Comp pqxdhOps I Γ₀ τ) (ρ : Env Γ₀) :
    (Comp.iteC b t e).eval ρ = if b.eval ρ then t.eval ρ else e.eval ρ := rfl

private theorem caseOptV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (o : Expr pqxdhOps Γ₀ (.opt τ₁))
    (kn : Comp pqxdhOps I Γ₀ τ₂)
    (ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (caseOptV o kn ks).eval ρ =
      match o.eval ρ with
      | none => kn.eval ρ
      | some a => (ks .zero).eval (.cons a ρ) := by
  dsimp only [caseOptV, Comp.caseOptC, Comp.eval]
  cases o.eval ρ <;> rfl

private theorem sim_letV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k₁ k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hk : ∀ a : τ₁.denote, a = e.eval ρ →
      simulateQ φ ((k₁ .zero).eval (.cons a ρ)) = simulateQ φ ((k₂ .zero).eval (.cons a ρ))) :
    simulateQ φ ((letV e k₁).eval ρ) = simulateQ φ ((letV e k₂).eval ρ) :=
  hk (e.eval ρ) rfl

private theorem sim_iteC_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {b : Expr pqxdhOps Γ₀ .bool} {t₁ e₁ t₂ e₂ : Comp pqxdhOps I Γ₀ τ} {ρ : Env Γ₀}
    (ht : simulateQ φ (t₁.eval ρ) = simulateQ φ (t₂.eval ρ))
    (he : simulateQ φ (e₁.eval ρ) = simulateQ φ (e₂.eval ρ)) :
    simulateQ φ ((Comp.iteC b t₁ e₁).eval ρ) = simulateQ φ ((Comp.iteC b t₂ e₂).eval ρ) := by
  rw [iteC_eval_eq, iteC_eval_eq]
  cases b.eval ρ
  · exact he
  · exact ht

private theorem sim_caseOptV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {o : Expr pqxdhOps Γ₀ (.opt τ₁)}
    {n₁ n₂ : Comp pqxdhOps I Γ₀ τ₂}
    {s₁ s₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hn : simulateQ φ (n₁.eval ρ) = simulateQ φ (n₂.eval ρ))
    (hs : ∀ a : τ₁.denote,
      simulateQ φ ((s₁ .zero).eval (.cons a ρ)) = simulateQ φ ((s₂ .zero).eval (.cons a ρ))) :
    simulateQ φ ((caseOptV o n₁ s₁).eval ρ) = simulateQ φ ((caseOptV o n₂ s₂).eval ρ) := by
  rw [caseOptV_eval_eq, caseOptV_eval_eq]
  cases o.eval ρ
  · exact hn
  · exact hs _

private theorem sim_bindV_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {c₁ c₂ : Comp pqxdhOps I Γ₀ τ₁}
    {k₁ k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hc : simulateQ φ (c₁.eval ρ) = simulateQ φ (c₂.eval ρ))
    (hk : ∀ a : τ₁.denote,
      simulateQ φ ((k₁ .zero).eval (.cons a ρ)) = simulateQ φ ((k₂ .zero).eval (.cons a ρ))) :
    simulateQ φ ((bindV c₁ k₁).eval ρ) = simulateQ φ ((bindV c₂ k₂).eval ρ) := by
  rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind, hc]
  exact congrArg _ (funext hk)

private theorem sim_bindV_prim_gdh {P : Primitives} {Γ₀ : List (Ty pqSig)}
    {g : PTag} {e : Expr pqxdhOps Γ₀ g.dom} {τ₂ : Ty pqSig}
    {k₁ k₂ : Var (g.cod :: Γ₀) g.cod → Comp pqxdhOps pqGapDhIface (g.cod :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hk : ∀ a : g.cod.denote, a = g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ))) →
      simulateQ (primElimL gapDhOracleSpec P) ((k₁ .zero).eval (.cons a ρ)) =
        simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ))) :
    simulateQ (primElimL gapDhOracleSpec P)
      ((bindV (.queryPrimC (C := gapDhDdhOracle) g e) k₁).eval ρ) =
    simulateQ (primElimL gapDhOracleSpec P)
      ((bindV (.queryPrimC (C := gapDhDdhOracle) g e) k₂).eval ρ) := by
  rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
    queryPrimC_gdh_elim, pure_bind, pure_bind]
  exact hk _ rfl

private theorem sim_bindV_prim_sig {P : Primitives} {Γ₀ : List (Ty pqSig)}
    {g : PTag} {e : Expr pqxdhOps Γ₀ g.dom} {τ₂ : Ty pqSig}
    {k₁ k₂ : Var (g.cod :: Γ₀) g.cod → Comp pqxdhOps pqSigAndDdhIface (g.cod :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hk : ∀ a : g.cod.denote, a = g.dec (e.eval ρ) (primVal P (g.enc (e.eval ρ))) →
      simulateQ (primElimL sigAndDdhSpec P) ((k₁ .zero).eval (.cons a ρ)) =
        simulateQ (primElimL sigAndDdhSpec P) ((k₂ .zero).eval (.cons a ρ))) :
    simulateQ (primElimL sigAndDdhSpec P)
      ((bindV (.queryPrimC (C := sigAndDdhOracle) g e) k₁).eval ρ) =
    simulateQ (primElimL sigAndDdhSpec P)
      ((bindV (.queryPrimC (C := sigAndDdhOracle) g e) k₂).eval ρ) := by
  rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
    queryPrimC_sig_elim, pure_bind, pure_bind]
  exact hk _ rfl

private theorem rel_letV {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k₁ k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (a : τ₁.denote) (ha : e.eval ρ = a)
    (hk : AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((k₁ .zero).eval (.cons a ρ)))
      (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k₁).eval ρ))
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k₂).eval ρ)) := by
  rw [letV_eval_eq e a ha k₁, letV_eval_eq e a ha k₂]
  exact hk

private theorem rel_iteC {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {b : Expr pqxdhOps Γ₀ .bool}
    {t₁ e₁ t₂ e₂ : Comp pqxdhOps pqGapDhIface Γ₀ τ} {ρ : Env Γ₀}
    (ht : b.eval ρ = true → AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) (t₁.eval ρ))
      (simulateQ (primElimL gapDhOracleSpec P) (t₂.eval ρ)))
    (he : b.eval ρ = false → AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) (e₁.eval ρ))
      (simulateQ (primElimL gapDhOracleSpec P) (e₂.eval ρ))) :
    AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t₁ e₁).eval ρ))
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t₂ e₂).eval ρ)) := by
  rw [iteC_eval_eq, iteC_eval_eq]
  cases hb : b.eval ρ
  · exact he hb
  · exact ht hb

private theorem rel_iteC_L {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {b : Expr pqxdhOps Γ₀ .bool}
    {t₁ e₁ : Comp pqxdhOps pqGapDhIface Γ₀ τ}
    {m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote} {ρ : Env Γ₀}
    (ht : b.eval ρ = true →
      AuthCoinDropRel (simulateQ (primElimL gapDhOracleSpec P) (t₁.eval ρ)) m₂)
    (he : b.eval ρ = false →
      AuthCoinDropRel (simulateQ (primElimL gapDhOracleSpec P) (e₁.eval ρ)) m₂) :
    AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t₁ e₁).eval ρ)) m₂ := by
  rw [iteC_eval_eq]
  cases hb : b.eval ρ
  · exact he hb
  · exact ht hb

private theorem rel_letV_R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (a : τ₁.denote) (ha : e.eval ρ = a)
    (hk : AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k₂).eval ρ)) := by
  rw [letV_eval_eq e a ha k₂]
  exact hk

private theorem rel_iteC_R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote}
    {b : Expr pqxdhOps Γ₀ .bool}
    {t₂ e₂ : Comp pqxdhOps pqGapDhIface Γ₀ τ} {ρ : Env Γ₀}
    (ht : b.eval ρ = true →
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (t₂.eval ρ)))
    (he : b.eval ρ = false →
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (e₂.eval ρ))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t₂ e₂).eval ρ)) := by
  rw [iteC_eval_eq]
  cases hb : b.eval ρ
  · exact he hb
  · exact ht hb

private theorem rel_caseOptV_R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {o : Expr pqxdhOps Γ₀ (.opt τ₁)}
    {n₂ : Comp pqxdhOps pqGapDhIface Γ₀ τ₂}
    {s₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (hn : AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) (n₂.eval ρ)))
    (hs : ∀ a : τ₁.denote, AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((s₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((caseOptV o n₂ s₂).eval ρ)) := by
  rw [caseOptV_eval_eq]
  cases o.eval ρ
  · exact hn
  · exact hs _

private theorem rel_bindV_pureR {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {c₂ : Comp pqxdhOps pqGapDhIface Γ₀ τ₁}
    {k₂ : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (a : τ₁.denote) (hc : simulateQ (primElimL gapDhOracleSpec P) (c₂.eval ρ) = pure a)
    (hk : AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P) ((bindV c₂ k₂).eval ρ)) := by
  rw [bindV_eval_eq, simulateQ_bind, hc, pure_bind]
  exact hk

private theorem rel_bindV_coinR_eq {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₂ : Ty pqSig}
    {m₁ m₂ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {k₂ : Var ((B 32) :: Γ₀) (B 32) → Comp pqxdhOps pqGapDhIface ((B 32) :: Γ₀) τ₂}
    {ρ : Env Γ₀}
    (hrel : AuthCoinDropRel m₁ m₂)
    (hk : ∀ a : (B 32).denote,
      simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ)) = m₂) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (.sampleBytes32C (C := gapDhDdhOracle)) k₂).eval ρ)) := by
  rw [bindV_eval_eq, simulateQ_bind, sampleBytes32C_gdh_elim,
    show (fun a => simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons a ρ))) =
      (fun _ => m₂) from funext hk]
  exact .dropUnif _ m₁ m₂ hrel

private theorem rel_bindV_coin4R {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {k : Var ((B 32) :: Γ₀) (B 32) →
         Var ((B 32) :: (B 32) :: Γ₀) (B 32) →
         Var ((B 32) :: (B 32) :: (B 32) :: Γ₀) (B 32) →
         Var ((B 32) :: (B 32) :: (B 32) :: (B 32) :: Γ₀) (B 32) →
         Comp pqxdhOps pqGapDhIface ((B 32) :: (B 32) :: (B 32) :: (B 32) :: Γ₀) τ₂}
    {ρ : Env Γ₀}
    (hk : ∀ a₁ a₂ a₃ a₄ : (B 32).denote,
      simulateQ (primElimL gapDhOracleSpec P)
        ((k .zero .zero .zero .zero).eval (.cons a₄ (.cons a₃ (.cons a₂ (.cons a₁ ρ))))) = m₁) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₁ =>
          bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₂ =>
          bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₃ =>
          bindV (.sampleBytes32C (C := gapDhDdhOracle)) fun a₄ =>
          k a₁ a₂ a₃ a₄).eval ρ)) := by
  let u32 := simulateQ (coinImplX gapDhOracleSpec) (pqPrimIface.smp.samp PSamp.bytes32 ())
  refine rel_bindV_coinR_eq (m₂ := u32 >>= fun _ => u32 >>= fun _ => u32 >>= fun _ => m₁)
    (.dropUnif _ _ _ (.dropUnif _ _ _ (.dropUnif _ _ _ (.refl m₁)))) fun a₁ => ?_
  rw [bindV_eval_eq, simulateQ_bind, sampleBytes32C_gdh_elim]
  refine congrArg (u32 >>= ·) (funext fun a₂ => ?_)
  rw [bindV_eval_eq, simulateQ_bind, sampleBytes32C_gdh_elim]
  refine congrArg (u32 >>= ·) (funext fun a₃ => ?_)
  rw [bindV_eval_eq, simulateQ_bind, sampleBytes32C_gdh_elim]
  exact congrArg (u32 >>= ·) (funext fun a₄ => hk a₁ a₂ a₃ a₄)

private theorem sim_bindV_pureL {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {c : Comp pqxdhOps pqGapDhIface Γ₀ τ₁}
    {k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂}
    {m : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote} {ρ : Env Γ₀}
    (a : τ₁.denote) (hc : simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ) = pure a)
    (hk : simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a ρ)) = m) :
    simulateQ (primElimL gapDhOracleSpec P) ((bindV c k).eval ρ) = m := by
  rw [bindV_eval_eq, simulateQ_bind, hc, pure_bind]
  exact hk

private theorem sim_iteC_L {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    {b : Expr pqxdhOps Γ₀ .bool}
    {t e : Comp pqxdhOps pqGapDhIface Γ₀ τ}
    {m : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ.denote} {ρ : Env Γ₀}
    (ht : b.eval ρ = true → simulateQ (primElimL gapDhOracleSpec P) (t.eval ρ) = m)
    (he : b.eval ρ = false → simulateQ (primElimL gapDhOracleSpec P) (e.eval ρ) = m) :
    simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t e).eval ρ) = m := by
  rw [iteC_eval_eq]
  cases hb : b.eval ρ
  · exact he hb
  · exact ht hb

private theorem sim_caseOptV_noneL {P : Primitives} {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    {o : Expr pqxdhOps Γ₀ (.opt τ₁)}
    {kn : Comp pqxdhOps pqGapDhIface Γ₀ τ₂}
    {ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Γ₀) τ₂}
    {m : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote} {ρ : Env Γ₀}
    (ho : o.eval ρ = none)
    (hn : simulateQ (primElimL gapDhOracleSpec P) (kn.eval ρ) = m) :
    simulateQ (primElimL gapDhOracleSpec P) ((caseOptV o kn ks).eval ρ) = m := by
  rw [caseOptV_eval_eq, ho]
  exact hn

private theorem fgGenSpk2_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat))
    (ρ : Env Δ) (hV : ∃ sk, ((v pa).eval ρ).2.1 = P.x25519Base sk) :
    simulateQ (primElimL gapDhOracleSpec P) ((fgGenSpk2CH K pa sim x).eval ρ) =
      simulateQ (primElimL gapDhOracleSpec P) ((fgGenSpk2C K pa sim x).eval ρ) := by
  unfold fgGenSpk2CH fgGenSpk2C
  refine sim_letV_eq fun st _ => ?_
  refine sim_iteC_eq rfl ?_
  refine sim_caseOptV_eq rfl fun uE => ?_
  refine sim_letV_eq fun isT _ => ?_
  refine sim_bindV_eq rfl fun skRaw => ?_
  refine sim_bindV_prim_gdh fun pkRaw hpkRaw => ?_
  refine sim_letV_eq fun spkSk _ => ?_
  refine sim_letV_eq fun spkPk hspkPk => ?_
  have hSpkLen : spkPk.length = 32 := by
    have hSpkEq : spkPk = if isT then ((v pa).eval ρ).2.1 else P.x25519Base skRaw := by
      rw [hspkPk, hpkRaw]; rfl
    rw [hSpkEq]
    split_ifs
    · obtain ⟨sk, hsk⟩ := hV; rw [hsk]; exact hP.x25519Base_len sk
    · exact hP.x25519Base_len skRaw
  refine sim_bindV_eq rfl fun r1 => ?_
  refine sim_bindV_eq ?_ fun sig1 => ?_
  · refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigSign 33)) _ _ _ ?_)
    dsimp only [Expr.eval]
    rw [eval_encEC_take32' _ _ (by exact hSpkLen)]
  refine sim_bindV_eq rfl fun seed => ?_
  refine sim_bindV_prim_gdh fun kp hkp => ?_
  have hKemLen : kp.1.length = 1568 := by
    have hkpEq : kp = P.kemKeyGen seed := by rw [hkp]; rfl
    rw [hkpEq]; exact (hP.kemKeyGen_valid seed).1
  refine sim_bindV_eq rfl fun r2 => ?_
  refine sim_bindV_eq ?_ fun sig2 => rfl
  refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigSign 1569)) _ _ _ ?_)
  dsimp only [Expr.eval]
  rw [eval_encKEM_take1568' _ _ (by exact hKemLen)]

private theorem a1gGenSpk2_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (K : ℕ)
    {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (sigB : Var Γ₃ .nat)
    (x : Var Γ₄ (.prod .nat .nat)) (ρ : Env Δ)
    (hV : ∃ sk, ((v pa).eval ρ).2.1 = P.x25519Base sk) :
    simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2CH K pa sim sigB x).eval ρ) =
      simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2C K pa sim sigB x).eval ρ) := by
  unfold a1gGenSpk2CH a1gGenSpk2C
  refine sim_letV_eq fun st _ => ?_
  refine sim_iteC_eq rfl ?_
  refine sim_caseOptV_eq rfl fun uE => ?_
  refine sim_iteC_eq rfl ?_
  refine sim_letV_eq fun isT _ => ?_
  refine sim_bindV_eq rfl fun skRaw => ?_
  refine sim_bindV_prim_sig fun pkRaw hpkRaw => ?_
  refine sim_letV_eq fun spkSk _ => ?_
  refine sim_letV_eq fun spkPk hspkPk => ?_
  have hSpkLen : spkPk.length = 32 := by
    have hSpkEq : spkPk = if isT then ((v pa).eval ρ).2.1 else P.x25519Base skRaw := by
      rw [hspkPk, hpkRaw]; rfl
    rw [hSpkEq]
    split_ifs
    · obtain ⟨sk, hsk⟩ := hV; rw [hsk]; exact hP.x25519Base_len sk
    · exact hP.x25519Base_len skRaw
  refine sim_bindV_eq ?_ fun sig1 => ?_
  · dsimp only [sigChalQ_dsl]
    exact congrArg _ (query_eval_congr (I := pqSigAndDdhIface) (Sum.inr (Sum.inl 33)) _ _ _
      (eval_encEC_take32' _ _ (by exact hSpkLen)))
  refine sim_bindV_eq rfl fun seed => ?_
  refine sim_bindV_prim_sig fun kp hkp => ?_
  have hKemLen : kp.1.length = 1568 := by
    have hkpEq : kp = P.kemKeyGen seed := by rw [hkp]; rfl
    rw [hkpEq]; exact (hP.kemKeyGen_valid seed).1
  refine sim_bindV_eq ?_ fun sig2 => rfl
  dsimp only [sigChalQ_dsl]
  exact congrArg _ (query_eval_congr (I := pqSigAndDdhIface) (Sum.inr (Sum.inl 1569)) _ _ _
    (eval_encKEM_take1568' _ _ (by exact hKemLen)))

theorem a1gGenSpk2Leg_elim {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (F : AuthKindFuels)
    (ρ : Env [.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))])
    (hPa : AuthParamsBaseInv P (ρ.get .zero).1) :
    simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2LegCH F).eval ρ) =
      simulateQ (primElimL sigAndDdhSpec P) ((a1gGenSpk2LegC F).eval ρ) := by
  unfold a1gGenSpk2LegCH a1gGenSpk2LegC
  refine sim_letV_eq fun pa hpa => ?_
  refine sim_letV_eq fun sim _ => ?_
  refine sim_letV_eq fun sigB _ => ?_
  refine sim_letV_eq fun x _ => ?_
  have hV : ∃ sk, pa.2.1 = P.x25519Base sk := by
    have hp : pa = (ρ.get .zero).1 := hpa
    rw [hp]; exact hPa.2
  refine sim_iteC_eq ?_ ?_
  · exact a1gGenSpk2_elim hP F.K_on _ _ _ _ _ hV
  · refine sim_bindV_eq ?_ fun _ => rfl
    rw [liftGdhComp_eval, liftGdhComp_eval, liftGdhToSign_elim, liftGdhToSign_elim]
    exact congrArg _ (fgGenSpk2_elim hP F.K_on _ _ _ _ hV)

private theorem natEq_bytesLen_eval {w : ℕ+} {Γ₀ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ₀ (B w)) (n : ℕ) (ρ : Env Γ₀) :
    (natEq (.bytesLen e) (.litNat n)).eval ρ = decide ((e.eval ρ).length = n) := rfl

private theorem eCaseOpt_opkLen_eval {Γ₀ : List (Ty pqSig)}
    (o : Expr pqxdhOps Γ₀ (.opt (.prod _root_.SignalPqxdh.LegacyCosted.U32 (B 32)))) (ρ : Env Γ₀) :
    (eCaseOpt o (.litBool false) fun x => natEq (.bytesLen (.snd (v x))) (.litNat 32)).eval ρ =
      match o.eval ρ with
      | none => false
      | some x => decide (x.2.length = 32) := by
  dsimp only [eCaseOpt, Expr.eval]
  cases o.eval ρ <;> rfl

private theorem sendBundleOkB5E_eval {Γ₀ : List (Ty pqSig)} (opk : Bool)
    (bu : Expr pqxdhOps Γ₀ preKeyBundleTy) (ρ : Env Γ₀) :
    (sendBundleOkB5E opk bu).eval ρ =
      (decide ((bu.eval ρ).1.length = 32) &&
       decide ((bu.eval ρ).2.2.1.length = 32) &&
       (if opk then
          match (bu.eval ρ).2.2.2.2.1 with
          | none => false
          | some o => decide (o.2.length = 32)
        else true) &&
       decide ((bu.eval ρ).2.2.2.2.2.2.1.length = 1568) &&
       decide ((bu.eval ρ).2.2.2.1.length = 64) &&
       decide ((bu.eval ρ).2.2.2.2.2.2.2.length = 64)) := by
  unfold sendBundleOkB5E
  rw [boolAnd_eval, boolAnd_eval, boolAnd_eval, boolAnd_eval, boolAnd_eval,
    natEq_bytesLen_eval, natEq_bytesLen_eval, natEq_bytesLen_eval,
    natEq_bytesLen_eval, natEq_bytesLen_eval]
  cases opk
  · rfl
  · simp only [↓reduceIte, eCaseOpt_opkLen_eval]; rfl

private theorem of_boolNot_eval_true {Γ₀ : List (Ty pqSig)} {e : Expr pqxdhOps Γ₀ .bool} {ρ : Env Γ₀}
    (h : (Expr.boolNot e).eval ρ = true) : e.eval ρ = false :=
  of_decide_eq_true h

private theorem of_boolNot_eval_false {Γ₀ : List (Ty pqSig)} {e : Expr pqxdhOps Γ₀ .bool} {ρ : Env Γ₀}
    (h : (Expr.boolNot e).eval ρ = false) : e.eval ρ = true := by
  change decide (e.eval ρ = false) = false at h
  cases he : e.eval ρ
  · simp [he] at h
  · rfl

private theorem sim_bindV_resolveSigPkL {P : Primitives} (S : Setup) (K : ℕ)
    {Γ₁ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀]
    {st : Var Γ₁ authStateTy} {ik : Expr pqxdhOps Δ₀ (B 32)} {τ₂ : Ty pqSig}
    {k : Var (B 32 :: Δ₀) (B 32) → Comp pqxdhOps pqGapDhIface (B 32 :: Δ₀) τ₂}
    {m : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote} {ρ : Env Δ₀}
    (hk : ∀ spk : Bytes,
      simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons spk ρ)) = m) :
    simulateQ (primElimL gapDhOracleSpec P)
      ((bindV (Comp.liftChal (C := gapDhDdhOracle) (resolveSigPkC S K st ik)) k).eval ρ) = m := by
  obtain ⟨spk, hSpk⟩ := resolveSigPkC_primElimL P S K st ik ρ
  exact sim_bindV_pureL spk hSpk (hk spk)

private theorem sendBundleOkB5E_eval_eq {Γ₀ : List (Ty pqSig)} (opk : Bool)
    (bu : Expr pqxdhOps Γ₀ preKeyBundleTy) (ρ : Env Γ₀) (b : preKeyBundleTy.denote)
    (hb : bu.eval ρ = b) :
    (sendBundleOkB5E opk bu).eval ρ =
      (decide (b.1.length = 32) &&
       decide (b.2.2.1.length = 32) &&
       (if opk then
          match b.2.2.2.2.1 with
          | none => false
          | some o => decide (o.2.length = 32)
        else true) &&
       decide (b.2.2.2.2.2.2.1.length = 1568) &&
       decide (b.2.2.2.1.length = 64) &&
       decide (b.2.2.2.2.2.2.2.length = 64)) := by
  rw [sendBundleOkB5E_eval, hb]

private theorem rel_bindV_koskR {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Δ₀ : List (Ty pqSig)} [Ext Γ₁ Δ₀] [Ext Γ₂ Δ₀] [Ext Γ₃ Δ₀]
    {st : Var Γ₁ authStateTy} {pows : Var Γ₂ (.list (.prod (B 32) (B 32)))}
    {bu : Var Γ₃ preKeyBundleTy} {τ₂ : Ty pqSig}
    {m₁ : OracleComp (PrimBaseSpec + gapDhOracleSpec) τ₂.denote}
    {k₂ : Var (.bool :: Δ₀) .bool → Comp pqxdhOps pqGapDhIface (.bool :: Δ₀) τ₂} {ρ : Env Δ₀}
    (hSt : AuthBaseStInv P ((v st).eval ρ))
    (hPows : ∀ wp ∈ (v pows).eval ρ, ∃ sk, wp.2 = P.pow8 (P.x25519Base sk))
    (hk : ∀ ok : Bool,
      (ok = true →
        ((v bu).eval ρ).1.length = 32 ∧
        ((v bu).eval ρ).2.2.1.length = 32 ∧
        ∀ o, ((v bu).eval ρ).2.2.2.2.1 = some o → o.2.length = 32) →
      AuthCoinDropRel m₁ (simulateQ (primElimL gapDhOracleSpec P) ((k₂ .zero).eval (.cons ok ρ)))) :
    AuthCoinDropRel m₁
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (Comp.liftChal (C := gapDhDdhOracle) (koskBundleOkPowsC S K st pows bu)) k₂).eval ρ)) := by
  obtain ⟨ok, hOkEval, hOkLen⟩ := koskBundleOkPowsC_primElimL hP S K st pows bu ρ hSt hPows
  exact rel_bindV_pureR ok hOkEval (hk ok hOkLen)

theorem fgSend2Shadow_coinDrop {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (ρ : Env [.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))])
    (hSim : AuthSimBaseInv P (ρ.get .zero).2.1) :
    AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) ((fgSend2ShadowCH S F opk).eval ρ))
      (simulateQ (primElimL gapDhOracleSpec P) ((fgSend2ShadowC S F opk).eval ρ)) := by
  unfold fgSend2ShadowCH fgSend2ShadowC
  set inpVal := ρ.get .zero
  refine rel_letV inpVal.1 rfl ?_
  refine rel_letV inpVal.2.1 rfl ?_
  refine rel_letV inpVal.2.2.1 rfl ?_
  refine rel_letV inpVal.2.2.2 rfl ?_
  refine rel_iteC (fun _ => .refl _) fun hSG => ?_
  refine rel_iteC_L (fun hNotB5 => ?_) (fun hNotB5 => ?_)
  · -- `sendBundleOkB5E = false`: LHS returns `aNone`; RHS returns `aNone` after ≤ 4 coin draws
    have hB5 := of_boolNot_eval_true hNotB5
    dsimp only [Comp.eval]
    rw [simulateQ_pure]
    set stVal := inpVal.2.1.1
    set powsVal := inpVal.2.1.2.2.2.2.2.2
    set buVal := inpVal.2.2.2.2.2.1
    set m0Val := inpVal.2.2.2.2.2.2.1
    set m1Val := inpVal.2.2.2.2.2.2.2
    set sidVal : _root_.SignalPqxdh.Security.ReductionDsl.sessionIdTy.denote :=
      if opk then .inl (inpVal.2.2.2.1, inpVal.2.2.2.2.1)
      else .inr (.inl (inpVal.2.2.2.1, inpVal.2.2.2.2.1))
    refine rel_letV_R stVal rfl ?_
    refine rel_letV_R powsVal rfl ?_
    refine rel_letV_R buVal rfl ?_
    refine rel_letV_R m0Val rfl ?_
    refine rel_letV_R m1Val rfl ?_
    refine rel_letV_R sidVal (by cases opk <;> rfl) ?_
    refine rel_iteC_R (fun _ => by dsimp only [Comp.eval]; rw [simulateQ_pure]; exact .refl _) fun _ => ?_
    refine rel_iteC_R (fun _ => by dsimp only [Comp.eval]; rw [simulateQ_pure]; exact .refl _) fun _ => ?_
    refine rel_caseOptV_R (by dsimp only [Comp.eval]; rw [simulateQ_pure]; exact .refl _) fun uE => ?_
    refine rel_bindV_pureR _ (by
      rw [Comp.eval_liftChal, embedPrim_elim, findHonestC_primElim0]; rfl) ?_
    refine rel_letV_R _ rfl ?_
    refine rel_iteC_R (fun _ => by dsimp only [Comp.eval]; rw [simulateQ_pure]; exact .refl _) fun _ => ?_
    refine rel_bindV_koskR hP S F.K_on (by exact hSim.1) (by exact hSim.2) fun ok hOkLen => ?_
    cases ok with
    | false =>
      refine rel_iteC_R (fun _ => by dsimp only [Comp.eval]; rw [simulateQ_pure]; exact .refl _)
        (fun hF => by cases hF)
    | true =>
      refine rel_iteC_R (fun hT => by cases hT) fun _ => ?_
      obtain ⟨hIk32, hSpk32, hOpk32⟩ := hOkLen rfl
      have hIk32' : buVal.1.length = 32 := hIk32
      have hSpk32' : buVal.2.2.1.length = 32 := hSpk32
      have hOpk32' : ∀ o, buVal.2.2.2.2.1 = some o → o.2.length = 32 := hOpk32
      have hOpkOk :
          (if opk then
            match buVal.2.2.2.2.1 with
            | none => false
            | some o => decide (o.2.length = 32)
          else true) = true := by
        cases opk <;> cases hOpt : buVal.2.2.2.2.1
        · rfl
        · simp [sendGuardE, isSomeE_eval, buOpkB, v, Expr.eval, buVal, hOpt] at hSG
        · simp [sendGuardE, isSomeE_eval, buOpkB, v, Expr.eval, buVal, hOpt] at hSG
        · simp [hOpk32' _ hOpt]
      have hBad3 : buVal.2.2.2.2.2.2.1.length ≠ 1568 ∨
          buVal.2.2.2.1.length ≠ 64 ∨ buVal.2.2.2.2.2.2.2.length ≠ 64 := by
        rw [sendBundleOkB5E_eval_eq opk _ _ buVal rfl] at hB5
        by_cases h1 : buVal.2.2.2.2.2.2.1.length = 1568
        · by_cases h2 : buVal.2.2.2.1.length = 64
          · by_cases h3 : buVal.2.2.2.2.2.2.2.length = 64
            · exfalso
              simp [hIk32', hSpk32', h1, h2, h3] at hB5
              cases opk <;> cases hOpt : buVal.2.2.2.2.1 <;> simp_all
            · exact Or.inr (Or.inr h3)
          · exact Or.inr (Or.inl h2)
        · exact Or.inl h1
      refine rel_letV_R _ rfl ?_
      refine rel_bindV_coin4R fun ekRaw coins ephSk spqrCoins => ?_
      refine sim_bindV_resolveSigPkL S F.K_on fun spk => ?_
      refine sim_bindV_pureL (P.sigVerify spk (_root_.SignalPqxdh.TAG_EC_DJB :: buVal.2.2.1) buVal.2.2.2.1)
        (by rw [queryPrimC_gdh_elim]; rfl) ?_
      refine sim_bindV_pureL
        (P.sigVerify spk (_root_.SignalPqxdh.TAG_KYBER_1024 :: buVal.2.2.2.2.2.2.1) buVal.2.2.2.2.2.2.2)
        (by rw [queryPrimC_gdh_elim]; rfl) ?_
      refine sim_iteC_L
        (fun _ => by dsimp only [Comp.eval]; rw [simulateQ_pure]; rfl)
        (fun hNotV => ?_)
      have hv :
          P.sigVerify spk (_root_.SignalPqxdh.TAG_EC_DJB :: buVal.2.2.1) buVal.2.2.2.1 = true ∧
          P.sigVerify spk (_root_.SignalPqxdh.TAG_KYBER_1024 :: buVal.2.2.2.2.2.2.1)
            buVal.2.2.2.2.2.2.2 = true := by
        have hAnd := of_boolNot_eval_false hNotV
        rw [boolAnd_eval] at hAnd
        exact Bool.and_eq_true _ _ |>.mp hAnd
      have hs1 := sigVerify_len_64 hP hv.1
      have hs2 := sigVerify_len_64 hP hv.2
      have hpqNe : buVal.2.2.2.2.2.2.1.length ≠ 1568 := by
        rcases hBad3 with h | h | h
        · exact h
        · exact absurd hs1 h
        · exact absurd hs2 h
      refine sim_bindV_pureL (P.kemEncaps buVal.2.2.2.2.2.2.1 coins)
        (by rw [queryPrimC_gdh_elim]; rfl) ?_
      refine sim_caseOptV_noneL ?_ (by dsimp only [Comp.eval]; rw [simulateQ_pure]; rfl)
      dsimp only [v, Expr.eval, Env.get]
      exact hP.kemEncaps_len_reject buVal.2.2.2.2.2.2.1 coins hpqNe
  · -- `sendBundleOkB5E = true`: both sides have identical `simulateQ` evaluations
    have hB5' := of_boolNot_eval_false hNotB5
    rw [sendBundleOkB5E_eval_eq opk _ _ inpVal.2.2.2.2.2.1 rfl] at hB5'
    simp only [Bool.and_eq_true] at hB5'
    have hSpkLen : inpVal.2.2.2.2.2.1.2.2.1.length = 32 := of_decide_eq_true hB5'.1.1.1.1.2
    have hPqLen : inpVal.2.2.2.2.2.1.2.2.2.2.2.2.1.length = 1568 := of_decide_eq_true hB5'.1.1.2
    refine AuthCoinDropRel.of_eq ?_
    refine sim_letV_eq fun st _ => ?_
    refine sim_letV_eq fun pows _ => ?_
    refine sim_letV_eq fun bu hbu => ?_
    have hbuEq : bu = inpVal.2.2.2.2.2.1 := hbu
    subst hbuEq
    refine sim_letV_eq fun m0 _ => ?_
    refine sim_letV_eq fun m1 _ => ?_
    refine sim_letV_eq fun sid _ => ?_
    refine sim_iteC_eq rfl ?_
    refine sim_iteC_eq rfl ?_
    refine sim_caseOptV_eq rfl fun uE => ?_
    refine sim_bindV_eq ?_ fun pp => ?_
    · rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim,
        findHonest_elim S F.K_on P]
    refine sim_letV_eq fun fresh _ => ?_
    refine sim_iteC_eq rfl ?_
    refine sim_bindV_eq ?_ fun ok => ?_
    · rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim,
        koskBundleOkPows_elim S F.K_on P]
    refine sim_iteC_eq rfl ?_
    refine sim_letV_eq fun isT _ => ?_
    refine sim_bindV_eq rfl fun ekRaw => ?_
    refine sim_bindV_eq rfl fun coins => ?_
    refine sim_bindV_eq rfl fun ephSk => ?_
    refine sim_bindV_eq rfl fun spqrCoins => ?_
    refine sim_bindV_eq ?_ fun spk => ?_
    · rw [Comp.eval_liftChal, Comp.eval_liftChal, embedPrim_elim, embedPrim_elim,
        resolveSigPk_elim S F.K_on P]
    refine sim_bindV_eq ?_ fun v1 => ?_
    · refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigVerify 33)) _ _ _ ?_)
      dsimp only [Expr.eval]
      rw [eval_encEC_take32' _ _ (by exact hSpkLen)]
    refine sim_bindV_eq ?_ fun v2 => rfl
    refine congrArg _ (query_eval_congr (I := pqGapDhIface) (Sum.inl (.sigVerify 1569)) _ _ _ ?_)
    dsimp only [Expr.eval]
    rw [eval_encKEM_take1568' _ _ (by exact hPqLen)]

/-! ## 5. Invariant preservation on unhoisted `fgCoreArm_*` and `init` -/

private theorem supp_ret {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α : Ty Sg} (e : Expr O Γ α) (ρ : Env Γ)
    {Q : α.denote → Prop} (h : Q (e.eval ρ)) :
    ∀ x ∈ support ((Comp.ret (I := I) e).eval ρ), Q x := by
  intro x hx
  simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hx
  exact hx ▸ h

private theorem supp_bind {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (c : Comp O I Γ α) (k : Comp O I (α :: Γ) β) (ρ : Env Γ)
    {Q : β.denote → Prop} (hk : ∀ a, ∀ x ∈ support (k.eval (.cons a ρ)), Q x) :
    ∀ x ∈ support ((Comp.bind c k).eval ρ), Q x := by
  intro x hx
  simp only [Comp.eval, mem_support_bind_iff] at hx
  obtain ⟨a, _, hx'⟩ := hx
  exact hk a x hx'

private theorem supp_ite {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α : Ty Sg}
    (b : Expr O Γ .bool) (c d : Comp O I Γ α) (ρ : Env Γ)
    {Q : α.denote → Prop}
    (hc : ∀ x ∈ support (c.eval ρ), Q x) (hd : ∀ x ∈ support (d.eval ρ), Q x) :
    ∀ x ∈ support ((Comp.ite b c d).eval ρ), Q x := by
  simp only [Comp.eval]
  split_ifs
  · exact hc
  · exact hd

private theorem supp_caseOpt {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (o : Expr O Γ (.opt α)) (kn : Comp O I Γ β) (ks : Comp O I (α :: Γ) β) (ρ : Env Γ)
    {Q : β.denote → Prop}
    (hn : ∀ x ∈ support (kn.eval ρ), Q x)
    (hs : ∀ a, ∀ x ∈ support (ks.eval (.cons a ρ)), Q x) :
    ∀ x ∈ support ((Comp.caseOpt o kn ks).eval ρ), Q x := by
  simp only [Comp.eval]
  cases o.eval ρ with
  | none => exact hn
  | some a => exact hs a

private theorem supp_caseSum {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β γ : Ty Sg}
    (e : Expr O Γ (.sum α β)) (kl : Comp O I (α :: Γ) γ) (kr : Comp O I (β :: Γ) γ) (ρ : Env Γ)
    {Q : γ.denote → Prop}
    (hl : ∀ a, ∀ x ∈ support (kl.eval (.cons a ρ)), Q x)
    (hr : ∀ b, ∀ x ∈ support (kr.eval (.cons b ρ)), Q x) :
    ∀ x ∈ support ((Comp.caseSum e kl kr).eval ρ), Q x := by
  simp only [Comp.eval]
  cases e.eval ρ with
  | inl a => exact hl a
  | inr b => exact hr b

private theorem supp_let {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (e : Expr O Γ α) (k : Comp O I (α :: Γ) β) (ρ : Env Γ)
    {Q : β.denote → Prop} (hk : ∀ x ∈ support (k.eval (.cons (e.eval ρ) ρ)), Q x) :
    ∀ x ∈ support ((Comp.bind (Comp.ret e) k).eval ρ), Q x := by
  simpa only [Comp.eval, pure_bind] using hk

private theorem supp_letG {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (e : Expr O Γ α) (k : Comp O I (α :: Γ) β) (ρ : Env Γ)
    {Q : β.denote → Prop} (hk : ∀ a, a = e.eval ρ → ∀ x ∈ support (k.eval (.cons a ρ)), Q x) :
    ∀ x ∈ support ((Comp.bind (Comp.ret e) k).eval ρ), Q x := by
  simpa only [Comp.eval, pure_bind] using hk (e.eval ρ) rfl

private theorem supp_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {α β : Ty pqSig}
    (e : Expr pqxdhOps Γ α) (k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β) (ρ : Env Γ)
    {Q : β.denote → Prop} (hk : ∀ a, a = e.eval ρ → ∀ x ∈ support ((k .zero).eval (.cons a ρ)), Q x) :
    ∀ x ∈ support ((letV e k).eval ρ), Q x :=
  supp_letG e (k .zero) ρ hk

private theorem supp_iteC {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List (Ty pqSig)} {α : Ty pqSig}
    (b : Expr pqxdhOps Γ .bool) (c d : Comp pqxdhOps I Γ α) (ρ : Env Γ)
    {Q : α.denote → Prop}
    (hc : ∀ x ∈ support (c.eval ρ), Q x) (hd : ∀ x ∈ support (d.eval ρ), Q x) :
    ∀ x ∈ support ((Comp.iteC b c d).eval ρ), Q x :=
  supp_ite b c d ρ hc hd

private def CompRetIn {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} (Q : β.denote → Prop) :
    {Γ : List (Ty Sg)} → Comp O I Γ β → Env Γ → Prop
  | _, .ret e, ρ => Q (e.eval ρ)
  | _, .bind _ k, ρ => ∀ a, CompRetIn Q k (.cons a ρ)
  | _, .ite _ t e, ρ => CompRetIn Q t ρ ∧ CompRetIn Q e ρ
  | _, .caseOpt _ kn ks, ρ => CompRetIn Q kn ρ ∧ ∀ a, CompRetIn Q ks (.cons a ρ)
  | _, .caseSum _ kl kr, ρ => (∀ a, CompRetIn Q kl (.cons a ρ)) ∧ (∀ b, CompRetIn Q kr (.cons b ρ))
  | _, c, ρ => ∀ x ∈ support (c.eval ρ), Q x

private theorem supp_of_compRetIn {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} {Q : β.denote → Prop} :
    ∀ {Γ : List (Ty Sg)} (c : Comp O I Γ β) (ρ : Env Γ),
      CompRetIn Q c ρ → ∀ x ∈ support (c.eval ρ), Q x
  | _, .ret e, ρ, h => supp_ret e ρ h
  | _, .bind c k, ρ, h => supp_bind c k ρ (fun a => supp_of_compRetIn k (.cons a ρ) (h a))
  | _, .ite b t e, ρ, h =>
      supp_ite b t e ρ (supp_of_compRetIn t ρ h.1) (supp_of_compRetIn e ρ h.2)
  | _, .caseOpt o kn ks, ρ, h =>
      supp_caseOpt o kn ks ρ (supp_of_compRetIn kn ρ h.1)
        (fun a => supp_of_compRetIn ks (.cons a ρ) (h.2 a))
  | _, .caseSum s kl kr, ρ, h =>
      supp_caseSum s kl kr ρ (fun a => supp_of_compRetIn kl (.cons a ρ) (h.1 a))
        (fun b => supp_of_compRetIn kr (.cons b ρ) (h.2 b))
  | _, .sample _ _, _, h | _, .query _ _, _, h | _, .iter _ _ _, _, h
  | _, .findM _ _ _, _, h | _, .anyM _ _ _, _, h | _, .mapM _ _ _, _, h
  | _, .consumeFirstM _ _ _ _, _, h | _, .foldM _ _ _ _, _, h => h

private def CompRetInLast {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} (Q : β.denote → Prop) :
    {Γ : List (Ty Sg)} → Comp O I Γ β → Env Γ → Prop
  | _, .ret e, ρ => Q (e.eval ρ)
  | _, .bind c (.ret e2), ρ => ∀ a ∈ support (c.eval ρ), Q (e2.eval (.cons a ρ))
  | _, .bind _ k, ρ => ∀ a, CompRetInLast Q k (.cons a ρ)
  | _, .ite _ t e, ρ => CompRetInLast Q t ρ ∧ CompRetInLast Q e ρ
  | _, .caseOpt _ kn ks, ρ => CompRetInLast Q kn ρ ∧ ∀ a, CompRetInLast Q ks (.cons a ρ)
  | _, .caseSum _ kl kr, ρ =>
      (∀ a, CompRetInLast Q kl (.cons a ρ)) ∧ (∀ b, CompRetInLast Q kr (.cons b ρ))
  | _, c, ρ => ∀ x ∈ support (c.eval ρ), Q x

private theorem supp_of_compRetInLast {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} {Q : β.denote → Prop} :
    ∀ {Γ : List (Ty Sg)} (c : Comp O I Γ β) (ρ : Env Γ),
      CompRetInLast Q c ρ → ∀ x ∈ support (c.eval ρ), Q x
  | _, .ret e, ρ, h => supp_ret e ρ h
  | _, .bind c (.ret e2), ρ, h => by
      intro x hx
      simp only [Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact h a ha
  | _, .bind c (.bind c2 k2), ρ, h =>
      supp_bind c (.bind c2 k2) ρ (fun a => supp_of_compRetInLast (.bind c2 k2) (.cons a ρ) (h a))
  | _, .bind c (.ite b t e), ρ, h =>
      supp_bind c (.ite b t e) ρ (fun a => supp_of_compRetInLast (.ite b t e) (.cons a ρ) (h a))
  | _, .bind c (.caseOpt o kn ks), ρ, h =>
      supp_bind c (.caseOpt o kn ks) ρ
        (fun a => supp_of_compRetInLast (.caseOpt o kn ks) (.cons a ρ) (h a))
  | _, .bind c (.caseSum s kl kr), ρ, h =>
      supp_bind c (.caseSum s kl kr) ρ
        (fun a => supp_of_compRetInLast (.caseSum s kl kr) (.cons a ρ) (h a))
  | _, .bind c (.sample s e), ρ, h =>
      supp_bind c (.sample s e) ρ (fun a => h a)
  | _, .bind c (.query g e), ρ, h =>
      supp_bind c (.query g e) ρ (fun a => h a)
  | _, .bind c (.iter n e b), ρ, h =>
      supp_bind c (.iter n e b) ρ (fun a => h a)
  | _, .bind c (.findM K l p), ρ, h =>
      supp_bind c (.findM K l p) ρ (fun a => h a)
  | _, .bind c (.anyM K l p), ρ, h =>
      supp_bind c (.anyM K l p) ρ (fun a => h a)
  | _, .bind c (.mapM K l f), ρ, h =>
      supp_bind c (.mapM K l f) ρ (fun a => h a)
  | _, .bind c (.consumeFirstM K l p m), ρ, h =>
      supp_bind c (.consumeFirstM K l p m) ρ (fun a => h a)
  | _, .bind c (.foldM K l z f), ρ, h =>
      supp_bind c (.foldM K l z f) ρ (fun a => h a)
  | _, .ite b t e, ρ, h =>
      supp_ite b t e ρ (supp_of_compRetInLast t ρ h.1) (supp_of_compRetInLast e ρ h.2)
  | _, .caseOpt o kn ks, ρ, h =>
      supp_caseOpt o kn ks ρ (supp_of_compRetInLast kn ρ h.1)
        (fun a => supp_of_compRetInLast ks (.cons a ρ) (h.2 a))
  | _, .caseSum s kl kr, ρ, h =>
      supp_caseSum s kl kr ρ (fun a => supp_of_compRetInLast kl (.cons a ρ) (h.1 a))
        (fun b => supp_of_compRetInLast kr (.cons b ρ) (h.2 b))
  | _, .sample _ _, _, h | _, .query _ _, _, h | _, .iter _ _ _, _, h
  | _, .findM _ _ _, _, h | _, .anyM _ _ _, _, h | _, .mapM _ _ _, _, h
  | _, .consumeFirstM _ _ _ _, _, h | _, .foldM _ _ _ _, _, h => h


private structure BoxP (p : Prop) : Prop where
  val : p

private theorem supp_of_compRetIn_box {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} {Q : β.denote → Prop} {Γ : List (Ty Sg)}
    (c : Comp O I Γ β) (ρ : Env Γ)
    (h : CompRetIn (fun x => BoxP (Q x)) c ρ) :
    ∀ x ∈ support (c.eval ρ), Q x :=
  fun x hx => (supp_of_compRetIn c ρ h x hx).val

private theorem supp_of_compRetInLast_box {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {β : Ty Sg} {Q : β.denote → Prop} {Γ : List (Ty Sg)}
    (c : Comp O I Γ β) (ρ : Env Γ)
    (h : CompRetInLast (fun x => BoxP (Q x)) c ρ) :
    ∀ x ∈ support (c.eval ρ), Q x :=
  fun x hx => (supp_of_compRetInLast c ρ h x hx).val

private theorem mem_letV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {r : τ₂.denote}
    {e : Expr pqxdhOps Γ₀ τ₁}
    {k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (h : r ∈ support (simulateQ φ ((letV e k).eval ρ))) :
    ∃ a : τ₁.denote, a = e.eval ρ ∧ r ∈ support (simulateQ φ ((k .zero).eval (.cons a ρ))) :=
  ⟨e.eval ρ, rfl, by rwa [letV_eval_eq e (e.eval ρ) rfl k] at h⟩

private theorem mem_caseOptV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {r : τ₂.denote}
    {o : Expr pqxdhOps Γ₀ (.opt τ₁)}
    {kn : Comp pqxdhOps I Γ₀ τ₂}
    {ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (h : r ∈ support (simulateQ φ ((caseOptV o kn ks).eval ρ))) :
    r ∈ support (simulateQ φ (kn.eval ρ)) ∨
      ∃ a : τ₁.denote, r ∈ support (simulateQ φ ((ks .zero).eval (.cons a ρ))) := by
  rw [caseOptV_eval_eq] at h
  cases ho : o.eval ρ <;> rw [ho] at h
  · exact Or.inl h
  · exact Or.inr ⟨_, h⟩

private theorem mem_caseOptV_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {r : τ₂.denote}
    {o : Expr pqxdhOps Γ₀ (.opt τ₁)}
    {kn : Comp pqxdhOps I Γ₀ τ₂}
    {ks : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (h : r ∈ support ((caseOptV o kn ks).eval ρ)) :
    r ∈ support (kn.eval ρ) ∨
      ∃ a : τ₁.denote, r ∈ support ((ks .zero).eval (.cons a ρ)) := by
  rw [caseOptV_eval_eq] at h
  cases ho : o.eval ρ <;> rw [ho] at h
  · exact Or.inl h
  · exact Or.inr ⟨_, h⟩

private theorem initPrinLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy .nat)).denote)
    (hPa : AuthParamsBaseInv P inp.1) (hSim : AuthSimBaseInv P inp.2.1) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((a1gInitPrin2LegC F).eval (.cons inp .nil))),
      AuthSimBaseInv P r.2 := by
  intro r hr
  unfold a1gInitPrin2LegC a1gInitPrin2C at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2.1 rfl, letV_eval_eq _ inp.2.2 rfl,
    letV_eval_eq _ inp.2.1.1 rfl, iteC_eval_eq] at hr
  split_ifs at hr
  · dsimp only [Comp.eval] at hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hSim
  · obtain ⟨isT, -, hr⟩ := mem_letV hr
    simp only [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hr
    obtain ⟨s0, _, pk0, hpk0, hr⟩ := hr
    rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hpk0
    subst hpk0
    obtain ⟨ikSk, -, hr⟩ := mem_letV hr
    obtain ⟨ikPk, hikPk, hr⟩ := mem_letV hr
    dsimp only [Comp.eval] at hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    refine ⟨⟨?_, hSim.1.2.1, hSim.1.2.2⟩, hSim.2⟩
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hmem
    · change ∃ sk, ikPk = P.x25519Base sk
      cases isT
      · rw [hikPk]; exact ⟨s0, rfl⟩
      · rw [hikPk]; exact hPa.1
    · exact hSim.1.1 kv hmem

private theorem corruptLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod fgSimTy .nat).denote) (hSim : AuthSimBaseInv P inp.1) :
    ∀ r ∈ support ((fgCorruptLegC F).eval (.cons inp .nil)), AuthSimBaseInv P r.2 := by
  unfold fgCorruptLegC onBaseF corruptB
  intro r hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2 rfl, bindV_eval_eq,
    Comp.eval_liftChal, mem_support_bind_iff] at hr
  obtain ⟨r0, hr0, hr⟩ := hr
  dsimp only [Comp.eval] at hr
  simp only [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  have hr0' := mem_support_embedPrim hr0
  rw [letV_eval_eq _ inp.1.1 rfl] at hr0'
  rcases mem_caseOptV_raw hr0' with hr0' | ⟨_, hr0'⟩
  · dsimp only [Comp.eval] at hr0'
    simp only [support_pure, Set.mem_singleton_iff] at hr0'
    subst hr0'; exact hSim
  · dsimp only [Comp.eval] at hr0'
    simp only [support_pure, Set.mem_singleton_iff] at hr0'
    subst hr0'
    refine ⟨⟨?_, hSim.1.2.1, hSim.1.2.2⟩, hSim.2⟩
    intro kv hkv
    simp only [rs, stUpd, eMap, Expr.mapBounded, stPrin, Expr.eval,
      v_eval_cons, v_zero_eval, List.mem_map] at hkv
    obtain ⟨x, hx, rfl⟩ := hkv
    obtain ⟨sk, hsk⟩ := hSim.1.1 x (List.mem_of_mem_take hx)
    split_ifs <;> exact ⟨sk, hsk⟩

private theorem mem_bindV {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig} {r : τ₂.denote}
    {m : Comp pqxdhOps I Γ₀ τ₁}
    {k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂} {ρ : Env Γ₀}
    (h : r ∈ support (simulateQ φ ((bindV m k).eval ρ))) :
    ∃ a ∈ support (simulateQ φ (m.eval ρ)), r ∈ support (simulateQ φ ((k .zero).eval (.cons a ρ))) := by
  rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at h
  exact h

private theorem fgGenSpk2C_pres (P : Primitives) (F : AuthKindFuels)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) (sigB : (Ty.nat : Ty pqSig).denote)
    (x : (Ty.prod .nat .nat).denote)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))).denote)
    (hPa : AuthParamsBaseInv P pa) (hSim : AuthSimBaseInv P sim)
    {r0 : (Ty.prod authRespTy fgSimTy).denote}
    (hr0' : r0 ∈ support (simulateQ (primElimL gapDhOracleSpec P)
      ((fgGenSpk2C F.K_on
        (Γ₁ := [a1gParams2Ty, Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))])
        (Γ₂ := [fgSimTy, a1gParams2Ty, Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))])
        (Γ₃ := [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))])
        .zero .zero .zero).eval
        (.cons x (.cons sigB (.cons sim (.cons pa (.cons inp .nil)))))))) :
    AuthSimBaseInv P r0.2 := by
  unfold fgGenSpk2C at hr0'
  rw [letV_eval_eq _ sim.1 rfl, iteC_eval_eq] at hr0'
  split_ifs at hr0'
  · dsimp only [Comp.eval] at hr0'
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr0'
    subst hr0'; exact hSim
  · rcases mem_caseOptV hr0' with hr0' | ⟨_, hr0'⟩
    · dsimp only [Comp.eval] at hr0'
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr0'
      subst hr0'; exact hSim
    · obtain ⟨isT, -, hr0'⟩ := mem_letV hr0'
      obtain ⟨skRaw, -, hr0'⟩ := mem_bindV hr0'
      obtain ⟨pkRaw, hpk, hr0'⟩ := mem_bindV hr0'
      rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hpk
      subst hpk
      obtain ⟨spkSk, -, hr0'⟩ := mem_letV hr0'
      obtain ⟨spkPk, hspkPk, hr0'⟩ := mem_letV hr0'
      obtain ⟨_, -, hr0'⟩ := mem_bindV hr0'
      obtain ⟨_, -, hr0'⟩ := mem_bindV hr0'
      obtain ⟨_, -, hr0'⟩ := mem_bindV hr0'
      obtain ⟨_, -, hr0'⟩ := mem_bindV hr0'
      obtain ⟨_, -, hr0'⟩ := mem_bindV hr0'
      obtain ⟨_, -, hr0'⟩ := mem_bindV hr0'
      dsimp only [Comp.eval] at hr0'
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr0'
      subst hr0'
      refine ⟨⟨hSim.1.1, ?_, hSim.1.2.2⟩, hSim.2⟩
      intro kv hkv
      rcases List.mem_cons.mp hkv with rfl | hmem
      · change ∃ sk, spkPk = P.x25519Base sk
        cases isT
        · rw [hspkPk]; exact ⟨skRaw, rfl⟩
        · rw [hspkPk]; exact hPa.2
      · exact hSim.1.2.1 kv hmem

private theorem genSpkLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))).denote)
    (hPa : AuthParamsBaseInv P inp.1) (hSim : AuthSimBaseInv P inp.2.1) :
    ∀ r ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        ((a1gGenSpk2LegC F).eval (.cons inp .nil))),
      AuthSimBaseInv P r.2.1 := by
  intro r hr
  unfold a1gGenSpk2LegC at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2.1 rfl,
    letV_eval_eq _ inp.2.2.1 rfl, letV_eval_eq _ inp.2.2.2 rfl, iteC_eval_eq] at hr
  split_ifs at hr
  · unfold a1gGenSpk2C at hr
    rw [letV_eval_eq _ inp.2.1.1 rfl, iteC_eval_eq] at hr
    split_ifs at hr
    · dsimp only [Comp.eval] at hr
      simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hSim
    · rcases mem_caseOptV hr with hr | ⟨_, hr⟩
      · dsimp only [Comp.eval] at hr
        simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hSim
      · rw [iteC_eval_eq] at hr
        split_ifs at hr
        · dsimp only [Comp.eval] at hr
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hSim
        · obtain ⟨isT, -, hr⟩ := mem_letV hr
          obtain ⟨skRaw, -, hr⟩ := mem_bindV hr
          obtain ⟨pkRaw, hpk, hr⟩ := mem_bindV hr
          rw [queryPrimC_sig_elim, support_pure, Set.mem_singleton_iff] at hpk
          subst hpk
          obtain ⟨spkSk, -, hr⟩ := mem_letV hr
          obtain ⟨spkPk, hspkPk, hr⟩ := mem_letV hr
          obtain ⟨_, -, hr⟩ := mem_bindV hr
          obtain ⟨_, -, hr⟩ := mem_bindV hr
          obtain ⟨_, -, hr⟩ := mem_bindV hr
          obtain ⟨_, -, hr⟩ := mem_bindV hr
          dsimp only [Comp.eval] at hr
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
          subst hr
          refine ⟨⟨hSim.1.1, ?_, hSim.1.2.2⟩, hSim.2⟩
          intro kv hkv
          rcases List.mem_cons.mp hkv with rfl | hmem
          · change ∃ sk, spkPk = P.x25519Base sk
            cases isT
            · rw [hspkPk]; exact ⟨skRaw, rfl⟩
            · rw [hspkPk]; exact hPa.2
          · exact hSim.1.2.1 kv hmem
  · rw [bindV_eval_eq, simulateQ_bind, liftGdhComp_eval, liftGdhToSign_elim,
      mem_support_bind_iff] at hr
    obtain ⟨r0, hr0, hr⟩ := hr
    have hr0' := mem_support_liftGdhToSign hr0
    dsimp only [Comp.eval] at hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact fgGenSpk2C_pres P F inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 inp hPa hSim hr0'

private theorem genOpkLeg_pres (P : Primitives) (F : AuthKindFuels)
    (inp : (Ty.prod fgSimTy (.prod .nat (.prod .nat .nat))).denote)
    (hSim : AuthSimBaseInv P inp.1) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((fgGenOpkLegC F).eval (.cons inp .nil))),
      AuthSimBaseInv P r.2 := by
  intro r hr
  unfold fgGenOpkLegC onBaseF genOpkB at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2 rfl, bindV_eval_eq,
    simulateQ_bind, Comp.eval_liftChal, embedPrim_elim, mem_support_bind_iff] at hr
  obtain ⟨r0, hr0, hr⟩ := hr
  have hr0' := mem_support_embedPrim hr0
  dsimp only [Comp.eval] at hr
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
  subst hr
  rw [letV_eval_eq _ inp.1.1 rfl, iteC_eval_eq] at hr0'
  split_ifs at hr0'
  · dsimp only [Comp.eval] at hr0'
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr0'
    subst hr0'; exact hSim
  · simp only [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hr0'
    obtain ⟨sk, _, pk, hpk, hr0'⟩ := hr0'
    rw [queryPrim_primElim0, support_pure, Set.mem_singleton_iff] at hpk
    subst hpk
    dsimp only [Comp.eval] at hr0'
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr0'
    subst hr0'
    refine ⟨⟨hSim.1.1, hSim.1.2.1, ?_⟩, hSim.2⟩
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hmem
    · exact ⟨sk, rfl⟩
    · exact hSim.1.2.2 kv hmem

private theorem registerLeg_pres (P : Primitives)
    (inp : (Ty.prod fgSimTy (B 32)).denote) (hSim : AuthSimBaseInv P inp.1) :
    ∀ r ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        (fgRegisterLegC.eval (.cons inp .nil))),
      AuthSimBaseInv P r.2 := by
  intro r hr
  unfold fgRegisterLegC fgRegisterC at hr
  rw [letV_eval_eq _ inp.1 rfl, letV_eval_eq _ inp.2 rfl, iteC_eval_eq] at hr
  split_ifs at hr
  · dsimp only [Comp.eval] at hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact hSim
  · simp only [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hr
    obtain ⟨pk, hpk, w, hw, hr⟩ := hr
    rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hpk
    rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hw
    dsimp only [Comp.eval] at hr
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simp only [AuthSimBaseInv, AuthBaseStInv, Expr.eval, v_eval_cons, v_zero_eval]
    refine ⟨hSim.1, ?_⟩
    intro wp hwp
    rcases List.mem_cons.mp hwp with rfl | hmem
    · simp only [v_zero_eval] at hpk hw ⊢
      rw [hw, hpk]
      exact ⟨inp.2, rfl⟩
    · exact hSim.2 wp hmem

private theorem sendShadow_pres (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))).denote)
    (hSim : AuthSimBaseInv P inp.2.1) :
    ∀ r ∈ support ((fgSend2ShadowC S F opk).eval (.cons inp .nil)), AuthSimBaseInv P r.2.1 := by
  unfold fgSend2ShadowC
  refine supp_letV _ _ _ fun pa _ => ?_
  refine supp_letV _ _ _ fun sim hsim => ?_
  have hsimEq : sim = inp.2.1 := hsim
  subst hsimEq
  refine supp_letV _ _ _ fun saux _ => ?_
  refine supp_letV _ _ _ fun x _ => ?_
  refine supp_iteC _ _ _ _ (supp_ret _ _ hSim) ?_
  refine supp_letV _ _ _ fun st hst => ?_
  have hstEq : st = inp.2.1.1 := hst
  subst hstEq
  apply supp_of_compRetIn_box
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetIn]
  repeat' first
    | apply And.intro
    | intro _
  all_goals (
    refine ⟨?_⟩
    simpa only [AuthSimBaseInv, AuthBaseStInv, fsUpd, stUpd, fsBase, stPrin, stSpks, stOpks,
      fsPows, Expr.eval, v_eval_cons, v_zero_eval] using hSim)

private theorem recvShadow_pres (P : Primitives) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (inp : (Ty.prod fgSimTy (.prod sessAuxLegTy recvQTy)).denote)
    (hSim : AuthSimBaseInv P inp.1) :
    ∀ r ∈ support ((fgRecvShadowB S F opk).eval (.cons inp .nil)), AuthSimBaseInv P r.2.1 := by
  unfold fgRecvShadowB
  refine supp_letV _ _ _ fun sim hsim => ?_
  have hsimEq : sim = inp.1 := hsim
  subst hsimEq
  refine supp_letV _ _ _ fun saux _ => ?_
  refine supp_letV _ _ _ fun x _ => ?_
  refine supp_iteC _ _ _ _ (supp_ret _ _ hSim) ?_
  refine supp_letV _ _ _ fun sim' hsim' => ?_
  have hSim' : AuthSimBaseInv P sim' := by
    have h1 : sim'.1 = inp.1.1 := by rw [hsim']; rfl
    have h2 : sim'.2.2.2.2.2.2 = inp.1.2.2.2.2.2.2 := by rw [hsim']; rfl
    exact ⟨h1 ▸ hSim.1, h2 ▸ hSim.2⟩
  clear hsim'
  unfold fgRecvShadowC
  refine supp_letV _ _ _ fun st hst => ?_
  have hstEq : st = sim'.1 := hst
  subst hstEq
  apply supp_of_compRetInLast_box
  dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetInLast]
  repeat' first
    | refine ⟨⟨by simpa only [AuthSimBaseInv, AuthBaseStInv, fsUpd, fsBase, fsPows, Expr.eval, v_eval_cons, v_zero_eval] using hSim'⟩, ?_⟩
    | intro _
  rename_i st' hst'
  refine ⟨?_⟩
  simp only [Comp.eval, support_pure, Set.mem_singleton_iff] at hst'
  cases opk <;> subst hst'
  · simpa only [Bool.false_eq_true, ↓reduceIte, AuthSimBaseInv, AuthBaseStInv, stUpd,
      Expr.eval, v_eval_cons, v_zero_eval] using hSim'
  · simp only [↓reduceIte, AuthSimBaseInv, AuthBaseStInv, stUpd, eMap, Expr.mapBounded,
      Expr.eval, v_eval_cons, v_zero_eval]
    refine ⟨⟨hSim'.1.1, hSim'.1.2.1, ?_⟩, hSim'.2⟩
    intro kv hkv
    rw [List.mem_map] at hkv
    obtain ⟨x, hx, rfl⟩ := hkv
    obtain ⟨sk, hsk⟩ := hSim'.1.2.2 x (List.mem_of_mem_take hx)
    split_ifs <;> exact ⟨sk, hsk⟩

private theorem roArm_pres (P : Primitives) (F : AuthKindFuels) {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (sigBE : Expr pqAtomicOps Γ .nat)
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (secE : Expr pqAtomicOps Γ (PB 192))
    (ρ : Env Γ) (hSim : AuthSimBaseInv P (projVal fgSimTy (simE.eval ρ))) :
    ∀ r ∈ support ((fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ),
      AuthSimBaseInv P (projVal fgSimTy r.2.1.1) := by
  unfold fgCoreArm_roQuery
  apply supp_let
  apply supp_of_compRetIn_box
  dsimp only [CompRetIn]
  repeat' first
    | apply And.intro
    | intro _
  all_goals (
    refine ⟨?_⟩
    simp only [simPrependRawAndLogE, simPrependLogE, simPrependFgAndLogE,
      Expr.eval, Expr.v0, Expr.v1, Expr.v3, Expr.v4, Expr.v5, Env.get,
      liftExpr2_eval, projVal_embedVal]
    exact hSim)

abbrev AuthSpecC := _root_.SignalPqxdh.Costed.sigAndDdhOracle.spec

private theorem mem_sim_liftCs1C {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqSigAndDdhIface [a] out}
    {argE : Expr pqAtomicOps Γ (embedTy a)} {ρ : Env Γ} {w : (embedTy out).denote}
    (hw : w ∈ support (simulateQ (primElimL AuthSpecC P) ((liftCs1 c argE).eval ρ))) :
    ∃ rL ∈ support (simulateQ (primElimL sigAndDdhSpec P)
        (c.eval (.cons (projVal a (argE.eval ρ)) .nil))),
      embedVal out rL = w := by
  have hw' : w ∈ support (simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c argE).eval ρ)) := hw
  rw [liftCs1_eval, simulateQ_map, mem_support_map_iff'] at hw'
  exact hw'

private theorem mem_sim_liftGdh1C {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c : Comp pqxdhOps pqGapDhIface [a] out}
    {argE : Expr pqAtomicOps Γ (embedTy a)} {ρ : Env Γ} {w : (embedTy out).denote}
    (hw : w ∈ support (simulateQ (primElimL AuthSpecC P) ((liftGdh1 c argE).eval ρ))) :
    ∃ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        (c.eval (.cons (projVal a (argE.eval ρ)) .nil))),
      embedVal out rL = w := by
  have hw' : w ∈ support (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c argE).eval ρ)) := hw
  rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim, mem_support_map_iff'] at hw'
  obtain ⟨rL, hrL, hEq⟩ := hw'
  exact ⟨rL, mem_support_liftGdhToSign hrL, hEq⟩

private theorem eq_sim_liftCs1C {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c₁ c₂ : Comp pqxdhOps pqSigAndDdhIface [a] out}
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (h : simulateQ (primElimL sigAndDdhSpec P)
        (c₁.eval (.cons (projVal a (argE.eval ρ)) .nil)) =
      simulateQ (primElimL sigAndDdhSpec P)
        (c₂.eval (.cons (projVal a (argE.eval ρ)) .nil))) :
    simulateQ (primElimL AuthSpecC P) ((liftCs1 c₁ argE).eval ρ) =
      simulateQ (primElimL AuthSpecC P) ((liftCs1 c₂ argE).eval ρ) := by
  change simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c₁ argE).eval ρ) =
    simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 c₂ argE).eval ρ)
  rw [liftCs1_eval, liftCs1_eval, simulateQ_map, simulateQ_map, h]

theorem rel_sim_liftGdh1C {P : Primitives} {a out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    {c₁ c₂ : Comp pqxdhOps pqGapDhIface [a] out}
    (argE : Expr pqAtomicOps Γ (embedTy a)) (ρ : Env Γ)
    (h : AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P)
        (c₁.eval (.cons (projVal a (argE.eval ρ)) .nil)))
      (simulateQ (primElimL gapDhOracleSpec P)
        (c₂.eval (.cons (projVal a (argE.eval ρ)) .nil)))) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((liftGdh1 c₁ argE).eval ρ))
      (simulateQ (primElimL AuthSpecC P) ((liftGdh1 c₂ argE).eval ρ)) := by
  change AuthCoinDropRel
    (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c₁ argE).eval ρ))
    (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c₂ argE).eval ρ))
  rw [liftGdh1_eval, liftGdh1_eval, simulateQ_map, simulateQ_map,
    liftGdhToSign_elim, liftGdhToSign_elim]
  exact (liftGdhToSign_coinDropRel h).map _

theorem mem_mapCompC {a out : Ty pqSig}
    (c : Comp pqxdhOps pqSigAndDdhIface [a] out)
    {x : (embedTy a).denote} {w : (embedTy out).denote}
    (hw : w ∈ support ((mapComp tlAuthSigDdh c).eval (.cons x .nil))) :
    ∃ rL ∈ support (c.eval (.cons (projVal a x) .nil)), embedVal out rL = w := by
  have hw' : w ∈ support (embedVal out <$> c.eval (.cons (projVal a x) .nil)) := by
    have hEq := mapComp_eval tlAuthSigDdh c
      (comp_queries_zero_of_zero (fun _ => rfl) c) (.cons (projVal a x) .nil)
    have hEnv : embedEnv (.cons (projVal a x) .nil) = (.cons x .nil : Env [embedTy a]) := by
      dsimp only [embedEnv]; rw [embedVal_projVal]
    rw [hEnv] at hEq
    exact hEq ▸ hw
  rwa [mem_support_map_iff'] at hw'


open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs
  (aop avlSearchB192C avlSearchPair32C avlInsertAtPathC)

/-! ### Full shadow invariants and `fsRootL` 32-byte scrubbing homomorphism -/

@[expose] def posIs32 : fgPosTy.denote → Bool
  | Sum.inl (z, _) => decide (z.length = 32)
  | Sum.inr _ => true

@[expose] def scrubRootEntry (e : rootEntryTy.denote) : rootEntryTy.denote :=
  if decide (e.1.length = 32) && posIs32 e.2.1 then e
  else ([], (Sum.inl ([], false), e.2.2))

@[expose] def scrubSim (sim : fgSimTy.denote) : fgSimTy.denote :=
  (sim.1, (sim.2.1, (sim.2.2.1.map scrubRootEntry, sim.2.2.2)))

@[expose] def scrubSimAtom (simA : (embedTy fgSimTy).denote) : (embedTy fgSimTy).denote :=
  embedVal fgSimTy (scrubSim (projVal fgSimTy simA))

def scrubCoreOut (r : fgCoreOutTy.denote) : fgCoreOutTy.denote :=
  (r.1, ((scrubSimAtom r.2.1.1, r.2.1.2), r.2.2))

@[expose] def scrubA1gSt (s : a1g2ShadowStTy.denote) : a1g2ShadowStTy.denote :=
  (((s.1.1.1, scrubSimAtom s.1.1.2), s.1.2), s.2)

def scrubA1sSt (s : a1s2ShadowStTy.denote) : a1s2ShadowStTy.denote :=
  ((((s.1.1.1.1, scrubSimAtom s.1.1.1.2), s.1.1.2), s.1.2), s.2)

@[expose] def AuthSimFullInv (P : Primitives) (sim : fgSimTy.denote) : Prop :=
  AuthSimBaseInv P sim ∧
  (∀ e ∈ sim.2.1, e.2.2.2.2.2.1.length = 32) ∧
  (∀ e ∈ sim.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)

@[expose] def AuxRootSess32Inv (aux : fgAuthShadowAuxTy.denote) : Prop :=
  ∀ se ∈ projVal (.list seqRootEntryTy) aux.2.2.2.1,
    se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true

@[expose] def A1gFullShadowInv (P : Primitives) (s : a1g2ShadowStTy.denote) : Prop :=
  AuthParamsBaseInv P (projVal a1gParams2Ty s.1.1.1) ∧
  AuthSimFullInv P (projVal fgSimTy s.1.1.2) ∧
  AuxRootSess32Inv s.2

@[expose] def A1sFullShadowInv (P : Primitives) (s : a1s2ShadowStTy.denote) : Prop :=
  (∃ sk, s.1.2.2.1 = P.x25519Base sk) ∧
  AuthSimFullInv P (projVal fgSimTy s.1.1.1.2) ∧
  AuxRootSess32Inv s.2

private theorem list_take_map {α β : Type} (f : α → β) :
    ∀ (n : ℕ) (l : List α), (l.map f).take n = (l.take n).map f
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: xs => congrArg (f x :: ·) (list_take_map f n xs)

private theorem bind_congr_eq {ι : Type} {S : OracleSpec ι} {α β : Type}
    {c₁ c₂ : OracleComp S α} {k₁ k₂ : α → OracleComp S β}
    (hc : c₁ = c₂) (hk : ∀ a, k₁ a = k₂ a) :
    (c₁ >>= k₁) = (c₂ >>= k₂) :=
  hc ▸ congrArg (c₂ >>= ·) (funext hk)

private theorem map_bind_congr_raw {ι : Type} {S : OracleSpec ι} {α β γ : Type} (f : β → γ)
    {c₁ c₂ : OracleComp S α} {k₁ : α → OracleComp S γ} {k₂ : α → OracleComp S β}
    (hc : c₁ = c₂) (hk : ∀ a, k₁ a = f <$> k₂ a) :
    (c₁ >>= k₁) = f <$> (c₂ >>= k₂) := by
  subst hc
  rw [map_eq_bind_pure_comp, bind_assoc]
  exact congrArg (c₁ >>= ·) (funext fun a => by rw [hk a, map_eq_bind_pure_comp])

private theorem liftGdhToSign_map {α β : Type} (f : α → β)
    (m : OracleComp (PrimBaseSpec + gapDhOracleSpec) α) :
    liftGdhToSign (f <$> m) = f <$> liftGdhToSign m := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp, liftGdhToSign_bind]
  rfl

private theorem letV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (e : Expr pqxdhOps Γ₀ τ₁)
    (k : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₂) (ρ : Env Γ₀) :
    (letV e k).eval ρ = (k .zero).eval (.cons (e.eval ρ) ρ) := by
  dsimp only [letV, Comp.letC, Comp.eval]
  exact pure_bind _ _

private theorem liftCs0_eval {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqSigAndDdhIface [] out) (ρ : Env Γ) :
    (AuthGapDhK.liftCs0 c).eval ρ = embedVal out <$> c.eval .nil :=
  (compRename_eval (mapComp tlAuthSigDdh c) AuthGapDhK.wk0 (embedEnv .nil) ρ
    (fun {_} vr => nomatch vr)).trans
    (mapComp_eval tlAuthSigDdh c (comp_queries_zero_of_zero (fun _ => rfl) c) .nil)

private theorem liftGdh0_eval {out : Ty pqSig} {Γ : List (Ty pqAtomicSig)}
    (c : Comp pqxdhOps pqGapDhIface [] out) (ρ : Env Γ) :
    (liftGdh0 c).eval ρ = embedVal out <$> liftGdhToSign (c.eval .nil) := by
  simp only [liftGdh0, liftCs0_eval, liftGdhComp_eval]
  rfl

private theorem comp_bind_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (c : Comp O I Γ α) (k : Comp O I (α :: Γ) β) (ρ : Env Γ) :
    (Comp.bind c k).eval ρ = (c.eval ρ >>= fun a => k.eval (.cons a ρ)) := rfl

private theorem comp_ite_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α : Ty Sg}
    (b : Expr O Γ .bool) (t e : Comp O I Γ α) (ρ : Env Γ) :
    (Comp.ite b t e).eval ρ = if b.eval ρ then t.eval ρ else e.eval ρ := rfl

private theorem comp_caseOpt_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α β : Ty Sg}
    (o : Expr O Γ (.opt α)) (kn : Comp O I Γ β) (ks : Comp O I (α :: Γ) β) (ρ : Env Γ) :
    (Comp.caseOpt o kn ks).eval ρ =
      match o.eval ρ with
      | none => kn.eval ρ
      | some a => ks.eval (.cons a ρ) := by
  dsimp only [Comp.eval]
  cases o.eval ρ <;> rfl

private theorem comp_ret_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {α : Ty Sg}
    (e : Expr O Γ α) (ρ : Env Γ) :
    (Comp.ret (I := I) e).eval ρ = pure (e.eval ρ) := rfl

private theorem caseSumV_eval_eq {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₀ : List (Ty pqSig)} {τ₁ τ₂ τ₃ : Ty pqSig}
    (s : Expr pqxdhOps Γ₀ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ₀) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₀) τ₃)
    (kr : Var (τ₂ :: Γ₀) τ₂ → Comp pqxdhOps I (τ₂ :: Γ₀) τ₃) (ρ : Env Γ₀) :
    (_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV s kl kr).eval ρ =
      match s.eval ρ with
      | Sum.inl a => (kl .zero).eval (.cons a ρ)
      | Sum.inr b => (kr .zero).eval (.cons b ρ) := by
  dsimp only [_root_.SignalPqxdh.Security.ReductionDsl.AuthHs.caseSumV, Comp.caseSumC, Comp.eval]
  cases s.eval ρ <;> rfl

private theorem isCanonical_false_of_len_ne_32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {dh : Bytes} (hne : dh.length ≠ 32) :
    P.isCanonical dh = false := by
  rw [hP.isCanonical_eq_isCanonicalRef]
  unfold _root_.SignalPqxdh.isCanonicalRef
  simp [hne]

theorem isCanonical_len_32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {dh : Bytes} (hc : P.isCanonical dh = true) :
    dh.length = 32 := by
  by_contra hne
  rw [isCanonical_false_of_len_ne_32 hP hne] at hc
  cases hc

theorem scrubRootEntry_of_32 {e : rootEntryTy.denote}
    (hrk : e.1.length = 32) (hp : posIs32 e.2.1 = true) :
    scrubRootEntry e = e := by
  simp [scrubRootEntry, hrk, hp]

theorem scrubRootEntry_snd_snd (e : rootEntryTy.denote) :
    (scrubRootEntry e).2.2 = e.2.2 := by
  unfold scrubRootEntry
  split_ifs <;> rfl

theorem projVal_scrubSimAtom (simA : (embedTy fgSimTy).denote) :
    projVal fgSimTy (scrubSimAtom simA) = scrubSim (projVal fgSimTy simA) :=
  projVal_embedVal fgSimTy _

theorem scrubSimAtom_embedVal (sim : fgSimTy.denote) :
    scrubSimAtom (embedVal fgSimTy sim) = embedVal fgSimTy (scrubSim sim) := by
  unfold scrubSimAtom
  rw [projVal_embedVal]

theorem scrubSim_fst (s : fgSimTy.denote) : (scrubSim s).1 = s.1 := rfl
theorem scrubSim_snd_fst (s : fgSimTy.denote) : (scrubSim s).2.1 = s.2.1 := rfl
theorem scrubSim_snd_snd_fst (s : fgSimTy.denote) :
    (scrubSim s).2.2.1 = s.2.2.1.map scrubRootEntry := rfl
theorem scrubSim_snd_snd_snd (s : fgSimTy.denote) : (scrubSim s).2.2.2 = s.2.2.2 := rfl
theorem scrubSim_mk (s : fgSimTy.denote) :
    scrubSim s = (s.1, (s.2.1, (s.2.2.1.map scrubRootEntry, s.2.2.2))) := rfl
theorem scrubSim_emptySimE (secb : Bool) :
    scrubSim ((emptySimE (.litBool secb)).eval (.nil : Env [])) =
      (emptySimE (.litBool secb)).eval (.nil : Env []) := rfl
theorem authSimBaseInv_scrubSim {P : Primitives} {sim : fgSimTy.denote}
    (h : AuthSimBaseInv P sim) : AuthSimBaseInv P (scrubSim sim) := h

attribute [local irreducible] scrubSimAtom scrubSim

section CeScrubAuto

private theorem ckx_step_wk {Γ Δ : List (Ty pqSig)} {σ τ : Ty pqSig} [h : Ext Γ Δ] (x : Var Γ τ) :
    (Ext.step (σ := σ) (Γ := Γ) (Δ := Δ)).wk x = .succ (h.wk x) := rfl

private theorem ckx_get_succ {Sg : Sig} {Γ : List (Ty Sg)} {σ τ : Ty Sg} (x : Var Γ τ) (a : σ.denote)
    (env : Env Γ) : Env.get (.cons a env) (.succ x) = Env.get env x := by simp [Env.get]

private theorem ckx_refl_wk {Γ : List (Ty pqSig)} {τ : Ty pqSig} (x : Var Γ τ) :
    (Ext.refl (Γ := Γ)).wk x = x := rfl

private theorem ckx_get_zero {Sg : Sig} {Γ : List (Ty Sg)} {σ : Ty Sg} (a : σ.denote) (env : Env Γ) :
    Env.get (.cons a env) .zero = a := by simp [Env.get]

private theorem map_letV_congr_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ τ₃ : Ty pqSig} (f : τ₂.denote → τ₃.denote)
    {e₁ : Expr pqxdhOps Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₃} {ρ₁ : Env Γ₁}
    {e₂ : Expr pqxdhOps Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ a, (k₁ .zero).eval (.cons a ρ₁) = f <$> (k₂ .zero).eval (.cons a ρ₂)) :
    (letV e₁ k₁).eval ρ₁ = f <$> (letV e₂ k₂).eval ρ₂ := by
  rw [letV_eval, letV_eval, he]
  exact hk (e₂.eval ρ₂)

private theorem map_iteC_congr_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₂ τ₃ : Ty pqSig} (f : τ₂.denote → τ₃.denote)
    {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁ e₁ : Comp pqxdhOps I Γ₁ τ₃} {ρ₁ : Env Γ₁}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂ e₂ : Comp pqxdhOps I Γ₂ τ₂} {ρ₂ : Env Γ₂}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (ht : b₂.eval ρ₂ = true → t₁.eval ρ₁ = f <$> t₂.eval ρ₂)
    (he : b₂.eval ρ₂ = false → e₁.eval ρ₁ = f <$> e₂.eval ρ₂) :
    (Comp.iteC b₁ t₁ e₁).eval ρ₁ = f <$> (Comp.iteC b₂ t₂ e₂).eval ρ₂ := by
  rw [iteC_eval_eq, iteC_eval_eq, hb]
  cases h : b₂.eval ρ₂
  · exact he h
  · exact ht h

private theorem map_caseOptV_congr_raw {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ τ₃ : Ty pqSig} (f : τ₂.denote → τ₃.denote)
    {o₁ : Expr pqxdhOps Γ₁ (.opt τ₁)} {n₁ : Comp pqxdhOps I Γ₁ τ₃}
    {s₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₃} {ρ₁ : Env Γ₁}
    {o₂ : Expr pqxdhOps Γ₂ (.opt τ₁)} {n₂ : Comp pqxdhOps I Γ₂ τ₂}
    {s₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (ho : o₁.eval ρ₁ = o₂.eval ρ₂)
    (hn : n₁.eval ρ₁ = f <$> n₂.eval ρ₂)
    (hs : ∀ a, (s₁ .zero).eval (.cons a ρ₁) = f <$> (s₂ .zero).eval (.cons a ρ₂)) :
    (caseOptV o₁ n₁ s₁).eval ρ₁ = f <$> (caseOptV o₂ n₂ s₂).eval ρ₂ := by
  rw [caseOptV_eval_eq, caseOptV_eval_eq, ho]
  cases o₂.eval ρ₂ with
  | none => exact hn
  | some a => exact hs a

section CtxCongr
variable {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}
variable {Γ' Γ : List (Ty Sg)} {ρ' : Env Γ'} {ρ : Env Γ}

private theorem ce_ret {t : Ty Sg} {e' : Expr O Γ' t} {e : Expr O Γ t}
    (h : e'.eval ρ' = e.eval ρ) :
    (Comp.ret e' : Comp O I Γ' t).eval ρ' =
      (Comp.ret e : Comp O I Γ t).eval ρ := by
  simp only [Comp.eval, h]

private theorem ce_bind {a t : Ty Sg} {c' : Comp O I Γ' a}
    {c : Comp O I Γ a} {k' : Comp O I (a :: Γ') t}
    {k : Comp O I (a :: Γ) t} (h : c'.eval ρ' = c.eval ρ)
    (hk : ∀ x, k'.eval (.cons x ρ') = k.eval (.cons x ρ)) :
    (Comp.bind c' k').eval ρ' = (Comp.bind c k).eval ρ := by
  simp only [Comp.eval, h]
  exact bind_congr_eq rfl hk

private theorem ce_ite {t : Ty Sg} {b' : Expr O Γ' .bool} {b : Expr O Γ .bool}
    {c' d' : Comp O I Γ' t} {c d : Comp O I Γ t}
    (hb : b'.eval ρ' = b.eval ρ) (hc : c'.eval ρ' = c.eval ρ) (hd : d'.eval ρ' = d.eval ρ) :
    (Comp.ite b' c' d').eval ρ' = (Comp.ite b c d).eval ρ := by
  simp only [Comp.eval, hb, hc, hd]

private theorem ce_caseOpt {a t : Ty Sg} {e' : Expr O Γ' (.opt a)} {e : Expr O Γ (.opt a)}
    {n' : Comp O I Γ' t} {n : Comp O I Γ t}
    {s' : Comp O I (a :: Γ') t} {s : Comp O I (a :: Γ) t}
    (he : e'.eval ρ' = e.eval ρ) (hn : n'.eval ρ' = n.eval ρ)
    (hs : ∀ x, s'.eval (.cons x ρ') = s.eval (.cons x ρ)) :
    (Comp.caseOpt e' n' s').eval ρ' = (Comp.caseOpt e n s).eval ρ := by
  simp only [Comp.eval, he]
  cases e.eval ρ with
  | none => exact hn
  | some x => exact hs x

private theorem ce_caseSum {a b t : Ty Sg} {e' : Expr O Γ' (.sum a b)}
    {e : Expr O Γ (.sum a b)}
    {l' : Comp O I (a :: Γ') t} {l : Comp O I (a :: Γ) t}
    {r' : Comp O I (b :: Γ') t} {r : Comp O I (b :: Γ) t}
    (he : e'.eval ρ' = e.eval ρ) (hl : ∀ x, l'.eval (.cons x ρ') = l.eval (.cons x ρ))
    (hr : ∀ y, r'.eval (.cons y ρ') = r.eval (.cons y ρ)) :
    (Comp.caseSum e' l' r').eval ρ' = (Comp.caseSum e l r).eval ρ := by
  simp only [Comp.eval, he]
  cases e.eval ρ with
  | inl x => exact hl x
  | inr y => exact hr y

private theorem ce_findM {t : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)}
    {l : Expr O Γ (.list t)} {p' : Comp O I (t :: Γ') .bool}
    {p : Comp O I (t :: Γ) .bool} (hl : l'.eval ρ' = l.eval ρ)
    (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Comp.findM K l' p').eval ρ' = (Comp.findM K l p).eval ρ := by
  simp only [Comp.eval, hl, hp]

private theorem ce_anyM {t : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)}
    {l : Expr O Γ (.list t)} {p' : Comp O I (t :: Γ') .bool}
    {p : Comp O I (t :: Γ) .bool} (hl : l'.eval ρ' = l.eval ρ)
    (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Comp.anyM K l' p').eval ρ' = (Comp.anyM K l p).eval ρ := by
  simp only [Comp.eval, hl, hp]

private theorem ce_mapM {t u : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)}
    {l : Expr O Γ (.list t)} {f' : Comp O I (t :: Γ') u}
    {f : Comp O I (t :: Γ) u} (hl : l'.eval ρ' = l.eval ρ)
    (hf : ∀ x, f'.eval (.cons x ρ') = f.eval (.cons x ρ)) :
    (Comp.mapM K l' f').eval ρ' = (Comp.mapM K l f).eval ρ := by
  simp only [Comp.eval, hl, hf]

private theorem ce_iter {t : Ty Sg} {n : ℕ} {e' : Expr O Γ' t} {e : Expr O Γ t}
    {b' : Comp O I (t :: Γ') t} {b : Comp O I (t :: Γ) t}
    (he : e'.eval ρ' = e.eval ρ) (hb : ∀ x, b'.eval (.cons x ρ') = b.eval (.cons x ρ)) :
    (Comp.iter n e' b').eval ρ' = (Comp.iter n e b).eval ρ := by
  simp only [Comp.eval, he, hb]

private theorem ce_consumeFirstM {t : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)}
    {l : Expr O Γ (.list t)} {p' : Comp O I (t :: Γ') .bool}
    {p : Comp O I (t :: Γ) .bool} {m' : Expr O (t :: Γ') t}
    {m : Expr O (t :: Γ) t} (hl : l'.eval ρ' = l.eval ρ)
    (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ))
    (hm : ∀ x, m'.eval (.cons x ρ') = m.eval (.cons x ρ)) :
    (Comp.consumeFirstM K l' p' m').eval ρ' = (Comp.consumeFirstM K l p m).eval ρ := by
  simp only [Comp.eval, hl, hp, hm]

private theorem ce_foldM {t u : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)}
    {l : Expr O Γ (.list t)} {z' : Expr O Γ' u} {z : Expr O Γ u}
    {f' : Comp O I (t :: u :: Γ') u} {f : Comp O I (t :: u :: Γ) u}
    (hl : l'.eval ρ' = l.eval ρ) (hz : z'.eval ρ' = z.eval ρ)
    (hf : ∀ x a, f'.eval (.cons x (.cons a ρ')) = f.eval (.cons x (.cons a ρ))) :
    (Comp.foldM K l' z' f').eval ρ' = (Comp.foldM K l z f).eval ρ := by
  simp only [Comp.eval, hl, hz, hf]

private theorem ce_query (g : I.Tag) {e' : Expr O Γ' (I.dom g)}
    {e : Expr O Γ (I.dom g)} (h : e'.eval ρ' = e.eval ρ) :
    (Comp.query g e' : Comp O I Γ' _).eval ρ' =
      (Comp.query g e : Comp O I Γ _).eval ρ := by
  simp only [Comp.eval]
  rw [h]

private theorem ce_sample (s : I.smp.Samp) {e' : Expr O Γ' (I.smp.sDom s)}
    {e : Expr O Γ (I.smp.sDom s)} (h : e'.eval ρ' = e.eval ρ) :
    (Comp.sample s e' : Comp O I Γ' _).eval ρ' =
      (Comp.sample s e : Comp O I Γ _).eval ρ := by
  simp only [Comp.eval, h]

private theorem ee_pair {t u : Ty Sg} {a' : Expr O Γ' t} {a : Expr O Γ t}
    {b' : Expr O Γ' u} {b : Expr O Γ u}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.pair a' b').eval ρ' = (Expr.pair a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_fst {t u : Ty Sg} {a' : Expr O Γ' (.prod t u)} {a : Expr O Γ (.prod t u)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.fst a').eval ρ' = (Expr.fst a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_snd {t u : Ty Sg} {a' : Expr O Γ' (.prod t u)} {a : Expr O Γ (.prod t u)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.snd a').eval ρ' = (Expr.snd a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_inl {t u : Ty Sg} {a' : Expr O Γ' t} {a : Expr O Γ t}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.inl (u := u) a').eval ρ' = (Expr.inl (u := u) a).eval ρ := by
  simp only [Expr.eval, ha]
private theorem ee_inr {t u : Ty Sg} {a' : Expr O Γ' u} {a : Expr O Γ u}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.inr (t := t) a').eval ρ' = (Expr.inr (t := t) a).eval ρ := by
  simp only [Expr.eval, ha]
private theorem ee_some {t : Ty Sg} {a' : Expr O Γ' t} {a : Expr O Γ t}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.some a').eval ρ' = (Expr.some a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_not {a' : Expr O Γ' .bool} {a : Expr O Γ .bool}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.not a').eval ρ' = (Expr.not a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_len {t : Ty Sg} {a' : Expr O Γ' (.list t)} {a : Expr O Γ (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.len a').eval ρ' = (Expr.len a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_tconst {t : Ty Sg} {a' : Expr O Γ' t} {a : Expr O Γ t}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.tconst a').eval ρ' = (Expr.tconst a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_mulK {k : ℕ} {a' : Expr O Γ' .nat} {a : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.mulK k a').eval ρ' = (Expr.mulK k a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_divK {k : ℕ} {a' : Expr O Γ' .nat} {a : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.divK k a').eval ρ' = (Expr.divK k a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_modK {k : ℕ} {a' : Expr O Γ' .nat} {a : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.modK k a').eval ρ' = (Expr.modK k a).eval ρ := by simp only [Expr.eval, ha]
private theorem ee_and {a' b' : Expr O Γ' .bool} {a b : Expr O Γ .bool}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.and a' b').eval ρ' = (Expr.and a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_add {a' b' : Expr O Γ' .nat} {a b : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.add a' b').eval ρ' = (Expr.add a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_sub {a' b' : Expr O Γ' .nat} {a b : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.sub a' b').eval ρ' = (Expr.sub a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_lt {a' b' : Expr O Γ' .nat} {a b : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.lt a' b').eval ρ' = (Expr.lt a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_eqN {a' b' : Expr O Γ' .nat} {a b : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.eqN a' b').eval ρ' = (Expr.eqN a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_cons {t : Ty Sg} {a' : Expr O Γ' t} {a : Expr O Γ t}
    {b' : Expr O Γ' (.list t)} {b : Expr O Γ (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.cons a' b').eval ρ' = (Expr.cons a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_take {t : Ty Sg} {a' : Expr O Γ' .nat} {a : Expr O Γ .nat}
    {b' : Expr O Γ' (.list t)} {b : Expr O Γ (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.take a' b').eval ρ' = (Expr.take a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_appendL {t : Ty Sg} {K : ℕ} {a' b' : Expr O Γ' (.list t)} {a b : Expr O Γ (.list t)}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.appendL K a' b').eval ρ' = (Expr.appendL K a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_tget {t : Ty Sg} {a' : Expr O Γ' (.tbl t)} {a : Expr O Γ (.tbl t)}
    {b' : Expr O Γ' .nat} {b : Expr O Γ .nat}
    (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.tget a' b').eval ρ' = (Expr.tget a b).eval ρ := by simp only [Expr.eval, ha, hb]
private theorem ee_ite {t : Ty Sg} {c' : Expr O Γ' .bool} {c : Expr O Γ .bool}
    {a' b' : Expr O Γ' t} {a b : Expr O Γ t}
    (hc : c'.eval ρ' = c.eval ρ) (ha : a'.eval ρ' = a.eval ρ) (hb : b'.eval ρ' = b.eval ρ) :
    (Expr.ite c' a' b').eval ρ' = (Expr.ite c a b).eval ρ := by simp only [Expr.eval, hc, ha, hb]
private theorem ee_tset {t : Ty Sg} {m' : Expr O Γ' (.tbl t)} {m : Expr O Γ (.tbl t)}
    {i' : Expr O Γ' .nat} {i : Expr O Γ .nat} {a' : Expr O Γ' t} {a : Expr O Γ t}
    (hm : m'.eval ρ' = m.eval ρ) (hi : i'.eval ρ' = i.eval ρ) (ha : a'.eval ρ' = a.eval ρ) :
    (Expr.tset m' i' a').eval ρ' = (Expr.tset m i a).eval ρ := by simp only [Expr.eval, hm, hi, ha]
private theorem ee_caseOpt {t u : Ty Sg} {e' : Expr O Γ' (.opt t)} {e : Expr O Γ (.opt t)}
    {n' : Expr O Γ' u} {n : Expr O Γ u}
    {s' : Expr O (t :: Γ') u} {s : Expr O (t :: Γ) u}
    (he : e'.eval ρ' = e.eval ρ) (hn : n'.eval ρ' = n.eval ρ)
    (hs : ∀ x, s'.eval (.cons x ρ') = s.eval (.cons x ρ)) :
    (Expr.caseOpt e' n' s').eval ρ' = (Expr.caseOpt e n s).eval ρ := by
  simp only [Expr.eval, he, hn, hs]
private theorem ee_caseSum {t u w : Ty Sg} {e' : Expr O Γ' (.sum t u)} {e : Expr O Γ (.sum t u)}
    {l' : Expr O (t :: Γ') w} {l : Expr O (t :: Γ) w}
    {r' : Expr O (u :: Γ') w} {r : Expr O (u :: Γ) w}
    (he : e'.eval ρ' = e.eval ρ) (hl : ∀ x, l'.eval (.cons x ρ') = l.eval (.cons x ρ))
    (hr : ∀ x, r'.eval (.cons x ρ') = r.eval (.cons x ρ)) :
    (Expr.caseSum e' l' r').eval ρ' = (Expr.caseSum e l r).eval ρ := by
  simp only [Expr.eval, he, hl, hr]
private theorem ee_letE {t u : Ty Sg} {e' : Expr O Γ' t} {e : Expr O Γ t}
    {b' : Expr O (t :: Γ') u} {b : Expr O (t :: Γ) u}
    (he : e'.eval ρ' = e.eval ρ) (hb : ∀ x, b'.eval (.cons x ρ') = b.eval (.cons x ρ)) :
    (Expr.letE e' b').eval ρ' = (Expr.letE e b).eval ρ := by
  simp only [Expr.eval, he, hb]
private theorem ee_findB {t : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)} {l : Expr O Γ (.list t)}
    {p' : Expr O (t :: Γ') .bool} {p : Expr O (t :: Γ) .bool}
    (hl : l'.eval ρ' = l.eval ρ) (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Expr.findB K l' p').eval ρ' = (Expr.findB K l p).eval ρ := by
  simp only [Expr.eval, hl, hp]
private theorem ee_anyB {t : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)} {l : Expr O Γ (.list t)}
    {p' : Expr O (t :: Γ') .bool} {p : Expr O (t :: Γ) .bool}
    (hl : l'.eval ρ' = l.eval ρ) (hp : ∀ x, p'.eval (.cons x ρ') = p.eval (.cons x ρ)) :
    (Expr.anyB K l' p').eval ρ' = (Expr.anyB K l p).eval ρ := by
  simp only [Expr.eval, hl, hp]
private theorem ee_mapB {t u : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)} {l : Expr O Γ (.list t)}
    {f' : Expr O (t :: Γ') u} {f : Expr O (t :: Γ) u}
    (hl : l'.eval ρ' = l.eval ρ) (hf : ∀ x, f'.eval (.cons x ρ') = f.eval (.cons x ρ)) :
    (Expr.mapB K l' f').eval ρ' = (Expr.mapB K l f).eval ρ := by
  simp only [Expr.eval, hl, hf]
private theorem ee_foldrB {t u : Ty Sg} {K : ℕ} {l' : Expr O Γ' (.list t)} {l : Expr O Γ (.list t)}
    {z' : Expr O Γ' u} {z : Expr O Γ u}
    {f' : Expr O (t :: u :: Γ') u} {f : Expr O (t :: u :: Γ) u}
    (hl : l'.eval ρ' = l.eval ρ) (hz : z'.eval ρ' = z.eval ρ)
    (hf : ∀ x a, f'.eval (.cons x (.cons a ρ')) = f.eval (.cons x (.cons a ρ))) :
    (Expr.foldrB K l' z' f').eval ρ' = (Expr.foldrB K l z f).eval ρ := by
  simp only [Expr.eval, hl, hz, hf]
private theorem ee_op (o : O.Op) {a' : Expr O Γ' (O.dom o)} {a : Expr O Γ (O.dom o)}
    (ha : a'.eval ρ' = a.eval ρ) : (Expr.op o a').eval ρ' = (Expr.op o a).eval ρ := by
  simp only [Expr.eval, ha]

private theorem ee_ite_host {P : Prop} [Decidable P] {t : Ty Sg}
    {l₁ r₁ : Expr O Γ' t} {l₂ r₂ : Expr O Γ t}
    (hpos : P → l₁.eval ρ' = l₂.eval ρ) (hneg : ¬P → r₁.eval ρ' = r₂.eval ρ) :
    (if P then l₁ else r₁).eval ρ' = (if P then l₂ else r₂).eval ρ := by
  split_ifs with h
  · exact hpos h
  · exact hneg h

private theorem ce_ite_comp_host {P : Prop} [Decidable P] {t : Ty Sg}
    {l₁ r₁ : Comp O I Γ' t} {l₂ r₂ : Comp O I Γ t}
    (hpos : P → l₁.eval ρ' = l₂.eval ρ) (hneg : ¬P → r₁.eval ρ' = r₂.eval ρ) :
    (if P then l₁ else r₁).eval ρ' = (if P then l₂ else r₂).eval ρ := by
  split_ifs with h
  · exact hpos h
  · exact hneg h

end CtxCongr

private theorem ce_liftChal {C : ChallengerOracle} {Γ' Γ : List (Ty pqSig)} {ρ' : Env Γ'} {ρ : Env Γ} {t : Ty pqSig}
    {c' : Comp pqxdhOps pqPrimIface Γ' t} {c : Comp pqxdhOps pqPrimIface Γ t}
    (hc : c'.eval ρ' = c.eval ρ) :
    (Comp.liftChal (C := C) c').eval ρ' = (Comp.liftChal (C := C) c).eval ρ := by
  rw [Comp.eval_liftChal, Comp.eval_liftChal, hc]

section CeAuto
open Lean Elab Tactic Meta

private meta def ceCtorTable : List (Name × Name) :=
  [(``ReductionDsl.Comp.ret, ``ce_ret), (``ReductionDsl.Comp.bind, ``ce_bind),
   (``ReductionDsl.Comp.ite, ``ce_ite), (``ReductionDsl.Comp.caseOpt, ``ce_caseOpt),
   (``ReductionDsl.Comp.caseSum, ``ce_caseSum), (``ReductionDsl.Comp.iter, ``ce_iter),
   (``ReductionDsl.Comp.findM, ``ce_findM), (``ReductionDsl.Comp.anyM, ``ce_anyM),
   (``ReductionDsl.Comp.mapM, ``ce_mapM), (``ReductionDsl.Comp.consumeFirstM, ``ce_consumeFirstM),
   (``ReductionDsl.Comp.foldM, ``ce_foldM), (``ReductionDsl.Comp.liftChal, ``ce_liftChal),
   (``ReductionDsl.Expr.pair, ``ee_pair), (``ReductionDsl.Expr.fst, ``ee_fst),
   (``ReductionDsl.Expr.snd, ``ee_snd), (``ReductionDsl.Expr.inl, ``ee_inl),
   (``ReductionDsl.Expr.inr, ``ee_inr), (``ReductionDsl.Expr.some, ``ee_some),
   (``ReductionDsl.Expr.not, ``ee_not), (``ReductionDsl.Expr.len, ``ee_len),
   (``ReductionDsl.Expr.tconst, ``ee_tconst), (``ReductionDsl.Expr.mulK, ``ee_mulK),
   (``ReductionDsl.Expr.divK, ``ee_divK), (``ReductionDsl.Expr.modK, ``ee_modK),
   (``ReductionDsl.Expr.and, ``ee_and), (``ReductionDsl.Expr.add, ``ee_add),
   (``ReductionDsl.Expr.sub, ``ee_sub), (``ReductionDsl.Expr.lt, ``ee_lt),
   (``ReductionDsl.Expr.eqN, ``ee_eqN), (``ReductionDsl.Expr.cons, ``ee_cons),
   (``ReductionDsl.Expr.take, ``ee_take), (``ReductionDsl.Expr.appendL, ``ee_appendL),
   (``ReductionDsl.Expr.tget, ``ee_tget), (``ReductionDsl.Expr.ite, ``ee_ite),
   (``ReductionDsl.Expr.tset, ``ee_tset), (``ReductionDsl.Expr.caseOpt, ``ee_caseOpt),
   (``ReductionDsl.Expr.caseSum, ``ee_caseSum), (``ReductionDsl.Expr.letE, ``ee_letE),
   (``ReductionDsl.Expr.findB, ``ee_findB), (``ReductionDsl.Expr.anyB, ``ee_anyB),
   (``ReductionDsl.Expr.mapB, ``ee_mapB), (``ReductionDsl.Expr.foldrB, ``ee_foldrB)]

private meta def ceClosed : List Name :=
  [``ReductionDsl.Expr.unit, ``ReductionDsl.Expr.bool, ``ReductionDsl.Expr.nat,
   ``ReductionDsl.Expr.none, ``ReductionDsl.Expr.nil]

private meta def ceLeaf (g : MVarId) : TacticM Bool := do
  if ← (try withReducible g.assumption; pure true catch _ => pure false) then return true
  let saved ← saveState
  try
    setGoals [g]
    evalTactic (← `(tactic| (simp only [v, Var.vz, Var.vs, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.v5,
      Expr.eval, ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero,
      scrubSim_fst, scrubSim_snd_fst, scrubSim_snd_snd_snd] <;> first | assumption | rfl)))
    if (← getUnsolvedGoals).isEmpty then return true
    saved.restore
  catch _ => saved.restore
  try withDefault g.assumption; return true catch _ => return false

private meta partial def isProjChainVar (e : Lean.Expr) : MetaM Bool := do
  let e ← whnfCore e
  match e.getAppFn.constName? with
  | some n =>
    if n == ``ReductionDsl.Expr.var then return true
    if n == ``ReductionDsl.Expr.fst || n == ``ReductionDsl.Expr.snd then
      if e.getAppNumArgs ≥ 1 then return ← isProjChainVar e.appArg!
      else return false
    if (← Lean.getEnv).isConstructor n then return false
    match ← unfoldDefinition? e with
    | some e' => isProjChainVar e'
    | none => return false
  | none => return false

private meta partial def ceNorm (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← whnfCore e
  match e.getAppFn.constName? with
  | some n =>
    if n == ``ite || n == ``ReductionDsl.Comp.liftChal then return e
    if (← Lean.getEnv).isConstructor n then return e
    match ← unfoldDefinition? e with
    | some e' => ceNorm e'
    | none => return e
  | none => return e

private meta partial def ceGo (g : MVarId) : TacticM (List MVarId) :=
  g.withContext do
  let t ← whnfR (← instantiateMVars (← g.getType))
  if t.isForall then
    let (_, g') ← g.intro1
    return ← ceGo g'
  if ← (try withReducible g.assumption; pure true catch _ => pure false) then return []
  let some (_, lhs, rhs) := t.eq? | return [g]
  let isEval := match lhs.getAppFn.constName? with
    | some n => n == ``ReductionDsl.Comp.eval || n == ``ReductionDsl.Expr.eval
    | none => false
  unless isEval && lhs.getAppNumArgs ≥ 2 && rhs.getAppNumArgs ≥ 2 do
    return if ← ceLeaf g then [] else [g]
  let c' ← ceNorm lhs.appFn!.appArg!
  let c ← ceNorm rhs.appFn!.appArg!
  let some hn := c'.getAppFn.constName? | return if ← ceLeaf g then [] else [g]
  if hn == ``ReductionDsl.Expr.var then
    return if ← ceLeaf g then [] else [g]
  if hn == ``ReductionDsl.Expr.fst || hn == ``ReductionDsl.Expr.snd then
    if (← isProjChainVar c') && (← isProjChainVar c) then
      if ← ceLeaf g then return []
  if hn == ``ite && c'.getAppNumArgs == 5 && c.getAppNumArgs == 5 then
    let isExprEval := lhs.getAppFn.constName? == some ``ReductionDsl.Expr.eval
    let lemName := if isExprEval then ``ee_ite_host else ``ce_ite_comp_host
    let lem ← mkConstWithFreshMVarLevels lemName
    let gs ← try g.apply lem catch _ =>
      try
        let nl := Lean.mkApp2 lhs.appFn!.appFn! c' lhs.appArg!
        let nr := Lean.mkApp2 rhs.appFn!.appFn! c rhs.appArg!
        let g1 ← g.replaceTargetDefEq (← mkEq nl nr)
        g1.apply lem
      catch _ => return [g]
    let mut rest := []
    for g' in gs do
      unless ← g'.isAssigned do
        rest := rest ++ (← ceGo g')
    return rest
  let lem? : Option Lean.Expr ←
    if let some (_, l) := ceCtorTable.find? (·.1 == hn) then
      pure (some (← mkConstWithFreshMVarLevels l))
    else if hn == ``ReductionDsl.Comp.query then
      pure (some (← mkConstWithFreshMVarLevels ``ce_query))
    else if hn == ``ReductionDsl.Comp.sample then
      pure (some (← mkConstWithFreshMVarLevels ``ce_sample))
    else if hn == ``ReductionDsl.Expr.op then
      pure (some (← mkConstWithFreshMVarLevels ``ee_op))
    else pure none
  let some lem := lem? | do
    if ceClosed.contains hn then
      if ← (try g.refl; pure true catch _ => pure false) then return []
    return if ← ceLeaf g then [] else [g]
  let gs ← try g.apply lem catch _ =>
    try
      let nl := Lean.mkApp2 lhs.appFn!.appFn! c' lhs.appArg!
      let nr := Lean.mkApp2 rhs.appFn!.appFn! c rhs.appArg!
      let g1 ← g.replaceTargetDefEq (← mkEq nl nr)
      g1.apply lem
    catch _ => return [g]
  let mut rest := []
  for g' in gs do
    unless ← g'.isAssigned do
      rest := rest ++ (← ceGo g')
  return rest

elab "ceAuto" : tactic => do
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let gs ← ceGo g
  setGoals (gs ++ rest)

end CeAuto
end CeScrubAuto

private theorem oracleComp_bind_congr_supp {ι : Type} {S : OracleSpec.{0, 0} ι} {α β : Type}
    (m : OracleComp S α) {k₁ k₂ : α → OracleComp S β}
    (h : ∀ a ∈ support m, k₁ a = k₂ a) : (m >>= k₁) = (m >>= k₂) := by
  induction m using OracleComp.inductionOn with
  | pure a => simp [h a (by simp)]
  | query_bind q mx ih =>
    simp only [bind_assoc]
    refine congrArg _ (funext fun u => ih u fun a ha => h a ?_)
    rw [mem_support_bind_iff]
    exact ⟨u, mem_support_query q u, ha⟩

private theorem sim_map_bind_eq {ι₁ ι₂ : Type} {S₁ : OracleSpec.{0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    {φ : QueryImpl S₁ (OracleComp S₂)} {α β γ : Type} (f : β → γ)
    {c₁ c₂ : OracleComp S₁ α} {k₁ : α → OracleComp S₁ γ} {k₂ : α → OracleComp S₁ β}
    (hc : simulateQ φ c₁ = simulateQ φ c₂)
    (hk : ∀ a ∈ support (simulateQ φ c₂), simulateQ φ (k₁ a) = f <$> simulateQ φ (k₂ a)) :
    simulateQ φ (c₁ >>= k₁) = f <$> simulateQ φ (c₂ >>= k₂) := by
  rw [simulateQ_bind, simulateQ_bind, hc, map_eq_bind_pure_comp, bind_assoc]
  exact oracleComp_bind_congr_supp (simulateQ φ c₂) fun a ha => by
    rw [hk a ha, map_eq_bind_pure_comp]

private theorem sim_map_bind_map {ι₁ ι₂ : Type} {S₁ : OracleSpec.{0} ι₁} {S₂ : OracleSpec.{0, 0} ι₂}
    {φ : QueryImpl S₁ (OracleComp S₂)} {α₁ α₂ β γ : Type} (g : α₂ → α₁) (f : β → γ)
    {c₁ : OracleComp S₁ α₁} {c₂ : OracleComp S₁ α₂}
    {k₁ : α₁ → OracleComp S₁ γ} {k₂ : α₂ → OracleComp S₁ β}
    (hc : simulateQ φ c₁ = g <$> simulateQ φ c₂)
    (hk : ∀ a ∈ support (simulateQ φ c₂), simulateQ φ (k₁ (g a)) = f <$> simulateQ φ (k₂ a)) :
    simulateQ φ (c₁ >>= k₁) = f <$> simulateQ φ (c₂ >>= k₂) := by
  rw [simulateQ_bind, simulateQ_bind, hc, map_eq_bind_pure_comp, map_eq_bind_pure_comp,
    bind_assoc, bind_assoc]
  exact oracleComp_bind_congr_supp (simulateQ φ c₂) fun a ha => by
    change simulateQ φ (k₁ (g a)) = _
    rw [hk a ha, map_eq_bind_pure_comp]

private theorem findML_map_opt {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (p : β → m Bool) (g : α → β) :
    ∀ l : List α,
      _root_.ReductionDsl.findML p (l.map g) =
        Option.map g <$> _root_.ReductionDsl.findML (fun x => p (g x)) l
  | [] => by simp [_root_.ReductionDsl.findML]
  | x :: xs => by
    simp only [List.map_cons, _root_.ReductionDsl.findML, findML_map_opt p g xs,
      map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
    refine congrArg (p (g x) >>= ·) (funext fun b => ?_)
    cases b <;> simp

private theorem findML_congr_mem {m : Type → Type} [Monad m] {α : Type}
    {p₁ p₂ : α → m Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p₁ x = p₂ x) →
      _root_.ReductionDsl.findML p₁ l = _root_.ReductionDsl.findML p₂ l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [_root_.ReductionDsl.findML, h x List.mem_cons_self]
    refine congrArg (p₂ x >>= ·) (funext fun b => ?_)
    cases b
    · exact findML_congr_mem fun y hy => h y (List.mem_cons_of_mem x hy)
    · rfl

private theorem findML_false {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    {p : α → m Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = pure false) →
      _root_.ReductionDsl.findML p l = pure none
  | [], _ => rfl
  | x :: xs, h => by
    simp only [_root_.ReductionDsl.findML, h x List.mem_cons_self, pure_bind]
    exact findML_false fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem mem_support_findML_some {ι : Type} {S : OracleSpec ι} {α : Type}
    {p : α → OracleComp S Bool} :
    ∀ {l : List α} {a : α},
      some a ∈ support (_root_.ReductionDsl.findML p l) → a ∈ l
  | [], _, h => by simp [_root_.ReductionDsl.findML] at h
  | x :: xs, a, h => by
    simp only [_root_.ReductionDsl.findML, mem_support_bind_iff] at h
    obtain ⟨b, _, h⟩ := h
    cases b
    · exact List.mem_cons_of_mem x (mem_support_findML_some h)
    · simp only [↓reduceIte, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self

private theorem raw_sampleDrKey96C_rk_len_32 {Γ₀ : List (Ty pqSig)} (ρ : Env Γ₀)
    {dk : drKeyTy.denote}
    (hdk0 : dk ∈ support ((Comp.sampleDrKey96C (C := gapDhDdhOracle)).eval ρ)) :
    dk.1.length = 32 := by
  simp only [Comp.sampleDrKey96C, Comp.eval, pqChalIface] at hdk0
  have hdk1 := mem_support_simulateQ _ _ hdk0
  simp only [_root_.SignalPqxdh.LegacyCosted.pqSamplers, PSamp.run,
    _root_.SignalPqxdh.sampleDRKey96, _root_.SignalPqxdh.sampleBytes32,
    mem_support_map_iff', mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hdk1
  obtain ⟨_, ⟨_, ⟨w1, _, rfl⟩, _, _, _, _, rfl⟩, rfl⟩ := hdk1
  exact List.length_ofFn

private theorem sampleDrKey96C_rk_len_32 {P : Primitives} {Γ₀ : List (Ty pqSig)} (ρ : Env Γ₀)
    {dk : drKeyTy.denote}
    (hdk : dk ∈ support (simulateQ (primElimL gapDhOracleSpec P)
      ((Comp.sampleDrKey96C (C := gapDhDdhOracle)).eval ρ))) :
    dk.1.length = 32 :=
  raw_sampleDrKey96C_rk_len_32 ρ (mem_support_simulateQ _ _ hdk)

private theorem liftGdh0_sampleDrKey96C_rk_len_32 {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ)
    {dk : (embedTy drKeyTy).denote}
    (hdk : dk ∈ support ((liftGdh0 (Γ := Γ) .sampleDrKey96C).eval ρ)) :
    (projVal drKeyTy dk).1.length = 32 := by
  have hEq := liftGdh0_eval (Γ := Γ) .sampleDrKey96C ρ
  have hdk' : dk ∈ support (embedVal drKeyTy <$>
      liftGdhToSign ((Comp.sampleDrKey96C (C := gapDhDdhOracle)).eval .nil)) :=
    hEq ▸ hdk
  rw [mem_support_map_iff'] at hdk'
  obtain ⟨rL, hrL, rfl⟩ := hdk'
  rw [projVal_embedVal]
  exact raw_sampleDrKey96C_rk_len_32 .nil (mem_support_liftGdhToSign hrL)

private theorem mkSecretPosC_primElimL_eval {P : Primitives} {Δ : List (Ty pqSig)}
    (zE : Expr pqxdhOps Δ (B 32)) (ρ : Env Δ) :
    simulateQ (primElimL gapDhOracleSpec P) ((mkSecretPosC zE).eval ρ) =
      pure (Sum.inl (zE.eval ρ, P.isCanonical (zE.eval ρ))) := by
  unfold mkSecretPosC
  rw [letV_eval, bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind]
  rfl

theorem twoSideC_supp_posIs32 {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {Δ : List (Ty pqSig)} (qE : Expr pqxdhOps Δ _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.quadTy)
    (ρ : Env Δ) {pos : fgPosTy.denote}
    (hpos : pos ∈ support (simulateQ (primElimL gapDhOracleSpec P) ((twoSideC qE).eval ρ))) :
    posIs32 pos = true := by
  unfold twoSideC at hpos
  rw [letV_eval, iteC_eval_eq] at hpos
  split_ifs at hpos
  · rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind,
      mkSecretPosC_primElimL_eval, support_pure, Set.mem_singleton_iff] at hpos
    subst hpos
    dsimp only [posIs32, PTag.dec, PTag.enc, primVal, v_zero_eval]
    exact decide_eq_true (hP.x25519_len _ _)
  · rw [iteC_eval_eq] at hpos
    split_ifs at hpos
    · rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind,
        mkSecretPosC_primElimL_eval, support_pure, Set.mem_singleton_iff] at hpos
      subst hpos
      dsimp only [posIs32, PTag.dec, PTag.enc, primVal, v_zero_eval]
      exact decide_eq_true (hP.x25519_len _ _)
    · unfold mkPairPosC at hpos
      obtain ⟨p, -, hpos⟩ := mem_letV hpos
      rw [bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind,
        bindV_eval_eq, simulateQ_bind, queryPrimC_gdh_elim, pure_bind] at hpos
      dsimp only [Comp.eval] at hpos
      rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpos
      subst hpos
      rfl

theorem patchWithShadowC_supp_rk32 {P : Primitives} (K_ro : ℕ)
    {Γ₁ Δ : List (Ty pqSig)} (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ]
    (fgLE : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSessE : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (fgCtrE : Expr pqxdhOps Δ .nat) (ρ : Env Δ)
    (hFgL : ∀ e ∈ fgLE.eval ρ, e.2.2.2.2.2.1.length = 32)
    {dr : (Ty.prod drKeyTy
      (.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat))).denote}
    (hdr : dr ∈ support (simulateQ (primElimL gapDhOracleSpec P)
      ((patchWithShadowC K_ro k fgLE fgSessE fgCtrE).eval ρ))) :
    dr.1.1.length = 32 ∧ ∀ e ∈ dr.2.1, e.2.2.2.2.2.1.length = 32 := by
  unfold patchWithShadowC at hdr
  obtain ⟨st0, hst0, hdr⟩ := mem_letV hdr
  rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hdr
  obtain ⟨fOpt, hfOpt, hdr⟩ := hdr
  rw [caseOptV_eval_eq] at hdr
  dsimp only [Expr.eval, v_zero_eval] at hdr
  cases fOpt with
  | none =>
    simp only at hdr
    rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hdr
    obtain ⟨dk, hdk, hdr⟩ := hdr
    have hdkLen := sampleDrKey96C_rk_len_32 _ hdk
    obtain ⟨newE, hnewE, hdr⟩ := mem_letV hdr
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hdr
    subst hdr
    have hst01 : st0.1 = fgLE.eval ρ := by rw [hst0]; rfl
    have hnewDk : newE.2.2.2.2.2.1 = dk.1 := by rw [hnewE]; rfl
    refine ⟨hdkLen, fun e he => ?_⟩
    simp only [Expr.eval, v_eval_cons, v_zero_eval, hst01] at he
    rcases List.mem_cons.mp he with rfl | hmem
    · rw [hnewDk]; exact hdkLen
    · exact hFgL e hmem
  | some eFound =>
    simp only at hdr
    simp only [findMV, Comp.findBoundedM, Comp.eval, simulateQ_findML, Expr.eval, v_zero_eval] at hfOpt
    have heMem : eFound ∈ st0.1 :=
      List.mem_of_mem_take (mem_support_findML_some hfOpt)
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hdr
    subst hdr
    have hst01 : st0.1 = fgLE.eval ρ := by rw [hst0]; rfl
    rw [hst01] at heMem
    exact ⟨hFgL eFound heMem, by dsimp only [Expr.eval, v_eval_cons, v_zero_eval]; rw [hst01]; exact hFgL⟩

private theorem ddhEqC_eval_congr {Δ₁ Δ₂ : List (Ty pqSig)}
    (p1₁ p2₁ : Expr pqxdhOps Δ₁ fgPosTy) (ρ₁ : Env Δ₁)
    (p1₂ p2₂ : Expr pqxdhOps Δ₂ fgPosTy) (ρ₂ : Env Δ₂)
    (h1 : p1₁.eval ρ₁ = p1₂.eval ρ₂) (h2 : p2₁.eval ρ₁ = p2₂.eval ρ₂) :
    (ddhEqC p1₁ p2₁).eval ρ₁ = (ddhEqC p1₂ p2₂).eval ρ₂ := by
  unfold ddhEqC
  rw [letV_eval_eq _ (p1₂.eval ρ₂, p2₂.eval ρ₂) (by simp [Expr.eval, h1, h2]),
      letV_eval_eq _ (p1₂.eval ρ₂, p2₂.eval ρ₂) rfl,
      caseSumV_eval_eq, caseSumV_eval_eq]
  dsimp only [Expr.eval, v_zero_eval]
  rcases p1₂.eval ρ₂ with ⟨z1, c1⟩ | q1
  · dsimp only; rw [caseSumV_eval_eq, caseSumV_eval_eq]
    dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
    rcases p2₂.eval ρ₂ with ⟨z2, c2⟩ | q2
    · rfl
    · dsimp only; rw [iteC_eval_eq, iteC_eval_eq]; rfl
  · dsimp only; rw [caseSumV_eval_eq, caseSumV_eval_eq]
    dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
    rcases p2₂.eval ρ₂ with ⟨z2, c2⟩ | q2
    · dsimp only; rw [iteC_eval_eq, iteC_eval_eq]; rfl
    · rfl

private theorem ddhEqC_false_of_posIs32_false {P : Primitives} {Δ : List (Ty pqSig)}
    (p1E p2E : Expr pqxdhOps Δ fgPosTy) (ρ : Env Δ)
    (hp1 : posIs32 (p1E.eval ρ) = true)
    (hp2 : posIs32 (p2E.eval ρ) = false)
    (hCanon2 : ∀ z c, p2E.eval ρ = Sum.inl (z, c) → c = true → z.length = 32) :
    simulateQ (primElimL gapDhOracleSpec P) ((ddhEqC p1E p2E).eval ρ) = pure false := by
  unfold ddhEqC
  rw [letV_eval_eq _ (p1E.eval ρ, p2E.eval ρ) rfl, caseSumV_eval_eq]
  dsimp only [Expr.eval, v_zero_eval]
  rcases h2 : p2E.eval ρ with ⟨z2, c2⟩ | q2
  · have hz2ne : z2.length ≠ 32 := by rw [h2] at hp2; simpa [posIs32] using hp2
    cases c2 with
    | false =>
      rcases h1 : p1E.eval ρ with ⟨z1, c1⟩ | q1
      · rw [h1] at hp1
        have hz1 : z1.length = 32 := by simpa [posIs32] using hp1
        have hne : (z1 == z2) = false := beq_false_of_ne fun hEq => hz2ne (hEq ▸ hz1)
        dsimp only; rw [caseSumV_eval_eq]; dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
        dsimp only [Comp.eval, Expr.eval, eval_bytesBeq32, v_eval_cons, v_zero_eval]
        rw [simulateQ_pure]; exact congrArg pure hne
      · dsimp only; rw [caseSumV_eval_eq]; dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
        rw [iteC_eval_eq]; rfl
    | true => exact False.elim (hz2ne (hCanon2 z2 true h2 rfl))
  · rw [h2] at hp2; simp [posIs32] at hp2

private theorem ddhEqC_false_of_len_ne_32_left {P : Primitives} {Δ : List (Ty pqSig)}
    (p1E p2E : Expr pqxdhOps Δ fgPosTy) (ρ : Env Δ)
    {dh : Bytes} (hp1 : p1E.eval ρ = Sum.inl (dh, false)) (hdh : dh.length ≠ 32)
    (hp2 : posIs32 (p2E.eval ρ) = true) :
    simulateQ (primElimL gapDhOracleSpec P) ((ddhEqC p1E p2E).eval ρ) = pure false := by
  unfold ddhEqC
  rw [letV_eval_eq _ (p1E.eval ρ, p2E.eval ρ) rfl, caseSumV_eval_eq]
  dsimp only [Expr.eval, v_zero_eval]
  rw [hp1]; dsimp only
  rw [caseSumV_eval_eq]; dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
  rcases h2 : p2E.eval ρ with ⟨z2, c2⟩ | q2
  · rw [h2] at hp2
    have hz2 : z2.length = 32 := by simpa [posIs32] using hp2
    have hne : (dh == z2) = false := beq_false_of_ne fun hEq => hdh (hEq ▸ hz2)
    dsimp only [Comp.eval, Expr.eval, eval_bytesBeq32, v_eval_cons, v_zero_eval]
    rw [simulateQ_pure]; exact congrArg pure hne
  · dsimp only; rw [iteC_eval_eq]; rfl

private theorem sim_findMV_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec ι'} (φ : QueryImpl T (OracleComp T'))
    (K : ℕ) {Γ₀ : List (Ty pqSig)} {τ : Ty pqSig}
    (lE : Expr pqxdhOps Γ₀ (.list τ))
    (p : Var (τ :: Γ₀) τ → Comp pqxdhOps I (τ :: Γ₀) .bool) (ρ : Env Γ₀) :
    simulateQ φ ((findMV K lE p).eval ρ) =
      _root_.ReductionDsl.findML (fun x => simulateQ φ ((p .zero).eval (.cons x ρ)))
        ((lE.eval ρ).take K) := by
  dsimp only [findMV, Comp.findBoundedM, Comp.eval]
  exact simulateQ_findML φ _ _

private abbrev rootPatchArgTy : Ty pqSig :=
  .prod (B 32) (.prod fgPosTy (.prod (.list rootEntryTy) (.prod (.list seqRootEntryTy) .nat)))

theorem rootPatchWithShadowC_scrub_and_supp {P : Primitives} (K_ro : ℕ)
    {Δ₁ Δ₂ : List (Ty pqSig)}
    (rkE₁ : Expr pqxdhOps Δ₁ (B 32)) (posE₁ : Expr pqxdhOps Δ₁ fgPosTy)
    (rootLE₁ : Expr pqxdhOps Δ₁ (.list rootEntryTy))
    (rootSessE₁ : Expr pqxdhOps Δ₁ (.list seqRootEntryTy))
    (rootCtrE₁ : Expr pqxdhOps Δ₁ .nat) (ρ₁ : Env Δ₁)
    (rkE₂ : Expr pqxdhOps Δ₂ (B 32)) (posE₂ : Expr pqxdhOps Δ₂ fgPosTy)
    (rootLE₂ : Expr pqxdhOps Δ₂ (.list rootEntryTy))
    (rootSessE₂ : Expr pqxdhOps Δ₂ (.list seqRootEntryTy))
    (rootCtrE₂ : Expr pqxdhOps Δ₂ .nat) (ρ₂ : Env Δ₂)
    (hrkEq : rkE₁.eval ρ₁ = rkE₂.eval ρ₂)
    (hposEq : posE₁.eval ρ₁ = posE₂.eval ρ₂)
    (hrootLEq : rootLE₁.eval ρ₁ = (rootLE₂.eval ρ₂).map scrubRootEntry)
    (hsessEq : rootSessE₁.eval ρ₁ = rootSessE₂.eval ρ₂)
    (hctrEq : rootCtrE₁.eval ρ₁ = rootCtrE₂.eval ρ₂)
    (hrk32 : (rkE₂.eval ρ₂).length = 32)
    (hpos32 : posIs32 (posE₂.eval ρ₂) = true)
    (hCanon : ∀ e ∈ rootLE₂.eval ρ₂, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ rootSessE₂.eval ρ₂, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    simulateQ (primElimL gapDhOracleSpec P)
        ((rootPatchWithShadowC K_ro rkE₁ posE₁ rootLE₁ rootSessE₁ rootCtrE₁).eval ρ₁) =
      ((fun r => (r.1, (r.2.1.map scrubRootEntry, r.2.2))) <$>
        simulateQ (primElimL gapDhOracleSpec P)
          ((rootPatchWithShadowC K_ro rkE₂ posE₂ rootLE₂ rootSessE₂ rootCtrE₂).eval ρ₂)) ∧
    ∀ rkOut ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((rootPatchWithShadowC K_ro rkE₂ posE₂ rootLE₂ rootSessE₂ rootCtrE₂).eval ρ₂)),
      (∀ e ∈ rkOut.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32) ∧
      (∀ se ∈ rkOut.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) := by
  set rk := rkE₂.eval ρ₂
  set posR := posE₂.eval ρ₂
  set rootL := rootLE₂.eval ρ₂
  set rootSess := rootSessE₂.eval ρ₂
  set rootCtr := rootCtrE₂.eval ρ₂
  set a₁ : rootPatchArgTy.denote := (rk, (posR, (rootL.map scrubRootEntry, (rootSess, rootCtr))))
  set a₂ : rootPatchArgTy.denote := (rk, (posR, (rootL, (rootSess, rootCtr))))
  unfold rootPatchWithShadowC
  rw [letV_eval_eq _ a₁
        (by simp [Expr.eval, hrkEq, hposEq, hrootLEq, hsessEq, hctrEq, rk, posR, rootL, rootSess, rootCtr, a₁]),
      letV_eval_eq _ a₂ rfl]
  let predC : ∀ (Δ : List (Ty pqSig)),
      Comp pqxdhOps pqGapDhIface (rootEntryTy :: rootPatchArgTy :: Δ) .bool :=
    fun Δ =>
      let aV : Var (rootPatchArgTy :: Δ) rootPatchArgTy := .zero
      let eV : Var (rootEntryTy :: rootPatchArgTy :: Δ) rootEntryTy := .zero
      .iteC (.boolNot (.bytesBeq (.fst (v aV)) (reRk (v eV))))
        (.ret (.litBool false))
        (ddhEqC (.fst (.snd (v aV))) (rePos (v eV)))
  let pBody : rootEntryTy.denote → OracleComp (PrimBaseSpec + gapDhOracleSpec) Bool :=
    fun e => simulateQ (primElimL gapDhOracleSpec P) ((predC Δ₂).eval (.cons e (.cons a₂ ρ₂)))
  have hpEq1 : ∀ e,
      simulateQ (primElimL gapDhOracleSpec P) ((predC Δ₁).eval (.cons e (.cons a₁ ρ₁))) = pBody e := by
    intro e
    dsimp only [pBody, predC]
    rw [iteC_eval_eq, iteC_eval_eq]
    have hCond :
        (Expr.boolNot (.bytesBeq (.fst (v (.zero : Var (rootPatchArgTy :: Δ₁) _)))
          (reRk (v (.zero : Var (rootEntryTy :: rootPatchArgTy :: Δ₁) _))))).eval (.cons e (.cons a₁ ρ₁)) =
        (Expr.boolNot (.bytesBeq (.fst (v (.zero : Var (rootPatchArgTy :: Δ₂) _)))
          (reRk (v (.zero : Var (rootEntryTy :: rootPatchArgTy :: Δ₂) _))))).eval (.cons e (.cons a₂ ρ₂)) := by ceAuto
    rw [hCond]
    split_ifs
    · rfl
    · exact congrArg (simulateQ (primElimL gapDhOracleSpec P))
        (ddhEqC_eval_congr _ _ _ _ _ _ (by ceAuto) (by ceAuto))
  have hpScrub : ∀ e ∈ rootL.take K_ro, pBody (scrubRootEntry e) = pBody e := by
    intro e heMem
    have heRoot : e ∈ rootL := List.mem_of_mem_take heMem
    by_cases h32 : (decide (e.1.length = 32) && posIs32 e.2.1) = true
    · simp only [scrubRootEntry, h32, ↓reduceIte]
    · simp only [Bool.not_eq_true] at h32
      let dummyRE : rootEntryTy.denote := ([], (Sum.inl ([], false), e.2.2))
      have hScrubDef : scrubRootEntry e = dummyRE := by
        unfold scrubRootEntry
        rw [h32]
        rfl
      have hLhsFalse : pBody (scrubRootEntry e) = pure false := by
        rw [hScrubDef]
        dsimp only [pBody, predC]
        rw [iteC_eval_eq]
        have hCondTrue :
            (Expr.boolNot (.bytesBeq (.fst (v (.zero : Var (rootPatchArgTy :: Δ₂) _)))
              (reRk (v (.zero : Var (rootEntryTy :: rootPatchArgTy :: Δ₂) _))))).eval
              (.cons dummyRE (.cons a₂ ρ₂)) = true := by
          have hne0 : (rk == ([] : Bytes)) = false :=
            beq_false_of_ne fun hEq => by rw [hEq] at hrk32; simp at hrk32
          dsimp only [Expr.eval, eval_bytesBeq32, reRk, v_eval_cons, v_zero_eval, a₂, dummyRE]
          rw [hne0]; rfl
        rw [hCondTrue]; rfl
      have hRhsFalse : pBody e = pure false := by
        dsimp only [pBody, predC]
        rw [iteC_eval_eq]
        by_cases hrkE : e.1.length = 32
        · have hposFalse : posIs32 e.2.1 = false := by
            simp [hrkE] at h32; exact h32
          split_ifs
          · rfl
          · exact ddhEqC_false_of_posIs32_false _ _ _ hpos32 hposFalse (hCanon e heRoot)
        · have hCondTrue :
              (Expr.boolNot (.bytesBeq (.fst (v (.zero : Var (rootPatchArgTy :: Δ₂) _)))
                (reRk (v (.zero : Var (rootEntryTy :: rootPatchArgTy :: Δ₂) _))))).eval
                (.cons e (.cons a₂ ρ₂)) = true := by
            have hne : (rk == e.1) = false := beq_false_of_ne fun hEq => hrkE (hEq ▸ hrk32)
            dsimp only [Expr.eval, eval_bytesBeq32, reRk, v_eval_cons, v_zero_eval, a₂]
            rw [hne]; rfl
          rw [hCondTrue]; rfl
      rw [hLhsFalse, hRhsFalse]
  have hFindEq :
      simulateQ (primElimL gapDhOracleSpec P)
        ((findMV K_ro (.fst (.snd (.snd (v (.zero : Var (rootPatchArgTy :: Δ₁) _))))) fun e =>
          .iteC (.boolNot (.bytesBeq (.fst (v (.zero : Var (rootPatchArgTy :: Δ₁) _))) (reRk (v e))))
            (.ret (.litBool false))
            (ddhEqC (.fst (.snd (v (.zero : Var (rootPatchArgTy :: Δ₁) _)))) (rePos (v e)))).eval
          (.cons a₁ ρ₁)) =
      Option.map scrubRootEntry <$>
        simulateQ (primElimL gapDhOracleSpec P)
          ((findMV K_ro (.fst (.snd (.snd (v (.zero : Var (rootPatchArgTy :: Δ₂) _))))) fun e =>
            .iteC (.boolNot (.bytesBeq (.fst (v (.zero : Var (rootPatchArgTy :: Δ₂) _))) (reRk (v e))))
              (.ret (.litBool false))
              (ddhEqC (.fst (.snd (v (.zero : Var (rootPatchArgTy :: Δ₂) _)))) (rePos (v e)))).eval
            (.cons a₂ ρ₂)) := by
    rw [sim_findMV_eval, sim_findMV_eval]
    dsimp only [Expr.eval, v_zero_eval, a₁, a₂]
    rw [list_take_map scrubRootEntry K_ro rootL,
      show (fun x => simulateQ (primElimL gapDhOracleSpec P) ((predC Δ₁).eval (.cons x (.cons a₁ ρ₁)))) =
        pBody from funext hpEq1,
      findML_map_opt pBody scrubRootEntry (rootL.take K_ro),
      findML_congr_mem hpScrub]
  refine ⟨?_, ?_⟩
  · rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind, hFindEq]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_eq rfl fun fOpt => ?_
    cases fOpt with
    | none =>
      change pure (Option.map scrubRootEntry none) >>= _ = _
      rw [pure_bind]; dsimp only [Option.map]
      rw [caseOptV_eval_eq, caseOptV_eval_eq]
      dsimp only [Expr.eval, v_zero_eval]
      rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
        sampleBytes32C_gdh_elim, sampleBytes32C_gdh_elim]
      rw [← map_eq_bind_pure_comp]
      refine map_bind_congr_raw _ rfl fun rk1 => ?_
      rw [bindV_eval_eq, bindV_eval_eq, simulateQ_bind, simulateQ_bind,
        sampleBytes32C_gdh_elim, sampleBytes32C_gdh_elim]
      refine map_bind_congr_raw _ rfl fun ck1 => ?_
      have hNewScrub : scrubRootEntry (rk, (posR, (rk1, ck1))) = (rk, (posR, (rk1, ck1))) :=
        scrubRootEntry_of_32 hrk32 hpos32
      rw [letV_eval, letV_eval, comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, v_eval_cons, v_zero_eval, a₁, a₂]
      rw [List.map_cons, hNewScrub]
    | some eFound =>
      have h22 := scrubRootEntry_snd_snd eFound
      change pure (Option.map scrubRootEntry (some eFound)) >>= _ = _
      rw [pure_bind]; dsimp only [Option.map]
      rw [caseOptV_eval_eq, caseOptV_eval_eq]
      dsimp only [Expr.eval, v_zero_eval]
      rw [ ← map_eq_bind_pure_comp, comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, reRk1, reCk, v_eval_cons, v_zero_eval, a₁, a₂]
      rw [show ((scrubRootEntry eFound).2.2.1, (scrubRootEntry eFound).2.2.2) =
          (eFound.2.2.1, eFound.2.2.2) by rw [h22]]
  · intro rkOut hrkOut
    rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hrkOut
    obtain ⟨fOpt, _, hrkOut⟩ := hrkOut
    rw [caseOptV_eval_eq] at hrkOut
    dsimp only [Expr.eval, v_zero_eval] at hrkOut
    cases fOpt with
    | none =>
      simp only at hrkOut
      rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hrkOut
      obtain ⟨rk1, _, hrkOut⟩ := hrkOut
      rw [bindV_eval_eq, simulateQ_bind, mem_support_bind_iff] at hrkOut
      obtain ⟨ck1, _, hrkOut⟩ := hrkOut
      obtain ⟨newRE, hnewRE, hrkOut⟩ := mem_letV hrkOut
      rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hrkOut
      subst hrkOut
      have hnewEq : newRE = (rk, (posR, (rk1, ck1))) := hnewRE
      subst hnewEq
      refine ⟨fun e he => ?_, fun se hse => ?_⟩
      · simp only [Expr.eval, v_eval_cons, v_zero_eval, a₂] at he
        rcases List.mem_cons.mp he with rfl | hmem
        · intro z c hEq _
          have hpz : posIs32 (Sum.inl (z, c)) = true := hEq ▸ hpos32
          simpa [posIs32] using hpz
        · exact hCanon e hmem
      · simp only [Expr.eval, v_eval_cons, v_zero_eval, a₂] at hse
        rcases List.mem_cons.mp hse with rfl | hmem
        · exact ⟨hrk32, hpos32⟩
        · exact hSess se hmem
    | some eFound =>
      simp only at hrkOut
      rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hrkOut
      subst hrkOut
      exact ⟨hCanon, hSess⟩

/-! ### Gap `(ii)`: `fgCoreArm_roRootQueryH` vs `fgCoreArm_roRootQuery` -/

private abbrev rootScanArgTy : Ty pqSig :=
  .prod (.prod (B 32) fgPosTy) (.prod .nat (.list seqRootEntryTy))

private theorem rootSessScanC_none_of_not_both32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (K_on : ℕ)
    (rk : Bytes) (dh : Bytes) (minIdx : ℕ) (rootSess : List seqRootEntryTy.denote)
    (hNot32 : (decide (rk.length = 32) && decide (dh.length = 32)) = false)
    (hSess : ∀ se ∈ rootSess, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    let scanArg : rootScanArgTy.denote :=
      ((rk, (Sum.inl (dh, P.isCanonical dh) : fgPosTy.denote)), (minIdx, rootSess))
    simulateQ (primElimL gapDhOracleSpec P)
      ((rootSessScanC K_on).eval (.cons scanArg .nil)) =
      pure none := by
  intro scanArg
  unfold rootSessScanC
  rw [letV_eval_eq _ rk rfl,
      letV_eval_eq _ (Sum.inl (dh, P.isCanonical dh) : fgPosTy.denote) rfl,
      letV_eval_eq _ minIdx rfl,
      sim_findMV_eval]
  have hList : (Expr.snd (.snd (v (τ := rootScanArgTy)
      (Γ := [rootScanArgTy])
      (Δ := [.nat, fgPosTy, B 32, rootScanArgTy]) .vz))).eval
      (.cons minIdx (.cons (Sum.inl (dh, P.isCanonical dh) : fgPosTy.denote)
        (.cons rk (.cons scanArg .nil)))) = rootSess := rfl
  rw [hList]
  refine findML_false fun se hseMem => ?_
  obtain ⟨hseRk, hsePos⟩ := hSess se (List.mem_of_mem_take hseMem)
  let ρse : Env [seqRootEntryTy, .nat, fgPosTy, B 32, rootScanArgTy] :=
    .cons se (.cons minIdx
      (.cons (Sum.inl (dh, P.isCanonical dh) : fgPosTy.denote)
        (.cons rk (.cons scanArg .nil))))
  rw [comp_ite_eval]
  split_ifs
  · exact simulateQ_pure _ false
  · rw [letV_eval_eq _ se.2 rfl, iteC_eval_eq]
    by_cases hrk : rk.length = 32
    · have hdh : dh.length ≠ 32 := by simp [hrk] at hNot32; exact hNot32
      have hCanFalse : P.isCanonical dh = false := isCanonical_false_of_len_ne_32 hP hdh
      split_ifs
      · exact simulateQ_pure _ false
      · exact ddhEqC_false_of_len_ne_32_left _ _ _
          (by dsimp only [Expr.eval, v_eval_cons, v_zero_eval, ρse]; rw [hCanFalse])
          hdh hsePos
    · have hCondTrue :
          (Expr.boolNot (.bytesBeq (v (Γ := [B 32, rootScanArgTy]) .vz)
            (reRk (v (Γ := [rootEntryTy, seqRootEntryTy, .nat, fgPosTy, B 32, rootScanArgTy]) .vz)))).eval
            (.cons se.2 ρse) = true := by
        have hne : (rk == se.2.1) = false := beq_false_of_ne fun hEq => hrk (hEq ▸ hseRk)
        dsimp only [Expr.eval, eval_bytesBeq32, reRk, v_eval_cons, v_zero_eval, ρse]
        rw [hne]; rfl
      rw [hCondTrue]; exact simulateQ_pure _ false

private theorem avl_foldML_congr {m : Type → Type} [Monad m] {α β : Type}
    {f₁ f₂ : α → β → m β} (hf : ∀ x acc, f₁ x acc = f₂ x acc) :
    ∀ (l : List α) (z : β),
      _root_.ReductionDsl.foldML f₁ z l = _root_.ReductionDsl.foldML f₂ z l
  | [], _ => rfl
  | x :: xs, z => by
    simp only [_root_.ReductionDsl.foldML, hf x z]
    exact congrArg (_ >>= ·) (funext fun z' => avl_foldML_congr hf xs z')

private theorem avlSearchB192C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE₁ : Expr pqAtomicOps Γ₁ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (_root_.ReductionDsl.B 192) V)}
    {keyE₁ : Expr pqAtomicOps Γ₁ (_root_.ReductionDsl.B 192)} {ρ₁ : Env Γ₁}
    {tblE₂ : Expr pqAtomicOps Γ₂ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (_root_.ReductionDsl.B 192) V)}
    {keyE₂ : Expr pqAtomicOps Γ₂ (_root_.ReductionDsl.B 192)} {ρ₂ : Env Γ₂}
    (htbl : tblE₁.eval ρ₁ = tblE₂.eval ρ₂) (hkey : keyE₁.eval ρ₁ = keyE₂.eval ρ₂) :
    (avlSearchB192C (I := I) cap tblE₁ keyE₁).eval ρ₁ =
      (avlSearchB192C (I := I) cap tblE₂ keyE₂).eval ρ₂ := by
  unfold avlSearchB192C
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
  have hpair : (tblE₁.pair keyE₁).eval ρ₁ = (tblE₂.pair keyE₂).eval ρ₂ := by
    dsimp only [Expr.eval]; rw [htbl, hkey]
  rw [hpair]
  ceAuto

private theorem avlSearchPair32C_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {V : Ty pqAtomicSig}
    {tblE₁ : Expr pqAtomicOps Γ₁ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {keyE₁ : Expr pqAtomicOps Γ₁ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))} {ρ₁ : Env Γ₁}
    {tblE₂ : Expr pqAtomicOps Γ₂ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) V)}
    {keyE₂ : Expr pqAtomicOps Γ₂ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32))} {ρ₂ : Env Γ₂}
    (htbl : tblE₁.eval ρ₁ = tblE₂.eval ρ₂) (hkey : keyE₁.eval ρ₁ = keyE₂.eval ρ₂) :
    (avlSearchPair32C (I := I) cap tblE₁ keyE₁).eval ρ₁ =
      (avlSearchPair32C (I := I) cap tblE₂ keyE₂).eval ρ₂ := by
  unfold avlSearchPair32C
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
  have hpair : (tblE₁.pair keyE₁).eval ρ₁ = (tblE₂.pair keyE₂).eval ρ₂ := by
    dsimp only [Expr.eval]; rw [htbl, hkey]
  rw [hpair]
  ceAuto

private theorem avlInsertAtPathC_eval_congr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (cap : ℕ) {Γ₁ Γ₂ : List (Ty pqAtomicSig)} {K V : Ty pqAtomicSig}
    {tblE₁ : Expr pqAtomicOps Γ₁ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy K V)}
    {pathE₁ : Expr pqAtomicOps Γ₁ (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy)}
    {keyE₁ : Expr pqAtomicOps Γ₁ K} {valE₁ : Expr pqAtomicOps Γ₁ V} {ρ₁ : Env Γ₁}
    {tblE₂ : Expr pqAtomicOps Γ₂ (_root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlTy K V)}
    {pathE₂ : Expr pqAtomicOps Γ₂ (.list _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlPathItemTy)}
    {keyE₂ : Expr pqAtomicOps Γ₂ K} {valE₂ : Expr pqAtomicOps Γ₂ V} {ρ₂ : Env Γ₂}
    (htbl : tblE₁.eval ρ₁ = tblE₂.eval ρ₂) (hpath : pathE₁.eval ρ₁ = pathE₂.eval ρ₂)
    (hkey : keyE₁.eval ρ₁ = keyE₂.eval ρ₂) (hval : valE₁.eval ρ₁ = valE₂.eval ρ₂) :
    (avlInsertAtPathC (I := I) cap tblE₁ pathE₁ keyE₁ valE₁).eval ρ₁ =
      (avlInsertAtPathC (I := I) cap tblE₂ pathE₂ keyE₂ valE₂).eval ρ₂ := by
  unfold avlInsertAtPathC
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
  have h1 : ((tblE₁.pair pathE₁).pair (keyE₁.pair valE₁)).eval ρ₁ =
      ((tblE₂.pair pathE₂).pair (keyE₂.pair valE₂)).eval ρ₂ := by
    dsimp only [Expr.eval]; rw [htbl, hpath, hkey, hval]
  rw [h1]
  ceAuto

attribute [local irreducible]
  _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C
  _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchPair32C
  _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC

private theorem roRootBoth32E_eval {Δ : List (Ty pqAtomicSig)}
    (e : Expr pqAtomicOps Δ (.prod (PB 32) (PB 32))) (ρ' : Env Δ) :
    (roRootBoth32E e).eval ρ' =
      (decide ((e.eval ρ').1.length = 32) && decide ((e.eval ρ').2.length = 32)) := rfl

/-- Honest-path exact equality: whenever `rk` and `dh` both have length `32`,
`fgCoreArm_roRootQueryH` evaluates identically to `fgCoreArm_roRootQuery`. -/
theorem fgCoreArm_roRootQueryH_eval_eq_of_both32 (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ : Env Γ)
    (hrk : (inpE.eval ρ).1.length = 32) (hdh : (inpE.eval ρ).2.length = 32) :
    (fgCoreArm_roRootQueryH F simE sigBE auxE inpE).eval ρ =
      (fgCoreArm_roRootQuery F simE sigBE auxE inpE).eval ρ := by
  have hBoth : (decide ((inpE.eval ρ).1.length = 32) && decide ((inpE.eval ρ).2.length = 32)) = true := by
    simp [hrk, hdh]
  have hTakeRk : (inpE.eval ρ).1.take 32 = (inpE.eval ρ).1 := List.take_of_length_le hrk.le
  have hTakeDh : (inpE.eval ρ).2.take 32 = (inpE.eval ρ).2 := List.take_of_length_le hdh.le
  let kpE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) :=
    .letE inpE (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))
  let tup := (simE.eval ρ, (sigBE.eval ρ, (auxE.eval ρ, (inpE.eval ρ, kpE.eval ρ))))
  unfold fgCoreArm_roRootQueryH fgCoreArm_roRootQuery
  rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, pure_bind, pure_bind]
  have ht : (Expr.pair simE (.pair sigBE (.pair auxE (.pair inpE kpE)))).eval ρ = tup := rfl
  rw [ht, comp_bind_eval, comp_bind_eval]
  refine bind_congr_eq ?_ fun posV => ?_
  · rw [comp_ite_eval, roRootBoth32E_eval]
    have h0 : (Expr.fst (O := pqAtomicOps) (.snd (.snd (.snd Expr.v0)))).eval (.cons tup ρ) = inpE.eval ρ := rfl
    rw [h0, hBoth]; simp only [↓reduceIte]
    rw [liftGdh1_eval, liftGdh1_eval]
    refine congrArg (fun z => embedVal _ <$> liftGdhToSign ((mkSecretPosC (.var .vz)).eval (.cons z .nil))) ?_
    change (inpE.eval ρ).2.take 32 = (inpE.eval ρ).2
    exact hTakeDh
  · rw [comp_bind_eval, comp_bind_eval]
    refine bind_congr_eq rfl fun sr => ?_
    rw [comp_bind_eval, comp_bind_eval]
    refine bind_congr_eq ?_ fun scanOpt => ?_
    · rw [comp_ite_eval, roRootBoth32E_eval]
      have h2 : (Expr.fst (O := pqAtomicOps) (.snd (.snd (.snd Expr.v2)))).eval (.cons sr (.cons posV (.cons tup ρ))) = inpE.eval ρ := rfl
      rw [h2, hBoth]; simp only [↓reduceIte]
      rw [liftGdh1_eval, liftGdh1_eval]
      refine congrArg (fun z => embedVal _ <$> liftGdhToSign ((rootSessScanC F.K_on).eval (.cons z .nil))) ?_
      dsimp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, tup]; simp only [ckx_get_succ, ckx_get_zero]
      change (((inpE.eval ρ).1.take 32, _), _) = (((inpE.eval ρ).1, _), _)
      rw [hTakeRk]
    · rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
      dsimp only [Expr.eval, Expr.v0]; simp only [ckx_get_zero]
      cases scanOpt with
      | some seA => rfl
      | none =>
        dsimp only []
        rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
        dsimp only [Expr.eval, Expr.v1]; simp only [ckx_get_succ, ckx_get_zero]
        cases hsr : sr.1
        · simp only []
          rw [comp_bind_eval, comp_bind_eval]
          refine bind_congr_eq rfl fun pair64 => ?_
          rw [comp_bind_eval, comp_bind_eval]
          refine bind_congr_eq rfl fun newAvl => ?_
          rw [comp_ret_eval, comp_ret_eval]
          dsimp only [Expr.eval]
          refine congrArg (fun s => (pure (_, ((s, _), _)) : OracleComp (PrimBaseSpec + AuthSpecC) fgCoreOutTy.denote)) ?_
          unfold simPrependRootE
          rw [liftExpr2_eval, liftExpr2_eval]
          refine congrArg (embedVal fgSimTy) ?_
          have hC : (roRootBoth32E (.fst (.snd (.snd (.snd .v5))))).eval
              (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none
                (.cons sr (.cons posV (.cons tup ρ)))))) = true := by
            rw [roRootBoth32E_eval]; exact hBoth
          have hArgEq :
              projVal rootEntryTy
                ((((roRootBoth32E (.fst (.snd (.snd (.snd .v5))))).ite
                    (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v5))))))
                    (aop (.pbytesLit 32 []) .unit)).pair (.pair .v4 .v1)).eval
                  (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none
                    (.cons sr (.cons posV (.cons tup ρ))))))) =
              projVal rootEntryTy
                (((Expr.fst (O := pqAtomicOps) (.fst (.snd (.snd (.snd .v5))))).pair (.pair .v4 .v1)).eval
                  (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none
                    (.cons sr (.cons posV (.cons tup ρ))))))) := by
            dsimp only [Expr.eval]; rw [hC]
            dsimp only [Expr.eval, Expr.v1, Expr.v4, Expr.v5, tup]; simp only [ckx_get_succ, ckx_get_zero]
            change ((inpE.eval ρ).1.take 32, _) = ((inpE.eval ρ).1, _)
            rw [hTakeRk]
          dsimp only [Expr.v1] at hArgEq
          rw [hArgEq]
        · rfl

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_roRootQuery_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ₂ : Env Γ)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_roRootQuery F simE sigBE auxE inpE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  set simA := simE.eval ρ₂
  set sigB := sigBE.eval ρ₂
  set aux := auxE.eval ρ₂
  set inp := inpE.eval ρ₂
  have hMkPosRhs : ∀ {Δ : List (Ty pqAtomicSig)} (dhE : Expr pqAtomicOps Δ (PB 32)) (ρ' : Env Δ),
      dhE.eval ρ' = inp.2 →
      simulateQ (primElimL AuthSpecC P) ((liftGdh1 (mkSecretPosC (.var .vz)) dhE).eval ρ') =
        pure (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) := by
    intro Δ dhE ρ' hdhE
    change simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 (mkSecretPosC (.var .vz)) dhE).eval ρ') = _
    rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim, mkSecretPosC_primElimL_eval]
    have hp : projVal (B 32) (dhE.eval ρ') = inp.2 := hdhE
    simp only [Expr.eval, Env.get, hp, liftGdhToSign]
    rfl
  let kpE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) :=
    .letE inpE (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))
  let kp := kpE.eval ρ₂
  let tupTy : Ty pqAtomicSig :=
    .prod (embedTy fgSimTy)
      (.prod .nat (.prod fgAuthShadowAuxTy
        (.prod (.prod (PB 32) (PB 32)) (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
  let tup₂ : tupTy.denote := (simA, (sigB, (aux, (inp, kp))))
  intro r hr
  unfold fgCoreArm_roRootQuery at hr
  rw [comp_bind_eval, comp_ret_eval, pure_bind] at hr
  have ht₂ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair inpE kpE)))).eval ρ₂ = tup₂ := rfl
  rw [ht₂, comp_bind_eval, simulateQ_bind, hMkPosRhs _ _ rfl, pure_bind,
    comp_bind_eval, simulateQ_bind, mem_support_bind_iff] at hr
  obtain ⟨sr, _, hr⟩ := hr
  rw [comp_bind_eval, simulateQ_bind, mem_support_bind_iff] at hr
  obtain ⟨scanOpt, _, hr⟩ := hr
  rw [comp_caseOpt_eval] at hr
  simp only [Expr.eval, Expr.v0, Env.get] at hr
  cases scanOpt with
  | some seA =>
    dsimp only [] at hr
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    simp only [Expr.eval, Expr.v4, Env.get, tup₂]
    exact ⟨hSimInv, hAuxInv⟩
  | none =>
    dsimp only [] at hr
    rw [comp_caseOpt_eval] at hr
    simp only [Expr.eval, Expr.v1, Env.get] at hr
    rcases sr with ⟨_ | v0, srPath⟩
    · dsimp only [] at hr
      rw [comp_bind_eval, simulateQ_bind, mem_support_bind_iff] at hr
      obtain ⟨pair64, _, hr⟩ := hr
      rw [comp_bind_eval, simulateQ_bind, mem_support_bind_iff] at hr
      obtain ⟨newAvl, _, hr⟩ := hr
      rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp only [Expr.eval, Expr.v4, Expr.v5,
        Env.get,
        auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxRawAvlE,
        fgAuxMkE, tup₂]
      unfold simPrependRootE
      rw [liftExpr2_eval, projVal_embedVal]
      refine ⟨⟨hSimInv.1, hSimInv.2.1, ?_⟩, hAuxInv⟩
      intro e he z c hEq hcTrue
      have hPosProj : projVal fgPosTy (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) =
          Sum.inl (inp.2, P.isCanonical inp.2) := projVal_embedVal fgPosTy _
      dsimp only [fsUpd, fsRootL, Var.vz, Var.vs, Expr.eval] at he; simp only [ckx_get_succ, ckx_get_zero] at he
      change e ∈ (inp.1, (projVal fgPosTy _, projVal (.prod (B 32) (B 32)) pair64)) :: _ at he
      rw [hPosProj] at he
      rcases List.mem_cons.mp he with rfl | hmem
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at hEq
        obtain ⟨rfl, hCan⟩ := hEq
        exact isCanonical_len_32 hP (hcTrue ▸ hCan)
      · exact hSimInv.2.2 e hmem z c hEq hcTrue
    · dsimp only [] at hr
      rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp only [Expr.eval, Expr.v4, Env.get, tup₂]
      exact ⟨hSimInv, hAuxInv⟩

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_roRootQueryH_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (inpE : Expr pqAtomicOps Γ (.prod (PB 32) (PB 32))) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hInpEq : inpE.eval ρ₁ = inpE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_roRootQueryH F simE sigBE auxE inpE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_roRootQuery F simE sigBE auxE inpE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_roRootQuery F simE sigBE auxE inpE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  set simA := simE.eval ρ₂
  set sigB := sigBE.eval ρ₂
  set aux := auxE.eval ρ₂
  set inp := inpE.eval ρ₂
  have hMkPosRhs : ∀ {Δ : List (Ty pqAtomicSig)} (dhE : Expr pqAtomicOps Δ (PB 32)) (ρ' : Env Δ),
      dhE.eval ρ' = inp.2 →
      simulateQ (primElimL AuthSpecC P) ((liftGdh1 (mkSecretPosC (.var .vz)) dhE).eval ρ') =
        pure (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) := by
    intro Δ dhE ρ' hdhE
    change simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 (mkSecretPosC (.var .vz)) dhE).eval ρ') = _
    rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim, mkSecretPosC_primElimL_eval]
    have hp : projVal (B 32) (dhE.eval ρ') = inp.2 := hdhE
    simp only [Expr.eval, Env.get, hp, liftGdhToSign]
    rfl
  let kpE : Expr pqAtomicOps Γ (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)) :=
    .letE inpE (.pair (aop (.pbytesToBytes 32) (.fst .v0)) (aop (.pbytesToBytes 32) (.snd .v0)))
  let kp := kpE.eval ρ₂
  have hKpEq : kpE.eval ρ₁ = kp := by
    simp only [kpE, kp, Expr.eval, Expr.v0, Env.get]
    rw [hInpEq]
  let tupTy : Ty pqAtomicSig :=
    .prod (embedTy fgSimTy)
      (.prod .nat (.prod fgAuthShadowAuxTy
        (.prod (.prod (PB 32) (PB 32)) (.prod (_root_.ReductionDsl.B 32) (_root_.ReductionDsl.B 32)))))
  let tup₁ : tupTy.denote := (scrubSimAtom simA, (sigB, (aux, (inp, kp))))
  let tup₂ : tupTy.denote := (simA, (sigB, (aux, (inp, kp))))
  refine ⟨.of_eq ?_, fgCoreArm_roRootQuery_pres hP F simE sigBE auxE inpE ρ₂ hSimInv hAuxInv⟩
  · unfold fgCoreArm_roRootQueryH fgCoreArm_roRootQuery
    rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
    have ht₁ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair inpE kpE)))).eval ρ₁ = tup₁ := by
      dsimp only [Expr.eval, tup₁, simA, sigB, aux, inp]
      rw [hSimScrub, hSigB, hAuxEq, hInpEq, hKpEq]
    have ht₂ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair inpE kpE)))).eval ρ₂ = tup₂ := rfl
    rw [ht₁, ht₂, comp_bind_eval, comp_bind_eval, comp_ite_eval, roRootBoth32E_eval]
    have hInpT₁ : (Expr.fst (O := pqAtomicOps) (.snd (.snd (.snd Expr.v0)))).eval (.cons tup₁ ρ₁) = inp := rfl
    rw [hInpT₁]
    by_cases hBoth : (decide (inp.1.length = 32) && decide (inp.2.length = 32)) = true
    · obtain ⟨hrk32, hdh32⟩ : inp.1.length = 32 ∧ inp.2.length = 32 := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hBoth
      have hTakeRk : inp.1.take 32 = inp.1 := List.take_of_length_le hrk32.le
      have hTakeDh : inp.2.take 32 = inp.2 := List.take_of_length_le hdh32.le
      have hRetId : ∀ {Δ : List (Ty pqAtomicSig)} (ρa ρb : Env Δ)
          (e1 e2 : Expr pqAtomicOps Δ (embedTy (.prod (B 32) (B 32))))
          (s1 s2 : Expr pqAtomicOps Δ (embedTy fgSimTy))
          (b1 b2 : Expr pqAtomicOps Δ .nat) (a1 a2 : Expr pqAtomicOps Δ fgAuthShadowAuxTy),
          e1.eval ρa = e2.eval ρb → s1.eval ρa = scrubSimAtom simA → s2.eval ρb = simA →
          b1.eval ρa = sigB → b2.eval ρb = sigB → a1.eval ρa = aux → a2.eval ρb = aux →
          simulateQ (primElimL AuthSpecC P) ((Comp.ret (I := pqAuthSigAndDdhIface) (.pair (aRootKdfAtomicE e1) (.pair
              (.pair s1 b1) a1))).eval ρa) =
          scrubCoreOut <$> simulateQ (primElimL AuthSpecC P) ((Comp.ret (I := pqAuthSigAndDdhIface) (.pair
              (aRootKdfAtomicE e2) (.pair (.pair s2 b2) a2))).eval ρb) := by
        intro _ _ _ _ _ _ _ _ _ _ _ h12 hS1 hS2 hB1 hB2 hA1 hA2
        rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
        dsimp only [aRootKdfAtomicE, Expr.eval, scrubCoreOut]
        rw [liftExpr1_eval, liftExpr1_eval, h12, hS1, hS2, hB1, hB2, hA1, hA2]
      rw [hBoth]; simp only [↓reduceIte]
      have hPosL := hMkPosRhs
        (aop (.pbytesTakeK 32 32) (.snd (.fst (.snd (.snd (.snd Expr.v0)))))) (.cons tup₁ ρ₁) hTakeDh
      have hPosR := hMkPosRhs (.snd (.fst (.snd (.snd (.snd Expr.v0))))) (.cons tup₂ ρ₂) rfl
      refine sim_map_bind_eq scrubCoreOut (by rw [hPosL, hPosR]) fun posA hposA => ?_
      rw [hPosR, support_pure, Set.mem_singleton_iff] at hposA; subst hposA
      rw [comp_bind_eval, comp_bind_eval]
      refine sim_map_bind_eq scrubCoreOut
        (congrArg _ (avlSearchPair32C_eval_congr F.K_cap
          (by simp only [AuthGapDhK.auxFgRootRoAvlE, Expr.eval, Expr.v1, Env.get, tup₁, tup₂])
          (by simp only [Expr.eval, Expr.v1, Env.get, tup₁, tup₂]))) fun sr _ => ?_
      rw [comp_bind_eval, comp_bind_eval, comp_ite_eval, roRootBoth32E_eval]
      have hInpT₁' : (Expr.fst (O := pqAtomicOps) (.snd (.snd (.snd Expr.v2)))).eval
          (.cons sr (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₁ ρ₁))) = inp := rfl
      rw [hInpT₁', hBoth]; simp only [↓reduceIte]
      have hScanEq :
          (liftGdh1 (rootSessScanC F.K_on)
            (.pair (.pair (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v2)))))) .v1)
              (.pair (Expr.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
                (auxFgRootSessE (.fst (.snd (.snd .v2))))))).eval
            (.cons sr (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₁ ρ₁))) =
          (liftGdh1 (rootSessScanC F.K_on)
            (.pair (.pair (.fst (.fst (.snd (.snd (.snd .v2))))) .v1)
              (.pair (Expr.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
                (auxFgRootSessE (.fst (.snd (.snd .v2))))))).eval
            (.cons sr (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₂ ρ₂))) := by
        rw [liftGdh1_eval, liftGdh1_eval]
        refine congrArg (fun a => embedVal _ <$> liftGdhToSign ((rootSessScanC F.K_on).eval (.cons a .nil))) ?_
        simp only [_root_.ReductionDsl.pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
          auxFgRootSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, tup₁, tup₂]
        change ((projVal (B 32) (inp.1.take 32), _), _) = ((projVal (B 32) inp.1, _), _)
        rw [hTakeRk]
      refine sim_map_bind_eq scrubCoreOut (congrArg _ hScanEq) fun scanOpt _ => ?_
      rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
      simp only [Expr.eval, Expr.v0, Env.get]
      cases scanOpt with
      | some seA => exact hRetId _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
      | none =>
        rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
        simp only [Expr.eval, Expr.v1, Env.get]
        cases hSr1 : sr.1 with
        | none =>
          rw [comp_bind_eval, comp_bind_eval]
          refine sim_map_bind_eq scrubCoreOut (by rw [liftGdh0_eval, liftGdh0_eval]) fun pair64 _ => ?_
          rw [comp_bind_eval, comp_bind_eval]
          refine sim_map_bind_eq scrubCoreOut
            (congrArg _ (avlInsertAtPathC_eval_congr F.K_cap
              (by dsimp only [AuthGapDhK.auxFgRootRoAvlE, Expr.eval, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v2]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [auxFgRootCtrE, Expr.eval, Expr.v0, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]))) fun newAvl _ => ?_
          rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
          simp only [aRootKdfAtomicE, Expr.eval, Expr.v4, Expr.v5, Env.get,
            auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxRawAvlE,
            fgAuxMkE, scrubCoreOut, tup₁, tup₂]
          rw [liftExpr1_eval, liftExpr1_eval]; dsimp only [Expr.eval]; simp only [ckx_get_succ, ckx_get_zero]
          unfold simPrependRootE
          refine congrArg (fun s => (pure (_, ((s, _), _)) : OracleComp (PrimBaseSpec + AuthSpecC) fgCoreOutTy.denote)) ?_
          rw [liftExpr2_eval, liftExpr2_eval, scrubSimAtom_embedVal]
          refine congrArg (embedVal fgSimTy) ?_
          have hC : (roRootBoth32E (.fst (.snd (.snd (.snd .v5))))).eval
              (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none (.cons sr
                (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₁ ρ₁)))))) = true := by
            rw [roRootBoth32E_eval]; exact hBoth
          have hE1 : projVal rootEntryTy ((((roRootBoth32E (.fst (.snd (.snd (.snd .v5))))).ite
                (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v5))))))
                (aop (.pbytesLit 32 []) .unit)).pair (.pair .v4 .v1)).eval
              (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none (.cons sr
                (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₁ ρ₁))))))) =
              (inp.1, (Sum.inl (inp.2, P.isCanonical inp.2), projVal (.prod (B 32) (B 32)) pair64)) := by
            dsimp only [Expr.eval]; rw [hC]
            dsimp only [Expr.eval, Expr.v1, Expr.v4, Expr.v5, tup₁]; simp only [ckx_get_succ, ckx_get_zero]
            change (projVal (B 32) (inp.1.take 32), (projVal fgPosTy (embedVal fgPosTy _), _)) = _
            rw [hTakeRk, projVal_embedVal]; rfl
          have hE2 : projVal rootEntryTy (((Expr.fst (O := pqAtomicOps) (.fst (.snd (.snd (.snd .v5))))).pair
              (.pair .v4 .v1)).eval
              (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none (.cons sr
                (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₂ ρ₂))))))) =
              (inp.1, (Sum.inl (inp.2, P.isCanonical inp.2), projVal (.prod (B 32) (B 32)) pair64)) := by
            dsimp only [Expr.eval, Expr.v1, Expr.v4, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
            change (inp.1, (projVal fgPosTy (embedVal fgPosTy _), _)) = _; rw [projVal_embedVal]
          dsimp only [Expr.v1, Expr.v4, Expr.v5, tup₁, tup₂] at hE1 hE2
          rw [hE1, hE2]
          have hScrubTrue : scrubRootEntry (inp.1, (Sum.inl (inp.2, P.isCanonical inp.2), projVal (.prod (B 32)
              (B 32)) pair64)) =
              (inp.1, (Sum.inl (inp.2, P.isCanonical inp.2), projVal (.prod (B 32) (B 32)) pair64)) := by
            simp only [scrubRootEntry, posIs32, hBoth, ↓reduceIte]
          dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, Var.vz, Var.vs, Expr.eval, tup₁, tup₂]
          simp only [ckx_get_succ, ckx_get_zero, projVal_scrubSimAtom, scrubSim_mk, List.map_cons, hScrubTrue]
        | some v0 => exact hRetId _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
    · simp only [Bool.not_eq_true] at hBoth
      rw [hBoth]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [comp_ret_eval, simulateQ_bind, simulateQ_bind, simulateQ_pure, pure_bind,
        hMkPosRhs _ _ rfl, pure_bind, comp_bind_eval, comp_bind_eval]
      generalize hDum : (Expr.inl _).eval (Env.cons tup₁ ρ₁) = dummyPosAtom
      refine sim_map_bind_eq scrubCoreOut
        (congrArg (simulateQ (primElimL AuthSpecC P))
          (avlSearchPair32C_eval_congr F.K_cap
            (by simp only [AuthGapDhK.auxFgRootRoAvlE, Expr.eval, Expr.v1, Env.get, tup₁, tup₂])
            (by simp only [Expr.eval, Expr.v1, Env.get, tup₁, tup₂]))) fun sr _ => ?_
      rw [comp_bind_eval, comp_bind_eval, comp_ite_eval, roRootBoth32E_eval]
      have hInpT₁' : (Expr.fst (O := pqAtomicOps) (.snd (.snd (.snd Expr.v2)))).eval
          (.cons sr (.cons dummyPosAtom (.cons tup₁ ρ₁))) = inp := rfl
      rw [hInpT₁', hBoth]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hScanNone :
          simulateQ (primElimL AuthSpecC P)
            ((liftGdh1 (rootSessScanC F.K_on)
              (.pair (.pair (.fst (.fst (.snd (.snd (.snd .v2))))) .v1)
                (.pair (Expr.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
                  (auxFgRootSessE (.fst (.snd (.snd .v2))))))).eval
              (.cons sr (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2)))
                  (.cons tup₂ ρ₂)))) = pure none := by
        change simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 (rootSessScanC F.K_on) _).eval _) = _
        rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim]
        have hArg : projVal rootScanArgTy
            ((Expr.pair (.pair (.fst (.fst (.snd (.snd (.snd .v2))))) .v1)
              (.pair (Expr.caseOpt (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1)))
                (auxFgRootSessE (.fst (.snd (.snd .v2)))))).eval
              (.cons sr (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₂ ρ₂)))) =
            ((inp.1, Sum.inl (inp.2, P.isCanonical inp.2)),
              ((Expr.caseOpt (O := pqAtomicOps) (.fst .v0) (.nat 0) (.add (.snd .v0) (.nat 1))).eval (.cons sr .nil),
               projVal (.list seqRootEntryTy) aux.2.2.2.1)) := by
          simp only [auxFgRootSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, tup₂]
          change ((inp.1, projVal fgPosTy (embedVal fgPosTy _)), _) = _; rw [projVal_embedVal]; cases sr.1 <;> rfl
        rw [hArg, rootSessScanC_none_of_not_both32 hP F.K_on inp.1 inp.2 _ _ hBoth hAuxInv]; rfl
      rw [comp_ret_eval, simulateQ_bind, simulateQ_bind, simulateQ_pure, pure_bind, hScanNone, pure_bind]
      rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
      simp only [Expr.eval, Expr.v0, Env.get]
      rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
      simp only [Expr.eval, Expr.v1, Env.get]
      cases hSr1 : sr.1 with
      | none =>
        rw [comp_bind_eval, comp_bind_eval]
        refine sim_map_bind_eq scrubCoreOut (by rw [liftGdh0_eval, liftGdh0_eval]) fun pair64 _ => ?_
        rw [comp_bind_eval, comp_bind_eval]
        refine sim_map_bind_eq scrubCoreOut
          (congrArg _ (avlInsertAtPathC_eval_congr F.K_cap
            (by dsimp only [AuthGapDhK.auxFgRootRoAvlE, Expr.eval, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
            (by dsimp only [Expr.eval, Expr.v2]; simp only [ckx_get_succ, ckx_get_zero])
            (by dsimp only [Expr.eval, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
            (by dsimp only [auxFgRootCtrE, Expr.eval, Expr.v0, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]))) fun newAvl _ => ?_
        rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
        simp only [aRootKdfAtomicE, Expr.eval, Expr.v4, Expr.v5, Env.get,
          auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE, auxFgRootCtrE, auxRawAvlE,
          fgAuxMkE, scrubCoreOut, tup₁, tup₂]
        rw [liftExpr1_eval, liftExpr1_eval]; dsimp only [Expr.eval]; simp only [ckx_get_succ, ckx_get_zero]
        unfold simPrependRootE
        refine congrArg (fun s => (pure (_, ((s, _), _)) : OracleComp (PrimBaseSpec + AuthSpecC) fgCoreOutTy.denote)) ?_
        rw [liftExpr2_eval, liftExpr2_eval, scrubSimAtom_embedVal]
        refine congrArg (embedVal fgSimTy) ?_
        have hC : (roRootBoth32E (.fst (.snd (.snd (.snd .v5))))).eval
            (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none (.cons sr
              (.cons dummyPosAtom (.cons tup₁ ρ₁)))))) = false := by rw [roRootBoth32E_eval]; exact hBoth
        have hE1 : projVal rootEntryTy ((((roRootBoth32E (.fst (.snd (.snd (.snd .v5))))).ite
              (aop (.pbytesTakeK 32 32) (.fst (.fst (.snd (.snd (.snd .v5))))))
              (aop (.pbytesLit 32 []) .unit)).pair (.pair .v4 .v1)).eval
            (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none (.cons sr
              (.cons dummyPosAtom (.cons tup₁ ρ₁))))))) =
            ([], (Sum.inl ([], false), projVal (.prod (B 32) (B 32)) pair64)) := by
          dsimp only [Expr.eval]; rw [hC]; simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [Expr.eval, Expr.v1, Expr.v4, Expr.v5, tup₁]; simp only [ckx_get_succ, ckx_get_zero, ← hDum]; rfl
        have hE2 : projVal rootEntryTy (((Expr.fst (O := pqAtomicOps) (.fst (.snd (.snd (.snd .v5))))).pair
            (.pair .v4 .v1)).eval
            (.cons newAvl (.cons pair64 (Env.cons (t := .opt (embedTy seqRootEntryTy)) none (.cons sr
              (.cons (embedVal fgPosTy (Sum.inl (inp.2, P.isCanonical inp.2))) (.cons tup₂ ρ₂))))))) =
            (inp.1, (Sum.inl (inp.2, P.isCanonical inp.2), projVal (.prod (B 32) (B 32)) pair64)) := by
          dsimp only [Expr.eval, Expr.v1, Expr.v4, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
          change (inp.1, (projVal fgPosTy (embedVal fgPosTy _), _)) = _; rw [projVal_embedVal]
        dsimp only [Expr.v1, Expr.v4, Expr.v5, tup₁, tup₂] at hE1 hE2
        rw [hE1, hE2]
        have hScrubFalse : scrubRootEntry (inp.1, (Sum.inl (inp.2, P.isCanonical inp.2), projVal (.prod (B 32)
            (B 32)) pair64)) =
            ([], (Sum.inl ([], false), projVal (.prod (B 32) (B 32)) pair64)) := by
          simp only [scrubRootEntry, posIs32, hBoth, Bool.false_eq_true, ↓reduceIte]
        dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, Var.vz, Var.vs, Expr.eval, tup₁, tup₂]
        simp only [ckx_get_succ, ckx_get_zero, projVal_scrubSimAtom, scrubSim_mk, List.map_cons, hScrubFalse]
      | some v0 =>
        dsimp only; rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
        dsimp only [aRootKdfAtomicE, Expr.eval, Expr.v0, Expr.v4, scrubCoreOut, tup₁, tup₂]; rw [liftExpr1_eval, liftExpr1_eval]; dsimp only [Expr.eval]; simp only [ckx_get_succ, ckx_get_zero]

/-! ### Remaining core arms (`roQuery`, `revealDh`, `initPrin`, `corrupt`, `genOPK`, `registerKey`, `genSPK`, `send`, `recv`) -/

private theorem aDrKeyAtomicE_congr {Γ : List (Ty pqAtomicSig)}
    (dkE : Expr pqAtomicOps Γ (embedTy drKeyTy)) (ρ₁ ρ₂ : Env Γ) (h : dkE.eval ρ₁ = dkE.eval ρ₂) :
    (AuthCoreK.aDrKeyAtomicE dkE).eval ρ₁ = (AuthCoreK.aDrKeyAtomicE dkE).eval ρ₂ := by
  dsimp only [AuthCoreK.aDrKeyAtomicE]
  rw [liftExpr1_eval, liftExpr1_eval, h]

private theorem simPrependLogE_scrub {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ₁ ρ₂ : Env Γ)
    (hSim : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂)) (hSec : secE.eval ρ₁ = secE.eval ρ₂) :
    (simPrependLogE simE secE).eval ρ₁ = scrubSimAtom ((simPrependLogE simE secE).eval ρ₂) := by
  unfold simPrependLogE
  rw [liftExpr2_eval, liftExpr2_eval, hSim, hSec, scrubSimAtom_embedVal]
  dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_succ, ckx_get_zero, projVal_scrubSimAtom, scrubSim_mk]

private theorem simPrependRawAndLogE_scrub {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (secDkE : Expr pqAtomicOps Γ (.prod (PB 192) (embedTy drKeyTy))) (ρ₁ ρ₂ : Env Γ)
    (hSim : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂)) (hSecDk : secDkE.eval ρ₁ = secDkE.eval ρ₂) :
    (simPrependRawAndLogE simE secDkE).eval ρ₁ =
      scrubSimAtom ((simPrependRawAndLogE simE secDkE).eval ρ₂) := by
  unfold simPrependRawAndLogE
  rw [liftExpr2_eval, liftExpr2_eval, hSim, hSecDk, scrubSimAtom_embedVal]
  dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_succ, ckx_get_zero, projVal_scrubSimAtom, scrubSim_mk]

private theorem simPrependFgAndLogE_scrub {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (pkSecDkE : Expr pqAtomicOps Γ
      (.prod (embedTy patchKeyTy) (.prod (PB 192) (embedTy drKeyTy)))) (ρ₁ ρ₂ : Env Γ)
    (hSim : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂)) (hP : pkSecDkE.eval ρ₁ = pkSecDkE.eval ρ₂) :
    (simPrependFgAndLogE simE pkSecDkE).eval ρ₁ =
      scrubSimAtom ((simPrependFgAndLogE simE pkSecDkE).eval ρ₂) := by
  unfold simPrependFgAndLogE
  rw [liftExpr2_eval, liftExpr2_eval, hSim, hP, scrubSimAtom_embedVal]
  dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_succ, ckx_get_zero, projVal_scrubSimAtom, scrubSim_mk]

private theorem simPrependLogE_fgL {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    (projVal fgSimTy ((simPrependLogE simE secE).eval ρ)).2.1 = (projVal fgSimTy (simE.eval ρ)).2.1 := by
  unfold simPrependLogE
  rw [liftExpr2_eval, projVal_embedVal]
  dsimp only [fsUpd, fsL, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_zero]

private theorem simPrependLogE_rootL {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (secE : Expr pqAtomicOps Γ (PB 192)) (ρ : Env Γ) :
    (projVal fgSimTy ((simPrependLogE simE secE).eval ρ)).2.2.1 = (projVal fgSimTy (simE.eval ρ)).2.2.1 := by
  unfold simPrependLogE
  rw [liftExpr2_eval, projVal_embedVal]
  dsimp only [fsUpd, fsRootL, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_zero]

private theorem simPrependRawAndLogE_fgL {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (secDkE : Expr pqAtomicOps Γ (.prod (PB 192) (embedTy drKeyTy))) (ρ : Env Γ) :
    (projVal fgSimTy ((simPrependRawAndLogE simE secDkE).eval ρ)).2.1 = (projVal fgSimTy (simE.eval ρ)).2.1 := by
  unfold simPrependRawAndLogE
  rw [liftExpr2_eval, projVal_embedVal]
  dsimp only [fsUpd, fsL, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_zero]

private theorem simPrependRawAndLogE_rootL {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (secDkE : Expr pqAtomicOps Γ (.prod (PB 192) (embedTy drKeyTy))) (ρ : Env Γ) :
    (projVal fgSimTy ((simPrependRawAndLogE simE secDkE).eval ρ)).2.2.1 =
      (projVal fgSimTy (simE.eval ρ)).2.2.1 := by
  unfold simPrependRawAndLogE
  rw [liftExpr2_eval, projVal_embedVal]
  dsimp only [fsUpd, fsRootL, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_zero]

private theorem simPrependFgAndLogE_fgL {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (pkSecDkE : Expr pqAtomicOps Γ
      (.prod (embedTy patchKeyTy) (.prod (PB 192) (embedTy drKeyTy)))) (ρ : Env Γ)
    (hdkLen : (projVal drKeyTy (pkSecDkE.eval ρ).2.2).1.length = 32)
    (hFg : ∀ e ∈ (projVal fgSimTy (simE.eval ρ)).2.1, e.2.2.2.2.2.1.length = 32) :
    ∀ e ∈ (projVal fgSimTy ((simPrependFgAndLogE simE pkSecDkE).eval ρ)).2.1, e.2.2.2.2.2.1.length = 32 := by
  unfold simPrependFgAndLogE
  rw [liftExpr2_eval, projVal_embedVal]
  intro e he
  dsimp only [fsUpd, fsL, Var.vz, Var.vs, Expr.eval] at he
  simp only [ckx_get_succ, ckx_get_zero] at he
  exact (List.mem_cons.mp he).elim (fun h => h ▸ hdkLen) (hFg e)

private theorem simPrependFgAndLogE_rootL {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (pkSecDkE : Expr pqAtomicOps Γ
      (.prod (embedTy patchKeyTy) (.prod (PB 192) (embedTy drKeyTy)))) (ρ : Env Γ) :
    (projVal fgSimTy ((simPrependFgAndLogE simE pkSecDkE).eval ρ)).2.2.1 =
      (projVal fgSimTy (simE.eval ρ)).2.2.1 := by
  unfold simPrependFgAndLogE
  rw [liftExpr2_eval, projVal_embedVal]
  dsimp only [fsUpd, fsRootL, Var.vz, Var.vs, Expr.eval]
  simp only [ckx_get_zero]

set_option linter.constructorNameAsVariable false in
attribute [local irreducible] AuthGapDhK.simPrependLogE AuthGapDhK.simPrependRawAndLogE
  AuthGapDhK.simPrependFgAndLogE in
private theorem fgCoreArm_roQuery_scrub_and_pres (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hSecEq : secE.eval ρ₁ = secE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  refine ⟨.of_eq ?_, ?_⟩
  · have hRawEq :
        (fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ₁ =
          scrubCoreOut <$> (fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ₂ := by
      let simA := simE.eval ρ₂
      let sigB := sigBE.eval ρ₂
      let aux := auxE.eval ρ₂
      let sec := secE.eval ρ₂
      let secB192E := aop (.pbytesToBytes 192) secE
      let secB192 := secB192E.eval ρ₂
      have hSecB192Eq : secB192E.eval ρ₁ = secB192 := by
        dsimp only [secB192E, secB192, aop, Expr.eval]; rw [hSecEq]
      let tupTy : Ty pqAtomicSig :=
        .prod (embedTy fgSimTy) (.prod .nat (.prod fgAuthShadowAuxTy (.prod (PB 192) (_root_.ReductionDsl.B 192))))
      let tup₁ : tupTy.denote := (scrubSimAtom simA, (sigB, (aux, (sec, secB192))))
      let tup₂ : tupTy.denote := (simA, (sigB, (aux, (sec, secB192))))
      unfold fgCoreArm_roQuery
      rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind]
      have ht₁ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair secE secB192E)))).eval ρ₁ = tup₁ := by
        dsimp only [Expr.eval, tup₁, simA, sigB, aux, sec]
        rw [hSimScrub, hSigB, hAuxEq, hSecEq, hSecB192Eq]
      have ht₂ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair secE secB192E)))).eval ρ₂ = tup₂ := rfl
      rw [ht₁, ht₂, comp_bind_eval, comp_bind_eval]
      refine map_bind_congr_raw scrubCoreOut
        (by
          rw [liftGdh1_eval, liftGdh1_eval]
          exact congrArg (fun a => embedVal _ <$> liftGdhToSign (roParsedPrePosC.eval (.cons a .nil)))
            (by dsimp only [Expr.eval, Expr.v0, tup₁, tup₂]; rw [ckx_get_zero, ckx_get_zero]))
        fun pkOpt => ?_
      rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
      dsimp only [Expr.eval, Expr.v0]; rw [ckx_get_zero, ckx_get_zero]
      cases pkOpt with
      | none =>
        dsimp only []
        rw [comp_bind_eval, comp_bind_eval]
        refine map_bind_congr_raw scrubCoreOut
          (avlSearchB192C_eval_congr F.K_cap
            (by dsimp only [auxRawAvlE, Expr.eval, Expr.v1, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
            (by dsimp only [Expr.eval, Expr.v1, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]))
          fun sr => ?_
        rcases sr with ⟨_ | v0, srPath⟩
        · rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
          dsimp only [Expr.eval, Expr.v0]; rw [ckx_get_zero, ckx_get_zero]; dsimp only []
          rw [comp_bind_eval, comp_bind_eval]
          refine map_bind_congr_raw scrubCoreOut (by rw [liftGdh0_eval, liftGdh0_eval]) fun dk => ?_
          rw [comp_bind_eval, comp_bind_eval]
          refine map_bind_congr_raw scrubCoreOut
            (avlInsertAtPathC_eval_congr F.K_cap
              (by dsimp only [auxRawAvlE, Expr.eval, Expr.v3, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v1]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v3, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v0]; rw [ckx_get_zero, ckx_get_zero])) fun newAvl => ?_
          rw [comp_ret_eval, comp_ret_eval, map_pure]
          dsimp only [Expr.eval, scrubCoreOut]
          refine congrArg pure (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_))
          · exact aDrKeyAtomicE_congr _ _ _ (by dsimp only [Expr.eval, Expr.v1]; simp only [ckx_get_succ, ckx_get_zero])
          · exact simPrependRawAndLogE_scrub _ _ _ _
              (by dsimp only [Expr.eval, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v1, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
          · dsimp only [Expr.eval, Expr.v4, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
          · dsimp only [Expr.eval, Expr.v0, Expr.v4, auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE,
              auxFgRootCtrE, AuthGapDhK.auxFgRootRoAvlE, fgAuxMkE, tup₁, tup₂]
            simp only [ckx_get_succ, ckx_get_zero]
        · rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
          dsimp only [Expr.eval, Expr.v0]; rw [ckx_get_zero, ckx_get_zero]; dsimp only []
          rw [comp_ret_eval, comp_ret_eval, map_pure]
          dsimp only [Expr.eval, scrubCoreOut]
          refine congrArg pure (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_))
          · exact aDrKeyAtomicE_congr _ _ _ (by dsimp only [Expr.eval, Expr.v0]; simp only [ckx_get_zero])
          · exact simPrependLogE_scrub _ _ _ _
              (by dsimp only [Expr.eval, Expr.v3, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v3, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
          · dsimp only [Expr.eval, Expr.v3, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
          · dsimp only [Expr.eval, Expr.v3, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
      | some pkA =>
        dsimp only []
        rw [comp_bind_eval, comp_bind_eval]
        refine map_bind_congr_raw scrubCoreOut
          (avlSearchB192C_eval_congr F.K_cap
            (by dsimp only [auxFgRoAvlE, Expr.eval, Expr.v2, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
            (by dsimp only [Expr.eval, Expr.v2, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])) fun sr => ?_
        rw [comp_bind_eval, comp_bind_eval]
        refine map_bind_congr_raw scrubCoreOut
          (by
            rw [liftGdh1_eval, liftGdh1_eval]
            refine congrArg (fun a => embedVal _ <$> liftGdhToSign ((fgSessScanC F.K_on).eval (.cons a .nil))) ?_
            dsimp only [auxFgSessE, Expr.eval, Expr.v0, Expr.v1, Expr.v3, tup₁, tup₂]
            simp only [ckx_get_succ, ckx_get_zero]) fun scanOpt => ?_
        rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
        dsimp only [Expr.eval, Expr.v0]; rw [ckx_get_zero, ckx_get_zero]
        cases scanOpt with
        | some seA =>
          dsimp only []
          rw [comp_ret_eval, comp_ret_eval, map_pure]
          dsimp only [Expr.eval, scrubCoreOut]
          refine congrArg pure (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_))
          · exact aDrKeyAtomicE_congr _ _ _ (by dsimp only [Expr.eval, Expr.v0]; simp only [ckx_get_zero])
          · exact simPrependLogE_scrub _ _ _ _
              (by dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
              (by dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
          · dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
          · dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
        | none =>
          dsimp only []
          rcases sr with ⟨_ | v0, srPath⟩
          · rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
            dsimp only [Expr.eval, Expr.v1]; rw [ckx_get_succ, ckx_get_zero, ckx_get_succ, ckx_get_zero]; dsimp only []
            rw [comp_bind_eval, comp_bind_eval]
            refine map_bind_congr_raw scrubCoreOut (by rw [liftGdh0_eval, liftGdh0_eval]) fun dk => ?_
            rw [comp_bind_eval, comp_bind_eval]
            refine map_bind_congr_raw scrubCoreOut
              (avlInsertAtPathC_eval_congr F.K_cap
                (by dsimp only [auxFgRoAvlE, Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
                (by dsimp only [Expr.eval, Expr.v2]; simp only [ckx_get_succ, ckx_get_zero])
                (by dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
                (by dsimp only [auxFgCtrE, Expr.eval, Expr.v0, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])) fun newAvl => ?_
            rw [comp_ret_eval, comp_ret_eval, map_pure]
            dsimp only [Expr.eval, scrubCoreOut]
            refine congrArg pure (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_))
            · exact aDrKeyAtomicE_congr _ _ _ (by dsimp only [Expr.eval, Expr.v1]; simp only [ckx_get_succ, ckx_get_zero])
            · exact simPrependFgAndLogE_scrub _ _ _ _
                (by dsimp only [Expr.eval, Expr.v6, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
                (by dsimp only [Expr.eval, Expr.v1, Expr.v4, Expr.v6, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
            · dsimp only [Expr.eval, Expr.v6, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
            · dsimp only [Expr.eval, Expr.v0, Expr.v6, auxFgSessE, auxFgCtrE, auxFgRootSessE,
                auxFgRootCtrE, AuthGapDhK.auxFgRootRoAvlE, auxRawAvlE, fgAuxMkE, tup₁, tup₂]
              simp only [ckx_get_succ, ckx_get_zero]
          · rw [comp_caseOpt_eval]; (conv_rhs => rw [comp_caseOpt_eval])
            dsimp only [Expr.eval, Expr.v1]; rw [ckx_get_succ, ckx_get_zero, ckx_get_succ, ckx_get_zero]; dsimp only []
            rw [comp_ret_eval, comp_ret_eval, map_pure]
            dsimp only [Expr.eval, scrubCoreOut]
            refine congrArg pure (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_))
            · exact aDrKeyAtomicE_congr _ _ _ (by dsimp only [Expr.eval, Expr.v0]; simp only [ckx_get_zero])
            · exact simPrependLogE_scrub _ _ _ _
                (by dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
                (by dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero])
            · dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
            · dsimp only [Expr.eval, Expr.v5, tup₁, tup₂]; simp only [ckx_get_succ, ckx_get_zero]
    rw [hRawEq]
    exact simulateQ_map (primElimL AuthSpecC P) _ scrubCoreOut
  · generalize hoa : (fgCoreArm_roQuery F simE sigBE auxE secE).eval ρ₂ = oa
    intro r hr0
    have hr : r ∈ support oa := mem_support_simulateQ (primElimL AuthSpecC P) oa hr0
    rw [← hoa] at hr; clear hoa oa hr0
    have hrBase : AuthSimBaseInv P (projVal fgSimTy r.2.1.1) := roArm_pres P F simE sigBE auxE secE ρ₂ hSimInv.1 r hr
    let secB192E := aop (.pbytesToBytes 192) secE
    let tup₂ := (simE.eval ρ₂, (sigBE.eval ρ₂, (auxE.eval ρ₂, (secE.eval ρ₂, secB192E.eval ρ₂))))
    unfold fgCoreArm_roQuery at hr
    rw [comp_bind_eval, comp_ret_eval, pure_bind] at hr
    have ht₂ : (Expr.pair simE (.pair sigBE (.pair auxE (.pair secE secB192E)))).eval ρ₂ = tup₂ := rfl
    rw [ht₂, comp_bind_eval, mem_support_bind_iff] at hr
    obtain ⟨pkOpt, _, hr⟩ := hr
    rw [comp_caseOpt_eval] at hr; dsimp only [Expr.eval, Expr.v0] at hr; simp only [ckx_get_zero] at hr
    cases pkOpt with
    | none =>
      dsimp only [] at hr
      rw [comp_bind_eval, mem_support_bind_iff] at hr; obtain ⟨sr, _, hr⟩ := hr
      rw [comp_caseOpt_eval] at hr; dsimp only [Expr.eval, Expr.v0] at hr; simp only [ckx_get_zero] at hr
      cases hsr : sr.1 with
      | none =>
        simp only [hsr] at hr
        rw [comp_bind_eval, mem_support_bind_iff] at hr; obtain ⟨dk, _, hr⟩ := hr
        rw [comp_bind_eval, mem_support_bind_iff] at hr; obtain ⟨newAvl, _, hr⟩ := hr
        rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr; subst hr
        refine ⟨⟨hrBase, ?_, ?_⟩, ?_⟩
        · dsimp only [Expr.eval]; rw [simPrependRawAndLogE_fgL]; dsimp only [Expr.eval, Expr.v4, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.1
        · dsimp only [Expr.eval]; rw [simPrependRawAndLogE_rootL]; dsimp only [Expr.eval, Expr.v4, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.2
        · dsimp only [Expr.eval, Expr.v0, Expr.v4, auxFgSessE, auxFgCtrE, auxFgRoAvlE, auxFgRootSessE,
            auxFgRootCtrE, AuthGapDhK.auxFgRootRoAvlE, fgAuxMkE, tup₂]
          simp only [ckx_get_succ, ckx_get_zero]; exact hAuxInv
      | some v0 =>
        simp only [hsr] at hr; rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr; subst hr
        refine ⟨⟨hrBase, ?_, ?_⟩, ?_⟩
        · dsimp only [Expr.eval]; rw [simPrependLogE_fgL]; dsimp only [Expr.eval, Expr.v3, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.1
        · dsimp only [Expr.eval]; rw [simPrependLogE_rootL]; dsimp only [Expr.eval, Expr.v3, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.2
        · dsimp only [Expr.eval, Expr.v3, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hAuxInv
    | some pkA =>
      dsimp only [] at hr
      rw [comp_bind_eval, mem_support_bind_iff] at hr; obtain ⟨sr, _, hr⟩ := hr
      rw [comp_bind_eval, mem_support_bind_iff] at hr; obtain ⟨scanOpt, _, hr⟩ := hr
      rw [comp_caseOpt_eval] at hr; dsimp only [Expr.eval, Expr.v0] at hr; simp only [ckx_get_zero] at hr
      cases scanOpt with
      | some seA =>
        dsimp only [] at hr; rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr; subst hr
        refine ⟨⟨hrBase, ?_, ?_⟩, ?_⟩
        · dsimp only [Expr.eval]; rw [simPrependLogE_fgL]; dsimp only [Expr.eval, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.1
        · dsimp only [Expr.eval]; rw [simPrependLogE_rootL]; dsimp only [Expr.eval, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.2
        · dsimp only [Expr.eval, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hAuxInv
      | none =>
        dsimp only [] at hr
        rw [comp_caseOpt_eval] at hr
        dsimp only [Expr.eval, Expr.v1] at hr
        simp only [ckx_get_succ, ckx_get_zero] at hr
        cases hsr : sr.1 with
        | some v0 =>
          simp only [hsr] at hr; rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr; subst hr
          refine ⟨⟨hrBase, ?_, ?_⟩, ?_⟩
          · dsimp only [Expr.eval]; rw [simPrependLogE_fgL]; dsimp only [Expr.eval, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.1
          · dsimp only [Expr.eval]; rw [simPrependLogE_rootL]; dsimp only [Expr.eval, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.2
          · dsimp only [Expr.eval, Expr.v5, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hAuxInv
        | none =>
          simp only [hsr] at hr
          rw [comp_bind_eval, mem_support_bind_iff] at hr; obtain ⟨dk, hdk, hr⟩ := hr
          have hdkLen := liftGdh0_sampleDrKey96C_rk_len_32 _ hdk
          rw [comp_bind_eval, mem_support_bind_iff] at hr; obtain ⟨newAvl, _, hr⟩ := hr
          rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr; subst hr
          refine ⟨⟨hrBase, ?_, ?_⟩, ?_⟩
          · dsimp only [Expr.eval]
            refine simPrependFgAndLogE_fgL _ _ _ ?_ ?_
            · dsimp only [Expr.eval, Expr.v1]; simp only [ckx_get_succ, ckx_get_zero]; exact hdkLen
            · dsimp only [Expr.eval, Expr.v6, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.1
          · dsimp only [Expr.eval]; rw [simPrependFgAndLogE_rootL]; dsimp only [Expr.eval, Expr.v6, tup₂]; simp only [ckx_get_succ, ckx_get_zero]; exact hSimInv.2.2
          · dsimp only [Expr.eval, Expr.v0, Expr.v6, auxFgSessE, auxFgCtrE,
              auxFgRootSessE, auxFgRootCtrE, AuthGapDhK.auxFgRootRoAvlE, auxRawAvlE, fgAuxMkE, tup₂]
            simp only [ckx_get_succ, ckx_get_zero]; exact hAuxInv

private theorem fgCoreArm_revealDh_scrub_and_pres (P : Primitives)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_revealDh simE sigBE auxE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_revealDh simE sigBE auxE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_revealDh simE sigBE auxE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  refine ⟨.of_eq ?_, ?_⟩
  · unfold fgCoreArm_revealDh
    rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
    dsimp only [aNoneAtomicE, Expr.eval, scrubCoreOut]
    rw [hSimScrub, hSigB, hAuxEq]
  · intro r hr
    dsimp only [fgCoreArm_revealDh, Comp.eval, Expr.eval] at hr
    rw [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact ⟨hSimInv, hAuxInv⟩

private theorem coreArm_liftGdh1_scrub_and_pres {P : Primitives} {a : Ty pqSig}
    {Γ : List (Ty pqAtomicSig)}
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (legC : Comp pqxdhOps pqGapDhIface [a] (.prod authRespTy fgSimTy))
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    (ρ₁ ρ₂ : Env Γ)
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hAux : AuxRootSess32Inv (auxE.eval ρ₂))
    (hScrub : (legC.eval (.cons (projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁))) .nil)) =
      Prod.map id scrubSim <$>
        (legC.eval (.cons (projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂))) .nil)))
    (hPres : ∀ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        (legC.eval (.cons (projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂))) .nil))),
      AuthSimFullInv P rL.2) :
    let postE : Expr pqAtomicOps
      (embedTy (.prod authRespTy fgSimTy) :: .prod .nat fgAuthShadowAuxTy :: Γ) fgCoreOutTy :=
      .pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1))
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((Comp.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 legC argE) (.ret postE))).eval ρ₁))
      (scrubCoreOut <$> simulateQ (primElimL AuthSpecC P)
        ((Comp.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 legC argE) (.ret postE))).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((Comp.bind (.ret (.pair sigBE auxE)) (.bind (liftGdh1 legC argE) (.ret postE))).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  intro postE
  refine ⟨.of_eq ?_, ?_⟩
  · rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
      comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind]
    change (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 legC argE).eval _) >>=
        fun x => simulateQ (primElimL sigAndDdhSpec P) ((Comp.ret postE).eval _)) =
      scrubCoreOut <$> (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 legC argE).eval _) >>=
        fun x => simulateQ (primElimL sigAndDdhSpec P) ((Comp.ret postE).eval _))
    rw [liftGdh1_eval, liftGdh1_eval, hScrub, liftGdhToSign_map, Functor.map_map,
      simulateQ_map, simulateQ_map]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_eq rfl fun rL => ?_
    simp only [Function.comp_def, pure_bind]
    dsimp only [Comp.eval, postE, Expr.eval, Expr.v0, Expr.v1, scrubCoreOut, Prod.map]
    simp only [ckx_get_succ, ckx_get_zero]
    change pure (embedVal authRespTy rL.1, ((embedVal fgSimTy (scrubSim rL.2), sigBE.eval ρ₁), auxE.eval ρ₁)) =
      pure (embedVal authRespTy rL.1, ((scrubSimAtom (embedVal fgSimTy rL.2), sigBE.eval ρ₂), auxE.eval ρ₂))
    rw [scrubSimAtom_embedVal, hSigB, hAuxEq]
  · intro r hr
    rw [comp_bind_eval, comp_ret_eval, pure_bind, comp_bind_eval, simulateQ_bind,
      mem_support_bind_iff] at hr
    obtain ⟨w, hw, hr⟩ := hr
    obtain ⟨rL, hrL, rfl⟩ := mem_sim_liftGdh1C hw
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    refine ⟨?_, hAux⟩
    change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy rL.2))
    rw [projVal_embedVal]
    exact hPres rL hrL

private abbrev fScrubPair : (Ty.prod authRespTy fgSimTy).denote → (Ty.prod authRespTy fgSimTy).denote :=
  Prod.map id scrubSim

private theorem pair_fsUpd_lists {Δ : List (Ty pqSig)} {powsTy : Ty pqSig}
    {respE : Expr pqxdhOps Δ authRespTy} {simE : Expr pqxdhOps Δ fgSimTy}
    {baseE : Expr pqxdhOps Δ authStateTy} {powsE : Expr pqxdhOps Δ powsTy} {ρ : Env Δ}
    {fg0 : (Ty.list fgPatchEntryTy).denote} {rt0 : (Ty.list rootEntryTy).denote}
    (h1 : (fsL simE).eval ρ = fg0) (h2 : (fsRootL simE).eval ρ = rt0) :
    ((Expr.pair respE (.pair baseE (.pair (fsL simE) (.pair (fsRootL simE)
      (.pair (fsRaw simE) (.pair (fsLog simE) (.pair (fsResp simE) powsE))))))).eval ρ).2.2.1 = fg0 ∧
    ((Expr.pair respE (.pair baseE (.pair (fsL simE) (.pair (fsRootL simE)
      (.pair (fsRaw simE) (.pair (fsLog simE) (.pair (fsResp simE) powsE))))))).eval ρ).2.2.2.1 = rt0 :=
  ⟨h1, h2⟩

private theorem pair_aNone_lists {Δ : List (Ty pqSig)}
    {respE : Expr pqxdhOps Δ authRespTy} {simE : Expr pqxdhOps Δ fgSimTy} {ρ : Env Δ}
    {fg0 : (Ty.list fgPatchEntryTy).denote} {rt0 : (Ty.list rootEntryTy).denote}
    (h1 : (simE.eval ρ).2.1 = fg0) (h2 : (simE.eval ρ).2.2.1 = rt0) :
    ((Expr.pair respE simE).eval ρ).2.2.1 = fg0 ∧
    ((Expr.pair respE simE).eval ρ).2.2.2.1 = rt0 :=
  ⟨h1, h2⟩

private theorem triple_fsUpd_lists {Δ : List (Ty pqSig)} {powsTy : Ty pqSig}
    {respE : Expr pqxdhOps Δ authRespTy} {simE : Expr pqxdhOps Δ fgSimTy}
    {baseE : Expr pqxdhOps Δ authStateTy} {powsE : Expr pqxdhOps Δ powsTy}
    {sigBE : Expr pqxdhOps Δ .nat} {ρ : Env Δ}
    {fg0 : (Ty.list fgPatchEntryTy).denote} {rt0 : (Ty.list rootEntryTy).denote}
    (h1 : (fsL simE).eval ρ = fg0) (h2 : (fsRootL simE).eval ρ = rt0) :
    ((Expr.pair respE (.pair (.pair baseE (.pair (fsL simE) (.pair (fsRootL simE)
      (.pair (fsRaw simE) (.pair (fsLog simE) (.pair (fsResp simE) powsE)))))) sigBE)).eval ρ).2.1.2.1 = fg0 ∧
    ((Expr.pair respE (.pair (.pair baseE (.pair (fsL simE) (.pair (fsRootL simE)
      (.pair (fsRaw simE) (.pair (fsLog simE) (.pair (fsResp simE) powsE)))))) sigBE)).eval ρ).2.1.2.2.1 = rt0 :=
  ⟨h1, h2⟩

private theorem triple_aNone_lists {Δ : List (Ty pqSig)}
    {respE : Expr pqxdhOps Δ authRespTy} {simE : Expr pqxdhOps Δ fgSimTy}
    {sigBE : Expr pqxdhOps Δ .nat} {ρ : Env Δ}
    {fg0 : (Ty.list fgPatchEntryTy).denote} {rt0 : (Ty.list rootEntryTy).denote}
    (h1 : (simE.eval ρ).2.1 = fg0) (h2 : (simE.eval ρ).2.2.1 = rt0) :
    ((Expr.pair respE (.pair simE sigBE)).eval ρ).2.1.2.1 = fg0 ∧
    ((Expr.pair respE (.pair simE sigBE)).eval ρ).2.1.2.2.1 = rt0 :=
  ⟨h1, h2⟩

private theorem fScrubPair_fsUpd_ret_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    {respE₁ : Expr pqxdhOps Δ₁ authRespTy} {simE₁ : Expr pqxdhOps Δ₁ fgSimTy}
    {baseE₁ : Expr pqxdhOps Δ₁ authStateTy}
    {powsE₁ : Expr pqxdhOps Δ₁ (.list (.prod (B 32) (B 32)))} {ρ₁ : Env Δ₁}
    {respE₂ : Expr pqxdhOps Δ₂ authRespTy} {simE₂ : Expr pqxdhOps Δ₂ fgSimTy}
    {baseE₂ : Expr pqxdhOps Δ₂ authStateTy}
    {powsE₂ : Expr pqxdhOps Δ₂ (.list (.prod (B 32) (B 32)))} {ρ₂ : Env Δ₂}
    (hResp : respE₁.eval ρ₁ = respE₂.eval ρ₂)
    (hSim : simE₁.eval ρ₁ = scrubSim (simE₂.eval ρ₂))
    (hBase : baseE₁.eval ρ₁ = baseE₂.eval ρ₂)
    (hPows : powsE₁.eval ρ₁ = powsE₂.eval ρ₂) :
    (Expr.pair respE₁ (fsUpd simE₁ (base := baseE₁) (pows := powsE₁))).eval ρ₁ =
      fScrubPair ((Expr.pair respE₂ (fsUpd simE₂ (base := baseE₂) (pows := powsE₂))).eval ρ₂) := by
  dsimp only [fsUpd, fsL, fsRootL, fsRaw, fsLog, fsResp, Expr.eval, fScrubPair, Prod.map, id_eq]
  rw [hResp, hBase, hPows, hSim, scrubSim_mk, scrubSim_mk]

private theorem fScrubTriple_fsUpd_ret_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    {respE₁ : Expr pqxdhOps Δ₁ authRespTy} {simE₁ : Expr pqxdhOps Δ₁ fgSimTy}
    {baseE₁ : Expr pqxdhOps Δ₁ authStateTy}
    {powsE₁ : Expr pqxdhOps Δ₁ (.list (.prod (B 32) (B 32)))}
    {sigBE₁ : Expr pqxdhOps Δ₁ .nat} {ρ₁ : Env Δ₁}
    {respE₂ : Expr pqxdhOps Δ₂ authRespTy} {simE₂ : Expr pqxdhOps Δ₂ fgSimTy}
    {baseE₂ : Expr pqxdhOps Δ₂ authStateTy}
    {powsE₂ : Expr pqxdhOps Δ₂ (.list (.prod (B 32) (B 32)))}
    {sigBE₂ : Expr pqxdhOps Δ₂ .nat} {ρ₂ : Env Δ₂}
    (hResp : respE₁.eval ρ₁ = respE₂.eval ρ₂)
    (hSim : simE₁.eval ρ₁ = scrubSim (simE₂.eval ρ₂))
    (hBase : baseE₁.eval ρ₁ = baseE₂.eval ρ₂)
    (hPows : powsE₁.eval ρ₁ = powsE₂.eval ρ₂)
    (hSigB : sigBE₁.eval ρ₁ = sigBE₂.eval ρ₂) :
    (Expr.pair respE₁ (.pair (fsUpd simE₁ (base := baseE₁) (pows := powsE₁)) sigBE₁)).eval ρ₁ =
      (fun r : (Ty.prod authRespTy (.prod fgSimTy .nat)).denote => (r.1, (scrubSim r.2.1, r.2.2)))
        ((Expr.pair respE₂ (.pair (fsUpd simE₂ (base := baseE₂) (pows := powsE₂)) sigBE₂)).eval ρ₂) := by
  dsimp only [fsUpd, fsL, fsRootL, fsRaw, fsLog, fsResp, Expr.eval]
  rw [hResp, hBase, hPows, hSigB, hSim, scrubSim_mk, scrubSim_mk]

private theorem a1gInitPrin2LegC_scrub (F : AuthKindFuels)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) (u : (Ty.nat : Ty pqSig).denote) :
    (a1gInitPrin2LegC F).eval (.cons (pa, (scrubSim sim, u)) .nil) =
      fScrubPair <$> (a1gInitPrin2LegC F).eval (.cons (pa, (sim, u)) .nil) := by
  unfold a1gInitPrin2LegC a1gInitPrin2C
  refine map_letV_congr_raw fScrubPair (by ceAuto) fun paV => ?_
  rw [letV_eval_eq _ (scrubSim sim) (by ceAuto), letV_eval_eq _ sim (by ceAuto)]
  refine map_letV_congr_raw fScrubPair (by ceAuto) fun uV => ?_
  refine map_letV_congr_raw fScrubPair (by ceAuto) fun stV => ?_
  refine map_iteC_congr_raw fScrubPair (by ceAuto)
    (fun _ => by
      rw [comp_ret_eval, comp_ret_eval, map_pure]
      dsimp only [Expr.eval, aNone, v, Var.vz, Var.vs, fScrubPair, Prod.map, id_eq]
      simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])
    fun _ => ?_
  refine map_letV_congr_raw fScrubPair (by ceAuto) fun isT => ?_
  rw [bindV_eval_eq, bindV_eval_eq]
  refine map_bind_congr_raw fScrubPair (by ceAuto) fun s0 => ?_
  rw [bindV_eval_eq, bindV_eval_eq]
  refine map_bind_congr_raw fScrubPair (by ceAuto) fun pk0 => ?_
  refine map_letV_congr_raw fScrubPair (by ceAuto) fun ikSk => ?_
  refine map_letV_congr_raw fScrubPair (by ceAuto) fun ikPk => ?_
  rw [comp_ret_eval, comp_ret_eval, map_pure]
  exact congrArg pure (fScrubPair_fsUpd_ret_eq (by ceAuto)
    (by dsimp only [v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])
    (by ceAuto) (by ceAuto))

private theorem fgCoreArm_initPrin_scrub_and_pres (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (uE : Expr pqAtomicOps Γ .nat) (ρ₁ ρ₂ : Env Γ)
    (hPaEq : paE.eval ρ₁ = paE.eval ρ₂)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hUEq : uE.eval ρ₁ = uE.eval ρ₂)
    (hPa : AuthParamsBaseInv P (projVal a1gParams2Ty (paE.eval ρ₂)))
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_initPrin F paE simE sigBE auxE uE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_initPrin F paE simE sigBE auxE uE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_initPrin F paE simE sigBE auxE uE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  let pa := projVal a1gParams2Ty (paE.eval ρ₂)
  let sim := projVal fgSimTy (simE.eval ρ₂)
  let u : (Ty.nat : Ty pqSig).denote := uE.eval ρ₂
  have hInp₁ : projVal (.prod a1gParams2Ty (.prod fgSimTy .nat))
      (((exprRename Var.succ paE).pair
        ((exprRename Var.succ simE).pair (exprRename Var.succ uE))).eval
          (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁)) = (pa, (scrubSim sim, u)) := by
    dsimp only [Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
    change (projVal a1gParams2Ty (paE.eval ρ₁), (projVal fgSimTy (simE.eval ρ₁), uE.eval ρ₁)) = _
    rw [hPaEq, hSimScrub, projVal_scrubSimAtom, hUEq]
  have hInp₂ : projVal (.prod a1gParams2Ty (.prod fgSimTy .nat))
      (((exprRename Var.succ paE).pair
        ((exprRename Var.succ simE).pair (exprRename Var.succ uE))).eval
          (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂)) = (pa, (sim, u)) := by
    dsimp only [Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
    rfl
  dsimp only [fgCoreArm_initPrin]
  with_reducible refine coreArm_liftGdh1_scrub_and_pres sigBE auxE (a1gInitPrin2LegC F) _ ρ₁ ρ₂ hSigB hAuxEq hAuxInv ?_ ?_
  · rw [hInp₁, hInp₂]
    exact a1gInitPrin2LegC_scrub F pa sim u
  · rw [hInp₂]
    intro rL hrL
    have hBase := initPrinLeg_pres P F (pa, (sim, u)) hPa hSimInv.1 rL hrL
    have hrRaw := mem_support_simulateQ _ _ hrL
    have hLists : rL.2.2.1 = sim.2.1 ∧ rL.2.2.2.1 = sim.2.2.1 := by
      clear hBase hrL
      unfold a1gInitPrin2LegC a1gInitPrin2C at hrRaw
      simp only [letV_eval] at hrRaw
      revert rL hrRaw
      apply supp_of_compRetIn_box
      dsimp only [letV, bindV, Comp.letC, Comp.iteC, CompRetIn]
      repeat' first | apply And.intro | intro _
      all_goals (refine ⟨?_⟩; (first | (dsimp only [fsUpd]; refine pair_fsUpd_lists ?_ ?_) | refine pair_aNone_lists ?_ ?_); all_goals (dsimp only [fsL, fsRootL, v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]))
    exact ⟨hBase, hLists.1 ▸ hSimInv.2.1, hLists.2 ▸ hSimInv.2.2⟩

private theorem fgCoreArm_onBaseF_scrub_and_pres (P : Primitives)
    {τ : Ty pqSig}
    (body : Var [authStateTy, τ, fgSimTy, .prod fgSimTy τ] authStateTy →
      Var [τ, fgSimTy, .prod fgSimTy τ] τ →
      Comp pqxdhOps pqPrimIface [authStateTy, τ, fgSimTy, .prod fgSimTy τ] (.prod authRespTy authStateTy))
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (embedTy τ)) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂))
    (hBasePres : ∀ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P)
        ((let inp : Var [.prod fgSimTy τ] (.prod fgSimTy τ) := .vz
          letV (.fst (v inp)) fun sim => letV (.snd (v inp)) fun x => onBaseF sim fun g => body g x).eval
          (.cons (projVal fgSimTy (simE.eval ρ₂), projVal τ (xE.eval ρ₂)) .nil))),
      AuthSimBaseInv P rL.2)
    (hBody : ∀ gV xV s₁ s₂,
      (body .vz .zero).eval (.cons gV (.cons xV (.cons s₁ (.cons (s₁, xV) .nil)))) =
      (body .vz .zero).eval (.cons gV (.cons xV (.cons s₂ (.cons (s₂, xV) .nil))))) :
    let leg : Comp pqxdhOps pqGapDhIface [.prod fgSimTy τ] (.prod authRespTy fgSimTy) :=
      let inp : Var [.prod fgSimTy τ] (.prod fgSimTy τ) := .vz
      letV (.fst (v inp)) fun sim => letV (.snd (v inp)) fun x => onBaseF sim fun g => body g x
    let c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy :=
      .bind (.ret (.pair sigBE auxE))
        (.bind (liftGdh1 leg (.pair (exprRename Var.succ simE) (exprRename Var.succ xE)))
          (.ret (.pair (.fst .v0) (.pair (.pair (.snd .v0) (.fst .v1)) (.snd .v1)))))
    AuthCoinDropRel (simulateQ (primElimL AuthSpecC P) (c.eval ρ₁))
      (scrubCoreOut <$> simulateQ (primElimL AuthSpecC P) (c.eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P) (c.eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  intro leg c
  let sim := projVal fgSimTy (simE.eval ρ₂)
  let x : τ.denote := projVal τ (xE.eval ρ₂)
  have hInp₁ : projVal (.prod fgSimTy τ)
      (((exprRename Var.succ simE).pair (exprRename Var.succ xE)).eval (.cons
          ((sigBE.pair auxE).eval ρ₁) ρ₁)) = (scrubSim sim, x) := by
    dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval]
    change (projVal fgSimTy (simE.eval ρ₁), projVal τ (xE.eval ρ₁)) = _
    rw [hSimScrub, projVal_scrubSimAtom, hXEq]
  have hInp₂ : projVal (.prod fgSimTy τ)
      (((exprRename Var.succ simE).pair (exprRename Var.succ xE)).eval (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂)) = (sim,
          x) := by
    dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval]; rfl
  dsimp only [c]
  with_reducible refine coreArm_liftGdh1_scrub_and_pres sigBE auxE leg _ ρ₁ ρ₂ hSigB hAuxEq hAuxInv ?_ ?_
  · rw [hInp₁, hInp₂]; dsimp only [leg]; unfold onBaseF
    rw [letV_eval_eq _ (scrubSim sim) (by ceAuto), letV_eval_eq _ sim (by ceAuto),
      letV_eval_eq _ x (by ceAuto), letV_eval_eq _ x (by ceAuto),
      bindV_eval_eq, bindV_eval_eq]
    refine map_bind_congr_raw fScrubPair (by
      rw [Comp.eval_liftChal, Comp.eval_liftChal]; refine congrArg _ ?_
      rw [letV_eval_eq _ sim.1 (by dsimp only [fsBase, Expr.eval, v, Var.vz, Var.vs]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]; exact scrubSim_fst sim),
        letV_eval_eq _ sim.1 (by dsimp only [fsBase, Expr.eval, v, Var.vz, Var.vs]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])]
      exact hBody sim.1 x (scrubSim sim) sim) fun _ => ?_
    rw [comp_ret_eval, comp_ret_eval, map_pure]
    exact congrArg pure (fScrubPair_fsUpd_ret_eq (by ceAuto)
      (by dsimp only [v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])
      (by ceAuto) (by ceAuto))
  · rw [hInp₂]; intro rL hrL
    have hBase := hBasePres rL hrL
    have hrRaw := mem_support_simulateQ _ _ hrL
    have hLists : rL.2.2.1 = sim.2.1 ∧ rL.2.2.2.1 = sim.2.2.1 := by
      clear hBase hrL; dsimp only [leg] at hrRaw; unfold onBaseF at hrRaw; simp only [letV_eval] at hrRaw
      revert rL hrRaw; apply supp_of_compRetIn_box
      dsimp only [letV, bindV, Comp.letC, CompRetIn]; repeat' intro _
      refine ⟨?_⟩; dsimp only [fsUpd]
      refine pair_fsUpd_lists ?_ ?_ <;>
        (dsimp only [fsL, fsRootL, v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])
    exact ⟨hBase, hLists.1 ▸ hSimInv.2.1, hLists.2 ▸ hSimInv.2.2⟩

private theorem fgCoreArm_corrupt_scrub_and_pres (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (uE : Expr pqAtomicOps Γ .nat) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hUEq : uE.eval ρ₁ = uE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_corrupt F simE sigBE auxE uE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_corrupt F simE sigBE auxE uE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_corrupt F simE sigBE auxE uE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  dsimp only [fgCoreArm_corrupt, fgCorruptLegC]
  with_reducible
    refine fgCoreArm_onBaseF_scrub_and_pres P (fun s u => corruptB F.K_on s u) simE sigBE auxE uE ρ₁ ρ₂
      hSimScrub hSigB hAuxEq hUEq hSimInv hAuxInv ?_ ?_
  · exact fun rL hrL => corruptLeg_pres P F _ hSimInv.1 rL (mem_support_simulateQ _ _ hrL)
  · exact fun _ _ _ _ => by ceAuto

private theorem fgCoreArm_genOPK_scrub_and_pres (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat (.prod .nat .nat))) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_genOPK F simE sigBE auxE xE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_genOPK F simE sigBE auxE xE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_genOPK F simE sigBE auxE xE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  dsimp only [fgCoreArm_genOPK, fgGenOpkLegC]
  with_reducible
    refine fgCoreArm_onBaseF_scrub_and_pres P (fun s x => genOpkB F.K_on s x) simE sigBE auxE xE ρ₁ ρ₂
      hSimScrub hSigB hAuxEq hXEq hSimInv hAuxInv ?_ ?_
  · exact genOpkLeg_pres P F _ hSimInv.1
  · exact fun _ _ _ _ => by ceAuto

private theorem fgCoreArm_registerKey_scrub_and_pres (P : Primitives)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (skE : Expr pqAtomicOps Γ (PB 32)) (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hSkEq : skE.eval ρ₁ = skE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_registerKey simE sigBE auxE skE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_registerKey simE sigBE auxE skE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_registerKey simE sigBE auxE skE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  let sim := projVal fgSimTy (simE.eval ρ₂)
  let sk : (B 32).denote := projVal (B 32) (skE.eval ρ₂)
  have hInp₁ : projVal (.prod fgSimTy (B 32))
      (((exprRename Var.succ simE).pair (exprRename Var.succ skE)).eval
        (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁)) = (scrubSim sim, sk) := by
    dsimp only [Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval]
    change (projVal fgSimTy (simE.eval ρ₁), projVal (B 32) (skE.eval ρ₁)) = _
    rw [hSimScrub, projVal_scrubSimAtom, hSkEq]
  have hInp₂ : projVal (.prod fgSimTy (B 32))
      (((exprRename Var.succ simE).pair (exprRename Var.succ skE)).eval
        (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂)) = (sim, sk) := by
    dsimp only [Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval]
    rfl
  dsimp only [fgCoreArm_registerKey]
  with_reducible refine coreArm_liftGdh1_scrub_and_pres sigBE auxE fgRegisterLegC _ ρ₁ ρ₂ hSigB hAuxEq hAuxInv ?_ ?_
  · rw [hInp₁, hInp₂]
    unfold fgRegisterLegC fgRegisterC
    rw [letV_eval_eq _ (scrubSim sim) (by ceAuto), letV_eval_eq _ sim (by ceAuto)]
    refine map_letV_congr_raw fScrubPair (by ceAuto) fun skV => ?_
    refine map_iteC_congr_raw fScrubPair (by ceAuto)
      (fun _ => by
        rw [comp_ret_eval, comp_ret_eval, map_pure]
        dsimp only [Expr.eval, aNone, v, Var.vz, Var.vs, fScrubPair, Prod.map, id_eq]
        simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])
      fun _ => ?_
    rw [bindV_eval_eq, bindV_eval_eq]
    refine map_bind_congr_raw fScrubPair (by ceAuto) fun pk => ?_
    rw [bindV_eval_eq, bindV_eval_eq]
    refine map_bind_congr_raw fScrubPair (by ceAuto) fun w => ?_
    rw [comp_ret_eval, comp_ret_eval, map_pure]
    exact congrArg pure (fScrubPair_fsUpd_ret_eq (by ceAuto)
      (by dsimp only [v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])
      (by ceAuto) (by ceAuto))
  · rw [hInp₂]
    intro rL hrL
    have hBase := registerLeg_pres P (sim, sk) hSimInv.1 rL hrL
    have hrRaw := mem_support_simulateQ _ _ hrL
    have hLists : rL.2.2.1 = sim.2.1 ∧ rL.2.2.2.1 = sim.2.2.1 := by
      clear hBase hrL
      unfold fgRegisterLegC fgRegisterC at hrRaw
      simp only [letV_eval] at hrRaw
      revert rL hrRaw
      apply supp_of_compRetIn_box
      dsimp only [letV, bindV, Comp.letC, Comp.iteC, CompRetIn]
      repeat' first | apply And.intro | intro _
      all_goals (refine ⟨?_⟩; (first | (dsimp only [fsUpd]; refine pair_fsUpd_lists ?_ ?_) | refine pair_aNone_lists ?_ ?_); all_goals (dsimp only [fsL, fsRootL, v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]))
    exact ⟨hBase, hLists.1 ▸ hSimInv.2.1, hLists.2 ▸ hSimInv.2.2⟩

private theorem stUpd_spks_eval_congr {Δ₁ Δ₂ : List (Ty pqSig)} {ρ₁ : Env Δ₁} {ρ₂ : Env Δ₂}
    {stE₁ : Expr pqxdhOps Δ₁ authStateTy} {spksE₁}
    {stE₂ : Expr pqxdhOps Δ₂ authStateTy} {spksE₂}
    (hst : stE₁.eval ρ₁ = stE₂.eval ρ₂) (hspks : spksE₁.eval ρ₁ = spksE₂.eval ρ₂) :
    (stUpd stE₁ (spks := spksE₁)).eval ρ₁ = (stUpd stE₂ (spks := spksE₂)).eval ρ₂ := by
  dsimp only [stUpd, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN, stKyb, stAdv,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon, Expr.eval]
  rw [hst, hspks]

/-! ### Fast `EnvMaskEq` + `EnvValAt` congruence engine (zero `fgSimTy` unfolding) -/

private inductive EnvMaskEq : {Δ : List (Ty pqSig)} → List Bool → Env Δ → Env Δ → Prop
  | nil : EnvMaskEq [] .nil .nil
  | cons_true {Δ : List (Ty pqSig)} {σ : Ty pqSig} {m : List Bool} (a : σ.denote)
      {ρ₁ ρ₂ : Env Δ} : EnvMaskEq m ρ₁ ρ₂ → EnvMaskEq (true :: m) (.cons a ρ₁) (.cons a ρ₂)
  | cons_false {Δ : List (Ty pqSig)} {σ : Ty pqSig} {m : List Bool} (a₁ a₂ : σ.denote)
      {ρ₁ ρ₂ : Env Δ} : EnvMaskEq m ρ₁ ρ₂ → EnvMaskEq (false :: m) (.cons a₁ ρ₁) (.cons a₂ ρ₂)

private def varOk : {Δ : List (Ty pqSig)} → {τ : Ty pqSig} → List Bool → Var Δ τ → Bool
  | _ :: _, _, b :: _, .zero => b
  | _ :: _, _, _ :: m, .succ x => varOk m x
  | _, _, [], _ => false

private def exprOk : {Δ : List (Ty pqSig)} → {τ : Ty pqSig} → List Bool → Expr pqxdhOps Δ τ → Bool
  | _, _, m, .var x => varOk m x
  | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _ | _, _, _, .none | _, _, _, .nil => true
  | _, _, m, .fst a | _, _, m, .snd a | _, _, m, .inl a | _, _, m, .inr a | _, _, m, .some a
  | _, _, m, .not a | _, _, m, .mulK _ a | _, _, m, .divK _ a | _, _, m, .modK _ a
  | _, _, m, .op _ a | _, _, m, .len a | _, _, m, .tconst a => exprOk m a
  | _, _, m, .add a b | _, _, m, .sub a b | _, _, m, .lt a b | _, _, m, .eqN a b
  | _, _, m, .and a b | _, _, m, .pair a b | _, _, m, .cons a b | _, _, m, .take a b
  | _, _, m, .appendL _ a b | _, _, m, .tget a b => exprOk m a && exprOk m b
  | _, _, m, .ite c a b | _, _, m, .tset c a b => exprOk m c && exprOk m a && exprOk m b
  | _, _, m, .letE e b => exprOk m e && exprOk (true :: m) b
  | _, _, m, .caseOpt e n s => exprOk m e && exprOk m n && exprOk (true :: m) s
  | _, _, m, .caseSum e l r => exprOk m e && exprOk (true :: m) l && exprOk (true :: m) r
  | _, _, m, .findB _ l p | _, _, m, .anyB _ l p | _, _, m, .mapB _ l p =>
      exprOk m l && exprOk (true :: m) p
  | _, _, m, .foldrB _ l z f => exprOk m l && exprOk m z && exprOk (true :: true :: m) f

private def compOk {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} :
    {Δ : List (Ty pqSig)} → {τ : Ty pqSig} → List Bool → Comp pqxdhOps I Δ τ → Bool
  | _, _, m, .ret e | _, _, m, .sample _ e | _, _, m, .query _ e => exprOk m e
  | _, _, m, .bind c k => compOk m c && compOk (true :: m) k
  | _, _, m, .ite b c d => exprOk m b && compOk m c && compOk m d
  | _, _, m, .caseOpt e n s => exprOk m e && compOk m n && compOk (true :: m) s
  | _, _, m, .caseSum e l r => exprOk m e && compOk (true :: m) l && compOk (true :: m) r
  | _, _, m, .iter _ e b | _, _, m, .findM _ e b | _, _, m, .anyM _ e b | _, _, m, .mapM _ e b =>
      exprOk m e && compOk (true :: m) b
  | _, _, m, .consumeFirstM _ l p mk =>
      exprOk m l && compOk (true :: m) p && exprOk (true :: m) mk
  | _, _, m, .foldM _ l z f => exprOk m l && exprOk m z && compOk (true :: true :: m) f

private theorem EnvMaskEq.get_eq {Δ : List (Ty pqSig)} {m : List Bool} {ρ₁ ρ₂ : Env Δ}
    (h : EnvMaskEq m ρ₁ ρ₂) :
    ∀ {τ : Ty pqSig} (x : Var Δ τ), varOk m x = true → ρ₁.get x = ρ₂.get x := by
  induction h with
  | nil => intro _ x; nomatch x
  | cons_true a _ ih =>
    intro _ x hx
    cases x with
    | zero => rw [ckx_get_zero, ckx_get_zero]
    | succ x' => rw [ckx_get_succ, ckx_get_succ]; exact ih x' hx
  | cons_false a₁ a₂ _ ih =>
    intro _ x hx
    cases x with
    | zero => cases hx
    | succ x' => rw [ckx_get_succ, ckx_get_succ]; exact ih x' hx

private theorem EnvMaskEq.expr_eval {Δ : List (Ty pqSig)} {τ : Ty pqSig} {m : List Bool}
    {ρ₁ ρ₂ : Env Δ} (h : EnvMaskEq m ρ₁ ρ₂) (e : Expr pqxdhOps Δ τ) (hok : exprOk m e = true) :
    e.eval ρ₁ = e.eval ρ₂ := by
  induction e generalizing m with
  | var x => exact h.get_eq x hok
  | unit | bool _ | nat _ | none | nil => rfl
  | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | not a ih
  | mulK _ a ih | divK _ a ih | modK _ a ih | len a ih =>
    simp only [Expr.eval, ih h hok]
  | op g a ih =>
    simp only [Expr.eval]; rw [ih h hok]
  | tconst a ih =>
    funext i; simp only [Expr.eval, ih h hok]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb
  | and a b iha ihb | pair a b iha ihb | cons a b iha ihb | take a b iha ihb
  | appendL _ a b iha ihb | tget a b iha ihb =>
    simp only [exprOk, Bool.and_eq_true] at hok
    simp only [Expr.eval, iha h hok.1, ihb h hok.2]
  | ite c a b ihc iha ihb =>
    simp only [exprOk, Bool.and_eq_true] at hok
    simp only [Expr.eval, ihc h hok.1.1, iha h hok.1.2, ihb h hok.2]
  | tset c a b ihc iha ihb =>
    simp only [exprOk, Bool.and_eq_true] at hok
    funext j; simp only [Expr.eval, ihc h hok.1.1, iha h hok.1.2, ihb h hok.2]
  | letE e b ihe ihb =>
    simp only [exprOk, Bool.and_eq_true] at hok
    simp only [Expr.eval, ihe h hok.1]; exact ihb (h.cons_true _) hok.2
  | caseOpt e n s ihe ihn ihs =>
    simp only [exprOk, Bool.and_eq_true] at hok
    simp only [Expr.eval, ihe h hok.1.1]
    cases e.eval ρ₂ with
    | none => exact ihn h hok.1.2
    | some x => exact ihs (h.cons_true x) hok.2
  | caseSum e l r ihe ihl ihr =>
    simp only [exprOk, Bool.and_eq_true] at hok
    simp only [Expr.eval, ihe h hok.1.1]
    cases e.eval ρ₂ with
    | inl x => exact ihl (h.cons_true x) hok.1.2
    | inr y => exact ihr (h.cons_true y) hok.2
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
    simp only [exprOk, Bool.and_eq_true] at hok
    simp only [Expr.eval, ihl h hok.1]
    congr 1; funext x; exact ihp (h.cons_true x) hok.2
  | foldrB K l z f ihl ihz ihf =>
    simp only [exprOk, Bool.and_eq_true] at hok
    simp only [Expr.eval, ihl h hok.1.1, ihz h hok.1.2]
    congr 1; funext x acc; exact ihf ((h.cons_true acc).cons_true x) hok.2

private theorem EnvMaskEq.comp_eval {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List (Ty pqSig)} {τ : Ty pqSig} {m : List Bool}
    {ρ₁ ρ₂ : Env Δ} (h : EnvMaskEq m ρ₁ ρ₂) (c : Comp pqxdhOps I Δ τ) (hok : compOk m c = true) :
    c.eval ρ₁ = c.eval ρ₂ := by
  induction c generalizing m with
  | ret e | sample _ e =>
    simp only [Comp.eval, h.expr_eval e hok]
  | query g e =>
    simp only [Comp.eval]; rw [h.expr_eval e hok]
  | bind c k ihc ihk =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, ihc h hok.1]
    exact congrArg _ (funext fun x => ihk (h.cons_true x) hok.2)
  | ite b c d ihc ihd =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval b hok.1.1, ihc h hok.1.2, ihd h hok.2]
  | caseOpt e n s ihn ihs =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval e hok.1.1]
    cases e.eval ρ₂ with
    | none => exact ihn h hok.1.2
    | some x => exact ihs (h.cons_true x) hok.2
  | caseSum e l r ihl ihr =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval e hok.1.1]
    cases e.eval ρ₂ with
    | inl x => exact ihl (h.cons_true x) hok.1.2
    | inr y => exact ihr (h.cons_true y) hok.2
  | iter n e b ihb =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval e hok.1]
    have hfn : (fun x => b.eval (.cons x ρ₁)) = (fun x => b.eval (.cons x ρ₂)) :=
      funext fun x => ihb (h.cons_true x) hok.2
    rw [hfn]
  | findM K e b ihb | anyM K e b ihb | mapM K e b ihb =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval e hok.1]
    have hfn : (fun x => b.eval (.cons x ρ₁)) = (fun x => b.eval (.cons x ρ₂)) :=
      funext fun x => ihb (h.cons_true x) hok.2
    rw [hfn]
  | consumeFirstM K l p mk ihp =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval l hok.1.1]
    have hfn1 : (fun x => p.eval (.cons x ρ₁)) = (fun x => p.eval (.cons x ρ₂)) :=
      funext fun x => ihp (h.cons_true x) hok.1.2
    have hfn2 : (fun x => mk.eval (.cons x ρ₁)) = (fun x => mk.eval (.cons x ρ₂)) :=
      funext fun x => (h.cons_true x).expr_eval mk hok.2
    rw [hfn1, hfn2]
  | foldM K l z f ihf =>
    simp only [compOk, Bool.and_eq_true] at hok
    simp only [Comp.eval, h.expr_eval l hok.1.1, h.expr_eval z hok.1.2]
    have hfn : (fun x acc => f.eval (.cons x (.cons acc ρ₁))) = (fun x acc => f.eval (.cons x (.cons acc ρ₂))) := by
      funext x acc; exact ihf ((h.cons_true acc).cons_true x) hok.2
    rw [hfn]

private theorem EnvMaskEq.liftChal_eval {C : ChallengerOracle} {Δ : List (Ty pqSig)} {τ : Ty pqSig}
    {m : List Bool} {ρ₁ ρ₂ : Env Δ} (h : EnvMaskEq m ρ₁ ρ₂)
    (c : Comp pqxdhOps pqPrimIface Δ τ) (hok : compOk m c = true) :
    (Comp.liftChal (C := C) c).eval ρ₁ = (Comp.liftChal (C := C) c).eval ρ₂ := by
  rw [_root_.ReductionDsl.Comp.eval_liftChal, _root_.ReductionDsl.Comp.eval_liftChal, h.comp_eval c hok]

private inductive EnvValAt {τ : Ty pqSig} (val : τ.denote) :
    {Δ : List (Ty pqSig)} → Nat → Env Δ → Prop
  | zero {Δ : List (Ty pqSig)} (ρ : Env Δ) : EnvValAt val 0 (.cons val ρ)
  | succ {Δ : List (Ty pqSig)} {σ : Ty pqSig} {n : Nat} (a : σ.denote) {ρ : Env Δ} :
      EnvValAt val n ρ → EnvValAt val (n + 1) (.cons a ρ)

private def varDepth : {Δ : List (Ty pqSig)} → {τ : Ty pqSig} → Var Δ τ → Nat
  | _ :: _, _, .zero => 0
  | _ :: _, _, .succ x => varDepth x + 1

private theorem EnvValAt.get_eq {Δ : List (Ty pqSig)} {τ : Ty pqSig} {val : τ.denote}
    {n : Nat} {ρ : Env Δ} (h : EnvValAt val n ρ) (x : Var Δ τ) (hn : varDepth x = n) :
    ρ.get x = val := by
  induction h with
  | zero ρ =>
    cases x with
    | zero => exact ckx_get_zero val ρ
    | succ _ => cases hn
  | succ a _ ih =>
    cases x with
    | zero => cases hn
    | succ x' => rw [ckx_get_succ]; exact ih x' (Nat.succ.inj hn)

private theorem EnvValAt.eval_v {Γ Δ : List (Ty pqSig)} {τ : Ty pqSig} {val : τ.denote}
    {n : Nat} {ρ : Env Δ} (h : EnvValAt val n ρ) (x : Var Γ τ) [hx : Ext Γ Δ]
    (hn : varDepth (hx.wk x) = n) :
    (v x).eval ρ = val :=
  h.get_eq (hx.wk x) hn

local macro "gsp_step" f:term:max hEnv:ident hSim₁:ident hSim₂:ident : tactic => `(tactic|
  repeat' first
  | (refine map_letV_congr_raw $f (($hEnv).expr_eval _ rfl) fun x => ?_;
     have $hEnv := ($hEnv).cons_true x; have $hSim₁ := ($hSim₁).succ x; have $hSim₂ := ($hSim₂).succ x)
  | (rw [bindV_eval_eq, bindV_eval_eq];
     refine map_bind_congr_raw $f (($hEnv).comp_eval _ rfl) fun x => ?_;
     have $hEnv := ($hEnv).cons_true x; have $hSim₁ := ($hSim₁).succ x; have $hSim₂ := ($hSim₂).succ x))

set_option linter.all false in
private theorem a1gGenSpk2C_raw_scrub (K : ℕ)
    (pa paV : a1gParams2Ty.denote) (sim : fgSimTy.denote)
    (sigB sigBV : (Ty.nat : Ty pqSig).denote)
    (x xV : (Ty.prod .nat .nat : Ty pqSig).denote) :
    let gspTy : Ty pqSig := .prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))
    (a1gGenSpk2C K (Δ := [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy])
      (.vz : Var [a1gParams2Ty, gspTy] a1gParams2Ty)
      (.vz : Var [fgSimTy, a1gParams2Ty, gspTy] fgSimTy)
      (.vz : Var [.nat, fgSimTy, a1gParams2Ty, gspTy] .nat)
      (.vz : Var [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy] (.prod .nat .nat))).eval
      (.cons xV (.cons sigBV (.cons (scrubSim sim) (.cons paV
        (Env.cons (t := gspTy) (pa, (scrubSim sim, (sigB, x))) .nil))))) =
    (fun r => (r.1, (scrubSim r.2.1, r.2.2))) <$>
      (a1gGenSpk2C K (Δ := [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy])
        (.vz : Var [a1gParams2Ty, gspTy] a1gParams2Ty)
        (.vz : Var [fgSimTy, a1gParams2Ty, gspTy] fgSimTy)
        (.vz : Var [.nat, fgSimTy, a1gParams2Ty, gspTy] .nat)
        (.vz : Var [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy] (.prod .nat .nat))).eval
        (.cons xV (.cons sigBV (.cons sim (.cons paV
          (Env.cons (t := gspTy) (pa, (sim, (sigB, x))) .nil))))) := by
  intro gspTy
  let f : (Ty.prod authRespTy (.prod fgSimTy .nat)).denote →
      (Ty.prod authRespTy (.prod fgSimTy .nat)).denote := fun r => (r.1, (scrubSim r.2.1, r.2.2))
  have hEnv0 : EnvMaskEq [true, true, false, true, false]
      (.cons xV (.cons sigBV (.cons (scrubSim sim) (.cons paV (Env.cons (t := gspTy) (pa, (scrubSim sim, (sigB,
          x))) .nil)))))
      (.cons xV (.cons sigBV (.cons sim (.cons paV (Env.cons (t := gspTy) (pa, (sim, (sigB, x))) .nil))))) :=
    ((((EnvMaskEq.nil.cons_false _ _).cons_true _).cons_false _ _).cons_true _).cons_true _
  have hSim₁0 : EnvValAt (scrubSim sim) 2 (.cons xV (.cons sigBV (.cons (scrubSim sim) (.cons paV (Env.cons
      (t := gspTy) (pa, (scrubSim sim, (sigB, x))) .nil))))) := ((EnvValAt.zero _).succ _).succ _
  have hSim₂0 : EnvValAt sim 2 (.cons xV (.cons sigBV (.cons sim (.cons paV (Env.cons (t := gspTy) (pa, (sim, (sigB,
      x))) .nil))))) := ((EnvValAt.zero _).succ _).succ _
  unfold a1gGenSpk2C
  refine map_letV_congr_raw f (by dsimp only [fsBase, Expr.eval]; rw [hSim₁0.eval_v _ rfl, hSim₂0.eval_v _ rfl, scrubSim_fst]) fun stV => ?_
  have hEnv := hEnv0.cons_true stV; have hSim₁ := hSim₁0.succ stV; have hSim₂ := hSim₂0.succ stV
  refine map_iteC_congr_raw f (hEnv.expr_eval _ rfl)
    (fun _ => by rw [comp_ret_eval, comp_ret_eval, map_pure]; have hS := hEnv.expr_eval (v (.vz : Var [.nat, fgSimTy, a1gParams2Ty, gspTy] .nat)) rfl; dsimp only [Expr.eval, aNone, f]; rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl, hS]) fun _ => ?_
  refine map_caseOptV_congr_raw f (hEnv.expr_eval _ rfl)
    (by rw [comp_ret_eval, comp_ret_eval, map_pure]; have hS := hEnv.expr_eval (v (.vz : Var [.nat, fgSimTy, a1gParams2Ty, gspTy] .nat)) rfl; dsimp only [Expr.eval, aNone, f]; rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl, hS]) fun uE => ?_
  have hEnv := hEnv.cons_true uE; have hSim₁ := hSim₁.succ uE; have hSim₂ := hSim₂.succ uE
  refine map_iteC_congr_raw f (hEnv.expr_eval _ rfl)
    (fun _ => by rw [comp_ret_eval, comp_ret_eval, map_pure]; have hS := hEnv.expr_eval (v (.vz : Var [.nat, fgSimTy, a1gParams2Ty, gspTy] .nat)) rfl; dsimp only [Expr.eval, aNone, f]; rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl, hS]) fun _ => ?_
  gsp_step f hEnv hSim₁ hSim₂
  rw [comp_ret_eval, comp_ret_eval, map_pure]
  exact congrArg pure (fScrubTriple_fsUpd_ret_eq (hEnv.expr_eval _ rfl)
    (by rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl])
    (stUpd_spks_eval_congr (hEnv.expr_eval _ rfl) (hEnv.expr_eval _ rfl))
    (by dsimp only [fsPows, Expr.eval]; rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl]; exact congrArg (fun z => z.2.2.2) (scrubSim_snd_snd_snd sim))
    (hEnv.expr_eval _ rfl))

set_option linter.all false in
private theorem fgGenSpk2C_raw_scrub (K : ℕ)
    (pa paV : a1gParams2Ty.denote) (sim : fgSimTy.denote)
    (sigB sigBV : (Ty.nat : Ty pqSig).denote)
    (x xV : (Ty.prod .nat .nat : Ty pqSig).denote) :
    let gspTy : Ty pqSig := .prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat)))
    (fgGenSpk2C K (Δ := [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy])
      (.vz : Var [a1gParams2Ty, gspTy] a1gParams2Ty)
      (.vz : Var [fgSimTy, a1gParams2Ty, gspTy] fgSimTy)
      (.vz : Var [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy] (.prod .nat .nat))).eval
      (.cons xV (.cons sigBV (.cons (scrubSim sim) (.cons paV
        (Env.cons (t := gspTy) (pa, (scrubSim sim, (sigB, x))) .nil))))) =
    Prod.map id scrubSim <$>
      (fgGenSpk2C K (Δ := [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy])
        (.vz : Var [a1gParams2Ty, gspTy] a1gParams2Ty)
        (.vz : Var [fgSimTy, a1gParams2Ty, gspTy] fgSimTy)
        (.vz : Var [.prod .nat .nat, .nat, fgSimTy, a1gParams2Ty, gspTy] (.prod .nat .nat))).eval
        (.cons xV (.cons sigBV (.cons sim (.cons paV
          (Env.cons (t := gspTy) (pa, (sim, (sigB, x))) .nil))))) := by
  intro gspTy
  have hEnv0 : EnvMaskEq [true, true, false, true, false]
      (.cons xV (.cons sigBV (.cons (scrubSim sim) (.cons paV (Env.cons (t := gspTy) (pa, (scrubSim sim, (sigB,
          x))) .nil)))))
      (.cons xV (.cons sigBV (.cons sim (.cons paV (Env.cons (t := gspTy) (pa, (sim, (sigB, x))) .nil))))) :=
    ((((EnvMaskEq.nil.cons_false _ _).cons_true _).cons_false _ _).cons_true _).cons_true _
  have hSim₁0 : EnvValAt (scrubSim sim) 2 (.cons xV (.cons sigBV (.cons (scrubSim sim) (.cons paV (Env.cons
      (t := gspTy) (pa, (scrubSim sim, (sigB, x))) .nil))))) := ((EnvValAt.zero _).succ _).succ _
  have hSim₂0 : EnvValAt sim 2 (.cons xV (.cons sigBV (.cons sim (.cons paV (Env.cons (t := gspTy) (pa, (sim, (sigB,
      x))) .nil))))) := ((EnvValAt.zero _).succ _).succ _
  unfold fgGenSpk2C
  refine map_letV_congr_raw fScrubPair (by dsimp only [fsBase, Expr.eval]; rw [hSim₁0.eval_v _ rfl, hSim₂0.eval_v _ rfl, scrubSim_fst]) fun stV => ?_
  have hEnv := hEnv0.cons_true stV; have hSim₁ := hSim₁0.succ stV; have hSim₂ := hSim₂0.succ stV
  refine map_iteC_congr_raw fScrubPair (hEnv.expr_eval _ rfl)
    (fun _ => by rw [comp_ret_eval, comp_ret_eval, map_pure]; dsimp only [Expr.eval, aNone, fScrubPair, Prod.map, id_eq]; rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl]) fun _ => ?_
  refine map_caseOptV_congr_raw fScrubPair (hEnv.expr_eval _ rfl)
    (by rw [comp_ret_eval, comp_ret_eval, map_pure]; dsimp only [Expr.eval, aNone, fScrubPair, Prod.map, id_eq]; rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl]) fun uE => ?_
  have hEnv := hEnv.cons_true uE; have hSim₁ := hSim₁.succ uE; have hSim₂ := hSim₂.succ uE
  gsp_step fScrubPair hEnv hSim₁ hSim₂
  rw [comp_ret_eval, comp_ret_eval, map_pure]
  exact congrArg pure (fScrubPair_fsUpd_ret_eq (hEnv.expr_eval _ rfl)
    (by rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl])
    (stUpd_spks_eval_congr (hEnv.expr_eval _ rfl) (hEnv.expr_eval _ rfl))
    (by dsimp only [fsPows, Expr.eval]; rw [hSim₁.eval_v _ rfl, hSim₂.eval_v _ rfl]; exact congrArg (fun z => z.2.2.2) (scrubSim_snd_snd_snd sim)))

private theorem a1gGenSpk2LegC_raw_scrub (F : AuthKindFuels)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) (sigB : (Ty.nat : Ty pqSig).denote)
    (x : (Ty.prod .nat .nat : Ty pqSig).denote) :
    (a1gGenSpk2LegC F).eval
        (Env.cons (t := .prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
          (pa, (scrubSim sim, (sigB, x))) .nil) =
      (fun r => (r.1, (scrubSim r.2.1, r.2.2))) <$>
        (a1gGenSpk2LegC F).eval
          (Env.cons (t := .prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
            (pa, (sim, (sigB, x))) .nil) := by
  let f : (Ty.prod authRespTy (.prod fgSimTy .nat)).denote →
      (Ty.prod authRespTy (.prod fgSimTy .nat)).denote :=
    fun r => (r.1, (scrubSim r.2.1, r.2.2))
  unfold a1gGenSpk2LegC
  refine map_letV_congr_raw f (by ceAuto) fun paV => ?_
  rw [letV_eval_eq _ (scrubSim sim) (by ceAuto), letV_eval_eq _ sim (by ceAuto)]
  refine map_letV_congr_raw f (by ceAuto) fun sigBV => ?_
  refine map_letV_congr_raw f (by ceAuto) fun xV => ?_
  refine map_iteC_congr_raw f (by ceAuto)
    (fun _ => a1gGenSpk2C_raw_scrub F.K_on pa paV sim sigB sigBV x xV)
    fun _ => ?_
  rw [bindV_eval_eq, bindV_eval_eq, liftGdhComp_eval, liftGdhComp_eval,
      fgGenSpk2C_raw_scrub F.K_on pa paV sim sigB sigBV x xV, liftGdhToSign_map]
  simp only [map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr_eq rfl fun r => ?_
  simp only [pure_bind, comp_ret_eval, Function.comp_def]
  dsimp only [Expr.eval, v, Var.vz, Var.vs, fScrubPair, Prod.map, id_eq, f]
  simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_genSPKH_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ (.prod .nat .nat)) (ρ₁ ρ₂ : Env Γ)
    (hPaEq : paE.eval ρ₁ = paE.eval ρ₂)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hPa : AuthParamsBaseInv P (projVal a1gParams2Ty (paE.eval ρ₂)))
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_genSPKH F paE simE sigBE auxE xE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_genSPK F paE simE sigBE auxE xE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_genSPK F paE simE sigBE auxE xE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  let pa := projVal a1gParams2Ty (paE.eval ρ₂)
  let sim := projVal fgSimTy (simE.eval ρ₂)
  let sigB : (Ty.nat : Ty pqSig).denote := sigBE.eval ρ₂
  let x : (Ty.prod .nat .nat : Ty pqSig).denote := xE.eval ρ₂
  let argE : Expr pqAtomicOps (fgAuthShadowAuxTy :: Γ)
      (embedTy (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))) :=
    (exprRename Var.succ paE).pair ((exprRename Var.succ simE).pair
      ((exprRename Var.succ sigBE).pair (exprRename Var.succ xE)))
  have hInp₁ : projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
      (argE.eval (.cons (auxE.eval ρ₁) ρ₁)) = (pa, (scrubSim sim, (sigB, x))) := by
    dsimp only [argE, Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
    change (projVal a1gParams2Ty (paE.eval ρ₁),
      (projVal fgSimTy (simE.eval ρ₁), (sigBE.eval ρ₁, xE.eval ρ₁))) = _
    rw [hPaEq, hSimScrub, projVal_scrubSimAtom, hSigB, hXEq]
  have hInp₂ : projVal (.prod a1gParams2Ty (.prod fgSimTy (.prod .nat (.prod .nat .nat))))
      (argE.eval (.cons (auxE.eval ρ₂) ρ₂)) = (pa, (sim, (sigB, x))) := by
    dsimp only [argE, Expr.eval]
    rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
    rfl
  refine ⟨.of_eq ?_, ?_⟩
  · unfold fgCoreArm_genSPKH fgCoreArm_genSPK
    rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
      comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind,
      eq_sim_liftCs1C (c₁ := a1gGenSpk2LegCH F) (c₂ := a1gGenSpk2LegC F) _ _
        (by rw [hInp₁]; exact a1gGenSpk2Leg_elim hP F _ hPa)]
    simp only [comp_ret_eval, simulateQ_pure]
    change (simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 (a1gGenSpk2LegC F) argE).eval (.cons (auxE.eval ρ₁) ρ₁)) >>=
        fun x => pure _) =
      scrubCoreOut <$>
        (simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 (a1gGenSpk2LegC F) argE).eval (.cons (auxE.eval ρ₂) ρ₂)) >>=
          fun x => pure _)
    have hL₁ :
        simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 (a1gGenSpk2LegC F) argE).eval (.cons (auxE.eval ρ₁) ρ₁)) =
        (fun r => embedVal (.prod authRespTy (.prod fgSimTy .nat)) (r.1, (scrubSim r.2.1, r.2.2))) <$>
          simulateQ (primElimL sigAndDdhSpec P)
            ((a1gGenSpk2LegC F).eval (.cons (pa, (sim, (sigB, x))) .nil)) := by
      rw [liftCs1_eval, hInp₁, a1gGenSpk2LegC_raw_scrub, Functor.map_map, simulateQ_map]
    have hL₂ :
        simulateQ (primElimL sigAndDdhSpec P) ((liftCs1 (a1gGenSpk2LegC F) argE).eval (.cons (auxE.eval ρ₂) ρ₂)) =
        embedVal (.prod authRespTy (.prod fgSimTy .nat)) <$>
          simulateQ (primElimL sigAndDdhSpec P)
            ((a1gGenSpk2LegC F).eval (.cons (pa, (sim, (sigB, x))) .nil)) := by
      rw [liftCs1_eval, hInp₂, simulateQ_map]
    rw [hL₁, hL₂]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_eq rfl fun rL => ?_
    simp only [Function.comp_def, pure_bind]
    dsimp only [Expr.eval, Expr.v0, Expr.v1, scrubCoreOut]
    simp only [ckx_get_succ, ckx_get_zero]
    change pure (embedVal authRespTy rL.1, ((embedVal fgSimTy (scrubSim rL.2.1), rL.2.2), auxE.eval ρ₁)) =
      pure (embedVal authRespTy rL.1, ((scrubSimAtom (embedVal fgSimTy rL.2.1), rL.2.2), auxE.eval ρ₂))
    rw [scrubSimAtom_embedVal, hAuxEq]
  · intro r hr
    unfold fgCoreArm_genSPK at hr
    rw [comp_bind_eval, comp_ret_eval, pure_bind, comp_bind_eval, simulateQ_bind,
      mem_support_bind_iff] at hr
    obtain ⟨w, hw, hr⟩ := hr
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    dsimp only [Expr.eval, Expr.v0, Expr.v1] at hr
    simp only [ckx_get_succ, ckx_get_zero] at hr
    subst hr
    obtain ⟨rL, hrL, hwEq⟩ := mem_sim_liftCs1C hw
    rw [← hwEq]
    clear hw hwEq w
    rw [hInp₂] at hrL
    have hBase := genSpkLeg_pres P F (pa, (sim, (sigB, x))) hPa hSimInv.1 rL hrL
    have hrRaw := mem_support_simulateQ _ _ hrL
    have hLists : rL.2.1.2.1 = sim.2.1 ∧ rL.2.1.2.2.1 = sim.2.2.1 := by
      clear hBase hrL
      unfold a1gGenSpk2LegC at hrRaw
      simp only [letV_eval, iteC_eval_eq] at hrRaw
      split_ifs at hrRaw
      · revert rL hrRaw
        unfold a1gGenSpk2C
        apply supp_of_compRetIn_box
          (Q := fun rL : (Ty.prod authRespTy (.prod fgSimTy .nat)).denote =>
            rL.2.1.2.1 = sim.2.1 ∧ rL.2.1.2.2.1 = sim.2.2.1)
        dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetIn]
        repeat' first | apply And.intro | intro _
        all_goals (refine ⟨?_⟩; (first | (dsimp only [fsUpd]; refine triple_fsUpd_lists ?_ ?_) | refine triple_aNone_lists ?_ ?_); all_goals (dsimp only [fsL, fsRootL, v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]))
      · rw [bindV_eval_eq, liftGdhComp_eval, mem_support_bind_iff] at hrRaw
        obtain ⟨r0, hr0, hrRaw⟩ := hrRaw
        have hr0' := mem_support_liftGdhToSign hr0
        rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hrRaw
        subst hrRaw
        dsimp only [Expr.eval, v_eval_cons, v_zero_eval]
        clear hr0
        revert r0 hr0'
        unfold fgGenSpk2C
        apply supp_of_compRetIn_box
          (Q := fun r0 : (Ty.prod authRespTy fgSimTy).denote =>
            r0.2.2.1 = sim.2.1 ∧ r0.2.2.2.1 = sim.2.2.1)
        dsimp only [letV, bindV, caseOptV, Comp.letC, Comp.iteC, Comp.caseOptC, CompRetIn]
        repeat' first | apply And.intro | intro _
        all_goals (refine ⟨?_⟩; (first | (dsimp only [fsUpd]; refine pair_fsUpd_lists ?_ ?_) | refine pair_aNone_lists ?_ ?_); all_goals (dsimp only [fsL, fsRootL, v, Var.vz, Var.vs, Expr.eval]; simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]))
    refine ⟨?_, hAuxInv⟩
    change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy rL.2.1))
    rw [projVal_embedVal]
    exact ⟨hBase, hLists.1 ▸ hSimInv.2.1, hLists.2 ▸ hSimInv.2.2⟩

private def ScrubAndSupp {ι : Type} {S : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) (Q : α → Prop) (m₁ : OracleComp S β) (m₂ : OracleComp S α) : Prop :=
  m₁ = f <$> m₂ ∧ ∀ x ∈ support m₂, Q x

private theorem scrubAndSupp_pure {ι : Type} (S : OracleSpec.{0, 0} ι) {α β : Type}
    (f : α → β) (Q : α → Prop) {y : β} {x : α} (hy : y = f x) (hq : Q x) :
    ScrubAndSupp (S := S) f Q (pure y) (pure x) := by
  refine ⟨by rw [map_pure, hy], fun z hz => ?_⟩
  rw [support_pure, Set.mem_singleton_iff] at hz
  exact hz ▸ hq

private theorem scrubAndSupp_sim_iteC {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ : Ty pqSig}
    (f : τ.denote → τ.denote) (Q : τ.denote → Prop)
    {b₁ : Expr pqxdhOps Γ₁ .bool} {t₁ e₁ : Comp pqxdhOps I Γ₁ τ} {ρ₁ : Env Γ₁}
    {b₂ : Expr pqxdhOps Γ₂ .bool} {t₂ e₂ : Comp pqxdhOps I Γ₂ τ} {ρ₂ : Env Γ₂}
    (hb : b₁.eval ρ₁ = b₂.eval ρ₂)
    (ht : b₂.eval ρ₂ = true → ScrubAndSupp f Q (simulateQ φ (t₁.eval ρ₁)) (simulateQ φ (t₂.eval ρ₂)))
    (he : b₂.eval ρ₂ = false → ScrubAndSupp f Q (simulateQ φ (e₁.eval ρ₁)) (simulateQ φ (e₂.eval ρ₂))) :
    ScrubAndSupp f Q
      (simulateQ φ ((Comp.iteC b₁ t₁ e₁).eval ρ₁))
      (simulateQ φ ((Comp.iteC b₂ t₂ e₂).eval ρ₂)) := by
  rw [iteC_eval_eq, iteC_eval_eq, hb]
  cases h : b₂.eval ρ₂
  · exact he h
  · exact ht h

private theorem scrubAndSupp_sim_caseOptV {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    {o₁ : Expr pqxdhOps Γ₁ (.opt τ₁)} {n₁ : Comp pqxdhOps I Γ₁ τ₂}
    {s₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂} {ρ₁ : Env Γ₁}
    {o₂ : Expr pqxdhOps Γ₂ (.opt τ₁)} {n₂ : Comp pqxdhOps I Γ₂ τ₂}
    {s₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (ho : o₁.eval ρ₁ = o₂.eval ρ₂)
    (hn : ScrubAndSupp f Q (simulateQ φ (n₁.eval ρ₁)) (simulateQ φ (n₂.eval ρ₂)))
    (hs : ∀ a, ScrubAndSupp f Q
      (simulateQ φ ((s₁ .zero).eval (.cons a ρ₁)))
      (simulateQ φ ((s₂ .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((caseOptV o₁ n₁ s₁).eval ρ₁))
      (simulateQ φ ((caseOptV o₂ n₂ s₂).eval ρ₂)) := by
  rw [caseOptV_eval_eq, caseOptV_eval_eq, ho]
  cases o₂.eval ρ₂ with
  | none => exact hn
  | some a => exact hs a

private theorem scrubAndSupp_sim_bindV_eq {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    {c₁ : Comp pqxdhOps I Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂} {ρ₁ : Env Γ₁}
    {c₂ : Comp pqxdhOps I Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (hc : simulateQ φ (c₁.eval ρ₁) = simulateQ φ (c₂.eval ρ₂))
    (hk : ∀ a ∈ support (simulateQ φ (c₂.eval ρ₂)),
      ScrubAndSupp f Q
        (simulateQ φ ((k₁ .zero).eval (.cons a ρ₁)))
        (simulateQ φ ((k₂ .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((bindV c₁ k₁).eval ρ₁))
      (simulateQ φ ((bindV c₂ k₂).eval ρ₂)) := by
  rw [bindV_eval_eq, bindV_eval_eq]
  refine ⟨sim_map_bind_eq f hc fun a ha => (hk a ha).1, fun x hx => ?_⟩
  rw [simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨a, ha, hx⟩ := hx
  exact (hk a ha).2 x hx

private theorem scrubAndSupp_sim_bindV_map {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (g : τ₁.denote → τ₁.denote) (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    {c₁ : Comp pqxdhOps I Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂} {ρ₁ : Env Γ₁}
    {c₂ : Comp pqxdhOps I Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (hc : simulateQ φ (c₁.eval ρ₁) = g <$> simulateQ φ (c₂.eval ρ₂))
    (hk : ∀ a ∈ support (simulateQ φ (c₂.eval ρ₂)),
      ScrubAndSupp f Q
        (simulateQ φ ((k₁ .zero).eval (.cons (g a) ρ₁)))
        (simulateQ φ ((k₂ .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((bindV c₁ k₁).eval ρ₁))
      (simulateQ φ ((bindV c₂ k₂).eval ρ₂)) := by
  rw [bindV_eval_eq, bindV_eval_eq]
  refine ⟨sim_map_bind_map g f hc fun a ha => (hk a ha).1, fun x hx => ?_⟩
  rw [simulateQ_bind, mem_support_bind_iff] at hx
  obtain ⟨a, ha, hx⟩ := hx
  exact (hk a ha).2 x hx

private def scrubSessOut (r : (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote) :
    (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote :=
  (r.1, (scrubSim r.2.1, r.2.2))

private def SessSubInvs (r : (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote) : Prop :=
  (∀ e ∈ r.2.1.2.1, e.2.2.2.2.2.1.length = 32) ∧
  (∀ e ∈ r.2.1.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32) ∧
  (∀ se ∈ r.2.2.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true)

private theorem scrubAndSupp_sim_letV {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    {e₁ : Expr pqxdhOps Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂} {ρ₁ : Env Γ₁}
    {e₂ : Expr pqxdhOps Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (he : e₁.eval ρ₁ = e₂.eval ρ₂)
    (hk : ∀ a, ScrubAndSupp f Q
      (simulateQ φ ((k₁ .zero).eval (.cons a ρ₁)))
      (simulateQ φ ((k₂ .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((letV e₁ k₁).eval ρ₁))
      (simulateQ φ ((letV e₂ k₂).eval ρ₂)) := by
  rw [letV_eval, letV_eval, he]
  exact hk (e₂.eval ρ₂)

private theorem scrubAndSupp_sim_bindV_raw {ι : Type} {T : OracleSpec.{0} ι} {I : Iface pqSig T}
    {ι' : Type} {T' : OracleSpec.{0, 0} ι'} {φ : QueryImpl T (OracleComp T')}
    {Γ₁ Γ₂ : List (Ty pqSig)} {τ₁ τ₂ : Ty pqSig}
    (f : τ₂.denote → τ₂.denote) (Q : τ₂.denote → Prop)
    {c₁ : Comp pqxdhOps I Γ₁ τ₁} {k₁ : Var (τ₁ :: Γ₁) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₁) τ₂} {ρ₁ : Env Γ₁}
    {c₂ : Comp pqxdhOps I Γ₂ τ₁} {k₂ : Var (τ₁ :: Γ₂) τ₁ → Comp pqxdhOps I (τ₁ :: Γ₂) τ₂} {ρ₂ : Env Γ₂}
    (hc : c₁.eval ρ₁ = c₂.eval ρ₂)
    (hk : ∀ a ∈ support (simulateQ φ (c₂.eval ρ₂)),
      ScrubAndSupp f Q
        (simulateQ φ ((k₁ .zero).eval (.cons a ρ₁)))
        (simulateQ φ ((k₂ .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp f Q
      (simulateQ φ ((bindV c₁ k₁).eval ρ₁))
      (simulateQ φ ((bindV c₂ k₂).eval ρ₂)) :=
  scrubAndSupp_sim_bindV_eq f Q (congrArg (simulateQ φ) hc) hk

private theorem sessSubInvs_pair_fsUpd {Δ : List (Ty pqSig)}
    {respE : Expr pqxdhOps Δ authRespTy} {simE : Expr pqxdhOps Δ fgSimTy}
    {baseE : Expr pqxdhOps Δ authStateTy} {fgLE : Expr pqxdhOps Δ (.list fgPatchEntryTy)}
    {rootLE : Expr pqxdhOps Δ (.list rootEntryTy)} {sauxE : Expr pqxdhOps Δ sessAuxLegTy} {ρ : Env Δ}
    (h1 : ∀ e ∈ fgLE.eval ρ, e.2.2.2.2.2.1.length = 32)
    (h2 : ∀ e ∈ rootLE.eval ρ, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (h3 : ∀ se ∈ (sauxE.eval ρ).2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    SessSubInvs ((Expr.pair respE (.pair (fsUpd simE (base := baseE) (fgL := fgLE) (rootL := rootLE)) sauxE)).eval ρ) :=
  ⟨h1, h2, h3⟩


private abbrev sessOutTy : Ty pqSig := .prod authRespTy (.prod fgSimTy sessAuxLegTy)

private theorem sss_iteC {P : Primitives} {Δ : List (Ty pqSig)}
    {b : Expr pqxdhOps Δ .bool} {t e : Comp pqxdhOps pqGapDhIface Δ sessOutTy} {ρ₁ ρ₂ : Env Δ}
    (hb : b.eval ρ₁ = b.eval ρ₂)
    (ht : b.eval ρ₂ = true → ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) (t.eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) (t.eval ρ₂)))
    (he : b.eval ρ₂ = false → ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) (e.eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) (e.eval ρ₂))) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t e).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) ((Comp.iteC b t e).eval ρ₂)) :=
  scrubAndSupp_sim_iteC scrubSessOut SessSubInvs hb ht he

private theorem sss_caseOptV {P : Primitives} {Δ : List (Ty pqSig)} {τ₁ : Ty pqSig}
    {o : Expr pqxdhOps Δ (.opt τ₁)} {n : Comp pqxdhOps pqGapDhIface Δ sessOutTy}
    {s : Var (τ₁ :: Δ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Δ) sessOutTy} {ρ₁ ρ₂ : Env Δ}
    (ho : o.eval ρ₁ = o.eval ρ₂)
    (hn : ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) (n.eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) (n.eval ρ₂)))
    (hs : ∀ a, ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((s .zero).eval (.cons a ρ₁)))
      (simulateQ (primElimL gapDhOracleSpec P) ((s .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((caseOptV o n s).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) ((caseOptV o n s).eval ρ₂)) :=
  scrubAndSupp_sim_caseOptV scrubSessOut SessSubInvs ho hn hs

private theorem sss_letV {P : Primitives} {Δ : List (Ty pqSig)} {τ₁ : Ty pqSig}
    {e : Expr pqxdhOps Δ τ₁}
    {k : Var (τ₁ :: Δ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Δ) sessOutTy} {ρ₁ ρ₂ : Env Δ}
    (he : e.eval ρ₁ = e.eval ρ₂)
    (hk : ∀ a, ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a ρ₁)))
      (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) ((letV e k).eval ρ₂)) :=
  scrubAndSupp_sim_letV scrubSessOut SessSubInvs he hk

private theorem sss_bindV_raw {P : Primitives} {Δ : List (Ty pqSig)} {τ₁ : Ty pqSig}
    {c : Comp pqxdhOps pqGapDhIface Δ τ₁}
    {k : Var (τ₁ :: Δ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Δ) sessOutTy} {ρ₁ ρ₂ : Env Δ}
    (hc : c.eval ρ₁ = c.eval ρ₂)
    (hk : ∀ a ∈ support (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₂)),
      ScrubAndSupp scrubSessOut SessSubInvs
        (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a ρ₁)))
        (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((bindV c k).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) ((bindV c k).eval ρ₂)) :=
  scrubAndSupp_sim_bindV_raw scrubSessOut SessSubInvs hc hk

private theorem sss_bindV_map {P : Primitives} {Δ : List (Ty pqSig)} {τ₁ : Ty pqSig}
    (g : τ₁.denote → τ₁.denote)
    {c : Comp pqxdhOps pqGapDhIface Δ τ₁}
    {k : Var (τ₁ :: Δ) τ₁ → Comp pqxdhOps pqGapDhIface (τ₁ :: Δ) sessOutTy} {ρ₁ ρ₂ : Env Δ}
    (hc : simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₁) =
      g <$> simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₂))
    (hk : ∀ a ∈ support (simulateQ (primElimL gapDhOracleSpec P) (c.eval ρ₂)),
      ScrubAndSupp scrubSessOut SessSubInvs
        (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons (g a) ρ₁)))
        (simulateQ (primElimL gapDhOracleSpec P) ((k .zero).eval (.cons a ρ₂)))) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((bindV c k).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) ((bindV c k).eval ρ₂)) :=
  scrubAndSupp_sim_bindV_map g scrubSessOut SessSubInvs hc hk

private theorem stUpd_send_eval_congr {Δ : List (Ty pqSig)} {ρ₁ ρ₂ : Env Δ}
    {stE : Expr pqxdhOps Δ authStateTy}
    {sessE : Expr pqxdhOps Δ (.list authSessionEntryTy)}
    {uSE : Expr pqxdhOps Δ (.list _root_.SignalPqxdh.Security.ReductionDsl.sessionIdTy)}
    (hst : stE.eval ρ₁ = stE.eval ρ₂) (hsess : sessE.eval ρ₁ = sessE.eval ρ₂)
    (huS : uSE.eval ρ₁ = uSE.eval ρ₂) :
    (stUpd stE (sess := sessE) (usedS := uSE)).eval ρ₁ =
      (stUpd stE (sess := sessE) (usedS := uSE)).eval ρ₂ := by
  dsimp only [stUpd, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN, stKyb, stAdv,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stSecb,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.stHasWon, Expr.eval]
  rw [hst, hsess, huS]

private theorem scrubSessOut_ret_eq {Δ₁ Δ₂ : List (Ty pqSig)}
    {respE₁ : Expr pqxdhOps Δ₁ authRespTy} {simE₁ : Expr pqxdhOps Δ₁ fgSimTy}
    {baseE₁ : Expr pqxdhOps Δ₁ authStateTy} {fgLE₁ : Expr pqxdhOps Δ₁ (.list fgPatchEntryTy)}
    {rootLE₁ : Expr pqxdhOps Δ₁ (.list rootEntryTy)} {sauxE₁ : Expr pqxdhOps Δ₁ sessAuxLegTy} {ρ₁ : Env Δ₁}
    {respE₂ : Expr pqxdhOps Δ₂ authRespTy} {simE₂ : Expr pqxdhOps Δ₂ fgSimTy}
    {baseE₂ : Expr pqxdhOps Δ₂ authStateTy} {fgLE₂ : Expr pqxdhOps Δ₂ (.list fgPatchEntryTy)}
    {rootLE₂ : Expr pqxdhOps Δ₂ (.list rootEntryTy)} {sauxE₂ : Expr pqxdhOps Δ₂ sessAuxLegTy} {ρ₂ : Env Δ₂}
    (hResp : respE₁.eval ρ₁ = respE₂.eval ρ₂)
    (hSim : simE₁.eval ρ₁ = scrubSim (simE₂.eval ρ₂))
    (hBase : baseE₁.eval ρ₁ = baseE₂.eval ρ₂)
    (hFgL : fgLE₁.eval ρ₁ = fgLE₂.eval ρ₂)
    (hRootL : rootLE₁.eval ρ₁ = (rootLE₂.eval ρ₂).map scrubRootEntry)
    (hSaux : sauxE₁.eval ρ₁ = sauxE₂.eval ρ₂) :
    (Expr.pair respE₁ (.pair (fsUpd simE₁ (base := baseE₁) (fgL := fgLE₁) (rootL := rootLE₁)) sauxE₁)).eval ρ₁ =
      scrubSessOut ((Expr.pair respE₂ (.pair (fsUpd simE₂ (base := baseE₂) (fgL := fgLE₂) (rootL := rootLE₂)) sauxE₂)).eval ρ₂) := by
  dsimp only [fsUpd, fsRaw, fsLog, fsResp, fsPows, Expr.eval, scrubSessOut]
  rw [hResp, hBase, hFgL, hRootL, hSaux, hSim]
  simp only [scrubSim_mk]

private theorem ce_query_same {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Δ : List (Ty pqSig)} {ρ₁ ρ₂ : Env Δ} (g : I.Tag)
    {e : Expr pqxdhOps Δ (I.dom g)} (h : e.eval ρ₁ = e.eval ρ₂) :
    (Comp.query g e : Comp pqxdhOps I Δ _).eval ρ₁ =
      (Comp.query g e : Comp pqxdhOps I Δ _).eval ρ₂ := by
  simp only [Comp.eval]; rw [h]

private abbrev rkOutTy : Ty pqSig :=
  .prod (.prod (B 32) (B 32)) (.prod (.list rootEntryTy) (.prod (.list seqRootEntryTy) .nat))
private abbrev drOutTy : Ty pqSig :=
  .prod drKeyTy (.prod (.list fgPatchEntryTy) (.prod (.list seqFgEntryTy) .nat))

private theorem sss_rootPatch {P : Primitives} {Δ : List (Ty pqSig)} (K_ro : ℕ)
    {rkE : Expr pqxdhOps Δ (B 32)} {posE : Expr pqxdhOps Δ fgPosTy}
    {rootLE : Expr pqxdhOps Δ (.list rootEntryTy)}
    {rootSessE : Expr pqxdhOps Δ (.list seqRootEntryTy)}
    {rootCtrE : Expr pqxdhOps Δ .nat}
    {k : Var (rkOutTy :: Δ) rkOutTy → Comp pqxdhOps pqGapDhIface (rkOutTy :: Δ) sessOutTy}
    {ρ₁ ρ₂ : Env Δ}
    (hrkEq : rkE.eval ρ₁ = rkE.eval ρ₂)
    (hposEq : posE.eval ρ₁ = posE.eval ρ₂)
    (hrootLEq : rootLE.eval ρ₁ = (rootLE.eval ρ₂).map scrubRootEntry)
    (hsessEq : rootSessE.eval ρ₁ = rootSessE.eval ρ₂)
    (hctrEq : rootCtrE.eval ρ₁ = rootCtrE.eval ρ₂)
    (hrk32 : (rkE.eval ρ₂).length = 32)
    (hpos32 : posIs32 (posE.eval ρ₂) = true)
    (hCanon : ∀ e ∈ rootLE.eval ρ₂, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ rootSessE.eval ρ₂, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true)
    (hk : ∀ rkOut,
      (∀ e ∈ rkOut.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32) →
      (∀ se ∈ rkOut.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) →
      ScrubAndSupp scrubSessOut SessSubInvs
        (simulateQ (primElimL gapDhOracleSpec P)
          ((k .zero).eval (.cons (rkOut.1, (rkOut.2.1.map scrubRootEntry, rkOut.2.2)) ρ₁)))
        (simulateQ (primElimL gapDhOracleSpec P)
          ((k .zero).eval (.cons rkOut ρ₂)))) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (rootPatchWithShadowC K_ro rkE posE rootLE rootSessE rootCtrE) k).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P)
        ((bindV (rootPatchWithShadowC K_ro rkE posE rootLE rootSessE rootCtrE) k).eval ρ₂)) := by
  have hRp := rootPatchWithShadowC_scrub_and_supp (P := P) K_ro
    rkE posE rootLE rootSessE rootCtrE ρ₁
    rkE posE rootLE rootSessE rootCtrE ρ₂
    hrkEq hposEq hrootLEq hsessEq hctrEq hrk32 hpos32 hCanon hSess
  exact sss_bindV_map (τ₁ := rkOutTy) (fun r => (r.1, (r.2.1.map scrubRootEntry, r.2.2))) hRp.1
    fun rkOut hrkOut =>
      let ⟨hc, hs⟩ := hRp.2 rkOut hrkOut
      hk rkOut hc hs

private theorem eCaseOpt_eval_congr {Δ : List (Ty pqSig)} {τ σ : Ty pqSig}
    {o : Expr pqxdhOps Δ (.opt τ)} {n : Expr pqxdhOps Δ σ}
    {s : Var (τ :: Δ) τ → Expr pqxdhOps (τ :: Δ) σ} {ρ₁ ρ₂ : Env Δ}
    (ho : o.eval ρ₁ = o.eval ρ₂)
    (hn : n.eval ρ₁ = n.eval ρ₂)
    (hs : ∀ u, (s .zero).eval (.cons u ρ₁) = (s .zero).eval (.cons u ρ₂)) :
    (eCaseOpt o n s).eval ρ₁ = (eCaseOpt o n s).eval ρ₂ := by
  dsimp only [eCaseOpt, Expr.eval]
  rw [ho]; cases o.eval ρ₂ with
  | none => exact hn
  | some u => exact hs u

private theorem aSendUnfresh_eval_congr {Δ : List (Ty pqSig)} {ρ₁ ρ₂ : Env Δ}
    {e1 : Expr pqxdhOps Δ drKeyTy} {e2 : Expr pqxdhOps Δ (B 32)}
    {e3 : Expr pqxdhOps Δ (B 32)} {e4 : Expr pqxdhOps Δ _}
    (h1 : e1.eval ρ₁ = e1.eval ρ₂) (h2 : e2.eval ρ₁ = e2.eval ρ₂)
    (h3 : e3.eval ρ₁ = e3.eval ρ₂) (h4 : e4.eval ρ₁ = e4.eval ρ₂) :
    (aSendUnfresh e1 e2 e3 e4).eval ρ₁ = (aSendUnfresh e1 e2 e3 e4).eval ρ₂ := by
  dsimp only [aSendUnfresh, Expr.eval]
  rw [h1, h2, h3, h4]

private theorem aRecvUnfresh_eval_congr {Δ : List (Ty pqSig)} {ρ₁ ρ₂ : Env Δ}
    {e1 : Expr pqxdhOps Δ drKeyTy} {e2 : Expr pqxdhOps Δ (B 32)}
    {e3 : Expr pqxdhOps Δ (B 32)} {e4 : Expr pqxdhOps Δ _}
    (h1 : e1.eval ρ₁ = e1.eval ρ₂) (h2 : e2.eval ρ₁ = e2.eval ρ₂)
    (h3 : e3.eval ρ₁ = e3.eval ρ₂) (h4 : e4.eval ρ₁ = e4.eval ρ₂) :
    (aRecvUnfresh e1 e2 e3 e4).eval ρ₁ = (aRecvUnfresh e1 e2 e3 e4).eval ρ₂ := by
  dsimp only [aRecvUnfresh, Expr.eval]
  rw [h1, h2, h3, h4]

private theorem rkOut_fst_eval_eq {Γ Δ : List (Ty pqSig)}
    {rkOut : rkOutTy.denote} {n : Nat} {ρ₁ ρ₂ : Env Δ}
    {x : Var Γ rkOutTy} [hx : Ext Γ Δ]
    (h₁ : EnvValAt (τ := rkOutTy) (rkOut.1, (rkOut.2.1.map scrubRootEntry, rkOut.2.2)) n ρ₁)
    (h₂ : EnvValAt (τ := rkOutTy) rkOut n ρ₂)
    (hn : varDepth (hx.wk x) = n) :
    (Expr.fst (v x)).eval ρ₁ = (Expr.fst (v x)).eval ρ₂ :=
  (congrArg Prod.fst (h₁.eval_v x hn)).trans (congrArg Prod.fst (h₂.eval_v x hn)).symm

private theorem rkOut_snd_snd_eval_eq {Γ Δ : List (Ty pqSig)}
    {rkOut : rkOutTy.denote} {n : Nat} {ρ₁ ρ₂ : Env Δ}
    {x : Var Γ rkOutTy} [hx : Ext Γ Δ]
    (h₁ : EnvValAt (τ := rkOutTy) (rkOut.1, (rkOut.2.1.map scrubRootEntry, rkOut.2.2)) n ρ₁)
    (h₂ : EnvValAt (τ := rkOutTy) rkOut n ρ₂)
    (hn : varDepth (hx.wk x) = n) :
    (Expr.snd (.snd (v x))).eval ρ₁ = (Expr.snd (.snd (v x))).eval ρ₂ :=
  (congrArg (fun p : rkOutTy.denote => p.2.2) (h₁.eval_v x hn)).trans
    (congrArg (fun p : rkOutTy.denote => p.2.2) (h₂.eval_v x hn)).symm

private theorem rkOut_rootL_eval_eq {Γ Δ : List (Ty pqSig)}
    {rkOut : rkOutTy.denote} {n : Nat} {ρ₁ ρ₂ : Env Δ}
    {x : Var Γ rkOutTy} [hx : Ext Γ Δ]
    (h₁ : EnvValAt (τ := rkOutTy) (rkOut.1, (rkOut.2.1.map scrubRootEntry, rkOut.2.2)) n ρ₁)
    (h₂ : EnvValAt (τ := rkOutTy) rkOut n ρ₂)
    (hn : varDepth (hx.wk x) = n) :
    (Expr.fst (.snd (v x))).eval ρ₁ = ((Expr.fst (.snd (v x))).eval ρ₂).map scrubRootEntry :=
  (congrArg (fun p : rkOutTy.denote => p.2.1) (h₁.eval_v x hn)).trans
    (congrArg (fun p : rkOutTy.denote => p.2.1.map scrubRootEntry) (h₂.eval_v x hn)).symm

private theorem drOut_fgL_inv {Γ Δ : List (Ty pqSig)}
    {dr : drOutTy.denote} {n : Nat} {ρ : Env Δ}
    {x : Var Γ drOutTy} [hx : Ext Γ Δ]
    (h : EnvValAt (τ := drOutTy) dr n ρ) (hn : varDepth (hx.wk x) = n)
    (hInv : ∀ e ∈ dr.2.1, e.2.2.2.2.2.1.length = 32) :
    ∀ e ∈ (Expr.fst (.snd (v x))).eval ρ, e.2.2.2.2.2.1.length = 32 := by
  have heq : (Expr.fst (.snd (v x))).eval ρ = dr.2.1 :=
    congrArg (fun p : drOutTy.denote => p.2.1) (h.eval_v x hn)
  rw [heq]; exact hInv

private theorem rkOut_canon_inv {Γ Δ : List (Ty pqSig)}
    {rkOut : rkOutTy.denote} {n : Nat} {ρ : Env Δ}
    {x : Var Γ rkOutTy} [hx : Ext Γ Δ]
    (h : EnvValAt (τ := rkOutTy) rkOut n ρ) (hn : varDepth (hx.wk x) = n)
    (hInv : ∀ e ∈ rkOut.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32) :
    ∀ e ∈ (Expr.fst (.snd (v x))).eval ρ, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32 := by
  have heq : (Expr.fst (.snd (v x))).eval ρ = rkOut.2.1 :=
    congrArg (fun p : rkOutTy.denote => p.2.1) (h.eval_v x hn)
  rw [heq]; exact hInv

private theorem rkOut_sess_inv {Γr Δ : List (Ty pqSig)}
    {rkOut : rkOutTy.denote} {n : Nat} {ρ : Env Δ}
    {e1 : Expr pqxdhOps Δ (.list seqFgEntryTy)} {e2 : Expr pqxdhOps Δ .nat}
    {x : Var Γr rkOutTy} [hx : Ext Γr Δ]
    (h : EnvValAt (τ := rkOutTy) rkOut n ρ) (hn : varDepth (hx.wk x) = n)
    (hInv : ∀ se ∈ rkOut.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    ∀ se ∈ ((Expr.pair e1 (.pair e2 (.snd (.snd (v x))))).eval ρ).2.2.1,
      se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true := by
  have heq : ((Expr.pair e1 (.pair e2 (.snd (.snd (v x))))).eval ρ).2.2.1 = rkOut.2.2.1 :=
    congrArg (fun p : rkOutTy.denote => p.2.2.1) (h.eval_v x hn)
  rw [heq]; exact hInv

private theorem patchWithShadowC_vz_eval_mask {Δ' : List (Ty pqSig)} {m' : List Bool}
    {ρ₁ ρ₂ : Env (patchKeyTy :: Δ')} (h : EnvMaskEq (true :: m') ρ₁ ρ₂) (K_ro : ℕ)
    (fgL : Expr pqxdhOps (patchKeyTy :: Δ') (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps (patchKeyTy :: Δ') (.list seqFgEntryTy))
    (fgCtr : Expr pqxdhOps (patchKeyTy :: Δ') .nat)
    (hL : fgL.eval ρ₁ = fgL.eval ρ₂)
    (hS : fgSess.eval ρ₁ = fgSess.eval ρ₂)
    (hC : fgCtr.eval ρ₁ = fgCtr.eval ρ₂) :
    (patchWithShadowC K_ro (.vz : Var (patchKeyTy :: Δ') patchKeyTy) fgL fgSess fgCtr).eval ρ₁ =
      (patchWithShadowC K_ro (.vz : Var (patchKeyTy :: Δ') patchKeyTy) fgL fgSess fgCtr).eval ρ₂ := by
  unfold patchWithShadowC
  rw [letV_eval, letV_eval]
  have hst0 : (Expr.pair fgL (.pair fgSess fgCtr)).eval ρ₁ =
      (Expr.pair fgL (.pair fgSess fgCtr)).eval ρ₂ := by
    dsimp only [Expr.eval]; rw [hL, hS, hC]
  rw [hst0]
  exact (h.cons_true _).comp_eval _ rfl

private structure SessEnvRel (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote)
    {Δ : List (Ty pqSig)} (m : List Bool) (dSim dSaux : Nat) (ρ₁ ρ₂ : Env Δ) : Prop where
  mask : EnvMaskEq m ρ₁ ρ₂
  sim₁ : EnvValAt (scrubSim sim) dSim ρ₁
  sim₂ : EnvValAt sim dSim ρ₂
  saux₁ : EnvValAt saux dSaux ρ₁
  saux₂ : EnvValAt saux dSaux ρ₂

private theorem SessEnvRel.top₁ {sim : fgSimTy.denote} {saux : sessAuxLegTy.denote}
    {Δ : List (Ty pqSig)} {σ : Ty pqSig} {m : List Bool} {dSim dSaux : Nat}
    {a₁ a₂ : σ.denote} {ρ₁ ρ₂ : Env Δ}
    (_ : SessEnvRel sim saux m dSim dSaux (.cons a₁ ρ₁) (.cons a₂ ρ₂)) :
    EnvValAt a₁ 0 (.cons a₁ ρ₁) := .zero ρ₁

private theorem SessEnvRel.top₂ {sim : fgSimTy.denote} {saux : sessAuxLegTy.denote}
    {Δ : List (Ty pqSig)} {σ : Ty pqSig} {m : List Bool} {dSim dSaux : Nat}
    {a₁ a₂ : σ.denote} {ρ₁ ρ₂ : Env Δ}
    (_ : SessEnvRel sim saux m dSim dSaux (.cons a₁ ρ₁) (.cons a₂ ρ₂)) :
    EnvValAt a₂ 0 (.cons a₂ ρ₂) := .zero ρ₂

private theorem SessEnvRel.push {sim : fgSimTy.denote} {saux : sessAuxLegTy.denote}
    {Δ : List (Ty pqSig)} {σ : Ty pqSig} {m : List Bool} {dSim dSaux : Nat} {ρ₁ ρ₂ : Env Δ}
    (h : SessEnvRel sim saux m dSim dSaux ρ₁ ρ₂) (a : σ.denote) :
    SessEnvRel sim saux (true :: m) (dSim + 1) (dSaux + 1) (.cons a ρ₁) (.cons a ρ₂) :=
  ⟨h.mask.cons_true a, h.sim₁.succ a, h.sim₂.succ a, h.saux₁.succ a, h.saux₂.succ a⟩

private theorem SessEnvRel.push_diff {sim : fgSimTy.denote} {saux : sessAuxLegTy.denote}
    {Δ : List (Ty pqSig)} {σ : Ty pqSig} {m : List Bool} {dSim dSaux : Nat} {ρ₁ ρ₂ : Env Δ}
    (h : SessEnvRel sim saux m dSim dSaux ρ₁ ρ₂) (a₁ a₂ : σ.denote) :
    SessEnvRel sim saux (false :: m) (dSim + 1) (dSaux + 1) (.cons a₁ ρ₁) (.cons a₂ ρ₂) :=
  ⟨h.mask.cons_false a₁ a₂, h.sim₁.succ a₁, h.sim₂.succ a₂, h.saux₁.succ a₁, h.saux₂.succ a₂⟩

private theorem SessEnvRel.abort {P : Primitives} {sim : fgSimTy.denote} {saux : sessAuxLegTy.denote}
    {Δ Γs Γx : List (Ty pqSig)} {m : List Bool} {dSim dSaux : Nat} {ρ₁ ρ₂ : Env Δ}
    (h : SessEnvRel sim saux m dSim dSaux ρ₁ ρ₂)
    (hFgL : ∀ e ∈ sim.2.1, e.2.2.2.2.2.1.length = 32)
    (hCanon : ∀ e ∈ sim.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true)
    {vSim : Var Γs fgSimTy} [hs : Ext Γs Δ] {vSaux : Var Γx sessAuxLegTy} [hx : Ext Γx Δ]
    (hdSim : varDepth (hs.wk vSim) = dSim) (hdSaux : varDepth (hx.wk vSaux) = dSaux) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.ret (I := pqGapDhIface) (.pair aNone (.pair (v vSim) (v vSaux)))).eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P)
        ((Comp.ret (I := pqGapDhIface) (.pair aNone (.pair (v vSim) (v vSaux)))).eval ρ₂)) := by
  rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure]
  dsimp only [Expr.eval, aNone]
  rw [h.sim₁.eval_v vSim hdSim, h.sim₂.eval_v vSim hdSim,
      h.saux₁.eval_v vSaux hdSaux, h.saux₂.eval_v vSaux hdSaux]
  exact scrubAndSupp_pure _ scrubSessOut SessSubInvs rfl ⟨hFgL, hCanon, hSess⟩

private abbrev sendInpTy : Ty pqSig :=
  .prod a1gParams2Ty (.prod fgSimTy (.prod sessAuxLegTy sendQTy))

private def fgSend2TailC (S : Setup) (F : AuthKindFuels) {Δ : List (Ty pqSig)}
    {Γpa Γsim Γsaux Γst Γpows Γbu Γm0 Γm1 Γsid ΓuE Γpp Γfresh ΓisT ΓekRaw ΓephSk Γspqr Γsc :
      List (Ty pqSig)}
    (pa : Var Γpa a1gParams2Ty) (sim : Var Γsim fgSimTy) (saux : Var Γsaux sessAuxLegTy)
    (st : Var Γst authStateTy) (pows : Var Γpows (.list (.prod (B 32) (B 32))))
    (bu : Var Γbu preKeyBundleTy) (m0 : Var Γm0 (B _root_.SignalPqxdh.authMaxMsgLen))
    (m1 : Var Γm1 (B _root_.SignalPqxdh.authMaxMsgLen)) (sid : Var Γsid sessionIdTy)
    (uE : Var ΓuE (.prod .nat principalEntryTy))
    (pp : Var Γpp (.opt (.prod .nat principalEntryTy)))
    (fresh : Var Γfresh .bool) (isT : Var ΓisT .bool)
    (ekRaw : Var ΓekRaw (B 32)) (ephSk : Var ΓephSk (B 32)) (spqrCoins : Var Γspqr (B 32))
    (sc : Var Γsc (.prod (B 32) (B 1568)))
    [Ext Γpa Δ] [Ext Γsim Δ] [Ext Γsaux Δ] [Ext Γst Δ] [Ext Γpows Δ] [Ext Γbu Δ]
    [Ext Γm0 Δ] [Ext Γm1 Δ] [Ext Γsid Δ] [Ext ΓuE Δ] [Ext Γpp Δ] [Ext Γfresh Δ]
    [Ext ΓisT Δ] [Ext ΓekRaw Δ] [Ext ΓephSk Δ] [Ext Γspqr Δ] [Ext Γsc Δ] :
    Comp pqxdhOps pqGapDhIface Δ sessOutTy :=
  bindV (.queryPrimC .x25519Base (v ekRaw)) fun ekPkRaw =>
  letV (.ite (v isT) (.litBytes 32 []) (v ekRaw)) fun ekSk =>
  letV (.ite (v isT) (pa2U (v pa)) (v ekPkRaw)) fun ekPk =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (lookupSpkSkC S F.K_on st pows (buSpkB (v bu))))
    fun spkSk =>
  bindV (twoSideC (q4 (peSecIKA0 (.snd (v uE))) (v spkSk)
      (peIkAPk (.snd (v uE))) (buSpkB (v bu))))
    fun p1 =>
  bindV (twoSideC (q4 (v ekSk) (.litBytes 32 []) (v ekPk) (buIkB (v bu)))) fun p2 =>
  bindV (twoSideC (q4 (v ekSk) (.litBytes 32 []) (v ekPk) (buSpkB (v bu)))) fun p3 =>
  bindV (twoSideOptC (eCaseOpt (buOpkB (v bu)) .noneE fun o =>
      .someE (q4 (v ekSk) (.litBytes 32 []) (v ekPk) (.snd (v o))))) fun p4 =>
  letV (.pair (v p1) (.pair (v p2) (.pair (v p3) (.pair (v p4) (.fst (v sc)))))) fun pk =>
  bindV (patchWithShadowC F.K_ro pk (fsL (v sim)) (saFgSess (v saux)) (saFgCtr (v saux))) fun dr =>
  bindV (.queryPrimC .x25519Base (v ephSk)) fun ephPk =>
  bindV (.queryPrimC .x25519 (.pair (v ephSk) (buSpkB (v bu)))) fun dhR =>
  bindV (mkSecretPosC (v dhR)) fun posR =>
  bindV (rootPatchWithShadowC F.K_ro (.fst (.fst (v dr))) (v posR)
      (fsRootL (v sim)) (saRootSess (v saux)) (saRootCtr (v saux))) fun rkOut =>
  bindV (.queryPrimC .chainKdfSeed (.snd (.fst (v rkOut)))) fun mkSeed =>
  bindV (.queryPrimC .chainKdfNext (.snd (.fst (v rkOut)))) fun ck11 =>
  bindV (.queryPrimC (.spqrInitSend 32 _root_.SignalPqxdh.authMaxWireLen)
      (.pair (.snd (.snd (.fst (v dr)))) (v spqrCoins))) fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair aNone (.pair
      (fsUpd (v sim) (fgL := .fst (.snd (v dr))) (rootL := .fst (.snd (v rkOut))))
      (.pair (.fst (.snd (.snd (v dr))))
        (.pair (.snd (.snd (.snd (v dr)))) (.snd (.snd (v rkOut)))))))) fun sp =>
  bindV (.queryPrimC (.deriveMsgKeys 32) (.pair (v mkSeed) (.fst (.snd (v sp))))) fun mk =>
  letV (firstMsgADE (peIkAPk (.snd (v uE))) (buIkB (v bu)) (v ephPk) (.snd (.snd (v sp))))
    fun ad =>
  bindV (.queryPrimC (.aeadEnc 8318 _root_.SignalPqxdh.authMaxMsgLen _root_.SignalPqxdh.authMaxWireLen)
      (.pair (v mk) (.pair (v ad) (.ite (v fresh) (.ite (stSecb (v st)) (v m1) (v m0)) (v m0)))))
    fun ct =>
  letV (.pair (hdMk (peIkAPk (.snd (v uE))) (v ekPk) (buSpkId (v bu)) (optFst (buOpkB (v bu)))
      (buPqspkId (v bu)) (.snd (v sc))) (.pair (v ephPk) (.pair (.snd (.snd (v sp))) (v ct))))
    fun wm =>
  letV (eCaseOpt (v pp) (.pair (.litBool false) (.litBool false)) fun p =>
      .pair (eAny F.K_on (stSpks (v st)) fun b => .boolAnd (natEq (.fst (.fst (v b))) (.fst (v p)))
          (.bytesBeq (sbSpkPk (.snd (v b))) (buSpkB (v bu))))
        (eAny F.K_on (stSpks (v st)) fun b => .boolAnd (natEq (.fst (.fst (v b))) (.fst (v p)))
          (.bytesBeq (sbPqspkPk (.snd (v b))) (buPqspkB (v bu))))) fun hon =>
  letV (seMk (v sid) (buIkB (v bu)) (buSpkB (v bu)) (optSnd (buOpkB (v bu))) (buPqspkB (v bu))
      (.fst (v hon)) (.litBool false) (.snd (v hon)) (v ekSk) (v ephSk) (v fresh)
      (.boolAnd (v fresh) (.boolNot (.bytesBeq (v m0) (v m1))))) fun se =>
  .ret (.pair (eCaseOpt (v pp)
      (aSendUnfresh (.fst (v dr)) (.fst (.fst (v rkOut))) (v ck11) (v wm))
      fun _ => aSendFresh (v wm))
    (.pair
      (fsUpd (v sim) (base := stUpd (v st) (sess := .listCons (v se) (stSess (v st)))
          (usedS := .listCons (v sid) (stUsedS (v st))))
        (fgL := .fst (.snd (v dr))) (rootL := .fst (.snd (v rkOut))))
      (.pair (.fst (.snd (.snd (v dr))))
        (.pair (.snd (.snd (.snd (v dr)))) (.snd (.snd (v rkOut)))))))

private abbrev sendMidCtx : List (Ty pqSig) :=
  [.prod (B 32) (B 1568), PTag.kemEncaps.cod, (PTag.sigVerify 1569).cod, (PTag.sigVerify 33).cod, B 32,
   B 32, B 32, B 32, B 32, .bool, .bool, .bool,
   .opt (.prod .nat principalEntryTy), .prod .nat principalEntryTy,
   sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen,
   preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy,
   sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy]

local macro "sss_pre" hR:ident : tactic => `(tactic|
  repeat' first
  | (with_reducible refine sss_letV ?_ fun x => ?_
     focus (exact ($hR).mask.expr_eval _ rfl)
     have $hR := ($hR).push x)
  | (with_reducible refine sss_bindV_raw ?_ fun x _ => ?_
     focus (first | exact ($hR).mask.liftChal_eval _ rfl | exact ($hR).mask.comp_eval _ rfl)
     have $hR := ($hR).push x))

local macro "sss_step_opk" hR:ident _opk:ident hFgL:ident hCanon:ident hSess:ident : tactic => `(tactic|
  first
  | (with_reducible refine sss_letV ?_ fun x => ?_
     focus (first | exact ($hR).mask.expr_eval _ rfl
                  | (split_ifs <;> exact ($hR).mask.expr_eval _ rfl))
     have $hR := ($hR).push x)
  | (with_reducible refine sss_bindV_raw ?_ fun x _ => ?_
     focus (first | exact ($hR).mask.liftChal_eval _ rfl | exact ($hR).mask.comp_eval _ rfl
                  | (split_ifs <;> exact ($hR).mask.comp_eval _ rfl))
     have $hR := ($hR).push x)
  | (with_reducible refine sss_iteC ?_ ?_ fun _ => ?_
     focus (first | exact ($hR).mask.expr_eval _ rfl
                  | (split_ifs <;> exact ($hR).mask.expr_eval _ rfl))
     focus (intro _; exact ($hR).abort $hFgL $hCanon $hSess rfl rfl))
  | (with_reducible refine sss_caseOptV ?_ ?_ fun x => ?_
     focus (exact ($hR).mask.expr_eval _ rfl)
     focus (exact ($hR).abort $hFgL $hCanon $hSess rfl rfl)
     have $hR := ($hR).push x))

local macro "sss_post" hR:ident hD:ident hRk₁:ident hRk₂:ident : tactic => `(tactic|
  repeat' first
  | (with_reducible refine sss_letV ?_ fun x => ?_
     focus (exact ($hR).mask.expr_eval _ rfl)
     have $hR := ($hR).push x; have $hD := ($hD).succ x; have $hRk₁ := ($hRk₁).succ x; have $hRk₂ := ($hRk₂).succ x)
  | (with_reducible refine sss_bindV_raw ?_ fun x _ => ?_
     focus (first | exact ($hR).mask.liftChal_eval _ rfl
                  | exact ce_query_same _ (congrArg Prod.snd (rkOut_fst_eval_eq $hRk₁ $hRk₂ rfl))
                  | exact ($hR).mask.comp_eval _ rfl)
     have $hR := ($hR).push x; have $hD := ($hD).succ x; have $hRk₁ := ($hRk₁).succ x; have $hRk₂ := ($hRk₂).succ x))

local macro "sss_post_abort" hR:ident hD:ident hRk₁:ident hRk₂:ident hdrFgL:ident hNewCanon:ident hNewSess:ident : tactic => `(tactic|
  (rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure]
   refine scrubAndSupp_pure _ scrubSessOut SessSubInvs
     (scrubSessOut_ret_eq rfl
       ((($hR).sim₁.eval_v _ rfl).trans (congrArg scrubSim (($hR).sim₂.eval_v _ rfl)).symm)
       (by dsimp only [fsBase, Expr.eval]; rw [($hR).sim₁.eval_v _ rfl, ($hR).sim₂.eval_v _ rfl]; simp only [scrubSim])
       (($hR).mask.expr_eval _ rfl) (rkOut_rootL_eval_eq $hRk₁ $hRk₂ rfl)
       (Prod.ext (($hR).mask.expr_eval _ rfl) (Prod.ext (($hR).mask.expr_eval _ rfl)
           (rkOut_snd_snd_eval_eq $hRk₁ $hRk₂ rfl))))
     (sessSubInvs_pair_fsUpd (drOut_fgL_inv $hD rfl $hdrFgL) (rkOut_canon_inv $hRk₂ rfl $hNewCanon)
         (rkOut_sess_inv $hRk₂ rfl $hNewSess))))

set_option linter.all false in
private theorem fgSend2TailC_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels)
    (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote)
    (ρ₁ ρ₂ : Env sendMidCtx)
    (hR : SessEnvRel sim saux
      [true, true, true, true, true, true, true, true, true, true, true, true, true, true,
       true, true, true, true, true, true, true, true, false, true, false]
      22 21 ρ₁ ρ₂)
    (hFgL : ∀ e ∈ sim.2.1, e.2.2.2.2.2.1.length = 32)
    (hCanon : ∀ e ∈ sim.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    let tailC := fgSend2TailC (Δ := sendMidCtx) S F
      (.vz : Var [a1gParams2Ty, sendInpTy] _)
      (.vz : Var [fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [.list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [.prod .nat principalEntryTy, sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [.opt (.prod .nat principalEntryTy), .prod .nat principalEntryTy, sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [.bool, .opt (.prod .nat principalEntryTy), .prod .nat principalEntryTy, sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [.bool, .bool, .bool, .opt (.prod .nat principalEntryTy), .prod .nat principalEntryTy, sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [B 32, .bool, .bool, .bool, .opt (.prod .nat principalEntryTy), .prod .nat principalEntryTy, sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [B 32, B 32, B 32, .bool, .bool, .bool, .opt (.prod .nat principalEntryTy), .prod .nat principalEntryTy, sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var [B 32, B 32, B 32, B 32, .bool, .bool, .bool, .opt (.prod .nat principalEntryTy), .prod .nat principalEntryTy, sessionIdTy, B _root_.SignalPqxdh.authMaxMsgLen, B _root_.SignalPqxdh.authMaxMsgLen, preKeyBundleTy, .list (.prod (B 32) (B 32)), authStateTy, sendQTy, sessAuxLegTy, fgSimTy, a1gParams2Ty, sendInpTy] _)
      (.vz : Var sendMidCtx _)
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) (tailC.eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) (tailC.eval ρ₂)) := by
  intro tailC; unfold tailC fgSend2TailC
  sss_pre hR
  refine sss_bindV_raw
    (patchWithShadowC_vz_eval_mask hR.mask F.K_ro _ _ _
      (by dsimp only [fsL, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl, scrubSim_snd_fst])
      (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl)) fun dr hdr => ?_
  obtain ⟨hdrRk32, hdrFgL⟩ := patchWithShadowC_supp_rk32 F.K_ro _ _ _ _ _
    (by dsimp only [fsL, Expr.eval]; rw [hR.sim₂.eval_v _ rfl]; exact hFgL) hdr
  have hR := hR.push dr; have hDr₂ := hR.top₂
  refine sss_bindV_raw (hR.mask.comp_eval _ rfl) fun ephPk _ => ?_
  have hR := hR.push ephPk; have hDr₂ := hDr₂.succ ephPk
  refine sss_bindV_raw (hR.mask.comp_eval _ rfl) fun dhR hdhR => ?_
  rw [queryPrimC_gdh_elim, support_pure, Set.mem_singleton_iff] at hdhR
  have hdhR32 : dhR.length = 32 := by rw [hdhR]; exact hP.x25519_len _ _
  have hR := hR.push dhR; have hDr₂ := hDr₂.succ dhR; have hDhR₂ := hR.top₂
  refine sss_bindV_raw (hR.mask.comp_eval _ rfl) fun posR hposR => ?_
  rw [mkSecretPosC_primElimL_eval, support_pure, Set.mem_singleton_iff] at hposR
  have hposR32 : posIs32 posR = true := by
    rw [hposR]; dsimp only [posIs32]; rw [hDhR₂.eval_v _ rfl]; exact decide_eq_true hdhR32
  have hR := hR.push posR; have hDr₂ := hDr₂.succ posR; have hPosR₂ := hR.top₂
  refine sss_rootPatch F.K_ro (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl)
    (by dsimp only [fsRootL, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl, scrubSim_snd_snd_fst])
    (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl)
    (by dsimp only [Expr.eval]; rw [hDr₂.eval_v _ rfl]; exact hdrRk32) (by rw [hPosR₂.eval_v _ rfl]; exact hposR32)
    (by dsimp only [fsRootL, Expr.eval]; rw [hR.sim₂.eval_v _ rfl]; exact hCanon)
    (by dsimp only [saRootSess, Expr.eval]; rw [hR.saux₂.eval_v _ rfl]; exact hSess) fun rkOut hNewCanon hNewSess => ?_
  have hR := hR.push_diff (σ := rkOutTy) (rkOut.1, (rkOut.2.1.map scrubRootEntry, rkOut.2.2)) rkOut
  have hDr₂ := hDr₂.succ rkOut; have hRk₁ := hR.top₁; have hRk₂ := hR.top₂
  sss_post hR hDr₂ hRk₁ hRk₂
  refine sss_caseOptV (hR.mask.expr_eval _ rfl) (by sss_post_abort hR hDr₂ hRk₁ hRk₂ hdrFgL hNewCanon hNewSess) fun sp => ?_
  have hR := hR.push sp; have hDr₂ := hDr₂.succ sp; have hRk₁ := hRk₁.succ sp; have hRk₂ := hRk₂.succ sp
  sss_post hR hDr₂ hRk₁ hRk₂
  rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure]
  refine scrubAndSupp_pure _ scrubSessOut SessSubInvs
    (scrubSessOut_ret_eq
      (eCaseOpt_eval_congr (hR.mask.expr_eval _ rfl)
        (aSendUnfresh_eval_congr (hR.mask.expr_eval _ rfl)
          (congrArg Prod.fst (rkOut_fst_eval_eq hRk₁ hRk₂ rfl)) (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl))
        (fun u => (hR.push u).mask.expr_eval _ rfl))
      ((hR.sim₁.eval_v _ rfl).trans (congrArg scrubSim (hR.sim₂.eval_v _ rfl)).symm)
      (stUpd_send_eval_congr (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl))
      (hR.mask.expr_eval _ rfl) (rkOut_rootL_eval_eq hRk₁ hRk₂ rfl)
      (Prod.ext (hR.mask.expr_eval _ rfl) (Prod.ext (hR.mask.expr_eval _ rfl) (rkOut_snd_snd_eval_eq hRk₁ hRk₂ rfl))))
    (sessSubInvs_pair_fsUpd (drOut_fgL_inv hDr₂ rfl hdrFgL) (rkOut_canon_inv hRk₂ rfl hNewCanon)
        (rkOut_sess_inv hRk₂ rfl hNewSess))

set_option linter.all false in
private theorem fgSend2ShadowC_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote)
    (saux : sessAuxLegTy.denote) (x : sendQTy.denote)
    (hFgL : ∀ e ∈ sim.2.1, e.2.2.2.2.2.1.length = 32)
    (hCanon : ∀ e ∈ sim.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((fgSend2ShadowC S F opk).eval (Env.cons (t := sendInpTy) (pa,
          (scrubSim sim, (saux, x))) .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) ((fgSend2ShadowC S F opk).eval (Env.cons (t := sendInpTy) (pa, (sim,
          (saux, x))) .nil))) := by
  have hInp₁ : EnvValAt (τ := sendInpTy) (pa, (scrubSim sim, (saux, x))) 0 (Env.cons (t := sendInpTy) (pa,
      (scrubSim sim, (saux, x))) .nil) := .zero .nil
  have hInp₂ : EnvValAt (τ := sendInpTy) (pa, (sim, (saux, x))) 0 (Env.cons (t := sendInpTy) (pa, (sim, (saux,
      x))) .nil) := .zero .nil
  unfold fgSend2ShadowC
  rw [letV_eval_eq _ pa (by dsimp only [Expr.eval]; rw [hInp₁.eval_v _ rfl]),
      letV_eval_eq _ pa (by dsimp only [Expr.eval]; rw [hInp₂.eval_v _ rfl]),
      letV_eval_eq _ (scrubSim sim) (by dsimp only [Expr.eval]; rw [(hInp₁.succ pa).eval_v _ rfl]),
      letV_eval_eq _ sim (by dsimp only [Expr.eval]; rw [(hInp₂.succ pa).eval_v _ rfl]),
      letV_eval_eq _ saux (by dsimp only [Expr.eval]; rw [((hInp₁.succ pa).succ _).eval_v _ rfl]),
      letV_eval_eq _ saux (by dsimp only [Expr.eval]; rw [((hInp₂.succ pa).succ _).eval_v _ rfl]),
      letV_eval_eq _ x (by dsimp only [Expr.eval]; rw [(((hInp₁.succ pa).succ _).succ saux).eval_v _ rfl]),
      letV_eval_eq _ x (by dsimp only [Expr.eval]; rw [(((hInp₂.succ pa).succ _).succ saux).eval_v _ rfl])]
  have hR : SessEnvRel sim saux [true, true, false, true, false] 2 1
      (.cons x (.cons saux (.cons (scrubSim sim) (.cons pa (Env.cons (t := sendInpTy) (pa, (scrubSim sim, (saux, x))) .nil)))))
      (.cons x (.cons saux (.cons sim (.cons pa (Env.cons (t := sendInpTy) (pa, (sim, (saux, x))) .nil))))) :=
    { mask := ((((EnvMaskEq.nil.cons_false (σ := sendInpTy) _ _).cons_true (σ := a1gParams2Ty) pa).cons_false (σ := fgSimTy) _ _).cons_true (σ := sessAuxLegTy) saux).cons_true (σ := sendQTy) x
      sim₁ := ((EnvValAt.zero _).succ saux).succ x, sim₂ := ((EnvValAt.zero _).succ saux).succ x
      saux₁ := (EnvValAt.zero _).succ x, saux₂ := (EnvValAt.zero _).succ x }
  refine sss_iteC (by cases opk <;> exact hR.mask.expr_eval _ rfl) (fun _ => hR.abort hFgL hCanon hSess rfl rfl) fun _ => ?_
  refine sss_letV (by dsimp only [fsBase, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl, scrubSim_fst]) fun stV => ?_
  have hR := hR.push stV
  refine sss_letV (by dsimp only [fsPows, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl]; exact congrArg (fun z => z.2.2.2) (scrubSim_snd_snd_snd sim)) fun powsV => ?_
  have hR := hR.push powsV
  iterate 23 sss_step_opk hR opk hFgL hCanon hSess
  exact fgSend2TailC_scrub_and_pres hP S F sim saux _ _ hR hFgL hCanon hSess

private abbrev recvInpTy : Ty pqSig := .prod fgSimTy (.prod sessAuxLegTy recvQTy)

private def fgRecvTailC (S : Setup) (F : AuthKindFuels) (opk : Bool) {Δ : List (Ty pqSig)}
    {Γsim Γsaux Γst Γmsg Γhdr Γkjo ΓkE ΓbE ΓoKey Γkc Γss : List (Ty pqSig)}
    (sim : Var Γsim fgSimTy) (saux : Var Γsaux sessAuxLegTy)
    (st : Var Γst authStateTy)
    (msg : Var Γmsg preKeyMsgTy)
    (hdr : Var Γhdr handshakeHdrTy)
    (kjo : Var Γkjo (.prod .nat (.prod .nat .nat)))
    (kE : Var ΓkE (.prod .nat principalEntryTy))
    (bE : Var ΓbE (.prod (.prod .nat .nat) spkBundleEntryTy))
    (oKey : Var ΓoKey (.opt (.prod (B 32) (B 32))))
    (kc : Var Γkc (.prod .bool (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32)))))))
    (ss : Var Γss (B 32))
    [Ext Γsim Δ] [Ext Γsaux Δ] [Ext Γst Δ] [Ext Γmsg Δ] [Ext Γhdr Δ] [Ext Γkjo Δ]
    [Ext ΓkE Δ] [Ext ΓbE Δ] [Ext ΓoKey Δ] [Ext Γkc Δ] [Ext Γss Δ] :
    Comp pqxdhOps pqGapDhIface Δ sessOutTy :=
  bindV (twoSideOptC (eCaseOpt (v oKey) .noneE fun o =>
      .someE (q4 (.litBytes 32 []) (.fst (v o)) (hdEkAPk (v hdr)) (.snd (v o))))) fun p4 =>
  letV (.snd (v kE)) fun kE' => letV (.snd (v bE)) fun bE' =>
  bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE'))
      (hdIkAPk (v hdr)) (sbSpkPk (v bE')))) fun p1 =>
  bindV (twoSideC (q4 (.litBytes 32 []) (peSecIKA0 (v kE'))
      (hdEkAPk (v hdr)) (peIkAPk (v kE')))) fun p2 =>
  bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE'))
      (hdEkAPk (v hdr)) (sbSpkPk (v bE')))) fun p3 =>
  letV (.pair (v p1) (.pair (v p2) (.pair (v p3) (.pair (v p4) (v ss))))) fun pk =>
  bindV (patchWithShadowC F.K_ro pk (fsL (v sim)) (saFgSess (v saux)) (saFgCtr (v saux))) fun dkL =>
  bindV (twoSideC (q4 (.litBytes 32 []) (sbSpkSk (v bE')) (pmEphAPk (v msg)) (sbSpkPk (v bE'))))
    fun posR =>
  bindV (rootPatchWithShadowC F.K_ro (.fst (.fst (v dkL))) (v posR)
      (fsRootL (v sim)) (saRootSess (v saux)) (saRootCtr (v saux))) fun rkOut =>
  bindV (.queryPrimC .chainKdfSeed (.snd (.fst (v rkOut)))) fun mkSeed =>
  bindV (.queryPrimC .chainKdfNext (.snd (.fst (v rkOut)))) fun ck11 =>
  bindV (.queryPrimC (.spqrInitRecv 32 _root_.SignalPqxdh.authMaxWireLen)
      (.pair (.snd (.snd (.fst (v dkL)))) (pmPqMsg (v msg))))
    fun sp? =>
  caseOptV (v sp?)
    (.ret (.pair aNone (.pair
      (fsUpd (v sim) (fgL := .fst (.snd (v dkL))) (rootL := .fst (.snd (v rkOut))))
      (.pair (.fst (.snd (.snd (v dkL))))
        (.pair (.snd (.snd (.snd (v dkL)))) (.snd (.snd (v rkOut)))))))) fun sp =>
  bindV (.queryPrimC (.deriveMsgKeys 32) (.pair (v mkSeed) (.snd (v sp)))) fun mk =>
  bindV (.queryPrimC (.aeadDec 8318 _root_.SignalPqxdh.authMaxWireLen _root_.SignalPqxdh.authMaxWireLen)
      (.pair (v mk) (.pair (firstMsgADE (hdIkAPk (v hdr)) (peIkAPk (v kE'))
        (pmEphAPk (v msg)) (pmPqMsg (v msg))) (pmAeadCt (v msg))))) fun pt? =>
  caseOptV (v pt?)
    (.ret (.pair aNone (.pair
      (fsUpd (v sim) (fgL := .fst (.snd (v dkL))) (rootL := .fst (.snd (v rkOut))))
      (.pair (.fst (.snd (.snd (v dkL))))
        (.pair (.snd (.snd (.snd (v dkL)))) (.snd (.snd (v rkOut)))))))) fun pt =>
  bindV (Comp.liftChal (C := gapDhDdhOracle) (findHonestC S F.K_on st (hdIkAPk (v hdr)))) fun snd? =>
  letV (if opk then
      stUpd (v st)
        (opks := eMap F.K_on (stOpks (v st)) fun e =>
          .ite (nat3Eq (.fst (v e)) (v kjo))
            (.pair (.fst (v e)) (oeUpd (.snd (v e)) (consumed := .litBool true))) (v e))
        (usedO := .listCons (v kjo) (stUsedO (v st))) (kyb := .snd (v kc))
    else
      stUpd (v st) (usedN := .listCons (v kjo) (stUsedN (v st))) (kyb := .snd (v kc))) fun st' =>
  .ret (.pair (eCaseOpt (v snd?)
      (aRecvUnfresh (.fst (v dkL)) (.fst (.fst (v rkOut))) (v ck11) (v pt))
      fun _ => aRecvHonest)
    (.pair
      (fsUpd (v sim) (base := v st')
        (fgL := .fst (.snd (v dkL))) (rootL := .fst (.snd (v rkOut))))
      (.pair (.fst (.snd (.snd (v dkL))))
        (.pair (.snd (.snd (.snd (v dkL)))) (.snd (.snd (v rkOut)))))))

private abbrev recvMidCtx : List (Ty pqSig) :=
  [B 32, PTag.kemDecaps.cod, PTag.isCanonical.cod, PTag.isCanonical.cod,
   .prod .bool (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32))))),
   .opt (.prod (B 32) (B 32)), .opt (.opt (.prod (B 32) (B 32))),
   .prod (.prod .nat .nat) spkBundleEntryTy, .prod .nat principalEntryTy,
   .bool, .prod .nat (.prod .nat .nat), handshakeHdrTy, preKeyMsgTy,
   .list (.prod (B 32) (B 32)), authStateTy,
   fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy]

set_option linter.all false in
private theorem fgRecvTailC_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim' : fgSimTy.denote) (saux : sessAuxLegTy.denote)
    (ρ₁ ρ₂ : Env recvMidCtx)
    (hR : SessEnvRel sim' saux
      [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
       false, true, true, false, false]
      15 17 ρ₁ ρ₂)
    (hFgL : ∀ e ∈ sim'.2.1, e.2.2.2.2.2.1.length = 32)
    (hCanon : ∀ e ∈ sim'.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    let tailC := fgRecvTailC (Δ := recvMidCtx) S F opk
      (.vz : Var [fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [preKeyMsgTy, .list (.prod (B 32) (B 32)), authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [handshakeHdrTy, preKeyMsgTy, .list (.prod (B 32) (B 32)), authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [.prod .nat (.prod .nat .nat), handshakeHdrTy, preKeyMsgTy, .list (.prod (B 32) (B 32)), authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [.prod .nat principalEntryTy, .bool, .prod .nat (.prod .nat .nat), handshakeHdrTy, preKeyMsgTy, .list (.prod (B 32) (B 32)), authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [.prod (.prod .nat .nat) spkBundleEntryTy, .prod .nat principalEntryTy, .bool, .prod .nat (.prod .nat .nat), handshakeHdrTy, preKeyMsgTy, .list (.prod (B 32) (B 32)), authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [.opt (.prod (B 32) (B 32)), .opt (.opt (.prod (B 32) (B 32))), .prod (.prod .nat .nat) spkBundleEntryTy, .prod .nat principalEntryTy, .bool, .prod .nat (.prod .nat .nat), handshakeHdrTy, preKeyMsgTy, .list (.prod (B 32) (B 32)), authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var [.prod .bool (.list (.prod .nat (.prod .u32 (.prod .u32 (B 32))))), .opt (.prod (B 32) (B 32)), .opt (.opt (.prod (B 32) (B 32))), .prod (.prod .nat .nat) spkBundleEntryTy, .prod .nat principalEntryTy, .bool, .prod .nat (.prod .nat .nat), handshakeHdrTy, preKeyMsgTy, .list (.prod (B 32) (B 32)), authStateTy, fgSimTy, recvQTy, sessAuxLegTy, fgSimTy, recvInpTy] _)
      (.vz : Var recvMidCtx _)
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) (tailC.eval ρ₁))
      (simulateQ (primElimL gapDhOracleSpec P) (tailC.eval ρ₂)) := by
  intro tailC; unfold tailC fgRecvTailC
  sss_pre hR
  refine sss_bindV_raw
    (patchWithShadowC_vz_eval_mask hR.mask F.K_ro _ _ _
      (by dsimp only [fsL, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl, scrubSim_snd_fst])
      (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl)) fun dkL hdkL => ?_
  obtain ⟨hdrRk32, hdrFgL⟩ := patchWithShadowC_supp_rk32 F.K_ro _ _ _ _ _
    (by dsimp only [fsL, Expr.eval]; rw [hR.sim₂.eval_v _ rfl]; exact hFgL) hdkL
  have hR := hR.push dkL; have hDk₂ := hR.top₂
  refine sss_bindV_raw (hR.mask.comp_eval _ rfl) fun posR hposR => ?_
  have hposR32 := twoSideC_supp_posIs32 hP _ _ hposR
  have hR := hR.push posR; have hDk₂ := hDk₂.succ posR; have hPosR₂ := hR.top₂
  refine sss_rootPatch F.K_ro (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl)
    (by dsimp only [fsRootL, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl, scrubSim_snd_snd_fst])
    (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl)
    (by dsimp only [Expr.eval]; rw [hDk₂.eval_v _ rfl]; exact hdrRk32) (by rw [hPosR₂.eval_v _ rfl]; exact hposR32)
    (by dsimp only [fsRootL, Expr.eval]; rw [hR.sim₂.eval_v _ rfl]; exact hCanon)
    (by dsimp only [saRootSess, Expr.eval]; rw [hR.saux₂.eval_v _ rfl]; exact hSess) fun rkOut hNewCanon hNewSess => ?_
  have hR := hR.push_diff (σ := rkOutTy) (rkOut.1, (rkOut.2.1.map scrubRootEntry, rkOut.2.2)) rkOut
  have hDk₂ := hDk₂.succ rkOut; have hRk₁ := hR.top₁; have hRk₂ := hR.top₂
  sss_post hR hDk₂ hRk₁ hRk₂
  refine sss_caseOptV (hR.mask.expr_eval _ rfl) (by sss_post_abort hR hDk₂ hRk₁ hRk₂ hdrFgL hNewCanon hNewSess) fun sp => ?_
  have hR := hR.push sp; have hDk₂ := hDk₂.succ sp; have hRk₁ := hRk₁.succ sp; have hRk₂ := hRk₂.succ sp
  sss_post hR hDk₂ hRk₁ hRk₂
  refine sss_caseOptV (hR.mask.expr_eval _ rfl) (by sss_post_abort hR hDk₂ hRk₁ hRk₂ hdrFgL hNewCanon hNewSess) fun pt => ?_
  have hR := hR.push pt; have hDk₂ := hDk₂.succ pt; have hRk₁ := hRk₁.succ pt; have hRk₂ := hRk₂.succ pt
  sss_post hR hDk₂ hRk₁ hRk₂
  refine sss_letV (by cases opk <;> exact hR.mask.expr_eval _ rfl) fun st1 => ?_
  have hR := hR.push st1; have hDk₂ := hDk₂.succ st1; have hRk₁ := hRk₁.succ st1; have hRk₂ := hRk₂.succ st1
  rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure]
  refine scrubAndSupp_pure _ scrubSessOut SessSubInvs
    (scrubSessOut_ret_eq
      (eCaseOpt_eval_congr (hR.mask.expr_eval _ rfl)
        (aRecvUnfresh_eval_congr (hR.mask.expr_eval _ rfl)
          (congrArg Prod.fst (rkOut_fst_eval_eq hRk₁ hRk₂ rfl)) (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl))
        (fun u => (hR.push u).mask.expr_eval _ rfl))
      ((hR.sim₁.eval_v _ rfl).trans (congrArg scrubSim (hR.sim₂.eval_v _ rfl)).symm)
      (hR.mask.expr_eval _ rfl) (hR.mask.expr_eval _ rfl) (rkOut_rootL_eval_eq hRk₁ hRk₂ rfl)
      (Prod.ext (hR.mask.expr_eval _ rfl) (Prod.ext (hR.mask.expr_eval _ rfl) (rkOut_snd_snd_eval_eq hRk₁ hRk₂ rfl))))
    (sessSubInvs_pair_fsUpd (drOut_fgL_inv hDk₂ rfl hdrFgL) (rkOut_canon_inv hRk₂ rfl hNewCanon)
        (rkOut_sess_inv hRk₂ rfl hNewSess))

set_option linter.all false in
private theorem fgRecvShadowB_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (sim : fgSimTy.denote) (saux : sessAuxLegTy.denote) (x : recvQTy.denote)
    (hFgL : ∀ e ∈ sim.2.1, e.2.2.2.2.2.1.length = 32)
    (hCanon : ∀ e ∈ sim.2.2.1, ∀ z c, e.2.1 = Sum.inl (z, c) → c = true → z.length = 32)
    (hSess : ∀ se ∈ saux.2.2.1, se.2.1.length = 32 ∧ posIs32 se.2.2.1 = true) :
    ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) ((fgRecvShadowB S F opk).eval (Env.cons (t := recvInpTy) (scrubSim sim,
          (saux, x)) .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) ((fgRecvShadowB S F opk).eval (Env.cons (t := recvInpTy) (sim, (saux,
          x)) .nil))) := by
  let newResp := ((x.1, x.2.1), ((x.2.2.2.1.1, x.2.2.2.1.2.1)))
  let sim' : fgSimTy.denote :=
    (sim.1, (sim.2.1, (sim.2.2.1, (sim.2.2.2.1, (sim.2.2.2.2.1, (newResp :: sim.2.2.2.2.2.1, sim.2.2.2.2.2.2))))))
  have hInp₁ : EnvValAt (τ := recvInpTy) (scrubSim sim, (saux, x)) 0 (Env.cons (t := recvInpTy) (scrubSim sim, (saux,
      x)) .nil) := .zero .nil
  have hInp₂ : EnvValAt (τ := recvInpTy) (sim, (saux, x)) 0 (Env.cons (t := recvInpTy) (sim, (saux, x)) .nil) :=
    .zero .nil
  unfold fgRecvShadowB
  rw [letV_eval_eq _ (scrubSim sim) (by dsimp only [Expr.eval]; rw [hInp₁.eval_v _ rfl]),
      letV_eval_eq _ sim (by dsimp only [Expr.eval]; rw [hInp₂.eval_v _ rfl]),
      letV_eval_eq _ saux (by dsimp only [Expr.eval]; rw [(hInp₁.succ _).eval_v _ rfl]),
      letV_eval_eq _ saux (by dsimp only [Expr.eval]; rw [(hInp₂.succ _).eval_v _ rfl]),
      letV_eval_eq _ x (by dsimp only [Expr.eval]; rw [((hInp₁.succ _).succ saux).eval_v _ rfl]),
      letV_eval_eq _ x (by dsimp only [Expr.eval]; rw [((hInp₂.succ _).succ saux).eval_v _ rfl])]
  have hR0 : SessEnvRel sim saux [true, true, false, false] 2 1
      (.cons x (.cons saux (.cons (scrubSim sim) (Env.cons (t := recvInpTy) (scrubSim sim, (saux, x)) .nil))))
      (.cons x (.cons saux (.cons sim (Env.cons (t := recvInpTy) (sim, (saux, x)) .nil)))) :=
    { mask := (((EnvMaskEq.nil.cons_false (σ := recvInpTy) _ _).cons_false (σ := fgSimTy) _ _).cons_true (σ := sessAuxLegTy) saux).cons_true (σ := recvQTy) x
      sim₁ := ((EnvValAt.zero _).succ saux).succ x, sim₂ := ((EnvValAt.zero _).succ saux).succ x
      saux₁ := (EnvValAt.zero _).succ x, saux₂ := (EnvValAt.zero _).succ x }
  refine sss_iteC (hR0.mask.expr_eval _ rfl) (fun _ => hR0.abort hFgL hCanon hSess rfl rfl) fun _ => ?_
  have hX₁ := hR0.top₁; have hX₂ := hR0.top₂
  rw [letV_eval_eq _ (scrubSim sim') (by dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, hdIkAPk, hdEkAPk, pmHdr, Expr.eval, sim', newResp]; rw [hR0.sim₁.eval_v _ rfl, hX₁.eval_v _ rfl, scrubSim_mk, scrubSim_mk]),
      letV_eval_eq _ sim' (by dsimp only [fsUpd, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, hdIkAPk, hdEkAPk, pmHdr, Expr.eval, sim', newResp]; rw [hR0.sim₂.eval_v _ rfl, hX₂.eval_v _ rfl])]
  have hR : SessEnvRel sim' saux (false :: [true, true, false, false]) 0 2
      (.cons (scrubSim sim') (.cons x (.cons saux (.cons (scrubSim sim) (Env.cons (t := recvInpTy) (scrubSim sim, (saux, x)) .nil)))))
      (.cons sim' (.cons x (.cons saux (.cons sim (Env.cons (t := recvInpTy) (sim, (saux, x)) .nil))))) :=
    { mask := hR0.mask.cons_false (σ := fgSimTy) (scrubSim sim') sim'
      sim₁ := .zero _, sim₂ := .zero _, saux₁ := hR0.saux₁.succ (scrubSim sim'), saux₂ := hR0.saux₂.succ sim' }
  unfold fgRecvShadowC
  refine sss_letV (by dsimp only [fsBase, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl, scrubSim_fst]) fun stV => ?_
  have hR := hR.push stV
  refine sss_letV (by dsimp only [fsPows, Expr.eval]; rw [hR.sim₁.eval_v _ rfl, hR.sim₂.eval_v _ rfl]; exact congrArg (fun z => z.2.2.2) (scrubSim_snd_snd_snd sim')) fun powsV => ?_
  have hR := hR.push powsV
  iterate 17 sss_step_opk hR opk hFgL hCanon hSess
  exact fgRecvTailC_scrub_and_pres hP S F opk sim' saux _ _ hR hFgL hCanon hSess

private theorem embedVal_sessOut (r : (Ty.prod authRespTy (.prod fgSimTy sessAuxLegTy)).denote) :
    embedVal (.prod authRespTy (.prod fgSimTy sessAuxLegTy)) r =
      (embedVal authRespTy r.1, (embedVal fgSimTy r.2.1, embedVal sessAuxLegTy r.2.2)) := rfl

set_option linter.constructorNameAsVariable false in
private theorem auxPutSessSliceE_eval {Γ : List (Ty pqAtomicSig)}
    (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (sauxE : Expr pqAtomicOps Γ (embedTy sessAuxLegTy)) (ρ : Env Γ) :
    (auxPutSessSliceE auxE sauxE).eval ρ =
      let a := auxE.eval ρ
      let sl := sauxE.eval ρ
      (sl.1, (sl.2.1, (a.2.2.1, (sl.2.2.1, (sl.2.2.2, (a.2.2.2.2.2.1, a.2.2.2.2.2.2)))))) := by
  dsimp only [auxPutSessSliceE, fgAuxMkE, auxFgRoAvlE,
    AuthGapDhK.auxFgRootRoAvlE, auxRawAvlE, Expr.eval, Expr.v0]
  simp only [ckx_get_zero]

attribute [local irreducible] fgSend2ShadowC fgSend2ShadowCH fgRecvShadowB

set_option linter.constructorNameAsVariable false in
private theorem coreArm_sessSlice_scrub_and_pres {P : Primitives} {Γ : List (Ty pqAtomicSig)}
    {a : Ty pqSig}
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (cH c : Comp pqxdhOps pqGapDhIface [a] sessOutTy)
    (argE : Expr pqAtomicOps (.prod .nat fgAuthShadowAuxTy :: Γ) (embedTy a))
    (ρ₁ ρ₂ : Env Γ) (a₁ a₂ : a.denote)
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂) (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hInp₁ : projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁)) = a₁)
    (hInp₂ : projVal a (argE.eval (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂)) = a₂)
    (hDrop : AuthCoinDropRel
      (simulateQ (primElimL gapDhOracleSpec P) (cH.eval (.cons a₁ .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₁ .nil))))
    (hSS : ScrubAndSupp scrubSessOut SessSubInvs
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₁ .nil)))
      (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₂ .nil))))
    (hBasePres : ∀ rL ∈ support (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₂ .nil))),
      AuthSimBaseInv P rL.2.1) :
    let wrap (body : Comp pqxdhOps pqGapDhIface [a] sessOutTy) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy :=
      .bind (.ret (.pair sigBE auxE))
        (.bind (liftGdh1 body argE)
          (.ret (.pair (.fst .v0) (.pair (.pair (.fst (.snd .v0)) (.fst .v1)) (auxPutSessSliceE (.snd .v1) (.snd
              (.snd .v0)))))))
    AuthCoinDropRel (simulateQ (primElimL AuthSpecC P) ((wrap cH).eval ρ₁))
      (scrubCoreOut <$> simulateQ (primElimL AuthSpecC P) ((wrap c).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P) ((wrap c).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
        comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind]
    have hD := rel_sim_liftGdh1C (c₁ := cH) (c₂ := c) argE (.cons
        ((sigBE.pair auxE).eval ρ₁) ρ₁) (by rw [hInp₁]; exact hDrop)
    refine .trans _ _ _ (hD.bind_left _) (.of_eq ?_)
    simp only [comp_ret_eval, simulateQ_pure]
    change (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c argE).eval (.cons
        ((sigBE.pair auxE).eval ρ₁) ρ₁)) >>= fun x => pure _) =
      scrubCoreOut <$> (simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c argE).eval (.cons
          ((sigBE.pair auxE).eval ρ₂) ρ₂)) >>= fun x => pure _)
    have hL₁ : simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c argE).eval (.cons ((sigBE.pair auxE).eval ρ₁) ρ₁)) =
        (fun x => embedVal sessOutTy (scrubSessOut x)) <$>
          (liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₂ .nil))) : OracleComp
              (PrimBaseSpec + sigAndDdhSpec) _) := by
      rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim, hInp₁, hSS.1, liftGdhToSign_map, Functor.map_map]
    have hL₂ : simulateQ (primElimL sigAndDdhSpec P) ((liftGdh1 c argE).eval (.cons ((sigBE.pair auxE).eval ρ₂) ρ₂)) =
        embedVal sessOutTy <$>
          (liftGdhToSign (simulateQ (primElimL gapDhOracleSpec P) (c.eval (.cons a₂ .nil))) : OracleComp
              (PrimBaseSpec + sigAndDdhSpec) _) := by
      rw [liftGdh1_eval, simulateQ_map, liftGdhToSign_elim, hInp₂]
    rw [hL₁, hL₂]; simp only [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_eq rfl fun rL => ?_
    simp only [Function.comp_def, pure_bind]
    dsimp only [Expr.eval, Expr.v0, Expr.v1, scrubCoreOut, scrubSessOut]
    rw [auxPutSessSliceE_eval, auxPutSessSliceE_eval]
    dsimp only [Expr.eval, Expr.v0, Expr.v1]
    simp only [ckx_get_succ, ckx_get_zero, embedVal_sessOut, scrubSimAtom_embedVal, hSigB, hAuxEq]
  · intro r hr; dsimp only at hr
    rw [comp_bind_eval, comp_ret_eval, pure_bind, comp_bind_eval, simulateQ_bind, mem_support_bind_iff] at hr
    obtain ⟨w, hw, hr⟩ := hr
    rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hr
    dsimp only [Expr.eval, Expr.v0, Expr.v1] at hr
    rw [auxPutSessSliceE_eval] at hr
    dsimp only [Expr.eval, Expr.v0, Expr.v1] at hr; simp only [ckx_get_succ, ckx_get_zero] at hr; subst hr
    obtain ⟨rL, hrL, hwEq⟩ := mem_sim_liftGdh1C hw; rw [← hwEq]; clear hw hwEq w; rw [hInp₂] at hrL
    obtain ⟨hFg', hCanon', hSess'⟩ := hSS.2 rL hrL
    refine ⟨?_, ?_⟩
    · change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy rL.2.1))
      rw [projVal_embedVal]
      exact ⟨hBasePres rL hrL, hFg', hCanon'⟩
    · change ∀ se ∈ projVal (.list seqRootEntryTy) (embedVal (.list seqRootEntryTy) rL.2.2.2.2.1), _
      rw [projVal_embedVal]
      exact hSess'

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_sendH_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ authSendQAtomicTy) (ρ₁ ρ₂ : Env Γ)
    (hPaEq : paE.eval ρ₁ = paE.eval ρ₂)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_sendH S F opk paE simE sigBE auxE xE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_send S F opk paE simE sigBE auxE xE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_send S F opk paE simE sigBE auxE xE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  let saux := projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₂, auxE.eval ρ₂) ρ₂))
  exact coreArm_sessSlice_scrub_and_pres sigBE auxE (fgSend2ShadowCH S F opk) (fgSend2ShadowC S F opk) _ ρ₁ ρ₂
    (projVal a1gParams2Ty (paE.eval ρ₂), (scrubSim (projVal fgSimTy (simE.eval ρ₂)), (saux, projVal sendQTy
        (xE.eval ρ₂))))
    (projVal a1gParams2Ty (paE.eval ρ₂), (projVal fgSimTy (simE.eval ρ₂), (saux, projVal sendQTy (xE.eval ρ₂))))
    hSigB hAuxEq
    (by dsimp only [Expr.eval, auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.v0, Env.get]
        rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]
        change (projVal a1gParams2Ty (paE.eval ρ₁), (projVal fgSimTy (simE.eval ρ₁),
          (projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₁, auxE.eval ρ₁) ρ₁)),
              projVal sendQTy (xE.eval ρ₁)))) = _
        rw [hPaEq, hSimScrub, projVal_scrubSimAtom, hXEq]
        simp only [saux, auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.eval, Expr.v0,
            Env.get, hAuxEq])
    (by dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval, exprRename_succ_eval]; rfl)
    (fgSend2Shadow_coinDrop hP S F opk _ (authSimBaseInv_scrubSim hSimInv.1))
    (fgSend2ShadowC_scrub_and_pres hP S F opk _ _ _ _ hSimInv.2.1 hSimInv.2.2 hAuxInv)
    (fun rL hrL => sendShadow_pres P S F opk _ hSimInv.1 rL (mem_support_simulateQ _ _ hrL))

set_option linter.constructorNameAsVariable false in
private theorem fgCoreArm_recv_scrub_and_pres {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (S : Setup) (F : AuthKindFuels) (opk : Bool)
    {Γ : List (Ty pqAtomicSig)}
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy))
    (sigBE : Expr pqAtomicOps Γ .nat) (auxE : Expr pqAtomicOps Γ fgAuthShadowAuxTy)
    (xE : Expr pqAtomicOps Γ _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK.authRecvQAtomicTy)
    (ρ₁ ρ₂ : Env Γ)
    (hSimScrub : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂))
    (hSigB : sigBE.eval ρ₁ = sigBE.eval ρ₂)
    (hAuxEq : auxE.eval ρ₁ = auxE.eval ρ₂)
    (hXEq : xE.eval ρ₁ = xE.eval ρ₂)
    (hSimInv : AuthSimFullInv P (projVal fgSimTy (simE.eval ρ₂)))
    (hAuxInv : AuxRootSess32Inv (auxE.eval ρ₂)) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((fgCoreArm_recv S F opk simE sigBE auxE xE).eval ρ₁))
      (scrubCoreOut <$>
        simulateQ (primElimL AuthSpecC P) ((fgCoreArm_recv S F opk simE sigBE auxE xE).eval ρ₂)) ∧
    ∀ r ∈ support (simulateQ (primElimL AuthSpecC P)
        ((fgCoreArm_recv S F opk simE sigBE auxE xE).eval ρ₂)),
      AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2 := by
  let saux := projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₂, auxE.eval ρ₂) ρ₂))
  exact coreArm_sessSlice_scrub_and_pres sigBE auxE (fgRecvShadowB S F opk) (fgRecvShadowB S F opk) _ ρ₁ ρ₂
    (scrubSim (projVal fgSimTy (simE.eval ρ₂)), (saux, projVal recvQTy (xE.eval ρ₂)))
    (projVal fgSimTy (simE.eval ρ₂), (saux, projVal recvQTy (xE.eval ρ₂)))
    hSigB hAuxEq
    (by dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval]
        change (projVal fgSimTy (simE.eval ρ₁),
          (projVal sessAuxLegTy ((auxSessSliceE (.snd Expr.v0)).eval (.cons (sigBE.eval ρ₁, auxE.eval ρ₁) ρ₁)),
              projVal recvQTy (xE.eval ρ₁))) = _
        rw [hSimScrub, projVal_scrubSimAtom, hXEq]
        simp only [saux, auxSessSliceE, auxFgSessE, auxFgCtrE, auxFgRootSessE, auxFgRootCtrE, Expr.eval, Expr.v0,
            Env.get, hAuxEq])
    (by dsimp only [Expr.eval]; rw [exprRename_succ_eval, exprRename_succ_eval]; rfl)
    (.refl _)
    (fgRecvShadowB_scrub_and_pres hP S F opk _ _ _ hSimInv.2.1 hSimInv.2.2 hAuxInv)
    (fun rL hrL => recvShadow_pres P S F opk _ hSimInv.1 rL (mem_support_simulateQ _ _ hrL))

/-! ## 6. Arm wrappers and handle-level `AuthCoinDropRel` + invariant preservation -/

theorem a1gHaltGuard2E_scrub_eq (K_on : ℕ) {Γ : List (Ty pqAtomicSig)}
    (paE : Expr pqAtomicOps Γ (embedTy a1gParams2Ty))
    (simE : Expr pqAtomicOps Γ (embedTy fgSimTy)) (ρ₁ ρ₂ : Env Γ)
    (hPa : paE.eval ρ₁ = paE.eval ρ₂)
    (hSim : simE.eval ρ₁ = scrubSimAtom (simE.eval ρ₂)) :
    (a1gHaltGuard2E K_on paE simE).eval ρ₁ = (a1gHaltGuard2E K_on paE simE).eval ρ₂ := by
  rw [a1gHaltGuard2E, liftExpr2_eval, liftExpr2_eval, hPa, hSim, projVal_scrubSimAtom]
  exact congrArg (embedVal .bool) (by ceAuto)

private theorem a1sPutSimSigBE_eval {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy))
    (simSigBE : Expr pqAtomicOps Γ (.prod (embedTy fgSimTy) .nat)) (ρ : Env Γ) :
    (a1sPutSimSigBE sLegE simSigBE).eval ρ =
      ((((sLegE.eval ρ).1.1.1, (simSigBE.eval ρ).1), (simSigBE.eval ρ).2), (sLegE.eval ρ).2) := by
  rw [a1sPutSimSigBE, liftExpr2_eval]
  have h1 := embedVal_projVal _ (sLegE.eval ρ).1.1.1
  have h2 := embedVal_projVal fgSimTy (simSigBE.eval ρ).1
  have h3 := embedVal_projVal (B 32) (sLegE.eval ρ).2.2.1
  have h4 := embedVal_projVal _ (sLegE.eval ρ).2.2.2
  change ((((embedVal _ (projVal _ (sLegE.eval ρ).1.1.1),
      embedVal fgSimTy (projVal fgSimTy (simSigBE.eval ρ).1)), (simSigBE.eval ρ).2),
    ((sLegE.eval ρ).2.1,
      (embedVal (B 32) (projVal (B 32) (sLegE.eval ρ).2.2.1),
       embedVal _ (projVal _ (sLegE.eval ρ).2.2.2))))) = _
  rw [h1, h2, h3, h4]

private theorem a1gWrapCoreArm_step (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1g2ShadowStTy)
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ₁ ρ₂ : Env Γ)
    (hStScrub : stE.eval ρ₁ = scrubA1gSt (stE.eval ρ₂))
    (hInv : A1gFullShadowInv P (stE.eval ρ₂))
    (hCore :
      AuthCoinDropRel
        (simulateQ (primElimL AuthSpecC P) (coreH.eval ρ₁))
        (scrubCoreOut <$> simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)) ∧
      ∀ r ∈ support (simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)),
        AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((a1gWrapCoreArm F stE coreH).eval ρ₁))
      (Prod.map id scrubA1gSt <$>
        simulateQ (primElimL AuthSpecC P) ((a1gWrapCoreArm F stE core).eval ρ₂)) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P) ((a1gWrapCoreArm F stE core).eval ρ₂)),
      A1gFullShadowInv P p.2 := by
  unfold a1gWrapCoreArm
  rw [comp_ite_eval, comp_ite_eval]
  have hGuard := a1gHaltGuard2E_scrub_eq F.K_on
    (.fst (.fst (.fst stE))) (.snd (.fst (.fst stE))) ρ₁ ρ₂
    (by dsimp only [Expr.eval]; rw [hStScrub]; rfl)
    (by dsimp only [Expr.eval]; rw [hStScrub]; rfl)
  rw [hGuard]
  split_ifs
  · refine ⟨.of_eq ?_, fun p hp => ?_⟩
    · rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, aNoneAtomicE, fScrubPair, Prod.map, id_eq]; rw [hStScrub]
    · rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hInv
  · rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
        comp_bind_eval, comp_bind_eval, compRename_succ_eval, compRename_succ_eval,
        simulateQ_bind, simulateQ_bind]
    refine ⟨.trans _ _ _ (hCore.1.bind_left _) (.of_eq ?_), fun p hp => ?_⟩
    · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, comp_ret_eval, simulateQ_pure,
        Function.comp_def]
      refine bind_congr_eq rfl fun r => ?_
      simp only [Expr.eval, Expr.v0, Expr.v1,
        Env.get, scrubCoreOut, scrubA1gSt, Prod.map]
      rw [hStScrub]; rfl
    · rw [mem_support_bind_iff] at hp
      obtain ⟨r, hr, hp⟩ := hp
      rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      simp only [Expr.eval, Expr.v0, Expr.v1,
        Env.get] at hp
      subst hp
      obtain ⟨hSim', hAux'⟩ := hCore.2 r hr
      exact ⟨hInv.1, hSim', hAux'⟩

private theorem a1sCaseAPa2AtomicE_inv (P : Primitives) {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ : Env Γ)
    (htpk : ∃ sk, (sLegE.eval ρ).2.2.1 = P.x25519Base sk) :
    AuthParamsBaseInv P (projVal a1gParams2Ty ((a1sCaseAPa2AtomicE sLegE).eval ρ)) := by
  rw [a1sCaseAPa2AtomicE, liftExpr1_eval, projVal_embedVal]
  exact ⟨htpk, htpk⟩

private theorem a1sCaseAPa2AtomicE_scrub_eq {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ₁ ρ₂ : Env Γ)
    (h : sLegE.eval ρ₁ = ((((sLegE.eval ρ₂).1.1.1, scrubSimAtom (sLegE.eval ρ₂).1.1.2),
      (sLegE.eval ρ₂).1.2), (sLegE.eval ρ₂).2)) :
    (a1sCaseAPa2AtomicE sLegE).eval ρ₁ = (a1sCaseAPa2AtomicE sLegE).eval ρ₂ := by
  rw [a1sCaseAPa2AtomicE, liftExpr1_eval, liftExpr1_eval, h]
  let s2 := sLegE.eval ρ₂
  change embedVal _ ((a1sCaseAPa2 (a1sTpk (.var .vz)) (a1sTp (.var .vz))).eval
      (.cons (projVal a1sStTy ((((s2.1.1.1, scrubSimAtom s2.1.1.2), s2.1.2), s2.2))) .nil)) =
    embedVal _ ((a1sCaseAPa2 (a1sTpk (.var .vz)) (a1sTp (.var .vz))).eval
      (.cons (projVal a1sStTy s2) .nil))
  have hTpk : (a1sTpk (.var .vz)).eval
      (.cons (projVal a1sStTy ((((s2.1.1.1, scrubSimAtom s2.1.1.2), s2.1.2), s2.2))) .nil) =
    (a1sTpk (.var .vz)).eval (.cons (projVal a1sStTy s2) .nil) := rfl
  have hTp : (a1sTp (.var .vz)).eval
      (.cons (projVal a1sStTy ((((s2.1.1.1, scrubSimAtom s2.1.1.2), s2.1.2), s2.2))) .nil) =
    (a1sTp (.var .vz)).eval (.cons (projVal a1sStTy s2) .nil) := rfl
  exact congrArg (embedVal _) (by
    have hEq : ∀ {Γ' : List (Ty pqSig)} (e1 e2 : Expr pqxdhOps Γ' (B 32))
        (e3 e4 : Expr pqxdhOps Γ' .nat) (ρa ρb : Env Γ'),
        e1.eval ρa = e2.eval ρb → e3.eval ρa = e4.eval ρb →
        (a1sCaseAPa2 e1 e3).eval ρa = (a1sCaseAPa2 e2 e4).eval ρb := by
      intro Γ' e1 e2 e3 e4 ρa ρb h1 h2
      dsimp only [a1sCaseAPa2, Expr.eval]; rw [h1, h2]
    exact hEq _ _ _ _ _ _ hTpk hTp)

private theorem a1sIsFrozenE_scrub_eq {Γ : List (Ty pqAtomicSig)}
    (sLegE : Expr pqAtomicOps Γ (embedTy a1sStTy)) (ρ₁ ρ₂ : Env Γ)
    (h : sLegE.eval ρ₁ = ((((sLegE.eval ρ₂).1.1.1, scrubSimAtom (sLegE.eval ρ₂).1.1.2),
      (sLegE.eval ρ₂).1.2), (sLegE.eval ρ₂).2)) :
    (a1sIsFrozenE sLegE).eval ρ₁ = (a1sIsFrozenE sLegE).eval ρ₂ := by
  rw [a1sIsFrozenE, liftExpr1_eval, liftExpr1_eval, h]
  rfl

private theorem a1sDelegateCoreArm_step (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ₁ ρ₂ : Env Γ)
    (hStScrub : stE.eval ρ₁ = scrubA1sSt (stE.eval ρ₂))
    (hInv : A1sFullShadowInv P (stE.eval ρ₂))
    (hCore :
      AuthCoinDropRel
        (simulateQ (primElimL AuthSpecC P) (coreH.eval ρ₁))
        (scrubCoreOut <$> simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)) ∧
      ∀ r ∈ support (simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)),
        AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((a1sDelegateCoreArm F stE coreH).eval ρ₁))
      (Prod.map id scrubA1sSt <$>
        simulateQ (primElimL AuthSpecC P) ((a1sDelegateCoreArm F stE core).eval ρ₂)) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P) ((a1sDelegateCoreArm F stE core).eval ρ₂)),
      A1sFullShadowInv P p.2 := by
  unfold a1sDelegateCoreArm
  rw [comp_ite_eval, comp_ite_eval]
  have hPaEq := a1sCaseAPa2AtomicE_scrub_eq (.fst stE) ρ₁ ρ₂
    (by dsimp only [Expr.eval]; rw [hStScrub]; rfl)
  have hGuard := a1gHaltGuard2E_scrub_eq F.K_on
    (a1sCaseAPa2AtomicE (.fst stE)) (a1sSimAtomicE (.fst stE)) ρ₁ ρ₂
    hPaEq (by dsimp only [a1sSimAtomicE, Expr.eval]; rw [hStScrub]; rfl)
  rw [hGuard]
  split_ifs
  · refine ⟨.of_eq ?_, fun p hp => ?_⟩
    · rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, aNoneAtomicE, fScrubPair, Prod.map, id_eq]; rw [hStScrub]
    · rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hInv
  · rw [comp_bind_eval, comp_bind_eval, comp_ret_eval, comp_ret_eval, pure_bind, pure_bind,
        comp_bind_eval, comp_bind_eval, compRename_succ_eval, compRename_succ_eval,
        simulateQ_bind, simulateQ_bind]
    refine ⟨.trans _ _ _ (hCore.1.bind_left _) (.of_eq ?_), fun p hp => ?_⟩
    · simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, comp_ret_eval, simulateQ_pure,
        Function.comp_def]
      refine bind_congr_eq rfl fun r => ?_
      dsimp only [Expr.eval, fScrubPair, Prod.map, id_eq]
      rw [a1sPutSimSigBE_eval, a1sPutSimSigBE_eval]
      simp only [Expr.eval, Expr.v0, Expr.v1,
        Env.get, scrubCoreOut, scrubA1sSt]
      rw [hStScrub]; rfl
    · rw [mem_support_bind_iff] at hp
      obtain ⟨r, hr, hp⟩ := hp
      rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp
      obtain ⟨hSim', hAux'⟩ := hCore.2 r hr
      dsimp only [Expr.eval]
      rw [a1sPutSimSigBE_eval]
      simp only [Expr.eval, Expr.v0, Expr.v1,
        Env.get]
      exact ⟨hInv.1, hSim', hAux'⟩

private theorem a1sWrapNonSendArm_step (P : Primitives) (F : AuthKindFuels)
    {Γ : List (Ty pqAtomicSig)} (stE : Expr pqAtomicOps Γ a1s2ShadowStTy)
    (coreH core : Comp pqAtomicOps pqAuthSigAndDdhIface Γ fgCoreOutTy) (ρ₁ ρ₂ : Env Γ)
    (hStScrub : stE.eval ρ₁ = scrubA1sSt (stE.eval ρ₂))
    (hInv : A1sFullShadowInv P (stE.eval ρ₂))
    (hCore :
      AuthCoinDropRel
        (simulateQ (primElimL AuthSpecC P) (coreH.eval ρ₁))
        (scrubCoreOut <$> simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)) ∧
      ∀ r ∈ support (simulateQ (primElimL AuthSpecC P) (core.eval ρ₂)),
        AuthSimFullInv P (projVal fgSimTy r.2.1.1) ∧ AuxRootSess32Inv r.2.2) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((a1sWrapNonSendArm F stE coreH).eval ρ₁))
      (Prod.map id scrubA1sSt <$>
        simulateQ (primElimL AuthSpecC P) ((a1sWrapNonSendArm F stE core).eval ρ₂)) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P) ((a1sWrapNonSendArm F stE core).eval ρ₂)),
      A1sFullShadowInv P p.2 := by
  unfold a1sWrapNonSendArm
  rw [comp_ite_eval, comp_ite_eval,
      a1sIsFrozenE_scrub_eq (.fst stE) ρ₁ ρ₂ (by dsimp only [Expr.eval]; rw [hStScrub]; rfl)]
  split_ifs
  · refine ⟨.of_eq ?_, fun p hp => ?_⟩
    · rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, aNoneAtomicE, fScrubPair, Prod.map, id_eq]; rw [hStScrub]
    · rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hInv
  · exact a1sDelegateCoreArm_step P F stE coreH core ρ₁ ρ₂ hStScrub hInv hCore

theorem a1gArm_initPrin_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.nat : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_initPrin F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_initPrin F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_initPrin F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_initPrin]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · exact fgCoreArm_initPrin_scrub_and_pres P F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0 _ _ rfl rfl rfl rfl rfl
      hInv.1 hInv.2.1 hInv.2.2

theorem a1gArm_corrupt_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.nat : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_corrupt F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_corrupt F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_corrupt F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_corrupt]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_corrupt_scrub_and_pres P F (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

theorem a1gArm_genSPK_step_q {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    (xVal : (Ty.prod .nat .nat : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1gArm_genSPKH F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genSPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genSPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [a1gArm_genSPKH, AuthGapDhK.a1gArm_genSPK]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_genSPKH_scrub_and_pres hP F (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl rfl hInv.1 hInv.2.1 hInv.2.2
    with_reducible exact hCore

theorem a1gArm_genOPK_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.prod .nat (.prod .nat .nat) : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genOPK F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genOPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_genOPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_genOPK]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_genOPK_scrub_and_pres P F (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

theorem a1gArm_ro_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (PB 192 : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roQuery F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_roQuery]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_roQuery_scrub_and_pres P F (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

theorem a1gArm_roRoot_step_q {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    (xVal : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1gArm_roRootQueryH F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roRootQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_roRootQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [a1gArm_roRootQueryH, AuthGapDhK.a1gArm_roRootQuery]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_roRootQueryH_scrub_and_pres hP F (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

theorem a1gArm_revealDh_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.unit : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_revealDh F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_revealDh F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_revealDh F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_revealDh]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_revealDh_scrub_and_pres P (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1)
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

theorem a1gArm_register_step_q (P : Primitives) (F : AuthKindFuels)
    (xVal : (PB 32 : Ty pqAtomicSig).denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_registerKey F).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_registerKey F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_registerKey F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_registerKey]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_registerKey_scrub_and_pres P (.snd (.fst (.fst .v1))) (.snd (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem dispatchAuthQEval_match {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {S : Setup} {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}
    (ρ : Env Γ) (t : AuthQuery S)
    (a1 a2 : Comp pqAtomicOps I (.nat :: Γ) out)
    (a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out)
    (a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out)
    (a5 a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out)
    (a7 a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out)
    (a9 : Comp pqAtomicOps I (PB 192 :: Γ) out)
    (a10 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: Γ) out)
    (a11 : Comp pqAtomicOps I (.unit :: Γ) out)
    (a12 : Comp pqAtomicOps I (PB 32 :: Γ) out) :
    dispatchAuthQEval (I := I) (S := S) (out := out) ρ t a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =
      match t with
      | .initPrin u => a1.eval (.cons u.val ρ)
      | .corruptIK u => a2.eval (.cons u.val ρ)
      | .genSPK u j => a3.eval (.cons (u.val, j.val) ρ)
      | .genOPK u j o => a4.eval (.cons (u.val, (j.val, o.val)) ρ)
      | .sendOPK u i bu m0 m1 => a5.eval (.cons (embedVal sendQTy (u.val, (i.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))) ρ)
      | .sendNoOPK u i bu m0 m1 => a6.eval (.cons (embedVal sendQTy (u.val, (i.val, (_root_.SignalPqxdh.LegacyCosted.bundleV bu, (m0, m1))))) ρ)
      | .recvOPK k j o msg => a7.eval (.cons (embedVal recvQTy (k.val, (j.val, (o.val, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV msg)))) ρ)
      | .recvNoOPK k j l msg => a8.eval (.cons (embedVal recvQTy (k.val, (j.val, (l.val, _root_.SignalPqxdh.LegacyCosted.preKeyMsgV msg)))) ρ)
      | .roQuery sec => a9.eval (.cons sec ρ)
      | .roRootQuery rk dh => a10.eval (.cons (rk, dh) ρ)
      | .revealDhSecrets => a11.eval (.cons () ρ)
      | .registerKey sk => a12.eval (.cons sk ρ) := by
  cases t <;> (dsimp only [dispatchAuthQEval]; rw [_root_.Computational.Proofs.SignalPqxdh.AtomicLift.authQenc_eq]; rfl)

private theorem a1gArm_send_step_q {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xVal : authSendQAtomicTy.denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1gArm_sendH S F opk).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_send S F opk).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_send S F opk).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [a1gArm_sendH, AuthGapDhK.a1gArm_send]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_sendH_scrub_and_pres hP S F opk (.fst (.fst (.fst .v1))) (.snd (.fst (.fst .v1)))
      (.snd (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1gArm_recv_step_q {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xVal : authRecvQAtomicTy.denote) (s : a1g2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_recv S F opk).eval (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_recv S F opk).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1gArm_recv S F opk).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1gFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1gArm_recv]
  with_reducible refine a1gWrapCoreArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_recv_scrub_and_pres hP S F opk (.snd (.fst (.fst .v1))) (.snd (.fst .v1))
      (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1gSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

theorem a1g2KindHandleH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (s : a1g2ShadowStTy.denote) (t : AuthQuery S)
    (hInv : A1gFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1g2KindHandleH S b).eval (.cons (scrubA1gSt s) (.cons ((authCodec S).qenc t) .nil))))
      (Prod.map id scrubA1gSt <$> simulateQ (primElimL AuthSpecC P)
        ((a1g2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1g2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      A1gFullShadowInv P p.2 := by
  dsimp only [a1g2KindHandleH, a1g2KindHandle]
  rw [dispatchAuthQ_eval_qenc _ _ t rfl, dispatchAuthQ_eval_qenc _ _ t rfl,
      dispatchAuthQEval_match, dispatchAuthQEval_match]
  set qVal : authQueryAtomicTy.denote := (authCodec S).qenc t
  let F := AuthKindFuels.ofBudget S b
  cases t with
  | initPrin u => with_reducible exact a1gArm_initPrin_step_q P F u.val s qVal hInv
  | corruptIK u => with_reducible exact a1gArm_corrupt_step_q P F u.val s qVal hInv
  | genSPK u j => with_reducible exact a1gArm_genSPK_step_q hP F (u.val, j.val) s qVal hInv
  | genOPK u j o => with_reducible exact a1gArm_genOPK_step_q P F (u.val, (j.val, o.val)) s qVal hInv
  | sendOPK u i bu m0 m1 => with_reducible exact a1gArm_send_step_q hP S F true _ s qVal hInv
  | sendNoOPK u i bu m0 m1 => with_reducible exact a1gArm_send_step_q hP S F false _ s qVal hInv
  | recvOPK k j o msg => with_reducible exact a1gArm_recv_step_q hP S F true _ s qVal hInv
  | recvNoOPK k j l msg => with_reducible exact a1gArm_recv_step_q hP S F false _ s qVal hInv
  | roQuery sec => with_reducible exact a1gArm_ro_step_q P F sec s qVal hInv
  | roRootQuery rk dh => with_reducible exact a1gArm_roRoot_step_q hP F (rk, dh) s qVal hInv
  | revealDhSecrets => with_reducible exact a1gArm_revealDh_step_q P F () s qVal hInv
  | registerKey sk => with_reducible exact a1gArm_register_step_q P F sk s qVal hInv

set_option linter.all false in
private theorem a1sSendCheckLegC_raw_scrub (S : Setup) (F : AuthKindFuels)
    (s : a1sStTy.denote) (x : sendQTy.denote) :
    let s₁ : a1sStTy.denote := (((s.1.1.1, scrubSim s.1.1.2), s.1.2), s.2)
    (a1sSendCheckLegC S F).eval (Env.cons (t := .prod a1sStTy sendQTy) (s₁, x) .nil) =
      Sum.map (fun r : a1sRS.denote => (r.1, (((r.2.1.1.1, scrubSim r.2.1.1.2), r.2.1.2), r.2.2))) id <$>
        (a1sSendCheckLegC S F).eval (Env.cons (t := .prod a1sStTy sendQTy) (s, x) .nil) := by
  intro s₁
  let inpTy : Ty pqSig := .prod a1sStTy sendQTy
  let ρ₀₁ : Env [inpTy] := .cons (s₁, x) .nil
  let ρ₀₂ : Env [inpTy] := .cons (s, x) .nil
  unfold a1sSendCheckLegC
  have hInp₁ : EnvValAt (τ := inpTy) (s₁, x) 0 ρ₀₁ := .zero .nil
  have hInp₂ : EnvValAt (τ := inpTy) (s, x) 0 ρ₀₂ := .zero .nil
  rw [letV_eval_eq _ s₁ (by dsimp only [Expr.eval]; rw [hInp₁.eval_v _ rfl]),
      letV_eval_eq _ s (by dsimp only [Expr.eval]; rw [hInp₂.eval_v _ rfl])]
  let fS : (Ty.sum a1sRS .unit).denote → (Ty.sum a1sRS .unit).denote :=
    Sum.map (fun r : a1sRS.denote => (r.1, (((r.2.1.1.1, scrubSim r.2.1.1.2), r.2.1.2), r.2.2))) id
  have hS₁0 : EnvValAt s₁ 0 (.cons s₁ ρ₀₁) := .zero ρ₀₁
  have hS₂0 : EnvValAt s 0 (.cons s ρ₀₂) := .zero ρ₀₂
  refine map_letV_congr_raw fS
    (by dsimp only [Expr.eval]; rw [(hInp₁.succ s₁).eval_v _ rfl, (hInp₂.succ s).eval_v _ rfl])
    fun xV => ?_
  have hEnv : EnvMaskEq [true, false, false] (.cons xV (.cons s₁ ρ₀₁)) (.cons xV (.cons s ρ₀₂)) :=
    ((EnvMaskEq.nil.cons_false (σ := inpTy) (s₁, x) (s, x)).cons_false (σ := a1sStTy) s₁ s).cons_true (σ := sendQTy) xV
  have hS₁ := hS₁0.succ xV; have hS₂ := hS₂0.succ xV
  refine map_letV_congr_raw fS
    (by dsimp only [a1sTp, Expr.eval, s₁]; rw [hS₁.eval_v _ rfl, hS₂.eval_v _ rfl])
    fun tpV => ?_
  have hEnv := hEnv.cons_true tpV; have hS₁ := hS₁.succ tpV; have hS₂ := hS₂.succ tpV
  refine map_letV_congr_raw fS
    (by dsimp only [a1sTpk, Expr.eval, s₁]; rw [hS₁.eval_v _ rfl, hS₂.eval_v _ rfl])
    fun tpkV => ?_
  have hEnv := hEnv.cons_true tpkV; have hS₁ := hS₁.succ tpkV; have hS₂ := hS₂.succ tpkV
  refine map_letV_congr_raw fS
    (by dsimp only [a1sBase, fsBase, Expr.eval, s₁]
        rw [hS₁.eval_v _ rfl, hS₂.eval_v _ rfl]; exact scrubSim_fst _)
    fun stV => ?_
  have hEnv := hEnv.cons_true stV; have hS₁ := hS₁.succ stV; have hS₂ := hS₂.succ stV
  refine map_letV_congr_raw fS (hEnv.expr_eval _ rfl) fun buV => ?_
  have hEnv := hEnv.cons_true buV; have hS₁ := hS₁.succ buV; have hS₂ := hS₂.succ buV
  rw [bindV_eval_eq, bindV_eval_eq]
  refine map_bind_congr_raw fS
    (by rw [liftBase_eq_liftChal]; exact hEnv.liftChal_eval _ rfl)
    fun fg => ?_
  have hEnv := hEnv.cons_true fg; have hS₁ := hS₁.succ fg; have hS₂ := hS₂.succ fg
  have hFg₁ : EnvValAt fg 0 _ := .zero (.cons buV (.cons stV (.cons tpkV (.cons tpV (.cons xV (.cons s₁ ρ₀₁))))))
  have hFg₂ : EnvValAt fg 0 _ := .zero (.cons buV (.cons stV (.cons tpkV (.cons tpV (.cons xV (.cons s ρ₀₂))))))
  refine map_iteC_congr_raw fS (hEnv.expr_eval _ rfl)
    (fun _ => by
      rw [comp_ret_eval, comp_ret_eval, map_pure]
      dsimp only [Expr.eval, aNone, a1sMk, a1sG, a1sTp, a1sTpk, Sum.map_inl, s₁, fS]
      rw [hS₁.eval_v _ rfl, hS₂.eval_v _ rfl, hFg₁.eval_v _ rfl, hFg₂.eval_v _ rfl])
    fun _ => by
      rw [comp_ret_eval, comp_ret_eval, map_pure]
      dsimp only [Expr.eval, Sum.map_inr, id_eq, fS]

private theorem comp_caseSum_eval {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι}
    {I : Iface Sg T} {Γ : List (Ty Sg)} {a b out : Ty Sg}
    (e : Expr O Γ (.sum a b)) (c₁ : Comp O I (a :: Γ) out) (c₂ : Comp O I (b :: Γ) out)
    (ρ : Env Γ) :
    (Comp.caseSum e c₁ c₂).eval ρ =
      match e.eval ρ with
      | .inl x => c₁.eval (.cons x ρ)
      | .inr y => c₂.eval (.cons y ρ) := rfl

set_option linter.constructorNameAsVariable false in
set_option linter.unusedSimpArgs false in
private theorem a1sArm_send_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xVal : authSendQAtomicTy.denote) (s : a1s2ShadowStTy.denote)
    (qVal₁ qVal₂ : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    let ρ₁ := Env.cons xVal (.cons (scrubA1sSt s) (.cons qVal₁ .nil))
    let ρ₂ := Env.cons xVal (.cons s (.cons qVal₂ .nil))
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P) ((a1sArm_sendH S F opk).eval ρ₁))
      (Prod.map id scrubA1sSt <$>
        simulateQ (primElimL AuthSpecC P) ((a1sArm_send S F opk).eval ρ₂)) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P) ((a1sArm_send S F opk).eval ρ₂)),
      A1sFullShadowInv P p.2 := by
  intro ρ₁ ρ₂
  unfold a1sArm_sendH a1sArm_send
  rw [comp_ite_eval, comp_ite_eval,
      a1sIsFrozenE_scrub_eq (.fst Expr.v1) ρ₁ ρ₂ rfl]
  split_ifs
  · refine ⟨.of_eq ?_, fun p hp => ?_⟩
    · rw [comp_ret_eval, comp_ret_eval, simulateQ_pure, simulateQ_pure, map_pure]
      dsimp only [Expr.eval, aNoneAtomicE, fScrubPair, Prod.map, id_eq]; rfl
    · rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
      subst hp; exact hInv
  · rw [comp_bind_eval, comp_bind_eval, simulateQ_bind, simulateQ_bind]
    have hChk1 :
        simulateQ (primElimL AuthSpecC P)
          ((liftCs1 (a1sSendCheckLegCH S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁) =
        simulateQ (primElimL AuthSpecC P)
          ((liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁) :=
      (liftCs1_celim P (a1sSendCheckLeg_celim S F P) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁
    rw [hChk1]
    let fChk : (embedTy (.sum a1sRS .unit)).denote → (embedTy (.sum a1sRS .unit)).denote :=
      Sum.map (fun r => (r.1, (((r.2.1.1.1, scrubSimAtom r.2.1.1.2), r.2.1.2), r.2.2))) id
    have hArg₂ : projVal (.prod a1sStTy sendQTy)
        (((Expr.fst (O := pqAtomicOps) Expr.v1).pair Expr.v0).eval ρ₂) =
        (projVal a1sStTy s.1, projVal sendQTy xVal) := rfl
    have hChk₂ :
        simulateQ (primElimL sigAndDdhSpec P)
          ((liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₂) =
        embedVal (.sum a1sRS .unit) <$>
          simulateQ (primElimL sigAndDdhSpec P)
            ((a1sSendCheckLegC S F).eval (.cons (projVal a1sStTy s.1, projVal sendQTy xVal) .nil)) := by
      rw [liftCs1_eval, hArg₂, simulateQ_map]
    have hChkScrub :
        simulateQ (primElimL AuthSpecC P)
          ((liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₁) =
        fChk <$>
          simulateQ (primElimL AuthSpecC P)
            ((liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₂) := by
      change simulateQ (primElimL sigAndDdhSpec P) _ = fChk <$> simulateQ (primElimL sigAndDdhSpec P) _
      rw [liftCs1_eval, liftCs1_eval]
      have hArg₁ : projVal (.prod a1sStTy sendQTy)
          (((Expr.fst (O := pqAtomicOps) Expr.v1).pair Expr.v0).eval ρ₁) =
          ((((((projVal a1sStTy s.1).1.1.1, scrubSim (projVal a1sStTy s.1).1.1.2),
            (projVal a1sStTy s.1).1.2), (projVal a1sStTy s.1).2)), projVal sendQTy xVal) := by
        simp only [Expr.eval, Expr.v0, Expr.v1,
          Env.get, scrubA1sSt, ρ₁]
        change ((((_, projVal fgSimTy (scrubSimAtom s.1.1.1.2)), _), _), _) = _
        rw [projVal_scrubSimAtom]
        rfl
      rw [hArg₁, hArg₂, a1sSendCheckLegC_raw_scrub, Functor.map_map, simulateQ_map, simulateQ_map,
        Functor.map_map]
      refine congrArg (· <$> _) (funext fun c => ?_)
      cases c with
      | inl r =>
        simp only [fChk, Sum.map_inl]
        change Sum.inl (embedVal authRespTy r.1, (((embedVal _ r.2.1.1.1, embedVal fgSimTy (scrubSim r.2.1.1.2)), r.2.1.2), embedVal _ r.2.2)) =
          Sum.inl (embedVal authRespTy r.1, (((embedVal _ r.2.1.1.1, scrubSimAtom (embedVal fgSimTy r.2.1.1.2)), r.2.1.2), embedVal _ r.2.2))
        rw [scrubSimAtom_embedVal]
      | inr u => rfl
    rw [hChkScrub]
    have hDel : ∀ u0 : (Ty.unit : Ty pqAtomicSig).denote,
        let cInr : (embedTy (.sum a1sRS .unit)).denote := Sum.inr u0
        let ρu₁ := Env.cons u0 (.cons cInr ρ₁)
        let ρu₂ := Env.cons u0 (.cons cInr ρ₂)
        AuthCoinDropRel
          (simulateQ (primElimL AuthSpecC P)
            ((a1sDelegateCoreArm F .v3
              (fgCoreArm_sendH S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
                (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)).eval ρu₁))
          (Prod.map id scrubA1sSt <$>
            simulateQ (primElimL AuthSpecC P)
              ((a1sDelegateCoreArm F .v3
                (fgCoreArm_send S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
                  (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)).eval ρu₂)) ∧
        ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
            ((a1sDelegateCoreArm F .v3
              (fgCoreArm_send S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
                (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)).eval ρu₂)),
          A1sFullShadowInv P p.2 := fun u0 => by
      with_reducible refine a1sDelegateCoreArm_step P F .v3 _ _ _ _ ?_ ?_ ?_
      · rfl
      · exact hInv
      · exact fgCoreArm_sendH_scrub_and_pres hP S F opk
          (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
          (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2 _ _
          (a1sCaseAPa2AtomicE_scrub_eq (.fst .v3) _ _ rfl)
          rfl rfl rfl rfl hInv.2.1 hInv.2.2
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [map_eq_bind_pure_comp, bind_assoc]
      refine .bind _ _ _ fun c _ => ?_
      cases c with
      | inl r0 =>
        dsimp only [Function.comp_def, fChk]
        rw [pure_bind, Sum.map_inl]
        simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v3,
          Env.get,
          scrubA1sSt, Prod.map, id_eq, ρ₁, ρ₂]
        rw [simulateQ_pure, simulateQ_pure, pure_bind]
        exact .refl _
      | inr u0 =>
        dsimp only [Function.comp_def, fChk]
        rw [pure_bind, Sum.map_inr, id_eq, comp_caseSum_eval, comp_caseSum_eval]
        dsimp only [Expr.eval, Expr.v0]; simp only [ckx_get_zero]
        have hMapR :
            (simulateQ (primElimL AuthSpecC P)
              ((a1sDelegateCoreArm F .v3
                (fgCoreArm_send S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
                  (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)).eval
                  (.cons u0 (Env.cons (t := embedTy (.sum a1sRS .unit)) (Sum.inr u0) ρ₂))) >>=
              fun x => pure (Prod.map id scrubA1sSt x)) =
            Prod.map id scrubA1sSt <$>
              simulateQ (primElimL AuthSpecC P)
                ((a1sDelegateCoreArm F .v3
                  (fgCoreArm_send S F opk (a1sCaseAPa2AtomicE (.fst .v3)) (a1sSimAtomicE (.fst .v3))
                    (a1sSigBAtomicE (.fst .v3)) (.snd .v3) .v2)).eval
                    (.cons u0 (Env.cons (t := embedTy (.sum a1sRS .unit)) (Sum.inr u0) ρ₂))) := by
          rw [map_eq_bind_pure_comp]; rfl
        rw [hMapR]
        with_reducible exact (hDel u0).1
    · rw [mem_support_bind_iff] at hp
      obtain ⟨c, hc, hp⟩ := hp
      generalize (liftCs1 (a1sSendCheckLegC S F) (.pair (.fst Expr.v1) Expr.v0)).eval ρ₂ = mChk at hc hChk₂
      have hc' : c ∈ support (simulateQ (primElimL sigAndDdhSpec P) mChk) := hc
      rw [hChk₂, mem_support_map_iff'] at hc'
      obtain ⟨cL, hcL1, hEq⟩ := hc'
      cases c with
      | inl r0 =>
        rw [comp_caseSum_eval] at hp
        dsimp only [Expr.eval, Expr.v0] at hp; simp only [ckx_get_zero] at hp
        rw [comp_ret_eval, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp
        dsimp only [Expr.eval, Expr.v0, Expr.v3, ρ₂] at hp
        simp only [ckx_get_succ, ckx_get_zero] at hp
        subst hp
        have hcL := mem_support_simulateQ _ _ hcL1
        unfold a1sSendCheckLegC at hcL
        rw [letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, letV_eval, bindV_eval_eq, mem_support_bind_iff] at hcL
        obtain ⟨fg, _, hcL⟩ := hcL
        rw [iteC_eval_eq] at hcL
        split_ifs at hcL
        · rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hcL
          subst hcL
          have hInl : r0 = embedVal a1sRS _ := Sum.inl.inj hEq.symm
          rw [hInl]
          dsimp only [Expr.eval, a1sMk, a1sG, a1sTp, a1sTpk, v, Var.vz, Var.vs]
          simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]
          refine ⟨?_, ?_, hInv.2.2⟩
          · change ∃ sk, embedVal (B 32) (projVal (B 32) s.1.2.2.1) = P.x25519Base sk
            rw [embedVal_projVal]; exact hInv.1
          · change AuthSimFullInv P (projVal fgSimTy (embedVal fgSimTy (projVal fgSimTy s.1.1.1.2)))
            rw [projVal_embedVal]; exact hInv.2.1
        · rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hcL
          subst hcL; cases hEq
      | inr u0 =>
        rw [comp_caseSum_eval] at hp
        dsimp only [Expr.eval, Expr.v0] at hp; simp only [ckx_get_zero] at hp
        with_reducible exact (hDel u0).2 p hp

private theorem a1sArm_initPrin_step (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.nat : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_initPrin F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_initPrin F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_initPrin F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1sArm_initPrin]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_initPrin_scrub_and_pres P F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      (a1sCaseAPa2AtomicE_scrub_eq (.fst .v1) _ _ rfl) rfl rfl rfl rfl
      (a1sCaseAPa2AtomicE_inv P _ _ hInv.1) hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_corrupt_step (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.nat : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_corrupt F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_corrupt F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_corrupt F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1sArm_corrupt]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_corrupt_scrub_and_pres P F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_genSPK_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    (xVal : (Ty.prod .nat .nat : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1sArm_genSPKH F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_genSPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_genSPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [a1sArm_genSPKH, AuthGapDhK.a1sArm_genSPK]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_genSPKH_scrub_and_pres hP F (a1sCaseAPa2AtomicE (.fst .v1)) (a1sSimAtomicE (.fst .v1))
      (a1sSigBAtomicE (.fst .v1)) (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      (a1sCaseAPa2AtomicE_scrub_eq (.fst .v1) _ _ rfl) rfl rfl rfl rfl
      (a1sCaseAPa2AtomicE_inv P _ _ hInv.1) hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_genOPK_step (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.prod .nat (.prod .nat .nat) : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_genOPK F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_genOPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_genOPK F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1sArm_genOPK]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_genOPK_scrub_and_pres P F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_recv_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (F : AuthKindFuels) (opk : Bool)
    (xVal : authRecvQAtomicTy.denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_recv S F opk).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_recv S F opk).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_recv S F opk).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1sArm_recv]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_recv_scrub_and_pres hP S F opk (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_ro_step (P : Primitives) (F : AuthKindFuels)
    (xVal : (PB 192 : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_roQuery F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_roQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_roQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1sArm_roQuery]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_roQuery_scrub_and_pres P F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_roRoot_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (F : AuthKindFuels)
    (xVal : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1sArm_roRootQueryH F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_roRootQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_roRootQuery F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [a1sArm_roRootQueryH, AuthGapDhK.a1sArm_roRootQuery]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_roRootQueryH_scrub_and_pres hP F (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_revealDh_step (P : Primitives) (F : AuthKindFuels)
    (xVal : (Ty.unit : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_revealDh F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_revealDh F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_revealDh F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1sArm_revealDh]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_revealDh_scrub_and_pres P (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1)
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1sArm_register_step (P : Primitives) (F : AuthKindFuels)
    (xVal : (PB 32 : Ty pqAtomicSig).denote) (s : a1s2ShadowStTy.denote) (qVal : authQueryAtomicTy.denote)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_registerKey F).eval (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil)))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_registerKey F).eval (.cons xVal (.cons s (.cons qVal .nil))))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((AuthGapDhK.a1sArm_registerKey F).eval (.cons xVal (.cons s (.cons qVal .nil))))),
      A1sFullShadowInv P p.2 := by
  dsimp only [AuthGapDhK.a1sArm_registerKey]
  with_reducible refine a1sWrapNonSendArm_step P F .v1 _ _ _ _ ?_ ?_ ?_
  · rfl
  · exact hInv
  · have hCore := fgCoreArm_registerKey_scrub_and_pres P (a1sSimAtomicE (.fst .v1)) (a1sSigBAtomicE (.fst .v1))
      (.snd .v1) .v0
      (.cons xVal (.cons (scrubA1sSt s) (.cons qVal .nil))) (.cons xVal (.cons s (.cons qVal .nil)))
      rfl rfl rfl rfl hInv.2.1 hInv.2.2
    with_reducible exact hCore

private theorem a1s2KindHandleH_step {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (S : Setup) (b : QueryBudget) (s : a1s2ShadowStTy.denote) (t : AuthQuery S)
    (hInv : A1sFullShadowInv P s) :
    AuthCoinDropRel
      (simulateQ (primElimL AuthSpecC P)
        ((a1s2KindHandleH S b).eval (.cons (scrubA1sSt s) (.cons ((authCodec S).qenc t) .nil))))
      (Prod.map id scrubA1sSt <$> simulateQ (primElimL AuthSpecC P)
        ((a1s2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
    ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1s2KindHandle S b).eval (.cons s (.cons ((authCodec S).qenc t) .nil)))),
      A1sFullShadowInv P p.2 := by
  dsimp only [a1s2KindHandleH, a1s2KindHandle]
  rw [dispatchAuthQ_eval_qenc _ _ t rfl, dispatchAuthQ_eval_qenc _ _ t rfl,
      dispatchAuthQEval_match, dispatchAuthQEval_match]
  set qVal : authQueryAtomicTy.denote := (authCodec S).qenc t
  let F := AuthKindFuels.ofBudget S b
  cases t with
  | initPrin u => with_reducible exact a1sArm_initPrin_step P F u.val s qVal hInv
  | corruptIK u => with_reducible exact a1sArm_corrupt_step P F u.val s qVal hInv
  | genSPK u j => with_reducible exact a1sArm_genSPK_step hP F (u.val, j.val) s qVal hInv
  | genOPK u j o => with_reducible exact a1sArm_genOPK_step P F (u.val, (j.val, o.val)) s qVal hInv
  | sendOPK u i bu m0 m1 => with_reducible exact a1sArm_send_step hP S F true _ s qVal qVal hInv
  | sendNoOPK u i bu m0 m1 => with_reducible exact a1sArm_send_step hP S F false _ s qVal qVal hInv
  | recvOPK k j o msg => with_reducible exact a1sArm_recv_step hP S F true _ s qVal hInv
  | recvNoOPK k j l msg => with_reducible exact a1sArm_recv_step hP S F false _ s qVal hInv
  | roQuery sec => with_reducible exact a1sArm_ro_step P F sec s qVal hInv
  | roRootQuery rk dh => with_reducible exact a1sArm_roRoot_step hP F (rk, dh) s qVal hInv
  | revealDhSecrets => with_reducible exact a1sArm_revealDh_step P F () s qVal hInv
  | registerKey sk => with_reducible exact a1sArm_register_step P F sk s qVal hInv

/-! ## 7. Init/Finish invariants and program-level `AuthCoinDropRel` -/

private theorem a1g2KindInit_inv (P : Primitives) (S : Setup) (b : QueryBudget)
    (uv : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, uv.1 = P.x25519Base u) ∧ (∃ v, uv.2 = P.x25519Base v)) :
    ∀ as ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1g2KindInit S b).eval (.cons uv .nil))),
      A1gFullShadowInv P as.2 ∧ scrubA1gSt as.2 = as.2 := by
  intro as has
  have has0 := mem_support_simulateQ _ _ has
  dsimp only [a1g2KindInit, Comp.eval] at has0
  rw [mem_support_bind_iff] at has0
  obtain ⟨_, hmap, has0⟩ := has0
  obtain ⟨rL, hrL, hwEq⟩ := mem_mapCompC _ hmap
  rw [support_pure, Set.mem_singleton_iff] at has0
  subst has0
  rw [← hwEq]
  unfold a1g2InitDsl fgInit2Dsl at hrL
  rw [bindV_eval_eq, liftGdhComp_eval, mem_support_bind_iff] at hrL
  obtain ⟨r0, hr0, hrL⟩ := hrL
  rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hrL
  have hr0' := mem_support_liftGdhToSign hr0
  rw [bindV_eval_eq, mem_support_bind_iff] at hr0'
  obtain ⟨role, -, hr0'⟩ := hr0'
  rw [bindV_eval_eq, mem_support_bind_iff] at hr0'
  obtain ⟨spk?, -, hr0'⟩ := hr0'
  rw [bindV_eval_eq, mem_support_bind_iff] at hr0'
  obtain ⟨secb, -, hr0'⟩ := hr0'
  rw [comp_ret_eval, support_pure, Set.mem_singleton_iff] at hr0'
  have hr0Sim : r0.2.2 = (emptySimE (.litBool secb)).eval (.nil : Env []) := by
    rw [hr0']; rfl
  have hr0Pa : r0.2.1 = (uv.1, (uv.2, (role, spk?))) := by
    rw [hr0']; rfl
  have hrLSnd : rL.2 = (r0.2, min b.q_total (min S.N_spk_tot S.N_recv)) := by
    rw [hrL]; rfl
  dsimp only [Expr.eval, Expr.v0]
  simp only [ckx_get_zero]
  have hStSim : (embedVal (.prod .unit a1g2StTy) rL).2.1.2 = embedVal fgSimTy r0.2.2 := by
    change (embedVal a1g2StTy rL.2).1.2 = _
    rw [hrLSnd]; rfl
  have hStPa : (embedVal (.prod .unit a1g2StTy) rL).2.1.1 = embedVal a1gParams2Ty r0.2.1 := by
    change (embedVal a1g2StTy rL.2).1.1 = _
    rw [hrLSnd]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [A1gFullShadowInv]
    rw [hStPa, projVal_embedVal, hr0Pa]
    exact hUV
  · dsimp only [AuthSimFullInv]
    rw [hStSim, projVal_embedVal, hr0Sim]
    refine ⟨?_, ⟨(fun _ h => by simp [emptySimE, Expr.eval] at h),
      (fun _ h => by simp [emptySimE, Expr.eval] at h)⟩⟩
    simp [AuthSimBaseInv, AuthBaseStInv, emptySimE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptyAuthStE, Expr.eval]
  · intro _ h; nomatch h
  · dsimp only [scrubA1gSt]
    rw [hStSim]
    have hScrubEmpty :
        scrubSimAtom (embedVal fgSimTy r0.2.2) = embedVal fgSimTy r0.2.2 := by
      rw [hr0Sim, scrubSimAtom_embedVal, scrubSim_emptySimE]
    rw [hScrubEmpty, ← hStSim]

private theorem a1s2KindInit_inv (P : Primitives) (S : Setup) (b : QueryBudget)
    (pk : (PB 32 : Ty pqAtomicSig).denote) (hpk : ∃ sk, pk = P.x25519Base sk) :
    ∀ as ∈ support (simulateQ (primElimL AuthSpecC P)
        ((a1s2KindInit S b).eval (.cons pk .nil))),
      A1sFullShadowInv P as.2 ∧ scrubA1sSt as.2 = as.2 := by
  intro as has
  have has0 := mem_support_simulateQ _ _ has
  dsimp only [a1s2KindInit, Comp.eval] at has0
  rw [mem_support_bind_iff] at has0
  obtain ⟨_, hmap, has0⟩ := has0
  obtain ⟨rL, hrL, hwEq⟩ := mem_mapCompC _ hmap
  rw [support_pure, Set.mem_singleton_iff] at has0
  subst has0
  rw [← hwEq]
  unfold a1sInit2Dsl at hrL
  rw [bindV_eval_eq, mem_support_bind_iff] at hrL
  obtain ⟨k, -, hrL⟩ := hrL
  rw [bindV_eval_eq, mem_support_bind_iff] at hrL
  obtain ⟨secb, -, hrL⟩ := hrL
  rw [letV_eval, comp_ret_eval, support_pure, Set.mem_singleton_iff] at hrL
  have hrLEq := hrL
  have hrLSim : rL.2.1.1.2 = (emptySimE (.litBool secb)).eval (.nil : Env []) := by
    rw [hrLEq]; rfl
  have hrLPk : rL.2.2.2.1 = projVal (B 32) pk := by
    rw [hrLEq]; rfl
  have hSimProj :
      projVal fgSimTy
        ((Expr.pair (.fst Expr.v0) (.pair (.snd Expr.v0) emptyFgAuthShadowAuxE)).eval
          (.cons (embedVal (.prod .unit a1sStTy) rL) (.cons pk .nil))).2.1.1.1.2 =
        (emptySimE (.litBool secb)).eval (.nil : Env []) := by
    simp only [Expr.eval, Expr.v0, Env.get]
    change projVal fgSimTy (embedVal fgSimTy rL.2.1.1.2) = _
    rw [projVal_embedVal, hrLSim]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Expr.eval, Expr.v0, Env.get]
    change ∃ sk, embedVal (B 32) rL.2.2.2.1 = P.x25519Base sk
    rw [hrLPk, embedVal_projVal]; exact hpk
  · unfold AuthSimFullInv
    change AuthSimBaseInv P (projVal fgSimTy
        ((Expr.pair (.fst Expr.v0) (.pair (.snd Expr.v0) emptyFgAuthShadowAuxE)).eval
          (.cons (embedVal (.prod .unit a1sStTy) rL) (.cons pk .nil))).2.1.1.1.2) ∧ _
    rw [hSimProj]
    refine ⟨?_, ⟨(fun _ h => by simp [emptySimE, Expr.eval] at h),
      (fun _ h => by simp [emptySimE, Expr.eval] at h)⟩⟩
    simp [AuthSimBaseInv, AuthBaseStInv, emptySimE,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthHs.emptyAuthStE, Expr.eval]
  · intro _ h; nomatch h
  · simp only [scrubA1sSt, Expr.eval, Expr.v0, Env.get]
    change ((((_, scrubSimAtom (embedVal fgSimTy rL.2.1.1.2)), _), _), _) =
      ((((_, embedVal fgSimTy rL.2.1.1.2), _), _), _)
    have hScrubEmpty :
        scrubSimAtom (embedVal fgSimTy rL.2.1.1.2) = embedVal fgSimTy rL.2.1.1.2 := by
      rw [hrLSim, scrubSimAtom_embedVal, scrubSim_emptySimE]
    exact congrArg (fun x => ((((_, x), _), _), _)) hScrubEmpty

private theorem foldML_congr {m : Type → Type} [Monad m] {α β : Type}
    {f₁ f₂ : α → β → m β} (hf : ∀ x acc, f₁ x acc = f₂ x acc) :
    ∀ (l : List α) (z : β),
      _root_.ReductionDsl.foldML f₁ z l = _root_.ReductionDsl.foldML f₂ z l
  | [], _ => rfl
  | x :: xs, z => by
    simp only [_root_.ReductionDsl.foldML, hf x z]
    exact congrArg (_ >>= ·) (funext fun z' => foldML_congr hf xs z')

private theorem fgExtract2K_scrub_eq (S : Setup) (F : AuthKindFuels)
    (pa : a1gParams2Ty.denote) (sim : fgSimTy.denote) :
    (fgExtract2K S F).eval
        (Env.cons (t := .prod a1gParams2Ty fgSimTy) (pa, scrubSim sim) .nil) =
      (fgExtract2K S F).eval
        (Env.cons (t := .prod a1gParams2Ty fgSimTy) (pa, sim) .nil) := by
  unfold fgExtract2K
  rw [letV_eval_eq _ pa (by ceAuto), letV_eval_eq _ pa (by ceAuto),
      letV_eval_eq _ (scrubSim sim)
        (by dsimp only [v, Var.vz, Var.vs, Expr.eval]
            simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero]),
      letV_eval_eq _ sim
        (by dsimp only [v, Var.vz, Var.vs, Expr.eval]
            simp only [ckx_step_wk, ckx_refl_wk, ckx_get_succ, ckx_get_zero])]
  ceAuto

theorem a1g2KindFinish_scrub_eq (S : Setup) (b : QueryBudget)
    (s : a1g2ShadowStTy.denote) (bOut : Bool) :
    (AuthGapDhK.a1g2KindFinish S b).eval (.cons (scrubA1gSt s) (.cons bOut .nil)) =
      (AuthGapDhK.a1g2KindFinish S b).eval (.cons s (.cons bOut .nil)) := by
  unfold AuthGapDhK.a1g2KindFinish
  rw [liftGdh1_eval, liftGdh1_eval]
  simp only [Expr.eval, Expr.v0, Env.get, scrubA1gSt]
  change embedVal _ <$> liftGdhToSign ((fgExtract2K S _).eval
      (Env.cons (t := .prod a1gParams2Ty fgSimTy) (projVal a1gParams2Ty s.1.1.1, projVal fgSimTy (scrubSimAtom s.1.1.2)) .nil)) =
    embedVal _ <$> liftGdhToSign ((fgExtract2K S _).eval
      (Env.cons (t := .prod a1gParams2Ty fgSimTy) (projVal a1gParams2Ty s.1.1.1, projVal fgSimTy s.1.1.2) .nil))
  rw [projVal_scrubSimAtom, fgExtract2K_scrub_eq]

private theorem a1s2KindFinish_scrub_eq
    (s : a1s2ShadowStTy.denote) (bOut : Bool) :
    AuthGapDhK.a1s2KindFinish.eval (.cons (scrubA1sSt s) (.cons bOut .nil)) =
      AuthGapDhK.a1s2KindFinish.eval (.cons s (.cons bOut .nil)) := by
  unfold AuthGapDhK.a1s2KindFinish
  rw [comp_ret_eval, comp_ret_eval, liftExpr1_eval, liftExpr1_eval]
  refine congrArg (fun x => pure (embedVal (.prod (B 1569) (B 64)) x)) ?_
  simp only [eCaseOpt, Expr.eval, v, ckx_refl_wk, ckx_get_zero, Expr.v0, scrubA1sSt]
  rfl

private theorem handlerImpl_run_inl {Sg : Sig} {O : Ops Sg} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface Sg T} {G : OracleSpec κ} {C : GameCodec Sg G}
    {σ : Ty Sg} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (num : ℕ)
    {α : Type} (mx : Fin (num + 1) → OracleComp (unifSpec + G) α) (s : σ.denote) :
    (simulateQ (handlerImpl (C := C) h) (liftM ((unifSpec + G).query (.inl num)) >>= mx)).run s =
      (I.fwdU num >>= fun u => (simulateQ (handlerImpl (C := C) h) (mx u)).run s) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, handlerImpl, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, id_eq]
  rfl

private theorem handlerImpl_run_inr {Sg : Sig} {O : Ops Sg} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface Sg T} {G : OracleSpec κ} {C : GameCodec Sg G}
    {σ : Ty Sg} (h : Comp O I [σ, C.Q] (.prod C.R σ)) (t : κ)
    {α : Type} (mx : G t → OracleComp (unifSpec + G) α) (s : σ.denote) :
    (simulateQ (handlerImpl (C := C) h) (liftM ((unifSpec + G).query (.inr t)) >>= mx)).run s =
      (h.eval (.cons s (.cons (C.qenc t) .nil)) >>= fun p =>
        (simulateQ (handlerImpl (C := C) h) (mx (C.rdec t p.1))).run p.2) := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
    monadLift_self, handlerImpl, StateT.run_bind, StateT.run_mk, bind_assoc, pure_bind, id_eq]

private theorem simulateQ_handlerImpl_coinDrop_scrub {Sg : Sig} {O : Ops Sg} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface Sg T} {G : OracleSpec κ} {C : GameCodec Sg G}
    {ιX : Type} {X : OracleSpec.{0, 0} ιX}
    (φ : QueryImpl T (OracleComp (PrimBaseSpec + X))) {σ : Ty Sg}
    (h' h : Comp O I [σ, C.Q] (.prod C.R σ))
    (scrubSt : σ.denote → σ.denote) (Inv : σ.denote → Prop)
    (hStep : ∀ (s : σ.denote) (t : κ), Inv s →
      AuthCoinDropRel
        (simulateQ φ (h.eval (.cons (scrubSt s) (.cons (C.qenc t) .nil))))
        (Prod.map id scrubSt <$> simulateQ φ (h'.eval (.cons s (.cons (C.qenc t) .nil)))) ∧
      ∀ p ∈ support (simulateQ φ (h'.eval (.cons s (.cons (C.qenc t) .nil)))), Inv p.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ (s : σ.denote), Inv s →
      AuthCoinDropRel
        (simulateQ φ ((simulateQ (handlerImpl (C := C) h) oa).run (scrubSt s)))
        (Prod.map id scrubSt <$> simulateQ φ ((simulateQ (handlerImpl (C := C) h') oa).run s)) ∧
      ∀ bs ∈ support (simulateQ φ ((simulateQ (handlerImpl (C := C) h') oa).run s)),
        Inv bs.2 := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hInv
    refine ⟨.of_eq ?_, fun bs hbs => ?_⟩
    · simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq]
    · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hbs
      exact hbs ▸ hInv
  | query_bind q mx ih =>
    intro s hInv
    cases q with
    | inl num =>
      rw [handlerImpl_run_inl, handlerImpl_run_inl, simulateQ_bind, simulateQ_bind]
      refine ⟨?_, fun bs hbs => ?_⟩
      · simp only [map_eq_bind_pure_comp, bind_assoc]
        refine .bind _ _ _ fun u _ => ?_
        rw [← map_eq_bind_pure_comp]
        exact (ih u s hInv).1
      · rw [mem_support_bind_iff] at hbs
        obtain ⟨u, _, hbs⟩ := hbs
        exact (ih u s hInv).2 bs hbs
    | inr t =>
      obtain ⟨hRel, hPres⟩ := hStep s t hInv
      rw [handlerImpl_run_inr, handlerImpl_run_inr, simulateQ_bind, simulateQ_bind]
      refine ⟨?_, fun bs hbs => ?_⟩
      · refine .trans _ _ _ (hRel.bind_left _) ?_
        rw [map_eq_bind_pure_comp, bind_assoc]
        simp only [pure_bind, Function.comp_def, Prod.map, id_eq]
        rw [map_eq_bind_pure_comp, bind_assoc]
        refine .bind _ _ _ fun p hp => ?_
        rw [← map_eq_bind_pure_comp]
        exact (ih (C.rdec t p.1) p.2 (hPres p hp)).1
      · rw [mem_support_bind_iff] at hbs
        obtain ⟨p, hp, hbs⟩ := hbs
        exact (ih (C.rdec t p.1) p.2 (hPres p hp)).2 bs hbs

theorem costedReduction_auth_elim_scrub (S : Setup) (P : Primitives)
    {rIn σ out : Ty pqAtomicSig}
    (init : Comp pqAtomicOps pqAuthSigAndDdhIface [rIn] (.prod .unit σ))
    (handleH handle : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, (authCodec S).Q] (.prod (authCodec S).R σ))
    (finish : Comp pqAtomicOps pqAuthSigAndDdhIface [σ, .bool] out)
    (scrubSt : σ.denote → σ.denote) (Inv : σ.denote → Prop)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : rIn.denote)
    (hInit : ∀ as ∈ support (simulateQ (primElimL AuthSpecC P) (init.eval (.cons x .nil))),
      Inv as.2 ∧ scrubSt as.2 = as.2)
    (hStep : ∀ (s : σ.denote) (t : AuthQuery S), Inv s →
      AuthCoinDropRel
        (simulateQ (primElimL AuthSpecC P)
          (handleH.eval (.cons (scrubSt s) (.cons ((authCodec S).qenc t) .nil))))
        (Prod.map id scrubSt <$> simulateQ (primElimL AuthSpecC P)
          (handle.eval (.cons s (.cons ((authCodec S).qenc t) .nil)))) ∧
      ∀ p ∈ support (simulateQ (primElimL AuthSpecC P)
          (handle.eval (.cons s (.cons ((authCodec S).qenc t) .nil)))),
        Inv p.2)
    (hFin : ∀ (s : σ.denote) (bOut : Bool),
      finish.eval (.cons (scrubSt s) (.cons bOut .nil)) =
        finish.eval (.cons s (.cons bOut .nil))) :
    let progH : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      rIn .unit .bool out :=
      { σ := σ, init := init, handle := handleH, finish := finish }
    let prog : CostedReduction pqAtomicOps pqAuthSigAndDdhIface (authSpec S) (authCodec S)
      rIn .unit .bool out :=
      { σ := σ, init := init, handle := handle, finish := finish }
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) (progH.eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) (prog.eval A x)) := by
  intro progH prog
  dsimp only [progH, prog, CostedReduction.eval, CostedReduction.impl]
  change AuthCoinDropRel
    (simulateQ (primElimL AuthSpecC P) _)
    (simulateQ (primElimL AuthSpecC P) _)
  rw [simulateQ_bind, simulateQ_bind]
  refine .bind _ _ _ fun as has => ?_
  obtain ⟨hInv0, hScrub0⟩ := hInit as has
  rw [simulateQ_bind, simulateQ_bind]
  conv_lhs => rw [← hScrub0]
  have hRun := (simulateQ_handlerImpl_coinDrop_scrub (primElimL AuthSpecC P)
    handle handleH scrubSt Inv hStep (A as.1) as.2 hInv0).1
  refine .trans _ _ _ (hRun.bind_left _) (.of_eq ?_)
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def, Prod.map, id_eq]
  refine bind_congr_eq rfl fun bs => ?_
  rw [hFin bs.2 bs.1]

/-- **Advantage side** (`a1g2`): `AuthCoinDropRel` after pure primitive elimination on challenger
base-point inputs. -/
theorem a1g2KindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (Ty.prod (PB 32) (PB 32) : Ty pqAtomicSig).denote)
    (hUV : (∃ u, x.1 = P.x25519Base u) ∧ (∃ v, x.2 = P.x25519Base v)) :
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2KindProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((a1g2KindProg S b).eval A x)) :=
  costedReduction_auth_elim_scrub S P
    (a1g2KindInit S b) (a1g2KindHandleH S b) (a1g2KindHandle S b)
    (AuthGapDhK.a1g2KindFinish S b) scrubA1gSt (A1gFullShadowInv P) A x
    (a1g2KindInit_inv P S b x hUV) (a1g2KindHandleH_step hP S b)
    (a1g2KindFinish_scrub_eq S b)

/-- **Advantage side** (`a1s2`): `AuthCoinDropRel` after pure primitive elimination on challenger
base-point inputs. -/
theorem a1s2KindProgH_elim (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P)
    (A : (Ty.unit : Ty pqAtomicSig).denote →
      OracleComp (unifSpec + authSpec S) (Ty.bool : Ty pqAtomicSig).denote)
    (x : (PB 32 : Ty pqAtomicSig).denote) (hpk : ∃ sk, x = P.x25519Base sk) :
    AuthCoinDropRel
      (simulateQ (primElimL sigAndDdhSpec P) ((a1s2KindProgH S b).eval A x))
      (simulateQ (primElimL sigAndDdhSpec P) ((a1s2KindProg S b).eval A x)) :=
  costedReduction_auth_elim_scrub S P
    (a1s2KindInit S b) (a1s2KindHandleH S b) (a1s2KindHandle S b)
    AuthGapDhK.a1s2KindFinish scrubA1sSt (A1sFullShadowInv P) A x
    (a1s2KindInit_inv P S b x hpk) (a1s2KindHandleH_step hP S b)
    a1s2KindFinish_scrub_eq

/-- Pull an environment back along a variable renaming. -/
@[expose] def envPull {S : _root_.ReductionDsl.Sig} {Δ : List (Ty S)} :
    {Γ : List (Ty S)} → (∀ {a}, Var Γ a → Var Δ a) → Env Δ → Env Γ
  | [], _, _ => .nil
  | _ :: _, ξ, ρ' => .cons (ρ'.get (ξ .zero)) (envPull (fun v => ξ (.succ v)) ρ')

theorem envPull_get {S : _root_.ReductionDsl.Sig} {Δ : List (Ty S)} :
    ∀ {Γ : List (Ty S)} (ξ : ∀ {a}, Var Γ a → Var Δ a) (ρ' : Env Δ) {a : Ty S} (v : Var Γ a),
      ρ'.get (ξ v) = (envPull ξ ρ').get v
  | _ :: _, _, _, _, .zero => rfl
  | _ :: _, ξ, ρ', _, .succ v => envPull_get (fun v => ξ (.succ v)) ρ' v

section Lifts

variable {S : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S} {ι : Type}
  {T : OracleSpec.{0} ι} {I : _root_.ReductionDsl.Iface S T}

theorem compRename_crel {skip : ι → Prop} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {c' c : Comp O I Γ t} (h : CRel skip c' c) :
    CRel skip (compRename ξ c') (compRename ξ c) :=
  .atom fun ρ' => by
    rw [compRename_eval c' ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ'),
      compRename_eval c ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ')]
    exact h.eval _

theorem compRename_celim {φ : QueryImpl T (OracleComp T)} {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) {c' c : Comp O I Γ t} (h : CElim φ c' c) :
    CElim φ (compRename ξ c') (compRename ξ c) :=
  .atom fun ρ' => by
    rw [compRename_eval c' ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ'),
      compRename_eval c ξ (envPull ξ ρ') ρ' (envPull_get ξ ρ')]
    exact h.eval _

end Lifts

section Dispatch

variable {ι : Type} {T : OracleSpec.{0} ι} {I : _root_.ReductionDsl.Iface pqAtomicSig T}
  {Γ : List (Ty pqAtomicSig)} {out : Ty pqAtomicSig}

theorem dispatchAuthQ_crel {skip : ι → Prop} (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {a1' a1 a2' a2 : Comp pqAtomicOps I (.nat :: Γ) out}
    {a3' a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {a4' a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5' a5 a6' a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a7' a7 a8' a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a9' a9 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 192 :: Γ) out}
    {a10' a10 : Comp pqAtomicOps I (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: Γ) out}
    {a11' a11 : Comp pqAtomicOps I (.unit :: Γ) out}
    {a12' a12 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 32 :: Γ) out}
    (h1 : CRel skip a1' a1) (h2 : CRel skip a2' a2) (h3 : CRel skip a3' a3)
    (h4 : CRel skip a4' a4) (h5 : CRel skip a5' a5) (h6 : CRel skip a6' a6)
    (h7 : CRel skip a7' a7) (h8 : CRel skip a8' a8) (h9 : CRel skip a9' a9)
    (h10 : CRel skip a10' a10) (h11 : CRel skip a11' a11) (h12 : CRel skip a12' a12) :
    CRel skip (dispatchAuthQ qE a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12')
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) := by
  unfold dispatchAuthQ
  exact .caseSum _ h1 (.caseSum _ (compRename_crel _ h2) (.caseSum _ (compRename_crel _ h3)
    (.caseSum _ (compRename_crel _ h4) (.caseSum _ (compRename_crel _ h5)
    (.caseSum _ (compRename_crel _ h6) (.caseSum _ (compRename_crel _ h7)
    (.caseSum _ (compRename_crel _ h8) (.caseSum _ (compRename_crel _ h9)
    (.caseSum _ (compRename_crel _ h10) (.caseSum _ (compRename_crel _ h11)
      (compRename_crel _ h12)))))))))))

theorem dispatchAuthQ_celim {φ : QueryImpl T (OracleComp T)}
    (qE : Expr pqAtomicOps Γ authQueryAtomicTy)
    {a1' a1 a2' a2 : Comp pqAtomicOps I (.nat :: Γ) out}
    {a3' a3 : Comp pqAtomicOps I (.prod .nat .nat :: Γ) out}
    {a4' a4 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: Γ) out}
    {a5' a5 a6' a6 : Comp pqAtomicOps I (authSendQAtomicTy :: Γ) out}
    {a7' a7 a8' a8 : Comp pqAtomicOps I (authRecvQAtomicTy :: Γ) out}
    {a9' a9 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 192 :: Γ) out}
    {a10' a10 : Comp pqAtomicOps I (.prod (_root_.ReductionDsl.PB 32) (_root_.ReductionDsl.PB 32) :: Γ) out}
    {a11' a11 : Comp pqAtomicOps I (.unit :: Γ) out}
    {a12' a12 : Comp pqAtomicOps I (_root_.ReductionDsl.PB 32 :: Γ) out}
    (h1 : CElim φ a1' a1) (h2 : CElim φ a2' a2) (h3 : CElim φ a3' a3)
    (h4 : CElim φ a4' a4) (h5 : CElim φ a5' a5) (h6 : CElim φ a6' a6)
    (h7 : CElim φ a7' a7) (h8 : CElim φ a8' a8) (h9 : CElim φ a9' a9)
    (h10 : CElim φ a10' a10) (h11 : CElim φ a11' a11) (h12 : CElim φ a12' a12) :
    CElim φ (dispatchAuthQ qE a1' a2' a3' a4' a5' a6' a7' a8' a9' a10' a11' a12')
      (dispatchAuthQ qE a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) := by
  unfold dispatchAuthQ
  exact .caseSum _ h1 (.caseSum _ (compRename_celim _ h2) (.caseSum _ (compRename_celim _ h3)
    (.caseSum _ (compRename_celim _ h4) (.caseSum _ (compRename_celim _ h5)
    (.caseSum _ (compRename_celim _ h6) (.caseSum _ (compRename_celim _ h7)
    (.caseSum _ (compRename_celim _ h8) (.caseSum _ (compRename_celim _ h9)
    (.caseSum _ (compRename_celim _ h10) (.caseSum _ (compRename_celim _ h11)
      (compRename_celim _ h12)))))))))))

end Dispatch

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
