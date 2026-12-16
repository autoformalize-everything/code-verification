/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import fsCostedRedsInst appears in public DSL WF theorem signatures
public import Computational.Proofs.WordRAM.Session.DslMaps  -- proof-setup: allow-public-import dslMaps appears in congr_fs_dsl_session
public import Computational.Proofs.WordRAM.Session.FsCongrInst  -- proof-setup: allow-public-import Dsl2StepWF/Dsl2CoinStepWF appear in public signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs
import ProofLib.Solvers

/-!
# Pure-DSL `FsCongrW` Instances (`Session/FsCongrDsl`)

**Not trusted.** Provides per-reduction pure-DSL step-`WF` instances across all 9 FS reductions
(§1–§3) and session-level pure-DSL `FsCongrW` assembly (`congr_fs_dsl_session`, §4).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.AEAD.Costed (lctTy saltWireOps saltWireSig slotAdTy slotOtccaIface)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState RatchetSenderState)
open CryptoGames.FSAEAD.Costed (fsSig pubHandle pubRedProg)
open CryptoGames.FSAEAD.Thm5 (isLookaheadHop slotToHybridHopIndex)
open CryptoGames.FSAEAD.Thm5.Costed (aeadEncE callE challengeBody chainFromBody chainFromC
  corruptReceiverDBody corruptReceiverResumeBody corruptSenderBody decIdxBody deliverBody
  encIdxBody genStepKcBody genUpToBody hsB hsChalls hsCorrAt hsCorrKey hsEnded hsInTransit
  hsKeysT hsLastSent hsLf hsNKeys hsRecvIdx hsSkipped hsTy hsWin hybChDoneC hybFinishAuthC
  hybFinishC hybHandlePostC hybHandlePreC hybResumeC initHSE injectBody maxNatE mkHS
  multiRedAuthProg multiRedProg orE otSpecialDecC otSpecialEncC prependNewSkippedBody
  prgRedAuthProg prgRedZeroProg recTy receiveBody removeFromTransitE revealBody senderKeyBody
  skippedContainsE skippedRemoveBody skippedRemoveE stTy transmitBody withSkippedE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lHeader lIdeal lPubOf lWire)
open CryptoGames.Ratchet.LibsignalInst.Costed (encKE encRE hdrOfE lSaltDecC lSaltEncC lSaltInitC
  lSaltRedProg lWireDecC lWireEncC lWireRedProg ostTy otImplDecC otImplEncC saltSlotStTy
  slotKeyOfC slotRedDecC slotRedEncC slotRedHandleC slotSaltDecC slotSaltEncC slotSaltInitC
  slotSaltRedProg slotWireRedProg)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes SlotAdv idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.Abstract (wireAnsBudget)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G FsG FsPubG SaltPrfG SlotG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (FsAdv LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec OracleRangeCodec RAMWidthOK RAMWordWindow ShortAnsAt)
open ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSymOp BV256 Comp CostedReduction Env Expr
  FSAEADTag Iface Ops Sig TwoStageCostedReduction Ty UniformSamplerTag Var atomicFsOps atomicSig
  coinOnlyBaseIface fitBytesN fsaeadHeaderIface fsaeadPubTargetIface fsaeadRatchetCodec iterM
  lctOfV lpubOfV lpubV salt32OfV saltPrfTargetIface slotOtccaCodec slotOtccaTargetIface
  wireOtccaTargetIface wireSaltCtOfV wireSignalHdrOfV wireSignalHdrV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsLSaltRedAtomic
  fsLWireRedAtomic fsMultiRedAtomic fsMultiRedAuthAtomic fsPrgRedAuthAtomic fsPrgRedZeroAtomic
  fsPubRedAtomic fsSlotSaltRedAtomic fsSlotWireRedAtomic hybBaseTy hybOpMacro hybToDen
  lSaltMacroBundle lWireMacroBundle multiMacroBundle prgZeroMacroBundle pubMacroBundle
  slotSwMacroBundle swOpMacro)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1_eval
  compilePureComp compilePureExpr compilePureRed compilePureTwoStageRed lpubOfV_lpubV mapPureCtx
  mapPureVar salt32OfV_salt32V wireSaltCtOfV_wireSaltCtV wireSignalHdrOfV_wireSignalHdrV)
open Computational.Proofs.ReductionDsl.FsAtomicOps (aeadKEncExpr aeadREncExpr
  clampedProtoSignalCodec env_get_succ env_get_zero exprWkTop1_eval lHeaderExpr_eval
  lPubOfExpr_eval opPure_eval opSym_eval sampleIdealComp sampleMsgKeyComp sampleU64Comp
  signalEncodeSerOnlyExpr)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed mapTy)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bitvec_len encode_bv8_list_len
  encode_list_len_le encode_nat_len_le encode_option_none_len encode_option_some_len
  encode_plain_len encode_prod_len encode_publicKey_len encode_salt32_len encode_serIds_len
  encode_sum_inl_len encode_sum_inr_len wireOtcca_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrAnsBack fsHdrOfQ fsHdrToQ)
open Computational.Proofs.WordRAM.Session.FsCodeDefs (fsPubAnsCap fsSlotAnsCap fsWF_pub
  fsWF_slot)
open Computational.Proofs.WordRAM.Session.FsCongrInst (Dsl2CoinStepWF Dsl2StepWF
  costedRed_advEqW_of_stepWF fsWF_pub_default fsWF_pub_of_len_nat fsWF_slot_default
  fsWF_slot_of_len sharedWF_fs_default sharedWF_fs_of_len_nat twoStageRed_advEqW_of_stepWF
  twoStageRed_prgEq_of_stepWF)
open Computational.Proofs.WordRAM.Session.FsWireSurj (coinOnlyBaseIface_fwdU
  fsaeadPubTargetIface_fwdU fsaeadPubWireBij saltPrfTargetIface_fwdU slotOtccaTargetIface_fwdU
  slotOtccaWireBij wireOtccaTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.LinkSlices (NatLeavesLt fsAnsCap fsQueryFit
  sessQueryMaxFs sessSendMaxSlot sessionClassesAbs sharedWF_fs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (FsCongrW ImplWFit WFits advEqW_true_iff
  wireGameFit)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.SessTargetQueryCharFs (encode_lPubOf_le_encode_lct)

namespace Computational.Proofs.WordRAM.Session.FsCongrDsl

/-! ## 1. Hoare postcondition combinators & ciphertext bit-length bounds -/

section Helpers

private structure HoarePost {ι : Type} (T : OracleSpec.{0, 0} ι) where
  rawH : {α : Type} → OracleComp T α → (α → Prop) → Prop
  rawPure : ∀ {α : Type} {P : α → Prop} (a : α), P a → rawH (pure a) P
  rawBind : ∀ {α β : Type} {oa : OracleComp T α} {k : α → OracleComp T β}
    {P : α → Prop} {Q : β → Prop},
    rawH oa P → (∀ a, P a → rawH (k a) Q) → rawH (oa >>= k) Q

private structure HoareHold {ι : Type} {T : OracleSpec.{0, 0} ι}
    (hp : HoarePost T) {α : Type} (oa : OracleComp T α) (P : α → Prop) : Prop where
  run : hp.rawH oa P

private abbrev HoarePost.H {ι : Type} {T : OracleSpec.{0, 0} ι}
    (hp : HoarePost T) {α : Type} (oa : OracleComp T α) (P : α → Prop) : Prop :=
  HoareHold hp oa P

section Hoare
variable {ι : Type} {T : OracleSpec.{0, 0} ι}

private theorem HoarePost.hpure (hp : HoarePost T) {α : Type} {P : α → Prop} (a : α) (h : P a) :
    hp.H (pure a) P := ⟨hp.rawPure a h⟩

private theorem HoarePost.hbind (hp : HoarePost T) {α β : Type} {oa : OracleComp T α}
    {k : α → OracleComp T β} {P : α → Prop} {Q : β → Prop}
    (hoa : hp.H oa P) (hk : ∀ a, P a → hp.H (k a) Q) : hp.H (oa >>= k) Q :=
  ⟨hp.rawBind hoa.run fun a ha => (hk a ha).run⟩

private theorem HoareHold.mono {hp : HoarePost T} {α : Type} {oa : OracleComp T α}
    {P Q : α → Prop} (h : HoareHold hp oa P) (hPQ : ∀ a, P a → Q a) : HoareHold hp oa Q := by
  rw [← bind_pure oa]; exact hp.hbind h fun a ha => hp.hpure a (hPQ a ha)

private theorem HoarePost.map (hp : HoarePost T) {α β : Type} (f : α → β) {oa : OracleComp T α}
    {P : α → Prop} {Q : β → Prop} (hf : ∀ a, P a → Q (f a)) (h : hp.H oa P) :
    hp.H (f <$> oa) Q := by
  rw [map_eq_bind_pure_comp]; exact hp.hbind h fun a ha => hp.hpure (f a) (hf a ha)

private theorem HoarePost.map_exists (hp : HoarePost T) {α β : Type} (f : α → β)
    {oa : OracleComp T α} {P : α → Prop} (h : hp.H oa P) :
    hp.H (f <$> oa) (fun b => ∃ a, f a = b ∧ P a) :=
  hp.map f (fun a ha => ⟨a, rfl, ha⟩) h

private theorem HoarePost.iter_inv (hp : HoarePost T) {α : Type} (f : α → OracleComp T α)
    {P : α → Prop} (hf : ∀ a, P a → hp.H (f a) P) : ∀ (m : ℕ) (z : α), P z → hp.H (iterM f m z) P
  | 0, z, hz => by simp only [iterM]; exact hp.hpure z hz
  | m + 1, z, hz => by
      simp only [iterM]; exact hp.hbind (hf z hz) fun a ha => hp.iter_inv f hf m a ha

private theorem HoarePost.iter_step (hp : HoarePost T) {α : Type} (f : α → OracleComp T α)
    (Inv : ℕ → α → Prop) (M : ℕ) (hf : ∀ k a, k < M → Inv k a → hp.H (f a) (Inv (k + 1))) :
    ∀ (m k : ℕ) (z : α), k + m ≤ M → Inv k z → hp.H (iterM f m z) (Inv (k + m))
  | 0, k, z, _, hz => by simp only [iterM, Nat.add_zero]; exact hp.hpure z hz
  | m + 1, k, z, hkm, hz => by
      simp only [iterM]
      refine hp.hbind (hf k z (by omega) hz) fun a ha => ?_
      simpa only [show k + 1 + m = k + (m + 1) by omega] using
        hp.iter_step f Inv M hf m (k + 1) a (by omega) ha

end Hoare

private def statefulHoare {ιW σ : Type} {W : OracleSpec ιW}
    (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) (Inv : σ → Prop) :
    HoarePost (unifSpec + W) where
  rawH oa P := ∀ s, Inv s → ∀ p ∈ support ((simulateQ impl oa).run s), P p.1 ∧ Inv p.2
  rawPure a hP s hs p hp := by
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    subst hp; exact ⟨hP, hs⟩
  rawBind hoa hk s hs p hp := by
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hp
    obtain ⟨q, hq, hp'⟩ := hp; obtain ⟨hP, hInv⟩ := hoa s hs q hq; exact hk q.1 hP q.2 hInv p hp'

private def coinHoare : HoarePost unifSpec where
  rawH oa P := ∀ a ∈ support oa, P a
  rawPure a hP b hb := by rw [support_pure, Set.mem_singleton_iff] at hb; subst hb; exact hP
  rawBind hoa hk b hb := by
    rw [mem_support_bind_iff] at hb; obtain ⟨a, ha, hb'⟩ := hb; exact hk a (hoa a ha) b hb'

private theorem coinHoare_any {α : Type} (oa : ProbComp α) :
    coinHoare.H oa (fun _ => True) := ⟨fun _ _ => trivial⟩

private theorem statefulHoare_liftP {ιW σ : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {S : Sig} (I : Iface S (unifSpec + W))
    (hIU : ∀ u, I.fwdU u = query (spec := unifSpec + W) (.inl u)) {α : Type} (oa : ProbComp α) :
    (statefulHoare impl Inv).H (I.liftP oa) (fun _ => True) := by
  unfold Iface.liftP
  induction oa using OracleComp.inductionOn with
  | pure a => exact (statefulHoare impl Inv).hpure a trivial
  | query_bind n k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, hIU n]
    refine (statefulHoare impl Inv).hbind (P := fun _ => True) ⟨fun s hs p hp => ?_⟩ fun u _ => ih u
    change p ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl n)))).run s) at hp
    rw [simulateQ_spec_query] at hp; exact ⟨trivial, hFit.coin_inv n s hs p hp⟩

private theorem statefulHoare_chal {ιW σ : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) (t : W.Domain) :
    (statefulHoare impl Inv).H (liftM ((unifSpec + W).query (.inr t))) (fun y => WFit t y) :=
  ⟨fun s hs p hp => by rw [simulateQ_spec_query] at hp; exact hFit.chal_fit t s hs p hp⟩

section Cpc
variable {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {ι : Type} {T : OracleSpec.{0, 0} ι}
  {I₀ : Iface S₀ T} {I : Iface S T}

private def cpcEnv (baseTy : S₀.Base → Ty S) (Γ : List (Ty S₀)) : Type := Env (mapPureCtx baseTy Γ)
private def envNil (baseTy : S₀.Base → Ty S) : cpcEnv baseTy [] := .nil
private def envCons (baseTy : S₀.Base → Ty S) {u : Ty S₀} {Γ : List (Ty S₀)}
    (x : (mapTy baseTy u).denote) (ρ : cpcEnv baseTy Γ) : cpcEnv baseTy (u :: Γ) := .cons x ρ
private def cpcEval (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O₀ I₀ Γ t) (ρ : cpcEnv M.baseTy Γ) : OracleComp T (mapTy M.baseTy t).denote :=
  (compilePureComp M c).eval ρ
private def cpeEval (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O₀ Γ t) (ρ : cpcEnv M.baseTy Γ) : (mapTy M.baseTy t).denote :=
  (compilePureExpr M e).eval ρ

private theorem cpcEval_env1 (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u t : Ty S₀}
    {c : Comp O₀ I₀ [u] t} {x : (mapTy M.baseTy u).denote} {P : (mapTy M.baseTy t).denote → Prop}
    (h : hp.H (cpcEval M c (envCons M.baseTy x (envNil M.baseTy))) P) :
    hp.H ((compilePureComp M c).eval (.cons x .nil)) P := h
private theorem cpcEval_env2 (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u v t : Ty S₀}
    {c : Comp O₀ I₀ [u, v] t} {x : (mapTy M.baseTy u).denote} {y : (mapTy M.baseTy v).denote}
    {P : (mapTy M.baseTy t).denote → Prop}
    (h : hp.H (cpcEval M c (envCons M.baseTy x (envCons M.baseTy y (envNil M.baseTy)))) P) :
    hp.H ((compilePureComp M c).eval (.cons x (.cons y .nil))) P := h
private theorem cpcEval_env3 (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u v w t : Ty S₀}
    {c : Comp O₀ I₀ [u, v, w] t} {x : (mapTy M.baseTy u).denote} {y : (mapTy M.baseTy v).denote}
    {z : (mapTy M.baseTy w).denote} {P : (mapTy M.baseTy t).denote → Prop}
    (h : hp.H (cpcEval M c
      (envCons M.baseTy x (envCons M.baseTy y (envCons M.baseTy z (envNil M.baseTy))))) P) :
    hp.H ((compilePureComp M c).eval (.cons x (.cons y (.cons z .nil)))) P := h

attribute [local irreducible] cpcEnv envNil envCons cpcEval cpeEval

private theorem cpc_ret (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)}
    {t : Ty S₀} {e : Expr O₀ Γ t} {ρ : cpcEnv M.baseTy Γ} {P : (mapTy M.baseTy t).denote → Prop}
    (h : P (cpeEval M e ρ)) : hp.H (cpcEval M (.ret e) ρ) P := by
  have h' := hp.hpure (cpeEval M e ρ) h; unfold cpcEval cpeEval cpcEnv at *; exact h'

section CpeRules
variable (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {a b : Ty S₀}

private theorem cpeEval_pair (x : Expr O₀ Γ a) (y : Expr O₀ Γ b) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.pair x y) ρ = (cpeEval M x ρ, cpeEval M y ρ) := by unfold cpeEval; rfl
private theorem cpeEval_fst (x : Expr O₀ Γ (.prod a b)) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.fst x) ρ = (cpeEval M x ρ).1 := by unfold cpeEval; rfl
private theorem cpeEval_snd (x : Expr O₀ Γ (.prod a b)) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.snd x) ρ = (cpeEval M x ρ).2 := by unfold cpeEval; rfl
private theorem cpeEval_v0 (x : (mapTy M.baseTy a).denote) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (Expr.v0 : Expr O₀ (a :: Γ) a) (envCons M.baseTy x ρ) = x := by
  unfold cpeEval envCons; rfl
private theorem cpeEval_v1 (x : (mapTy M.baseTy a).denote) (y : (mapTy M.baseTy b).denote)
    (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (Expr.v1 : Expr O₀ (a :: b :: Γ) b) (envCons M.baseTy x (envCons M.baseTy y ρ)) = y := by
  unfold cpeEval envCons; rfl
private theorem cpeEval_some (x : Expr O₀ Γ a) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.some x) ρ = some (cpeEval M x ρ) := by unfold cpeEval; rfl
private theorem cpeEval_none (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.none : Expr O₀ Γ (.opt a)) ρ = none := by unfold cpeEval; rfl
private theorem cpeEval_unit (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.unit : Expr O₀ Γ .unit) ρ = () := by unfold cpeEval; rfl
private theorem cpeEval_letE (e : Expr O₀ Γ a) (k : Expr O₀ (a :: Γ) b) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.letE e k) ρ = cpeEval M k (envCons M.baseTy (cpeEval M e ρ) ρ) := by
  unfold cpeEval envCons; rfl
private theorem cpeEval_ite (c : Expr O₀ Γ .bool) (x y : Expr O₀ Γ a) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.ite c x y) ρ = if cpeEval M c ρ = true then cpeEval M x ρ else cpeEval M y ρ := by
  unfold cpeEval; rfl
private theorem cpeEval_caseOpt (e : Expr O₀ Γ (.opt a)) (n : Expr O₀ Γ b) (s : Expr O₀ (a :: Γ) b)
    (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.caseOpt e n s) ρ = Option.casesOn (cpeEval M e ρ) (cpeEval M n ρ)
      (fun x => cpeEval M s (envCons M.baseTy x ρ)) := by
  unfold cpeEval envCons cpcEnv at *; dsimp only [compilePureExpr, Expr.eval]
  cases (compilePureExpr M e).eval ρ <;> rfl
private theorem cpeEval_inl (x : Expr O₀ Γ a) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.inl x : Expr O₀ Γ (.sum a b)) ρ = Sum.inl (cpeEval M x ρ) := by unfold cpeEval; rfl
private theorem cpeEval_inr (x : Expr O₀ Γ b) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.inr x : Expr O₀ Γ (.sum a b)) ρ = Sum.inr (cpeEval M x ρ) := by unfold cpeEval; rfl
private theorem cpeEval_op (o : O₀.Op) (x : Expr O₀ Γ (O₀.dom o)) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (.op o x) ρ = (M.opMacro o).eval (.cons (cpeEval M x ρ) .nil) := by
  unfold cpeEval cpcEnv at *; dsimp only [compilePureExpr, Expr.eval]
  exact Expr.wkTop1_eval (M.opMacro o) _ _

end CpeRules

section CpcRules
variable {Γ : List (Ty S₀)}

private theorem cpc_bind (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u t : Ty S₀}
    {c : Comp O₀ I₀ Γ u} {k : Comp O₀ I₀ (u :: Γ) t}
    {ρ : cpcEnv M.baseTy Γ} {P : (mapTy M.baseTy u).denote → Prop}
    {Q : (mapTy M.baseTy t).denote → Prop} (hc : hp.H (cpcEval M c ρ) P)
    (hk : ∀ x, P x → hp.H (cpcEval M k (envCons M.baseTy x ρ)) Q) :
    hp.H (cpcEval M (.bind c k) ρ) Q := by
  unfold cpcEval envCons cpcEnv at *; exact hp.hbind hc hk

private theorem cpc_callC (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u t : Ty S₀}
    {e : Expr O₀ Γ u} {k : Comp O₀ I₀ (u :: Γ) t}
    {ρ : cpcEnv M.baseTy Γ} {Q : (mapTy M.baseTy t).denote → Prop}
    (hk : ∀ x, x = cpeEval M e ρ → hp.H (cpcEval M k (envCons M.baseTy x ρ)) Q) :
    hp.H (cpcEval M (.bind (.ret e) k) ρ) Q := by
  have hk' := hk (cpeEval M e ρ) rfl
  unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind]; exact hk'

private theorem cpc_ite (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {t : Ty S₀}
    {b : Expr O₀ Γ .bool} {c d : Comp O₀ I₀ Γ t}
    {ρ : cpcEnv M.baseTy Γ} {Q : (mapTy M.baseTy t).denote → Prop}
    (hc : cpeEval M b ρ = true → hp.H (cpcEval M c ρ) Q)
    (hd : cpeEval M b ρ = false → hp.H (cpcEval M d ρ) Q) :
    hp.H (cpcEval M (.ite b c d) ρ) Q := by
  cases h : cpeEval M b ρ
  · have h' := hd h; unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'
  · have h' := hc h; unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'

private theorem cpc_caseOpt (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u t : Ty S₀}
    {e : Expr O₀ Γ (.opt u)} {n : Comp O₀ I₀ Γ t}
    {s : Comp O₀ I₀ (u :: Γ) t} {ρ : cpcEnv M.baseTy Γ} {Q : (mapTy M.baseTy t).denote → Prop}
    (hn : cpeEval M e ρ = none → hp.H (cpcEval M n ρ) Q)
    (hs : ∀ x, cpeEval M e ρ = some x → hp.H (cpcEval M s (envCons M.baseTy x ρ)) Q) :
    hp.H (cpcEval M (.caseOpt e n s) ρ) Q := by
  cases h : cpeEval M e ρ with
  | none =>
      have h' := hn h; unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'
  | some x =>
      have h' := hs x h; unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'

private theorem cpc_caseSum (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u v t : Ty S₀}
    {e : Expr O₀ Γ (.sum u v)}
    {l : Comp O₀ I₀ (u :: Γ) t} {r : Comp O₀ I₀ (v :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    {Q : (mapTy M.baseTy t).denote → Prop}
    (hl : ∀ x, cpeEval M e ρ = Sum.inl x → hp.H (cpcEval M l (envCons M.baseTy x ρ)) Q)
    (hr : ∀ y, cpeEval M e ρ = Sum.inr y → hp.H (cpcEval M r (envCons M.baseTy y ρ)) Q) :
    hp.H (cpcEval M (.caseSum e l r) ρ) Q := by
  cases h : cpeEval M e ρ with
  | inl x =>
      have h' := hl x h; unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'
  | inr y =>
      have h' := hr y h; unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'

private theorem cpc_caseSum_inl (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u v t : Ty S₀}
    {e : Expr O₀ Γ (.sum u v)}
    {l : Comp O₀ I₀ (u :: Γ) t} {r : Comp O₀ I₀ (v :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    {Q : (mapTy M.baseTy t).denote → Prop} {x : (mapTy M.baseTy u).denote}
    (hx : cpeEval M e ρ = Sum.inl x) (hl : hp.H (cpcEval M l (envCons M.baseTy x ρ)) Q) :
    hp.H (cpcEval M (.caseSum e l r) ρ) Q :=
  cpc_caseSum hp M (fun _ ha => by rw [hx] at ha; cases ha; exact hl)
    (fun _ hb => by rw [hx] at hb; cases hb)

private theorem cpc_caseSum_inr (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {u v t : Ty S₀}
    {e : Expr O₀ Γ (.sum u v)}
    {l : Comp O₀ I₀ (u :: Γ) t} {r : Comp O₀ I₀ (v :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    {Q : (mapTy M.baseTy t).denote → Prop} {y : (mapTy M.baseTy v).denote}
    (hx : cpeEval M e ρ = Sum.inr y) (hr : hp.H (cpcEval M r (envCons M.baseTy y ρ)) Q) :
    hp.H (cpcEval M (.caseSum e l r) ρ) Q :=
  cpc_caseSum hp M (fun _ ha => by rw [hx] at ha; cases ha)
    (fun _ hb => by rw [hx] at hb; cases hb; exact hr)

private theorem cpc_sample (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {s : I₀.smp.Samp}
    {e : Expr O₀ Γ (I₀.smp.sDom s)}
    {ρ : cpcEnv M.baseTy Γ} {Q : (mapTy M.baseTy (I₀.smp.sTy s)).denote → Prop}
    (hs : ∀ sv, sv = cpeEval M e ρ → hp.H ((M.sampMacro s).eval (.cons sv .nil)) Q) :
    hp.H (cpcEval M (.sample s e) ρ) Q := by
  have h' := hs (cpeEval M e ρ) rfl
  unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind, compWkTop1_eval]; exact h'

private theorem cpc_query (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {g : I₀.Tag}
    {e : Expr O₀ Γ (I₀.dom g)} {ρ : cpcEnv M.baseTy Γ}
    {Q : (mapTy M.baseTy (I₀.cod g)).denote → Prop}
    (hq : ∀ qv, qv = cpeEval M e ρ → hp.H ((M.queryMacro g).eval (.cons qv .nil)) Q) :
    hp.H (cpcEval M (.query g e) ρ) Q := by
  have h' := hq (cpeEval M e ρ) rfl
  unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind, compWkTop1_eval]; exact h'

private theorem cpc_iter_inv (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {t : Ty S₀}
    {m : ℕ} {init : Expr O₀ Γ t}
    {body : Comp O₀ I₀ (t :: Γ) t} {ρ : cpcEnv M.baseTy Γ} {P : (mapTy M.baseTy t).denote → Prop}
    (h0 : P (cpeEval M init ρ))
    (hb : ∀ a, P a → hp.H (cpcEval M body (envCons M.baseTy a ρ)) P) :
    hp.H (cpcEval M (.iter m init body) ρ) P := by
  have hi := hp.iter_inv (fun a => cpcEval M body (envCons M.baseTy a ρ)) hb m (cpeEval M init ρ) h0
  unfold cpcEval cpeEval envCons cpcEnv at *; exact hi

private theorem cpc_iter_step (hp : HoarePost T) (M : PureMacroBundle O₀ O I₀ I) {t : Ty S₀}
    {m : ℕ} {init : Expr O₀ Γ t}
    {body : Comp O₀ I₀ (t :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    (Inv : ℕ → (mapTy M.baseTy t).denote → Prop) (h0 : Inv 0 (cpeEval M init ρ))
    (hb : ∀ k a, k < m → Inv k a → hp.H (cpcEval M body (envCons M.baseTy a ρ)) (Inv (k + 1))) :
    hp.H (cpcEval M (.iter m init body) ρ) (Inv m) := by
  have hi := hp.iter_step (fun a => cpcEval M body (envCons M.baseTy a ρ)) Inv m hb m 0
    (cpeEval M init ρ) (by omega) h0
  simp only [Nat.zero_add] at hi; unfold cpcEval cpeEval envCons cpcEnv at *; exact hi

end CpcRules
end Cpc

private theorem encode_wireSaltCtOfV_len {ℓ : ℕ} {Pt : Type}
    (ct : (ReductionDsl.wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) :
    (BitCodec.encode (wireSaltCtOfV ct)).length = 9 * ct.1.1.length + 321 := by
  rcases ct with ⟨⟨ser, tag⟩, saltV⟩
  change (BitCodec.encode ((ser, tag), salt32OfV saltV)).length = _
  rw [encode_prod_len, encode_prod_len, encode_bv8_list_len, encode_bitvec_len, encode_salt32_len]

private theorem option_map_lctOfV_lctV {ℓ : ℕ} {Pt : Type}
    (y : Option (ℕ × LibsignalCiphertextWithSalt32)) :
    (y.map (ReductionDsl.lctV (ℓ := ℓ) (Pt := Pt))).map (lctOfV (ℓ := ℓ) (Pt := Pt)) = y := by
  rcases y with _ | ⟨idx, ⟨ser, tag⟩, salt⟩ <;>
    simp [lctOfV, ReductionDsl.lctV, wireSaltCtOfV, ReductionDsl.wireSaltCtV, salt32OfV_salt32V]

private theorem take_take_ser_le {ℓ : ℕ} (k : ℕ) (bs : List (BitVec 8)) :
    (List.take k (List.take (32 * (2 * (ℓ / 32) + 24)) bs)).length ≤ 2 * ℓ + 768 := by
  rw [List.length_take, List.length_take]; have := Nat.mul_div_le ℓ 32; bound_solve

private theorem aeadKEncExpr_ser_len_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (arg : (Ty.prod ReductionDsl.derivedMsgKeysT
      (Ty.prod (ReductionDsl.slotAdT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.PlainT)).denote) :
    (((aeadKEncExpr ℓ Pt C encT idOf).eval (.cons arg .nil)).1.1).length ≤ 2 * ℓ + 768 := by
  dsimp only [aeadKEncExpr, Expr.eval, env_get_zero, env_get_succ, opPure_eval, opSym_eval,
    AtomicPureOp.eval, AtomicSymOp.eval]
  exact take_take_ser_le _ _

private theorem aeadREncExpr_ser_len_le {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (arg : (Ty.prod BV256
      (Ty.prod (ReductionDsl.slotAdT (ℓ := ℓ) (Pt := Pt)) ReductionDsl.PlainT)).denote) :
    (((aeadREncExpr ℓ Pt C encT idOf).eval (.cons arg .nil)).1.1).length ≤ 2 * ℓ + 768 := by
  dsimp only [aeadREncExpr, Expr.eval]; rw [exprWkTop1_eval]; exact aeadKEncExpr_ser_len_le C encT idOf _

private theorem sampleIdealComp_post {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I : Iface (atomicSig ℓ Pt) T} (hp : HoarePost T)
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (hsampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif) (ρ : Env Γ),
      hp.H ((sampU b).eval ρ) (fun _ => True))
    (adV : (ReductionDsl.slotAdT (ℓ := ℓ) (Pt := Pt)).denote) :
    hp.H ((sampleIdealComp ℓ Pt C encT sampU).eval (.cons adV .nil))
      (fun ct => ct.1.1.length ≤ 2 * ℓ + 768) := by
  dsimp only [sampleIdealComp, sampleU64Comp, Comp.eval]
  refine hp.hbind (hp.iter_inv (P := fun _ => True) _
    (fun _ _ => hp.hbind (hsampU .bv128 _) fun _ _ => hp.hpure _ trivial) (nBlocks ℓ) _ trivial)
    fun _ _ => hp.hbind (hp.hbind (hsampU .bv128 _) fun _ _ => hp.hpure (P := fun _ => True) _ trivial)
      fun _ _ => hp.hpure _ ?_
  dsimp only [Expr.eval]; rw [exprWkTop1_eval]
  dsimp only [signalEncodeSerOnlyExpr, Expr.eval, env_get_zero, opPure_eval, opSym_eval,
    AtomicPureOp.eval, AtomicSymOp.eval]
  exact take_take_ser_le _ _

private theorem fsWF_slot_enc_of_ser_len {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (x : (ℕ × (Header Pt × LibsignalMsgPublicPart)) × Plain ℓ)
    (ct : (ReductionDsl.wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) (hser : ct.1.1.length ≤ 2 * ℓ + 768) :
    fsWF_slot Pt ℓ w (.inl x) (some (wireSaltCtOfV ct)) := by
  refine fsWF_slot_of_len hw64 hℓ (.inl x) (some (wireSaltCtOfV ct)) ?_
  change (BitCodec.encode (some (wireSaltCtOfV ct))).length ≤ fsSlotAnsCap ℓ .enc
  rw [encode_option_some_len, encode_wireSaltCtOfV_len]; dsimp only [fsSlotAnsCap]; bound_solve

private theorem fsWF_slot_dec_opt {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (x : (ℕ × (Header Pt × LibsignalMsgPublicPart)) × LibsignalCiphertextWithSalt32)
    (y : Option (Plain ℓ)) : fsWF_slot Pt ℓ w (.inr x) y := by
  rcases y with _ | m
  · exact fsWF_slot_default ℓ w (.inr x)
  · refine fsWF_slot_of_len hw64 hℓ (.inr x) (some m) ?_
    change (BitCodec.encode (some m)).length ≤ fsSlotAnsCap ℓ .dec
    rw [encode_option_some_len, encode_plain_len]; dsimp only [fsSlotAnsCap]; bound_solve

private theorem encode_nat_lt_two_pow {k b : ℕ} (hk : k < 2 ^ b) :
    (BitCodec.encode k).length ≤ 2 * b + 4 := by
  have h1 := encode_nat_len_le k
  rcases eq_or_ne k 0 with rfl | hne
  · simp [BitCodec.encode, MainSecurity.natToBits]
  · by_cases hpow : k + 1 = 2 ^ b
    · have hlog : Nat.log 2 (2 ^ b) = b := Nat.log_pow (by decide) b; rw [hpow, hlog] at h1; omega
    · have hlog : Nat.log 2 (k + 1) < b := Nat.log_lt_of_lt_pow (by omega) (by omega); omega

private def fsHdrAnsBackRaw {Pt : Type} [SampleableType Pt] {ℓ : ℕ} :
    ∀ t₀ : (FsG Pt ℓ).Domain, (FsG Pt ℓ).Range t₀ →
      ((fsaeadHeaderIface ℓ Pt).cod (fsHdrOfQ ℓ Pt t₀).1).denote
  | .inl (.inl (.inl (.inl (.inl _)))), r | .inl (.inl (.inl (.inl (.inr _)))), r => r.map ReductionDsl.lctV
  | .inl (.inl (.inl (.inr _))), r => r.map ReductionDsl.fsSendStV
  | .inl (.inl (.inr _)), r => r.map fun (ss, rs) => (ReductionDsl.fsSendStV ss, ReductionDsl.fsRecvStV rs)
  | .inl (.inr _), r | .inr _, r => r.map (ReductionDsl.fsRrEnc fun (p, m) => (lpubV p, m))

private theorem natLeavesLt_fsHdr {Pt : Type} [SampleableType Pt] {ℓ B : ℕ}
    (t₀ : (FsG Pt ℓ).Domain) (y : (FsG Pt ℓ).Range t₀)
    (h : NatLeavesLt B ((fsaeadHeaderIface ℓ Pt).cod (fsHdrOfQ ℓ Pt t₀).1) (fsHdrAnsBackRaw t₀ y)) :
    ∀ g x (hg : t₀ = fsHdrToQ ℓ Pt g x),
      NatLeavesLt B ((fsaeadHeaderIface ℓ Pt).cod g) (fsHdrAnsBack ℓ Pt g x (hg ▸ y)) := by
  intro g x hg; subst hg; cases g <;> exact h

private def fsaeadPubAnsBackRaw {Pt : Type} {ℓ : ℕ} :
    ∀ t₀ : (FsPubG Pt ℓ).Domain, (FsPubG Pt ℓ).Range t₀ →
      ((fsaeadPubTargetIface ℓ Pt).cod ((fsaeadPubWireBij ℓ Pt).ofQ t₀).1).denote
  | .inl (.inl (.inl (.inl (.inl _)))), y | .inl (.inl (.inl (.inl (.inr _)))), y => y.map ReductionDsl.lctV
  | .inl (.inl (.inl (.inr _))), y => y.map ReductionDsl.fsSendStV
  | .inl (.inl (.inr _)), y => y.map fun p => (ReductionDsl.fsSendStV p.1, ReductionDsl.fsRecvStV p.2)
  | .inl (.inr _), y | .inr _, y => y.map (ReductionDsl.fsRrEnc id)

private theorem natLeavesLt_fsaeadPub {Pt : Type} {ℓ B : ℕ}
    (t₀ : (FsPubG Pt ℓ).Domain) (y : (FsPubG Pt ℓ).Range t₀)
    (h : NatLeavesLt B ((fsaeadPubTargetIface ℓ Pt).cod ((fsaeadPubWireBij ℓ Pt).ofQ t₀).1)
      (fsaeadPubAnsBackRaw t₀ y)) :
    ∀ g x (hg : t₀ = (fsaeadPubWireBij ℓ Pt).toQ g x),
      NatLeavesLt B ((fsaeadPubTargetIface ℓ Pt).cod g) ((fsaeadPubWireBij ℓ Pt).ansBack g x (hg ▸ y)) := by
  intro g x hg; subst hg; cases g <;> exact h

@[simp] private theorem any_env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl
@[simp] private theorem any_env_get_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl
private theorem encode_ratchetSenderState {CK : Type} [BitCodec CK] (ck : CK) (li : ℕ) :
    BitCodec.encode (RatchetSenderState.mk ck li) = BitCodec.encode (ck, li) := rfl
private theorem encode_ratchetReceiverState {CK MK : Type} [BitCodec CK] [BitCodec MK]
    (ck : CK) (li : ℕ) (sk : List (ℕ × MK)) :
    BitCodec.encode (RatchetReceiverState.mk ck li sk) = BitCodec.encode (ck, (li, sk)) := rfl

end Helpers

local macro "goInl" hp:ident M:ident k:term:max : term =>
  `(cpc_caseSum_inl $hp $M (by unfold cpeEval envCons envNil; rfl) $k)
local macro "goInr" hp:ident M:ident k:term:max : term =>
  `(cpc_caseSum_inr $hp $M (by unfold cpeEval envCons envNil; rfl) $k)
local macro "cpe_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    unfold cpeEval
    try unfold envCons
    try unfold envNil
    dsimp only [compilePureExpr, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4,
      mapPureVar, Env.get, any_env_get_zero, any_env_get_succ, env_get_zero, env_get_succ,
      $args,*]))

/-! ## 2. 1-Stage Pure-DSL `DslRedWFit` Instances (`pubRed`, `slotSaltRed`, `lSaltRed`,
`slotWireRed`, `lWireRed`) -/

section OneStageDslWF

attribute [local irreducible] cpcEnv envNil envCons cpcEval cpeEval

private theorem dslRedWFit_of_hoare {S : Sig} {O : Ops S} {ιW κ : Type}
    {W : OracleSpec ιW} {I : Iface S (unifSpec + W)} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] {Cd : ReductionDsl.GameCodec S G}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {WF_in : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qR : ℕ}
    {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hDef : ∀ t, WF_in t default)
    (hInit : ∀ {σ} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      ImplWFit WFit impl Inv → (statefulHoare impl Inv).H (R.init.eval (.cons () .nil)) (fun _ => True))
    (hStep : ∀ {σ} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      ImplWFit WFit impl Inv → ∀ t, Q_in t → ∀ sR,
        (statefulHoare impl Inv).H ((R.handle.eval (.cons sR (.cons (Cd.qenc t) .nil))))
          (fun ansSt => WF_in t (Cd.rdec t ansSt.1))) :
    DslRedWFit WFit WF_in Q_in qR R :=
  DslRedWFit.of_stateInv hDef (fun _ _ => True)
    (fun hFit s₀ hs₀ p hp => ⟨trivial, ((hInit hFit).run s₀ hs₀ p hp).2⟩)
    (fun {σ impl Inv} hFit _ _ t ht sR s _ hs qOut hqOut => by
      let hpH := statefulHoare impl Inv
      dsimp only [CostedReduction.impl, ReductionDsl.handlerImpl] at hqOut
      have ⟨hwf, hInv⟩ := (hpH.hbind (hStep hFit t ht sR)
        (fun ansSt hwf => hpH.hpure (P := fun res => WF_in t res.1)
          (Cd.rdec t ansSt.1, ansSt.2) hwf)).run s hs qOut hqOut
      exact ⟨hwf, trivial, hInv⟩)

/-- **`pubRed` pure-DSL step-`WF` (`DslRedWFit`)** at `sharedWF_fs` / `fsWF_pub` under
`fsQueryFit ℓ n`. -/
theorem pubRed_dslRedWFit {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (qR : ℕ) :
    DslRedWFit (fsWF_pub Pt ℓ w q) (sharedWF_fs Pt ℓ w n q) (fsQueryFit ℓ n) qR
      (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).pubRed := by
  dsimp only [fsCostedRedsInst]; simp only [hℓ, ↓reduceIte]
  refine dslRedWFit_of_hoare (sharedWF_fs_default ℓ w n q)
    (fun {σ impl Inv} _ => (statefulHoare impl Inv).hpure _ trivial) ?_
  intro σ impl Inv hFit t ht sR
  let hp := statefulHoare impl Inv; let M := pubMacroBundle (Pt := Pt) C ℓ encT
  have hRecvRej : (∀ p, sharedWF_fs Pt ℓ w n q (.inl (.inr p)) (some .rejected)) ∧
      (∀ p, sharedWF_fs Pt ℓ w n q (.inr p) (some .rejected)) := by
    constructor <;> (
      intro _; refine sharedWF_fs_of_len_nat hWin hℓ hq32 hW _ _ ?_ (natLeavesLt_fsHdr _ _ trivial)
      dsimp only [fsHdrOfQ, fsAnsCap]; change 2 ≤ _; omega)
  have hLPub : ∀ {Δ} {ρ' : cpcEnv M.baseTy Δ} {a : (mapTy M.baseTy (.base .ad)).denote}
      (c : ℕ × LCt) (pv : (mapTy M.baseTy (.base .pub)).denote),
      cpeEval M (.op () (.snd (.var .zero))) (envCons M.baseTy (a, ReductionDsl.lctV c) ρ') = some pv →
      ∃ pubPart, lPubOf protoSignalCodec c.2 = some pubPart ∧ pv = lpubV pubPart := fun c pv hpv => by
    have hpv_eq : some pv = (lPubOf protoSignalCodec c.2).map lpubV := by
      refine hpv.symm.trans ((cpeEval_op M () _ _).trans ?_)
      refine Eq.trans (b := (M.opMacro ()).eval (.cons (ReductionDsl.lctV c) .nil))
        (by unfold cpeEval envCons; rfl) ?_
      dsimp only [M, pubMacroBundle]; rw [lPubOfExpr_eval]
      dsimp only [Expr.eval, Env.get, any_env_get_zero, ReductionDsl.lctV,
        ReductionDsl.wireSaltCtV, wireSaltCtOfV]
      rw [salt32OfV_salt32V]
    rcases hlp : lPubOf protoSignalCodec c.2 with _ | pubPart
    · simp [hlp] at hpv_eq
    · rw [hlp] at hpv_eq; exact ⟨pubPart, rfl, Option.some.inj hpv_eq⟩
  have hChalQ : ∀ (g : FSAEADTag) (x : ((fsaeadPubTargetIface ℓ Pt).dom g).denote),
      hp.H ((fsaeadPubWireBij ℓ Pt).ansBack g x <$>
          (OracleSpec.query (spec := unifSpec + FsPubG Pt ℓ) (.inr ((fsaeadPubWireBij ℓ Pt).toQ g x)) :
            OracleComp (unifSpec + FsPubG Pt ℓ) _))
        (fun r => ∃ y, (fsaeadPubWireBij ℓ Pt).ansBack g x y = r ∧
          fsWF_pub Pt ℓ w q ((fsaeadPubWireBij ℓ Pt).toQ g x) y) :=
    fun g x => hp.map_exists _ (statefulHoare_chal hFit _)
  have hTrChWF : ∀ (y : Option (ℕ × LCt)),
      (BitCodec.encode y).length ≤ 48 * ℓ + 2 ^ 24 →
      NatLeavesLt (2 ^ 58) ((fsaeadPubTargetIface ℓ Pt).cod .tr) (y.map ReductionDsl.lctV) →
      (∀ x, sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inl (.inl x)))))
        (Option.map (lctOfV (ℓ := ℓ) (Pt := Pt)) (Option.map (ReductionDsl.lctV (ℓ := ℓ) (Pt := Pt)) y))) ∧
      (∀ x, sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inl (.inr x)))))
        (Option.map (lctOfV (ℓ := ℓ) (Pt := Pt)) (Option.map (ReductionDsl.lctV (ℓ := ℓ) (Pt := Pt)) y))) :=
    fun y hlen hnat => by
      constructor <;> (
        intro x; rw [option_map_lctOfV_lctV y]
        exact sharedWF_fs_of_len_nat hWin hℓ hq32 hW _ _
          (by change (BitCodec.encode y).length ≤ _; dsimp only [fsHdrOfQ, fsAnsCap]; omega)
          (natLeavesLt_fsHdr _ _ (by simpa only [fsHdrOfQ, fsHdrAnsBackRaw, fsaeadPubWireBij] using hnat)))
  have hRecvOk : ∀ (pubPart : LibsignalMsgPublicPart), (BitCodec.encode pubPart).length ≤ sessQueryMaxFs ℓ n →
      (∀ (x : ((fsaeadPubTargetIface ℓ Pt).dom .dl).denote)
          (y : (FsPubG Pt ℓ).Range ((fsaeadPubWireBij ℓ Pt).toQ .dl x)),
          fsWF_pub Pt ℓ w q ((fsaeadPubWireBij ℓ Pt).toQ .dl x) y →
          ∀ p, sharedWF_fs Pt ℓ w n q (.inl (.inr p)) (match (fsaeadPubWireBij ℓ Pt).ansBack .dl x y with
            | none => none | some (.inl ()) => some .rejected
            | some (.inr (idx, none)) => some (.accepted idx none)
            | some (.inr (idx, some m)) =>
              some (.accepted idx (some (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pubPart), m))))) ∧
      (∀ (x : ((fsaeadPubTargetIface ℓ Pt).dom .ij).denote)
          (y : (FsPubG Pt ℓ).Range ((fsaeadPubWireBij ℓ Pt).toQ .ij x)),
          fsWF_pub Pt ℓ w q ((fsaeadPubWireBij ℓ Pt).toQ .ij x) y →
          ∀ p, sharedWF_fs Pt ℓ w n q (.inr p) (match (fsaeadPubWireBij ℓ Pt).ansBack .ij x y with
            | none => none | some (.inl ()) => some .rejected
            | some (.inr (idx, none)) => some (.accepted idx none)
            | some (.inr (idx, some m)) =>
              some (.accepted idx (some (lpubOfV (ℓ := ℓ) (Pt := Pt) (lpubV pubPart), m))))) := by
    intro pubPart hPubLen
    constructor <;> (
      intro x y ⟨_, _, hnat⟩ p
      rcases y with _ | (_ | ⟨idx, _ | m⟩)
      · exact sharedWF_fs_default ℓ w n q _
      · first | exact hRecvRej.1 p | exact hRecvRej.2 p
      · have hidx58 : idx < 2 ^ 58 := (hnat _ _ rfl).1
        have hilen := encode_nat_lt_two_pow hidx58
        refine sharedWF_fs_of_len_nat hWin hℓ hq32 hW _ _ ?_ (natLeavesLt_fsHdr _ _ ⟨hidx58, trivial⟩)
        change (true :: BitCodec.encode (some (idx, (none : Option (LibsignalMsgPublicPart × Plain ℓ))))).length ≤ _
        rw [List.length_cons, encode_option_some_len, encode_prod_len, encode_option_none_len]
        dsimp only [fsHdrOfQ, fsAnsCap]; omega
      · have hidx58 : idx < 2 ^ 58 := (hnat _ _ rfl).1
        have hilen := encode_nat_lt_two_pow hidx58
        dsimp only [fsaeadPubWireBij, Option.map, ReductionDsl.fsRrEnc, id]; rw [lpubOfV_lpubV]
        refine sharedWF_fs_of_len_nat hWin hℓ hq32 hW _ _ ?_
          (natLeavesLt_fsHdr _ _ ⟨hidx58, ⟨trivial, trivial, trivial,
            by rcases (lpubV (ℓ := ℓ) (Pt := Pt) pubPart).2.2.2 with _ | _ <;> trivial⟩, trivial⟩)
        change (true :: BitCodec.encode (some (idx, some (pubPart, m)))).length ≤ _
        rw [List.length_cons, encode_option_some_len, encode_prod_len, encode_option_some_len,
          encode_prod_len, encode_plain_len]
        dsimp only [fsHdrOfQ, fsAnsCap, sessQueryMaxFs] at hPubLen ⊢; omega)
  refine cpcEval_env2 hp M ?_; dsimp only [fsPubRedAtomic, compilePureRed, pubRedProg, pubHandle]
  rcases t with (((((⟨a, pm⟩ | ⟨a, pm0, pm1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · refine goInl hp M (cpc_bind hp M (cpc_query hp M fun _ hqv => by subst hqv; exact hChalQ .tr _)
      fun _ hr => cpc_ret hp M (by
        obtain ⟨y, hyEq, _, hlen, hnat⟩ := hr
        subst hyEq; unfold cpeEval envCons envNil; exact (hTrChWF y hlen (hnat .tr _ rfl)).1 _))
  · refine goInr hp M (goInl hp M (cpc_bind hp M (cpc_query hp M fun _ hqv => by subst hqv; exact hChalQ .ch _)
      fun _ hr => cpc_ret hp M (by
        obtain ⟨y, hyEq, _, hlen, hnat⟩ := hr
        subst hyEq; unfold cpeEval envCons envNil; exact (hTrChWF y hlen (hnat .ch _ rfl)).2 _)))
  · refine goInr hp M (goInr hp M (goInl hp M (cpc_bind hp M (cpc_query hp M fun _ _ => hChalQ .cs ())
      fun _ ⟨y, hyEq, _, hlen, hnat⟩ => cpc_ret hp M ?_)))
    subst hyEq; unfold cpeEval envCons envNil
    change sharedWF_fs Pt ℓ w n q (.inl (.inl (.inl (.inr ()))))
      (Option.map ReductionDsl.fsSendStOfV (Option.map ReductionDsl.fsSendStV y))
    refine sharedWF_fs_of_len_nat hWin hℓ hq32 hW _ _ ?_ (natLeavesLt_fsHdr _ _ ?_)
    · dsimp only [fsHdrOfQ, fsaeadPubWireBij, fsPubAnsCap, fsAnsCap] at hlen ⊢
      rcases y with _ | ⟨_, _⟩; exact hlen
      convert hlen using 2; simp [ReductionDsl.fsSendStOfV, ReductionDsl.fsSendStV]; rfl
    · have hn0 := hnat .cs () rfl; rcases y with _ | ⟨_, _⟩; exact trivial
      simpa [fsHdrOfQ, fsHdrAnsBackRaw, fsaeadPubWireBij, ReductionDsl.fsSendStOfV, ReductionDsl.fsSendStV] using hn0
  · refine goInr hp M (goInr hp M (goInr hp M (goInl hp M (cpc_bind hp M (cpc_query hp M fun _ _ => hChalQ .cr ())
      fun _ ⟨y, hyEq, _, hlen, hnat⟩ => cpc_ret hp M ?_))))
    subst hyEq; unfold cpeEval envCons envNil
    change sharedWF_fs Pt ℓ w n q (.inl (.inl (.inr ())))
      (Option.map (fun p => (ReductionDsl.fsSendStOfV p.1, ReductionDsl.fsRecvStOfV p.2))
        (Option.map (fun p => (ReductionDsl.fsSendStV p.1, ReductionDsl.fsRecvStV p.2)) y))
    refine sharedWF_fs_of_len_nat hWin hℓ hq32 hW _ _ ?_ (natLeavesLt_fsHdr _ _ ?_)
    · dsimp only [fsHdrOfQ, fsaeadPubWireBij, fsPubAnsCap, fsAnsCap] at hlen ⊢
      rcases y with _ | ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact hlen
      convert hlen using 2
      simp [ReductionDsl.fsSendStOfV, ReductionDsl.fsSendStV, ReductionDsl.fsRecvStOfV, ReductionDsl.fsRecvStV]; rfl
    · have hn0 := hnat .cr () rfl; rcases y with _ | ⟨⟨_, _⟩, ⟨_, _, _⟩⟩; exact trivial
      simpa [fsHdrOfQ, fsHdrAnsBackRaw, fsaeadPubWireBij, ReductionDsl.fsSendStOfV,
        ReductionDsl.fsSendStV, ReductionDsl.fsRecvStOfV, ReductionDsl.fsRecvStV] using hn0
  · refine goInr hp M (goInr hp M (goInr hp M (goInr hp M (goInl hp M
      (cpc_caseOpt hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons envNil; exact sharedWF_fs_default ℓ w n q _))
        fun pv hpv => ?_)))))
    obtain ⟨pubPart, hpubPart, rfl⟩ := hLPub c pv hpv
    have hPubLen : (BitCodec.encode pubPart).length ≤ sessQueryMaxFs ℓ n := by
      have hle1 := encode_lPubOf_le_encode_lct hpubPart; dsimp only [fsQueryFit] at ht
      have hle2 : (BitCodec.encode c.2).length ≤ (BitCodec.encode (Sum.inl (Sum.inr (a, c)) : (FsG Pt ℓ).Domain)).length := by
        simp only [encode_sum_inl_len, encode_sum_inr_len, encode_prod_len]; omega
      omega
    exact cpc_bind hp M (cpc_query hp M fun _ hqv => by subst hqv; exact hChalQ .dl _)
      fun _ hr => cpc_ret hp M (by
        obtain ⟨y, hyEq, hWFy⟩ := hr; subst hyEq; unfold cpeEval envCons envNil
        have h := (hRecvOk pubPart hPubLen).1 _ y hWFy (a, c)
        rcases y with _ | (_ | ⟨idx, _ | m⟩) <;> exact h)
  · refine goInr hp M (goInr hp M (goInr hp M (goInr hp M (goInr hp M
      (cpc_caseOpt hp M (fun _ => cpc_ret hp M (by
        unfold cpeEval envCons envNil; cases sR
        · exact hRecvRej.2 (a, c)
        · exact sharedWF_fs_default ℓ w n q _)) fun pv hpv => ?_)))))
    obtain ⟨pubPart, hpubPart, rfl⟩ := hLPub c pv hpv
    have hPubLen : (BitCodec.encode pubPart).length ≤ sessQueryMaxFs ℓ n := by
      have hle1 := encode_lPubOf_le_encode_lct hpubPart; dsimp only [fsQueryFit] at ht
      have hle2 : (BitCodec.encode c.2).length ≤ (BitCodec.encode (Sum.inr (a, c) : (FsG Pt ℓ).Domain)).length := by
        simp only [encode_sum_inr_len, encode_prod_len]; omega
      omega
    exact cpc_bind hp M (cpc_query hp M fun _ hqv => by subst hqv; exact hChalQ .ij _)
      fun _ hr => cpc_ret hp M (by
        obtain ⟨y, hyEq, hWFy⟩ := hr; subst hyEq; unfold cpeEval envCons envNil
        have h := (hRecvOk pubPart hPubLen).2 _ y hWFy (a, c)
        rcases y with _ | (_ | ⟨idx, _ | m⟩) <;> exact h)

private theorem slotSwSamp_base_post {Pt : Type} {ℓ : ℕ} {σ : Type}
    {WFit : ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop}
    {impl : QueryImpl (unifSpec + SlotG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif)
    (ρ : Env Γ) (C : Crypto) (encT : Pt → PublicKey) :
    (statefulHoare impl Inv).H ((Comp.sample (O := atomicFsOps ℓ Pt C encT)
      (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit : Comp _ _ Γ _).eval ρ)
      (fun _ => True) := by
  dsimp only [Comp.eval]
  exact statefulHoare_liftP hFit (slotOtccaTargetIface ℓ Pt) (slotOtccaTargetIface_fwdU ℓ Pt) _

section SlotSw
variable {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {σ : Type}
  {WFit : ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop}
  {impl : QueryImpl (unifSpec + SlotG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "SWSig" => saltWireSig Pt ℓ
local notation "SWOps" => saltWireOps C clampedProtoSignalCodec ℓ encT idOf 1
local notation "SWI" => slotOtccaIface C clampedProtoSignalCodec ℓ encT 1
local notation "SWM" => slotSwMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "HPS" => statefulHoare impl Inv

private theorem slotKeyOfC_post (hFit : ImplWFit WFit impl Inv) (q : ℕ) {Γ : List (Ty SWSig)}
    (ρ : cpcEnv (SWM).baseTy (.base .salt :: saltSlotStTy (Pt := Pt) ℓ :: Γ)) :
    (HPS).H (cpcEval SWM (slotKeyOfC C clampedProtoSignalCodec ℓ encT idOf 1 1 q) ρ) (fun _ => True) := by
  dsimp only [slotKeyOfC]
  refine cpc_caseOpt HPS SWM (fun _ => cpc_bind HPS SWM (P := fun _ => True)
      (cpc_sample HPS SWM fun _ _ => ?_) fun _ _ => cpc_ret HPS SWM trivial)
    (fun _ _ => cpc_ret HPS SWM trivial)
  dsimp only [slotSwMacroBundle, sampleMsgKeyComp, Comp.eval]
  have hL : ∀ {α : Type} (c : ProbComp α), (HPS).H ((slotOtccaTargetIface ℓ Pt).liftP c) (fun _ => True) :=
    fun c => statefulHoare_liftP hFit (slotOtccaTargetIface ℓ Pt) (slotOtccaTargetIface_fwdU ℓ Pt) c
  exact (HPS).hbind (hL _) fun _ _ => (HPS).hbind (hL _) fun _ _ =>
    (HPS).hbind (hL _) fun _ _ => (HPS).hpure (P := fun _ => True) _ trivial

private theorem slotSaltEncC_post [BitCodec Pt] [Inhabited Pt] {w : ℕ} (hw64 : 64 ≤ w)
    (hℓ : ℓ < 10 ^ 6) (hFit : ImplWFit (fsWF_slot Pt ℓ w) impl Inv) (b : Bool) (q : ℕ)
    (x : (ℕ × (Header Pt × LibsignalMsgPublicPart)) × Plain ℓ) {Γ : List (Ty SWSig)}
    (ρ : cpcEnv (SWM).baseTy (saltSlotStTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ)) :
    (HPS).H (cpcEval SWM (slotSaltEncC C clampedProtoSignalCodec ℓ encT idOf 1 1 b q) ρ)
      (fun res => fsWF_slot Pt ℓ w (.inl x) (res.1.map wireSaltCtOfV)) := by
  dsimp only [slotSaltEncC]
  refine cpc_ite HPS SWM (fun _ => cpc_ret HPS SWM (by unfold cpeEval; exact fsWF_slot_default ℓ w (.inl x)))
    fun _ => cpc_callC HPS SWM fun _ _ => cpc_bind HPS SWM (slotKeyOfC_post C encT idOf hFit q _)
      fun _ _ => cpc_ite HPS SWM
        (fun _ => cpc_bind HPS SWM (cpc_sample HPS SWM fun sv _ =>
          sampleIdealComp_post C encT HPS (fun b' => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b') .unit)
            (fun b' ρ' => slotSwSamp_base_post hFit b' ρ' C encT) sv) fun ct hct => cpc_ret HPS SWM (by
          cpe_simp [Option.map]; exact fsWF_slot_enc_of_ser_len hw64 hℓ x ct hct))
        (fun _ => cpc_ret HPS SWM (by
          cpe_simp [encKE, Option.map, slotSwMacroBundle, swOpMacro]
          erw [Expr.wkTop1_eval]; exact fsWF_slot_enc_of_ser_len hw64 hℓ x _ (aeadKEncExpr_ser_len_le C encT idOf _)))

private theorem otImplEncC_post [BitCodec Pt] [Inhabited Pt] {w : ℕ} (hw64 : 64 ≤ w)
    (hℓ : ℓ < 10 ^ 6) (hFit : ImplWFit (fsWF_slot Pt ℓ w) impl Inv)
    (x : (ℕ × (Header Pt × LibsignalMsgPublicPart)) × Plain ℓ) {Γ : List (Ty SWSig)}
    (ρ : cpcEnv (SWM).baseTy (ostTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ)) :
    (HPS).H (cpcEval SWM (otImplEncC C clampedProtoSignalCodec ℓ encT idOf 1 1) ρ)
      (fun res => fsWF_slot Pt ℓ w (.inl x) (res.1.map wireSaltCtOfV)) := by
  dsimp only [otImplEncC]
  refine cpc_ite HPS SWM (fun _ => cpc_ret HPS SWM (by unfold cpeEval; exact fsWF_slot_default ℓ w (.inl x)))
    fun _ => cpc_ite HPS SWM
      (fun _ => cpc_bind HPS SWM (cpc_sample HPS SWM fun sv _ =>
        sampleIdealComp_post C encT HPS (fun b' => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b') .unit)
          (fun b' ρ' => slotSwSamp_base_post hFit b' ρ' C encT) sv) fun ct hct => cpc_ret HPS SWM (by
        cpe_simp [Option.map]; exact fsWF_slot_enc_of_ser_len hw64 hℓ x ct hct))
      (fun _ => cpc_ret HPS SWM (by
        unfold cpeEval; unfold cpcEnv at *
        dsimp only [slotSwMacroBundle, swOpMacro, encRE, compilePureExpr, Expr.eval, Expr.v0,
          Expr.v1, Expr.v2, Expr.v3, mapPureVar, Env.get, any_env_get_zero, any_env_get_succ, Option.map] at ρ ⊢
        erw [Expr.wkTop1_eval]; exact fsWF_slot_enc_of_ser_len hw64 hℓ x _ (aeadREncExpr_ser_len_le C encT idOf _)))

private theorem slotSaltDecC_post (hFit : ImplWFit WFit impl Inv) (nf b : Bool) (q : ℕ)
    {Γ : List (Ty SWSig)}
    (ρ : cpcEnv (SWM).baseTy (saltSlotStTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)) :
    (HPS).H (cpcEval SWM (slotSaltDecC C clampedProtoSignalCodec ℓ encT idOf 1 1 nf b q) ρ) (fun _ => True) := by
  dsimp only [slotSaltDecC]
  exact cpc_ite HPS SWM (fun _ => cpc_ret HPS SWM trivial) fun _ =>
    cpc_ite HPS SWM (fun _ => cpc_ret HPS SWM trivial) fun _ => cpc_callC HPS SWM fun _ _ =>
      cpc_bind HPS SWM (slotKeyOfC_post C encT idOf hFit q _) fun _ _ => cpc_ret HPS SWM trivial

private theorem otImplDecC_post {Γ : List (Ty SWSig)}
    (ρ : cpcEnv (SWM).baseTy (ostTy (Pt := Pt) ℓ :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ)) :
    (HPS).H (cpcEval SWM (otImplDecC C clampedProtoSignalCodec ℓ encT idOf 1 1) ρ) (fun _ => True) := by
  dsimp only [otImplDecC]
  exact cpc_ite HPS SWM (fun _ => cpc_ret HPS SWM trivial) (fun _ => cpc_ret HPS SWM trivial)

private theorem slotRedHandleC_post [BitCodec Pt] [Inhabited Pt] {w : ℕ} (hw64 : 64 ≤ w)
    (hℓ : ℓ < 10 ^ 6) (hFit : ImplWFit (fsWF_slot Pt ℓ w) impl Inv) {slTy srTy : Ty SWSig} (kSlot : ℕ)
    (encL : ∀ {Γ}, Comp SWOps SWI (slTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) slTy))
    (decL : ∀ {Γ}, Comp SWOps SWI (slTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) slTy))
    (encR : ∀ {Γ}, Comp SWOps SWI (srTy :: .prod (slotAdTy Pt ℓ) (.base .plain) :: Γ) (.prod (.opt (lctTy Pt ℓ)) srTy))
    (decR : ∀ {Γ}, Comp SWOps SWI (srTy :: .prod (slotAdTy Pt ℓ) (lctTy Pt ℓ) :: Γ) (.prod (.opt (.base .plain)) srTy))
    (hEncL : ∀ x {Γ} (ρ : cpcEnv (SWM).baseTy _), (HPS).H (cpcEval SWM (encL (Γ := Γ)) ρ)
      (fun res => fsWF_slot Pt ℓ w (.inl x) (res.1.map wireSaltCtOfV)))
    (hDecL : ∀ {Γ} (ρ : cpcEnv (SWM).baseTy _), (HPS).H (cpcEval SWM (decL (Γ := Γ)) ρ) (fun _ => True))
    (hEncR : ∀ x {Γ} (ρ : cpcEnv (SWM).baseTy _), (HPS).H (cpcEval SWM (encR (Γ := Γ)) ρ)
      (fun res => fsWF_slot Pt ℓ w (.inl x) (res.1.map wireSaltCtOfV)))
    (hDecR : ∀ {Γ} (ρ : cpcEnv (SWM).baseTy _), (HPS).H (cpcEval SWM (decR (Γ := Γ)) ρ) (fun _ => True))
    (sR : (mapTy (SWM).baseTy (.prod (.tbl slTy) (.tbl srTy))).denote) (t : (SlotG Pt ℓ).Domain) :
    (HPS).H ((compilePureComp SWM (slotRedHandleC C clampedProtoSignalCodec ℓ encT idOf 1 1 kSlot
        encL decL encR decR)).eval (.cons sR (.cons ((slotOtccaCodec ℓ Pt).qenc t) .nil)))
      (fun ansSt => fsWF_slot Pt ℓ w t ((slotOtccaCodec ℓ Pt).rdec t ansSt.1)) := by
  let hp := HPS; let M := SWM; refine cpcEval_env2 hp M ?_; dsimp only [slotRedHandleC]
  rcases t with xEnc | xDec
  · refine goInl hp M ?_; dsimp only [slotRedEncC]
    refine cpc_ite hp M (fun _ => cpc_bind hp M (cpc_query hp M fun _ hqv => by
        subst hqv; cpe_simp [M, slotSwMacroBundle, slotOtccaTargetIface, Comp.eval]
        exact hp.map_exists _ (statefulHoare_chal hFit _))
      fun _ hr => cpc_ret hp M (by
        obtain ⟨y, rfl, _, hlen⟩ := hr
        cpe_simp [slotOtccaCodec]; refine fsWF_slot_of_len hw64 hℓ (.inl xEnc) _ ?_
        dsimp only [slotOtccaWireBij, fsSlotAnsCap] at hlen ⊢
        rcases y with _ | ⟨⟨ser, tag⟩, s⟩; exact hlen
        change (BitCodec.encode (Option.map wireSaltCtOfV (some ((ser, tag), ReductionDsl.salt32V s)))).length ≤ _
        simpa [ReductionDsl.wireSaltCtOfV, ReductionDsl.wireSaltCtV, salt32OfV_salt32V] using hlen))
      (fun _ => cpc_ite hp M
        (fun _ => cpc_callC hp M fun _ _ => cpc_bind hp M (hEncR xEnc _) fun _ hr =>
          cpc_ret hp M (by unfold cpeEval envCons; exact hr))
        (fun _ => cpc_callC hp M fun _ _ => cpc_bind hp M (hEncL xEnc _) fun _ hr =>
          cpc_ret hp M (by unfold cpeEval envCons; exact hr)))
  · refine goInr hp M ?_; dsimp only [slotRedDecC]
    refine cpc_ite hp M (fun _ => cpc_bind hp M (P := fun _ => True) (cpc_query hp M fun _ hqv => by
        subst hqv; cpe_simp [M, slotSwMacroBundle, slotOtccaTargetIface, Comp.eval]
        exact hp.map _ (fun _ _ => trivial) (statefulHoare_chal hFit _))
      fun r _ => cpc_ret hp M (by unfold cpeEval envCons envNil; exact fsWF_slot_dec_opt hw64 hℓ xDec r))
      (fun _ => cpc_ite hp M
        (fun _ => cpc_callC hp M fun _ _ => cpc_bind hp M (hDecR _) fun r _ =>
          cpc_ret hp M (by unfold cpeEval envCons; exact fsWF_slot_dec_opt hw64 hℓ xDec r.1))
        (fun _ => cpc_callC hp M fun _ _ => cpc_bind hp M (hDecL _) fun r _ =>
          cpc_ret hp M (by unfold cpeEval envCons; exact fsWF_slot_dec_opt hw64 hℓ xDec r.1)))

end SlotSw

private theorem slotBoundedWitness_dslRedWFit {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] {ℓ w qR : ℕ} {C : Crypto} {encT : Pt → PublicKey} :
    DslRedWFit (fsWF_slot Pt ℓ w) (fsWF_slot Pt ℓ w) (fun _ => True) qR
      (⟨.unit, .ret (.pair .unit .unit), .ret (.pair (.inl .none) .unit), .ret (.bool false)⟩ :
        CostedReduction (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) (SlotG Pt ℓ)
          (slotOtccaCodec ℓ Pt) .unit .unit .bool .bool) :=
  dslRedWFit_of_hoare (fsWF_slot_default ℓ w)
    (fun {σ impl Inv} _ => (statefulHoare impl Inv).hpure _ trivial)
    (fun {σ impl Inv} _ t _ _ => (statefulHoare impl Inv).hpure _ (by
      rcases t with _ | _ <;> exact fsWF_slot_default ℓ w _))

/-- **`slotSaltRed` pure-DSL step-`WF` (`DslRedWFit`)** at `fsWF_slot`. -/
theorem slotSaltRed_dslRedWFit {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (qR m : ℕ) :
    DslRedWFit (fsWF_slot Pt ℓ w) (fsWF_slot Pt ℓ w) (fun _ => True) qR
      ((fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) qR).slotSaltRed m) := by
  dsimp only [fsCostedRedsInst]; split_ifs with hg
  · refine dslRedWFit_of_hoare (fsWF_slot_default ℓ w) (fun {σ impl Inv} hFit => ?_)
      (fun {σ impl Inv} hFit t _ sR => slotRedHandleC_post C encT (idsOf idA idB) hw64 hℓ hFit (m / 2)
        (otImplEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1)
        (otImplDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false qR)
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false false qR)
        (fun x _ ρ => otImplEncC_post C encT (idsOf idA idB) hw64 hℓ hFit x ρ)
        (fun ρ => otImplDecC_post C encT (idsOf idA idB) ρ)
        (fun x _ ρ => slotSaltEncC_post C encT (idsOf idA idB) hw64 hℓ hFit false qR x ρ)
        (fun ρ => slotSaltDecC_post C encT (idsOf idA idB) hFit false false qR ρ) sR t)
    let hpH := statefulHoare impl Inv; let M := slotSwMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)
    refine cpcEval_env1 hpH M ?_; dsimp only [fsSlotSaltRedAtomic, compilePureRed, slotSaltRedProg, slotSaltInitC]
    exact cpc_bind hpH M (cpc_sample hpH M fun _ _ => slotSwSamp_base_post hFit .bv256 _ C encT) fun _ _ =>
      cpc_bind hpH M (cpc_iter_inv hpH M (P := fun _ => True) trivial fun _ _ =>
        cpc_bind hpH M (cpc_sample hpH M fun _ _ => slotSwSamp_base_post hFit .bv256 _ C encT)
          fun _ _ => cpc_ret hpH M trivial) fun _ _ => cpc_ret hpH M trivial
  · exact slotBoundedWitness_dslRedWFit

/-- **`slotWireRed` pure-DSL step-`WF` (`DslRedWFit`)** at `fsWF_slot`. -/
theorem slotWireRed_dslRedWFit {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (qR m : ℕ) :
    DslRedWFit (fsWF_slot Pt ℓ w) (fsWF_slot Pt ℓ w) (fun _ => True) qR
      ((fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) qR).slotWireRed m) := by
  dsimp only [fsCostedRedsInst]; split_ifs with hg
  · exact dslRedWFit_of_hoare (fsWF_slot_default ℓ w)
      (fun {σ impl Inv} _ => (statefulHoare impl Inv).hpure _ trivial)
      (fun {σ impl Inv} hFit t _ sR => slotRedHandleC_post C encT (idsOf idA idB) hw64 hℓ hFit (m / 2)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false qR)
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true false qR)
        (slotSaltEncC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 true qR)
        (slotSaltDecC C clampedProtoSignalCodec ℓ encT (idsOf idA idB) 1 1 false true qR)
        (fun x _ ρ => slotSaltEncC_post C encT (idsOf idA idB) hw64 hℓ hFit false qR x ρ)
        (fun ρ => slotSaltDecC_post C encT (idsOf idA idB) hFit true false qR ρ)
        (fun x _ ρ => slotSaltEncC_post C encT (idsOf idA idB) hw64 hℓ hFit true qR x ρ)
        (fun ρ => slotSaltDecC_post C encT (idsOf idA idB) hFit false true qR ρ) sR t)
  · exact slotBoundedWitness_dslRedWFit

/-- **`lSaltRed` pure-DSL step-`WF` (`DslRedWFit`)** at `fsWF_slot` over `SaltPrfG`. -/
theorem lSaltRed_dslRedWFit {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (qR : ℕ) :
    DslRedWFit (fun (_ : SaltPrfG.Domain) _ => True) (fsWF_slot Pt ℓ w) (fun _ => True) qR
      (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) qR).lSaltRed := by
  dsimp only [fsCostedRedsInst]; simp only [hℓ, ↓reduceIte]
  refine dslRedWFit_of_hoare (fsWF_slot_default ℓ w) (fun {σ impl Inv} hFit => ?_) (fun {σ impl Inv} hFit t _ sR => ?_)
  · let hpH := statefulHoare impl Inv; let M := lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)
    refine cpcEval_env1 hpH M ?_; dsimp only [fsLSaltRedAtomic, compilePureRed, lSaltRedProg, lSaltInitC]
    exact cpc_bind hpH M (cpc_sample hpH M fun _ _ => by
      dsimp only [M, lSaltMacroBundle, Comp.eval]
      exact statefulHoare_liftP hFit (saltPrfTargetIface ℓ Pt) (saltPrfTargetIface_fwdU ℓ Pt) _)
      fun _ _ => cpc_ret hpH M trivial
  · let hpH := statefulHoare impl Inv; let M := lSaltMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)
    refine cpcEval_env2 hpH M ?_; dsimp only [fsLSaltRedAtomic, compilePureRed, lSaltRedProg]
    have hChal : ∀ {Δ} {e : Expr _ Δ _} {ρ' : cpcEnv M.baseTy Δ}, hpH.H (cpcEval M (.query () e) ρ') (fun _ => True) :=
      cpc_query hpH M fun _ hqv => by
        subst hqv; dsimp only [M, lSaltMacroBundle, saltPrfTargetIface, Comp.eval]
        exact hpH.map _ (fun _ _ => trivial) (statefulHoare_chal hFit _)
    rcases t with xEnc | xDec
    · refine goInl hpH M ?_; dsimp only [lSaltEncC]
      refine cpc_ite hpH M (fun _ => cpc_ret hpH M (by unfold cpeEval envCons envNil; exact fsWF_slot_default ℓ w (.inl xEnc)))
        fun _ => cpc_bind hpH M hChal fun _ _ => cpc_ite hpH M
          (fun _ => cpc_bind hpH M (cpc_sample hpH M fun sv _ => sampleIdealComp_post C encT hpH
              (fun b' => Comp.sample (I := saltPrfTargetIface ℓ Pt) (.base b') .unit)
              (fun _ _ => by dsimp only [Comp.eval]; exact statefulHoare_liftP hFit _ (saltPrfTargetIface_fwdU ℓ Pt) _) sv)
            fun ct hct => cpc_ret hpH M (by cpe_simp [slotOtccaCodec, Option.map]; exact fsWF_slot_enc_of_ser_len hw64 hℓ xEnc ct hct))
          (fun _ => cpc_ret hpH M (by
            cpe_simp [encKE, slotOtccaCodec, Option.map, M, lSaltMacroBundle, swOpMacro]
            erw [Expr.wkTop1_eval]
            exact fsWF_slot_enc_of_ser_len hw64 hℓ xEnc _ (aeadKEncExpr_ser_len_le C encT (idsOf idA idB) _)))
    · refine goInr hpH M ?_; dsimp only [lSaltDecC]
      exact cpc_ite hpH M (fun _ => cpc_ret hpH M (by unfold cpeEval envCons envNil; exact fsWF_slot_default ℓ w (.inr xDec)))
        fun _ => cpc_bind hpH M hChal fun _ _ => cpc_ret hpH M (by
          cpe_simp [slotOtccaCodec]; exact fsWF_slot_dec_opt hw64 hℓ xDec _)

/-- **`lWireRed` pure-DSL step-`WF` (`DslRedWFit`)** at `fsWF_slot` over `wireGameFit` under
`slotQueryFit ℓ n`. -/
theorem lWireRed_dslRedWFit {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w n : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (qR : ℕ) :
    DslRedWFit (wireGameFit (lWire C protoSignalCodec ℓ)) (fsWF_slot Pt ℓ w) (slotQueryFit ℓ n) qR
      (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) qR).lWireRed := by
  dsimp only [fsCostedRedsInst]; simp only [hℓ, ↓reduceIte]
  refine dslRedWFit_of_hoare (fsWF_slot_default ℓ w) (fun {σ impl Inv} _ => (statefulHoare impl Inv).hpure _ trivial) ?_
  intro σ impl Inv hFit t ht sR
  let hpH := statefulHoare impl Inv; let M := lWireMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)
  refine cpcEval_env2 hpH M ?_; dsimp only [fsLWireRedAtomic, compilePureRed, lWireRedProg]
  rcases t with ⟨⟨iSlot, hdrPt, pubPart⟩, mPlain⟩ | xDec
  · refine goInl hpH M ?_; dsimp only [lWireEncC]
    refine cpc_ite hpH M (fun _ => cpc_ret hpH M (by unfold cpeEval envCons envNil; exact fsWF_slot_default ℓ w _))
      fun _ => cpc_callC hpH M fun _ _ => cpc_callC hpH M fun _ _ => cpc_callC hpH M fun _ _ =>
      cpc_ite hpH M (fun _ => cpc_ret hpH M (by unfold cpeEval envCons envNil; exact fsWF_slot_default ℓ w _)) fun _ =>
        cpc_bind hpH M (P := fun r => ∃ y : Option (List (BitVec 8) × BitVec 64), y = r ∧
          (BitCodec.encode y).length ≤
            1 + (528 + ((BitCodec.encode (lHeader encT iSlot hdrPt pubPart)).length + 8 * ℓ)) + 9 * ℓ + 2 ^ 18) ?_ ?_
    · refine cpc_query hpH M fun qv hqv => ?_
      have hqv_hdr : qv.2.1 = wireSignalHdrV (lHeader encT iSlot hdrPt pubPart) := by
        subst hqv; cpe_simp [hdrOfE, M, lWireMacroBundle, swOpMacro]
        erw [Expr.wkTop1_eval, lHeaderExpr_eval]; rfl
      have hqv_m : qv.2.2 = mPlain := by subst hqv; unfold cpeEval envCons envNil; rfl
      dsimp only [M, lWireMacroBundle, wireOtccaTargetIface, Comp.eval, Expr.eval, Env.get, env_get_zero]
      refine (hpH.map_exists _ (statefulHoare_chal hFit _)).mono fun r ⟨y, hfy, s₀', s₁', hout⟩ => ?_
      let y' : Option (List (BitVec 8) × BitVec 64) := y; refine ⟨y', hfy, ?_⟩
      change (y', s₁') ∈ support ((((lWire C protoSignalCodec ℓ).wireEncrypt + (lWire C protoSignalCodec ℓ).wireDecrypt)
        (.inl (fitBytesN 66 qv.1, wireSignalHdrOfV qv.2.1, qv.2.2))).run s₀') at hout
      rw [hqv_hdr, wireSignalHdrOfV_wireSignalHdrV, hqv_m] at hout
      have hShort := wireOtcca_shortAnsAt C ℓ (.inl (fitBytesN 66 qv.1, lHeader encT iSlot hdrPt pubPart, mPlain)) s₀' y' s₁' hout
      have hShortIff : ShortAnsAt (CryptoVerification.E2E.Abstract.WireGA ℓ) (wireAnsBudget ℓ)
          (.inl (fitBytesN 66 qv.1, lHeader encT iSlot hdrPt pubPart, mPlain)) y' ↔
          (BitCodec.encode y').length ≤
            1 + (BitCodec.encode (fitBytesN 66 qv.1, lHeader encT iSlot hdrPt pubPart, mPlain)).length + 9 * ℓ + 2 ^ 18 := by
        unfold ShortAnsAt wireAnsBudget
        change (false :: (BitCodec.encode (fitBytesN 66 qv.1, lHeader encT iSlot hdrPt pubPart, mPlain) ++ BitCodec.encode y')).length ≤
          (false :: BitCodec.encode (fitBytesN 66 qv.1, lHeader encT iSlot hdrPt pubPart, mPlain)).length +
          ((false :: BitCodec.encode (fitBytesN 66 qv.1, lHeader encT iSlot hdrPt pubPart, mPlain)).length + 9 * ℓ + 2 ^ 18) ↔ _
        simp only [List.length_cons, List.length_append]; omega
      rw [hShortIff, encode_prod_len, encode_prod_len, encode_serIds_len, encode_plain_len] at hShort; exact hShort
    · intro r ⟨y, hyEq, hyLen⟩; subst hyEq; refine cpc_ret hpH M ?_; cpe_simp [slotOtccaCodec]
      rcases y with _ | ⟨ser, tag⟩
      · exact fsWF_slot_default ℓ w _
      · refine fsWF_slot_of_len hw64 hℓ _ _ ?_
        dsimp only [slotOtccaWireBij, fsSlotAnsCap, OracleRangeCodec.codec]
        change (BitCodec.encode (some ((ser, tag), salt32OfV _))).length ≤ 48 * ℓ + 2 ^ 23
        rw [encode_option_some_len, encode_prod_len]; dsimp only; rw [encode_salt32_len]; rw [encode_option_some_len] at hyLen
        have hhdr_le : (BitCodec.encode (lHeader encT iSlot hdrPt pubPart)).length ≤ 328 + (BitCodec.encode pubPart).length := by
          have h1 : BitCodec.encode (lHeader encT iSlot hdrPt pubPart) = BitCodec.encode (CryptoGames.LibsignalSession.currentVersion,
            (hdrPt.2.map encT).getD CryptoGames.Ratchet.LibsignalInst.dummyKey, BitVec.ofNat 32 (iSlot - 1),
            pubPart.pn, pubPart.pqmsg, pubPart.addrs) := rfl
          have h2 : BitCodec.encode pubPart = BitCodec.encode (pubPart.pn, pubPart.pqmsg, pubPart.salt, pubPart.addrs) := rfl
          rw [h1, h2]; simp only [encode_prod_len, encode_bitvec_len, encode_publicKey_len, encode_salt32_len]; omega
        have hqSlot : (BitCodec.encode pubPart).length + 8 * ℓ ≤ 36 * ℓ + 2 ^ 20 + 3 * 2 ^ 16 := by
          dsimp only [slotQueryFit, sessSendMaxSlot] at ht
          have hsub : (BitCodec.encode pubPart).length + (BitCodec.encode mPlain).length ≤
              (BitCodec.encode (Sum.inl ((iSlot, (hdrPt, pubPart)), mPlain) : (SlotG Pt ℓ).Domain)).length := by
            simp only [encode_sum_inl_len, encode_prod_len]; omega
          rw [encode_plain_len] at hsub; omega
        bound_solve
  · refine goInr hpH M ?_; dsimp only [lWireDecC]
    exact cpc_ite hpH M (fun _ => cpc_ret hpH M (by unfold cpeEval envCons envNil; exact fsWF_slot_default ℓ w (.inr xDec)))
      fun _ => cpc_callC hpH M fun _ _ => cpc_callC hpH M fun _ _ => cpc_callC hpH M fun _ _ =>
      cpc_ite hpH M (fun _ => cpc_bind hpH M (P := fun _ => True) (cpc_query hpH M fun _ hqv => by
          subst hqv; dsimp only [M, lWireMacroBundle, wireOtccaTargetIface, Comp.eval]
          exact hpH.map _ (fun _ _ => trivial) (statefulHoare_chal hFit _))
        fun _ _ => cpc_ret hpH M (by cpe_simp [slotOtccaCodec]; exact fsWF_slot_dec_opt hw64 hℓ xDec _))
        (fun _ => cpc_ret hpH M (by unfold cpeEval envCons envNil; exact fsWF_slot_default ℓ w (.inr xDec)))

end OneStageDslWF

/-! ## 3. Shared Parametric 2-Stage `HybridCosted` Invariant & `Dsl2StepWF` / `Dsl2CoinStepWF` -/

section TwoStageDslWF

attribute [local irreducible] cpcEnv envNil envCons cpcEval cpeEval

private abbrev HybSig (Pt : Type) (ℓ : ℕ) : Sig :=
  fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt

private abbrev HybOps (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) : Ops (HybSig Pt ℓ) :=
  Ops.sum (CryptoGames.PRG.Costed.prgOps (S := HybSig Pt ℓ) (.prod .nat (.base .ss))
      (.prod (.base .ss) (.base .rs)) (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps (S := HybSig Pt ℓ) (.base .rs) (.prod .nat (.base .ad))
      (.base .ad) (.base .msg) (.base .ct) (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))

private abbrev HybHsTy (Pt : Type) (ℓ : ℕ) : Ty (HybSig Pt ℓ) :=
  hsTy (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)

private abbrev HybStTy (Pt : Type) (ℓ : ℕ) : Ty (HybSig Pt ℓ) :=
  stTy (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)

private abbrev HybStDen (Pt : Type) (ℓ : ℕ) : Type :=
  (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (HybStTy Pt ℓ)).denote

private def HybDslInv {Pt : Type} {ℓ : ℕ} (qR fuel : ℕ) (s : HybStDen Pt ℓ) : Prop :=
  s.1.1.1.1.2 ≤ qR - fuel ∧ s.1.1.1.2.2 ≤ 25001 * (qR - fuel) ∧ ∀ k, s.1.2.2.2.2 k = true → k ≤ s.1.1.1.2.2

private theorem hybDslInv_step_mono {Pt : Type} {ℓ : ℕ} {qR fuel' : ℕ} {s : HybStDen Pt ℓ}
    (h : HybDslInv qR (fuel' + 1) s) : HybDslInv qR fuel' s := by
  have hsub : qR - (fuel' + 1) ≤ qR - fuel' := Nat.sub_le_sub_left (Nat.le_succ fuel') qR
  exact ⟨h.1.trans hsub, h.2.1.trans (Nat.mul_le_mul_left 25001 hsub), h.2.2⟩

private abbrev HybWithSamp {Pt : Type} {ℓ : ℕ} {ι : Type} {T : OracleSpec.{0, 0} ι}
    (I₀ : Iface (HybSig Pt ℓ) T) : Iface (HybSig Pt ℓ) T :=
  I₀.withSamp (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

private abbrev HybSampM {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀ : Iface (HybSig Pt ℓ) T) (I : Iface (atomicSig ℓ Pt) T) :=
  ∀ s, Comp (atomicFsOps ℓ Pt C encT) I [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀.smp.sDom s)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀.smp.sTy s))

private abbrev HybQueryM {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I₀ : Iface (HybSig Pt ℓ) T) (I : Iface (atomicSig ℓ Pt) T) :=
  ∀ g, Comp (atomicFsOps ℓ Pt C encT) I [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀.dom g)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₀.cod g))

private def mkHybBundle {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₀ : Iface (HybSig Pt ℓ) T} {I : Iface (atomicSig ℓ Pt) T}
    (sampM : HybSampM C ℓ encT I₀ I) (queryM : HybQueryM C ℓ encT I₀ I) :
    PureMacroBundle (HybOps Pt C ℓ encT idOf) (atomicFsOps ℓ Pt C encT) I₀ I where
  baseTy := hybBaseTy; toDen := hybToDen; opMacro := hybOpMacro C ℓ encT idOf
  sampMacro := sampM; queryMacro := queryM

section HybCpe
variable {Pt : Type} {ℓ : ℕ}
  {O₀ : Ops (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)}
  {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec.{0, 0} ι}
  {I₀ : Iface (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) T}
  {I : Iface (atomicSig ℓ Pt) T} (M : PureMacroBundle O₀ O I₀ I)
  {Γ : List (Ty (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))}

section MkHS
variable {bE endE winE lfE : Expr O₀ Γ .bool} {lsE riE nkE : Expr O₀ Γ .nat}
  {caE : Expr O₀ Γ (.opt .nat)}
  {itE : Expr O₀ Γ (.list (recTy (CK := BitVec 256) (MK := BitVec 256)
    (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)))}
  {chE : Expr O₀ Γ (.list .nat)}
  {ktE : Expr O₀ Γ (.tbl (.opt (.base .rs)))} {ckE : Expr O₀ Γ (.opt (.base .ss))}
  {skE : Expr O₀ Γ (.tbl .bool)}

private theorem cpeEval_mkHS_ls {ρ : cpcEnv M.baseTy Γ} :
    (cpeEval M (mkHS bE lsE caE riE endE winE lfE itE chE nkE ktE ckE skE) ρ).1.1.1.2 = cpeEval M lsE ρ := by
  unfold cpeEval; rfl
private theorem cpeEval_mkHS_ri {ρ : cpcEnv M.baseTy Γ} :
    (cpeEval M (mkHS bE lsE caE riE endE winE lfE itE chE nkE ktE ckE skE) ρ).1.1.2.2 = cpeEval M riE ρ := by
  unfold cpeEval; rfl
private theorem cpeEval_mkHS_sk {ρ : cpcEnv M.baseTy Γ} :
    (cpeEval M (mkHS bE lsE caE riE endE winE lfE itE chE nkE ktE ckE skE) ρ).2.2.2.2 = cpeEval M skE ρ := by
  unfold cpeEval; rfl
private theorem cpeEval_rm_mkHS_ls {q : ℕ} {iE : Expr O₀ Γ .nat} {ρ : cpcEnv M.baseTy Γ} :
    (cpeEval M (removeFromTransitE q (mkHS bE lsE caE riE endE winE lfE itE chE nkE ktE ckE skE) iE) ρ).1.1.1.2 =
      cpeEval M lsE ρ := by unfold cpeEval; rfl
private theorem cpeEval_rm_mkHS_ri {q : ℕ} {iE : Expr O₀ Γ .nat} {ρ : cpcEnv M.baseTy Γ} :
    (cpeEval M (removeFromTransitE q (mkHS bE lsE caE riE endE winE lfE itE chE nkE ktE ckE skE) iE) ρ).1.1.2.2 =
      cpeEval M riE ρ := by unfold cpeEval; rfl
private theorem cpeEval_rm_mkHS_sk {q : ℕ} {iE : Expr O₀ Γ .nat} {ρ : cpcEnv M.baseTy Γ} :
    (cpeEval M (removeFromTransitE q (mkHS bE lsE caE riE endE winE lfE itE chE nkE ktE ckE skE) iE) ρ).2.2.2.2 =
      cpeEval M skE ρ := by unfold cpeEval; rfl
end MkHS

private theorem cpeEval_hsLastSent (e : Expr O₀ Γ (HybHsTy Pt ℓ)) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (hsLastSent e) ρ = (cpeEval M e ρ).1.1.1.2 := by unfold cpeEval; rfl
private theorem cpeEval_hsRecvIdx (e : Expr O₀ Γ (HybHsTy Pt ℓ)) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (hsRecvIdx e) ρ = (cpeEval M e ρ).1.1.2.2 := by unfold cpeEval; rfl
private theorem cpeEval_hsSkipped (e : Expr O₀ Γ (HybHsTy Pt ℓ)) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (hsSkipped e) ρ = (cpeEval M e ρ).2.2.2.2 := by unfold cpeEval; rfl
private theorem cpeEval_maxNatE (a b : Expr O₀ Γ .nat) (ρ : cpcEnv M.baseTy Γ) :
    cpeEval M (maxNatE a b) ρ = max (cpeEval M a ρ) (cpeEval M b ρ) := by
  let aN : ℕ := cpeEval M a ρ; let bN : ℕ := cpeEval M b ρ
  have : cpeEval M (maxNatE a b) ρ = if decide (aN < bN + 1) = true then bN else aN := by
    unfold aN bN cpeEval; rfl
  rw [this]
  by_cases h : aN < bN + 1
  · simp only [h, decide_true, ↓reduceIte]; exact (Nat.max_eq_right (by omega)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact (Nat.max_eq_left (by omega)).symm

end HybCpe

private theorem corrD_step_aux {α : Type} (b1 b2 : Bool) (optK : Option α) (acc2 : List (ℕ × α))
    {k : ℕ} (hlen : acc2.length ≤ k) (hall : ∀ x ∈ acc2, x.1 ≤ k) :
    let nxt := if b1 = true then if b2 = true then Option.casesOn optK acc2 (fun K => (k + 1, K) :: acc2) else acc2 else acc2
    nxt.length ≤ k + 1 ∧ ∀ x ∈ nxt, x.1 ≤ k + 1 := by
  cases b1 <;> cases b2 <;> cases optK
  all_goals try exact ⟨hlen.trans (Nat.le_succ _), fun x hx => (hall x hx).trans (Nat.le_succ _)⟩
  refine ⟨Nat.succ_le_succ hlen, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx'; exact le_rfl; exact (hall x hx').trans (Nat.le_succ _)

private theorem fsWF_pub_rr {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w q : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (t : (FsPubG Pt ℓ).Domain) (ht : (∃ x, t = .inl (.inr x)) ∨ ∃ x, t = .inr x)
    (i' : ℕ) (hi' : i' ≤ 25001 * fsQ q) (mOpt : Option (Plain ℓ)) :
    fsWF_pub Pt ℓ w q t ((fsaeadRatchetCodec ℓ Pt).rdec t (.inr (.inr (.inr (some (.inr (i', mOpt))))))) := by
  have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  have hi58 : i' < 2 ^ 58 := by bound_solve
  have hilen := encode_nat_lt_two_pow (by bound_solve : i' < 2 ^ 46)
  rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    refine fsWF_pub_of_len_nat hw64 hℓ hq32 _ _ ?_ (natLeavesLt_fsaeadPub _ _ (by rcases mOpt with _ | _ <;> exact ⟨hi58, trivial⟩)) <;>
    (rcases mOpt with _ | m
     · dsimp only [fsaeadPubWireBij, fsaeadRatchetCodec, ReductionDsl.fsRrDec, Option.map, fsPubAnsCap, id]
       change (true :: BitCodec.encode (some (i', (none : Option (Plain ℓ))))).length ≤ 9 * ℓ + 2 ^ 12
       simp only [List.length_cons, encode_option_some_len, encode_prod_len, encode_option_none_len]; omega
     · dsimp only [fsaeadPubWireBij, fsaeadRatchetCodec, ReductionDsl.fsRrDec, Option.map, fsPubAnsCap, id]
       change (true :: BitCodec.encode (some (i', some m))).length ≤ 9 * ℓ + 2 ^ 12
       simp only [List.length_cons, encode_option_some_len, encode_prod_len, encode_plain_len]; omega)

private theorem fsWF_pub_rejected {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w q : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (t : (FsPubG Pt ℓ).Domain) (ht : (∃ x, t = .inl (.inr x)) ∨ ∃ x, t = .inr x) :
    fsWF_pub Pt ℓ w q t ((fsaeadRatchetCodec ℓ Pt).rdec t (.inr (.inr (.inr (some (.inl ())))))) := by
  rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    refine fsWF_pub_of_len_nat hw64 hℓ hq32 _ _ ?_ (natLeavesLt_fsaeadPub _ _ trivial) <;>
    · dsimp only [fsaeadPubWireBij, fsaeadRatchetCodec, ReductionDsl.fsRrDec, Option.map, fsPubAnsCap]
      change ([true, false] : List Bool).length ≤ 9 * ℓ + 2 ^ 12; change 2 ≤ _; omega

private abbrev HybHSmp {Pt : Type} [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₀ : Iface (HybSig Pt ℓ) T} {I : Iface (atomicSig ℓ Pt) T}
    (hp : HoarePost T) (sampM : HybSampM C ℓ encT (HybWithSamp I₀) I) : Prop :=
  ∀ (s : UniformSamplerTag Bool) (sv : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ((HybWithSamp I₀).smp.sDom (.inr s))).denote),
    hp.H ((sampM (.inr s)).eval (.cons sv .nil)) (fun _ => True)

section HybPosts
variable {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} (C : Crypto) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) {ι : Type} {T : OracleSpec.{0, 0} ι}
  {I₀ : Iface (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt) T}
  {I : Iface (atomicSig ℓ Pt) T}

local notation "LAead" => lAeadR C clampedProtoSignalCodec ℓ encT idOf
local notation "LPrg" => lChainPRG C.F
local notation "HB" => hybBaseTy (Pt := Pt) (ℓ := ℓ)

private theorem hyb_genUpTo_post (hp : HoarePost T) (sampM : HybSampM C ℓ encT (HybWithSamp I₀) I)
    (queryM : HybQueryM C ℓ encT (HybWithSamp I₀) I) (hsmp : HybHSmp C ℓ encT hp sampM) (jPos : ℕ)
    {Γ : List (Ty (HybSig Pt ℓ))} (arg : (mapTy HB (.prod .nat (HybStTy Pt ℓ))).denote) (ρ : cpcEnv HB Γ) :
    let M := mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM
    hp.H (cpcEval M (genUpToBody LAead LPrg 1 1 maxForwardJumps jPos) (envCons M.baseTy arg ρ))
      (fun s' => s'.1.1 = arg.2.1.1 ∧ s'.1.2.2.2.2 = arg.2.1.2.2.2.2) := by
  intro M; rcases arg with ⟨_, _, _⟩; dsimp only [genUpToBody]
  have hSmp : ∀ {Δ t} {s : UniformSamplerTag Bool} {e : Expr _ Δ _} {ρ' : cpcEnv M.baseTy Δ}
      {k : Comp _ _ _ t},
      (∀ x, hp.H (cpcEval M k (envCons M.baseTy x ρ')) (fun _ => True)) →
      hp.H (cpcEval M (.bind (.sample (I := HybWithSamp I₀) (.inr s) e) k) ρ') (fun _ => True) :=
    fun hk => cpc_bind hp M (cpc_sample hp M fun sv _ => hsmp _ sv) fun x _ => hk x
  refine cpc_callC hp M fun _ _ => cpc_bind hp M (cpc_iter_inv hp M (P := fun _ => True) trivial
    fun _ _ => cpc_ite hp M (fun _ => by
      dsimp only [genStepKcBody]
      exact cpc_caseSum hp M
        (fun _ _ => cpc_ite hp M (fun _ => hSmp fun _ => cpc_ret hp M trivial) (fun _ => hSmp fun _ => cpc_ret hp M trivial))
        (fun _ _ => cpc_caseSum hp M (fun _ _ => cpc_ret hp M trivial) fun _ _ =>
          cpc_ite hp M (fun _ => hSmp fun _ => cpc_ret hp M trivial) (fun _ => cpc_ret hp M trivial)))
      (fun _ => cpc_ret hp M trivial)) fun _ _ => cpc_ret hp M (by unfold cpeEval envCons; exact ⟨rfl, rfl⟩)

private theorem hyb_senderKey_post (hp : HoarePost T) (sampM : HybSampM C ℓ encT (HybWithSamp I₀) I)
    (queryM : HybQueryM C ℓ encT (HybWithSamp I₀) I) (hsmp : HybHSmp C ℓ encT hp sampM) (qR : ℕ)
    {Γ : List (Ty (HybSig Pt ℓ))} (s : HybStDen Pt ℓ) (ρ : cpcEnv HB Γ) :
    let M := mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM
    hp.H (cpcEval M (senderKeyBody LAead LPrg 1 1 qR) (envCons M.baseTy s ρ)) (fun ws' => ws'.2.1 = s.1) := by
  intro M
  have hRev : ∀ {Γ'} (ρ' : cpcEnv M.baseTy Γ'),
      hp.H (cpcEval M (revealBody LAead LPrg 1 1) (envCons M.baseTy s ρ')) (fun ws' => ws'.2.1 = s.1) := fun ρ' => by
    dsimp only [revealBody]
    exact cpc_caseSum hp M
      (fun _ _ => cpc_bind hp M (cpc_sample hp M fun sv _ => hsmp _ sv) fun _ _ => cpc_ret hp M (by unfold cpeEval envCons; rfl))
      (fun _ _ => cpc_caseSum hp M (fun _ _ => cpc_ret hp M (by unfold cpeEval envCons; rfl))
        (fun _ _ => cpc_bind hp M (cpc_sample hp M fun sv _ => hsmp _ sv) fun _ _ => cpc_ret hp M (by unfold cpeEval envCons; rfl)))
  dsimp only [senderKeyBody]
  refine cpc_caseOpt hp M (fun _ => hRev ρ) fun _ _ => cpc_caseOpt hp M
    (fun _ => cpc_callC hp M fun s1 hs1 => by have : s1 = s := (by subst hs1; unfold cpeEval envCons; rfl); rw [this]; exact hRev _)
    (fun _ _ => by
      dsimp only [chainFromC, chainFromBody]
      exact cpc_bind hp M (P := fun _ => True) (cpc_callC hp M fun _ _ => cpc_bind hp M (P := fun _ => True)
        (cpc_iter_inv hp M (P := fun _ => True) trivial fun _ _ => cpc_ret hp M trivial) fun _ _ => cpc_ret hp M trivial)
        fun _ _ => cpc_ret hp M (by unfold cpeEval envCons; rfl))

private theorem hyb_corruptReceiverD_post (hp : HoarePost T) (sampM : HybSampM C ℓ encT I₀ I)
    (queryM : HybQueryM C ℓ encT I₀ I) (qR : ℕ) {Γ : List (Ty (HybSig Pt ℓ))}
    (st : (mapTy HB (HybHsTy Pt ℓ)).denote) (ρ : cpcEnv HB Γ) :
    let M := mkHybBundle C ℓ encT idOf sampM queryM
    hp.H (cpcEval M (corruptReceiverDBody LAead LPrg 1 1 maxForwardJumps qR) (envCons M.baseTy st ρ))
      (fun (D : List (ℕ × BitVec 256)) => D.length ≤ 25001 * qR ∧ ∀ x ∈ D, x.1 ≤ 25001 * qR) := by
  intro M; have hJ : maxForwardJumps + 1 = 25001 := rfl; dsimp only [corruptReceiverDBody]
  refine cpc_caseOpt hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact ⟨Nat.zero_le _, fun _ hx => nomatch hx⟩)) fun _ _ =>
    cpc_callC hp M fun _ _ => cpc_bind hp M (cpc_iter_step hp M
      (fun k (p : ℕ × List (ℕ × BitVec 256)) => p.1 = k ∧ p.2.length ≤ k ∧ ∀ x ∈ p.2, x.1 ≤ k)
      (by unfold cpeEval envCons; exact ⟨rfl, le_rfl, fun _ hx => nomatch hx⟩)
      fun k acc _ ⟨hk, hlen, hall⟩ => cpc_ret hp M (by
        rw [cpeEval_letE, cpeEval_pair]; dsimp only; refine ⟨by subst hk; unfold cpeEval envCons; rfl, ?_⟩
        rw [cpeEval_ite, cpeEval_ite, cpeEval_caseOpt]; subst hk; unfold cpeEval envCons
        exact corrD_step_aux _ _ _ acc.2 hlen hall))
      fun res hres => cpc_ret hp M (by cpe_simp []; rw [hJ] at hres; exact ⟨hres.2.1, hres.2.2⟩)

private theorem hyb_prependNewSkipped_post (hp : HoarePost T) (sampM : HybSampM C ℓ encT I₀ I)
    (queryM : HybQueryM C ℓ encT I₀ I) {Γ : List (Ty (HybSig Pt ℓ))} (iB i : ℕ) (skipped : ℕ → Bool)
    (hi : iB < i) (hsk : ∀ k, skipped k = true → k ≤ iB) (ρ : cpcEnv HB Γ) :
    let M := mkHybBundle C ℓ encT idOf sampM queryM
    hp.H (cpcEval M (prependNewSkippedBody LAead LPrg 1 1 maxForwardJumps) (envCons M.baseTy (iB, (i, skipped)) ρ))
      (fun (out : ℕ → Bool) => ∀ k, out k = true → k ≤ i) := by
  intro M; dsimp only [prependNewSkippedBody]
  refine cpc_callC hp M fun iV hiV => ?_
  have hiV_eq : iV = i := by subst hiV; unfold cpeEval envCons; rfl
  refine cpc_bind hp M (cpc_iter_inv hp M (P := fun (step : ℕ × (ℕ → Bool)) => ∀ k, step.2 k = true → k ≤ i)
    (by cpe_simp []; exact fun k hk => (hsk k hk).trans (by omega))
    fun step hstep => cpc_ret hp M (by
      cpe_simp []; rw [hiV_eq]
      by_cases hlt : step.1 < i
      · simp only [hlt, decide_true, ↓reduceIte]; intro k hk; by_cases heq : k = step.1
        · rw [heq]; exact Nat.le_of_lt hlt
        · simp [heq] at hk; exact hstep k hk
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact hstep))
    fun _ hstep => cpc_ret hp M (by unfold cpeEval envCons; exact hstep)

private theorem hyb_encIdx_post (hp : HoarePost T) (sampM : HybSampM C ℓ encT I₀ I) (queryM : HybQueryM C ℓ encT I₀ I)
    (mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (.base .ad)) → Comp (HybOps Pt C ℓ encT idOf) I₀ Δ (.base .ct))
    (hIdeal : ∀ {Δ : List (Ty (HybSig Pt ℓ))} (ia : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle C ℓ encT idOf sampM queryM) (sampleIdeal ia) ρ')
        (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23))
    (specialEnc : Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) → Comp (HybOps Pt C ℓ encT idOf) I₀ Δ (.base .ct)))
    (hSpecial : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ : List (Ty (HybSig Pt ℓ))} (iam : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle C ℓ encT idOf sampM queryM) (sEnc iam) ρ')
        (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23))
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy HB (.prod (.prod .nat (.prod (.base .ad) (.base .msg))) (HybHsTy Pt ℓ) : Ty (HybSig Pt ℓ))).denote)
    (ρ : cpcEnv HB Γ) :
    let M := mkHybBundle C ℓ encT idOf sampM queryM
    hp.H (cpcEval M (encIdxBody LAead LPrg 1 1 mSlot sampleIdeal specialEnc) (envCons M.baseTy arg ρ))
      (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23) := by
  intro M
  have hReal : ∀ {Δ} (ρ' : cpcEnv M.baseTy (.prod (.prod .nat (.prod (.base .ad) (.base .msg))) _ :: Δ)),
      hp.H (cpcEval M (Comp.caseOpt (Expr.tget (hsKeysT (.snd .v0)) (.sub (.fst (.fst .v0)) (.nat 1)))
        (sampleIdeal (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))))
        (.ret (aeadEncE LAead LPrg 1 1
          (.pair .v0 (.pair (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1)))) (.snd (.snd (.fst .v1)))))))) ρ')
        (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23) := fun ρ' =>
    cpc_caseOpt hp M (fun _ => hIdeal _ ρ') fun _ _ => cpc_ret hp M (by
      have hct : ∀ x, (BitCodec.encode (wireSaltCtOfV ((aeadREncExpr ℓ Pt C encT idOf).eval (.cons x .nil)))).length ≤ 48 * ℓ + 2 ^ 23 :=
        fun x => by rw [encode_wireSaltCtOfV_len]; have := aeadREncExpr_ser_len_le C encT idOf x; bound_solve
      exact Eq.trans_le (congrArg (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length) (cpeEval_op M (Sum.inr .enc) _ _)) (hct _))
  dsimp only [encIdxBody]; refine cpc_ite hp M (fun _ => hIdeal _ _) fun _ => ?_
  rcases hsp : specialEnc with _ | sEnc
  · exact hReal _
  · exact cpc_ite hp M (fun _ => hSpecial sEnc hsp _ _) (fun _ => hReal _)

private theorem hyb_decIdx_post (hp : HoarePost T) (M : PureMacroBundle (HybOps Pt C ℓ encT idOf) (atomicFsOps ℓ Pt C encT) I₀ I)
    (mSlot : ℕ)
    (specialDec : Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) → Comp (HybOps Pt C ℓ encT idOf) I₀ Δ (.opt (.base .msg))))
    (hSpecial : ∀ sDec, specialDec = some sDec → ∀ {Δ : List (Ty (HybSig Pt ℓ))} (iae : Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
      (ρ' : cpcEnv M.baseTy Δ), hp.H (cpcEval M (sDec iae) ρ') (fun _ => True))
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy M.baseTy (.prod (.prod (.opt (.base .msg)) (.prod .nat (.prod (.base .ad) (.base .ct)))) (HybHsTy Pt ℓ))).denote)
    (ρ : cpcEnv M.baseTy Γ) :
    hp.H (cpcEval M (decIdxBody LAead LPrg 1 1 mSlot specialDec) (envCons M.baseTy arg ρ)) (fun _ => True) := by
  dsimp only [decIdxBody]
  refine cpc_caseOpt hp M (fun _ => cpc_ite hp M (fun _ => cpc_ret hp M trivial) fun _ => ?_) (fun _ _ => cpc_ret hp M trivial)
  rcases hsp : specialDec with _ | sDec
  · exact cpc_ret hp M trivial
  · exact cpc_ite hp M (fun _ => hSpecial sDec hsp _ _) (fun _ => cpc_ret hp M trivial)

private theorem hyb_receive_post (hp : HoarePost T) (sampM : HybSampM C ℓ encT (HybWithSamp I₀) I)
    (queryM : HybQueryM C ℓ encT (HybWithSamp I₀) I) (hsmp : HybHSmp C ℓ encT hp sampM)
    (qR fuel' jPos mSlot : ℕ) (hqlt : fuel' < qR) (la : Bool)
    (specialDec : Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HybOps Pt C ℓ encT idOf) (HybWithSamp I₀) Δ (.opt (.base .msg))))
    (hSpecial : ∀ sDec, specialDec = some sDec → ∀ {Δ : List (Ty (HybSig Pt ℓ))}
      (iae : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM) (sDec iae) ρ') (fun _ => True))
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy HB (.prod (.prod (.opt (.base .msg)) (.prod (.base .ad) (.prod .nat (.base .ct)))) (HybStTy Pt ℓ) : Ty (HybSig Pt ℓ))).denote)
    (hInv : HybDslInv qR (fuel' + 1) arg.2) (ρ : cpcEnv HB Γ) :
    let M := mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM
    hp.H (cpcEval M (receiveBody LAead LPrg 1 1 maxForwardJumps jPos mSlot la specialDec) (envCons M.baseTy arg ρ))
      (fun (res : Option (ℕ × Plain ℓ) × HybStDen Pt ℓ) => match res.1 with
        | none => HybDslInv qR fuel' res.2
        | some (i', _) => i' ≤ 25001 * (qR - fuel') ∧ res.2.1.1.1.1.2 ≤ qR - fuel' ∧
            max res.2.1.1.1.2.2 i' ≤ 25001 * (qR - fuel') ∧ ∀ k, res.2.1.2.2.2.2 k = true → k ≤ max res.2.1.1.1.2.2 i') := by
  intro M; let iN : ℕ := arg.1.2.2.1; let s := arg.2; let lsN : ℕ := s.1.1.1.1.2; let riN : ℕ := s.1.1.1.2.2
  have hInv1 : lsN ≤ qR - (fuel' + 1) := hInv.1; have hInv2 : riN ≤ 25001 * (qR - (fuel' + 1)) := hInv.2.1
  have hInv3 : ∀ k, s.1.2.2.2.2 k = true → k ≤ riN := hInv.2.2; have hJ : maxForwardJumps = 25000 := rfl
  dsimp only [receiveBody]; refine cpc_ite hp M (fun hsk_hit => ?_) (fun _ => ?_)
  · have hi_le : iN ≤ riN := by
      unfold cpeEval envCons at hsk_hit
      dsimp only [skippedContainsE, hsSkipped, compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get, any_env_get_zero] at hsk_hit
      exact hInv3 iN hsk_hit
    refine cpc_bind hp M (P := fun _ => True) (cpc_callC hp M fun _ _ => hyb_decIdx_post C encT idOf hp M mSlot specialDec hSpecial _ _)
      fun _ _ => cpc_caseOpt hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact hybDslInv_step_mono hInv))
        fun _ _ => cpc_ret hp M (by
          cpe_simp [skippedRemoveE, skippedRemoveBody, withSkippedE, hsSkipped, callE]
          have hInv' := hybDslInv_step_mono hInv; have hmax : max riN iN = riN := Nat.max_eq_left hi_le
          refine ⟨hi_le.trans hInv'.2.1, hInv'.1, by show max riN iN ≤ _; rw [hmax]; exact hInv'.2.1, fun k hk => ?_⟩
          show k ≤ max riN iN; rw [hmax]; change (if k = iN then false else s.1.2.2.2.2 k) = true at hk
          by_cases hk_eq : k = iN; · simp [hk_eq] at hk
          · simp [hk_eq] at hk; exact hInv3 k hk)
  · refine cpc_ite hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact hybDslInv_step_mono hInv)) fun hwin => ?_
    have hi_bounds : riN + 1 ≤ iN ∧ iN ≤ riN + 25001 := by
      unfold cpeEval envCons at hwin
      dsimp only [orE, hsRecvIdx, compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get, any_env_get_zero] at hwin
      rw [hJ] at hwin
      have hwin' : (if decide (iN < riN + 1) = true then true else decide (25000 < iN - riN - 1)) = false := hwin
      by_cases h1 : iN < riN + 1
      · simp only [h1, decide_true, ↓reduceIte] at hwin'; cases hwin'
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hwin'
        rw [decide_eq_false_iff_not] at hwin'; omega
    refine cpc_ite hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact hybDslInv_step_mono hInv)) fun _ =>
      cpc_bind hp M (P := fun (s' : HybStDen Pt ℓ) => s'.1.1 = s.1.1 ∧ s'.1.2.2.2.2 = s.1.2.2.2.2)
        (cpc_callC hp M fun gArg hgArg => (hyb_genUpTo_post C encT idOf hp sampM queryM hsmp jPos gArg _).mono fun _ h => by
          have hg2 : gArg.2 = s := by rw [hgArg]; unfold cpeEval envCons; rfl
          rwa [hg2] at h)
        fun s' hs' => cpc_bind hp M (P := fun _ => True)
          (cpc_callC hp M fun _ _ => hyb_decIdx_post C encT idOf hp M mSlot specialDec hSpecial _ _) fun _ _ =>
          cpc_caseOpt hp M (fun _ => cpc_ret hp M (by
            cpe_simp []; exact hybDslInv_step_mono ⟨hs'.1 ▸ hInv.1, hs'.1 ▸ hInv.2.1, hs'.1 ▸ hs'.2 ▸ hInv.2.2⟩))
            fun _ _ => cpc_bind hp M (P := fun (out : ℕ → Bool) => ∀ k, out k = true → k ≤ iN)
              (cpc_callC hp M fun pArg hpArg => by
                have hp1 : pArg = (riN, (iN, s'.1.2.2.2.2)) := by rw [hpArg]; unfold cpeEval envCons; rfl
                rw [hp1]; exact hyb_prependNewSkipped_post C encT idOf hp sampM queryM riN iN s'.1.2.2.2.2
                  (by omega) (by rw [hs'.2]; exact hInv3) _)
              fun sk' hsk' => cpc_ret hp M (by
                cpe_simp [withSkippedE]
                have hi_cap : iN ≤ 25001 * (qR - fuel') := by
                  have hmul : 25001 * (qR - (fuel' + 1)) + 25001 = 25001 * (qR - (fuel' + 1) + 1) := by nat_ring
                  rw [show qR - (fuel' + 1) + 1 = qR - fuel' by omega] at hmul; omega
                let riN' : ℕ := s'.1.1.1.2.2
                have hmax_i : max riN' iN = iN := by
                  dsimp only [riN']; rw [congrArg (fun x => (x.1.2.2 : ℕ)) hs'.1]; exact Nat.max_eq_right (by omega)
                refine ⟨hi_cap, ?_, by show max riN' iN ≤ _; rw [hmax_i]; exact hi_cap,
                  fun k hk => by show k ≤ max riN' iN; rw [hmax_i]; exact hsk' k hk⟩
                show (s'.1.1.1.1.2 : ℕ) ≤ qR - fuel'; rw [congrArg (fun x => (x.1.1.2 : ℕ)) hs'.1]
                exact hInv1.trans (by omega))

private theorem hyb_resume_post [BitCodec Pt] [Inhabited Pt] {w q : ℕ} (hp : HoarePost T)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (sampM : HybSampM C ℓ encT (HybWithSamp I₀) I) (queryM : HybQueryM C ℓ encT (HybWithSamp I₀) I)
    (hsmp : HybHSmp C ℓ encT hp sampM) (la : Bool) (t : (FsPubG Pt ℓ).Domain) (s : HybStDen Pt ℓ)
    (hInv : ∃ f ≤ fsQ q, HybDslInv (fsQ q) f s) :
    let M := mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM
    hp.H ((compilePureComp M (hybResumeC LAead LPrg 1 1 maxForwardJumps (fsQ q) la)).eval (.cons s (.cons () (.cons () .nil))))
      (fun r => fsWF_pub Pt ℓ w q t ((fsaeadRatchetCodec ℓ Pt).rdec t r.1)) := by
  intro M; obtain ⟨f, _, hInvF⟩ := hInv; have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  refine cpcEval_env3 hp M ?_; dsimp only [hybResumeC, corruptReceiverResumeBody]
  refine cpc_ite hp M (fun _ => cpc_ret hp M (by
      cpe_simp [fsaeadRatchetCodec]; rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact fsWF_pub_default ℓ w q _))
    fun _ => cpc_bind hp M (hyb_senderKey_post C encT idOf hp sampM queryM hsmp (fsQ q) s _) fun ws' hws' =>
      cpc_bind hp M (P := fun _ => True)
        (cpc_caseOpt hp M (fun _ => cpc_ret hp M trivial) fun _ _ => cpc_caseOpt hp M (fun _ => cpc_ret hp M trivial) fun _ _ => by
          dsimp only [chainFromC, chainFromBody]
          exact cpc_callC hp M fun _ _ => cpc_bind hp M (P := fun _ => True)
            (cpc_iter_inv hp M (P := fun _ => True) trivial fun _ _ => cpc_ret hp M trivial) fun _ _ => cpc_ret hp M trivial)
        fun wB _ => cpc_bind hp M (P := fun (D : List (ℕ × BitVec 256)) => D.length ≤ 25001 * fsQ q ∧ ∀ x ∈ D, x.1 ≤ 25001 * fsQ q)
          (cpc_callC hp M fun stD _ => hyb_corruptReceiverD_post C encT idOf hp sampM queryM (fsQ q) stD _)
          fun D ⟨hDlen, hDmem⟩ => cpc_ret hp M (by
            cpe_simp [hsLastSent, hsRecvIdx]
            rcases t with (((((_ | _) | _) | ⟨⟩) | _) | _)
            · exact fsWF_pub_default ℓ w q _
            · exact fsWF_pub_default ℓ w q _
            · exact fsWF_pub_default ℓ w q _
            · have hls : (ws'.2.1.1.1.1.2 : ℕ) ≤ fsQ q := by rw [hws']; exact hInvF.1.trans (Nat.sub_le (fsQ q) f)
              have hri : (ws'.2.1.1.1.2.2 : ℕ) ≤ 25001 * fsQ q := by
                rw [hws']; exact hInvF.2.1.trans (Nat.mul_le_mul_left 25001 (Nat.sub_le (fsQ q) f))
              dsimp only [M, mkHybBundle, hybBaseTy, mapTy, Ty.denote] at ws' wB D hls hri ⊢
              dsimp only [fsaeadRatchetCodec, Option.map]
              have hls58 : ws'.2.1.1.1.1.2 < 2 ^ 58 := by bound_solve
              have hri58 : ws'.2.1.1.1.2.2 < 2 ^ 58 := by bound_solve
              have hD58 : ∀ p ∈ D, p.1 < 2 ^ 58 := fun ⟨idx, K⟩ hmem => by
                have := hDmem (idx, K) hmem; bound_solve
              refine fsWF_pub_of_len_nat hw64 hℓ hq32 (.inl (.inl (.inr ()))) _ ?_
                (natLeavesLt_fsaeadPub _ _ ⟨⟨trivial, hls58⟩, trivial, hri58, fun p hmem => ⟨hD58 p hmem, trivial⟩⟩)
              dsimp only [fsaeadPubWireBij, OracleRangeCodec.codec, fsPubAnsCap]
              change (BitCodec.encode (some (ReductionDsl.fsSendStOfV (ws'.1, ws'.2.1.1.1.1.2),
                ReductionDsl.fsRecvStOfV (wB, (ws'.2.1.1.1.2.2, D))))).length ≤ 2 ^ 25 * (fsQ q + 1)
              rw [encode_option_some_len, encode_prod_len]; dsimp only [ReductionDsl.fsSendStOfV, ReductionDsl.fsRecvStOfV]
              rw [encode_ratchetSenderState, encode_ratchetReceiverState, encode_prod_len, encode_prod_len, encode_prod_len]
              dsimp only; rw [encode_bitvec_len, encode_bitvec_len]
              have hl1 := encode_nat_lt_two_pow (by bound_solve : ws'.2.1.1.1.1.2 < 2 ^ 31)
              have hl2 := encode_nat_lt_two_pow (by bound_solve : ws'.2.1.1.1.2.2 < 2 ^ 46)
              have hDl : (BitCodec.encode D).length ≤ 353 * D.length + 1 :=
                encode_list_len_le 352 D fun ⟨idx, K⟩ hmem => by
                  rw [encode_prod_len]; dsimp only; rw [encode_bitvec_len]
                  have := encode_nat_lt_two_pow (by have := hDmem (idx, K) hmem; bound_solve : idx < 2 ^ 46); omega
              have hDbound : 353 * D.length ≤ 8825353 * fsQ q := by
                have h1 := Nat.mul_le_mul_left 353 hDlen
                have h2 : 353 * (25001 * fsQ q) = 8825353 * fsQ q := by nat_ring
                omega
              bound_solve
            · exact fsWF_pub_default ℓ w q _
            · exact fsWF_pub_default ℓ w q _)

private theorem hyb_sendStep_post [BitCodec Pt] [Inhabited Pt] {w q : ℕ} (hp : HoarePost T)
    (sampM : HybSampM C ℓ encT (HybWithSamp I₀) I) (queryM : HybQueryM C ℓ encT (HybWithSamp I₀) I)
    (hsmp : HybHSmp C ℓ encT hp sampM) (jPos mSlot : ℕ)
    (sampleIdeal : ∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (.base .ad)) →
      Comp (HybOps Pt C ℓ encT idOf) (HybWithSamp I₀) Δ (.base .ct))
    (hIdeal : ∀ {Δ : List (Ty (HybSig Pt ℓ))} (ia : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM) (sampleIdeal ia) ρ')
        (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23))
    (specialEnc : Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HybOps Pt C ℓ encT idOf) (HybWithSamp I₀) Δ (.base .ct)))
    (hSpecialEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ : List (Ty (HybSig Pt ℓ))}
      (iam : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM) (sEnc iam) ρ')
        (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23))
    {fuel' : ℕ} {s : HybStDen Pt ℓ} (hInv : HybDslInv (fsQ q) (fuel' + 1) s)
    {Δ : List (Ty (HybSig Pt ℓ))} {u : Ty (HybSig Pt ℓ)}
    {ρ' : cpcEnv HB Δ} {t0 : (FsPubG Pt ℓ).Domain}
    {condE : Expr (HybOps Pt C ℓ encT idOf) (.prod u (HybStTy Pt ℓ) :: Δ) .bool}
    {gE : Expr (HybOps Pt C ℓ encT idOf) (.prod u (HybStTy Pt ℓ) :: Δ) (.prod .nat (HybStTy Pt ℓ))}
    {eE : Expr (HybOps Pt C ℓ encT idOf) (HybStTy Pt ℓ :: .prod u (HybStTy Pt ℓ) :: Δ)
      (.prod (.prod .nat (.prod (.base .ad) (.base .msg))) (HybHsTy Pt ℓ))}
    {retE : Expr (HybOps Pt C ℓ encT idOf) (.base .ct :: HybStTy Pt ℓ :: .prod u (HybStTy Pt ℓ) :: Δ)
      (.prod (.opt (.prod .nat (.base .ct))) (HybStTy Pt ℓ))}
    (ht0 : (∃ x, t0 = .inl (.inl (.inl (.inl (.inl x))))) ∨ ∃ x, t0 = .inl (.inl (.inl (.inl (.inr x)))))
    (x0 : (mapTy HB u).denote) :
    let M := mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM
    (cpeEval M gE (envCons M.baseTy (x0, s) ρ')).2 = s →
    (∀ (s' : HybStDen Pt ℓ) (ct : (mapTy M.baseTy (.base .ct)).denote),
      s'.1.1 = s.1.1 → s'.1.2.2.2.2 = s.1.2.2.2.2 → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23 →
      let r := cpeEval M retE (envCons M.baseTy ct (envCons M.baseTy s' (envCons M.baseTy (x0, s) ρ')))
      fsWF_pub Pt ℓ w q t0 ((fsaeadRatchetCodec ℓ Pt).rdec t0 (.inl r.1)) ∧ HybDslInv (fsQ q) fuel' r.2) →
    hp.H (cpcEval M (.ite condE (.ret (.pair .none (.snd .v0)))
        (.bind (.bind (.ret gE) (genUpToBody LAead LPrg 1 1 maxForwardJumps jPos))
          (.bind (.bind (.ret eE) (encIdxBody LAead LPrg 1 1 mSlot sampleIdeal specialEnc)) (.ret retE))))
        (envCons M.baseTy (x0, s) ρ'))
      (fun r => fsWF_pub Pt ℓ w q t0 ((fsaeadRatchetCodec ℓ Pt).rdec t0 (.inl r.1)) ∧ HybDslInv (fsQ q) fuel' r.2) := by
  intro M hg2 hRet
  exact cpc_ite hp M
    (fun _ => cpc_ret hp M (by
      unfold cpeEval envCons; rcases ht0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨fsWF_pub_default ℓ w q _, hybDslInv_step_mono hInv⟩))
    fun _ => cpc_bind hp M (P := fun s' : HybStDen Pt ℓ => s'.1.1 = s.1.1 ∧ s'.1.2.2.2.2 = s.1.2.2.2.2)
      (cpc_callC hp M fun gArg hgArg => (hyb_genUpTo_post C encT idOf hp sampM queryM hsmp jPos gArg _).mono fun _ h => by
        rw [hgArg, hg2] at h; exact h)
      fun s' hs' => cpc_bind hp M (P := fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23)
        (cpc_callC hp M fun eArg _ => hyb_encIdx_post C encT idOf hp sampM queryM mSlot sampleIdeal hIdeal specialEnc hSpecialEnc eArg _)
        fun ct hct => cpc_ret hp M (hRet s' ct hs'.1 hs'.2 hct)

private theorem hyb_handlePre_post [BitCodec Pt] [Inhabited Pt] {w q : ℕ} (hp : HoarePost T)
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (sampM : HybSampM C ℓ encT (HybWithSamp I₀) I) (queryM : HybQueryM C ℓ encT (HybWithSamp I₀) I)
    (hsmp : HybHSmp C ℓ encT hp sampM) (jPos mSlot : ℕ) (la : Bool)
    (sampleIdeal : ∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (.base .ad)) →
      Comp (HybOps Pt C ℓ encT idOf) (HybWithSamp I₀) Δ (.base .ct))
    (hIdeal : ∀ {Δ : List (Ty (HybSig Pt ℓ))} (ia : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM) (sampleIdeal ia) ρ')
        (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23))
    (specialEnc : Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)) →
      Comp (HybOps Pt C ℓ encT idOf) (HybWithSamp I₀) Δ (.base .ct)))
    (hSpecialEnc : ∀ sEnc, specialEnc = some sEnc → ∀ {Δ : List (Ty (HybSig Pt ℓ))}
      (iam : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM) (sEnc iam) ρ')
        (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23))
    (specialDec : Option (∀ {Δ}, Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)) →
      Comp (HybOps Pt C ℓ encT idOf) (HybWithSamp I₀) Δ (.opt (.base .msg))))
    (hSpecialDec : ∀ sDec, specialDec = some sDec → ∀ {Δ : List (Ty (HybSig Pt ℓ))}
      (iae : Expr (HybOps Pt C ℓ encT idOf) Δ _) (ρ' : cpcEnv HB Δ),
      hp.H (cpcEval (mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM) (sDec iae) ρ') (fun _ => True))
    {fuel' : ℕ} (hqlt : fuel' < fsQ q) (t : (FsPubG Pt ℓ).Domain) (s : HybStDen Pt ℓ)
    (hInv : HybDslInv (fsQ q) (fuel' + 1) s) :
    let M := mkHybBundle (I₀ := HybWithSamp I₀) C ℓ encT idOf sampM queryM
    hp.H ((compilePureComp M (hybHandlePreC LAead LPrg 1 1 maxForwardJumps (fsQ q) jPos mSlot la
        sampleIdeal specialEnc specialDec)).eval (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil)))
      (fun res => match res with
        | .inl (ans, s') => fsWF_pub Pt ℓ w q t ((fsaeadRatchetCodec ℓ Pt).rdec t ans) ∧ HybDslInv (fsQ q) fuel' s'
        | .inr (_, _, s₁) => HybDslInv (fsQ q) (fuel' + 1) s₁) := by
  intro M; have hfsQ : fsQ q ≤ q + 2 := Nat.min_le_right _ _
  let lsN : ℕ := s.1.1.1.1.2; let riN : ℕ := s.1.1.1.2.2
  have hInv1 : lsN ≤ fsQ q - (fuel' + 1) := hInv.1; have hInv2 : riN ≤ 25001 * (fsQ q - (fuel' + 1)) := hInv.2.1
  refine cpcEval_env2 hp M ?_; dsimp only [hybHandlePreC]
  have hSendPost : ∀ (t : (FsPubG Pt ℓ).Domain)
      (ht : (∃ x, t = .inl (.inl (.inl (.inl (.inl x))))) ∨ ∃ x, t = .inl (.inl (.inl (.inl (.inr x)))))
      (ct : (mapTy M.baseTy (.base .ct)).denote) (s' : HybStDen Pt ℓ),
      s'.1.1 = s.1.1 → s'.1.2.2.2.2 = s.1.2.2.2.2 → (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23 →
      fsWF_pub Pt ℓ w q t ((fsaeadRatchetCodec ℓ Pt).rdec t (.inl (some (lsN + 1, ct)))) ∧
        lsN + 1 ≤ fsQ q - fuel' ∧ s'.1.1.1.2.2 ≤ 25001 * (fsQ q - fuel') ∧
        (∀ k, s'.1.2.2.2.2 k = true → k ≤ s'.1.1.1.2.2) := by
    intro t ht ct s' hs1 hs2 hct
    have hnext : lsN + 1 ≤ fsQ q - fuel' := (Nat.add_le_add_right hInv1 1).trans (by omega)
    have hls1_58 : lsN + 1 < 2 ^ 58 := by omega
    have hnlen := encode_nat_lt_two_pow (by omega : lsN + 1 < 2 ^ 31)
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> (
      dsimp only [fsaeadRatchetCodec, lctOfV, Option.map]
      exact ⟨fsWF_pub_of_len_nat hw64 hℓ hq32 _ _
        (by dsimp only [fsaeadPubWireBij, OracleRangeCodec.codec, fsPubAnsCap]
            rw [encode_option_some_len, encode_prod_len]; dsimp only; omega)
        (natLeavesLt_fsaeadPub _ _ ⟨hls1_58, ⟨⟨trivial, trivial⟩, trivial⟩⟩),
        hnext, by rw [hs1]; exact hInv2.trans (Nat.mul_le_mul_left 25001 (by omega)), by rw [hs1, hs2]; exact hInv.2.2⟩)
  rcases t with (((((⟨a, m⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩)
  · refine goInl hp M (cpc_bind hp M (cpc_callC hp M fun tArg htArg => ?_) fun _ hrs => cpc_ret hp M (by unfold cpeEval envCons envNil; exact hrs))
    have ht2 : tArg.2 = s := by rw [htArg]; unfold cpeEval envCons envNil; rfl
    rcases tArg with ⟨x0, _⟩; dsimp only at ht2; rw [ht2]; dsimp only [transmitBody]
    exact hyb_sendStep_post C encT idOf hp sampM queryM hsmp jPos mSlot sampleIdeal hIdeal specialEnc hSpecialEnc hInv
      (.inl ⟨_, rfl⟩) x0 (by unfold cpeEval envCons; rfl) fun s' ct hs1 hs2 hct => by
      cpe_simp [mkHS, hsB, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, hsLastSent]
      dsimp only [M, mkHybBundle, hybBaseTy, mapTy, Ty.denote] at s' ct hs1 hs2 ⊢
      exact hSendPost _ (.inl ⟨(a, m), rfl⟩) ct s' hs1 hs2 hct
  · refine goInr hp M (goInl hp M (cpc_bind hp M (cpc_callC hp M fun cArg hcArg => ?_) fun _ hrs => cpc_ret hp M (by unfold cpeEval envCons envNil; exact hrs)))
    have hc2 : cArg.2 = s := by rw [hcArg]; unfold cpeEval envCons envNil; rfl
    rcases cArg with ⟨x0, _⟩; dsimp only at hc2; rw [hc2]; dsimp only [challengeBody]
    exact hyb_sendStep_post C encT idOf hp sampM queryM hsmp jPos mSlot sampleIdeal hIdeal specialEnc hSpecialEnc hInv
      (.inr ⟨_, rfl⟩) x0 (by unfold cpeEval envCons; rfl) fun s' ct hs1 hs2 hct => by
      cpe_simp [mkHS, hsB, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped, hsLastSent]
      dsimp only [M, mkHybBundle, hybBaseTy, mapTy, Ty.denote] at s' ct hs1 hs2 ⊢
      exact hSendPost _ (.inr ⟨(a, m0, m1), rfl⟩) ct s' hs1 hs2 hct
  · refine goInr hp M (goInr hp M (goInl hp M (cpc_bind hp M (cpc_callC hp M fun sArg hsArg => ?_)
      fun _ hrs => cpc_ret hp M (by cpe_simp [fsaeadRatchetCodec]; exact hrs))))
    have hsEq : sArg = s := by rw [hsArg]; unfold cpeEval envCons envNil; rfl
    rw [hsEq]; dsimp only [corruptSenderBody]
    refine cpc_ite hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact ⟨fsWF_pub_default ℓ w q _, hybDslInv_step_mono hInv⟩)) fun _ =>
      cpc_ite hp M (fun _ => cpc_ret hp M (by
        rw [cpeEval_pair, cpeEval_pair]
        refine ⟨by rw [cpeEval_none]; exact fsWF_pub_default ℓ w q _,
          by rw [cpeEval_mkHS_ls]; cpe_simp [hsLastSent]; exact (hybDslInv_step_mono hInv).1,
          by rw [cpeEval_mkHS_ri]; cpe_simp [hsRecvIdx]; exact (hybDslInv_step_mono hInv).2.1,
          by rw [cpeEval_mkHS_sk, cpeEval_mkHS_ri]; cpe_simp [hsSkipped, hsRecvIdx]; exact (hybDslInv_step_mono hInv).2.2⟩))
        fun _ => cpc_bind hp M (hyb_senderKey_post C encT idOf hp sampM queryM hsmp (fsQ q) s _ : hp.H _ _) fun ws' hws' => cpc_ret hp M (by
          cpe_simp [mkHS, hsB, hsLastSent, hsCorrAt, hsRecvIdx, hsEnded, hsWin, hsLf, hsInTransit, hsChalls, hsNKeys, hsKeysT, hsCorrKey, hsSkipped]
          dsimp only [M, mkHybBundle, hybBaseTy, mapTy, Ty.denote] at ws' hws' ⊢; dsimp only [Option.map]
          have hls58 : lsN < 2 ^ 58 := by omega
          refine ⟨fsWF_pub_of_len_nat hw64 hℓ hq32 (.inl (.inl (.inl (.inr ())))) (some (ReductionDsl.fsSendStOfV (ws'.1, lsN))) ?_
            (natLeavesLt_fsaeadPub _ _ ⟨trivial, hls58⟩), by rw [hws']; exact hybDslInv_step_mono hInv⟩
          dsimp only [fsaeadPubWireBij, OracleRangeCodec.codec, fsPubAnsCap]
          rw [encode_option_some_len]; dsimp only [ReductionDsl.fsSendStOfV]
          rw [encode_ratchetSenderState, encode_prod_len, encode_bitvec_len]; dsimp only
          have := encode_nat_lt_two_pow (by omega : lsN < 2 ^ 31); omega)
  · exact goInr hp M (goInr hp M (goInr hp M (goInl hp M
      (cpc_ite hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons envNil; exact ⟨fsWF_pub_default ℓ w q _, hybDslInv_step_mono hInv⟩))
        (fun _ => cpc_ret hp M (by unfold cpeEval envCons envNil; exact hInv))))))
  · refine goInr hp M (goInr hp M (goInr hp M (goInr hp M (goInl hp M
      (cpc_bind hp M (cpc_callC hp M fun dArg hdArg => ?_) fun _ hrs =>
        cpc_ret hp M (by cpe_simp [fsaeadRatchetCodec]; exact hrs))))))
    have hd2 : dArg.2 = s := by rw [hdArg]; unfold cpeEval envCons envNil; rfl
    rcases dArg with ⟨_, _⟩; dsimp only at hd2; rw [hd2]; dsimp only [deliverBody]
    refine cpc_ite hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact ⟨fsWF_pub_default ℓ w q _, hybDslInv_step_mono hInv⟩)) fun _ =>
      cpc_caseOpt hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact ⟨fsWF_pub_default ℓ w q _, hybDslInv_step_mono hInv⟩)) fun _ _ =>
        cpc_bind hp M (cpc_callC hp M fun rArg hrArg => hyb_receive_post C encT idOf hp sampM queryM hsmp (fsQ q) fuel' jPos mSlot hqlt la specialDec hSpecialDec rArg (by rw [hrArg]; unfold cpeEval envCons; exact hInv) _)
          fun _ hrcv => cpc_caseOpt hp M
            (fun hnone => cpc_ret hp M (by
              rw [cpeEval_fst, cpeEval_v0] at hnone; rw [hnone] at hrcv; rw [cpeEval_pair, cpeEval_pair]
              exact ⟨by rw [cpeEval_some, cpeEval_inl, cpeEval_unit]; exact fsWF_pub_rejected hw64 hℓ hq32 _ (Or.inl ⟨(a, c), rfl⟩),
                by rw [cpeEval_mkHS_ls, cpeEval_hsLastSent, cpeEval_fst, cpeEval_snd, cpeEval_v0]; exact hrcv.1,
                by rw [cpeEval_mkHS_ri, cpeEval_hsRecvIdx, cpeEval_fst, cpeEval_snd, cpeEval_v0]; exact hrcv.2.1,
                by rw [cpeEval_mkHS_sk, cpeEval_mkHS_ri, cpeEval_hsSkipped, cpeEval_hsRecvIdx, cpeEval_fst, cpeEval_snd, cpeEval_v0]; exact hrcv.2.2⟩))
            (fun im hsome => cpc_ret hp M (by
              rw [cpeEval_fst, cpeEval_v0] at hsome; rw [hsome] at hrcv; obtain ⟨hi', hls', hmax', hsk'⟩ := hrcv
              rw [cpeEval_pair, cpeEval_pair]
              exact ⟨by rw [cpeEval_some, cpeEval_inr, cpeEval_pair, cpeEval_fst, cpeEval_v0]
                        exact fsWF_pub_rr hw64 hℓ hq32 _ (Or.inl ⟨(a, c), rfl⟩) im.1 (hi'.trans (Nat.mul_le_mul_left 25001 (by omega))) _,
                by rw [cpeEval_rm_mkHS_ls M, cpeEval_hsLastSent, cpeEval_fst, cpeEval_snd, cpeEval_v1]; exact hls',
                by rw [cpeEval_rm_mkHS_ri M, cpeEval_maxNatE, cpeEval_hsRecvIdx, cpeEval_fst, cpeEval_snd, cpeEval_v1, cpeEval_fst, cpeEval_v0]; exact hmax',
                by rw [cpeEval_rm_mkHS_sk M, cpeEval_rm_mkHS_ri M, cpeEval_maxNatE, cpeEval_hsSkipped, cpeEval_hsRecvIdx, cpeEval_fst, cpeEval_snd, cpeEval_v1, cpeEval_fst, cpeEval_v0]; exact hsk'⟩))
  · refine goInr hp M (goInr hp M (goInr hp M (goInr hp M (goInr hp M
      (cpc_bind hp M (cpc_callC hp M fun jArg hjArg => ?_) fun _ hrs =>
        cpc_ret hp M (by cpe_simp [fsaeadRatchetCodec]; exact hrs))))))
    have hj2 : jArg.2 = s := by rw [hjArg]; unfold cpeEval envCons envNil; rfl
    rcases jArg with ⟨_, _⟩; dsimp only at hj2; rw [hj2]; dsimp only [injectBody]
    refine cpc_ite hp M (fun _ => cpc_ret hp M (by unfold cpeEval envCons; exact ⟨fsWF_pub_default ℓ w q _, hybDslInv_step_mono hInv⟩)) fun _ =>
      cpc_bind hp M (cpc_callC hp M fun rArg hrArg => hyb_receive_post C encT idOf hp sampM queryM hsmp (fsQ q) fuel' jPos mSlot hqlt la specialDec hSpecialDec rArg (by rw [hrArg]; unfold cpeEval envCons; exact hInv) _)
        fun _ hrcv => cpc_caseOpt hp M
          (fun hnone => cpc_ret hp M (by
            rw [cpeEval_fst, cpeEval_v0] at hnone; rw [hnone] at hrcv; rw [cpeEval_pair]
            exact ⟨by rw [cpeEval_some, cpeEval_inl, cpeEval_unit]; exact fsWF_pub_rejected hw64 hℓ hq32 _ (Or.inr ⟨(a, c), rfl⟩),
              by rw [cpeEval_snd, cpeEval_v0]; exact hrcv⟩))
          (fun im hsome => cpc_ret hp M (by
            rw [cpeEval_fst, cpeEval_v0] at hsome; rw [hsome] at hrcv; obtain ⟨hi', hls', hmax', hsk'⟩ := hrcv
            rw [cpeEval_pair, cpeEval_pair]
            exact ⟨by rw [cpeEval_some, cpeEval_inr, cpeEval_pair, cpeEval_fst, cpeEval_v0]
                      exact fsWF_pub_rr hw64 hℓ hq32 _ (Or.inr ⟨(a, c), rfl⟩) im.1 (hi'.trans (Nat.mul_le_mul_left 25001 (by omega))) _,
              by rw [cpeEval_rm_mkHS_ls M, cpeEval_hsLastSent, cpeEval_fst, cpeEval_snd, cpeEval_v1]; exact hls',
              by rw [cpeEval_rm_mkHS_ri M, cpeEval_maxNatE, cpeEval_hsRecvIdx, cpeEval_fst, cpeEval_snd, cpeEval_v1, cpeEval_fst, cpeEval_v0]; exact hmax',
              by rw [cpeEval_rm_mkHS_sk M, cpeEval_rm_mkHS_ri M, cpeEval_maxNatE, cpeEval_hsSkipped, cpeEval_hsRecvIdx, cpeEval_fst, cpeEval_snd, cpeEval_v1, cpeEval_fst, cpeEval_v0]; exact hsk'⟩))

end HybPosts

section MultiMacroPosts
variable {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} {σ : Type}
  {WFit : ∀ t : (SlotG Pt ℓ).Domain, (SlotG Pt ℓ).Range t → Prop}
  {impl : QueryImpl (unifSpec + SlotG Pt ℓ) (StateT σ ProbComp)} {Inv : σ → Prop}
  (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "MM" => multiMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "HPM" => statefulHoare impl Inv

private theorem multiMacro_samp_post (hFit : ImplWFit WFit impl Inv)
    (s : UniformSamplerTag Bool) (sv : (mapTy (MM).baseTy _).denote) :
    (HPM).H (((MM).sampMacro (.inr s)).eval (.cons sv .nil)) (fun _ => True) := by
  rcases s with _ | _ | (_ | _) <;>
    (dsimp only [multiMacroBundle, Comp.eval]
     exact statefulHoare_liftP hFit (slotOtccaTargetIface ℓ Pt) (slotOtccaTargetIface_fwdU ℓ Pt) _)

private theorem multiMacro_ideal_post (hFit : ImplWFit WFit impl Inv) (_hℓ : ℓ < 10 ^ 6)
    {Δ : List (Ty (HybSig Pt ℓ))} (ia : Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
    (ρ' : cpcEnv (MM).baseTy Δ) :
    (HPM).H (cpcEval MM (Comp.sample (O := HybOps Pt C ℓ encT idOf)
        (I := Iface.withSamp (CryptoGames.OTCCA.Costed.otccaIface (S := HybSig Pt ℓ)
          (.prod .nat (.base .ad)) (.base .msg) (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
          (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia) ρ')
      (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23) :=
  cpc_sample HPM MM fun sv _ =>
    (sampleIdealComp_post C encT HPM (fun b' => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (.base b') .unit)
      (fun b' ρ'' => slotSwSamp_base_post hFit b' ρ'' C encT) sv).mono fun _ _ => by
        rw [encode_wireSaltCtOfV_len]; bound_solve

private theorem multiMacro_specialEnc_post [BitCodec Pt] [Inhabited Pt] {w : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hFit : ImplWFit (fsWF_slot Pt ℓ w) impl Inv) {Δ : List (Ty (HybSig Pt ℓ))}
    (iam : Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .msg)))
    (ρ' : cpcEnv (MM).baseTy Δ) :
    (HPM).H (cpcEval MM (otSpecialEncC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iam) ρ')
      (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23) := by
  let hp := HPM; let M := MM; dsimp only [otSpecialEncC]
  refine cpc_callC hp M fun _ _ => cpc_bind hp M (cpc_query hp M fun _ hqv => by
    subst hqv; dsimp only [M, multiMacroBundle, slotOtccaTargetIface, Comp.eval, Expr.eval, Env.get, env_get_zero, env_get_succ]
    exact hp.map_exists _ (statefulHoare_chal hFit _)) fun _ hr =>
    cpc_caseOpt hp M (fun _ => multiMacro_ideal_post C encT idOf hFit hℓ _ _) fun ct hsome => cpc_ret hp M (by
      unfold cpeEval envCons at hsome ⊢; dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get, env_get_zero] at hsome ⊢
      obtain ⟨y, rfl, _, hlen⟩ := hr; rcases y with _ | ⟨⟨ser, tag⟩, salt⟩
      · cases hsome
      · dsimp only [slotOtccaWireBij, OracleRangeCodec.codec, fsSlotAnsCap] at hlen; rw [encode_option_some_len] at hlen
        dsimp only [M, multiMacroBundle, hybBaseTy, mapTy, Ty.denote] at ct hsome ⊢; cases hsome
        rw [wireSaltCtOfV_wireSaltCtV]; bound_solve)

private theorem multiMacro_specialDec_post (hFit : ImplWFit WFit impl Inv)
    {Δ : List (Ty (HybSig Pt ℓ))}
    (iae : Expr (HybOps Pt C ℓ encT idOf) Δ (.prod (.prod .nat (.base .ad)) (.base .ct)))
    (ρ' : cpcEnv (MM).baseTy Δ) :
    (HPM).H (cpcEval MM (otSpecialDecC (lAeadR C clampedProtoSignalCodec ℓ encT idOf) (lChainPRG C.F) 1 1
        (lIdeal C clampedProtoSignalCodec ℓ encT) 1 iae) ρ') (fun _ => True) := by
  let hp := HPM; let M := MM; dsimp only [otSpecialDecC]
  exact cpc_query hp M fun _ hqv => by
    subst hqv; dsimp only [M, multiMacroBundle, slotOtccaTargetIface, Comp.eval]
    exact hp.map _ (fun _ _ => trivial) (statefulHoare_chal hFit _)

end MultiMacroPosts

private theorem multiRed_dsl2StepWF_core {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (la isAuth : Bool) :
    Dsl2StepWF (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) ()
      (if isAuth then (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).multiRedAuth la
       else (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).multiRed la) := by
  cases isAuth <;>
  · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [fsCostedRedsInst, guardTwoStageRed]; simp only [hℓ, ↓reduceIte]
    refine ⟨fsWF_pub_default ℓ w q, fun {σ impl Inv} hFit => ?_⟩
    let hp := statefulHoare impl Inv; let M := multiMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)
    refine ⟨HybDslInv (fsQ q), fun _ _ => True, ?_, ?_, ?_, ?_, ?_⟩
    · intro s₀ hs₀ p hp₀
      suffices hI : hp.H _ (fun (res : Unit × HybStDen Pt ℓ) => HybDslInv (fsQ q) (fsQ q) res.2) from hI.run s₀ hs₀ p hp₀
      dsimp only [fsMultiRedAtomic, fsMultiRedAuthAtomic, compilePureTwoStageRed, multiRedProg, multiRedAuthProg]
      exact cpcEval_env1 hp M (cpc_bind hp M
        (cpc_sample hp M fun sv _ => multiMacro_samp_post C encT (idsOf idA idB) hFit .bool sv) fun _ _ =>
        cpc_ret hp M (by cpe_simp [initHSE, mkHS]; exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ hk => Bool.noConfusion hk⟩))
    · intro _ _ _ hs _ hpCD
      dsimp only [fsMultiRedAtomic, fsMultiRedAuthAtomic, compilePureTwoStageRed, multiRedProg,
        multiRedAuthProg, hybChDoneC, compilePureComp, Comp.eval] at hpCD
      simp only [simulateQ_pure, StateT.run_pure, support_pure] at hpCD; subst hpCD; exact hs
    · intro _ _ s hs p hpFin
      suffices hF : hp.H _ (fun (_ : Bool) => True) from (hF.run s hs p hpFin).2
      dsimp only [fsMultiRedAtomic, fsMultiRedAuthAtomic, compilePureTwoStageRed, multiRedProg,
        multiRedAuthProg, hybFinishC, hybFinishAuthC]
      exact cpcEval_env3 hp M (cpc_ret hp M trivial)
    · intro fuel' hlt t _ sR s hsR hs p hpPre
      let mSlot := if la then fsQ q + (maxForwardJumps + 1) else fsQ q
      have hPre := (hyb_handlePre_post C encT (idsOf idA idB) hp hw64 hℓ hq32 M.sampMacro M.queryMacro
        (multiMacro_samp_post C encT (idsOf idA idB) hFit) mSlot mSlot la _
        (fun {Δ} ia ρ' => multiMacro_ideal_post C encT (idsOf idA idB) hFit hℓ ia ρ') _
        (fun _ hsp {Δ} iam ρ' => by cases hsp; exact multiMacro_specialEnc_post C encT (idsOf idA idB) hℓ hFit iam ρ') _
        (fun _ hsp {Δ} iae ρ' => by cases hsp; exact multiMacro_specialDec_post C encT (idsOf idA idB) hFit iae ρ')
        hlt t sR hsR).run s hs p hpPre
      refine ⟨hPre.2, ?_⟩; rcases hp1 : p.1 with ⟨ans, sR'⟩ | ⟨_, pv, sR₁⟩
      · rw [hp1] at hPre; exact hPre.1
      · rw [hp1] at hPre; intro r hr
        have hRes := (hyb_resume_post C encT (idsOf idA idB) hp hw64 hℓ hq32 M.sampMacro M.queryMacro
          (multiMacro_samp_post C encT (idsOf idA idB) hFit) la t sR₁ ⟨fuel' + 1, by omega, hPre.1⟩).run p.2 hPre.2 r hr
        exact ⟨hRes.1, trivial, hRes.2⟩
    · intro _ _ t _ _ _ _ hs _ hpPost
      dsimp only [fsMultiRedAtomic, fsMultiRedAuthAtomic, compilePureTwoStageRed, multiRedProg,
        multiRedAuthProg, hybHandlePostC, compilePureComp, Comp.eval, Expr.eval] at hpPost
      simp only [simulateQ_pure, StateT.run_pure, support_pure] at hpPost; subst hpPost
      exact ⟨by rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact fsWF_pub_default ℓ w q _, trivial, hs⟩

/-- **`multiRed` 2-stage pure-DSL step-`WF` (`Dsl2StepWF`)** at `fsWF_slot` / `fsWF_pub` (zero
`Function.Injective encT` dependency). -/
theorem multiRed_dsl2StepWF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (la : Bool) :
    Dsl2StepWF (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) ()
      ((fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).multiRed la) :=
  multiRed_dsl2StepWF_core hw64 hℓ hq32 C idA idB encT la false

/-- **`multiRedAuth` 2-stage pure-DSL step-`WF` (`Dsl2StepWF`)** at `fsWF_slot` / `fsWF_pub`
(zero `Function.Injective encT` dependency). -/
theorem multiRedAuth_dsl2StepWF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (la : Bool) :
    Dsl2StepWF (fsWF_slot Pt ℓ w) (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) ()
      ((fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).multiRedAuth la) :=
  multiRed_dsl2StepWF_core hw64 hℓ hq32 C idA idB encT la true

private theorem dummyTwoStageRed_dsl2CoinStepWF {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    {ℓ w q qR : ℕ} {O : Ops (atomicSig ℓ Pt)} (mt : BitVec 256 × BitVec 256) :
    Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) qR mt
      (dummyTwoStageRed (O := O) (I := coinOnlyBaseIface ℓ Pt) (G := FsPubG Pt ℓ)
        (C := fsaeadRatchetCodec ℓ Pt) (rIn := .prod BV256 BV256) (aIn := .unit) (aOut := .bool)
        (ch := .unit) (rIn2 := .unit) (out := .bool) .unit (.inl .none) .unit (.bool false)) where
  default_fit := fsWF_pub_default ℓ w q
  step_fit := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => trivial,
    fun _ _ t _ _ _ _ hres => by
      dsimp only [dummyTwoStageRed, Comp.eval, Expr.eval] at hres; simp only [support_pure] at hres; subst hres
      exact ⟨by rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact fsWF_pub_default ℓ w q _, trivial⟩,
    fun _ _ t _ _ _ _ hr => by
      dsimp only [dummyTwoStageRed, Comp.eval, Expr.eval] at hr; simp only [support_pure] at hr; subst hr
      exact ⟨by rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact fsWF_pub_default ℓ w q _, trivial⟩⟩

private theorem prgZeroMacro_ideal_post {Pt : Type} [DecidableEq Pt] {ℓ : ℕ} (_hℓ : ℓ < 10 ^ 6)
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {Δ : List (Ty (HybSig Pt ℓ))}
    (ia : Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (.base .ad)))
    (ρ' : cpcEnv (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf).baseTy Δ) :
    coinHoare.H (cpcEval (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf)
      (Comp.sample (O := HybOps Pt C ℓ encT idOf)
        (I := Iface.withSamp (Iface.withSamp (CryptoGames.PRG.Costed.prgIface (HybSig Pt ℓ))
          (CryptoGames.OTCCA.Costed.idealSamplers (S := HybSig Pt ℓ) (.prod .nat (.base .ad))
            (.base .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1))
          (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1)))
        (Sum.inl (Sum.inr ()) : (Empty ⊕ Unit) ⊕ UniformSamplerTag Bool) ia) ρ')
      (fun ct => (BitCodec.encode (wireSaltCtOfV ct)).length ≤ 48 * ℓ + 2 ^ 23) :=
  cpc_sample coinHoare (prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf) fun sv _ =>
    (sampleIdealComp_post C encT coinHoare (fun b' => Comp.sample (I := coinOnlyBaseIface ℓ Pt) (.base b') .unit)
      (fun _ _ => coinHoare_any _) sv).mono fun _ _ => by rw [encode_wireSaltCtOfV_len]; bound_solve

private theorem dsl2CoinStepWF_of_ite {P : Prop} [Decidable P]
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {ℓ w q qR : ℕ} {mt : BitVec 256 × BitVec 256}
    {C : Crypto} {encT : Pt → PublicKey}
    {R₁ R₂ : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt)
      (FsPubG Pt ℓ) (fsaeadRatchetCodec ℓ Pt) (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (h₁ : P → Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) qR mt R₁)
    (h₂ : ¬ P → Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) qR mt R₂) :
    Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) qR mt (if P then R₁ else R₂) := by
  by_cases hP : P <;> simp only [hP, ↓reduceIte]; exact h₁ hP; exact h₂ hP

private theorem prgRed_dsl2CoinStepWF_core {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (m : ℕ) (mt : BitVec 256 × BitVec 256) (isAuth : Bool) :
    Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) mt
      (if isAuth then (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).prgRedAuth m
       else (fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).prgRedZero m) := by
  cases isAuth <;>
  · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp only [fsCostedRedsInst, guardTwoStageRed]
    refine dsl2CoinStepWF_of_ite (fun _ => ?_) (fun _ => dummyTwoStageRed_dsl2CoinStepWF mt)
    refine ⟨fsWF_pub_default ℓ w q, ?_⟩; let M := prgZeroMacroBundle (Pt := Pt) C ℓ encT (idsOf idA idB)
    refine ⟨HybDslInv (fsQ q), fun _ _ => True, ?_, ?_, ?_⟩
    · intro p hp₀
      suffices hI : coinHoare.H _ (fun (res : Unit × HybStDen Pt ℓ) => HybDslInv (fsQ q) (fsQ q) res.2) from hI.run p hp₀
      dsimp only [fsPrgRedZeroAtomic, fsPrgRedAuthAtomic, compilePureTwoStageRed, prgRedZeroProg, prgRedAuthProg]
      exact cpcEval_env1 coinHoare M (cpc_bind coinHoare M (cpc_sample coinHoare M fun _ _ => coinHoare_any _) fun _ _ =>
        cpc_ret coinHoare M (by cpe_simp [initHSE, mkHS]; exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ hk => Bool.noConfusion hk⟩))
    · intro fuel' hlt t _ sR hsR res hres
      have hPre := (hyb_handlePre_post C encT (idsOf idA idB) coinHoare hw64 hℓ hq32 M.sampMacro M.queryMacro
        (fun _ _ => coinHoare_any _) (m / 2) 0 (isLookaheadHop m) _
        (fun {Δ} ia ρ' => prgZeroMacro_ideal_post hℓ C encT (idsOf idA idB) ia ρ')
        none (fun _ hsp => nomatch hsp) none (fun _ hsp => nomatch hsp) hlt t sR hsR).run res hres
      rcases res with ⟨_, _⟩ | ⟨_, _, sR₁⟩
      · exact hPre
      · exact fun r hr => ⟨(hyb_resume_post C encT (idsOf idA idB) coinHoare hw64 hℓ hq32 M.sampMacro M.queryMacro
          (fun _ _ => coinHoare_any _) (isLookaheadHop m) t sR₁ ⟨fuel' + 1, by omega, hPre⟩).run r hr, trivial⟩
    · intro _ _ t _ _ _ _ hr
      dsimp only [fsPrgRedZeroAtomic, fsPrgRedAuthAtomic, compilePureTwoStageRed, prgRedZeroProg,
        prgRedAuthProg, hybHandlePostC, compilePureComp, Comp.eval, Expr.eval] at hr
      simp only [support_pure] at hr; subst hr
      exact ⟨by rcases t with (((((_ | _) | _) | _) | _) | _) <;> exact fsWF_pub_default ℓ w q _, trivial⟩

/-- **`prgRedZero` 2-stage pure-DSL coin step-`WF` (`Dsl2CoinStepWF`)** at `fsWF_pub` (zero
`Function.Injective encT` dependency). -/
theorem prgRedZero_dsl2CoinStepWF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (m : ℕ) (mt : BitVec 256 × BitVec 256) :
    Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) mt
      (((fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).prgRedZero m)) :=
  prgRed_dsl2CoinStepWF_core hw64 hℓ hq32 C idA idB encT m mt false

/-- **`prgRedAuth` 2-stage pure-DSL coin step-`WF` (`Dsl2CoinStepWF`)** at `fsWF_pub` (zero
`Function.Injective encT` dependency). -/
theorem prgRedAuth_dsl2CoinStepWF {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    {ℓ w q : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (C : Crypto) (idA idB : IdentityKey) (encT : Pt → PublicKey) (m : ℕ) (mt : BitVec 256 × BitVec 256) :
    Dsl2CoinStepWF (fsWF_pub Pt ℓ w q) (fun _ => True) (fsQ q) mt
      (((fsCostedRedsInst C protoSignalCodec ℓ encT (idsOf idA idB) (fsQ q)).prgRedAuth m)) :=
  prgRed_dsl2CoinStepWF_core hw64 hℓ hq32 C idA idB encT m mt true

end TwoStageDslWF

/-! ## 4. Session-Level Pure-DSL `FsCongrW` Assembly (`congr_fs_dsl_session`) -/

section SessionDslCongr

private theorem qbClasses_fs_isRight {Pt : Type} {ℓ n q : ℕ} {X : FsAdv Pt ℓ}
    (h : (Computational.Proofs.WordRAM.Session.ClassesInst.qbClasses Pt ℓ n q).fs X) :
    X.IsQueryBoundP (fun qy => qy.isRight = true) (fsQ q) :=
  (isQueryBound_congr (fun t _ => by cases t <;> simp) (fun t _ => by cases t <;> simp)).mp h

private theorem qbClasses_slot_isRight {Pt : Type} {ℓ n q : ℕ} {X : SlotAdv Pt ℓ}
    (h : (Computational.Proofs.WordRAM.Session.ClassesInst.qbClasses Pt ℓ n q).slot X) :
    X.IsQueryBoundP (fun qy => qy.isRight = true) (fsQ q) :=
  (isQueryBound_congr (fun t _ => by cases t <;> simp) (fun t _ => by cases t <;> simp)).mp h

/-- **Pure-DSL `FsCongrW` on `(dslMaps q R).fs`** under the `FsSlice` parameter hypotheses. -/
theorem congr_fs_dsl_session {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (WF_f8 : ∀ t : (Fig8G Pt ℓ).Domain, (Fig8G Pt ℓ).Range t → Prop)
    (WF_df : ∀ t : (Fig8DFG Pt ℓ).Domain, (Fig8DFG Pt ℓ).Range t → Prop)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) :
    let wf : WFits Pt ℓ :=
      { f8 := WF_f8, df := WF_df, fs := sharedWF_fs Pt ℓ w n q, pub := fsWF_pub Pt ℓ w q,
        slot := fsWF_slot Pt ℓ w, wire := wireGameFit (lWire C protoSignalCodec ℓ) }
    let R := v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
    FsCongrW wf (sessionClassesAbs Pt ℓ w n q) (min (2 * q) (q + 2)) (dslMaps q R).fs := by
  intro wf R; have hw64 : 64 ≤ w := hWin.1
  have hRfs := v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
  have hallTrue : ∀ {κ : Type} {G : OracleSpec κ} (Z : OracleComp (unifSpec + G) Bool), AllGameQueries (fun _ => True) Z := by
    intro κ G Z; induction Z using OracleComp.inductionOn with
    | pure _ => trivial
    | query_bind qy _ ih => rcases qy with _ | _; exact fun v => ih v; exact ⟨trivial, fun v => ih v⟩
  let hop := slotToHybridHopIndex (min (2 * q) (q + 2))
  refine
    { pubRed := fun hX' hXX' => by
        dsimp only [wf, dslMaps, fsDslMaps]; rw [hRfs]
        exact costedRed_advEqW_of_stepWF (fsaeadPubTargetIface_fwdU ℓ Pt)
          (pubRed_dslRedWFit hWin hℓ hq32 hW C idA idB encT (fsQ q)) (qbClasses_fs_isRight hX'.1.1) hX'.2.1 hXX'
      prgRedZero := fun j _ {_ _} _ hXX' => by
        dsimp only [dslMaps, fsDslMaps]; change _ at hXX'; rw [hRfs]
        exact twoStageRed_prgEq_of_stepWF (rIn := .prod BV256 BV256) (coinOnlyBaseIface_fwdU ℓ Pt)
          (prgRedZero_dsl2CoinStepWF hw64 hℓ hq32 C idA idB encT (hop j)) (hallTrue _) hXX'
      multiRed := fun la {_ _} _ hXX' => by
        dsimp only [wf, dslMaps, fsDslMaps]; rw [hRfs]
        exact twoStageRed_advEqW_of_stepWF (slotOtccaTargetIface_fwdU ℓ Pt)
          (multiRed_dsl2StepWF hw64 hℓ hq32 C idA idB encT la) (hallTrue _) hXX'
      slotSaltRed := fun j _ {_ _} hX' hXX' => by
        dsimp only [wf, dslMaps, fsDslMaps]; rw [hRfs]
        exact costedRed_advEqW_of_stepWF (slotOtccaTargetIface_fwdU ℓ Pt)
          (slotSaltRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q) (hop j))
          (qbClasses_slot_isRight hX'.1.1) (hallTrue _) hXX'
      lSaltRed := fun hX' hXX' => by
        dsimp only [wf, dslMaps, fsDslMaps]; rw [hRfs]
        exact advEqW_true_iff.mp (costedRed_advEqW_of_stepWF (saltPrfTargetIface_fwdU ℓ Pt)
          (lSaltRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q)) (qbClasses_slot_isRight hX'.1.1) (hallTrue _) hXX')
      slotWireRed := fun j _ {_ _} hX' hXX' => by
        dsimp only [wf, dslMaps, fsDslMaps]; rw [hRfs]
        exact costedRed_advEqW_of_stepWF (slotOtccaTargetIface_fwdU ℓ Pt)
          (slotWireRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q) (hop j))
          (qbClasses_slot_isRight hX'.1.1) (hallTrue _) hXX'
      lWireRed := fun hX' hXX' => by
        dsimp only [wf, dslMaps, fsDslMaps]; rw [hRfs]
        exact costedRed_advEqW_of_stepWF (wireOtccaTargetIface_fwdU ℓ Pt)
          (lWireRed_dslRedWFit hw64 hℓ C idA idB encT (fsQ q)) (qbClasses_slot_isRight hX'.1.1) hX'.2.1 hXX'
      prgRedAuth := fun j _ {_ _} _ hXX' => by
        dsimp only [dslMaps, fsDslMaps]; change _ at hXX'; rw [hRfs]
        exact twoStageRed_prgEq_of_stepWF (rIn := .prod BV256 BV256) (coinOnlyBaseIface_fwdU ℓ Pt)
          (prgRedAuth_dsl2CoinStepWF hw64 hℓ hq32 C idA idB encT (hop j)) (hallTrue _) hXX'
      multiRedAuth := fun la {_ _} _ hXX' => by
        dsimp only [wf, dslMaps, fsDslMaps]; rw [hRfs]
        exact twoStageRed_advEqW_of_stepWF (slotOtccaTargetIface_fwdU ℓ Pt)
          (multiRedAuth_dsl2StepWF hw64 hℓ hq32 C idA idB encT la) (hallTrue _) hXX' }

end SessionDslCongr

end Computational.Proofs.WordRAM.Session.FsCongrDsl
