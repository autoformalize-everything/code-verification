/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import exports RouterStInv over routerStTy and routerQueryMacro_step_raw
import Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.FsAtomicOps
import Computational.Proofs.ReductionDsl.FsAtomicMacrosBase
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.FsAtomicBundles
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.ReductionDsl.FSAEAD.SaltWireCosted
import Computational.Proofs.ReductionDsl.Fig8Atomic
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# `BitCodec`-Free Session-State & Wire-Ciphertext Step Bounds for `dslRouterImpl` (`OuterDFReachWFRouter`)

**Not trusted.** Isolates all `dslRouterImpl` / `routerQueryMacro` hybrid and slot session step
invariants (`WireCtBounded`, `HybStInv`, `RouterStInv`, `RouterRawAns`) without `WordRAM` or
`BitCodec` imports so typeclass resolution and `Comp.eval` reductions stay instantaneous.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface
  UniformSamplerTag AtomicBaseUnif OTCCATag FSAEADTag
  atomicSig atomicFsOps atomicFig8Ops atomicBaseSamplers
  coinOnlyBaseIface slotOtccaTargetIface fsaeadHeaderIface
  BV256 PlainT fig8PubAdT lpubT wireSaltCtT lctT slotAdT
  fsSendStT fsRecvStT fsRrT
  lpubV lpubOfV lctOfV wireSaltCtV wireSaltCtOfV fig8PubAdV fig8PubAdOfV slotAdOfV
  fsSendStOfV fsRrDec iterM)
open CryptoGames (Party AEADScheme)
open CryptoGames.CBC (Plain nBlocks)
open CryptoGames.CKA (DHFun)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.FSAEAD (ReceiveResult)
open CryptoGames.SM.Construction (Header)
open CryptoGames.LibsignalAead (libsignalWireAead wireEncode)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  dummyKey lHeader lWire lAeadK lPubOf lChainPRG lAeadR lIdeal)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessage
  serializeContent signalWireCodec maxForwardJumps)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.E2E (Bytes)

namespace Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter

open Computational.Proofs.E2E.SessionAuthBridge (authHopCutoff)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec
  serializeContent_clampedProtoSignalCodec aesCbcEncrypt_eq_cbcPkcs7
  lHeaderExpr_eval lPubOfExpr lPubOfExpr_eval aeadKEncExpr aeadKEncExpr_eval aeadREncExpr
  signalEncodeSerOnlyExpr signalEncodeSerOnlyExpr_eval sampleIdealComp exprWkTop1_eval)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle mapPureCtx mapPureVar
  compilePureExpr compilePureComp lpubOfV_lpubV wireSaltCtV_wireSaltCtOfV
  aesCbcEncrypt_length_eq signalMsgNew_serialized_length_le compWkTop1 compWkTop1_eval)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy hybToDen hybOpMacro
  prgZeroMacroBundle multiMacroBundle slotSwMacroBundle)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (
  renEmpty renId1 renId2 renSwap2 renUnit2 envSwapFst2
  exprWk1 exprWk1_eval evalEnvMap substQueryComp_eval stateT_run_lift
  liftFsExpr liftFsExpr_eval liftBaseSamp liftBaseSamp_eval liftFsCoinComp liftFsCoinComp_eval
  liftFsSlotComp liftNoQuerySlotComp
  hybSessStTy saltSlotStAtomTy initHybSessStExpr emptySaltSlotAtomExpr
  realTrStep realChStep realCsStep realCrStep realDlStep realIjStep
  slotOtccaImpl slotSessStTy liftSlotHybStep
  slotTrStep slotChStep slotCsStep slotCrStep slotDlStep slotIjStep
  routerStTy initRouterStExpr ensureSessInit initRealSessComp initSlotSessComp
  mapRrWithPubExpr runLazyPubSess toFsTag routerQueryMacro)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsEval (FsPubSpec)

/-! ## 1. Wire-Ciphertext Length Bounds & Hybrid Session Invariant -/

/-- Serialized wire byte-length bound produced by `AtomicSymOp.signalMsgEncode`. -/
def WireCtBounded {ℓ : ℕ} {Pt : Type}
    (cV : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  cV.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)

theorem wireSaltCtOfV_ser_len {ℓ : ℕ} {Pt : Type}
    {cV : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote} (h : WireCtBounded cV) :
    (wireSaltCtOfV (ℓ := ℓ) (Pt := Pt) cV).1.1.length ≤ 32 * (2 * (ℓ / 32) + 24) := by
  rcases cV with ⟨⟨_, _⟩, _⟩; exact h

@[simp] private theorem get_cons_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S}
    (x : t.denote) (ρ : Env Γ) : (Env.cons x ρ).get Var.zero = x := rfl

@[simp] private theorem get_cons_succ {S : Sig} {Γ : List (Ty S)} {t u : Ty S}
    (x : u.denote) (ρ : Env Γ) (v : Var Γ t) : (Env.cons x ρ).get (Var.succ v) = ρ.get v := rfl

local macro "simp_env" : tactic => `(tactic| dsimp only [get_cons_zero, get_cons_succ])
local macro "simp_env_at " h:ident : tactic =>
  `(tactic| dsimp only [get_cons_zero, get_cons_succ] at $h:ident)
local macro "dsimp_eval" : tactic =>
  `(tactic| (dsimp only [compilePureExpr, mapPureVar, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3]; simp_env))
local macro "dsimp_eval_at " h:ident : tactic =>
  `(tactic| (dsimp only [compilePureExpr, mapPureVar, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3] at $h:ident; simp_env_at $h:ident))
local macro "dsimp_eval_all" : tactic =>
  `(tactic| dsimp only [compilePureExpr, mapPureVar, Expr.eval,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, get_cons_zero, get_cons_succ] at *)

private theorem eq_pair_fst {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (h : (a₁, b₁) = (a₂, b₂)) : a₁ = a₂ := congrArg Prod.fst h

private theorem eq_pair_snd {α β : Type} {a₁ a₂ : α} {b₁ b₂ : β}
    (h : (a₁, b₁) = (a₂, b₂)) : b₁ = b₂ := congrArg Prod.snd h

private theorem mem_support_of_simulateQ_run {ι₁ ι₂ σ α : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂}
    (impl : QueryImpl spec₁ (StateT σ (OracleComp spec₂))) (oa : OracleComp spec₁ α) :
    ∀ (s : σ) {p : α × σ}, p ∈ support ((simulateQ impl oa).run s) → p.1 ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; supp_solve
  | query_bind q _ ih =>
    intro _ _ hp; supp_norm [simulateQ_query]
    exact ⟨_, mem_support_query q _, ih _ _ ‹_›⟩

/-- Unified postcondition algebra for direct support (`PostSpec.supp`) and stateful
`simulateQ` (`PostSpec.sim`) so real and slot hybrid bodies share one proof. -/
private structure PostSpec {ι : Type} (T : OracleSpec.{0, 0} ι) where
  P : ∀ {α : Type}, (α → Prop) → OracleComp T α → Prop
  ret : ∀ {α} {Q : α → Prop} {a : α}, Q a → P Q (pure a)
  bind : ∀ {α β} {R : α → Prop} {Q : β → Prop} {oa : OracleComp T α} {k : α → OracleComp T β},
    P R oa → (∀ a, R a → P Q (k a)) → P Q (oa >>= k)
  of_supp : ∀ {α} {Q : α → Prop} {oa : OracleComp T α}, (∀ a ∈ support oa, Q a) → P Q oa

private def PostSpec.supp {ι : Type} (T : OracleSpec.{0, 0} ι) : PostSpec T where
  P Q oa := ∀ a ∈ support oa, Q a
  ret h _ _ := by supp_solve
  bind ha hk _ _ := by supp_norm; exact hk _ (ha _ ‹_›) _ ‹_›
  of_supp h := h

private def PostSpec.sim {ι₁ ι₂ σ : Type} {T₁ : OracleSpec.{0, 0} ι₁} {T₂ : OracleSpec.{0, 0} ι₂}
    (impl : QueryImpl T₁ (StateT σ (OracleComp T₂))) : PostSpec T₁ where
  P Q oa := ∀ tbl out, out ∈ support ((simulateQ impl oa).run tbl) → Q out.1
  ret h _ _ _ := by supp_solve
  bind ha hk _ _ _ := by supp_norm; exact hk _ (ha _ _ ‹_›) _ _ ‹_›
  of_supp h tbl _ ho := h _ (mem_support_of_simulateQ_run impl _ tbl ho)

private theorem serializeContent_clamped_len_le {ℓ : ℕ} (C : Crypto)
    (v : BitVec 8) (rk : PublicKey) (ctr pctr : BitVec 32) (ct pq : Bytes) (addrs : Option Bytes)
    (hct : ct.length ≤ 32 * (ℓ / 32 + 2)) :
    (serializeContent clampedProtoSignalCodec v rk ctr pctr ct pq addrs).length ≤
      32 * (2 * (ℓ / 32) + 24) := by
  rw [serializeContent_clampedProtoSignalCodec]
  have haddr : ∀ a ∈ addrs.map (·.take 128), a.length ≤ 128 := by
    cases addrs <;> intro _ _ <;> supp_solve [List.length_take_le]
  have hnew := signalMsgNew_serialized_length_le C.F v 0#256 (addrs.map (·.take 128))
    rk ctr pctr ct ⟨dummyKey⟩ ⟨dummyKey⟩ (pq.take 96) hct (List.length_take_le 96 pq) haddr
  bound_solve [SignalMessage.new]

private theorem aeadKEncExpr_wireCtBounded (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (arg : (Ty.prod ReductionDsl.derivedMsgKeysT
      (Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    WireCtBounded ((aeadKEncExpr ℓ Pt C encT idOf).eval (.cons arg .nil)) := by
  rcases arg with ⟨⟨⟨ck, iv⟩, _⟩, _, m⟩; rw [aeadKEncExpr_eval]
  dsimp only [WireCtBounded, ReductionDsl.wireSaltCtV, lAeadK, lWire, libsignalWireAead,
    wireEncode, signalWireCodec, lHeader]
  have hct : (((CryptoGames.CBC.cbcPkcs7EncryptOnly C.E ℓ).enc (ck, iv) m).toList.flatMap
      CryptoGames.CBC.blockToBytesLE).length ≤ 32 * (ℓ / 32 + 2) := by
    rw [← aesCbcEncrypt_eq_cbcPkcs7, aesCbcEncrypt_length_eq]; omega
  exact serializeContent_clamped_len_le C _ _ _ _ _ _ _ hct

private theorem aeadREncExpr_wireCtBounded (ℓ : ℕ) (Pt : Type) (C : Crypto)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (arg : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt))
      (Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote) :
    WireCtBounded ((aeadREncExpr ℓ Pt C encT idOf).eval (.cons arg .nil)) := by
  dsimp only [aeadREncExpr, Expr.eval]; rw [exprWkTop1_eval]
  exact aeadKEncExpr_wireCtBounded ℓ Pt C encT idOf _

private theorem iterM_append16_len_le {ι : Type} {T : OracleSpec.{0, 0} ι}
    {f : Bytes → OracleComp T Bytes} (hf : ∀ acc z, z ∈ support (f acc) → z.length ≤ acc.length + 16) :
    ∀ (k : ℕ) (acc : Bytes) {z : Bytes}, z ∈ support (iterM f k acc) → z.length ≤ acc.length + 16 * k
  | 0, _, _, _ => by supp_solve [iterM]
  | k + 1, acc, _, _ => by
    supp_norm [iterM]
    have := hf acc _ ‹_›; have := iterM_append16_len_le hf k _ ‹_›; omega

private theorem sampleIdealComp_wireCtBounded {ι : Type} {T : OracleSpec.{0, 0} ι}
    {ℓ : ℕ} {Pt : Type} {C : Crypto} {encT : Pt → PublicKey} {I : Iface (atomicSig ℓ Pt) T}
    (sampU : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (b : AtomicBaseUnif),
      Comp (atomicFsOps ℓ Pt C encT) I Γ (.base b.sort))
    (adV : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote) {cV : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hcV : cV ∈ support ((sampleIdealComp ℓ Pt C encT sampU).eval (.cons adV .nil))) : WireCtBounded cV := by
  supp_norm [sampleIdealComp, Comp.eval]
  rename_i ctBody hiter _ _
  have hct0 := iterM_append16_len_le (fun acc z _ => by
    supp_norm; rename_i bv _
    change (acc ++ (ReductionDsl.toLEBytes 16 bv).take 16).length ≤ acc.length + 16
    rw [List.length_append]; have := List.length_take_le 16 (ReductionDsl.toLEBytes 16 bv); omega)
    (nBlocks ℓ) [] hiter
  have hct : ctBody.length ≤ 32 * (ℓ / 32 + 2) := by
    change ctBody.length ≤ 0 + 16 * nBlocks ℓ at hct0; bound_solve [nBlocks]
  dsimp only [WireCtBounded, Expr.eval, Env.get]; rw [exprWkTop1_eval, lHeaderExpr_eval]
  change ((signalEncodeSerOnlyExpr ℓ Pt C encT).eval (.cons (ReductionDsl.wireSignalHdrV
      (lHeader encT (slotAdOfV adV).1 (slotAdOfV adV).2.1 (slotAdOfV adV).2.2), ctBody) .nil)).length ≤ _
  rw [signalEncodeSerOnlyExpr_eval ℓ Pt C encT _ _ hct]
  rcases lHeader encT (slotAdOfV adV).1 (slotAdOfV adV).2.1 (slotAdOfV adV).2.2 with ⟨v, rk, ctr, pctr, pq, addrs⟩
  exact serializeContent_clamped_len_le C v rk ctr pctr ctBody pq addrs hct

private def HybInv {ℓ : ℕ} {Pt : Type} (maxSkip u : ℕ) (hst : (hybSessStTy ℓ Pt).denote) : Prop :=
  hst.1.1.1.1.2 ≤ u ∧
  hst.1.1.1.2.2 ≤ u * (maxSkip + 1) ∧
  (∀ idx, hst.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))

private theorem HybInv.mono {ℓ : ℕ} {Pt : Type} {maxSkip u₁ u₂ : ℕ} {hst : (hybSessStTy ℓ Pt).denote}
    (hu : u₁ ≤ u₂) (h : HybInv maxSkip u₁ hst) : HybInv maxSkip u₂ hst :=
  ⟨le_trans h.1 hu, le_trans h.2.1 (Nat.mul_le_mul_right _ hu),
    fun idx hsk => le_trans (h.2.2 idx hsk) (Nat.mul_le_mul_right _ hu)⟩

/-- 3-field hybrid session state invariant after `u` queries: bounds `lastSentIdx`, `receiverIdx`,
and every true index in `skipped`. -/
def HybStInv {ℓ : ℕ} {Pt : Type} (u : ℕ) (hst : (hybSessStTy ℓ Pt).denote) : Prop :=
  HybInv maxForwardJumps u hst

theorem HybStInv.mono {ℓ : ℕ} {Pt : Type} {u₁ u₂ : ℕ} {hst : (hybSessStTy ℓ Pt).denote}
    (hu : u₁ ≤ u₂) (h : HybStInv u₁ hst) : HybStInv u₂ hst := HybInv.mono hu h

section RenEval
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {Γ : List (Ty S)} {t : Ty S}

private theorem renEmpty_eval (c : Comp O I [] t) (ρ : Env Γ) :
    (c.renameM renEmpty).eval ρ = c.eval .nil := c.renameM_eval (fun _ v => nomatch v)

private theorem renId1_eval {a : Ty S} (c : Comp O I [a] t) (x : a.denote) (ρ : Env Γ) :
    (c.renameM renId1).eval (.cons x ρ) = c.eval (.cons x .nil) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl)

private theorem renId2_eval {a b : Ty S} (c : Comp O I [a, b] t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (c.renameM renId2).eval (.cons x (.cons y ρ)) = c.eval (.cons x (.cons y .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem renSwap2_eval {a b : Ty S} (c : Comp O I [a, b] t) (x : b.denote) (y : a.denote) (ρ : Env Γ) :
    (c.renameM renSwap2).eval (.cons x (.cons y ρ)) = c.eval (.cons y (.cons x .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)

private theorem renUnit2_eval {a b : Ty S} (c : Comp O I [.unit, a] t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (c.renameM renUnit2).eval (.cons x (.cons y (.cons () ρ))) = c.eval (.cons () (.cons x .nil)) :=
  c.renameM_eval (fun _ v => match v with | .zero => rfl | .succ .zero => rfl)
end RenEval

private theorem support_liftP_eq {S : Sig} {ι : Type} {T : OracleSpec.{0, 0} ι} (I : Iface S T)
    (hfwd : ∀ n, support (I.fwdU n) = Set.univ) {α : Type} (p : ProbComp α) :
    support (I.liftP p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n k ih =>
    change support (I.fwdU n >>= fun u => I.liftP (k u)) = support (query n >>= k)
    ext x; simp only [mem_support_bind_iff, hfwd, Set.mem_univ, true_and]
    exact exists_congr fun u => by simp [ih u]

private theorem support_liftFsCoinComp_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {lam : Pt} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIface ℓ Pt) Γ t) (ρ : Env Γ) :
    support ((liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam) c).eval ρ) = support (c.eval ρ) := by
  rw [liftFsCoinComp_eval (Dh := Dh) (encPt := encPt) (lam := lam) c ρ,
    support_liftP_eq (fsaeadHeaderIface ℓ Pt) (fun _ => by ext _; simp)]

private def hasNoQuery {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Bool
  | _, _, .ret _ | _, _, .sample _ _ => true
  | _, _, .query _ _ => false
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      hasNoQuery c && hasNoQuery k
  | _, _, .iter _ _ p | _, _, .findM _ _ p | _, _, .anyM _ _ p | _, _, .mapM _ _ p
  | _, _, .consumeFirstM _ _ p _ | _, _, .foldM _ _ _ p => hasNoQuery p

private theorem hasNoQuery_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    hasNoQuery (Comp.renameM ξ c) = hasNoQuery c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp [Comp.renameM, hasNoQuery, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp [Comp.renameM, hasNoQuery, ih]

private def qSlotRawLocal (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim : ℕ) : QueryImpl
      (unifSpec + AEADScheme.otccaSpec (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt)
      (StateT ((Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) (OracleComp (unifSpec + FsPubSpec ℓ Pt)))
  | .inl n => StateT.lift ((fsaeadHeaderIface ℓ Pt).fwdU n)
  | .inr (.inl (h, m)) => StateT.mk fun tbl =>
      Prod.map (Option.map (wireSaltCtOfV (ℓ := ℓ) (Pt := Pt))) id <$>
        (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim .enc).eval
          (.cons ((h.1, fig8PubAdV (ℓ := ℓ) (Pt := Pt) h.2), m) (.cons tbl .nil))
  | .inr (.inr (h, e)) => StateT.mk fun tbl =>
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim .dec).eval
        (.cons ((h.1, fig8PubAdV (ℓ := ℓ) (Pt := Pt) h.2), wireSaltCtV (ℓ := ℓ) (Pt := Pt) e) (.cons tbl .nil))

section SlotLift

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {C : Crypto}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {idOf : Party → IdentityKey} {lam : Pt}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt

private theorem support_bind_mono {ι₁ ι₂ α β : Type} {T₁ : OracleSpec ι₁} {T₂ : OracleSpec ι₂}
    {oa₁ : OracleComp T₁ α} {oa₂ : OracleComp T₂ α}
    {k₁ : α → OracleComp T₁ β} {k₂ : α → OracleComp T₂ β}
    (ha : support oa₁ ⊆ support oa₂) (hk : ∀ a, support (k₁ a) ⊆ support (k₂ a)) :
    support (oa₁ >>= k₁) ⊆ support (oa₂ >>= k₂) := fun _ hx => by
  rw [mem_support_bind_iff] at hx ⊢; obtain ⟨a, h1, h2⟩ := hx; exact ⟨a, ha h1, hk a h2⟩

private theorem support_liftNoQuerySlotComp_subset
    (dflt : Expr aFig8Ops [] (.opt wireSaltCtT)) (dfltM : Expr aFig8Ops [] (.opt PlainT))
    {Γ : List (Ty sSig)} {t : Ty sSig} (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t)
    (hno : hasNoQuery c = true) (ρ : Env Γ) :
    support ((liftNoQuerySlotComp dflt dfltM c).eval ρ) ⊆ support (c.eval ρ) := by
  have hfs := fun {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u) (ρ' : Env Δ) =>
    liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) e ρ'
  induction c with
  | ret _ => simp only [liftNoQuerySlotComp, Comp.eval, hfs]; exact Set.Subset.rfl
  | bind _ _ ihc ihk =>
    simp only [hasNoQuery, Bool.and_eq_true] at hno
    exact support_bind_mono (ihc hno.1 ρ) fun x => ihk hno.2 (.cons x ρ)
  | ite b _ _ ih1 ih2 =>
    simp only [hasNoQuery, Bool.and_eq_true] at hno; simp only [liftNoQuerySlotComp, Comp.eval, hfs]
    cases b.eval ρ <;> [exact ih2 hno.2 _; exact ih1 hno.1 _]
  | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    simp only [hasNoQuery, Bool.and_eq_true] at hno; simp only [liftNoQuerySlotComp, Comp.eval, hfs]
    cases b.eval ρ <;> [exact ih1 hno.1 _; exact ih2 hno.2 _]
  | sample _ _ =>
    simp only [liftNoQuerySlotComp, liftBaseSamp_eval, Comp.eval]
    rw [support_liftP_eq (fsaeadHeaderIface ℓ Pt) (fun _ => by ext _; simp),
      support_liftP_eq (slotOtccaTargetIface ℓ Pt) (fun _ => by ext _; simp)]
  | query _ _ => simp [hasNoQuery] at hno
  | iter n e _ ih =>
    simp only [hasNoQuery] at hno; simp only [liftNoQuerySlotComp, Comp.eval, hfs]; generalize e.eval ρ = a
    induction n generalizing a with
    | zero => exact Set.Subset.rfl
    | succ _ ihm => exact support_bind_mono (ih hno _) ihm
  | findM K l _ ih | anyM K l _ ih =>
    simp only [hasNoQuery] at hno; simp only [liftNoQuerySlotComp, Comp.eval, hfs]; generalize (l.eval ρ).take K = xs
    induction xs with
    | nil => exact Set.Subset.rfl
    | cons _ _ ihs => exact support_bind_mono (ih hno _) fun b => by cases b <;> [exact ihs; exact Set.Subset.rfl]
  | mapM K l _ ih =>
    simp only [hasNoQuery] at hno; simp only [liftNoQuerySlotComp, Comp.eval, hfs]; generalize (l.eval ρ).take K = xs
    induction xs with
    | nil => exact Set.Subset.rfl
    | cons _ _ ihs => exact support_bind_mono (ih hno _) fun _ => support_bind_mono ihs fun _ => Set.Subset.rfl
  | consumeFirstM K l _ mk ih =>
    simp only [hasNoQuery] at hno; simp only [liftNoQuerySlotComp, Comp.eval, hfs]; generalize (l.eval ρ).take K = xs
    induction xs with
    | nil => exact Set.Subset.rfl
    | cons _ _ ihs =>
      refine support_bind_mono (ih hno _) fun b => ?_
      cases b
      · exact support_bind_mono ihs fun _ => Set.Subset.rfl
      · exact Set.Subset.rfl
  | foldM K l z _ ih =>
    simp only [hasNoQuery] at hno; simp only [liftNoQuerySlotComp, Comp.eval, hfs]
    generalize (l.eval ρ).take K = xs, z.eval ρ = a
    induction xs generalizing a with
    | nil => exact Set.Subset.rfl
    | cons _ _ ihs => exact support_bind_mono (ih hno _) ihs

private theorem liftFsSlotComp_eval_local {Γ : List (Ty sSig)} {t : Ty sSig}
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt) Γ t) (ρ : Env Γ) :
    (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) c).eval ρ = c.eval ρ := by
  have hfs := fun {Δ u} (e : Expr (atomicFsOps ℓ Pt C encT) Δ u) (ρ' : Env Δ) =>
    liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam) e ρ'
  induction c with
  | ret _ => simp only [liftFsSlotComp, Comp.eval, hfs]
  | query _ _ => simp only [liftFsSlotComp, Comp.eval]; rw [hfs]
  | sample _ _ => simp only [liftFsSlotComp, Comp.eval]
  | bind _ _ ihc ihk => simp only [liftFsSlotComp, Comp.eval, ihc]; exact bind_congr fun _ => ihk _
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    simp only [liftFsSlotComp, Comp.eval, hfs]; cases b.eval ρ <;> simp [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [liftFsSlotComp, Comp.eval, hfs]; congr 1; funext _; exact ih _
  | foldM _ _ _ _ ih =>
    simp only [liftFsSlotComp, Comp.eval, hfs]; congr 1; funext _ _; exact ih _

private theorem liftSlotHybStep_eval_local {qTy rTy : Ty sSig} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
    (qVal : qTy.denote) (hst : (hybSessStTy ℓ Pt).denote) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote) :
    (liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c).eval
      (.cons qVal (.cons (hst, tbl) .nil)) =
      (fun z => (z.1.1, (z.1.2, z.2))) <$>
        (simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
          (c.eval (.cons qVal (.cons hst .nil)))).run tbl := by
  dsimp only [liftSlotHybStep, Comp.eval, Expr.eval, Env.get]
  have hSamp : ∀ (s : UniformSamplerTag AtomicBaseUnif) {Δ : List (Ty sSig)}
      (e : Expr aFig8Ops Δ ((atomicBaseSamplers ℓ Pt).sDom s)) (ρ : Env Δ)
      (r : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote),
      ((liftBaseSamp s e).eval ρ >>= fun x => pure (x, r)) =
        (simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
          ((slotOtccaTargetIface ℓ Pt).liftP ((atomicBaseSamplers ℓ Pt).samp s (e.eval ρ)))).run r := by
    intro s Δ e ρ r; rw [liftBaseSamp_eval]; generalize (atomicBaseSamplers ℓ Pt).samp s (e.eval ρ) = p
    induction p using OracleComp.inductionOn with
    | pure _ => simp only [Iface.liftP, simulateQ_pure, StateT.run_pure, pure_bind]
    | query_bind n _ ih =>
      dsimp only [Iface.liftP]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind]
      have h0 : (simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
          ((slotOtccaTargetIface ℓ Pt).fwdU n)).run r =
          ((fsaeadHeaderIface ℓ Pt).fwdU n >>= fun u => pure (u, r)) := by
        dsimp only [slotOtccaTargetIface, qSlotRawLocal]
        erw [simulateQ_query]; exact stateT_run_lift ((fsaeadHeaderIface ℓ Pt).fwdU n) r
      rw [h0]; simp only [bind_assoc, pure_bind]; exact bind_congr ih
  have hQuery : ∀ (g : OTCCATag) (x : ((slotOtccaTargetIface ℓ Pt).dom g).denote)
      (r : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote),
      (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim g).eval (.cons x (.cons r .nil)) =
        ((slotOtccaTargetIface ℓ Pt).dec g x <$> qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim
          ((slotOtccaTargetIface ℓ Pt).enc g x)).run r := by
    intro g x r; cases g
    · rcases x with ⟨⟨_, _⟩, _⟩
      dsimp only [slotOtccaTargetIface, qSlotRawLocal, slotAdOfV]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.fig8PubAdV_fig8PubAdOfV,
        StateT.run_map, StateT.run_mk, Functor.map_map]; symm
      exact (congrArg (· <$> _) (funext fun ⟨optC, _⟩ => by
        cases optC <;> simp [Prod.map, wireSaltCtV_wireSaltCtOfV])).trans (id_map _)
    · rcases x with ⟨⟨_, _⟩, _⟩
      dsimp only [slotOtccaTargetIface, qSlotRawLocal, slotAdOfV]
      rw [Computational.Proofs.ReductionDsl.FsAtomicMacros.fig8PubAdV_fig8PubAdOfV,
        wireSaltCtV_wireSaltCtOfV, StateT.run_map, StateT.run_mk]; exact (id_map _).symm
  rw [substQueryComp_eval (I₁ := slotOtccaTargetIface ℓ Pt) (I₂ := fsaeadHeaderIface ℓ Pt)
    (fun s {_} e => liftBaseSamp s e) (slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim)
    (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim) hSamp hQuery envSwapFst2
    (.snd (.var (.succ .zero))) (liftFsSlotComp c) (.cons qVal (.cons (hst, tbl) .nil))]
  simp only [evalEnvMap, envSwapFst2, Expr.eval, Env.get, liftFsSlotComp_eval_local,
    map_eq_bind_pure_comp, Function.comp_def]

private theorem mem_support_liftSlotHybStep_local {qTy rTy : Ty sSig} (nf : Bool) (qSim : ℕ)
    (c : Comp (atomicFsOps ℓ Pt C encT) (slotOtccaTargetIface ℓ Pt)
      [qTy, hybSessStTy ℓ Pt] (.prod rTy (hybSessStTy ℓ Pt)))
    (qVal : qTy.denote) (hst : (hybSessStTy ℓ Pt).denote) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : rTy.denote × (slotSessStTy ℓ Pt).denote}
    (hout : out ∈ support ((liftSlotHybStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) nf qSim c).eval
      (.cons qVal (.cons (hst, tbl) .nil)))) :
    ∃ z ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      (c.eval (.cons qVal (.cons hst .nil)))).run tbl), out = (z.1.1, (z.1.2, z.2)) := by
  rw [liftSlotHybStep_eval_local (Dh := Dh) (encPt := encPt) (idOf := idOf) (lam := lam)
    nf qSim c qVal hst tbl, support_map, Set.mem_image] at hout
  obtain ⟨z, hz, rfl⟩ := hout; exact ⟨z, hz, rfl⟩

end SlotLift

private theorem hasNoQuery_compilePureComp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Γ t} (c : Comp _ _ Γ t) (hc : hasNoQuery c = true) :
    hasNoQuery (compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf) c) = true := by
  have hsamp : ∀ s, hasNoQuery ((slotSwMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s) = true := by
    intro s; rcases s with ⟨⟩ | (_ | _ | (_ | _)) <;> rfl
  induction c with
  | ret _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    simp only [hasNoQuery, Bool.and_eq_true] at hc
    simp [compilePureComp, hasNoQuery, ih1 hc.1, ih2 hc.2]
  | sample s _ =>
    dsimp only [compilePureComp, compWkTop1, hasNoQuery]; rw [Bool.true_and, hasNoQuery_renameM]; exact hsamp s
  | query _ _ => simp [hasNoQuery] at hc
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    simp only [hasNoQuery] at hc; simp [compilePureComp, hasNoQuery, ih hc]

private theorem slotOtccaImpl_enc_wireCtBounded {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (nf : Bool) (qSim : ℕ)
    (x : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote) (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : ((slotOtccaTargetIface ℓ Pt).cod .enc).denote × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((slotOtccaImpl ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      nf qSim .enc).eval (.cons x (.cons tbl .nil)))) :
    ∀ cV, out.1 = some cV → WireCtBounded cV := by
  dsimp only [slotOtccaImpl, Comp.eval, Expr.eval, Env.get] at hout
  let rawEnc := compilePureComp (slotSwMacroBundle (Pt := Pt) C ℓ encT idOf)
    (CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC (Γ := [])
      C clampedProtoSignalCodec ℓ encT idOf 1 1 false qSim)
  have hren := renId2_eval (liftNoQuerySlotComp (Pt := Pt) (Dh := Dh) (encPt := encPt) (lam := lam)
    .none .none rawEnc) (tbl x.1.1) x (.cons tbl .nil)
  erw [pure_bind, hren] at hout; rw [mem_support_bind_iff] at hout
  obtain ⟨⟨_, _⟩, hstep, hEqOut⟩ := hout
  erw [support_pure, Set.mem_singleton_iff] at hEqOut; rw [congrArg Prod.fst hEqOut]; clear hEqOut
  have hstep' := support_liftNoQuerySlotComp_subset _ _ rawEnc
    (hasNoQuery_compilePureComp C encT idOf _ rfl) _ hstep
  dsimp only [rawEnc, CryptoGames.Ratchet.LibsignalInst.Costed.slotSaltEncC, compilePureComp, Comp.eval] at hstep'
  split_ifs at hstep'
  · erw [support_pure, Set.mem_singleton_iff] at hstep'; injection hstep' with hN _; rw [hN]; intro _ h; cases h
  · erw [pure_bind, mem_support_bind_iff] at hstep'; obtain ⟨_, _, hstep'⟩ := hstep'
    dsimp_eval_at hstep'; simp only [Bool.false_eq_true, ↓reduceIte] at hstep'
    erw [support_pure, Set.mem_singleton_iff] at hstep'; injection hstep' with hS _; rw [hS]
    intro _ hcV; injection hcV with hcV; subst hcV
    dsimp only [CryptoGames.Ratchet.LibsignalInst.Costed.encKE, slotSwMacroBundle,
      Computational.Proofs.ReductionDsl.FsAtomicBundles.swOpMacro,
      compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    erw [Expr.wkTop1_eval]; exact aeadKEncExpr_wireCtBounded ℓ Pt C encT idOf _

private theorem simulateQ_qSlotRawLocal_enc_wireCtBounded {ℓ : ℕ} {Pt : Type}
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (nf : Bool) (qSim : ℕ) (x : ((slotOtccaTargetIface ℓ Pt).dom .enc).denote)
    (tbl : (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote)
    {out : ((slotOtccaTargetIface ℓ Pt).cod .enc).denote × (Ty.tbl (saltSlotStAtomTy ℓ Pt)).denote}
    (hout : out ∈ support ((simulateQ (qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim)
      ((Comp.query (O := atomicFsOps ℓ Pt C encT) (I := slotOtccaTargetIface ℓ Pt)
        OTCCATag.enc (.var .zero)).eval (.cons x .nil))).run tbl)) :
    ∀ cV, out.1 = some cV → WireCtBounded cV := by
  have hq_eval : (Comp.query (O := atomicFsOps ℓ Pt C encT) (I := slotOtccaTargetIface ℓ Pt)
      OTCCATag.enc (.var .zero)).eval (.cons x .nil) =
    ((slotOtccaTargetIface ℓ Pt).dec .enc x <$> liftM ((unifSpec + AEADScheme.otccaSpec
      (ℕ × (Header Pt × LibsignalMsgPublicPart)) (Plain ℓ) LCt).query
      ((slotOtccaTargetIface ℓ Pt).enc .enc x))) := rfl
  generalize hq : qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam nf qSim = qImpl at hout
  rw [hq_eval, simulateQ_map, simulateQ_spec_query, StateT.run_map, support_map, Set.mem_image] at hout
  obtain ⟨⟨_, _⟩, hraw, hEq⟩ := hout; rw [← hq] at hraw
  dsimp only [qSlotRawLocal, slotOtccaTargetIface, StateT.run_mk] at hraw
  rw [support_map, Set.mem_image] at hraw; obtain ⟨⟨optCv, _⟩, hstep, hrawEq⟩ := hraw
  have hB := slotOtccaImpl_enc_wireCtBounded C Dh encPt encT idOf lam nf qSim _ tbl hstep
  intro cV hcV; rw [← hEq, ← hrawEq] at hcV
  cases optCv with
  | none => cases hcV
  | some cV0 =>
    simp only [Prod.map, Option.map_some, slotOtccaTargetIface, wireSaltCtV_wireSaltCtOfV,
      Option.some.injEq] at hcV
    subst hcV; exact hB cV0 rfl

attribute [local irreducible] qSlotRawLocal

private theorem initHybSessStExpr_inv {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (b : Bool) : HybStInv 0
      ((initHybSessStExpr ℓ Pt C Dh encPt encT idOf lam).eval (.cons (t := .bool) b .nil)) := by
  dsimp only [initHybSessStExpr]; erw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam)]
  exact ⟨Nat.le_refl 0, Nat.le_refl 0, fun _ h => Bool.noConfusion h⟩

/-! ## 2. Unified Hybrid-Body Step Invariants (Shared Across Real & Slot Macro Bundles) -/

private abbrev fsCostedSig (ℓ : ℕ) (Pt : Type) : Sig :=
  CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt

private abbrev fsHybOps (ℓ : ℕ) (Pt : Type) [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) : Ops (fsCostedSig ℓ Pt) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := fsCostedSig ℓ Pt)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps (S := fsCostedSig ℓ Pt)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))

private abbrev HybSM (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I₁ : Iface (fsCostedSig ℓ Pt) T) (I₂ : Iface (atomicSig ℓ Pt) T) :=
  ∀ s, Comp (atomicFsOps ℓ Pt C encT) I₂
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₁.smp.sDom s)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₁.smp.sTy s))

private abbrev HybQM (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] (C : Crypto) (encT : Pt → PublicKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι} (I₁ : Iface (fsCostedSig ℓ Pt) T) (I₂ : Iface (atomicSig ℓ Pt) T) :=
  ∀ g, Comp (atomicFsOps ℓ Pt C encT) I₂
    [mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₁.dom g)]
    (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) (I₁.cod g))

private abbrev mkHybBundle {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {ι : Type} {T : OracleSpec.{0, 0} ι}
    {I₁ : Iface (fsCostedSig ℓ Pt) T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (sM : HybSM ℓ Pt C encT I₁ I₂) (qM : HybQM ℓ Pt C encT I₁ I₂) :
    PureMacroBundle (fsHybOps ℓ Pt C encT idOf) (atomicFsOps ℓ Pt C encT) I₁ I₂ :=
  ⟨hybBaseTy, hybToDen, hybOpMacro C ℓ encT idOf, sM, qM⟩

private theorem iterM_skipped_inv {ι : Type} {T : OracleSpec.{0, 0} ι}
    {f : ℕ × (ℕ → Bool) → OracleComp T (ℕ × (ℕ → Bool))} (iV : ℕ)
    (hf : ∀ step out, out ∈ support (f step) → ∀ k, out.2 k = true → step.2 k = true ∨ k < iV) :
    ∀ (fuel : ℕ) (acc : ℕ × (ℕ → Bool)) {p : ℕ × (ℕ → Bool)},
      p ∈ support (iterM f fuel acc) → ∀ k, p.2 k = true → acc.2 k = true ∨ k < iV
  | 0, _, _, _, _, _ => by supp_solve [iterM]
  | fuel + 1, acc, _, _, k, hk => by
    supp_norm [iterM]
    rcases iterM_skipped_inv iV hf fuel _ ‹_› k hk with hOld | hLt
    · exact hf acc _ ‹_› k hOld
    · exact Or.inr hLt

section HybUnified

open CryptoGames.FSAEAD.Thm5.Costed (stTy hsTy encIdxBody hsKeysT aeadEncE prependNewSkippedBody
  genUpToC genUpToBody callC withKcE callE receiveBody skippedContainsE skippedRemoveE
  skippedRemoveBody withSkippedE orE hsRecvIdx removeFromTransitE removeFromTransitBody
  deliverBody injectBody transmitBody challengeBody senderKeyBody revealBody hsCorrAt hsCorrKey)

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt]
  {C : Crypto} {encT : Pt → PublicKey} {idOf : Party → IdentityKey}
  {ι : Type} {T : OracleSpec.{0, 0} ι}

local notation "FSig" => fsCostedSig ℓ Pt
local notation "FOps" => fsHybOps ℓ Pt C encT idOf
local notation "AOps" => atomicFsOps ℓ Pt C encT
local notation "AeadR" => lAeadR C clampedProtoSignalCodec ℓ encT idOf
local notation "PrgC" => lChainPRG C.F
local notation "HSt" => stTy
  (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
local notation "HHs" => hsTy
  (CK := BitVec 256) (MK := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
local notation "FBT" => CryptoGames.FSAEAD.Costed.bt
  (SS := BitVec 256) (RS := BitVec 256) (AD := Header Pt × LibsignalMsgPublicPart) (Pub := Unit) (M := Plain ℓ) (C := LCt)
local notation "hybWithSamp" I₀ => Iface.withSamp I₀
  (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
local notation "hDen" ty:arg => Ty.denote (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) ty)
local notation "hEnv" Γ:arg => Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ)

private theorem hybEncIdxBody_wireCtBounded
    {I₁ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT I₁ I₂} {qM : HybQM ℓ Pt C encT I₁ I₂} (ps : PostSpec T) (mSlot : ℕ)
    (idealS : ∀ {Δ}, Expr FOps Δ (.prod .nat (FBT .ad)) → Comp FOps I₁ Δ (FBT .ct))
    (slotEnc : Option (∀ {Δ}, Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .msg)) → Comp FOps I₁ Δ (FBT .ct)))
    (hIdeal : ∀ {Δ} (a : Expr FOps Δ (.prod .nat (FBT .ad))) (ρ' : Env _),
      ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₂ := I₂) C encT idOf sM qM) (idealS a)).eval ρ'))
    (hSlot : match slotEnc with
      | none => True
      | some se => ∀ {Δ} (x : Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .msg))) (ρ' : Env _),
          ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₂ := I₂) C encT idOf sM qM) (se x)).eval ρ'))
    {Γ : List (Ty FSig)} (arg : hDen (.prod (.prod .nat (.prod (FBT .ad) (FBT .msg))) HHs)) (ρ : hEnv Γ) :
    ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₂ := I₂) C encT idOf sM qM)
      (encIdxBody AeadR PrgC 1 1 mSlot idealS slotEnc)).eval (.cons arg ρ)) := by
  have hReal : ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₂ := I₂) C encT idOf sM qM)
      (.caseOpt (.tget (hsKeysT (.snd .v0)) (.sub (.fst (.fst .v0)) (.nat 1)))
        (idealS (.pair (.fst (.fst .v0)) (.fst (.snd (.fst .v0)))))
        (.ret (aeadEncE AeadR PrgC 1 1
          (.pair .v0 (.pair (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1)))) (.snd (.snd (.fst .v1))))))))).eval
      (.cons arg ρ)) := by
    dsimp only [compilePureComp, Comp.eval, hsKeysT]; dsimp_eval
    rcases arg.2.2.2.1.2 (arg.1.1 - 1) with _ | _
    · exact hIdeal _ _
    · refine ps.ret ?_
      dsimp only [aeadEncE, mkHybBundle, hybOpMacro,
        compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]
      erw [Expr.wkTop1_eval]; exact aeadREncExpr_wireCtBounded ℓ Pt C encT idOf _
  dsimp only [encIdxBody, compilePureComp, Comp.eval]
  split_ifs
  · exact hIdeal _ _
  · rcases slotEnc with _ | _
    · exact hReal
    · dsimp only [compilePureComp, Comp.eval]; split_ifs <;> [exact hSlot _ _; exact hReal]

attribute [local irreducible] encIdxBody

private theorem hybPrependNewSkippedBody_inv
    {I₁ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT I₁ I₂} {qM : HybQM ℓ Pt C encT I₁ I₂} (fuel : ℕ) {Γ : List (Ty FSig)}
    (arg : hDen (.prod (S := FSig) .nat (.prod .nat (.tbl .bool)))) (ρ : hEnv Γ) {sk' : ℕ → Bool}
    (hsk' : sk' ∈ support ((compilePureComp (mkHybBundle (I₂ := I₂) C encT idOf sM qM)
      (prependNewSkippedBody AeadR PrgC 1 1 fuel)).eval (.cons arg ρ))) :
    ∀ k, sk' k = true → arg.2.2 k = true ∨ k < arg.2.1 := by
  dsimp only [prependNewSkippedBody, compilePureComp, Comp.eval] at hsk'
  dsimp_eval_at hsk'; supp_norm
  refine iterM_skipped_inv arg.2.1 (fun step out hout k hk => ?_) fuel (arg.1 + 1, arg.2.2) ‹_›
  erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout] at hk
  by_cases hlt : step.1 < arg.2.1
  · by_cases hki : k = step.1
    · subst hki; exact Or.inr hlt
    · simp only [hlt, decide_true, hki, ↓reduceIte] at hk; exact Or.inl hk
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hk; exact Or.inl hk

attribute [local irreducible] prependNewSkippedBody

private theorem hybGenUpTo_preserves
    {I₀ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT (hybWithSamp I₀) I₂} {qM : HybQM ℓ Pt C encT (hybWithSamp I₀) I₂}
    (maxSkip jPos : ℕ) {Γ : List (Ty FSig)} (iE : Expr FOps Γ .nat) (sE : Expr FOps Γ HSt) (ρ : hEnv Γ)
    {hst' : (hybSessStTy ℓ Pt).denote}
    (hhst' : hst' ∈ support ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM)
      (genUpToC (I₀ := I₀) AeadR PrgC 1 1 maxSkip jPos iE sE)).eval ρ)) :
    let hst : (hybSessStTy ℓ Pt).denote :=
      (compilePureExpr (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM) sE).eval ρ
    hst'.1.1 = hst.1.1 ∧ hst'.1.2.2.2 = hst.1.2.2.2 := by
  dsimp only [genUpToC, genUpToBody, callC, compilePureComp, Comp.eval] at hhst'
  erw [pure_bind, pure_bind, mem_support_bind_iff] at hhst'; obtain ⟨⟨_, _⟩, _, hhst'⟩ := hhst'
  erw [support_pure, Set.mem_singleton_iff] at hhst'; rw [hhst']
  dsimp only [withKcE, callE]; dsimp_eval; exact ⟨rfl, rfl⟩

attribute [local irreducible] genUpToC

private theorem hybReceiveBody_step
    {I₀ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT (hybWithSamp I₀) I₂} {qM : HybQM ℓ Pt C encT (hybWithSamp I₀) I₂}
    (maxSkip jPos mSlot : ℕ) (la : Bool)
    (slotDec : Option (∀ {Δ}, Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .ct)) →
      Comp FOps (hybWithSamp I₀) Δ (.opt (FBT .msg))))
    (u : ℕ) {Γ : List (Ty FSig)}
    (arg : hDen (.prod (.prod (.opt (FBT .msg)) (.prod (FBT .ad) (.prod .nat (FBT .ct)))) HSt)) (ρ : hEnv Γ)
    (hRi : arg.2.1.1.1.2.2 ≤ u * (maxSkip + 1))
    (hSk : ∀ idx, arg.2.1.2.2.2.2 idx = true → idx ≤ u * (maxSkip + 1))
    {out : hDen (.prod (.opt (.prod .nat (FBT .msg))) HSt)}
    (hout : out ∈ support ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM)
      (receiveBody (I₀ := I₀) AeadR PrgC 1 1 maxSkip jPos mSlot la slotDec)).eval (.cons arg ρ))) :
    out.2.1.1.1.1.2 = arg.2.1.1.1.1.2 ∧ out.2.1.1.1.2.2 = arg.2.1.1.1.2.2 ∧
    (∀ idx, out.2.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1)) ∧
    (∀ i m, out.1 = some (i, m) → i ≤ (u + 1) * (maxSkip + 1)) := by
  rcases arg with ⟨⟨hint, ⟨adV, ⟨i, cV⟩⟩⟩, hst⟩; change ℕ at i
  let M := mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM
  dsimp only [receiveBody, callC, compilePureComp, Comp.eval] at hout
  have hSkCond : (compilePureExpr M (skippedContainsE
      Expr.v0.snd.fst Expr.v0.fst.snd.snd.fst)).eval (.cons ((hint, adV, i, cV), hst) ρ) = hst.1.2.2.2.2 i := rfl
  rw [hSkCond] at hout
  have hSkMono : ∀ idx, hst.1.2.2.2.2 idx = true → idx ≤ (u + 1) * (maxSkip + 1) :=
    fun idx h => le_trans (hSk idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))
  by_cases hsk : hst.1.2.2.2.2 i = true
  · have hiLe := hSkMono i hsk
    simp only [hsk, ↓reduceIte] at hout
    rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout; obtain ⟨optM, _, hout⟩ := hout
    dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout; simp_env_at hout
    cases optM with
    | none =>
      erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]; simp_env
      exact ⟨rfl, rfl, hSkMono, fun _ _ h => by cases h⟩
    | some _ =>
      erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1, Expr.v2]; simp_env
      refine ⟨rfl, rfl, fun idx h => ?_, fun _ _ h => by injection h with hp; injection hp with hi' _; exact hi' ▸ hiLe⟩
      dsimp only [skippedRemoveE, callE, skippedRemoveBody, withSkippedE] at h; dsimp_eval_at h
      by_cases hki : idx = i
      · simp only [hki, ↓reduceIte, Bool.false_eq_true] at h
      · simp only [hki, ↓reduceIte] at h; exact hSkMono idx h
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hout
    have hBadCond : (compilePureExpr M (orE (Expr.v0.fst.snd.snd.fst.lt
        ((hsRecvIdx Expr.v0.snd.fst).add (Expr.nat 1)))
        ((Expr.nat maxSkip).lt ((Expr.v0.fst.snd.snd.fst.sub
          (hsRecvIdx Expr.v0.snd.fst)).sub (Expr.nat 1))))).eval
        (.cons ((hint, adV, i, cV), hst) ρ) =
        (if decide (i < hst.1.1.1.2.2 + 1) = true then true
         else decide (maxSkip < i - hst.1.1.1.2.2 - 1)) := rfl
    rw [hBadCond] at hout
    by_cases hbad : (if decide (i < hst.1.1.1.2.2 + 1) = true then true
        else decide (maxSkip < i - hst.1.1.1.2.2 - 1)) = true
    · simp only [hbad, ↓reduceIte] at hout; erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
      dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]; simp_env
      exact ⟨rfl, rfl, hSkMono, fun _ _ h => by cases h⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hout
      have hiLe : i ≤ (u + 1) * (maxSkip + 1) := by
        have hi1 : i ≤ (hst.1.1.1.2.2 : ℕ) + (maxSkip + 1) := by
          have h1 : ¬ i < (hst.1.1.1.2.2 : ℕ) + 1 := fun hc => hbad (by simp [hc])
          have h2 : ¬ maxSkip < i - (hst.1.1.1.2.2 : ℕ) - 1 := fun hc => by simp [h1, hc] at hbad
          omega
        exact le_trans hi1 (by rw [Nat.succ_mul]; exact Nat.add_le_add_right hRi _)
      split_ifs at hout
      · erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
        dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0]; simp_env
        exact ⟨rfl, rfl, hSkMono, fun _ _ h => by cases h⟩
      · rw [mem_support_bind_iff] at hout; obtain ⟨hst', hgen, hout⟩ := hout
        obtain ⟨hh1, hh2⟩ := hybGenUpTo_preserves (sM := sM) (qM := qM) maxSkip jPos _ _ _ hgen
        have hls : hst'.1.1.1.1.2 = hst.1.1.1.1.2 := congrArg (fun x => x.1.1.2) hh1
        have hri : hst'.1.1.1.2.2 = hst.1.1.1.2.2 := congrArg (fun x => x.1.2.2) hh1
        have hskEq : hst'.1.2.2.2.2 = hst.1.2.2.2.2 := congrArg Prod.snd hh2
        rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
        obtain ⟨optM, _, hout⟩ := hout
        dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout; simp_env_at hout
        cases optM with
        | none =>
          erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
          dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0, Expr.v1]; simp_env
          exact ⟨hls, hri, fun idx h => hSkMono idx (hskEq ▸ h), fun _ _ h => by cases h⟩
        | some _ =>
          dsimp only at hout
          rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
          obtain ⟨sk', hsk', hEqOut⟩ := hout
          have hSkInv := hybPrependNewSkippedBody_inv (sM := sM) (qM := qM) maxSkip _ _ hsk'
          erw [support_pure, Set.mem_singleton_iff] at hEqOut
          have hOut1 := eq_pair_fst hEqOut; have hOutHs := eq_pair_fst (eq_pair_snd hEqOut)
          rw [congrArg (fun x => x.1.1.2) (eq_pair_fst hOutHs),
            congrArg (fun x => x.1.2.2) (eq_pair_fst hOutHs),
            eq_pair_snd (eq_pair_snd (eq_pair_snd (eq_pair_snd hOutHs)))]
          dsimp_eval; rw [hls, hri]
          refine ⟨rfl, rfl, fun idx h => ?_, fun _ _ h => by
            rw [hOut1] at h; exact (Option.some.inj h |> eq_pair_fst) ▸ hiLe⟩
          rcases hSkInv idx h with hOld | hLt
          · change hst'.1.2.2.2.2 idx = true at hOld; rw [hskEq] at hOld; exact hSkMono idx hOld
          · exact le_trans (Nat.le_of_lt hLt) hiLe

attribute [local irreducible] receiveBody

private theorem removeFromTransitE_proj {I₁ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle FOps AOps I₁ I₂) {Γ : List (Ty FSig)} (q : ℕ)
    (stE : Expr FOps Γ HHs) (iE : Expr FOps Γ .nat) (ρ : Env (mapPureCtx M.baseTy Γ)) :
    ((compilePureExpr M (removeFromTransitE q stE iE)).eval ρ).1.1 = ((compilePureExpr M stE).eval ρ).1.1 ∧
    ((compilePureExpr M (removeFromTransitE q stE iE)).eval ρ).2.2.2 = ((compilePureExpr M stE).eval ρ).2.2.2 := by
  dsimp only [removeFromTransitE, callE, removeFromTransitBody]; dsimp_eval; exact ⟨rfl, rfl⟩

private theorem hybRecvAfter_step
    {I₀ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT (hybWithSamp I₀) I₂} {qM : HybQM ℓ Pt C encT (hybWithSamp I₀) I₂}
    (maxSkip jPos mSlot : ℕ) (la : Bool)
    (slotDec : Option (∀ {Δ}, Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .ct)) →
      Comp FOps (hybWithSamp I₀) Δ (.opt (FBT .msg))))
    {u : ℕ} {hst : (hybSessStTy ℓ Pt).denote} (hInv : HybInv maxSkip u hst)
    {optRes : Option (ℕ × Plain ℓ)} {hst' : (hybSessStTy ℓ Pt).denote}
    {Γ : List (Ty FSig)} {arg : hDen (.prod (.prod (.opt (FBT .msg)) (.prod (FBT .ad) (.prod .nat (FBT .ct)))) HSt)}
    {ρ : hEnv Γ}
    (hrec : (optRes, hst') ∈ support ((compilePureComp
      (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM)
      (receiveBody (I₀ := I₀) AeadR PrgC 1 1 maxSkip jPos mSlot la slotDec)).eval (.cons arg ρ)))
    (hArg2 : arg.2 = hst) {out : hDen (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (FBT .msg))) HSt)}
    (hNone : optRes = none →
      out.1 = some (.inl ()) ∧ out.2.1.1.1.1.2 = hst'.1.1.1.1.2 ∧
      out.2.1.1.1.2.2 = hst'.1.1.1.2.2 ∧ out.2.1.2.2.2.2 = hst'.1.2.2.2.2)
    (hSome : ∀ i' m', optRes = some (i', m') →
      ∃ optM : Option (Plain ℓ), out.1 = some (.inr (i', optM)) ∧
      out.2.1.1.1.1.2 = hst'.1.1.1.1.2 ∧
      out.2.1.1.1.2.2 = (if decide (hst'.1.1.1.2.2 < i' + 1) = true then i' else hst'.1.1.1.2.2) ∧
      out.2.1.2.2.2.2 = hst'.1.2.2.2.2) :
    HybInv maxSkip (u + 1) out.2 ∧
    (∀ i optM, out.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxSkip + 1)) := by
  obtain ⟨hls, hri, hsk, hiB⟩ := hybReceiveBody_step (sM := sM) (qM := qM)
    maxSkip jPos mSlot la slotDec u arg ρ (hArg2 ▸ hInv.2.1) (hArg2 ▸ hInv.2.2) hrec
  rw [hArg2] at hls hri
  have hr0 : hst'.1.1.1.2.2 ≤ (u + 1) * (maxSkip + 1) :=
    le_trans (hri ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u))
  cases optRes with
  | none =>
    obtain ⟨h1, h2, h3, h4⟩ := hNone rfl
    refine ⟨?_, fun _ _ h => by rw [h1] at h; cases Option.some.inj h⟩
    unfold HybInv; rw [h2, h3, h4]; exact ⟨le_trans (hls ▸ hInv.1) (Nat.le_succ u), hr0, hsk⟩
  | some im =>
    rcases im with ⟨i', m'⟩; obtain ⟨_, h1, h2, h3, h4⟩ := hSome i' m' rfl
    unfold HybInv; rw [h2, h3, h4]
    refine ⟨⟨le_trans (hls ▸ hInv.1) (Nat.le_succ u), ?_, hsk⟩, fun _ _ h => by
      rw [h1] at h; exact (Option.some.inj h |> Sum.inr.inj |> eq_pair_fst) ▸ hiB i' m' rfl⟩
    split_ifs <;> [exact hiB i' m' rfl; exact hr0]

private theorem hybRecvBody_step (isInj : Bool)
    {I₀ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT (hybWithSamp I₀) I₂} {qM : HybQM ℓ Pt C encT (hybWithSamp I₀) I₂}
    (maxSkip qSim jPos mSlot : ℕ) (la : Bool)
    (slotDec : Option (∀ {Δ}, Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .ct)) →
      Comp FOps (hybWithSamp I₀) Δ (.opt (FBT .msg))))
    (u : ℕ) {Γ : List (Ty FSig)} (qry : hDen (.prod (FBT .ad) (.prod .nat (FBT .ct))))
    (hst : (hybSessStTy ℓ Pt).denote) (ρ : hEnv Γ) (hInv : HybInv maxSkip u hst)
    {out : hDen (.prod (.opt (CryptoGames.FSAEAD.Costed.rrTy (FBT .msg))) HSt)}
    (hout : out ∈ support ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM)
      (if isInj then injectBody (I₀ := I₀) AeadR PrgC 1 1 maxSkip qSim jPos mSlot la slotDec
       else deliverBody (I₀ := I₀) AeadR PrgC 1 1 maxSkip qSim jPos mSlot la slotDec)).eval (.cons (qry, hst) ρ))) :
    HybInv maxSkip (u + 1) out.2 ∧
    (∀ i optM, out.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxSkip + 1)) := by
  cases isInj
  · simp only [Bool.false_eq_true, ↓reduceIte] at hout
    dsimp only [deliverBody, callC, compilePureComp, Comp.eval] at hout
    split_ifs at hout
    · erw [support_pure, Set.mem_singleton_iff] at hout
      exact ⟨(eq_pair_snd hout) ▸ hInv.mono (Nat.le_succ u), fun _ _ h => by rw [eq_pair_fst hout] at h; cases h⟩
    · dsimp_eval_at hout; split at hout
      · erw [support_pure, Set.mem_singleton_iff] at hout
        exact ⟨(eq_pair_snd hout) ▸ hInv.mono (Nat.le_succ u), fun _ _ h => by rw [eq_pair_fst hout] at h; cases h⟩
      · rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
        obtain ⟨⟨optRes, hst'⟩, hrec, hout⟩ := hout
        dsimp only [compilePureExpr, mapPureVar, Expr.eval, Expr.v0] at hout
        refine hybRecvAfter_step maxSkip jPos mSlot la slotDec hInv hrec rfl (fun hN => ?_) (fun i' m' hS => ?_)
        · subst hN; erw [support_pure, Set.mem_singleton_iff] at hout
          exact ⟨eq_pair_fst hout, congrArg (fun x => x.1.1.1.1.2) (eq_pair_snd hout),
            congrArg (fun x => x.1.1.1.2.2) (eq_pair_snd hout), congrArg (fun x => x.1.2.2.2.2) (eq_pair_snd hout)⟩
        · subst hS; erw [support_pure, Set.mem_singleton_iff] at hout
          have hOutHs := eq_pair_fst (eq_pair_snd hout)
          have hMeta := congrArg (fun x => x.1.1) hOutHs
          have hTail := congrArg (fun x => x.2.2.2) hOutHs
          rw [(removeFromTransitE_proj _ _ _ _ _).1] at hMeta
          rw [(removeFromTransitE_proj _ _ _ _ _).2] at hTail
          exact ⟨_, eq_pair_fst hout, congrArg (fun x => x.1.2) hMeta,
            congrArg (fun x => x.2.2) hMeta, congrArg Prod.snd hTail⟩
  · simp only [↓reduceIte] at hout
    dsimp only [injectBody, callC, compilePureComp, Comp.eval] at hout
    split_ifs at hout
    · erw [support_pure, Set.mem_singleton_iff] at hout
      exact ⟨(eq_pair_snd hout) ▸ hInv.mono (Nat.le_succ u), fun _ _ h => by rw [eq_pair_fst hout] at h; cases h⟩
    · rw [bind_assoc, pure_bind, mem_support_bind_iff] at hout
      obtain ⟨⟨optRes, hst'⟩, hrec, hout⟩ := hout
      dsimp_eval_at hout
      refine hybRecvAfter_step maxSkip jPos mSlot la slotDec hInv hrec rfl (fun hN => ?_) (fun i' m' hS => ?_)
      · subst hN; erw [support_pure, Set.mem_singleton_iff] at hout
        exact ⟨eq_pair_fst hout, congrArg (fun x => x.1.1.1.1.2) (eq_pair_snd hout),
          congrArg (fun x => x.1.1.1.2.2) (eq_pair_snd hout), congrArg (fun x => x.1.2.2.2.2) (eq_pair_snd hout)⟩
      · subst hS; erw [support_pure, Set.mem_singleton_iff] at hout
        have hOutHs := eq_pair_fst (eq_pair_snd hout)
        have hMeta := congrArg (fun x => x.1.1) hOutHs
        have hTail := congrArg (fun x => x.2.2.2) hOutHs
        rw [(removeFromTransitE_proj _ _ _ _ _).1] at hMeta
        rw [(removeFromTransitE_proj _ _ _ _ _).2] at hTail
        exact ⟨_, eq_pair_fst hout, congrArg (fun x => x.1.2) hMeta,
          congrArg (fun x => x.2.2) hMeta, congrArg Prod.snd hTail⟩

attribute [local irreducible] deliverBody injectBody

private theorem hybPostSend_step {maxSkip u : ℕ} {hst hst' : (hybSessStTy ℓ Pt).denote}
    (hInv : HybInv maxSkip u hst) (hh1 : hst'.1.1 = hst.1.1) (hh2 : hst'.1.2.2.2 = hst.1.2.2.2)
    {ct : (wireSaltCtT (ℓ := ℓ) (Pt := Pt)).denote} (hct : WireCtBounded ct)
    {out : hDen (.prod (.opt (.prod .nat (FBT .ct))) HSt)}
    (hOut1 : out.1 = some (hst.1.1.1.1.2 + 1, ct)) (hOutLs : out.2.1.1.1.1.2 = hst.1.1.1.1.2 + 1)
    (hOutRi : out.2.1.1.1.2.2 = hst'.1.1.1.2.2) (hOutSk : out.2.1.2.2.2.2 = hst'.1.2.2.2.2) :
    HybInv maxSkip (u + 1) out.2 ∧ (∀ cv, out.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2) := by
  have hri := congrArg (fun x => x.1.2.2) hh1; have hskEq := congrArg Prod.snd hh2
  unfold HybInv; rw [hOutLs, hOutRi, hOutSk, hri, hskEq]
  refine ⟨⟨Nat.succ_le_succ hInv.1,
    le_trans hInv.2.1 (Nat.mul_le_mul_right _ (Nat.le_succ u)),
    fun idx h => le_trans (hInv.2.2 idx h) (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩, fun cv hcv => ?_⟩
  rw [hOut1] at hcv; have hEq := Option.some.inj hcv
  rw [← eq_pair_fst hEq, ← eq_pair_snd hEq]; exact ⟨Nat.succ_le_succ hInv.1, hct⟩

private abbrev hybSendArgTy (ℓ : ℕ) (Pt : Type) (isCh : Bool) : Ty (fsCostedSig ℓ Pt) :=
  let bt0 := CryptoGames.FSAEAD.Costed.bt (SS := BitVec 256) (RS := BitVec 256)
    (AD := Header Pt × LibsignalMsgPublicPart) (Pub := Unit) (M := Plain ℓ) (C := LCt)
  if isCh then .prod (bt0 .ad) (.prod (bt0 .msg) (bt0 .msg)) else .prod (bt0 .ad) (bt0 .msg)

private abbrev hybSendComp {I₀ : Iface FSig T} (isCh : Bool) (maxSkip jPos mSlot : ℕ)
    (idealS : ∀ {Δ}, Expr FOps Δ (.prod .nat (FBT .ad)) → Comp FOps (hybWithSamp I₀) Δ (FBT .ct))
    (slotEnc : Option (∀ {Δ}, Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .msg)) →
      Comp FOps (hybWithSamp I₀) Δ (FBT .ct))) {Γ : List (Ty FSig)} :
    Comp FOps (hybWithSamp I₀) (.prod (hybSendArgTy ℓ Pt isCh) HSt :: Γ)
      (.prod (.opt (.prod .nat (FBT .ct))) HSt) :=
  match isCh with
  | false => transmitBody (I₀ := I₀) AeadR PrgC 1 1 maxSkip jPos mSlot idealS slotEnc
  | true => challengeBody (I₀ := I₀) AeadR PrgC 1 1 maxSkip jPos mSlot idealS slotEnc

private theorem hybSendBody_step (isCh : Bool)
    {I₀ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT (hybWithSamp I₀) I₂} {qM : HybQM ℓ Pt C encT (hybWithSamp I₀) I₂}
    (ps : PostSpec T) (maxSkip jPos mSlot : ℕ)
    (idealS : ∀ {Δ}, Expr FOps Δ (.prod .nat (FBT .ad)) → Comp FOps (hybWithSamp I₀) Δ (FBT .ct))
    (slotEnc : Option (∀ {Δ}, Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .msg)) →
      Comp FOps (hybWithSamp I₀) Δ (FBT .ct)))
    (hIdeal : ∀ {Δ} (a : Expr FOps Δ (.prod .nat (FBT .ad))) (ρ' : Env _),
      ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM) (idealS a)).eval ρ'))
    (hSlot : match slotEnc with
      | none => True
      | some se => ∀ {Δ} (x : Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .msg))) (ρ' : Env _),
          ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM) (se x)).eval ρ'))
    (u : ℕ) {Γ : List (Ty FSig)} (am : hDen (hybSendArgTy ℓ Pt isCh))
    (hst : (hybSessStTy ℓ Pt).denote) (ρ : hEnv Γ) (hInv : HybInv maxSkip u hst) :
    ps.P (fun out => HybInv maxSkip (u + 1) out.2 ∧
        ∀ cv, out.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2)
      ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM)
        (hybSendComp (I₀ := I₀) isCh maxSkip jPos mSlot idealS slotEnc)).eval (.cons (am, hst) ρ)) := by
  cases isCh <;> (
    dsimp only [hybSendComp, transmitBody, challengeBody, callC, compilePureComp, Comp.eval]
    split_ifs
    · exact ps.ret ⟨hInv.mono (Nat.le_succ u), fun _ h => by cases h⟩
    · refine ps.bind (ps.of_supp fun _ hgen =>
        hybGenUpTo_preserves (sM := sM) (qM := qM) maxSkip jPos _ _ _ hgen) fun _ ⟨hh1, hh2⟩ => ?_
      rw [bind_assoc, pure_bind]
      refine ps.bind (match slotEnc, hSlot with
        | none, _ => hybEncIdxBody_wireCtBounded (sM := sM) (qM := qM) ps mSlot idealS none hIdeal trivial _ _
        | some se, hS => hybEncIdxBody_wireCtBounded (sM := sM) (qM := qM) ps mSlot idealS (some se) hIdeal hS _ _)
        fun _ hct => ps.ret (hybPostSend_step hInv hh1 hh2 hct rfl rfl rfl rfl))

attribute [local irreducible] transmitBody challengeBody

private theorem hybChallengeBody_step
    {I₀ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT (hybWithSamp I₀) I₂} {qM : HybQM ℓ Pt C encT (hybWithSamp I₀) I₂}
    (ps : PostSpec T) (maxSkip jPos mSlot : ℕ)
    (idealS : ∀ {Δ}, Expr FOps Δ (.prod .nat (FBT .ad)) → Comp FOps (hybWithSamp I₀) Δ (FBT .ct))
    (slotEnc : Option (∀ {Δ}, Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .msg)) →
      Comp FOps (hybWithSamp I₀) Δ (FBT .ct)))
    (hIdeal : ∀ {Δ} (a : Expr FOps Δ (.prod .nat (FBT .ad))) (ρ' : Env _),
      ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM) (idealS a)).eval ρ'))
    (hSlot : match slotEnc with
      | none => True
      | some se => ∀ {Δ} (x : Expr FOps Δ (.prod (.prod .nat (FBT .ad)) (FBT .msg))) (ρ' : Env _),
          ps.P WireCtBounded ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM) (se x)).eval ρ'))
    (u : ℕ) {Γ : List (Ty FSig)} (am : hDen (.prod (FBT .ad) (.prod (FBT .msg) (FBT .msg))))
    (hst : (hybSessStTy ℓ Pt).denote) (ρ : hEnv Γ) (hInv : HybInv maxSkip u hst) :
    ps.P (fun out => HybInv maxSkip (u + 1) out.2 ∧
        ∀ cv, out.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2)
      ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM)
        (challengeBody (I₀ := I₀) AeadR PrgC 1 1 maxSkip jPos mSlot idealS slotEnc)).eval (.cons (am, hst) ρ)) :=
  hybSendBody_step true (I₀ := I₀) (I₂ := I₂) (sM := sM) (qM := qM) ps maxSkip jPos mSlot idealS slotEnc hIdeal hSlot u am hst ρ hInv

private theorem hybSenderKey_preserves
    {I₀ : Iface FSig T} {I₂ : Iface (atomicSig ℓ Pt) T}
    {sM : HybSM ℓ Pt C encT (hybWithSamp I₀) I₂} {qM : HybQM ℓ Pt C encT (hybWithSamp I₀) I₂}
    (qSim : ℕ) {Γ : List (Ty FSig)} (hst : (hybSessStTy ℓ Pt).denote) (ρ : hEnv Γ)
    {out : hDen (.prod (FBT .ss) HSt)}
    (hout : out ∈ support ((compilePureComp (mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM)
      (senderKeyBody (I₀ := I₀) AeadR PrgC 1 1 qSim)).eval (.cons hst ρ))) :
    out.2.1 = hst.1 := by
  let M := mkHybBundle (I₁ := hybWithSamp I₀) (I₂ := I₂) C encT idOf sM qM
  have hRev : ∀ {Δ : List (Ty FSig)} (s0 : (hybSessStTy ℓ Pt).denote) (ρ' : hEnv Δ) {o},
      o ∈ support ((compilePureComp M (revealBody (I₀ := I₀) AeadR PrgC 1 1)).eval (.cons s0 ρ')) → o.2.1 = s0.1 := by
    intro _ ⟨_, s2⟩ _ _ hmem
    rcases s2 with _ | (_ | _) <;> (
      dsimp only [revealBody, compilePureComp, Comp.eval] at hmem; dsimp_eval_at hmem)
    · erw [mem_support_bind_iff] at hmem; obtain ⟨_, _, hEq⟩ := hmem
      erw [support_pure, Set.mem_singleton_iff] at hEq; subst hEq; rfl
    · erw [support_pure, Set.mem_singleton_iff] at hmem; subst hmem; rfl
    · erw [mem_support_bind_iff] at hmem; obtain ⟨_, _, hEq⟩ := hmem
      erw [support_pure, Set.mem_singleton_iff] at hEq; subst hEq; rfl
  have h1 : (compilePureExpr M (hsCorrAt (Expr.fst Expr.v0))).eval (.cons hst ρ) = hst.1.1.1.2.1 := rfl
  dsimp only [senderKeyBody, callC, compilePureComp, Comp.eval] at hout; rw [h1] at hout
  cases hc1 : hst.1.1.1.2.1 with
  | none => rw [hc1] at hout; exact hRev hst ρ hout
  | some c =>
    rw [hc1] at hout; dsimp only at hout
    have h2 : (compilePureExpr M (hsCorrKey (Expr.fst Expr.v1))).eval (.cons c (.cons hst ρ)) = hst.1.2.2.2.1 := rfl
    rw [h2] at hout
    cases hc2 : hst.1.2.2.2.1 with
    | none => rw [hc2] at hout; dsimp only at hout; erw [pure_bind] at hout; exact hRev hst _ hout
    | some _ =>
      rw [hc2] at hout; dsimp_eval_at hout; erw [mem_support_bind_iff] at hout
      obtain ⟨_, _, hEq⟩ := hout; erw [support_pure, Set.mem_singleton_iff] at hEq; subst hEq; rfl

end HybUnified

private theorem compilePureComp_bind_ret_pair_eval {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {t₁ t₂ r : Ty S₁} (body : Comp O₁ I₁ [.prod t₁ t₂, t₁, t₂] r)
    (x : (mapTy M.baseTy t₁).denote) (y : (mapTy M.baseTy t₂).denote) :
    (compilePureComp M (.bind (.ret (.pair (.var .zero) (.var (.succ .zero)))) body)).eval
      (.cons x (.cons y .nil)) =
    (compilePureComp M body).eval (.cons (x, y) (.cons x (.cons y .nil))) := by
  dsimp only [compilePureComp, Comp.eval, compilePureExpr, mapPureVar, Expr.eval, Env.get]
  exact pure_bind (x, y) _

private theorem compilePureComp_bind_ret_var1_eval {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (M : PureMacroBundle O₁ O₂ I₁ I₂) {t₁ t₂ r : Ty S₁} (body : Comp O₁ I₁ [t₂, t₁, t₂] r)
    (x : (mapTy M.baseTy t₁).denote) (y : (mapTy M.baseTy t₂).denote) :
    (compilePureComp M (.bind (.ret (.var (.succ .zero))) body)).eval
      (.cons x (.cons y .nil)) =
    (compilePureComp M body).eval (.cons y (.cons x (.cons y .nil))) := by
  dsimp only [compilePureComp, Comp.eval, compilePureExpr, mapPureVar, Expr.eval, Env.get]
  exact pure_bind y _

/-! ## 3. Real & Slot Step Instantiations & `runLazyPubSess` Raw Answer Invariant -/

private abbrev realHybI₀ (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  Iface.withSamp (CryptoGames.PRG.Costed.prgIface (fsCostedSig ℓ Pt))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad))
      (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)

private abbrev realHybI (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  (realHybI₀ ℓ Pt C encT).withSamp
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

private abbrev slotHybI₀ (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  CryptoGames.OTCCA.Costed.otccaIface (S := fsCostedSig ℓ Pt)
    (.prod .nat (CryptoGames.FSAEAD.Costed.bt .ad)) (CryptoGames.FSAEAD.Costed.bt .msg)
    (CryptoGames.FSAEAD.Costed.bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1

private abbrev slotHybI (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :=
  (slotHybI₀ ℓ Pt C encT).withSamp
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))

/-- `BitCodec`-free raw answer invariant guaranteed by `runLazyPubSess` on simulated sessions. -/
@[expose] def RouterRawAns (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (u : ℕ) :
    (g : FSAEADTag) → ((fsaeadHeaderIface ℓ Pt).dom g).denote → ((fsaeadHeaderIface ℓ Pt).cod g).denote → Prop
  | .tr, _, optCv | .ch, _, optCv => ∀ cv, optCv = some cv →
      (lctOfV (ℓ := ℓ) (Pt := Pt) cv).1 ≤ u + 1 ∧
      (lctOfV (ℓ := ℓ) (Pt := Pt) cv).2.1.1.length ≤ 32 * (2 * (ℓ / 32) + 24)
  | .cs, _, optSv => ∀ sv, optSv = some sv →
      (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u
  | .cr, _, optSR => optSR = none
  | .dl, (_, cvIn), optRr | .ij, (_, cvIn), optRr =>
      ∀ i optPm,
        Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
          (fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2))) optRr =
          some (ReceiveResult.accepted i optPm) →
        i ≤ (u + 1) * (maxForwardJumps + 1) ∧
        (∀ pm, optPm = some pm → lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 = some pm.1)

/-- Per-session router table invariant after `u` multi-session queries. -/
def RouterStInv (ℓ : ℕ) (Pt : Type) (u : ℕ) (rSt : (routerStTy ℓ Pt).denote) : Prop :=
  (∀ s hst, (rSt.1 s).2 = some hst → HybStInv u hst) ∧
  (∀ s st, (rSt.2 s).2 = some st → HybStInv u st.1)

theorem RouterStInv.mono {ℓ : ℕ} {Pt : Type} {u₁ u₂ : ℕ} {rSt : (routerStTy ℓ Pt).denote}
    (hu : u₁ ≤ u₂) (h : RouterStInv ℓ Pt u₁ rSt) : RouterStInv ℓ Pt u₂ rSt :=
  ⟨fun s hst hs => (h.1 s hst hs).mono hu, fun s st hs => (h.2 s st hs).mono hu⟩

theorem RouterStInv.init (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    RouterStInv ℓ Pt 0
      ((initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit])).eval (.cons (t := .unit) () .nil)) := by
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩ <;>
    (dsimp only [initRouterStExpr, emptySaltSlotAtomExpr, Expr.eval] at h; cases h)

theorem routerQueryMacro_eval_same {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt) (stage la : Bool) (j qR : ℕ) (g : FSHdrTag)
    (payload : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote) (rSt : (routerStTy ℓ Pt).denote) :
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g).eval
      (.cons (j, payload) (.cons rSt .nil)) =
      (((fsaeadHeaderIface ℓ Pt).dec (toFsTag g) payload <$>
          query ((fsaeadHeaderIface ℓ Pt).enc (toFsTag g) payload)) >>=
        fun v => pure (v, rSt)) := by
  dsimp only [routerQueryMacro]; change (if decide (j = j) = true then _ else _) = _
  rw [decide_eq_true rfl]; simp only [↓reduceIte]; rfl

section StepAndRouter

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "pBnd" => prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "mBnd" => multiMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "qSlot" => qSlotRawLocal ℓ Pt C Dh encPt encT idOf lam
local notation "HSt0" => CryptoGames.FSAEAD.Thm5.Costed.stTy (CK := BitVec 256) (MK := BitVec 256)
  (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
local notation "FBT0" => CryptoGames.FSAEAD.Costed.bt (SS := BitVec 256) (RS := BitVec 256)
  (AD := Header Pt × LibsignalMsgPublicPart) (Pub := Unit) (M := Plain ℓ) (C := LCt)

private theorem realIdeal_wireCtBounded {Δ}
    (a : Expr (fsHybOps ℓ Pt C encT idOf) Δ (.prod .nat (FBT0 .ad)))
    (ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    (PostSpec.supp _).P WireCtBounded ((compilePureComp pBnd
      (Comp.sample (I := realHybI ℓ Pt C encT) (Sum.inl (Sum.inr ())) a)).eval ρ') := by
  intro _ hcV; dsimp only [compilePureComp, Comp.eval, prgZeroMacroBundle] at hcV
  erw [pure_bind, compWkTop1_eval] at hcV; exact sampleIdealComp_wireCtBounded _ _ hcV

private theorem compilePureComp_mkHybBundle_multi {Δ r}
    (c : Comp (fsHybOps ℓ Pt C encT idOf) (slotHybI ℓ Pt C encT) Δ r) :
    compilePureComp (mkHybBundle (Pt := Pt) C encT idOf (mBnd).sampMacro (mBnd).queryMacro) c =
      compilePureComp mBnd c := rfl

private theorem slotIdeal_wireCtBounded (nf : Bool) (qSim : ℕ) {Δ}
    (a : Expr (fsHybOps ℓ Pt C encT idOf) Δ (.prod .nat (FBT0 .ad)))
    (ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    (PostSpec.sim (qSlot nf qSim)).P WireCtBounded
      ((compilePureComp (mkHybBundle (Pt := Pt) C encT idOf (mBnd).sampMacro (mBnd).queryMacro)
        (Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) a)).eval ρ') :=
  (PostSpec.sim _).of_supp fun _ hcV => by
    rw [compilePureComp_mkHybBundle_multi] at hcV
    dsimp only [compilePureComp, Comp.eval, multiMacroBundle] at hcV
    erw [pure_bind, compWkTop1_eval] at hcV; exact sampleIdealComp_wireCtBounded _ _ hcV

private theorem slotEnc_wireCtBounded (nf : Bool) (qSim : ℕ) {Δ}
    (x : Expr (fsHybOps ℓ Pt C encT idOf) Δ (.prod (.prod .nat (FBT0 .ad)) (FBT0 .msg)))
    (ρ' : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Δ)) :
    (PostSpec.sim (qSlot nf qSim)).P WireCtBounded
      ((compilePureComp (mkHybBundle (Pt := Pt) C encT idOf (mBnd).sampMacro (mBnd).queryMacro) (.bind
        (Comp.query (I := slotHybI ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc x)
        (.caseOpt (.var .zero)
          (Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) (.fst (exprWk1 x)))
          (.ret (.var .zero))))).eval ρ') := by
  rw [compilePureComp_mkHybBundle_multi]; intro tbl _ hout
  dsimp only [compilePureComp, Comp.eval] at hout
  erw [bind_assoc, pure_bind, compWkTop1_eval, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hout
  obtain ⟨⟨optCv, tbl1⟩, hq, hout⟩ := hout; dsimp only [multiMacroBundle] at hq
  have hB := simulateQ_qSlotRawLocal_enc_wireCtBounded C Dh encPt encT idOf lam nf qSim _ tbl hq
  dsimp only [compilePureExpr, mapPureVar, Expr.eval] at hout
  rcases optCv with _ | cV
  · exact (PostSpec.sim _).of_supp (fun _ hcV => by
      dsimp only [multiMacroBundle] at hcV; erw [pure_bind, compWkTop1_eval] at hcV
      exact sampleIdealComp_wireCtBounded _ _ hcV) tbl1 _ hout
  · erw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hout
    rw [hout]; exact hB cV rfl

private theorem realCsStep_inv (qSim : ℕ) (la : Bool) (u : ℕ)
    (hst : (hybSessStTy ℓ Pt).denote) (hInv : HybStInv u hst)
    (out : (Ty.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))) (hybSessStTy ℓ Pt)).denote)
    (hout : out ∈ support ((realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la).eval (.cons () (.cons hst .nil)))) :
    HybStInv (u + 1) out.2 ∧ (∀ sv, out.1 = some sv → (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u) := by
  dsimp only [realCsStep] at hout
  erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam),
    compilePureComp_bind_ret_var1_eval] at hout
  dsimp only [CryptoGames.FSAEAD.Thm5.Costed.corruptSenderBody, compilePureComp, Comp.eval] at hout
  split_ifs at hout
  · erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
    exact ⟨hInv.mono (Nat.le_succ u), fun _ h => by cases h⟩
  · erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
    exact ⟨hInv.mono (Nat.le_succ u), fun _ h => by cases h⟩
  · erw [mem_support_bind_iff] at hout; obtain ⟨⟨_, _⟩, hsk, hout⟩ := hout
    erw [support_pure, Set.mem_singleton_iff] at hout; rw [hout]
    have hEq := hybSenderKey_preserves (C := C) (encT := encT) (idOf := idOf)
      (sM := (pBnd).sampMacro) (qM := (pBnd).queryMacro) qSim hst _ hsk
    refine ⟨⟨le_trans ((congrArg (fun x => x.1.1.1.2) hEq) ▸ hInv.1) (Nat.le_succ u),
      le_trans ((congrArg (fun x => x.1.1.2.2) hEq) ▸ hInv.2.1) (Nat.mul_le_mul_right _ (Nat.le_succ u)),
      fun idx h => le_trans (hInv.2.2 idx ((congrArg (fun x => x.2.2.2.2) hEq) ▸ h))
        (Nat.mul_le_mul_right _ (Nat.le_succ u))⟩, fun _ hsv => by injection hsv with hsv; subst hsv; exact hInv.1⟩

private theorem mapRrWithPubExpr_raw_acc {Γ : List (Ty (atomicSig ℓ Pt))}
    {u : ℕ} {cvIn : (lctT (ℓ := ℓ) (Pt := Pt)).denote} {pub : LibsignalMsgPublicPart}
    (hp : lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 = some pub)
    {rr : (Ty.opt (fsRrT (ℓ := ℓ) (Pt := Pt) PlainT)).denote}
    (hAcc : ∀ i optM, rr = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1))
    (vPub : Var (.opt (fsRrT (ℓ := ℓ) (Pt := Pt) PlainT) :: Γ) lpubT)
    {ρ : Env Γ} (hvPub : (Env.cons rr ρ).get vPub = lpubV (ℓ := ℓ) (Pt := Pt) pub) :
    ∀ i optPm,
      Option.map (fsRrDec (ℓ := ℓ) (Pt := Pt) (msgT := .prod lpubT PlainT)
        (fun pm => (lpubOfV (ℓ := ℓ) (Pt := Pt) pm.1, pm.2)))
        ((mapRrWithPubExpr ℓ Pt C Dh encPt encT lam
          (Γ := .opt (fsRrT (ℓ := ℓ) (Pt := Pt) PlainT) :: Γ) (.var .zero) (.var vPub)).eval (.cons rr ρ)) =
        some (ReceiveResult.accepted i optPm) →
      i ≤ (u + 1) * (maxForwardJumps + 1) ∧
      (∀ pm, optPm = some pm → lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 = some pm.1) := by
  intro i optPm hdec; rcases rr with _ | (_ | ⟨i0, optM0⟩)
  · cases hdec
  · cases hdec
  · have hi0 := hAcc i0 optM0 rfl
    cases optM0 with
    | none =>
      dsimp only [mapRrWithPubExpr, Expr.eval, Option.map, fsRrDec] at hdec
      injection hdec with hrr; injection hrr with hiEq hpmEq; subst hiEq hpmEq
      exact ⟨hi0, fun _ h => by cases h⟩
    | some _ =>
      dsimp only [mapRrWithPubExpr, Expr.eval, Option.map, fsRrDec] at hdec
      simp only [get_cons_zero] at hdec; rw [exprWk1_eval, exprWk1_eval, exprWk1_eval] at hdec
      dsimp only [Expr.eval] at hdec; rw [hvPub, lpubOfV_lpubV] at hdec
      injection hdec with hrr; injection hrr with hiEq hpmEq; subst hiEq hpmEq
      exact ⟨hi0, fun _ hpm => by injection hpm with hpm; subst hpm; exact hp⟩

/-- Bundled lazy-session step invariants shared across real and slot router tables. -/
private structure LazySessSpec {sTy : Ty (atomicSig ℓ Pt)} (SInv : ℕ → sTy.denote → Prop) (u : ℕ) where
  mkInit : Comp aFig8Ops (fsaeadHeaderIface ℓ Pt) [] sTy
  trS : Comp aFig8Ops (fsaeadHeaderIface ℓ Pt) [.prod fig8PubAdT PlainT, sTy] (.prod (.opt lctT) sTy)
  chS : Comp aFig8Ops (fsaeadHeaderIface ℓ Pt) [.prod fig8PubAdT (.prod PlainT PlainT), sTy] (.prod (.opt lctT) sTy)
  csS : Comp aFig8Ops (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt fsSendStT) sTy)
  crS : Comp aFig8Ops (fsaeadHeaderIface ℓ Pt) [.unit, sTy] (.prod (.opt (.prod fsSendStT fsRecvStT)) sTy)
  dlS : Comp aFig8Ops (fsaeadHeaderIface ℓ Pt) [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)
  ijS : Comp aFig8Ops (fsaeadHeaderIface ℓ Pt) [.prod fig8PubAdT lctT, sTy] (.prod (.opt (fsRrT PlainT)) sTy)
  hSMono : ∀ {u₁ u₂ s}, u₁ ≤ u₂ → SInv u₁ s → SInv u₂ s
  hInit : ∀ s0 ∈ support (mkInit.eval .nil), SInv 0 s0
  hTr : ∀ am s0, SInv u s0 → ∀ o ∈ support (trS.eval (.cons am (.cons s0 .nil))),
    SInv (u + 1) o.2 ∧ ∀ cv, o.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2
  hCh : ∀ am s0, SInv u s0 → ∀ o ∈ support (chS.eval (.cons am (.cons s0 .nil))),
    SInv (u + 1) o.2 ∧ ∀ cv, o.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2
  hCs : ∀ s0, SInv u s0 → ∀ o ∈ support (csS.eval (.cons () (.cons s0 .nil))),
    SInv (u + 1) o.2 ∧ ∀ sv, o.1 = some sv → (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u
  hCr : ∀ s0, SInv u s0 → ∀ o ∈ support (crS.eval (.cons () (.cons s0 .nil))), SInv (u + 1) o.2 ∧ o.1 = none
  hDl : ∀ qry s0, SInv u s0 → ∀ o ∈ support (dlS.eval (.cons qry (.cons s0 .nil))),
    SInv (u + 1) o.2 ∧ ∀ i optM, o.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1)
  hIj : ∀ qry s0, SInv u s0 → ∀ o ∈ support (ijS.eval (.cons qry (.cons s0 .nil))),
    SInv (u + 1) o.2 ∧ ∀ i optM, o.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1)

private theorem runLazyPubSess_step_raw {sTy : Ty (atomicSig ℓ Pt)} {SInv : ℕ → sTy.denote → Prop} {u : ℕ}
    (sp : LazySessSpec C Dh encPt encT lam SInv u) (g : FSAEADTag)
    (payload : ((fsaeadHeaderIface ℓ Pt).dom g).denote) (entry : Bool × Option sTy.denote)
    (hEntry : ∀ s0, entry.2 = some s0 → SInv u s0)
    {out : ((fsaeadHeaderIface ℓ Pt).cod g).denote × (Bool × Option sTy.denote)} (hout : out ∈ support
      ((runLazyPubSess ℓ Pt C Dh encPt encT lam sp.mkInit sp.trS sp.chS sp.csS sp.crS sp.dlS sp.ijS g).eval
        (.cons payload (.cons entry .nil)))) :
    (∀ s', out.2.2 = some s' → SInv (u + 1) s') ∧ RouterRawAns ℓ Pt u g payload out.1 := by
  have hEns : ∀ {Δ} (ρ' : Env Δ) {s0 : sTy.denote},
      s0 ∈ support (((ensureSessInit ℓ Pt C Dh encPt encT lam sp.mkInit).renameM renId1).eval
        (.cons entry.2 ρ')) → SInv u s0 := by
    intro _ _ _ hmem; rw [renId1_eval] at hmem
    rcases he : entry.2 with _ | _
    · rw [he] at hmem; dsimp only [ensureSessInit, Comp.eval, Expr.eval, Env.get] at hmem
      rw [renEmpty_eval] at hmem; exact sp.hSMono (Nat.zero_le u) (sp.hInit _ hmem)
    · rw [he] at hmem
      simp only [ensureSessInit, Comp.eval, Expr.eval, Env.get, support_pure, Set.mem_singleton_iff] at hmem
      subst hmem; exact hEntry _ he
  cases g with
  | tr =>
    supp_norm [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote]
    rename_i s0 _ o1 o2 ho hS0; rw [renId2_eval] at ho
    obtain ⟨hS', hCv⟩ := sp.hTr _ s0 hS0 (o1, o2) ho
    exact ⟨fun _ hs' => hs' ▸ hS', fun cv hcv => let ⟨h1, h2⟩ := hCv cv hcv; ⟨h1, wireSaltCtOfV_ser_len h2⟩⟩
  | ch =>
    supp_norm [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote]
    rename_i s0 _ o1 o2 ho hS0; rw [renId2_eval] at ho
    obtain ⟨hS', hCv⟩ := sp.hCh _ s0 hS0 (o1, o2) ho
    exact ⟨fun _ hs' => hs' ▸ hS', fun cv hcv => let ⟨h1, h2⟩ := hCv cv hcv; ⟨h1, wireSaltCtOfV_ser_len h2⟩⟩
  | cs =>
    cases payload; supp_norm [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote]
    rename_i s0 _ o1 o2 ho hS0; rw [renUnit2_eval] at ho
    obtain ⟨hS', hR⟩ := sp.hCs s0 hS0 (o1, o2) ho
    exact ⟨fun _ hs' => hs' ▸ hS', hR⟩
  | cr =>
    cases payload; supp_norm [runLazyPubSess, Comp.eval, Expr.eval, Env.get, Ty.denote]
    rename_i s0 _ o1 o2 ho hS0; rw [renUnit2_eval] at ho
    obtain ⟨hS', hR⟩ := sp.hCr s0 hS0 (o1, o2) ho
    exact ⟨fun _ hs' => hs' ▸ hS', hR⟩
  | dl | ij =>
    rcases payload with ⟨hdr, cvIn⟩; dsimp only [runLazyPubSess, Comp.eval, Ty.denote] at hout
    have hpub : (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam)
        (lPubOfExpr ℓ Pt C encT (Γ := [.prod ReductionDsl.fig8HdrT lctT, .prod .bool (.opt sTy)])
          (.snd (.snd (.var .zero))))).eval (.cons (hdr, cvIn) (.cons entry .nil)) =
        (lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2).map (lpubV (ℓ := ℓ) (Pt := Pt)) := by
      rw [liftFsExpr_eval (Dh := Dh) (encPt := encPt) (lam := lam), lPubOfExpr_eval]; rfl
    rw [hpub] at hout
    cases hp : lPubOf protoSignalCodec (lctOfV (ℓ := ℓ) (Pt := Pt) cvIn).2 with
    | none =>
      rw [hp] at hout; dsimp only [Option.map, Comp.eval, Expr.eval] at hout; simp_env_at hout
      erw [support_pure, Set.mem_singleton_iff] at hout; subst hout
      refine ⟨fun s' hs' => sp.hSMono (Nat.le_succ u) (hEntry s' hs'), ?_⟩
      first | exact fun _ _ h => by cases h
            | (by_cases hb : entry.1 = true <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] <;>
                intro _ _ h <;> cases h)
    | some pub =>
      rw [hp] at hout; dsimp only [Option.map, Comp.eval, Expr.eval, Ty.denote] at hout; simp_env_at hout
      erw [pure_bind, mem_support_bind_iff] at hout; obtain ⟨s0, hs0, hout⟩ := hout
      erw [pure_bind, mem_support_bind_iff] at hout; obtain ⟨o, ho, hout⟩ := hout
      erw [pure_bind, support_pure, Set.mem_singleton_iff] at hout; subst hout; rw [renId2_eval] at ho
      have ⟨hS', hAcc⟩ : SInv (u + 1) o.2 ∧
          ∀ i optM, o.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1) := by
        first | exact sp.hDl _ s0 (hEns _ hs0) o ho | exact sp.hIj _ s0 (hEns _ hs0) o ho
      exact ⟨fun _ hs' => by injection hs' with hs'; subst hs'; exact hS',
        mapRrWithPubExpr_raw_acc C Dh encPt encT lam hp hAcc (.succ (.succ (.succ (.succ (.succ .zero))))) rfl⟩

private def realLazySpec (la : Bool) (qSim mSlot u : ℕ) :
    LazySessSpec C Dh encPt encT lam (HybStInv (ℓ := ℓ) (Pt := Pt)) u where
  mkInit := initRealSessComp ℓ Pt C Dh encPt encT idOf lam
  trS := realTrStep ℓ Pt C Dh encPt encT idOf lam mSlot mSlot
  chS := realChStep ℓ Pt C Dh encPt encT idOf lam mSlot mSlot
  csS := realCsStep ℓ Pt C Dh encPt encT idOf lam qSim la
  crS := realCrStep ℓ Pt C Dh encPt encT lam
  dlS := realDlStep ℓ Pt C Dh encPt encT idOf lam qSim mSlot mSlot la
  ijS := realIjStep ℓ Pt C Dh encPt encT idOf lam qSim mSlot mSlot la
  hSMono hu h := h.mono hu
  hInit _ h := by
    dsimp only [initRealSessComp, Comp.eval] at h
    rw [mem_support_bind_iff] at h; obtain ⟨_, _, h⟩ := h
    rw [support_pure, Set.mem_singleton_iff] at h; subst h
    exact initHybSessStExpr_inv C Dh encPt encT idOf lam _
  hTr am hst hInv o ho := by
    dsimp only [realTrStep] at ho
    erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam), compilePureComp_bind_ret_pair_eval] at ho
    exact hybSendBody_step false (C := C) (encT := encT) (idOf := idOf) (sM := (pBnd).sampMacro) (qM := (pBnd).queryMacro)
      (PostSpec.supp _) maxForwardJumps mSlot mSlot _ _ (realIdeal_wireCtBounded C encT idOf)
      (fun {_} x ρ' => realIdeal_wireCtBounded C encT idOf (.fst x) ρ')
      u (Γ := [.prod (FBT0 .ad) (FBT0 .msg), HSt0]) am hst (.cons am (.cons hst .nil)) hInv o ho
  hCh am hst hInv o ho := by
    dsimp only [realChStep] at ho
    erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam), compilePureComp_bind_ret_pair_eval] at ho
    exact hybSendBody_step true (C := C) (encT := encT) (idOf := idOf) (sM := (pBnd).sampMacro) (qM := (pBnd).queryMacro)
      (PostSpec.supp _) maxForwardJumps mSlot mSlot _ _ (realIdeal_wireCtBounded C encT idOf)
      (fun {_} x ρ' => realIdeal_wireCtBounded C encT idOf (.fst x) ρ')
      u (Γ := [.prod (FBT0 .ad) (.prod (FBT0 .msg) (FBT0 .msg)), HSt0]) am hst (.cons am (.cons hst .nil)) hInv o ho
  hCs := realCsStep_inv C Dh encPt encT idOf lam qSim la u
  hCr _ h _ ho := by
    dsimp only [realCrStep, Comp.eval, Expr.eval] at ho; simp_env_at ho
    supp_norm; exact h.mono (Nat.le_succ u)
  hDl qry hst hInv _ ho := by
    dsimp only [realDlStep] at ho
    erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam), compilePureComp_bind_ret_pair_eval] at ho
    exact hybRecvBody_step false (C := C) (encT := encT) (idOf := idOf) (sM := (pBnd).sampMacro) (qM := (pBnd).queryMacro)
      maxForwardJumps qSim mSlot mSlot la _ u (Γ := [.prod (FBT0 .ad) (.prod .nat (FBT0 .ct)), HSt0]) qry hst (.cons qry (.cons hst .nil)) hInv ho
  hIj qry hst hInv _ ho := by
    dsimp only [realIjStep] at ho
    erw [support_liftFsCoinComp_eq (Dh := Dh) (encPt := encPt) (lam := lam), compilePureComp_bind_ret_pair_eval] at ho
    exact hybRecvBody_step true (C := C) (encT := encT) (idOf := idOf) (sM := (pBnd).sampMacro) (qM := (pBnd).queryMacro)
      maxForwardJumps qSim mSlot mSlot la _ u (Γ := [.prod (FBT0 .ad) (.prod .nat (FBT0 .ct)), HSt0]) qry hst (.cons qry (.cons hst .nil)) hInv ho

private abbrev SlotStInv {ℓ : ℕ} {Pt : Type} (u : ℕ) (st : (slotSessStTy ℓ Pt).denote) : Prop := HybStInv u st.1

private theorem slotCsStep_inv (qSim : ℕ) (la : Bool) (u : ℕ)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : HybStInv u st.1)
    (out : (Ty.prod (.opt (fsSendStT (ℓ := ℓ) (Pt := Pt))) (slotSessStTy ℓ Pt)).denote)
    (hout : out ∈ support ((slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la).eval
      (.cons () (.cons st .nil)))) :
    HybStInv (u + 1) out.2.1 ∧ (∀ sv, out.1 = some sv → (fsSendStOfV (ℓ := ℓ) (Pt := Pt) sv).lastIndex ≤ u) := by
  rcases st with ⟨hst, tbl⟩
  have hdef : slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la =
    Comp.bind (.ret (.fst (.var (.succ .zero))))
      (.bind ((realCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la).renameM renSwap2)
        (.ret (.pair (.fst (.var .zero))
          (.pair (.snd (.var .zero)) (.snd (.var (.succ (.succ (.succ .zero))))))))) := rfl
  rw [hdef] at hout
  generalize hcs_def : realCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la = cs at hout
  dsimp only [Comp.eval, Expr.eval] at hout; simp_env_at hout
  simp only [pure_bind, renSwap2_eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
  obtain ⟨⟨optS, hst'⟩, hcs, rfl⟩ := hout; rw [← hcs_def] at hcs
  exact realCsStep_inv C Dh encPt encT idOf lam qSim la u hst hInv (optS, hst') hcs

private theorem slotTrStep_inv (stage : Bool) (qSim N u : ℕ)
    (am : (Ty.prod fig8PubAdT (PlainT (ℓ := ℓ) (Pt := Pt))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : SlotStInv u st)
    (o : (Ty.prod (.opt (lctT (ℓ := ℓ) (Pt := Pt))) (slotSessStTy ℓ Pt)).denote)
    (ho : o ∈ support ((slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N).eval
      (.cons am (.cons st .nil)))) :
    SlotStInv (u + 1) o.2 ∧ ∀ cv, o.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2 := by
  rcases st with ⟨hst, tbl⟩; dsimp only [SlotStInv] at hInv ⊢; dsimp only [slotTrStep] at ho
  obtain ⟨⟨z1, tblOut⟩, hrun, hEq⟩ := mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt)
    (idOf := idOf) (lam := lam) stage qSim _ am hst tbl ho
  rw [congrArg Prod.fst hEq, congrArg (fun x => x.2.1) hEq]
  rw [← compilePureComp_mkHybBundle_multi] at hrun; erw [compilePureComp_bind_ret_pair_eval] at hrun
  have h := hybSendBody_step false (C := C) (encT := encT) (idOf := idOf) (sM := (mBnd).sampMacro) (qM := (mBnd).queryMacro)
    (PostSpec.sim (qSlot stage qSim)) maxForwardJumps N N
    (fun {_} a => Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) a)
    (some fun {_} x => .bind (Comp.query (I := slotHybI ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc x)
      (.caseOpt (.var .zero) (Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) (.fst (exprWk1 x))) (.ret (.var .zero))))
    (fun {_} => slotIdeal_wireCtBounded C Dh encPt encT idOf lam stage qSim)
    (fun {_} => slotEnc_wireCtBounded C Dh encPt encT idOf lam stage qSim) u
    (Γ := [.prod (FBT0 .ad) (FBT0 .msg), HSt0]) am hst (.cons am (.cons hst .nil)) hInv
  dsimp only [hybSendComp, hybSendArgTy] at h
  exact h tbl (z1, tblOut) hrun

private theorem slotChStep_inv (stage : Bool) (qSim N u : ℕ)
    (am : (Ty.prod fig8PubAdT (.prod (PlainT (ℓ := ℓ) (Pt := Pt)) (PlainT (ℓ := ℓ) (Pt := Pt)))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : SlotStInv u st)
    (o : (Ty.prod (.opt (lctT (ℓ := ℓ) (Pt := Pt))) (slotSessStTy ℓ Pt)).denote)
    (ho : o ∈ support ((slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N).eval
      (.cons am (.cons st .nil)))) :
    SlotStInv (u + 1) o.2 ∧ ∀ cv, o.1 = some cv → cv.1 ≤ u + 1 ∧ WireCtBounded cv.2 := by
  rcases st with ⟨hst, tbl⟩; dsimp only [SlotStInv] at hInv ⊢; dsimp only [slotChStep] at ho
  obtain ⟨⟨z1, tblOut⟩, hrun, hEq⟩ := mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt)
    (idOf := idOf) (lam := lam) stage qSim _ am hst tbl ho
  rw [congrArg Prod.fst hEq, congrArg (fun x => x.2.1) hEq]
  rw [← compilePureComp_mkHybBundle_multi] at hrun; erw [compilePureComp_bind_ret_pair_eval] at hrun
  exact hybChallengeBody_step (C := C) (encT := encT) (idOf := idOf) (sM := (mBnd).sampMacro) (qM := (mBnd).queryMacro)
    (PostSpec.sim (qSlot stage qSim)) maxForwardJumps N N
    (fun {_} a => Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) a)
    (some fun {_} x => .bind (Comp.query (I := slotHybI ℓ Pt C encT) CryptoGames.OTCCA.Costed.OtccaTag.enc x)
      (.caseOpt (.var .zero) (Comp.sample (I := slotHybI ℓ Pt C encT) (Sum.inl ()) (.fst (exprWk1 x))) (.ret (.var .zero))))
    (slotIdeal_wireCtBounded C Dh encPt encT idOf lam stage qSim)
    (slotEnc_wireCtBounded C Dh encPt encT idOf lam stage qSim) u
    (Γ := [.prod (FBT0 .ad) (.prod (FBT0 .msg) (FBT0 .msg)), HSt0]) am hst (.cons am (.cons hst .nil)) hInv tbl (z1, tblOut) hrun

private theorem slotDlStep_inv (stage la : Bool) (qSim N u : ℕ)
    (qry : (Ty.prod fig8PubAdT (lctT (ℓ := ℓ) (Pt := Pt))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : SlotStInv u st)
    (o : (Ty.prod (.opt (fsRrT (PlainT (ℓ := ℓ) (Pt := Pt)))) (slotSessStTy ℓ Pt)).denote)
    (ho : o ∈ support ((slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la).eval
      (.cons qry (.cons st .nil)))) :
    SlotStInv (u + 1) o.2 ∧ ∀ i optM, o.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1) := by
  rcases st with ⟨hst, tbl⟩; dsimp only [SlotStInv] at hInv ⊢; dsimp only [slotDlStep] at ho
  obtain ⟨⟨_, _⟩, hrun, hEq⟩ := mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt)
    (idOf := idOf) (lam := lam) stage qSim _ qry hst tbl ho
  rw [congrArg Prod.fst hEq, congrArg (fun x => x.2.1) hEq]
  have h1 := mem_support_of_simulateQ_run _ _ tbl hrun; erw [compilePureComp_bind_ret_pair_eval] at h1
  exact hybRecvBody_step false (C := C) (encT := encT) (idOf := idOf) (sM := (mBnd).sampMacro) (qM := (mBnd).queryMacro)
    maxForwardJumps qSim N N la _ u (Γ := [.prod (FBT0 .ad) (.prod .nat (FBT0 .ct)), HSt0]) qry hst (.cons qry (.cons hst .nil)) hInv h1

private theorem slotIjStep_inv (stage la : Bool) (qSim N u : ℕ)
    (qry : (Ty.prod fig8PubAdT (lctT (ℓ := ℓ) (Pt := Pt))).denote)
    (st : (slotSessStTy ℓ Pt).denote) (hInv : SlotStInv u st)
    (o : (Ty.prod (.opt (fsRrT (PlainT (ℓ := ℓ) (Pt := Pt)))) (slotSessStTy ℓ Pt)).denote)
    (ho : o ∈ support ((slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la).eval
      (.cons qry (.cons st .nil)))) :
    SlotStInv (u + 1) o.2 ∧ ∀ i optM, o.1 = some (.inr (i, optM)) → i ≤ (u + 1) * (maxForwardJumps + 1) := by
  rcases st with ⟨hst, tbl⟩; dsimp only [SlotStInv] at hInv ⊢; dsimp only [slotIjStep] at ho
  obtain ⟨⟨_, _⟩, hrun, hEq⟩ := mem_support_liftSlotHybStep_local (Dh := Dh) (encPt := encPt)
    (idOf := idOf) (lam := lam) stage qSim _ qry hst tbl ho
  rw [congrArg Prod.fst hEq, congrArg (fun x => x.2.1) hEq]
  have h1 := mem_support_of_simulateQ_run _ _ tbl hrun; erw [compilePureComp_bind_ret_pair_eval] at h1
  exact hybRecvBody_step true (C := C) (encT := encT) (idOf := idOf) (sM := (mBnd).sampMacro) (qM := (mBnd).queryMacro)
    maxForwardJumps qSim N N la _ u (Γ := [.prod (FBT0 .ad) (.prod .nat (FBT0 .ct)), HSt0]) qry hst (.cons qry (.cons hst .nil)) hInv h1

private def slotLazySpec (stage la : Bool) (qSim N u : ℕ) :
    LazySessSpec C Dh encPt encT lam (SlotStInv (ℓ := ℓ) (Pt := Pt)) u where
  mkInit := initSlotSessComp ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
  trS := slotTrStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N
  chS := slotChStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N
  csS := slotCsStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) qSim la
  crS := slotCrStep ℓ Pt C Dh encPt encT lam
  dlS := slotDlStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la
  ijS := slotIjStep ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage qSim N la
  hSMono hu h := h.mono hu
  hInit _ h := by
    dsimp only [initSlotSessComp, Comp.eval, Expr.eval] at h
    rw [mem_support_bind_iff] at h; obtain ⟨_, _, h⟩ := h
    rw [support_pure, Set.mem_singleton_iff] at h; subst h
    exact initHybSessStExpr_inv C Dh encPt encT idOf lam _
  hTr := slotTrStep_inv C Dh encPt encT idOf lam stage qSim N u
  hCh := slotChStep_inv C Dh encPt encT idOf lam stage qSim N u
  hCs := slotCsStep_inv C Dh encPt encT idOf lam qSim la u
  hCr _ h _ ho := by
    dsimp only [slotCrStep, Comp.eval, Expr.eval] at ho; simp_env_at ho
    supp_norm; exact h.mono (Nat.le_succ u)
  hDl := slotDlStep_inv C Dh encPt encT idOf lam stage la qSim N u
  hIj := slotIjStep_inv C Dh encPt encT idOf lam stage la qSim N u

private theorem tbl_update_inv {α : Type} {Inv : ℕ → α → Prop} {u sIdx : ℕ}
    {tbl : ℕ → Bool × Option α} {e' : Bool × Option α}
    (hMono : ∀ {a}, Inv u a → Inv (u + 1) a)
    (hOld : ∀ k a, (tbl k).2 = some a → Inv u a) (hNew : ∀ a, e'.2 = some a → Inv (u + 1) a) :
    ∀ k a, (if k = sIdx then e' else tbl k).2 = some a → Inv (u + 1) a := fun k a hk => by
  by_cases hks : k = sIdx <;> cond_norm
  · exact hNew a hk
  · exact hMono (hOld k a hk)

end StepAndRouter

/-- For any simulated session `sIdx ≠ j`, `routerQueryMacro` advances `RouterStInv u` to
`RouterStInv (u + 1)` and guarantees `RouterRawAns ℓ Pt u`. -/
theorem routerQueryMacro_step_raw {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (stage la : Bool) (j qR sIdx u : ℕ) (hNe : sIdx ≠ j)
    (g : FSHdrTag) (payload : ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g)).denote)
    {rSt : (routerStTy ℓ Pt).denote} (hrSt : RouterStInv ℓ Pt u rSt)
    {y : ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote × (routerStTy ℓ Pt).denote}
    (hy : y ∈ support ((routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam)
      stage la j qR g).eval (.cons (sIdx, payload) (.cons rSt .nil)))) :
    RouterStInv ℓ Pt (u + 1) y.2 ∧ RouterRawAns ℓ Pt u (toFsTag g) payload y.1 := by
  dsimp only [routerQueryMacro] at hy
  change y ∈ support (if decide (sIdx = j) = true then _ else _) at hy
  rw [decide_eq_false hNe] at hy; simp only [Bool.false_eq_true, ↓reduceIte] at hy
  change y ∈ support (if decide (sIdx < j) = true then _ else _) at hy
  have hRealStep : ∀ mSlotR {z},
      let sp := realLazySpec C Dh encPt encT idOf lam la (2 * qR + 4) mSlotR u
      z ∈ support ((runLazyPubSess ℓ Pt C Dh encPt encT lam sp.mkInit sp.trS sp.chS sp.csS
        sp.crS sp.dlS sp.ijS (toFsTag g)).eval (.cons payload (.cons (rSt.1 sIdx) .nil))) →
      RouterStInv ℓ Pt (u + 1) (fun k => if k = sIdx then z.2 else rSt.1 k, rSt.2) ∧
      RouterRawAns ℓ Pt u (toFsTag g) payload z.1 := fun mSlotR _ hz =>
    let hS := runLazyPubSess_step_raw C Dh encPt encT lam
      (realLazySpec C Dh encPt encT idOf lam la (2 * qR + 4) mSlotR u) (toFsTag g) payload (rSt.1 sIdx) (hrSt.1 sIdx) hz
    ⟨⟨tbl_update_inv (fun h => h.mono (Nat.le_succ u)) hrSt.1 hS.1, (hrSt.mono (Nat.le_succ u)).2⟩, hS.2⟩
  have hSlotStep : ∀ stg {z},
      let sp := slotLazySpec C Dh encPt encT idOf lam stg la (2 * qR + 4) (authHopCutoff maxForwardJumps qR la) u
      z ∈ support ((runLazyPubSess ℓ Pt C Dh encPt encT lam sp.mkInit sp.trS sp.chS sp.csS
        sp.crS sp.dlS sp.ijS (toFsTag g)).eval (.cons payload (.cons (rSt.2 sIdx) .nil))) →
      RouterStInv ℓ Pt (u + 1) (rSt.1, fun k => if k = sIdx then z.2 else rSt.2 k) ∧
      RouterRawAns ℓ Pt u (toFsTag g) payload z.1 := fun stg _ hz =>
    let hS := runLazyPubSess_step_raw C Dh encPt encT lam
      (slotLazySpec C Dh encPt encT idOf lam stg la (2 * qR + 4) (authHopCutoff maxForwardJumps qR la) u)
      (toFsTag g) payload (rSt.2 sIdx) (hrSt.2 sIdx) hz
    ⟨⟨(hrSt.mono (Nat.le_succ u)).1, tbl_update_inv (Inv := SlotStInv (ℓ := ℓ) (Pt := Pt))
      (fun h => h.mono (Nat.le_succ u)) hrSt.2 hS.1⟩, hS.2⟩
  cases stage <;> rcases lt_trichotomy sIdx j with hlt | rfl | hgt
  · rw [decide_eq_true hlt] at hy
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy; rw [renId2_eval] at hz; exact hSlotStep false hz
  · exact absurd rfl hNe
  · rw [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hgt))] at hy
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy; rw [renId2_eval] at hz; exact hRealStep 0 hz
  · rw [decide_eq_true hlt] at hy
    simp only [↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy; rw [renId2_eval] at hz
    exact hRealStep (authHopCutoff maxForwardJumps qR la) hz
  · exact absurd rfl hNe
  · rw [decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hgt))] at hy
    simp only [Bool.false_eq_true, ↓reduceIte, Comp.eval, Expr.eval, Env.get, pure_bind,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨z, hz, rfl⟩ := hy; rw [renId2_eval] at hz; exact hSlotStep true hz

end Computational.Proofs.WordRAM.Session.OuterDFReachWFRouter
