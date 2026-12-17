/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesCompilers -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesAuxSize -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFs -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.TopAssembly -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.Fig8Atomic -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort -- proof-setup: allow-public-import
import Computational.Proofs.SessionCostedFig8.Bundles
import Computational.Proofs.SessionCostedFig8.ProgSizeBounds
import Computational.Proofs.SessionCostedFig8.BucketFSAuthZeroQueries
import Computational.Proofs.SessionCostedFig8.BucketFSAuthCostA
import Computational.Proofs.SessionCostedFig8.BucketFSAuthShort
import Computational.Proofs.SessionCostedFig8.BucketFSAuthPotOK
import Computational.Proofs.SessionCostedFig8.BucketFSAuthCompat
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.SessionShort.FSAEADRed -- proof-setup: allow-public-import

/-!
# Base definitions and costed bundle wiring for `BucketFSAuthBridge`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase

open scoped ENNReal
open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.FSAEAD (MakesAtMostQueries pubRedImpl RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.SM.Construction (Header healEpoch fsaeadMultiHeaderAdIface)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lPubOf GuardedFSInjectShort)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (multiSessSpec sessOffRange onAnySess onSess)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsSpec)
open _root_.CryptoVerification.E2E.Signed.SessionQueries (fsInjQ)
open _root_.CryptoVerification.E2E.Signed.SessionWireQueries (fsEncBadAD fsOutsideClass shortOk
  multiInjectLong GuardedMultiInjectShort)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv fsCostedRedsInst fsAuthCompBoundMix
  fsAuthPrgMix fsAuthSWMix fsAuthCompBoundWith ratchetCostBudget GRedBounded)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (atomicShortB)
open Computational.Proofs.E2E.SessionAuthBridge (MultiSessPubFsAdv multiSessPubToAD
  TwoModeMultiSessBounds RouterAdvCompat)

/-! ## 1. Zero-Query Session Vanishing -/

/-- `fsAuthPrgMix` vanishes whenever `A o` makes `0` `FSAEAD` queries for every `o`. -/
public theorem fsAuthPrgMix_eq_zero_of_zero_queries {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip m : ℕ)
    (A : α → FsAdv Pt ℓ) (h0 : ∀ o, MakesAtMostQueries (A o) 0) :
    fsAuthPrgMix C codec ℓ encT oa idOf maxSkip A m = 0 :=
  BucketFSAuthZeroQueries.fsAuthPrgMix_eq_zero_of_zero_queries C codec ℓ encT oa idOf maxSkip m A h0

/-- `fsAuthSWMix` vanishes whenever `Afalse o` and `Atrue o` make `0` `FSAEAD` queries. -/
public theorem fsAuthSWMix_eq_zero_of_zero_queries {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip q m : ℕ)
    (Afalse Atrue : α → FsAdv Pt ℓ)
    (h0F : ∀ o, MakesAtMostQueries (Afalse o) 0) (h0T : ∀ o, MakesAtMostQueries (Atrue o) 0) :
    fsAuthSWMix C codec ℓ encT oa idOf maxSkip q Afalse Atrue m = 0 :=
  BucketFSAuthZeroQueries.fsAuthSWMix_eq_zero_of_zero_queries C codec ℓ encT oa idOf maxSkip q m
    Afalse Atrue h0F h0T

/-- `fsAuthCompBoundMix` vanishes whenever `A stage la o` makes `0` `FSAEAD` queries. -/
public theorem fsAuthCompBoundMix_eq_zero_of_zero_queries {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip qR : ℕ)
    (A : Bool → Bool → α → FsAdv Pt ℓ)
    (h0 : ∀ stage la o, MakesAtMostQueries (A stage la o) 0) :
    fsAuthCompBoundMix C codec ℓ encT oa idOf maxSkip qR A = 0 :=
  BucketFSAuthZeroQueries.fsAuthCompBoundMix_eq_zero_of_zero_queries C codec ℓ encT oa idOf maxSkip
    qR A h0

/-- `fsAuthCompBoundWith` on `fsCostedRedsInst` vanishes whenever `A stage la` makes `0` queries. -/
public theorem fsAuthCompBoundWith_inst_eq_zero_of_zero_queries
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (A : Bool → Bool → FsAdv Pt ℓ) (h0 : ∀ stage la, MakesAtMostQueries (A stage la) 0) :
    fsAuthCompBoundWith C protoSignalCodec ℓ qR
      (fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR) A = 0 :=
  BucketFSAuthZeroQueries.fsAuthCompBoundWith_inst_eq_zero_of_zero_queries C ℓ encT idOf qR hℓ hinj
    A h0

/-- `E2E.fsAeadAuthMixtureCompBound` on `fsCostedRedsInst` vanishes whenever `A stage la o` makes
`0` `FSAEAD` queries. -/
public theorem fsAeadAuthMixtureCompBound_inst_eq_zero_of_zero_queries
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (oa : ProbComp α)
    (idOf : α → Party → IdentityKey) (qR : ℕ) (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (A : Bool → Bool → α → FsAdv Pt ℓ) (h0 : ∀ stage la o, MakesAtMostQueries (A stage la o) 0) :
    CryptoVerification.E2E.fsAeadAuthMixtureCompBound C protoSignalCodec ℓ oa qR
      (fun o => fsCostedRedsInst C protoSignalCodec ℓ encT (idOf o) qR) A = 0 :=
  BucketFSAuthZeroQueries.fsAeadAuthMixtureCompBound_inst_eq_zero_of_zero_queries C ℓ encT oa idOf
    qR hℓ hinj A h0

/-! ## 2. Shallow & Atomic Multi-Session `(tL, par)`-Bucket Reductions, Cost, Size, & `GRedBounded` -/

section BucketMultiFs

open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp CostedReduction fsaeadHeaderIface
  fig8SmCodec atomicFig8Ops bits)
open _root_.CryptoGames.PRFPRNG (prngSMCodec)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (compCostW)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB atomicShortPubB_imp_shortB)
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts (ckaOpC ckaSampC)
open Computational.Proofs.ReductionDsl.Fig8WeightedParts (fig8AtomicStepBound)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_mono bits_pos bits_succ_le bits_mul_le)
open Computational.Proofs.SessionCostedFig8.BundlesCompilers (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAuxSize (exprSizeW compSizeW ckaOpS ckaSampS)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (fsMultiQueryC fsMultiQueryS
  compListMNodes compQueryCount)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFs (compileFsMultiAtomic
  compileFsMultiAtomic_gRedBounded compileFsMultiAtomic_routerAdvCompat
  compileFsMultiAtomic_isQueryBoundP compileFsMultiAtomic_makesAtMostQueries
  compileFsMultiAtomic_encMsgsOk compileFsMultiAtomic_guardedFSInjectShort)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (redFSAuthMultiBucketProg
  redFSAuthMultiBucketProg_totalQueries initFSMultiBucketAuthEStateC hooksFSMultiBucketAuthC
  lookupMultiBucketFC rootFSMultiBucketAuthC fsMultiBucketAuthStartSendC fsMultiBucketAuthStartRecvC
  fsMultiBucketAuthFsSendC fsMultiBucketAuthFsRecvC fsMultiBucketAuthCommitC
  fsMultiBucketAuthRevealC rangeListBucketC)
open _root_.CryptoGames.SM.Engine (deliverEC injectEC vSendC vSendStep1C vRecvC vRecvStep1C commitEC)

/-- Definitional 6-conjunct `FsOk` predicate matching `CryptoVerification.LibsignalSession.FsOk`. -/
@[expose] public def BucketFsOk {Pt : Type} [DecidableEq Pt] (ℓ qR qd : ℕ)
    (R : CryptoGames.FSAEAD.RatchetAdversary (BitVec 256) (BitVec 256) (Header Pt)
      (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32) : Prop :=
  CryptoGames.FSAEAD.MakesAtMostQueries R qR ∧
    CryptoGames.FSAEAD.MakesAtMostDecQueries R qd ∧
    CryptoGames.FSAEAD.EqualPubChallenges R ∧
    CryptoGames.FSAEAD.AllQueriesInOneADClass (fun h : Header Pt => h.1) R ∧
    CryptoGames.FSAEAD.EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1.shortB) R ∧
    GuardedFSInjectShort R

public theorem healEpoch_le_of_forall_some {tL : Option ℕ} {qep : ℕ}
    (htL : ∀ x, tL = some x → x ≤ qep + 3) : healEpoch tL ≤ qep + 6 := by
  cases tL with | none => simp [healEpoch] | some x => have := htL x rfl; simp [healEpoch]; omega

public theorem optGetD_le_of_forall_some {tL : Option ℕ} {qep : ℕ}
    (htL : ∀ x, tL = some x → x ≤ qep + 3) : tL.getD 0 ≤ qep + 3 := by
  cases tL with | none => simp | some x => simpa using htL x rfl

private theorem bits_add_le (n k : ℕ) : bits (n + k) ≤ bits n + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc]; exact (bits_succ_le _).trans (by omega)

private theorem two_mul_bits_succ_le_bits_ratchetCostBudget (q qep : ℕ) :
    2 * bits (q + 1) ≤ bits (ratchetCostBudget q qep) := by
  set k := Nat.log 2 (q + 1)
  have hpow : 2 ^ k ≤ q + 1 := Nat.pow_log_le_self 2 (by omega)
  have hsq : 2 ^ (k + k + 1) ≤ ratchetCostBudget q qep := by
    have hbp : 1 ≤ bits qep := bits_pos qep
    have hkk : 2 ^ k * 2 ^ k ≤ (q + 1) * (q + 1) := Nat.mul_le_mul hpow hpow
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
    unfold ratchetCostBudget; rw [show (2 ^ 12 : ℕ) = 4096 from rfl, Nat.pow_two]; nlinarith
  have hlog : k + k + 1 ≤ Nat.log 2 (ratchetCostBudget q qep) :=
    Nat.le_log_of_pow_le (by decide) hsq
  unfold bits; omega

private theorem ckaOpS_eq_bundles (B0 : ℕ) : ckaOpS B0 = Bundles.ckaOpS B0 := by
  funext o; cases o <;> rfl

private theorem exprSizeW_eq_bundles {S : Sig} {O : Ops S} (opS : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprSizeW opS e = Bundles.exprSizeW opS e := by
  induction e <;> simp only [exprSizeW, Bundles.exprSizeW, *]

private theorem compSizeW_eq_bundles {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opS : O.Op → ℕ) (sS : I.smp.Samp → ℕ) (qS : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compSizeW opS sS qS c = Bundles.compSizeW opS sS qS c := by
  induction c <;> simp only [compSizeW, Bundles.compSizeW, exprSizeW_eq_bundles, *]

public theorem redFSAuthMultiBucketProg_listM_and_qCount
    {KC Γ CCoins T I KR RSt K SS RS M E : Type}
    {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
    {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
    {fsInitSender : K → SS} {fsInitReceiver : K → RS}
    {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
    {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
    {lam : I} {defaultE : E}
    {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
    {sampI : ProbComp I} {sampK : ProbComp K}
    (L B0 Δcka qep maxSkip : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    let R := redFSAuthMultiBucketProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B0 Δcka qep maxSkip gMain la tL par
    compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
      compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 := by
  intro R
  constructor <;> (
    simp only [R, redFSAuthMultiBucketProg, initFSMultiBucketAuthEStateC, hooksFSMultiBucketAuthC,
      lookupMultiBucketFC, rootFSMultiBucketAuthC, fsMultiBucketAuthStartSendC,
      fsMultiBucketAuthStartRecvC, fsMultiBucketAuthFsSendC, fsMultiBucketAuthFsRecvC,
      fsMultiBucketAuthCommitC, fsMultiBucketAuthRevealC, rangeListBucketC, deliverEC, injectEC,
      vSendC, vSendStep1C, vRecvC, vRecvStep1C, commitEC, compListMNodes, compQueryCount,
      Nat.add_zero, Nat.zero_add]
    omega)

private theorem isQueryBoundP_sessOffRange_of_ge_zero {κ β : Type} {spec : OracleSpec.{0, 0} κ}
    (M : ℕ) (c : OracleComp (unifSpec + multiSessSpec spec) β)
    (h : ∀ idx ≥ M, c.IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = idx)) = true) 0) :
    c.IsQueryBoundP (fun t => sessOffRange M t = true) 0 := by
  induction c using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff]; simp only [Nat.zero_sub, ite_self]
    have hstep := fun u => ih u fun idx hidx => by
      have hq := h idx hidx; rw [isQueryBoundP_query_bind_iff] at hq; simpa using hq.2 u
    cases q with
    | inl _ => exact ⟨Or.inl (by simp [sessOffRange]), hstep⟩
    | inr sq =>
      rcases sq with ⟨s, _⟩
      by_cases hs : M ≤ s
      · exfalso; have hq := h s hs; rw [isQueryBoundP_query_bind_iff] at hq; simp at hq
      · exact ⟨Or.inl (by simp [sessOffRange, hs]), hstep⟩

private theorem multiSessPubToAD_isQueryBoundP {Pt : Type} {ℓ : ℕ}
    (codec : SignalMessageProtoCodec)
    (P : (unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256) (Header Pt)
      (LibsignalMsgPublicPart × Plain ℓ) LibsignalCiphertextWithSalt32)).Domain → Prop) [DecidablePred P]
    (Q : (unifSpec + multiSessSpec (fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)).Domain → Prop) [DecidablePred Q]
    (hInl : ∀ u, ¬ P (.inl u) ∧ ¬ Q (.inl u))
    (hTr : ∀ s a pm, ¬ P (.inr ⟨s, .inl (.inl (.inl (.inl (.inl (a, pm)))))⟩) →
      ¬ Q (.inr ⟨s, .inl (.inl (.inl (.inl (.inl ((a, pm.1), pm.2)))))⟩))
    (hCh : ∀ s a pm₀ pm₁, ¬ P (.inr ⟨s, .inl (.inl (.inl (.inl (.inr (a, pm₀, pm₁)))))⟩) →
      ¬ Q (.inr ⟨s, .inl (.inl (.inl (.inl (.inr ((a, pm₀.1), pm₀.2, pm₁.2)))))⟩))
    (hCs : ∀ s u, ¬ P (.inr ⟨s, .inl (.inl (.inl (.inr u)))⟩) → ¬ Q (.inr ⟨s, .inl (.inl (.inl (.inr u)))⟩))
    (hCr : ∀ s u, ¬ P (.inr ⟨s, .inl (.inl (.inr u))⟩) → ¬ Q (.inr ⟨s, .inl (.inl (.inr u))⟩))
    (hDl : ∀ s a c p, ¬ P (.inr ⟨s, .inl (.inr (a, c))⟩) → ¬ Q (.inr ⟨s, .inl (.inr ((a, p), c))⟩))
    (hIj : ∀ s a c p, ¬ P (.inr ⟨s, .inr (a, c)⟩) → ¬ Q (.inr ⟨s, .inr ((a, p), c)⟩))
    {n : ℕ} (AdvPub : MultiSessPubFsAdv Pt ℓ) (hAdv : AdvPub.IsQueryBoundP P n) :
    (multiSessPubToAD codec AdvPub).IsQueryBoundP Q n := by
  have hQ1 : ∀ {κ β : Type} {spec : OracleSpec.{0, 0} κ} {R : spec.Domain → Prop} [DecidablePred R]
      (q : spec.Domain) (f : spec.Range q → β),
      ((liftM (OracleSpec.query q) : OracleComp spec _) >>= fun x => pure (f x)).IsQueryBoundP R 1 :=
    fun _ _ => (isQueryBoundP_query_bind_iff _ _ _ _).mpr ⟨Or.inr Nat.zero_lt_one, fun _ => by simp⟩
  have hQ0 : ∀ {κ β : Type} {spec : OracleSpec.{0, 0} κ} {R : spec.Domain → Prop} [DecidablePred R]
      {q : spec.Domain}, ¬ R q → ∀ (f : spec.Range q → β),
      ((liftM (OracleSpec.query q) : OracleComp spec _) >>= fun x => pure (f x)).IsQueryBoundP R 0 :=
    fun hq _ => (isQueryBoundP_query_bind_iff _ _ _ _).mpr ⟨Or.inl hq, fun _ => by simp⟩
  unfold multiSessPubToAD; rw [StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).mpr (IsQueryBoundP.simulateQ_run_of_step hAdv ?_ ?_ (fun _ => false))
  · rintro (u | ⟨s, o⟩) hp st
    · exact absurd hp (hInl u).1
    · rcases o with ((((⟨a, pm⟩ | ⟨a, pm₀, pm₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, c⟩
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.transmitQuery, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ1 _ _
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.challengeQuery, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ1 _ _
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.corruptSenderQuery, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ1 _ _
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.corruptReceiverQuery,
          StateT.run_bind, StateT.run_lift, simulateQ_bind, bind_assoc]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).mpr
          ⟨Or.inr Nat.zero_lt_one, fun r => by cases r <;> simp [StateT.run_pure, StateT.run_set]⟩
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.deliverQuery]
        cases lPubOf codec c.2 <;> [simp [StateT.run_pure];
          (simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ1 _ _)]
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.injectQuery]
        cases lPubOf codec c.2 <;> [simp [StateT.run_get];
          (simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ1 _ _)]
  · rintro (u | ⟨s, o⟩) hnp st
    · simp only [StateT.run_lift]; exact hQ0 (hInl u).2 _
    · rcases o with ((((⟨a, pm⟩ | ⟨a, pm₀, pm₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, c⟩
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.transmitQuery, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ0 (hTr s a pm hnp) _
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.challengeQuery, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ0 (hCh s a pm₀ pm₁ hnp) _
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.corruptSenderQuery, StateT.run_lift,
          simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ0 (hCs s u hnp) _
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.corruptReceiverQuery,
          StateT.run_bind, StateT.run_lift, simulateQ_bind, bind_assoc]
        exact (isQueryBoundP_query_bind_iff _ _ _ _).mpr
          ⟨Or.inl (hCr s u hnp), fun r => by cases r <;> simp [StateT.run_pure, StateT.run_set]⟩
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.deliverQuery]
        cases lPubOf codec c.2 with
        | none => simp [StateT.run_pure]
        | some p => simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ0 (hDl s a c p hnp) _
      · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.injectQuery]
        cases lPubOf codec c.2 with
        | none => simp [StateT.run_get]
        | some p => simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; exact hQ0 (hIj s a c p hnp) _

set_option linter.unusedSimpArgs false in
private theorem multiSessPubToAD_guardedShort {Pt : Type} {ℓ : ℕ}
    (codec : SignalMessageProtoCodec) (AdvPub : MultiSessPubFsAdv Pt ℓ)
    (hAdv : GuardedMultiInjectShort AdvPub) :
    GuardedMultiInjectShort (multiSessPubToAD codec AdvPub) := by
  unfold multiSessPubToAD GuardedMultiInjectShort; rw [StateT.run'_eq]
  refine CryptoGames.GuardedSafe.GuardedSafePost.map (P := fun _ => True) Prod.fst
    (CryptoGames.GuardedSafe.GuardedSafePost.simulateQ_run (I := fun _ : ℕ → Bool => True) hAdv ?_ trivial)
    (fun _ _ => trivial)
  rintro (u | ⟨s, o⟩) ht st _
  · simp only [StateT.run_lift]
    exact (CryptoGames.GuardedSafe.GuardedSafePost.query (by simp [multiInjectLong])).bind
      fun _ ha => CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨ha, trivial⟩
  · rcases o with ((((⟨a, pm⟩ | ⟨a, pm₀, pm₁⟩) | u) | u) | ⟨a, c⟩) | ⟨a, i, e⟩
    · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.transmitQuery, StateT.run_lift,
        simulateQ_bind, simulateQ_query, simulateQ_pure, bind_assoc, pure_bind]
      exact (CryptoGames.GuardedSafe.GuardedSafePost.query
        (by simp [multiInjectLong, CryptoGames.Ratchet.LibsignalInst.fsInjectLong])).bind
        fun _ hr => CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨hr, trivial⟩
    · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.challengeQuery, StateT.run_lift,
        simulateQ_bind, simulateQ_query, simulateQ_pure, bind_assoc, pure_bind]
      exact (CryptoGames.GuardedSafe.GuardedSafePost.query
        (by simp [multiInjectLong, CryptoGames.Ratchet.LibsignalInst.fsInjectLong])).bind
        fun _ hr => CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨hr, trivial⟩
    · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.corruptSenderQuery, StateT.run_lift,
        simulateQ_bind, simulateQ_query, simulateQ_pure, bind_assoc, pure_bind]
      exact (CryptoGames.GuardedSafe.GuardedSafePost.query
        (by simp [multiInjectLong, CryptoGames.Ratchet.LibsignalInst.fsInjectLong])).bind
        fun _ hr => CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨hr, trivial⟩
    · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.corruptReceiverQuery,
        StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_query, bind_assoc]
      refine (CryptoGames.GuardedSafe.GuardedSafePost.query
        (by simp [multiInjectLong, CryptoGames.Ratchet.LibsignalInst.fsInjectLong])).bind fun r _ => ?_
      cases r <;> simp only [Option.isSome, Bool.true_eq_false, ↓reduceIte, StateT.run_pure,
        StateT.run_set, simulateQ_pure, pure_bind] <;>
        exact CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨trivial, trivial⟩
    · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.deliverQuery]
      cases lPubOf codec c.2
      · simp only [StateT.run_pure, simulateQ_pure, pure_bind]
        exact CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨trivial, trivial⟩
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind,
          simulateQ_query, simulateQ_pure, bind_assoc, pure_bind]
        exact (CryptoGames.GuardedSafe.GuardedSafePost.query
          (by simp [multiInjectLong, CryptoGames.Ratchet.LibsignalInst.fsInjectLong])).bind
          fun _ _ => CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨trivial, trivial⟩
    · simp only [pubRedImpl, StateT.run_mk, CryptoGames.FSAEAD.injectQuery]
      cases lPubOf codec e
      · simp only [StateT.run_bind, StateT.run_get, StateT.run_pure, simulateQ_pure, pure_bind]
        exact CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨trivial, trivial⟩
      · simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, simulateQ_bind,
          simulateQ_query, simulateQ_pure, bind_assoc, pure_bind]
        exact (CryptoGames.GuardedSafe.GuardedSafePost.query
          (by simpa [multiInjectLong, CryptoGames.Ratchet.LibsignalInst.fsInjectLong] using ht)).bind
          fun _ _ => CryptoGames.GuardedSafe.GuardedSafePost.pure ⟨trivial, trivial⟩

section SingleParty

variable
  (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
  (idOf : Party → IdentityKey) (lam : Pt)

/-- Shallow-ops instantiation of `BucketPRNGAuth.redFSAuthMultiBucketProg` over
`Bundles.fig8CkaOpsShallow` and `fsaeadMultiHeaderAdIface`. -/
@[expose] public def redFSAuthMultiBucketShallow
    (L B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
      (fsaeadMultiHeaderAdIface (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)
        ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (prngSMCodec (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
        (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
        (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32))
      .unit .unit .bool .bool :=
  let _ : Inhabited Pt := ⟨0⟩
  redFSAuthMultiBucketProg L B0 1 qep maxForwardJumps gMain la tL par

/-- Atomic single-session `fsaeadHeaderIface ℓ Pt` compilation of `redFSAuthMultiBucketShallow`
at router `(stage, la, idx)`. -/
@[expose] public def redFSAuthMultiBucketAtomic
    (stage la : Bool) (idx qep qR B0 L : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool) :
    CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fsaeadHeaderIface ℓ Pt)
      (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
      (fig8SmCodec ℓ Pt) .unit .unit .bool .bool :=
  compileFsMultiAtomic ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
    (redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam L B0 qep gMain la tL par)

local notation "shRed" => redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT idOf lam
local notation "atRed" => redFSAuthMultiBucketAtomic ℓ Pt C Dh encPt encT idOf lam
local notation "smAdv" => OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
  (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool

/-- Weighted step-cost bound for `redFSAuthMultiBucketShallow` discharging `hparts` of
`BundlesMultiFs.compileFsMultiAtomic_gRedBounded`. -/
public theorem redFSAuthMultiBucketProg_parts_le
    (q qep qR B0 : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (hqR : qR ≤ 2 * q + 2)
    (htL : ∀ x, tL = some x → x ≤ qep + 3) :
    let R := shRed (q + 1) B0 qep gMain la tL par
    compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.init +
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.finish + 100000 ≤
          fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R.handle + 200000 ≤
        fig8AtomicStepBound q qep := by
  let _ : Inhabited Pt := ⟨0⟩
  have hbH : bits (healEpoch tL) ≤ bits qep + 6 :=
    (bits_mono (healEpoch_le_of_forall_some htL)).trans (bits_add_le qep 6)
  have hbL0 : bits (tL.getD 0) ≤ bits qep + 3 :=
    (bits_mono (optGetD_le_of_forall_some htL)).trans (bits_add_le qep 3)
  have hbB0 := ProgSizeBounds.bits_le_succ_nat B0
  have hbSkip := ProgSizeBounds.bits_le_succ_nat maxForwardJumps
  dsimp only [redFSAuthMultiBucketShallow]
  set R0 := redFSAuthMultiBucketProg (q + 1) B0 1 qep maxForwardJumps gMain la tL par
  obtain ⟨hIF, hH⟩ :
      compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R0.init +
          compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R0.finish ≤
            2800 * (q + 1) + bits qep + 6 * bits (tL.getD 0) + 12 * bits (healEpoch tL) + 30000 ∧
        compCostW (ckaOpC B0) ckaSampC (fsMultiQueryC qep qR B0) R0.handle ≤
          20 * B0 + 3 * bits B0 + 16000 * (q + 1) + 16 * bits qep + 10 * bits (tL.getD 0) +
            15 * bits (healEpoch tL) + bits maxForwardJumps + 4000 * qR + 3800000 :=
    BucketFSAuthCostA.redFSAuthMultiBucketProg_generic_costW_le
      B0 (q + 1) qep qR maxForwardJumps gMain la tL par
  unfold fig8AtomicStepBound maxForwardJumps at *; dsimp only at hIF hH ⊢
  generalize bits qep = bq at *; generalize bits B0 = bB0 at *; generalize bits 25000 = bSk at *
  have hqbq : 0 ≤ (q + 1) * (3 * bq + 60) := Nat.zero_le _
  generalize (q + 1) * (3 * bq + 60) = qbq at *
  constructor <;> omega

public theorem redFSAuthMultiBucketProg_size_le
    (q qep qR B0 : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (hqR : qR ≤ 2 * q + 2)
    (htL : ∀ x, tL = some x → x ≤ qep + 3) (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    let R := shRed (q + 1) B0 qep gMain la tL par
    compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.init +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.handle +
      compSizeW (ckaOpS B0) ckaSampS (fsMultiQueryS qep qR B0) R.finish + 400 ≤
        1400000 + 585 * bits (ratchetCostBudget q qep) := by
  let _ : Inhabited Pt := ⟨0⟩
  have htH := healEpoch_le_of_forall_some htL
  have htL0 := optGetD_le_of_forall_some htL
  have hb27 : bits (2 ^ 27) = 28 := by decide
  have hb15 : bits (2 ^ 15) = 16 := by decide
  have hbSk : bits maxForwardJumps = 15 := by decide
  have hbit27 : ∀ n, n ≤ 2 ^ 27 * (q + 1) → bits n ≤ 28 + bits (q + 1) := fun n hm =>
    (bits_mono hm).trans ((bits_mul_le _ _).trans (by rw [hb27]))
  have h1 := hbit27 (qep + qR + B0 + 1) (by rw [hB0]; unfold maxForwardJumps; omega)
  have h2 : bits B0 ≤ 16 + bits (q + 1) :=
    (bits_mono (show B0 ≤ 2 ^ 15 * (q + 1) by rw [hB0]; unfold maxForwardJumps; omega)).trans
      ((bits_mul_le _ _).trans (by rw [hb15]))
  have h3 := hbit27 qep (by omega)
  have h4 := hbit27 (tL.getD 0) (by omega)
  have h5 := hbit27 (healEpoch tL) (by omega)
  have hbud := two_mul_bits_succ_le_bits_ratchetCostBudget q qep
  intro R
  rw [compSizeW_eq_bundles, compSizeW_eq_bundles, compSizeW_eq_bundles, ckaOpS_eq_bundles]
  have hgen :
      Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS (fsMultiQueryS qep qR B0) R.init +
        Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS (fsMultiQueryS qep qR B0) R.handle +
        Bundles.compSizeW (Bundles.ckaOpS B0) Bundles.ckaSampS (fsMultiQueryS qep qR B0) R.finish ≤
        280 * bits (qep + qR + B0 + 1) + 12 * bits B0 + 290 * bits (q + 1) + 45 * bits qep +
          130 * bits (tL.getD 0) + 140 * bits (healEpoch tL) + 10 * bits maxForwardJumps + 410000 :=
    BucketFSAuthCostA.redFSAuthMultiBucketProg_generic_sizeW_le
      B0 (q + 1) qep qR maxForwardJumps gMain la tL par
  exact (Nat.add_le_add_right hgen 400).trans (by omega)

public theorem redFSAuthMultiBucketShallow_totalQueries
    (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) :
    (shRed (q + 1) B0 qep gMain la tL par).totalQueries (fun _ => 1) (fun _ => 0) q ≤ 2 * q := by
  let _ : Inhabited Pt := ⟨0⟩
  exact redFSAuthMultiBucketProg_totalQueries (q + 1) B0 1 qep maxForwardJumps gMain la tL par q

/-- Packaged `GRedBounded` within `ratchetCostBudget q qep` for `redFSAuthMultiBucketAtomic`. -/
public theorem redFSAuthMultiBucketAtomic_gRedBounded
    (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (hB0 : B0 = (q + 1) * (maxForwardJumps + 1)) (hqR : qR ≤ 2 * q + 2)
    (htL : ∀ x, tL = some x → x ≤ qep + 3) (hqep : qep ≤ 4096 * q + 100000000 := by omega) :
    GRedBounded (atRed stage la idx qep qR B0 (q + 1) gMain tL par)
      (fun _ => 1) (fun _ => 0) q (2 * q) (ratchetCostBudget q qep) := by
  let _ : Inhabited Pt := ⟨0⟩
  have hB0_le : B0 ≤ (2 * q + 2) * (maxForwardJumps + 1) := by
    rw [hB0]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hLM, hQC⟩ :
      let R := shRed (q + 1) B0 qep gMain la tL par
      compListMNodes R.init + compListMNodes R.handle + compListMNodes R.finish ≤ 50 ∧
        compQueryCount R.init + compQueryCount R.handle + compQueryCount R.finish ≤ 60 :=
    redFSAuthMultiBucketProg_listM_and_qCount (q + 1) B0 1 qep maxForwardJumps gMain la tL par
  exact compileFsMultiAtomic_gRedBounded ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
    (shRed (q + 1) B0 qep gMain la tL par) q (2 * q) hB0_le
    (redFSAuthMultiBucketProg_parts_le ℓ Pt C Dh encPt encT idOf lam q qep qR B0 gMain la tL par hB0 hqR htL)
    (redFSAuthMultiBucketProg_size_le ℓ Pt C Dh encPt encT idOf lam q qep qR B0 gMain la tL par hB0 hqR htL hqep)
    (redFSAuthMultiBucketShallow_totalQueries ℓ Pt C Dh encPt encT idOf lam q B0 qep gMain la tL par)
    le_rfl hLM hQC

attribute [local irreducible] redFSAuthMultiBucketProg in
/-- Per-session query bound `min (2 * q) (q + 2)` on `redFSAuthMultiBucketShallow.eval`. -/
public theorem redFSAuthMultiBucketProg_sess_isQueryBoundP
    (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) (s : ℕ) :
    ((shRed (q + 1) B0 qep gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = s)) = true)
      (min (2 * q) (q + 2)) := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow]
  exact (BucketFSAuthPotOK.redFSAuthMultiBucketProg_sess_isQueryBoundP_gen
    (q + 1) B0 1 qep maxForwardJumps gMain la tL par s q A hq).of_imp fun x hx => by
      rcases x with _ | ⟨_, _⟩ <;> exact hx

attribute [local irreducible] redFSAuthMultiBucketProg in
/-- Inactive-slot `0`-query bound for `redFSAuthMultiBucketShallow`. -/
public theorem redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero
    (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) (idx : ℕ)
    (hinact : idx ≥ ((qep + 2) - healEpoch tL) * (q + 1) ∨
      ¬(decide (idx % (q + 1) = 0) = gMain ∧
        decide (Party.senderOf (healEpoch tL + idx / (q + 1)) == .A) = par)) :
    ((shRed (q + 1) B0 qep gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inl _ => false | .inr ⟨s', _⟩ => decide (s' = idx)) = true) 0 := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow]
  exact (BucketFSAuthCompat.redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero_gen
    q B0 1 qep maxForwardJumps gMain la tL par idx A hq hinact).of_imp fun x hx => by
      rcases x with _ | ⟨_, _⟩ <;> exact hx

attribute [local irreducible] redFSAuthMultiBucketProg in
private theorem redFSAuthMultiBucketShallow_oneADClass_aux
    (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) (j : ℕ)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    ((shRed (q + 1) B0 qep gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with
        | .inl _ => false
        | .inr ⟨s', o'⟩ =>
          decide (s' = j) &&
            CryptoGames.FSAEAD.queryADOutsideClass
              (SS := RatchetSenderState (BitVec 256))
              (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
              (fun h : Header Pt => h.1) (healEpoch tL + j / (q + 1)) (.inr o')) = true) 0 := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow]
  refine BucketFSAuthCompat.redFSAuthMultiBucketProg_queryBoundP_zero_gen
    q B0 1 qep maxForwardJumps gMain la tL par _ (fun _ => by simp)
    (fun _ _ _ _ => by simp [CryptoGames.FSAEAD.queryADOutsideClass])
    (fun sIdx _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    (fun sIdx _ _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    (fun sIdx _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    (fun sIdx _ _ _ _ _ hEp => by
      by_cases hs : sIdx = j
      · subst hs; simp [CryptoGames.FSAEAD.queryADOutsideClass, ← hEp]
      · simp [hs])
    A hq

attribute [local irreducible] redFSAuthMultiBucketProg in
private theorem redFSAuthMultiBucketShallow_guardedShort_aux
    (hℓ : ℓ < 10 ^ 6) (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hg : CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort A) :
    GuardedMultiInjectShort ((shRed (q + 1) B0 qep gMain la tL par).eval (fun _ => A) ()) := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow, fig8CkaOpsShallow]
  exact BucketFSAuthShort.redFSAuthMultiBucketProg_guardedMultiInjectShort
    (BucketFSAuthShort.fsAtomicB_send_short C ℓ encT idOf B0 hℓ)
    (by decide) (q + 1) B0 1 qep maxForwardJumps gMain la tL par A hg

attribute [local irreducible] redFSAuthMultiBucketProg in
private theorem redFSAuthMultiBucketShallow_badTrOrCh_aux
    (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) (A : smAdv)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    ((shRed (q + 1) B0 qep gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => BucketFSAuthShort.badTrOrCh
        (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) t = true) 0 := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow, fig8CkaOpsShallow]
  exact BucketFSAuthShort.redFSAuthMultiBucketProg_badTrOrCh
    (ok := fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
    (q + 1) B0 1 qep maxForwardJumps gMain la tL par A hsh

attribute [local irreducible] redFSAuthMultiBucketProg in
public theorem redFSAuthMultiBucketShallow_noCr
    (L B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) (q : ℕ)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    ((shRed L B0 qep gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with | .inr ⟨_, .inl (.inl (.inr _))⟩ => true | _ => false) = true) 0 := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow, fig8CkaOpsShallow]
  refine (BucketFSAuthCompat.redFSAuthMultiBucketProg_noCr_gen
    L B0 1 qep maxForwardJumps gMain la tL par q A hq).of_imp fun x hx => ?_
  rcases x with _ | ⟨_, ((_ | _) | _) | _⟩ <;> exact hx

attribute [local irreducible] redFSAuthMultiBucketProg in
private theorem redFSAuthMultiBucketShallow_decBound_aux
    (q B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    ((shRed (q + 1) B0 qep gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => onAnySess fsInjQ t = true) q := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow, fig8CkaOpsShallow]
  refine (BucketFSAuthCompat.redFSAuthMultiBucketProg_decQueries_gen
    (q + 1) B0 1 qep maxForwardJumps gMain la tL par q A hq).of_imp fun t ht => ?_
  rcases t with _ | ⟨_, ((((_ | _) | _) | _) | _) | _⟩ <;> simp [onAnySess, fsInjQ] at ht ⊢

attribute [local irreducible] redFSAuthMultiBucketProg in
public theorem redFSAuthMultiBucketShallow_decQueries
    (L B0 qep : ℕ) (gMain la : Bool) (tL : Option ℕ) (par : Bool) (idx q : ℕ)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    ((shRed L B0 qep gMain la tL par).eval (fun _ => A) ()).IsQueryBoundP
      (fun t => (match t with
        | .inl _ => false
        | .inr ⟨s, qv⟩ => decide (s = idx) &&
            CryptoGames.FSAEAD.isDecQuery (SS := RatchetSenderState (BitVec 256))
              (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (.inr qv)) = true) q := by
  let _ : Inhabited Pt := ⟨0⟩
  dsimp only [redFSAuthMultiBucketShallow]
  refine (BucketFSAuthCompat.redFSAuthMultiBucketProg_decQueries_gen
    L B0 1 qep maxForwardJumps gMain la tL par q A hq).of_imp fun t ht => ?_
  rcases t with _ | ⟨_, ((((_ | _) | _) | _) | _) | _⟩ <;> simp [CryptoGames.FSAEAD.isDecQuery] at ht ⊢

public theorem redFSAuthMultiBucketAtomic_makesAtMostQueries
    (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ())
      (min (2 * q) (q + 2)) :=
  compileFsMultiAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
    (min (2 * q) (q + 2)) (shRed (q + 1) B0 qep gMain la tL par) A
    ((redFSAuthMultiBucketProg_sess_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam q B0 qep gMain la
      tL par A hq idx).of_imp fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx)

public theorem redFSAuthMultiBucketAtomic_inactive_makesAtMostQueries_zero
    (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hinact : idx ≥ ((qep + 2) - healEpoch tL) * (q + 1) ∨
      ¬(decide (idx % (q + 1) = 0) = gMain ∧
        decide (Party.senderOf (healEpoch tL + idx / (q + 1)) == .A) = par)) :
    CryptoGames.FSAEAD.MakesAtMostQueries
      ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) 0 :=
  compileFsMultiAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0 0
    (shRed (q + 1) B0 qep gMain la tL par) A
    ((redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero ℓ Pt C Dh encPt encT idOf lam q B0 qep
      gMain la tL par A hq idx hinact).of_imp fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx)

public theorem redFSAuthMultiBucketAtomic_inactive_fsAuthCompBoundWith_eq_zero
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hinact : idx ≥ ((qep + 2) - healEpoch tL) * (q + 1) ∨
      ¬(decide (idx % (q + 1) = 0) = gMain ∧
        decide (Party.senderOf (healEpoch tL + idx / (q + 1)) == .A) = par)) :
    fsAuthCompBoundWith C protoSignalCodec ℓ qR
      (fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR)
      (fun stage la => (atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) = 0 :=
  fsAuthCompBoundWith_inst_eq_zero_of_zero_queries C ℓ encT idOf qR hℓ hinj _ fun stage la =>
    redFSAuthMultiBucketAtomic_inactive_makesAtMostQueries_zero ℓ Pt C Dh encPt encT idOf lam
      stage la idx q qep qR B0 gMain tL par A hq hinact

public theorem redFSAuthMultiBucketAtomic_encAtomicShort_and_eqPub
    (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool) (A : smAdv)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A) :
    CryptoGames.FSAEAD.EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) ∧
    CryptoGames.FSAEAD.EqualPubChallenges
      ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) := by
  have hBad := redFSAuthMultiBucketShallow_badTrOrCh_aux ℓ Pt C Dh encPt encT idOf lam
    q B0 qep gMain la tL par A hsh
  refine ⟨compileFsMultiAtomic_encMsgsOk ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
      (shRed (q + 1) B0 qep gMain la tL par) A (fun m => atomicShortPubB m.1) (hBad.of_imp fun t ht => by
        rcases t with _ | ⟨_, ((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | _) | _⟩ <;>
          simp [BucketFSAuthShort.badTrOrCh, CryptoGames.FSAEAD.encBadMsg] at ht ⊢; exact ht.2),
    (compileFsMultiAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
      (shRed (q + 1) B0 qep gMain la tL par) A
      (fun qv => CryptoGames.FSAEAD.unequalPubChall (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (AD := Header Pt)
        (Pub := LibsignalMsgPublicPart) (M := Plain ℓ) (C := ℕ × LibsignalCiphertextWithSalt32) (.inr qv)) 0
      (hBad.of_imp fun t ht => by
        rcases t with _ | ⟨_, ((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | _) | _⟩ <;>
          simp [BucketFSAuthShort.badTrOrCh, CryptoGames.FSAEAD.unequalPubChall] at ht ⊢)).of_imp fun t ht => by
      cases t with | inl _ => simp [CryptoGames.FSAEAD.unequalPubChall] at ht | inr _ => exact ht⟩

public theorem redFSAuthMultiBucketAtomic_decQueries
    (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.MakesAtMostDecQueries
      ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) q :=
  (compileFsMultiAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
    (shRed (q + 1) B0 qep gMain la tL par) A
    (fun qv => CryptoGames.FSAEAD.isDecQuery (SS := RatchetSenderState (BitVec 256))
      (RS := RatchetReceiverState (BitVec 256) (BitVec 256)) (AD := Header Pt)
      (Msg := LibsignalMsgPublicPart × Plain ℓ) (C := ℕ × LibsignalCiphertextWithSalt32) (.inr qv)) q
    ((redFSAuthMultiBucketShallow_decQueries ℓ Pt C Dh encPt encT idOf lam (q + 1) B0 qep
        gMain la tL par idx q A hq).of_imp fun t ht => by
      rcases t with _ | ⟨_, ((((_ | _) | _) | _) | _) | _⟩ <;>
        · simp [CryptoGames.FSAEAD.isDecQuery] at ht ⊢; try exact ht)).of_imp fun t ht => by
    cases t with | inl _ => simp [CryptoGames.FSAEAD.isDecQuery] at ht | inr _ => exact ht

public theorem redFSAuthMultiBucketAtomic_oneADClass
    (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.FSAEAD.AllQueriesInOneADClass (fun h : Header Pt => h.1)
      ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) :=
  ⟨healEpoch tL + idx / (q + 1),
    (compileFsMultiAtomic_isQueryBoundP ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
      (shRed (q + 1) B0 qep gMain la tL par) A
      (fun qv => CryptoGames.FSAEAD.queryADOutsideClass (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (Msg := LibsignalMsgPublicPart × Plain ℓ) (C := ℕ × LibsignalCiphertextWithSalt32)
        (fun h : Header Pt => h.1) (healEpoch tL + idx / (q + 1)) (.inr qv)) 0
      ((redFSAuthMultiBucketShallow_oneADClass_aux ℓ Pt C Dh encPt encT idOf lam q B0 qep
        gMain la tL par idx A hq).of_imp fun x hx => by rcases x with _ | ⟨_, _⟩ <;> exact hx)).of_imp
      fun t ht => by cases t with | inl _ => simp [CryptoGames.FSAEAD.queryADOutsideClass] at ht | inr _ => exact ht⟩

public theorem redFSAuthMultiBucketAtomic_guardedFSInjectShort
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par : Bool) (A : smAdv) (hg : CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort A) :
    GuardedFSInjectShort ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) :=
  compileFsMultiAtomic_guardedFSInjectShort ℓ Pt C Dh encPt encT idOf lam stage la idx qep qR B0
    (shRed (q + 1) B0 qep gMain la tL par) A
    (redFSAuthMultiBucketShallow_guardedShort_aux ℓ Pt C Dh encPt encT idOf lam hℓ q B0 qep
      gMain la tL par A hg)

public theorem redFSAuthMultiBucketAtomic_fsOk_and_encAtomicShort
    (hℓ : ℓ < 10 ^ 6) (stage la : Bool) (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par : Bool) (A : smAdv) (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (heq : CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) A)
    (hsh : CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) A)
    (hg : CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort A) :
    BucketFsOk ℓ (2 * q) q ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) ∧
    CryptoGames.FSAEAD.EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((atRed stage la idx qep qR B0 (q + 1) gMain tL par).eval (fun _ => A) ()) := by
  let _ := heq
  have ⟨hEncAt, hEqPub⟩ := redFSAuthMultiBucketAtomic_encAtomicShort_and_eqPub
    ℓ Pt C Dh encPt encT idOf lam stage la idx q qep qR B0 gMain tL par A hsh
  exact ⟨⟨(redFSAuthMultiBucketAtomic_makesAtMostQueries ℓ Pt C Dh encPt encT idOf lam
      stage la idx q qep qR B0 gMain tL par A hq).mono (Nat.min_le_left _ _),
    redFSAuthMultiBucketAtomic_decQueries ℓ Pt C Dh encPt encT idOf lam stage la idx q qep qR B0
      gMain tL par A hq, hEqPub,
    redFSAuthMultiBucketAtomic_oneADClass ℓ Pt C Dh encPt encT idOf lam stage la idx q qep qR B0
      gMain tL par A hq,
    BucketFSAuthShort.encMsgsOk_shortB_of_atomicShortPubB hEncAt,
    redFSAuthMultiBucketAtomic_guardedFSInjectShort ℓ Pt C Dh encPt encT idOf lam hℓ stage la idx
      q qep qR B0 gMain tL par A hg⟩, hEncAt⟩

end SingleParty

/-! ## 3. Mixture-Level `TwoModeMultiSessBounds`, `RouterAdvCompat`, & Inactive Mixture Vanishing -/

attribute [local irreducible] redFSAuthMultiBucketShallow in
/-- `TwoModeMultiSessBounds` for `multiSessPubToAD` over `redFSAuthMultiBucketShallow`. -/
public theorem redFSAuthMultiBucketProg_twoModeMultiSessBounds
    {α : Type} (oa : ProbComp α)
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : α → Party → IdentityKey) (lam : α → Pt)
    (hℓ : ℓ < 10 ^ 6) (q B0 qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : α → OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : ∀ o, CryptoGames.SM.MakesAtMostQueries (A o) q)
    (heq : ∀ o, CryptoGames.SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (A o))
    (hsh : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o))
    (hg : ∀ o, CryptoGames.LibsignalSM.Proofs.SessionShort.GuardedSMShort (A o)) :
    TwoModeMultiSessBounds maxForwardJumps (min (2 * q) (q + 2))
      (((qep + 2) - healEpoch tL) * (q + 1)) q
      (fun la o => multiSessPubToAD protoSignalCodec
        ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT (idOf o) (lam o) (q + 1) B0 qep
            gMain la tL par).eval (fun _ => A o) ())) := by
  let _ := oa; let _ := heq
  exact {
    offRange := fun la o =>
      multiSessPubToAD_isQueryBoundP protoSignalCodec
        (fun t => sessOffRange (((qep + 2) - healEpoch tL) * (q + 1)) t = true)
        (fun t => sessOffRange (((qep + 2) - healEpoch tL) * (q + 1)) t = true)
        (fun _ => ⟨by simp [sessOffRange], by simp [sessOffRange]⟩)
        (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _
        (isQueryBoundP_sessOffRange_of_ge_zero _ _ fun idx hidx =>
          (redFSAuthMultiBucketProg_inactive_isQueryBoundP_zero ℓ Pt C Dh encPt encT (idOf o) (lam o)
            q B0 qep gMain la tL par (A o) (hq o) idx (Or.inl hidx)).of_imp fun x hx => by
              rcases x with _ | ⟨_, _⟩ <;> exact hx)
    decBound := fun la o =>
      multiSessPubToAD_isQueryBoundP protoSignalCodec
        (fun t => onAnySess fsInjQ t = true) (fun t => onAnySess fsInjQ t = true)
        (fun _ => ⟨by simp [onAnySess], by simp [onAnySess]⟩)
        (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _
        (redFSAuthMultiBucketShallow_decBound_aux ℓ Pt C Dh encPt encT (idOf o) (lam o)
          q B0 qep gMain la tL par (A o) (hq o))
    shortAD := fun la o =>
      multiSessPubToAD_isQueryBoundP protoSignalCodec
        (fun t => BucketFSAuthShort.badTrOrCh
          (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) t = true)
        (fun t => onAnySess (fsEncBadAD shortOk) t = true)
        (fun _ => ⟨by simp [BucketFSAuthShort.badTrOrCh], by simp [onAnySess]⟩)
        (fun _ _ pm hp hq => by
          simp only [onAnySess, fsEncBadAD, shortOk, CryptoGames.FSAEAD.encBadAD, Bool.not_eq_true'] at hq
          simp only [BucketFSAuthShort.badTrOrCh, Bool.not_eq_true'] at hp
          rw [atomicShortPubB_imp_shortB (Bool.eq_true_of_not_eq_false hp)] at hq; cases hq)
        (fun _ _ _ _ hp _ => hp rfl)
        (fun _ _ _ hq => by simp [onAnySess, fsEncBadAD, CryptoGames.FSAEAD.encBadAD] at hq)
        (fun _ _ _ hq => by simp [onAnySess, fsEncBadAD, CryptoGames.FSAEAD.encBadAD] at hq)
        (fun _ _ _ _ _ hq => by simp [onAnySess, fsEncBadAD, CryptoGames.FSAEAD.encBadAD] at hq)
        (fun _ _ _ _ _ hq => by simp [onAnySess, fsEncBadAD, CryptoGames.FSAEAD.encBadAD] at hq) _
        (redFSAuthMultiBucketShallow_badTrOrCh_aux ℓ Pt C Dh encPt encT (idOf o) (lam o)
          q B0 qep gMain la tL par (A o) (hsh o))
    guardedShort := fun la o =>
      multiSessPubToAD_guardedShort protoSignalCodec _
        (redFSAuthMultiBucketShallow_guardedShort_aux ℓ Pt C Dh encPt encT (idOf o) (lam o)
          hℓ q B0 qep gMain la tL par (A o) (hg o))
    oneADClass := fun la j o =>
      ⟨healEpoch tL + j / (q + 1), multiSessPubToAD_isQueryBoundP protoSignalCodec
        (fun t => onSess (fsOutsideClass (fun h : Header Pt => h.1) (healEpoch tL + j / (q + 1))) j t = true)
        (fun t => onSess (fsOutsideClass (fun ap : Header Pt × LibsignalMsgPublicPart => ap.1.1)
          (healEpoch tL + j / (q + 1))) j t = true)
        (fun _ => ⟨by simp [onSess], by simp [onSess]⟩)
        (fun _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _
        ((redFSAuthMultiBucketShallow_oneADClass_aux ℓ Pt C Dh encPt encT (idOf o) (lam o)
          q B0 qep gMain la tL par j (A o) (hq o)).of_imp fun x hx => by
          rcases x with _ | ⟨_, ((((_ | _) | _) | _) | _) | _⟩
          · cases hx
          all_goals simp only [onSess, fsOutsideClass, CryptoGames.FSAEAD.queryADOutsideClass] at hx; exact hx)⟩
  }

/-- `RouterAdvCompat` for `redFSAuthMultiBucketAtomic` across any prefix distribution `oa`. -/
public theorem redFSAuthMultiBucketAtomic_routerAdvCompat
    {α : Type} (oa : ProbComp α)
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : α → Party → IdentityKey) (lam : α → Pt)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (q B0 qep : ℕ) (hB0 : B0 = (q + 1) * (maxForwardJumps + 1))
    (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : α → OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : ∀ o ∈ support oa, CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hsh : ∀ o ∈ support oa, CryptoGames.LibsignalSM.Proofs.SessionShort.FSAEADRed.SendMsgsOk
      (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1) (A o)) :
    RouterAdvCompat C protoSignalCodec ℓ encT oa idOf maxForwardJumps (min (2 * q) (q + 2))
      (((qep + 2) - healEpoch tL) * (q + 1))
      (fun la o => multiSessPubToAD protoSignalCodec
        ((redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT (idOf o) (lam o) (q + 1) B0 qep
            gMain la tL par).eval (fun _ => A o) ()))
      (fun stage la idx o =>
        (redFSAuthMultiBucketAtomic ℓ Pt C Dh encPt encT (idOf o) (lam o) stage la idx qep
            (min (2 * q) (q + 2)) B0 (q + 1) gMain tL par).eval (fun _ => A o) ()) := by
  have hMB0 : ((qep + 2) - healEpoch tL) * (q + 1) ≤ (qep + 2) * B0 + B0 * B0 + 1 := by
    have h1 := Nat.mul_le_mul (Nat.sub_le (qep + 2) (healEpoch tL))
      (show q + 1 ≤ B0 by rw [hB0]; exact Nat.le_mul_of_pos_right _ (by unfold maxForwardJumps; omega))
    omega
  have hqR : min (2 * q) (q + 2) ≤ B0 := by rw [hB0]; unfold maxForwardJumps; omega
  refine compileFsMultiAtomic_routerAdvCompat ℓ Pt C Dh encPt encT oa idOf lam hℓ hinj
    qep (min (2 * q) (q + 2)) (((qep + 2) - healEpoch tL) * (q + 1)) B0 hMB0 hqR
    (fun la _ o => redFSAuthMultiBucketShallow ℓ Pt C Dh encPt encT (idOf o) (lam o) (q + 1) B0
      qep gMain la tL par) A ?_ ?_ ?_
  · intro la o ho s
    exact ((redFSAuthMultiBucketProg_sess_isQueryBoundP ℓ Pt C Dh encPt encT (idOf o) (lam o)
      q B0 qep gMain la tL par (A o) (hq o ho) s).mono (by omega)).of_imp fun x hx => by
        rcases x with _ | ⟨_, _⟩ <;> exact hx
  · intro la o ho
    exact (redFSAuthMultiBucketShallow_noCr ℓ Pt C Dh encPt encT (idOf o) (lam o) (q + 1) B0 qep
      gMain la tL par q (A o) (hq o ho)).of_imp fun x hx => by
        rcases x with _ | ⟨_, ((_ | _) | _) | _⟩ <;> exact hx
  · intro la o ho s
    refine (redFSAuthMultiBucketShallow_badTrOrCh_aux ℓ Pt C Dh encPt encT (idOf o) (lam o)
      q B0 qep gMain la tL par (A o) (hsh o ho)).of_imp fun t ht => ?_
    rcases t with _ | ⟨_, ((((⟨_, _⟩ | ⟨_, _, _⟩) | _) | _) | _) | _⟩ <;>
      simp [show @atomicShortB = @atomicShortPubB from rfl, BucketFSAuthShort.badTrOrCh,
        CryptoGames.FSAEAD.encBadMsg] at ht ⊢
    exact ht.2

/-- Inactive-slot `fsAeadAuthMixtureCompBound = 0` for `redFSAuthMultiBucketAtomic`. -/
public theorem redFSAuthMultiBucketAtomic_inactive_fsAeadAuthMixtureCompBound_eq_zero
    {α : Type} (oa : ProbComp α)
    (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : α → Party → IdentityKey) (lam : α → Pt)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (idx q qep qR B0 : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : α → OracleComp (unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) Bool)
    (hq : ∀ o, CryptoGames.SM.MakesAtMostQueries (A o) q)
    (hinact : idx ≥ ((qep + 2) - healEpoch tL) * (q + 1) ∨
      ¬(decide (idx % (q + 1) = 0) = gMain ∧
        decide (Party.senderOf (healEpoch tL + idx / (q + 1)) == .A) = par)) :
    CryptoVerification.E2E.fsAeadAuthMixtureCompBound C protoSignalCodec ℓ oa qR
      (fun o => fsCostedRedsInst C protoSignalCodec ℓ encT (idOf o) qR)
      (fun stage la o =>
        (redFSAuthMultiBucketAtomic ℓ Pt C Dh encPt encT (idOf o) (lam o) stage la idx qep qR B0
          (q + 1) gMain tL par).eval (fun _ => A o) ()) = 0 :=
  fsAeadAuthMixtureCompBound_inst_eq_zero_of_zero_queries C ℓ encT oa idOf qR hℓ hinj _
    fun stage la o =>
      redFSAuthMultiBucketAtomic_inactive_makesAtMostQueries_zero ℓ Pt C Dh encPt encT (idOf o)
        (lam o) stage la idx q qep qR B0 gMain tL par (A o) (hq o) hinact

end BucketMultiFs

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeBase
