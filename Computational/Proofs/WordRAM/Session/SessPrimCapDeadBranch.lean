/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SessionAllPrimCap  -- proof-setup: allow-public-import sessAllPrimCap and ShortAnsNonemptyAt appear in public signatures
public import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness  -- proof-setup: allow-public-import AnswersFitAt appears in public signatures
import Computational.Proofs.WordRAM.Abstract.NonVacuityWitness
import Computational.Proofs.WordRAM.Link.PqxdhLink1Witness

/-!
# Dead-Branch Bridges for the `sessAllPrimCap` Primitive Guard

**Not trusted.** Proof-only companion to the post-link `sessAllPrimCap` target guard:
`min`-based primitive answer budgets (`sessPrimAllCapBudget`, `mprimAllCapBudget`),
answer fit witnesses, generic `eqOnAnsAt` transport through `simSessAdv`/`simSessCoin`/
`simMPrimAdv`/`simMPrimCoin`, and linear upper bounds on `sessPrimAnsBudget`/`mprimAnsBudget`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMWidthOK ansBudgetSum eqOnAnsAt restrictAnsAt specAnsAt wordsFor)
open SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open SignalPqxdh.Security.Abstract (SpqrOutBounded primAnsBudget)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle SessPrimBundle mprimAnsBudget
  sessPrimAnsBudget sessionAnsSlack sessionGameAnsBound sessionIOBound simMPrimAdv simMPrimCoin
  simSessAdv simSessCoin)
open SessionPrim (SessPrimQuery sessPrimImpl sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch

open Abstract.ShortAnsWitness (AnswersFitAt answersFitAt_sum encode_sum_inl_len encode_sum_inr_len
  primImpl_shortAnsAt sessPrimImpl_shortAnsAt shortAnsAt_sessPrimSigma_iff shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff x25519Pt_fixed_width_le_512)
open Link.NativePhaseReloc (ShortAnsNonemptyAt)
open Link.PqxdhLink1Witness (shortAnsNonemptyAt_primSpec shortAnsNonemptyAt_sum)
open Session.SessLiftSOK (sessPrimDefault_ans_bits_le)
open Session.SessionAllPrimCap (sessAllPrimCap sessAllPrimCap_ge_1024
  sessPrimImpl_ans_bits_le_allCap)

/-! ## 1. `min`-Based Primitive Answer Budgets & Answer Fit -/

/-- Per-query `sessPrimSpec ℓ Pt` answer budget `min (sessAllPrimCap ℓ pq.1) (sessPrimAnsBudget ℓ pq)`. -/
@[expose] def sessPrimAllCapBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) : ℕ :=
  min (sessAllPrimCap ℓ pq.1) (sessPrimAnsBudget ℓ pq)

/-- Per-query `MPrimGA ℓ Pt` answer budget (`primAnsBudget` on `primSpec`,
`sessPrimAllCapBudget ℓ` on `sessPrimSpec ℓ Pt`). -/
@[expose] def mprimAllCapBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt] : (MPrimGA ℓ Pt).Domain → ℕ :=
  ansBudgetSum primAnsBudget (sessPrimAllCapBudget ℓ)

theorem sessPrimAllCapBudget_le_allCap (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) :
    sessPrimAllCapBudget ℓ pq ≤ sessAllPrimCap ℓ pq.1 :=
  Nat.min_le_left _ _

theorem sessPrimAllCapBudget_le_sessPrimAnsBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (sessPrimSpec ℓ Pt).Domain) :
    sessPrimAllCapBudget ℓ pq ≤ sessPrimAnsBudget ℓ pq :=
  Nat.min_le_right _ _

theorem mprimAllCapBudget_le_mprimAnsBudget (ℓ : ℕ) {Pt : Type} [BitCodec Pt]
    (pq : (MPrimGA ℓ Pt).Domain) :
    mprimAllCapBudget ℓ pq ≤ mprimAnsBudget ℓ pq := by
  rcases pq with q | q
  · exact le_refl _
  · exact sessPrimAllCapBudget_le_sessPrimAnsBudget ℓ q

theorem shortAnsNonemptyAt_sessPrimAllCapBudget {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) := by
  rintro ⟨o, x⟩
  refine ⟨default, (shortAnsAt_sessPrimSigma_iff ℓ (sessPrimAllCapBudget ℓ) ⟨o, x⟩ default).2 ?_⟩
  have hdef := sessPrimDefault_ans_bits_le ℓ Pt hPt o
  have h1 := sessAllPrimCap_ge_1024 ℓ o
  have h2 : 1024 ≤ sessPrimAnsBudget ℓ (Pt := Pt) ⟨o, x⟩ := by
    unfold sessPrimAnsBudget; split <;> omega
  exact le_min (by dsimp only; omega) (by omega)

theorem shortAnsNonemptyAt_mprimAllCapBudget {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) :=
  shortAnsNonemptyAt_sum shortAnsNonemptyAt_primSpec (shortAnsNonemptyAt_sessPrimAllCapBudget hPt)

theorem sessPrimImpl_shortAnsAt_allCapBudget {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (C : CryptoGames.LibsignalSession.Crypto) (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (Dh : CryptoGames.CKA.DHFun (BitVec 256) Pt)
    (encPt : Pt → CryptoVerification.E2E.Bytes) (encT : Pt → CryptoGames.LibsignalSession.PublicKey)
    (decT : CryptoGames.LibsignalSession.PublicKey → Option Pt) (lam : Pt) :
    AnswersFitAt (sessPrimAllCapBudget ℓ) (sessPrimImpl ℓ Pt C K Dh encPt encT decT lam) :=
  fun q a ha => (shortAnsAt_sessPrimSigma_iff ℓ _ q a).2 <| le_min
    (sessPrimImpl_ans_bits_le_allCap hPt C K Dh encPt encT decT lam q a ha)
    ((shortAnsAt_sessPrimSigma_iff ℓ _ q a).1
      (sessPrimImpl_shortAnsAt ℓ Pt hPt C K Dh encPt encT decT lam q a ha))

theorem mprim_shortAnsAt_allCap {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt]
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    AnswersFitAt (mprimAllCapBudget ℓ)
      (primImpl MP.P +
        sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
  answersFitAt_sum (primImpl_shortAnsAt hP hSpqr)
    (sessPrimImpl_shortAnsAt_allCapBudget hPt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT
      MP.sP.decT MP.sP.lam)

/-! ## 2. Generic Primitive-Simulation `eqOnAnsAt` Transport -/

section Transport

variable {ιG ιW : Type} {G : OracleSpec ιG} {W : OracleSpec ιW}
  [BitCodec G.Domain] [BitCodec (Σ q : G.Domain, G.Range q)]
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

/-- Answer `G` queries by `impl`; forward coins and `W` queries unchanged. -/
@[expose] def simPrimAdvOf (impl : QueryImpl G ProbComp) (W : OracleSpec ιW) :
    QueryImpl (unifSpec + (G + W)) (OracleComp (unifSpec + W))
  | .inl u => (query (spec := unifSpec + W) (.inl u) : OracleComp (unifSpec + W) (unifSpec u))
  | .inr (.inl p) => liftM (impl p)
  | .inr (.inr t) => (query (spec := unifSpec + W) (.inr t) : OracleComp (unifSpec + W) (W t))

private theorem probComp_support_nonempty' {α : Type} (m : ProbComp α) : (support m).Nonempty := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind _ _ ih =>
      obtain ⟨a, ha⟩ := ih 0
      exact ⟨a, (mem_support_bind_iff _ _ _).2 ⟨0, by simp, ha⟩⟩

private noncomputable def liftProbSub {α : Type} (c : ProbComp α) (P : α → Prop)
    (h : ∀ a ∈ support c, P a) : ProbComp { a : α // P a } :=
  letI := Classical.decPred P
  have hne := probComp_support_nonempty' c
  let dflt : { a : α // P a } := ⟨Classical.choose hne, h _ (Classical.choose_spec hne)⟩
  (fun a => if ha : P a then ⟨a, ha⟩ else dflt) <$> c

private theorem map_val_liftProbSub {α : Type} (c : ProbComp α) (P : α → Prop)
    (h : ∀ a ∈ support c, P a) :
    Subtype.val <$> liftProbSub c P h = c := by
  unfold liftProbSub
  rw [Functor.map_map, map_eq_bind_pure_comp]
  conv_rhs => rw [← bind_pure c]
  exact OracleComp.bind_congr_of_forall_mem_support c fun a ha => by
    simp only [Function.comp, h a ha, ↓reduceDIte]

private noncomputable def simPrimSubAt (impl : QueryImpl G ProbComp) (bP : G.Domain → ℕ)
    (ansB : W.Domain → ℕ) (hFit : AnswersFitAt bP impl) :
    QueryImpl (unifSpec + specAnsAt (G + W) (ansBudgetSum bP ansB))
      (OracleComp (unifSpec + specAnsAt W ansB))
  | .inl u => (query (spec := unifSpec + specAnsAt W ansB) (.inl u) :
      OracleComp (unifSpec + specAnsAt W ansB) (unifSpec.Range u))
  | .inr (.inl p) =>
      (fun u => ⟨u.1, (shortAnsAt_sum_inl_iff G W bP ansB p u.1).2 u.2⟩) <$>
        liftM (liftProbSub (impl p) (MainSecurity.ShortAnsAt G bP p) (hFit p))
  | .inr (.inr wq) =>
      (fun u => ⟨u.1, (shortAnsAt_sum_inr_iff G W bP ansB wq u.1).2 u.2⟩) <$>
        (query (spec := unifSpec + specAnsAt W ansB) (.inr wq) :
          OracleComp (unifSpec + specAnsAt W ansB) ((specAnsAt W ansB).Range wq))

private theorem simulateQ_restrictAnsAt_simPrimAdvOf (impl : QueryImpl G ProbComp)
    (bP : G.Domain → ℕ) (ansB : W.Domain → ℕ) (hFit : AnswersFitAt bP impl)
    {α : Type} (X : OracleComp (unifSpec + (G + W)) α) :
    simulateQ (restrictAnsAt (spec := W) ansB) (simulateQ (simPrimAdvOf impl W) X) =
      simulateQ (simPrimSubAt impl bP ansB hFit)
        (simulateQ (restrictAnsAt (spec := G + W) (ansBudgetSum bP ansB)) X) := by
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  refine congrArg (fun f => simulateQ f X) (funext fun q => ?_)
  have liftR : ∀ {β} (c : ProbComp β),
      simulateQ (restrictAnsAt (spec := W) ansB) (liftM c : OracleComp (unifSpec + W) β) =
        liftM c := fun c => by
    induction c using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change simulateQ (restrictAnsAt (spec := W) ansB)
            ((liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) _) >>=
              fun v => (liftM (mx v) : OracleComp (unifSpec + W) _)) =
          (liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + specAnsAt W ansB) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + specAnsAt W ansB) _)
        rw [simulateQ_bind, simulateQ_spec_query]; exact congrArg _ (funext ih)
  have liftMap : ∀ {α' β'} (f : α' → β') (d : ProbComp α'),
      f <$> (liftM d : OracleComp (unifSpec + specAnsAt W ansB) α') = liftM (f <$> d) := fun f d => by
    induction d using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind u mx ih =>
        change f <$> ((liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + specAnsAt W ansB) _) >>=
            fun v => (liftM (mx v) : OracleComp (unifSpec + specAnsAt W ansB) _)) =
          (liftM ((unifSpec + specAnsAt W ansB).query (.inl u)) :
            OracleComp (unifSpec + specAnsAt W ansB) _) >>=
            fun v => (liftM (f <$> mx v) : OracleComp (unifSpec + specAnsAt W ansB) _)
        rw [map_bind]; exact congrArg _ (funext ih)
  rcases q with u | (p | wq)
  · rfl
  · dsimp only [QueryImpl.compose, restrictAnsAt, simPrimAdvOf]
    rw [liftR (impl p), simulateQ_map]
    change _ = Subtype.val <$> simulateQ (simPrimSubAt impl bP ansB hFit)
      (liftM ((unifSpec + specAnsAt (G + W) (ansBudgetSum bP ansB)).query (.inr (.inl p))))
    rw [simulateQ_spec_query]
    dsimp only [simPrimSubAt]
    rw [Functor.map_map, liftMap]
    exact congrArg liftM (map_val_liftProbSub (impl p) _ (hFit p)).symm
  · dsimp only [QueryImpl.compose, restrictAnsAt, simPrimAdvOf]
    change simulateQ (restrictAnsAt (spec := W) ansB) (liftM ((unifSpec + W).query (.inr wq))) =
      simulateQ (simPrimSubAt impl bP ansB hFit) (Subtype.val <$>
        liftM ((unifSpec + specAnsAt (G + W) (ansBudgetSum bP ansB)).query (.inr (.inr wq))))
    rw [simulateQ_spec_query, simulateQ_map, simulateQ_spec_query]
    dsimp only [restrictAnsAt, simPrimSubAt]
    rw [Functor.map_map]; rfl

private theorem eqOnAnsAt_simPrimAdvOf (impl : QueryImpl G ProbComp) (bP : G.Domain → ℕ)
    (ansB : W.Domain → ℕ) (hFit : AnswersFitAt bP impl)
    {α : Type} {X Y : OracleComp (unifSpec + (G + W)) α}
    (hEq : eqOnAnsAt (spec := G + W) (ansBudgetSum bP ansB) X Y) :
    eqOnAnsAt (spec := W) ansB
      (simulateQ (simPrimAdvOf impl W) X) (simulateQ (simPrimAdvOf impl W) Y) := by
  unfold eqOnAnsAt at hEq ⊢
  rw [simulateQ_restrictAnsAt_simPrimAdvOf impl bP ansB hFit X,
    simulateQ_restrictAnsAt_simPrimAdvOf impl bP ansB hFit Y, hEq]

/-- `eqOnAnsAt` is antitone in the budget: agreement on all paths fitting a larger budget implies
agreement on all paths fitting a smaller one. -/
theorem eqOnAnsAt_mono {ι : Type} {V : OracleSpec ι}
    [BitCodec V.Domain] [BitCodec (Σ q : V.Domain, V.Range q)]
    {ans₁ ans₂ : V.Domain → ℕ} (hle : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} {X Y : OracleComp (unifSpec + V) α}
    (h : eqOnAnsAt (spec := V) ans₂ X Y) :
    eqOnAnsAt (spec := V) ans₁ X Y := by
  have hImp : ∀ q (a : V.Range q), MainSecurity.ShortAnsAt V ans₁ q a →
      MainSecurity.ShortAnsAt V ans₂ q a := fun q _ ha =>
    le_trans ha (Nat.add_le_add_left (hle q) _)
  let narrow : QueryImpl (unifSpec + specAnsAt V ans₂) (OracleComp (unifSpec + specAnsAt V ans₁))
    | .inl u => (query (spec := unifSpec + specAnsAt V ans₁) (.inl u) :
        OracleComp (unifSpec + specAnsAt V ans₁) (unifSpec.Range u))
    | .inr q =>
        (fun s => ⟨s.1, hImp q s.1 s.2⟩) <$>
          (query (spec := unifSpec + specAnsAt V ans₁) (.inr q) :
            OracleComp (unifSpec + specAnsAt V ans₁) ((specAnsAt V ans₁).Range q))
  have hFac : ∀ Z : OracleComp (unifSpec + V) α,
      simulateQ narrow (simulateQ (restrictAnsAt (spec := V) ans₂) Z) =
        simulateQ (restrictAnsAt (spec := V) ans₁) Z := fun Z => by
    rw [← QueryImpl.simulateQ_compose]
    refine congrArg (fun f => simulateQ f Z) (funext fun t => ?_)
    rcases t with u | q
    · exact simulateQ_spec_query narrow (.inl u)
    · dsimp only [QueryImpl.compose, restrictAnsAt]
      rw [simulateQ_map]
      change Subtype.val <$> simulateQ narrow
        (liftM ((unifSpec + specAnsAt V ans₂).query (.inr q))) = _
      rw [simulateQ_spec_query]
      dsimp only [narrow]
      rw [Functor.map_map]; rfl
  unfold eqOnAnsAt at h ⊢
  rw [← hFac X, ← hFac Y, h]

end Transport

/-! ## 3. `simSessAdv` / `simSessCoin` / `simMPrimAdv` / `simMPrimCoin` Dead-Branch Bridges -/

section Bridges

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]

/-- **Dead-branch transport through `simSessAdv`** at `sessPrimAllCapBudget ℓ` (all `ℓ`). -/
theorem simSessAdv_eqOnAnsAt_of_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (bChal : W.Domain → ℕ)
    {α : Type} {X Y : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α}
    (hEq : eqOnAnsAt (spec := sessPrimSpec ℓ Pt + W)
      (ansBudgetSum (sessPrimAllCapBudget ℓ) bChal) X Y) :
    eqOnAnsAt (spec := W) bChal
      (simulateQ (simSessAdv ℓ Pt sP W) X) (simulateQ (simSessAdv ℓ Pt sP W) Y) := by
  have hSim : simSessAdv ℓ Pt sP W =
      simPrimAdvOf (sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam) W :=
    funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  rw [hSim]
  exact eqOnAnsAt_simPrimAdvOf _ (sessPrimAllCapBudget ℓ) bChal
    (sessPrimImpl_shortAnsAt_allCapBudget hPt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam) hEq

/-- **Dead-branch equality through `simSessCoin`** at `sessPrimAllCapBudget ℓ` (all `ℓ`). -/
theorem simSessCoin_eq_of_eqOnAnsAt_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (sP : SessPrimBundle ℓ Pt) {α : Type} {X Y : OracleComp (unifSpec + sessPrimSpec ℓ Pt) α}
    (hEq : eqOnAnsAt (spec := sessPrimSpec ℓ Pt) (sessPrimAllCapBudget ℓ) X Y) :
    simulateQ (simSessCoin ℓ Pt sP) X = simulateQ (simSessCoin ℓ Pt sP) Y := by
  have hSim : simSessCoin ℓ Pt sP = QueryImpl.ofLift unifSpec ProbComp +
      sessPrimImpl ℓ Pt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam :=
    funext fun | .inl _ | .inr _ => rfl
  rw [hSim]
  exact Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.simulateQ_eq_of_eqOnAnsAt
    (sessPrimImpl_shortAnsAt_allCapBudget hPt sP.C sP.K sP.Dh sP.encPt sP.encT sP.decT sP.lam) hEq

/-- **Dead-branch transport through `simMPrimAdv`** at `mprimAllCapBudget ℓ` (all `ℓ`). -/
theorem simMPrimAdv_eqOnAnsAt_of_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {ιW : Type} (W : OracleSpec ιW)
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] (bChal : W.Domain → ℕ)
    {α : Type} {X Y : OracleComp (unifSpec + (MPrimGA ℓ Pt + W)) α}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt + W) (ansBudgetSum (mprimAllCapBudget ℓ) bChal) X Y) :
    eqOnAnsAt (spec := W) bChal
      (simulateQ (simMPrimAdv ℓ Pt MP W) X) (simulateQ (simMPrimAdv ℓ Pt MP W) Y) := by
  have hSim : simMPrimAdv ℓ Pt MP W = simPrimAdvOf (primImpl MP.P +
      sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) W :=
    funext fun | .inl _ | .inr (.inl (.inl _)) | .inr (.inl (.inr _)) | .inr (.inr _) => rfl
  rw [hSim]
  exact eqOnAnsAt_simPrimAdvOf _ (mprimAllCapBudget ℓ) bChal
    (mprim_shortAnsAt_allCap hPt MP hP hSpqr) hEq

/-- **Dead-branch equality through `simMPrimCoin`** at `mprimAllCapBudget ℓ` (all `ℓ`). -/
theorem simMPrimCoin_eq_of_eqOnAnsAt_allCap (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt) (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) {α : Type} {X Y : OracleComp (unifSpec + MPrimGA ℓ Pt) α}
    (hEq : eqOnAnsAt (spec := MPrimGA ℓ Pt) (mprimAllCapBudget ℓ) X Y) :
    simulateQ (simMPrimCoin ℓ Pt MP) X = simulateQ (simMPrimCoin ℓ Pt MP) Y := by
  have hSim : simMPrimCoin ℓ Pt MP = QueryImpl.ofLift unifSpec ProbComp + (primImpl MP.P +
      sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT MP.sP.lam) :=
    funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  rw [hSim]
  exact Computational.Proofs.WordRAM.Abstract.NonVacuityWitness.simulateQ_eq_of_eqOnAnsAt
    (mprim_shortAnsAt_allCap hPt MP hP hSpqr) hEq

end Bridges

/-! ## 4. Linear Upper Bounds on `sessPrimAnsBudget` / `mprimAnsBudget` -/

theorem sessPrimAnsBudget_le (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (pq : SessPrimQuery ℓ Pt) :
    sessPrimAnsBudget ℓ pq ≤ 2 * (BitCodec.encode pq).length + 9 * ℓ + 2 ^ 23 := by
  unfold sessPrimAnsBudget; split <;> omega

theorem mprimAnsBudget_le (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (pq : (MPrimGA ℓ Pt).Domain) :
    mprimAnsBudget ℓ pq ≤ 2 * (BitCodec.encode pq).length + 9 * ℓ + 2 ^ 23 := by
  rcases pq with q | q
  · change primAnsBudget q ≤ _
    rw [encode_sum_inl_len q]; unfold primAnsBudget; split <;> omega
  · change sessPrimAnsBudget ℓ q ≤ _
    rw [encode_sum_inr_len q]; have := sessPrimAnsBudget_le ℓ q; omega

private theorem wordsFor_le_succ (w x : ℕ) : wordsFor w x ≤ x + 1 := by
  unfold wordsFor; split_ifs with h
  · omega
  · apply Nat.div_le_of_le_mul
    have : x ≤ w * x := Nat.le_mul_of_pos_left x (by omega)
    rw [Nat.mul_succ]; omega

theorem abortQuery_fits_core {w T nIO ℓ q qInst qLen outAddr : ℕ}
    (hw : 64 ≤ w) (hq : q ≤ qInst) (hIO : 2 ^ 28 + 18 * ℓ ≤ nIO)
    (hT : 2 ^ 17 * ((qInst + 3) * (nIO + 1)) ≤ T) (hW : RAMWidthOK w T nIO)
    (hOut : outAddr < 15 * 2 ^ (w - 4))
    (hLen : qLen ≤ 8 * nIO + 256 * ℓ + 2 ^ 29 * (q + 3) + 4) :
    Fits w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) ∧
    Fits w (outAddr + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4)) ∧
    1 + wordsFor w qLen + wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) + 256 ≤
      64 * ((qInst + 3) * (nIO + 1)) + 2 ^ 31 * (q + 3) := by
  have hpow : (T + nIO + 1) * (w + 1) < 2 ^ w :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) hW)
  have h65 : (T + nIO + 1) * 65 ≤ (T + nIO + 1) * (w + 1) := Nat.mul_le_mul_left _ (by omega)
  have h16 : 2 ^ w = 2 ^ (w - 4) * 2 ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : 4 ≤ w)]
  have hX1 : 3 * (nIO + 1) ≤ (qInst + 3) * (nIO + 1) := Nat.mul_le_mul_right _ (by omega)
  have hX2 : (q + 3) * 2 ^ 28 ≤ (qInst + 3) * (nIO + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hw1 := wordsFor_le_succ w qLen
  have hw2 := wordsFor_le_succ w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4)
  unfold Fits
  generalize (qInst + 3) * (nIO + 1) = X at hT hX1 hX2 ⊢
  generalize 2 ^ w = P at hpow h16 ⊢
  generalize 2 ^ (w - 4) = P4 at hOut h16
  generalize wordsFor w qLen = A at hw1 ⊢
  generalize wordsFor w (2 * qLen + 9 * ℓ + 2 ^ 23 + 4) = B at hw2 ⊢
  norm_num at hT hX2 hLen hIO h16 ⊢
  exact ⟨by omega, by omega, by omega⟩

theorem sessionIOBound_ge (ℓ qep n : ℕ) : 2 ^ 28 + 18 * ℓ ≤ sessionIOBound ℓ qep n := by
  unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega

theorem x25519Pt_encode_le_512' : ∀ p : X25519Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k, hk, h⟩ := x25519Pt_fixed_width_le_512; intro p; rw [h p]; exact hk

end Computational.Proofs.WordRAM.Session.SessPrimCapDeadBranch
