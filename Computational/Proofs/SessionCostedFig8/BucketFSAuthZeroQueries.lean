/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SessionAuthBridge -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.WireHop
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd

/-!
# Zero-Query Session Vanishing for `fsAuthCompBoundWith` & `fsAeadAuthMixtureCompBound`

Proves that inactive session slots making `0` `FSAEAD` queries contribute `0` to
`fsAuthPrgMix`, `fsAuthSWMix`, `fsAuthCompBoundMix`, `fsAuthCompBoundWith`, and
`E2E.fsAeadAuthMixtureCompBound`.
-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthZeroQueries

set_option autoImplicit false

open scoped ENNReal
open OracleSpec OracleComp
open MeasureTheory (Measure)
open _root_.CryptoGames (Party MACScheme AEADScheme WireAEAD)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.FSAEAD (MakesAtMostQueries EncMsgsOk pubRed pubRedImpl
  RatchetSenderState RatchetReceiverState)
open _root_.CryptoGames.FSAEAD.Thm5 (hp isLookaheadHop slotCount slotToHybridHopIndex hInit DG
  implWith multiImplWith otOpsWith SpecialOps)
open _root_.CryptoGames.SM.Construction (Header)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart LibsignalCiphertextWithSalt32
  lPubOf lChainPRG lAeadR lIdeal lSaltPRF32 lSaltRed slotSaltRed lWire lWireRed slotWireRed)
open _root_.CryptoGames.LibsignalSM.Proofs.WireHop (lWireRed_eq wRedImpl)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey SignalMessageProtoCodec
  maxForwardJumps)
open _root_.CryptoVerification.E2E.Signed (prgAvg prfAvg)
open _root_.CryptoVerification.E2E.Signed.FSMix (wireAvg)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv pubToAD fsCostedRedsInst fsAuthCompBound
  fsAuthCompBoundMix fsAuthPrgMix fsAuthSWMix fsAuthCompBoundWith fsAuthCompBoundWith_inst_eq
  fsAeadAuthMixtureCompBound_inst_eq)
open Computational.Proofs.GameHop.Rnd (evalDist_uniformBool_ite_true)
open Computational.Proofs.GameHop.Advantage (boolBias_eq_zero_of_apply_true_eq_half)
open Computational.Proofs.CryptoGames.FSAEAD.Theorem5Out (advBit hRunOut multiRunOut
  cumulativeChainPrgReductionOut multiSlotOtccaReductionOut)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (atomicShortB)

local notation "isR" => fun q => Sum.isRight q = true

private theorem fst_simulateQ_run_eq_of_no_inr {κ α σ₁ σ₂ : Type} {H : OracleSpec.{0, 0} κ}
    (impl₁ : QueryImpl (unifSpec + H) (StateT σ₁ ProbComp))
    (impl₂ : QueryImpl (unifSpec + H) (StateT σ₂ ProbComp))
    (h₁ : ∀ n s, (impl₁ (.inl n)).run s = (·, s) <$> query (spec := unifSpec) n)
    (h₂ : ∀ n s, (impl₂ (.inl n)).run s = (·, s) <$> query (spec := unifSpec) n)
    {c : OracleComp (unifSpec + H) α} (hc : c.IsQueryBoundP isR 0) (s₁ : σ₁) (s₂ : σ₂) :
    Prod.fst <$> (simulateQ impl₁ c).run s₁ = Prod.fst <$> (simulateQ impl₂ c).run s₂ := by
  induction c using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hc
    cases q with
    | inr x => exact False.elim (hc.1.elim (fun h => h rfl) (Nat.not_lt_zero 0))
    | inl n =>
      rw [run_simulateQ_query_bind, run_simulateQ_query_bind, h₁, h₂,
        bind_map_left, bind_map_left, map_bind, map_bind]
      exact bind_congr fun u => ih u (by simpa using hc.2 u)

private theorem no_inr_simulateQ_run {κ₁ κ₂ α σ : Type}
    {H₁ : OracleSpec.{0, 0} κ₁} {H₂ : OracleSpec.{0, 0} κ₂}
    (impl : QueryImpl (unifSpec + H₁) (StateT σ (OracleComp (unifSpec + H₂))))
    (hcoin : ∀ n s, (impl (.inl n)).run s = (·, s) <$> query (spec := unifSpec + H₂) (.inl n))
    {c : OracleComp (unifSpec + H₁) α} (hc : c.IsQueryBoundP isR 0) (s : σ) :
    ((simulateQ impl c).run s).IsQueryBoundP isR 0 := by
  induction c using OracleComp.inductionOn with
  | pure a => simp [simulateQ_pure, StateT.run_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hc
    cases q with
    | inr x => exact False.elim (hc.1.elim (fun h => h rfl) (Nat.not_lt_zero 0))
    | inl n =>
      rw [run_simulateQ_query_bind, hcoin n s, bind_map_left]
      change (liftM (OracleSpec.query (spec := unifSpec + H₂) (.inl n)) >>= fun u =>
          (simulateQ impl (k u)).run s).IsQueryBoundP isR 0
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun u => by simpa using ih u (by simpa using hc.2 u)⟩

private theorem no_inr_map {κ α β : Type} {H : OracleSpec.{0, 0} κ} (f : α → β)
    {c : OracleComp (unifSpec + H) α} (hc : c.IsQueryBoundP isR 0) :
    (f <$> c).IsQueryBoundP isR 0 :=
  (isQueryBoundP_map_iff _ _ _).mpr hc

private theorem no_inr_bind {κ α β : Type} {H : OracleSpec.{0, 0} κ}
    {c : OracleComp (unifSpec + H) α} {k : α → OracleComp (unifSpec + H) β}
    (hc : c.IsQueryBoundP isR 0) (hk : ∀ a, (k a).IsQueryBoundP isR 0) :
    (c >>= k).IsQueryBoundP isR 0 :=
  (isQueryBoundP_bind hc fun a _ => hk a).mono (Nat.zero_add 0).le

private theorem no_inr_liftM {κ α : Type} {H : OracleSpec.{0, 0} κ} (p : ProbComp α) :
    (liftM p : OracleComp (unifSpec + H) α).IsQueryBoundP isR 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n k ih =>
    change (liftM (OracleSpec.query (spec := unifSpec + H) (.inl n)) >>= fun u =>
        (liftM (k u) : OracleComp (unifSpec + H) α)).IsQueryBoundP isR 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simpa using ih u⟩

public theorem evalDist_bind_const_probComp {α β : Type} [MeasurableSpace β]
    (p : ProbComp α) (q : ProbComp β) :
    𝒟[p >>= fun _ => q] = 𝒟[q] := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n k ih =>
    change 𝒟[query (spec := unifSpec) n >>= fun u => (k u >>= fun _ => q)] = 𝒟[q]
    rw [evalDist_bind_congr _ _ (fun _ => q) ih, evalDist_bind_of_discrete]
    ext s hs
    rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable]; simp

private theorem boolBias_uniformBool_key_beq {K : Type} [SampleableType K] (c₀ : ProbComp Bool) :
    𝒟[do
      let b ← ($ᵗ Bool : ProbComp Bool)
      let _ ← ($ᵗ K : ProbComp K)
      let out ← c₀
      pure (b == out)].boolBias = 0 := by
  apply boolBias_eq_zero_of_apply_true_eq_half
  have hdrop :
      𝒟[do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let _ ← ($ᵗ K : ProbComp K)
        let out ← c₀
        pure (b == out)] =
      𝒟[do
        let b ← ($ᵗ Bool : ProbComp Bool)
        if b then (c₀ >>= fun out => pure (true == out))
        else (c₀ >>= fun out => pure (false == out))] :=
    evalDist_bind_congr _ _ _ fun b => by
      rw [evalDist_bind_const_probComp ($ᵗ K : ProbComp K)]; cases b <;> rfl
  rw [hdrop, evalDist_uniformBool_ite_true]
  have hT : (c₀ >>= fun out => pure (true == out)) = c₀ := by simp
  have hF : 𝒟[c₀ >>= fun out => pure (false == out)] {true} = 𝒟[c₀] {false} := by
    rw [evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton true) Measurable.of_discrete.aemeasurable,
      MeasureTheory.lintegral_fintype, Fintype.sum_bool]
    simp
  have huniv : 𝒟[c₀] {true} + 𝒟[c₀] {false} = 1 := by
    rw [← MeasureTheory.measure_union (by simp) (measurableSet_singleton false),
      show ({true} ∪ {false} : Set Bool) = Set.univ by ext x; cases x <;> simp]
    exact MeasureTheory.measure_univ
  rw [hT, hF, huniv, one_div]

private theorem prgAdvantage_const_eq_zero {Seed R : Type}
    [SampleableType Seed] [SampleableType R]
    (prg : PRGScheme Seed R) (adv : PRGScheme.PRGAdversary R)
    (hconst : ∀ r₁ r₂, adv r₁ = adv r₂) :
    prg.prgAdvantage adv = 0 := by
  obtain ⟨s₀⟩ := SampleableType.nonempty Seed
  have hEq : ∀ r, adv r = adv (prg.gen s₀) := fun r => hconst r (prg.gen s₀)
  unfold PRGScheme.prgAdvantage PRGScheme.prgRealExperiment PRGScheme.prgIdealExperiment
  simp only [hEq, evalDist_bind_const_probComp]
  rw [Measure.boolDist, ENNReal.absDiff_self]

private theorem boolBias_keyedGame_no_inr_eq_zero {κ K σ : Type} {H : OracleSpec.{0, 0} κ}
    [SampleableType K] (mkSt : Bool → K → σ)
    (oracles : QueryImpl H (StateT σ ProbComp))
    (adv : OracleComp (unifSpec + H) Bool) (h0 : adv.IsQueryBoundP isR 0)
    (g : ProbComp Bool)
    (hg : g = do
      let b ← $ᵗ Bool
      let key ← $ᵗ K
      let impl := (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oracles
      let b' ← (simulateQ impl adv).run' (mkSt b key)
      return b == b') :
    𝒟[g].boolBias = 0 := by
  let impl : QueryImpl (unifSpec + H) (StateT σ ProbComp) :=
    (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + oracles
  obtain ⟨k₀⟩ := SampleableType.nonempty K
  have hcoin : ∀ n s, (impl (.inl n)).run s = (·, s) <$> query (spec := unifSpec) n := fun n s => by
    simp [impl, QueryImpl.liftTarget, map_eq_bind_pure_comp]
  let c₀ := Prod.fst <$> (simulateQ impl adv).run (mkSt false k₀)
  have hgame : g = (do let b ← $ᵗ Bool; let _ ← $ᵗ K; let b' ← c₀; pure (b == b')) := by
    rw [hg]
    exact bind_congr fun b => bind_congr fun key =>
      congrArg (· >>= fun b' => pure (b == b')) <| by
        rw [StateT.run'_eq]; exact fst_simulateQ_run_eq_of_no_inr impl impl hcoin hcoin h0 _ _
  rw [hgame]; exact boolBias_uniformBool_key_beq c₀

private theorem prfAdvantage_no_inr_eq_zero {Key Input Tag : Type} [DecidableEq Input]
    [SampleableType Key] [SampleableType Tag]
    (mac : MACScheme Key Input Tag) (adv : MACScheme.PRFAdversary Input Tag)
    (h0 : adv.IsQueryBoundP isR 0) : mac.prfAdvantage adv = 0 :=
  boolBias_keyedGame_no_inr_eq_zero (fun b key => { key, b }) (MACScheme.prfEval mac) adv h0 _ rfl

private theorem wireOtccaAdvantage_no_inr_eq_zero {K AD H M M' C T : Type}
    [SampleableType K] [SampleableType C] [SampleableType T] [DecidableEq AD] [DecidableEq T]
    (ae : WireAEAD K AD H M M' C T) (adv : WireAEAD.WireAdversary AD H M M' T)
    (h0 : adv.IsQueryBoundP isR 0) : ae.wireOtccaAdvantage adv = 0 :=
  boolBias_keyedGame_no_inr_eq_zero (fun b key => { key, b })
    (ae.wireEncrypt + ae.wireDecrypt) adv h0 _ rfl

private theorem pubToAD_no_inr {Pt : Type} {ℓ : ℕ}
    (codec : SignalMessageProtoCodec) (A : FsAdv Pt ℓ) (h0 : MakesAtMostQueries A 0) :
    (pubToAD codec A).IsQueryBoundP isR 0 := by
  have hA : A.IsQueryBoundP isR 0 := h0.of_imp fun x hx => by cases x <;> simp at hx ⊢
  unfold pubToAD pubRed; rw [StateT.run'_eq]
  refine no_inr_map Prod.fst (no_inr_simulateQ_run _ ?_ hA false)
  intro n s; simp [pubRedImpl, StateT.run_lift, map_eq_bind_pure_comp]

private theorem multiSlotOtcca_no_inr {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (maxSkip N : ℕ) (la : Bool) (A : FsAdv Pt ℓ) (h0 : MakesAtMostQueries A 0) :
    (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT idOf)
      (lChainPRG C.F) maxSkip N la advBit (pubToAD codec A)).IsQueryBoundP isR 0 := by
  unfold multiSlotOtccaReductionOut multiRunOut
  refine no_inr_bind (no_inr_liftM ($ᵗ Bool)) fun b =>
    no_inr_bind (no_inr_simulateQ_run _ ?_ (pubToAD_no_inr codec A h0) (hInit b .unknown)) fun _ => by simp
  intro n s; simp [multiImplWith, QueryImpl.liftTarget, map_eq_bind_pure_comp]; rfl

/-- `fsAuthPrgMix` vanishes whenever `A o` makes `0` `FSAEAD` queries for every `o`. -/
public theorem fsAuthPrgMix_eq_zero_of_zero_queries {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip m : ℕ)
    (A : α → FsAdv Pt ℓ) (h0 : ∀ o, MakesAtMostQueries (A o) 0) :
    fsAuthPrgMix C codec ℓ encT oa idOf maxSkip A m = 0 := by
  unfold fsAuthPrgMix; apply prgAdvantage_const_eq_zero; intro mt₁ mt₂; unfold prgAvg
  refine congrArg (oa >>= ·) (funext fun o => ?_); dsimp only
  let impl := implWith (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
    (lChainPRG C.F) maxSkip (hp (m / 2) 0 (isLookaheadHop m)) (DG (lChainPRG C.F))
    (none : Option (SpecialOps (Header Pt × LibsignalMsgPublicPart) (Plain ℓ)
      LibsignalCiphertextWithSalt32 ProbComp))
  have hcoin : ∀ n s, (impl (.inl n)).run s = (·, s) <$> query (spec := unifSpec) n := fun n s => by
    simp [impl, implWith, QueryImpl.liftTarget, map_eq_bind_pure_comp]
  unfold cumulativeChainPrgReductionOut hRunOut
  refine congrArg ((liftM ($ᵗ Bool : ProbComp Bool) : ProbComp Bool) >>= ·) (funext fun b => ?_)
  simpa only [advBit, map_eq_bind_pure_comp, Function.comp_def] using
    fst_simulateQ_run_eq_of_no_inr (H := CryptoGames.FSAEAD.spec _ _ _ _ _) impl impl hcoin hcoin
      (pubToAD_no_inr codec (A o) (h0 o))
      (hInit b (.mat (m / 2) mt₁)) (hInit b (.mat (m / 2) mt₂))

/-- `fsAuthSWMix` vanishes whenever `Afalse o` and `Atrue o` make `0` `FSAEAD` queries. -/
public theorem fsAuthSWMix_eq_zero_of_zero_queries {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip q m : ℕ)
    (Afalse Atrue : α → FsAdv Pt ℓ)
    (h0F : ∀ o, MakesAtMostQueries (Afalse o) 0)
    (h0T : ∀ o, MakesAtMostQueries (Atrue o) 0) :
    fsAuthSWMix C codec ℓ encT oa idOf maxSkip q Afalse Atrue m = 0 := by
  unfold fsAuthSWMix; dsimp only
  let la := isLookaheadHop m; let N := if la then q + (maxSkip + 1) else q
  have hSalt : (lSaltPRF32 C.F).prfAdvantage
      (prfAvg oa fun o => lSaltRed C codec ℓ encT (idOf o)
        (slotSaltRed C codec ℓ encT (idOf o) N (m / 2)
          (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
            (lChainPRG C.F) maxSkip N la advBit (pubToAD codec (Afalse o))))) = 0 := by
    refine prfAdvantage_no_inr_eq_zero _ _ (no_inr_bind (no_inr_liftM oa) fun o => ?_)
    let adv₀ := multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
      (lChainPRG C.F) maxSkip N la advBit (pubToAD codec (Afalse o))
    have h0o := multiSlotOtcca_no_inr C codec ℓ encT (idOf o) maxSkip N la (Afalse o) (h0F o)
    have hSlot : (slotSaltRed C codec ℓ encT (idOf o) N (m / 2) adv₀).IsQueryBoundP isR 0 := by
      unfold slotSaltRed
      refine no_inr_bind (no_inr_liftM _) fun _ => no_inr_bind (no_inr_liftM _) fun _ =>
        no_inr_map _ (no_inr_simulateQ_run _ ?_ h0o _)
      intro n s; simp [CryptoGames.FSAEAD.Thm5.slotRedImpl, StateT.run_lift, map_eq_bind_pure_comp]
    unfold lSaltRed; dsimp only
    refine no_inr_bind (no_inr_liftM _) fun _ => ?_; rw [StateT.run'_eq]
    refine no_inr_bind (no_inr_map _ (no_inr_simulateQ_run _ ?_ hSlot _)) fun _ => by simp
    intro n s; simp [StateT.run_lift, map_eq_bind_pure_comp]
  have hWire : (lWire C codec ℓ).wireOtccaAdvantage
      (wireAvg oa fun o => lWireRed C codec ℓ encT (idOf o) 0
        (slotWireRed C codec ℓ encT (idOf o) (m / 2)
          (multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
            (lChainPRG C.F) maxSkip N la advBit (pubToAD codec (Atrue o))))) = 0 := by
    refine wireOtccaAdvantage_no_inr_eq_zero _ _ (no_inr_bind (no_inr_liftM oa) fun o => ?_)
    let adv₀ := multiSlotOtccaReductionOut (lIdeal C codec ℓ encT) (lAeadR C codec ℓ encT (idOf o))
      (lChainPRG C.F) maxSkip N la advBit (pubToAD codec (Atrue o))
    have h0o := multiSlotOtcca_no_inr C codec ℓ encT (idOf o) maxSkip N la (Atrue o) (h0T o)
    have hSlot : (slotWireRed C codec ℓ encT (idOf o) (m / 2) adv₀).IsQueryBoundP isR 0 := by
      unfold slotWireRed
      refine no_inr_map _ (no_inr_simulateQ_run _ ?_ h0o _)
      intro n s; simp [CryptoGames.FSAEAD.Thm5.slotRedImpl, StateT.run_lift, map_eq_bind_pure_comp]
    rw [lWireRed_eq]
    refine no_inr_bind (no_inr_simulateQ_run _ ?_ hSlot _) fun ⟨_, st⟩ => ?_
    · intro n s; simp [wRedImpl, StateT.run_lift, map_eq_bind_pure_comp]
    · by_cases hc : st.2.2.1 = true
      · simpa [hc] using no_inr_liftM (H := WireAEAD.wireSpec _ _ _ _ _) ($ᵗ Bool)
      · simp [hc]
  rw [hSalt, hWire]; simp

/-- `fsAuthCompBoundMix` vanishes whenever `A stage la o` makes `0` `FSAEAD` queries. -/
public theorem fsAuthCompBoundMix_eq_zero_of_zero_queries {Pt : Type} [DecidableEq Pt] {α : Type}
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (oa : ProbComp α) (idOf : α → Party → IdentityKey) (maxSkip qR : ℕ)
    (A : Bool → Bool → α → FsAdv Pt ℓ)
    (h0 : ∀ stage la o, MakesAtMostQueries (A stage la o) 0) :
    fsAuthCompBoundMix C codec ℓ encT oa idOf maxSkip qR A = 0 := by
  unfold fsAuthCompBoundMix
  rw [Finset.sum_eq_zero fun j _ => by
    dsimp only
    rw [fsAuthPrgMix_eq_zero_of_zero_queries C codec ℓ encT oa idOf maxSkip _ _ (h0 false _),
      fsAuthSWMix_eq_zero_of_zero_queries C codec ℓ encT oa idOf maxSkip qR _ _ _
        (h0 false _) (h0 true _), add_zero], mul_zero]

private theorem encMsgsOk_of_zero_queries {Pt : Type} {ℓ : ℕ} {A : FsAdv Pt ℓ}
    (h0 : MakesAtMostQueries A 0) :
    EncMsgsOk (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortB m.1) A :=
  h0.of_imp fun t ht => by cases t with | inl _ => simp [CryptoGames.FSAEAD.encBadMsg] at ht | inr _ => rfl

/-- `fsAuthCompBoundWith` on `fsCostedRedsInst` vanishes whenever `A stage la` makes `0` queries. -/
public theorem fsAuthCompBoundWith_inst_eq_zero_of_zero_queries
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (qR : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (A : Bool → Bool → FsAdv Pt ℓ)
    (h0 : ∀ stage la, MakesAtMostQueries (A stage la) 0) :
    fsAuthCompBoundWith C protoSignalCodec ℓ qR
      (fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR) A = 0 := by
  rw [fsAuthCompBoundWith_inst_eq C ℓ encT idOf qR 0 hℓ hinj A
    (fun s la => (h0 s la).mono (Nat.zero_le qR)) (fun s la => encMsgsOk_of_zero_queries (h0 s la))]
  have hpure : fsAuthCompBound C protoSignalCodec ℓ encT idOf qR 0 A =
      fsAuthCompBoundMix C protoSignalCodec ℓ encT (pure ()) (fun _ => idOf) maxForwardJumps qR
        (fun stage la _ => A stage la) := by
    unfold fsAuthCompBoundMix fsAuthCompBound
    have hslot : slotCount maxForwardJumps qR = CryptoVerification.LibsignalSession.fsSlotCount qR := rfl
    rw [hslot]
    refine congrArg (2 * ·) (Finset.sum_congr rfl fun k _ => ?_)
    dsimp only
    unfold fsAuthPrgMix CryptoVerification.LibsignalSession.chainPRGTermAuth
      fsAuthSWMix CryptoVerification.LibsignalSession.saltPRFTermAuth
      CryptoVerification.LibsignalSession.wireOtccaTermAuth
    have hprg : ∀ {R : Type} (f : R → ProbComp Bool), prgAvg (pure ()) (fun (_ : Unit) => f) = f :=
      fun f => funext fun mt => by unfold prgAvg; exact pure_bind () (fun _ => f mt)
    rw [hprg]
    dsimp only [prfAvg, wireAvg, Computational.Proofs.ReductionDsl.FsAtomicSoundness.multiSlotAdvAuth]
    simp only [liftM_pure, pure_bind]
  rw [hpure]
  exact fsAuthCompBoundMix_eq_zero_of_zero_queries C protoSignalCodec ℓ encT (pure ())
    (fun _ => idOf) maxForwardJumps qR (fun stage la _ => A stage la) (fun s la _ => h0 s la)

/-- `E2E.fsAeadAuthMixtureCompBound` on `fsCostedRedsInst` vanishes whenever `A stage la o` makes
`0` `FSAEAD` queries. -/
public theorem fsAeadAuthMixtureCompBound_inst_eq_zero_of_zero_queries
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {α : Type}
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (oa : ProbComp α)
    (idOf : α → Party → IdentityKey) (qR : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hinj : Function.Injective encT)
    (A : Bool → Bool → α → FsAdv Pt ℓ)
    (h0 : ∀ stage la o, MakesAtMostQueries (A stage la o) 0) :
    CryptoVerification.E2E.fsAeadAuthMixtureCompBound C protoSignalCodec ℓ oa qR
      (fun o => fsCostedRedsInst C protoSignalCodec ℓ encT (idOf o) qR) A = 0 := by
  rw [fsAeadAuthMixtureCompBound_inst_eq C ℓ encT oa idOf qR hℓ hinj A
    (fun s la o => (h0 s la o).mono (Nat.zero_le qR))
    (fun s la o => encMsgsOk_of_zero_queries (h0 s la o))]
  exact fsAuthCompBoundMix_eq_zero_of_zero_queries C protoSignalCodec ℓ encT oa idOf 25000 qR A h0

end Computational.Proofs.SessionCostedFig8.BucketFSAuthZeroQueries
