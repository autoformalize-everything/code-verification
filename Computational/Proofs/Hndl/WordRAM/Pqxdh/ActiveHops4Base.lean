/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23  -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.Advantage
import Computational.Proofs.GameHop.Rnd
import Computational.Proofs.Hndl.Pqxdh.Hop4Base
import Computational.Proofs.Hndl.Pqxdh.SamplingBase
import VCVio.EvalDist.Monad.Basic

/-!
# Active Creation-Order HNDL Security: Hop 4 Base Infrastructure (`ActiveHops4Base`)

Untrusted, proof-side only (`std3` axioms only). Provides:
1. Ghost-instrumented full-PRF game `activePrfRichImpl` / `activePrfRichExp` (exact `evalDist`
   equality with `activePrfHybridExp ... M` for any bounded adversary `A`), tracking `badPk`
   (duplicate honest PQSPK public keys), `badDh2` (duplicate initiator `dh2` values), and per-session
   PRF tags `(bIdx, sMin, dhTuple)` directly through `activeDispatch`.
2. Dynamic telescoping collision bounds (`pr_rich_badPk_le`: `≤ M_spk*(M_spk-1) / 2^256` and
   `pr_rich_badDh2_le`: `≤ M_send*(M_send-1) / 2^251`) using `CryptoWellFormedPrimitivesδ P` —
   zero `badCt` / zero `InSecKemShCr` needed.
3. Unconditionally monotone early-abort predicate `isDeadRich`, full structural invariant
   `RichInv`, and the 4 algebraic partner-tag lemmas (`forward_partner_tag`, `backward_partner_tag`,
   `init_tag_inj`, `resp_tag_inj`) plus `isDeadRich_imp_bad_or_unclean`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open MeasureTheory (Measure measure_ne_top)
open OracleComp.ProgramLogic (wp wp_pure wp_bind wp_add wp_mono wp_mono_of_support)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ DRKey HandshakeHdr
  KeyIndAdversary KeyIndQuery KeyIndResponse PreKeyBundleInput Primitives QueryBudget SessionId
  Setup buildSecrets isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery isKeyIndSendQuery keyIndSpec
  kyberCtLen kyberPkLen sampleBytes32 sampleDRKey96 sampleKemKeyGen sampleRandom64 sampleScalar32)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (evalDist_bind_true_eq_wp evalDist_pure_true_eq_ite
  length_of_mem_support_sampleBytes32)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (activeMOn activeMSend activeMSpk)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveEval (ActiveCoreState ActiveInitSess ActiveKemSlot
  ActivePKeys ActivePrfEntry ActivePrin ActiveRespSess ActiveSpk DhTuple activeAcceptCore
  activeAllTestedClean activeAllTestedCleanMode activeCheckBundleProv activeDispatch
  activeFindHonestPrin activeFindPrfCache activeFirstSlot activeInitiateCore
  activeIsHonestUncorrupted activeIsSpkRevealed activeKoskBundleOk genNormalSlotsLean)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops0 (activePrfHybridExp activePrfHybridImpl
  activePrfHybridStep)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops23 (genNormalSlotsLean_order)

private theorem stateT_run_ite {σ : Type} {m : Type → Type} {α : Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (s : σ) :
    (if c then a else b).run s = if c then a.run s else b.run s := by
  split_ifs <;> rfl

private theorem wp_const_le {α : Type} (mx : ProbComp α) (c : ℝ≥0∞) :
    wp mx (fun _ => c) ≤ c :=
  (OracleComp.ProgramLogic.wp_const mx c).le

private theorem evalDist_le_one_true (mx : ProbComp Bool) :
    𝒟[mx] {true} ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ {true})).trans (evalDist_apply_univ_le_one mx)

private theorem ite_bind_evalDist_le {α : Type} {c : Prop} [Decidable c]
    {a b : ProbComp α} {k : α → ProbComp Bool} {bound : ℝ≥0∞}
    (ht : c → 𝒟[a >>= k] {true} ≤ bound) (hf : ¬ c → 𝒟[b >>= k] {true} ≤ bound) :
    𝒟[(if c then a else b) >>= k] {true} ≤ bound := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

private theorem ite_bind_eq {α₁ α₂ β : Type} {c : Prop} [Decidable c]
    {a₁ b₁ : ProbComp α₁} {a₂ b₂ : ProbComp α₂} {k₁ : α₁ → ProbComp β} {k₂ : α₂ → ProbComp β}
    (ht : c → (a₁ >>= k₁) = (a₂ >>= k₂)) (hf : ¬ c → (b₁ >>= k₁) = (b₂ >>= k₂)) :
    ((if c then a₁ else b₁) >>= k₁) = ((if c then a₂ else b₂) >>= k₂) := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

private theorem mem_support_ite_cases {α : Type} {c : Prop} [Decidable c]
    {a b : ProbComp α} {p : α}
    (h : p ∈ support (if c then a else b)) :
    (c ∧ p ∈ support a) ∨ (¬ c ∧ p ∈ support b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact Or.inl ⟨hc, h⟩
  · simp only [hc, ↓reduceIte] at h; exact Or.inr ⟨hc, h⟩

private theorem eq_true_of_not_not_eq_true {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b <;> simp_all

private theorem map_snd_if_eq {α β γ : Type} (l : List (α × β)) (f : α × β → γ)
    (p : α → Bool) (g : β → β) (h : ∀ a b, f (a, g b) = f (a, b)) :
    (l.map fun (a, b) => if p a then (a, g b) else (a, b)).map f = l.map f := by
  rw [List.map_map]; congr 1; funext ⟨a, b⟩; dsimp only [Function.comp_apply]
  split_ifs
  · exact h a b
  · rfl

private theorem mem_map_snd_if {α β : Type} {l : List (α × β)} {p : α → Bool} {g : β → β}
    {a : α} {b : β} (h : (a, b) ∈ l) :
    (a, if p a then g b else b) ∈ l.map fun (x, y) => if p x then (x, g y) else (x, y) :=
  List.mem_map.mpr ⟨(a, b), h, by dsimp only; split_ifs <;> rfl⟩

private theorem not_mem_map_fst_of_not_any {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (h : ¬ (l.any fun x => x.1 == k) = true) :
    k ∉ l.map Prod.fst := fun hM => by
  rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
  exact h (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩)

theorem mem_unique_of_map_nodup {α β : Type} {f : α → β} {l : List α}
    (hNd : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hEq : f a = f b) :
    a = b := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (hEq ▸ List.mem_map_of_mem hb') hNd.1
      · exact absurd (hEq.symm ▸ List.mem_map_of_mem ha') hNd.1
      · exact ih hNd.2 ha' hb'

theorem find?_eq_some_of_mem_map_nodup {α β : Type} [BEq β] [LawfulBEq β] {f : α → β} {l : List α}
    (hNd : (l.map f).Nodup) {a : α} (ha : a ∈ l) :
    l.find? (fun x => f x == f a) = some a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at hNd
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp
      · have hNe : f x ≠ f a := fun h => hNd.1 (h ▸ List.mem_map_of_mem ha')
        simp [beq_false_of_ne hNe, ih hNd.2 ha']

/-! ## §1. Ghost-Instrumented Full-PRF Game `activePrfRichImpl` -/

/-- Creation-order PRF cache tag `((bIdx, sMin), dhTuple)`. -/
abbrev ActiveTag := (Nat × Nat) × DhTuple

/-- Deterministic ghost metadata tracked alongside `ActiveCoreState S` in Hop 4.
Never influences any oracle response. -/
structure Hop4Meta (S : Setup) where
  initMeta : List (SessionId S × Bytes × Option ActiveTag)
  respMeta : List (SessionId S × Option ActiveTag)
  badPk    : Bool
  badDh2   : Bool

@[expose] def Hop4Meta.empty (S : Setup) : Hop4Meta S :=
  { initMeta := [], respMeta := [], badPk := false, badDh2 := false }

@[expose] def Hop4Meta.findInitTag {S : Setup} (m : Hop4Meta S) (sid : SessionId S) :
    Option ActiveTag :=
  (m.initMeta.find? fun p => p.1 == sid).bind fun p => p.2.2

@[expose] def Hop4Meta.findRespTag {S : Setup} (m : Hop4Meta S) (sid : SessionId S) :
    Option ActiveTag :=
  (m.respMeta.find? fun p => p.1 == sid).bind fun p => p.2

/-- Session ID extracted from an `initiate`/`accept` query (`none` for other queries). -/
@[expose] def querySid? {S : Setup} : KeyIndQuery S → Option (SessionId S)
  | .initiateOPK u i _ => some (.sendOPK u i)
  | .initiateNoOPK u i _ => some (.sendNoOPK u i)
  | .acceptOPK k j o _ => some (.recvOPK k j o)
  | .acceptNoOPK k j l _ => some (.recvNoOPK k j l)
  | _ => none

/-- Full-PRF cache evaluation (always lazy uniform `DRKey`, no cutoff check). -/
@[expose] def richEvalSlot {S : Setup} (st : ActiveCoreState S) (tag : ActiveTag) :
    StateT (Hop4Meta S) ProbComp (DRKey × List ActivePrfEntry) :=
  match activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 with
  | some dk => pure (dk, st.prfCache)
  | none => do
      let dk ← StateT.lift sampleDRKey96
      pure (dk, (tag.1, (tag.2, dk)) :: st.prfCache)

theorem richEvalSlot_support {S : Setup} {st : ActiveCoreState S} {tag : ActiveTag}
    {m : Hop4Meta S} {res : (DRKey × List ActivePrfEntry) × Hop4Meta S}
    (hSup : res ∈ support ((richEvalSlot st tag).run m)) :
    res.2 = m ∧
    activeFindPrfCache res.1.2 tag.1.1 tag.1.2 tag.2 = some res.1.1 ∧
    (∀ b s d v, activeFindPrfCache st.prfCache b s d = some v →
      activeFindPrfCache res.1.2 b s d = some v) ∧
    ((st.prfCache.map fun e => (e.1, e.2.1)).Nodup →
      (res.1.2.map fun e => (e.1, e.2.1)).Nodup) ∧
    ((res.1.2 = st.prfCache ∧ activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 = some res.1.1) ∨
     (res.1.2 = (tag.1, (tag.2, res.1.1)) :: st.prfCache ∧
      activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 = none)) := by
  unfold richEvalSlot at hSup
  cases hF : activeFindPrfCache st.prfCache tag.1.1 tag.1.2 tag.2 with
  | some dk =>
      simp only [hF, StateT.run_pure, mem_support_pure_iff] at hSup
      subst hSup
      exact ⟨rfl, hF, fun _ _ _ _ h => h, id, Or.inl ⟨rfl, rfl⟩⟩
  | none =>
      simp only [hF, StateT.run_bind, StateT.run_lift, StateT.run_pure,
        mem_support_bind_iff, mem_support_pure_iff] at hSup
      rcases hSup with ⟨⟨dk, m0⟩, ⟨dk', _, hPair⟩, rfl⟩
      rcases hPair with ⟨rfl, rfl⟩
      refine ⟨rfl, by simp [activeFindPrfCache], ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
      · intro b s d v hv
        have hNe : ¬ (tag.1 == (b, s) && tag.2 == d) = true := by
          intro hEq
          simp only [Bool.and_eq_true, beq_iff_eq] at hEq
          have hb : b = tag.1.1 := (congrArg Prod.fst hEq.1).symm
          have hs : s = tag.1.2 := (congrArg Prod.snd hEq.1).symm
          rw [hb, hs, ← hEq.2, hF] at hv; cases hv
        simp only [activeFindPrfCache, List.find?_cons, Bool.eq_false_iff.mpr hNe]
        exact hv
      · intro hNd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hMem => ?_, hNd⟩
        rcases List.mem_map.mp hMem with ⟨e, he, hEq⟩
        have hP := List.find?_eq_none.mp (Option.map_eq_none_iff.mp hF) e he
        have h1 : e.1 = tag.1 := congrArg Prod.fst hEq
        have h2 : e.2.1 = tag.2 := congrArg Prod.snd hEq
        exact hP (by simp [h1, h2])

@[expose] def richGenKem {S : Setup} (P : Primitives) (M_send : Nat) (st' : ActiveCoreState S) :
    StateT (Hop4Meta S) ProbComp (Bytes × Bytes × List ActiveKemSlot) := do
  let (pqPk, pqSk) ← StateT.lift (sampleKemKeyGen P)
  let slots ← StateT.lift (genNormalSlotsLean P M_send pqPk)
  let m ← get
  let dupPk := st'.spkBundles.any fun p => p.2.pqPk == pqPk
  set { m with badPk := m.badPk || dupPk }
  return (pqPk, pqSk, slots)

@[expose] def richInitPlug {S : Setup} (P : Primitives) (sid? : Option (SessionId S))
    (st' : ActiveCoreState S) (bu : PreKeyBundleInput)
    (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) :
    StateT (Hop4Meta S) ProbComp (Option (Bytes × DRKey × List ActivePrfEntry)) := do
  match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
  | none =>
      let coins ← StateT.lift sampleBytes32
      match P.kemEncaps bu.pqspkB coins with
      | none => return none
      | some (ss, ct) =>
          let m ← get
          let dupDh2 := m.initMeta.any fun p => p.2.1 == dh2
          let initMeta' := match sid? with
            | some sid => (sid, dh2, none) :: m.initMeta
            | none => m.initMeta
          set { m with initMeta := initMeta', badDh2 := m.badDh2 || dupDh2 }
          return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
  | some (_, bE) =>
      match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
      | none => return none
      | some slot =>
          match activeFirstSlot bE.revSlots slot.ct with
          | none => return none
          | some slotMin =>
              let tag : ActiveTag := ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
              let (dk, cache') ← richEvalSlot st' tag
              let m ← get
              let dupDh2 := m.initMeta.any fun p => p.2.1 == dh2
              let initMeta' := match sid? with
                | some sid => (sid, dh2, some tag) :: m.initMeta
                | none => m.initMeta
              set { m with initMeta := initMeta', badDh2 := m.badDh2 || dupDh2 }
              return some (slot.ct, dk, cache')

@[expose] def richAccPlug {S : Setup} (P : Primitives) (sid? : Option (SessionId S))
    (st' : ActiveCoreState S) (bEntry : ActiveSpk) (hdr : HandshakeHdr)
    (dh1 dh2 dh3 : Bytes) (dh4? : Option Bytes) :
    StateT (Hop4Meta S) ProbComp (Option DRKey × List ActivePrfEntry) := do
  match activeFirstSlot bEntry.revSlots hdr.kemCt with
  | none =>
      match P.kemDecaps bEntry.pqSk hdr.kemCt with
      | none => return (none, st'.prfCache)
      | some ss =>
          let m ← get
          let respMeta' := match sid? with
            | some sid => (sid, none) :: m.respMeta
            | none => m.respMeta
          set { m with respMeta := respMeta' }
          return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
  | some slotMin =>
      let tag : ActiveTag := ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?))
      let (dk, cache') ← richEvalSlot st' tag
      let m ← get
      let respMeta' := match sid? with
        | some sid => (sid, some tag) :: m.respMeta
        | none => m.respMeta
      set { m with respMeta := respMeta' }
      return (some dk, cache')

/-- Single step of the ghost-instrumented full-PRF game `F_M^{rich}`. -/
@[expose] def activePrfRichStep {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) (q : KeyIndQuery S) (st : ActiveCoreState S) :
    StateT (Hop4Meta S) ProbComp (KeyIndResponse × ActiveCoreState S) :=
  activeDispatch P roMode allowRevealDh (richGenKem P M_send) (richInitPlug P (querySid? q))
    (richAccPlug P (querySid? q)) q st

/-- Full `QueryImpl` for `activePrfRichStep`. -/
@[expose] def activePrfRichImpl {S : Setup} (P : Primitives) (M_send : Nat)
    (roMode allowRevealDh : Bool) :
    QueryImpl (unifSpec + keyIndSpec S) (StateT (ActiveCoreState S × Hop4Meta S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (ActiveCoreState S × Hop4Meta S) ProbComp) +
    (fun q => StateT.mk fun (st, m) => do
      let ((r, st'), m') ← (activePrfRichStep P M_send roMode allowRevealDh q st).run m
      pure (r, (st', m')) : QueryImpl (keyIndSpec S) (StateT (ActiveCoreState S × Hop4Meta S) ProbComp))

/-- Runs `A` against `activePrfRichImpl` returning `(secb, b', finalSt, finalMeta)`. -/
@[expose] def activePrfRichRun {S : Setup} (P : Primitives) (b : QueryBudget)
    (roMode allowRevealDh : Bool) (A : KeyIndAdversary S) :
    ProbComp (Bool × Bool × ActiveCoreState S × Hop4Meta S) := do
  let secb ← $ᵗ Bool
  let (b', finalSt, finalMeta) ←
    (simulateQ (activePrfRichImpl P (activeMSend S b) roMode allowRevealDh) A.run).run
      (ActiveCoreState.empty S secb, Hop4Meta.empty S)
  pure (secb, b', finalSt, finalMeta)

/-! ### Shared Plug Support Characterizations -/

private theorem richInitPlug_support_none {S : Setup} {P : Primitives} {sid? : Option (SessionId S)}
    {st : ActiveCoreState S} {bu : PreKeyBundleInput}
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {m m1 : Hop4Meta S}
    (hPlug : (none, m1) ∈ support ((richInitPlug P sid? st bu dh1 dh2 dh3 dh4?).run m)) :
    m1 = m := by
  unfold richInitPlug at hPlug
  cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
  | none =>
      simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hPlug
      rcases hPlug with ⟨coins, _, hPlug⟩
      cases hEnc : P.kemEncaps bu.pqspkB coins <;>
        (simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
          pure_bind, mem_support_pure_iff] at hPlug; cases hPlug <;> rfl)
  | some bPair =>
      simp only [hFB] at hPlug
      cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
      | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; rfl
      | some slot =>
          simp only [hFSl] at hPlug
          cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
          | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug; rfl
          | some _ =>
              simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
                pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hPlug
              rcases hPlug with ⟨_, _, hPlug⟩; cases hPlug

private theorem richInitPlug_support_none_false {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) {sid? : Option (SessionId S)}
    {st : ActiveCoreState S} {bu : PreKeyBundleInput}
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {m m1 : Hop4Meta S}
    (hPqLen : bu.pqspkB.length = kyberPkLen)
    (hSlots : ∀ p ∈ st.spkBundles, p.2.revSlots.map (·.sIdx) = (List.range M_send).reverse)
    (hLt : st.sendCnt < M_send)
    (hPlug : (none, m1) ∈ support ((richInitPlug P sid? st bu dh1 dh2 dh3 dh4?).run m)) :
    False := by
  unfold richInitPlug at hPlug
  cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
  | none =>
      simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        mem_support_bind_iff] at hPlug
      rcases hPlug with ⟨coins, hC, hPlug⟩
      have hSome := hP.kemEncaps_isSome bu.pqspkB coins hPqLen (length_of_mem_support_sampleBytes32 hC)
      cases hEnc : P.kemEncaps bu.pqspkB coins with
      | none => simp [hEnc] at hSome
      | some _ =>
          simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            pure_bind, mem_support_pure_iff] at hPlug
          cases hPlug
  | some bPair =>
      have hMemCnt : st.sendCnt ∈ bPair.2.revSlots.map (·.sIdx) := by
        rw [hSlots bPair (List.mem_of_find?_eq_some hFB), List.mem_reverse, List.mem_range]; exact hLt
      rcases List.mem_map.mp hMemCnt with ⟨sl0, hSl0, hSl0Eq⟩
      simp only [hFB] at hPlug
      cases hFSl : bPair.2.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
      | none =>
          exact absurd (beq_iff_eq.mpr hSl0Eq) (by simpa using List.find?_eq_none.mp hFSl sl0 hSl0)
      | some slot =>
          have hSlotMem : slot ∈ bPair.2.revSlots.reverse :=
            List.mem_reverse.mpr (List.mem_of_find?_eq_some hFSl)
          simp only [hFSl] at hPlug
          cases hFirst : activeFirstSlot bPair.2.revSlots slot.ct with
          | none =>
              unfold activeFirstSlot at hFirst
              exact absurd (beq_self_eq_true slot.ct)
                (by simpa using List.find?_eq_none.mp hFirst slot hSlotMem)
          | some _ =>
              simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
                pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hPlug
              rcases hPlug with ⟨_, _, hPlug⟩; cases hPlug

private theorem richInitPlug_support_some {S : Setup} {P : Primitives} {sid : SessionId S}
    {st : ActiveCoreState S} {bu : PreKeyBundleInput}
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {m m1 : Hop4Meta S}
    {kemCt : Bytes} {drKeyReal : DRKey} {prfCache' : List ActivePrfEntry}
    (hNd0 : (st.prfCache.map fun e => (e.1, e.2.1)).Nodup)
    (hPlug : (some (kemCt, drKeyReal, prfCache'), m1) ∈
      support ((richInitPlug P (some sid) st bu dh1 dh2 dh3 dh4?).run m)) :
    ∃ tag? : Option ActiveTag,
      m1 = { m with
        initMeta := (sid, dh2, tag?) :: m.initMeta,
        badDh2 := m.badDh2 || m.initMeta.any fun x => x.2.1 == dh2 } ∧
      (∀ b s d v, activeFindPrfCache st.prfCache b s d = some v →
        activeFindPrfCache prfCache' b s d = some v) ∧
      (prfCache'.map fun e => (e.1, e.2.1)).Nodup ∧
      ((∃ p ∈ st.spkBundles, bu.pqspkB = p.2.pqPk) → tag?.isSome = true) ∧
      (∀ t, tag? = some t →
        t.2 = (dh1, dh2, dh3, dh4?) ∧
        (∃ kj b slMin, (kj, b) ∈ st.spkBundles ∧ b.bIdx = t.1.1 ∧
          bu.pqspkB = b.pqPk ∧
          activeFirstSlot b.revSlots kemCt = some slMin ∧ slMin.sIdx = t.1.2) ∧
        activeFindPrfCache prfCache' t.1.1 t.1.2 t.2 = some drKeyReal) := by
  unfold richInitPlug at hPlug
  cases hFB : st.spkBundles.find? fun x => bu.pqspkB == x.2.pqPk with
  | none =>
      simp only [hFB, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        mem_support_bind_iff] at hPlug
      rcases hPlug with ⟨coins, _, hPlug⟩
      cases hEnc : P.kemEncaps bu.pqspkB coins with
      | none => simp only [hEnc, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
      | some _ =>
          simp only [hEnc, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            pure_bind, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hPlug
          rcases hPlug with ⟨⟨_, _, hCache⟩, rfl⟩
          subst hCache
          refine ⟨none, rfl, fun _ _ _ _ h => h, hNd0, ?_, fun _ h => by cases h⟩
          rintro ⟨x, hx, hEq⟩
          exact absurd (beq_iff_eq.mpr hEq) (by simpa using List.find?_eq_none.mp hFB x hx)
  | some bPair =>
      rcases bPair with ⟨kj, bE⟩
      have hbMem := List.mem_of_find?_eq_some hFB
      have hbEq : bu.pqspkB = bE.pqPk := beq_iff_eq.mp (by simpa using List.find?_some hFB)
      simp only [hFB] at hPlug
      cases hFSl : bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
      | none => simp only [hFSl, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
      | some slot =>
          simp only [hFSl] at hPlug
          cases hFirst : activeFirstSlot bE.revSlots slot.ct with
          | none => simp only [hFirst, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
          | some slotMin =>
              simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
                pure_bind, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq,
                Option.some.injEq] at hPlug
              rcases hPlug with ⟨⟨⟨dk, cache'⟩, m0⟩, hRich, ⟨hCt, hDk, hC⟩, rfl⟩
              obtain ⟨rfl, hFind', hPresCache, hNdCache, _⟩ := richEvalSlot_support hRich
              subst hCt; subst hDk; subst hC
              refine ⟨some ((bE.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?)),
                rfl, hPresCache, hNdCache hNd0, fun _ => rfl, ?_⟩
              intro t ht; injection ht with ht; subst ht
              exact ⟨rfl, ⟨kj, bE, slotMin, hbMem, rfl, hbEq, hFirst, rfl⟩, hFind'⟩

private theorem richAccPlug_support_none {S : Setup} {P : Primitives} {sid? : Option (SessionId S)}
    {st : ActiveCoreState S} {bEntry : ActiveSpk} {hdr : HandshakeHdr}
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {m m1 : Hop4Meta S}
    {prfCache' : List ActivePrfEntry}
    (hPlug : ((none, prfCache'), m1) ∈
      support ((richAccPlug P sid? st bEntry hdr dh1 dh2 dh3 dh4?).run m)) :
    prfCache' = st.prfCache ∧ m1 = m := by
  unfold richAccPlug at hPlug
  cases hFirst : activeFirstSlot bEntry.revSlots hdr.kemCt with
  | none =>
      simp only [hFirst] at hPlug
      cases hDec : P.kemDecaps bEntry.pqSk hdr.kemCt <;>
        (simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
          pure_bind, mem_support_pure_iff] at hPlug; cases hPlug <;> exact ⟨rfl, rfl⟩)
  | some _ =>
      simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hPlug
      rcases hPlug with ⟨_, _, hPlug⟩; cases hPlug

private theorem richAccPlug_support_some {S : Setup} {P : Primitives} {sid : SessionId S}
    {st : ActiveCoreState S} {bEntry : ActiveSpk} {hdr : HandshakeHdr}
    {dh1 dh2 dh3 : Bytes} {dh4? : Option Bytes} {m m1 : Hop4Meta S}
    {dk : DRKey} {prfCache' : List ActivePrfEntry}
    (hNd0 : (st.prfCache.map fun e => (e.1, e.2.1)).Nodup)
    (hPlug : ((some dk, prfCache'), m1) ∈
      support ((richAccPlug P (some sid) st bEntry hdr dh1 dh2 dh3 dh4?).run m)) :
    ∃ tag? : Option ActiveTag,
      m1 = { m with respMeta := (sid, tag?) :: m.respMeta } ∧
      (∀ b s d v, activeFindPrfCache st.prfCache b s d = some v →
        activeFindPrfCache prfCache' b s d = some v) ∧
      (prfCache'.map fun e => (e.1, e.2.1)).Nodup ∧
      (match activeFirstSlot bEntry.revSlots hdr.kemCt with
       | none => tag? = none
       | some slMin =>
           tag? = some ((bEntry.bIdx, slMin.sIdx), (dh1, dh2, dh3, dh4?)) ∧
           activeFindPrfCache prfCache' bEntry.bIdx slMin.sIdx (dh1, dh2, dh3, dh4?) = some dk) := by
  unfold richAccPlug at hPlug
  cases hFirst : activeFirstSlot bEntry.revSlots hdr.kemCt with
  | none =>
      simp only [hFirst] at hPlug
      cases hDec : P.kemDecaps bEntry.pqSk hdr.kemCt with
      | none => simp only [hDec, StateT.run_pure, mem_support_pure_iff] at hPlug; cases hPlug
      | some _ =>
          simp only [hDec, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
            pure_bind, mem_support_pure_iff, Prod.mk.injEq, Option.some.injEq] at hPlug
          rcases hPlug with ⟨⟨_, hC⟩, rfl⟩; subst hC
          exact ⟨none, rfl, fun _ _ _ _ h => h, hNd0, rfl⟩
  | some slotMin =>
      simp only [hFirst, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        pure_bind, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq,
        Option.some.injEq] at hPlug
      rcases hPlug with ⟨⟨⟨dk0, cache'⟩, m0⟩, hRich, ⟨hDk, hC⟩, rfl⟩
      obtain ⟨rfl, hFind', hPresCache, hNdCache, _⟩ := richEvalSlot_support hRich
      subst hDk; subst hC
      exact ⟨some ((bEntry.bIdx, slotMin.sIdx), (dh1, dh2, dh3, dh4?)),
        rfl, hPresCache, hNdCache hNd0, ⟨rfl, hFind'⟩⟩

/-! ## §2. Structural Invariant `RichInv` and Unified Step Preservation -/

/-- Per-initiator-session provenance witness used inside `RichInv`. -/
abbrev InitSessWf {S : Setup} (P : Primitives)
    (prins : List (Nat × ActivePrin)) (spks : List ((Nat × Nat) × ActiveSpk))
    (prfCache : List ActivePrfEntry) (initMeta : List (SessionId S × Bytes × Option ActiveTag))
    (s : ActiveInitSess S) : Prop :=
  ∃ (ikASk ikB spkB : Bytes) (opkB? : Option Bytes) (tag? : Option ActiveTag),
    let dh1 := P.x25519 ikASk spkB
    let dh2 := P.x25519 s.ekASk ikB
    let dh3 := P.x25519 s.ekASk spkB
    let dh4? := opkB?.map (P.x25519 s.ekASk)
    (s.sid, dh2, tag?) ∈ initMeta ∧
    s.ekASk.length = 32 ∧ s.pKeys.ekAPk = P.x25519Base s.ekASk ∧
    ikASk.length = 32 ∧ s.pKeys.ikAP8 = P.pow8 (P.x25519Base ikASk) ∧
    ikB.length = 32 ∧ s.pKeys.peerIkP8 = P.pow8 ikB ∧
    (∃ skB, skB.length = 32 ∧ s.pKeys.peerIkP8 = P.pow8 (P.x25519Base skB)) ∧
    spkB.length = 32 ∧ s.pKeys.peerSpkP8 = P.pow8 spkB ∧
    s.pKeys.peerOpkP8? = opkB?.map P.pow8 ∧
    (∀ opk, opkB? = some opk → opk.length = 32) ∧
    (s.pqspkHon = true →
      ∃ (k j : Nat) (e : ActivePrin) (b : ActiveSpk),
        (k, e) ∈ prins ∧ s.pKeys.peerIkP8 = e.ikAPkP8 ∧
        ((k, j), b) ∈ spks ∧ s.pKeys.peerPqspk = b.pqPk ∧
        tag?.isSome = true) ∧
    (∀ t, tag? = some t →
      t.2 = (dh1, dh2, dh3, dh4?) ∧
      (∃ kj b slMin, (kj, b) ∈ spks ∧ b.bIdx = t.1.1 ∧
        s.pKeys.peerPqspk = b.pqPk ∧
        activeFirstSlot b.revSlots s.pKeys.kemCt = some slMin ∧ slMin.sIdx = t.1.2) ∧
      activeFindPrfCache prfCache t.1.1 t.1.2 t.2 = some s.drKeyReal)

/-- Per-responder-session provenance witness used inside `RichInv`. -/
abbrev RespSessWf {S : Setup} (P : Primitives)
    (prins : List (Nat × ActivePrin)) (spks : List ((Nat × Nat) × ActiveSpk))
    (prfCache : List ActivePrfEntry) (respMeta : List (SessionId S × Option ActiveTag))
    (triple : Nat × UInt32 × UInt32 × Bytes) (r : ActiveRespSess S) : Prop :=
  ∃ (k j : Nat) (e : ActivePrin) (b : ActiveSpk) (ikAPk : Bytes) (opkSk? : Option Bytes)
    (tag? : Option ActiveTag),
    let dh1 := P.x25519 b.spkSk ikAPk
    let dh2 := P.x25519 e.secIKA0 r.pKeys.ekAPk
    let dh3 := P.x25519 b.spkSk r.pKeys.ekAPk
    let dh4? := opkSk?.map fun sk => P.x25519 sk r.pKeys.ekAPk
    (r.sid, tag?) ∈ respMeta ∧
    triple = (k, UInt32.ofNat j, UInt32.ofNat j, r.pKeys.ekAPk) ∧
    (k, e) ∈ prins ∧ r.pKeys.peerIkP8 = e.ikAPkP8 ∧
    ((k, j), b) ∈ spks ∧ r.pKeys.peerSpkP8 = b.spkPkP8 ∧ r.pKeys.peerPqspk = b.pqPk ∧
    r.pKeys.ekAPk.length = 32 ∧ P.isCanonical r.pKeys.ekAPk = true ∧
    ikAPk.length = 32 ∧ r.pKeys.ikAP8 = P.pow8 ikAPk ∧
    r.pKeys.peerOpkP8? = opkSk?.map (fun sk => P.pow8 (P.x25519Base sk)) ∧
    (∀ sk, opkSk? = some sk → sk.length = 32) ∧
    (match activeFirstSlot b.revSlots r.pKeys.kemCt with
     | none => tag? = none
     | some slMin =>
         tag? = some ((b.bIdx, slMin.sIdx), (dh1, dh2, dh3, dh4?)) ∧
         activeFindPrfCache prfCache b.bIdx slMin.sIdx (dh1, dh2, dh3, dh4?) = some r.drKeyReal)

/-- Full structural & algebraic provenance invariant for `activePrfRichStep`. -/
structure RichInv {S : Setup} (P : Primitives) (M_send : Nat)
    (st : ActiveCoreState S) (m : Hop4Meta S) : Prop where
  prinsNodup : (st.principals.map Prod.fst).Nodup
  prinsWf : ∀ p ∈ st.principals,
    p.2.secIKA0.length = 32 ∧ p.2.ikAPk = P.x25519Base p.2.secIKA0 ∧
    p.2.ikAPkP8 = P.pow8 p.2.ikAPk
  advWf : ∀ p8 ∈ st.advKeysP8, ∃ sk, sk.length = 32 ∧ p8 = P.pow8 (P.x25519Base sk)
  spksNodup : (st.spkBundles.map Prod.fst).Nodup
  spksKeyLt : ∀ p ∈ st.spkBundles, p.1.1 < S.N_id ∧ p.1.2 < S.N_recv
  spkCntEq : st.spkCnt = st.spkBundles.length
  spksWf : ∀ p ∈ st.spkBundles,
    p.2.bIdx < st.spkCnt ∧
    p.2.spkSk.length = 32 ∧ p.2.spkPk = P.x25519Base p.2.spkSk ∧
    p.2.spkPkP8 = P.pow8 p.2.spkPk ∧
    p.2.revSlots.map (·.sIdx) = (List.range M_send).reverse ∧
    (∃ e, (p.1.1, e) ∈ st.principals)
  spksBIdxNodup : (st.spkBundles.map fun p => p.2.bIdx).Nodup
  spksPqPkNodup : m.badPk = false → (st.spkBundles.map fun p => p.2.pqPk).Nodup
  opksNodup : (st.opkEntries.map Prod.fst).Nodup
  opksWf : ∀ p ∈ st.opkEntries,
    p.2.opkSk.length = 32 ∧ p.2.opkPk = P.x25519Base p.2.opkSk ∧
    p.2.opkPkP8 = P.pow8 p.2.opkPk
  prfCacheNodup : (st.prfCache.map fun e => (e.1, e.2.1)).Nodup
  initSidNodup : (st.sessions.map (·.sid)).Nodup
  initMetaMapSid : m.initMeta.map Prod.fst = st.sessions.map (·.sid)
  sendCntEq : st.sendCnt = m.initMeta.length
  initDh2Nodup : m.badDh2 = false → (m.initMeta.map fun p => p.2.1).Nodup
  initWf : ∀ s ∈ st.sessions, InitSessWf P st.principals st.spkBundles st.prfCache m.initMeta s
  respSidNodup : (st.respSessions.map (·.sid)).Nodup
  respMetaMapSid : m.respMeta.map Prod.fst = st.respSessions.map (·.sid)
  respUsed : ∀ r ∈ st.respSessions,
    (∀ k j o, r.sid = .recvOPK k j o → (k.val, j.val, o.val) ∈ st.usedRecvOPK) ∧
    (∀ k j l, r.sid = .recvNoOPK k j l → (k.val, j.val, l.val) ∈ st.usedRecvNoOPK)
  seenTriplesNodup : st.seenTriples.Nodup
  seenTriplesLen : st.seenTriples.length = st.respSessions.length
  respWf : ∀ i (hi : i < st.respSessions.length),
    RespSessWf P st.principals st.spkBundles st.prfCache m.respMeta
      (st.seenTriples[i]'(by omega)) st.respSessions[i]

theorem richInv_empty {S : Setup} (P : Primitives) (M_send : Nat) (secb : Bool) :
    RichInv P M_send (ActiveCoreState.empty S secb) (Hop4Meta.empty S) :=
  { prinsNodup := List.nodup_nil,
    prinsWf := fun _ h => absurd h List.not_mem_nil,
    advWf := fun _ h => absurd h List.not_mem_nil,
    spksNodup := List.nodup_nil,
    spksKeyLt := fun _ h => absurd h List.not_mem_nil,
    spkCntEq := rfl,
    spksWf := fun _ h => absurd h List.not_mem_nil,
    spksBIdxNodup := List.nodup_nil,
    spksPqPkNodup := fun _ => List.nodup_nil,
    opksNodup := List.nodup_nil,
    opksWf := fun _ h => absurd h List.not_mem_nil,
    prfCacheNodup := List.nodup_nil,
    initSidNodup := List.nodup_nil,
    initMetaMapSid := rfl,
    sendCntEq := rfl,
    initDh2Nodup := fun _ => List.nodup_nil,
    initWf := fun _ h => absurd h List.not_mem_nil,
    respSidNodup := List.nodup_nil,
    respMetaMapSid := rfl,
    respUsed := fun _ h => absurd h List.not_mem_nil,
    seenTriplesNodup := List.nodup_nil,
    seenTriplesLen := rfl,
    respWf := fun _ hi => absurd hi (Nat.not_lt_zero _) }

theorem RichInv.initMetaNodup {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m) :
    (m.initMeta.map Prod.fst).Nodup :=
  hInv.initMetaMapSid ▸ hInv.initSidNodup

theorem RichInv.respMetaNodup {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m) :
    (m.respMeta.map Prod.fst).Nodup :=
  hInv.respMetaMapSid ▸ hInv.respSidNodup

theorem RichInv.findInitTag_eq {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {sid : SessionId S} {dh2 : Bytes} {tag? : Option ActiveTag}
    (hMem : (sid, dh2, tag?) ∈ m.initMeta) :
    m.findInitTag sid = tag? := by
  unfold Hop4Meta.findInitTag
  simp [find?_eq_some_of_mem_map_nodup hInv.initMetaNodup hMem]

theorem RichInv.findRespTag_eq {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {sid : SessionId S} {tag? : Option ActiveTag}
    (hMem : (sid, tag?) ∈ m.respMeta) :
    m.findRespTag sid = tag? := by
  unfold Hop4Meta.findRespTag
  simp [find?_eq_some_of_mem_map_nodup hInv.respMetaNodup hMem]

private theorem RichInv.spkCnt_le_tot {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m) :
    st.spkCnt ≤ S.N_spk_tot := by
  have hSub : (st.spkBundles.map Prod.fst).toFinset ⊆
      Finset.range S.N_id ×ˢ Finset.range S.N_recv := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact hInv.spksKeyLt y hy
  have hCard := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup hInv.spksNodup, List.length_map,
    Finset.card_product, Finset.card_range, Finset.card_range] at hCard
  rw [hInv.spkCntEq]; exact hCard

private theorem RichInv.spkCnt_lt_tot_of_fresh {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {u : Fin S.N_id} {j : Fin S.N_recv}
    (hNm : (u.val, j.val) ∉ st.spkBundles.map Prod.fst) :
    st.spkCnt < S.N_spk_tot := by
  have hNd : ((u.val, j.val) :: st.spkBundles.map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨hNm, hInv.spksNodup⟩
  have hSub : ((u.val, j.val) :: st.spkBundles.map Prod.fst).toFinset ⊆
      Finset.range S.N_id ×ˢ Finset.range S.N_recv := by
    intro x hx
    rw [List.mem_toFinset, List.mem_cons] at hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    rcases hx with rfl | hM
    · exact ⟨u.isLt, j.isLt⟩
    · rcases List.mem_map.mp hM with ⟨y, hy, rfl⟩; exact hInv.spksKeyLt y hy
  have hCard := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup hNd, List.length_cons, List.length_map,
    Finset.card_product, Finset.card_range, Finset.card_range] at hCard
  have hTot : S.N_spk_tot = S.N_id * S.N_recv := rfl
  have := hInv.spkCntEq; omega

private theorem richInv_koskSk {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {ikB spkB : Bytes} {opkB? : Option Bytes}
    (hKosk : activeKoskBundleOk st.principals st.spkBundles st.opkEntries st.advKeysP8
      (P.pow8 ikB) spkB opkB? = true) :
    ∃ skB, skB.length = 32 ∧ P.pow8 ikB = P.pow8 (P.x25519Base skB) := by
  unfold activeKoskBundleOk at hKosk
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hKosk
  rcases hKosk.1.1 with hHon | hAdv
  · cases hF : activeFindHonestPrin st.principals (P.pow8 ikB) with
    | none => simp [hF] at hHon
    | some p =>
        unfold activeFindHonestPrin at hF
        have hEq : P.pow8 ikB = p.2.ikAPkP8 := by simpa using List.find?_some hF
        obtain ⟨hLen, hBase, hP8⟩ := hInv.prinsWf p (List.mem_of_find?_eq_some hF)
        exact ⟨p.2.secIKA0, hLen, hEq.trans (hP8.trans (congrArg P.pow8 hBase))⟩
  · simp only [ActiveEval.activeIsAdvReg, List.any_eq_true, beq_iff_eq] at hAdv
    rcases hAdv with ⟨p8, hMem, hEq⟩
    obtain ⟨sk, hLen, hP8⟩ := hInv.advWf p8 hMem
    exact ⟨sk, hLen, hEq.trans hP8⟩

/-- Per-step monotonicity and counter bounds proved alongside `RichInv` preservation. -/
private structure RichStepDelta {S : Setup} (q : KeyIndQuery S)
    (st : ActiveCoreState S) (m : Hop4Meta S)
    (st' : ActiveCoreState S) (m' : Hop4Meta S) : Prop where
  badPkMono : m.badPk = true → m'.badPk = true
  badDh2Mono : m.badDh2 = true → m'.badDh2 = true
  spkCntLe : st'.spkCnt ≤ st.spkCnt + if isKeyIndOnlineQuery (.inr q) then 1 else 0
  spkCntSame : (∀ u j, q ≠ .genSPK u j) → st'.spkCnt = st.spkCnt ∧ m'.badPk = m.badPk
  sendCntSame : ¬ isKeyIndSendQuery (.inr q) →
    st'.sendCnt = st.sendCnt ∧ m'.badDh2 = m.badDh2
  initMono : ∀ s ∈ st.sessions, ∃ s' ∈ st'.sessions,
    s'.sid = s.sid ∧ s'.fresh = s.fresh ∧ s'.pqspkHon = s.pqspkHon ∧ s'.pKeys = s.pKeys ∧
    (s.tested = true → s'.tested = true) ∧ (s.revealed = true → s'.revealed = true) ∧
    m'.findInitTag s'.sid = m.findInitTag s.sid
  respMono : ∀ r ∈ st.respSessions, ∃ r' ∈ st'.respSessions,
    r'.sid = r.sid ∧ r'.senderHon = r.senderHon ∧ r'.pKeys = r.pKeys ∧
    (r.tested = true → r'.tested = true) ∧ (r.revealed = true → r'.revealed = true) ∧
    m'.findRespTag r'.sid = m.findRespTag r.sid

private theorem RichStepDelta.ofSameSess {S : Setup} {q : KeyIndQuery S}
    {st st' : ActiveCoreState S} {m m' : Hop4Meta S}
    (hPk : m.badPk = true → m'.badPk = true) (hDh2 : m.badDh2 = true → m'.badDh2 = true)
    (hSpkLe : st'.spkCnt ≤ st.spkCnt + if isKeyIndOnlineQuery (.inr q) then 1 else 0)
    (hSpkSame : (∀ u j, q ≠ .genSPK u j) → st'.spkCnt = st.spkCnt ∧ m'.badPk = m.badPk)
    (hSendSame : ¬ isKeyIndSendQuery (.inr q) →
      st'.sendCnt = st.sendCnt ∧ m'.badDh2 = m.badDh2)
    (hS : st'.sessions = st.sessions) (hR : st'.respSessions = st.respSessions)
    (hIM : m'.initMeta = m.initMeta) (hRM : m'.respMeta = m.respMeta) :
    RichStepDelta q st m st' m' :=
  { badPkMono := hPk, badDh2Mono := hDh2, spkCntLe := hSpkLe,
    spkCntSame := hSpkSame, sendCntSame := hSendSame,
    initMono := fun s hs => ⟨s, hS ▸ hs, rfl, rfl, rfl, rfl, id, id, by simp [Hop4Meta.findInitTag, hIM]⟩,
    respMono := fun r hr => ⟨r, hR ▸ hr, rfl, rfl, rfl, id, id, by simp [Hop4Meta.findRespTag, hRM]⟩ }

private theorem RichStepDelta.refl {S : Setup} {q : KeyIndQuery S}
    {st : ActiveCoreState S} {m : Hop4Meta S} : RichStepDelta q st m st m :=
  RichStepDelta.ofSameSess id id (by omega) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
    rfl rfl rfl rfl

private theorem mem_support_ite_pure_refl {S : Setup} {P : Primitives} {M_send : Nat}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) {c : Prop} [Decidable c]
    {b : StateT (Hop4Meta S) ProbComp (KeyIndResponse × ActiveCoreState S)}
    {r0 : KeyIndResponse} {p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S}
    (hp : p ∈ support ((if c then pure (r0, st) else b).run m))
    (hb : ¬ c → p ∈ support (b.run m) → RichInv P M_send p.1.2 p.2 ∧ RichStepDelta q st m p.1.2 p.2) :
    RichInv P M_send p.1.2 p.2 ∧ RichStepDelta q st m p.1.2 p.2 := by
  rw [stateT_run_ite] at hp
  rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hnc, hp⟩
  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
  · exact hb hnc hp

private theorem richStep_preserves_init {S : Setup} {P : Primitives} {M_send : Nat}
    {q : KeyIndQuery S}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {isOpk : Bool} {sid : SessionId S} {u : Fin S.N_id} {bu : PreKeyBundleInput}
    (hIsSend : isKeyIndSendQuery (.inr q))
    {p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S}
    (hp : p ∈ support ((activeInitiateCore P isOpk sid u bu (richInitPlug P (some sid)) st).run m)) :
    RichInv P M_send p.1.2 p.2 ∧ RichStepDelta q st m p.1.2 p.2 := by
  unfold activeInitiateCore at hp
  refine mem_support_ite_pure_refl hInv hp fun hPre hp => ?_
  have hPreT : (bu.ikB.length = 32 ∧ bu.spkB.length = 32 ∧ bu.pqspkB.length = kyberPkLen) ∧
      (∀ pr, bu.opkB? = some pr → pr.2.length = 32) ∧ (¬ st.sessions.any fun s => s.sid == sid) := by
    have hPre' := eq_true_of_not_not_eq_true hPre
    simp only [Bool.and_eq_true, beq_iff_eq] at hPre'
    refine ⟨⟨hPre'.1.2.1.1.1, hPre'.1.2.1.1.2, hPre'.1.2.1.2⟩, fun pr hpr => ?_, by simpa using hPre'.2⟩
    have hO := hPre'.1.2.2; rw [hpr] at hO; simpa using hO
  cases hFU : st.principals.find? fun x => x.1 == u.val with
  | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
  | some uPair =>
      rcases uPair with ⟨uIdx, uEntry⟩
      have huWf := hInv.prinsWf (uIdx, uEntry) (List.mem_of_find?_eq_some hFU)
      simp only [hFU] at hp
      refine mem_support_ite_pure_refl hInv hp fun hKoskNeg hp => ?_
      have hSkB := richInv_koskSk hInv (eq_true_of_not_not_eq_true hKoskNeg)
      refine mem_support_ite_pure_refl hInv hp fun _ hp => ?_
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hp
      rcases hp with ⟨ekASk, hEk, ⟨res, m1⟩, hPlug, hp⟩
      have hEkLen : ekASk.length = 32 := length_of_mem_support_sampleBytes32 hEk
      cases res with
      | none =>
          have hm1Eq := richInitPlug_support_none hPlug
          simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp, hm1Eq]; exact ⟨hInv, .refl⟩
      | some triple =>
          rcases triple with ⟨kemCt, drKeyReal, prfCache'⟩
          let dh1 := P.x25519 uEntry.secIKA0 bu.spkB
          let dh2 := P.x25519 ekASk bu.ikB
          let dh3 := P.x25519 ekASk bu.spkB
          let dh4? := bu.opkB?.map fun (_, opk) => P.x25519 ekASk opk
          obtain ⟨tag?, hm1Eq, hPresCache, hNdCache, hTagHon, hTagSpec⟩ :=
            richInitPlug_support_some hInv.prfCacheNodup hPlug
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at hp
          rcases hp with ⟨drKeyRand, _, hp⟩
          have hSidNm : sid ∉ st.sessions.map (·.sid) := fun hM => by
            rcases List.mem_map.mp hM with ⟨s, hs, hEq⟩
            exact hPreT.2.2 (List.any_eq_true.mpr ⟨s, hs, beq_iff_eq.mpr hEq⟩)
          let prov := activeCheckBundleProv st.principals st.spkBundles st.opkEntries
            (P.pow8 bu.ikB) (P.pow8 bu.spkB) (bu.opkB?.map fun (_, opk) => P.pow8 opk) bu.pqspkB
          let sess : ActiveInitSess S :=
            { sid := sid, fresh := activeIsHonestUncorrupted st.principals (P.pow8 bu.ikB),
              spkHon := prov.1, opkHon := prov.2.1, pqspkHon := prov.2.2, tested := false, revealed := false,
              pKeys :=
                { ikAP8 := uEntry.ikAPkP8, peerIkP8 := P.pow8 bu.ikB, peerSpkP8 := P.pow8 bu.spkB,
                  peerOpkP8? := bu.opkB?.map fun (_, opk) => P.pow8 opk, ekAPk := P.x25519Base ekASk,
                  peerPqspk := bu.pqspkB, kemCt := kemCt },
              ekASk := ekASk, drKeyReal := drKeyReal, drKeyRand := drKeyRand }
          have hFinalSt : p.1.2 = { st with
              sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1, prfCache := prfCache' } ∧ p.2 = m1 := by
            cases hHon : activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
              (simp only [hHon, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨rfl, rfl⟩)
          rw [hFinalSt.1, hFinalSt.2, hm1Eq]
          have hInv' : RichInv P M_send { st with
              sessions := sess :: st.sessions, sendCnt := st.sendCnt + 1, prfCache := prfCache' }
              { m with
                initMeta := (sid, dh2, tag?) :: m.initMeta,
                badDh2 := m.badDh2 || m.initMeta.any fun x => x.2.1 == dh2 } :=
            { hInv with
              prfCacheNodup := hNdCache,
              initSidNodup := List.nodup_cons.mpr ⟨hSidNm, hInv.initSidNodup⟩,
              initMetaMapSid := by simp [hInv.initMetaMapSid, sess],
              sendCntEq := by simp [hInv.sendCntEq],
              initDh2Nodup := fun hNoD => by
                simp only [Bool.or_eq_false_iff] at hNoD
                rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hM => ?_, hInv.initDh2Nodup hNoD.1⟩
                rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
                have hA : (m.initMeta.any fun y => y.2.1 == dh2) = true :=
                  List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
                exact absurd hA (by simp [hNoD.2]),
              initWf := fun s hs => by
                rcases List.mem_cons.mp hs with rfl | hsOld
                · refine ⟨uEntry.secIKA0, bu.ikB, bu.spkB, bu.opkB?.map Prod.snd, tag?,
                    List.mem_cons_self, hEkLen, rfl, huWf.1, huWf.2.2.trans (congrArg P.pow8 huWf.2.1),
                    hPreT.1.1, rfl, hSkB, hPreT.1.2.1, rfl, by dsimp only [sess]; cases bu.opkB? <;> rfl, ?_, ?_, ?_⟩
                  · intro opk hO
                    cases hB : bu.opkB? with
                    | none => simp [hB] at hO
                    | some pr => simp [hB] at hO; subst hO; exact hPreT.2.1 pr hB
                  · intro hPq
                    dsimp only [sess, prov] at hPq; unfold activeCheckBundleProv at hPq
                    cases hFP : activeFindHonestPrin st.principals (P.pow8 bu.ikB) with
                    | none => simp [hFP] at hPq
                    | some kp =>
                        rcases kp with ⟨kB, eB⟩
                        simp only [hFP, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPq
                        rcases hPq with ⟨⟨⟨u', j'⟩, b'⟩, hb', huEq, hPqEq⟩
                        unfold activeFindHonestPrin at hFP
                        have hFPb : P.pow8 bu.ikB = eB.ikAPkP8 := by simpa using List.find?_some hFP
                        exact ⟨u', j', eB, b', by dsimp only at huEq; rw [huEq]; exact List.mem_of_find?_eq_some hFP,
                          hFPb, hb', hPqEq, hTagHon ⟨((u', j'), b'), hb', hPqEq⟩⟩
                  · intro t ht
                    have hS := hTagSpec t ht
                    have hDh4Eq : (bu.opkB?.map Prod.snd).map (P.x25519 ekASk) = dh4? := by
                      dsimp only [dh4?]; cases bu.opkB? <;> rfl
                    dsimp only [sess]; rw [hDh4Eq]; exact ⟨hS.1, hS.2.1, hS.2.2⟩
                · rcases hInv.initWf s hsOld with
                    ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
                  exact ⟨ikASk, ikB, spkB, opkB?, tag0?, List.mem_cons_of_mem _ hM0,
                    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                    fun t ht => let hs := h13 t ht; ⟨hs.1, hs.2.1, hPresCache _ _ _ _ hs.2.2⟩⟩,
              respWf := fun i hi => by
                rcases hInv.respWf i hi with
                  ⟨k, j, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                refine ⟨k, j, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
                cases hAF : activeFirstSlot b.revSlots st.respSessions[i].pKeys.kemCt with
                | none => simp only [hAF] at h12 ⊢; exact h12
                | some slMin => simp only [hAF] at h12 ⊢; exact ⟨h12.1, hPresCache _ _ _ _ h12.2⟩ }
          refine ⟨hInv', {
            badPkMono := id,
            badDh2Mono := fun h => by simp [h],
            spkCntLe := Nat.le_add_right _ _,
            spkCntSame := fun _ => ⟨rfl, rfl⟩,
            sendCntSame := fun h => absurd hIsSend h,
            initMono := fun s hs => by
              refine ⟨s, List.mem_cons_of_mem _ hs, rfl, rfl, rfl, rfl, id, id, ?_⟩
              rcases hInv.initWf s hs with ⟨_, _, _, _, tag0?, hM0, _⟩
              rw [hInv.findInitTag_eq hM0, hInv'.findInitTag_eq (List.mem_cons_of_mem _ hM0)],
            respMono := fun r hr => ⟨r, hr, rfl, rfl, rfl, id, id, rfl⟩ }⟩

private theorem richStep_preserves_acc {S : Setup} {P : Primitives} {M_send : Nat}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {isOpk : Bool} {sid : SessionId S} {kB : Fin S.N_id} {jB : Fin S.N_recv}
    {ol : Nat} {hdr : HandshakeHdr}
    (hSidOpk : ∀ k j o, sid = .recvOPK k j o → isOpk = true ∧ (k.val, j.val, o.val) = (kB.val, jB.val, ol))
    (hSidNoOpk : ∀ k j l, sid = .recvNoOPK k j l → isOpk = false ∧ (k.val, j.val, l.val) = (kB.val, jB.val, ol))
    (hUsedOrNm : sid ∉ st.respSessions.map (·.sid) ∨
      (if isOpk then st.usedRecvOPK.any fun t => t == (kB.val, jB.val, ol)
       else st.usedRecvNoOPK.any fun t => t == (kB.val, jB.val, ol)) = true)
    {p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S}
    (hp : p ∈ support ((activeAcceptCore P isOpk sid kB jB ol hdr (richAccPlug P (some sid)) st).run m)) :
    RichInv P M_send p.1.2 p.2 ∧ RichStepDelta q st m p.1.2 p.2 := by
  unfold activeAcceptCore at hp
  refine mem_support_ite_pure_refl hInv hp fun hHdrUsed hp => ?_
  have hHdrUsedT := eq_true_of_not_not_eq_true hHdrUsed
  have hHdrT : hdr.spkId = UInt32.ofNat jB.val ∧ hdr.pqspkId = UInt32.ofNat jB.val ∧
      hdr.ikAPk.length = 32 ∧ hdr.ekAPk.length = 32 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hHdrUsedT
    exact ⟨hHdrUsedT.1.1.1.1.1.1, hHdrUsedT.1.1.1.1.1.2, hHdrUsedT.1.1.1.2, hHdrUsedT.1.1.2⟩
  refine mem_support_ite_pure_refl hInv hp fun _ hp => ?_
  cases hFK : st.principals.find? fun x => x.1 == kB.val with
  | none => simp only [hFK, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
  | some kPair =>
      rcases kPair with ⟨kIdx, kEntry⟩
      have hkEq : kIdx = kB.val := beq_iff_eq.mp (by simpa using List.find?_some hFK)
      subst hkEq
      have hkMem := List.mem_of_find?_eq_some hFK
      simp only [hFK] at hp
      cases hFB : st.spkBundles.find? fun x => x.1 == (kB.val, jB.val) with
      | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
      | some bPair =>
          rcases bPair with ⟨bKey, bEntry⟩
          have hbKeyEq : bKey = (kB.val, jB.val) := beq_iff_eq.mp (by simpa using List.find?_some hFB)
          subst hbKeyEq
          have hbMem := List.mem_of_find?_eq_some hFB
          simp only [hFB] at hp
          split at hp
          · rename_i oEntry hO
            have hoWf : isOpk = true →
                oEntry.opkSk.length = 32 ∧ oEntry.opkPk = P.x25519Base oEntry.opkSk ∧
                oEntry.opkPkP8 = P.pow8 oEntry.opkPk := by
              intro hT; simp only [hT, ↓reduceIte] at hO
              cases hFO : st.opkEntries.find? fun p => p.1 == (kB.val, jB.val, ol) with
              | none => rw [hFO] at hO; cases hO
              | some op =>
                  rw [hFO] at hO; dsimp only at hO; split_ifs at hO
                  injection hO with hO; subst hO
                  exact hInv.opksWf op (List.mem_of_find?_eq_some hFO)
            refine mem_support_ite_pure_refl hInv hp fun hRepNeg hp => ?_
            have hTripleNm : (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) ∉ st.seenTriples := fun hM => by
              have hA : (st.seenTriples.any fun t =>
                  t.1 == kB.val && t.2.1 == hdr.pqspkId && t.2.2.1 == hdr.spkId &&
                  hdr.ekAPk == t.2.2.2) = true := List.any_eq_true.mpr ⟨_, hM, by simp⟩
              simp [hA] at hRepNeg
            refine mem_support_ite_pure_refl hInv hp fun hCanNeg hp => ?_
            have hCan : P.isCanonical hdr.ekAPk = true := eq_true_of_not_not_eq_true hCanNeg
            refine mem_support_ite_pure_refl hInv hp fun _ hp => ?_
            simp only [StateT.run_bind, mem_support_bind_iff] at hp
            rcases hp with ⟨⟨⟨dk?, prfCache'⟩, m1⟩, hPlug, hp⟩
            cases dk? with
            | none =>
                obtain ⟨hCache, hm1⟩ := richAccPlug_support_none hPlug
                simp only [StateT.run_pure, mem_support_pure_iff] at hp
                rw [hp, hCache, hm1]; exact ⟨hInv, .refl⟩
            | some dk =>
                let dh1 := P.x25519 bEntry.spkSk hdr.ikAPk
                let dh2 := P.x25519 kEntry.secIKA0 hdr.ekAPk
                let dh3 := P.x25519 bEntry.spkSk hdr.ekAPk
                let dh4? := if isOpk then some (P.x25519 oEntry.opkSk hdr.ekAPk) else none
                obtain ⟨tag?, hm1Eq, hPresCache, hNdCache, hTagSpec⟩ :=
                  richAccPlug_support_some hInv.prfCacheNodup hPlug
                simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
                  pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
                rcases hp with ⟨drKeyRand, _, hp⟩; rw [hp, hm1Eq]
                have hSidNm : sid ∉ st.respSessions.map (·.sid) := by
                  rcases hUsedOrNm with hNm | hUsed
                  · exact hNm
                  · exfalso
                    have hU := (Bool.and_eq_true _ _ |>.mp hHdrUsedT).2
                    cases isOpk <;>
                      (simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hU hUsed
                       rw [hUsed] at hU; cases hU)
                let opks' := if isOpk then
                    st.opkEntries.map fun (idx, o) =>
                      if idx == (kB.val, jB.val, ol) then (idx, { o with consumed := true }) else (idx, o)
                  else st.opkEntries
                have hOpksFst : opks'.map Prod.fst = st.opkEntries.map Prod.fst := by
                  cases isOpk with
                  | false => rfl
                  | true =>
                      simp only [opks', ↓reduceIte, List.map_map]
                      congr 1; funext ⟨idx, o⟩; dsimp only [Function.comp_apply]
                      cases idx == (kB.val, jB.val, ol) <;> rfl
                let sessR : ActiveRespSess S :=
                  { sid := sid,
                    senderHon := (activeFindHonestPrin st.principals (P.pow8 hdr.ikAPk)).isSome,
                    tested := false, revealed := false,
                    pKeys :=
                      { ikAP8 := P.pow8 hdr.ikAPk, peerIkP8 := kEntry.ikAPkP8,
                        peerSpkP8 := bEntry.spkPkP8,
                        peerOpkP8? := if isOpk then some oEntry.opkPkP8 else none,
                        ekAPk := hdr.ekAPk, peerPqspk := bEntry.pqPk, kemCt := hdr.kemCt },
                    drKeyReal := dk, drKeyRand := drKeyRand }
                let st' : ActiveCoreState S :=
                  { st with
                    opkEntries := opks',
                    respSessions := sessR :: st.respSessions,
                    usedRecvOPK := if isOpk then (kB.val, jB.val, ol) :: st.usedRecvOPK else st.usedRecvOPK,
                    usedRecvNoOPK := if isOpk then st.usedRecvNoOPK else (kB.val, jB.val, ol) :: st.usedRecvNoOPK,
                    seenTriples := (kB.val, hdr.pqspkId, hdr.spkId, hdr.ekAPk) :: st.seenTriples,
                    recvCnt := st.recvCnt + 1,
                    prfCache := prfCache' }
                have hInv' : RichInv P M_send st' { m with respMeta := (sid, tag?) :: m.respMeta } :=
                  { hInv with
                    opksNodup := hOpksFst ▸ hInv.opksNodup,
                    opksWf := fun x hx => by
                      cases isOpk with
                      | false => exact hInv.opksWf x hx
                      | true =>
                          simp only [st', opks', ↓reduceIte, List.mem_map] at hx
                          rcases hx with ⟨⟨idx, o⟩, hM, rfl⟩
                          split_ifs <;> exact hInv.opksWf (idx, o) hM,
                    prfCacheNodup := hNdCache,
                    initWf := fun s hs => by
                      rcases hInv.initWf s hs with
                        ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
                      exact ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
                        fun t ht => let hs := h13 t ht; ⟨hs.1, hs.2.1, hPresCache _ _ _ _ hs.2.2⟩⟩,
                    respSidNodup := List.nodup_cons.mpr ⟨hSidNm, hInv.respSidNodup⟩,
                    respMetaMapSid := by simp [st', sessR, hInv.respMetaMapSid],
                    respUsed := fun r hr => by
                      rcases List.mem_cons.mp hr with rfl | hrOld
                      · exact ⟨fun k j o hEq => by obtain ⟨hT, hE⟩ := hSidOpk k j o hEq; simp [st', hT, hE],
                          fun k j l hEq => by obtain ⟨hF, hE⟩ := hSidNoOpk k j l hEq; simp [st', hF, hE]⟩
                      · obtain ⟨h1, h2⟩ := hInv.respUsed r hrOld
                        refine ⟨fun k j o hEq => ?_, fun k j l hEq => ?_⟩
                        · cases isOpk
                          · exact h1 k j o hEq
                          · exact List.mem_cons_of_mem _ (h1 k j o hEq)
                        · cases isOpk
                          · exact List.mem_cons_of_mem _ (h2 k j l hEq)
                          · exact h2 k j l hEq,
                    seenTriplesNodup := List.nodup_cons.mpr ⟨hTripleNm, hInv.seenTriplesNodup⟩,
                    seenTriplesLen := by simp [st', hInv.seenTriplesLen],
                    respWf := fun i hi => by
                      cases i with
                      | zero =>
                          let opkSk? : Option Bytes := if isOpk then some oEntry.opkSk else none
                          refine ⟨kB.val, jB.val, kEntry, bEntry, hdr.ikAPk, opkSk?, tag?,
                            List.mem_cons_self, by simp [st', sessR, hHdrT.1, hHdrT.2.1],
                            hkMem, rfl, hbMem, rfl, rfl, hHdrT.2.2.2, hCan, hHdrT.2.2.1, rfl, ?_, ?_, ?_⟩
                          · cases isOpk with
                            | false => rfl
                            | true => obtain ⟨_, hBase, hP8⟩ := hoWf rfl; simp [st', sessR, opkSk?, hP8, hBase]
                          · intro sk hSk
                            cases isOpk with
                            | false => simp [opkSk?] at hSk
                            | true => simp [opkSk?] at hSk; subst hSk; exact (hoWf rfl).1
                          · have hD4 : opkSk?.map (fun sk => P.x25519 sk hdr.ekAPk) = dh4? := by
                              dsimp only [opkSk?, dh4?]; cases isOpk <;> rfl
                            simp only [st', sessR, List.getElem_cons_zero]; rw [hD4]; exact hTagSpec
                      | succ i' =>
                          have hi' : i' < st.respSessions.length := by simpa [st'] using hi
                          rcases hInv.respWf i' hi' with
                            ⟨k0, j0, e0, b0, ik0, opk0?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
                          refine ⟨k0, j0, e0, b0, ik0, opk0?, tag0?, List.mem_cons_of_mem _ hM0,
                            by simpa [st'] using hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
                          simp only [st', List.getElem_cons_succ]
                          cases hAF : activeFirstSlot b0.revSlots st.respSessions[i'].pKeys.kemCt with
                          | none => simp only [hAF] at h12 ⊢; exact h12
                          | some slMin => simp only [hAF] at h12 ⊢; exact ⟨h12.1, hPresCache _ _ _ _ h12.2⟩ }
                refine ⟨hInv', {
                  badPkMono := id,
                  badDh2Mono := id,
                  spkCntLe := Nat.le_add_right _ _,
                  spkCntSame := fun _ => ⟨rfl, rfl⟩,
                  sendCntSame := fun _ => ⟨rfl, rfl⟩,
                  initMono := fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id, rfl⟩,
                  respMono := fun r hr => by
                    refine ⟨r, List.mem_cons_of_mem _ hr, rfl, rfl, rfl, id, id, ?_⟩
                    rcases List.getElem_of_mem hr with ⟨idx, hIdx, rfl⟩
                    rcases hInv.respWf idx hIdx with ⟨_, _, _, _, _, _, tag0?, hM0, _⟩
                    rw [hInv.findRespTag_eq hM0, hInv'.findRespTag_eq (List.mem_cons_of_mem _ hM0)] }⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩

private theorem richInv_initWf_mono {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {prins' : List (Nat × ActivePrin)} {spks' : List ((Nat × Nat) × ActiveSpk)}
    (hPr : ∀ {k e}, (k, e) ∈ st.principals → ∃ e', (k, e') ∈ prins' ∧ e'.ikAPkP8 = e.ikAPkP8)
    (hSp : ∀ {kj b}, (kj, b) ∈ st.spkBundles → ∃ b', (kj, b') ∈ spks' ∧
      b'.bIdx = b.bIdx ∧ b'.pqPk = b.pqPk ∧ b'.revSlots = b.revSlots)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions) :
    InitSessWf P prins' spks' st.prfCache m.initMeta s := by
  rcases hInv.initWf s hs with
    ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨ikASk, ikB, spkB, opkB?, tag0?, hM0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun hPq => let ⟨k, j0, e, b, hP1, hP2, hP3, hP4, hP5⟩ := h12 hPq
      let ⟨e', he', hP8⟩ := hPr hP1
      let ⟨b', hb', _, hPq', _⟩ := hSp hP3
      ⟨k, j0, e', b', he', hP2.trans hP8.symm, hb', hP4.trans hPq'.symm, hP5⟩,
    fun t ht => let ⟨hT1, ⟨kj, b, slMin, hB1, hB2, hB3, hB4, hB5⟩, hT3⟩ := h13 t ht
      let ⟨b', hb', hBI', hPq', hRev'⟩ := hSp hB1
      ⟨hT1, ⟨kj, b', slMin, hb', hBI'.trans hB2, hB3.trans hPq'.symm, hRev'.symm ▸ hB4, hB5⟩, hT3⟩⟩

private theorem richInv_respWf_mono {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {prins' : List (Nat × ActivePrin)} {spks' : List ((Nat × Nat) × ActiveSpk)}
    (hPr : ∀ {k e}, (k, e) ∈ st.principals → ∃ e', (k, e') ∈ prins' ∧
      e'.secIKA0 = e.secIKA0 ∧ e'.ikAPkP8 = e.ikAPkP8)
    (hSp : ∀ {kj b}, (kj, b) ∈ st.spkBundles → ∃ b', (kj, b') ∈ spks' ∧
      b'.bIdx = b.bIdx ∧ b'.spkSk = b.spkSk ∧ b'.spkPkP8 = b.spkPkP8 ∧
      b'.pqPk = b.pqPk ∧ b'.revSlots = b.revSlots)
    {i : Nat} (hi : i < st.respSessions.length) :
    RespSessWf P prins' spks' st.prfCache m.respMeta
      (st.seenTriples[i]'(by rw [hInv.seenTriplesLen]; exact hi)) st.respSessions[i] := by
  rcases hInv.respWf i hi with
    ⟨k, j0, e, b, ikAPk, opkSk?, tag0?, hM0, hT0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  obtain ⟨e', he', hSec', hP8'⟩ := hPr h1
  obtain ⟨b', hb', hBI', hSk', hSpkP8', hPq', hRev'⟩ := hSp h3
  exact ⟨k, j0, e', b', ikAPk, opkSk?, tag0?, hM0, hT0, he', h2.trans hP8'.symm, hb',
    h4.trans hSpkP8'.symm, h5.trans hPq'.symm, h6, h7, h8, h9, h10, h11,
    by simpa only [hSec', hBI', hSk', hRev'] using h12⟩

private theorem richStep_preserves_genSpk {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) {roMode allowRevealDh : Bool}
    {u : Fin S.N_id} {j : Fin S.N_recv}
    {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    {p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S}
    (hp : p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh (.genSPK u j) st).run m)) :
    RichInv P M_send p.1.2 p.2 ∧ RichStepDelta (.genSPK u j) st m p.1.2 p.2 := by
  unfold activePrfRichStep activeDispatch richGenKem at hp
  simp only [stateT_run_ite] at hp
  rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨hDup, hp⟩
  · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
  cases hFU : st.principals.find? fun x => x.1 == u.val with
  | none => simp only [hFU, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
  | some uPair =>
      have huMem := List.mem_of_find?_eq_some hFU
      have huEq : uPair.1 = u.val := by simpa using List.find?_some hFU
      simp only [hFU, StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
        StateT.run_pure, bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨spkSk, hSpkSk, _, _, ⟨pqPk, pqSk⟩, hPkSk, slots, hSl, _, _, hp⟩
      have hPkLen : pqPk.length = kyberPkLen := by
        simp only [sampleKemKeyGen, mem_support_bind_iff, mem_support_pure_iff] at hPkSk
        rcases hPkSk with ⟨seed, _, hEq⟩
        have h1 := congrArg Prod.fst hEq; dsimp only at h1; rw [h1]; exact (hP.kemKeyGen_valid seed).1
      have hOrd := genNormalSlotsLean_order hP hPkLen hSl
      have hNm : (u.val, j.val) ∉ st.spkBundles.map Prod.fst := fun hM => by
        rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
        exact hDup (List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩)
      have hBIdxNm : st.spkCnt ∉ st.spkBundles.map fun x => x.2.bIdx := fun hM => by
        rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩; have hLt := (hInv.spksWf x hx).1; omega
      rw [hp]
      refine ⟨{ hInv with
        spksNodup := List.nodup_cons.mpr ⟨hNm, hInv.spksNodup⟩,
        spksKeyLt := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hM
          · exact ⟨u.isLt, j.isLt⟩
          · exact hInv.spksKeyLt x hM,
        spkCntEq := by simp [hInv.spkCntEq],
        spksWf := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hM
          · exact ⟨Nat.lt_succ_self _, length_of_mem_support_sampleBytes32 hSpkSk, rfl, rfl, hOrd,
              uPair.2, huEq ▸ huMem⟩
          · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hInv.spksWf x hM
            exact ⟨Nat.lt_succ_of_lt h1, h2, h3, h4, h5, h6⟩,
        spksBIdxNodup := List.nodup_cons.mpr ⟨hBIdxNm, hInv.spksBIdxNodup⟩,
        spksPqPkNodup := fun hNoP => by
          simp only [Bool.or_eq_false_iff] at hNoP
          rw [List.map_cons, List.nodup_cons]
          refine ⟨fun hM => ?_, hInv.spksPqPkNodup hNoP.1⟩
          rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
          have hA : (st.spkBundles.any fun y => y.2.pqPk == pqPk) = true :=
            List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
          exact absurd hA (by simp [hNoP.2]),
        initWf := fun _ hs => richInv_initWf_mono hInv (fun h => ⟨_, h, rfl⟩)
          (fun h => ⟨_, List.mem_cons_of_mem _ h, rfl, rfl, rfl⟩) hs,
        respWf := fun _ hi => richInv_respWf_mono hInv (fun h => ⟨_, h, rfl, rfl⟩)
          (fun h => ⟨_, List.mem_cons_of_mem _ h, rfl, rfl, rfl, rfl, rfl⟩) hi },
        RichStepDelta.ofSameSess (fun h => by simp [h]) id (by simp [isKeyIndOnlineQuery])
          (fun h => absurd rfl (h u j)) (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl⟩

private theorem richInv_mark_init {S : Setup} {P : Primitives} {M_send : Nat}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    (sid : SessionId S) (isTest : Bool) :
    let upd (s : ActiveInitSess S) :=
      if s.sid == sid then (if isTest then { s with tested := true } else { s with revealed := true }) else s
    RichInv P M_send { st with sessions := st.sessions.map upd } m ∧
    RichStepDelta q st m { st with sessions := st.sessions.map upd } m := by
  intro upd
  have hF : ∀ s, (upd s).sid = s.sid ∧ (upd s).fresh = s.fresh ∧ (upd s).pqspkHon = s.pqspkHon ∧
      (upd s).pKeys = s.pKeys ∧ (upd s).ekASk = s.ekASk ∧ (upd s).drKeyReal = s.drKeyReal ∧
      (s.tested = true → (upd s).tested = true) ∧ (s.revealed = true → (upd s).revealed = true) := fun s => by
    dsimp only [upd]; cases isTest <;> split_ifs <;> simp_all
  have hMapSid : (st.sessions.map upd).map (·.sid) = st.sessions.map (·.sid) := by
    rw [List.map_map]; congr 1; funext s; exact (hF s).1
  refine ⟨{ hInv with
    initSidNodup := hMapSid ▸ hInv.initSidNodup,
    initMetaMapSid := hInv.initMetaMapSid.trans hMapSid.symm,
    initWf := fun s hs => by
      rcases List.mem_map.mp hs with ⟨s0, hM, rfl⟩
      have h0 := hF s0
      simpa only [InitSessWf, h0.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1] using hInv.initWf s0 hM },
    { badPkMono := id, badDh2Mono := id, spkCntLe := Nat.le_add_right _ _,
      spkCntSame := fun _ => ⟨rfl, rfl⟩, sendCntSame := fun _ => ⟨rfl, rfl⟩,
      initMono := fun s hs => let h0 := hF s; ⟨upd s, List.mem_map_of_mem hs, h0.1, h0.2.1, h0.2.2.1,
        h0.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2, by rw [h0.1]⟩,
      respMono := fun r hr => ⟨r, hr, rfl, rfl, rfl, id, id, rfl⟩ }⟩

private theorem richInv_mark_resp {S : Setup} {P : Primitives} {M_send : Nat}
    {q : KeyIndQuery S} {st : ActiveCoreState S} {m : Hop4Meta S} (hInv : RichInv P M_send st m)
    (sid : SessionId S) (isTest : Bool) :
    let upd (r : ActiveRespSess S) :=
      if r.sid == sid then (if isTest then { r with tested := true } else { r with revealed := true }) else r
    RichInv P M_send { st with respSessions := st.respSessions.map upd } m ∧
    RichStepDelta q st m { st with respSessions := st.respSessions.map upd } m := by
  intro upd
  have hF : ∀ r, (upd r).sid = r.sid ∧ (upd r).senderHon = r.senderHon ∧ (upd r).pKeys = r.pKeys ∧
      (upd r).drKeyReal = r.drKeyReal ∧
      (r.tested = true → (upd r).tested = true) ∧ (r.revealed = true → (upd r).revealed = true) := fun r => by
    dsimp only [upd]; cases isTest <;> split_ifs <;> simp_all
  have hMapSid : (st.respSessions.map upd).map (·.sid) = st.respSessions.map (·.sid) := by
    rw [List.map_map]; congr 1; funext r; exact (hF r).1
  refine ⟨{ hInv with
    respSidNodup := hMapSid ▸ hInv.respSidNodup,
    respMetaMapSid := hInv.respMetaMapSid.trans hMapSid.symm,
    respUsed := fun x hx => by
      rcases List.mem_map.mp hx with ⟨r0, hM, rfl⟩
      simpa only [(hF r0).1] using hInv.respUsed r0 hM,
    seenTriplesLen := by simp [hInv.seenTriplesLen],
    respWf := fun i hi => by
      have hi' : i < st.respSessions.length := by simpa using hi
      have h0 := hF st.respSessions[i]
      simp only [List.getElem_map]
      simpa only [RespSessWf, h0.1, h0.2.2.1, h0.2.2.2.1] using hInv.respWf i hi' },
    { badPkMono := id, badDh2Mono := id, spkCntLe := Nat.le_add_right _ _,
      spkCntSame := fun _ => ⟨rfl, rfl⟩, sendCntSame := fun _ => ⟨rfl, rfl⟩,
      initMono := fun s hs => ⟨s, hs, rfl, rfl, rfl, rfl, id, id, rfl⟩,
      respMono := fun r hr => let h0 := hF r; ⟨upd r, List.mem_map_of_mem hr, h0.1, h0.2.1, h0.2.2.1,
        h0.2.2.2.2.1, h0.2.2.2.2.2, by rw [h0.1]⟩ }⟩

/-- Unified preservation of `RichInv` and `RichStepDelta` across every arm of `activePrfRichStep`. -/
private theorem richStep_preserves {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (q : KeyIndQuery S) (st : ActiveCoreState S) (m : Hop4Meta S)
    (hInv : RichInv P M_send st m)
    (p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S)
    (hp : p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh q st).run m)) :
    RichInv P M_send p.1.2 p.2 ∧ RichStepDelta q st m p.1.2 p.2 := by
  cases q with
  | initPrin u =>
      unfold activePrfRichStep activeDispatch at hp
      refine mem_support_ite_pure_refl hInv hp fun hDup hp => ?_
      simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨sk, hSk, hp⟩; rw [hp]
      refine ⟨{ hInv with
        prinsNodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_not_any hDup, hInv.prinsNodup⟩,
        prinsWf := fun x hx => (List.mem_cons.mp hx).elim
          (fun h => h ▸ ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl⟩) (hInv.prinsWf x),
        spksWf := fun x hx => let ⟨a, b1, c, d, e, ⟨pe, hpe⟩⟩ := hInv.spksWf x hx
          ⟨a, b1, c, d, e, pe, List.mem_cons_of_mem _ hpe⟩,
        initWf := fun _ hs => richInv_initWf_mono hInv (fun h => ⟨_, List.mem_cons_of_mem _ h, rfl⟩)
          (fun h => ⟨_, h, rfl, rfl, rfl⟩) hs,
        respWf := fun _ hi => richInv_respWf_mono hInv (fun h => ⟨_, List.mem_cons_of_mem _ h, rfl, rfl⟩)
          (fun h => ⟨_, h, rfl, rfl, rfl, rfl, rfl⟩) hi },
        RichStepDelta.ofSameSess id id (Nat.le_add_right _ _) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl⟩
  | corruptIK u =>
      unfold activePrfRichStep activeDispatch at hp
      cases hF : st.principals.find? fun x => x.1 == u.val with
      | none => simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
      | some _ =>
          simp only [hF, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
          have hPrinMem : ∀ {k e}, (k, e) ∈ st.principals →
              ∃ e', (k, e') ∈ (st.principals.map fun (idx, x) =>
                if idx == u.val then (idx, { x with corrupted := true }) else (idx, x)) ∧
                e'.secIKA0 = e.secIKA0 ∧ e'.ikAPk = e.ikAPk ∧ e'.ikAPkP8 = e.ikAPkP8 := fun {k e} hM =>
            ⟨_, mem_map_snd_if (p := (· == u.val)) (g := ({ · with corrupted := true })) hM,
              by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl⟩
          refine ⟨{ hInv with
            prinsNodup := map_snd_if_eq st.principals Prod.fst (· == u.val) ({ · with corrupted := true }) (fun _ _ => rfl) ▸ hInv.prinsNodup,
            prinsWf := fun x hx => by rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hM, rfl⟩; split_ifs <;> exact hInv.prinsWf (idx, e) hM,
            spksWf := fun x hx => let ⟨a, b1, c, d, e, ⟨pe, hpe⟩⟩ := hInv.spksWf x hx
              let ⟨pe', hpe', _⟩ := hPrinMem hpe; ⟨a, b1, c, d, e, pe', hpe'⟩,
            initWf := fun _ hs => richInv_initWf_mono hInv
              (fun h => let ⟨e', he', _, _, hP8⟩ := hPrinMem h; ⟨e', he', hP8⟩)
              (fun h => ⟨_, h, rfl, rfl, rfl⟩) hs,
            respWf := fun _ hi => richInv_respWf_mono hInv
              (fun h => let ⟨e', he', hSec, _, hP8⟩ := hPrinMem h; ⟨e', he', hSec, hP8⟩)
              (fun h => ⟨_, h, rfl, rfl, rfl, rfl, rfl⟩) hi },
            RichStepDelta.ofSameSess id id (Nat.le_add_right _ _) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl⟩
  | genSPK u j => exact richStep_preserves_genSpk hP hInv hp
  | genOPK u j o =>
      unfold activePrfRichStep activeDispatch at hp
      refine mem_support_ite_pure_refl hInv hp fun hDup hp => ?_
      simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind,
        mem_support_bind_iff, mem_support_pure_iff] at hp
      rcases hp with ⟨sk, hSk, hp⟩; rw [hp]
      refine ⟨{ hInv with
        opksNodup := List.nodup_cons.mpr ⟨not_mem_map_fst_of_not_any hDup, hInv.opksNodup⟩,
        opksWf := fun x hx => (List.mem_cons.mp hx).elim
          (fun h => h ▸ ⟨length_of_mem_support_sampleBytes32 hSk, rfl, rfl⟩) (hInv.opksWf x) },
        RichStepDelta.ofSameSess id id (Nat.le_add_right _ _) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl⟩
  | initiateOPK u i bu =>
      exact richStep_preserves_init (q := .initiateOPK u i bu) hInv trivial hp
  | initiateNoOPK u i bu =>
      exact richStep_preserves_init (q := .initiateNoOPK u i bu) hInv trivial hp
  | acceptOPK k j o hdr =>
      refine richStep_preserves_acc hInv
        (fun k' j' o' h => by cases h; exact ⟨rfl, rfl⟩) (fun _ _ _ h => by cases h) ?_ hp
      by_cases hM : SessionId.recvOPK k j o ∈ st.respSessions.map (·.sid)
      · right; rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
        exact List.any_eq_true.mpr ⟨(k.val, j.val, o.val), (hInv.respUsed r hr).1 k j o hEq, by simp⟩
      · exact Or.inl hM
  | acceptNoOPK k j l hdr =>
      refine richStep_preserves_acc hInv
        (fun _ _ _ h => by cases h) (fun k' j' l' h => by cases h; exact ⟨rfl, rfl⟩) ?_ hp
      by_cases hM : SessionId.recvNoOPK k j l ∈ st.respSessions.map (·.sid)
      · right; rcases List.mem_map.mp hM with ⟨r, hr, hEq⟩
        exact List.any_eq_true.mpr ⟨(k.val, j.val, l.val), (hInv.respUsed r hr).2 k j l hEq, by simp⟩
      · exact Or.inl hM
  | testSession sid =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFS : st.sessions.find? fun s => s.sid == sid with
      | some _ =>
          simp only [hFS, stateT_run_ite] at hp
          rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
            exact richInv_mark_init hInv sid true
          · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
      | none =>
          simp only [hFS] at hp
          cases hFR : st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
          | some _ =>
              simp only [hFR, stateT_run_ite] at hp
              rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
                exact richInv_mark_resp hInv sid true
              · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
  | roQuery _ | revealDhSecrets =>
      unfold activePrfRichStep activeDispatch at hp; simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨_, hp⟩ | ⟨_, hp⟩ <;>
        (simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩)
  | revealSessionKey sid =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFS : st.sessions.find? fun s => s.sid == sid with
      | some _ =>
          simp only [hFS] at hp
          refine mem_support_ite_pure_refl hInv hp fun _ hp => ?_
          simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact richInv_mark_init hInv sid false
      | none =>
          simp only [hFS] at hp
          cases hFR : st.respSessions.find? fun r => r.sid == sid with
          | none => simp only [hFR, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
          | some _ =>
              simp only [hFR] at hp
              refine mem_support_ite_pure_refl hInv hp fun _ hp => ?_
              simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact richInv_mark_resp hInv sid false
  | registerKey sk =>
      unfold activePrfRichStep activeDispatch at hp; simp only [stateT_run_ite] at hp
      rcases mem_support_ite_cases hp with ⟨hLen, hp⟩ | ⟨_, hp⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
        refine ⟨{ hInv with
          advWf := fun p8 hp8 => (List.mem_cons.mp hp8).elim
            (fun h => h ▸ ⟨sk, beq_iff_eq.mp hLen, rfl⟩) (hInv.advWf p8) },
          RichStepDelta.ofSameSess id id (Nat.le_add_right _ _) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl⟩
      · simp only [StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
  | revealSpkSk u j =>
      unfold activePrfRichStep activeDispatch at hp
      cases hFB : st.spkBundles.find? fun x => x.1 == (u.val, j.val) with
      | none => simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]; exact ⟨hInv, .refl⟩
      | some _ =>
          simp only [hFB, StateT.run_pure, mem_support_pure_iff] at hp; rw [hp]
          have hSpkMem : ∀ {kj b}, (kj, b) ∈ st.spkBundles →
              ∃ b', (kj, b') ∈ (st.spkBundles.map fun (idx, x) =>
                if idx == (u.val, j.val) then (idx, { x with revealed := true }) else (idx, x)) ∧
                b'.bIdx = b.bIdx ∧ b'.spkSk = b.spkSk ∧ b'.spkPkP8 = b.spkPkP8 ∧
                b'.pqPk = b.pqPk ∧ b'.revSlots = b.revSlots := fun {kj b} hM =>
            ⟨_, mem_map_snd_if (p := (· == (u.val, j.val))) (g := ({ · with revealed := true })) hM,
              by split_ifs <;> rfl, by split_ifs <;> rfl, by split_ifs <;> rfl,
              by split_ifs <;> rfl, by split_ifs <;> rfl⟩
          refine ⟨{ hInv with
            spksNodup := map_snd_if_eq st.spkBundles Prod.fst (· == (u.val, j.val)) ({ · with revealed := true }) (fun _ _ => rfl) ▸ hInv.spksNodup,
            spksKeyLt := fun x hx => by rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hM, rfl⟩; split_ifs <;> exact hInv.spksKeyLt (idx, b) hM,
            spkCntEq := by simp [hInv.spkCntEq],
            spksWf := fun x hx => by rcases List.mem_map.mp hx with ⟨⟨idx, b⟩, hM, rfl⟩; split_ifs <;> exact hInv.spksWf (idx, b) hM,
            spksBIdxNodup := map_snd_if_eq st.spkBundles (fun p => p.2.bIdx) (· == (u.val, j.val)) ({ · with revealed := true }) (fun _ _ => rfl) ▸ hInv.spksBIdxNodup,
            spksPqPkNodup := fun hNoP => map_snd_if_eq st.spkBundles (fun p => p.2.pqPk) (· == (u.val, j.val)) ({ · with revealed := true }) (fun _ _ => rfl) ▸ hInv.spksPqPkNodup hNoP,
            initWf := fun _ hs => richInv_initWf_mono hInv (fun h => ⟨_, h, rfl⟩)
              (fun h => let ⟨b', hb', hBI', _, _, hPq', hRev'⟩ := hSpkMem h; ⟨b', hb', hBI', hPq', hRev'⟩) hs,
            respWf := fun _ hi => richInv_respWf_mono hInv (fun h => ⟨_, h, rfl, rfl⟩) hSpkMem hi },
            RichStepDelta.ofSameSess id id (Nat.le_add_right _ _) (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) rfl rfl rfl rfl⟩

/-- Preservation of `RichInv` across every arm of `activePrfRichStep`. -/
theorem activePrfRichStep_preserves_richInv {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (q : KeyIndQuery S) (st : ActiveCoreState S) (m : Hop4Meta S)
    (hInv : RichInv P M_send st m)
    (p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S)
    (hp : p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh q st).run m)) :
    RichInv P M_send p.1.2 p.2 :=
  (richStep_preserves hP roMode allowRevealDh q st m hInv p hp).1

/-! ## §3. Exact Equivalence Between `activePrfHybridExp ... M` and `activePrfRichRun` -/

private theorem hybridStep_eq_rich_init {S : Setup} {P : Primitives} {b : QueryBudget}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P (activeMSend S b) st m) (hCntLe : st.spkCnt ≤ activeMSpk S b)
    {isOpk : Bool} {sid : SessionId S} {u : Fin S.N_id} {bu : PreKeyBundleInput}
    {α : Type} (k : KeyIndResponse × ActiveCoreState S → ProbComp α) :
    let M_send := activeMSend S b
    let M := activeMSpk S b * M_send
    ((activeInitiateCore P isOpk sid u bu
      (fun st' bu dh1 dh2 dh3 dh4? => do
        match st'.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
        | none =>
            let coins ← StateT.lift sampleBytes32
            match P.kemEncaps bu.pqspkB coins with
            | none => return none
            | some (ss, ct) => return some (ct, P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss), st'.prfCache)
        | some (_, bE) =>
            match bE.revSlots.find? fun sl => sl.sIdx == st'.sendCnt with
            | none => return none
            | some slot =>
                match activeFirstSlot bE.revSlots slot.ct with
                | none => return none
                | some slotMin =>
                    (if bE.bIdx * M_send + slotMin.sIdx < M then
                      match activeFindPrfCache st'.prfCache bE.bIdx slotMin.sIdx (dh1, dh2, dh3, dh4?) with
                      | some dk => pure (dk, st'.prfCache)
                      | none => StateT.lift sampleDRKey96 >>= fun dk =>
                          pure (dk, ((bE.bIdx, slotMin.sIdx), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
                    else
                      pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? slotMin.randSs), st'.prfCache)) >>=
                      fun res => pure (some (slot.ct, res.1, res.2)))
      st).run () >>= fun p => k p.1) =
    ((activeInitiateCore P isOpk sid u bu (richInitPlug P (some sid)) st).run m >>= fun p => k p.1) := by
  intro M_send M
  unfold activeInitiateCore richInitPlug
  simp only [stateT_run_ite]
  refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
  cases st.principals.find? fun p => p.1 == u.val with
  | none => simp only [StateT.run_pure, pure_bind]
  | some uPair =>
      dsimp only; simp only [stateT_run_ite]
      refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
      refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine bind_congr fun ekASk => ?_
      cases hFB : st.spkBundles.find? fun p => bu.pqspkB == p.2.pqPk with
      | none =>
          simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
          refine bind_congr fun coins => ?_
          cases P.kemEncaps bu.pqspkB coins with
          | none => simp only [StateT.run_pure, pure_bind]
          | some _ =>
              simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure, StateT.run_get,
                StateT.run_set, bind_assoc, pure_bind]
              refine bind_congr fun _ => ?_
              cases activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                simp only [StateT.run_pure, pure_bind]
      | some bPair =>
          rcases bPair with ⟨bKey, bE⟩
          have hbInfo := hInv.spksWf (bKey, bE) (List.mem_of_find?_eq_some hFB)
          cases hFSl : bE.revSlots.find? fun sl => sl.sIdx == st.sendCnt with
          | none => simp only [hFSl, StateT.run_pure, pure_bind]
          | some slot =>
              simp only [hFSl]
              cases hFirst : activeFirstSlot bE.revSlots slot.ct with
              | none => simp only [StateT.run_pure, pure_bind]
              | some slotMin =>
                  have hsMin : slotMin.sIdx < M_send := by
                    have hM : slotMin.sIdx ∈ bE.revSlots.map (·.sIdx) :=
                      List.mem_map_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some hFirst))
                    rw [hbInfo.2.2.2.2.1, List.mem_reverse, List.mem_range] at hM; exact hM
                  have hLtM : bE.bIdx * M_send + slotMin.sIdx < M := by
                    have h1 : (bE.bIdx + 1) * M_send ≤ activeMSpk S b * M_send :=
                      Nat.mul_le_mul_right M_send (by have := hbInfo.1; dsimp only at this; omega)
                    rw [Nat.add_mul, Nat.one_mul] at h1; omega
                  simp only [hLtM, ↓reduceIte, richEvalSlot]
                  cases activeFindPrfCache st.prfCache bE.bIdx slotMin.sIdx
                      (P.x25519 uPair.2.secIKA0 bu.spkB, P.x25519 ekASk bu.ikB,
                       P.x25519 ekASk bu.spkB, bu.opkB?.map fun x => P.x25519 ekASk x.2) with
                  | some _ =>
                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                        StateT.run_pure, bind_assoc, pure_bind]
                      refine bind_congr fun _ => ?_
                      cases activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                        simp only [StateT.run_pure, pure_bind]
                  | none =>
                      simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                        StateT.run_pure, bind_assoc, pure_bind]
                      refine bind_congr fun _ => bind_congr fun _ => ?_
                      cases activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                        simp only [StateT.run_pure, pure_bind]

private theorem hybridStep_eq_rich_acc {S : Setup} {P : Primitives} {b : QueryBudget}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P (activeMSend S b) st m) (hCntLe : st.spkCnt ≤ activeMSpk S b)
    {isOpk : Bool} {sid : SessionId S} {kB : Fin S.N_id} {jB : Fin S.N_recv}
    {ol : Nat} {hdr : HandshakeHdr}
    {α : Type} (k : KeyIndResponse × ActiveCoreState S → ProbComp α) :
    let M_send := activeMSend S b
    let M := activeMSpk S b * M_send
    ((activeAcceptCore P isOpk sid kB jB ol hdr
      (fun st' bEntry hdr dh1 dh2 dh3 dh4? => do
        match activeFirstSlot bEntry.revSlots hdr.kemCt with
        | none =>
            match P.kemDecaps bEntry.pqSk hdr.kemCt with
            | none => return (none, st'.prfCache)
            | some ss => return (some (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? ss)), st'.prfCache)
        | some slotMin =>
            (if bEntry.bIdx * M_send + slotMin.sIdx < M then
              match activeFindPrfCache st'.prfCache bEntry.bIdx slotMin.sIdx (dh1, dh2, dh3, dh4?) with
              | some dk => pure (dk, st'.prfCache)
              | none => StateT.lift sampleDRKey96 >>= fun dk =>
                  pure (dk, ((bEntry.bIdx, slotMin.sIdx), ((dh1, dh2, dh3, dh4?), dk)) :: st'.prfCache)
            else
              pure (P.hkdfDerive96 (buildSecrets dh1 dh2 dh3 dh4? slotMin.randSs), st'.prfCache)) >>=
              fun res => pure (some res.1, res.2))
      st).run () >>= fun p => k p.1) =
    ((activeAcceptCore P isOpk sid kB jB ol hdr (richAccPlug P (some sid)) st).run m >>= fun p => k p.1) := by
  intro M_send M
  unfold activeAcceptCore richAccPlug
  simp only [stateT_run_ite]
  refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
  refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
  cases st.principals.find? fun p => p.1 == kB.val with
  | none => simp only [StateT.run_pure, pure_bind]
  | some _ =>
      dsimp only
      cases hFB : st.spkBundles.find? fun p => p.1 == (kB.val, jB.val) with
      | none => simp only [StateT.run_pure, pure_bind]
      | some bPair =>
          rcases bPair with ⟨bKey, bE⟩
          have hbInfo := hInv.spksWf (bKey, bE) (List.mem_of_find?_eq_some hFB)
          dsimp only; split
          · simp only [stateT_run_ite]
            refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
            refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
            refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
            simp only [StateT.run_bind, bind_assoc]
            cases hFirst : activeFirstSlot bE.revSlots hdr.kemCt with
            | none =>
                cases P.kemDecaps bE.pqSk hdr.kemCt with
                | none => simp only [StateT.run_pure, pure_bind]
                | some _ =>
                    simp only [StateT.run_bind, StateT.run_lift, StateT.run_pure,
                      StateT.run_get, StateT.run_set, bind_assoc, pure_bind]
            | some slotMin =>
                have hsMin : slotMin.sIdx < M_send := by
                  have hM : slotMin.sIdx ∈ bE.revSlots.map (·.sIdx) :=
                    List.mem_map_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some hFirst))
                  rw [hbInfo.2.2.2.2.1, List.mem_reverse, List.mem_range] at hM; exact hM
                have hLtM : bE.bIdx * M_send + slotMin.sIdx < M := by
                  have h1 : (bE.bIdx + 1) * M_send ≤ activeMSpk S b * M_send :=
                    Nat.mul_le_mul_right M_send (by have := hbInfo.1; dsimp only at this; omega)
                  rw [Nat.add_mul, Nat.one_mul] at h1; omega
                simp only [hLtM, ↓reduceIte, richEvalSlot]
                cases activeFindPrfCache st.prfCache bE.bIdx slotMin.sIdx _ <;>
                  simp only [StateT.run_bind, StateT.run_lift, StateT.run_get, StateT.run_set,
                    StateT.run_pure, bind_assoc, pure_bind]
          · simp only [StateT.run_pure, pure_bind]

private theorem hybridStep_eq_rich {S : Setup} {P : Primitives} {b : QueryBudget}
    {roMode allowRevealDh : Bool} (q : KeyIndQuery S)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P (activeMSend S b) st m) (hCntLe : st.spkCnt ≤ activeMSpk S b)
    {α : Type} (k : KeyIndResponse × ActiveCoreState S → ProbComp α) :
    (activePrfHybridStep P (activeMSend S b) roMode allowRevealDh
        (activeMSpk S b * activeMSend S b) q st >>= k) =
    ((activePrfRichStep P (activeMSend S b) roMode allowRevealDh q st).run m >>= fun p => k p.1) := by
  unfold activePrfHybridStep activePrfRichStep
  simp only [bind_assoc, pure_bind]
  cases q with
  | initiateOPK u i bu => dsimp only [activeDispatch, querySid?]; exact hybridStep_eq_rich_init hInv hCntLe k
  | initiateNoOPK u i bu => dsimp only [activeDispatch, querySid?]; exact hybridStep_eq_rich_init hInv hCntLe k
  | acceptOPK kB j o hdr => dsimp only [activeDispatch, querySid?]; exact hybridStep_eq_rich_acc hInv hCntLe k
  | acceptNoOPK kB j l hdr => dsimp only [activeDispatch, querySid?]; exact hybridStep_eq_rich_acc hInv hCntLe k
  | genSPK u j =>
      simp only [activeDispatch, richGenKem, stateT_run_ite]
      refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => ?_)
      cases st.principals.find? fun p => p.1 == u.val with
      | none => simp only [StateT.run_pure, pure_bind]
      | some _ =>
          simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, StateT.run_get,
            StateT.run_set, bind_assoc, pure_bind]
  | initPrin u =>
      simp only [activeDispatch, stateT_run_ite]
      refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => by
        simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind])
  | genOPK u j o =>
      simp only [activeDispatch, stateT_run_ite]
      refine ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind]) (fun _ => by
        simp only [StateT.run_bind, StateT.run_pure, StateT.run_lift, bind_assoc, pure_bind])
  | corruptIK u =>
      simp only [activeDispatch]
      cases st.principals.find? fun p => p.1 == u.val <;> simp only [StateT.run_pure, pure_bind]
  | testSession sid | revealSessionKey sid =>
      simp only [activeDispatch]
      cases st.sessions.find? fun s => s.sid == sid
      · cases st.respSessions.find? fun r => r.sid == sid
        · simp only [StateT.run_pure, pure_bind]
        · simp only [stateT_run_ite]
          exact ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
            (fun _ => by simp only [StateT.run_pure, pure_bind])
      · simp only [stateT_run_ite]
        exact ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
          (fun _ => by simp only [StateT.run_pure, pure_bind])
  | roQuery _ =>
      cases roMode <;> simp only [activeDispatch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  | revealDhSecrets =>
      cases allowRevealDh <;> simp only [activeDispatch, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
  | registerKey _ =>
      simp only [activeDispatch, stateT_run_ite]
      exact ite_bind_eq (fun _ => by simp only [StateT.run_pure, pure_bind])
        (fun _ => by simp only [StateT.run_pure, pure_bind])
  | revealSpkSk u j =>
      simp only [activeDispatch]
      cases st.spkBundles.find? fun p => p.1 == (u.val, j.val) <;> simp only [StateT.run_pure, pure_bind]

/-- Exact equality between `activePrfHybridExp ... M` and `activePrfRichRun` post-processed by
cleanliness check (ghost metadata has zero effect on the observable distribution). -/
theorem evalDist_activePrfHybridM_eq_rich {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b) :
    let M := activeMSpk S b * activeMSend S b
    activePrfHybridExp S P b roMode allowRevealDh hybridCheck A.1 M =ᵈ
      (activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (secb, b', finalSt, _) =>
        if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) := by
  set M_send := activeMSend S b
  set M := activeMSpk S b * M_send
  have hSim : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOn qTot : Nat)
      (hBOn : oa.IsQueryBoundP isKeyIndOnlineQuery qOn)
      (hBTot : oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot)
      (st : ActiveCoreState S) (m : Hop4Meta S) (secb : Bool),
      RichInv P M_send st m → st.spkCnt + min qOn qTot ≤ activeMOn S b →
      ((simulateQ (activePrfHybridImpl P M_send roMode allowRevealDh M) oa).run st >>=
        fun (b', finalSt) => if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) =
      ((simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) oa).run (st, m) >>=
        fun (b', finalSt, _) => if activeAllTestedClean hybridCheck finalSt then pure (b' == secb) else $ᵗ Bool) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure a => intro _ _ _ _ st m secb _ _; simp [simulateQ_pure, StateT.run_pure]
    | query_bind q k ih =>
        intro qOn qTot hBOn hBTot st m secb hInv hOnB
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, bind_assoc]
        cases q with
        | inl u =>
            have hU1 : (activePrfHybridImpl P M_send roMode allowRevealDh M (.inl u)).run st =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, st)) := rfl
            have hU2 : (activePrfRichImpl P M_send roMode allowRevealDh (.inl u)).run (st, m) =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, (st, m))) := rfl
            rw [hU1, hU2]; simp only [bind_assoc, pure_bind]
            exact bind_congr fun v => ih v qOn qTot
              (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
              (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
              st m secb hInv hOnB
        | inr kq =>
            have hQOn : isKeyIndOnlineQuery (.inr kq) → 0 < qOn := fun hO => hBOn.1.resolve_left (not_not.mpr hO)
            have hQTot : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            have hCntLe : st.spkCnt ≤ activeMSpk S b := Nat.le_min.mpr ⟨by omega, hInv.spkCnt_le_tot⟩
            have hS1 : (activePrfHybridImpl P M_send roMode allowRevealDh M (.inr kq)).run st =
                activePrfHybridStep P M_send roMode allowRevealDh M kq st := rfl
            have hS2 : (activePrfRichImpl P M_send roMode allowRevealDh (.inr kq)).run (st, m) =
                ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
                  fun p => pure (p.1.1, (p.1.2, p.2))) := rfl
            rw [hS1, hS2]; simp only [bind_assoc, pure_bind]
            refine Eq.trans (hybridStep_eq_rich kq hInv hCntLe _) ?_
            refine OracleComp.bind_congr_of_forall_mem_support _ fun ((r, st'), m') hp => ?_
            obtain ⟨hInv', hD⟩ := richStep_preserves hP roMode allowRevealDh kq st m hInv ((r, st'), m') hp
            have hOnB' : st'.spkCnt + min (if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn) (qTot - 1) ≤
                activeMOn S b := by
              have hLe := hD.spkCntLe
              by_cases hO : isKeyIndOnlineQuery (.inr kq) <;> simp only [hO, ↓reduceIte] at hLe ⊢
              · have := hQOn hO; omega
              · omega
            exact ih r _ _ (hBOn.2 r) (hBTot.2 r) st' m' secb hInv' hOnB'
  unfold activePrfHybridExp activePrfRichRun
  simp only [bind_assoc, pure_bind]
  refine EvalDistEq.bind_right ($ᵗ Bool) fun secb => ?_
  rw [hSim A.1.run b.q_on b.q_total A.2.2.2.2.2 A.2.2.2.2.1 (ActiveCoreState.empty S secb)
    (Hop4Meta.empty S) secb (richInv_empty P M_send secb) (by simp [ActiveCoreState.empty, activeMOn])]

/-! ## §4. Dynamic Telescoping Collision Bounds (`badPk` & `badDh2`) -/

private theorem wp_list_any_le {α β : Type} (mx : ProbComp α) (l : List β) (p : β → α → Bool)
    (ε : ℝ≥0∞) (hEach : ∀ y ∈ l, 𝒟[mx >>= fun a => pure (p y a)] {true} ≤ ε) :
    𝒟[mx >>= fun a => pure (l.any fun y => p y a)] {true} ≤ (l.length : ℝ≥0∞) * ε := by
  induction l with
  | nil => simp
  | cons y ys ih =>
      have hOr : 𝒟[mx >>= fun a => pure ((y :: ys).any fun z => p z a)] {true} ≤
          𝒟[mx >>= fun a => pure (p y a)] {true} +
          𝒟[mx >>= fun a => pure (ys.any fun z => p z a)] {true} := by
        simp only [evalDist_bind_true_eq_wp, ← wp_add]
        refine wp_mono mx fun a => ?_
        simp only [List.any_cons, evalDist_pure_true_eq_ite]
        cases p y a <;> cases ys.any (fun z => p z a) <;> simp
      calc 𝒟[mx >>= fun a => pure ((y :: ys).any fun z => p z a)] {true}
          ≤ 𝒟[mx >>= fun a => pure (p y a)] {true} +
            𝒟[mx >>= fun a => pure (ys.any fun z => p z a)] {true} := hOr
        _ ≤ ε + (ys.length : ℝ≥0∞) * ε :=
            add_le_add (hEach y List.mem_cons_self)
              (ih fun z hz => hEach z (List.mem_cons_of_mem _ hz))
        _ = ((y :: ys).length : ℝ≥0∞) * ε := by
            simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

private theorem pr_x25519_eq_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {skB : Bytes} (hSkB : skB.length = 32) (target : Bytes) :
    𝒟[sampleBytes32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} ≤
      1 / (2 : ℝ≥0∞) ^ 250 := by
  by_cases hEx : ∃ targetPk : Bytes, targetPk.length = 32 ∧ P.x25519 skB targetPk = target
  · rcases hEx with ⟨targetPk, hTLen, hTEq⟩
    have hImp : 𝒟[sampleBytes32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} ≤
        𝒟[sampleScalar32 >>= fun ekASk => pure (P.pow8 (P.x25519Base ekASk) == P.pow8 targetPk)] {true} := by
      change 𝒟[sampleScalar32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} ≤ _
      simp only [evalDist_bind_true_eq_wp]
      refine wp_mono sampleScalar32 fun ekASk => ?_
      simp only [evalDist_pure_true_eq_ite]
      cases hEq : (P.x25519 skB (P.x25519Base ekASk) == target) with
      | false => simp
      | true =>
          have hP8 := hP.x25519_inj_pow8 skB (P.x25519Base ekASk) targetPk hSkB
            (hP.x25519Base_len ekASk) hTLen ((beq_iff_eq.mp hEq).trans hTEq.symm)
          simp [hP8]
    exact hImp.trans (hP.ec_coll_bound targetPk)
  · have hZero : 𝒟[sampleBytes32 >>= fun ekASk => pure (P.x25519 skB (P.x25519Base ekASk) == target)] {true} = 0 := by
      simp only [evalDist_bind_true_eq_wp]
      have hZ : (fun ekASk => 𝒟[(pure (P.x25519 skB (P.x25519Base ekASk) == target) : ProbComp Bool)] {true}) =
          fun _ => 0 := by
        funext ekASk
        have hNe : P.x25519 skB (P.x25519Base ekASk) ≠ target :=
          fun hEq => hEx ⟨P.x25519Base ekASk, hP.x25519Base_len ekASk, hEq⟩
        simp [beq_false_of_ne hNe]
      rw [hZ, OracleComp.ProgramLogic.wp_const]
    rw [hZero]; exact bot_le

private theorem choose2_step (k M : Nat) (hLt : k < M) :
    k + (M * (M - 1) / 2 - (k + 1) * k / 2) = M * (M - 1) / 2 - k * (k - 1) / 2 := by
  have hStep : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
    cases k with
    | zero => simp
    | succ m =>
        have h1 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
        rw [Nat.succ_sub_one, h1, Nat.add_mul_div_left _ _ (by decide)]
  have hLe : (k + 1) * k / 2 ≤ M * (M - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hLt (Nat.sub_le_sub_right hLt 1))
  omega

private theorem nat_choose2_div_pow (n p : Nat) :
    ((n * (n - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ p) =
      ((n * (n - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (p + 1) := by
  have hEven : 2 ∣ n * (n - 1) := by
    cases Nat.even_or_odd n with
    | inl hE => rcases hE with ⟨m, rfl⟩; exact ⟨m * (m + m - 1), by ring⟩
    | inr hO => rcases hO with ⟨m, rfl⟩; exact ⟨(2 * m + 1) * m, by rw [Nat.add_sub_cancel]; ring⟩
  rcases hEven with ⟨c, hc⟩
  rw [hc, Nat.mul_div_right _ (by decide), Nat.cast_mul, Nat.cast_ofNat, pow_succ,
    mul_one_div, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  have h2 : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞) = 1 := ENNReal.inv_mul_cancel (by simp) (by simp)
  calc ((2 : ℝ≥0∞) ^ p)⁻¹ * (c : ℝ≥0∞)
      = ((2 : ℝ≥0∞) ^ p)⁻¹ * (((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)) * (c : ℝ≥0∞)) := by rw [h2, one_mul]
    _ = ((2 : ℝ≥0∞) ^ p)⁻¹ * (2 : ℝ≥0∞)⁻¹ * (2 * (c : ℝ≥0∞)) := by ring

private theorem wp_coll_step_le {α β : Type} (mx : ProbComp α) (l : List β) (p : β → α → Bool)
    (cnt M pow : Nat) (hCntEq : cnt = l.length) (hLt : cnt < M)
    (hBound : ∀ x ∈ l, 𝒟[mx >>= fun a => pure (p x a)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ pow) :
    let restBound : ℝ≥0∞ :=
      ((M * (M - 1) / 2 - (cnt + 1) * cnt / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow)
    wp mx (fun a => (if l.any fun x => p x a then 1 else 0) + restBound) ≤
      ((M * (M - 1) / 2 - cnt * (cnt - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow) := by
  intro restBound
  rw [wp_add]
  have hDupLe : wp mx (fun a => if l.any fun x => p x a then 1 else 0) ≤
      (cnt : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow) := by
    rw [hCntEq]
    have hEqWp : wp mx (fun a => if l.any fun x => p x a then 1 else 0) =
        𝒟[mx >>= fun a => pure (l.any fun x => p x a)] {true} := by
      simp only [evalDist_bind_true_eq_wp, evalDist_pure_true_eq_ite]
    rw [hEqWp]; exact wp_list_any_le mx l p (1 / (2 : ℝ≥0∞) ^ pow) hBound
  calc wp mx (fun a => if l.any fun x => p x a then 1 else 0) + wp mx (fun _ => restBound)
      ≤ (cnt : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow) + restBound := add_le_add hDupLe (wp_const_le _ _)
    _ = ((cnt + (M * (M - 1) / 2 - (cnt + 1) * cnt / 2) : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow) := by
        simp only [restBound, Nat.cast_add, add_mul]
    _ = ((M * (M - 1) / 2 - cnt * (cnt - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow) := by
        rw [choose2_step cnt M hLt]

/-- Shared birthday-collision induction on `activePrfRichRun` for `badPk` and `badDh2`. -/
private theorem pr_rich_coll_le {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (A : BoundedAdv (KeyIndAdversary S) b)
    (bad : Hop4Meta S → Bool) (cnt : ActiveCoreState S → Nat)
    (M M_rem pow : Nat) (rem : Nat → Nat → Nat → Nat)
    (isTrig : KeyIndQuery S → Prop) [DecidablePred isTrig]
    (hBadEmpty : bad (Hop4Meta.empty S) = false)
    (hCntEmpty : ∀ secb, cnt (ActiveCoreState.empty S secb) = 0)
    (hInitRem : rem b.q_on b.q_total S.N_send_tot ≤ M_rem)
    (hRemMono : ∀ qOn qTot qSend (kq : KeyIndQuery S),
      rem (if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn) (qTot - 1)
        (if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend) ≤ rem qOn qTot qSend)
    (hSame : ∀ kq st m st' m', ¬ isTrig kq → RichStepDelta kq st m st' m' →
      cnt st' = cnt st ∧ bad m' = bad m)
    (hTrig : ∀ (kq : KeyIndQuery S)
      (k : (keyIndSpec S).Range kq → OracleComp (unifSpec + keyIndSpec S) Bool)
      (qOn qTot qSend : Nat),
      let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
      let qTot' := qTot - 1
      let qSend' := if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend
      (¬ isKeyIndOnlineQuery (.inr kq) ∨ 0 < qOn) → 0 < qTot →
      (¬ isKeyIndSendQuery (.inr kq) ∨ 0 < qSend) →
      (∀ r st' m', RichInv P (activeMSend S b) st' m' →
        cnt st' + rem qOn' qTot' qSend' ≤ M_rem → bad m' = false →
        𝒟[(simulateQ (activePrfRichImpl P (activeMSend S b) roMode allowRevealDh) (k r)).run (st', m') >>=
          fun (_, _, m'') => pure (bad m'')] {true} ≤
          ((M * (M - 1) / 2 - cnt st' * (cnt st' - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow)) →
      ∀ (st : ActiveCoreState S) (m : Hop4Meta S),
        isTrig kq → RichInv P (activeMSend S b) st m →
        cnt st + rem qOn qTot qSend ≤ M_rem → bad m = false →
        𝒟[(activePrfRichStep P (activeMSend S b) roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
            (simulateQ (activePrfRichImpl P (activeMSend S b) roMode allowRevealDh) (k r)).run (st', m') >>=
              fun (_, _, m'') => pure (bad m'')] {true} ≤
          ((M * (M - 1) / 2 - cnt st * (cnt st - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow)) :
    𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure (bad m)] {true} ≤
      ((M * (M - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ (pow + 1) := by
  set M_send := activeMSend S b
  have hInd : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (qOn qTot qSend : Nat),
      oa.IsQueryBoundP isKeyIndOnlineQuery qOn →
      oa.IsQueryBoundP (fun q => isGameQuery q = true) qTot →
      oa.IsQueryBoundP isKeyIndSendQuery qSend →
      ∀ (st : ActiveCoreState S) (m : Hop4Meta S),
        RichInv P M_send st m → cnt st + rem qOn qTot qSend ≤ M_rem → bad m = false →
        𝒟[(simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) oa).run (st, m) >>=
          fun (_, _, m') => pure (bad m')] {true} ≤
          ((M * (M - 1) / 2 - cnt st * (cnt st - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow) := by
    intro oa
    induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _ _ _ st m _ _ hF; simp [simulateQ_pure, StateT.run_pure, hF]
    | query_bind q k ih =>
        intro qOn qTot qSend hBOn hBTot hBSend st m hInv hRemB hF
        rw [isQueryBoundP_query_bind_iff] at hBOn hBTot hBSend
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind, bind_assoc]
        cases q with
        | inl u =>
            have hUnif : (activePrfRichImpl P M_send roMode allowRevealDh (.inl u)).run (st, m) =
                ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun v => pure (v, (st, m))) := rfl
            rw [hUnif]; simp only [bind_assoc, pure_bind]; rw [evalDist_bind_true_eq_wp]
            refine (wp_mono_of_support _ fun v _ =>
              ih v qOn qTot qSend
                (by have h := hBOn.2 v; simp only [isKeyIndOnlineQuery, ↓reduceIte] at h; exact h)
                (by have h := hBTot.2 v; simp only [isGameQuery, Bool.false_eq_true, ↓reduceIte] at h; exact h)
                (by have h := hBSend.2 v; simp only [isKeyIndSendQuery, ↓reduceIte] at h; exact h)
                st m hInv hRemB hF).trans (wp_const_le _ _)
        | inr kq =>
            let qOn' := if isKeyIndOnlineQuery (.inr kq) then qOn - 1 else qOn
            let qTot' := qTot - 1
            let qSend' := if isKeyIndSendQuery (.inr kq) then qSend - 1 else qSend
            have hQTot : 0 < qTot := hBTot.1.resolve_left (by simp [isGameQuery])
            have hStepUnfold :
                (activePrfRichImpl P M_send roMode allowRevealDh (.inr kq)).run (st, m) =
                ((activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>=
                  fun ((r, st'), m') => pure (r, (st', m'))) := rfl
            rw [hStepUnfold]; simp only [bind_assoc, pure_bind]
            have ih' : ∀ r st' m', RichInv P M_send st' m' →
                cnt st' + rem qOn' qTot' qSend' ≤ M_rem → bad m' = false →
                𝒟[(simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k r)).run (st', m') >>=
                  fun (_, _, m'') => pure (bad m'')] {true} ≤
                  ((M * (M - 1) / 2 - cnt st' * (cnt st' - 1) / 2 : ℕ) : ℝ≥0∞) * (1 / (2 : ℝ≥0∞) ^ pow) :=
              fun r => ih r qOn' qTot' qSend' (hBOn.2 r) (hBTot.2 r) (hBSend.2 r)
            by_cases hT : isTrig kq
            · exact hTrig kq k qOn qTot qSend hBOn.1 hQTot hBSend.1 ih' st m hT hInv hRemB hF
            · rw [evalDist_bind_true_eq_wp]
              refine (wp_mono_of_support _ fun ((r, st'), m') hp => ?_).trans (wp_const_le _ _)
              obtain ⟨hInv', hD⟩ := richStep_preserves hP roMode allowRevealDh kq st m hInv ((r, st'), m') hp
              obtain ⟨hCnt', hBad'⟩ := hSame kq st m st' m' hT hD
              rw [← hCnt']
              exact ih' r st' m' hInv'
                (Nat.le_trans (Nat.add_le_add_left (hRemMono qOn qTot qSend kq) _) (hCnt'.symm ▸ hRemB))
                (hBad'.trans hF)
  unfold activePrfRichRun
  simp only [bind_assoc, pure_bind]
  rw [evalDist_bind_true_eq_wp]
  refine (wp_mono ($ᵗ Bool) fun secb => ?_).trans (wp_const_le _ _)
  have h0 := hInd A.1.run b.q_on b.q_total S.N_send_tot A.2.2.2.2.2 A.2.2.2.2.1 A.2.2.1
    (ActiveCoreState.empty S secb) (Hop4Meta.empty S) (richInv_empty P M_send secb)
    (by rw [hCntEmpty secb, Nat.zero_add]; exact hInitRem) hBadEmpty
  simpa only [hCntEmpty secb, Nat.zero_mul, Nat.zero_div, Nat.sub_zero, nat_choose2_div_pow] using h0

/-- Dynamic PQSPK public-key collision bound on `activePrfRichRun`:
`Pr[finalMeta.badPk] ≤ (M_spk * (M_spk - 1)) / 2^256`. -/
theorem pr_rich_badPk_le {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh : Bool) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badPk] {true} ≤
      ((activeMSpk S b * (activeMSpk S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256 := by
  set M_spk := activeMSpk S b
  set M_send := activeMSend S b
  let isGen : KeyIndQuery S → Prop := fun kq => match kq with | .genSPK _ _ => True | _ => False
  have : DecidablePred isGen := fun kq => by cases kq <;> dsimp only [isGen] <;> infer_instance
  refine pr_rich_coll_le hP roMode allowRevealDh A (·.badPk) (·.spkCnt) M_spk (activeMOn S b) 255
    (fun qOn qTot _ => min qOn qTot) isGen rfl (fun _ => rfl) (by simp [activeMOn])
    (fun qOn qTot _ kq => by split_ifs <;> omega)
    (fun kq _ _ _ _ hN hD => hD.spkCntSame fun u j h => hN (by rw [h]; trivial)) ?_
  intro kq k qOn qTot qSend qOn' qTot' _ hBOn1 hQTot _ ih st m hIsGen hInv hOnB hF
  cases kq with
  | genSPK u j =>
      unfold activePrfRichStep activeDispatch richGenKem
      cases hDup : st.spkBundles.any fun x => x.1 == (u.val, j.val) with
      | true =>
          simp only [hDup, ↓reduceIte, StateT.run_pure, pure_bind]
          exact ih .noneResp st m hInv (by dsimp only [qOn', qTot']; split_ifs <;> omega) hF
      | false =>
          cases hFU : st.principals.find? fun x => x.1 == u.val with
          | none =>
              simp only [hDup, Bool.false_eq_true, ↓reduceIte, hFU, StateT.run_pure, pure_bind]
              exact ih .noneResp st m hInv (by dsimp only [qOn', qTot']; split_ifs <;> omega) hF
          | some uPair =>
              have hOnPos : 0 < qOn := hBOn1.resolve_left (by simp [isKeyIndOnlineQuery])
              have hNm : (u.val, j.val) ∉ st.spkBundles.map Prod.fst := fun hM => by
                rcases List.mem_map.mp hM with ⟨x, hx, hEq⟩
                have hA : (st.spkBundles.any fun y => y.1 == (u.val, j.val)) = true :=
                  List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hEq⟩
                rw [hDup] at hA; cases hA
              have hLtMSpk : st.spkCnt < M_spk :=
                Nat.lt_min.mpr ⟨by omega, hInv.spkCnt_lt_tot_of_fresh hNm⟩
              simp only [hDup, Bool.false_eq_true, ↓reduceIte, hFU, StateT.run_bind,
                StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                bind_assoc, pure_bind, hF, Bool.false_or]
              rw [evalDist_bind_true_eq_wp]
              refine (wp_mono_of_support sampleBytes32 fun spkSk hSpkSk => ?_).trans (wp_const_le _ _)
              rw [evalDist_bind_true_eq_wp]
              refine (wp_mono_of_support sampleRandom64 fun rSpk hRSpk => ?_).trans (wp_const_le _ _)
              set restBound : ℝ≥0∞ :=
                ((M_spk * (M_spk - 1) / 2 - (st.spkCnt + 1) * st.spkCnt / 2 : ℕ) : ℝ≥0∞) *
                  (1 / (2 : ℝ≥0∞) ^ 255)
              rw [evalDist_bind_true_eq_wp]
              refine (wp_mono_of_support (sampleKemKeyGen P)
                (post' := fun kp => (if st.spkBundles.any fun p => p.2.pqPk == kp.1 then 1 else 0) + restBound)
                fun (pqPk, pqSk) hPq => ?_).trans
                (wp_coll_step_le (sampleKemKeyGen P) st.spkBundles (fun p kp => p.2.pqPk == kp.1)
                  st.spkCnt M_spk 255 hInv.spkCntEq hLtMSpk fun p _ => by
                    have hSym : (fun kp : Bytes × Bytes => (pure (p.2.pqPk == kp.1) : ProbComp Bool)) =
                        (fun kp : Bytes × Bytes => (pure (kp.1 == p.2.pqPk) : ProbComp Bool)) := by
                      funext kp; by_cases h : p.2.pqPk = kp.1 <;> simp [h, Ne.symm]
                    rw [hSym]; exact hP.kem_coll_bound p.2.pqPk)
              dsimp only
              cases hD : st.spkBundles.any fun p => p.2.pqPk == pqPk with
              | true => simp only [↓reduceIte]; exact (evalDist_le_one_true _).trans le_self_add
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                  rw [evalDist_bind_true_eq_wp]
                  refine (wp_mono_of_support _ fun slots hSl => ?_).trans (wp_const_le _ _)
                  rw [evalDist_bind_true_eq_wp]
                  refine (wp_mono_of_support _ fun rPq hRPq => ?_).trans (wp_const_le _ _)
                  have hOnB' : st.spkCnt + 1 + min qOn' qTot' ≤ activeMOn S b := by
                    dsimp only [qOn', qTot']; simp [isKeyIndOnlineQuery]; omega
                  refine le_trans (ih _ _ _ ?_ hOnB' rfl)
                    (le_of_eq (by simp only [restBound, Nat.add_sub_cancel]))
                  exact activePrfRichStep_preserves_richInv hP roMode allowRevealDh
                    (.genSPK u j) st m hInv _ (by
                      unfold activePrfRichStep activeDispatch richGenKem
                      simp only [hDup, Bool.false_eq_true, ↓reduceIte, hFU, StateT.run_bind,
                        StateT.run_lift, StateT.run_get, StateT.run_set, StateT.run_pure,
                        bind_assoc, pure_bind, mem_support_bind_iff, mem_support_pure_iff, hF,
                        Bool.false_or]
                      exact ⟨spkSk, hSpkSk, rSpk, hRSpk, (pqPk, pqSk), hPq, slots, hSl, rPq, hRPq, by simp [hD]; rfl⟩)
  | _ => cases hIsGen

/-- Dynamic initiator `dh2` collision bound on `activePrfRichRun`:
`Pr[finalMeta.badDh2] ≤ (M_send * (M_send - 1)) / 2^251`. -/
theorem pr_rich_badDh2_le {S : Setup} {P : Primitives} {b : QueryBudget}
    (hP : CryptoWellFormedPrimitivesδ P)
    (roMode allowRevealDh : Bool) (A : BoundedAdv (KeyIndAdversary S) b) :
    𝒟[activePrfRichRun P b roMode allowRevealDh A.1 >>= fun (_, _, _, m) => pure m.badDh2] {true} ≤
      ((activeMSend S b * (activeMSend S b - 1) : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 251 := by
  set M_send := activeMSend S b
  refine pr_rich_coll_le hP roMode allowRevealDh A (·.badDh2) (·.sendCnt) M_send M_send 250
    (fun qOn qTot qSend => min (min qOn qTot) qSend) (fun kq => isKeyIndSendQuery (.inr kq))
    rfl (fun _ => rfl) le_rfl (fun qOn qTot qSend kq => by split_ifs <;> omega)
    (fun _ _ _ _ _ hN hD => hD.sendCntSame hN) ?_
  intro kq k qOn qTot qSend qOn' qTot' qSend' hBOn1 hQTot hBSend1 ih st m hIsSend hInv hSendB hF
  have hInitArm : ∀ (isOpk : Bool) (sid : SessionId S) (u : Fin S.N_id) (bu : PreKeyBundleInput),
      isKeyIndOnlineQuery (.inr kq) →
      (activePrfRichStep P M_send roMode allowRevealDh kq st).run m =
        (activeInitiateCore P isOpk sid u bu (richInitPlug P (some sid)) st).run m →
      𝒟[(activePrfRichStep P M_send roMode allowRevealDh kq st).run m >>= fun ((r, st'), m') =>
          (simulateQ (activePrfRichImpl P M_send roMode allowRevealDh) (k r)).run (st', m') >>=
            fun (_, _, m'') => pure m''.badDh2] {true} ≤
        ((M_send * (M_send - 1) / 2 - st.sendCnt * (st.sendCnt - 1) / 2 : ℕ) : ℝ≥0∞) *
          (1 / (2 : ℝ≥0∞) ^ 250) := by
    intro isOpk sid u bu hIsOn hStepDef
    rw [hStepDef]
    have hOnPos : 0 < qOn := hBOn1.resolve_left (not_not.mpr hIsOn)
    have hSendPos : 0 < qSend := hBSend1.resolve_left (not_not.mpr hIsSend)
    have hLtMSend : st.sendCnt < M_send := by omega
    have hSendBNext : st.sendCnt + 1 + min (min qOn' qTot') qSend' ≤ M_send := by
      dsimp only [qOn', qTot', qSend']; simp only [hIsOn, hIsSend, ↓reduceIte]; omega
    have hSendBSame : st.sendCnt + min (min qOn' qTot') qSend' ≤ M_send := by omega
    unfold activeInitiateCore; simp only [stateT_run_ite]
    refine ite_bind_evalDist_le (fun _ => by
      simp only [StateT.run_pure, pure_bind]; exact ih .noneResp st m hInv hSendBSame hF) (fun hPre => ?_)
    have hPre' := eq_true_of_not_not_eq_true hPre
    simp only [Bool.and_eq_true, beq_iff_eq] at hPre'
    have hIkLen : bu.ikB.length = 32 := hPre'.1.2.1.1.1
    have hPqLen : bu.pqspkB.length = kyberPkLen := hPre'.1.2.1.2
    cases hFU : st.principals.find? fun p => p.1 == u.val with
    | none => simp only [StateT.run_pure, pure_bind]; exact ih .noneResp st m hInv hSendBSame hF
    | some uPair =>
        dsimp only; simp only [stateT_run_ite]
        refine ite_bind_evalDist_le (fun _ => by
          simp only [StateT.run_pure, pure_bind]; exact ih .noneResp st m hInv hSendBSame hF) (fun hKoskNeg => ?_)
        obtain ⟨skB, hSkBLen, hIkP8⟩ := richInv_koskSk hInv (eq_true_of_not_not_eq_true hKoskNeg)
        refine ite_bind_evalDist_le (fun _ => by
          simp only [StateT.run_pure, pure_bind]; exact ih .noneResp st m hInv hSendBSame hF) (fun hSigNeg => ?_)
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        set restBound : ℝ≥0∞ :=
          ((M_send * (M_send - 1) / 2 - (st.sendCnt + 1) * st.sendCnt / 2 : ℕ) : ℝ≥0∞) *
            (1 / (2 : ℝ≥0∞) ^ 250)
        rw [evalDist_bind_true_eq_wp]
        refine (wp_mono_of_support sampleBytes32
          (post' := fun ekASk =>
            (if m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB then 1 else 0) + restBound)
          fun ekASk hEk => ?_).trans
          (wp_coll_step_le sampleBytes32 m.initMeta (fun p ekASk => p.2.1 == P.x25519 ekASk bu.ikB)
            st.sendCnt M_send 250 hInv.sendCntEq hLtMSend fun p _ => by
              have hDh2Eq : ∀ ekASk : Bytes, P.x25519 ekASk bu.ikB = P.x25519 skB (P.x25519Base ekASk) := fun ekASk => by
                rw [hP.x25519_pow8_congr ekASk bu.ikB (P.x25519Base skB) hIkLen (hP.x25519Base_len skB) hIkP8,
                  hP.x25519_comm]
              have hSym : (fun ekASk : Bytes => (pure (p.2.1 == P.x25519 ekASk bu.ikB) : ProbComp Bool)) =
                  (fun ekASk : Bytes => (pure (P.x25519 skB (P.x25519Base ekASk) == p.2.1) : ProbComp Bool)) := by
                funext ekASk; rw [hDh2Eq ekASk]
                by_cases h : p.2.1 = P.x25519 skB (P.x25519Base ekASk) <;> simp [h, Ne.symm]
              rw [hSym]; exact pr_x25519_eq_le hP hSkBLen p.2.1)
        cases hDup : m.initMeta.any fun p => p.2.1 == P.x25519 ekASk bu.ikB with
        | true => simp only [↓reduceIte]; exact (evalDist_le_one_true _).trans le_self_add
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            rw [evalDist_bind_true_eq_wp]
            refine (wp_mono_of_support _ fun ⟨res, m1⟩ hPlug => ?_).trans (wp_const_le _ _)
            cases res with
            | none =>
                exact absurd hPlug (richInitPlug_support_none_false hP hPqLen
                  (fun x hx => (hInv.spksWf x hx).2.2.2.2.1) hLtMSend)
            | some triple =>
                rcases triple with ⟨kemCt, drKeyReal, prfCache'⟩
                obtain ⟨tag?, hm1Eq, _⟩ := richInitPlug_support_some hInv.prfCacheNodup hPlug
                have hm1Bad : m1.badDh2 = false := by rw [hm1Eq]; simp [hF, hDup]
                simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
                rw [evalDist_bind_true_eq_wp]
                refine (wp_mono_of_support _ fun drKeyRand hDrk => ?_).trans (wp_const_le _ _)
                cases hHon : activeFindHonestPrin st.principals (P.pow8 bu.ikB) <;>
                  (simp only [StateT.run_pure, pure_bind]
                   refine le_trans (ih _ _ m1 ?_ hSendBNext hm1Bad)
                     (le_of_eq (by simp only [restBound, Nat.add_sub_cancel]))
                   exact activePrfRichStep_preserves_richInv hP roMode allowRevealDh
                     kq st m hInv _ (by
                       rw [hStepDef]; unfold activeInitiateCore
                       simp only [eq_false hPre, ↓reduceIte, hFU,
                         eq_false hKoskNeg, eq_false hSigNeg, StateT.run_bind, StateT.run_lift,
                         bind_assoc, pure_bind, mem_support_bind_iff]
                       refine ⟨ekASk, hEk, (some (kemCt, drKeyReal, prfCache'), m1), hPlug, ?_⟩
                       dsimp only
                       simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
                         mem_support_bind_iff]
                       exact ⟨drKeyRand, hDrk, by simp [hHon]; rfl⟩))
  cases kq with
  | initiateOPK u i bu => exact hInitArm true (.sendOPK u i) u bu trivial rfl
  | initiateNoOPK u i bu => exact hInitArm false (.sendNoOPK u i) u bu trivial rfl
  | _ => simp [isKeyIndSendQuery] at hIsSend
/-! ## §5. Algebraic Partner-Tag Lemmas (Zero `badCt`, Zero `InSecKemShCr`) -/

theorem init_tag_isSome_of_pqspkHon {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions) (hPq : s.pqspkHon = true) :
    ∃ t, m.findInitTag s.sid = some t := by
  rcases hInv.initWf s hs with ⟨_, _, _, _, tag?, hMem, _, _, _, _, _, _, _, _, _, _, _, hHon, _⟩
  obtain ⟨_, _, _, _, _, _, _, _, hSome⟩ := hHon hPq
  rw [hInv.findInitTag_eq hMem]
  cases tag? with
  | none => simp at hSome
  | some t => exact ⟨t, rfl⟩

theorem init_tag_inj {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoDh2 : m.badDh2 = false)
    {s₁ s₂ : ActiveInitSess S} (hs₁ : s₁ ∈ st.sessions) (hs₂ : s₂ ∈ st.sessions)
    {t : ActiveTag} (h₁ : m.findInitTag s₁.sid = some t) (h₂ : m.findInitTag s₂.sid = some t) :
    s₁ = s₂ := by
  rcases hInv.initWf s₁ hs₁ with ⟨_, ikB₁, _, _, tag₁?, hM₁, _, _, _, _, _, _, _, _, _, _, _, _, hTS₁⟩
  rcases hInv.initWf s₂ hs₂ with ⟨_, ikB₂, _, _, tag₂?, hM₂, _, _, _, _, _, _, _, _, _, _, _, _, hTS₂⟩
  rw [hInv.findInitTag_eq hM₁] at h₁; rw [hInv.findInitTag_eq hM₂] at h₂
  have hDh2Eq : P.x25519 s₁.ekASk ikB₁ = P.x25519 s₂.ekASk ikB₂ :=
    congrArg (fun x => x.2.1) ((hTS₁ t h₁).1.symm.trans (hTS₂ t h₂).1)
  have hEntryEq := mem_unique_of_map_nodup (hInv.initDh2Nodup hNoDh2) hM₁ hM₂ hDh2Eq
  exact mem_unique_of_map_nodup hInv.initSidNodup hs₁ hs₂ (congrArg Prod.fst hEntryEq)

theorem init_pKeys_inj {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoDh2 : m.badDh2 = false)
    {s₁ s₂ : ActiveInitSess S} (hs₁ : s₁ ∈ st.sessions) (hs₂ : s₂ ∈ st.sessions)
    (hPK : s₁.pKeys = s₂.pKeys) :
    s₁ = s₂ := by
  rcases hInv.initWf s₁ hs₁ with
    ⟨_, ikB₁, _, _, tag₁?, hM₁, _, hBase₁, _, _, hIk₁Len, hIk₁P8, ⟨skB, _, hSkBP8⟩, _, _, _, _, _, _⟩
  rcases hInv.initWf s₂ hs₂ with
    ⟨_, ikB₂, _, _, tag₂?, hM₂, _, hBase₂, _, _, hIk₂Len, hIk₂P8, _, _, _, _, _, _, _⟩
  have hDh2₁ : P.x25519 s₁.ekASk ikB₁ = P.x25519 skB s₁.pKeys.ekAPk := by
    rw [hP.x25519_pow8_congr s₁.ekASk ikB₁ (P.x25519Base skB) hIk₁Len (hP.x25519Base_len skB)
        (hIk₁P8.symm.trans hSkBP8), hP.x25519_comm, ← hBase₁]
  have hDh2₂ : P.x25519 s₂.ekASk ikB₂ = P.x25519 skB s₂.pKeys.ekAPk := by
    have hP8₂ : P.pow8 ikB₂ = P.pow8 (P.x25519Base skB) :=
      hIk₂P8.symm.trans ((congrArg ActivePKeys.peerIkP8 hPK).symm.trans hSkBP8)
    rw [hP.x25519_pow8_congr s₂.ekASk ikB₂ (P.x25519Base skB) hIk₂Len (hP.x25519Base_len skB) hP8₂,
      hP.x25519_comm, ← hBase₂]
  have hEntryEq := mem_unique_of_map_nodup (hInv.initDh2Nodup hNoDh2) hM₁ hM₂ (by rw [hDh2₁, hDh2₂, hPK])
  exact mem_unique_of_map_nodup hInv.initSidNodup hs₁ hs₂ (congrArg Prod.fst hEntryEq)

theorem resp_tag_inj {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m)
    {r₁ r₂ : ActiveRespSess S} (hr₁ : r₁ ∈ st.respSessions) (hr₂ : r₂ ∈ st.respSessions)
    {t : ActiveTag} (h₁ : m.findRespTag r₁.sid = some t) (h₂ : m.findRespTag r₂.sid = some t) :
    r₁ = r₂ := by
  rcases List.getElem_of_mem hr₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.getElem_of_mem hr₂ with ⟨i₂, hi₂, rfl⟩
  rcases hInv.respWf i₁ hi₁ with
    ⟨k₁, j₁, e₁, b₁, _, _, _, hM₁, hTr₁, hPr₁, _, hSpk₁, _, _, hEk₁Len, hCan₁, _, _, _, _, hTag₁⟩
  rcases hInv.respWf i₂ hi₂ with
    ⟨k₂, j₂, e₂, b₂, _, _, _, hM₂, hTr₂, hPr₂, _, hSpk₂, _, _, hEk₂Len, hCan₂, _, _, _, _, hTag₂⟩
  rw [hInv.findRespTag_eq hM₁] at h₁; rw [hInv.findRespTag_eq hM₂] at h₂
  cases hAF₁ : activeFirstSlot b₁.revSlots st.respSessions[i₁].pKeys.kemCt with
  | none => simp only [hAF₁] at hTag₁; rw [hTag₁] at h₁; cases h₁
  | some sl₁ =>
      cases hAF₂ : activeFirstSlot b₂.revSlots st.respSessions[i₂].pKeys.kemCt with
      | none => simp only [hAF₂] at hTag₂; rw [hTag₂] at h₂; cases h₂
      | some sl₂ =>
          simp only [hAF₁] at hTag₁; simp only [hAF₂] at hTag₂
          have ht₁ : ((b₁.bIdx, sl₁.sIdx), _) = t := Option.some.inj (hTag₁.1.symm.trans h₁)
          have ht₂ : ((b₂.bIdx, sl₂.sIdx), _) = t := Option.some.inj (hTag₂.1.symm.trans h₂)
          have hSpkEq := mem_unique_of_map_nodup hInv.spksBIdxNodup hSpk₁ hSpk₂
            (congrArg (fun x => x.1.1) (ht₁.trans ht₂.symm))
          have hkEq : k₁ = k₂ := congrArg (fun x => x.1.1) hSpkEq
          have hjEq : j₁ = j₂ := congrArg (fun x => x.1.2) hSpkEq
          subst hkEq; subst hjEq
          have hPrEq := mem_unique_of_map_nodup hInv.prinsNodup hPr₁ hPr₂ rfl
          injection hPrEq with _ heEq; subst heEq
          have hDh2Eq : P.x25519 e₁.secIKA0 st.respSessions[i₁].pKeys.ekAPk =
              P.x25519 e₁.secIKA0 st.respSessions[i₂].pKeys.ekAPk :=
            congrArg (fun x => x.2.2.1) (ht₁.trans ht₂.symm)
          have hEkEq := hP.canon_pow8_inj _ _ hCan₁ hCan₂
            (hP.x25519_inj_pow8 e₁.secIKA0 _ _ (hInv.prinsWf (k₁, e₁) hPr₁).1 hEk₁Len hEk₂Len hDh2Eq)
          have hi₁' : i₁ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₁
          have hi₂' : i₂ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₂
          have hIdxEq : i₁ = i₂ := congrArg Fin.val
            ((List.nodup_iff_injective_getElem.mp hInv.seenTriplesNodup)
              (a₁ := ⟨i₁, hi₁'⟩) (a₂ := ⟨i₂, hi₂'⟩) (by dsimp only; rw [hTr₁, hTr₂, hEkEq]))
          subst hIdxEq; rfl

theorem resp_pKeys_inj {S : Setup} {P : Primitives} {M_send : Nat}
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {r₁ r₂ : ActiveRespSess S} (hr₁ : r₁ ∈ st.respSessions) (hr₂ : r₂ ∈ st.respSessions)
    (hPK : r₁.pKeys = r₂.pKeys) :
    r₁ = r₂ := by
  rcases List.getElem_of_mem hr₁ with ⟨i₁, hi₁, rfl⟩
  rcases List.getElem_of_mem hr₂ with ⟨i₂, hi₂, rfl⟩
  rcases hInv.respWf i₁ hi₁ with ⟨k₁, j₁, _, b₁, _, _, _, _, hTr₁, _, _, hSpk₁, _, hPq₁, _, _, _, _, _, _, _⟩
  rcases hInv.respWf i₂ hi₂ with ⟨k₂, j₂, _, b₂, _, _, _, _, hTr₂, _, _, hSpk₂, _, hPq₂, _, _, _, _, _, _, _⟩
  have hSpkEq := mem_unique_of_map_nodup (hInv.spksPqPkNodup hNoPk) hSpk₁ hSpk₂
    (hPq₁.symm.trans ((congrArg ActivePKeys.peerPqspk hPK).trans hPq₂))
  have hkEq : k₁ = k₂ := congrArg (fun x => x.1.1) hSpkEq
  have hjEq : j₁ = j₂ := congrArg (fun x => x.1.2) hSpkEq
  have hEkEq := congrArg ActivePKeys.ekAPk hPK
  have hi₁' : i₁ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₁
  have hi₂' : i₂ < st.seenTriples.length := by rw [hInv.seenTriplesLen]; exact hi₂
  have hIdxEq : i₁ = i₂ := congrArg Fin.val
    ((List.nodup_iff_injective_getElem.mp hInv.seenTriplesNodup)
      (a₁ := ⟨i₁, hi₁'⟩) (a₂ := ⟨i₂, hi₂'⟩) (by dsimp only; rw [hTr₁, hTr₂, hkEq, hjEq, hEkEq]))
  subst hIdxEq; rfl

theorem forward_partner_tag_of_tag {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions)
    {r : ActiveRespSess S} (hr : r ∈ st.respSessions)
    (hPart : s.pKeys = r.pKeys)
    {t : ActiveTag} (hSt : m.findInitTag s.sid = some t) :
    m.findRespTag r.sid = some t := by
  rcases hInv.initWf s hs with
    ⟨ikASk, ikB, spkB, opkB?, tagS?, hMS, _, hEkBase, _, hIkAP8, hIkBLen, hIkBP8,
      _, hSpkBLen, hSpkBP8, hOpkBP8, hOpkBLen, _, hTS⟩
  rw [hInv.findInitTag_eq hMS] at hSt
  obtain ⟨hT2, ⟨kjS, bS, slS, hBS, hBI, hPqS, hAFS, hSlS⟩, _⟩ := hTS t hSt
  rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
  rcases hInv.respWf i hi with
    ⟨kR, jR, eR, bR, ikAR, opkSkR?, _, hMR, _, hPrR, hPIkR, hSpkR, hPSpkR, hPqR,
      _, _, hIkARLen, hIkARP8, hOpkRP8, _, hTR⟩
  have hBReq := mem_unique_of_map_nodup (hInv.spksPqPkNodup hNoPk) hBS hSpkR
    (hPqS.symm.trans ((congrArg ActivePKeys.peerPqspk hPart).trans hPqR))
  injection hBReq with _ hbEq; subst hbEq
  rw [congrArg ActivePKeys.kemCt hPart] at hAFS
  simp only [hAFS] at hTR
  rw [hInv.findRespTag_eq hMR, hTR.1]
  have hPrWf := hInv.prinsWf (kR, eR) hPrR
  have hSpkWf := hInv.spksWf ((kR, jR), bS) hSpkR
  have hEkEq : P.x25519Base s.ekASk = st.respSessions[i].pKeys.ekAPk :=
    hEkBase.symm.trans (congrArg ActivePKeys.ekAPk hPart)
  have hP8Spk : P.pow8 spkB = P.pow8 (P.x25519Base bS.spkSk) :=
    hSpkBP8.symm.trans ((congrArg ActivePKeys.peerSpkP8 hPart).trans
      (hPSpkR.trans (hSpkWf.2.2.2.1.trans (congrArg P.pow8 hSpkWf.2.2.1))))
  have hDh1 : P.x25519 bS.spkSk ikAR = P.x25519 ikASk spkB := by
    have hP8IkA : P.pow8 ikAR = P.pow8 (P.x25519Base ikASk) :=
      hIkARP8.symm.trans ((congrArg ActivePKeys.ikAP8 hPart).symm.trans hIkAP8)
    rw [hP.x25519_pow8_congr bS.spkSk ikAR (P.x25519Base ikASk) hIkARLen (hP.x25519Base_len ikASk) hP8IkA,
      hP.x25519_comm,
      hP.x25519_pow8_congr ikASk (P.x25519Base bS.spkSk) spkB (hP.x25519Base_len bS.spkSk) hSpkBLen hP8Spk.symm]
  have hDh2 : P.x25519 eR.secIKA0 st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk ikB := by
    have hP8IkB : P.pow8 ikB = P.pow8 (P.x25519Base eR.secIKA0) :=
      hIkBP8.symm.trans ((congrArg ActivePKeys.peerIkP8 hPart).trans
        (hPIkR.trans (hPrWf.2.2.trans (congrArg P.pow8 hPrWf.2.1))))
    rw [← hEkEq, hP.x25519_comm,
      hP.x25519_pow8_congr s.ekASk (P.x25519Base eR.secIKA0) ikB (hP.x25519Base_len eR.secIKA0) hIkBLen hP8IkB.symm]
  have hDh3 : P.x25519 bS.spkSk st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk spkB := by
    rw [← hEkEq, hP.x25519_comm,
      hP.x25519_pow8_congr s.ekASk (P.x25519Base bS.spkSk) spkB (hP.x25519Base_len bS.spkSk) hSpkBLen hP8Spk.symm]
  have hDh4 : (opkSkR?.map fun sk => P.x25519 sk st.respSessions[i].pKeys.ekAPk) =
      opkB?.map (P.x25519 s.ekASk) := by
    have hOpkEq : opkB?.map P.pow8 = opkSkR?.map fun sk => P.pow8 (P.x25519Base sk) :=
      hOpkBP8.symm.trans ((congrArg ActivePKeys.peerOpkP8? hPart).trans hOpkRP8)
    cases opkB? with
    | none => cases opkSkR? <;> simp_all
    | some opk =>
        cases opkSkR? with
        | none => simp at hOpkEq
        | some opkSk =>
            simp only [Option.map_some, Option.some.injEq] at hOpkEq ⊢
            rw [← hEkEq, hP.x25519_comm,
              hP.x25519_pow8_congr s.ekASk (P.x25519Base opkSk) opk (hP.x25519Base_len opkSk)
                (hOpkBLen opk rfl) hOpkEq.symm]
  congr 1; rcases t with ⟨⟨b0, s0⟩, d0⟩
  simp only [Prod.mk.injEq] at hT2 ⊢
  exact ⟨⟨hBI, hSlS⟩, by rw [hT2, hDh1, hDh2, hDh3, hDh4]⟩

theorem forward_partner_tag {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions) (hPq : s.pqspkHon = true)
    {r : ActiveRespSess S} (hr : r ∈ st.respSessions)
    (hPart : s.pKeys = r.pKeys) :
    ∃ t, m.findInitTag s.sid = some t ∧ m.findRespTag r.sid = some t := by
  obtain ⟨t, ht⟩ := init_tag_isSome_of_pqspkHon hInv hs hPq
  exact ⟨t, ht, forward_partner_tag_of_tag hP hInv hNoPk hs hr hPart ht⟩

theorem backward_partner_tag {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hNoPk : m.badPk = false)
    {s : ActiveInitSess S} (hs : s ∈ st.sessions) (hPq : s.pqspkHon = true)
    {r : ActiveRespSess S} (hr : r ∈ st.respSessions)
    {t : ActiveTag} (hSt : m.findInitTag s.sid = some t) (hRt : m.findRespTag r.sid = some t) :
    s.pKeys = r.pKeys := by
  rcases hInv.initWf s hs with
    ⟨ikASk, ikB, spkB, opkB?, _, hMS, hEkLen, hEkBase, _, hIkAP8, hIkBLen, hIkBP8,
      _, hSpkBLen, hSpkBP8, hOpkBP8, hOpkBLen, hHon, hTS⟩
  rw [hInv.findInitTag_eq hMS] at hSt
  obtain ⟨kS, jS, eS, bSHon, hPrS, hPIkS, hSpkSHon, hPqSHon, _⟩ := hHon hPq
  obtain ⟨hT2, ⟨kjS, bS, slS, hBS, hBI, hPqS, hAFS, hSlS⟩, _⟩ := hTS t hSt
  rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
  rcases hInv.respWf i hi with
    ⟨kR, jR, eR, bR, ikAR, opkSkR?, _, hMR, _, hPrR, hPIkR, hSpkR, hPSpkR, hPqR,
      hEkRLen, hCanR, hIkARLen, hIkARP8, hOpkRP8, _, hTR⟩
  rw [hInv.findRespTag_eq hMR] at hRt
  cases hAFR : activeFirstSlot bR.revSlots st.respSessions[i].pKeys.kemCt with
  | none => simp only [hAFR] at hTR; rw [hTR] at hRt; cases hRt
  | some slR =>
      simp only [hAFR] at hTR
      have htR : ((bR.bIdx, slR.sIdx), _) = t := Option.some.inj (hTR.1.symm.trans hRt)
      have hBEq := mem_unique_of_map_nodup hInv.spksBIdxNodup hBS hSpkR
        (hBI.trans (congrArg (fun x => x.1.1) htR).symm)
      injection hBEq with _ hbEq; subst hbEq
      have hPeerPq : s.pKeys.peerPqspk = st.respSessions[i].pKeys.peerPqspk := hPqS.trans hPqR.symm
      have hHonEq := mem_unique_of_map_nodup (hInv.spksPqPkNodup hNoPk) hSpkSHon hSpkR
        (hPqSHon.symm.trans hPqS)
      have hkEq : kS = kR := congrArg (fun x => x.1.1) hHonEq; subst hkEq
      have hPrEq := mem_unique_of_map_nodup hInv.prinsNodup hPrS hPrR rfl
      injection hPrEq with _ heEq; subst heEq
      have hPeerIk : s.pKeys.peerIkP8 = st.respSessions[i].pKeys.peerIkP8 := hPIkS.trans hPIkR.symm
      have hSpkWf := hInv.spksWf ((kS, jR), bS) hSpkR
      have hSlNd : (bS.revSlots.map (·.sIdx)).Nodup := by
        rw [hSpkWf.2.2.2.2.1]; exact List.nodup_reverse.mpr List.nodup_range
      have hSlEq := mem_unique_of_map_nodup hSlNd
        (List.mem_reverse.mp (List.mem_of_find?_eq_some hAFS))
        (List.mem_reverse.mp (List.mem_of_find?_eq_some hAFR))
        (hSlS.trans (congrArg (fun x => x.1.2) htR).symm)
      have hKemCt : s.pKeys.kemCt = st.respSessions[i].pKeys.kemCt := by
        unfold activeFirstSlot at hAFS hAFR
        have hCtS : s.pKeys.kemCt = slS.ct := by simpa using List.find?_some hAFS
        have hCtR : st.respSessions[i].pKeys.kemCt = slR.ct := by simpa using List.find?_some hAFR
        exact hCtS.trans ((congrArg ActiveKemSlot.ct hSlEq).trans hCtR.symm)
      have hDhEq := (congrArg Prod.snd htR).trans hT2
      have hDh1Eq : P.x25519 bS.spkSk ikAR = P.x25519 ikASk spkB := congrArg Prod.fst hDhEq
      have hDh2Eq : P.x25519 eS.secIKA0 st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk ikB :=
        congrArg (fun x => x.2.1) hDhEq
      have hDh3Eq : P.x25519 bS.spkSk st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk spkB :=
        congrArg (fun x => x.2.2.1) hDhEq
      have hDh4Eq : (opkSkR?.map fun sk => P.x25519 sk st.respSessions[i].pKeys.ekAPk) =
          opkB?.map (P.x25519 s.ekASk) := congrArg (fun x => x.2.2.2) hDhEq
      have hPrWf := hInv.prinsWf (kS, eS) hPrR
      have hIkBP8' : P.pow8 ikB = P.pow8 (P.x25519Base eS.secIKA0) :=
        hIkBP8.symm.trans (hPIkS.trans (hPrWf.2.2.trans (congrArg P.pow8 hPrWf.2.1)))
      have hDh2S : P.x25519 s.ekASk ikB = P.x25519 eS.secIKA0 s.pKeys.ekAPk := by
        rw [hP.x25519_pow8_congr s.ekASk ikB (P.x25519Base eS.secIKA0) hIkBLen (hP.x25519Base_len eS.secIKA0) hIkBP8',
          hP.x25519_comm, ← hEkBase]
      have hEkAPk : s.pKeys.ekAPk = st.respSessions[i].pKeys.ekAPk :=
        hP.canon_pow8_inj _ _ (hEkBase ▸ hP.canon_base s.ekASk) hCanR
          (hP.x25519_inj_pow8 eS.secIKA0 s.pKeys.ekAPk st.respSessions[i].pKeys.ekAPk
            hPrWf.1 (hEkBase ▸ hP.x25519Base_len s.ekASk) hEkRLen (hDh2S.symm.trans hDh2Eq.symm))
      have hDh3R : P.x25519 bS.spkSk st.respSessions[i].pKeys.ekAPk = P.x25519 s.ekASk (P.x25519Base bS.spkSk) := by
        rw [← hEkAPk, hEkBase, hP.x25519_comm]
      have hSpkP8Eq := hP.x25519_inj_pow8 s.ekASk spkB (P.x25519Base bS.spkSk)
        hEkLen hSpkBLen (hP.x25519Base_len bS.spkSk) (hDh3Eq.symm.trans hDh3R)
      have hPeerSpk : s.pKeys.peerSpkP8 = st.respSessions[i].pKeys.peerSpkP8 :=
        hSpkBP8.trans (hSpkP8Eq.trans ((congrArg P.pow8 hSpkWf.2.2.1.symm).trans
          (hSpkWf.2.2.2.1.symm.trans hPSpkR.symm)))
      have hDh1S : P.x25519 ikASk spkB = P.x25519 bS.spkSk (P.x25519Base ikASk) := by
        rw [hP.x25519_pow8_congr ikASk spkB (P.x25519Base bS.spkSk) hSpkBLen (hP.x25519Base_len bS.spkSk) hSpkP8Eq,
          hP.x25519_comm]
      have hIkA : s.pKeys.ikAP8 = st.respSessions[i].pKeys.ikAP8 :=
        hIkAP8.trans ((hP.x25519_inj_pow8 bS.spkSk (P.x25519Base ikASk) ikAR
          hSpkWf.2.1 (hP.x25519Base_len ikASk) hIkARLen (hDh1S.symm.trans hDh1Eq.symm)).trans hIkARP8.symm)
      have hPeerOpk : s.pKeys.peerOpkP8? = st.respSessions[i].pKeys.peerOpkP8? := by
        rw [hOpkBP8, hOpkRP8]
        cases opkB? with
        | none => cases opkSkR? <;> simp_all
        | some opk =>
            cases opkSkR? with
            | none => simp at hDh4Eq
            | some opkSk =>
                simp only [Option.map_some, Option.some.injEq] at hDh4Eq ⊢
                have hDh4R : P.x25519 opkSk st.respSessions[i].pKeys.ekAPk =
                    P.x25519 s.ekASk (P.x25519Base opkSk) := by rw [← hEkAPk, hEkBase, hP.x25519_comm]
                exact hP.x25519_inj_pow8 s.ekASk opk (P.x25519Base opkSk) hEkLen
                  (hOpkBLen opk rfl) (hP.x25519Base_len opkSk) (hDh4Eq.symm.trans hDh4R)
      cases h1 : s.pKeys; cases h2 : st.respSessions[i].pKeys
      simp only [h1, h2] at hIkA hPeerIk hPeerSpk hPeerOpk hEkAPk hPeerPq hKemCt
      congr

/-! ## §6. Unconditionally Monotone Early-Abort Predicate `isDeadRich` -/

/-- Unconditionally monotone early-abort predicate on `(ActiveCoreState S, Hop4Meta S)`.
Catches `badPk`, `badDh2`, any tested session that violates HNDL freshness, or any tag/partner
overlap between a tested session and a revealed/unfresh session. -/
@[expose] def isDeadRich {S : Setup} (st : ActiveCoreState S) (m : Hop4Meta S) : Bool :=
  m.badPk || m.badDh2 ||
  st.sessions.any (fun s =>
    s.tested &&
      (!(s.fresh && s.pqspkHon && !s.revealed) ||
       (m.findInitTag s.sid).isNone ||
       st.respSessions.any (fun r =>
         ((m.findRespTag r.sid == m.findInitTag s.sid) || (s.pKeys == r.pKeys)) &&
           (r.revealed || !r.senderHon)))) ||
  st.respSessions.any (fun r =>
    r.tested &&
      (!(!r.revealed && r.senderHon) ||
       (m.findRespTag r.sid).isNone ||
       st.sessions.any (fun s =>
         ((m.findInitTag s.sid == m.findRespTag r.sid) || (s.pKeys == r.pKeys)) &&
           (s.revealed || !s.fresh || !s.pqspkHon))))

theorem isDeadRich_empty {S : Setup} (secb : Bool) :
    isDeadRich (ActiveCoreState.empty S secb) (Hop4Meta.empty S) = false := rfl

private theorem isDeadRich_mono_of_step {S : Setup}
    {st st' : ActiveCoreState S} {m m' : Hop4Meta S}
    (hPk : m.badPk = true → m'.badPk = true)
    (hDh2 : m.badDh2 = true → m'.badDh2 = true)
    (hInit : ∀ s ∈ st.sessions, ∃ s' ∈ st'.sessions,
      s'.sid = s.sid ∧ s'.fresh = s.fresh ∧ s'.pqspkHon = s.pqspkHon ∧ s'.pKeys = s.pKeys ∧
      (s.tested = true → s'.tested = true) ∧ (s.revealed = true → s'.revealed = true) ∧
      m'.findInitTag s'.sid = m.findInitTag s.sid)
    (hResp : ∀ r ∈ st.respSessions, ∃ r' ∈ st'.respSessions,
      r'.sid = r.sid ∧ r'.senderHon = r.senderHon ∧ r'.pKeys = r.pKeys ∧
      (r.tested = true → r'.tested = true) ∧ (r.revealed = true → r'.revealed = true) ∧
      m'.findRespTag r'.sid = m.findRespTag r.sid)
    (hDead : isDeadRich st m = true) :
    isDeadRich st' m' = true := by
  unfold isDeadRich at hDead ⊢
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hDead ⊢
  rcases hDead with ((hB1 | hB2) | ⟨s, hs, hST, hSBad⟩) | ⟨r, hr, hRT, hRBad⟩
  · exact Or.inl (Or.inl (Or.inl (hPk hB1)))
  · exact Or.inl (Or.inl (Or.inr (hDh2 hB2)))
  · obtain ⟨s', hs', _, hFr, hPq, hPK, hT', hRev', hTag'⟩ := hInit s hs
    refine Or.inl (Or.inr ⟨s', hs', hT' hST, ?_⟩)
    rcases hSBad with (hF | hNone) | ⟨r, hr, hMatch, hR⟩
    · left; left; rw [hFr, hPq]
      cases hSR : s.revealed with
      | true => simp [hRev' hSR]
      | false => cases hSR' : s'.revealed <;> simp_all
    · left; right; rw [hTag']; exact hNone
    · right; obtain ⟨r', hr', _, hSH, hRPK, _, hRRev', hRTag'⟩ := hResp r hr
      exact ⟨r', hr', by rw [hRTag', hTag', hPK, hRPK]; exact hMatch,
        hR.elim (Or.inl ∘ hRRev') (fun h => Or.inr (hSH ▸ h))⟩
  · obtain ⟨r', hr', _, hSH, hRPK, hT', hRev', hTag'⟩ := hResp r hr
    refine Or.inr ⟨r', hr', hT' hRT, ?_⟩
    rcases hRBad with (hF | hNone) | ⟨s, hs, hMatch, hS⟩
    · left; left; rw [hSH]
      cases hRR : r.revealed with
      | true => simp [hRev' hRR]
      | false => cases hRR' : r'.revealed <;> simp_all
    · left; right; rw [hTag']; exact hNone
    · right; obtain ⟨s', hs', _, hFr, hPq, hSPK, _, hSRev', hSTag'⟩ := hInit s hs
      exact ⟨s', hs', by rw [hSTag', hTag', hSPK, hRPK]; exact hMatch,
        hS.elim (fun h => h.elim (Or.inl ∘ Or.inl ∘ hSRev') (fun h => Or.inl (Or.inr (hFr ▸ h))))
          (fun h => Or.inr (hPq ▸ h))⟩

/-- `isDeadRich` is unconditionally monotone across every step of `activePrfRichStep` (under `RichInv`). -/
theorem isDeadRich_mono {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P) (roMode allowRevealDh : Bool)
    (q : KeyIndQuery S) (st : ActiveCoreState S) (m : Hop4Meta S)
    (hInv : RichInv P M_send st m)
    (p : (KeyIndResponse × ActiveCoreState S) × Hop4Meta S)
    (hp : p ∈ support ((activePrfRichStep P M_send roMode allowRevealDh q st).run m))
    (hDead : isDeadRich st m = true) :
    isDeadRich p.1.2 p.2 = true := by
  have ⟨_, hD⟩ := richStep_preserves hP roMode allowRevealDh q st m hInv p hp
  exact isDeadRich_mono_of_step hD.badPkMono hD.badDh2Mono hD.initMono hD.respMono hDead

/-- Soundness of early abort: if `isDeadRich st m = true` under `RichInv`, then either
`m.badPk = true`, or `m.badDh2 = true`, or `activeAllTestedClean hybridCheck st = false`. -/
theorem isDeadRich_imp_bad_or_unclean {S : Setup} {P : Primitives} {M_send : Nat}
    (hP : CryptoWellFormedPrimitivesδ P)
    {st : ActiveCoreState S} {m : Hop4Meta S}
    (hInv : RichInv P M_send st m) (hybridCheck : Bool)
    (hDead : isDeadRich st m = true) :
    m.badPk = true ∨ m.badDh2 = true ∨ activeAllTestedClean hybridCheck st = false := by
  by_cases hPk : m.badPk = true
  · exact Or.inl hPk
  by_cases hDh2 : m.badDh2 = true
  · exact Or.inr (Or.inl hDh2)
  right; right
  have hNoPk : m.badPk = false := Bool.eq_false_iff.mpr hPk
  have hNoDh2 : m.badDh2 = false := Bool.eq_false_iff.mpr hDh2
  by_contra hCleanNe
  have hClean : activeAllTestedClean hybridCheck st = true := Bool.eq_true_of_not_eq_false hCleanNe
  have hHndlClean : activeAllTestedCleanMode false st = true := by
    unfold activeAllTestedClean at hClean
    cases hybridCheck
    · exact hClean
    · exact (Bool.and_eq_true _ _ |>.mp hClean).2
  unfold activeAllTestedCleanMode at hHndlClean
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_false_iff, Bool.not_eq_false'] at hHndlClean
  rcases hHndlClean with ⟨hInitOk, hRespOk⟩
  unfold isDeadRich at hDead
  simp only [hNoPk, hNoDh2, Bool.false_or, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at hDead
  rcases hDead with ⟨s, hs, hST, hSBad⟩ | ⟨r, hr, hRT, hRBad⟩
  · have hSOk := hInitOk s hs
    have hFr : s.fresh = true := by cases h : s.fresh <;> first | rfl | exact absurd ⟨hST, Or.inl (Or.inl (Or.inl h))⟩ hSOk
    have hPq : s.pqspkHon = true := by cases h : s.pqspkHon <;> first | rfl | exact absurd ⟨hST, Or.inl (Or.inl (Or.inr h))⟩ hSOk
    have hNotRev : s.revealed = false := by cases h : s.revealed <;> first | rfl | exact absurd ⟨hST, Or.inl (Or.inr h)⟩ hSOk
    have hNoBadR : ∀ r ∈ st.respSessions, (s.pKeys == r.pKeys && !(r.senderHon && !r.revealed)) = false := by
      have hA : (st.respSessions.any fun r => s.pKeys == r.pKeys && !(r.senderHon && !r.revealed)) = false := by
        cases h : st.respSessions.any fun r => s.pKeys == r.pKeys && !(r.senderHon && !r.revealed) <;>
          first | rfl | exact absurd ⟨hST, Or.inr h⟩ hSOk
      exact fun r hr => Bool.eq_false_iff.mpr (List.any_eq_false.mp hA r hr)
    rcases hSBad with (hF | hNone) | ⟨r, hr, hMatch, hR⟩
    · simp [hFr, hPq, hNotRev] at hF
    · obtain ⟨t, ht⟩ := init_tag_isSome_of_pqspkHon hInv hs hPq; rw [ht] at hNone; simp at hNone
    · have hPart : s.pKeys = r.pKeys := by
        simp only [beq_iff_eq] at hMatch
        rcases hMatch with hTagEq | hPKEq
        · obtain ⟨t, ht⟩ := init_tag_isSome_of_pqspkHon hInv hs hPq
          exact backward_partner_tag hP hInv hNoPk hs hPq hr ht (hTagEq.trans ht)
        · exact hPKEq
      have hROk := hNoBadR r hr
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, Bool.not_eq_true'] at hROk
      rcases hROk with hNe | ⟨hSH, hNR⟩
      · exact absurd (beq_iff_eq.mpr hPart) (by simp [hNe])
      · rcases hR with hRv | hNsh <;> simp_all
  · have hROk := hRespOk r hr
    have hNotRev : r.revealed = false := by cases h : r.revealed <;> first | rfl | exact absurd ⟨hRT, Or.inl (Or.inl h)⟩ hROk
    have hSH : r.senderHon = true := by cases h : r.senderHon <;> first | rfl | exact absurd ⟨hRT, Or.inl (Or.inr h)⟩ hROk
    have hPartOk : (if (st.sessions.any fun s => s.pKeys == r.pKeys) = true then
        !st.sessions.any fun s => s.pKeys == r.pKeys && !(!s.revealed && (s.fresh && s.pqspkHon))
      else false) = true := by
      cases h : (if (st.sessions.any fun s => s.pKeys == r.pKeys) = true then
          !st.sessions.any fun s => s.pKeys == r.pKeys && !(!s.revealed && (s.fresh && s.pqspkHon))
        else false) <;> first | rfl | exact absurd ⟨hRT, Or.inr h⟩ hROk
    cases hExS : st.sessions.any fun s => s.pKeys == r.pKeys with
    | false => simp [hExS] at hPartOk
    | true =>
        simp only [hExS, ↓reduceIte, Bool.not_eq_true', List.any_eq_false] at hPartOk
        obtain ⟨s₀, hs₀, hPK₀⟩ := List.any_eq_true.mp hExS
        have hSExtract : ∀ s ∈ st.sessions, s.pKeys = r.pKeys →
            s.revealed = false ∧ s.fresh = true ∧ s.pqspkHon = true := fun s hs hPK => by
          have hSk := hPartOk s hs
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
            Bool.and_eq_false_iff, Bool.not_eq_false'] at hSk
          refine ⟨by cases h : s.revealed <;> first | rfl | exact absurd ⟨hPK, Or.inl h⟩ hSk,
            by cases h : s.fresh <;> first | rfl | exact absurd ⟨hPK, Or.inr (Or.inl h)⟩ hSk,
            by cases h : s.pqspkHon <;> first | rfl | exact absurd ⟨hPK, Or.inr (Or.inr h)⟩ hSk⟩
        obtain ⟨hS₀NR, hS₀Fr, hS₀Pq⟩ := hSExtract s₀ hs₀ (beq_iff_eq.mp hPK₀)
        obtain ⟨t₀, ht₀S, ht₀R⟩ := forward_partner_tag hP hInv hNoPk hs₀ hS₀Pq hr (beq_iff_eq.mp hPK₀)
        rcases hRBad with (hF | hNone) | ⟨s, hs, hMatch, hS⟩
        · simp [hNotRev, hSH] at hF
        · rw [ht₀R] at hNone; simp at hNone
        · simp only [beq_iff_eq] at hMatch
          rcases hMatch with hTagEq | hPKEq
          · have hsEq := init_tag_inj hInv hNoDh2 hs hs₀ (hTagEq.trans ht₀R) ht₀S
            subst hsEq; rcases hS with (hRv | hNf) | hNp <;> simp_all
          · obtain ⟨hSNR, hSFr, hSPq⟩ := hSExtract s hs hPKEq
            rcases hS with (hRv | hNf) | hNp <;> simp_all

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHops4Base
