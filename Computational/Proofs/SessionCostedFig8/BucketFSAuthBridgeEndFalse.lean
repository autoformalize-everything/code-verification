/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.SM.Theorem1.Lemma17Aux
import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# Shallow `la = false` Ideal-Cutoff Hoare Proof for `redFSAuthMultiBucket`

Defines `FSFalseSemantics`, slot-to-epoch invariants (`WinSafe`, `SessBound`, `EngineWF`,
`SlotSync`, `ForgedInv`, `MainInv`, `ActiveInv`, `FalseInv`), per-query active/frozen step
preservation (`send`, `deliver`, `inject`, `reveal`), and `redFSAuthMultiBucket_false_hoare`.-/

namespace Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeEndFalse

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme)
open _root_.CryptoGames.SM (Pos Record RecvResult GameState ltOpt healedBy maxOpt
  lastLeakGuessAdmissible authLosingConditionsAvoided MakesAtMostQueries)
open _root_.CryptoGames.SM.Construction (PartyState SchemeAdversary Header healEpoch
  FSMultiSpec FSMultiBook mkParties sampleT)
open _root_.CryptoGames.SM.Engine (VP Ctx TComp EState liftH abortE commitE
  vSend vRecv deliverE injectE)
open _root_.CryptoGames.SM.Thm1L17 (le_maxOpt_left le_maxOpt_right max?_cons_of_forall_le
  not_healedBy_leak senderOf_eq_of_sendsIn sendsIn_of_sendsIn_add_one_eq_false)
open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuth (postLeak bucketAuthCfg)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthShallowBase (
  FSMultiBucketAuthState FSMultiBucketAuthEState liftFSMultiBucket lookupMultiBucketF
  regSessMultiBucket regSessOptMultiBucket validGuessBucketParAuth rootFSMultiBucketAuth
  isHonestHdrMultiBucket hooksFSMultiBucketAuth initFSMultiBucketAuth implFSMultiBucketAuth
  redFSAuthMultiBucket)

/-! ## 1. `la = false` Ideal-Cutoff Semantics & Slot Decoding -/

structure FSFalseSemantics (SS RS T M C : Type) where
  H : ∀ {α : Type},
    ((ℕ → ℕ) → (ℕ → Option ℕ) → Prop) →
    (α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop) →
    OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α → Prop
  pure : ∀ {α : Type} {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {Post : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} (a : α),
    (∀ ns sc, Pre ns sc → Post a ns sc) → H Pre Post (Pure.pure a)
  conseq : ∀ {α : Type} {Pre₁ Pre₂ : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {Post₁ Post₂ : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {x : OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α},
    H Pre₁ Post₁ x →
    (∀ ns sc, Pre₂ ns sc → Pre₁ ns sc) →
    (∀ a ns sc, Post₁ a ns sc → Post₂ a ns sc) →
    H Pre₂ Post₂ x
  bind : ∀ {α β : Type} {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {Mid : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {Post : β → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {x : OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α}
    {f : α → OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) β},
    H Pre Mid x → (∀ a, H (Mid a) Post (f a)) → H Pre Post (x >>= f)
  coin : ∀ (n : unifSpec.Domain) {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop},
    H Pre (fun _ ns sc => Pre ns sc)
      (liftM (OracleSpec.query (spec := unifSpec + FSMultiSpec SS RS T M (ℕ × C)) (.inl n)))
  tr : ∀ {RSt K I : Type} (sIdx : ℕ) (hdr : Header T) (m : M)
    (hs : FSMultiBucketAuthState T RSt K I (ℕ × C))
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop},
    H Pre
      (fun (out : Option (ℕ × C) × FSMultiBucketAuthState T RSt K I (ℕ × C)) ns' sc' =>
        out.2 = hs ∧ ∃ ns sc, Pre ns sc ∧ sc' = sc ∧
        ((out.1 = none ∧ ns' = ns) ∨
         (∃ ct, out.1 = some (ns sIdx + 1, ct) ∧ ns' = Function.update ns sIdx (ns sIdx + 1))))
      ((liftFSMultiBucket sIdx (_root_.CryptoGames.FSAEAD.transmitQuery
          (SenderState := SS) (ReceiverState := RS) hdr m)).run hs)
  cs : ∀ {RSt K I : Type} (sIdx : ℕ)
    (hs : FSMultiBucketAuthState T RSt K I (ℕ × C))
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop},
    H Pre
      (fun (out : Option SS × FSMultiBucketAuthState T RSt K I (ℕ × C)) ns' sc' =>
        out.2 = hs ∧ ∃ ns sc, Pre ns sc ∧ ns' = ns ∧
        ((out.1 = none ∧ sc' = sc) ∨
         (∃ w, out.1 = some w ∧
           sc' = Function.update sc sIdx (some ((sc sIdx).getD (ns sIdx))))))
      ((liftFSMultiBucket sIdx (_root_.CryptoGames.FSAEAD.corruptSenderQuery
          (ReceiverState := RS) (AssocData := Header T) (Message := M)
          (Ciphertext := ℕ × C))).run hs)
  dl : ∀ {RSt K I : Type} (sIdx : ℕ) (hdr : Header T) (e : ℕ × C)
    (hs : FSMultiBucketAuthState T RSt K I (ℕ × C))
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop},
    H Pre
      (fun (out : Option (_root_.CryptoGames.FSAEAD.ReceiveResult M) ×
          FSMultiBucketAuthState T RSt K I (ℕ × C)) ns' sc' =>
        out.2 = hs ∧ Pre ns' sc' ∧
        (∀ i mo', out.1 = some (.accepted i mo') → i = e.1))
      ((liftFSMultiBucket sIdx (_root_.CryptoGames.FSAEAD.deliverQuery
          (SenderState := SS) (ReceiverState := RS) hdr e)).run hs)
  ij : ∀ {RSt K I : Type} (sIdx : ℕ) (hdr : Header T) (e : ℕ × C)
    (hs : FSMultiBucketAuthState T RSt K I (ℕ × C))
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop},
    H Pre
      (fun (out : Option (_root_.CryptoGames.FSAEAD.ReceiveResult M) ×
          FSMultiBucketAuthState T RSt K I (ℕ × C)) ns' sc' =>
        out.2 = hs ∧ Pre ns' sc' ∧
        (∀ i mo', out.1 = some (.accepted i mo') → i = e.1) ∧
        ((∀ c, sc' sIdx = some c → e.1 ≤ c) → ∀ i mo', out.1 ≠ some (.accepted i mo')))
      ((liftFSMultiBucket sIdx (_root_.CryptoGames.FSAEAD.injectQuery
          (SenderState := SS) (ReceiverState := RS) hdr e)).run hs)
  and_prop : ∀ {α : Type} (P : Prop)
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {Post : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {x : OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α},
    (P → H Pre Post x) → H (fun ns sc => P ∧ Pre ns sc) Post x

section FalseCore

set_option linter.unusedSimpArgs false

private theorem FSFalseSemantics.exfalso {SS RS T M C : Type} (S : FSFalseSemantics SS RS T M C)
    {α : Type} {Post : α → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    {x : OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C)) α} :
    S.H (fun _ _ => False) Post x :=
  S.conseq (S.and_prop False (fun h => nomatch h) (Pre := fun _ _ => True))
    (fun _ _ h => ⟨h, trivial⟩) (fun _ _ _ h => h)

private def slotEpoch (L : ℕ) (gMain : Bool) (tL : Option ℕ) (sIdx : ℕ) : ℕ :=
  (if gMain then sIdx else sIdx - 1) / L + healEpoch tL

private abbrev slotOf (q : ℕ) (tL : Option ℕ) (τ : ℕ) : ℕ :=
  (q + 1) * (τ - healEpoch tL)

private theorem healEpoch_le_of_validGuess {tL : Option ℕ} {par : Bool} {t0 : ℕ}
    (hv : validGuessBucketParAuth 1 tL par t0 = true) : healEpoch tL ≤ t0 := by
  simp only [validGuessBucketParAuth, lastLeakGuessAdmissible, Bool.and_eq_true] at hv
  cases tL with
  | none => simp [healEpoch]
  | some l => have h1 := hv.1; simp [healedBy, healEpoch] at h1 ⊢; omega

private theorem slotOf_inj {q : ℕ} {tL : Option ℕ} {τ₁ τ₂ : ℕ}
    (h₁ : healEpoch tL ≤ τ₁) (h₂ : healEpoch tL ≤ τ₂)
    (heq : slotOf q tL τ₁ = slotOf q tL τ₂) : τ₁ = τ₂ := by
  have hmul := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) heq; omega

private theorem party_recv_of_sendsIn_false {P : Party} {t : ℕ}
    (h : P.sendsIn t = false) :
    P.other.sendsIn t = true ∧ Party.senderOf t = P.other ∧ Party.receiverOf t = P := by
  cases P <;> simp only [Party.other, Party.sendsIn, Party.senderOf, Party.receiverOf] at h ⊢ <;>
    split_ifs at h ⊢ <;> simp_all

private theorem regSessMultiBucket_slotEpoch {T RSt K I E : Type} [DecidableEq I]
    {L : ℕ} (hL : 0 < L) (gMain : Bool) (tL : Option ℕ) (t0 : ℕ) (ik : I)
    (h : FSMultiBucketAuthState T RSt K I E)
    (htH : healEpoch tL ≤ t0) (hlen : (h.sessions t0).length < L) :
    slotEpoch L gMain tL (regSessMultiBucket L gMain tL t0 ik h).1 = t0 ∧
    (gMain = false → 0 < (regSessMultiBucket L gMain tL t0 ik h).1) ∧
    (gMain = true → h.sessions t0 = [] →
      (regSessMultiBucket L gMain tL t0 ik h).1 = L * (t0 - healEpoch tL)) := by
  unfold regSessMultiBucket slotEpoch; dsimp only
  have hdiv : ∀ pos < L, (L * (t0 - healEpoch tL) + pos) / L + healEpoch tL = t0 := by
    intro pos hpos
    have h1 : (L * (t0 - healEpoch tL) + pos) / L = t0 - healEpoch tL := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hpos, Nat.zero_add]
    omega
  by_cases hik : ik ∈ h.sessions t0
  · simp only [hik, ↓reduceIte]
    have hidx := Nat.lt_trans (List.idxOf_lt_length_of_mem hik) hlen
    exact ⟨by cases gMain <;> simpa using hdiv _ hidx, fun hgf => by subst hgf; simp,
      fun _ hnil => by simp [hnil] at hik⟩
  · simp only [hik, ↓reduceIte]
    exact ⟨by cases gMain <;> simpa using hdiv _ hlen, fun hgf => by subst hgf; simp,
      fun hgt hnil => by subst hgt; simp [hnil]⟩

private theorem regSessMultiBucket_sessions_bound {T RSt K I E : Type} [DecidableEq I]
    (L : ℕ) (gMain : Bool) (tL : Option ℕ) (t0 : ℕ) (ik : I)
    (h : FSMultiBucketAuthState T RSt K I E) :
    let h' := (regSessMultiBucket L gMain tL t0 ik h).2
    h'.cache = h.cache ∧ h'.book = h.book ∧
    (∀ τ, τ ≠ t0 → h'.sessions τ = h.sessions τ) ∧
    ((h'.sessions t0).length ≤ (h.sessions t0).length + 1) := by
  dsimp only [regSessMultiBucket]
  by_cases hik : ik ∈ h.sessions t0
  · simp [hik]
  · exact ⟨by simp [hik], by simp [hik], fun τ hne => by simp [hik, Function.update_of_ne hne], by simp [hik]⟩

private theorem isHonestHdr_update_cache_of_none {T RSt K I E : Type} [DecidableEq T]
    {h h' : FSMultiBucketAuthState T RSt K I E} {t0 : ℕ}
    {val : Option (T × RSt × K × Option ℕ)} {hdr : Header T}
    (hnone : h.cache t0 = none) (hcache : h'.cache = Function.update h.cache t0 val)
    (hhdr : isHonestHdrMultiBucket h hdr = true) : isHonestHdrMultiBucket h' hdr = true := by
  unfold isHonestHdrMultiBucket at hhdr ⊢
  have hne : hdr.1 ≠ t0 := fun heq => by rw [heq, hnone] at hhdr; exact nomatch hhdr
  rw [hcache, Function.update_of_ne hne]; exact hhdr

/-! ## 2. State Invariants & Reusable Preservation Combinators -/

private def WinSafe {Γ T RSt K I SS RS M C : Type} (tL : Option ℕ) (par : Bool)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × (ℕ × C))
      (FSMultiBucketAuthState T RSt K I (ℕ × C))) (winEp : Option ℕ) : Prop :=
  ∀ tWin, winEp = some tWin →
    (!es.abort && es.g.win && authLosingConditionsAvoided 3 tL tWin es.g &&
      (decide (Party.senderOf tWin == Party.A) == par)) = false

private def SessBound {T RSt K I E : Type} (q : ℕ) (gMain : Bool) (rem : ℕ)
    (h : FSMultiBucketAuthState T RSt K I E) : Prop :=
  ∀ τ, (h.sessions τ).length + rem ≤ (if gMain then q + 1 else q)

private theorem sessBound_lt {T RSt K I E : Type} {q m : ℕ} {gMain : Bool}
    {h : FSMultiBucketAuthState T RSt K I E} (hsb : SessBound q gMain (m + 1) h) (τ : ℕ) :
    (h.sessions τ).length < q + 1 := by
  have h1 := hsb τ; cases gMain <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 <;> omega

private theorem sessBound_mono_noop {T RSt K I E : Type} {q m : ℕ} {gMain : Bool}
    {h h' : FSMultiBucketAuthState T RSt K I E}
    (hsb : SessBound q gMain (m + 1) h) (heq : h'.sessions = h.sessions) :
    SessBound q gMain m h' := fun τ => by
  have h1 := hsb τ; rw [heq]
  cases gMain <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega

private theorem sessBound_regSess {T RSt K I E : Type} [DecidableEq I]
    {q m : ℕ} {gMain : Bool} {tL : Option ℕ} {t0 : ℕ} {ik : I}
    {h : FSMultiBucketAuthState T RSt K I E} (hsb : SessBound q gMain (m + 1) h) :
    SessBound q gMain m (regSessMultiBucket (q + 1) gMain tL t0 ik h).2 := by
  have hb := regSessMultiBucket_sessions_bound (q + 1) gMain tL t0 ik h
  intro τ; have h1 := hsb τ
  by_cases hτ : τ = t0
  · subst hτ; have h2 := hb.2.2.2
    cases gMain <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega
  · rw [hb.2.2.1 τ hτ]
    cases gMain <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> omega

private theorem sessBound_regSessOpt {T RSt K I E : Type} [DecidableEq I]
    {q m : ℕ} {gMain : Bool} {tL : Option ℕ} {t0 : ℕ} {sid : Option I}
    {h : FSMultiBucketAuthState T RSt K I E} (hsb : SessBound q gMain (m + 1) h) :
    SessBound q gMain m (regSessOptMultiBucket (q + 1) gMain tL t0 sid h).2 := by
  cases sid with | none => exact sessBound_mono_noop hsb rfl | some _ => exact sessBound_regSess hsb

private structure EngineWF {Γ T RSt SS RS M C : Type}
    (s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)) : Prop where
  vp_id : ∀ P, (s.st P).id = P
  vp_tcur : ∀ P, (s.st P).tcur = s.epoch P
  vp_vS_some : ∀ P, P.sendsIn (s.st P).tcur = true → (s.st P).vS ≠ none
  trans_wf : ∀ r ∈ s.trans,
    r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧ r.pos.epoch ≤ s.epoch r.pos.sender
  tL_eq : s.tL = s.leaks.max?

private theorem EngineWF.mem_leaks_of_tL {Γ T RSt SS RS M C : Type}
    {s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)} (hwf : EngineWF s) {m : ℕ}
    (hm : s.tL = some m) : m ∈ s.leaks ∧ ∀ lk ∈ s.leaks, lk ≤ m := by
  rw [hwf.tL_eq, List.max?_eq_some_iff] at hm; exact hm

private theorem EngineWF.tL_some_of_mem_leaks {Γ T RSt SS RS M C : Type}
    {s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)} (hwf : EngineWF s) {lk : ℕ}
    (hlk : lk ∈ s.leaks) : ∃ m, s.tL = some m ∧ lk ≤ m := by
  cases hmax : s.leaks.max? with
  | none => exact absurd (List.max?_eq_none_iff.mp hmax) (List.ne_nil_of_mem hlk)
  | some m => exact ⟨m, hwf.tL_eq.trans hmax, (List.max?_eq_some_iff.mp hmax).2 lk hlk⟩

private theorem EngineWF.not_healedBy_of_mem_leaks {Γ T RSt SS RS M C : Type}
    {s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)} (hwf : EngineWF s)
    {cur τ : ℕ} (hcur : cur ∈ s.leaks) (hle : τ ≤ cur) : healedBy s.tL 3 τ = false := by
  rcases hwf.tL_some_of_mem_leaks hcur with ⟨m, hm, _⟩
  simp only [hm, healedBy, decide_eq_false_iff_not]; omega

private theorem EngineWF.tL_leak_eq {Γ T RSt SS RS M C : Type}
    {s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)} (hwf : EngineWF s) (l₀ : ℕ) :
    (s.leak l₀).tL = (s.leak l₀).leaks.max? := by
  unfold GameState.leak; dsimp only; symm
  refine max?_cons_of_forall_le fun b hb => ?_
  rcases hwf.tL_some_of_mem_leaks hb with ⟨m, hm, hbm⟩
  rw [hm]; exact hbm.trans (le_maxOpt_left m l₀)

private theorem winSafe_of_leak_between {Γ T RSt K I SS RS M C : Type}
    {tL : Option ℕ} {par : Bool}
    {es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × (ℕ × C))
      (FSMultiBucketAuthState T RSt K I (ℕ × C))}
    {tWin cur : ℕ} (hmem : cur ∈ es.g.leaks) (hlt : ltOpt tL cur = true) (hcur_lt : cur < tWin) :
    WinSafe tL par es (some tWin) := by
  intro tw htw; cases htw
  have hall : es.g.leaks.all (fun l => !(ltOpt tL l && decide (l < tWin))) = false :=
    List.all_eq_false.mpr ⟨cur, hmem, by simp [hlt, hcur_lt]⟩
  simp only [authLosingConditionsAvoided, hall, Bool.and_false, Bool.false_and]

private theorem winSafe_of_postLeak_true {Γ T RSt K I SS RS M C : Type}
    {tL : Option ℕ} {par : Bool} {P : Party}
    {es0 : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × (ℕ × C))
      (FSMultiBucketAuthState T RSt K I (ℕ × C))}
    {h' : FSMultiBucketAuthState T RSt K I (ℕ × C)} {tWin : ℕ}
    (hwf : EngineWF es0.g) (hpl : postLeak tL es0.g = true)
    (hsafeInj : es0.g.safeInj 3 = true) (ht_ep : tWin = es0.g.epoch P + 1) :
    WinSafe tL par { es0 with g := { es0.g with win := true }, h := h' } (some tWin) := by
  simp only [postLeak] at hpl
  cases hstL : es0.g.tL with
  | none => simp [hstL] at hpl
  | some cur =>
    rw [hstL] at hpl
    rcases hwf.mem_leaks_of_tL hstL with ⟨hcur_mem, _⟩
    simp only [GameState.safeInj, hstL, healedBy, decide_eq_true_eq] at hsafeInj
    have hboth := Nat.le_min.mp hsafeInj
    have hepP_ge : cur + 3 ≤ es0.g.epoch P := by cases P <;> [exact hboth.1; exact hboth.2]
    exact winSafe_of_leak_between hcur_mem hpl (by omega)

private theorem trivial_true_of_leak_ge_and_comp {Γ T RSt SS RS M C : Type}
    {s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)} (hwf : EngineWF s)
    {cur : ℕ} (hcur : cur ∈ s.leaks) {pos : Pos} (hle : pos.epoch ≤ cur)
    (hcomp : ∀ r ∈ s.trans, r.pos = pos → r.pos ∈ s.comp) :
    s.trivial 3 pos = true := by
  unfold GameState.trivial
  by_cases hex : ∃ r ∈ s.trans, r.pos = pos
  · rcases hex with ⟨r, hr, rfl⟩
    exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr (hcomp r hr rfl)))
  · have hno : s.trans.any (fun r => r.pos == pos) = false :=
      List.any_eq_false.mpr fun r hr => by simp only [beq_iff_eq]; exact fun heq => hex ⟨r, hr, heq⟩
    simp only [hno, hwf.not_healedBy_of_mem_leaks hcur hle, Bool.not_false, Bool.true_and, Bool.or_true]

private theorem healedBy_s_of_postLeak_false {St Msg C : Type}
    {tL : Option ℕ} {s : GameState St Msg C} {τ : ℕ}
    (hpl : postLeak tL s = false) (hh : healedBy tL 3 τ = true) :
    healedBy s.tL 3 τ = true := by
  unfold postLeak at hpl
  cases hstL : s.tL with
  | none => rfl
  | some cur =>
    rw [hstL] at hpl
    cases tL with
    | none => simp [ltOpt] at hpl
    | some l =>
      simp only [ltOpt, decide_eq_false_iff_not] at hpl
      simp only [healedBy, decide_eq_true_eq] at hh ⊢; omega

private theorem leak_witness_of_not_healedBy_s {Γ T RSt SS RS M C : Type}
    {tL : Option ℕ} {s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)} {τ : ℕ}
    (hwf : EngineWF s) (hnh : healedBy s.tL 3 τ = false) (hh : healedBy tL 3 τ = true) :
    ∃ cur ∈ s.leaks, ltOpt tL cur = true := by
  cases hstL : s.tL with
  | none => simp [hstL, healedBy] at hnh
  | some cur =>
    refine ⟨cur, (hwf.mem_leaks_of_tL hstL).1, ?_⟩
    rw [hstL] at hnh
    cases tL with
    | none => rfl
    | some l =>
      simp only [healedBy, decide_eq_false_iff_not, decide_eq_true_eq] at hnh hh
      simp only [ltOpt, decide_eq_true_eq]; omega

private structure SlotSync {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    (q qep : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C))
    (h : FSMultiBucketAuthState T RSt K I (ℕ × C)) : Prop where
  cache_epoch : ∀ τ, (h.cache τ).isSome = true → 1 ≤ τ ∧ τ ≤ s.epoch (Party.senderOf τ)
  cache_inr : ∀ τ Tc σc kVal sIdx, h.cache τ = some (Tc, σc, kVal, some sIdx) →
    slotEpoch (q + 1) gMain tL sIdx = τ ∧ validGuessBucketParAuth 1 tL par τ = true ∧ τ ≤ qep + 1
  vS_inr : ∀ P sIdx, (s.st P).vS = some (.inr sIdx) →
    let τ := slotEpoch (q + 1) gMain tL sIdx
    τ ≤ (s.st P).tcur ∧ validGuessBucketParAuth 1 tL par τ = true ∧ τ ≤ qep + 1 ∧
    (gMain = false → 1 ≤ τ) ∧
    (P.sendsIn (s.st P).tcur = true →
      τ = (s.st P).tcur ∧
      ((s.st P).tcur = 0 ∨ isHonestHdrMultiBucket h ((s.st P).tcur, (s.st P).curCkaMsg) = true)) ∧
    (gMain = true → τ = 0 ∨ ∃ Tc σc kVal, h.cache τ = some (Tc, σc, kVal, some sIdx))
  vR_inr : ∀ P τ sIdx, (s.st P).vR τ = some (.inr sIdx) →
    slotEpoch (q + 1) gMain tL sIdx = τ ∧ validGuessBucketParAuth 1 tL par τ = true ∧
    τ ≤ qep + 1 ∧ P = Party.receiverOf τ ∧
    (gMain = true → τ = 0 ∨ ∃ Tc σc kVal, h.cache τ = some (Tc, σc, kVal, some sIdx))

private theorem SlotSync.of_cache_eq {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    {q qep : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool}
    {s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)}
    {h h' : FSMultiBucketAuthState T RSt K I (ℕ × C)}
    (hs : SlotSync q qep gMain tL par s h) (hc : h'.cache = h.cache) :
    SlotSync q qep gMain tL par s h' := by
  have hhon : ∀ hdr, isHonestHdrMultiBucket h' hdr = isHonestHdrMultiBucket h hdr :=
    fun hdr => by simp [isHonestHdrMultiBucket, hc]
  refine ⟨fun τ h1 => hs.cache_epoch τ (by simpa [hc] using h1),
    fun τ Tc σc kV idx h1 => hs.cache_inr τ Tc σc kV idx (by simpa [hc] using h1),
    fun Q idx hv => ?_, fun Q τ idx hv => ?_⟩
  · have h0 := hs.vS_inr Q idx hv
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1,
      fun hsQ => ⟨(h0.2.2.2.2.1 hsQ).1, by rw [hhon]; exact (h0.2.2.2.2.1 hsQ).2⟩,
      fun hgt => by simpa [hc] using h0.2.2.2.2.2 hgt⟩
  · have h0 := hs.vR_inr Q τ idx hv
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, fun hgt => by simpa [hc] using h0.2.2.2.2 hgt⟩

private structure ForgedInv {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    (q : ℕ) (tL : Option ℕ) (s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C))
    (h : FSMultiBucketAuthState T RSt K I (ℕ × C)) (sc : ℕ → Option ℕ) : Prop where
  hdr_honest : ∀ sIdx x, x ∈ ((h.book sIdx).getD {}).fsTrans → isHonestHdrMultiBucket h x.2.1 = true
  sc_not_healed : ∀ sIdx, sc sIdx ≠ none → healedBy s.tL 3 (slotEpoch (q + 1) false tL sIdx) = false

private structure MainInv {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    (q qep : ℕ) (tL : Option ℕ) (par : Bool)
    (s : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C))
    (h : FSMultiBucketAuthState T RSt K I (ℕ × C))
    (ns : ℕ → ℕ) (sc : ℕ → Option ℕ) : Prop where
  fresh_above : ∀ τ, 1 ≤ τ → healEpoch tL ≤ τ → s.epoch (Party.senderOf τ) < τ →
    ns (slotOf q tL τ) = 0 ∧ sc (slotOf q tL τ) = none ∧
    h.book (slotOf q tL τ) = none ∧ h.sessions τ = []
  vR0_init : validGuessBucketParAuth 1 tL par 0 = true → (s.st .A).vR 0 = some (.inr 0)
  vS0_init : s.epoch .B = 0 → validGuessBucketParAuth 1 tL par 0 = true →
    (s.st .B).vS = some (.inr 0)
  vS_inl_cache : ∀ P ss, 1 ≤ (s.st P).tcur → P.sendsIn (s.st P).tcur = true →
    (s.st P).vS = some (.inl ss) → ∃ Tc σc kVal, h.cache (s.st P).tcur = some (Tc, σc, kVal, none)
  vR_none_of_cache_none : ∀ P τ, 1 ≤ τ → h.cache τ = none → (s.st P).vR τ = none
  slot_canon :
    (∀ P sIdx, (s.st P).vS = some (.inr sIdx) →
      sIdx = slotOf q tL (slotEpoch (q + 1) true tL sIdx)) ∧
    (∀ τ Tc σc kVal sIdx, h.cache τ = some (Tc, σc, kVal, some sIdx) → sIdx = slotOf q tL τ) ∧
    (∀ P τ sIdx, (s.st P).vR τ = some (.inr sIdx) → sIdx = slotOf q tL τ) ∧
    (∀ sIdx, h.book sIdx ≠ none →
      let τ := slotEpoch (q + 1) true tL sIdx
      sIdx = slotOf q tL τ ∧ validGuessBucketParAuth 1 tL par τ = true ∧ τ ≤ qep + 1 ∧
      (τ = 0 ∨ ∃ Tc σc kVal, h.cache τ = some (Tc, σc, kVal, some sIdx))) ∧
    (∀ τ Tc σc kVal sIdx rs, h.cache τ = some (Tc, σc, kVal, some sIdx) →
      (s.st (Party.receiverOf τ)).vR τ ≠ some (.inl rs))
  idx_sync : ∀ P sIdx, (s.st P).vS = some (.inr sIdx) → P.sendsIn (s.st P).tcur = true →
    s.idx P = ns sIdx ∧ ((h.book sIdx).getD {}).fsCount = ns sIdx
  trans_idx : ∀ r ∈ s.trans,
    validGuessBucketParAuth 1 tL par r.pos.epoch = true → r.pos.epoch ≤ qep + 1 →
    (r.pos.epoch = 0 ∨
      ∃ Tc σc kVal, h.cache r.pos.epoch = some (Tc, σc, kVal, some (slotOf q tL r.pos.epoch))) →
    r.pos.idx ≤ ns (slotOf q tL r.pos.epoch) ∧ r.ct.2.1 = r.pos.idx
  fsTrans_sub : ∀ sIdx x, x ∈ ((h.book sIdx).getD {}).fsTrans →
    h.book sIdx ≠ none ∧
    ∃ r ∈ s.trans,
      r.pos = ⟨Party.senderOf (slotEpoch (q + 1) true tL sIdx),
               slotEpoch (q + 1) true tL sIdx, x.1⟩ ∧
      r.ct = x.2 ∧ x.2.2.1 = x.1
  inl_comp : ∀ τ, τ ≤ qep + 1 → validGuessBucketParAuth 1 tL par τ = true →
    ((∃ Tc σc kVal, h.cache τ = some (Tc, σc, kVal, none)) ∨
     (∃ rs, (s.st (Party.receiverOf τ)).vR τ = some (.inl rs))) →
    ∃ cur ∈ s.leaks, ltOpt tL cur = true ∧
      (cur < τ ∨ (τ ≤ cur ∧ ∀ r ∈ s.trans, r.pos.epoch = τ → r.pos ∈ s.comp))
  sc_comp : ∀ sIdx c, sc sIdx = some c →
    let τ := slotEpoch (q + 1) true tL sIdx
    sIdx = slotOf q tL τ ∧ validGuessBucketParAuth 1 tL par τ = true ∧ τ ≤ qep + 1 ∧
    ∃ cur ∈ s.leaks, ltOpt tL cur = true ∧
      (cur < τ ∨ (τ ≤ cur ∧ ∀ r ∈ s.trans, r.pos.epoch = τ → c < r.pos.idx → r.pos ∈ s.comp))

private structure ActiveInv {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    (q qep rem : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × (ℕ × C))
      (FSMultiBucketAuthState T RSt K I (ℕ × C)))
    (winEp : Option ℕ) (ns : ℕ → ℕ) (sc : ℕ → Option ℕ) : Prop where
  no_abort : es.abort = false
  no_win : es.g.win = false
  winEp_none : winEp = none
  sess : SessBound q gMain rem es.h
  wf : EngineWF es.g
  sync : SlotSync q qep gMain tL par es.g es.h
  forged : gMain = false → ForgedInv q tL es.g es.h sc
  main : gMain = true → MainInv q qep tL par es.g es.h ns sc

private theorem ActiveInv.mono_rem {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    {q qep rem : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool}
    {es : EState (VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)) M (Header T × (ℕ × C))
      (FSMultiBucketAuthState T RSt K I (ℕ × C))}
    {winEp : Option ℕ} {ns : ℕ → ℕ} {sc : ℕ → Option ℕ}
    (hact : ActiveInv q qep (rem + 1) gMain tL par es winEp ns sc) :
    ActiveInv q qep rem gMain tL par es winEp ns sc :=
  ⟨hact.no_abort, hact.no_win, hact.winEp_none, sessBound_mono_noop hact.sess rfl,
   hact.wf, hact.sync, hact.forged, hact.main⟩

private def FalseInv {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    (q qep rem : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I)
    (ns : ℕ → ℕ) (sc : ℕ → Option ℕ) : Prop :=
  ((st.1.abort = true ∨ st.1.g.win = true) ∧ WinSafe tL par st.1 st.2) ∨
  ActiveInv q qep rem gMain tL par st.1 st.2 ns sc

private theorem FalseInv.to_winSafe {Γ T RSt K I SS RS M C : Type} [DecidableEq T]
    {q qep rem : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool}
    {st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I}
    {ns : ℕ → ℕ} {sc : ℕ → Option ℕ}
    (hinv : FalseInv q qep rem gMain tL par st ns sc) : WinSafe tL par st.1 st.2 :=
  hinv.elim And.right fun hact _ htw => by rw [hact.winEp_none] at htw; exact nomatch htw

private theorem record_comp_branch {Γ T RSt SS RS M C : Type}
    {s₁ : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)} {P : Party}
    {st' : VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)} {m : M} {ct : Header T × (ℕ × C)}
    {cur τ : ℕ} (hwf : EngineWF s₁) (hcur : cur ∈ s₁.leaks) (hle : τ ≤ cur)
    {Q : Record M (Header T × (ℕ × C)) → Prop}
    (hprev : ∀ r ∈ s₁.trans, r.pos.epoch = τ → Q r → r.pos ∈ s₁.comp) :
    let recE : Record M (Header T × (ℕ × C)) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
    ∀ r ∈ (s₁.record 3 P st' recE false).trans, r.pos.epoch = τ → Q r →
      r.pos ∈ (s₁.record 3 P st' recE false).comp := by
  intro recE r hr heq hQ
  simp only [GameState.record, List.mem_cons] at hr
  rcases hr with rfl | hr0
  · dsimp only [recE] at heq
    have hnh : s₁.safeCh 3 P = false :=
      hwf.not_healedBy_of_mem_leaks hcur (by simpa [← heq] using hle)
    simp [GameState.record, hnh]
  · have hc0 := hprev r hr0 heq hQ
    dsimp only [GameState.record]; split_ifs
    · exact hc0
    · exact List.mem_cons_of_mem _ hc0

/-! ## 3. Monadic Coin / Lookup / Root / Lazy-CS / Frozen / Init Hoare Lemmas -/

private def liftProbT {ι : Type} {tspec : OracleSpec.{0, 0} ι} {α : Type} (mx : ProbComp α) :
    TComp tspec α :=
  (liftM mx : TComp tspec α)

private theorem liftM_probComp_hoare {SS RS T M C α : Type}
    (S : FSFalseSemantics SS RS T M C) (mx : ProbComp α)
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    S.H Pre (fun _ ns sc => Pre ns sc)
      (liftProbT (tspec := FSMultiSpec SS RS T M (ℕ × C)) mx) := by
  induction mx using OracleComp.inductionOn with
  | pure a => exact S.pure a fun _ _ hp => hp
  | query_bind t0 r ih =>
    change S.H Pre _ (simulateQ _ (liftM (query t0) >>= r))
    simp only [simulateQ_bind, simulateQ_query]
    exact S.bind (S.coin t0) ih

private theorem stateT_lift_sampleT_hoare {SS RS T M C St α : Type} [SampleableType α]
    (S : FSFalseSemantics SS RS T M C) (st : St) {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    S.H Pre (fun (p : α × St) ns sc => p.2 = st ∧ Pre ns sc) ((StateT.lift (sampleT α)).run st) := by
  rw [StateT.run_lift]
  exact S.bind (liftM_probComp_hoare S ($ᵗ α)) fun a => S.pure (a, st) fun _ _ hp => ⟨rfl, hp⟩

private theorem liftH_false_hoare {SS RS T M C Γ RSt SS' RS' M' E' HS α : Type}
    (S : FSFalseSemantics SS RS T M C)
    (es : EState (VP Γ T RSt SS' RS') M' (Header T × E') HS)
    (x : StateT HS (OracleComp (unifSpec + FSMultiSpec SS RS T M (ℕ × C))) α)
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} {Post : α × HS → (ℕ → ℕ) → (ℕ → Option ℕ) → Prop}
    (hx : S.H Pre Post (x.run es.h)) :
    S.H Pre (fun (p : α × EState (VP Γ T RSt SS' RS') M' (Header T × E') HS) ns sc =>
      ∃ h', p.2 = { es with h := h' } ∧ Post (p.1, h') ns sc) ((liftH x).run es) :=
  S.bind hx fun ⟨a, h'⟩ => S.pure (a, { es with h := h' }) fun _ _ hp => ⟨h', rfl, hp⟩

private theorem lazy_cs_hoare {SS RS T M C RSt K I : Type}
    (S : FSFalseSemantics SS RS T M C) (cond : Bool) (sIdx : ℕ)
    (h : FSMultiBucketAuthState T RSt K I (ℕ × C)) {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    S.H Pre
      (fun (p : Bool × FSMultiBucketAuthState T RSt K I (ℕ × C)) ns' sc' =>
        ∃ sc, Pre ns' sc ∧ p.2.cache = h.cache ∧ p.2.sessions = h.sessions ∧
          (∀ idx, ((p.2.book idx).getD {}).fsCount = ((h.book idx).getD {}).fsCount) ∧
          (∀ idx, ((p.2.book idx).getD {}).fsTrans = ((h.book idx).getD {}).fsTrans) ∧
          (∀ idx, idx ≠ sIdx → p.2.book idx = h.book idx) ∧
          (cond = false → p.1 = true ∧ p.2 = h ∧ sc' = sc) ∧
          (p.1 = false → sc' = sc) ∧
          (p.1 = true → cond = true →
            sc' = Function.update sc sIdx (some ((sc sIdx).getD (ns' sIdx))) ∧ p.2.book sIdx ≠ none))
      ((if cond then do
          match ← liftFSMultiBucket sIdx (_root_.CryptoGames.FSAEAD.corruptSenderQuery
              (SenderState := SS) (ReceiverState := RS) (AssocData := Header T) (Message := M)
              (Ciphertext := ℕ × C)) with
          | none => Pure.pure false
          | some _ =>
            modify fun (s : FSMultiBucketAuthState T RSt K I (ℕ × C)) =>
              { s with book := Function.update s.book sIdx (some { (s.book sIdx).getD {} with sCorr := true }) }
            Pure.pure true
        else Pure.pure true).run h) := by
  cases cond with
  | false =>
    exact S.pure (true, h) fun ns sc hp =>
      ⟨sc, hp, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
        fun _ => ⟨rfl, rfl, rfl⟩, (fun h => nomatch h), (fun _ h => nomatch h)⟩
  | true =>
    simp only [↓reduceIte, StateT.run_bind]
    refine S.bind (S.cs sIdx h) fun ⟨csRes, h1⟩ => ?_
    cases csRes with
    | none =>
      exact S.pure (false, h1) fun _ _ ⟨hh1, _, sc, hp, hns, hbr⟩ => by
        subst hh1; subst hns
        rcases hbr with ⟨_, rfl⟩ | ⟨_, h, _⟩
        · exact ⟨_, hp, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
            (fun h => nomatch h), fun _ => rfl, (fun h => nomatch h)⟩
        · exact nomatch h
    | some _ =>
      refine S.pure _ fun _ _ ⟨hh1, _, sc, hp, hns, hbr⟩ => ?_
      subst hh1; subst hns
      rcases hbr with ⟨h, _⟩ | ⟨_, _, hsc'⟩
      · exact nomatch h
      · exact ⟨sc, hp, rfl, rfl,
          fun idx => by by_cases hi : idx = sIdx <;> [subst hi; skip] <;> simp [Function.update_of_ne, *],
          fun idx => by by_cases hi : idx = sIdx <;> [subst hi; skip] <;> simp [Function.update_of_ne, *],
          fun idx hi => Function.update_of_ne hi _ _,
          (fun h => nomatch h), (fun h => nomatch h), fun _ _ => ⟨hsc', by simp⟩⟩

private theorem lookupMultiBucketF_false_hoare {SS RS T M C RSt K I : Type}
    [DecidableEq I] [SampleableType K] (S : FSFalseSemantics SS RS T M C)
    (t0 : ℕ) (ik : I) (h : FSMultiBucketAuthState T RSt K I (ℕ × C))
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    S.H Pre
      (fun (p : K × FSMultiBucketAuthState T RSt K I (ℕ × C)) ns sc =>
        p.2.cache = h.cache ∧ p.2.sessions = h.sessions ∧ p.2.book = h.book ∧ Pre ns sc)
      ((lookupMultiBucketF (SS := SS) (RS := RS) (T := T) (M := M) (E := ℕ × C) t0 ik).run h) := by
  unfold lookupMultiBucketF; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (h.fTable t0).lookup ik with
  | some _ => simp only [StateT.run_pure]; exact S.pure _ fun _ _ hp => ⟨rfl, rfl, rfl, hp⟩
  | none =>
    simp only [StateT.run_bind]
    refine S.bind (stateT_lift_sampleT_hoare S h) fun ⟨_, _⟩ => ?_
    simp only [StateT.run_modify, pure_bind, StateT.run_pure]
    exact S.pure _ fun _ _ ⟨hh1, hp⟩ => by subst hh1; exact ⟨rfl, rfl, rfl, hp⟩

private theorem rootFSMultiBucketAuth_false_hoare {SS RS T M C KR RSt I K : Type}
    [DecidableEq I] [SampleableType I] [SampleableType K]
    (S : FSFalseSemantics SS RS T M C) (prng : PRFPRNG KR RSt I K)
    (qep : ℕ) (tL : Option ℕ) (par : Bool) (t0 : ℕ) (pl0 : Bool) (ik0 : I) (σ0 : RSt)
    (h : FSMultiBucketAuthState T RSt K I (ℕ × C)) {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    S.H Pre
      (fun (p : (RSt × K × Option I) × FSMultiBucketAuthState T RSt K I (ℕ × C)) ns sc =>
        p.2.cache = h.cache ∧ p.2.sessions = h.sessions ∧ p.2.book = h.book ∧ Pre ns sc ∧
        (p.1.2.2.isSome = true ↔
          (pl0 = false ∧ t0 ≤ qep + 1 ∧ validGuessBucketParAuth 1 tL par t0 = true)))
      ((rootFSMultiBucketAuth (SS := SS) (RS := RS) (T := T) (M := M) (E := ℕ × C)
        prng 1 qep tL par t0 pl0 ik0 σ0).run h) := by
  unfold rootFSMultiBucketAuth; dsimp only
  by_cases hc1 : (pl0 || decide (qep + 1 < t0)) = true
  · simp only [hc1, ↓reduceIte, StateT.run_pure]
    refine S.pure _ fun _ _ hp => ⟨rfl, rfl, rfl, hp, ?_⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨hpl, hle, _⟩; simp [hpl, Nat.not_lt.mpr hle] at hc1
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    have hpl0 : pl0 = false := by cases pl0 <;> simp_all
    have hle0 : t0 ≤ qep + 1 := by rw [hpl0, Bool.false_or] at hc1; simp at hc1; exact hc1
    by_cases hv : validGuessBucketParAuth 1 tL par t0 = true <;>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] <;> split_ifs
    all_goals
      first
      | (simp only [StateT.run_pure]; exact S.pure _ fun _ _ hp => ⟨rfl, rfl, rfl, hp, by simp [hpl0, hle0]⟩)
      | (simp only [StateT.run_bind]
         refine S.bind (lookupMultiBucketF_false_hoare S t0 ik0 h) fun ⟨_, _⟩ => ?_
         simp only [StateT.run_pure]
         exact S.pure _ fun _ _ ⟨hc, hs, hb, hp⟩ => ⟨hc, hs, hb, hp, by simp [hpl0, hle0]⟩)
      | (simp only [StateT.run_bind]
         refine S.bind (stateT_lift_sampleT_hoare S h) fun ⟨_, h1⟩ => ?_
         refine S.bind (stateT_lift_sampleT_hoare S h1) fun ⟨_, _⟩ => ?_
         simp only [StateT.run_pure]
         exact S.pure _ fun _ _ ⟨hh2, hh1, hp⟩ => by subst hh2; subst hh1; exact ⟨rfl, rfl, rfl, hp, by simp [hpl0, hle0]⟩)

section EndFalseSteps

variable {KC Γ CCoins T I KR RSt K SS RS M C : Type}
  [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C] [Inhabited C]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
  [SampleableType I] [SampleableType K]

private abbrev MBSt (T RSt K I C : Type) := FSMultiBucketAuthState T RSt K I (ℕ × C)
private abbrev MBVP (Γ T RSt SS RS : Type) := VP Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ)
private abbrev MBCtx (Γ T RSt SS RS M C : Type) := Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C)
private abbrev MBES (Γ T RSt K I SS RS M C : Type) :=
  EState (MBVP Γ T RSt SS RS) M (Header T × (ℕ × C)) (MBSt T RSt K I C)

private theorem implFSMultiBucketAuth_step_frozen
    (S : FSFalseSemantics SS RS T M C) (L : ℕ) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (qep maxSkip : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (t : (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins
      (Header T × (ℕ × C))).Domain)
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I)
    (habw : st.1.abort = true ∨ st.1.g.win = true) (hws : WinSafe tL par st.1 st.2)
    {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    S.H Pre
      (fun p ns sc => ((p.2.1.abort = true ∨ p.2.1.g.win = true) ∧ WinSafe tL par p.2.1 p.2.2) ∧ Pre ns sc)
      ((implFSMultiBucketAuth (hooksFSMultiBucketAuth L cka prng fs 1 qep gMain tL par false)
        1 qep maxSkip gMain tL t).run st) := by
  rcases st with ⟨es0, winEp0⟩; dsimp only at habw hws
  have hor : (es0.abort || es0.g.win) = true := by rcases habw with h | h <;> simp [h]
  rcases t with u | ((((⟨P, m, r⟩ | _) | ⟨P, c⟩) | ⟨P, c⟩) | P) <;>
    dsimp only [implFSMultiBucketAuth, HAdd.hAdd, Add.add, QueryImpl.add]
  · rw [StateT.run_lift]; exact S.bind (S.coin u) fun _ => S.pure _ fun _ _ hp => ⟨⟨habw, hws⟩, hp⟩
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, hor, ↓reduceIte, StateT.run_pure]
    exact S.pure _ fun _ _ hp => ⟨⟨habw, hws⟩, hp⟩
  · simp only [StateT.run_pure]; exact S.pure _ fun _ _ hp => ⟨⟨habw, hws⟩, hp⟩
  · have hdel : (deliverE (hooksFSMultiBucketAuth L cka prng fs 1 qep gMain tL par false)
        maxSkip (bucketAuthCfg 1 tL) (P, c)).run es0 = Pure.pure (none, es0) := by
      unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hor, ↓reduceIte, StateT.run_pure]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hdel, StateT.run_lift, StateT.run_set, StateT.run_pure]
    exact S.pure _ fun _ _ hp => ⟨⟨habw, hws⟩, hp⟩
  · have hinj : (es0.abort || es0.g.win || (es0.g.inTransit P.other c).isSome || !(es0.g.safeInj 3)) = true := by
      rcases habw with h | h <;> simp [h]
    have hinj0 : (injectE (hooksFSMultiBucketAuth L cka prng fs 1 qep gMain tL par false)
        (2 + 1) qep (bucketAuthCfg 1 tL) (P, c)).run es0 = Pure.pure (none, es0) := by
      unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind, hinj, ↓reduceIte, StateT.run_pure]
    have hwin' : (!es0.g.win && es0.g.win &&
        (gMain || (decide (c.1.1 = (es0.g.st P).tcur + 1) && !isHonestHdrMultiBucket es0.h c.1))) = false := by
      cases es0.g.win <;> rfl
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hinj0, StateT.run_lift,
      hwin', Bool.false_eq_true, ↓reduceIte, StateT.run_set, StateT.run_pure]
    exact S.pure _ fun _ _ hp => ⟨⟨habw, hws⟩, hp⟩
  · have hcorr : (es0.abort || es0.g.win || !(es0.g.corrAllowed P)) = true := by
      rcases habw with h | h <;> simp [h]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hcorr, ↓reduceIte, StateT.run_pure]
    exact S.pure _ fun _ _ hp => ⟨⟨habw, hws⟩, hp⟩

private theorem initFSMultiBucketAuth_false_hoare
    (S : FSFalseSemantics SS RS T M C) (q qep : ℕ) (cka : CKAScheme KC Γ CCoins T I)
    (prng : PRFPRNG KR RSt I K) (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (lam : I) (gMain : Bool) (tL : Option ℕ) (par : Bool) :
    S.H (fun ns sc => (∀ i, ns i = 0) ∧ (∀ i, sc i = none))
      (fun (p : (MBVP Γ T RSt SS RS × MBVP Γ T RSt SS RS) × MBSt T RSt K I C) ns sc =>
        let g0 : MBCtx Γ T RSt SS RS M C :=
          { st := fun P => match P with | .A => p.1.1 | .B => p.1.2, b := false }
        ActiveInv q qep q gMain tL par { g := g0, h := p.2, abort := false } none ns sc)
      ((initFSMultiBucketAuth (q + 1) cka prng fs lam 1 qep gMain tL par).run ({} : MBSt T RSt K I C)) := by
  unfold initFSMultiBucketAuth; simp only [StateT.run_bind]
  refine S.bind (stateT_lift_sampleT_hoare S ({} : MBSt T RSt K I C)) fun ⟨kr, h1⟩ => ?_
  refine S.bind (stateT_lift_sampleT_hoare S h1) fun ⟨kc, h2⟩ => ?_
  refine S.bind (rootFSMultiBucketAuth_false_hoare S prng qep tL par 0 false lam (prng.init kr) h2)
    fun ⟨⟨σ, kVal, sid⟩, h3⟩ => ?_
  simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
  refine S.pure _ fun ns sc ⟨hc3, hs3, hb3, ⟨hh2, hh1, hns0, hsc0⟩, hsid⟩ => ?_
  subst hh2; subst hh1; dsimp only
  have hwf0 : ∀ (ss0 : SS ⊕ ℕ) (rs0 : RS ⊕ ℕ),
      EngineWF ({ st := fun P =>
                    match P with
                    | .A => (mkParties (cka.initA kc) (cka.initB kc) σ ss0 rs0).1
                    | .B => (mkParties (cka.initA kc) (cka.initB kc) σ ss0 rs0).2,
                  b := false } : MBCtx Γ T RSt SS RS M C) := fun _ _ =>
    ⟨fun P => by cases P <;> rfl, fun P => by cases P <;> rfl,
     fun P h => by cases P <;> simp [mkParties, Party.sendsIn] at h ⊢,
     (fun _ hr => nomatch hr), rfl⟩
  cases gMain with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, rfl, rfl, (fun τ => by rw [hs3]; simp), hwf0 _ _,
      ⟨(fun _ h => by rw [hc3] at h; exact nomatch h),
       (fun _ _ _ _ _ h => by rw [hc3] at h; exact nomatch h),
       (fun P _ h => by cases P <;> simp [mkParties] at h),
       (fun P _ _ h => by cases P <;> simp [mkParties] at h)⟩,
      fun _ => ⟨(fun _ _ hx => by rw [hb3] at hx; exact nomatch hx), fun sIdx h => absurd (hsc0 sIdx) h⟩,
      fun h => nomatch h⟩
  | true =>
    simp only [↓reduceIte]
    cases sid with
    | none =>
      simp only [regSessOptMultiBucket]
      have hnv : validGuessBucketParAuth 1 tL par 0 = false := by
        cases hv : validGuessBucketParAuth 1 tL par 0 <;> [rfl; simp [hv] at hsid]
      refine ⟨rfl, rfl, rfl, (fun τ => by rw [hs3]; simp), hwf0 _ _,
        ⟨(fun _ h => by rw [hc3] at h; exact nomatch h),
         (fun _ _ _ _ _ h => by rw [hc3] at h; exact nomatch h),
         (fun P _ h => by cases P <;> simp [mkParties] at h),
         (fun P _ _ h => by cases P <;> simp [mkParties] at h)⟩,
        (fun h => nomatch h), fun _ =>
        ⟨fun _ _ _ _ => ⟨hns0 _, hsc0 _, by rw [hb3], by rw [hs3]⟩,
         (fun hv => by rw [hnv] at hv; exact nomatch hv),
         (fun _ hv => by rw [hnv] at hv; exact nomatch hv),
         (fun P _ h1 _ _ => by cases P <;> simp [mkParties] at h1),
         (fun P _ h1 _ => by cases P <;> simp [mkParties, Nat.ne_of_gt h1]),
         ⟨(fun P _ h => by cases P <;> simp [mkParties] at h),
          (fun _ _ _ _ _ h => by rw [hc3] at h; exact nomatch h),
          (fun P _ _ h => by cases P <;> simp [mkParties] at h),
          (fun _ hb => by rw [hb3] at hb; exact absurd rfl hb),
          (fun _ _ _ _ _ _ h => by rw [hc3] at h; exact nomatch h)⟩,
         (fun P _ h _ => by cases P <;> simp [mkParties] at h),
         (fun _ hr => nomatch hr),
         (fun _ _ hx => by rw [hb3] at hx; exact nomatch hx),
         fun τ _ hv hinl => ?_,
         fun sIdx _ hsc => by simp [hsc0 sIdx] at hsc⟩⟩
      rcases hinl with ⟨_, _, _, hc⟩ | ⟨_, hvr⟩
      · rw [hc3] at hc; exact nomatch hc
      · cases τ with
        | zero => rw [hnv] at hv; exact nomatch hv
        | succ n => cases hrec : Party.receiverOf (n + 1) <;> simp [hrec, mkParties] at hvr
    | some ik =>
      have hv0 : validGuessBucketParAuth 1 tL par 0 = true := (hsid.mp rfl).2.2
      have htH0 : healEpoch tL = 0 := Nat.eq_zero_of_le_zero (healEpoch_le_of_validGuess hv0)
      have hnil0 : h3.sessions 0 = [] := by rw [hs3]
      have hreg := regSessMultiBucket_slotEpoch (Nat.succ_pos q) true tL 0 ik h3 (by omega)
        (by rw [hnil0]; exact Nat.succ_pos q)
      have hidx0 : (regSessMultiBucket (q + 1) true tL 0 ik h3).1 = 0 := by rw [hreg.2.2 rfl hnil0]; simp
      have hbnd := regSessMultiBucket_sessions_bound (q + 1) true tL 0 ik h3
      have hep0 : slotEpoch (q + 1) true tL 0 = 0 := by simp [slotEpoch, htH0]
      have hsl0 : slotOf q tL 0 = 0 := by simp [slotOf, htH0]
      simp only [regSessOptMultiBucket, hidx0]
      refine ⟨rfl, rfl, rfl, fun τ => by
          by_cases hτ : τ = 0
          · subst hτ; have := hbnd.2.2.2; rw [hnil0] at this; simp at this ⊢; omega
          · rw [hbnd.2.2.1 τ hτ, hs3]; simp,
        hwf0 _ _,
        ⟨(fun _ h => by rw [hbnd.1, hc3] at h; exact nomatch h),
         (fun _ _ _ _ _ h => by rw [hbnd.1, hc3] at h; exact nomatch h),
         (fun P sIdx h => by
           cases P <;> simp [mkParties] at h; subst h
           exact ⟨by simp [mkParties, hep0], by simpa [hep0] using hv0, by simp [hep0],
             (fun h => nomatch h), fun _ => ⟨by simp [mkParties, hep0], Or.inl rfl⟩, fun _ => Or.inl hep0⟩),
         (fun P τ sIdx h => by
           cases P <;> simp [mkParties] at h; rcases h with ⟨rfl, rfl⟩
           exact ⟨hep0, hv0, Nat.zero_le _, rfl, fun _ => Or.inl rfl⟩)⟩,
        (fun h => nomatch h), fun _ =>
        ⟨fun τ h1 _ _ => ⟨hns0 _, hsc0 _, by rw [hbnd.2.1, hb3], by rw [hbnd.2.2.1 τ (by omega), hs3]⟩,
         (fun _ => by simp [mkParties]),
         (fun _ _ => by simp [mkParties]),
         (fun P _ h1 _ _ => by cases P <;> simp [mkParties] at h1),
         (fun P _ h1 _ => by cases P <;> simp [mkParties, Nat.ne_of_gt h1]),
         ⟨(fun P _ h => by cases P <;> simp [mkParties] at h; subst h; simp [hep0, hsl0]),
          (fun _ _ _ _ _ h => by rw [hbnd.1, hc3] at h; exact nomatch h),
          (fun P _ _ h => by cases P <;> simp [mkParties] at h; rcases h with ⟨rfl, rfl⟩; simp [hsl0]),
          (fun _ hb => by rw [hbnd.2.1, hb3] at hb; exact absurd rfl hb),
          (fun _ _ _ _ _ _ h => by rw [hbnd.1, hc3] at h; exact nomatch h)⟩,
         (fun P _ h _ => by
           cases P <;> simp [mkParties] at h; subst h
           exact ⟨(hns0 0).symm, by rw [hbnd.2.1, hb3]; simp [hns0 0]⟩),
         (fun _ hr => nomatch hr),
         (fun _ _ hx => by rw [hbnd.2.1, hb3] at hx; exact nomatch hx),
         fun τ _ _ hinl => ?_,
         fun sIdx _ hsc => by simp [hsc0 sIdx] at hsc⟩⟩
      rcases hinl with ⟨_, _, _, hc⟩ | ⟨_, hvr⟩
      · rw [hbnd.1, hc3] at hc; exact nomatch hc
      · cases τ with
        | zero => simp [Party.receiverOf, Party.senderOf, mkParties] at hvr
        | succ n => cases hrec : Party.receiverOf (n + 1) <;> simp [hrec, mkParties] at hvr

/-! ## 4. Active `Send` (`i₁`) Step Proof -/

private theorem sample_or_pure_coins_hoare (S : FSFalseSemantics SS RS T M C)
    (r : Option CCoins) (h0 : MBSt T RSt K I C) {Pre : (ℕ → ℕ) → (ℕ → Option ℕ) → Prop} :
    S.H Pre (fun (p : CCoins × MBSt T RSt K I C) ns sc => p.2 = h0 ∧ Pre ns sc)
      ((match r with | some c => Pure.pure c | none => StateT.lift (sampleT CCoins)).run h0) := by
  cases r with
  | some c => exact S.pure (c, h0) fun _ _ ha => ⟨rfl, ha⟩
  | none => exact stateT_lift_sampleT_hoare S h0

private theorem startSend_or_same_hoare (S : FSFalseSemantics SS RS T M C) (q qep rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool) (P : Party) (r : Option CCoins)
    (es0 : MBES Γ T RSt K I SS RS M C) (s₁ : MBCtx Γ T RSt SS RS M C)
    (hep : es0.g.epMgmt 3 qep P r.isSome = some s₁) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    S.H (ActiveInv q qep (rem + 1) gMain tL par es0 none)
      (fun (p : Option (MBVP Γ T RSt SS RS) × MBSt T RSt K I C) ns' sc' =>
        match p.1 with
        | none => True
        | some s_mid =>
          s₁.epoch P ≤ qep ∧ P.sendsIn (s₁.epoch P) = true ∧
          ActiveInv q qep rem gMain tL par
            { g := { s₁ with st := Function.update s₁.st P s_mid }, h := p.2, abort := false } none ns' sc')
      ((if (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) then do
          match ← hk.startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r with
          | none => Pure.pure none
          | some (γ', T', σ', ss) =>
            Pure.pure (some { s₁.st P with tcur := (s₁.st P).tcur + 1, γ := γ',
                                           curCkaMsg := some T', root := σ', vS := some ss })
        else Pure.pure (some (s₁.st P))).run es0.h) := by
  intro hk; let s₀ := es0.g
  change s₀.epMgmt 3 qep P r.isSome = some s₁ at hep
  unfold GameState.epMgmt at hep
  by_cases hsends1 : P.sendsIn (s₀.epoch P + 1) = true
  · simp only [hsends1, ↓reduceIte] at hep
    by_cases hqep_lt : qep < s₀.epoch P + 1
    · simp [hqep_lt] at hep
    · simp only [hqep_lt, ↓reduceIte, Option.some.injEq] at hep
      have ht0_le_qep : s₀.epoch P + 1 ≤ qep := by omega
      let t0 := s₀.epoch P + 1
      have ht0_ge1 : 1 ≤ t0 := Nat.succ_pos _
      have hs₁_st : s₁.st = s₀.st := by rw [← hep]; split_ifs <;> rfl
      have hs₁_epP : s₁.epoch P = t0 := by rw [← hep]; split_ifs <;> simp [GameState.leak, t0]
      have hs₁_idxP : s₁.idx P = 0 := by rw [← hep]; split_ifs <;> simp [GameState.leak]
      have hs₁_win : s₁.win = s₀.win := by rw [← hep]; split_ifs <;> rfl
      have hs₁_trans : s₁.trans = s₀.trans := by rw [← hep]; split_ifs <;> rfl
      have hs₁_comp : s₁.comp = s₀.comp := by rw [← hep]; split_ifs <;> rfl
      have hs₁_epQ : ∀ Q, Q ≠ P → s₁.epoch Q = s₀.epoch Q := fun Q hQ => by
        rw [← hep]; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
      have hs₁_idxQ : ∀ Q, Q ≠ P → s₁.idx Q = s₀.idx Q := fun Q hQ => by
        rw [← hep]; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
      have hs₁_leaks_sub : ∀ lk ∈ s₀.leaks, lk ∈ s₁.leaks := fun lk hlk => by
        rw [← hep]; split_ifs <;> simp [GameState.leak, hlk]
      have hsender_t0 : Party.senderOf t0 = P := senderOf_eq_of_sendsIn hsends1
      dsimp only [hk, hooksFSMultiBucketAuth]
      by_cases hcond : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true
      · simp only [hcond, ↓reduceIte, StateT.run_bind, bind_assoc]
        refine S.bind (sample_or_pure_coins_hoare S r es0.h) fun ⟨coins, h1⟩ => ?_
        simp only [StateT.run_bind, bind_assoc]
        refine S.bind (rootFSMultiBucketAuth_false_hoare S prng qep tL par
          ((s₁.st P).tcur + 1) (postLeak tL s₁) (cka.send (s₁.st P).γ coins).2.2 (s₁.st P).root h1)
          fun ⟨⟨σ', kVal, sid⟩, h2⟩ => ?_
        simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
        refine S.pure _ fun ns sc ⟨hc2, hs2, hb2, ⟨hh1, hact⟩, hsid⟩ => ?_
        subst hh1
        have htcur_eq : (s₁.st P).tcur + 1 = t0 := by rw [hs₁_st, hact.wf.vp_tcur P]
        rw [htcur_eq] at hsid ⊢
        have hc_t0_none : es0.h.cache t0 = none := by
          cases hc0 : es0.h.cache t0 with
          | none => rfl
          | some _ =>
            have := (hact.sync.cache_epoch t0 (by simp [hc0])).2
            rw [hsender_t0] at this; dsimp only [t0, s₀] at this; omega
        have htL_s1 : s₁.tL = s₁.leaks.max? := by
          rw [← hep]; split_ifs
          · exact hact.wf.tL_leak_eq t0
          · exact hact.wf.tL_eq
        let cOut := cka.send (s₁.st P).γ coins
        let reg := regSessOptMultiBucket (q + 1) gMain tL t0 sid h2
        let optIdx := reg.1; let s2 := reg.2
        let h_mid : MBSt T RSt K I C :=
          { s2 with cache := Function.update s2.cache t0 (some (cOut.2.1, σ', kVal, optIdx)) }
        let ssv : SS ⊕ ℕ := match optIdx with | none => .inl (fs.initSender kVal) | some sIdx => .inr sIdx
        let s_mid : MBVP Γ T RSt SS RS :=
          { s₁.st P with tcur := t0, γ := cOut.1, curCkaMsg := some cOut.2.1, root := σ', vS := some ssv }
        let s_upd := { s₁ with st := Function.update s₁.st P s_mid }
        have hs2_cache : s2.cache = es0.h.cache := by
          cases sid with
          | none => exact hc2
          | some ik => exact (regSessMultiBucket_sessions_bound (q + 1) gMain tL t0 ik h2).1.trans hc2
        have hs2_book : s2.book = es0.h.book := by
          cases sid with
          | none => exact hb2
          | some ik => exact (regSessMultiBucket_sessions_bound (q + 1) gMain tL t0 ik h2).2.1.trans hb2
        have hsess_mid : SessBound q gMain rem h_mid :=
          sessBound_regSessOpt (fun τ => by rw [hs2]; exact hact.sess τ)
        have hep_mono : ∀ Q, s₀.epoch Q ≤ s_upd.epoch Q := fun Q => by
          dsimp only [s_upd]; by_cases hQ : Q = P
          · subst Q; rw [hs₁_epP]; omega
          · rw [hs₁_epQ Q hQ]
        have hst_vR : ∀ Q τ, (s_upd.st Q).vR τ = (es0.g.st Q).vR τ := fun Q τ => by
          by_cases hQ : Q = P <;> [subst Q; skip] <;> simp [s_upd, s_mid, hs₁_st, s₀, Function.update_of_ne, *]
        have hcache_old : ∀ τ Tc σc kV o, es0.h.cache τ = some (Tc, σc, kV, o) →
            h_mid.cache τ = some (Tc, σc, kV, o) := fun τ _ _ _ _ hc0 => by
          have hne : τ ≠ t0 := fun heq => by rw [heq, hc_t0_none] at hc0; exact nomatch hc0
          dsimp only [h_mid]; rw [Function.update_of_ne hne, hs2_cache, hc0]
        have hwf_upd : EngineWF s_upd :=
          ⟨(fun Q => by
             by_cases hQ : Q = P
             · subst Q; simpa [s_upd, s_mid, hs₁_st] using hact.wf.vp_id P
             · simpa [s_upd, Function.update_of_ne hQ, hs₁_st] using hact.wf.vp_id Q),
           (fun Q => by
             by_cases hQ : Q = P
             · subst Q; simp [s_upd, s_mid, hs₁_epP]
             · simpa [s_upd, Function.update_of_ne hQ, hs₁_st, hs₁_epQ Q hQ] using hact.wf.vp_tcur Q),
           (fun Q hsQ => by
             by_cases hQ : Q = P
             · subst Q; simp [s_upd, s_mid]
             · simp only [s_upd, Function.update_of_ne hQ, hs₁_st] at hsQ ⊢
               exact hact.wf.vp_vS_some Q hsQ),
           (fun rec hr => by
             rw [show s_upd.trans = s₀.trans from hs₁_trans] at hr
             rcases hact.wf.trans_wf rec hr with ⟨h1, h2, h3⟩
             exact ⟨h1, h2, h3.trans (hep_mono _)⟩),
           htL_s1⟩
        change s₁.epoch P ≤ qep ∧ P.sendsIn (s₁.epoch P) = true ∧
          ActiveInv q qep rem gMain tL par { g := s_upd, h := h_mid, abort := false } none ns sc
        refine ⟨by rw [hs₁_epP]; exact ht0_le_qep, by rw [hs₁_epP]; exact hsends1,
          rfl, by rw [show s_upd.win = s₀.win from hs₁_win]; exact hact.no_win,
          rfl, hsess_mid, hwf_upd, ?_, ?_, ?_⟩
        · -- `SlotSync`
          refine ⟨fun τ hcs => ?_, fun τ Tc σc kV sIdx hc_eq => ?_,
            fun Q sIdx hvSQ => ?_, fun Q τ sIdx hvrQ => ?_⟩
          · by_cases hτ : τ = t0
            · subst τ; exact ⟨ht0_ge1, by rw [hsender_t0]; simp [s_upd, hs₁_epP]⟩
            · simp only [h_mid, Function.update_of_ne hτ, hs2_cache] at hcs
              rcases hact.sync.cache_epoch τ hcs with ⟨h1, h2⟩; exact ⟨h1, h2.trans (hep_mono _)⟩
          · by_cases hτ : τ = t0
            · subst τ
              simp only [h_mid, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc_eq
              rcases hc_eq with ⟨_, _, _, hopt⟩
              cases hsid_v : sid with
              | none => simp [optIdx, reg, hsid_v, regSessOptMultiBucket] at hopt
              | some ik =>
                have hok := hsid.mp (by simp [hsid_v])
                have hreg := regSessMultiBucket_slotEpoch (Nat.succ_pos q) gMain tL t0 ik h2
                  (healEpoch_le_of_validGuess hok.2.2) (by rw [hs2]; exact sessBound_lt hact.sess t0)
                simp only [optIdx, reg, hsid_v, regSessOptMultiBucket, Option.some.injEq] at hopt
                rw [← hopt]; exact ⟨hreg.1, hok.2.2, hok.2.1⟩
            · simp only [h_mid, Function.update_of_ne hτ, hs2_cache] at hc_eq
              exact hact.sync.cache_inr τ Tc σc kV sIdx hc_eq
          · by_cases hQ : Q = P
            · subst Q; simp only [s_upd, Function.update_self, s_mid] at hvSQ ⊢
              cases hsid_v : sid with
              | none => simp [ssv, optIdx, reg, hsid_v, regSessOptMultiBucket] at hvSQ
              | some ik =>
                have hok := hsid.mp (by simp [hsid_v])
                have hreg := regSessMultiBucket_slotEpoch (Nat.succ_pos q) gMain tL t0 ik h2
                  (healEpoch_le_of_validGuess hok.2.2) (by rw [hs2]; exact sessBound_lt hact.sess t0)
                simp only [ssv, optIdx, reg, hsid_v, regSessOptMultiBucket, Option.some.injEq, Sum.inr.injEq] at hvSQ
                have hep_idx : slotEpoch (q + 1) gMain tL sIdx = t0 := by rw [← hvSQ]; exact hreg.1
                exact ⟨by omega, by simpa [hep_idx] using hok.2.2, by omega, fun _ => by omega,
                  fun _ => ⟨hep_idx, Or.inr (by simp [isHonestHdrMultiBucket, h_mid])⟩,
                  fun _ => Or.inr ⟨cOut.2.1, σ', kVal, by
                    simp [h_mid, optIdx, reg, hsid_v, regSessOptMultiBucket, hvSQ, hep_idx, cOut]⟩⟩
            · simp only [s_upd, Function.update_of_ne hQ, hs₁_st] at hvSQ ⊢
              have hv0 := hact.sync.vS_inr Q sIdx hvSQ
              exact ⟨hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2.1,
                fun hsQ => ⟨(hv0.2.2.2.2.1 hsQ).1, (hv0.2.2.2.2.1 hsQ).2.imp id
                  (isHonestHdr_update_cache_of_none hc_t0_none (by change Function.update s2.cache _ _ = _; rw [hs2_cache]))⟩,
                fun hgm => (hv0.2.2.2.2.2 hgm).imp id fun ⟨Tc, σc, kV, hc0⟩ => ⟨Tc, σc, kV, hcache_old _ _ _ _ _ hc0⟩⟩
          · rw [hst_vR] at hvrQ
            have hv0 := hact.sync.vR_inr Q τ sIdx hvrQ
            exact ⟨hv0.1, hv0.2.1, hv0.2.2.1, hv0.2.2.2.1,
              fun hgm => (hv0.2.2.2.2 hgm).imp id fun ⟨Tc, σc, kV, hc0⟩ => ⟨Tc, σc, kV, hcache_old _ _ _ _ _ hc0⟩⟩
        · -- `ForgedInv`
          intro hgf; have hf := hact.forged hgf
          refine ⟨fun sIdx x hx => isHonestHdr_update_cache_of_none (h := es0.h) (h' := h_mid)
              (val := (cOut.2.1, σ', kVal, optIdx)) hc_t0_none (by dsimp only [h_mid]; rw [hs2_cache])
              (hf.hdr_honest sIdx x (by simpa [h_mid, hs2_book] using hx)),
            fun sIdx hsc => by
              have hnh := hf.sc_not_healed sIdx hsc; dsimp only [s_upd]; rw [← hep]
              split_ifs
              · exact not_healedBy_leak hnh
              · exact hnh⟩
        · -- `MainInv`
          intro hgt; subst hgt; have hm := hact.main rfl
          have hfresh_t0 : validGuessBucketParAuth 1 tL par t0 = true →
              ns (slotOf q tL t0) = 0 ∧ sc (slotOf q tL t0) = none ∧
              es0.h.book (slotOf q tL t0) = none ∧ es0.h.sessions t0 = [] :=
            fun hvt0 => hm.fresh_above t0 ht0_ge1 (healEpoch_le_of_validGuess hvt0)
              (by rw [hsender_t0]; dsimp only [t0, s₀]; omega)
          have hsid_slot : ∀ ik, sid = some ik →
              (regSessMultiBucket (q + 1) true tL t0 ik h2).1 = slotOf q tL t0 ∧
              slotEpoch (q + 1) true tL (regSessMultiBucket (q + 1) true tL t0 ik h2).1 = t0 := by
            intro ik hik
            have hok := hsid.mp (by simp [hik])
            have hnil : h2.sessions t0 = [] := by rw [hs2]; exact (hfresh_t0 hok.2.2).2.2.2
            have hreg := regSessMultiBucket_slotEpoch (Nat.succ_pos q) true tL t0 ik h2
              (healEpoch_le_of_validGuess hok.2.2) (by rw [hnil]; exact Nat.succ_pos q)
            exact ⟨hreg.2.2 rfl hnil, hreg.1⟩
          refine ⟨?_, fun hv0 => by rw [hst_vR]; exact hm.vR0_init hv0,
            fun hB0 hv0 => by
              by_cases hPB : P = .B
              · dsimp only [s_upd] at hB0; rw [← hPB, hs₁_epP] at hB0; omega
              · simp only [s_upd, hs₁_epQ .B (Ne.symm hPB)] at hB0
                simpa [s_upd, Function.update_of_ne (Ne.symm hPB), hs₁_st] using hm.vS0_init hB0 hv0,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro τ h1 htH hlt
            have hne_τ : τ ≠ t0 := fun heq => by subst heq; rw [hsender_t0] at hlt; simp [s_upd, hs₁_epP] at hlt
            have hf := hm.fresh_above τ h1 htH (lt_of_le_of_lt (hep_mono _) hlt)
            refine ⟨hf.1, hf.2.1, by simp [h_mid, hs2_book, hf.2.2.1], ?_⟩
            cases sid with
            | none => simpa [h_mid, s2, reg, regSessOptMultiBucket, hs2] using hf.2.2.2
            | some ik =>
              have hb := regSessMultiBucket_sessions_bound (q + 1) true tL t0 ik h2
              simpa [h_mid, s2, reg, regSessOptMultiBucket, hb.2.2.1 τ hne_τ, hs2] using hf.2.2.2
          · intro Q ss h1 hsQ hvSQ
            by_cases hQ : Q = P
            · subst Q; simp only [s_upd, Function.update_self, s_mid] at hvSQ ⊢
              cases hsid_v : sid with
              | none => exact ⟨cOut.2.1, σ', kVal, by simp [h_mid, optIdx, reg, hsid_v, regSessOptMultiBucket, cOut]⟩
              | some _ => simp [ssv, optIdx, reg, hsid_v, regSessOptMultiBucket] at hvSQ
            · simp only [s_upd, Function.update_of_ne hQ, hs₁_st] at h1 hsQ hvSQ ⊢
              rcases hm.vS_inl_cache Q ss h1 hsQ hvSQ with ⟨Tc, σc, kV, hc0⟩
              exact ⟨Tc, σc, kV, hcache_old _ _ _ _ _ hc0⟩
          · intro Q τ h1 hc_none
            have hne : τ ≠ t0 := fun heq => by subst τ; simp [h_mid] at hc_none
            simp only [h_mid, Function.update_of_ne hne, hs2_cache] at hc_none
            rw [hst_vR]; exact hm.vR_none_of_cache_none Q τ h1 hc_none
          · refine ⟨?_, ?_, fun Q τ sIdx hvrQ => hm.slot_canon.2.2.1 Q τ sIdx (by rwa [hst_vR] at hvrQ), ?_, ?_⟩
            · intro Q sIdx hvSQ
              by_cases hQ : Q = P
              · subst Q; simp only [s_upd, Function.update_self, s_mid] at hvSQ
                cases hsid_v : sid with
                | none => simp [ssv, optIdx, reg, hsid_v, regSessOptMultiBucket] at hvSQ
                | some ik =>
                  simp only [ssv, optIdx, reg, hsid_v, regSessOptMultiBucket, Option.some.injEq, Sum.inr.injEq] at hvSQ
                  rcases hsid_slot ik hsid_v with ⟨h1, h2⟩; rw [← hvSQ, h2, h1]
              · simp only [s_upd, Function.update_of_ne hQ, hs₁_st] at hvSQ; exact hm.slot_canon.1 Q sIdx hvSQ
            · intro τ Tc σc kV sIdx hc_eq
              by_cases hτ : τ = t0
              · subst τ; simp only [h_mid, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc_eq
                rcases hc_eq with ⟨_, _, _, hopt⟩
                cases hsid_v : sid with
                | none => simp [optIdx, reg, hsid_v, regSessOptMultiBucket] at hopt
                | some ik =>
                  simp only [optIdx, reg, hsid_v, regSessOptMultiBucket, Option.some.injEq] at hopt
                  rw [← hopt, (hsid_slot ik hsid_v).1]
              · simp only [h_mid, Function.update_of_ne hτ, hs2_cache] at hc_eq
                exact hm.slot_canon.2.1 τ Tc σc kV sIdx hc_eq
            · intro sIdx hb_ne
              simp only [h_mid, hs2_book] at hb_ne
              rcases hm.slot_canon.2.2.2.1 sIdx hb_ne with ⟨hsl, hv, hle, h0_or⟩
              exact ⟨hsl, hv, hle, h0_or.imp id fun ⟨Tc, σc, kV, hc0⟩ => ⟨Tc, σc, kV, hcache_old _ _ _ _ _ hc0⟩⟩
            · intro τ Tc σc kV sIdx rs hc_eq; rw [hst_vR]
              by_cases hτ : τ = t0
              · subst τ; rw [hm.vR_none_of_cache_none (Party.receiverOf t0) t0 ht0_ge1 hc_t0_none]; simp
              · simp only [h_mid, Function.update_of_ne hτ, hs2_cache] at hc_eq
                exact hm.slot_canon.2.2.2.2 τ Tc σc kV sIdx rs hc_eq
          · intro Q sIdx hvSQ hsQ
            by_cases hQ : Q = P
            · subst Q; simp only [s_upd, Function.update_self, s_mid] at hvSQ
              cases hsid_v : sid with
              | none => simp [ssv, optIdx, reg, hsid_v, regSessOptMultiBucket] at hvSQ
              | some ik =>
                have hfr := hfresh_t0 (hsid.mp (by simp [hsid_v])).2.2
                simp only [ssv, optIdx, reg, hsid_v, regSessOptMultiBucket, Option.some.injEq, Sum.inr.injEq] at hvSQ
                rw [← hvSQ, (hsid_slot ik hsid_v).1]
                exact ⟨by simp [s_upd, hs₁_idxP, hfr.1], by simp [h_mid, ← hsid_v, hs2_book, hfr.2.2.1, hfr.1]⟩
            · simp only [s_upd, Function.update_of_ne hQ, hs₁_st] at hvSQ hsQ
              have his := hm.idx_sync Q sIdx hvSQ hsQ
              exact ⟨by dsimp only [s_upd]; rw [hs₁_idxQ Q hQ]; exact his.1, by simpa [h_mid, hs2_book] using his.2⟩
          · intro rec hr hv_r hle_r hcache_or
            rw [show s_upd.trans = s₀.trans from hs₁_trans] at hr
            have hne_r : rec.pos.epoch ≠ t0 := fun heq => by
              rcases hact.wf.trans_wf rec hr with ⟨_, h2_r, h3⟩
              rw [h2_r, heq, hsender_t0] at h3; dsimp only [t0, s₀] at h3; omega
            exact hm.trans_idx rec hr hv_r hle_r (hcache_or.imp id fun ⟨Tc, σc, kV, hc⟩ => by
              simp only [h_mid, Function.update_of_ne hne_r, hs2_cache] at hc; exact ⟨Tc, σc, kV, hc⟩)
          · intro sIdx x hx
            have ⟨hbn, r_mem⟩ := hm.fsTrans_sub sIdx x (by simpa [h_mid, hs2_book] using hx)
            exact ⟨by dsimp only [h_mid]; rw [hs2_book]; exact hbn,
              by dsimp only [s_upd]; rw [hs₁_trans]; exact r_mem⟩
          · intro τ hle_τ hv_τ hinl
            by_cases hτ : τ = t0
            · subst τ
              have hpl1 : postLeak tL s₁ = true := by
                rcases hinl with ⟨_, _, _, hc_eq⟩ | ⟨_, hvr_eq⟩
                · simp only [h_mid, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc_eq
                  rcases hc_eq with ⟨_, _, _, hopt⟩
                  cases hsid_v : sid with
                  | some _ => simp [optIdx, reg, hsid_v, regSessOptMultiBucket] at hopt
                  | none =>
                    cases hpl : postLeak tL s₁ with
                    | true => rfl
                    | false =>
                      have := hsid.mpr ⟨hpl, ht0_le_qep.trans (Nat.le_succ _), hv_τ⟩; simp [hsid_v] at this
                · rw [hst_vR, hm.vR_none_of_cache_none _ t0 ht0_ge1 hc_t0_none] at hvr_eq; exact nomatch hvr_eq
              unfold postLeak at hpl1
              cases hstL : s₁.tL with
              | none => simp [hstL] at hpl1
              | some cur =>
                rw [hstL] at hpl1
                have hcur_mem : cur ∈ s₁.leaks := by rw [htL_s1, List.max?_eq_some_iff] at hstL; exact hstL.1
                refine ⟨cur, hcur_mem, hpl1, ?_⟩
                by_cases hlt_c : cur < t0
                · exact Or.inl hlt_c
                · refine Or.inr ⟨Nat.le_of_not_lt hlt_c, fun rec hr heq_ep => ?_⟩
                  rw [show s_upd.trans = s₀.trans from hs₁_trans] at hr
                  rcases hact.wf.trans_wf rec hr with ⟨_, h2_r, h3⟩
                  rw [h2_r, heq_ep, hsender_t0] at h3; dsimp only [t0, s₀] at h3; omega
            · have hinl0 : (∃ Tc σc kV, es0.h.cache τ = some (Tc, σc, kV, none)) ∨
                  (∃ rs, (s₀.st (Party.receiverOf τ)).vR τ = some (.inl rs)) := by
                rcases hinl with ⟨Tc, σc, kV, hc_eq⟩ | ⟨rs, hvr_eq⟩
                · simp only [h_mid, Function.update_of_ne hτ, hs2_cache] at hc_eq; exact Or.inl ⟨Tc, σc, kV, hc_eq⟩
                · rw [hst_vR] at hvr_eq; exact Or.inr ⟨rs, hvr_eq⟩
              rcases hm.inl_comp τ hle_τ hv_τ hinl0 with ⟨cur, hcur, hlt, hbr⟩
              exact ⟨cur, hs₁_leaks_sub cur hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
                ⟨hle', fun rec hr heq => by rw [hs₁_comp]; exact hc rec (by simpa [s_upd, hs₁_trans] using hr) heq⟩⟩
          · intro sIdx c hsc
            rcases hm.sc_comp sIdx c hsc with ⟨hsl, hv, hle, cur, hcur, hlt, hbr⟩
            exact ⟨hsl, hv, hle, cur, hs₁_leaks_sub cur hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
              ⟨hle', fun rec hr heq hci => by rw [hs₁_comp]; exact hc rec (by simpa [s_upd, hs₁_trans] using hr) heq hci⟩⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        exact S.pure _ fun _ _ hact => by
          rw [hs₁_st, hact.wf.vp_id P, hact.wf.vp_tcur P] at hcond; exact absurd hsends1 hcond
  · simp only [hsends1, Bool.false_eq_true, ↓reduceIte] at hep
    by_cases hqep_lt : qep < s₀.epoch P
    · simp [hqep_lt] at hep
    · simp only [hqep_lt, ↓reduceIte, Option.some.injEq] at hep; subst hep
      have hsends0 := sendsIn_of_sendsIn_add_one_eq_false (by simpa using hsends1)
      by_cases hcond : (s₀.st P).id.sendsIn ((s₀.st P).tcur + 1) = true
      · simp only [hcond, ↓reduceIte]
        exact S.conseq (Pre₁ := fun _ _ => False) (Post₁ := fun _ _ _ => False) S.exfalso
          (fun _ _ hact => by rw [hact.wf.vp_id P, hact.wf.vp_tcur P] at hcond; exact absurd hcond hsends1)
          (fun _ _ _ h => False.elim h)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        exact S.pure _ fun _ _ hact => by
          have hupd : { s₀ with st := Function.update s₀.st P (s₀.st P) } = s₀ := by simp
          dsimp only; rw [hupd]
          exact ⟨Nat.le_of_not_lt hqep_lt, hsends0,
            ⟨rfl, hact.no_win, rfl, sessBound_mono_noop hact.sess rfl, hact.wf, hact.sync, hact.forged, hact.main⟩⟩

private theorem fsSend_record_hoare (S : FSFalseSemantics SS RS T M C) (q qep rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool) (P : Party) (m : M)
    (s₁ : MBCtx Γ T RSt SS RS M C) (s_mid : MBVP Γ T RSt SS RS) (h_mid : MBSt T RSt K I C)
    (hqep_le : s₁.epoch P ≤ qep) (hsends : P.sendsIn (s₁.epoch P) = true) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    let s_upd := { s₁ with st := Function.update s₁.st P s_mid }
    let hdr : Header T := (s_mid.tcur, s_mid.curCkaMsg)
    S.H (ActiveInv q qep rem gMain tL par { g := s_upd, h := h_mid, abort := false } none)
      (fun (p : Option (MBVP Γ T RSt SS RS × (Header T × (ℕ × C))) × MBSt T RSt K I C) ns' sc' =>
        match p.1 with
        | none => True
        | some (st', ct) =>
          let recE : Record M (Header T × (ℕ × C)) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
          ActiveInv q qep rem gMain tL par
            { g := s₁.record 3 P st' recE false, h := p.2, abort := false } none ns' sc')
      ((match s_mid.vS with
        | none => Pure.pure (some (s_mid, (hdr, default)))
        | some v => do
          match ← hk.fsSend s₁ P s_mid.tcur v hdr m none with
          | none => Pure.pure none
          | some (v', e) => Pure.pure (some ({ s_mid with vS := some v' }, (hdr, e)))).run h_mid) := by
  intro hk s_upd hdr
  have hsender : Party.senderOf (s₁.epoch P) = P := senderOf_eq_of_sendsIn hsends
  cases hvS : s_mid.vS with
  | none =>
    simp only [StateT.run_pure]
    exact S.pure _ fun _ _ hact => by
      have htcur : s_mid.tcur = s₁.epoch P := by simpa [s_upd] using hact.wf.vp_tcur P
      have hsome := hact.wf.vp_vS_some P (by simpa [s_upd, htcur] using hsends)
      simp [s_upd, hvS] at hsome
  | some v =>
    dsimp only [hk, hooksFSMultiBucketAuth]
    cases v with
    | inl ss =>
      simp only [StateT.run_bind, StateT.run_pure, pure_bind]
      refine S.pure _ fun ns sc hact => ?_
      let st' := { s_mid with vS := some (Sum.inl (fs.send ss hdr m).1 : SS ⊕ ℕ) }
      let ct : Header T × (ℕ × C) := (hdr, (fs.send ss hdr m).2)
      let recE : Record M (Header T × (ℕ × C)) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
      let s' := s₁.record 3 P st' recE false
      have htcur : s_mid.tcur = s₁.epoch P := by simpa [s_upd] using hact.wf.vp_tcur P
      have hst_ne : ∀ {Q}, Q ≠ P → s'.st Q = s_upd.st Q := fun hQ => by
        simp [s', s_upd, GameState.record, Function.update_of_ne hQ]
      have hst_vR : ∀ Q τ, (s'.st Q).vR τ = (s_upd.st Q).vR τ := fun Q τ => by
        by_cases hQ : Q = P
        · subst Q; simp [s', s_upd, st', GameState.record]
        · rw [hst_ne hQ]
      change ActiveInv q qep rem gMain tL par { g := s', h := h_mid, abort := false } none ns sc
      refine ⟨rfl, hact.no_win, rfl, hact.sess,
        ⟨(fun Q => by
           by_cases hQ : Q = P
           · subst Q; simpa [s', GameState.record, st', s_upd] using hact.wf.vp_id P
           · rw [hst_ne hQ]; exact hact.wf.vp_id Q),
         (fun Q => by
           by_cases hQ : Q = P
           · subst Q; simp [s', GameState.record, st', htcur]
           · rw [hst_ne hQ]; exact hact.wf.vp_tcur Q),
         (fun Q hsQ => by
           by_cases hQ : Q = P
           · subst Q; simp [s', GameState.record, st']
           · rw [hst_ne hQ] at hsQ ⊢; exact hact.wf.vp_vS_some Q hsQ),
         (fun r hr => by
           simp only [s', GameState.record, List.mem_cons] at hr
           rcases hr with rfl | hr0
           · exact ⟨htcur, hsender.symm, by simp [recE, s', GameState.record]⟩
           · exact hact.wf.trans_wf r hr0),
         hact.wf.tL_eq⟩,
        ⟨hact.sync.cache_epoch, hact.sync.cache_inr,
         (fun Q idx hvQ => by
           by_cases hQ : Q = P
           · subst Q; simp [s', GameState.record, st'] at hvQ
           · rw [hst_ne hQ] at hvQ ⊢; exact hact.sync.vS_inr Q idx hvQ),
         fun Q τ idx hvrQ => hact.sync.vR_inr Q τ idx (by rwa [hst_vR] at hvrQ)⟩,
        fun hgf => ⟨(hact.forged hgf).hdr_honest, (hact.forged hgf).sc_not_healed⟩, fun hgt => ?_⟩
      subst hgt; have hm := hact.main rfl
      refine ⟨hm.fresh_above, fun hv0 => by rw [hst_vR]; exact hm.vR0_init hv0,
        (fun hB0 hv0 => by
          have hvB := hm.vS0_init hB0 hv0
          by_cases hPB : P = .B
          · subst P; simp [s_upd, hvS] at hvB
          · rw [hst_ne (Ne.symm hPB)]; exact hvB),
        (fun Q ss' h1 hsQ hvSQ => by
          by_cases hQ : Q = P
          · subst Q; simp only [s', GameState.record, Function.update_self, st'] at h1 hsQ
            simpa [s', s_upd, GameState.record, st'] using hm.vS_inl_cache P ss
              (by simpa [s_upd] using h1) (by simpa [s_upd] using hsQ) (by simp [s_upd, hvS])
          · rw [hst_ne hQ] at h1 hsQ hvSQ ⊢; exact hm.vS_inl_cache Q ss' h1 hsQ hvSQ),
        fun Q τ h1 hc0 => by rw [hst_vR]; exact hm.vR_none_of_cache_none Q τ h1 hc0,
        ⟨(fun Q idx hvQ => by
           by_cases hQ : Q = P
           · subst Q; simp [s', GameState.record, st'] at hvQ
           · rw [hst_ne hQ] at hvQ; exact hm.slot_canon.1 Q idx hvQ),
         hm.slot_canon.2.1, fun Q τ idx hvrQ => hm.slot_canon.2.2.1 Q τ idx (by rwa [hst_vR] at hvrQ),
         hm.slot_canon.2.2.2.1, fun τ Tc σc kV idx rs hc_eq => by
           rw [hst_vR]; exact hm.slot_canon.2.2.2.2 τ Tc σc kV idx rs hc_eq⟩,
        (fun Q idx hvQ hsQ => by
          by_cases hQ : Q = P
          · subst Q; simp [s', GameState.record, st'] at hvQ
          · rw [hst_ne hQ] at hvQ hsQ
            simpa [s', GameState.record, Function.update_of_ne hQ] using hm.idx_sync Q idx hvQ hsQ),
        fun r hr hv_r hle_r hcache_or => by
          simp only [s', GameState.record, List.mem_cons] at hr
          rcases hr with rfl | hr0
          · dsimp only [recE] at hv_r hle_r hcache_or
            rcases hcache_or with h0 | ⟨_, _, _, hc_some⟩
            · have hPB : P = .B := by have := hsender; rw [h0] at this; exact this.symm
              subst P; rw [h0] at hv_r; have hvB := hm.vS0_init h0 hv_r; simp [s_upd, hvS] at hvB
            · have hge1 := (hact.sync.cache_epoch _ (by rw [hc_some]; rfl)).1
              rcases hm.vS_inl_cache P ss (by simp [s_upd, htcur, hge1])
                (by simp [s_upd, htcur, hsends]) (by simp [s_upd, hvS]) with ⟨_, _, _, hc_none⟩
              simp only [s_upd, Function.update_self, htcur, hc_some] at hc_none; exact nomatch hc_none
          · exact hm.trans_idx r hr0 hv_r hle_r hcache_or,
        fun idx x hx => by
          rcases hm.fsTrans_sub idx x hx with ⟨hb, r0, hr0, hp0, hc0, hi0⟩
          exact ⟨hb, r0, List.mem_cons_of_mem _ hr0, hp0, hc0, hi0⟩,
        fun τ hle_τ hv_τ hinl => by
          have hs'_rec : s' = s_upd.record 3 P st' recE false := by simp [s', s_upd, GameState.record, GameState.safeCh]; rfl
          have hinl0 : (∃ Tc σc kV, h_mid.cache τ = some (Tc, σc, kV, none)) ∨
              (∃ rs, (s_upd.st (Party.receiverOf τ)).vR τ = some (.inl rs)) :=
            hinl.imp id fun ⟨rs, hR⟩ => ⟨rs, by rwa [hst_vR] at hR⟩
          rcases hm.inl_comp τ hle_τ hv_τ hinl0 with ⟨cur, hcur, hlt, hbr⟩
          exact ⟨cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
            ⟨hle', fun r hr heq => by
              dsimp only at hr ⊢; rw [hs'_rec] at hr ⊢
              exact record_comp_branch (Q := fun _ => True) hact.wf hcur hle'
                (fun r0 hr0 he0 _ => hc r0 hr0 he0) r hr heq trivial⟩⟩,
        fun idx c hsc => by
          have hs'_rec : s' = s_upd.record 3 P st' recE false := by simp [s', s_upd, GameState.record, GameState.safeCh]; rfl
          rcases hm.sc_comp idx c hsc with ⟨hsl, hv, hle, cur, hcur, hlt, hbr⟩
          exact ⟨hsl, hv, hle, cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
            ⟨hle', fun r hr heq hci => by
              dsimp only at hr ⊢; rw [hs'_rec] at hr ⊢
              exact record_comp_branch (Q := fun r => c < r.pos.idx) hact.wf hcur hle'
                hc r hr heq hci⟩⟩⟩
    | inr sIdx =>
      simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      let cond := !(s₁.safeCh 3 P) && !((h_mid.book sIdx).getD {}).sCorr
      refine S.bind (lazy_cs_hoare S cond sIdx h_mid) fun ⟨ok, h1⟩ => ?_
      cases ok with
      | false => simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ _ => trivial
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, bind_assoc]
        refine S.bind (S.tr sIdx hdr m h1) fun ⟨e?, h2⟩ => ?_
        cases e? with
        | none => simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ _ => trivial
        | some e =>
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, bind_assoc]
          refine S.pure _ fun ns' sc' ⟨hh2, ns, sc1,
              ⟨sc0, hact, hc1, hs1, hcnt1, hftr1, hbne1, hc_false, _, hc_true⟩, hsc_eq, htr_br⟩ => ?_
          subst h2; subst sc1
          rcases htr_br with ⟨h, _⟩ | ⟨ct0, he_eq, hns'⟩
          · exact nomatch h
          cases he_eq
          have htcur : s_mid.tcur = s₁.epoch P := by simpa [s_upd] using hact.wf.vp_tcur P
          have hvSr := hact.sync.vS_inr P sIdx (by simp [s_upd, hvS])
          have hep_sIdx : slotEpoch (q + 1) gMain tL sIdx = s₁.epoch P := by
            simpa [s_upd, htcur] using (hvSr.2.2.2.2.1 (by simpa [s_upd, htcur] using hsends)).1
          let b1 := (h1.book sIdx).getD {}
          let cnt' := b1.fsCount + 1
          let b' : FSMultiBook T (ℕ × C) :=
            { b1 with fsCount := cnt', fsTrans := (cnt', hdr, (ns sIdx + 1, ct0)) :: b1.fsTrans }
          let h' : MBSt T RSt K I C := { h1 with book := Function.update h1.book sIdx (some b') }
          have hst'_eq : ({ s_mid with vS := some (Sum.inr sIdx : SS ⊕ ℕ) } : MBVP Γ T RSt SS RS) = s_mid := by
            cases s_mid; simp at hvS ⊢; exact hvS.symm
          let ct : Header T × (ℕ × C) := (hdr, (ns sIdx + 1, ct0))
          let recE : Record M (Header T × (ℕ × C)) := ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, m, ct⟩
          let s' := s₁.record 3 P s_mid recE false
          change ActiveInv q qep rem gMain tL par
            { g := s₁.record 3 P { s_mid with vS := some (Sum.inr sIdx) } recE false,
              h := h', abort := false } none ns' sc'
          rw [hst'_eq]
          change ActiveInv q qep rem gMain tL par { g := s', h := h', abort := false } none ns' sc'
          have hs'_st : s'.st = s_upd.st := rfl
          have hsync' := hact.sync.of_cache_eq (h' := h') (by dsimp only [h']; exact hc1)
          refine ⟨rfl, hact.no_win, rfl, fun τ => by dsimp only [h']; rw [hs1]; exact hact.sess τ,
            ⟨hact.wf.vp_id, hact.wf.vp_tcur, hact.wf.vp_vS_some, fun r hr => by
              simp only [s', GameState.record, List.mem_cons] at hr
              rcases hr with rfl | hr0
              · exact ⟨htcur, hsender.symm, by simp [recE, s', GameState.record]⟩
              · exact hact.wf.trans_wf r hr0, hact.wf.tL_eq⟩,
            ⟨hsync'.cache_epoch, hsync'.cache_inr, hsync'.vS_inr, hsync'.vR_inr⟩, ?_, ?_⟩
          · intro hgf; subst hgf; have hf := hact.forged rfl
            refine ⟨fun idx x hx => ?_, fun idx hsc_ne => ?_⟩
            · have hhdr_eq : isHonestHdrMultiBucket h' x.2.1 = isHonestHdrMultiBucket h_mid x.2.1 := by
                simp [isHonestHdrMultiBucket, h', hc1]
              rw [hhdr_eq]
              by_cases hi : idx = sIdx
              · subst idx; simp only [h', Function.update_self, Option.getD_some, b', List.mem_cons] at hx
                rcases hx with rfl | hx0
                · have hge1 := hvSr.2.2.2.1 rfl
                  rcases (hvSr.2.2.2.2.1 (by simpa [s_upd, htcur] using hsends)).2 with h0 | hhdr
                  · simp [s_upd, htcur] at h0; rw [hep_sIdx, h0] at hge1; omega
                  · simpa [s_upd, hdr] using hhdr
                · rw [hftr1 sIdx] at hx0; exact hf.hdr_honest sIdx x hx0
              · simp only [h', Function.update_of_ne hi, hftr1 idx] at hx; exact hf.hdr_honest idx x hx
            · cases hcond : cond with
              | false => rw [(hc_false hcond).2.2] at hsc_ne; exact hf.sc_not_healed idx hsc_ne
              | true =>
                rw [(hc_true trivial hcond).1] at hsc_ne
                by_cases hi : idx = sIdx
                · subst idx; simp only [cond, Bool.and_eq_true, Bool.not_eq_true'] at hcond
                  rw [hep_sIdx]; exact hcond.1
                · simp only [Function.update_of_ne hi] at hsc_ne; exact hf.sc_not_healed idx hsc_ne
          · intro hgt; subst hgt; have hm := hact.main rfl
            have hsl_sIdx : sIdx = slotOf q tL (s₁.epoch P) := by
              have := hm.slot_canon.1 P sIdx (by simp [s_upd, hvS]); rwa [hep_sIdx] at this
            have his_P := hm.idx_sync P sIdx (by simp [s_upd, hvS]) (by simpa [s_upd, htcur] using hsends)
            have hcnt_eq : cnt' = ns sIdx + 1 := by dsimp only [cnt', b1]; rw [hcnt1 sIdx, his_P.2]
            have hidx_eq : s₁.idx P + 1 = ns sIdx + 1 := by have : s₁.idx P = ns sIdx := his_P.1; omega
            refine ⟨?_, hm.vR0_init, hm.vS0_init,
              fun Q ss' h1_Q hsQ hvSQ => by
                have h := hm.vS_inl_cache Q ss' (hs'_st ▸ h1_Q) (hs'_st ▸ hsQ) (hs'_st ▸ hvSQ)
                rw [hs'_st]; simpa [h', hc1] using h,
              fun Q τ h1_τ hc0 => hm.vR_none_of_cache_none Q τ h1_τ (by simpa [h', hc1] using hc0),
              ⟨hm.slot_canon.1, fun τ Tc σc kV idx hc => hm.slot_canon.2.1 τ Tc σc kV idx (by simpa [h', hc1] using hc),
               hm.slot_canon.2.2.1, ?_, fun τ Tc σc kV idx rs hc =>
                 hm.slot_canon.2.2.2.2 τ Tc σc kV idx rs (by simpa [h', hc1] using hc)⟩,
              ?_, ?_, ?_, ?_, ?_⟩
            · intro τ h1_τ htH hlt
              have hne_τ : τ ≠ s₁.epoch P := fun heq => by
                subst τ; rw [hsender] at hlt; dsimp only [s', GameState.record] at hlt; omega
              have hne_s : slotOf q tL τ ≠ sIdx := by
                rw [hsl_sIdx]; exact fun heq => hne_τ (slotOf_inj htH
                  (healEpoch_le_of_validGuess (by simpa [hep_sIdx] using hvSr.2.1)) heq)
              have hf := hm.fresh_above τ h1_τ htH hlt
              exact ⟨by rw [hns', Function.update_of_ne hne_s]; exact hf.1,
                by cases hcond : cond with
                   | false => rw [(hc_false hcond).2.2]; exact hf.2.1
                   | true => rw [(hc_true trivial hcond).1, Function.update_of_ne hne_s]; exact hf.2.1,
                by dsimp only [h']; rw [Function.update_of_ne hne_s, hbne1 _ hne_s]; exact hf.2.2.1,
                by dsimp only [h']; rw [hs1]; exact hf.2.2.2⟩
            · intro idx hb_ne
              by_cases hi : idx = sIdx
              · subst idx; exact ⟨by rw [hep_sIdx]; exact hsl_sIdx, hvSr.2.1, hvSr.2.2.1,
                  (hvSr.2.2.2.2.2 rfl).imp id fun ⟨Tc, σc, kV, hc⟩ => ⟨Tc, σc, kV, by simpa [h', hc1] using hc⟩⟩
              · simp only [h', Function.update_of_ne hi, hbne1 _ hi] at hb_ne
                rcases hm.slot_canon.2.2.2.1 idx hb_ne with ⟨h1', h2', h3', h4'⟩
                exact ⟨h1', h2', h3', h4'.imp id fun ⟨Tc, σc, kV, hc⟩ => ⟨Tc, σc, kV, by simpa [h', hc1] using hc⟩⟩
            · intro Q idx hvQ hsQ
              by_cases hQ : Q = P
              · subst Q; have : idx = sIdx := by simp [s', GameState.record, hvS] at hvQ; exact hvQ.symm
                subst idx; exact ⟨by simp [s', GameState.record, recE, hns', hidx_eq], by simp [h', b', hcnt_eq, hns']⟩
              · have his := hm.idx_sync Q idx hvQ hsQ
                have hne_idx : idx ≠ sIdx := fun heq => by
                  subst idx; have hepQ := ((hact.sync.vS_inr Q sIdx hvQ).2.2.2.2.1 hsQ).1
                  have hsndQ : Party.senderOf (slotEpoch (q + 1) true tL sIdx) = Q := by
                    rw [hepQ]; exact senderOf_eq_of_sendsIn hsQ
                  rw [hep_sIdx, hsender] at hsndQ; exact hQ hsndQ.symm
                exact ⟨by dsimp only [s', GameState.record]; rw [Function.update_of_ne hQ, hns',
                    Function.update_of_ne hne_idx]; exact his.1,
                  by simp [h', Function.update_of_ne hne_idx, hcnt1 idx, hns']; exact his.2⟩
            · intro r hr hv_r hle_r hcache_or
              simp only [s', GameState.record, List.mem_cons] at hr
              rcases hr with rfl | hr0
              · dsimp only [recE]; rw [← hsl_sIdx, hns', Function.update_self, hidx_eq]; exact ⟨le_rfl, rfl⟩
              · rcases hm.trans_idx r hr0 hv_r hle_r (hcache_or.imp id fun ⟨Tc, σc, kV, hc⟩ =>
                  ⟨Tc, σc, kV, by simpa [h', hc1] using hc⟩) with ⟨h1', h2'⟩
                refine ⟨h1'.trans ?_, h2'⟩; rw [hns']
                by_cases hs : slotOf q tL r.pos.epoch = sIdx
                · rw [hs, Function.update_self]; omega
                · rw [Function.update_of_ne hs]
            · intro idx x hx
              by_cases hi : idx = sIdx
              · subst idx; simp only [h', Function.update_self, Option.getD_some, b', List.mem_cons] at hx
                refine ⟨by simp [h'], ?_⟩
                rcases hx with rfl | hx0
                · exact ⟨recE, by simp [s', GameState.record], by simp [recE, hep_sIdx, hsender, hidx_eq, hcnt_eq], rfl, hcnt_eq.symm⟩
                · rw [hftr1 sIdx] at hx0; rcases hm.fsTrans_sub sIdx x hx0 with ⟨_, r0, hr0, hp0, hc0, hi0⟩
                  exact ⟨r0, List.mem_cons_of_mem _ hr0, hp0, hc0, hi0⟩
              · simp only [h', Function.update_of_ne hi, hftr1 idx] at hx
                rcases hm.fsTrans_sub idx x hx with ⟨hb0, r0, hr0, hp0, hc0, hi0⟩
                exact ⟨by simpa [h', Function.update_of_ne hi, hbne1 _ hi] using hb0,
                  r0, List.mem_cons_of_mem _ hr0, hp0, hc0, hi0⟩
            · intro τ hle_τ hv_τ hinl
              have hs'_rec : s' = s_upd.record 3 P s_mid recE false := by simp [s', s_upd, GameState.record, GameState.safeCh]; rfl
              rcases hm.inl_comp τ hle_τ hv_τ (hinl.imp (fun ⟨Tc, σc, kV, hc⟩ => ⟨Tc, σc, kV, by simpa [h', hc1] using hc⟩) id)
                with ⟨cur, hcur, hlt, hbr⟩
              exact ⟨cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
                ⟨hle', fun r hr heq => by
                  dsimp only at hr ⊢; rw [hs'_rec] at hr ⊢
                  exact record_comp_branch (Q := fun _ => True) hact.wf hcur hle'
                    (fun r0 hr0 he0 _ => hc r0 hr0 he0) r hr heq trivial⟩⟩
            · intro idx c hsc
              have hsc_mid : (idx = sIdx ∧ cond = true ∧ sc0 sIdx = none ∧ c = ns sIdx) ∨ sc0 idx = some c := by
                cases hcond : cond with
                | false => rw [(hc_false hcond).2.2] at hsc; exact Or.inr hsc
                | true =>
                  rw [(hc_true trivial hcond).1] at hsc
                  by_cases hi : idx = sIdx
                  · subst idx; simp only [Function.update_self, Option.some.injEq] at hsc
                    cases hsc0_v : sc0 sIdx with
                    | some _ => rw [hsc0_v] at hsc; exact Or.inr (congrArg some hsc)
                    | none => rw [hsc0_v] at hsc; exact Or.inl ⟨rfl, rfl, rfl, hsc.symm⟩
                  · simp only [Function.update_of_ne hi] at hsc; exact Or.inr hsc
              rcases hsc_mid with ⟨rfl, hcond_t, _, rfl⟩ | hsc0_eq
              · simp only [cond, Bool.and_eq_true, Bool.not_eq_true'] at hcond_t
                have hh_t0 : healedBy tL 3 (s₁.epoch P) = true := by
                  have hv := hvSr.2.1; rw [hep_sIdx] at hv
                  simp only [validGuessBucketParAuth, lastLeakGuessAdmissible, Bool.and_eq_true] at hv; exact hv.1
                rcases leak_witness_of_not_healedBy_s hact.wf hcond_t.1 hh_t0 with ⟨cur, hcur, hlt⟩
                refine ⟨by rw [hep_sIdx]; exact hsl_sIdx, hvSr.2.1, hvSr.2.2.1, cur, hcur, hlt, ?_⟩
                by_cases hlt_c : cur < slotEpoch (q + 1) true tL idx
                · exact Or.inl hlt_c
                · refine Or.inr ⟨Nat.le_of_not_lt hlt_c, fun r hr heq_ep hlt_idx => ?_⟩
                  simp only [s', GameState.record, List.mem_cons] at hr
                  rcases hr with rfl | hr0
                  · simp [s', GameState.record, hcond_t.1]
                  · have hcor : r.pos.epoch = 0 ∨ ∃ Tc σc kV, h_mid.cache r.pos.epoch =
                        some (Tc, σc, kV, some (slotOf q tL r.pos.epoch)) := by
                      rw [show slotOf q tL r.pos.epoch = idx by rw [heq_ep, hep_sIdx, ← hsl_sIdx], heq_ep]
                      exact hvSr.2.2.2.2.2 rfl
                    have hri := hm.trans_idx r hr0 (by simpa [heq_ep] using hvSr.2.1)
                      (by simpa [heq_ep] using hvSr.2.2.1) hcor
                    rw [heq_ep, hep_sIdx, ← hsl_sIdx] at hri; omega
              · have hs'_rec : s' = s_upd.record 3 P s_mid recE false := by simp [s', s_upd, GameState.record, GameState.safeCh]; rfl
                rcases hm.sc_comp idx c hsc0_eq with ⟨hsl, hv, hle, cur, hcur, hlt, hbr⟩
                exact ⟨hsl, hv, hle, cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
                  ⟨hle', fun r hr heq hci => by
                    dsimp only at hr ⊢; rw [hs'_rec] at hr ⊢
                    exact record_comp_branch (Q := fun r => c < r.pos.idx) hact.wf hcur hle'
                      hc r hr heq hci⟩⟩

private theorem i1_send_active_hoare (S : FSFalseSemantics SS RS T M C) (q qep maxSkip rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool) (P : Party) (m : M) (r : Option CCoins)
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    S.H (ActiveInv q qep (rem + 1) gMain tL par st.1 st.2)
      (fun p ns' sc' => FalseInv q qep rem gMain tL par p.2 ns' sc')
      ((implFSMultiBucketAuth hk 1 qep maxSkip gMain tL (.inr (.inl (.inl (.inl (.inl ⟨P, m, r⟩)))))).run st) := by
  intro hk; rcases st with ⟨es0, winEp0⟩
  dsimp only [implFSMultiBucketAuth, HAdd.hAdd, Add.add, QueryImpl.add]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hguard
  · simp only [StateT.run_pure]; exact S.pure _ fun _ _ hact => Or.inr hact.mono_rem
  · cases hep : es0.g.epMgmt 3 qep P r.isSome with
    | none => simp only [StateT.run_pure]; exact S.pure _ fun _ _ hact => Or.inr hact.mono_rem
    | some s₁ =>
      cases winEp0 with
      | some _ => exact S.conseq S.exfalso (fun _ _ hact => nomatch hact.winEp_none) (fun _ _ _ h => h)
      | none =>
        have hvSend : vSend hk s₁ P (s₁.st P) m none r =
            (show _root_.CryptoGames.SM.Engine.HM (FSMultiSpec SS RS T M (ℕ × C)) (MBSt T RSt K I C) _ from do
              let s₁? ← (if (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) then do
                  match ← hk.startSend s₁ P ((s₁.st P).tcur + 1) (s₁.st P).γ (s₁.st P).root r with
                  | none => Pure.pure none
                  | some (γ', T', σ', ss) =>
                    Pure.pure (some { s₁.st P with tcur := (s₁.st P).tcur + 1, γ := γ',
                                                   curCkaMsg := some T', root := σ', vS := some ss })
                else Pure.pure (some (s₁.st P)))
              match s₁? with
              | none => Pure.pure none
              | some s_mid =>
                let hdr : Header T := (s_mid.tcur, s_mid.curCkaMsg)
                match s_mid.vS with
                | none => Pure.pure (some (s_mid, (hdr, default)))
                | some v => do
                  match ← hk.fsSend s₁ P s_mid.tcur v hdr m none with
                  | none => Pure.pure none
                  | some (v', e) => Pure.pure (some ({ s_mid with vS := some v' }, (hdr, e)))) := by
          unfold vSend
          by_cases hc : (s₁.st P).id.sendsIn ((s₁.st P).tcur + 1) = true
          · simp only [hc, ↓reduceIte, bind_assoc]; congr 1; funext x
            rcases x with _ | ⟨_, _, _, _⟩
            · simp [pure_bind]
            · simp only [pure_bind]; congr 1; funext y; rcases y with _ | ⟨_, _⟩ <;> rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_bind]
            cases (s₁.st P).vS with
            | none => rfl
            | some _ => dsimp only; congr 1; funext y; rcases y with _ | ⟨_, _⟩ <;> rfl
        dsimp only; rw [hvSend]; simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
        refine S.bind (startSend_or_same_hoare S q qep rem cka prng fs gMain tL par P r es0 s₁ hep)
          fun ⟨s_mid?, h_mid⟩ => ?_
        cases s_mid? with
        | none =>
          simp only [StateT.run_pure, pure_bind, StateT.run_bind, StateT.run_set]
          exact S.pure _ fun _ _ _ => Or.inl ⟨Or.inl rfl, fun _ h => nomatch h⟩
        | some s_mid =>
          have hab0 : es0.abort = false := by
            simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1
          refine S.conseq
            (S.and_prop (s₁.epoch P ≤ qep ∧ P.sendsIn (s₁.epoch P) = true) fun ⟨hqep_le, hsends⟩ =>
              S.bind (fsSend_record_hoare S q qep rem cka prng fs gMain tL par
                  P m s₁ s_mid h_mid hqep_le hsends) fun ⟨res, _⟩ => ?_)
            (fun _ _ ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩) (fun _ _ _ h => h)
          cases res with
          | none =>
            simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure]
            exact S.pure _ fun _ _ _ => Or.inl ⟨Or.inl rfl, fun _ h => nomatch h⟩
          | some pOut =>
            rcases pOut with ⟨_, _⟩
            simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure]
            exact S.pure _ fun _ _ hact' => by dsimp only; rw [hab0]; exact Or.inr hact'

/-! ## 5. State-Invariant Preservation Helpers for `vRecv` and `accept` -/

private theorem activeInv_s_upd_of_startRecv
    {q qep rem : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool}
    {P : Party} {t : ℕ} {γ' : Γ} {σ' : RSt} {rsv : RS ⊕ ℕ}
    {es0 : MBES Γ T RSt K I SS RS M C} {h_mid : MBSt T RSt K I C}
    {ns : ℕ → ℕ} {sc : ℕ → Option ℕ}
    (hact : ActiveInv q qep (rem + 1) gMain tL par es0 none ns sc)
    (hsends_f : P.sendsIn t = false) (ht_eq : t = es0.g.epoch P + 1)
    (hsess : SessBound q gMain rem h_mid)
    (hcache_eq : h_mid.cache = es0.h.cache) (hbook_eq : h_mid.book = es0.h.book)
    (hsess_eq_main : gMain = true → h_mid.sessions = es0.h.sessions)
    (hrsv_main : gMain = true → ∃ Tc σc kVal optIdx,
      es0.h.cache t = some (Tc, σc, kVal, optIdx) ∧
      ((optIdx = none ∧ ∃ rs, rsv = .inl rs) ∨ (∃ sIdx, optIdx = some sIdx ∧ rsv = .inr sIdx)))
    (hrsv_forged_inr : ∀ sIdx, gMain = false → rsv = .inr sIdx →
      slotEpoch (q + 1) false tL sIdx = t ∧ validGuessBucketParAuth 1 tL par t = true ∧ t ≤ qep + 1) :
    let s := es0.g
    let s_mid : MBVP Γ T RSt SS RS :=
      { s.st P with tcur := t, γ := γ', root := σ', vR := Function.update (s.st P).vR t (some rsv) }
    let s_upd := { s with st := Function.update s.st P s_mid,
                          epoch := Function.update s.epoch P (max (s.epoch P) t) }
    ActiveInv q qep rem gMain tL par { es0 with h := h_mid } none ns sc ∧
    ActiveInv q qep rem gMain tL par { g := s_upd, h := h_mid, abort := false } none ns sc := by
  intro s s_mid s_upd
  have hmax_eq : max (s.epoch P) t = t := by dsimp only [s]; omega
  have ⟨_, _, hrecv_t⟩ := party_recv_of_sendsIn_false hsends_f
  have hact_s : ActiveInv q qep rem gMain tL par { es0 with h := h_mid } none ns sc := by
    refine ⟨hact.no_abort, hact.no_win, rfl, hsess, hact.wf, hact.sync.of_cache_eq hcache_eq, ?_, ?_⟩
    · intro hgf; have hf := hact.forged hgf
      exact ⟨fun idx x hx => by
        simp only [isHonestHdrMultiBucket, hcache_eq]
        exact hf.hdr_honest idx x (by simpa [hbook_eq] using hx), hf.sc_not_healed⟩
    · intro hgt; have hm := hact.main hgt; have hsess_eq := hsess_eq_main hgt
      exact ⟨fun τ h1 htH hlt => by simpa [hbook_eq, hsess_eq] using hm.fresh_above τ h1 htH hlt,
        hm.vR0_init, hm.vS0_init,
        fun Q ss h1 hsQ hvQ => by simpa [hcache_eq] using hm.vS_inl_cache Q ss h1 hsQ hvQ,
        fun Q τ h1 hcn => hm.vR_none_of_cache_none Q τ h1 (by simpa [hcache_eq] using hcn),
        ⟨hm.slot_canon.1, fun τ Tc σc kV sIdx hc => hm.slot_canon.2.1 τ Tc σc kV sIdx (by simpa [hcache_eq] using hc),
         hm.slot_canon.2.2.1, fun idx hb => by simpa [hcache_eq] using hm.slot_canon.2.2.2.1 idx (by simpa [hbook_eq] using hb),
         fun τ Tc σc kV sIdx rs hc => hm.slot_canon.2.2.2.2 τ Tc σc kV sIdx rs (by simpa [hcache_eq] using hc)⟩,
        fun Q sIdx hvQ hsQ => by simpa [hbook_eq] using hm.idx_sync Q sIdx hvQ hsQ,
        fun r hr hv hle hcor => hm.trans_idx r hr hv hle (by simpa [hcache_eq] using hcor),
        fun idx x hx => by simpa [hbook_eq] using hm.fsTrans_sub idx x (by simpa [hbook_eq] using hx),
        fun τ hle hv hdisj => hm.inl_comp τ hle hv (by simpa [hcache_eq] using hdisj), hm.sc_comp⟩
  have hep_le : ∀ Q, s.epoch Q ≤ s_upd.epoch Q := fun Q => by
    by_cases hQP : Q = P <;> [rw [hQP]; skip] <;> simp [s_upd, Function.update_of_ne, *]
  refine ⟨hact_s, rfl, hact.no_win, rfl, hsess,
    ⟨(fun Q => by
       by_cases hQP : Q = P <;> [subst hQP; skip] <;>
         simpa [s_upd, s_mid, Function.update_of_ne, *] using hact.wf.vp_id Q),
     (fun Q => by
       by_cases hQP : Q = P
       · subst hQP; simp [s_upd, s_mid, hmax_eq]
       · simpa [s_upd, Function.update_of_ne hQP] using hact.wf.vp_tcur Q),
     (fun Q hsQ => by
       by_cases hQP : Q = P
       · subst hQP; simp [s_upd, s_mid, hsends_f] at hsQ
       · simpa [s_upd, Function.update_of_ne hQP] using
           hact.wf.vp_vS_some Q (by simpa [s_upd, Function.update_of_ne hQP] using hsQ)),
     (fun r hr => by have htw := hact.wf.trans_wf r hr; exact ⟨htw.1, htw.2.1, htw.2.2.trans (hep_le _)⟩),
     hact.wf.tL_eq⟩,
    ⟨fun τ hs => by rcases hact_s.sync.cache_epoch τ hs with ⟨h1, hle⟩; exact ⟨h1, hle.trans (hep_le _)⟩,
     hact_s.sync.cache_inr,
     (fun Q sIdx hvQ => by
       by_cases hQP : Q = P
       · subst hQP; simp only [s_upd, s_mid, Function.update_self] at hvQ ⊢
         have hv0 := hact_s.sync.vS_inr Q sIdx hvQ
         have htcur0 : (s.st Q).tcur ≤ t := by rw [hact.wf.vp_tcur Q]; omega
         exact ⟨hv0.1.trans htcur0, hv0.2.1, hv0.2.2.1, hv0.2.2.2.1,
           fun hsQ => absurd hsQ (by simp [hsends_f]), hv0.2.2.2.2.2⟩
       · simpa [s_upd, Function.update_of_ne hQP] using
           hact_s.sync.vS_inr Q sIdx (by simpa [s_upd, Function.update_of_ne hQP] using hvQ)),
     (fun Q τ sIdx hvQ => by
       by_cases hQP : Q = P
       · subst hQP; simp only [s_upd, s_mid, Function.update_self] at hvQ
         by_cases hτ : τ = t
         · subst hτ; simp only [Function.update_self, Option.some.injEq] at hvQ
           cases hgm : gMain with
           | false =>
             rcases hrsv_forged_inr sIdx hgm hvQ with ⟨hsl, hv, hle⟩
             exact ⟨hsl, hv, hle, hrecv_t.symm, fun h => nomatch h⟩
           | true =>
             rcases hrsv_main hgm with ⟨Tc, σc, kV, optIdx, hc, hopt⟩
             rcases hopt with ⟨_, _, hrs⟩ | ⟨_, rfl, hrs⟩
             · rw [hrs] at hvQ; exact nomatch hvQ
             · cases hvQ.symm.trans hrs
               have hci := hact.sync.cache_inr τ Tc σc kV sIdx hc; rw [hgm] at hci
               exact ⟨hci.1, hci.2.1, hci.2.2, hrecv_t.symm, fun _ => Or.inr ⟨Tc, σc, kV, by rw [hcache_eq]; exact hc⟩⟩
         · simp only [Function.update_of_ne hτ] at hvQ; exact hact_s.sync.vR_inr Q τ sIdx hvQ
       · simpa [s_upd, Function.update_of_ne hQP] using
           hact_s.sync.vR_inr Q τ sIdx (by simpa [s_upd, Function.update_of_ne hQP] using hvQ))⟩,
    fun hgf => ⟨(hact_s.forged hgf).hdr_honest, (hact_s.forged hgf).sc_not_healed⟩, fun hgt => ?_⟩
  have hm := hact_s.main hgt
  rcases hrsv_main hgt with ⟨Tc, σc, kV, optIdx, hc_es0, hopt⟩
  have hc_mid : h_mid.cache t = some (Tc, σc, kV, optIdx) := by rw [hcache_eq]; exact hc_es0
  refine ⟨fun τ h1 htH hlt => hm.fresh_above τ h1 htH (lt_of_le_of_lt (hep_le _) hlt),
    (fun hv0 => by
      by_cases hPA : P = .A
      · subst hPA; simpa [s_upd, s_mid, Function.update_of_ne (show (0 : ℕ) ≠ t by omega)] using hm.vR0_init hv0
      · simpa [s_upd, Function.update_of_ne (Ne.symm hPA)] using hm.vR0_init hv0),
    (fun hepB hv0 => by
      by_cases hPB : P = .B
      · subst hPB; simp [s_upd, hmax_eq] at hepB; omega
      · simpa [s_upd, Function.update_of_ne (Ne.symm hPB)] using
          hm.vS0_init (by simpa [s_upd, Function.update_of_ne (Ne.symm hPB)] using hepB) hv0),
    (fun Q ss h1 hsQ hvQ => by
      by_cases hQP : Q = P
      · subst hQP; simp [s_upd, s_mid, hsends_f] at hsQ
      · simpa [s_upd, s, Function.update_of_ne hQP] using
          hm.vS_inl_cache Q ss (by simpa [s_upd, Function.update_of_ne hQP] using h1)
            (by simpa [s_upd, Function.update_of_ne hQP] using hsQ)
            (by simpa [s_upd, Function.update_of_ne hQP] using hvQ)),
    (fun Q τ h1 hcn => by
      by_cases hQP : Q = P
      · subst hQP; simp only [s_upd, s_mid, Function.update_self]
        by_cases hτ : τ = t
        · subst hτ; simp [hc_mid] at hcn
        · simp only [Function.update_of_ne hτ]; exact hm.vR_none_of_cache_none Q τ h1 hcn
      · simpa [s_upd, Function.update_of_ne hQP] using hm.vR_none_of_cache_none Q τ h1 hcn),
    ⟨(fun Q sIdx hvQ => by
       by_cases hQP : Q = P <;> [subst hQP; skip] <;>
         exact hm.slot_canon.1 Q sIdx (by simpa [s_upd, s_mid, Function.update_of_ne, *] using hvQ)),
     hm.slot_canon.2.1,
     (fun Q τ sIdx hvQ => by
       by_cases hQP : Q = P
       · subst hQP; simp only [s_upd, s_mid, Function.update_self] at hvQ
         by_cases hτ : τ = t
         · subst hτ; simp only [Function.update_self, Option.some.injEq] at hvQ
           rcases hopt with ⟨_, _, hrs⟩ | ⟨_, rfl, hrs⟩
           · rw [hrs] at hvQ; exact nomatch hvQ
           · cases hvQ.symm.trans hrs; exact hm.slot_canon.2.1 τ Tc σc kV sIdx hc_mid
         · simp only [Function.update_of_ne hτ] at hvQ; exact hm.slot_canon.2.2.1 Q τ sIdx hvQ
       · exact hm.slot_canon.2.2.1 Q τ sIdx (by simpa [s_upd, Function.update_of_ne hQP] using hvQ)),
     hm.slot_canon.2.2.2.1,
     (fun τ Tc' σc' kV' sIdx rs hc' => by
       by_cases hQP : Party.receiverOf τ = P
       · rw [hQP]; simp only [s_upd, s_mid, Function.update_self]
         by_cases hτ : τ = t
         · subst hτ; rw [hc_mid] at hc'
           have hopt_eq : optIdx = some sIdx := congrArg (·.2.2.2) (Option.some.inj hc')
           rcases hopt with ⟨hnone, _⟩ | ⟨_, _, hrs⟩
           · rw [hnone] at hopt_eq; exact nomatch hopt_eq
           · simp [hrs]
         · simp only [Function.update_of_ne hτ]; rw [← hQP]; exact hm.slot_canon.2.2.2.2 τ Tc' σc' kV' sIdx rs hc'
       · simpa [s_upd, Function.update_of_ne hQP] using hm.slot_canon.2.2.2.2 τ Tc' σc' kV' sIdx rs hc')⟩,
    (fun Q sIdx hvQ hsQ => by
      by_cases hQP : Q = P
      · subst hQP; simp [s_upd, s_mid, hsends_f] at hsQ
      · simpa [s_upd] using hm.idx_sync Q sIdx
          (by simpa [s_upd, Function.update_of_ne hQP] using hvQ)
          (by simpa [s_upd, Function.update_of_ne hQP] using hsQ)),
    hm.trans_idx, hm.fsTrans_sub,
    fun τ hle hv hdisj => hm.inl_comp τ hle hv (by
      rcases hdisj with hcache | ⟨rs, hvR⟩
      · exact Or.inl hcache
      · by_cases hQP : Party.receiverOf τ = P
        · rw [hQP] at hvR; simp only [s_upd, s_mid, Function.update_self] at hvR
          by_cases hτ : τ = t
          · subst hτ; simp only [Function.update_self, Option.some.injEq] at hvR
            rcases hopt with ⟨rfl, _⟩ | ⟨_, _, hrs⟩
            · exact Or.inl ⟨Tc, σc, kV, hc_mid⟩
            · rw [hrs] at hvR; exact nomatch hvR
          · simp only [Function.update_of_ne hτ] at hvR; exact Or.inr ⟨rs, by simpa [hQP] using hvR⟩
        · exact Or.inr ⟨rs, by simpa [s_upd, Function.update_of_ne hQP] using hvR⟩),
    hm.sc_comp⟩

private theorem lazy_cs_preserves_activeInv
    {q qep rem : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool}
    {s_any : MBCtx Γ T RSt SS RS M C} {h0 h1 : MBSt T RSt K I C}
    {ns : ℕ → ℕ} {sc0 sc1 : ℕ → Option ℕ} {sIdx t : ℕ} {cond no_abort : Bool}
    (hact : ActiveInv q qep rem gMain tL par { g := s_any, h := h0, abort := no_abort } none ns sc0)
    (hsl_ep : slotEpoch (q + 1) gMain tL sIdx = t)
    (hvg : validGuessBucketParAuth 1 tL par t = true) (hle_qep : t ≤ qep + 1)
    (hmain_sIdx : gMain = true → sIdx = slotOf q tL t ∧
      (t = 0 ∨ ∃ Tc σc kVal, h0.cache t = some (Tc, σc, kVal, some sIdx)))
    (hcond_nh : cond = true → healedBy s_any.tL 3 t = false)
    (hcache : h1.cache = h0.cache) (hsess : h1.sessions = h0.sessions)
    (hcnt : ∀ idx, ((h1.book idx).getD {}).fsCount = ((h0.book idx).getD {}).fsCount)
    (hftr : ∀ idx, ((h1.book idx).getD {}).fsTrans = ((h0.book idx).getD {}).fsTrans)
    (hbook_ne : ∀ idx, idx ≠ sIdx → h1.book idx = h0.book idx)
    (hcond_f : cond = false → h1 = h0 ∧ sc1 = sc0)
    (hcond_t : cond = true →
      sc1 = Function.update sc0 sIdx (some ((sc0 sIdx).getD (ns sIdx))) ∧ h1.book sIdx ≠ none) :
    ActiveInv q qep rem gMain tL par { g := s_any, h := h1, abort := no_abort } none ns sc1 := by
  cases hcond : cond with
  | false => rcases hcond_f hcond with ⟨rfl, rfl⟩; exact hact
  | true =>
    rcases hcond_t hcond with ⟨hsc1, hb_sIdx⟩
    have hnh := hcond_nh hcond
    refine ⟨hact.no_abort, hact.no_win, rfl, fun τ => by rw [hsess]; exact hact.sess τ,
      hact.wf, hact.sync.of_cache_eq hcache, ?_, ?_⟩
    · intro hgf; subst hgf; have hf := hact.forged rfl
      refine ⟨fun idx x hx => by
          simp only [isHonestHdrMultiBucket, hcache]
          exact hf.hdr_honest idx x (by rw [← hftr]; exact hx),
        fun idx hsc_ne => by
          rw [hsc1] at hsc_ne; by_cases hi : idx = sIdx
          · subst hi; rw [hsl_ep]; exact hnh
          · exact hf.sc_not_healed idx (by simpa [Function.update_of_ne hi] using hsc_ne)⟩
    · intro hgt; subst hgt; have hm := hact.main rfl
      rcases hmain_sIdx rfl with ⟨hsl_eq, hcache_or⟩
      have htH_t := healEpoch_le_of_validGuess hvg
      refine ⟨fun τ h1_τ htH hlt => ?_, hm.vR0_init, hm.vS0_init,
        fun Q ss h1 hsQ hvQ => by simpa [hcache] using hm.vS_inl_cache Q ss h1 hsQ hvQ,
        fun Q τ h1 hcn => hm.vR_none_of_cache_none Q τ h1 (by simpa [hcache] using hcn),
        ⟨hm.slot_canon.1, fun τ Tc σc kV idx hc => hm.slot_canon.2.1 τ Tc σc kV idx (by simpa [hcache] using hc),
         hm.slot_canon.2.2.1, fun idx hbne => by
           by_cases hi : idx = sIdx
           · subst hi; rw [hsl_ep]; exact ⟨hsl_eq, hvg, hle_qep, by simpa [hcache] using hcache_or⟩
           · rw [hbook_ne idx hi] at hbne; simpa [hcache] using hm.slot_canon.2.2.2.1 idx hbne,
         fun τ Tc σc kV idx rs hc => hm.slot_canon.2.2.2.2 τ Tc σc kV idx rs (by simpa [hcache] using hc)⟩,
        fun Q idx hvQ hsQ => ⟨(hm.idx_sync Q idx hvQ hsQ).1, by rw [hcnt]; exact (hm.idx_sync Q idx hvQ hsQ).2⟩,
        fun r hr hv hle hcor => hm.trans_idx r hr hv hle (by simpa [hcache] using hcor),
        fun idx x hx => by
          rw [hftr] at hx; rcases hm.fsTrans_sub idx x hx with ⟨hb0, hex⟩
          refine ⟨?_, hex⟩
          by_cases hi : idx = sIdx
          · subst hi; exact hb_sIdx
          · rw [hbook_ne idx hi]; exact hb0,
        fun τ hle hv hdisj => hm.inl_comp τ hle hv (by simpa [hcache] using hdisj),
        fun idx c hsc_idx => ?_⟩
      · have hne_τ : τ ≠ t := fun heq => by
          subst heq; rcases hcache_or with rfl | ⟨_, _, _, hc⟩
          · omega
          · have := (hact.sync.cache_epoch τ (by simp [hc])).2; dsimp only at hlt this; omega
        have hne_s : slotOf q tL τ ≠ sIdx := by rw [hsl_eq]; exact fun heq => hne_τ (slotOf_inj htH htH_t heq)
        have hf := hm.fresh_above τ h1_τ htH hlt
        exact ⟨hf.1, by rw [hsc1, Function.update_of_ne hne_s]; exact hf.2.1,
          by rw [hbook_ne _ hne_s]; exact hf.2.2.1, by rw [hsess]; exact hf.2.2.2⟩
      · rw [hsc1] at hsc_idx; by_cases hi : idx = sIdx
        · subst idx; simp only [Function.update_self, Option.some.injEq] at hsc_idx
          cases hsc0_eq : sc0 sIdx with
          | some c0 => rw [hsc0_eq, Option.getD_some] at hsc_idx; subst hsc_idx; exact hm.sc_comp sIdx c0 hsc0_eq
          | none =>
            rw [hsc0_eq, Option.getD_none] at hsc_idx; subst hsc_idx; rw [hsl_ep]
            have hh_t : healedBy tL 3 t = true := by
              simp only [validGuessBucketParAuth, lastLeakGuessAdmissible, Bool.and_eq_true] at hvg; exact hvg.1
            rcases leak_witness_of_not_healedBy_s hact.wf hnh hh_t with ⟨cur, hcur, hlt_cur⟩
            refine ⟨hsl_eq, hvg, hle_qep, cur, hcur, hlt_cur, ?_⟩
            by_cases hlt_t : cur < t
            · exact Or.inl hlt_t
            · refine Or.inr ⟨by omega, fun r hr heq_ep hlt_idx => ?_⟩
              have hcor : r.pos.epoch = 0 ∨ ∃ Tc σc kVal, h0.cache r.pos.epoch =
                  some (Tc, σc, kVal, some (slotOf q tL r.pos.epoch)) := by
                rw [heq_ep, ← hsl_eq]; exact hcache_or
              have hri := hm.trans_idx r hr (by simpa [heq_ep] using hvg) (by simpa [heq_ep] using hle_qep) hcor
              rw [heq_ep, ← hsl_eq] at hri; omega
        · simp only [Function.update_of_ne hi] at hsc_idx; exact hm.sc_comp idx c hsc_idx

private theorem accept_inl_preserves_activeInv
    {q qep rem : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool}
    {P : Party} {t : ℕ} {rs rs' : RS} {pos : Pos}
    {es0 : MBES Γ T RSt K I SS RS M C} {s_mid : MBVP Γ T RSt SS RS} {h_mid : MBSt T RSt K I C}
    {ns : ℕ → ℕ} {sc : ℕ → Option ℕ}
    (hno_abort : es0.abort = false) (hsends_f : P.sendsIn t = false)
    (hvR_mid : s_mid.vR t = some (.inl rs)) (hpos_ep : pos.epoch = t)
    (hact_upd : ActiveInv q qep rem gMain tL par
      { g := { es0.g with st := Function.update es0.g.st P s_mid,
                          epoch := Function.update es0.g.epoch P (max (es0.g.epoch P) t) },
        h := h_mid, abort := false } none ns sc) :
    let st' := { s_mid with vR := Function.update s_mid.vR t (some (.inl rs')) }
    ActiveInv q qep rem gMain tL par { es0 with g := es0.g.accept P st' pos, h := h_mid } none ns sc := by
  intro st'; let s := es0.g
  let s_upd := { s with st := Function.update s.st P s_mid, epoch := Function.update s.epoch P (max (s.epoch P) t) }
  let s_acc := s.accept P st' pos
  have ⟨_, _, hrecv_t⟩ := party_recv_of_sendsIn_false hsends_f
  have hst_acc : s_acc.st = Function.update es0.g.st P st' := rfl
  have hep_eq : s_acc.epoch = Function.update es0.g.epoch P (max (es0.g.epoch P) t) := by
    simp [s_acc, s, GameState.accept, GameState.delete, hpos_ep]
  have htrans_mem : ∀ r ∈ s_acc.trans, r ∈ s_upd.trans ∧ r.pos ≠ pos := fun r hr => by
    simpa [s_acc, s_upd, GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] using hr
  have hcomp_iff : ∀ r ∈ s_acc.trans, r.pos ∈ s_acc.comp ↔ r.pos ∈ s_upd.comp := fun r hr => by
    simp [s_acc, s_upd, GameState.accept, GameState.delete, (htrans_mem r hr).2]
  have hvR_inr_eq : ∀ Q τ sIdx, (s_acc.st Q).vR τ = some (.inr sIdx) ↔ (s_upd.st Q).vR τ = some (.inr sIdx) := by
    intro Q τ sIdx; by_cases hQP : Q = P
    · subst hQP; simp only [s_acc, s_upd, st', GameState.accept, GameState.delete, Function.update_self]
      by_cases hτ : τ = t <;> [subst hτ; skip] <;> simp [hvR_mid, Function.update_of_ne, *]
    · simp [s_acc, s_upd, GameState.accept, GameState.delete, Function.update_of_ne hQP]
  have hst_field : ∀ Q, (s_acc.st Q).id = (s_upd.st Q).id ∧ (s_acc.st Q).tcur = (s_upd.st Q).tcur ∧
      (s_acc.st Q).vS = (s_upd.st Q).vS := fun Q => by
    by_cases hQP : Q = P <;> [subst hQP; skip] <;>
      simp [s_acc, s_upd, st', GameState.accept, GameState.delete, Function.update_of_ne, *]
  refine ⟨hno_abort, hact_upd.no_win, rfl, hact_upd.sess,
    ⟨fun Q => (hst_field Q).1.trans (hact_upd.wf.vp_id Q),
     fun Q => (hst_field Q).2.1.trans ((hact_upd.wf.vp_tcur Q).trans (congrFun hep_eq.symm Q)),
     fun Q hsQ => (hst_field Q).2.2.symm ▸ hact_upd.wf.vp_vS_some Q ((hst_field Q).2.1 ▸ hsQ),
     fun r hr => by rw [hep_eq]; exact hact_upd.wf.trans_wf r (htrans_mem r hr).1, hact_upd.wf.tL_eq⟩,
    ⟨by rw [hep_eq]; exact hact_upd.sync.cache_epoch, hact_upd.sync.cache_inr,
     fun Q idx hvQ => by
       have h0 := hact_upd.sync.vS_inr Q idx ((hst_field Q).2.2 ▸ hvQ)
       by_cases hQP : Q = P <;> [subst hQP; skip] <;>
         simpa [s_acc, s_upd, st', GameState.accept, GameState.delete, Function.update_of_ne, *] using h0,
     fun Q τ idx hvQ => hact_upd.sync.vR_inr Q τ idx ((hvR_inr_eq Q τ idx).mp hvQ)⟩,
    fun hgf => ⟨(hact_upd.forged hgf).hdr_honest, (hact_upd.forged hgf).sc_not_healed⟩, fun hgt => ?_⟩
  have hm := hact_upd.main hgt
  refine ⟨by rw [hep_eq]; exact hm.fresh_above, fun hv0 => (hvR_inr_eq .A 0 0).mpr (hm.vR0_init hv0),
    fun hepB hv0 => (hst_field .B).2.2.symm ▸ hm.vS0_init (by
      have hB : s_acc.epoch .B = 0 := hepB; rwa [hep_eq] at hB) hv0,
    fun Q ss h1 hsQ hvQ => by
      have hf := hst_field Q
      have hres := hm.vS_inl_cache Q ss (hf.2.1 ▸ h1) (hf.2.1 ▸ hsQ) (hf.2.2 ▸ hvQ)
      dsimp only [s_upd, s] at hf hres; rw [hf.2.1]; exact hres,
    fun Q τ h1 hcn => by
      have hn := hm.vR_none_of_cache_none Q τ h1 hcn; rw [hst_acc]
      by_cases hQP : Q = P
      · subst hQP; simp only [Function.update_self] at hn; simp only [st', Function.update_self]
        by_cases hτ : τ = t
        · subst hτ; rw [hvR_mid] at hn; exact nomatch hn
        · simp [Function.update_of_ne hτ, hn]
      · simpa [Function.update_of_ne hQP] using hn,
    ⟨fun Q idx hvQ => hm.slot_canon.1 Q idx ((hst_field Q).2.2 ▸ hvQ), hm.slot_canon.2.1,
     fun Q τ idx hvQ => hm.slot_canon.2.2.1 Q τ idx ((hvR_inr_eq Q τ idx).mp hvQ), hm.slot_canon.2.2.2.1,
     fun τ Tc σc kV idx rs'₀ hc => by
       have hne0 := hm.slot_canon.2.2.2.2 τ Tc σc kV idx; rw [hst_acc]
       by_cases hQP : Party.receiverOf τ = P
       · rw [hQP]; simp only [st', Function.update_self]
         by_cases hτ : τ = t
         · subst hτ; exact absurd (by simpa [hrecv_t] using hvR_mid) (hne0 rs hc)
         · simp only [Function.update_of_ne hτ]; simpa [hQP] using hne0 rs'₀ hc
       · simpa [Function.update_of_ne hQP] using hne0 rs'₀ hc⟩,
    fun Q idx hvQ hsQ => hm.idx_sync Q idx ((hst_field Q).2.2 ▸ hvQ) ((hst_field Q).2.1 ▸ hsQ),
    fun r hr => hm.trans_idx r (htrans_mem r hr).1,
    fun idx x hx => by
      rcases hm.fsTrans_sub idx x hx with ⟨hbne, r, hr_mem, hr_pos, hr_ct, hx_eq⟩
      have hne_ep : slotEpoch (q + 1) true tL idx ≠ t := fun heq_ep => by
        rcases hm.slot_canon.2.2.2.1 idx hbne with ⟨_, hv_t, _, hcor⟩
        rw [heq_ep] at hv_t hcor
        rcases hcor with rfl | ⟨Tc, σc, kV, hc⟩
        · have hvR0 := hm.vR0_init hv_t
          have hPA : P = .A := by simpa [Party.receiverOf, Party.senderOf] using hrecv_t.symm
          subst hPA; simp [hvR_mid] at hvR0
        · exact hm.slot_canon.2.2.2.2 t Tc σc kV idx rs hc (by simpa [hrecv_t] using hvR_mid)
      have hne_pos : r.pos ≠ pos := fun hp => hne_ep ((congrArg Pos.epoch (hr_pos.symm.trans hp)).trans hpos_ep)
      exact ⟨hbne, r, by simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne]; exact ⟨hr_mem, hne_pos⟩,
        hr_pos, hr_ct, hx_eq⟩,
    fun τ hle hv hdisj => by
      have hdisj' : (∃ Tc σc kV, h_mid.cache τ = some (Tc, σc, kV, none)) ∨
          (∃ rs0, (s_upd.st (Party.receiverOf τ)).vR τ = some (.inl rs0)) :=
        hdisj.imp id fun ⟨rs0, hvR0⟩ => by
          rw [hst_acc] at hvR0; by_cases hQP : Party.receiverOf τ = P
          · by_cases hτ : τ = t
            · subst hτ; exact ⟨rs, by simpa [s_upd, hQP] using hvR_mid⟩
            · rw [hQP] at hvR0; exact ⟨rs0, by simpa [s_upd, s, st', hQP, Function.update_of_ne hτ] using hvR0⟩
          · exact ⟨rs0, by simpa [s_upd, s, Function.update_of_ne hQP] using hvR0⟩
      rcases hm.inl_comp τ hle hv hdisj' with ⟨cur, hcur, hlt, hbr⟩
      exact ⟨cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
        ⟨hle', fun r hr heq => (hcomp_iff r hr).mpr (hc r (htrans_mem r hr).1 heq)⟩⟩,
    fun idx c hsc_idx => by
      rcases hm.sc_comp idx c hsc_idx with ⟨hsl, hv, hle, cur, hcur, hlt, hbr⟩
      exact ⟨hsl, hv, hle, cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
        ⟨hle', fun r hr heq hci => (hcomp_iff r hr).mpr (hc r (htrans_mem r hr).1 heq hci)⟩⟩⟩

private theorem accept_inr_preserves_activeInv
    {q qep rem : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool}
    {P : Party} {t sIdx drop : ℕ} {pos : Pos}
    {es0 : MBES Γ T RSt K I SS RS M C} {s_mid : MBVP Γ T RSt SS RS} {h1 : MBSt T RSt K I C}
    {ns : ℕ → ℕ} {sc1 : ℕ → Option ℕ}
    (hno_abort : es0.abort = false) (hvR_mid : s_mid.vR t = some (.inr sIdx))
    (hpos_ep : pos.epoch = t) (hdrop_main : gMain = true → drop = pos.idx)
    (hact1 : ActiveInv q qep rem gMain tL par
      { g := { es0.g with st := Function.update es0.g.st P s_mid,
                          epoch := Function.update es0.g.epoch P (max (es0.g.epoch P) t) },
        h := h1, abort := false } none ns sc1) :
    let st' := { s_mid with vR := Function.update s_mid.vR t (some (.inr sIdx)) }
    let b := (h1.book sIdx).getD {}
    let h2 : MBSt T RSt K I C :=
      { h1 with book := Function.update h1.book sIdx (some { b with fsTrans := b.fsTrans.filter (·.1 != drop) }) }
    ActiveInv q qep rem gMain tL par { es0 with g := es0.g.accept P st' pos, h := h2 } none ns sc1 := by
  intro st' b h2
  have hst'_eq : st' = s_mid := by
    have hfun : Function.update s_mid.vR t (some (.inr sIdx)) = s_mid.vR := by
      ext τ; by_cases hτ : τ = t <;> [subst hτ; skip] <;> simp [hvR_mid, Function.update_of_ne, *]
    cases s_mid; simp [st', hfun]
  rw [hst'_eq]
  let s := es0.g
  let s_upd := { s with st := Function.update s.st P s_mid, epoch := Function.update s.epoch P (max (s.epoch P) t) }
  let s_acc := s.accept P s_mid pos
  have hep_eq : s_acc.epoch = s_upd.epoch := by simp [s_acc, s_upd, GameState.accept, GameState.delete, hpos_ep]
  have hcnt : ∀ idx, ((h2.book idx).getD {}).fsCount = ((h1.book idx).getD {}).fsCount := fun idx => by
    by_cases hi : idx = sIdx <;> simp [h2, b, hi, Function.update_of_ne]
  have htrans_mem : ∀ r ∈ s_acc.trans, r ∈ s_upd.trans ∧ r.pos ≠ pos := fun r hr => by
    simpa [s_acc, s_upd, GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] using hr
  have hcomp_iff : ∀ r ∈ s_acc.trans, r.pos ∈ s_acc.comp ↔ r.pos ∈ s_upd.comp := fun r hr => by
    simp [s_acc, s_upd, GameState.accept, GameState.delete, (htrans_mem r hr).2]
  refine ⟨hno_abort, hact1.no_win, rfl, hact1.sess,
    ⟨hact1.wf.vp_id, by rw [hep_eq]; exact hact1.wf.vp_tcur, hact1.wf.vp_vS_some,
     fun r hr => by rw [hep_eq]; exact hact1.wf.trans_wf r (htrans_mem r hr).1, hact1.wf.tL_eq⟩,
    ⟨by rw [hep_eq]; exact hact1.sync.cache_epoch, hact1.sync.cache_inr, hact1.sync.vS_inr, hact1.sync.vR_inr⟩,
    fun hgf => ⟨fun idx x hx => by
      have hf := hact1.forged hgf; by_cases hi : idx = sIdx
      · subst idx; simp only [h2, b, Function.update_self, Option.getD_some, List.mem_filter] at hx
        exact hf.hdr_honest sIdx x hx.1
      · exact hf.hdr_honest idx x (by simpa [h2, Function.update_of_ne hi] using hx),
      (hact1.forged hgf).sc_not_healed⟩, fun hgt => ?_⟩
  subst hgt; have hm := hact1.main rfl
  have hvRr := hact1.sync.vR_inr P t sIdx (by simp [hvR_mid])
  have hsl_sIdx : sIdx = slotOf q tL t := hm.slot_canon.2.2.1 P t sIdx (by simp [hvR_mid])
  have htH_t := healEpoch_le_of_validGuess hvRr.2.1
  have hdrop := hdrop_main rfl
  refine ⟨fun τ h1_τ htH hlt => ?_, hm.vR0_init, by rw [hep_eq]; exact hm.vS0_init,
    hm.vS_inl_cache, hm.vR_none_of_cache_none,
    ⟨hm.slot_canon.1, hm.slot_canon.2.1, hm.slot_canon.2.2.1, fun idx hbne => by
       by_cases hi : idx = sIdx
       · subst idx; rw [hvRr.1]; exact ⟨hsl_sIdx, hvRr.2.1, hvRr.2.2.1, hvRr.2.2.2.2 rfl⟩
       · exact hm.slot_canon.2.2.2.1 idx (by simpa [h2, Function.update_of_ne hi] using hbne),
     hm.slot_canon.2.2.2.2⟩,
    fun Q idx hvQ hsQ => ⟨(hm.idx_sync Q idx hvQ hsQ).1, by rw [hcnt]; exact (hm.idx_sync Q idx hvQ hsQ).2⟩,
    fun r hr => hm.trans_idx r (htrans_mem r hr).1, fun idx x hx => ?_,
    fun τ hle hv hdisj => by
      rcases hm.inl_comp τ hle hv hdisj with ⟨cur, hcur, hlt, hbr⟩
      exact ⟨cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
        ⟨hle', fun r hr heq => (hcomp_iff r hr).mpr (hc r (htrans_mem r hr).1 heq)⟩⟩,
    fun idx c hsc_idx => by
      rcases hm.sc_comp idx c hsc_idx with ⟨hsl, hv, hle, cur, hcur, hlt, hbr⟩
      exact ⟨hsl, hv, hle, cur, hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
        ⟨hle', fun r hr heq hci => (hcomp_iff r hr).mpr (hc r (htrans_mem r hr).1 heq hci)⟩⟩⟩
  · rw [hep_eq] at hlt
    have hne_τ : τ ≠ t := fun heq => by
      subst heq; rcases hvRr.2.2.2.2 rfl with rfl | ⟨_, _, _, hc⟩
      · omega
      · have hce := (hact1.sync.cache_epoch τ (by dsimp only at hc ⊢; simp [hc])).2
        dsimp only [s_upd, s] at hlt hce; omega
    have hne_s : slotOf q tL τ ≠ sIdx := by rw [hsl_sIdx]; exact fun heq => hne_τ (slotOf_inj htH htH_t heq)
    have hf := hm.fresh_above τ h1_τ htH hlt
    exact ⟨hf.1, hf.2.1, by dsimp only [h2]; rw [Function.update_of_ne hne_s]; exact hf.2.2.1, hf.2.2.2⟩
  · by_cases hi : idx = sIdx
    · subst idx; simp only [h2, b, Function.update_self, Option.getD_some, List.mem_filter, bne_iff_ne] at hx
      rcases hm.fsTrans_sub sIdx x hx.1 with ⟨_, r, hr_mem, hr_pos, hr_ct, hx_eq⟩
      have hne_pos : r.pos ≠ pos := fun hp => by
        have hidx : r.pos.idx = x.1 := congrArg Pos.idx hr_pos; rw [hp, ← hdrop] at hidx; exact hx.2 hidx.symm
      exact ⟨by simp [h2], r, by simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne]; exact ⟨hr_mem, hne_pos⟩,
        hr_pos, hr_ct, hx_eq⟩
    · simp only [h2, Function.update_of_ne hi] at hx
      rcases hm.fsTrans_sub idx x hx with ⟨hb0, r, hr_mem, hr_pos, hr_ct, hx_eq⟩
      have hne_ep : slotEpoch (q + 1) true tL idx ≠ t := fun heq_ep => by
        rcases hm.slot_canon.2.2.2.1 idx hb0 with ⟨hsl_idx, _, _, _⟩
        rw [heq_ep, ← hsl_sIdx] at hsl_idx; exact hi hsl_idx
      have hne_pos : r.pos ≠ pos := fun hp => hne_ep ((congrArg Pos.epoch (hr_pos.symm.trans hp)).trans hpos_ep)
      exact ⟨by simpa [h2, Function.update_of_ne hi] using hb0, r,
        by simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne]; exact ⟨hr_mem, hne_pos⟩,
        hr_pos, hr_ct, hx_eq⟩


/-! ## 6. Unified `vRecv_hoare` and Active `Deliver` (`i₃`) / `Inject` (`i₄`) Step Proofs -/

private def VRecvPost (q qep rem : ℕ) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (P : Party) (c : Header T × (ℕ × C)) (es0 : MBES Γ T RSt K I SS RS M C)
    (out : Option (Option (MBVP Γ T RSt SS RS × ℕ × ℕ × M)) × MBSt T RSt K I C)
    (ns' : ℕ → ℕ) (sc' : ℕ → Option ℕ) : Prop :=
  match out.1 with
  | none => True
  | some none => ActiveInv q qep rem gMain tL par { es0 with h := out.2 } none ns' sc'
  | some (some (st', t', i', _)) =>
    t' = c.1.1 ∧
    ((qep + 1 < t' ∨ lastLeakGuessAdmissible 3 tL t' = false) →
      ActiveInv q qep rem gMain tL par { es0 with h := out.2 } none ns' sc') ∧
    (∀ pos : Pos, pos.epoch = t' →
      (pos.idx = i' ∨ ∃ r ∈ es0.g.trans, r.ct = c ∧ pos = r.pos) →
      ActiveInv q qep rem gMain tL par
        { es0 with g := es0.g.accept P st' pos, h := out.2 } none ns' sc') ∧
    ((es0.g.inTransit P.other c).isSome = false → es0.g.safeInj 3 = true →
      t' ≤ qep + 1 → es0.g.trivial 3 ⟨P.other, t', i'⟩ = false →
      lastLeakGuessAdmissible 3 tL t' = true →
      (gMain = true →
        WinSafe tL par { es0 with g := { es0.g with win := true }, h := out.2 } (some t')) ∧
      (gMain = false → t' = es0.g.epoch P + 1 → isHonestHdrMultiBucket es0.h c.1 = false →
        WinSafe tL par { es0 with g := { es0.g with win := true }, h := out.2 } (some t')))

private theorem fsRecv_step_hoare (S : FSFalseSemantics SS RS T M C) (q qep rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (P : Party) (c : Header T × (ℕ × C)) (rec : Option (Record M (Header T × (ℕ × C))))
    (es0 : MBES Γ T RSt K I SS RS M C) (s_mid : MBVP Γ T RSt SS RS) (h_mid : MBSt T RSt K I C)
    (hsends_f : P.sendsIn c.1.1 = false) (hcache_eq : h_mid.cache = es0.h.cache)
    (hforged_new_inr : gMain = false → c.1.1 = es0.g.epoch P + 1 →
      isHonestHdrMultiBucket es0.h c.1 = false → postLeak tL es0.g = false →
      validGuessBucketParAuth 1 tL par c.1.1 = true →
      ∀ rs, s_mid.vR c.1.1 ≠ some (.inl rs)) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    let t := c.1.1
    let s_upd := { es0.g with st := Function.update es0.g.st P s_mid,
                              epoch := Function.update es0.g.epoch P (max (es0.g.epoch P) t) }
    S.H (fun ns sc =>
          ActiveInv q qep rem gMain tL par { es0 with h := h_mid } none ns sc ∧
          ActiveInv q qep rem gMain tL par { g := s_upd, h := h_mid, abort := false } none ns sc)
      (VRecvPost q qep rem gMain tL par P c es0)
      ((match s_mid.vR t with
        | none => Pure.pure (some none)
        | some v => do
          match ← hk.fsRecv es0.g P t v c.1 c.2 rec with
          | none => Pure.pure none
          | some none => Pure.pure (some none)
          | some (some (v', i, m)) =>
            Pure.pure (some (some ({ s_mid with vR := Function.update s_mid.vR t (some v') },
                                   t, i, m)))).run h_mid) := by
  intro hk t s_upd
  let s := es0.g
  have ⟨_, hsender_t, hrecv_t⟩ := party_recv_of_sendsIn_false hsends_f
  cases hvR : s_mid.vR t with
  | none =>
    simp only [StateT.run_pure]
    exact S.pure _ fun _ _ ⟨hact_s, _⟩ => hact_s
  | some v =>
    cases v with
    | inl rs =>
      dsimp only [hk, hooksFSMultiBucketAuth]
      simp only [pure_bind]
      cases hfs : fs.receive rs c.1 c.2 with
      | none =>
        simp only [Option.map_none, StateT.run_pure]
        exact S.pure _ fun _ _ ⟨hact_s, _⟩ => hact_s
      | some o =>
        rcases o with ⟨rs', i', m'⟩
        simp only [Option.map_some, StateT.run_pure]
        refine S.pure _ fun ns sc ⟨hact_s, hact_upd⟩ => ⟨rfl, fun _ => hact_s, ?_, ?_⟩
        · intro pos hpos_ep _
          exact accept_inl_preserves_activeInv hact_s.no_abort hsends_f hvR hpos_ep hact_upd
        · intro _ hsafeInj hle_qep hntriv hadm
          have hpar_ws : (decide (Party.senderOf t == Party.A) == par) ≠ true →
              WinSafe tL par { es0 with g := { es0.g with win := true }, h := h_mid } (some t) := by
            intro hpar_f tWin hsome; cases hsome
            rw [Bool.eq_false_iff.mpr hpar_f, Bool.and_false]
          refine ⟨fun hgt => ?_, fun hgf ht_ep hhon_f => ?_⟩
          · by_cases hpar_t : (decide (Party.senderOf t == Party.A) == par) = true
            · have hvg_t : validGuessBucketParAuth 1 tL par t = true := by
                dsimp only [validGuessBucketParAuth, Nat.reduceAdd]; rw [hadm, hpar_t]; rfl
              have hvR_upd : (s_upd.st (Party.receiverOf t)).vR t = some (.inl rs) := by
                dsimp only [s_upd, t] at *; rw [hrecv_t, Function.update_self]; exact hvR
              rcases (hact_upd.main hgt).inl_comp t hle_qep hvg_t (Or.inr ⟨rs, hvR_upd⟩) with
                ⟨cur, hcur, hlt, hlt_t | ⟨hle_cur, hcomp_all⟩⟩
              · exact winSafe_of_leak_between hcur hlt hlt_t
              · have htriv := trivial_true_of_leak_ge_and_comp (pos := ⟨P.other, t, i'⟩)
                  hact_s.wf hcur hle_cur (fun r hr heq => hcomp_all r hr (by rw [heq]))
                rw [htriv] at hntriv; exact nomatch hntriv
            · exact hpar_ws hpar_t
          · by_cases hpl : postLeak tL s = true
            · exact winSafe_of_postLeak_true hact_s.wf hpl hsafeInj ht_ep
            · simp only [Bool.not_eq_true] at hpl
              by_cases hpar_t : (decide (Party.senderOf t == Party.A) == par) = true
              · have hvg_t : validGuessBucketParAuth 1 tL par t = true := by
                  dsimp only [validGuessBucketParAuth, Nat.reduceAdd]; rw [hadm, hpar_t]; rfl
                exact False.elim (hforged_new_inr hgf ht_ep hhon_f hpl hvg_t rs hvR)
              · exact hpar_ws hpar_t
    | inr sIdx =>
      dsimp only [hk, hooksFSMultiBucketAuth]
      let bk := (h_mid.book sIdx).getD {}
      let findHdr {E : Type} [DecidableEq E]
          (xs : List (ℕ × Header T × E)) (he : Header T × E) :=
        xs.find? (fun x => x.2 == he)
      let matched := findHdr bk.fsTrans (c.1, c.2)
      let cond := matched.isNone && !(healedBy s.tL 3 t) && !bk.sCorr
      simp only [StateT.run_bind, StateT.run_get, pure_bind, bind_assoc]
      refine S.bind (lazy_cs_hoare S cond sIdx h_mid) fun ⟨ok, h1⟩ => ?_
      cases ok with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, StateT.run_pure, pure_bind]
        exact S.pure _ fun _ _ _ => trivial
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, bind_assoc]
        have hstep_lazy : ∀ ns sc1,
            (∃ sc0,
              (ActiveInv q qep rem gMain tL par { es0 with h := h_mid } none ns sc0 ∧
               ActiveInv q qep rem gMain tL par { g := s_upd, h := h_mid, abort := false } none ns sc0) ∧
              h1.cache = h_mid.cache ∧ h1.sessions = h_mid.sessions ∧
              (∀ idx, ((h1.book idx).getD {}).fsCount = ((h_mid.book idx).getD {}).fsCount) ∧
              (∀ idx, ((h1.book idx).getD {}).fsTrans = ((h_mid.book idx).getD {}).fsTrans) ∧
              (∀ idx, idx ≠ sIdx → h1.book idx = h_mid.book idx) ∧
              (cond = false → True ∧ h1 = h_mid ∧ sc1 = sc0) ∧
              (true = false → sc1 = sc0) ∧
              (True → cond = true →
                sc1 = Function.update sc0 sIdx (some ((sc0 sIdx).getD (ns sIdx))) ∧
                h1.book sIdx ≠ none)) →
            slotEpoch (q + 1) gMain tL sIdx = t ∧
            validGuessBucketParAuth 1 tL par t = true ∧ t ≤ qep + 1 ∧
            ((h1.book sIdx).getD {}).fsTrans = bk.fsTrans ∧ h1.cache = es0.h.cache ∧
            (cond = false → True ∧ (∃ sc0, sc1 = sc0 ∧
              ActiveInv q qep rem gMain tL par { g := s_upd, h := h_mid, abort := false } none ns sc0)) ∧
            ActiveInv q qep rem gMain tL par { es0 with h := h1 } none ns sc1 ∧
            ActiveInv q qep rem gMain tL par { g := s_upd, h := h1, abort := false } none ns sc1 := by
          intro ns sc1 ⟨sc0, ⟨hact_s0, hact_u0⟩, hc1, hs1, hcnt1, hftr1, hbne1, hcf, _, hct⟩
          have hvRr := hact_u0.sync.vR_inr P t sIdx (by simp [s_upd, hvR])
          have hmain_sIdx : gMain = true → sIdx = slotOf q tL t ∧
              (t = 0 ∨ ∃ Tc σc kVal, h_mid.cache t = some (Tc, σc, kVal, some sIdx)) := fun hgt =>
            ⟨(hact_u0.main hgt).slot_canon.2.2.1 P t sIdx (by simp [s_upd, hvR]), hvRr.2.2.2.2 hgt⟩
          have hcond_nh : cond = true → healedBy s.tL 3 t = false := fun hc_eq => by
            simp only [cond, Bool.and_eq_true, Bool.not_eq_true'] at hc_eq; exact hc_eq.1.2
          have hact_s1 := lazy_cs_preserves_activeInv (s_any := s) (no_abort := es0.abort)
            hact_s0 hvRr.1 hvRr.2.1 hvRr.2.2.1 hmain_sIdx hcond_nh hc1 hs1 hcnt1 hftr1 hbne1
            (fun h => ⟨(hcf h).2.1, (hcf h).2.2⟩) (fun h => hct trivial h)
          have hact_u1 := lazy_cs_preserves_activeInv (s_any := s_upd) (no_abort := false)
            hact_u0 hvRr.1 hvRr.2.1 hvRr.2.2.1 hmain_sIdx hcond_nh hc1 hs1 hcnt1 hftr1 hbne1
            (fun h => ⟨(hcf h).2.1, (hcf h).2.2⟩) (fun h => hct trivial h)
          exact ⟨hvRr.1, hvRr.2.1, hvRr.2.2.1, hftr1 sIdx, hc1.trans hcache_eq,
            fun h => ⟨trivial, sc0, (hcf h).2.2, hact_u0⟩, hact_s1, hact_u1⟩
        cases hmat : matched with
        | some y =>
          have hmat_mem : y ∈ bk.fsTrans := List.mem_of_find?_eq_some hmat
          have hy_ct : y.2 = c := by simpa [findHdr, beq_iff_eq] using List.find?_some hmat
          have hmat_eq : findHdr ((h_mid.book sIdx).getD {}).fsTrans (c.1, c.2) = some y := hmat
          dsimp only [findHdr] at hmat_eq
          simp only [hmat_eq, Option.isSome_some, ↓reduceIte]
          refine S.conseq (S.bind (S.dl sIdx c.1 c.2 h1) fun ⟨res, h1'⟩ => ?_)
            hstep_lazy (fun _ _ _ h => h)
          cases res with
          | none => simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ _ => trivial
          | some rRes =>
            cases rRes with
            | rejected =>
              simp only [StateT.run_pure, pure_bind]
              exact S.pure _ fun _ _ ⟨hh1', ⟨_, _, _, _, _, _, hact_s1, _⟩, _⟩ => by
                subst h1'; exact hact_s1
            | accepted i mo' =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                Option.map_some, Option.getD_some,
                StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind]
              have hfin_out : ∀ mOut : M,
                  S.H (fun ns' sc' => h1' = h1 ∧
                        (slotEpoch (q + 1) gMain tL sIdx = t ∧
                         validGuessBucketParAuth 1 tL par t = true ∧ t ≤ qep + 1 ∧
                         ((h1.book sIdx).getD {}).fsTrans = bk.fsTrans ∧ h1.cache = es0.h.cache ∧
                         (cond = false → True ∧ (∃ sc0, sc' = sc0 ∧
                           ActiveInv q qep rem gMain tL par
                             { g := s_upd, h := h_mid, abort := false } none ns' sc0)) ∧
                         ActiveInv q qep rem gMain tL par { es0 with h := h1 } none ns' sc' ∧
                         ActiveInv q qep rem gMain tL par
                           { g := s_upd, h := h1, abort := false } none ns' sc') ∧
                        (∀ i0 mo0, (some (_root_.CryptoGames.FSAEAD.ReceiveResult.accepted i mo') :
                          Option (_root_.CryptoGames.FSAEAD.ReceiveResult M)) =
                            some (.accepted i0 mo0) → i0 = c.2.1))
                    (VRecvPost q qep rem gMain tL par P c es0)
                    (Pure.pure (some (some ({ s_mid with vR :=
                                                Function.update s_mid.vR t (some (.inr sIdx)) },
                                            t, i, mOut)),
                      { h1' with book := (Function.update h1'.book sIdx
                          (some { (h1'.book sIdx).getD {} with
                            fsTrans := ((h1'.book sIdx).getD {}).fsTrans.filter (·.1 != y.1) })) })) := by
                intro mOut
                refine S.pure _ fun ns' sc' ⟨hh1', ⟨hsl_ep, hvg, hle_qep, hftr_bk, hcache1, _,
                  hact_s1, hact_u1⟩, hi_eq_all⟩ => ?_
                subst h1'
                have hi_eq : i = c.2.1 := hi_eq_all i mo' rfl
                have hmat_h1 : y ∈ ((h1.book sIdx).getD {}).fsTrans := by rw [hftr_bk]; exact hmat_mem
                refine ⟨rfl, fun hbad => ?_, fun pos hpos_ep hpos_idx => ?_, fun hinTrans_f _ _ _ _ => ?_⟩
                · rcases hbad with hgt_qep | hadm_f
                  · omega
                  · simp [validGuessBucketParAuth, hadm_f] at hvg
                · refine accept_inr_preserves_activeInv hact_s1.no_abort hvR hpos_ep ?_ hact_u1
                  intro hgt
                  have hm := hact_u1.main hgt
                  rcases hm.fsTrans_sub sIdx y hmat_h1 with ⟨_, _, _, _, _, hy_idx⟩
                  have hy1 : y.1 = c.2.1 := by rw [← hy_idx, hy_ct]
                  rcases hpos_idx with rfl | ⟨r, hr_mem, hr_ct, rfl⟩
                  · rw [hy1, hi_eq]
                  · have hsl_sIdx : sIdx = slotOf q tL t :=
                      hm.slot_canon.2.2.1 P t sIdx (by simp [s_upd, hvR])
                    have hcor : r.pos.epoch = 0 ∨ ∃ Tc σc kVal, h1.cache r.pos.epoch =
                        some (Tc, σc, kVal, some (slotOf q tL r.pos.epoch)) := by
                      rw [hpos_ep, ← hsl_sIdx]
                      exact (hact_u1.sync.vR_inr P t sIdx (by simp [s_upd, hvR])).2.2.2.2 hgt
                    have hri := hm.trans_idx r hr_mem (by simpa [hpos_ep] using hvg)
                      (by simpa [hpos_ep] using hle_qep) hcor
                    rw [hy1, ← hr_ct, hri.2]
                · refine ⟨fun hgt => ?_, fun hgf _ hhon_f => ?_⟩
                  · rcases (hact_u1.main hgt).fsTrans_sub sIdx y hmat_h1 with ⟨_, r, hr_mem, hr_pos, hr_ct, _⟩
                    have hpred : (r.pos.sender == P.other && decide (r.ct = c)) = true := by
                      subst hgt; rw [hr_pos, hsl_ep, hsender_t, hr_ct, hy_ct]; simp
                    have hsome_tr : (s.inTransit P.other c).isSome = true := by
                      unfold GameState.inTransit; rw [Option.isSome_iff_ne_none]
                      intro hnone; exact absurd hpred (by simp [List.find?_eq_none.mp hnone r hr_mem])
                    rw [hsome_tr] at hinTrans_f; exact nomatch hinTrans_f
                  · have hhon_t := (hact_u1.forged hgf).hdr_honest sIdx y hmat_h1
                    rw [hy_ct] at hhon_t
                    simp [isHonestHdrMultiBucket, hcache1] at hhon_t
                    simp [isHonestHdrMultiBucket] at hhon_f
                    rw [hhon_t] at hhon_f; exact nomatch hhon_f
              cases mo' with
              | some mOut => simp only [StateT.run_pure, pure_bind]; exact hfin_out mOut
              | none =>
                cases rec with
                | some rRec => simp only [StateT.run_pure, pure_bind]; exact hfin_out rRec.msg
                | none => simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ _ => trivial
        | none =>
          have hmat_eq : findHdr ((h_mid.book sIdx).getD {}).fsTrans (c.1, c.2) = none := hmat
          dsimp only [findHdr] at hmat_eq
          simp only [hmat_eq, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          refine S.conseq (S.bind (S.ij sIdx c.1 c.2 h1) fun ⟨res, h1'⟩ => ?_)
            hstep_lazy (fun _ _ _ h => h)
          cases res with
          | none => simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ _ => trivial
          | some rRes =>
            cases rRes with
            | rejected =>
              simp only [StateT.run_pure, pure_bind]
              exact S.pure _ fun _ _ ⟨hh1', ⟨_, _, _, _, _, _, hact_s1, _⟩, _⟩ => by
                subst h1'; exact hact_s1
            | accepted i mo' =>
              simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                Option.map_none, Option.getD_none,
                StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind]
              have hfin_out : ∀ mOut : M,
                  S.H (fun ns' sc' => h1' = h1 ∧
                        (slotEpoch (q + 1) gMain tL sIdx = t ∧
                         validGuessBucketParAuth 1 tL par t = true ∧ t ≤ qep + 1 ∧
                         ((h1.book sIdx).getD {}).fsTrans = bk.fsTrans ∧ h1.cache = es0.h.cache ∧
                         (cond = false → True ∧ (∃ sc0, sc' = sc0 ∧
                           ActiveInv q qep rem gMain tL par
                             { g := s_upd, h := h_mid, abort := false } none ns' sc0)) ∧
                         ActiveInv q qep rem gMain tL par { es0 with h := h1 } none ns' sc' ∧
                         ActiveInv q qep rem gMain tL par
                           { g := s_upd, h := h1, abort := false } none ns' sc') ∧
                        (∀ i0 mo0, (some (_root_.CryptoGames.FSAEAD.ReceiveResult.accepted i mo') :
                          Option (_root_.CryptoGames.FSAEAD.ReceiveResult M)) =
                            some (.accepted i0 mo0) → i0 = c.2.1) ∧
                        ((∀ c_idx, sc' sIdx = some c_idx → c.2.1 ≤ c_idx) →
                          ∀ i0 mo0, (some (_root_.CryptoGames.FSAEAD.ReceiveResult.accepted i mo') :
                            Option (_root_.CryptoGames.FSAEAD.ReceiveResult M)) ≠
                              some (.accepted i0 mo0)))
                    (VRecvPost q qep rem gMain tL par P c es0)
                    (Pure.pure (some (some ({ s_mid with vR :=
                                                Function.update s_mid.vR t (some (.inr sIdx)) },
                                            t, i, mOut)),
                      { h1' with book := (Function.update h1'.book sIdx
                          (some { (h1'.book sIdx).getD {} with
                            fsTrans := ((h1'.book sIdx).getD {}).fsTrans.filter (·.1 != i) })) })) := by
                intro mOut
                refine S.pure _ fun ns' sc' ⟨hh1', ⟨hsl_ep, hvg, hle_qep, _, _, hcond_sc0,
                  hact_s1, hact_u1⟩, hi_eq_all, hij_noforge⟩ => ?_
                subst h1'
                have hi_eq : i = c.2.1 := hi_eq_all i mo' rfl
                have hsc_lt : ∃ c_idx, sc' sIdx = some c_idx ∧ c_idx < c.2.1 := by
                  by_contra hno; push Not at hno; exact hij_noforge hno i mo' rfl
                rcases hsc_lt with ⟨c_idx, hsc_eq, hci_lt⟩
                refine ⟨rfl, fun hbad => ?_, fun pos hpos_ep hpos_idx => ?_, fun _ hsafeInj _ hntriv hadm => ?_⟩
                · rcases hbad with hgt_qep | hadm_f
                  · omega
                  · simp [validGuessBucketParAuth, hadm_f] at hvg
                · refine accept_inr_preserves_activeInv hact_s1.no_abort hvR hpos_ep ?_ hact_u1
                  intro hgt
                  rcases hpos_idx with rfl | ⟨r, hr_mem, hr_ct, rfl⟩
                  · rfl
                  · have hm := hact_u1.main hgt
                    have hsl_sIdx : sIdx = slotOf q tL t :=
                      hm.slot_canon.2.2.1 P t sIdx (by simp [s_upd, hvR])
                    have hcor : r.pos.epoch = 0 ∨ ∃ Tc σc kVal, h1.cache r.pos.epoch =
                        some (Tc, σc, kVal, some (slotOf q tL r.pos.epoch)) := by
                      rw [hpos_ep, ← hsl_sIdx]
                      exact (hact_u1.sync.vR_inr P t sIdx (by simp [s_upd, hvR])).2.2.2.2 hgt
                    have hri := hm.trans_idx r hr_mem (by simpa [hpos_ep] using hvg)
                      (by simpa [hpos_ep] using hle_qep) hcor
                    rw [hi_eq, ← hr_ct, hri.2]
                · refine ⟨fun hgt => ?_, fun hgf ht_ep _ => ?_⟩
                  · rcases (hact_u1.main hgt).sc_comp sIdx c_idx hsc_eq with ⟨_, _, _, cur, hcur, hlt, hbr⟩
                    subst hgt; rw [hsl_ep] at hbr
                    rcases hbr with hlt_t | ⟨hle_cur, hcomp_gt⟩
                    · exact winSafe_of_leak_between hcur hlt hlt_t
                    · have htriv := trivial_true_of_leak_ge_and_comp (pos := ⟨P.other, t, i⟩)
                        hact_s1.wf hcur hle_cur (fun r hr heq =>
                          hcomp_gt r hr (by rw [heq]) (by rw [heq, hi_eq]; exact hci_lt))
                      rw [htriv] at hntriv; exact nomatch hntriv
                  · by_cases hpl : postLeak tL s = true
                    · exact winSafe_of_postLeak_true hact_s1.wf hpl hsafeInj ht_ep
                    · simp only [Bool.not_eq_true] at hpl
                      have hhs_t := healedBy_s_of_postLeak_false hpl (by simpa [lastLeakGuessAdmissible] using hadm)
                      rcases (hcond_sc0 (by simp [cond, hhs_t])).2 with ⟨sc0, rfl, hact_u0⟩
                      have hnh0 := (hact_u0.forged hgf).sc_not_healed sIdx (by simp [hsc_eq])
                      subst hgf; rw [hsl_ep, hhs_t] at hnh0; exact nomatch hnh0
              cases mo' with
              | some mOut => simp only [StateT.run_pure, pure_bind]; exact hfin_out mOut
              | none =>
                cases rec with
                | some rRec => simp only [StateT.run_pure, pure_bind]; exact hfin_out rRec.msg
                | none => simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ _ => trivial

private theorem vRecv_hoare (S : FSFalseSemantics SS RS T M C) (q qep rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (P : Party) (c : Header T × (ℕ × C)) (rec : Option (Record M (Header T × (ℕ × C))))
    (es0 : MBES Γ T RSt K I SS RS M C) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    S.H (ActiveInv q qep (rem + 1) gMain tL par es0 none)
      (VRecvPost q qep rem gMain tL par P c es0)
      ((vRecv hk es0.g P (es0.g.st P) c rec).run es0.h) := by
  intro hk; let s := es0.g; let t := c.1.1
  change S.H _ _ ((vRecv hk s P (s.st P) c rec).run es0.h)
  unfold vRecv; dsimp only
  by_cases hg1 : ((s.st P).id.sendsIn c.1.1 || decide ((s.st P).tcur + 1 < c.1.1)) = true
  · simp only [hg1, ↓reduceIte, StateT.run_pure]; exact S.pure _ fun _ _ hact => hact.mono_rem
  · simp only [hg1, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hg1
    refine S.conseq
      (S.and_prop ((s.st P).id = P ∧ (s.st P).tcur = s.epoch P) fun ⟨hidP, htcurP⟩ => ?_)
      (fun _ _ hact => ⟨⟨hact.wf.vp_id P, hact.wf.vp_tcur P⟩, hact⟩) (fun _ _ _ h => h)
    have hsends_f : P.sendsIn t = false := by rw [← hidP]; exact hg1.1
    split_ifs with ht_next
    · have ht_ep : t = s.epoch P + 1 := by omega
      cases hc2 : c.1.2 with
      | none =>
        simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ hact => hact.mono_rem
      | some Tn =>
        have hc1_eq : c.1 = (t, some Tn) := by cases hc1 : c.1; simp [t, hc1] at hc2 ⊢; exact hc2
        simp only [StateT.run_bind]
        let StartPost : Option (Option (Γ × RSt × (RS ⊕ ℕ))) × MBSt T RSt K I C →
            (ℕ → ℕ) → (ℕ → Option ℕ) → Prop := fun p ns sc =>
          match p.1 with
          | none => True
          | some none => ActiveInv q qep rem gMain tL par { es0 with h := p.2 } none ns sc
          | some (some (γ', σ', rsv)) =>
            let s_mid : MBVP Γ T RSt SS RS :=
              { s.st P with tcur := t, γ := γ', root := σ',
                            vR := Function.update (s.st P).vR t (some rsv) }
            let s_upd := { s with st := Function.update s.st P s_mid,
                                  epoch := Function.update s.epoch P (max (s.epoch P) t) }
            p.2.cache = es0.h.cache ∧
            (gMain = false → t = s.epoch P + 1 →
              isHonestHdrMultiBucket es0.h c.1 = false → postLeak tL s = false →
              validGuessBucketParAuth 1 tL par t = true → ∀ rs, s_mid.vR t ≠ some (.inl rs)) ∧
            ActiveInv q qep rem gMain tL par { es0 with h := p.2 } none ns sc ∧
            ActiveInv q qep rem gMain tL par { g := s_upd, h := p.2, abort := false } none ns sc
        -- Shared cache-miss proof used for both `es0.h.cache t = none` and `Tc ≠ Tn`.
        have hmiss : S.H (ActiveInv q qep (rem + 1) gMain tL par es0 none) StartPost
            ((if gMain then
                if !decide (qep + 1 < t) && lastLeakGuessAdmissible (2 + 1) tL t &&
                    (tL.isSome && t == healEpoch tL) then
                  Pure.pure none
                else Pure.pure (some none)
              else if !decide (qep + 1 < t) && lastLeakGuessAdmissible (2 + 1) tL t then
                if tL.isSome && t == healEpoch tL then Pure.pure none
                else if postLeak tL s then
                  let kk := cka.receive (s.st P).γ Tn
                  let p := prng.up (s.st P).root kk.2
                  Pure.pure (some (some (kk.1, p.1, Sum.inl (fs.initReceiver p.2))))
                else if validGuessBucketParAuth 1 tL par t then
                  let kk := cka.receive (s.st P).γ Tn
                  let p := prng.up (s.st P).root kk.2
                  do let _ ← lookupMultiBucketF t kk.2
                     let s1 ← get
                     let reg := regSessMultiBucket (q + 1) false tL t kk.2 s1
                     set reg.2
                     Pure.pure (some (some (kk.1, p.1, Sum.inr reg.1)))
                else if !decide (t < healEpoch tL) then
                  let kk := cka.receive (s.st P).γ Tn
                  let p := prng.up (s.st P).root kk.2
                  do let k' ← lookupMultiBucketF t kk.2
                     Pure.pure (some (some (kk.1, p.1, Sum.inl (fs.initReceiver k'))))
                else Pure.pure (some none)
              else Pure.pure (some none)).run es0.h) := by
          cases gMain with
          | true =>
            simp only [↓reduceIte]; split_ifs <;> simp only [StateT.run_pure]
            · exact S.pure _ fun _ _ _ => trivial
            · exact S.pure _ fun _ _ hact => hact.mono_rem
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs with hg_adm hg_tH hg_pl hg_vg hg_ge
            · simp only [StateT.run_pure]; exact S.pure _ fun _ _ _ => trivial
            · simp only [StateT.run_pure]
              refine S.pure _ fun ns sc hact => ?_
              let kk := cka.receive (s.st P).γ Tn; let p := prng.up (s.st P).root kk.2
              have hboth := activeInv_s_upd_of_startRecv
                (γ' := kk.1) (σ' := p.1) (rsv := .inl (fs.initReceiver p.2))
                hact hsends_f ht_ep (sessBound_mono_noop hact.sess rfl) rfl rfl
                (fun h => nomatch h) (fun h => nomatch h) (fun _ _ h => nomatch h)
              exact ⟨rfl, (fun _ _ _ hpl_f _ _ _ => by rw [hpl_f] at hg_pl; exact nomatch hg_pl),
                hboth.1, hboth.2⟩
            · let kk := cka.receive (s.st P).γ Tn
              simp only [StateT.run_bind]
              refine S.bind (lookupMultiBucketF_false_hoare S t kk.2 es0.h) fun ⟨_, h1⟩ => ?_
              simp only [StateT.run_get, StateT.run_set, StateT.run_pure, pure_bind]
              refine S.pure _ fun ns sc ⟨hc1, hs1, hb1, hact⟩ => ?_
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hg_adm
              let reg := regSessMultiBucket (q + 1) false tL t kk.2 h1
              have hreg_c : reg.2.cache = es0.h.cache := by dsimp [reg, regSessMultiBucket]; split_ifs <;> exact hc1
              have hreg_b : reg.2.book = es0.h.book := by dsimp [reg, regSessMultiBucket]; split_ifs <;> exact hb1
              have hsess1 : SessBound q false (rem + 1) h1 := fun τ => by rw [hs1]; exact hact.sess τ
              have hsl_reg := (regSessMultiBucket_slotEpoch (Nat.succ_pos q) false tL t kk.2 h1
                (healEpoch_le_of_validGuess hg_vg) (sessBound_lt hsess1 t)).1
              have hboth := activeInv_s_upd_of_startRecv
                (γ' := kk.1) (σ' := (prng.up (s.st P).root kk.2).1) (rsv := .inr reg.1)
                hact hsends_f ht_ep (sessBound_regSess hsess1) hreg_c hreg_b
                (fun h => nomatch h) (fun h => nomatch h)
                (fun sIdx _ hrsv => by injection hrsv with heq; subst heq; exact ⟨hsl_reg, hg_vg, hg_adm.1⟩)
              exact ⟨hreg_c, (fun _ _ _ _ _ rs hvR => by simp at hvR), hboth.1, hboth.2⟩
            · let kk := cka.receive (s.st P).γ Tn
              simp only [StateT.run_bind]
              refine S.bind (lookupMultiBucketF_false_hoare S t kk.2 es0.h) fun ⟨k', h1⟩ => ?_
              simp only [StateT.run_pure]
              refine S.pure _ fun ns sc ⟨hc1, hs1, hb1, hact⟩ => ?_
              have hboth := activeInv_s_upd_of_startRecv
                (γ' := kk.1) (σ' := (prng.up (s.st P).root kk.2).1) (rsv := .inl (fs.initReceiver k'))
                hact hsends_f ht_ep (sessBound_mono_noop hact.sess hs1) hc1 hb1
                (fun h => nomatch h) (fun h => nomatch h) (fun _ _ h => nomatch h)
              exact ⟨hc1, (fun _ _ _ _ hvg_t _ _ => by simp [hvg_t] at hg_vg), hboth.1, hboth.2⟩
            · simp only [StateT.run_pure]; exact S.pure _ fun _ _ hact => hact.mono_rem
            · simp only [StateT.run_pure]; exact S.pure _ fun _ _ hact => hact.mono_rem
        have hstart : S.H (ActiveInv q qep (rem + 1) gMain tL par es0 none) StartPost
            ((hk.startRecv s P t (s.st P).γ (s.st P).root Tn).run es0.h) := by
          unfold hk hooksFSMultiBucketAuth; simp only [StateT.run_bind, StateT.run_get, pure_bind]
          cases hcache : es0.h.cache t with
          | none => dsimp only; exact hmiss
          | some quad =>
            rcases quad with ⟨Tc, σc, kVal, optIdx⟩
            by_cases hTc : Tc = Tn
            · subst hTc; simp only [↓reduceIte, StateT.run_pure]
              refine S.pure _ fun ns sc hact => ?_
              have hboth := activeInv_s_upd_of_startRecv
                (γ' := (cka.receive (s.st P).γ Tc).1) (σ' := σc)
                (rsv := match optIdx with | none => .inl (fs.initReceiver kVal) | some sIdx => .inr sIdx)
                hact hsends_f ht_ep (sessBound_mono_noop hact.sess rfl) rfl rfl (fun _ => rfl)
                (fun _ => ⟨Tc, σc, kVal, optIdx, hcache, by
                  cases optIdx with | none => exact Or.inl ⟨rfl, _, rfl⟩ | some sIdx => exact Or.inr ⟨sIdx, rfl, rfl⟩⟩)
                (fun sIdx hgf hrsv => by
                  cases optIdx with
                  | none => exact nomatch hrsv
                  | some sIdx₀ => cases hrsv; subst hgf; exact hact.sync.cache_inr t Tc σc kVal sIdx hcache)
              refine ⟨rfl, fun _ _ hhon_f _ _ _ _ => ?_, hboth.1, hboth.2⟩
              simp [isHonestHdrMultiBucket, hc1_eq, hcache] at hhon_f
            · simp only [hTc, ↓reduceIte]; exact hmiss
        refine S.bind hstart fun ⟨resStart, h_mid⟩ => ?_
        cases resStart with
        | none => simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ _ => trivial
        | some inner =>
          cases inner with
          | none => simp only [StateT.run_pure, pure_bind]; exact S.pure _ fun _ _ hact_s => hact_s
          | some tup =>
            rcases tup with ⟨γ', σ', rsv⟩
            simp only [pure_bind]
            let s_mid : MBVP Γ T RSt SS RS :=
              { s.st P with tcur := t, γ := γ', root := σ',
                            vR := Function.update (s.st P).vR t (some rsv) }
            refine S.conseq
              (S.and_prop
                (h_mid.cache = es0.h.cache ∧
                 (gMain = false → t = s.epoch P + 1 →
                   isHonestHdrMultiBucket es0.h c.1 = false → postLeak tL s = false →
                   validGuessBucketParAuth 1 tL par t = true → ∀ rs, s_mid.vR t ≠ some (.inl rs)))
                (Pre := fun ns sc =>
                  ActiveInv q qep rem gMain tL par { es0 with h := h_mid } none ns sc ∧
                  ActiveInv q qep rem gMain tL par
                    { g := { es0.g with st := Function.update es0.g.st P s_mid,
                                        epoch := Function.update es0.g.epoch P (max (es0.g.epoch P) t) },
                      h := h_mid, abort := false } none ns sc)
                fun ⟨hc_eq, hfn⟩ => by
                  have hstep := fsRecv_step_hoare S q qep rem cka prng fs gMain tL par P c rec
                    es0 s_mid h_mid hsends_f hc_eq hfn
                  simp only at hstep; convert hstep using 1
                  simp only [hk, s_mid, s, t]; congr 1
                  cases Function.update (es0.g.st P).vR c.1.1 (some rsv) c.1.1 with
                  | none => simp only
                  | some v => simp only; congr 1; funext x; rcases x with _ | _ | ⟨_, _, _⟩ <;> simp only)
              (fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩) (fun _ _ _ h => h)
    · simp only [pure_bind]
      have ht_le : t ≤ s.epoch P := by omega
      have hs_upd_eq : { s with st := Function.update s.st P (s.st P),
                                epoch := Function.update s.epoch P (max (s.epoch P) t) } = s := by
        rw [Function.update_eq_self, Nat.max_eq_left ht_le, Function.update_eq_self]
      refine S.conseq
        (by
          have hstep := fsRecv_step_hoare S q qep rem cka prng fs gMain tL par P c rec
            es0 (s.st P) es0.h hsends_f rfl (fun _ ht_ep _ _ _ _ _ => by dsimp only [s, t] at ht_le; omega)
          simp only at hstep; convert hstep using 1
          dsimp only [hk, s, t]; congr 1
          cases (es0.g.st P).vR c.1.1 with
          | none => simp only
          | some v => simp only; congr 1; funext x; rcases x with _ | _ | ⟨_, _, _⟩ <;> simp only)
        (fun _ _ hact => by
          have hact' := hact.mono_rem
          refine ⟨hact', ?_⟩
          dsimp only [s] at hs_upd_eq; rw [hs_upd_eq]
          exact ⟨rfl, hact'.no_win, rfl, hact'.sess, hact'.wf, hact'.sync, hact'.forged, hact'.main⟩)
        (fun _ _ _ h => h)

private theorem accept_st_update_self {St Msg C₀ : Type}
    (s : GameState St Msg C₀) (P : Party) (st' : St) (pos : Pos) :
    { s.accept P st' pos with st := Function.update (s.accept P st' pos).st P st' } =
      s.accept P st' pos := by
  cases s; simp [GameState.accept, GameState.delete]

private theorem i3_deliver_active_hoare (S : FSFalseSemantics SS RS T M C) (q qep maxSkip rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool) (P : Party) (c : Header T × (ℕ × C))
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    S.H (ActiveInv q qep (rem + 1) gMain tL par st.1 st.2)
      (fun p ns' sc' => FalseInv q qep rem gMain tL par p.2 ns' sc')
      ((implFSMultiBucketAuth hk 1 qep maxSkip gMain tL (.inr (.inl (.inl (.inr ⟨P, c⟩))))).run st) := by
  intro hk; rcases st with ⟨es0, winEp0⟩
  cases winEp0 with
  | some _ => exact S.conseq S.exfalso (fun _ _ hact => nomatch hact.winEp_none) (fun _ _ _ h => h)
  | none =>
    change S.H _ _
      (StateT.run (σ := FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I) (do
        let (es_cur, winEp_cur) ← get
        let (out, es') ← StateT.lift ((deliverE hk maxSkip (bucketAuthCfg 1 tL) (P, c)).run es_cur)
        set (es', winEp_cur); return out) (es0, none))
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc]
    unfold deliverE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hguard
    · simp only [StateT.run_pure, pure_bind, StateT.run_set]
      exact S.pure _ fun _ _ hact => Or.inr hact.mono_rem
    · cases hinTr : es0.g.inTransit P.other c with
      | none =>
        simp only [StateT.run_pure, pure_bind, StateT.run_set]
        exact S.pure _ fun _ _ hact => Or.inr hact.mono_rem
      | some r =>
        have hr_mem : r ∈ es0.g.trans := List.mem_of_find?_eq_some hinTr
        have hr_ct : r.ct = c := by
          have hf := List.find?_some hinTr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.2
        refine S.conseq (S.and_prop (r.pos.epoch = c.1.1) fun hr_ep => ?_)
          (fun _ _ hact => ⟨by rw [← hr_ct]; exact (hact.wf.trans_wf r hr_mem).1.symm, hact⟩) (fun _ _ _ h => h)
        have hmust : ((bucketAuthCfg (M := M) 1 tL).deliverWin && es0.g.mustBeCorrect maxSkip P r) = false := rfl
        dsimp only [hk]; rw [StateT.run_bind, bind_assoc]
        refine S.bind (liftH_false_hoare S es0 _
          (vRecv_hoare S q qep rem cka prng fs gMain tL par P c (some r) es0)) fun ⟨vOut, _⟩ => ?_
        cases vOut with
        | none =>
          unfold abortE; simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, StateT.run_set]
          exact S.pure _ fun _ _ _ => Or.inl ⟨Or.inl rfl, fun _ h => nomatch h⟩
        | some inner =>
          cases inner with
          | none =>
            simp only [hmust, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, StateT.run_set]
            exact S.pure _ fun _ _ ⟨_, heq, hact'⟩ => by subst heq; exact Or.inr hact'
          | some quad =>
            rcases quad with ⟨st', _, _, _⟩
            dsimp only [commitE, hooksFSMultiBucketAuth, liftH]
            simp only [StateT.run_bind, StateT.run_pure, hmust, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, pure_bind, StateT.run_set]
            refine S.pure _ fun _ _ ⟨_, heq, ht'_eq, _, hacc, _⟩ => ?_
            subst heq; subst ht'_eq; rw [accept_st_update_self]
            exact Or.inr (hacc r.pos hr_ep (Or.inr ⟨r, hr_mem, hr_ct, rfl⟩))

private theorem i4_inject_active_hoare (S : FSFalseSemantics SS RS T M C) (q qep maxSkip rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool) (P : Party) (c : Header T × (ℕ × C))
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    S.H (ActiveInv q qep (rem + 1) gMain tL par st.1 st.2)
      (fun p ns' sc' => FalseInv q qep rem gMain tL par p.2 ns' sc')
      ((implFSMultiBucketAuth hk 1 qep maxSkip gMain tL (.inr (.inl (.inr ⟨P, c⟩)))).run st) := by
  intro hk; rcases st with ⟨es0, winEp0⟩
  cases winEp0 with
  | some _ => exact S.conseq S.exfalso (fun _ _ hact => nomatch hact.winEp_none) (fun _ _ _ h => h)
  | none =>
    change S.H _ _
      ((do
        let ((es0 : MBES Γ T RSt K I SS RS M C), (winEp0 : Option ℕ)) ← get
        let wasWin := es0.g.win
        let isNewForged :=
          decide (c.1.1 = (es0.g.st P).tcur + 1) && !isHonestHdrMultiBucket es0.h c.1
        let (out, es') ← StateT.lift ((injectE hk 3 qep (bucketAuthCfg 1 tL) (P, c)).run es0)
        let winEp' :=
          if !wasWin && es'.g.win && (gMain || isNewForged) then some c.1.1 else winEp0
        set (es', winEp'); return out).run (es0, none))
    simp only [StateT.run_bind, StateT.run_get, StateT.run_lift, pure_bind, bind_assoc]
    refine S.conseq
      (S.and_prop (es0.g.win = false ∧ (es0.g.st P).tcur = es0.g.epoch P) fun ⟨hnw, htcurP⟩ => ?_)
      (fun _ _ hact => ⟨⟨hact.no_win, hact.wf.vp_tcur P⟩, hact⟩) (fun _ _ _ h => h)
    unfold injectE; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs with hguard
    · simp only [StateT.run_pure, pure_bind, StateT.run_set, hnw]
      exact S.pure _ fun _ _ hact => Or.inr hact.mono_rem
    · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hguard
      rcases hguard with ⟨⟨⟨_, _⟩, hinTrans_f⟩, hsafeInj⟩
      simp only [StateT.run_bind, bind_assoc]
      refine S.bind (liftH_false_hoare S es0 _
        (vRecv_hoare S q qep rem cka prng fs gMain tL par P c none es0)) fun ⟨vOut, _⟩ => ?_
      cases vOut with
      | none =>
        unfold abortE; simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, StateT.run_set]
        exact S.pure _ fun _ _ ⟨_, heq, _⟩ => by
          subst heq; simp only [hnw]; exact Or.inl ⟨Or.inl rfl, fun _ h => nomatch h⟩
      | some inner =>
        cases inner with
        | none =>
          simp only [StateT.run_pure, pure_bind, StateT.run_set]
          exact S.pure _ fun _ _ ⟨_, heq, hact'⟩ => by subst heq; simp only [hnw]; exact Or.inr hact'
        | some quad =>
          rcases quad with ⟨st', t', i', _⟩
          by_cases hqep_gt : qep + 1 < t'
          · simp only [hqep_gt, ↓reduceIte, StateT.run_pure, pure_bind, StateT.run_set]
            exact S.pure _ fun _ _ ⟨_, heq, _, hno_comm, _, _⟩ => by
              subst heq; simp only [hnw]; exact Or.inr (hno_comm (Or.inl hqep_gt))
          · simp only [hqep_gt, ↓reduceIte]
            have hle_qep : t' ≤ qep + 1 := Nat.le_of_not_lt hqep_gt
            let pos : Pos := ⟨P.other, t', i'⟩
            by_cases htriv : es0.g.trivial 3 pos = true
            · have htriv' : es0.g.trivial 3 ⟨P.other, t', i'⟩ = true := htriv
              simp only [htriv', ↓reduceIte]; unfold commitE; dsimp only [hk, hooksFSMultiBucketAuth]
              simp only [StateT.run_bind, StateT.run_pure, pure_bind, StateT.run_set]
              refine S.pure _ fun _ _ ⟨_, heq, _, _, hacc, _⟩ => ?_
              subst heq; rw [accept_st_update_self]
              have hwin_acc : (es0.g.accept P st' ⟨P.other, t', i'⟩).win = false := hnw
              simp only [hwin_acc, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact Or.inr (hacc pos rfl (Or.inl rfl))
            · have htriv' : ¬es0.g.trivial 3 ⟨P.other, t', i'⟩ = true := htriv
              simp only [htriv', Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.not_eq_true] at htriv; dsimp only [bucketAuthCfg, Nat.reduceAdd]
              by_cases hadm : lastLeakGuessAdmissible 3 tL t' = true
              · simp only [hadm, ↓reduceIte, StateT.run_bind, StateT.run_modify,
                  StateT.run_pure, pure_bind, StateT.run_set]
                refine S.pure _ fun _ _ ⟨_, heq, ht'_eq, _, _, hwin_safe⟩ => ?_
                subst heq
                rcases hwin_safe (Bool.eq_false_iff.mpr hinTrans_f) hsafeInj hle_qep htriv hadm
                  with ⟨hws_main, hws_forged⟩
                subst ht'_eq; simp only [hnw, Bool.not_false, Bool.true_and]
                cases hgm : gMain with
                | true => simp only [Bool.true_or, ↓reduceIte]; exact Or.inl ⟨Or.inr rfl, hws_main hgm⟩
                | false =>
                  simp only [Bool.false_or]
                  by_cases hnf : (decide (c.1.1 = (es0.g.st P).tcur + 1) && !isHonestHdrMultiBucket es0.h c.1) = true
                  · simp only [hnf, ↓reduceIte]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnf
                    rw [htcurP] at hnf; exact Or.inl ⟨Or.inr rfl, hws_forged hgm hnf.1 hnf.2⟩
                  · simp only [hnf, Bool.false_eq_true, ↓reduceIte]
                    exact Or.inl ⟨Or.inr rfl, fun _ h => nomatch h⟩
              · simp only [hadm, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind, StateT.run_set]
                simp only [Bool.not_eq_true] at hadm
                exact S.pure _ fun _ _ ⟨_, heq, _, hno_comm, _, _⟩ => by
                  subst heq; simp only [hnw]; exact Or.inr (hno_comm (Or.inr hadm))

/-! ## 7. Active `Reveal` (`i₅`), Full Step Dispatch, and `redFSAuthMultiBucket_false_hoare` -/

private theorem afterCorr_preserves_uncorrupted
    {q qep rem : ℕ} {gMain : Bool} {tL : Option ℕ} {par : Bool} {P : Party}
    {es0 : MBES Γ T RSt K I SS RS M C} {ns : ℕ → ℕ} {sc : ℕ → Option ℕ}
    (hact : ActiveInv q qep (rem + 1) gMain tL par es0 none ns sc) :
    ActiveInv q qep rem gMain tL par { es0 with g := es0.g.afterCorr P, h := es0.h } none ns sc := by
  let s := es0.g
  have hcomp_sub : ∀ p ∈ s.comp, p ∈ (s.afterCorr P).comp := fun p hp => by
    simp [GameState.afterCorr, GameState.leak, hp]
  have hleaks_sub : ∀ lk ∈ s.leaks, lk ∈ (s.afterCorr P).leaks := fun lk hlk => by
    simp [GameState.afterCorr, GameState.leak, hlk]
  refine ⟨hact.no_abort, hact.no_win, rfl, sessBound_mono_noop hact.sess rfl,
    ⟨hact.wf.vp_id, hact.wf.vp_tcur, hact.wf.vp_vS_some, hact.wf.trans_wf,
      hact.wf.tL_leak_eq (max (s.epoch .A) (s.epoch .B))⟩,
    ⟨hact.sync.cache_epoch, hact.sync.cache_inr, hact.sync.vS_inr, hact.sync.vR_inr⟩,
    fun hgf => ⟨(hact.forged hgf).hdr_honest,
      fun sIdx hsc => not_healedBy_leak ((hact.forged hgf).sc_not_healed sIdx hsc)⟩,
    fun hgt => ?_⟩
  have hm := hact.main hgt
  refine ⟨hm.fresh_above, hm.vR0_init, hm.vS0_init, hm.vS_inl_cache,
    hm.vR_none_of_cache_none, hm.slot_canon, hm.idx_sync, hm.trans_idx, hm.fsTrans_sub,
    fun τ hle hv hinl => ?_, fun sIdx c hsc => ?_⟩
  · rcases hm.inl_comp τ hle hv hinl with ⟨cur, hcur, hlt, hbr⟩
    exact ⟨cur, hleaks_sub cur hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
      ⟨hle', fun r hr heq => hcomp_sub _ (hc r hr heq)⟩⟩
  · rcases hm.sc_comp sIdx c hsc with ⟨hsl, hv, hle, cur, hcur, hlt, hbr⟩
    exact ⟨hsl, hv, hle, cur, hleaks_sub cur hcur, hlt, hbr.imp id fun ⟨hle', hc⟩ =>
      ⟨hle', fun r hr heq hci => hcomp_sub _ (hc r hr heq hci)⟩⟩

private theorem hooks_reveal_active_hoare (S : FSFalseSemantics SS RS T M C) (q qep rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool) (P : Party)
    (es0 : MBES Γ T RSt K I SS RS M C) (winEp0 : Option ℕ) :
    S.H (ActiveInv q qep (rem + 1) gMain tL par es0 winEp0)
      (fun (p : Option (PartyState Γ T RSt SS RS) × MBSt T RSt K I C) ns' sc' =>
        winEp0 = none ∧
        (p.1 = none ∨
         ActiveInv q qep rem gMain tL par { es0 with g := es0.g.afterCorr P, h := p.2 } none ns' sc'))
      (((hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false).reveal
        es0.g P (es0.g.st P)).run es0.h) := by
  unfold hooksFSMultiBucketAuth; dsimp only
  by_cases hg1 : (!gMain && (!(decide ((es0.g.st P).tcur < healEpoch tL)) ||
      !(decide (max (es0.g.epoch Party.A) (es0.g.epoch Party.B) < healEpoch tL)))) = true
  · simp only [hg1, ↓reduceIte, StateT.run_pure]
    exact S.pure _ fun _ _ hact => ⟨hact.winEp_none, Or.inl rfl⟩
  · simp only [hg1, Bool.false_eq_true, ↓reduceIte, StateT.run_bind]
    cases hvS : (es0.g.st P).vS with
    | none =>
      simp only [StateT.run_pure, pure_bind]
      split_ifs <;> simp only [StateT.run_pure]
      · exact S.pure _ fun _ _ hact => ⟨hact.winEp_none, Or.inl rfl⟩
      · exact S.pure _ fun _ _ hact => by
          have hwe := hact.winEp_none; subst hwe; exact ⟨rfl, Or.inr (afterCorr_preserves_uncorrupted hact)⟩
    | some vS =>
      cases vS with
      | inl _ =>
        simp only [StateT.run_pure, pure_bind]
        split_ifs <;> simp only [StateT.run_pure]
        · exact S.pure _ fun _ _ hact => ⟨hact.winEp_none, Or.inl rfl⟩
        · exact S.pure _ fun _ _ hact => by
            have hwe := hact.winEp_none; subst hwe; exact ⟨rfl, Or.inr (afterCorr_preserves_uncorrupted hact)⟩
      | inr sIdx =>
        simp only [StateT.run_bind, bind_assoc]
        refine S.bind (S.cs sIdx es0.h) fun ⟨csRes, h1⟩ => ?_
        cases csRes with
        | none =>
          simp only [StateT.run_pure, pure_bind]
          exact S.pure _ fun _ _ ⟨_, _, _, hact, _, _⟩ => ⟨hact.winEp_none, Or.inl rfl⟩
        | some _ =>
          simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
          split_ifs <;> simp only [StateT.run_pure]
          · exact S.pure _ fun _ _ ⟨_, _, _, hact, _, _⟩ => ⟨hact.winEp_none, Or.inl rfl⟩
          · refine S.pure _ fun ns' sc' ⟨hh1, ns, sc, hact, hns, hbr⟩ => ?_
            subst hh1; subst hns
            rcases hbr with ⟨h, _⟩ | ⟨_, _, hsc'⟩
            · exact nomatch h
            have hwe := hact.winEp_none; subst hwe
            have hgMain : gMain = true := by
              cases hgm : gMain with
              | true => rfl
              | false =>
                subst hgm
                have hvSr := hact.sync.vS_inr P sIdx hvS
                have htH := healEpoch_le_of_validGuess hvSr.2.1
                simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not, not_or, not_not] at hg1
                omega
            subst hgMain
            let s := es0.g; let b0 := (es0.h.book sIdx).getD {}; let b1 := { b0 with sCorr := true }
            let h' : MBSt T RSt K I C := { es0.h with book := Function.update es0.h.book sIdx (some b1) }
            have hbase := afterCorr_preserves_uncorrupted hact (P := P)
            have hm := hact.main rfl; have hvSr := hact.sync.vS_inr P sIdx hvS
            let τ₀ := slotEpoch (q + 1) true tL sIdx
            have hsl₀ : sIdx = slotOf q tL τ₀ := hm.slot_canon.1 P sIdx hvS
            have htH₀ : healEpoch tL ≤ τ₀ := healEpoch_le_of_validGuess hvSr.2.1
            have hcnt : ∀ idx, ((h'.book idx).getD {}).fsCount = ((es0.h.book idx).getD {}).fsCount := fun idx => by
              by_cases hi : idx = sIdx <;> simp [h', b1, b0, hi, Function.update_of_ne]
            have hftr : ∀ idx, ((h'.book idx).getD {}).fsTrans = ((es0.h.book idx).getD {}).fsTrans := fun idx => by
              by_cases hi : idx = sIdx <;> simp [h', b1, b0, hi, Function.update_of_ne]
            refine ⟨rfl, Or.inr ?_⟩
            change ActiveInv q qep rem true tL par { es0 with g := es0.g.afterCorr P, h := h' } none ns' sc'
            have hm1 := hbase.main rfl
            refine ⟨hbase.no_abort, hbase.no_win, rfl, hbase.sess, hbase.wf,
              ⟨hbase.sync.cache_epoch, hbase.sync.cache_inr, hbase.sync.vS_inr, hbase.sync.vR_inr⟩,
              (fun h => nomatch h), fun _ =>
              ⟨?_, hm1.vR0_init, hm1.vS0_init, hm1.vS_inl_cache, hm1.vR_none_of_cache_none,
               ⟨hm1.slot_canon.1, hm1.slot_canon.2.1, hm1.slot_canon.2.2.1, ?_, hm1.slot_canon.2.2.2.2⟩,
               fun Q idx hQ hsQ => ⟨(hm1.idx_sync Q idx hQ hsQ).1, by rw [hcnt]; exact (hm1.idx_sync Q idx hQ hsQ).2⟩,
               hm1.trans_idx, ?_, hm1.inl_comp, ?_⟩⟩
            · intro τ h1 htH hlt
              have hep : (es0.g.afterCorr P).epoch (Party.senderOf τ) = es0.g.epoch (Party.senderOf τ) := rfl
              dsimp only at hlt; rw [hep] at hlt
              have hne_τ : τ ≠ τ₀ := fun heq => by
                subst heq; rcases hvSr.2.2.2.2.2 rfl with h0 | ⟨_, _, _, hc⟩
                · omega
                · have hce := (hact.sync.cache_epoch τ₀ (by rw [hc]; rfl)).2; omega
              have hne_s : slotOf q tL τ ≠ sIdx := by rw [hsl₀]; exact fun heq => hne_τ (slotOf_inj htH htH₀ heq)
              have hf := hm1.fresh_above τ h1 htH (by simpa [hep] using hlt)
              exact ⟨hf.1, by rw [hsc', Function.update_of_ne hne_s]; exact hf.2.1,
                by simpa [h', Function.update_of_ne hne_s] using hf.2.2.1, hf.2.2.2⟩
            · intro idx hbne; by_cases hi : idx = sIdx
              · subst idx; exact ⟨hsl₀, hvSr.2.1, hvSr.2.2.1, hvSr.2.2.2.2.2 rfl⟩
              · exact hm1.slot_canon.2.2.2.1 idx (by simpa [h', Function.update_of_ne hi] using hbne)
            · intro idx x hx; rw [hftr] at hx; rcases hm1.fsTrans_sub idx x hx with ⟨hb0, hex⟩
              refine ⟨?_, hex⟩
              by_cases hi : idx = sIdx
              · subst idx; simp [h']
              · simpa [h', Function.update_of_ne hi] using hb0
            · intro idx c hsc_idx; rw [hsc'] at hsc_idx; by_cases hi : idx = sIdx
              · subst idx; simp only [Function.update_self, Option.some.injEq] at hsc_idx
                cases hsc0 : sc sIdx with
                | some c0 => rw [hsc0, Option.getD_some] at hsc_idx; subst hsc_idx; exact hm1.sc_comp sIdx c0 hsc0
                | none =>
                  rw [hsc0, Option.getD_none] at hsc_idx; subst hsc_idx
                  let cur := maxOpt s.tL (max (s.epoch .A) (s.epoch .B))
                  have hcur_mem : cur ∈ (s.afterCorr P).leaks := by simp [cur, GameState.afterCorr, GameState.leak]
                  have hτ_le_cur : τ₀ ≤ cur := by
                    have h1 : τ₀ ≤ (s.st P).tcur := hvSr.1; rw [hact.wf.vp_tcur P] at h1
                    have h2 : s.epoch P ≤ max (s.epoch .A) (s.epoch .B) := by cases P <;> simp
                    exact (h1.trans h2).trans (le_maxOpt_right _ _)
                  have hlt_cur : ltOpt tL cur = true := by
                    have hh : healedBy tL 3 τ₀ = true := by
                      simp only [validGuessBucketParAuth, lastLeakGuessAdmissible, Bool.and_eq_true] at hvSr; exact hvSr.2.1.1
                    cases tL with
                    | none => rfl
                    | some l => simp only [healedBy, decide_eq_true_eq] at hh; simp only [ltOpt, decide_eq_true_eq]; omega
                  refine ⟨hsl₀, hvSr.2.1, hvSr.2.2.1, cur, hcur_mem, hlt_cur, Or.inr ⟨hτ_le_cur, fun r hr heq_ep hlt_idx => ?_⟩⟩
                  have hcache_or : r.pos.epoch = 0 ∨ ∃ Tc σc kVal, es0.h.cache r.pos.epoch =
                      some (Tc, σc, kVal, some (slotOf q tL r.pos.epoch)) := by
                    rw [heq_ep, ← hsl₀]; exact hvSr.2.2.2.2.2 rfl
                  have hri := hm.trans_idx r hr (by simpa [heq_ep] using hvSr.2.1)
                    (by simpa [heq_ep] using hvSr.2.2.1) hcache_or
                  rw [heq_ep, ← hsl₀] at hri; omega
              · simp only [Function.update_of_ne hi] at hsc_idx; exact hm1.sc_comp idx c hsc_idx

private theorem i5_reveal_active_hoare (S : FSFalseSemantics SS RS T M C) (q qep maxSkip rem : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (gMain : Bool) (tL : Option ℕ) (par : Bool) (P : Party)
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    S.H (ActiveInv q qep (rem + 1) gMain tL par st.1 st.2)
      (fun p ns' sc' => FalseInv q qep rem gMain tL par p.2 ns' sc')
      ((implFSMultiBucketAuth hk 1 qep maxSkip gMain tL (.inr (.inr P))).run st) := by
  intro hk; rcases st with ⟨es0, winEp0⟩
  dsimp only [implFSMultiBucketAuth, HAdd.hAdd, Add.add, QueryImpl.add]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hguard
  · simp only [StateT.run_pure]; exact S.pure _ fun _ _ hact => Or.inr hact.mono_rem
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc]
    refine S.bind (hooks_reveal_active_hoare S q qep rem cka prng fs gMain tL par P es0 winEp0)
      fun ⟨res, _⟩ => ?_
    cases res with
    | none =>
      simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure]
      exact S.pure _ fun _ _ ⟨hwe, _⟩ => by subst hwe; exact Or.inl ⟨Or.inl rfl, fun _ h => nomatch h⟩
    | some _ =>
      simp only [pure_bind, StateT.run_bind, StateT.run_set, StateT.run_pure]
      exact S.pure _ fun _ _ ⟨hwe, hbr⟩ => by
        subst hwe
        rcases hbr with h | hact'
        · exact nomatch h
        · exact Or.inr hact'

private theorem implFSMultiBucketAuth_step_false_hoare (S : FSFalseSemantics SS RS T M C)
    (q qep maxSkip rem : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (smq : (_root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins (Header T × (ℕ × C))).Domain)
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I) :
    let hk := hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false
    S.H (FalseInv q qep (rem + 1) gMain tL par st)
      (fun p ns' sc' => FalseInv q qep rem gMain tL par p.2 ns' sc')
      ((implFSMultiBucketAuth hk 1 qep maxSkip gMain tL (.inr smq)).run st) := by
  intro hk
  by_cases habw : st.1.abort = true ∨ st.1.g.win = true
  · refine S.conseq
      (S.and_prop (WinSafe tL par st.1 st.2) fun hws =>
        implFSMultiBucketAuth_step_frozen S (q + 1) cka prng fs qep maxSkip gMain tL par
          (.inr smq) st habw hws (Pre := fun _ _ => True))
      (fun _ _ hinv => ⟨hinv.to_winSafe, trivial⟩) (fun _ _ _ ⟨hfroz, _⟩ => Or.inl hfroz)
  · refine S.conseq ?_
      (fun _ _ (hinv : FalseInv q qep (rem + 1) gMain tL par st _ _) =>
        match hinv with | Or.inl ⟨h, _⟩ => False.elim (habw h) | Or.inr hact => hact)
      (fun _ _ _ h => h)
    rcases smq with (((⟨P, m, r⟩ | _) | ⟨P, c⟩) | ⟨P, c⟩) | P
    · exact i1_send_active_hoare S q qep maxSkip rem cka prng fs gMain tL par P m r st
    · change S.H _ _ ((Pure.pure none : StateT _ _ _).run st)
      simp only [StateT.run_pure]; exact S.pure _ fun _ _ hact => Or.inr hact.mono_rem
    · exact i3_deliver_active_hoare S q qep maxSkip rem cka prng fs gMain tL par P c st
    · exact i4_inject_active_hoare S q qep maxSkip rem cka prng fs gMain tL par P c st
    · exact i5_reveal_active_hoare S q qep maxSkip rem cka prng fs gMain tL par P st

private theorem simulateQ_implFSMultiBucketAuth_false_hoare (S : FSFalseSemantics SS RS T M C)
    (q qep maxSkip rem : ℕ) (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C)) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (oa : OracleComp (unifSpec + _root_.CryptoGames.SM.spec (PartyState Γ T RSt SS RS) M CCoins
      (Header T × (ℕ × C))) Bool)
    (st : FSMultiBucketAuthEState Γ T RSt SS RS M (ℕ × C) K I)
    (hq : MakesAtMostQueries oa rem) :
    S.H (FalseInv q qep rem gMain tL par st) (fun p _ _ => WinSafe tL par p.2.1 p.2.2)
      ((simulateQ (implFSMultiBucketAuth
          (hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false)
          1 qep maxSkip gMain tL) oa).run st) := by
  induction oa using OracleComp.inductionOn generalizing rem st with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure]; exact S.pure _ fun _ _ hinv => hinv.to_winSafe
  | query_bind t r ih =>
    rcases t with u | smq
    · have hq' : ∀ x, MakesAtMostQueries (r x) rem := fun x => by
        unfold MakesAtMostQueries at hq ⊢; rw [isQueryBoundP_query_bind_iff] at hq
        simpa only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
          Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] using hq.2 x
      have hcoin : S.H (FalseInv q qep rem gMain tL par st)
          (fun p ns sc => p.2 = st ∧ FalseInv q qep rem gMain tL par st ns sc)
          ((implFSMultiBucketAuth (hooksFSMultiBucketAuth (q + 1) cka prng fs 1 qep gMain tL par false)
            1 qep maxSkip gMain tL (.inl u)).run st) := by
        dsimp only [implFSMultiBucketAuth, HAdd.hAdd, Add.add, QueryImpl.add]
        rw [StateT.run_lift]; exact S.bind (S.coin u) fun x => S.pure (x, st) fun _ _ h => ⟨rfl, h⟩
      simp only [simulateQ_query_bind, StateT.run_bind]
      exact S.bind hcoin fun ⟨x, st'⟩ => S.conseq (ih x rem st' (hq' x))
        (fun _ _ ⟨hst, hinv⟩ => by dsimp only at hst; rwa [hst]) (fun _ _ _ h => h)
    · unfold MakesAtMostQueries at hq; rw [isQueryBoundP_query_bind_iff] at hq
      have hpos : 0 < rem := by
        simpa only [OracleQuery.input_query, not_true_eq_false, false_or] using hq.1
      obtain ⟨m, rfl⟩ : ∃ m, rem = m + 1 := ⟨rem - 1, (Nat.sub_add_cancel hpos).symm⟩
      have hq' : ∀ x, MakesAtMostQueries (r x) m := fun x => by
        unfold MakesAtMostQueries
        simpa only [OracleQuery.input_query, OracleQuery.cont_query, id_map,
          ↓reduceIte, Nat.add_sub_cancel] using hq.2 x
      simp only [simulateQ_query_bind, StateT.run_bind]
      exact S.bind (implFSMultiBucketAuth_step_false_hoare S q qep maxSkip m cka prng fs gMain tL par smq st)
        fun ⟨x, st'⟩ => ih x m st' (hq' x)

end EndFalseSteps

end FalseCore

theorem redFSAuthMultiBucket_false_hoare
    {KC Γ CCoins T I KR RSt K SS RS M C : Type}
    [DecidableEq T] [DecidableEq I] [DecidableEq M] [DecidableEq C] [Inhabited C]
    [SampleableType KR] [SampleableType KC] [SampleableType CCoins]
    [SampleableType I] [SampleableType K]
    (S : FSFalseSemantics SS RS T M C) (q qep : ℕ)
    (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR RSt I K)
    (fs : FSAEADScheme K SS RS (Header T) M (ℕ × C))
    (lam : I) (gMain : Bool) (tL : Option ℕ) (par : Bool)
    (A : SchemeAdversary Γ T RSt SS RS M CCoins (ℕ × C))
    (hq : MakesAtMostQueries A q) :
    S.H (fun ns sc => (∀ i, ns i = 0) ∧ (∀ i, sc i = none)) (fun b _ _ => b = false)
      (redFSAuthMultiBucket (q + 1) cka prng fs lam 1 qep gMain false tL par A) := by
  unfold redFSAuthMultiBucket
  refine S.bind (initFSMultiBucketAuth_false_hoare S q qep cka prng fs lam gMain tL par)
    fun ⟨⟨vA, vB⟩, h0⟩ => ?_
  dsimp only
  let g0 : Ctx Γ T RSt (SS ⊕ ℕ) (RS ⊕ ℕ) M (ℕ × C) :=
    { st := fun P => match P with | .A => vA | .B => vB, b := false }
  refine S.conseq
    (S.bind (simulateQ_implFSMultiBucketAuth_false_hoare S q qep fs.maxSkip q cka prng fs
        gMain tL par A ({ g := g0, h := h0, abort := false }, none) hq) fun ⟨_, _, winEp⟩ => ?_)
    (fun _ _ hact => Or.inr hact) (fun _ _ _ h => h)
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases winEp with
  | none => exact S.pure _ fun _ _ _ => rfl
  | some tWin => exact S.pure _ fun _ _ hws => hws tWin rfl

end

end Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeEndFalse
