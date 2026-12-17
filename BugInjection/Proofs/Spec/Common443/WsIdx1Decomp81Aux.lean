/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp40
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp81Core

@[expose] public section
set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Aux

open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.HwEvents
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Core
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open DY.Libsignal (HwBytes)
open CryptoProofLib.Refinement (ExternInterpretation)

theorem runMoves_cons_fst₀ (m : Move) (ms : List Move) (tr : ExecTrace) :
    (runMoves (m :: ms) tr).1 = (runMoves ms (m.next tr)).1 := rfl

theorem explains_swap3 {i : ExternInterpretation} {r : Records} {S : Sem}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {τ : List MachineEvent} {P₁ mid₂ P₂ post₅ : List Move} {me : Participant}
    {s₁ cl₁ pq₁ e₁ c₁ s₂ cl₂ pq₂ e₂ c₂ s₅ cl₅ pq₅ e₅ c₅ e₁' c₁' e₂' c₂' : Nat}
    {ek₁ ct₁ ek₂ ct₂ : DY.Bytes}
    (hek₁ : NetMsgAt ek₁ e₁' (runTraceMoves r P₁))
    (hct₁ : NetMsgAt ct₁ c₁' (runTraceMoves r P₁))
    (hγ₁ : (received (runTraceMoves r P₁) [e₁, c₁]).map (gamma i S g) =
      [gamma i S g ek₁, gamma i S g ct₁])
    (hγ₂ : (received
        (runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂))
        [e₂, c₂]).map (gamma i S g) = [gamma i S g ek₁, gamma i S g ct₁])
    (hek₂ : NetMsgAt ek₂ e₂'
      (runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: P₂)))
    (hct₂ : NetMsgAt ct₂ c₂'
      (runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: P₂)))
    (hγ₅ : (received
        (runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
          .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: P₂))
        [e₅, c₅]).map (gamma i S g) = [gamma i S g ek₂, gamma i S g ct₂])
    (hex : ExplainsMoves i r S who ok g
      (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ (some (e₅, c₅)) :: post₅) τ) :
    let ms := P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
      .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: P₂ ++
      .encrypt me s₅ cl₅ pq₅ (some (e₅, c₅)) :: post₅
    let ms' := P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁', c₁')) :: mid₂ ++
      .encrypt me s₂ cl₂ pq₂ (some (e₁', c₁')) :: P₂ ++
      .encrypt me s₅ cl₅ pq₅ (some (e₂', c₂')) :: post₅
    ExplainsMoves i r S who ok g ms' τ ∧
      runTraceMoves r ms' = runTraceMoves r ms ∧
      preKeyRepresentations i r S g ms' = preKeyRepresentations i r S g ms := by
  dsimp only
  have hAssoc : ∀ (w₁ w₂ w₅ : Option (Nat × Nat)),
      P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ w₂ :: P₂ ++
        .encrypt me s₅ cl₅ pq₅ w₅ :: post₅ =
      P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ w₂ ::
        (P₂ ++ .encrypt me s₅ cl₅ pq₅ w₅ :: post₅) := by
    intros
    simp only [List.append_assoc, List.cons_append]
  rw [hAssoc] at hex
  obtain ⟨hex₁₂, htr₁₂, hrep₁₂⟩ :=
    WsIdx1Decomp40.explains_swap2 hek₁ hct₁ hγ₁ hγ₂ hex
  rw [← hAssoc] at hex₁₂ htr₁₂ hrep₁₂
  rw [← hAssoc (some (e₁, c₁))] at htr₁₂ hrep₁₂
  have htrP₂ :
      runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁', c₁')) :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ (some (e₁', c₁')) :: P₂) =
      runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂ ++
        .encrypt me s₂ cl₂ pq₂ (some (e₂, c₂)) :: P₂) := by
    have htrP₁ :
        runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁', c₁')) :: mid₂) =
        runTraceMoves r (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂) := by
      rw [WsIdx1DecompSwap.runTrace_append, WsIdx1DecompSwap.runTrace_append,
        runMoves_cons_fst₀, runMoves_cons_fst₀,
        WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _
          (some (e₁', c₁')) (some (e₁, c₁))]
    rw [WsIdx1DecompSwap.runTrace_append r
        (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁', c₁')) :: mid₂),
      WsIdx1DecompSwap.runTrace_append r
        (P₁ ++ .encrypt me s₁ cl₁ pq₁ (some (e₁, c₁)) :: mid₂),
      runMoves_cons_fst₀, runMoves_cons_fst₀, htrP₁,
      WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _
        (some (e₁', c₁')) (some (e₂, c₂))]
  obtain ⟨hex₅, htr₅, hrep₅⟩ := WsIdx1DecompSwap.explains_swap_append
    (by rw [htrP₂]; exact hek₂) (by rw [htrP₂]; exact hct₂)
    (by rw [htrP₂]; exact hγ₅) hex₁₂
  exact ⟨hex₅, htr₅.trans htr₁₂, hrep₅.trans hrep₁₂⟩

theorem decryptNoop_split81 {r : Records}
    {pre₀ mid₁ mid₂ mid₃ mid₄ mid₅ post₅ : List Move}
    {A₁ E₁ E₂ m₃ A₂ E₅ : Move}
    (hA₁ : A₁.decryptMsgIdx? = none) (hE₁ : E₁.decryptMsgIdx? = none)
    (hE₂ : E₂.decryptMsgIdx? = none) (hm₃ : m₃.decryptMsgIdx? = none)
    (hA₂ : A₂.decryptMsgIdx? = none) (hE₅ : E₅.decryptMsgIdx? = none)
    (hpre₀ : MovesFrom InvisibleNoEffect (setupTrace r) pre₀)
    (hmid₁ : MovesFrom InvisibleNoEffect (A₁.next (runTraceMoves r pre₀)) mid₁)
    (hmid₂ : MovesFrom InvisibleNoEffect
      (E₁.next (runTraceMoves r (pre₀ ++ A₁ :: mid₁))) mid₂)
    (hmid₃ : MovesFrom InvisibleNoEffect
      (E₂.next (runTraceMoves r (pre₀ ++ A₁ :: mid₁ ++ E₁ :: mid₂))) mid₃)
    (hmid₄ : MovesFrom InvisibleNoEffect
      (m₃.next (runTraceMoves r
        (pre₀ ++ A₁ :: mid₁ ++ E₁ :: mid₂ ++ E₂ :: mid₃))) mid₄)
    (hmid₅ : MovesFrom InvisibleNoEffect
      (A₂.next (runTraceMoves r
        (pre₀ ++ A₁ :: mid₁ ++ E₁ :: mid₂ ++ E₂ :: mid₃ ++ m₃ :: mid₄))) mid₅)
    (hpost₅ : MovesFrom InvisibleNoEffect
      (E₅.next (runTraceMoves r
        (pre₀ ++ A₁ :: mid₁ ++ E₁ :: mid₂ ++ E₂ :: mid₃ ++
          m₃ :: mid₄ ++ A₂ :: mid₅))) post₅) :
    WsIdx1DecryptNoop.DecryptNoop r
      (pre₀ ++ A₁ :: mid₁ ++ E₁ :: mid₂ ++ E₂ :: mid₃ ++
        m₃ :: mid₄ ++ A₂ :: mid₅ ++ E₅ :: post₅) := by
  have h40 := WsIdx1Decomp40.decryptNoop_split40
    hA₁ hE₁ hE₂ hpre₀ hmid₁ hmid₂ hmid₃
  have h1 := WsIdx1Decomp40.decryptNoop_snoc h40 (fun hd => absurd hm₃ hd)
  have h2 := WsIdx1Decomp40.decryptNoop_append_movesFrom h1
    (by rw [WsIdx1Decomp40.runTrace_snoc]; exact hmid₄)
  have h2' : WsIdx1DecryptNoop.DecryptNoop r
      (pre₀ ++ A₁ :: mid₁ ++ E₁ :: mid₂ ++ E₂ :: mid₃ ++ m₃ :: mid₄) := by
    simpa only [List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using h2
  have h3 := WsIdx1Decomp40.decryptNoop_snoc h2' (fun hd => absurd hA₂ hd)
  have h4 := WsIdx1Decomp40.decryptNoop_append_movesFrom h3
    (by rw [WsIdx1Decomp40.runTrace_snoc]; exact hmid₅)
  have h4' : WsIdx1DecryptNoop.DecryptNoop r
      (pre₀ ++ A₁ :: mid₁ ++ E₁ :: mid₂ ++ E₂ :: mid₃ ++
        m₃ :: mid₄ ++ A₂ :: mid₅) := by
    simpa only [List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append] using h4
  have h5 := WsIdx1Decomp40.decryptNoop_snoc h4' (fun hd => absurd hE₅ hd)
  have h6 := WsIdx1Decomp40.decryptNoop_append_movesFrom h5
    (by rw [WsIdx1Decomp40.runTrace_snoc]; exact hpost₅)
  simpa only [List.append_assoc, List.singleton_append,
    List.cons_append, List.nil_append] using h6

attribute [local irreducible] setupPublic setupSecret

theorem split5_take_get {α : Type _} (P : List α) (a : α) (M₁ : List α) (b : α)
    (M₂ : List α) (c : α) (M₃ : List α) (d : α) (M₄ : List α) (e : α)
    (Q : List α) :
    let P₁ := P ++ a :: M₁
    let P₂ := P₁ ++ b :: M₂
    let P₃ := P₂ ++ c :: M₃
    let P₄ := P₃ ++ d :: M₄
    let L := P₄ ++ e :: Q
    L.take P.length = P ∧ L[P.length]? = some a ∧
      L.take P₁.length = P₁ ∧ L[P₁.length]? = some b ∧
      L.take P₂.length = P₂ ∧ L[P₂.length]? = some c ∧
      L.take P₃.length = P₃ ∧ L[P₃.length]? = some d ∧
      L.take P₄.length = P₄ ∧ L[P₄.length]? = some e := by
  dsimp only
  have h₁ : P ++ a :: M₁ ++ b :: M₂ ++ c :: M₃ ++ d :: M₄ ++ e :: Q =
      P ++ a :: (M₁ ++ b :: M₂ ++ c :: M₃ ++ d :: M₄ ++ e :: Q) := by
    simp only [List.append_assoc, List.cons_append]
  have h₂ : P ++ a :: M₁ ++ b :: M₂ ++ c :: M₃ ++ d :: M₄ ++ e :: Q =
      (P ++ a :: M₁) ++ b :: (M₂ ++ c :: M₃ ++ d :: M₄ ++ e :: Q) := by
    simp only [List.append_assoc, List.cons_append]
  have h₃ : P ++ a :: M₁ ++ b :: M₂ ++ c :: M₃ ++ d :: M₄ ++ e :: Q =
      (P ++ a :: M₁ ++ b :: M₂) ++ c :: (M₃ ++ d :: M₄ ++ e :: Q) := by
    simp only [List.append_assoc, List.cons_append]
  have h₄ : P ++ a :: M₁ ++ b :: M₂ ++ c :: M₃ ++ d :: M₄ ++ e :: Q =
      (P ++ a :: M₁ ++ b :: M₂ ++ c :: M₃) ++ d :: (M₄ ++ e :: Q) := by
    simp only [List.append_assoc, List.cons_append]
  refine ⟨by rw [h₁]; exact List.take_left, by rw [h₁]; simp,
    by rw [h₂]; exact List.take_left, by rw [h₂]; simp,
    by rw [h₃]; exact List.take_left, by rw [h₃]; simp,
    by rw [h₄]; exact List.take_left, by rw [h₄]; simp,
    List.take_left, by simp⟩

theorem links81Own_of {r : Records} {pre₀ mid₁ mid₂ mid₃₄ mid₅ post₅ : List Move}
    {hb₁ hb₄ : DY.Libsignal.PQXDH.BundleHandles}
    {sh₁ sh₄ s₁ s₂ s₅ cl₁ cl₂ cl₅ : Nat} {tr₁ tr₂ tr₃ tr₄ tr₅ : ExecTrace}
    {o₁ o₂ : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {stA₁ stA₂ : DY.Libsignal.TripleRatchet.TRState}
    (hnb : CompSetupSecrecy.NoBrk r
      (pre₀ ++ .aliceStart r.alice r.bob 4 6 hb₁ sh₁ :: mid₁ ++
        .encrypt r.alice s₁ cl₁ (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂ ++
        .encrypt r.alice s₂ cl₂ (tr₃.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₃₄ ++
        .aliceStart r.alice r.bob 4 6 hb₄ sh₄ :: mid₅ ++
        .encrypt r.alice s₅ cl₅ (tr₅.length + 2)
          (some (tr₄.length + 3, tr₄.length + 4)) :: post₅))
    (ho₁ : o₁ = aliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none)
    (hstA₁ : stA₁ = aliceStartState tr₁ r.bob o₁)
    (ho₂ : o₂ = aliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none)
    (hstA₂ : stA₂ = aliceStartState tr₄ r.bob o₂)
    (htr₁ : runTraceMoves r pre₀ = tr₁)
    (htr₂ : runTraceMoves r
      (pre₀ ++ .aliceStart r.alice r.bob 4 6 hb₁ sh₁ :: mid₁) = tr₂)
    (htr₃ : runTraceMoves r
      (pre₀ ++ .aliceStart r.alice r.bob 4 6 hb₁ sh₁ :: mid₁ ++
        .encrypt r.alice s₁ cl₁ (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂) = tr₃)
    (htr₄ : runTraceMoves r
      (pre₀ ++ .aliceStart r.alice r.bob 4 6 hb₁ sh₁ :: mid₁ ++
        .encrypt r.alice s₁ cl₁ (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂ ++
        .encrypt r.alice s₂ cl₂ (tr₃.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₃₄) = tr₄)
    (htr₅ : runTraceMoves r
      (pre₀ ++ .aliceStart r.alice r.bob 4 6 hb₁ sh₁ :: mid₁ ++
        .encrypt r.alice s₁ cl₁ (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂ ++
        .encrypt r.alice s₂ cl₂ (tr₃.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₃₄ ++
        .aliceStart r.alice r.bob 4 6 hb₄ sh₄ :: mid₅) = tr₅)
    (hA₁ : (Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁).next tr₁ =
      aliceStartTrOfOut tr₁ r.alice r.bob o₁)
    (hA₂ : (Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄).next tr₄ =
      aliceStartTrOfOut tr₄ r.alice r.bob o₂)
    (hE₁ : (Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂ =
      encNextTr tr₂ r.alice s₁ stA₁ cl₁ (tr₂.length + 2))
    (hE₂ : (Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₃ =
      encNextTr tr₃ r.alice s₂ (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2))
    (hE₅ : (Move.encrypt r.alice s₅ cl₅ (tr₅.length + 2)
        (some (tr₄.length + 3, tr₄.length + 4))).next tr₅ =
      encNextTr tr₅ r.alice s₅ stA₂ cl₅ (tr₅.length + 2)) :
    WsIdx1PrefDefs.Links81Own r
      (pre₀ ++ .aliceStart r.alice r.bob 4 6 hb₁ sh₁ :: mid₁ ++
        .encrypt r.alice s₁ cl₁ (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₂ ++
        .encrypt r.alice s₂ cl₂ (tr₃.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: mid₃₄ ++
        .aliceStart r.alice r.bob 4 6 hb₄ sh₄ :: mid₅ ++
        .encrypt r.alice s₅ cl₅ (tr₅.length + 2)
          (some (tr₄.length + 3, tr₄.length + 4)) :: post₅)
      tr₁ tr₂ tr₃ tr₄ tr₅ cl₁ cl₂ cl₅ := by
  obtain ⟨t₁, g₁, t₂, g₂, t₃, g₃, t₄, g₄, t₅, g₅⟩ :=
    split5_take_get pre₀ (.aliceStart r.alice r.bob 4 6 hb₁ sh₁) mid₁
      (.encrypt r.alice s₁ cl₁ (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))) mid₂
      (.encrypt r.alice s₂ cl₂ (tr₃.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))) mid₃₄
      (.aliceStart r.alice r.bob 4 6 hb₄ sh₄) mid₅
      (.encrypt r.alice s₅ cl₅ (tr₅.length + 2)
        (some (tr₄.length + 3, tr₄.length + 4))) post₅
  refine ⟨hnb, _, _, _, _, _, hb₁, hb₄, sh₁, sh₄, s₁, s₂, s₅,
    WsIdx1Decomp40.split3_lt₁ pre₀ mid₁,
    WsIdx1Decomp40.split3_lt₂ (pre₀ ++ _ :: mid₁) mid₂,
    WsIdx1Decomp40.split3_lt₂ (pre₀ ++ _ :: mid₁ ++ _ :: mid₂) mid₃₄,
    WsIdx1Decomp40.split3_lt₂ (pre₀ ++ _ :: mid₁ ++ _ :: mid₂ ++ _ :: mid₃₄) mid₅,
    by rw [t₁, htr₁], g₁, by rw [t₂, htr₂], g₂, by rw [t₃, htr₃], g₃,
    by rw [t₄, htr₄], g₄, by rw [t₅, htr₅], g₅,
    by rw [WsIdx1Decomp40.c_tr_eq, WsIdx1Decomp40.c_out_eq, ← ho₁]; exact hA₁,
    by rw [WsIdx1Decomp40.c_tr_eq, WsIdx1Decomp40.c_out_eq, ← ho₂]; exact hA₂,
    by rw [WsIdx1Decomp40.census_encNextTr_eq, WsIdx1Decomp40.c_st_eq,
      WsIdx1Decomp40.c_out_eq, ← ho₁, ← hstA₁]; exact hE₁,
    by rw [WsIdx1Decomp40.census_encNextTr_eq, WsIdx1Decomp40.census_encSt_eq,
      WsIdx1Decomp40.c_st_eq, WsIdx1Decomp40.c_out_eq, ← ho₁, ← hstA₁]; exact hE₂,
    by rw [WsIdx1Decomp40.census_encNextTr_eq, WsIdx1Decomp40.c_st_eq,
      WsIdx1Decomp40.c_out_eq, ← ho₂, ← hstA₂]; exact hE₅⟩

theorem honestKeysFrom_bob_seg {tr : ExecTrace} {mid₃ mid₄ : List Move}
    {m₃ : Move} (hm₃ : ∀ me sIdx cl pq wr, m₃ ≠ Move.encrypt me sIdx cl pq wr)
    (hmid₃ : Census443Defs.MovesFrom Census443Defs.InvisibleNoEffect tr mid₃)
    (hmid₄ : Census443Defs.MovesFrom Census443Defs.InvisibleNoEffect
      (m₃.next (runMoves mid₃ tr).1) mid₄) :
    honestKeysFrom tr (mid₃ ++ m₃ :: mid₄) = [] := by
  have hM₃ : honestKeysFrom (runMoves mid₃ tr).1 [m₃] = [] :=
    CompRSchedBSalts.honestKeysFrom_noEncrypt
      (fun m hm => by simp at hm; subst hm; exact hm₃)
  rw [CompRSchedBSalts.honestKeysFrom_append mid₃ (m₃ :: mid₄),
    CompRSchedBSalts.honestKeysFrom_movesFrom_invisibleNoEffect hmid₃,
    List.nil_append, show m₃ :: mid₄ = [m₃] ++ mid₄ from rfl,
    CompRSchedBSalts.honestKeysFrom_append [m₃] mid₄, hM₃, List.nil_append]
  exact CompRSchedBSalts.honestKeysFrom_movesFrom_invisibleNoEffect hmid₄

theorem honestSalts_schedB81_bob_mem {r : Records}
    {s₀ s₁ s₂ mid₃ mid₄ s₄ s₅ : List Move} {A₁ A₂ E₁ E₂ m₃ E₅ : Move}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace}
    {o₁ o₂ : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {b me₁ me₂ me₅ : Participant} {i₁ i₂ i₅ cl₁ cl₂ cl₅ pq₁ pq₂ pq₅ : Nat}
    (hE₁ : ∃ wr, E₁ = Move.encrypt me₁ i₁ cl₁ pq₁ wr)
    (hE₂ : ∃ wr, E₂ = Move.encrypt me₂ i₂ cl₂ pq₂ wr)
    (hE₅ : ∃ wr, E₅ = Move.encrypt me₅ i₅ cl₅ pq₅ wr)
    (hA₁ : ∀ me sIdx cl pq wr, A₁ ≠ Move.encrypt me sIdx cl pq wr)
    (hm₃ : ∀ me sIdx cl pq wr, m₃ ≠ Move.encrypt me sIdx cl pq wr)
    (hA₂ : ∀ me sIdx cl pq wr, A₂ ≠ Move.encrypt me sIdx cl pq wr)
    (htr₁ : tr₁ = (runMoves s₀ (setupTrace r)).1)
    (htr₂ : tr₂ = (runMoves s₁ (A₁.next tr₁)).1)
    (htr₃ : tr₃ = (runMoves s₂ (E₁.next tr₂)).1)
    (htr_bob : tr_bob = (runMoves mid₃ (E₂.next tr₃)).1)
    (htr₄ : tr₄ = (runMoves mid₄ (m₃.next tr_bob)).1)
    (htr₅ : tr₅ = (runMoves s₄ (A₂.next tr₄)).1)
    (hs₀ : CompRSchedBSalts.SaltFree (setupTrace r) s₀)
    (hs₁ : CompRSchedBSalts.SaltFree (A₁.next tr₁) s₁)
    (hs₂ : CompRSchedBSalts.SaltFree (E₁.next tr₂) s₂)
    (hmid₃ : Census443Defs.MovesFrom Census443Defs.InvisibleNoEffect
      (E₂.next tr₃) mid₃)
    (hmid₄ : Census443Defs.MovesFrom Census443Defs.InvisibleNoEffect
      (m₃.next tr_bob) mid₄)
    (hs₄ : CompRSchedBSalts.SaltFree (A₂.next tr₄) s₄)
    (hs₅ : CompRSchedBSalts.SaltFree (E₅.next tr₅) s₅)
    (henc₁ : E₁.next tr₂ = Census443Defs.encNextTr tr₂ me₁ i₁
      (Census443Defs.iniAliceStartState tr₁ b o₁) cl₁ pq₁)
    (henc₂ : E₂.next tr₃ = Census443Defs.encNextTr tr₃ me₂ i₂
      (Census443Defs.encSt tr₂
        (Census443Defs.iniAliceStartState tr₁ b o₁) cl₁) cl₂ pq₂)
    (henc₅ : E₅.next tr₅ = Census443Defs.encNextTr tr₅ me₅ i₅
      (Census443Defs.iniAliceStartState tr₄ b o₂) cl₅ pq₅)
    {s : DY.Bytes}
    (hs : s ∈ honestSalts r
      (s₀ ++ A₁ :: s₁ ++ E₁ :: s₂ ++ E₂ :: mid₃ ++ m₃ :: mid₄ ++
        A₂ :: s₄ ++ E₅ :: s₅)) :
    s = DY.Spqr.zeroKey ∨
      s = DY.Spqr.spqrChainKey o₁.keys.pqr
        DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1) ∨
      s = (DY.Spqr.spqrSend
        (Census443Defs.encSt tr₂
          (Census443Defs.iniAliceStartState tr₁ b o₁) cl₁).spqr
        (randTerm (tr₃.length + 1) cl₂)).2.1 ∨
      s = DY.Spqr.spqrChainKey o₂.keys.pqr
        DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1) := by
  obtain ⟨wr₁, rfl⟩ := hE₁
  obtain ⟨wr₂, rfl⟩ := hE₂
  obtain ⟨wr₅, rfl⟩ := hE₅
  have hA₁_keys : honestKeysFrom tr₁ [A₁] = [] :=
    CompRSchedBSalts.honestKeysFrom_noEncrypt
      (fun m hm => by simp at hm; subst hm; exact hA₁)
  have hA₂_keys : honestKeysFrom tr₄ [A₂] = [] :=
    CompRSchedBSalts.honestKeysFrom_noEncrypt
      (fun m hm => by simp at hm; subst hm; exact hA₂)
  have htr₄_seg : tr₄ =
      (runMoves (mid₃ ++ m₃ :: mid₄)
        ((Move.encrypt me₂ i₂ cl₂ pq₂ wr₂).next tr₃)).1 := by
    rw [runMoves_append_fst, ← htr_bob, runMoves_cons_fst₀, ← htr₄]
  have hbob_keys :
      honestKeysFrom ((Move.encrypt me₂ i₂ cl₂ pq₂ wr₂).next tr₃)
        (mid₃ ++ m₃ :: mid₄) = [] := by
    refine honestKeysFrom_bob_seg hm₃ hmid₃ ?_
    rw [← htr_bob]
    exact hmid₄
  let pqr₁ := DY.Spqr.spqrInit o₁.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
  let pqr₂ := DY.Spqr.spqrInit o₂.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
  let c₁ := randTerm (tr₂.length + 1) cl₁
  let c₂ := randTerm (tr₃.length + 1) cl₂
  let c₅ := randTerm (tr₅.length + 1) cl₅
  have heq :
      honestSalts r
        (s₀ ++ A₁ :: s₁ ++ Move.encrypt me₁ i₁ cl₁ pq₁ wr₁ :: s₂ ++
          Move.encrypt me₂ i₂ cl₂ pq₂ wr₂ :: mid₃ ++ m₃ :: mid₄ ++ A₂ :: s₄ ++
          Move.encrypt me₅ i₅ cl₅ pq₅ wr₅ :: s₅) =
      [DY.Spqr.zeroKey,
       DY.Spqr.spqrChainKey o₁.keys.pqr
         DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1),
       ({ st := (DY.Spqr.spqrSend pqr₁ c₁).1,
          coins := c₂ } : DY.Spqr.SendKey.SubF DY.Bytes).pack,
       DY.Spqr.spqrChainKey o₂.keys.pqr
         DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1)] := by
    unfold honestSalts
    congr 1
    have hassoc :
        s₀ ++ A₁ :: s₁ ++ Move.encrypt me₁ i₁ cl₁ pq₁ wr₁ :: s₂ ++
          Move.encrypt me₂ i₂ cl₂ pq₂ wr₂ :: mid₃ ++ m₃ :: mid₄ ++ A₂ :: s₄ ++
          Move.encrypt me₅ i₅ cl₅ pq₅ wr₅ :: s₅ =
        s₀ ++ ([A₁] ++ (s₁ ++ (Move.encrypt me₁ i₁ cl₁ pq₁ wr₁ :: s₂ ++
          (Move.encrypt me₂ i₂ cl₂ pq₂ wr₂ :: (mid₃ ++ m₃ :: mid₄) ++
            ([A₂] ++ (s₄ ++ Move.encrypt me₅ i₅ cl₅ pq₅ wr₅ :: s₅)))))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hassoc, CompRSchedBSalts.honestKeysFrom_append s₀,
      CompRSchedBSalts.honestKeysFrom_saltFree hs₀, List.nil_append, ← htr₁,
      CompRSchedBSalts.honestKeysFrom_append [A₁], hA₁_keys, List.nil_append]
    dsimp only [runMoves]
    rw [CompRSchedBSalts.honestKeysFrom_append s₁,
      CompRSchedBSalts.honestKeysFrom_saltFree hs₁, List.nil_append, ← htr₂,
      List.cons_append, CompRSchedBSalts.honestKeysFrom_encrypt_cons henc₁,
      ← henc₁, CompRSchedBSalts.honestKeysFrom_append s₂,
      CompRSchedBSalts.honestKeysFrom_saltFree hs₂, List.nil_append, ← htr₃,
      List.cons_append, CompRSchedBSalts.honestKeysFrom_encrypt_cons henc₂,
      ← henc₂, CompRSchedBSalts.honestKeysFrom_append (mid₃ ++ m₃ :: mid₄),
      hbob_keys, List.nil_append, ← htr₄_seg,
      CompRSchedBSalts.honestKeysFrom_append [A₂], hA₂_keys, List.nil_append]
    dsimp only [runMoves]
    rw [CompRSchedBSalts.honestKeysFrom_append s₄,
      CompRSchedBSalts.honestKeysFrom_saltFree hs₄, List.nil_append, ← htr₅,
      CompRSchedBSalts.honestKeysFrom_encrypt_cons henc₅, ← henc₅,
      CompRSchedBSalts.honestKeysFrom_saltFree hs₅]
    change [(DY.Spqr.spqrSend pqr₁ c₁).2.1,
      (DY.Spqr.spqrSend (DY.Spqr.spqrSend pqr₁ c₁).1 c₂).2.1,
      (DY.Spqr.spqrSend pqr₂ c₅).2.1] = _
    rw [CompRSchedBSalts.spqrSend_spqrInit_key,
      CompRSchedBSalts.spqrSend_after_send_key,
      CompRSchedBSalts.spqrSend_spqrInit_key]
  rw [heq] at hs
  have h2 :
      ({ st := (DY.Spqr.spqrSend pqr₁ c₁).1,
         coins := c₂ } : DY.Spqr.SendKey.SubF DY.Bytes).pack =
      (DY.Spqr.spqrSend
        (Census443Defs.encSt tr₂
          (Census443Defs.iniAliceStartState tr₁ b o₁) cl₁).spqr c₂).2.1 :=
    (CompRSchedBSalts.spqrSend_after_send_key pqr₁ c₁ c₂).symm
  rw [h2] at hs
  simpa using hs

theorem x81_eq (r : Records) (tr₁ tr₂ tr₄ : ExecTrace) (cl₁ : Nat) :
    let o₁ := aliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    let o₂ := aliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none
    WsIdx1CensusDefs.x81Idx1 r tr₁ tr₂ tr₄ cl₁ =
      ⟨o₂.ek, o₂.ct,
        encOut tr₂ (aliceStartState tr₁ r.bob o₁) cl₁ (tr₂.length + 2)⟩ := rfl

theorem census_wire6_eq : WsIdx1CensusDefs.wire6Idx1Bytes = wireAt 81 := by
  show WsIdx1CensusDefs.recvAt 81 = wireAt 81
  rw [WsIdx1Decomp40.census_recvAt_eq]

theorem ek2PubKey_eq :
    Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts.ek2PubKey =
      WsIdx1CensusDefs.ek2PubKey := rfl

set_option maxRecDepth 200000 in
theorem checkOuter_wire81Fast :
    CompFitsNames.checkPreKeyOuter
      Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1.setup
      compI0 wire81Fast = true := by decide +kernel

end Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Aux
