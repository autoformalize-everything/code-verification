/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Clean Explanations, Read-Collision Preservation, and Whisper Step Assembly

Defines `rcvMoveTerm`, `AcceptCollision`, `RecvExcuseFree`, `CBadBridgeHyp`, and `CBadG2Hyp`,
proves preservation of `¬ ReadCollision` across non-decrypt and decrypt blocks, and establishes
clean whisper reselection and step assembly (`cBadStep_whisper_before_c13`, `cBadStep_whisper_c13`).
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)

/-! ## Definitions and Compatibility Abbreviations -/

abbrev CleanBy := Clean

abbrev RecvBody := RecvMsgBody

theorem CleanBy.explains {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms : List Move}
    {τ₁ : List MachineEvent} (h : CleanBy interpretation r S who ok g ms τ₁) :
    ExplainsMoves interpretation r S who ok g ms τ₁ := h.1

theorem CleanBy.matched {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms : List Move}
    {τ₁ : List MachineEvent} (h : CleanBy interpretation r S who ok g ms τ₁) :
    MatchedPrefix interpretation r S who g ms τ₁ := h.1.1

theorem CleanBy.not_readCollision {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms : List Move}
    {τ₁ : List MachineEvent} (h : CleanBy interpretation r S who ok g ms τ₁) :
    ¬ ReadCollision interpretation r S g ms τ₁ := h.2

theorem cleanBy_prefix {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms₁ ms₂ : List Move}
    {τ₁ τ₂ : List MachineEvent} (h : CleanBy interpretation r S who ok g (ms₁ ++ ms₂) (τ₁ ++ τ₂))
    (hlen : τ₁.length = (runVis r ms₁).length) :
    CleanBy interpretation r S who ok g ms₁ τ₁ :=
  clean_prefix hlen h

/-- Network message term read by a `decrypt` or `decryptSkipped` move on `tr`, or `none` for all
other moves. -/
@[expose] def rcvMoveTerm (tr : ExecTrace) (m : Move) : Option DY.Bytes := m.decryptMsgIdx?.bind tr.getMessageSentAt

@[scoped simp] theorem rcvMoveTerm_decrypt (tr : ExecTrace) (me : Participant)
    (stateIdx msgIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) :
    rcvMoveTerm tr (.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped) = tr.getMessageSentAt msgIdx := rfl

@[scoped simp] theorem rcvMoveTerm_decryptSkipped (tr : ExecTrace) (me : Participant)
    (stateIdx msgIdx skIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (wrapped : Bool) :
    rcvMoveTerm tr (.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped) =
      tr.getMessageSentAt msgIdx := rfl

private theorem rcvMoveTerm_imp_moveReadsCollidingMsg {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Move} {e : MachineEvent} {m : Move}
    {b : HwBytes} {t : DY.Bytes} (hrb : RecvMsgBody e b) (ht : rcvMoveTerm (runTraceMoves r pre) m = some t)
    (hcol : RecvCollision interpretation r S g pre t) :
    MoveReadsCollidingMsg interpretation r S g pre e m := by
  cases m <;> simp [rcvMoveTerm, Move.decryptMsgIdx?] at ht
  all_goals exact ⟨b, t, hrb, ht, hcol⟩

private theorem moveReadsCollidingMsg_of_rcvMoveTerm_some {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Move}
    {e : MachineEvent} {m : Move} {t : DY.Bytes} (ht : rcvMoveTerm (runTraceMoves r pre) m = some t)
    (hRd : MoveReadsCollidingMsg interpretation r S g pre e m) :
    ∃ b, RecvMsgBody e b ∧ RecvCollision interpretation r S g pre t := by
  cases m <;> simp only [rcvMoveTerm, Move.decryptMsgIdx?, MoveReadsCollidingMsg] at ht hRd
  case decrypt | decryptSkipped =>
    obtain ⟨b, t', hrb, ht', hc⟩ := hRd; cases ht.symm.trans ht'; exact ⟨b, hrb, hc⟩
  all_goals nomatch ht

/-- Second disjunct of `WhisperExcused`: some representation of `b` is accepted via
`ModelAcceptsTermAfterCoinSplit`, and every accepted representation suffers `RecvCollision`. -/
abbrev AcceptCollision (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool) (g : Ghost) (ms : List Move)
    (τ₁ : List MachineEvent) (e : MachineEvent) (τ₂ : List MachineEvent) (b : HwBytes) : Prop :=
  let reps := recvRepresentations interpretation r S g ms b
  let accepts := ModelAcceptsTermAfterCoinSplit interpretation r S who ok g ms τ₁ e τ₂
  (∃ t ∈ reps, accepts t) ∧ ∀ t ∈ reps, accepts t → RecvCollision interpretation r S g ms t

abbrev AcceptCollisionBy := AcceptCollision

/-- Neither `ReselectCollision` on `t` nor `AcceptCollision` on `b` occurs at `(g, ms)` on `τ₁`. -/
abbrev RecvExcuseFree (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool) (g : Ghost) (ms : List Move)
    (τ₁ : List MachineEvent) (e : MachineEvent) (τ₂ : List MachineEvent) (b : HwBytes) (t : DY.Bytes) : Prop :=
  ¬ ReselectCollision interpretation r S g ms t ∧ ¬ AcceptCollision interpretation r S who ok g ms τ₁ e τ₂ b

/-! ## Preservation of `¬ ReadCollision` -/

private theorem runVis_take_length_lt_of_moveReadsCollidingMsg {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {i : Nat}
    {m : Move} {e : MachineEvent} (hm : ms[i]? = some m)
    (hRd : MoveReadsCollidingMsg interpretation r S g (ms.take i) e m) :
    (runVis r (ms.take i)).length < (runVis r ms).length := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hm
  have hpos : 1 ≤ (m.vis (runTraceMoves r (ms.take i))).length := by
    cases m <;> simp only [MoveReadsCollidingMsg] at hRd
    case decrypt | decryptSkipped => obtain ⟨_, t, _, ht, _⟩ := hRd; simp [Move.vis, decVis, ht]
    case bobStart shown =>
      obtain ⟨hsh, _⟩ := hRd; obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by omega⟩; simp [Move.vis, bobVis]
  conv_rhs => rw [← List.take_append_drop i ms, List.drop_eq_getElem_cons hi, hget, runVis_append]
  simp only [runMoves, List.length_append]; omega

private theorem split_append_of_length_lt {α : Type} {acc blk τ₁ : List α} {e : α} {τ₂ : List α}
    (heq : acc ++ blk = τ₁ ++ e :: τ₂) (hlt : τ₁.length < acc.length) :
    ∃ τ₂_acc, acc = τ₁ ++ e :: τ₂_acc ∧ τ₂ = τ₂_acc ++ blk := by
  have h1 : acc.take τ₁.length = τ₁ := by
    have h := congrArg (List.take τ₁.length) heq
    rwa [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_left] at h
  have hdrop := congrArg (List.drop τ₁.length) heq
  rw [List.drop_append_of_le_length (Nat.le_of_lt hlt), List.drop_left] at hdrop
  cases hd : acc.drop τ₁.length with
  | nil => have : 0 < (acc.drop τ₁.length).length := by simp; omega
           simp [hd] at this
  | cons a tl =>
    rw [hd, List.cons_append, List.cons.injEq] at hdrop; obtain ⟨rfl, htl⟩ := hdrop
    exact ⟨tl, by conv_lhs => rw [← List.take_append_drop τ₁.length acc, h1, hd], htl.symm⟩

private theorem readCol_prefix_contra {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ δ : List Move} {acc blk τ₁ τ₂ : List MachineEvent}
    {i : Nat} {e : MachineEvent} {m : Move} {wire pt : HwBytes}
    (hnd : ¬ ReadCollision interpretation r S g ms₀ acc) (hlen : acc.length = (runVis r ms₀).length)
    (hi : i < ms₀.length) (heq : acc ++ (.recv wire :: blk) = τ₁ ++ e :: τ₂)
    (hm : (ms₀ ++ δ)[i]? = some m)
    (hF : List.Forall₂ (EventMatchesEntry interpretation r S g) τ₁ (runVis r ((ms₀ ++ δ).take i)))
    (hpt : (τ₂.filter fun e => eventKind e != .rng).head? = some (.accept pt))
    (hRd : MoveReadsCollidingMsg interpretation r S g ((ms₀ ++ δ).take i) e m) : False := by
  have htk : (ms₀ ++ δ).take i = ms₀.take i := List.take_append_of_le_length (Nat.le_of_lt hi)
  have hm₀ : ms₀[i]? = some m := by rwa [List.getElem?_append_left hi] at hm
  rw [htk] at hF hRd
  have hlt : τ₁.length < acc.length := by
    rw [hF.length_eq, hlen]; exact runVis_take_length_lt_of_moveReadsCollidingMsg hm₀ hRd
  obtain ⟨τ₂_acc, hacc, rfl⟩ := split_append_of_length_lt heq hlt
  rw [List.filter_append] at hpt
  cases hf : τ₂_acc.filter (fun e => eventKind e != .rng) with
  | nil => rw [hf, List.nil_append] at hpt; cases hpt
  | cons a₀ tl =>
    rw [hf, List.cons_append, List.head?_cons] at hpt
    exact hnd ⟨i, τ₁, e, τ₂_acc, m, hacc, hm₀, hF, ⟨pt, by simp [hf, hpt]⟩, hRd⟩

/-- Moves that read a received network or prekey message (`decrypt`, `decryptSkipped`, `bobStart`). -/
@[expose] def isReadMove : Move → Bool
  | .decrypt .. | .decryptSkipped .. | .bobStart .. => true
  | _ => false

private theorem not_moveReadsCollidingMsg_of_isReadMove_false {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Move}
    {e : MachineEvent} {m : Move} (h : isReadMove m = false) :
    ¬ MoveReadsCollidingMsg interpretation r S g pre e m := by
  cases m <;> simp [isReadMove, MoveReadsCollidingMsg] at h ⊢

/-- Preserves `¬ ReadCollision` across an accepting `bobStart` move when the read `(ek, ct, msg)`
triple avoids `KyberMismatchOn`. -/
theorem not_readCollision_snoc_bobStart {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ : List Move}
    {bP a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32} {shown : Nat}
    {acc : List MachineEvent} {b d pt : HwBytes} (hnd : ¬ ReadCollision interpretation r S g ms₀ acc)
    (hlen : acc.length = (runVis r ms₀).length) (hnkm : ∀ p ek ct msg, parsePreKeyWire b = some p →
      (runTraceMoves r ms₀).getMessageSentAt mh.ek = some ek →
      (runTraceMoves r ms₀).getMessageSentAt mh.ct = some ct →
      (runTraceMoves r ms₀).getMessageSentAt mh.msg = some msg →
      ¬ KyberMismatchOn interpretation r S g p ⟨ek, ct, msg⟩) :
    ¬ ReadCollision interpretation r S g (ms₀ ++ [Move.bobStart bP a kh regA mh pqIdx spqrMsgIdx shown])
      (acc ++ [.recv b, .rng d, .accept pt]) := by
  rintro ⟨i, τ₁, e, τ₂, m, heq, hm, hF, ⟨pt', hpt⟩, hRd⟩
  by_cases hi : i < ms₀.length
  · exact readCol_prefix_contra hnd hlen hi heq hm hF hpt hRd
  · obtain rfl : i = ms₀.length := by
      have := (List.getElem?_eq_some_iff.mp hm).1; simp only [List.length_append, List.length_singleton] at this; omega
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at hm
    subst hm; rw [List.take_left] at hF hRd
    have hdrop := congrArg (List.drop acc.length) heq
    rw [List.drop_left, ← hF.length_eq.trans hlen.symm, List.drop_left] at hdrop
    injection hdrop with he_eq _; subst he_eq
    obtain ⟨_, b', p, ek, ct, msg, hb', hp, hek, hct, hmsg, hkm⟩ := hRd
    injection hb' with hb_eq; subst hb_eq
    exact hnkm p ek ct msg hp hek hct hmsg hkm

/-- Preserves `¬ ReadCollision` across an accepting decrypt block `pre ++ m_dec :: post` when `pre`
and `post` contain no read moves and the term read by `m_dec` avoids `RecvCollision`. -/
private theorem not_readCollision_snoc_decrypt {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ pre post : List Move} {m_dec : Move}
    {acc τ₂_dec : List MachineEvent} {wire : HwBytes} {t₀ : DY.Bytes}
    (hnd : ¬ ReadCollision interpretation r S g ms₀ acc) (hlen : acc.length = (runVis r ms₀).length)
    (hpre_no_read : ∀ m ∈ pre, isReadMove m = false) (hpost_no_read : ∀ m ∈ post, isReadMove m = false)
    (hm_dec : rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m_dec = some t₀)
    (hnc : ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t₀) :
    ¬ ReadCollision interpretation r S g (ms₀ ++ (pre ++ m_dec :: post)) (acc ++ (.recv wire :: τ₂_dec)) := by
  rintro ⟨i, τ₁, e, τ₂, m, heq, hm, hF, ⟨pt, hpt⟩, hRd⟩
  by_cases hi₀ : i < ms₀.length
  · exact readCol_prefix_contra hnd hlen hi₀ heq hm hF hpt hRd
  · by_cases hi₁ : i < ms₀.length + pre.length
    · rw [← List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (Nat.le_of_not_lt hi₀)] at hm
      exact not_moveReadsCollidingMsg_of_isReadMove_false (hpre_no_read m (List.mem_of_getElem? hm)) hRd
    · by_cases hi_eq : i = ms₀.length + pre.length
      · subst hi_eq
        rw [← List.append_assoc, List.getElem?_append_right (by simp)] at hm
        obtain rfl : m = m_dec := by simpa using hm.symm
        rw [← List.append_assoc, List.take_left' (by simp)] at hRd
        exact hnc (moveReadsCollidingMsg_of_rcvMoveTerm_some hm_dec hRd).choose_spec.2
      · rw [show ms₀ ++ (pre ++ m_dec :: post) = (ms₀ ++ pre ++ [m_dec]) ++ post by simp [List.append_assoc],
          List.getElem?_append_right (by simp; omega)] at hm
        exact not_moveReadsCollidingMsg_of_isReadMove_false (hpost_no_read m (List.mem_of_getElem? hm)) hRd

/-- Extracts `¬ RecvCollision` on the term `t` read by `m` at `ms₀ ++ pre` from `¬ ReadCollision`
on `(ms₀ ++ (pre ++ m :: post), acc ++ .recv wire :: τ₂_dec)`. -/
theorem not_recvCollision_of_not_readCollision {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ pre post : List Move} {m : Move}
    {acc τ₂_dec : List MachineEvent} {wire b pt : HwBytes} {t : DY.Bytes} (hnd : ¬ ReadCollision interpretation r S g
      (ms₀ ++ (pre ++ m :: post)) (acc ++ .recv wire :: τ₂_dec))
    (hF₀ : List.Forall₂ (EventMatchesEntry interpretation r S g) acc (runVis r ms₀))
    (hpre_vis : (runMoves pre (runTraceMoves r ms₀)).2 = [])
    (hpt : (τ₂_dec.filter fun e => eventKind e != .rng).head? = some (.accept pt)) (hrb : RecvMsgBody (.recv wire) b)
    (ht : rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m = some t) :
    ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t := fun hcol => hnd <| by
  have htk : (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := by
    rw [← List.append_assoc]; exact List.take_left' (by simp)
  have hm : (ms₀ ++ (pre ++ m :: post))[ms₀.length + pre.length]? = some m := by
    rw [← List.append_assoc, List.getElem?_append_right (by simp)]; simp
  refine ⟨ms₀.length + pre.length, acc, .recv wire, τ₂_dec, m, rfl, hm, ?_, ⟨pt, hpt⟩, ?_⟩
  · rwa [htk, runVis_append, hpre_vis, List.append_nil]
  · rw [htk]; exact rcvMoveTerm_imp_moveReadsCollidingMsg hrb ht hcol

/-! ## Clean Reselection and Step Assembly -/

private theorem cBad_whisper_reselect_ef {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g₁ : Ghost} {ms₁ : List Move} {acc τ₂ : List MachineEvent}
    {tag : BitVec 8} {body b pt : HwBytes} {t₁ : DY.Bytes}
    (hex₁ : ExplainsMoves interpretation r S who ok g₁ ms₁ acc)
    (ht₁ : t₁ ∈ recvRepresentations interpretation r S g₁ ms₁ b)
    (hpt : (τ₂.filter fun e => eventKind e != .rng).head? = some (.accept pt))
    (hrb : (tag = wireWhisperTag ∧ b = body) ∨ (∃ p, parsePreKeyWire (tag :: body) = some p ∧ b = p.message ∧
        KnownBaseKey interpretation r S g₁ ms₁ p))
    (hncol : ¬ CollisionAt interpretation r S who ok (acc ++ .recv (tag :: body) :: τ₂)) :
    ∃ (g' : Ghost) (ms' : List Move) (t' : DY.Bytes),
      CleanBy interpretation r S who ok g' ms' acc ∧
      t' ∈ recvRepresentations interpretation r S g' ms' b ∧
      ¬ RecvCollision interpretation r S g' ms' t' ∧
      RecvExcuseFree interpretation r S who ok g' ms' acc (.recv (tag :: body)) τ₂ b t' := by
  have hnot_exc : ¬ WhisperExcused interpretation r S who ok g₁ ms₁ acc (.recv (tag :: body)) τ₂ b := fun hexc =>
    hncol ⟨acc, .recv (tag :: body), τ₂, g₁, ms₁, rfl, hex₁, ⟨pt, hpt⟩,
      hrb.elim (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2 ▸ hexc⟩) fun ⟨p, hp, h2, hkb⟩ => Or.inr ⟨p, hp, Or.inl ⟨hkb, h2 ▸ hexc⟩⟩⟩
  refine Classical.byContradiction fun hno => hnot_exc ⟨⟨t₁, ht₁⟩, fun g' ms' hex' hnrc => ?_⟩
  by_cases hac : AcceptCollision interpretation r S who ok g' ms' acc (.recv (tag :: body)) τ₂ b
  · exact Or.inr hac
  · exact Or.inl fun t' ht' => Classical.byContradiction fun hnc =>
      hno ⟨g', ms', t', ⟨hex', hnrc⟩, ht', fun hc => hnc (Or.inl hc), ⟨fun hrs => hnc (Or.inr hrs), hac⟩⟩

theorem cleanBy_snoc_decrypt {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ms₀ pre post : List Move} {m_dec : Move}
    {acc τ₂_dec : List MachineEvent} {wire b : HwBytes} {t : DY.Bytes}
    (hc₀ : CleanBy interpretation r S who ok g ms₀ acc)
    (hex : ExplainsMoves interpretation r S who ok g (ms₀ ++ (pre ++ m_dec :: post)) (acc ++ .recv wire :: τ₂_dec))
    (_hpre_vis : (runMoves pre (runTraceMoves r ms₀)).2 = []) (hpre_no_read : ∀ m ∈ pre, isReadMove m = false)
    (hpost_no_read : ∀ m ∈ post, isReadMove m = false)
    (hm_dec : rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m_dec = some t) (_hb : RecvMsgBody (.recv wire) b)
    (_hrep : t ∈ recvRepresentations interpretation r S g (ms₀ ++ pre) b)
    (hncol : ¬ RecvCollision interpretation r S g (ms₀ ++ pre) t) :
    CleanBy interpretation r S who ok g (ms₀ ++ (pre ++ m_dec :: post)) (acc ++ .recv wire :: τ₂_dec) :=
  ⟨hex, not_readCollision_snoc_decrypt hc₀.not_readCollision
    (matchedPrefix_length_eq hc₀.matched) hpre_no_read hpost_no_read hm_dec hncol⟩

/-- Existence of an accepting block `pre ++ m :: post` extending `(g₀, ms₀)` to explain
`acc ++ .recv wire :: τ₂` where `m` is the unique read move and its read term avoids `RecvCollision`. -/
@[expose] def CBadBridgeHyp (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool) (g₀ : Ghost) (ms₀ : List Move)
    (acc : List MachineEvent) (wire b : HwBytes) (τ₂ : List MachineEvent) : Prop :=
  ∃ (pre post : List Move) (m : Move) (t : DY.Bytes),
    ExplainsMoves interpretation r S who ok g₀ (ms₀ ++ (pre ++ m :: post)) (acc ++ .recv wire :: τ₂) ∧
    (runMoves pre (runTraceMoves r ms₀)).2 = [] ∧
    (∀ m' ∈ pre, isReadMove m' = false) ∧ (∀ m' ∈ post, isReadMove m' = false) ∧
    rcvMoveTerm (runTraceMoves r (ms₀ ++ pre)) m = some t ∧ RecvMsgBody (.recv wire) b ∧
    t ∈ recvRepresentations interpretation r S g₀ (ms₀ ++ pre) b ∧
    ¬ RecvCollision interpretation r S g₀ (ms₀ ++ pre) t

theorem cBadStep_whisper_before_c13 {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g₀ : Ghost} {ms₀ : List Move} {acc τ₂ : List MachineEvent}
    {tag : BitVec 8} {body b pt : HwBytes} {t₀ : DY.Bytes} (hc₀ : CleanBy interpretation r S who ok g₀ ms₀ acc)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r S g₀ ms₀ b)
    (hpt : (τ₂.filter fun e => eventKind e != .rng).head? = some (.accept pt))
    (hrb : (tag = wireWhisperTag ∧ b = body) ∨ (∃ p, parsePreKeyWire (tag :: body) = some p ∧ b = p.message ∧
        KnownBaseKey interpretation r S g₀ ms₀ p)) :
    (∃ g_clean ms_clean t_clean, CleanBy interpretation r S who ok g_clean ms_clean acc ∧
      t_clean ∈ recvRepresentations interpretation r S g_clean ms_clean b ∧
      ¬ RecvCollision interpretation r S g_clean ms_clean t_clean ∧
      RecvExcuseFree interpretation r S who ok g_clean ms_clean acc (.recv (tag :: body)) τ₂ b t_clean) ∨
    CollisionAt interpretation r S who ok (acc ++ .recv (tag :: body) :: τ₂) :=
  (Classical.em _).symm.imp_left (cBad_whisper_reselect_ef hc₀.explains ht₀ hpt hrb)

/-- Hypothesis that any `CleanBy` explanation `(g, ms)` with a non-colliding, `RecvExcuseFree`
representation of `b` admits a ghost `g₁` agreeing with `g` below `(runTraceMoves r ms).length`
that remains `CleanBy` on `acc` and satisfies `CBadBridgeHyp` on `mid ++ [.accept pt]`. -/
@[expose] def CBadG2Hyp (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (who : List Participant) (ok : Nat → Bool)
    (acc mid : List MachineEvent) (pt : HwBytes) (tag : BitVec 8) (body b : HwBytes) : Prop :=
  (∀ e ∈ mid, ∀ x, e ≠ .recv x) →
  ∀ g ms t', CleanBy interpretation r S who ok g ms acc → t' ∈ recvRepresentations interpretation r S g ms b →
    ¬ RecvCollision interpretation r S g ms t' →
    RecvExcuseFree interpretation r S who ok g ms acc (.recv (tag :: body)) (mid ++ [.accept pt]) b t' →
    ∃ g₁, (∀ ts < (runTraceMoves r ms).length, ∀ len, g₁.σ ts len = g.σ ts len) ∧
      CleanBy interpretation r S who ok g₁ ms acc ∧
      CBadBridgeHyp interpretation r S who ok g₁ ms acc (tag :: body) b (mid ++ [.accept pt])

/-- Either `acc ++ .recv (tag :: body) :: (mid ++ [.accept pt])` admits a `CleanBy` explanation or
`CollisionAt` holds on that trace. -/
theorem cBadStep_whisper_c13 {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {g₀ : Ghost} {ms₀ : List Move} {acc mid : List MachineEvent}
    {tag : BitVec 8} {body b pt : HwBytes} {t₀ : DY.Bytes} (hc₀ : CleanBy interpretation r S who ok g₀ ms₀ acc)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r S g₀ ms₀ b) (hmid_no_recv : ∀ e ∈ mid, ∀ x, e ≠ .recv x)
    (hpt : ((mid ++ [MachineEvent.accept pt]).filter fun e => eventKind e != .rng).head? = some (.accept pt))
    (hrb : (tag = wireWhisperTag ∧ b = body) ∨ (∃ p, parsePreKeyWire (tag :: body) = some p ∧ b = p.message ∧
        KnownBaseKey interpretation r S g₀ ms₀ p))
    (hG2 : CBadG2Hyp interpretation r S who ok acc mid pt tag body b) :
    (∃ g_clean ms_clean, CleanBy interpretation r S who ok g_clean ms_clean
        (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt]))) ∨
    CollisionAt interpretation r S who ok (acc ++ .recv (tag :: body) :: (mid ++ [.accept pt])) := by
  refine (cBadStep_whisper_before_c13 hc₀ ht₀ hpt hrb).imp_left fun ⟨g_c, ms_c, t_c, hc_c, ht_c, hnc_c, hns_c⟩ => ?_
  obtain ⟨g₁, _, hc₁, pre, post, m, t, hex, hpre_v, hpre_nd, hpost_nd, hm, hbody, hrep, hncol⟩ :=
    hG2 hmid_no_recv g_c ms_c t_c hc_c ht_c hnc_c hns_c
  exact ⟨g₁, _, cleanBy_snoc_decrypt hc₁ hex hpre_v hpre_nd hpost_nd hm hbody hrep hncol⟩

end Symbolic.Swarm.CREF
