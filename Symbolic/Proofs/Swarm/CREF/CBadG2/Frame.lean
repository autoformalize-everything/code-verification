/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure

/-!
# Ghost Frame Agreement, Stamp Bounds, and Memo-Collision Invariance

Defines `CBadSigmaFrame`, `CBadGammaAgree`, and the stamp bound bundle `CBadStamps`, proving that
ghosts agreeing on `addr` and on `σ` below `n` produce identical `gamma'` evaluations and preserve
`MemoCollisionOn` and `whisperTrials` on terms stamped below `n`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY.Bytes.PartialProof2 (combine)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg)
open Symbolic.Swarm.CREF.TR.FreshSigma (updateFreshAt StampsLt MemoRel StateStampsLt VisStampsLt
  TraceEntriesLt TRSignalMsgStampsLt traceEntriesLt_knows stampsLt_parseTrSignalMsg)

/-- Ghosts `g` and `g₁` agree on `σ` at all timestamps below `n` and share `addr`. -/
@[expose] def CBadSigmaFrame (g g₁ : Ghost) (n : Nat) : Prop :=
  (∀ ts < n, ∀ len, g₁.σ ts len = g.σ ts len) ∧ g₁.addr = g.addr

theorem cBadSigmaFrame_refl (g : Ghost) (n : Nat) : CBadSigmaFrame g g n :=
  ⟨fun _ _ _ => rfl, rfl⟩

theorem cBadSigmaFrame_updateFreshAt (g : Ghost) {n ts : Nat} (hn : n ≤ ts) (k : Nat)
    (m : HwBytes) : CBadSigmaFrame g { g with σ := updateFreshAt g.σ ts k m } n :=
  ⟨fun i hi _ => by simp [updateFreshAt, show i ≠ ts by omega], rfl⟩

/-- Ghosts `g` and `g₁` evaluate `gamma'` identically on every term satisfying `StampsLt ... n`. -/
@[expose] def CBadGammaAgree (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g g₁ : Ghost) (n : Nat) : Prop :=
  ∀ b, StampsLt interpretation S g n b →
    gamma' interpretation S g₁ b = gamma' interpretation S g b

open Symbolic.Swarm.CREF.TR.FreshSigma in
theorem cbadG2_allFuns_pp2 (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g g₁ : Ghost)
    (n : Nat) (hfr : CBadSigmaFrame g g₁ n) (rec1 rec2 : DY.Bytes → ConcretizedTerm) (id : Fin 12) :
    DY.Bytes.PartialProof2 (allFuns i S g id) (allFuns i S g₁ id) rec1 rec2 (MemoRel n) := by
  have ⟨hσ, haddr⟩ := hfr
  match id with
  | ⟨0, _⟩ =>
    dsimp only [allFuns, DY.Libsignal.Composed.SubF.internal]
    intro x _ h; dsimp only [concretizeRandom, MemoRel] at h ⊢
    split
    · rfl
    · next hsz =>
      simp only [hsz, ↓reduceIte] at h
      have hlt := h x.pack x.pack (g.σ x.timestamp x.size) x (List.mem_cons_self ..)
        (BytesView.view_pack x)
      rw [hσ x.timestamp hlt x.size]
  | ⟨1, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ _ _ _ => rfl
  | ⟨2, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gConcat0_pp2 n rec1 rec2
  | ⟨3, _⟩ =>
    dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gDhPk_pp2 i n rec1 rec2 | ⟨1, _⟩ => gDh_pp2 i n rec1 rec2
  | ⟨4, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gKdf0_pp2 i n rec1 rec2
  | ⟨5, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gSym0_pp2 i n rec1 rec2
  | ⟨6, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gTrunc0_pp2 n rec1 rec2
  | ⟨7, _⟩ => dsimp only [allFuns]; exact combine fun ⟨0, _⟩ => gVariant0_pp2 n rec1 rec2
  | ⟨8, _⟩ =>
    dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gKemPk_pp2 S n rec1 rec2 | ⟨1, _⟩ => gKemEncap_pp2 i n rec1 rec2
      | ⟨2, _⟩ => gKemSS_pp2 i S n rec1 rec2 | ⟨3, _⟩ => gKemRej_pp2 S n rec1 rec2
  | ⟨9, _⟩ =>
    dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gVk_pp2 S n rec1 rec2 | ⟨1, _⟩ => gSign_pp2 S n rec1 rec2
  | ⟨10, _⟩ =>
    dsimp only [allFuns]; exact combine fun
      | ⟨0, _⟩ => gSpqrInit_pp2 S n rec1 rec2 | ⟨1, _⟩ => gSpqrSendState_pp2 S n rec1 rec2
      | ⟨2, _⟩ => gSpqrSendKey_pp2 S n rec1 rec2 | ⟨3, _⟩ => gSpqrSendMsg_pp2 S n rec1 rec2
      | ⟨4, _⟩ => gSpqrRecvState_pp2 S n rec1 rec2 | ⟨5, _⟩ => gSpqrRecvKey_pp2 S n rec1 rec2
      | ⟨6, _⟩ => gSpqrChainKey_pp2 S n rec1 rec2
  | ⟨11, _⟩ =>
    dsimp only [allFuns]; apply combine; intro ⟨0, _⟩
    rcases g₁ with ⟨σ₁, addr₁⟩; dsimp only at haddr; subst haddr
    exact gTrWire0_pp2 g n 0 [] rec1 rec2

theorem cbadG2_gammaAgree_of_sigmaFrame (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) {g g₁ : Ghost} {n : Nat} (hfr : CBadSigmaFrame g g₁ n) :
    CBadGammaAgree interpretation S g g₁ n := fun b hb => by
  have hpf : DY.Bytes.Proof2 (concretizeAll interpretation S g)
      (concretizeAll interpretation S g₁) (MemoRel n) :=
    combine (cbadG2_allFuns_pp2 interpretation S g g₁ n hfr _ _)
  exact hpf.prove b hb

theorem cbadG2_gamma_eq {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g₁ : Ghost} {n : Nat} (hga : CBadGammaAgree interpretation S g g₁ n) {b : DY.Bytes}
    (hb : StampsLt interpretation S g n b) :
    gamma interpretation S g₁ b = gamma interpretation S g b :=
  congrArg ConcretizedTerm.bytes (hga b hb)

/-- Stamp bounds below `n` for all trace entries, visible entries, prefix terms, stored states,
salts, base keys, and `whisperTrials` terms at `(g, ms)`. -/
structure CBadStamps (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (n : Nat) : Prop where
  entries : TraceEntriesLt interpretation S g n (runTraceMoves r ms)
  vis : ∀ v ∈ runVis r ms, VisStampsLt interpretation S g n v
  pre : ∀ t ∈ prefixTerms r (runTraceMoves r ms) (runVis r ms), StampsLt interpretation S g n t
  bobBaseKeys : ∀ ek ∈ bobDoneBaseKeys (runTraceMoves r ms), StampsLt interpretation S g n ek
  states : ∀ st ∈ availableStates r (runTraceMoves r ms), StateStampsLt interpretation S g n st
  salts : ∀ s ∈ honestSalts r ms, StampsLt interpretation S g n s
  skippedLogged : ∀ i s pk ctr seed rIdx src, i < (runTraceMoves r ms).length →
    (runTraceMoves r ms).getEventAt DY.Libsignal.TripleRatchet.TREvent i =
      some (.SkippedKeyStored s pk ctr seed rIdx src) →
    StampsLt interpretation S g n seed ∧ StampsLt interpretation S g n pk
  own : ∀ st msg, TRSignalMsgStampsLt interpretation S g n msg →
    ∀ k ∈ ownKeys r (runTraceMoves r ms) st msg, StampsLt interpretation S g n k
  trials : ∀ msg, TRSignalMsgStampsLt interpretation S g n msg →
    ∀ ctx ∈ whisperTrials interpretation r S g (runTraceMoves r ms) msg,
      StampsLt interpretation S g n ctx.peerIk ∧ StampsLt interpretation S g n ctx.myIk ∧
      (∀ u ∈ ctx.extra, StampsLt interpretation S g n u) ∧
      (∀ k ∈ ctx.ownSalts, StampsLt interpretation S g n k) ∧
      (∀ seed, ctx.seed? = some seed → StampsLt interpretation S g n seed)
  recvTerms : ∀ t msg, StampsLt interpretation S g n t → parseTrSignalMsg t = some msg →
    ∀ u ∈ t :: (whisperTrials interpretation r S g (runTraceMoves r ms) msg).flatMap
      (trialTerms (honestSalts r ms) msg),
    StampsLt interpretation S g n u

theorem CBadStamps.knows {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {n : Nat}
    (h : CBadStamps interpretation r S g ms n) {b : DY.Bytes}
    (hb : b.AttackerKnows (runTraceMoves r ms)) : StampsLt interpretation S g n b :=
  traceEntriesLt_knows h.entries hb

/-- `MemoCollisionOn` is invariant across `CBadGammaAgree` when `prefixTerms` and `newTerms` are
stamped below `n`. -/
theorem cbadG2_memoCollisionOn_iff {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {n : Nat}
    (hga : CBadGammaAgree interpretation S g g₁ n) {known : DY.Bytes → Prop} {tr : ExecTrace}
    {vis : List VisEntry} {newTerms newPts : List DY.Bytes}
    (hpre : ∀ t ∈ prefixTerms r tr vis, StampsLt interpretation S g n t)
    (hnew : ∀ t ∈ newTerms, StampsLt interpretation S g n t) :
    MemoCollisionOn interpretation r S g₁ known tr vis newTerms newPts ↔
      MemoCollisionOn interpretation r S g known tr vis newTerms newPts := by
  have hm : ∀ L : List DY.Bytes, (∀ t ∈ L, StampsLt interpretation S g n t) →
      L.flatMap (fun t => (gamma' interpretation S g₁ t).memo) =
        L.flatMap (fun t => (gamma' interpretation S g t).memo) := by
    intro L hL; induction L with
    | nil => rfl
    | cons a L ih =>
      simp only [List.flatMap_cons, hga a (hL a List.mem_cons_self),
        ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
  unfold MemoCollisionOn; simp only [hm _ hnew, hm _ hpre]

theorem cbadG2_whisperTrials_eq_of_msg {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ms : List Move} {n : Nat} {msg : TRSignalMsg}
    (hga : CBadGammaAgree interpretation S g g₁ n) (hst : CBadStamps interpretation r S g ms n)
    (hmsg : TRSignalMsgStampsLt interpretation S g n msg) :
    whisperTrials interpretation r S g₁ (runTraceMoves r ms) msg =
      whisperTrials interpretation r S g (runTraceMoves r ms) msg :=
  Symbolic.Swarm.Stage1Trials.whisperTrials_congr_gamma (cbadG2_gamma_eq hga hmsg.2.2.1)
    (fun st hst_mem c hc => cbadG2_gamma_eq hga ((hst.states st hst_mem).2.2.2.2.2.2 c hc).1)
    (fun idx hlt s pk ctr seed rIdx src hget =>
      cbadG2_gamma_eq hga (hst.skippedLogged idx s pk ctr seed rIdx src hlt hget).2)

theorem cbadG2_whisperTrials_eq {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ms : List Move} {n : Nat} {t : DY.Bytes}
    {msg : TRSignalMsg} (hga : CBadGammaAgree interpretation S g g₁ n)
    (hst : CBadStamps interpretation r S g ms n) (ht : StampsLt interpretation S g n t)
    (hp : parseTrSignalMsg t = some msg) :
    whisperTrials interpretation r S g₁ (runTraceMoves r ms) msg =
      whisperTrials interpretation r S g (runTraceMoves r ms) msg :=
  cbadG2_whisperTrials_eq_of_msg hga hst (stampsLt_parseTrSignalMsg ht hp)

end Symbolic.Swarm.CREF
