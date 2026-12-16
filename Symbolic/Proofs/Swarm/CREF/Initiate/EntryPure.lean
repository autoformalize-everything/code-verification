/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecordsBridgePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Initiate.PostBridgePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvIni -- proof-setup: allow-public-import
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Refinement.LemmasPure -- shake: keep
public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SkippedKeyRunInvPure
import Symbolic.Proofs.Swarm.CREF.Initiate.EntryPureA
import Symbolic.Proofs.Swarm.CREF.ModelMono
public import Symbolic.Proofs.Swarm.CREF.ModelSplit -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RoleSnapshots
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaHead
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- shake: keep
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# `session_initiate` Accepted-Branch Step, `Clean` Stepping, and `CoinSplit` Slicing

Proves `CHist`/`PureCRelAt`/`Clean` stepping for `session_initiate`, normalizes accepted
`aliceStart` explanations to `shown = 35`, slices a 192-byte CLI `coins` buffer into the 34
hardware RNG draws `initiateDrawsOfCoins`, proves `ini_ok_pure_step`, and defines
`InitiatePureOutcome`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.IniPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open DY.Libsignal.PQXDH (BundleHandles)
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (x25519LowOrder)

theorem ini_callStarts_blk (b : HwBytes) (ds : List HwBytes) :
    callStarts (.recv b :: ds.map MachineEvent.rng) = [.recv b] :=
  callStarts_initiate_block b ds

/-! ## `ReadFaithful` and `aliceStart` visible-entry normalization -/

private theorem ini_aliceDraws_kind {done : Option Nat} :
    ∀ {L : List DY.Bytes} {v : VisEntry}, v ∈ aliceDraws done L → v.kind = .rng
  | [], _, hv => by simp [aliceDraws] at hv
  | [_], _, hv => by rcases List.mem_singleton.mp hv with rfl; rfl
  | _ :: _ :: _, _, hv => by
    simp only [aliceDraws, List.cons_append, List.mem_cons, List.mem_append, kyberCoinEntries] at hv
    rcases hv with rfl | hv | hv
    · rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; rfl

private theorem iniReadOKWith_aliceStart {R : HwBytes → Set DY.Bytes} {P : HwBytes → Set PreKeyRep}
    {tr : ExecTrace} {a b : Participant} {idStateIdx regIdxB : Nat}
    {bh : BundleHandles} {shown : Nat} {e : MachineEvent} {v : VisEntry}
    (hv : v ∈ (Move.aliceStart a b idStateIdx regIdxB bh shown).vis tr)
    (hk : v.kind = .recv) : ReadOKWith R P e v := by
  unfold Move.vis at hv
  rcases List.mem_append.mp hv with hv | hv
  · rcases List.mem_cons.mp (List.mem_of_mem_take hv) with rfl | hv'
    · trivial
    · rw [ini_aliceDraws_kind hv'] at hk; cases hk
  · rw [xpl_exposures_kind hv] at hk; cases hk

theorem ini_aliceVis_length_le_35 (tr tr' : ExecTrace) (bh : BundleHandles) :
    (aliceVis tr tr' bh).length ≤ 35 := by
  have h : ∀ (done : Option Nat) (L : List DY.Bytes), (aliceDraws done L).length ≤ 34
    | _, [] | _, [_] => by simp [aliceDraws]
    | _, _ :: _ :: _ => by
      simp only [aliceDraws, List.length_cons, List.length_append, kyberCoinEntries,
        List.length_map, List.length_range, List.length_take]; omega
  simp only [aliceVis, List.length_cons]
  have := h (eventIdx isAliceDone tr tr') ((newRandoms tr tr').map (·.1)); omega

theorem ini_aliceStart_next_eq_35 (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) (shown : Nat) (tr : ExecTrace) :
    (Move.aliceStart a b idStateIdx regIdxB bh shown).next tr =
      (Move.aliceStart a b idStateIdx regIdxB bh 35).next tr := rfl

theorem ini_aliceStart_vis_eq_35 (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) {shown : Nat} (hshown : 35 ≤ shown) (tr : ExecTrace) :
    (Move.aliceStart a b idStateIdx regIdxB bh shown).vis tr =
      (Move.aliceStart a b idStateIdx regIdxB bh 35).vis tr := by
  have h1 : exposures tr ((Move.aliceStart a b idStateIdx regIdxB bh shown).next tr) = [] :=
    exposures_nil_of_not_leakKind rfl (fun h => nomatch h)
  have h2 : exposures tr ((Move.aliceStart a b idStateIdx regIdxB bh 35).next tr) = [] :=
    exposures_nil_of_not_leakKind rfl (fun h => nomatch h)
  have hlen := ini_aliceVis_length_le_35 tr ((Move.aliceStart a b idStateIdx regIdxB bh 35).next tr) bh
  rw [xpl_vis_eq, xpl_vis_eq, h1, h2, List.append_nil, List.append_nil]
  dsimp only [xpl_ownVis]
  rw [ini_aliceStart_next_eq_35, List.take_of_length_le (Nat.le_trans hlen hshown),
    List.take_of_length_le hlen]

/-! ## `sanitizeMoves` lifts for `PathFaithful`, `MatchedPrefix`, and `ExplainsMoves` -/

theorem prekeyPath?_of_clearStuckWrap {tr : ExecTrace} {m : Move} {promote : Bool}
    (hp : (Sanitize.clearStuckWrap tr m).prekeyPath? = some promote) :
    m.prekeyPath? = some promote := by
  cases m <;> simp only [Sanitize.clearStuckWrap, Move.prekeyPath?] at hp ⊢
  all_goals try exact hp
  all_goals
    split at hp
    · obtain ⟨hw, _⟩ := Bool.and_eq_true_iff.mp ‹_›; rw [hw]; exact hp
    · cases hp

private theorem matchedPrefix_sanitizeMoves {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent}
    (hm : MatchedPrefix interpretation r S who g ms acc) :
    MatchedPrefix interpretation r S who g (Sanitize.sanitizeMoves (setupTrace r) ms) acc := by
  refine ⟨hm.1, Sanitize.modelRun_sanitizeMoves hm.2.1, Sanitize.roleFaithful_sanitizeMoves hm.2.2.1,
    fun i m' promote b p hi hpath hcall hparse => ?_,
    Sanitize.readFaithful_sanitizeMoves hm.2.2.2.2.1,
    by simpa only [Sanitize.runVis_sanitizeMoves] using hm.2.2.2.2.2⟩
  rw [Sanitize.getElem?_sanitizeMoves] at hi
  rcases hmi : ms[i]? with _ | m
  · simp [hmi] at hi
  · simp only [hmi, Option.map_some, Option.some.injEq] at hi; subst hi
    simp only [Sanitize.sanitizeMoves_take, Sanitize.runVis_sanitizeMoves,
      Sanitize.runTrace_sanitizeMoves] at hcall ⊢
    exact hm.2.2.2.1 i m promote b p hmi (prekeyPath?_of_clearStuckWrap hpath) hcall hparse

private theorem callCount_take_lt_snoc_none {r : ProtocolSetup} {ms : List Move} {m_none : Move}
    {n : Nat}
    (hlt : ∀ i m promote, ms[i]? = some m → m.prekeyPath? = some promote →
      callCount (runVis r (ms.take i)) < n)
    (hm_none : m_none.prekeyPath? = none) :
    ∀ i m promote, (ms ++ [m_none])[i]? = some m → m.prekeyPath? = some promote →
      callCount (runVis r ((ms ++ [m_none]).take i)) < n := by
  intro i m promote hi hpath
  rcases Nat.lt_or_ge i ms.length with hlt_i | hge
  · rw [List.getElem?_append_left hlt_i] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt_i)]
    exact hlt i m promote hi hpath
  · rw [List.getElem?_append_right hge] at hi
    rcases heq : i - ms.length with _ | _ <;> rw [heq] at hi <;> simp at hi
    subst hi; rw [hm_none] at hpath; cases hpath

/-! ## Rejected and accepted `session_initiate` explanations -/

/-- Extends `ExplainsMoves` across a failed `session_initiate` call (`ok (callStarts acc).length = false`). -/
theorem ini_explains_reject (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool) (g : Ghost)
    (ms : List Move) (acc : List MachineEvent) (b : HwBytes) (ds : List HwBytes)
    (hex : ExplainsMoves interpretation r S who ok g ms acc)
    (hok : ok (callStarts acc).length = false) :
    ExplainsMoves interpretation r S who ok g
      (Sanitize.sanitizeMoves (setupTrace r) ms ++ [.reject (ds.map List.length)])
      (acc ++ (.recv b :: ds.map MachineEvent.rng)) := by
  have hm' := matchedPrefix_sanitizeMoves hex.1
  refine ⟨matchedPrefix_append_reject hm'
      (fun _ _ _ hi hp => Sanitize.callCount_take_lt_of_sanitizeMoves_prekeyPath? hex.1 hi hp) b ds,
    outcomeFaithful_snoc_reject (ds.map List.length) (Sanitize.outcomeFaithful_sanitizeMoves hex.2) ?_⟩
  rwa [callCount_eq_callStarts_length hm'.2.2.2.2.2]

private theorem ini_aliceStart_ext_of_lt (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (hwf : ProtocolSetupWF r) (who : List Participant) (g : Ghost)
    (ms ms_opk : List Move) (acc : List MachineEvent) (bundle : HwBytes) (ds : List HwBytes)
    (oi : Option Nat) (opk : Option DY.Bytes) (hok : IniOkBin bundle ds)
    (hm : MatchedPrefix interpretation r (compSemOf interpretation r) who g (ms ++ ms_opk) acc)
    (hwho : who[(callStarts acc).length]? = some r.alice)
    (hlt_pre : PrekeyPathsInBounds r (ms ++ ms_opk) acc)
    (hopk : NetOpt (runTraceMoves r (ms ++ ms_opk)) oi opk)
    (hlow : (opk.all fun o => !x25519LowOrder o) = true)
    (hBM : ∀ g' : Ghost, g'.addr = g.addr →
      (∀ i j, i < (runTraceMoves r (ms ++ ms_opk)).length → g'.σ i j = g.σ i j) →
      PreKeyBundleLayoutMatches interpretation (compSemOf interpretation r) g' bundle
        (received (runTraceMoves r (ms ++ ms_opk)) ([14, 15, 20, 21] ++ oi.toList))) :
    ∃ g' : Ghost, g'.addr = g.addr ∧
      (∀ i j, i < (runTraceMoves r (ms ++ ms_opk)).length → g'.σ i j = g.σ i j) ∧
      MatchedPrefix interpretation r (compSemOf interpretation r) who g'
        (ms ++ ms_opk ++ [.aliceStart r.alice r.bob 4 6
          { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi } 35])
        (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) := by
  let ms₁ := ms ++ ms_opk; let ts := (runTraceMoves r ms₁).length
  let g₁ : Ghost := { g with σ := TR.FreshSigma.updateFreshAt g.σ ts 32 (ds.getD 0 []) }
  let g₂ : Ghost := { g₁ with σ := TR.FreshSigma.updateFreshAt g₁.σ (ts + 1) 32 (entropyBytes ds) }
  let g' : Ghost := { g₂ with σ := TR.FreshSigma.updateFreshAt g₂.σ (ts + 2) 32 (ds.getD 33 []) }
  have hm₁ : MatchedPrefix interpretation r (compSemOf interpretation r) who g₁ ms₁ acc :=
    TR.FreshSigma.matchedPrefix_updateFreshAt hm (Nat.le_refl ts) 32 (ds.getD 0 [])
  have hm₂ : MatchedPrefix interpretation r (compSemOf interpretation r) who g₂ ms₁ acc :=
    TR.FreshSigma.matchedPrefix_updateFreshAt hm₁ (Nat.le_succ ts) 32 (entropyBytes ds)
  have hm' : MatchedPrefix interpretation r (compSemOf interpretation r) who g' ms₁ acc :=
    TR.FreshSigma.matchedPrefix_updateFreshAt hm₂ (Nat.le_add_right ts 2) 32 (ds.getD 33 [])
  have hσ_lt : ∀ i j, i < ts → g'.σ i j = g.σ i j := fun i j hi => by
    simp [g', g₂, g₁, TR.FreshSigma.updateFreshAt, show i ≠ ts + 2 by omega,
      show i ≠ ts + 1 by omega, show i ≠ ts by omega]
  have hrf' : ReadFaithful interpretation r (compSemOf interpretation r) g' (ms₁ ++ [.aliceStart r.alice r.bob 4 6
        { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi } 35])
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) :=
    readFaithful_append hm'.2.2.2.2.2.length_eq hm'.2.2.2.2.1 fun ⟨_, _⟩ hev hk =>
      iniReadOKWith_aliceStart (by simpa [runMoves] using (List.of_mem_zip hev).2) hk
  have hmOK : MoveOK r (runTraceMoves r ms₁) (.aliceStart r.alice r.bob 4 6
      { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi } 35) :=
    ⟨rfl, aliceStart_reachable (b5_modelRun_reachable hm'.2.1) _ _ _ _ _ _,
      (moveOK_aliceStart_35_on_runTrace hwf.1 hopk hlow).2.1, rfl, rfl,
      by simp [Move.MatchesSetupPeer], fun _ _ _ h => nomatch h⟩
  refine ⟨g', rfl, hσ_lt, hm'.1, modelRun_snoc r ms₁ _ hm'.2.1 hmOK,
    roleFaithful_snoc_party hm'.2.2.1 rfl (by rwa [callCount_eq_callStarts_length hm'.2.2.2.2.2]),
    pathFaithful_snoc_initiate_of_prekeyPath_none bundle ds rfl hlt_pre hm'.2.2.2.1, hrf', ?_⟩
  rw [runVis_snoc, vis_aliceStart_35_on_runTrace hwf.1 hopk hlow]
  exact List.rel_append hm'.2.2.2.2.2 (.cons ⟨rfl, hBM g' rfl hσ_lt⟩
    (ini_forall₂_initiate_rng_34 interpretation r (compSemOf interpretation r) g' ts ds hok.lens
      (by simp [g', g₂, g₁, TR.FreshSigma.updateFreshAt])
      (by simp [g', g₂, TR.FreshSigma.updateFreshAt])
      (by simp [g', TR.FreshSigma.updateFreshAt])))

/-- Extends `MatchedPrefix` across an accepted `session_initiate` call by appending an optional OPK
`attackerSend` and `aliceStart r.alice r.bob 4 6 bh 35`. -/
theorem ini_matchedPrefix_initOk (interpretation : ExternInterpretation)
    (hext : PureExternContracts interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (who : List Participant) (g : Ghost) (ms : List Move) (acc : List MachineEvent)
    (bundle : HwBytes) (ds : List HwBytes)
    (hm : MatchedPrefix interpretation r (compSemOf interpretation r) who g ms acc)
    (hwho : who[(callStarts acc).length]? = some r.alice)
    (hhon : HonestBundle interpretation r bundle) (hok : IniOkBin bundle ds) :
    let ms₀ := Sanitize.sanitizeMoves (setupTrace r) ms
    ∃ (ms_opk : List Move) (bh : BundleHandles) (g' : Ghost),
      (ms_opk = [] ∨ ∃ t, ms_opk = [.attackerSend t] ∧ t.AttackerKnows (runTraceMoves r ms₀)) ∧
      g'.addr = g.addr ∧ (∀ i j, i < (runTraceMoves r ms).length → g'.σ i j = g.σ i j) ∧
      MatchedPrefix interpretation r (compSemOf interpretation r) who g'
        (ms₀ ++ ms_opk ++ [.aliceStart r.alice r.bob 4 6 bh 35])
        (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) := by
  intro ms₀
  have hlt₀ : PrekeyPathsInBounds r ms₀ acc :=
    fun _ _ _ hi hp => Sanitize.callCount_take_lt_of_sanitizeMoves_prekeyPath? hm hi hp
  obtain ⟨ms_opk, oi, opk, hms, hm₁, hopk, hlow, hBM⟩ :=
    ini_opkChoice interpretation hext r hwf who g ms₀ acc bundle ds
      (matchedPrefix_sanitizeMoves hm) hhon hok
  have hlt₁ : PrekeyPathsInBounds r (ms₀ ++ ms_opk) acc := by
    rcases hms with rfl | ⟨_, rfl, _⟩
    · simpa using hlt₀
    · exact callCount_take_lt_snoc_none hlt₀ rfl
  obtain ⟨g', haddr, hσ, hm''⟩ :=
    ini_aliceStart_ext_of_lt interpretation r hwf who g ms₀ ms_opk acc bundle ds oi opk hok
      hm₁ hwho hlt₁ hopk hlow hBM
  refine ⟨ms_opk, _, g', hms, haddr, fun i j hi => ?_, hm''⟩
  rw [← Sanitize.runTrace_sanitizeMoves r ms] at hi
  exact hσ i j (Nat.lt_of_lt_of_le hi (DY.Trace.length_le _ _ (runTrace_le_append r ms₀ ms_opk)))

/-- Extends `ExplainsMoves` across an accepted `session_initiate` call (`ok (callStarts acc).length = true`). -/
theorem ini_explains_initOk (interpretation : ExternInterpretation)
    (hext : PureExternContracts interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (who : List Participant) (ok : Nat → Bool) (g : Ghost) (ms : List Move)
    (acc : List MachineEvent) (bundle : HwBytes) (ds : List HwBytes)
    (hex : ExplainsMoves interpretation r (compSemOf interpretation r) who ok g ms acc)
    (hwho : who[(callStarts acc).length]? = some r.alice)
    (hok_call : ok (callStarts acc).length = true)
    (hhon : HonestBundle interpretation r bundle) (hok : IniOkBin bundle ds) :
    let ms₀ := Sanitize.sanitizeMoves (setupTrace r) ms
    ∃ (ms_opk : List Move) (bh : BundleHandles) (g' : Ghost),
      (ms_opk = [] ∨ ∃ t, ms_opk = [.attackerSend t] ∧ t.AttackerKnows (runTraceMoves r ms₀)) ∧
      g'.addr = g.addr ∧ (∀ i j, i < (runTraceMoves r ms).length → g'.σ i j = g.σ i j) ∧
      ExplainsMoves interpretation r (compSemOf interpretation r) who ok g'
        (ms₀ ++ ms_opk ++ [.aliceStart r.alice r.bob 4 6 bh 35])
        (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) := by
  intro ms₀
  have hex₀ : ExplainsMoves interpretation r (compSemOf interpretation r) who ok g ms₀ acc :=
    ⟨matchedPrefix_sanitizeMoves hex.1, Sanitize.outcomeFaithful_sanitizeMoves hex.2⟩
  obtain ⟨ms_opk, bh, g', hms, haddr, hσ, hm''⟩ :=
    ini_matchedPrefix_initOk interpretation hext r hwf who g ms acc bundle ds hex.1 hwho hhon hok
  have hout₁ : OutcomeFaithful r ok (ms₀ ++ ms_opk) := by
    rcases hms with rfl | ⟨_, rfl, hk⟩
    · simpa using hex₀.2
    · exact (explains_attackerSend hex₀ hk).2
  have hvis₁ : runVis r (ms₀ ++ ms_opk) = runVis r ms₀ := by
    rcases hms with rfl | ⟨_, rfl, _⟩
    · simp
    · rw [runVis_snoc, vis_attackerSend_nil, List.append_nil]
  have hok_call' : ok (callCount (runVis r ms₀)) = true := by
    rwa [callCount_eq_callStarts_length hex₀.1.2.2.2.2.2]
  refine ⟨ms_opk, bh, g', hms, haddr, hσ, hm'', outcomeFaithful_append hout₁ fun j _ hj => ?_⟩
  rcases j with _ | j
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
    simp only [List.take_zero, List.append_nil, hvis₁]
    exact ⟨(fun _ h => nomatch h), fun _ => hok_call'⟩
  · simp at hj

/-! ## `XplBlock` faithfulness for `session_initiate` -/

private theorem ini_invisible_visActors : ∀ (δ : List Move) (tr : ExecTrace),
      MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = [] ∧ visActorsFrom δ tr = []
  | [], _, _ => ⟨rfl, rfl⟩
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
    obtain ⟨h1, h2⟩ := ini_invisible_visActors δ (m.next tr) hδ
    exact ⟨by simp only [runMoves, hv, h1, List.nil_append],
      by simp only [visActorsFrom, hv, h2, List.length_nil, List.replicate_zero, List.nil_append]⟩

theorem ini_deltaFaithful_of_matchedPrefix {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ δ : List Move} {acc : List MachineEvent} {bundle : HwBytes} {ds : List HwBytes}
    (hB : XplBlock interpretation r S who g ms₀ δ acc (.recv bundle :: ds.map MachineEvent.rng))
    (hmp : MatchedPrefix interpretation r S who g (ms₀ ++ δ)
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)))
    (hwho : who[(callStarts acc).length]? = some r.alice) :
    DeltaFaithful r.alice (runTraceMoves r ms₀) δ := by
  have hhead : ∀ e ∈ (MachineEvent.recv bundle :: ds.map MachineEvent.rng).head?,
      eventKind e = .recv ∨ eventKind e = .pt := fun e he => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he; subst he; exact Or.inl rfl
  have htail : ∀ e ∈ (MachineEvent.recv bundle :: ds.map MachineEvent.rng).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := fun e he => by
    simp only [List.tail_cons, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; simp [eventKind]
  obtain ⟨pre, m, post, rfl, hpre, ⟨_, _, hm⟩, hpost⟩ := xpl_oneMove hB hhead (List.cons_ne_nil _ _) htail
  obtain ⟨hpreV, hpreA⟩ := ini_invisible_visActors pre (runTraceMoves r ms₀) hpre
  obtain ⟨_, hpostA⟩ := ini_invisible_visActors post _ hpost
  obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hm (e := .recv bundle) rfl
  have hrk := xpl_recvHeadKind m _ hv hvk
  have hact_eq : moveActor m = m.party? := by cases m <;> first | rfl | exact False.elim hrk
  have hagree : ActorAgrees (moveActor m) (some r.alice) := by
    rw [hact_eq]
    rcases hp : m.party? with _ | q
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ?_)
      have hmid : (ms₀ ++ (pre ++ m :: post))[ms₀.length + pre.length]? = some m := by
        rw [← List.append_assoc, ← List.length_append, List.getElem?_append_right (Nat.le_refl _)]; simp
      have htk : (ms₀ ++ (pre ++ m :: post)).take (ms₀.length + pre.length) = ms₀ ++ pre := by
        rw [← List.append_assoc, ← List.length_append, List.take_left]
      have hrf' := hmp.2.2.1 (ms₀.length + pre.length) m q hmid hp
      rw [htk, runVis_append, hpreV, List.append_nil,
        callCount_eq_callStarts_length hB.pre.2.2.2.2.2, hwho] at hrf'
      exact hrf'.symm
  intro a ha
  rw [visActorsFrom_append, hpreA, List.nil_append] at ha
  simp only [visActorsFrom, hpostA, List.append_nil] at ha
  exact List.eq_of_mem_replicate ha ▸ hagree

theorem ini_deltaFaithful_of_explains {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms₀ δ : List Move} {acc : List MachineEvent} {bundle : HwBytes} {ds : List HwBytes}
    (hB : XplBlock interpretation r S who g ms₀ δ acc (.recv bundle :: ds.map MachineEvent.rng))
    (hex : ExplainsMoves interpretation r S who ok g (ms₀ ++ δ)
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)))
    (hwho : who[(callStarts acc).length]? = some r.alice) :
    DeltaFaithful r.alice (runTraceMoves r ms₀) δ :=
  ini_deltaFaithful_of_matchedPrefix hB hex.1 hwho

end Symbolic.Swarm.CREF.CliPure.IniPure

namespace Symbolic.Swarm.CREF.CliPure.IniPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.PQXDH (BobKeyHandles PQXDHEvent PQXDHState)
open DY.TraceEntryHas (proj)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE PQEvE TREvE CEvE Preserves
  bind_bobHandshake_at run_bind_snd)
open Symbolic.Proofs.DyWP.CompStepWP (preserves_sendMessage preserves_logEvent_pq
  preserves_logEvent_tr preserves_logEvent_c preserves_storeLocalState_tr
  preserves_logSkippedKeys preserves_logMessageKeyAndStore preserves_aliceStart
  preserves_bobStart preserves_messageDecryptSkipped)

cref_open
open Symbolic.Swarm.COMPOSED
open DY.Libsignal.TripleRatchet (TRState TREvent)
open Symbolic.Swarm.CREF.TR (StE EvE)
open Symbolic.Swarm.CREF.TR.RecvDec (at?_append_of_lt at?_eq_none_of_le at?_append_non_entry)

private abbrev PQStEntry :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)
private abbrev PQEvEntryP := DY.ProtocolEvent.ExecEntryT PQXDHEvent

/-! ## Randomness bound `AtMost1Rand` for `bobStart`, `decrypt`, and `decryptSkipped` -/

private def AtMost1Rand (tr t : ExecTrace) : Prop :=
  ∀ i : Nat, tr.length + 1 ≤ i → (t.at? i : Option Random.ExecEntryT) = none

private theorem atMost1Rand_refl (tr : ExecTrace) : AtMost1Rand tr tr :=
  fun _ hi => at?_eq_none_of_le tr (by omega)

private theorem atMost1Rand_append_nonRand {tr t : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    (e : E) (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option Random.ExecEntryT) = none)
    (h : AtMost1Rand tr t) : AtMost1Rand tr (t.append e) :=
  fun i hi => (at?_append_non_entry t e hnone i).trans (h i hi)

private theorem atMost1Rand_bind_preserves {α β : Type} {tr : ExecTrace}
    {x : Traceful α} {f : α → Traceful β}
    (hx : AtMost1Rand tr (x.run tr).2.val) (hf : ∀ a, Preserves (AtMost1Rand tr) (f a)) :
    AtMost1Rand tr ((x >>= f).run tr).2.val := by
  rw [run_bind_snd]
  rcases (x.run tr).1 with _ | a
  · exact hx
  · exact hf a _ hx

private theorem atMost1Rand_ensureReceiverChain (st : TRState) (pk : DY.Bytes) (tr : ExecTrace) :
    AtMost1Rand tr ((TripleRatchet.ensureReceiverChain st pk).run tr).2.val := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
  split
  · rw [Traceful.run_pure]; exact atMost1Rand_refl tr
  · refine atMost1Rand_bind_preserves ?_ (fun ⟨_, _⟩ => Preserves.pure _)
    sym_zeta_simp [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    refine XplSteps.xbind_fix (AtMost1Rand tr) (XplSteps.xfix_guard _ tr) (atMost1Rand_refl tr) fun _ => ?_
    refine atMost1Rand_bind_preserves ?_ (fun _ => Preserves.pure _)
    rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]
    dsimp only; rw [Traceful.run_pure]
    exact fun _ hi => at?_eq_none_of_le (tr.append (RndE 32))
      (by rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; exact hi)
  · rw [Traceful.run_failure]; exact atMost1Rand_refl tr

private theorem xfix_receiveSignalMsg (i : Nat) : XplSteps.XFix (TripleRatchet.receiveSignalMsg i) := by
  unfold TripleRatchet.receiveSignalMsg
  refine XplSteps.xfix_bind (XplSteps.xfix_receiveMessage i) fun raw => ?_
  cases TripleRatchet.parseTrSignalMsg raw with
  | none => exact fun _ => by rw [Traceful.run_failure]
  | some msg => exact XplSteps.xfix_bind (XplSteps.xfix_guard _) fun _ _ => by rw [Traceful.run_pure]

private theorem atMost1Rand_bobStart (b a : Participant) (kh : BobKeyHandles)
    (regA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pq : Nat) (sp : UInt32) (shown : Nat)
    (tr : ExecTrace) :
    AtMost1Rand tr ((Move.bobStart b a kh regA mh pq sp shown).next tr) := by
  let Inv := AtMost1Rand tr
  have hnet : ∀ t m, Inv t → Inv (t.append (NetE m)) := fun _ _ => atMost1Rand_append_nonRand _ rfl
  have hpq : ∀ t ev, Inv t → Inv (t.append (PQEvE ev)) := fun _ _ => atMost1Rand_append_nonRand _ rfl
  have htr : ∀ t ev, Inv t → Inv (t.append (TREvE ev)) := fun _ _ => atMost1Rand_append_nonRand _ rfl
  have hc : ∀ t ev, Inv t → Inv (t.append (CEvE ev)) := fun _ _ => atMost1Rand_append_nonRand _ rfl
  have hst : ∀ t p s, Inv t → Inv (t.append (TRStE p s)) := fun _ _ _ => atMost1Rand_append_nonRand _ rfl
  rw [Move.next, Move.act, XplSteps.xrun_bind_unit]
  sym_zeta_simp [DY.Libsignal.Composed.bobStart_eq_inline]
  refine bind_bobHandshake_at b a kh regA mh.ek mh.ct tr (atMost1Rand_refl tr) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  refine XplSteps.xbind_fix Inv (xfix_receiveSignalMsg mh.msg tr) (atMost1Rand_refl tr) fun _ => ?_
  refine atMost1Rand_bind_preserves (atMost1Rand_ensureReceiverChain _ _ tr) fun ⟨_, _, _⟩ => ?_
  dsimp only
  split
  · split
    · refine Preserves.bind (preserves_sendMessage hnet _) fun _ =>
        Preserves.bind (Preserves.receiveMessage pq) fun _ =>
        Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
      split <;>
      · try refine Preserves.bind (Preserves.guardTrace _) fun _ =>
          Preserves.bind (preserves_logEvent_pq (hpq · _)) fun _ => ?_
        refine Preserves.bind Preserves.traceLength fun _ =>
          Preserves.bind (preserves_logEvent_pq (hpq · _)) fun _ => ?_
        split <;>
        · try refine Preserves.bind (preserves_logEvent_tr (htr · _)) fun _ =>
            Preserves.bind (preserves_logEvent_tr (htr · _)) fun _ => ?_
          exact Preserves.bind (preserves_logEvent_c (hc · _)) fun _ =>
            Preserves.bind Preserves.traceLength fun _ =>
            Preserves.bind (preserves_logSkippedKeys htr _ _ _ _ _ _ _) fun _ =>
            Preserves.bind (preserves_logEvent_tr (htr · _)) fun _ =>
            preserves_logMessageKeyAndStore htr hst b _ .receiver _ _ _ _ _ _
    · exact Preserves.failure
  · exact Preserves.failure

private theorem atMost1Rand_decrypt (me : Participant) (si mi pq : Nat) (sp : UInt32)
    (w : Bool) (tr : ExecTrace) : AtMost1Rand tr ((Move.decrypt me si mi pq sp w).next tr) := by
  let Inv := AtMost1Rand tr
  have hnet : ∀ t m, Inv t → Inv (t.append (NetE m)) := fun _ _ => atMost1Rand_append_nonRand _ rfl
  have htr : ∀ t ev, Inv t → Inv (t.append (TREvE ev)) := fun _ _ => atMost1Rand_append_nonRand _ rfl
  have hst : ∀ t p s, Inv t → Inv (t.append (TRStE p s)) := fun _ _ _ => atMost1Rand_append_nonRand _ rfl
  rw [Move.next, Move.act, XplSteps.xrun_bind_unit]
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine XplSteps.xbind_fix Inv (XplSteps.xfix_getLocalState me si tr) (atMost1Rand_refl tr) fun _ =>
    XplSteps.xbind_fix Inv (xfix_receiveSignalMsg mi tr) (atMost1Rand_refl tr) fun _ =>
    atMost1Rand_bind_preserves (atMost1Rand_ensureReceiverChain _ _ tr) fun ⟨_, _, _⟩ => ?_
  dsimp only
  split
  · split
    · refine Preserves.bind (preserves_sendMessage hnet _) fun _ =>
        Preserves.bind (Preserves.receiveMessage pq) fun _ =>
        Preserves.bind (Preserves.verifyMacAndDecrypt _ _ _ _) fun _ => ?_
      split <;>
      · try refine Preserves.bind (preserves_logEvent_tr (htr · _)) fun _ =>
          Preserves.bind (preserves_logEvent_tr (htr · _)) fun _ => ?_
        exact Preserves.bind (preserves_logSkippedKeys htr _ _ _ _ _ _ _) fun _ =>
          Preserves.bind (preserves_logEvent_tr (htr · _)) fun _ =>
          preserves_logMessageKeyAndStore htr hst me _ .receiver _ _ _ _ _ _
    · exact Preserves.failure
  · exact Preserves.failure

private theorem atMost1Rand_decryptSkipped (me : Participant) (si mi k pq : Nat) (sp : UInt32)
    (w : Bool) (tr : ExecTrace) :
    AtMost1Rand tr ((Move.decryptSkipped me si mi k pq sp w).next tr) := by
  rw [Move.next, Move.act, XplSteps.xrun_bind_unit]
  exact preserves_messageDecryptSkipped
    (fun _ _ => atMost1Rand_append_nonRand _ rfl) (fun _ _ => atMost1Rand_append_nonRand _ rfl)
    (fun _ _ _ => atMost1Rand_append_nonRand _ rfl) me si mi k pq sp tr (atMost1Rand_refl tr)

private theorem newRandoms_length_le_one {tr t : ExecTrace} (hm : AtMost1Rand tr t) :
    (newRandoms tr t).length ≤ 1 := by
  unfold newRandoms newIndices
  rcases hdiff : t.length - tr.length with _ | k
  · simp
  · rw [List.range'_succ, List.filterMap_cons]
    have hnil : List.filterMap
        (fun i => (t.at? i : Option DY.Random.ExecEntryT).map fun e => (randTerm i e.length, e.length))
        (List.range' (tr.length + 1) k) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro idx hidx
      rw [hm idx (by rw [List.mem_range'] at hidx; obtain ⟨j, _, rfl⟩ := hidx; omega)]; rfl
    rw [hnil]; cases (t.at? tr.length : Option DY.Random.ExecEntryT) <;> simp

theorem vis_length_le_three_of_bob_or_dec (tr : ExecTrace) (m : Move)
    (h : (∃ b a kh r mh pq sp sh, m = .bobStart b a kh r mh pq sp sh) ∨
         (∃ me si mi pq sp w, m = .decrypt me si mi pq sp w) ∨
         (∃ me si mi k pq sp w, m = .decryptSkipped me si mi k pq sp w)) :
    (m.vis tr).length ≤ 3 := by
  have hexp : exposures tr (m.next tr) = [] := by
    rcases h with ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl⟩ <;> exact exposures_nil_of_not_leakKind rfl (fun hc => nomatch hc)
  rw [xpl_vis_eq, hexp, List.append_nil]
  rcases h with ⟨b, a, kh, r, mh, pq, sp, sh, rfl⟩ | ⟨me, si, mi, pq, sp, w, rfl⟩ |
    ⟨me, si, mi, k, pq, sp, w, rfl⟩
  · have h1 := newRandoms_length_le_one (atMost1Rand_bobStart b a kh r mh pq sp sh tr)
    dsimp only [xpl_ownVis, bobVis]
    cases receivedPlaintext tr ((Move.bobStart b a kh r mh pq sp sh).next tr) <;> simp <;> omega
  · have h1 := newRandoms_length_le_one (atMost1Rand_decrypt me si mi pq sp w tr)
    dsimp only [xpl_ownVis, decVis]
    cases tr.getMessageSentAt mi <;>
      cases receivedPlaintext tr ((Move.decrypt me si mi pq sp w).next tr) <;> simp <;> omega
  · have h1 := newRandoms_length_le_one (atMost1Rand_decryptSkipped me si mi k pq sp w tr)
    dsimp only [xpl_ownVis, decVis]
    cases tr.getMessageSentAt mi <;>
      cases receivedPlaintext tr ((Move.decryptSkipped me si mi k pq sp w).next tr) <;> simp <;> omega

/-! ## `IniFrame` and `SetupIni` handle pinning -/

private def isIdEv : PQXDHEvent → Bool
  | .IdentityRegistered .. => true
  | _ => false

private def IniFrame (t t' : ExecTrace) : Prop :=
  (∀ i : Nat, (t'.at? i : Option PQStEntry) = (t.at? i : Option PQStEntry)) ∧
  (∀ (i : Nat) (p : Participant) (pk vk : DY.Bytes) (hh : Bool),
    (t'.at? i : Option PQEvEntryP) = some (EvE (.IdentityRegistered p pk vk hh)) →
    (t.at? i : Option PQEvEntryP) = some (EvE (.IdentityRegistered p pk vk hh)))

private theorem IniFrame.refl (t : ExecTrace) : IniFrame t t := ⟨fun _ => rfl, fun _ _ _ _ _ h => h⟩

private theorem IniFrame.trans {t₁ t₂ t₃ : ExecTrace} (h₁ : IniFrame t₁ t₂)
    (h₂ : IniFrame t₂ t₃) : IniFrame t₁ t₃ :=
  ⟨fun i => (h₂.1 i).trans (h₁.1 i), fun i p pk vk hh h => h₁.2 i p pk vk hh (h₂.2 i p pk vk hh h)⟩

private theorem IniFrame.append_non_pq {E : Type} [ExecTraceTypes.Has E] {t₀ tr : ExecTrace}
    (e : E)
    (h1 : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntry) = none)
    (h2 : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntryP) = none)
    (h : IniFrame t₀ tr) : IniFrame t₀ (tr.append e) :=
  h.trans ⟨fun i => at?_append_non_entry tr e h1 i,
    fun i _ _ _ _ h' => by rwa [at?_append_non_entry tr e h2 i] at h'⟩

private theorem at?_append_cases {E E' : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has E']
    {tr : ExecTrace} {e : E'} {i : Nat} {x : E} (h : ((tr.append e).at? i : Option E) = some x) :
    (tr.at? i : Option E) = some x ∨
      (i = tr.length ∧ (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some x) := by
  by_cases hlt : i < tr.length
  · exact Or.inl (by rwa [at?_append_of_lt tr e hlt] at h)
  · by_cases heq : i = tr.length
    · exact Or.inr ⟨heq, by rwa [TR.at?_append_eq_of_proj tr e heq _ rfl] at h⟩
    · rw [at?_eq_none_of_le (tr.append e)
        (by rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at h; cases h

private theorem IniFrame.append_pq {t₀ tr : ExecTrace} (ev : PQXDHEvent)
    (hne : isIdEv ev = false) (h : IniFrame t₀ tr) : IniFrame t₀ (tr.append (PQEvE ev)) :=
  h.trans ⟨fun i => at?_append_non_entry tr (PQEvE ev) rfl i, fun _ _ _ _ _ hr =>
    (at?_append_cases hr).elim id fun ⟨_, hp⟩ => by
      rw [CompTrace.proj_inj_eq] at hp; injection hp with hp; injection hp with hp; subst hp; cases hne⟩

private theorem iniP_move_frame (tr : ExecTrace) (m : Move) (hm : m.isSetup = false) :
    IniFrame tr (m.next tr) :=
  Symbolic.Proofs.Swarm.Compress.CompPres.preserves_move_inertTR (P := IniFrame tr) m
    (fun _ => IniFrame.append_non_pq _ rfl rfl) (fun _ => IniFrame.append_non_pq _ rfl rfl)
    (fun _ => IniFrame.append_non_pq _ rfl rfl) (fun _ _ => IniFrame.append_non_pq _ rfl rfl)
    (fun ev hev => IniFrame.append_pq ev (by cases ev <;> first | rfl | exact hev.elim))
    (fun _ _ _ heq => by rw [heq] at hm; cases hm)
    (fun a b idS regB bh _ _ => preserves_aliceStart
      (fun _ _ => IniFrame.append_non_pq _ rfl rfl) (fun _ _ => IniFrame.append_non_pq _ rfl rfl)
      (fun _ _ _ _ _ _ _ _ _ _ _ => IniFrame.append_pq _ rfl)
      (fun _ _ => IniFrame.append_non_pq _ rfl rfl) (fun _ _ => IniFrame.append_non_pq _ rfl rfl)
      (fun _ _ _ => IniFrame.append_non_pq _ rfl rfl) a b idS regB bh)
    (fun b a kh regA mh pq sp _ _ => preserves_bobStart
      (fun _ _ => IniFrame.append_non_pq _ rfl rfl) (fun _ _ => IniFrame.append_non_pq _ rfl rfl)
      (fun _ _ _ => IniFrame.append_pq _ rfl) (fun _ _ _ _ _ _ _ _ _ _ _ => IniFrame.append_pq _ rfl)
      (fun _ _ => IniFrame.append_non_pq _ rfl rfl) (fun _ _ => IniFrame.append_non_pq _ rfl rfl)
      (fun _ _ _ => IniFrame.append_non_pq _ rfl rfl) b a kh regA mh pq sp)
    tr (IniFrame.refl tr)

private theorem iniP_runMoves_frame (tr : ExecTrace) :
    ∀ (ms : List Move), (∀ m ∈ ms, m.isSetup = false) → IniFrame tr (runMoves ms tr).1
  | [], _ => IniFrame.refl tr
  | m :: ms, hms =>
    IniFrame.trans (iniP_move_frame tr m (hms m (.head _)))
      (iniP_runMoves_frame (m.next tr) ms fun m' hm' => hms m' (.tail _ hm'))

private def SetupIni (a b : Participant) (tr : ExecTrace) : Prop :=
  (∀ i p st, (tr.at? i : Option PQStEntry) = some (StE p st) → (p = a ∧ i = 4) ∨ p = b) ∧
  (∀ i p pk vk hh, (tr.at? i : Option PQEvEntryP) = some (EvE (.IdentityRegistered p pk vk hh)) →
    p = a ∨ (p = b ∧ i = 6))

private theorem SetupIni.nil (a b : Participant) : SetupIni a b DY.Trace.nil :=
  ⟨fun _ _ _ h => by simp [Trace.at?, DY.Trace.length_eq_1] at h,
   fun _ _ _ _ _ h => by simp [Trace.at?, DY.Trace.length_eq_1] at h⟩

private theorem SetupIni.append {E : Type} [ExecTraceTypes.Has E] {a b : Participant}
    {tr : ExecTrace} {e : E} (h : SetupIni a b tr)
    (hst : ∀ p st, (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQStEntry) = some (StE p st) → (p = a ∧ tr.length = 4) ∨ p = b)
    (hev : ∀ p pk vk hh, (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option PQEvEntryP) = some (EvE (.IdentityRegistered p pk vk hh)) →
      p = a ∨ (p = b ∧ tr.length = 6)) :
    SetupIni a b (tr.append e) :=
  ⟨fun i p st hs => (at?_append_cases hs).elim (h.1 i p st)
      fun ⟨heq, hp⟩ => (hst p st hp).elim (fun ⟨hpa, hl⟩ => Or.inl ⟨hpa, heq.trans hl⟩) Or.inr,
   fun i p pk vk hh hr => (at?_append_cases hr).elim (h.2 i p pk vk hh)
      fun ⟨heq, hp⟩ => (hev p pk vk hh hp).elim Or.inl fun ⟨hpb, hl⟩ => Or.inr ⟨hpb, heq.trans hl⟩⟩

local macro "iniP_setup_step" : tactic => `(tactic|
  (repeat (first
     | (with_reducible assumption)
     | refine SetupIni.append ?_ (fun p st h => by first
           | (cases h; done) | (cases h; exact Or.inr rfl)
           | (cases h; exact Or.inl ⟨rfl, by
               (try unfold TR.setupTr1)
               simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]⟩))
         (fun p pk vk hh h => by first
           | (cases h; done) | (cases h; exact Or.inl rfl)
           | (cases h; exact Or.inr ⟨rfl, by
               (try unfold TR.setupTr1)
               simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]⟩))
     | exact SetupIni.nil _ _)))

private theorem iniP_setupIni (r : ProtocolSetup) (hne : r.alice ≠ r.bob) :
    SetupIni r.alice r.bob (setupTrace r) := by
  have h1 : SetupIni r.alice r.bob (TR.setupTr1 r.alice) := by simp only [TR.setupTr1]; iniP_setup_step
  have h2 : SetupIni r.alice r.bob (TR.setupTr2 r.alice r.bob) := by simp only [TR.setupTr2]; iniP_setup_step
  have h3 : SetupIni r.alice r.bob (TR.setupTr3 r.alice r.bob) := by simp only [TR.setupTr3]; iniP_setup_step
  have h4 : SetupIni r.alice r.bob (TR.setupTr4 r.alice r.bob) := by simp only [TR.setupTr4]; iniP_setup_step
  rw [TR.setupTrace_eq r hne]
  cases r.withOpk
  · exact h4
  · simp only [TR.setupTr5]; iniP_setup_step

section
local notation (priority := high) "PQStEntry" =>
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)
local notation (priority := high) "PQEvEntryP" =>
  DY.ProtocolEvent.ExecEntryT PQXDHEvent

theorem iniP_alice_st_idx_eq_4 {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {ms : List Move}
    (hms : ∀ m ∈ ms, m.isSetup = false) {i : Nat} {st : PQXDHState}
    (h : ((runTraceMoves r ms).at? i : Option PQStEntry) = some (StE r.alice st)) : i = 4 := by
  change ((runMoves ms (setupTrace r)).1.at? i : Option IniPure.PQStEntry) = some (StE r.alice st) at h
  rw [(iniP_runMoves_frame (setupTrace r) ms hms).1 i] at h
  exact (iniP_setupIni r hne).1 i r.alice st h |>.elim (·.2) (absurd · hne)

theorem iniP_bob_id_idx_eq_6 {r : ProtocolSetup} (hne : r.alice ≠ r.bob) {ms : List Move}
    (hms : ∀ m ∈ ms, m.isSetup = false) {i : Nat} {pk vk : DY.Bytes} {hh : Bool}
    (h : ((runTraceMoves r ms).at? i : Option PQEvEntryP) =
      some (EvE (.IdentityRegistered r.bob pk vk hh))) : i = 6 := by
  change ((runMoves ms (setupTrace r)).1.at? i : Option IniPure.PQEvEntryP) =
    some (EvE (.IdentityRegistered r.bob pk vk hh)) at h
  have h0 := (iniP_runMoves_frame (setupTrace r) ms hms).2 i r.bob pk vk hh h
  exact (iniP_setupIni r hne).2 i r.bob pk vk hh h0 |>.elim (absurd ·.symm hne) (·.2)

end

theorem ini_getElem?_append_middle {α : Type} (l₁ l₂ l₃ : List α) (x : α) :
    (l₁ ++ (l₂ ++ x :: l₃))[l₁.length + l₂.length]? = some x := by
  rw [← List.append_assoc, ← List.length_append, List.getElem?_append_right (Nat.le_refl _)]; simp

theorem ini_take_append_middle {α : Type} (l₁ l₂ l₃ : List α) (x : α) :
    (l₁ ++ (l₂ ++ x :: l₃)).take (l₁.length + l₂.length) = l₁ ++ l₂ := by
  rw [← List.append_assoc, ← List.length_append, List.take_left]

end Symbolic.Swarm.CREF.CliPure.IniPure

namespace Symbolic.Swarm.CREF.CliPure.IniPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.IniSndPure
open Symbolic.Swarm.COMPOSED
cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed.Refinement.Cli (CoinSplit ExternContractsHoldCli)
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi

/-! ## `CHist`, `PureCRelAt`, and `Clean` Stepping -/

private theorem cHist_aliceStart {interpretation : ExternInterpretation}
    (hext : PureExternContracts interpretation) {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} {bundle : HwBytes} {ds : List HwBytes} (bh : PQXDH.BundleHandles)
    (hhon : HonestBundle interpretation r bundle)
    (hds_lens : ds.map List.length = initiateFullDrawLengths)
    (hm : MatchedPrefix interpretation r S who g (ms ++ [.aliceStart r.alice r.bob 4 6 bh 35])
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)))
    (hch : CHist interpretation r S g ms) :
    CHist interpretation r S g (ms ++ [.aliceStart r.alice r.bob 4 6 bh 35]) := by
  obtain ⟨hlens, hlow, hbf, hhist⟩ := hch
  have hbf' := RpkCli.Skr.skippedInstallByteFresh_snoc_of_noNewSk' interpretation S g r ms _
    (RpkCli.Skr.noNewSkSnoc_aliceStart r ms r.alice r.bob 4 6 bh 35) hbf
  let tr := runTraceMoves r ms
  have htr_lens := TR.RecvHistStep2.traceStatesP_runTrace_of_forall r ms hlens
  have htr_low := TR.RecvHistStep2.traceStatesP_runTrace_of_forall r ms hlow
  have htr_hist := TR.RecvHistStep2.traceStatesP_runTrace_of_forall r ms hhist
  rcases aliceStart_next_cases r.alice r.bob 4 6 bh 35 tr with h_id | h_rnd |
    ⟨ikA, ikB, _, spk, spkSig, pqpk, pqpkSig, opk, _,
      _, _, hspk_msg, hspkSig_msg, hpq_msg, hpqSig_msg, hopkH, h_ok⟩
  · refine ⟨fun st hst => ?_, fun st hst => ?_, hbf', fun st hst => ?_⟩ <;>
      (rw [TR.runTrace_snoc, h_id] at hst; first | exact hlens st hst | exact hlow st hst | exact hhist st hst)
  · refine ⟨fun st hst => ?_, fun st hst => ?_, hbf', fun st hst => ?_⟩ <;>
      (rw [TR.runTrace_snoc, h_rnd] at hst
       first
       | exact TR.RecvHistStep2.forall_availableStates_of_traceStatesP r
           (TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) htr_lens) st hst
       | exact TR.RecvHistStep2.forall_availableStates_of_traceStatesP r
           (TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) htr_low) st hst
       | exact TR.RecvHistStep2.forall_availableStates_of_traceStatesP r
           (TR.RecvHistStep2.traceStatesP_append (fun _ h => by cases h) htr_hist) st hst)
  · have hds_len : ds.length = 34 := by simpa [initiateFullDrawLengths] using congrArg List.length hds_lens
    have hF_all := hm.2.2.2.2.2; rw [runVis_snoc, vis_aliceStart_35 h_ok] at hF_all
    cases forall₂_append_suffix_of_length_eq hF_all (by simp [kyberCoinEntries, hds_len]) with
    | cons hhead _ =>
      have hrec_eq : received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) =
          [spk, spkSig, pqpk, pqpkSig] ++ opk.toList := by
        rcases hopkH with ⟨hbh, rfl⟩ | ⟨_, _, hbh, rfl, hu⟩
        · simp [received, hbh, getMessageSentAt_of_netMsgAt hspk_msg,
            getMessageSentAt_of_netMsgAt hspkSig_msg, getMessageSentAt_of_netMsgAt hpq_msg,
            getMessageSentAt_of_netMsgAt hpqSig_msg]
        · simp [received, hbh, getMessageSentAt_of_netMsgAt hspk_msg,
            getMessageSentAt_of_netMsgAt hspkSig_msg, getMessageSentAt_of_netMsgAt hpq_msg,
            getMessageSentAt_of_netMsgAt hpqSig_msg, getMessageSentAt_of_netMsgAt hu]
      obtain ⟨hγ_spk, -, -⟩ := bundleMatches_honest (hrec_eq ▸ hhead.2) hhon
      have hsec2_len : (DY.Libsignal.TripleRatchet.Refinement.clamp (secretBytes r 2)).length = 32 := by
        have hlen2 : (secretBytes r 2).length = 32 := by
          rw [(TR.secretBytes_eq r hwf.1).2.2.1]
          exact hwf.2.1 (10, 32) (by rw [TR.setupRandomsAt_eq r hwf.1]; cases r.withOpk <;> simp)
        unfold DY.Libsignal.TripleRatchet.Refinement.clamp; simp [hlen2]
      let o := CompTrace.aliceOut tr ikA ikB spk pqpk opk
      refine ⟨fun st hst => ?_, fun st hst => ?_, hbf', fun st hst => ?_⟩
      · rw [TR.runTrace_snoc, h_ok] at hst
        refine availableStates_aliceStartTrOfOut_forall r.alice r.bob o (fun c hc => ?_) htr_lens st hst
        dsimp only [aliceStartState] at hc; rw [List.mem_singleton] at hc; subst hc
        exact hγ_spk ▸ hext.1.x25519_public_key_length (clamp (secretBytes r 2))
      · rw [TR.runTrace_snoc, h_ok] at hst
        refine availableStates_aliceStartTrOfOut_forall r.alice r.bob o (fun c hc => ?_) htr_low st hst
        dsimp only [aliceStartState] at hc; rw [List.mem_singleton] at hc; subst hc
        exact hγ_spk ▸ hext.1.x25519_public_key_not_low_order (clamp (secretBytes r 2)) hsec2_len
      · rw [TR.runTrace_snoc, h_ok] at hst
        exact availableStates_aliceStartTrOfOut_forall r.alice r.bob o
          (by dsimp only [aliceStartState, List.map_cons, List.map_nil]; exact List.nodup_singleton _)
          htr_hist st hst

private theorem ne_nil_of_pureAliceInitPending {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {rec : HwBytes}
    (hp : PureAliceInitPending interpretation r S g ms rec) : rec ≠ [] := by
  obtain ⟨sess, -, -, -, -, -, -, -, -, -, -, hcanon, -⟩ := hp
  have hne : CryptoVerification.E2E.Record.encodeRecord ⟨some sess⟩ ≠ [] := by
    unfold CryptoVerification.E2E.Record.encodeRecord CryptoVerification.E2E.Record.msgField
      CryptoVerification.E2E.Record.lenField
    rw [show CryptoVerification.LibsignalProtoCodec.encodeKey 1 .lengthDelimited = [0x0a#8] from rfl]
    simp
  exact hcanon.1.symm ▸ hne

private theorem ini_ok_step_pureCRelAt (interpretation : ExternInterpretation)
    (hext : PureExternContracts interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    {who : List Participant} (records : Participant → Option HwBytes) (sent accepted : List HwBytes)
    (acc : List MachineEvent) (bundle : HwBytes) (ds : List HwBytes) (recState : HwBytes)
    (hhon : HonestBundle interpretation r bundle)
    (hV1 : AliceInitiatedV1PostPure interpretation r bundle ds recState)
    (hlens : ds.map List.length = initiateFullDrawLengths)
    {g : Ghost} {ms₀ pre post : List Move} (bh : PQXDH.BundleHandles)
    (hm_mid : MatchedPrefix interpretation r (compSemOf interpretation r) who g
      (ms₀ ++ pre ++ [.aliceStart r.alice r.bob 4 6 bh 35])
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 bh 35).next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hrel₀ : PureCRelAt interpretation r (compSemOf interpretation r) g ms₀ records sent accepted acc) :
    PureCRelAt interpretation r (compSemOf interpretation r) g
      (ms₀ ++ (pre ++ Move.aliceStart r.alice r.bob 4 6 bh 35 :: post))
      (fun q => if q = r.alice then some recState else records q) sent accepted
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) := by
  have hq_pre := b2_quietPre hpre; have hq_post := b2_quietPost hpost
  have hpend_full := XplQuiet.quiet_pureAliceInitPending hq_post
    (initiate_post_bridge interpretation hext r hwf g (ms₀ ++ pre) acc bundle ds recState bh
      hhon hV1 hlens hm_mid)
  obtain ⟨hrecs₀, ⟨hsent₀, hns₀, hacc1₀, hacc2₀⟩, hch₀, hrole₀⟩ := hrel₀
  have hbd_eq : bobDoneBaseKeys (runTraceMoves r (ms₀ ++ (pre ++ Move.aliceStart r.alice r.bob 4 6 bh 35 :: post))) =
      bobDoneBaseKeys (runTraceMoves r ms₀) := by
    rw [XplQuiet.quiet_bobDoneBaseKeys hq_post, TR.runTrace_snoc,
      bobDoneBaseKeys_next_aliceStart, XplQuiet.quiet_bobDoneBaseKeys hq_pre]
  have hrole_full : RoleSnapshots r
      (runTraceMoves r (ms₀ ++ (pre ++ Move.aliceStart r.alice r.bob 4 6 bh 35 :: post))) := by
    rw [TR.runTrace_append, runMoves_append]; dsimp only [runMoves]
    exact roleSnapshots_of_movesFrom_invisibleNoEffect hpost
      (roleSnapshots_aliceStart rfl r.bob 4 6 bh 35 (roleSnapshots_of_movesFrom_invisibleNoEffect hpre hrole₀))
  refine ⟨fun p bs hpb => ?_,
    ⟨hsent₀.trans (by rw [TR.sentBodies_append, ini_sentBodies_nil, List.append_nil]),
      b2NsInv_quiet hq_post (TR.runTrace_snoc r (ms₀ ++ pre) _ ▸
        b2NsInv_next_aliceStart r.alice r.bob 4 6 bh 35 (b2NsInv_quiet hq_pre hns₀)),
      hbd_eq.symm ▸ hacc1₀, hbd_eq.symm ▸ hacc2₀⟩,
    XplQuiet.quiet_cHist hq_post (cHist_aliceStart hext hwf bh hhon hlens hm_mid (XplQuiet.quiet_cHist hq_pre hch₀)),
    hrole_full⟩
  by_cases hp : p = r.alice
  · subst hp; simp only [↓reduceIte, Option.some.injEq] at hpb; subst hpb
    exact ⟨Or.inl rfl, ne_nil_of_pureAliceInitPending hpend_full, Or.inl (Or.inr ⟨rfl, hpend_full⟩)⟩
  · simp only [hp, ↓reduceIte] at hpb
    obtain ⟨hwho_p, hne_p, hrel_p⟩ := hrecs₀ p bs hpb
    refine ⟨hwho_p, hne_p, ini_pureCRecRelH_mono (fun _ hb' => XplQuiet.quiet_pureCRecRel hq_post
      (b2Frame_pureCRecRel_alice (TR.runTrace_snoc r (ms₀ ++ pre) _ ▸
        b2Frame_next_aliceStart _ r.alice r.bob 4 6 bh 35) hp (XplQuiet.quiet_pureCRecRel hq_pre hb'))) hrel_p⟩

theorem ini_clean_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (bundle : HwBytes) (ds : List HwBytes)
    (hc : Clean interpretation r S who ok g ms acc) (hok : ok (callStarts acc).length = false) :
    Clean interpretation r S who ok g
      (Sanitize.sanitizeMoves (setupTrace r) ms ++ [.reject (ds.map List.length)])
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) :=
  ⟨ini_explains_reject interpretation r S who ok g ms acc bundle ds hc.1 hok,
    not_readCollision_append_noAccept (mt Sanitize.readCollision_sanitizeMoves_iff.mp hc.2)
      (fun e he _ heq => ini_no_accept_in_blk bundle ds e he (heq ▸ rfl))
      (fun m hm _ _ hcol => by simp at hm; subst hm; exact hcol)⟩

theorem ini_clean_initOk (interpretation : ExternInterpretation)
    (hext : PureExternContracts interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (who : List Participant) (ok : Nat → Bool) (g : Ghost) (ms : List Move)
    (acc : List MachineEvent) (bundle : HwBytes) (ds : List HwBytes)
    (hc : Clean interpretation r (compSemOf interpretation r) who ok g ms acc)
    (hwho : who[(callStarts acc).length]? = some r.alice)
    (hok_call : ok (callStarts acc).length = true)
    (hhon : HonestBundle interpretation r bundle) (hok : IniOkBin bundle ds) :
    let ms₀ := Sanitize.sanitizeMoves (setupTrace r) ms
    ∃ (ms_opk : List Move) (bh : DY.Libsignal.PQXDH.BundleHandles) (g' : Ghost),
      (ms_opk = [] ∨ ∃ t, ms_opk = [.attackerSend t] ∧ t.AttackerKnows (runTraceMoves r ms₀)) ∧
      g'.addr = g.addr ∧ (∀ i j, i < (runTraceMoves r ms).length → g'.σ i j = g.σ i j) ∧
      Clean interpretation r (compSemOf interpretation r) who ok g'
        (ms₀ ++ ms_opk ++ [.aliceStart r.alice r.bob 4 6 bh 35])
        (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) := by
  intro ms₀
  obtain ⟨ms_opk, bh, g', hms, haddr, hσ, hex'⟩ :=
    ini_explains_initOk interpretation hext r hwf who ok g ms acc bundle ds hc.1 hwho hok_call hhon hok
  have hc_g' := cbadG2_cleanBy_transfer (⟨fun ts hts len => hσ ts len hts, haddr⟩ : CBadSigmaFrame g g' _) hc
  have hnrc' := not_readCollision_append_noAccept
    (mt Sanitize.readCollision_sanitizeMoves_iff.mp hc_g'.2)
    (fun e he _ heq => ini_no_accept_in_blk bundle ds e he (heq ▸ rfl))
    (ms' := ms_opk ++ [.aliceStart r.alice r.bob 4 6 bh 35]) (fun m hm _ _ hcol => by
      rcases hms with rfl | ⟨_, rfl, _⟩ <;> simp at hm
      · subst hm; exact hcol
      · rcases hm with rfl | rfl <;> exact hcol)
  rw [← List.append_assoc] at hnrc'
  exact ⟨ms_opk, bh, g', hms, haddr, hσ, hex', hnrc'⟩

private theorem ini_runTrace_aliceStart_eq_35 (r : ProtocolSetup) (ms₀ pre post : List Move)
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : PQXDH.BundleHandles) (shown : Nat) :
    runTraceMoves r (ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh shown :: post)) =
      runTraceMoves r (ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh 35 :: post)) := by
  rw [TR.runTrace_append, TR.runTrace_append, runMoves_append, runMoves_append]; rfl

private theorem ini_pureCRelAt_aliceStart_of_35 {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {records : Participant → Option HwBytes}
    {sent accepted : List HwBytes} {acc : List MachineEvent} {g : Ghost}
    {ms₀ pre post : List Move} {a b : Participant} {idStateIdx regIdxB : Nat}
    {bh : PQXDH.BundleHandles} {shown : Nat}
    (hrel : PureCRelAt interpretation r S g
      (ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh 35 :: post))
      records sent accepted acc) :
    PureCRelAt interpretation r S g
      (ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh shown :: post))
      records sent accepted acc := by
  have htr := ini_runTrace_aliceStart_eq_35 r ms₀ pre post a b idStateIdx regIdxB bh shown
  have hq : XplQuiet.QuietExt
      (runTraceMoves r (ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh 35 :: post)))
      (runTraceMoves r (ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh shown :: post))) :=
    htr ▸ XplQuiet.quietExt_refl _
  obtain ⟨hrecs, ⟨hsent, hns, hbk1, hbk2⟩, hch, hrole⟩ := hrel
  exact ⟨fun p bs hpb => let ⟨hp, hne, hcr⟩ := hrecs p bs hpb
      ⟨hp, hne, ini_pureCRecRelH_mono (fun _ => XplQuiet.quiet_pureCRecRel hq) hcr⟩,
    ⟨hsent, b2NsInv_quiet hq hns, XplQuiet.quiet_bobDoneBaseKeys hq ▸ hbk1,
      XplQuiet.quiet_bobDoneBaseKeys hq ▸ hbk2⟩,
    XplQuiet.quiet_cHist hq hch, htr.symm ▸ hrole⟩

private theorem bks_ini_ok {interpretation : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {g : Ghost} {ms₀ pre post : List Move}
    (bh : PQXDH.BundleHandles) (shown : Nat) {records records' : Participant → Option HwBytes}
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 bh 35).next (runMoves pre (runTraceMoves r ms₀)).1) post)
    (hrec : records' r.bob = records r.bob)
    (hbks : BobRecordBaseKeyInSession interpretation r S g ms₀ records) :
    BobRecordBaseKeyInSession interpretation r S g
      (ms₀ ++ (pre ++ Move.aliceStart r.alice r.bob 4 6 bh shown :: post)) records' := by
  have hbks1 := bks_frame (movesFrom_mono (fun _ _ h => h.2) _ _ hpre) rfl hbks
  have hnew_as : NewBobSinfo r.bob (runTraceMoves r (ms₀ ++ pre))
      (runTraceMoves r (ms₀ ++ pre ++ [.aliceStart r.alice r.bob 4 6 bh 35])) := fun j st hj hat =>
    False.elim (hwf.1 (((TR.runTrace_snoc r (ms₀ ++ pre) _ ▸
      b2Frame_next_aliceStart (runTraceMoves r (ms₀ ++ pre)) r.alice r.bob 4 6 bh 35).2 j hj).1
        ⟨⟨r.bob, st⟩⟩ hat).symm)
  have hpost' : MovesFrom (fun tr m => NoSessionEffect tr m)
      (runTraceMoves r (ms₀ ++ pre ++ [.aliceStart r.alice r.bob 4 6 bh 35])) post := by
    rw [TR.runTrace_snoc, TR.runTrace_append]; exact movesFrom_mono (fun _ _ h => h.2) _ _ hpost
  have hbks3 := bks_frame hpost' hrec (bks_of_ext hnew_as (bks_rec_of_eq rfl) hbks1)
  intro rr hrr
  show BobBaseKeyOn interpretation S g r.bob _ rr.current.aliceBaseKey
  rw [ini_runTrace_aliceStart_eq_35 r ms₀ pre post r.alice r.bob 4 6 bh shown,
    show ms₀ ++ (pre ++ Move.aliceStart r.alice r.bob 4 6 bh 35 :: post) =
      (ms₀ ++ pre ++ [.aliceStart r.alice r.bob 4 6 bh 35]) ++ post by simp [List.append_assoc]]
  exact hbks3 rr hrr

/-! ## Normalization from `shown` (`35 ≤ shown`) to `35` -/

private theorem ini_aliceStart_eq_of_iniStep {interpretation : ExternInterpretation} {r : ProtocolSetup}
    (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ms₀ pre post : List Move} {m : Move} {acc : List MachineEvent}
    {bundle : HwBytes} {ds : List HwBytes}
    (hB : XplBlock interpretation r S who g ms₀ (pre ++ m :: post) acc
      (.recv bundle :: ds.map MachineEvent.rng))
    (hpre : MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre)
    (hstep_m : IniStep r.alice (.recv bundle :: ds.map MachineEvent.rng)
      (runMoves pre (runTraceMoves r ms₀)).1 m)
    (hvis_m : List.Forall₂ (EventMatchesEntry interpretation r S g)
      (.recv bundle :: ds.map MachineEvent.rng) (m.vis (runMoves pre (runTraceMoves r ms₀)).1))
    (hex : ExplainsMoves interpretation r S who ok g (ms₀ ++ (pre ++ m :: post))
      (acc ++ (.recv bundle :: ds.map MachineEvent.rng)))
    (hok : ok (callStarts acc).length = true)
    (hds_lens : ds.map List.length = initiateFullDrawLengths) :
    ∃ (bh : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat),
      35 ≤ shown ∧ m = .aliceStart r.alice r.bob 4 6 bh shown := by
  let tr := (runMoves pre (runTraceMoves r ms₀)).1
  have hds_len : ds.length = 34 := by simpa [initiateFullDrawLengths] using congrArg List.length hds_lens
  have hlen_vis : (m.vis tr).length = 35 := by simpa [hds_len] using (xpl_forall₂_length hvis_m).symm
  obtain ⟨v, hv, hvk, _⟩ := xpl_head_entry hvis_m (e := .recv bundle) rfl
  have hrk := xpl_recvHeadKind m tr hv hvk
  cases m with
  | reject draws =>
    have hcc : callCount (runVis r ((ms₀ ++ (pre ++ Move.reject draws :: post)).take (ms₀.length + pre.length))) =
        (callStarts acc).length := by
      rw [ini_take_append_middle, runVis_append, ini_invisible_nil pre _ hpre, List.append_nil]
      exact callCount_eq_callStarts_length hB.pre.2.2.2.2.2
    have hfalse := (hex.2 (ms₀.length + pre.length) (.reject draws) (ini_getElem?_append_middle ms₀ pre post _)).1 draws rfl
    rw [hcc, hok] at hfalse; cases hfalse
  | bobStart b a kh ra mh pq sp sh =>
    have := vis_length_le_three_of_bob_or_dec tr (.bobStart b a kh ra mh pq sp sh)
      (Or.inl ⟨b, a, kh, ra, mh, pq, sp, sh, rfl⟩); omega
  | decrypt me si mi pq sp w =>
    have := vis_length_le_three_of_bob_or_dec tr (.decrypt me si mi pq sp w)
      (Or.inr (Or.inl ⟨me, si, mi, pq, sp, w, rfl⟩)); omega
  | decryptSkipped me si mi k pq sp w =>
    have := vis_length_le_three_of_bob_or_dec tr (.decryptSkipped me si mi k pq sp w)
      (Or.inr (Or.inr ⟨me, si, mi, k, pq, sp, w, rfl⟩)); omega
  | aliceStart a b idStateIdx regIdxB bh shown =>
    obtain rfl : a = r.alice := hstep_m.1.elim (fun h => nomatch h) Option.some.inj
    obtain rfl : b = r.bob := hB.run.2.2.2.2.2.1 (.aliceStart r.alice b idStateIdx regIdxB bh shown) (by simp)
    have hlen_take : ((aliceVis tr ((Move.aliceStart r.alice r.bob idStateIdx regIdxB bh shown).next tr) bh).take shown).length = 35 := by
      have hv_eq := xpl_vis_eq (Move.aliceStart r.alice r.bob idStateIdx regIdxB bh shown) tr
      rw [exposures_nil_of_not_leakKind rfl (fun hc => by cases hc), List.append_nil] at hv_eq
      dsimp only [xpl_ownVis] at hv_eq; exact hv_eq ▸ hlen_vis
    have hshown : 35 ≤ shown := by rw [List.length_take] at hlen_take; omega
    have hnoSetup : ∀ m' ∈ ms₀ ++ pre, m'.isSetup = false := fun m' hm' =>
      hB.run.2.1 m' ((List.mem_append.mp hm').elim (List.mem_append_left _)
        (fun h2 => List.mem_append_right _ (List.mem_append_left _ h2)))
    let Inv : ExecTrace → Prop := fun tr' => tr' = tr ∨
      ((∃ ikA, CompTrace.PQXDHStoredAt tr r.alice { kind := .identity, sk := ikA } idStateIdx) ∧
       (∃ ikB vkB honest, tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered r.bob ikB vkB honest) regIdxB))
    have hInv : Inv ((Move.aliceStart r.alice r.bob idStateIdx regIdxB bh shown).next tr) := by
      change Inv (((DY.Libsignal.Composed.aliceStart r.alice r.bob idStateIdx regIdxB bh >>= _).run tr).2.val)
      sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]; unfold DY.Libsignal.PQXDH.aliceHandshake
      rw [CompTrace.run_bind_assoc_snd, CompTrace.run_bind_assoc_snd]
      refine CompTrace.bind_getKey_at r.alice idStateIdx .identity tr (Or.inl rfl) fun ikA hstA => ?_
      rw [CompTrace.run_bind_assoc_snd]
      exact CompTrace.bind_lookupIdentity_at r.bob regIdxB tr (Or.inl rfl) fun ikB vkB honest hregB =>
        Or.inr ⟨⟨ikA, hstA⟩, ⟨ikB, vkB, honest, hregB⟩⟩
    rcases hInv with hnext_id | ⟨⟨_, hstA⟩, ⟨_, _, _, hregB⟩⟩
    · rw [hnext_id, List.length_take] at hlen_take; simp [aliceVis, aliceDraws, newRandoms, newIndices] at hlen_take; omega
    · dsimp only [tr] at hstA hregB; rw [(TR.runTrace_append r ms₀ pre).symm] at hstA hregB
      obtain rfl : idStateIdx = 4 := iniP_alice_st_idx_eq_4 hwf.1 hnoSetup hstA
      obtain rfl : regIdxB = 6 := iniP_bob_id_idx_eq_6 hwf.1 hnoSetup ((DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hregB)
      exact ⟨bh, shown, hshown, rfl⟩
  | _ => exact False.elim hrk

private theorem ini_modelRun_aliceStart_to_35 {r : ProtocolSetup} (ms₁ : List Move)
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : PQXDH.BundleHandles) {shown : Nat}
    (hshown : 35 ≤ shown)
    (hrun : ModelRun r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown])) :
    ModelRun r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh 35]) := by
  have htake : ∀ k, (runMoves ((ms₁ ++ [Move.aliceStart a b idStateIdx regIdxB bh shown]).take k) (setupTrace r)).1 =
      (runMoves ((ms₁ ++ [Move.aliceStart a b idStateIdx regIdxB bh 35]).take k) (setupTrace r)).1 := fun k => by
    rcases Nat.lt_or_ge ms₁.length k with hgt | hle
    · rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega),
        runMoves_append, runMoves_append]; rfl
    · rw [List.take_append_of_le_length hle, List.take_append_of_le_length hle]
  have hanc : ∀ (l : List Move) (tr : ExecTrace),
      MovesAnchored (l ++ [.aliceStart a b idStateIdx regIdxB bh shown]) tr →
      MovesAnchored (l ++ [.aliceStart a b idStateIdx regIdxB bh 35]) tr := by
    intro l; induction l with
    | nil =>
      intro tr ⟨ha, _⟩
      exact ⟨⟨by omega, by rw [← ini_aliceStart_vis_eq_35 a b idStateIdx regIdxB bh hshown]; exact ha.2⟩, trivial⟩
    | cons m l ih => intro tr ⟨h1, h2⟩; exact ⟨h1, ih (m.next tr) h2⟩
  have hfold : ∀ (l : List Move) (tr : ExecTrace),
      compromisesCurrentFrom tr (l ++ [.aliceStart a b idStateIdx regIdxB bh shown]) =
        compromisesCurrentFrom tr (l ++ [.aliceStart a b idStateIdx regIdxB bh 35]) ∧
      ownSaltsFrom tr (l ++ [.aliceStart a b idStateIdx regIdxB bh shown]) =
        ownSaltsFrom tr (l ++ [.aliceStart a b idStateIdx regIdxB bh 35]) := by
    intro l; induction l with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons m l ih =>
      intro tr
      cases m <;>
        exact ⟨by dsimp only [List.cons_append, compromisesCurrentFrom, Move.next, Move.act]; rw [(ih _).1],
          by dsimp only [List.cons_append, ownSaltsFrom, Move.next, Move.act]; rw [(ih _).2]⟩
  have htr_eq : runTraceMoves r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh 35]) =
      runTraceMoves r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown]) := by
    simpa using (ini_runTrace_aliceStart_eq_35 r ms₁ [] [] a b idStateIdx regIdxB bh shown).symm
  obtain ⟨hsetup, hnoS, ⟨hreach, hanc0, hpre_reach⟩, hcomp0, hown0, hpeer, hstate⟩ := hrun
  refine ⟨hsetup, fun m hm => (List.mem_append.mp hm).elim (fun h => hnoS m (List.mem_append_left _ h))
      (fun h => by simp at h; subst h; rfl),
    ⟨htr_eq ▸ hreach, hanc ms₁ (setupTrace r) hanc0, fun k => by
      have htk : runTraceMoves r ((ms₁ ++ [Move.aliceStart a b idStateIdx regIdxB bh 35]).take k) =
          runTraceMoves r ((ms₁ ++ [Move.aliceStart a b idStateIdx regIdxB bh shown]).take k) := by
        rw [runTrace_eq_setup, runTrace_eq_setup]; exact (htake k).symm
      exact htk ▸ hpre_reach k⟩,
    (hfold ms₁ (setupTrace r)).1.symm.trans hcomp0, (hfold ms₁ (setupTrace r)).2.symm.trans hown0,
    fun m hm => (List.mem_append.mp hm).elim (fun h => hpeer m (List.mem_append_left _ h))
      (fun h => by simp at h; subst h; exact hpeer (.aliceStart a b idStateIdx regIdxB bh shown) (by simp)),
    fun i j mi mj p k b' hij hi hj hli hoki hlj => ?_⟩
  have hget : ∀ k (m : Move) p s b', (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh 35])[k]? = some m →
      m.stateLoad? = some (p, s, b') → (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown])[k]? = some m :=
    fun k m p s b' hk hload => by
      rcases Nat.lt_or_ge k ms₁.length with hlt | hge
      · rwa [List.getElem?_append_left hlt] at hk ⊢
      · rw [List.getElem?_append_right hge] at hk
        rcases hsub : k - ms₁.length with _ | _ <;> rw [hsub] at hk <;> simp at hk
        subst hk; cases hload
  have htr_i : runTraceMoves r ((ms₁ ++ [Move.aliceStart a b idStateIdx regIdxB bh shown]).take i) =
      runTraceMoves r ((ms₁ ++ [Move.aliceStart a b idStateIdx regIdxB bh 35]).take i) := by
    rw [runTrace_eq_setup, runTrace_eq_setup]; exact htake i
  exact hstate i j mi mj p k b' hij (hget i mi p k true hi hli) (hget j mj p k b' hj hlj) hli (htr_i ▸ hoki) hlj

private theorem ini_matchedPrefix_mid_aliceStart_35 {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms₀ pre post : List Move} {acc blk : List MachineEvent} {a b : Participant}
    {idStateIdx regIdxB : Nat} {bh : PQXDH.BundleHandles} {shown : Nat} (hshown : 35 ≤ shown)
    (hm_full : MatchedPrefix interpretation r S who g
      (ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh shown :: post)) (acc ++ blk))
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.aliceStart a b idStateIdx regIdxB bh 35).next (runMoves pre (runTraceMoves r ms₀)).1) post) :
    MatchedPrefix interpretation r S who g
      (ms₀ ++ pre ++ [.aliceStart a b idStateIdx regIdxB bh 35]) (acc ++ blk) := by
  let ms₁ := ms₀ ++ pre
  have hpost_vis : (runMoves post ((Move.aliceStart a b idStateIdx regIdxB bh shown).next (runTraceMoves r ms₁))).2 = [] := by
    rw [ini_aliceStart_next_eq_35, TR.runTrace_append]; exact ini_invisible_nil post _ hpost
  have hlen_eq : (acc ++ blk).length = (runVis r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown])).length := by
    have h1 := hm_full.2.2.2.2.2.length_eq
    rwa [show ms₀ ++ (pre ++ Move.aliceStart a b idStateIdx regIdxB bh shown :: post) =
        (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown]) ++ post by simp [ms₁, List.append_assoc],
      runVis_append, TR.runTrace_snoc, hpost_vis, List.append_nil] at h1
  have hm_shown := (matchedPrefix_prefix hlen_eq (by
    simpa [ms₁, List.append_assoc] using hm_full :
      MatchedPrefix interpretation r S who g
        ((ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown]) ++ post) ((acc ++ blk) ++ []))).1
  have hvis_eq : runVis r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh 35]) =
      runVis r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown]) := by
    rw [runVis_snoc, runVis_snoc, ini_aliceStart_vis_eq_35 a b idStateIdx regIdxB bh hshown]
  have htr_eq : runTraceMoves r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh 35]) =
      runTraceMoves r (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown]) := by
    simpa using (ini_runTrace_aliceStart_eq_35 r ms₁ [] [] a b idStateIdx regIdxB bh shown).symm
  refine ⟨hm_shown.1, ini_modelRun_aliceStart_to_35 ms₁ a b idStateIdx regIdxB bh hshown hm_shown.2.1,
    roleFaithful_snoc_party (roleFaithful_prefix hm_shown.2.2.1) rfl
      (by simpa using hm_shown.2.2.1 ms₁.length (.aliceStart a b idStateIdx regIdxB bh shown) a (by simp) rfl),
    fun i m promote b' p hi hpath hcall hparse => ?_,
    by change ReadFaithful _ _ _ _ _ _; unfold ReadFaithful recvRepresentations preKeyRepresentations
       rw [hvis_eq, htr_eq]; exact hm_shown.2.2.2.2.1,
    by change List.Forall₂ _ _ _; rw [hvis_eq]; exact hm_shown.2.2.2.2.2⟩
  rcases Nat.lt_or_ge i ms₁.length with hlt | hge
  · have hi' : (ms₁ ++ [.aliceStart a b idStateIdx regIdxB bh shown])[i]? = some m := by
      rwa [List.getElem?_append_left hlt] at hi ⊢
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
      ← List.take_append_of_le_length (l₂ := [.aliceStart a b idStateIdx regIdxB bh shown]) (Nat.le_of_lt hlt)] at hcall ⊢
    exact hm_shown.2.2.2.1 i m promote b' p hi' hpath hcall hparse
  · rw [List.getElem?_append_right hge] at hi
    rcases hsub : i - ms₁.length with _ | _ <;> rw [hsub] at hi <;> simp at hi
    subst hi; cases hpath

/-! ## `CoinSplit` Slicing for `session_initiate` -/

/-- Canonical 34-piece hardware RNG draw list extracted from a 192-byte CLI `coins` buffer. -/
@[expose] def initiateDrawsOfCoins (coins : HwBytes) : List HwBytes :=
  [coins.take 32] ++ (List.range 32).map (fun i => (coins.drop (32 + 4 * i)).take 4) ++ [(coins.drop 160).take 32]

private theorem take_append_take_drop :
    ∀ (m n : Nat) (bs : HwBytes), bs.take m ++ (bs.drop m).take n = bs.take (m + n)
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | m + 1, n, b :: bs => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add]
    exact congrArg (b :: ·) (take_append_take_drop m n bs)

theorem initiateDrawsOfCoins_lengths {coins : HwBytes} (hlen : coins.length = 192) :
    (initiateDrawsOfCoins coins).map List.length = initiateFullDrawLengths := by
  unfold initiateDrawsOfCoins initiateFullDrawLengths
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def]
  have hmid : (List.range 32).map (fun i => ((coins.drop (32 + 4 * i)).take 4).length) = List.replicate 32 4 :=
    List.ext_getElem (by simp) fun i hi1 _ => by
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate,
        List.length_take, List.length_drop, hlen]
      have : i < 32 := by simpa using hi1
      omega
  rw [show (coins.take 32).length = 32 by simp [hlen], hmid,
    show ((coins.drop 160).take 32).length = 32 by simp [hlen]]

theorem initiateDrawsOfCoins_nonempty {coins : HwBytes} (hlen : coins.length = 192) :
    ∀ p ∈ initiateDrawsOfCoins coins, p ≠ [] := fun p hp hnil => by
  have hmem := List.mem_map_of_mem (f := List.length) hp
  rw [initiateDrawsOfCoins_lengths hlen, hnil] at hmem; simp [initiateFullDrawLengths] at hmem

theorem initiateDrawsOfCoins_flatten {coins : HwBytes} (hlen : coins.length = 192) :
    (initiateDrawsOfCoins coins).flatten = coins := by
  have hflat : ∀ (k : Nat) (bs : HwBytes),
      ((List.range k).map (fun i => (bs.drop (4 * i)).take 4)).flatten = bs.take (4 * k) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro bs; rw [List.range_succ, List.map_append, List.flatten_append, ih bs]
      simpa [Nat.mul_succ] using take_append_take_drop (4 * k) 4 bs
  unfold initiateDrawsOfCoins
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hdrop : (List.range 32).map (fun i => (coins.drop (32 + 4 * i)).take 4) =
      (List.range 32).map (fun i => ((coins.drop 32).drop (4 * i)).take 4) :=
    List.map_congr_left fun i _ => by rw [List.drop_drop, Nat.add_comm 32 (4 * i)]
  rw [hdrop, hflat 32 (coins.drop 32),
    show coins.take 32 ++ (coins.drop 32).take (4 * 32) = coins.take 160 from take_append_take_drop 32 128 coins,
    take_append_take_drop 160 32 coins, show (160 + 32 : Nat) = coins.length by omega, List.take_length]

theorem coinSplit_initiate_full {coins : HwBytes} (bundle : HwBytes) (hlen : coins.length = 192) :
    CoinSplit [.recv bundle, .rng coins] (.recv bundle :: (initiateDrawsOfCoins coins).map MachineEvent.rng) :=
  .keep (fun _ h => by cases h) (by
    simpa using CoinSplit.split (initiateDrawsOfCoins_nonempty hlen)
      ⟨[], by rw [initiateDrawsOfCoins_flatten hlen, List.append_nil]⟩ CoinSplit.nil)

/-! ## Accepted-Branch Step and Outcome Predicate -/

/-- Steps `Clean`, `PureCRel`, and `COpkRelC` across an accepted `session_initiate` call. -/
theorem ini_ok_pure_step (interpretation : ExternInterpretation)
    (hext : ExternContractsHoldCli interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    (S : OpaqueSymbolSemantics) (hSeq : S = compSemOf interpretation r) (who : List Participant)
    (ok : Nat → Bool) (records : Participant → Option HwBytes) (sent accepted : List HwBytes)
    (opkUsed : Bool) (acc : List MachineEvent) (bundle : HwBytes) (ds : List HwBytes)
    (recState : HwBytes) (hclean₀ : ∃ g₀ ms₀, Clean interpretation r S who ok g₀ ms₀ acc)
    (hrel : PureCRel interpretation r S who ok records sent accepted acc)
    (hopk : COpkRelC interpretation r S who ok opkUsed acc)
    (hwho_cs : who[(callStarts acc).length]? = some r.alice)
    (hhon : HonestBundle interpretation r bundle) (hbin : IniOkBin bundle ds)
    (hV1 : AliceInitiatedV1PostPure interpretation r bundle ds recState) :
    let records' := fun q => if q = r.alice then some recState else records q
    (callStarts (.recv bundle :: ds.map MachineEvent.rng)).length = 1 ∧
    (∃ g ms, MatchedPrefix interpretation r S who g ms (acc ++ (.recv bundle :: ds.map MachineEvent.rng))) ∧
    (ok (callStarts acc).length = true → (∃ g ms, Clean interpretation r S who ok g ms
        (acc ++ (.recv bundle :: ds.map MachineEvent.rng))) ∧
      PureCRel interpretation r S who ok records' sent accepted (acc ++ (.recv bundle :: ds.map MachineEvent.rng)) ∧
      COpkRelC interpretation r S who ok opkUsed (acc ++ (.recv bundle :: ds.map MachineEvent.rng))) := by
  subst hSeq; intro records'
  obtain ⟨g₀, ms₀, hc₀⟩ := hclean₀
  obtain ⟨_, _, g₀', -, -, -, hm₀'⟩ :=
    ini_matchedPrefix_initOk interpretation hext r hwf who g₀ ms₀ acc bundle ds hc₀.matched hwho_cs hhon hbin
  refine ⟨by rw [ini_callStarts_blk]; rfl, ⟨g₀', _, hm₀'⟩, fun hok_j => ?_⟩
  obtain ⟨_, _, g_cl, -, -, -, hc_cl⟩ :=
    ini_clean_initOk interpretation hext r hwf who ok g₀ ms₀ acc bundle ds hc₀ hwho_cs hok_j hhon hbin
  have hhead : ∀ e ∈ (MachineEvent.recv bundle :: ds.map MachineEvent.rng).head?,
      eventKind e = .recv ∨ eventKind e = .pt := fun e he => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at he; subst he; exact Or.inl rfl
  have hbi : IniBlockShape (.recv bundle :: ds.map MachineEvent.rng) :=
    ⟨⟨bundle, rfl⟩, fun e he => by simp only [List.tail_cons, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; rfl⟩
  refine ⟨⟨g_cl, _, hc_cl⟩,
    ⟨ini_ok_cOOO interpretation r bundle ds recState hV1 hrel.oooAll,
      TR.sendsFit_append hrel.sendsFit (ini_sendsFit bundle ds),
      fun rr hrr => hrel.bka rr (by simpa [records', hwf.1.symm] using hrr),
      fun rr hrr => hrel.bkn rr (by simpa [records', hwf.1.symm] using hrr),
      fun g ms hcl => ?_⟩,
    cOpkRelC_of_no_accept hopk (fun h => h) hhead ini_prefix_reachable (ini_no_accept_in_blk bundle ds)⟩
  obtain ⟨ms_p, δ, rfl, hpre_mp, hmatch⟩ :=
    matchedPrefix_split hcl.matched hhead (ini_prefix_reachable g ms hcl.matched)
  have hB : XplBlock interpretation r (compSemOf interpretation r) who g ms_p δ acc
      (.recv bundle :: ds.map MachineEvent.rng) := ⟨hpre_mp, hcl.matched.2.1, hmatch⟩
  obtain ⟨hrelAt₀, hbks₀⟩ := hrel.clean g ms_p (clean_prefix hpre_mp.2.2.2.2.2.length_eq hcl)
  have htail : ∀ e ∈ (MachineEvent.recv bundle :: ds.map MachineEvent.rng).tail,
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := fun e he => by
    simp only [List.tail_cons, List.mem_map] at he; obtain ⟨_, _, rfl⟩ := he; simp [eventKind]
  obtain ⟨pre, m, post, rfl, hpre, ⟨hs, ha, hvis_m⟩, hpost⟩ := xpl_oneMove hB hhead (List.cons_ne_nil _ _) htail
  have hstep_m := xplStep_ini hs ha hvis_m hbi
    (actorIn_of_vis_ne_nil (ini_deltaFaithful_of_explains hB hcl.1 hwho_cs)
      (vis_ne_nil_of_forall₂ hvis_m (List.cons_ne_nil _ _)))
  obtain ⟨bh, shown, hshown, rfl⟩ := ini_aliceStart_eq_of_iniStep hwf hB hpre hstep_m hvis_m hcl.1 hok_j hbin.lens
  have hrelAt35 := ini_ok_step_pureCRelAt interpretation hext r hwf records sent accepted acc bundle ds recState
    hhon hV1 hbin.lens bh (ini_matchedPrefix_mid_aliceStart_35 hshown hcl.matched hpost) hpre hpost hrelAt₀
  exact ⟨ini_pureCRelAt_aliceStart_of_35 (shown := shown) hrelAt35,
    bks_ini_ok hwf bh shown hpre hpost (by simp [records', hwf.1.symm]) hbks₀⟩

end Symbolic.Swarm.CREF.CliPure.IniPure

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed.Refinement.Cli (CoinSplit ExternContractsHoldCli)
open Symbolic.Swarm.COMPOSED
export IniPure (initiateDrawsOfCoins initiateDrawsOfCoins_lengths initiateDrawsOfCoins_nonempty
  initiateDrawsOfCoins_flatten coinSplit_initiate_full)

/-- Postcondition relating CLI `initiate` inputs `(bundle, coins)` to optional new session record
`outRec` and consumed RNG draws `ds`. -/
@[expose] def InitiatePureOutcome (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (bundle coins : HwBytes) (outRec : Option HwBytes) (ds : List HwBytes) : Prop :=
  match outRec with
  | none => (∀ p ∈ ds, p ≠ []) ∧ ds.flatten <+: coins
  | some recState =>
    coins.length = 192 ∧ ds = initiateDrawsOfCoins coins ∧
    HonestBundle interpretation r bundle ∧ IniOkBin bundle ds ∧
    AliceInitiatedV1PostPure interpretation r bundle ds recState

end Symbolic.Swarm.CREF.CliPure
