/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealDecomp40
public import BugInjection.Proofs.Spec.Common443.WsIdx1Prefix81Enum

/-!
# Real-Primitive Prefix-81 Decomposition and Call-3 Bob Pinning for `Cheval26WeakStateIdx1`

Generalizes `WsIdx1Decomp81Core`, `WsIdx1Decomp81Aux`, and `WsIdx1Prefix81Enum.bobStart_call3_pin`
from `compI0` to any `(i, W)` satisfying `CliSetupMatchesRealPinned`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp81

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_dhPk_real x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt2 compKyberE1 compKyberE2 compKyberPk)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy (BobStartOk)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40
  (rs0 sendAt ptAt rngAt sendAt37_len sendAt39_len sendAt39_eq_wireAt40
   sendAt37_parses sendAt37_baseKey sendAt37_kyberCiphertext wireAt40_canon
   wireAt40_baseKey_full wireAt40_kyberCiphertext runMoves_cons_fst₀
   aliceOut_ek_eq c_out_eq c_st_eq c_tr_eq a_out_eq a_tr_eq
   census_encSt_eq census_encNextTr_eq movesFrom_census)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Core
  (acceptAt rs4 seg40_shape seg43_shape rs4_length rs4_kind wireAt43_byte4
   sendAt80_len sendAt80_head? sendAt80_parses sendAt80_baseKey_full sendAt80_kyberCiphertext
   wireAt81_canon wireAt81_kyberCiphertext wireAt81_message_eq_sendAt37
   sendAt37_canon sendAt80_canon sendAt80_srk_ne_rng41 sendAt80_srk_ne_sendAt37
   bobFinalSt bobStartTr bobStart_next_eq at?_pqSt_bobStartTr at?_trSt_bobStartTr
   at?_rnd_bobStartTr length_lt_bobStartTr gamma_rng_of_bobVis_forall2
   bobFinalSt_ns_eq bobFinalSt_pn_eq bobFinalSt_dhs_eq encSt_ns_eq encSt_pn_eq
   pia_bundle_inv_of_reachable take40_split_not_knownBaseKey split81_no_leak
   prefix_hyps_of_modelRun at?_pqSt_step at?_pqSt_of_movesFrom_invisible
   at?_pqSt_aliceStartTrOfOut at?_pqSt_encNextTr at?_pqSt_tr4_of_chain
   at?_trSt_tr4_of_chain a_st_eq)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Aux
  (explains_swap3 decryptNoop_split81 links81Own_of honestSalts_schedB81_bob_mem
   x81_eq census_wire6_eq ek2PubKey_eq)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81Enum
  (bobStart_vis_eq aliceDone_tr_bob_pin allSentNet_tr_bob Split81PrefixAtomGen
   split81PrefixEnumOn_of_shape_gen)
open Symbolic.BugInjection.Proofs.Common443.WsIdx1Prefix81EnumDefs
  (bobRng41Bytes bobSt81 serBob)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.MacGuardGen
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80 (wire80Fast sendAt80_eq_fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (bobRatchetedChain bobRatchetedSt)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. `{i}`-Polymorphic Call-3, Call-4, and Call-5 Prefix Inversion -/

private theorem bobStart_gamma_rng41 {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {tr_bob : ExecTrace} {b_bob a_bob : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat}
    {spqrMsgIdx : UInt32} {sh_bob : Nat}
    (w_bob : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx)
    (hm_bob : List.Forall₂ (EventMatchesEntry i r S g)
      [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)]
      ((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob).vis tr_bob)) :
    gamma i S g (randTerm tr_bob.length 32) = rngAt 41 := by
  have hnext := bobStart_next_eq (sh := sh_bob) w_bob
  have hm_bob' : List.Forall₂ (EventMatchesEntry i r S g)
      [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)]
      ((bobVis tr_bob ((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob).next tr_bob)
        mh (bobOpkPk b_bob kh tr_bob)).take sh_bob) := by
    rw [← bobStart_vis_eq]; exact hm_bob
  have hsh3 : 3 ≤ sh_bob := by
    have hlen := (xpl_forall₂_length hm_bob').symm
    rw [List.length_take] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
  have hlt : tr_bob.length <
      ((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob).next tr_bob).length := by
    rw [hnext]; exact length_lt_bobStartTr w_bob
  have hrnd : (((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob).next tr_bob).at?
      tr_bob.length : Option DY.Random.ExecEntryT) = some (TR.RndE 32) := by
    rw [hnext, at?_rnd_bobStartTr w_bob]; simp
  exact gamma_rng_of_bobVis_forall2 hsh3 hlt hrnd hm_bob'

theorem decomp43_step_real {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms₄₃ : List Move} {b1 b2 : List MachineEvent}
    (hc1 : CoinSplit [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] b1)
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hmp₄₃ : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₃ (((seg 0 35 ++ b1) ++ b2) ++ seg 40 3)) :
    ∃ (ms₄₀ pre₃ post₃ : List Move) (b_bob a_bob : Participant)
      (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA : Nat)
      (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
      (sh_bob : Nat) (tr_bob : ExecTrace)
      (w_bob : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx),
      ms₄₃ = ms₄₀ ++ pre₃ ++ Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob :: post₃ ∧
      Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₀ ((seg 0 35 ++ b1) ++ b2) ∧
      tr_bob = (runMoves pre₃ (runTraceMoves r ms₄₀)).1 ∧
      MovesFrom InvisibleNoEffect (runTraceMoves r ms₄₀) pre₃ ∧
      MovesFrom InvisibleNoEffect
        ((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob).next tr_bob) post₃ ∧
      (Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob).next tr_bob =
        bobStartTr tr_bob b_bob a_bob w_bob ∧
      gamma i S g (randTerm tr_bob.length 32) = rngAt 41 ∧
      List.Forall₂ (EventMatchesEntry i r S g)
        [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)]
        ((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob).vis tr_bob) := by
  have hmp' : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₃
      (((seg 0 35 ++ b1) ++ b2) ++ [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)]) := by
    rwa [← seg40_shape]
  obtain ⟨p40, hp40⟩ := wireAt40_parses
  obtain ⟨ms₄₀, pre₃, post₃, b_bob, a_bob, kh, regIdxA, mh, pqIdx, spqrMsgIdx, sh_bob,
    hms₄₃, hmp₄₀, _, hpre₃, hpost₃, _, hm_bob⟩ :=
    BobDone.matchedPrefix_rpk_bobStart_only i r S g _ (wireAt 40) (rngAt 41) (acceptAt 42)
      ms₄₃ p40 wireAt40_head? hp40
      (fun _ hmp₀ => take40_split_not_knownBaseKey hc1 hc2 hmp₀) hmp'
  let tr_bob := (runMoves pre₃ (runTraceMoves r ms₄₀)).1
  obtain ⟨w_bob, -, -⟩ := NoFull.bobStartOk_of_rpk_forall2 hp40 hm_bob
  exact ⟨ms₄₀, pre₃, post₃, b_bob, a_bob, kh, regIdxA, mh, pqIdx, spqrMsgIdx, sh_bob, tr_bob, w_bob,
    by rw [hms₄₃]; simp only [List.append_assoc], hmp₄₀, rfl, hpre₃, hpost₃,
    bobStart_next_eq w_bob, bobStart_gamma_rng41 w_bob hm_bob, hm_bob⟩

theorem rngAt41_len : (rngAt 41).length = 32 := by decide +kernel

theorem not_tr4_state_for_call5'_real {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {tr₁ tr₂ tr₃ tr_bob tr₅ : ExecTrace} {cl₁ e₁ c₁ cl₂ cl₅ e₅ c₅ : Nat}
    {b_bob a_bob : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hReal : RealPrimsMatch i)
    (w_bob : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx)
    {o₁ : DY.Libsignal.PQXDH.AliceHandshakeOut} {stA₁ : DY.Libsignal.TripleRatchet.TRState}
    (hstA₁ : stA₁ = CompPrefixInvBundle.aliceStartState tr₁ r.bob o₁)
    (hsm₁ : CompRPreKeyWire.SendMatchesMoves i r S g (sendAt 37)
      (received tr₂ [e₁, c₁] ++ [encOut tr₂ stA₁ cl₁ (tr₂.length + 2)]))
    (hγ_rng41 : gamma i S g (randTerm tr_bob.length 32) = rngAt 41)
    {st₅ : DY.Libsignal.TripleRatchet.TRState}
    (hst₅_cases : st₅ = bobFinalSt tr_bob a_bob w_bob ∨
      st₅ = encSt tr₃ (encSt tr₂ stA₁ cl₁) cl₂ ∨ st₅ = encSt tr₂ stA₁ cl₁ ∨ st₅ = stA₁)
    (hsm₅ : CompRPreKeyWire.SendMatchesMoves i r S g (sendAt 80)
      (received tr₅ [e₅, c₅] ++ [encOut tr₅ st₅ cl₅ (tr₅.length + 2)])) : False := by
  obtain ⟨q₅, hq₅⟩ := sendAt80_parses
  obtain ⟨_, _, -, -, -, hmsg₅⟩ := CompRX0Mem.sendMatches_append_inv hsm₅ sendAt80_len hq₅
  have hcan₅ := sendAt80_canon hq₅
  have hns₁ : stA₁.ns = 0 := by rw [hstA₁]; rfl
  have hpn₁ : stA₁.pn = 0 := by rw [hstA₁]; rfl
  rcases hst₅_cases with rfl | rfl | rfl | rfl
  · obtain ⟨_, -, -, hsrk₅⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_generic
      i S g tr₅ (bobFinalSt tr_bob a_bob w_bob) cl₅ (tr₅.length + 2) q₅
      (bobFinalSt_ns_eq w_bob) (bobFinalSt_pn_eq w_bob) hmsg₅.symm hcan₅
    rw [bobFinalSt_dhs_eq w_bob, gamma_dhPk_real S g hReal (hγ_rng41 ▸ rngAt41_len),
      hγ_rng41, x25519PubBytesFast_rng41] at hsrk₅
    exact sendAt80_srk_ne_rng41 hq₅ hsrk₅.symm
  · exact not_gamma_encOut_ns2_at0_gen i S g tr₅ _ cl₅ (tr₅.length + 2) q₅
      (by rw [encSt_ns_eq, encSt_ns_eq, hns₁]; rfl)
      (by rw [encSt_pn_eq, encSt_pn_eq, hpn₁]) hmsg₅.symm hcan₅
  · exact not_gamma_encOut_ns1_at0_gen i S g tr₅ _ cl₅ (tr₅.length + 2) q₅
      (by rw [encSt_ns_eq, hns₁]; rfl) (by rw [encSt_pn_eq, hpn₁]) hmsg₅.symm hcan₅
  · obtain ⟨q₁, hq₁⟩ := sendAt37_parses
    obtain ⟨_, _, -, -, -, hmsg₁⟩ := CompRX0Mem.sendMatches_append_inv hsm₁ sendAt37_len hq₁
    obtain ⟨_, -, -, hsrk₅⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_generic
      i S g tr₅ st₅ cl₅ (tr₅.length + 2) q₅ hns₁ hpn₁ hmsg₅.symm hcan₅
    obtain ⟨_, -, -, hsrk₁⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_generic
      i S g tr₂ st₅ cl₁ (tr₂.length + 2) q₁ hns₁ hpn₁ hmsg₁.symm (sendAt37_canon hq₁)
    exact sendAt80_srk_ne_sendAt37 hq₅ hq₁ (hsrk₅.symm.trans hsrk₁)

theorem decomp45_raw_real {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms : List Move} {τ₄₃ b5 : List MachineEvent}
    (hc5 : CoinSplit [.pt (ptAt 78), .rng (rngAt 79), .send (sendAt 80)] b5)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms ((τ₄₃ ++ seg 43 35) ++ b5)) :
    ∃ (ms₄₃ pre₄ mid₅ post₅ : List Move) (m₄ : Move) (me₅ : Participant)
      (sIdx₅ cl₅ pq₅ e₅ c₅ : Nat) (tr₄ tr₅ : ExecTrace),
      ms = ms₄₃ ++ pre₄ ++ m₄ :: mid₅ ++ Move.encrypt me₅ sIdx₅ cl₅ pq₅ (some (e₅, c₅)) :: post₅ ∧
      Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₃ τ₄₃ ∧
      tr₄ = (runMoves pre₄ (runTraceMoves r ms₄₃)).1 ∧
      tr₅ = (runMoves mid₅ (m₄.next tr₄)).1 ∧
      m₄.isSetup = false ∧ m₄.Anchored tr₄ ∧
      MovesFrom InvisibleNoEffect (runTraceMoves r ms₄₃) pre₄ ∧
      MovesFrom InvisibleNoEffect (m₄.next tr₄) mid₅ ∧
      MovesFrom InvisibleNoEffect ((Move.encrypt me₅ sIdx₅ cl₅ pq₅ (some (e₅, c₅))).next tr₅) post₅ ∧
      lastSent tr₅ ((Move.encrypt me₅ sIdx₅ cl₅ pq₅ (some (e₅, c₅))).next tr₅) ≠ none ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 43) :: rs4) (m₄.vis tr₄) ∧
      List.Forall₂ (EventMatchesEntry i r S g) b5
        (encVis tr₅ ((Move.encrypt me₅ sIdx₅ cl₅ pq₅ (some (e₅, c₅))).next tr₅) (some (e₅, c₅)) true) := by
  obtain ⟨_, _, _, hb5⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc5
  let blk₁ : List MachineEvent := .recv (wireAt 43) :: rs4
  have hmp81 : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms ((τ₄₃ ++ blk₁) ++ b5) := by
    dsimp only [blk₁]; rwa [← seg43_shape]
  have hhead₂ : ∀ e ∈ b5.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp [hb5] at he; subst he; exact Or.inr rfl
  obtain ⟨ms₇₈, δ₂, hms, hmp₇₈, hfor₂⟩ :=
    matchedPrefix6_split hmp81 hhead₂ (CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp81)
  have hhead₁ : ∀ e ∈ blk₁.head?, eventKind e = .recv ∨ eventKind e = .pt := by
    intro e he; simp [blk₁] at he; subst he; exact Or.inl rfl
  obtain ⟨ms₄₃, δ₁, hms₁, hmp₄₃, hfor₁⟩ :=
    matchedPrefix6_split hmp₇₈ hhead₁ (CompPrefixInvStruct.matchedPrefix6_prefix_reachable hmp₇₈)
  have htail₁ : ∀ e ∈ blk₁.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; rw [rs4_kind e he]; decide
  obtain ⟨pre₄, m₄, post₄, rfl, hpre₄, ⟨hs₄, ha₄, hm₄⟩, hpost₄⟩ :=
    xpl6_oneMove ⟨hmp₄₃, hms₁ ▸ hmp₇₈.2.1, hfor₁⟩ hhead₁ (by simp [blk₁]) htail₁
  have htail₂ : ∀ e ∈ b5.tail, eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := by
    intro e he; simp only [hb5, List.tail_cons, List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> { dsimp [eventKind]; decide }
  obtain ⟨pre₅, m₅, post₅, rfl, hpre₅, ⟨_, _, hm₅⟩, hpost₅⟩ :=
    xpl6_oneMove ⟨hmp₇₈, hms ▸ hmp81.2.1, hfor₂⟩ hhead₂ (by simp [hb5]) htail₂
  obtain ⟨tr₄, htr₄⟩ : ∃ tr₄, tr₄ = (runMoves pre₄ (runTraceMoves r ms₄₃)).1 := ⟨_, rfl⟩
  let mid₅ := post₄ ++ pre₅
  have hrun_ms₇₈ : runTraceMoves r ms₇₈ = (runMoves post₄ (m₄.next tr₄)).1 := by
    rw [hms₁, xpl_runTrace_eq, runMoves_append_fst, ← xpl_runTrace_eq r ms₄₃,
      runMoves_append_fst, runMoves_cons_fst₀, ← htr₄]
  obtain ⟨tr₅, htr₅⟩ : ∃ tr₅, tr₅ = (runMoves mid₅ (m₄.next tr₄)).1 := ⟨_, rfl⟩
  have htr₅_eq : (runMoves pre₅ (runTraceMoves r ms₇₈)).1 = tr₅ := by
    rw [htr₅, hrun_ms₇₈, ← runMoves_append_fst]
  rw [htr₅_eq] at hm₅ hpost₅; rw [← htr₄] at ha₄ hm₄ hpost₄
  have hmid₅ : MovesFrom InvisibleNoEffect (m₄.next tr₄) mid₅ := by
    rw [movesFrom_append, ← hrun_ms₇₈]; exact ⟨hpost₄, hpre₅⟩
  obtain ⟨me₅, sIdx₅, cl₅, pq₅, wrap₅, rfl, hls₅, hwrap_none₅, hm₅_vis⟩ :=
    CliCoinSplit.invert_send_move_split (by simp [hb5] : MachineEvent.send (sendAt 80) ∈ b5) hm₅
  rcases wrap₅ with _ | ⟨e₅, c₅⟩
  · exfalso; have hw80 := sendAt80_head?; rw [hwrap_none₅ rfl] at hw80; cases hw80
  · exact ⟨ms₄₃, pre₄, mid₅, post₅, m₄, me₅, sIdx₅, cl₅, pq₅, e₅, c₅, tr₄, tr₅,
      by simp [hms, hms₁, mid₅, List.append_assoc],
      hmp₄₃, htr₄, htr₅, hs₄, ha₄, hpre₄, hmid₅, hpost₅, hls₅, hm₄, hm₅_vis⟩

private theorem callCount_eq_callStarts_length {i : ExternInterpretation} {r : Records}
    {S : Sem} {g : Ghost} {τ : List MachineEvent} {vs : List VisEntry}
    (h : List.Forall₂ (EventMatchesEntry i r S g) τ vs) :
    callCount vs = (τ.filter fun e => eventKind e == .recv || eventKind e == .pt).length := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ hm _ ih =>
    unfold callCount at ih ⊢; simp only [List.filter_cons, hm.1]; split <;> simp [ih]

private theorem callStarts_coinSplit_send {pt c w : HwBytes} {b : List MachineEvent}
    (hc : CoinSplit [.pt pt, .rng c, .send w] b) :
    (b.filter fun e => eventKind e == .recv || eventKind e == .pt).length = 1 := by
  obtain ⟨pieces, _, _, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc
  have hrng : (pieces.map MachineEvent.rng).filter
      (fun e => eventKind e == .recv || eventKind e == .pt) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he; obtain ⟨_, _, rfl⟩ := List.mem_map.mp he; intro h; cases h
  simp only [List.filter_cons, List.filter_append, hrng, List.nil_append]; rfl

private theorem callCount_take43_eq_four {i : ExternInterpretation} {r : Records}
    {S : Sem} {g : Ghost} {ms₄₃ pre₄ : List Move} {b1 b2 : List MachineEvent}
    (hc1 : CoinSplit [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] b1)
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hmp₄₃ : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₃ (((seg 0 35 ++ b1) ++ b2) ++ seg 40 3))
    (hpre₄ : MovesFrom InvisibleNoEffect (runTraceMoves r ms₄₃) pre₄) :
    callCount (runVis r (ms₄₃ ++ pre₄)) = 4 := by
  have hvis_eq : runVis r (ms₄₃ ++ pre₄) = runVis r ms₄₃ := by
    unfold runVis runTraceMoves at *
    rw [← List.cons_append, runMoves_append_snd,
      PtPrefixInv38.runMoves_snd_of_movesFrom_invisibleNoEffect hpre₄, List.append_nil]
  rw [hvis_eq, callCount_eq_callStarts_length hmp₄₃.2.2]
  simp only [List.filter_append, List.length_append]
  have h0 : ((seg 0 35).filter (fun e => eventKind e == .recv || eventKind e == .pt)).length = 1 := rfl
  have h3 : ((seg 40 3).filter (fun e => eventKind e == .recv || eventKind e == .pt)).length = 1 := rfl
  rw [h0, callStarts_coinSplit_send hc1, callStarts_coinSplit_send hc2, h3]

private theorem roleFaithful_prefix {r : Records} {P Q : List Move}
    (h : RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who (P ++ Q)) :
    RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who P := fun idx m p hk hp => by
  have hlt : idx < _ := (List.getElem?_eq_some_iff.mp hk).1
  simpa [List.take_append_of_le_length (Nat.le_of_lt hlt)] using
    h idx m p (by rwa [List.getElem?_append_left hlt]) hp

private theorem tr4_at_cases {b_bob : Participant} {r : Records}
    {stB st2 st1 st0 st5 : DY.Libsignal.TripleRatchet.TRState} {me5 : Participant}
    {sIdx jB j2 j1 j0 : Nat}
    (h : (if sIdx = jB then some (TRStE b_bob stB)
          else if sIdx = j2 then some (TRStE r.alice st2)
          else if sIdx = j1 then some (TRStE r.alice st1)
          else if sIdx = j0 then some (TRStE r.alice st0) else none) = some (TRStE me5 st5)) :
    st5 = stB ∨ st5 = st2 ∨ st5 = st1 ∨ st5 = st0 := by
  split at h
  · injection h with he; injection he with he'; injection he' with _ hst; exact .inl hst.symm
  · split at h
    · injection h with he; injection he with he'; injection he' with _ hst; exact .inr (.inl hst.symm)
    · split at h
      · injection h with he; injection he with he'; injection he' with _ hst
        exact .inr (.inr (.inl hst.symm))
      · split at h
        · injection h with he; injection he with he'; injection he' with _ hst
          exact .inr (.inr (.inr hst.symm))
        · cases h

private theorem decomp81_call45_pin {i : ExternInterpretation} {W : CliHooks} {r : Records}
    {S : Sem} {g : Ghost} {ms ms₄₃ pre₄ mid₅ post₅ : List Move} {m₄ : Move}
    {me₅ : Participant} {sIdx₅ cl₅ e₅ c₅ : Nat} {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace}
    {b1 b2 b5 : List MachineEvent} {cl₁ e₁ c₁ cl₂ : Nat}
    {b_bob a_bob : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {o₁ : DY.Libsignal.PQXDH.AliceHandshakeOut} {stA₁ : DY.Libsignal.TripleRatchet.TRState}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hrf : RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who ms)
    (hc1 : CoinSplit [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] b1)
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hc5 : CoinSplit [.pt (ptAt 78), .rng (rngAt 79), .send (sendAt 80)] b5)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms
      (((((seg 0 35 ++ b1) ++ b2) ++ seg 40 3) ++ seg 43 35) ++ b5))
    (hmp₄₃ : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₄₃ (((seg 0 35 ++ b1) ++ b2) ++ seg 40 3))
    (hms : ms = ms₄₃ ++ pre₄ ++ m₄ :: mid₅ ++
      Move.encrypt me₅ sIdx₅ cl₅ (tr₅.length + 2) (some (e₅, c₅)) :: post₅)
    (htr₄_raw : tr₄ = (runMoves pre₄ (runTraceMoves r ms₄₃)).1)
    (htr₅ : tr₅ = (runMoves mid₅ (m₄.next tr₄)).1)
    (hs₄ : m₄.isSetup = false) (ha₄ : m₄.Anchored tr₄)
    (hpre₄ : MovesFrom InvisibleNoEffect (runTraceMoves r ms₄₃) pre₄)
    (hmid₅ : MovesFrom InvisibleNoEffect (m₄.next tr₄) mid₅)
    (hls₅ : lastSent tr₅ ((Move.encrypt me₅ sIdx₅ cl₅ (tr₅.length + 2) (some (e₅, c₅))).next tr₅) ≠ none)
    (hm₄ : List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 43) :: rs4) (m₄.vis tr₄))
    (hm₅_vis : List.Forall₂ (EventMatchesEntry i r S g) b5
      (encVis tr₅ ((Move.encrypt me₅ sIdx₅ cl₅ (tr₅.length + 2) (some (e₅, c₅))).next tr₅)
        (some (e₅, c₅)) true))
    (w_bob : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx)
    (hstA₁ : stA₁ = CompPrefixInvBundle.aliceStartState tr₁ r.bob o₁)
    (hsm₁ : CompRPreKeyWire.SendMatchesMoves i r S g (sendAt 37)
      (received tr₂ [e₁, c₁] ++ [encOut tr₂ stA₁ cl₁ (tr₂.length + 2)]))
    (hγ_rng41 : gamma i S g (randTerm tr_bob.length 32) = rngAt 41)
    (hat_tr₄ : ∀ j : Nat, (tr₄.at? j : Option TRStEntry) =
      if j = (bobStartTr tr_bob b_bob a_bob w_bob).length - 1
      then some (TRStE b_bob (bobFinalSt tr_bob a_bob w_bob))
      else if j = tr₃.length + 5 then some (TRStE r.alice (encSt tr₃ (encSt tr₂ stA₁ cl₁) cl₂))
      else if j = tr₂.length + 5 then some (TRStE r.alice (encSt tr₂ stA₁ cl₁))
      else if j = tr₁.length + 8 then some (TRStE r.alice stA₁) else none)
    (hpq4 : ∀ j : Nat, (tr₄.at? j : Option PQXDHStEntry) =
      ((setupTrace r).at? j : Option PQXDHStEntry)) :
    let o₂ := aliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    let stA₂ := CompPrefixInvBundle.aliceStartState tr₄ r.bob o₂
    ∃ (hb₄ : DY.Libsignal.PQXDH.BundleHandles) (sh₄ : Nat),
      m₄ = Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄ ∧
      me₅ = r.alice ∧ sIdx₅ = tr₄.length + 8 ∧
      (Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄).next tr₄ =
        CompPrefixInvBundle.aliceStartTrOfOut tr₄ r.alice r.bob o₂ ∧
      (Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) (some (e₅, c₅))).next tr₅ =
        encNextTr tr₅ r.alice (tr₄.length + 8) stA₂ cl₅ (tr₅.length + 2) ∧
      NetMsgAt o₂.ek (tr₄.length + 3) tr₅ ∧ NetMsgAt o₂.ct (tr₄.length + 4) tr₅ ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 43) :: rs4)
        (aliceVis tr₄ ((Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄).next tr₄) hb₄) ∧
      CompRPreKeyWire.SendMatchesMoves i r S g (sendAt 80)
        (received tr₅ [e₅, c₅] ++ [encOut tr₅ stA₂ cl₅ (tr₅.length + 2)]) := by
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  obtain ⟨st₅, hat₅, hns₅_max⟩ := encrypt_state_of_lastSent_ne_none hls₅
  have hE₅ := encrypt_next_eq_encNextTr_of_ownSalt (cl := cl₅) (wrap := some (e₅, c₅)) hat₅ hns₅_max rfl
  have hls₅' := encrypt_lastSent_eq_some_encOut (cl := cl₅) (wrap := some (e₅, c₅)) hat₅ hns₅_max rfl
  have hsm₅ := CliCoinSplit.sendMatches_of_encVis_split hc5 hls₅' hm₅_vis
  have hnot_tr₄ : (tr₄.at? sIdx₅ : Option TRStEntry) ≠ some (TRStE me₅ st₅) := fun htr₄_at =>
    not_tr4_state_for_call5'_real hfit.1.2.2 w_bob hstA₁ hsm₁ hγ_rng41
      (tr4_at_cases (hat_tr₄ sIdx₅ ▸ htr₄_at)) hsm₅
  have hneff : ¬ NoSessionEffect tr₄ m₄ := fun heff => hnot_tr₄ <| by
    rw [← hat₅, htr₅, at?_trSt_of_movesFrom_invisibleNoEffect hmid₅, at?_trSt_of_noSessionEffect heff]
  obtain ⟨a₄, b₄, idS₄, regB₄, hb₄, sh₄, rfl, _, hdone₄, hm₄_vis⟩ :=
    CompPrefixInvStruct.invert_ini_move_of_not_noSessionEffect hs₄ ha₄ hm₄ rs4_length rs4_kind hneff
  have ha₄_alice : a₄ = r.alice := by
    have hms_split₄ : ms = (ms₄₃ ++ pre₄) ++
        Move.aliceStart a₄ b₄ idS₄ regB₄ hb₄ sh₄ ::
          (mid₅ ++ Move.encrypt me₅ sIdx₅ cl₅ (tr₅.length + 2) (some (e₅, c₅)) :: post₅) := by
      rw [hms]; simp only [List.append_assoc, List.cons_append]
    exact roleFaithful_aliceStart_eq hfit.2.2.1 (hms_split₄ ▸ hrf)
      (Or.inr (callCount_take43_eq_four hc1 hc2 hmp₄₃ hpre₄))
  have htr₄_run : tr₄ = runTraceMoves r (ms₄₃ ++ pre₄) := by
    rw [htr₄_raw, ← CompPrefixInvStruct.runTrace_append r ms₄₃ pre₄]
  have ⟨_, hns_pre₄, hreach_pre₄, hnb_pre₄, hnoleak_pre₄⟩ :=
    NoFull.prefix_clean_hyps_of_matchedPrefix (ms₁ := ms₄₃ ++ pre₄)
      (ms₂ := Move.aliceStart a₄ b₄ idS₄ regB₄ hb₄ sh₄ :: mid₅ ++
        Move.encrypt me₅ sIdx₅ cl₅ (tr₅.length + 2) (some (e₅, c₅)) :: post₅)
      hmp hnb (split81_no_leak hc1 hc2 hc5)
      (by rw [hms]; simp only [List.append_assoc, List.cons_append])
  obtain ⟨rfl, rfl, _, _, ikA₄, hid₄, hnext₄⟩ :=
    pia_bundle_inv_of_reachable hNe htr₄_run hns_pre₄ hreach_pre₄ hnoleak_pre₄ hnb_pre₄
      hpq4 hdone₄ hm₄_vis wireAt43_byte4
  have hat_tr₅ : (tr₅.at? sIdx₅ : Option TRStEntry) =
      if sIdx₅ = tr₄.length + 8
      then some (TRStE a₄ (iniAliceStartState tr₄ r.bob
        (iniAliceOut tr₄ ikA₄ (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)))
      else (tr₄.at? sIdx₅ : Option TRStEntry) := by
    rw [htr₅, at?_trSt_of_movesFrom_invisibleNoEffect hmid₅, hnext₄, at?_trSt_iniAliceStartTr]
  have hsIdx₅_pin : sIdx₅ = tr₄.length + 8 ∧ me₅ = a₄ ∧
      st₅ = iniAliceStartState tr₄ r.bob
        (iniAliceOut tr₄ ikA₄ (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [hat₅] at hat_tr₅
    split at hat_tr₅ <;> rename_i hsIdx_eq
    · injection hat_tr₅ with he; injection he with he'; injection he' with hme hst
      exact ⟨hsIdx_eq, hme, hst⟩
    · exact absurd hat_tr₅.symm hnot_tr₄
  rcases hsIdx₅_pin with ⟨rfl, rfl, rfl⟩
  rcases hid₄ with ⟨rfl, _, rfl⟩ | ⟨_, ha₄_bob, _⟩
  · subst ha₄_alice
    let o₂ := aliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    let stA₂ := CompPrefixInvBundle.aliceStartState tr₄ r.bob o₂
    have hnext₄' : (Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄).next tr₄ =
        CompPrefixInvBundle.aliceStartTrOfOut tr₄ r.alice r.bob o₂ := by
      rw [← a_tr_eq]; dsimp only [o₂]; rw [← a_out_eq]; exact hnext₄
    have hstA₂_eq : iniAliceStartState tr₄ r.bob
        (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) =
        stA₂ := by rw [a_st_eq, a_out_eq]
    rw [hstA₂_eq] at hE₅ hsm₅
    have hle_m₄ : (Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄).next tr₄ ≤ tr₅ := by
      rw [htr₅]; exact CompPrefixInvEnc.runMoves_le mid₅ _
    exact ⟨hb₄, sh₄, rfl, rfl, rfl, hnext₄', hE₅,
      NetMsgAt.mono hle_m₄ (by rw [hnext₄', ← a_tr_eq]; exact netMsgAt_ek_iniAliceStartTr tr₄ r.alice r.bob o₂),
      NetMsgAt.mono hle_m₄ (by rw [hnext₄', ← a_tr_eq]; exact netMsgAt_ct_iniAliceStartTr tr₄ r.alice r.bob o₂),
      hm₄_vis, hsm₅⟩
  · exact False.elim (hNe (ha₄_alice.symm.trans ha₄_bob))

theorem decomp81_full_real {i : ExternInterpretation} {W : CliHooks} {r : Records}
    {S : Sem} {g : Ghost} {ms : List Move} {b1 b2 b5 : List MachineEvent}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hrf : RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who ms)
    (hc1 : CoinSplit [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] b1)
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hc5 : CoinSplit [.pt (ptAt 78), .rng (rngAt 79), .send (sendAt 80)] b5)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms
      (((((seg 0 35 ++ b1) ++ b2) ++ seg 40 3) ++ seg 43 35) ++ b5)) :
    ∃ (pre₀ mid₁ mid₂ mid₃ mid₄ mid₅ post₅ : List Move)
      (hb₀ hb₄ : DY.Libsignal.PQXDH.BundleHandles)
      (sh₀ sh₄ cl₁ e₁ c₁ cl₂ e₂ c₂ cl₅ e₅ c₅ : Nat)
      (b_bob a_bob : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regIdxA : Nat)
      (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (sh_bob : Nat)
      (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace)
      (w_bob : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx)
      (o₁ o₂ : DY.Libsignal.PQXDH.AliceHandshakeOut)
      (stA₁ stA₂ : DY.Libsignal.TripleRatchet.TRState),
      let m₀ := Move.aliceStart r.alice r.bob 4 6 hb₀ sh₀
      let m₁ := Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))
      let m₂ := Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (e₂, c₂))
      let m₃ := Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob
      let m₄ := Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄
      let m₅ := Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) (some (e₅, c₅))
      tr₁ = (runMoves pre₀ (setupTrace r)).1 ∧
      o₁ = aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none ∧
      stA₁ = CompPrefixInvBundle.aliceStartState tr₁ r.bob o₁ ∧
      tr₂ = (runMoves mid₁ (m₀.next tr₁)).1 ∧
      tr₃ = (runMoves mid₂ (m₁.next tr₂)).1 ∧
      tr_bob = (runMoves mid₃ (m₂.next tr₃)).1 ∧
      tr₄ = (runMoves mid₄ (m₃.next tr_bob)).1 ∧
      o₂ = aliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none ∧
      stA₂ = CompPrefixInvBundle.aliceStartState tr₄ r.bob o₂ ∧
      tr₅ = (runMoves mid₅ (m₄.next tr₄)).1 ∧
      ms = pre₀ ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅ ++ m₅ :: post₅ ∧
      m₀.next tr₁ = CompPrefixInvBundle.aliceStartTrOfOut tr₁ r.alice r.bob o₁ ∧
      m₁.next tr₂ = encNextTr tr₂ r.alice (tr₁.length + 8) stA₁ cl₁ (tr₂.length + 2) ∧
      m₂.next tr₃ = encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2) ∧
      m₃.next tr_bob = bobStartTr tr_bob b_bob a_bob w_bob ∧
      m₄.next tr₄ = CompPrefixInvBundle.aliceStartTrOfOut tr₄ r.alice r.bob o₂ ∧
      m₅.next tr₅ = encNextTr tr₅ r.alice (tr₄.length + 8) stA₂ cl₅ (tr₅.length + 2) ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre₀ ∧
      MovesFrom InvisibleNoEffect (m₀.next tr₁) mid₁ ∧
      MovesFrom InvisibleNoEffect (m₁.next tr₂) mid₂ ∧
      MovesFrom InvisibleNoEffect (m₂.next tr₃) mid₃ ∧
      MovesFrom InvisibleNoEffect (m₃.next tr_bob) mid₄ ∧
      MovesFrom InvisibleNoEffect (m₄.next tr₄) mid₅ ∧
      MovesFrom InvisibleNoEffect (m₅.next tr₅) post₅ ∧
      NetMsgAt o₁.ek (tr₁.length + 3) tr₂ ∧ NetMsgAt o₁.ct (tr₁.length + 4) tr₂ ∧
      NetMsgAt o₂.ek (tr₄.length + 3) tr₅ ∧ NetMsgAt o₂.ct (tr₄.length + 4) tr₅ ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 0) :: rs0) (aliceVis tr₁ (m₀.next tr₁) hb₀) ∧
      List.Forall₂ (EventMatchesEntry i r S g) b1
        (encVis tr₂ (encNextTr tr₂ r.alice (tr₁.length + 8) stA₁ cl₁ (tr₂.length + 2)) (some (e₁, c₁)) true) ∧
      List.Forall₂ (EventMatchesEntry i r S g) b2
        (encVis tr₃ (encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2)) (some (e₂, c₂)) true) ∧
      List.Forall₂ (EventMatchesEntry i r S g) [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)]
        (m₃.vis tr_bob) ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv (wireAt 43) :: rs4) (aliceVis tr₄ (m₄.next tr₄) hb₄) ∧
      List.Forall₂ (EventMatchesEntry i r S g) b5
        (encVis tr₅ (encNextTr tr₅ r.alice (tr₄.length + 8) stA₂ cl₅ (tr₅.length + 2)) (some (e₅, c₅)) true) ∧
      CompRPreKeyWire.SendMatchesMoves i r S g (sendAt 37)
        (received tr₂ [e₁, c₁] ++ [encOut tr₂ stA₁ cl₁ (tr₂.length + 2)]) ∧
      CompRPreKeyWire.SendMatchesMoves i r S g (wireAt 40)
        (received tr₃ [e₂, c₂] ++ [encOut tr₃ (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2)]) ∧
      CompRPreKeyWire.SendMatchesMoves i r S g (sendAt 80)
        (received tr₅ [e₅, c₅] ++ [encOut tr₅ stA₂ cl₅ (tr₅.length + 2)]) := by
  have hown : ownSaltsFrom (setupTrace r) ms = true := hmp.2.1.2.2.2.2.1
  obtain ⟨ms₄₃, pre₄, mid₅, post₅, m₄, me₅, sIdx₅, cl₅, pq₅, e₅, c₅, tr₄, tr₅,
    hms, hmp₄₃, htr₄_raw, htr₅, hs₄, ha₄, hpre₄, hmid₅, hpost₅, hls₅, hm₄, hm₅_vis⟩ :=
    decomp45_raw_real hc5 hmp
  obtain ⟨ms₄₀, pre₃, post₃, b_bob, a_bob, kh, regIdxA, mh, pqIdx, spqrMsgIdx, sh_bob, tr_bob, w_bob,
    hms₄₃, hmp₄₀, htr_bob_eq, hpre₃, hpost₃, hnext_bob, hγ_rng41, hm₃_vis⟩ :=
    decomp43_step_real hc1 hc2 hmp₄₃
  have hrf₄₀ : RoleFaithful r Witnesses.Cheval26WeakStateIdx1.who ms₄₀ :=
    roleFaithful_prefix (roleFaithful_prefix (by rw [← List.append_assoc, ← List.append_assoc, ← hms]; exact hrf)
      |> fun h => by rw [← List.append_assoc, ← hms₄₃]; exact h)
  have hnb₄₃ : CompSetupSecrecy.NoBrk r ms₄₃ :=
    CompRX0Top.noBrk_append_left (by rw [← List.append_assoc, ← List.append_assoc, ← hms]; exact hnb)
  have hnb₄₀ : CompSetupSecrecy.NoBrk r ms₄₀ :=
    CompRX0Top.noBrk_append_left (by rw [← List.append_assoc, ← hms₄₃]; exact hnb₄₃)
  obtain ⟨pre₀, mid₁, mid₂, post₂, hb₀, sh₀, cl₁, e₁, c₁, cl₂, e₂, c₂, tr₁, tr₂, tr₃, o₁, stA₁,
    htr₁, ho₁, hstA₁, htr₂, htr₃, hms₄₀, hm₀, hE₁, hE₂, hpre₀, hmid₁, hmid₂, hpost₂,
    hek₁, hct₁, hvis₀, hvis₁, hvis₂, hsm₁, hsm₂⟩ :=
    decomp40_full_real hfit hnb₄₀ hrf₄₀ hc1 hc2 hmp₄₀
  set m₀ := Move.aliceStart r.alice r.bob 4 6 hb₀ sh₀
  set m₁ := Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))
  set m₂ := Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (e₂, c₂))
  set m₃ := Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx sh_bob
  let mid₃ := post₂ ++ pre₃; let mid₄ := post₃ ++ pre₄
  have hrun_ms₄₀ : runTraceMoves r ms₄₀ = (runMoves post₂ (m₂.next tr₃)).1 := by
    rw [hms₄₀, xpl_runTrace_eq]
    simp only [List.append_assoc, List.cons_append, runMoves_append_fst, runMoves_cons_fst₀,
      ← htr₁, ← htr₂, ← htr₃]
  have htr_bob : tr_bob = (runMoves mid₃ (m₂.next tr₃)).1 := by
    rw [htr_bob_eq, hrun_ms₄₀, runMoves_append_fst]
  have hmid₃ : MovesFrom InvisibleNoEffect (m₂.next tr₃) mid₃ := by
    rw [movesFrom_append, ← hrun_ms₄₀]; exact ⟨hpost₂, hpre₃⟩
  have hrun_ms₄₃ : runTraceMoves r ms₄₃ = (runMoves post₃ (m₃.next tr_bob)).1 := by
    rw [hms₄₃, xpl_runTrace_eq]
    simp only [List.append_assoc, runMoves_append_fst, runMoves_cons_fst₀,
      ← xpl_runTrace_eq r ms₄₀, ← htr_bob_eq]
  have htr₄ : tr₄ = (runMoves mid₄ (m₃.next tr_bob)).1 := by
    rw [htr₄_raw, hrun_ms₄₃, runMoves_append_fst]
  have hmid₄ : MovesFrom InvisibleNoEffect (m₃.next tr_bob) mid₄ := by
    rw [movesFrom_append, ← hrun_ms₄₃]; exact ⟨hpost₃, hpre₄⟩
  have htr₅_run : (runMoves (ms₄₃ ++ pre₄ ++ m₄ :: mid₅) (setupTrace r)).1 = tr₅ := by
    rw [htr₅, htr₄_raw, List.append_assoc, runMoves_append_fst, runMoves_append_fst,
      ← xpl_runTrace_eq r ms₄₃, runMoves_cons_fst₀]
  have hpq₅ : pq₅ = tr₅.length + 2 := by
    rw [← htr₅_run]; exact pq_eq_of_ownSaltsFrom_split (post := post₅) hown hms
  subst hpq₅
  have hms_P₄ : ms = (pre₀ ++ (m₀ :: (mid₁ ++ (m₁ :: (mid₂ ++ (m₂ :: (mid₃ ++ (m₃ :: mid₄)))))))) ++
      (m₄ :: mid₅ ++ Move.encrypt me₅ sIdx₅ cl₅ (tr₅.length + 2) (some (e₅, c₅)) :: post₅) := by
    rw [hms, hms₄₃, hms₄₀]; simp only [mid₃, mid₄, List.append_assoc, List.cons_append]
  obtain ⟨hs_P₄, ha_P₄⟩ := prefix_hyps_of_modelRun hmp.2.1 hms_P₄
  have hat_tr₄ := at?_trSt_tr4_of_chain w_bob htr₁ hstA₁ htr₂ htr₃ htr_bob htr₄ hm₀ hE₁ hE₂ hnext_bob
    hpre₀ hmid₁ hmid₂ hmid₃ hmid₄
  have hpq4 := at?_pqSt_tr4_of_chain w_bob hs_P₄ ha_P₄ htr₁ htr₂ htr₃ htr_bob htr₄ hm₀ hE₁ hE₂ hnext_bob
    hpre₀ hmid₁ hmid₂ hmid₃ hmid₄
  obtain ⟨hb₄, sh₄, rfl, rfl, rfl, hnext₄', hE₅, hek₂, hct₂, hm₄_vis, hsm₅⟩ :=
    decomp81_call45_pin hfit hnb hrf hc1 hc2 hc5 hmp hmp₄₃ hms htr₄_raw htr₅ hs₄ ha₄ hpre₄ hmid₅
      hls₅ hm₄ hm₅_vis w_bob hstA₁ hsm₁ hγ_rng41 hat_tr₄ hpq4
  have hms_all : ms = pre₀ ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: mid₃ ++ m₃ :: mid₄ ++
      Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄ :: mid₅ ++
      Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) (some (e₅, c₅)) :: post₅ := by
    rw [hms, hms₄₃, hms₄₀]; simp only [mid₃, mid₄, List.append_assoc, List.cons_append]
  exact ⟨pre₀, mid₁, mid₂, mid₃, mid₄, mid₅, post₅, hb₀, hb₄, sh₀, sh₄, cl₁, e₁, c₁, cl₂, e₂, c₂,
    cl₅, e₅, c₅, b_bob, a_bob, kh, regIdxA, mh, pqIdx, spqrMsgIdx, sh_bob,
    tr₁, tr₂, tr₃, tr_bob, tr₄, tr₅, w_bob, o₁, _, stA₁, _,
    htr₁, ho₁, hstA₁, htr₂, htr₃, htr_bob, htr₄, rfl, rfl, htr₅, hms_all,
    hm₀, hE₁, hE₂, hnext_bob, hnext₄', hE₅,
    hpre₀, hmid₁, hmid₂, hmid₃, hmid₄, hmid₅, hpost₅,
    hek₁, hct₁, hek₂, hct₂, hvis₀, hvis₁, hvis₂, hm₃_vis, hm₄_vis, hE₅ ▸ hm₅_vis,
    hsm₁, hsm₂, hsm₅⟩

/-! ## 2. `{i}`-Polymorphic Call-3 `bobStart` Pinning (Including `mh.ct` Pin for `C2`) -/

theorem bobStart_call3_pin_real {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {pre₀ mid₁ mid₂ mid₃ ms_bob : List Move} {tr₁ tr₂ tr₃ tr_bob : ExecTrace}
    {hb₁ : DY.Libsignal.PQXDH.BundleHandles} {sh₁ s₁ cl₁ s₂ cl₂ : Nat}
    {w₁ w₂ : Option (Nat × Nat)} {b_bob a_bob : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx₂ : UInt32} {sh_bob : Nat}
    (hNe : r.alice ≠ r.bob) (htr₁ : tr₁ = (runMoves pre₀ (setupTrace r)).1)
    (hpre₀ : MovesFrom InvisibleNoEffect (setupTrace r) pre₀)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁).next tr₁ =
      iniAliceStartTr tr₁ r.alice r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    (htr₂ : tr₂ = (runMoves mid₁ ((Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁).next tr₁)).1)
    (hmid₁ : MovesFrom InvisibleNoEffect ((Move.aliceStart r.alice r.bob 4 6 hb₁ sh₁).next tr₁) mid₁)
    (hm₁ : (Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w₁).next tr₂ =
      encNextTr tr₂ r.alice s₁
        (iniAliceStartState tr₁ r.bob
          (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
        cl₁ (tr₂.length + 2))
    (htr₃ : tr₃ = (runMoves mid₂ ((Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w₁).next tr₂)).1)
    (hmid₂ : MovesFrom InvisibleNoEffect ((Move.encrypt r.alice s₁ cl₁ (tr₂.length + 2) w₁).next tr₂) mid₂)
    (hm₂ : (Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w₂).next tr₃ =
      encNextTr tr₃ r.alice s₂
        (encSt tr₂ (iniAliceStartState tr₁ r.bob
          (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁)
        cl₂ (tr₃.length + 2))
    (htr_bob : tr_bob = (runMoves mid₃ ((Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w₂).next tr₃)).1)
    (hmid₃ : MovesFrom InvisibleNoEffect ((Move.encrypt r.alice s₂ cl₂ (tr₃.length + 2) w₂).next tr₃) mid₃)
    (htr_bob_run : runTraceMoves r ms_bob = tr_bob)
    (hns_bob : ∀ m ∈ ms_bob, m.isSetup = false)
    (hreach_bob : (runTraceMoves r ms_bob).Reachable DY.Libsignal.Composed.reachability)
    (hnb_bob : CompSetupSecrecy.NoBrk r ms_bob)
    (hnoleak_bob : ∀ v ∈ runVis r ms_bob, v.kind ≠ .leak)
    (hm₃_vis : List.Forall₂ (EventMatchesEntry i r S g)
      [.recv (wireAt 40), .rng (rngAt 41), .accept (acceptAt 42)]
      ((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx₂ sh_bob).vis tr_bob)) :
    let o₁ := iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    let stA₁ := iniAliceStartState tr₁ r.bob o₁
    let stA₁' := encSt tr₂ stA₁ cl₁
    ∃ spqr₂' : DY.Bytes,
      (∀ j : Nat,
        (((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx₂ sh_bob).next tr_bob).at? j : Option TRStEntry) =
          if j = ((Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx₂ sh_bob).next tr_bob).length - 1
          then some (TRStE r.bob (bobSt81 r o₁ tr_bob (DY.DiffieHellman.dhPk stA₁.dhs) spqr₂' 1))
          else (tr_bob.at? j : Option TRStEntry)) ∧
      gamma i S g (randTerm tr_bob.length 32) = bobRng41Bytes ∧
      (DY.Spqr.spqrRecv (DY.Spqr.spqrInit o₁.keys.pqr DY.Libsignal.TripleRatchet.spqrB2A)
        (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.2 spqrMsgIdx₂).map Prod.fst = some spqr₂' ∧
      tr_bob.getMessageSentAt mh.ct = some o₁.ct := by
  dsimp only
  obtain ⟨o₁, ho₁⟩ : ∃ o₁, o₁ = iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none := ⟨_, rfl⟩
  obtain ⟨stA₁, hstA₁⟩ : ∃ stA₁, stA₁ = iniAliceStartState tr₁ r.bob o₁ := ⟨_, rfl⟩
  obtain ⟨stA₁', hstA₁'⟩ : ∃ stA₁', stA₁' = encSt tr₂ stA₁ cl₁ := ⟨_, rfl⟩
  rw [← ho₁] at hm₀ hm₁ hm₂ ⊢; rw [← hstA₁] at hm₁ hm₂ ⊢; rw [← hstA₁'] at hm₂ ⊢
  obtain ⟨p40, hp40⟩ := wireAt40_parses
  obtain ⟨w_bob, -, hγ_raw⟩ := NoFull.bobStartOk_of_rpk_forall2 hp40 hm₃_vis
  have hsent_mac : ∃ t me peer dhs ns m_pt,
      t + 6 < tr_bob.length ∧
      tr_bob.EventLoggedAt (DY.Libsignal.TripleRatchet.TREvent.Sent me peer dhs ns m_pt) (t + 3) ∧
      Symbolic.Swarm.COMPOSED.CompInv.NetAt tr_bob w_bob.raw (t + 6) ∧
      Symbolic.Swarm.COMPOSED.CompInv.AliceMatch tr_bob w_bob.ikAPk (DY.DiffieHellman.dhPk w_bob.ikB)
        (DY.PQKem.kemPk w_bob.pqsk) w_bob.ek w_bob.ct w_bob.keys t := by
    cases htr_bob_run
    exact BobStartOk.sentMac_of_no_leak hNe hns_bob hreach_bob hnb_bob hnoleak_bob w_bob
  have hS : Symbolic.Swarm.COMPOSED.CompInv.SPKAt (runTraceMoves r ms_bob) b_bob w_bob.spk :=
    (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable _ hreach_bob).stOK b_bob
      { kind := .signedPrekey, sk := w_bob.spk } kh.spk (htr_bob_run.symm ▸ w_bob.hspk)
  obtain ⟨hb_bob, hspk_eq, _⟩ := CompSetupSecrecy.spkAt_eq_of_no_setup hNe hns_bob hS
  obtain ⟨t, me, peer, dhs, ns, m_pt, _, hsent_ev, hnet_raw, j, a', b', spk', opk', _, hAlice_ev⟩ := hsent_mac
  have htr₂' : tr₂ = (runMoves mid₁ (iniAliceStartTr tr₁ r.alice r.bob o₁)).1 := by rw [← hm₀]; exact htr₂
  have hmid₁' : MovesFrom InvisibleNoEffect (iniAliceStartTr tr₁ r.alice r.bob o₁) mid₁ := by
    rw [← hm₀]; exact hmid₁
  obtain ⟨_, _, _, hikA_eq, hikB_eq, _, _, _, _, hct_eq, hkeys_eq⟩ :=
    aliceDone_tr_bob_pin hNe htr₁ hpre₀ htr₂' hmid₁' (hstA₁ ▸ hm₁) htr₃ hmid₂ (hstA₁ ▸ hstA₁' ▸ hm₂)
      htr_bob hmid₃ hAlice_ev
  have hikA_pub : o₁.ikA = setupPublic r 0 := by
    rw [ho₁]; dsimp only [iniAliceOut]
    rw [CompSetupSecrecy.setupSecret_0 hNe, CompSetupSecrecy.setupPublic_0 hNe]
  have hikB_pub : o₁.ikB = setupPublic r 2 := by rw [ho₁]; rfl
  have ha_bob : a_bob = r.alice := by
    have hreg_run : (runTraceMoves r ms_bob).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.IdentityRegistered a_bob w_bob.ikAPk w_bob.vkA w_bob.honest) regIdxA := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent), htr_bob_run]
      exact w_bob.hreg
    rcases CompPrefixInvBundle.setupTrace_eventLoggedAt_identityRegistered hNe
        (CompSetupSecrecy.noNewNonMovePQEv_runTrace r ms_bob hns_bob _ regIdxA rfl hreg_run) with
      ⟨_, ha_eq, _, _, _⟩ | ⟨_, _, hik_bob, _, _⟩
    · exact ha_eq
    · exfalso
      have h02 : setupPublic r 0 = setupPublic r 2 := by rw [← hikA_pub, ← hikA_eq, hik_bob]
      rw [CompSetupSecrecy.setupPublic_0 hNe, CompSetupSecrecy.setupPublic_2 hNe] at h02
      exact nomatch (CompTrace.mkRand_inj (Symbolic.Swarm.COMPOSED.CompTermAlgebra.dhPk_inj h02)).1
  have hget_sent : tr_bob.getEventAt DY.Libsignal.TripleRatchet.TREvent (t + 3) =
      some (DY.Libsignal.TripleRatchet.TREvent.Sent me peer dhs ns m_pt) := by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getEventAt_eq_at?,
      (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_iff_at? _ _ _ _).mp hsent_ev]
  obtain ⟨raw', _, hnet_raw', hraw'_cases⟩ :=
    allSentNet_tr_bob htr₂' hmid₁' (hstA₁ ▸ hm₁) htr₃ hmid₂ (hstA₁ ▸ hstA₁' ▸ hm₂) htr_bob hmid₃
      (t + 3) _ (by omega) hget_sent rfl
  rw [← hstA₁, ← hstA₁'] at hraw'_cases
  have hraw_eq_raw' : w_bob.raw = raw' := by
    unfold Symbolic.Swarm.COMPOSED.CompInv.NetAt at hnet_raw hnet_raw'
    rw [show t + 3 + 3 = t + 6 by omega, hnet_raw] at hnet_raw'; cases hnet_raw'; rfl
  have hraw_eq : w_bob.raw = encOut tr₃ stA₁' cl₂ (tr₃.length + 2) := by
    rw [← hraw_eq_raw'] at hraw'_cases
    rcases hraw'_cases with hraw₁ | hraw₂
    · exfalso; rw [hraw₁] at hγ_raw
      exact not_gamma_encOut_ns0_at1_gen i S g tr₂ stA₁ cl₁ (tr₂.length + 2) p40
        (by rw [hstA₁]; rfl) (by rw [hstA₁]; rfl) hγ_raw (wireAt40_canon hp40)
    · exact hraw₂
  have hmsg_eq : w_bob.msg = CompRFaithfulInner.encParsedMsg tr₃ stA₁' cl₂ (tr₃.length + 2) := by
    have hp := w_bob.hparse
    rw [hraw_eq, ← WsIdx1Prefix40Enum.census_encOut_eq, CompRFaithfulInner.parseTrSignalMsg_encOut] at hp
    exact (Option.some.inj hp).symm
  have hcnt1 : w_bob.msg.counter = 1 := by rw [hmsg_eq, hstA₁', hstA₁]; rfl
  have hrk_eq : w_bob.msg.ratchetKey = DY.DiffieHellman.dhPk stA₁.dhs := by rw [hmsg_eq, hstA₁', hstA₁]; rfl
  have hpq_eq : w_bob.msg.pqRatchet = (DY.Spqr.spqrSend stA₁'.spqr (randTerm (tr₃.length + 1) cl₂)).2.2 := by
    rw [hmsg_eq]; rfl
  have hnext_bob := bobStart_next_eq (sh := sh_bob) w_bob
  have hc'_eq : w_bob.c' =
      { ratchetKey := w_bob.msg.ratchetKey,
        chainKey := (DY.Libsignal.TripleRatchet.kdfCk
          (DY.Libsignal.TripleRatchet.chainKeyAt
            (DY.Libsignal.TripleRatchet.createChain o₁.keys.rk w_bob.msg.ratchetKey (setupSecret r 2)).2
            (1 : UInt32).toNat)).1,
        index := (1 : UInt32) + 1, rIdx := 2 } := by
    have hc := w_bob.hcons; rw [hcnt1, hkeys_eq, hspk_eq] at hc
    unfold DY.Libsignal.TripleRatchet.consumeMessageKey at hc
    split at hc
    · cases hc
    · split at hc
      · cases hc
      · split at hc
        · cases hc
        · exact (congrArg Prod.snd (Option.some.inj hc)).symm
  obtain ⟨spqr₂', hspqr₂'_eq⟩ : ∃ spqr₂', w_bob.spqr' = spqr₂' := ⟨_, rfl⟩
  have hset : DY.Libsignal.TripleRatchet.setRecvChain
      (CompInv.CompPresBob.bobRatchetedSt a_bob (DY.DiffieHellman.dhPk w_bob.ikB) w_bob.ikAPk w_bob.keys w_bob.spk
        w_bob.msg.ratchetKey (randTerm tr_bob.length 32)).recv w_bob.c' = [w_bob.c'] := by
    unfold DY.Libsignal.TripleRatchet.setRecvChain CompInv.CompPresBob.bobRatchetedSt CompInv.CompPresBob.bobRatchetedChain
    rw [hc'_eq]; simp
  have hst_eq : bobFinalSt tr_bob a_bob w_bob =
      bobSt81 r o₁ tr_bob (DY.DiffieHellman.dhPk stA₁.dhs) spqr₂' 1 := by
    unfold bobFinalSt bobSt81; dsimp only; rw [hset]; dsimp only [CompInv.CompPresBob.bobRatchetedSt]
    rw [hspqr₂'_eq, hikB_eq, hikB_pub, hikA_eq, hikA_pub, hkeys_eq, hspk_eq, hc'_eq, hrk_eq, ha_bob]
  refine ⟨spqr₂', fun j => ?_, bobStart_gamma_rng41 w_bob hm₃_vis, ?_, ?_⟩
  · rw [hnext_bob, at?_trSt_bobStartTr w_bob, ← hnext_bob, hst_eq]; split <;> [rw [hb_bob]; rfl]
  · have hsp := w_bob.hspqr; rw [hkeys_eq, hpq_eq, hspqr₂'_eq] at hsp
    dsimp only [CompInv.CompPresBob.bobRatchetedSt] at hsp; rw [hsp]; rfl
  · rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?,
      w_bob.hct, hct_eq]

/-! ## 3. Packaged Split-81 Witness (`Split81RealWitness` & `split81_real`) -/

theorem wire80Fast_pqRatchet_ne_nil :
    (parsePreKeyWire wire80Fast).map (fun q => q.inner.pqRatchet != []) = some true := by
  decide +kernel

theorem sendAt80_pqRatchet_ne_nil {q : PreKeyFields} (hq : parsePreKeyWire (sendAt 80) = some q) :
    q.inner.pqRatchet ≠ [] := by
  have h := wire80Fast_pqRatchet_ne_nil
  rw [WsIdx1Decomp81Core.sendAt80_eq_fast'] at hq
  rw [hq, Option.map_some, Option.some.injEq, bne_iff_ne] at h
  exact h

/-- Packaged real-primitive witness at Split 81 (`x81Idx1`) after wrapper canonicalization. -/
structure Split81RealWitness (i : ExternInterpretation) (r : Records) (S : Sem) (g : Ghost)
    (ms' : List Move) (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace)
    (cl₁ cl₂ cl₅ : Nat) (spqrMsgIdx₂ : UInt32) (spqr₂' : DY.Bytes) (p : PreKeyFields) : Prop where
  dn : WsIdx1DecryptNoop.DecryptNoop r ms'
  links : WsIdx1PrefDefs.Links81Own r ms' tr₁ tr₂ tr₃ tr₄ tr₅ cl₁ cl₂ cl₅
  rep : WsIdx1CensusDefs.x81Idx1 r tr₁ tr₂ tr₄ cl₁ ∈
    preKeyRepresentations i r S g ms' WsIdx1CensusDefs.wire6Idx1Bytes
  hek₁ : gamma i S g (randTerm tr₁.length 32) = rngAt 1
  hent₁ : gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE1
  hdhs₁ : gamma i S g (randTerm (tr₁.length + 2) 32) = rngAt 34
  hpt₁ : gamma i S g (randTerm tr₂.length 32) = ptAt 35
  hcoins₁ : cl₁ = 0 ∨ (cl₁ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ (rngAt 36).length ∧
    gamma i S g (randTerm (tr₂.length + 1) cl₁) = (rngAt 36).take n)
  hpq₁_ne : gamma i S g ((DY.Spqr.spqrSend
    (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)).spqr
    (randTerm (tr₂.length + 1) cl₁)).2.2) ≠ []
  hpt₂ : gamma i S g (randTerm tr₃.length 32) = WsIdx1CensusDefs.ptAt 38
  hcoins₂ : cl₂ = 0 ∨ (cl₂ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ WsIdx1CensusDefs.cliCoins2Fast.length ∧
    gamma i S g (randTerm (tr₃.length + 1) cl₂) = WsIdx1CensusDefs.cliCoins2Fast.take n)
  hbob_rng : gamma i S g (randTerm tr_bob.length 32) = bobRng41Bytes
  hbob_spqr : (DY.Spqr.spqrRecv
    (DY.Spqr.spqrInit
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).keys.pqr
      DY.Libsignal.TripleRatchet.spqrB2A)
    (DY.Spqr.spqrSend
      (encSt tr₂ (iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁).spqr
      (randTerm (tr₃.length + 1) cl₂)).2.2
    spqrMsgIdx₂).map Prod.fst = some spqr₂'
  hek₂ : gamma i S g (randTerm tr₄.length 32) = rngAt 44
  hent₂ : gamma i S g (randTerm (tr₄.length + 1) 32) = compKyberE2
  hdhs₂ : gamma i S g (randTerm (tr₄.length + 2) 32) = rngAt 77
  hpt₅ : gamma i S g (randTerm tr₅.length 32) = ptAt 78
  hcoins₅ : cl₅ = 0 ∨ (cl₅ ≠ 0 ∧ ∃ n, 1 ≤ n ∧ n ≤ (rngAt 79).length ∧
    gamma i S g (randTerm (tr₅.length + 1) cl₅) = (rngAt 79).take n)
  hpq₅_ne : gamma i S g ((DY.Spqr.spqrSend
    (iniAliceStartState tr₄ r.bob
      (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)).spqr
    (randTerm (tr₅.length + 1) cl₅)).2.2) ≠ []
  hwire₁ : gamma i S g (encWire tr₂
    (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    cl₁ (tr₂.length + 2)) = p.message.take (p.message.length - 8)
  hmac₁ : gamma i S g (encMac tr₂
    (iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    cl₁ (tr₂.length + 2)) = p.message.drop (p.message.length - 8)
  hwire₂ : ∀ q₂, parsePreKeyWire (wireAt 40) = some q₂ →
    gamma i S g (encWire tr₃
      (encSt tr₂ (iniAliceStartState tr₁ r.bob
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁)
      cl₂ (tr₃.length + 2)) = q₂.message.take (q₂.message.length - 8)
  hwire₅ : ∀ q₅, parsePreKeyWire (sendAt 80) = some q₅ →
    gamma i S g (encWire tr₅
      (iniAliceStartState tr₄ r.bob
        (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
      cl₅ (tr₅.length + 2)) = q₅.message.take (q₅.message.length - 8)
  hsalts : ∀ s ∈ honestSalts r ms',
    s = DY.Spqr.zeroKey ∨
    s = DY.Spqr.spqrChainKey
          (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).keys.pqr
          DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1) ∨
    s = (DY.Spqr.spqrSend
          (encSt tr₂ (iniAliceStartState tr₁ r.bob
            (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁).spqr
          (randTerm (tr₃.length + 1) cl₂)).2.1 ∨
    s = DY.Spqr.spqrChainKey
          (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).keys.pqr
          DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1)
  henum : ∀ u ∈ prefixTerms r (runTraceMoves r ms') (runVis r ms'),
    Split81PrefixAtomGen r tr₁ tr₂ tr₃ tr₄ tr₅ cl₁ cl₂ cl₅
      (fun v => v = serBob r (bobSt81 r
        (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)
        tr_bob
        (DY.DiffieHellman.dhPk
          (iniAliceStartState tr₁ r.bob
            (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)).dhs)
        spqr₂' 1)) u ∨
    u ∈ storedSecrets (runTraceMoves r ms')
  hpqSt : ∀ j : Nat, ((runTraceMoves r ms').at? j : Option PQXDHStEntry) =
    ((setupTrace r).at? j : Option PQXDHStEntry)
  hpts_mem : ∀ u ∈ plaintextTerms (runVis r ms'),
    u = randTerm tr₂.length 32 ∨ u = randTerm tr₃.length 32 ∨ u = randTerm tr₅.length 32
  hpts_sub : randTerm tr₂.length 32 ∈ plaintextTerms (runVis r ms') ∧
             randTerm tr₃.length 32 ∈ plaintextTerms (runVis r ms') ∧
             randTerm tr₅.length 32 ∈ plaintextTerms (runVis r ms')

private theorem split81_pqSt_pts_salts {r : Records}
    {pre₀ mid₁ mid₂ mid₃ mid₄ mid₅ post₅ : List Move}
    {hb₀ hb₄ : DY.Libsignal.PQXDH.BundleHandles} {sh₀ sh₄ cl₁ cl₂ cl₅ : Nat}
    {b_bob a_bob : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regIdxA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx₂ : UInt32} {sh_bob : Nat}
    {tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace}
    (w_bob : CompSetupSecrecy.BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx₂)
    {o₁ o₂ : DY.Libsignal.PQXDH.AliceHandshakeOut} {stA₁ stA₂ : DY.Libsignal.TripleRatchet.TRState}
    (hNe : r.alice ≠ r.bob)
    (ho₁ : o₁ = aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)
    (hstA₁ : stA₁ = CompPrefixInvBundle.aliceStartState tr₁ r.bob o₁)
    (hstA₁_ini : stA₁ = iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none))
    (ho₂ : o₂ = aliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)
    (hstA₂ : stA₂ = CompPrefixInvBundle.aliceStartState tr₄ r.bob o₂)
    (hstA₂_ini : stA₂ = iniAliceStartState tr₄ r.bob
      (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) :
    ∀ (m₀ m₁' m₂' m₃ m₄ m₅' : Move) (MS' : List Move),
      m₀ = Move.aliceStart r.alice r.bob 4 6 hb₀ sh₀ →
      m₁' = Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (tr₁.length + 3, tr₁.length + 4)) →
      m₂' = Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (tr₁.length + 3, tr₁.length + 4)) →
      m₃ = Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx₂ sh_bob →
      m₄ = Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄ →
      m₅' = Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) (some (tr₄.length + 3, tr₄.length + 4)) →
      MS' = pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅ ++ m₅' :: post₅ →
      ModelRun r MS' → CompSetupSecrecy.NoBrk r MS' →
      tr₁ = (runMoves pre₀ (setupTrace r)).1 → tr₂ = (runMoves mid₁ (m₀.next tr₁)).1 →
      tr₃ = (runMoves mid₂ (m₁'.next tr₂)).1 → tr_bob = (runMoves mid₃ (m₂'.next tr₃)).1 →
      tr₄ = (runMoves mid₄ (m₃.next tr_bob)).1 → tr₅ = (runMoves mid₅ (m₄.next tr₄)).1 →
      MovesFrom InvisibleNoEffect (setupTrace r) pre₀ → MovesFrom InvisibleNoEffect (m₀.next tr₁) mid₁ →
      MovesFrom InvisibleNoEffect (m₁'.next tr₂) mid₂ → MovesFrom InvisibleNoEffect (m₂'.next tr₃) mid₃ →
      MovesFrom InvisibleNoEffect (m₃.next tr_bob) mid₄ → MovesFrom InvisibleNoEffect (m₄.next tr₄) mid₅ →
      MovesFrom InvisibleNoEffect (m₅'.next tr₅) post₅ →
      m₀.next tr₁ = CompPrefixInvBundle.aliceStartTrOfOut tr₁ r.alice r.bob o₁ →
      m₁'.next tr₂ = encNextTr tr₂ r.alice (tr₁.length + 8) stA₁ cl₁ (tr₂.length + 2) →
      m₂'.next tr₃ = encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2) →
      m₃.next tr_bob = bobStartTr tr_bob b_bob a_bob w_bob →
      m₄.next tr₄ = CompPrefixInvBundle.aliceStartTrOfOut tr₄ r.alice r.bob o₂ →
      m₅'.next tr₅ = encNextTr tr₅ r.alice (tr₄.length + 8) stA₂ cl₅ (tr₅.length + 2) →
      (∀ j : Nat, ((runTraceMoves r MS').at? j : Option PQXDHStEntry) =
        ((setupTrace r).at? j : Option PQXDHStEntry)) ∧
      (∀ u ∈ plaintextTerms (runVis r MS'),
        u = randTerm tr₂.length 32 ∨ u = randTerm tr₃.length 32 ∨ u = randTerm tr₅.length 32) ∧
      (randTerm tr₂.length 32 ∈ plaintextTerms (runVis r MS') ∧
        randTerm tr₃.length 32 ∈ plaintextTerms (runVis r MS') ∧
        randTerm tr₅.length 32 ∈ plaintextTerms (runVis r MS')) ∧
      (∀ s ∈ honestSalts r MS',
        s = DY.Spqr.zeroKey ∨
        s = DY.Spqr.spqrChainKey
              (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).keys.pqr
              DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1) ∨
        s = (DY.Spqr.spqrSend
              (encSt tr₂ (iniAliceStartState tr₁ r.bob
                (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none)) cl₁).spqr
              (randTerm (tr₃.length + 1) cl₂)).2.1 ∨
        s = DY.Spqr.spqrChainKey
              (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).keys.pqr
              DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1)) := by
  intro m₀ m₁' m₂' m₃ m₄ m₅' MS' hm₀d hm₁d hm₂d hm₃d hm₄d hm₅d hMS' hrun hnb'
    htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅ hpre₀ hmid₁ hmid₂' hmid₃' hmid₄ hmid₅ hpost₅'
    hm₀ hE₁' hE₂' hm₃_next hm₄ hE₅'
  subst hm₀d hm₁d hm₂d hm₃d hm₄d hm₅d
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb₀ sh₀
  let m₁' := Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
  let m₂' := Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
  let m₃ := Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx₂ sh_bob
  let m₄ := Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄
  let m₅' := Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) (some (tr₄.length + 3, tr₄.length + 4))
  have hm₀' : m₀.next tr₁ = iniAliceStartTr tr₁ r.alice r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [a_tr_eq, a_out_eq, ← ho₁]; exact hm₀
  have hm₄' : m₄.next tr₄ = iniAliceStartTr tr₄ r.alice r.bob
      (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [a_tr_eq, a_out_eq, ← ho₂]; exact hm₄
  have hpqSt : ∀ j : Nat, ((runTraceMoves r MS').at? j : Option PQXDHStEntry) =
      ((setupTrace r).at? j : Option PQXDHStEntry) := by
    have hMS'_assoc : MS' = pre₀ ++ (m₀ :: (mid₁ ++ (m₁' :: (mid₂ ++
        (m₂' :: (mid₃ ++ (m₃ :: (mid₄ ++ (m₄ :: (mid₅ ++ (m₅' :: post₅))))))))))) := by
      rw [hMS']; simp only [List.append_assoc, List.cons_append]; rfl
    obtain ⟨hs_all, ha_all⟩ := prefix_hyps_of_modelRun
      (P := pre₀ ++ (m₀ :: (mid₁ ++ (m₁' :: (mid₂ ++
        (m₂' :: (mid₃ ++ (m₃ :: (mid₄ ++ (m₄ :: (mid₅ ++ (m₅' :: post₅)))))))))))) (Q := [])
      hrun (by rw [List.append_nil]; exact hMS'_assoc)
    obtain ⟨hpq₁, hs₁, ha₁⟩ := at?_pqSt_step hs_all ha_all hpre₀ htr₁
    obtain ⟨hpq₂, hs₂, ha₂⟩ := at?_pqSt_step hs₁ ha₁ hmid₁ htr₂
    obtain ⟨hpq₃, hs₃, ha₃⟩ := at?_pqSt_step hs₂ ha₂ hmid₂' htr₃'
    obtain ⟨hpq_bob, hs₄, ha₄⟩ := at?_pqSt_step hs₃ ha₃ hmid₃' htr_bob'
    obtain ⟨hpq₄, hs₅, ha₅⟩ := at?_pqSt_step hs₄ ha₄ hmid₄ htr₄
    obtain ⟨hpq₅, hs₆, ha₆⟩ := at?_pqSt_step hs₅ ha₅ hmid₅ htr₅
    intro j
    rw [hMS', WsIdx1Prefix81Enum.runTrace_split81 htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅,
      at?_pqSt_of_movesFrom_invisible hs₆ ha₆ hpost₅' j,
      hE₅', at?_pqSt_encNextTr _ _ _ _ _ _ j, hpq₅ j,
      hm₄, at?_pqSt_aliceStartTrOfOut _ _ _ _ j, hpq₄ j,
      hm₃_next, at?_pqSt_bobStartTr w_bob j, hpq_bob j,
      hE₂', at?_pqSt_encNextTr _ _ _ _ _ _ j, hpq₃ j,
      hE₁', at?_pqSt_encNextTr _ _ _ _ _ _ j, hpq₂ j,
      hm₀, at?_pqSt_aliceStartTrOfOut _ _ _ _ j, hpq₁ j]
  have hvis_MS' : runVis r MS' =
      m₀.vis tr₁ ++ m₁'.vis tr₂ ++ m₂'.vis tr₃ ++ m₃.vis tr_bob ++ m₄.vis tr₄ ++ m₅'.vis tr₅ := by
    rw [hMS']
    exact WsIdx1Prefix81Enum.runVis_split81 hNe htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅
      hpre₀ hmid₁ hmid₂' hmid₃' hmid₄ hmid₅ hpost₅'
  have hpts_mem : ∀ u ∈ plaintextTerms (runVis r MS'),
      u = randTerm tr₂.length 32 ∨ u = randTerm tr₃.length 32 ∨ u = randTerm tr₅.length 32 := by
    intro u hu; obtain ⟨v, hv_f, hu_v⟩ := List.mem_flatMap.mp hu
    obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f; rw [hMS'] at hv_mem
    exact WsIdx1Prefix81Enum.pt_terms_split81_mem hNe htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅
      hpre₀ hmid₁ hmid₂' hmid₃' hmid₄ hmid₅ hpost₅'
      hm₀' (hstA₁_ini ▸ hE₁') (hstA₁_ini ▸ hE₂') hm₄' (hstA₂_ini ▸ hE₅')
      hv_mem (beq_iff_eq.mp hv_k) hu_v
  have hpts_sub : randTerm tr₂.length 32 ∈ plaintextTerms (runVis r MS') ∧
      randTerm tr₃.length 32 ∈ plaintextTerms (runVis r MS') ∧
      randTerm tr₅.length 32 ∈ plaintextTerms (runVis r MS') := by
    refine ⟨mem_plaintextTerms_of_pt_vis ?_, mem_plaintextTerms_of_pt_vis ?_, mem_plaintextTerms_of_pt_vis ?_⟩
    · rw [hvis_MS']
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ ?_))))
      rw [CompRVariantFree38.encrypt_vis_eq, hE₁']; exact pt_mem_encVis _ _ _ _ _ _ _
    · rw [hvis_MS']
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ ?_)))
      rw [CompRVariantFree38.encrypt_vis_eq, hE₂']; exact pt_mem_encVis _ _ _ _ _ _ _
    · rw [hvis_MS']; refine List.mem_append_right _ ?_
      rw [CompRVariantFree38.encrypt_vis_eq, hE₅']; exact pt_mem_encVis _ _ _ _ _ _ _
  have hnb_post₅ : CompRX0Top.NoBrkTr (runMoves post₅ (m₅'.next tr₅)).1 := by
    have h := CompRX0Top.noBrkTr_of_noBrk hnb'
    rwa [hMS', WsIdx1Prefix81Enum.runTrace_split81 htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅] at h
  have hnb_tr₅ := noBrkTr_step_prev (m := m₅') (mid := post₅) rfl hnb_post₅
  have hnb_tr₄ := noBrkTr_step_prev (m := m₄) htr₅ hnb_tr₅
  have hnb_tr_bob := noBrkTr_step_prev (m := m₃) htr₄ hnb_tr₄
  have hnb_tr₃ := noBrkTr_step_prev (m := m₂') htr_bob' hnb_tr_bob
  have hnb_tr₂ := noBrkTr_step_prev (m := m₁') htr₃' hnb_tr₃
  have hnb_tr₁ := noBrkTr_step_prev (m := m₀) htr₂ hnb_tr₂
  refine ⟨hpqSt, hpts_mem, hpts_sub, fun s hs => ?_⟩
  rw [hMS'] at hs
  have h := honestSalts_schedB81_bob_mem (r := r)
    (s₀ := pre₀) (s₁ := mid₁) (s₂ := mid₂) (mid₃ := mid₃) (mid₄ := mid₄) (s₄ := mid₅) (s₅ := post₅)
    (A₁ := m₀) (A₂ := m₄) (E₁ := m₁') (E₂ := m₂') (m₃ := m₃) (E₅ := m₅')
    (tr₁ := tr₁) (tr₂ := tr₂) (tr₃ := tr₃) (tr_bob := tr_bob) (tr₄ := tr₄) (tr₅ := tr₅)
    (o₁ := o₁) (o₂ := o₂) (b := r.bob) ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    (fun _ _ _ _ _ h => by dsimp only [m₀] at h; cases h)
    (fun _ _ _ _ _ h => by dsimp only [m₃] at h; cases h)
    (fun _ _ _ _ _ h => by dsimp only [m₄] at h; cases h)
    htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅
    (Or.inl (movesFrom_census (by rw [← htr₁]; exact hnb_tr₁) hpre₀))
    (Or.inl (movesFrom_census (by rw [← htr₂]; exact hnb_tr₂) hmid₁))
    (Or.inl (movesFrom_census (by rw [← htr₃']; exact hnb_tr₃) hmid₂'))
    (movesFrom_census (by rw [← htr_bob']; exact hnb_tr_bob) hmid₃')
    (movesFrom_census (by rw [← htr₄]; exact hnb_tr₄) hmid₄)
    (Or.inl (movesFrom_census (by rw [← htr₅]; exact hnb_tr₅) hmid₅))
    (Or.inl (movesFrom_census hnb_post₅ hpost₅'))
    (by rw [census_encNextTr_eq, c_st_eq, ← hstA₁]; exact hE₁')
    (by rw [census_encNextTr_eq, census_encSt_eq, c_st_eq, ← hstA₁]; exact hE₂')
    (by rw [census_encNextTr_eq, c_st_eq, ← hstA₂]; exact hE₅') hs
  rw [census_encSt_eq, c_st_eq, ← hstA₁, hstA₁_ini] at h
  have ho₁_ini : o₁ = iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none := by rw [ho₁, ← a_out_eq]
  have ho₂_ini : o₂ = iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none := by rw [ho₂, ← a_out_eq]
  rwa [ho₁_ini, ho₂_ini] at h

theorem split81_real {i : ExternInterpretation} {W : CliHooks} {r : Records}
    {S : Sem} {g : Ghost} {ms : List Move} {p : PreKeyFields} {b1 b2 b5 : List MachineEvent}
    (hfit : CliSetupMatchesRealPinned Witnesses.Cheval26WeakStateIdx1Cli.setup (i, W) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hc1 : CoinSplit (WsIdx1CensusDefs.wsIdx1Trace.drop 35 |>.take 3) b1)
    (hc2 : CoinSplit WsIdx1CensusDefs.seg38SplitSrc b2)
    (hc5 : CoinSplit (WsIdx1CensusDefs.wsIdx1Trace.drop 78 |>.take 3) b5)
    (hex : DY.Libsignal.Composed.Refinement.ExplainsMoves i r S
      Witnesses.Cheval26WeakStateIdx1.who Witnesses.Cheval26WeakStateIdx1.ok g ms
      (((((WsIdx1CensusDefs.wsIdx1Trace.take 35 ++ b1) ++ b2) ++
        (WsIdx1CensusDefs.wsIdx1Trace.drop 40 |>.take 3)) ++
        (WsIdx1CensusDefs.wsIdx1Trace.drop 43 |>.take 35)) ++ b5))
    (hp : parsePreKeyWire WsIdx1CensusDefs.wire6Idx1Bytes = some p) :
    ∃ (ms' : List Move) (tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ : ExecTrace)
      (cl₁ cl₂ cl₅ : Nat) (spqrMsgIdx₂ : UInt32) (spqr₂' : DY.Bytes),
      DY.Libsignal.Composed.Refinement.ExplainsMoves i r S
        Witnesses.Cheval26WeakStateIdx1.who Witnesses.Cheval26WeakStateIdx1.ok g ms'
        (((((WsIdx1CensusDefs.wsIdx1Trace.take 35 ++ b1) ++ b2) ++
          (WsIdx1CensusDefs.wsIdx1Trace.drop 40 |>.take 3)) ++
          (WsIdx1CensusDefs.wsIdx1Trace.drop 43 |>.take 35)) ++ b5) ∧
      (∃ P₁ mid₂ P₂ post₅ me s₁ pq₁ s₂ pq₂ s₅ pq₅ w₁ w₂ w₅ w₁' w₂' w₅',
        ms = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁ :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂ :: P₂ ++
          .encrypt me s₅ cl₅ pq₅ w₅ :: post₅ ∧
        ms' = P₁ ++ .encrypt me s₁ cl₁ pq₁ w₁' :: mid₂ ++ .encrypt me s₂ cl₂ pq₂ w₂' :: P₂ ++
          .encrypt me s₅ cl₅ pq₅ w₅' :: post₅) ∧
      Split81RealWitness i r S g ms' tr₁ tr₂ tr₃ tr_bob tr₄ tr₅ cl₁ cl₂ cl₅ spqrMsgIdx₂ spqr₂' p := by
  have hReal : RealPrimsMatch i := hfit.1.2.2
  have hNe : r.alice ≠ r.bob := hfit.1.1.1.1
  have hmp := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex.1
  obtain ⟨_, hpk6, _⟩ := setup_pqpk_sk_pins hfit hex.1.1
  obtain ⟨pre₀, mid₁, mid₂, mid₃, mid₄, mid₅, post₅, hb₀, hb₄, sh₀, sh₄,
    cl₁, e₁, c₁, cl₂, e₂, c₂, cl₅, e₅, c₅,
    b_bob, a_bob, kh, regIdxA, mh, pqIdx, spqrMsgIdx₂, sh_bob,
    tr₁, tr₂, tr₃, tr_bob, tr₄, tr₅, w_bob, o₁, o₂, stA₁, stA₂,
    htr₁, ho₁, hstA₁, htr₂, htr₃, htr_bob, htr₄, ho₂, hstA₂, htr₅, hms,
    hm₀, hE₁, hE₂, hm₃_next, hm₄, hE₅,
    hpre₀, hmid₁, hmid₂, hmid₃, hmid₄, hmid₅, hpost₅,
    hek₁, hct₁, hek₂, hct₂, hvis₀, hvis₁, hvis₂, hm₃_vis, hvis₄, hvis₅,
    hsm₁, hsm₂, hsm₅⟩ := decomp81_full_real hfit hnb hex.1.2.2.1 hc1 hc2 hc5 hmp
  have hvis₀' := hvis₀; rw [hm₀, ← a_tr_eq, ho₁, ← a_out_eq] at hvis₀'
  obtain ⟨hek₁_rng, hent₁, hdhs₁, hek1, hct₁γ⟩ := aliceVis_pins_s1 hReal hpk6 hvis₀'
  rw [a_out_eq, ← ho₁] at hct₁γ
  have hek₁γ : gamma i S g o₁.ek = WsIdx1CensusDefs.ek1PubKey := by rw [ho₁, aliceOut_ek_eq]; exact hek1
  have hvis₄' := hvis₄; rw [hm₄, ← a_tr_eq, ho₂, ← a_out_eq] at hvis₄'
  obtain ⟨hek₂_rng, hent₂, hdhs₂, hek2, hct₂γ⟩ := aliceVis_pins_s2 hReal hpk6 hvis₄'
  rw [a_out_eq, ← ho₂] at hct₂γ
  have hek₂γ : gamma i S g o₂.ek = WsIdx1CensusDefs.ek2PubKey := by rw [ho₂, aliceOut_ek_eq]; exact hek2
  obtain ⟨hpt₁, hcoins₁⟩ := encVis_coinSplit_pins hc1 hvis₁
  obtain ⟨hpt₂, hcoins₂⟩ := encVis_coinSplit_pins hc2 hvis₂
  obtain ⟨hpt₅, hcoins₅⟩ := encVis_coinSplit_pins hc5 hvis₅
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb₀ sh₀
  let m₁ := Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (e₁, c₁))
  let m₂ := Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (e₂, c₂))
  let m₃ := Move.bobStart b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx₂ sh_bob
  let m₄ := Move.aliceStart r.alice r.bob 4 6 hb₄ sh₄
  let m₅ := Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) (some (e₅, c₅))
  let m₁' := Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
  let m₂' := Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) (some (tr₁.length + 3, tr₁.length + 4))
  let m₅' := Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) (some (tr₄.length + 3, tr₄.length + 4))
  have hrt₁ : runTraceMoves r pre₀ = tr₁ := by rw [xpl_runTrace_eq, htr₁]
  have hrt₂ : runTraceMoves r (pre₀ ++ m₀ :: mid₁) = tr₂ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₁, htr₂]
  have hrt₃ : runTraceMoves r (pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂) = tr₃ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₂,
      WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁)), htr₃]
  have hrt₃o : runTraceMoves r (pre₀ ++ m₀ :: mid₁ ++ m₁ :: mid₂) = tr₃ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₂, htr₃]
  have hrt_bob : runTraceMoves r (pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: mid₃) = tr_bob := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₃,
      WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂)), htr_bob]
  have hrt_bobo : runTraceMoves r (pre₀ ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: mid₃) = tr_bob := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₃o, htr_bob]
  have hrt₄ : runTraceMoves r (pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: mid₃ ++ m₃ :: mid₄) = tr₄ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt_bob, htr₄]
  have hrt₄o : runTraceMoves r (pre₀ ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: mid₃ ++ m₃ :: mid₄) = tr₄ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt_bobo, htr₄]
  have hrt₅ : runTraceMoves r
      (pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅) = tr₅ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₄, htr₅]
  have hrt₅o : runTraceMoves r
      (pre₀ ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅) = tr₅ := by
    rw [WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₄o, htr₅]
  obtain ⟨q₁, hq₁⟩ := sendAt37_parses
  have hγ₁ := CompRX0Mem.hγ_of_sendMatches (ek := o₁.ek) (ct := o₁.ct) hsm₁ sendAt37_len hq₁
    (by rw [sendAt37_baseKey hq₁, hek₁γ])
    (by rw [sendAt37_kyberCiphertext hq₁, interp0_compKyberCt1_eq, hct₁γ])
  obtain ⟨q₂, hq₂⟩ := wireAt40_parses
  have hlen₂ : (wireAt 40).length < 2 ^ 63 := by rw [← sendAt39_eq_wireAt40]; exact sendAt39_len
  have hγ₂ := CompRX0Mem.hγ_of_sendMatches (ek := o₁.ek) (ct := o₁.ct) hsm₂ hlen₂ hq₂
    (by rw [wireAt40_baseKey_full hq₂, hek₁γ])
    (by rw [wireAt40_kyberCiphertext hq₂, interp0_compKyberCt1_eq, hct₁γ])
  obtain ⟨q₅, hq₅⟩ := sendAt80_parses
  have hγ₅ := CompRX0Mem.hγ_of_sendMatches (ek := o₂.ek) (ct := o₂.ct) hsm₅ sendAt80_len hq₅
    (by rw [sendAt80_baseKey_full hq₅, hek₂γ])
    (by rw [sendAt80_kyberCiphertext hq₅, interp0_compKyberCt2_eq, hct₂γ])
  have hP₂_eq : ∀ (w₁ w₂ w₅ : Option (Nat × Nat)),
      pre₀ ++ m₀ :: mid₁ ++ Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) w₁ :: mid₂ ++
        Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) w₂ :: (mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅) ++
        Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) w₅ :: post₅ =
      pre₀ ++ m₀ :: mid₁ ++ Move.encrypt r.alice (tr₁.length + 8) cl₁ (tr₂.length + 2) w₁ :: mid₂ ++
        Move.encrypt r.alice (tr₂.length + 5) cl₂ (tr₃.length + 2) w₂ :: mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅ ++
        Move.encrypt r.alice (tr₄.length + 8) cl₅ (tr₅.length + 2) w₅ :: post₅ := by
    intros; simp only [List.append_assoc, List.cons_append]
  have hrt₅o' : runTraceMoves r
      (pre₀ ++ m₀ :: mid₁ ++ m₁ :: mid₂ ++ m₂ :: (mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅)) = tr₅ := by
    simpa only [List.append_assoc, List.cons_append] using hrt₅o
  subst hms
  obtain ⟨hex'_grouped, hrteq_grouped, -⟩ := explains_swap3
    (hrt₂.symm ▸ hek₁) (hrt₂.symm ▸ hct₁) (hrt₂.symm ▸ hγ₁) (hrt₃o.symm ▸ hγ₂)
    (hrt₅o'.symm ▸ hek₂) (hrt₅o'.symm ▸ hct₂) (hrt₅o'.symm ▸ hγ₅) (by rw [hP₂_eq]; exact hex)
  rw [hP₂_eq] at hex'_grouped hrteq_grouped; rw [hP₂_eq (some (e₁, c₁))] at hrteq_grouped
  obtain ⟨MS', hMS'⟩ : ∃ MS', MS' =
      pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅ ++ m₅' :: post₅ := ⟨_, rfl⟩
  have hstA₁_ini : stA₁ = iniAliceStartState tr₁ r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [hstA₁, ho₁, ← a_out_eq]
  have hstA₂_ini : stA₂ = iniAliceStartState tr₄ r.bob
      (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [hstA₂, ho₂, ← a_out_eq]
  obtain ⟨_, _, -, -, -, hmsg₁⟩ := CompRX0Mem.sendMatches_append_inv hsm₁ sendAt37_len hq₁
  obtain ⟨hfi₁_q₁, -, -, -⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_generic i S g tr₂ stA₁ cl₁
    (tr₂.length + 2) q₁ (by rw [hstA₁]; rfl) (by rw [hstA₁]; rfl) hmsg₁.symm (sendAt37_canon hq₁)
  have hpq₁_ne := hstA₁_ini ▸ pqRatchet_ne_nil_of_faithfulInner hfi₁_q₁ (sendAt37_pqRatchet_ne_nil hq₁)
  obtain ⟨_, _, -, -, -, hmsg₅⟩ := CompRX0Mem.sendMatches_append_inv hsm₅ sendAt80_len hq₅
  obtain ⟨hfi₅_q₅, hwire₅_q₅, -, -⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_generic i S g tr₅ stA₂ cl₅
    (tr₅.length + 2) q₅ (by rw [hstA₂]; rfl) (by rw [hstA₂]; rfl) hmsg₅.symm (sendAt80_canon hq₅)
  have hpq₅_ne := hstA₂_ini ▸ pqRatchet_ne_nil_of_faithfulInner hfi₅_q₅ (sendAt80_pqRatchet_ne_nil hq₅)
  obtain ⟨_, _, -, -, -, hmsg₂⟩ := CompRX0Mem.sendMatches_append_inv hsm₂ hlen₂ hq₂
  obtain ⟨-, hwire₂_q₂, -, -⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_at1_generic i S g tr₃
    (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2) q₂ (by rw [hstA₁_ini]; rfl) (by rw [hstA₁_ini]; rfl)
    hmsg₂.symm (wireAt40_canon hq₂)
  have hp81 : parsePreKeyWire (wireAt 81) = some p := by rw [← census_wire6_eq]; exact hp
  have hmsg81 : gamma i S g (encOut tr₂ stA₁ cl₁ (tr₂.length + 2)) = p.message :=
    hmsg₁.symm.trans (wireAt81_message_eq_sendAt37 hp81 hq₁).symm
  obtain ⟨hfi81, hwire₁, hmac₁, -⟩ := WsIdx1PreKeyRep.faithfulInner_of_gamma_encOut_generic i S g tr₂
    stA₁ cl₁ (tr₂.length + 2) p (by rw [hstA₁]; rfl) (by rw [hstA₁]; rfl) hmsg81 (wireAt81_canon hp81)
  have hE₁' : m₁'.next tr₂ = encNextTr tr₂ r.alice (tr₁.length + 8) stA₁ cl₁ (tr₂.length + 2) := by
    dsimp only [m₁']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁))]; exact hE₁
  have hE₂' : m₂'.next tr₃ = encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA₁ cl₁) cl₂ (tr₃.length + 2) := by
    dsimp only [m₂']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂))]; exact hE₂
  have hE₅' : m₅'.next tr₅ = encNextTr tr₅ r.alice (tr₄.length + 8) stA₂ cl₅ (tr₅.length + 2) := by
    dsimp only [m₅']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₅, c₅))]; exact hE₅
  have htr₃' : tr₃ = (runMoves mid₂ (m₁'.next tr₂)).1 := by
    dsimp only [m₁']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁))]; exact htr₃
  have htr_bob' : tr_bob = (runMoves mid₃ (m₂'.next tr₃)).1 := by
    dsimp only [m₂']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂))]; exact htr_bob
  have hmid₂' : MovesFrom InvisibleNoEffect (m₁'.next tr₂) mid₂ := by
    dsimp only [m₁']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₁, c₁))]; exact hmid₂
  have hmid₃' : MovesFrom InvisibleNoEffect (m₂'.next tr₃) mid₃ := by
    dsimp only [m₂']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₂, c₂))]; exact hmid₃
  have hpost₅' : MovesFrom InvisibleNoEffect (m₅'.next tr₅) post₅ := by
    dsimp only [m₅']; rw [WsIdx1DecompSwap.encrypt_next_eq_wrap _ _ _ _ _ _ (some (e₅, c₅))]; exact hpost₅
  have hle_tr₅ : tr₅ ≤ runTraceMoves r MS' := Trace.le_trans _ _ _ (Move.le_next m₅' tr₅) <| by
    rw [hMS', WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₅]
    exact CompPrefixInvEnc.runMoves_le _ _
  have hle_m₁' : m₁'.next tr₂ ≤ runTraceMoves r MS' := by
    have hsplit : MS' = (pre₀ ++ m₀ :: mid₁) ++
        (m₁' :: (mid₂ ++ m₂' :: mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅ ++ m₅' :: post₅)) := by
      rw [hMS']; simp only [List.append_assoc, List.cons_append]
    rw [hsplit, WsIdx1DecompSwap.runTrace_append, runMoves_cons_fst₀, hrt₂]
    exact CompPrefixInvEnc.runMoves_le _ _
  have hkmsgN := netMsgAt_encOut_encNextTr tr₂ r.alice (tr₁.length + 8) stA₁ cl₁ (tr₂.length + 2)
  rw [← hE₁'] at hkmsgN
  have hbk81 : p.baseKey.take 33 = ecKey WsIdx1CensusDefs.ek2PubKey := by
    rw [← ek2PubKey_eq]; exact baseKey_of_map wireAt81_baseKey hp81
  have hmem : WsIdx1CensusDefs.x81Idx1 r tr₁ tr₂ tr₄ cl₁ ∈
      preKeyRepresentations i r S g MS' WsIdx1CensusDefs.wire6Idx1Bytes := by
    rw [x81_eq]
    refine WsIdx1PreKeyRep.x0_mem_of_parts
      (by rw [← ho₂]; exact (NetMsgAt.mono hle_tr₅ hek₂).attackerKnows)
      (by rw [← ho₂]; exact (NetMsgAt.mono hle_tr₅ hct₂).attackerKnows)
      (by rw [← ho₁, ← hstA₁]; exact (NetMsgAt.mono hle_m₁' hkmsgN).attackerKnows) hp
      (by rw [← ho₂, hek₂γ, hbk81])
      (by rw [← ho₂, hct₂γ, wireAt81_kyberCiphertext hp81, interp0_compKyberCt2_eq])
      (by rw [← ho₁, ← hstA₁]; exact hmsg81.symm)
      (by rw [census_wire6_eq]; exact wireAt81_outer_real hfit hp81)
      (by rw [← ho₁, ← hstA₁]; exact hfi81)
  have hm₀' : m₀.next tr₁ = iniAliceStartTr tr₁ r.alice r.bob
      (iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [a_tr_eq, a_out_eq, ← ho₁]; exact hm₀
  have hm₄' : m₄.next tr₄ = iniAliceStartTr tr₄ r.alice r.bob
      (iniAliceOut tr₄ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none) := by
    rw [a_tr_eq, a_out_eq, ← ho₂]; exact hm₄
  have hnb' : CompSetupSecrecy.NoBrk r MS' :=
    hMS'.symm ▸ CompSetupSecrecy.noBrk_of_eq hrteq_grouped hnb
  let ms_bob := pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: mid₃
  have hmp' : Symbolic.Swarm.CREF.MatchedPrefix i r S g MS'
      (((((seg 0 35 ++ b1) ++ b2) ++ seg 40 3) ++ seg 43 35) ++ b5) :=
    hMS'.symm ▸ Symbolic.Swarm.CREF.MatchedPrefix.of_composed hex'_grouped.1
  have ⟨_, hns_bob, hreach_bob, hnb_bob, hnoleak_bob⟩ :=
    NoFull.prefix_clean_hyps_of_matchedPrefix (ms₁ := ms_bob)
      (ms₂ := m₃ :: mid₄ ++ m₄ :: mid₅ ++ m₅' :: post₅) hmp' hnb' (split81_no_leak hc1 hc2 hc5)
      (by dsimp only [ms_bob]; rw [hMS']; simp only [List.append_assoc, List.cons_append])
  obtain ⟨spqr₂', hm₃_st, hbob_rng, hbob_spqr, _⟩ :=
    bobStart_call3_pin_real hNe htr₁ hpre₀ hm₀' htr₂ hmid₁ (hstA₁_ini ▸ hE₁')
      htr₃' hmid₂' (hstA₁_ini ▸ hE₂') htr_bob' hmid₃' hrt_bob hns_bob hreach_bob hnb_bob hnoleak_bob hm₃_vis
  obtain ⟨hpqSt, hpts_mem, hpts_sub, hsalts⟩ :=
    split81_pqSt_pts_salts w_bob hNe ho₁ hstA₁ hstA₁_ini ho₂ hstA₂ hstA₂_ini
      m₀ m₁' m₂' m₃ m₄ m₅' MS' rfl rfl rfl rfl rfl rfl hMS' hmp'.2.1 hnb'
      htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅ hpre₀ hmid₁ hmid₂' hmid₃' hmid₄ hmid₅ hpost₅'
      hm₀ hE₁' hE₂' hm₃_next hm₄ hE₅'
  have hrt₄_grouped : runTraceMoves r (pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: (mid₃ ++ m₃ :: mid₄)) = tr₄ := by
    simpa only [List.append_assoc, List.cons_append] using hrt₄
  have hrt₅_grouped : runTraceMoves r
      (pre₀ ++ m₀ :: mid₁ ++ m₁' :: mid₂ ++ m₂' :: (mid₃ ++ m₃ :: mid₄) ++ m₄ :: mid₅) = tr₅ := by
    simpa only [List.append_assoc, List.cons_append] using hrt₅
  have hlinks : WsIdx1PrefDefs.Links81Own r MS' tr₁ tr₂ tr₃ tr₄ tr₅ cl₁ cl₂ cl₅ := by
    have hg := links81Own_of (mid₃₄ := mid₃ ++ m₃ :: mid₄) (post₅ := post₅)
      (by rw [hMS'] at hnb'; simpa only [List.append_assoc, List.cons_append] using hnb')
      ho₁ hstA₁ ho₂ hstA₂ hrt₁ hrt₂ hrt₃ hrt₄_grouped hrt₅_grouped hm₀ hm₄ hE₁' hE₂' hE₅'
    rw [hMS']; simpa only [List.append_assoc, List.cons_append] using hg
  subst hMS'
  exact ⟨_, tr₁, tr₂, tr₃, tr_bob, tr₄, tr₅, cl₁, cl₂, cl₅, spqrMsgIdx₂, spqr₂',
    hex'_grouped,
    ⟨pre₀ ++ m₀ :: mid₁, mid₂, mid₃ ++ m₃ :: mid₄ ++ m₄ :: mid₅, post₅, r.alice,
      tr₁.length + 8, tr₂.length + 2, tr₂.length + 5, tr₃.length + 2, tr₄.length + 8, tr₅.length + 2,
      some (e₁, c₁), some (e₂, c₂), some (e₅, c₅),
      some (tr₁.length + 3, tr₁.length + 4), some (tr₁.length + 3, tr₁.length + 4),
      some (tr₄.length + 3, tr₄.length + 4), (hP₂_eq _ _ _).symm, (hP₂_eq _ _ _).symm⟩,
    { dn := decryptNoop_split81 (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        hpre₀ (by rw [hrt₁]; exact hmid₁) (by rw [hrt₂]; exact hmid₂')
        (by rw [hrt₃]; exact hmid₃') (by rw [hrt_bob]; exact hmid₄)
        (by rw [hrt₄]; exact hmid₅) (by rw [hrt₅]; exact hpost₅')
      links := hlinks, rep := hmem
      hek₁ := hek₁_rng, hent₁ := hent₁, hdhs₁ := hdhs₁
      hpt₁ := hpt₁, hcoins₁ := hcoins₁, hpq₁_ne := hpq₁_ne
      hpt₂ := hpt₂, hcoins₂ := hcoins₂
      hbob_rng := hbob_rng, hbob_spqr := hbob_spqr
      hek₂ := hek₂_rng, hent₂ := hent₂, hdhs₂ := hdhs₂
      hpt₅ := hpt₅, hcoins₅ := hcoins₅, hpq₅_ne := hpq₅_ne
      hwire₁ := hstA₁_ini ▸ hwire₁, hmac₁ := hstA₁_ini ▸ hmac₁
      hwire₂ := fun q₂' hq₂' => by cases hq₂.symm.trans hq₂'; exact hstA₁_ini ▸ hwire₂_q₂
      hwire₅ := fun q₅' hq₅' => by cases hq₅.symm.trans hq₅'; exact hstA₂_ini ▸ hwire₅_q₅
      hsalts := hsalts
      henum := split81PrefixEnumOn_of_shape_gen hNe htr₁ htr₂ htr₃' htr_bob' htr₄ htr₅
        hpre₀ hmid₁ hmid₂' hmid₃' hmid₄ hmid₅ hpost₅'
        hm₀' (hstA₁_ini ▸ hE₁') (hstA₁_ini ▸ hE₂') hm₃_st hm₄' (hstA₂_ini ▸ hE₅') rfl
      hpqSt := hpqSt, hpts_mem := hpts_mem, hpts_sub := hpts_sub }⟩

end Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp81
