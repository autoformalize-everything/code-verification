/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.Tie.AcceptFramePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.OldShape -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Xpl.InvRpk -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.OooPure

/-!
# Promote Accept Bundles and Obligation Interfaces

Defines the accepting promote event block `promAccBlk`, entry and call witnesses (`PromEntryHyps`
and `PromAcceptCall`), and the accept-branch obligation predicates (`PromExplainOK`, `PromNewRec`,
`PromHistStep`, `PromNoDrawOK`), together with `prom_book` and `CReadyPure` entry extraction.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.HwEvents (MachineEvent StateAndMessage)
open Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet (quietExt_of_movesFrom quiet_bobDoneBaseKeys)
open Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure (rcv_next_move rcvFrame_bobDoneBaseKeys)

/-! ## Promote accept event block -/

/-- Event block `.recv b :: (mid ++ [.accept pt])` of an accepting promote call. -/
abbrev promAccBlk (b : HwBytes) (mid : List MachineEvent) (pt : HwBytes) : List MachineEvent :=
  .recv b :: (mid ++ [.accept pt])

theorem prom_accBlk_shape {b : HwBytes} {mid : List MachineEvent} {pt : HwBytes}
    (hmid : mid = [] ∨ ∃ rb : HwBytes, mid = [.rng rb] ∧ rb.length = 32) :
    RpkBlockShape (promAccBlk b mid pt) := by
  rcases hmid with rfl | ⟨rb, rfl, -⟩ <;>
    exact ⟨⟨b, rfl⟩, by intro e he; simp [eventKind] at he ⊢; rcases he with rfl | rfl <;> simp,
      by simp⟩

theorem prom_accBlk_has_accept (b : HwBytes) (mid : List MachineEvent) (pt : HwBytes) :
    ∃ e ∈ promAccBlk b mid pt, eventKind e = .accept :=
  ⟨.accept pt, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)), rfl⟩

theorem prom_accBlk_sendsFit {b : HwBytes} {mid : List MachineEvent} {pt : HwBytes}
    (hmid : mid = [] ∨ ∃ rb : HwBytes, mid = [.rng rb] ∧ rb.length = 32) :
    TR.SendsFit (promAccBlk b mid pt) := by
  rcases hmid with rfl | ⟨rb, rfl, -⟩ <;> intro m hm <;> simp [promAccBlk] at hm

theorem prom_accBlk_callStarts {b : HwBytes} {mid : List MachineEvent} {pt : HwBytes}
    (hmid : mid = [] ∨ ∃ rb : HwBytes, mid = [.rng rb] ∧ rb.length = 32) :
    callStarts (promAccBlk b mid pt) = [.recv b] := by
  rcases hmid with rfl | ⟨rb, rfl, -⟩ <;> rfl

theorem prom_oneMove_recvStep {r : ProtocolSetup} {ms₀ δ : List Move}
    {b : HwBytes} {mid : List MachineEvent} {pt : HwBytes}
    (hδ : OneMove (RpkStep r.bob (promAccBlk b mid pt)) (runTraceMoves r ms₀) δ)
    (hnoBobStart : ∀ pre m post, δ = pre ++ m :: post →
      MovesFrom InvisibleNoEffect (runTraceMoves r ms₀) pre → ¬ BobStartBy r.bob m) :
    OneMove (RecvStep r.bob (promAccBlk b mid pt)) (runTraceMoves r ms₀) δ := by
  obtain ⟨pre, m, post, rfl, hpre, ⟨hact, _, hacc⟩, hpost⟩ := hδ
  have hdec : DecryptBy r.bob m :=
    (hacc (prom_accBlk_has_accept b mid pt)).resolve_left (hnoBobStart pre m post rfl hpre)
  exact ⟨pre, m, post, rfl, hpre,
    ⟨hact, Or.inl (by cases m <;> first | exact hdec | trivial), fun _ => hdec⟩, hpost⟩

/-- Preserves `CBook` across a `OneMove (RecvStep r.bob (promAccBlk b mid pt))` block once
`TRNsBound` holds on `ms₀ ++ δ`. -/
theorem prom_book {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {acc mid : List MachineEvent} {b pt : HwBytes}
    {g : Ghost} {ms₀ δ : List Move} {sent accepted : List HwBytes}
    (hδ : OneMove (RecvStep r.bob (promAccBlk b mid pt)) (runTraceMoves r ms₀) δ)
    (hmid : mid = [] ∨ ∃ rb : HwBytes, mid = [.rng rb] ∧ rb.length = 32)
    (hb : CBook interpretation r S g ms₀ sent accepted acc)
    (hns' : TR.TRNsBound r (ms₀ ++ δ) sent) :
    CBook interpretation r S g (ms₀ ++ δ) sent accepted (acc ++ promAccBlk b mid pt) := by
  obtain ⟨pre, m, post, rfl, hpre, ⟨hact, hrk, _⟩, hpost⟩ := hδ
  have hq1 := quietExt_of_movesFrom (runTraceMoves r ms₀) pre
    (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)
  rw [← TR.runTrace_append] at hq1 hrk
  have hf := rcv_next_move hact hrk
  have hq2 := quietExt_of_movesFrom (runTraceMoves r (ms₀ ++ pre ++ [m])) post
    (by rw [TR.runTrace_snoc, TR.runTrace_append]
        exact movesFrom_mono (fun _ _ h => h.2) _ _ hpost)
  rw [← TR.runTrace_append] at hq2
  have hbd : bobDoneBaseKeys (runTraceMoves r (ms₀ ++ (pre ++ m :: post))) =
      bobDoneBaseKeys (runTraceMoves r ms₀) := by
    rw [show ms₀ ++ (pre ++ m :: post) = ms₀ ++ pre ++ [m] ++ post by simp,
      quiet_bobDoneBaseKeys hq2, rcvFrame_bobDoneBaseKeys (by rwa [← TR.runTrace_snoc] at hf),
      quiet_bobDoneBaseKeys hq1]
  have hsb : TR.sentBodies (promAccBlk b mid pt) = [] := by
    rcases hmid with rfl | ⟨_, rfl, -⟩ <;> rfl
  exact ⟨by rw [TR.sentBodies_append, hsb, List.append_nil]; exact hb.1, hns', hbd ▸ hb.2.2⟩

theorem prom_invisible_nil : ∀ (δ : List Move) (tr : ExecTrace),
    MovesFrom InvisibleNoEffect tr δ → (runMoves δ tr).2 = [] ∧ visActorsFrom δ tr = []
  | [], _, _ => ⟨rfl, rfl⟩
  | m :: δ, tr, ⟨⟨hv, _⟩, hδ⟩ => by
    obtain ⟨h1, h2⟩ := prom_invisible_nil δ (m.next tr) hδ
    exact ⟨by simp only [runMoves, hv, h1, List.nil_append],
      by simp only [visActorsFrom, hv, h2, List.length_nil, List.replicate_zero, List.nil_append]⟩

/-! ## Entry and accepting-call bundles -/

/-- Entry hypotheses on the session-promotion branch of `session_recv_prekey` under `CReadyPure`. -/
structure PromEntryHyps (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (j : Nat) (e' : PromTurn) (acc : List MachineEvent) (rec b : HwBytes) : Prop where
  ready : CReadyPure interpretation r S who ok e'.records e'.sent e'.accepted e'.opkUsed acc
  who_at : who[j]? = some r.bob
  rec_lookup : e'.records r.bob = some rec
  rec_len : rec.length < 2 ^ 32 - 2 ^ 20
  pm : EligibleForSessionPromotion rec b
  canon : TR.PureTRRecordCanon r r.bob rec
  rec4 : ∃ rr : RecordRec, rec = recordBytes rr ∧ rr.current.sessionVersion = 4#32 ∧
    rr.current.receiverChains ≠ [] ∧ rr.current.senderChain.isSome = true ∧
    rr.current.pendingKyberPreKey = none
  sent_eq : e'.sent = TR.sentBodies acc
  hon : HonestIdentity interpretation r b
  pqh : ∀ q, parsePreKeyWire b = some q → PqFromHonest e'.sent q.message

/-- Bundled witness for an accepting promote call under `CReadyPure`. -/
structure PromAcceptCall (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (j : Nat) (e' : PromTurn) (mid acc : List MachineEvent)
    (rec b : HwBytes) (sm : StateAndMessage) (pf : PreKeyFields)
    (sess sess' : Session (List (BitVec 8)))
    (coins : BitVec 256) (expected : Option (List (BitVec 8)))
    (pt : List (BitVec 8)) : Prop where
  entry : PromEntryHyps interpretation r S who ok j e' acc rec b
  hj : (callStarts acc).length = j
  out : PromBinAcceptOut interpretation r rec b mid sm pf sess sess' coins expected pt
  ver : pf.inner.messageVersion = 4#8
  nodraw : mid = [] → pureDrawsCoins
      (Proofs.libsignal.Hooks2.cryptoOf' interpretation) sess.state pf.inner.senderRatchetKey = false

abbrev PromAcceptCallBy₂ := PromAcceptCall

theorem PromAcceptCall.hmid {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {e' : PromTurn} {mid acc : List MachineEvent}
    {rec b : HwBytes} {sm : StateAndMessage} {pf : PreKeyFields}
    {sess sess' : Session (List (BitVec 8))}
    {coins : BitVec 256} {expected : Option (List (BitVec 8))} {pt : List (BitVec 8)}
    (hC : PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt) :
    mid = [] ∨ ∃ rb : HwBytes, mid = [.rng rb] ∧ rb.length = 32 :=
  hC.out.hcoins.imp And.right fun ⟨rb, hm, hl, _, _⟩ => ⟨rb, hm, hl⟩

/-! ## Accept-branch obligations -/

/-- Explanation obligation on an accepting promote call: yields a `MatchedPrefix` explanation and,
when `ok j = true`, a `Clean` explanation. -/
@[expose] def PromExplainOK (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool) : Prop :=
  ∀ (j : Nat) (e' : PromTurn) (mid acc : List MachineEvent)
    (rec b : HwBytes) (sm : StateAndMessage) (pf : PreKeyFields)
    (sess sess' : Session (List (BitVec 8)))
    (coins : BitVec 256) (expected : Option (List (BitVec 8))) (pt : List (BitVec 8)),
    PromAcceptCall interpretation r S who ok j e' mid acc rec b sm pf
      sess sess' coins expected pt →
    ¬ CollisionAt interpretation r S who ok (acc ++ promAccBlk b mid pt) →
    (∃ g ms, MatchedPrefix interpretation r S who g ms (acc ++ promAccBlk b mid pt)) ∧
    (ok j = true → ∃ g ms, Clean interpretation r S who ok g ms (acc ++ promAccBlk b mid pt))

/-- Post-state `PureCRecRel` and `TRNsBound` step for a single-move receive block under `Clean`. -/
@[expose] def PromNewRec (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (p : Participant) (rec st' : HwBytes) (sent : List HwBytes)
    (acc blk : List MachineEvent) : Prop :=
  ∀ g ms₀ δ, Clean interpretation r S who ok g (ms₀ ++ δ) (acc ++ blk) →
    XplBlock interpretation r S who g ms₀ δ acc blk →
    OneMove (RecvStep p blk) (runTraceMoves r ms₀) δ →
    CHistRole interpretation r S g ms₀ → PureCRecRel interpretation r S g ms₀ p rec →
    TR.TRNsBound r ms₀ sent →
    st' ≠ [] ∧ PureCRecRel interpretation r S g (ms₀ ++ δ) p st' ∧ TR.TRNsBound r (ms₀ ++ δ) sent

abbrev PromNewRecBy₂ := PromNewRec

/-- `CHist` step across a single-move receive block under `Clean`. -/
@[expose] def PromHistStep (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool)
    (p : Participant) (rec st' : HwBytes) (acc blk : List MachineEvent) : Prop :=
  ∀ g ms₀ δ, Clean interpretation r S who ok g (ms₀ ++ δ) (acc ++ blk) →
    XplBlock interpretation r S who g ms₀ δ acc blk →
    OneMove (RecvStep p blk) (runTraceMoves r ms₀) δ →
    CHistRole interpretation r S g ms₀ → PureCRecRel interpretation r S g ms₀ p rec →
    PureCRecRel interpretation r S g (ms₀ ++ δ) p st' → CHist interpretation r S g (ms₀ ++ δ)

/-- Obligation that an accepting promote call with `mid = []` has `pureDrawsCoins = false`. -/
@[expose] def PromNoDrawOK (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool) : Prop :=
  ∀ (j : Nat) (e' : PromTurn) (acc : List MachineEvent) (rec b : HwBytes) (sm : StateAndMessage)
    (pf : PreKeyFields) (sess sess' : Session (List (BitVec 8)))
    (coins : BitVec 256) (expected : Option (List (BitVec 8))) (pt : List (BitVec 8)),
    PromAcceptCall interpretation r S who ok j e' [] acc rec b sm pf
      sess sess' coins expected pt →
    pureDrawsCoins (Proofs.libsignal.Hooks2.cryptoOf' interpretation)
      sess.state pf.inner.senderRatchetKey = false

/-! ## Entry extraction under `CReadyPure` -/

/-- Extract `PromEntryHyps` directly from `CReadyPure` and `EligibleForSessionPromotion rec b`. -/
theorem prom_entry_hyps_pure {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {e' : PromTurn} {acc : List MachineEvent} {rec b : HwBytes} (hwf : ProtocolSetupWF r)
    (hR : CReadyPure interpretation r S who ok e'.records e'.sent e'.accepted e'.opkUsed acc)
    (hwho : who[j]? = some r.bob) (hrec : e'.records r.bob = some rec)
    (hlen : rec.length < 2 ^ 32 - 2 ^ 20) (hpm : EligibleForSessionPromotion rec b)
    (hhon : HonestIdentity interpretation r b)
    (hpqh : ∀ q, parsePreKeyWire b = some q → PqFromHonest e'.sent q.message) :
    PromEntryHyps interpretation r S who ok j e' acc rec b := by
  have ⟨rr₀, _, hrec_bytes, hprev_nil, _⟩ := hpm
  have ⟨⟨g₀, ms₀, hc₀⟩, hrel, _⟩ := hR
  obtain ⟨_, _, hcr⟩ := hrel.recs hc₀ r.bob rec hrec
  rcases pureCRecRelH_single hcr ⟨rr₀, hrec_bytes, hprev_nil⟩ with htr | ⟨hab, _⟩
  · obtain ⟨_, rr, st, stateIdx, hb, hloc, _, hst_rel, _, hcanon, _, _⟩ := htr r.bob rec (by simp)
    obtain ⟨hrc_ne, hpkp⟩ :=
      Symbolic.Swarm.CREF.CliPure.RpkCli.hp3_of_bobKyberNone hrel.bkn hrec hb hloc hst_rel
    exact ⟨hR, hwho, hrec, hlen, hpm, hcanon hlen,
      ⟨rr, hb, congrArg SessionRec.sessionVersion hst_rel.2, hrc_ne,
        congrArg (fun s => s.senderChain.isSome) hst_rel.2, hpkp⟩,
      (hrel.book hc₀).1, hhon, hpqh⟩
  · exact absurd hab.symm hwf.1

theorem prom_baseKey_in_accepted {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {j : Nat} {e' : PromTurn} {acc : List MachineEvent} {rec b : HwBytes}
    (hE : PromEntryHyps interpretation r S who ok j e' acc rec b)
    {pf : PreKeyFields} (hpf : parsePreKeyWire b = some pf) :
    pf.baseKey.take 33 ∈ e'.accepted := by
  obtain ⟨rr, pf', hrec_bytes, _, hpf', hbk⟩ := hE.pm
  rw [hpf] at hpf'; injection hpf' with hpf_eq; subst hpf_eq
  rw [← hbk]; exact hE.ready.2.1.bka rr (hrec_bytes ▸ hE.rec_lookup)

end Symbolic.Swarm.CREF.CliPure
