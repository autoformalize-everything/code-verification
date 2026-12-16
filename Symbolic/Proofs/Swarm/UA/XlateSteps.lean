/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
public import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.CREF.Cli.World.HeldRecPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
public import Symbolic.Proofs.Swarm.UA.Base
public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Step-to-Move Translation Helpers and Accumulator Invariant

Shared helpers translating between `Step`-level and `Move`-level explanations: visible-entry
`.send`/`.pt` agreement (`VisSendPtEq`) and collision equivalences, `EventMatchesEntry` vs
`BytesMatchEntry` bridges, 32-byte fresh-randomness preservation (`Rand32From`), and the prefix
accumulator invariant `AccInvM`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.XlateSteps

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Bytes Participant ExecTrace Traceful TraceEntryHas)
open _root_.DY.Random (genRand genRand_eq_1)
open _root_.DY.Network (sendMessage sendMessage_eq_1 receiveMessage)
open _root_.DY.ProtocolEvent (logEvent_eq_1)
open _root_.DY.PersistentLocalState (getLocalState storeLocalState_eq_1)
open _root_.DY.PersistentGlobalState (storeGlobalState_eq_1)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent EnvEvent CliEvent)
open _root_.DY.Libsignal.PQXDH (PQXDHEvent BundleHandles BobKeyHandles PreKeyMsgHandles)
open _root_.DY.Libsignal.TripleRatchet (parseTrSignalMsg TRState guardTrace)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.CREF (SemReady)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TREvE PQEvE TRStE CEvE run_bind_fst run_bind_snd)
open Symbolic.Proofs.Swarm.Compress.CompPres (Recv32Pres)
open Symbolic.Proofs.Swarm.UA.Base (flatEvents_append)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (matchesEventsAtM_nil
  matchesEventsM_append_invisible matchesEventsM_snoc_env BrkMoveFor BrkMovesExist)
open Symbolic.Proofs.Swarm.UA.Defs (runOk flatEntry flatExit failedSend flatEvent flatEvents
  callsOf SchedFits UAMode MatchesEventsM)

/-! ## `VisSendPtEq` and Collision Equivalences -/

/-- Two visible-entry lists agree on their `.send` and `.pt` entries (`Move.reject []` adds only an
unconstrained `.recv` entry). -/
@[expose] def VisSendPtEq (v₁ v₂ : List VisEntry) : Prop :=
  v₁.filter (·.kind == .send) = v₂.filter (·.kind == .send) ∧
    v₁.filter (·.kind == .pt) = v₂.filter (·.kind == .pt)

theorem visSendPtEq_refl (v : List VisEntry) : VisSendPtEq v v := ⟨rfl, rfl⟩

theorem visSendPtEq_append {a₁ b₁ a₂ b₂ : List VisEntry}
    (ha : VisSendPtEq a₁ a₂) (hb : VisSendPtEq b₁ b₂) :
    VisSendPtEq (a₁ ++ b₁) (a₂ ++ b₂) :=
  ⟨by simp only [List.filter_append, ha.1, hb.1], by simp only [List.filter_append, ha.2, hb.2]⟩

theorem visSendPtEq_reject_nil :
    VisSendPtEq [⟨.recv, [], .unconstrained, none⟩] [] := ⟨rfl, rfl⟩

theorem ptAtoms_eq_of_visSendPtEq {v₁ v₂ : List VisEntry} (h : VisSendPtEq v₁ v₂) :
    plaintextTerms v₁ = plaintextTerms v₂ := by simp only [plaintextTerms, h.2]

theorem principalTerms_eq_of_visSendPtEq (r : ProtocolSetup) (tr : ExecTrace)
    {v₁ v₂ : List VisEntry} (h : VisSendPtEq v₁ v₂) :
    principalTerms r tr v₁ = principalTerms r tr v₂ := by simp only [principalTerms, h.1]

theorem prefixTerms_eq_of_visSendPtEq (r : ProtocolSetup) (tr : ExecTrace)
    {v₁ v₂ : List VisEntry} (h : VisSendPtEq v₁ v₂) :
    prefixTerms r tr v₁ = prefixTerms r tr v₂ := by
  simp only [prefixTerms, principalTerms_eq_of_visSendPtEq r tr h, ptAtoms_eq_of_visSendPtEq h]

theorem memoCollisionOn_iff_of_terms {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : Bytes → Prop} {tr : ExecTrace}
    {v₁ v₂ : List VisEntry} {newTerms newPts : List Bytes}
    (hpre : prefixTerms r tr v₁ = prefixTerms r tr v₂)
    (hpt : plaintextTerms v₁ = plaintextTerms v₂) :
    MemoCollisionOn interp r S g known tr v₁ newTerms newPts ↔
      MemoCollisionOn interp r S g known tr v₂ newTerms newPts := by
  simp only [MemoCollisionOn, hpre, hpt]

theorem recvRepresentations_eq {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {tr : ExecTrace}
    (htr : runTraceMoves r ms = tr) (b : HwBytes) :
    recvRepresentations interp r S g ms b = recvRepresentationsOn interp S g tr b := by
  subst htr; rfl

theorem preKeyRepresentations_eq {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {tr : ExecTrace}
    (htr : runTraceMoves r ms = tr) (b : HwBytes) :
    preKeyRepresentations interp r S g ms b = preKeyRepresentationsOn interp r S g tr b := by
  subst htr; rfl

theorem recvBody_iff (input b : HwBytes) : RecvBody input b ↔ RecvMsgBody (.recv input) b := by
  cases input <;> rfl

theorem recvCollision_iff {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {tr : ExecTrace}
    {vis : List VisEntry} {salts : List Bytes} {t : Bytes}
    (htr : runTraceMoves r ms = tr) (hsalts : honestSalts r ms = salts)
    (hpre : prefixTerms r tr (runVis r ms) = prefixTerms r tr vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    RecvCollision interp r S g ms t ↔ RecvCollisionOn interp r S g tr vis salts t := by
  subst htr; subst hsalts; unfold RecvCollision RecvCollisionOn; dsimp only
  cases parseTrSignalMsg t with
  | none => exact memoCollisionOn_iff_of_terms hpre hpt
  | some _ => exact or_congr_left (memoCollisionOn_iff_of_terms hpre hpt)

theorem reselectCollision_iff {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {tr : ExecTrace}
    {vis : List VisEntry} {salts : List Bytes} {t : Bytes}
    (htr : runTraceMoves r ms = tr) (hsalts : honestSalts r ms = salts)
    (hpre : prefixTerms r tr (runVis r ms) = prefixTerms r tr vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    ReselectCollision interp r S g ms t ↔ ReselectCollisionOn interp r S g tr vis salts t := by
  subst htr
  constructor <;>
    (rintro ⟨msg, hmsg, rk, hrk, hγ, hne, hex, hall⟩
     exact ⟨msg, hmsg, rk, hrk, hγ, hne, hex, fun t' ht' msg' hmsg' hres => by
       first
       | exact (recvCollision_iff rfl hsalts hpre hpt).mp (hall t' ht' msg' hmsg' hres)
       | exact (recvCollision_iff rfl hsalts hpre hpt).mpr (hall t' ht' msg' hmsg' hres)⟩)

theorem bobStartCollision_iff {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {tr : ExecTrace}
    {vis : List VisEntry} {salts : List Bytes} {p : PreKeyFields} {x : PreKeyRep}
    (htr : runTraceMoves r ms = tr) (hsalts : honestSalts r ms = salts)
    (hpre : prefixTerms r tr (runVis r ms) = prefixTerms r tr vis)
    (hpt : plaintextTerms (runVis r ms) = plaintextTerms vis) :
    BobSessionStartCollidesOrImplicitRejects interp r S g ms p x ↔
      BobSessionStartCollidesOrImplicitRejectsOn interp r S g tr vis salts p x := by
  subst htr; subst hsalts
  unfold BobSessionStartCollidesOrImplicitRejects BobSessionStartCollidesOrImplicitRejectsOn
  dsimp only; refine or_congr_right ?_
  cases parseTrSignalMsg x.msg with
  | none => exact memoCollisionOn_iff_of_terms hpre hpt
  | some _ => exact or_congr_left (memoCollisionOn_iff_of_terms hpre hpt)

/-! ## Step Reachability, `EventMatchesEntry` Bridges, and `pendingPreKey` Handles -/

theorem stepIn_next (c : _root_.DY.ReachabilityConfig)
    [i : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_next c x tr

theorem stepIn_ok (c : _root_.DY.ReachabilityConfig)
    [i : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_ok c x tr

theorem stepIn_pre (c : _root_.DY.ReachabilityConfig)
    [i : _root_.DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    reachability.PreCond (stepIn c x) tr = c.PreCond x tr :=
  (i.pf_pre x tr).symm

theorem step_reachable {tr : ExecTrace} {s : Step}
    (hr : tr.Reachable reachability) (hp : s.PreCond tr) :
    (s.next tr).Reachable reachability :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.step_next_reachable hr hp

theorem runSteps_reachable (ss : List Step) {tr : ExecTrace}
    (hr : tr.Reachable reachability) (hwf : StepsWF ss tr) :
    (runSteps ss tr).Reachable reachability :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.runSteps_reachable ss hr hwf

theorem invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> simp [Step.cls] at h; exact ⟨_, rfl⟩

theorem network_preCond (msg : Bytes) (tr : ExecTrace) :
    (Step.network msg).PreCond tr = msg.AttackerKnows tr :=
  stepIn_pre _root_.DY.Network.reachability msg tr

theorem attackerSend_next_eq_network (msg : Bytes) (tr : ExecTrace) :
    (Move.attackerSend msg).next tr = (Step.network msg).next tr := by
  dsimp only [Move.next, Move.act, Step.next, Step.toInput]
  rw [Symbolic.Swarm.CREF.b5_run_bind_pure_val, stepIn_next]

theorem eventMatchesEntry_of_bytesMatchEntry {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {e : MachineEvent} {v : VisEntry}
    {initIds : Option BundlePreKeyIds}
    (h : BytesMatchEntry interp r S g (eventKind e) (eventBytes e) v initIds) :
    EventMatchesEntry interp r S g e v := by
  unfold BytesMatchEntry at h; unfold EventMatchesEntry
  refine ⟨h.1, ?_⟩; have hm := h.2
  cases hl : v.layout <;> simp only [hl] at hm ⊢
  case preKeySend =>
    rcases hterms : v.terms with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, _ | _⟩⟩⟩ <;>
      simp only [SendMatches, hterms] at hm ⊢
    obtain ⟨preKeyId, spkId, kpkId, _, hwire⟩ := hm
    exact ⟨(preKeyId, spkId, kpkId), preKeyId, spkId, kpkId, rfl, hwire⟩
  case preKeyInner eks =>
    obtain ⟨t, p, hterms, hpw, _, _, hex_ek, hmsg⟩ := hm
    exact ⟨t, p, hterms, hpw, hex_ek, hmsg⟩
  all_goals exact hm

theorem bytesMatchEntry_of_eventMatchesEntry {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {e : MachineEvent} {v : VisEntry}
    {initIds : Option BundlePreKeyIds} (hv : v.layout ≠ .preKeySend)
    (hpk : ∀ eks, v.layout = .preKeyInner eks → ∀ p, parsePreKeyWire (eventBytes e) = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp (secretBytes r 0)))
    (h : EventMatchesEntry interp r S g e v) :
    BytesMatchEntry interp r S g (eventKind e) (eventBytes e) v initIds := by
  unfold EventMatchesEntry at h; unfold BytesMatchEntry
  refine ⟨h.1, ?_⟩; have hm := h.2
  cases hl : v.layout <;> simp only [hl] at hm ⊢
  case preKeySend => exact absurd hl hv
  case preKeyInner eks =>
    obtain ⟨t, p, hterms, hpw, hex_ek, hmsg⟩ := hm
    obtain ⟨hver, hik⟩ := hpk eks hl p hpw
    exact ⟨t, p, hterms, hpw, hver, hik, hex_ek, hmsg⟩
  all_goals exact hm

theorem eventMatchesEntry_recv_iff {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {b : HwBytes} {v : VisEntry}
    {initIds : Option BundlePreKeyIds} (hv : v.layout ≠ .preKeySend)
    (hpk : ∀ eks, v.layout = .preKeyInner eks → ∀ p, parsePreKeyWire b = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp (secretBytes r 0))) :
    EventMatchesEntry interp r S g (.recv b) v ↔ BytesMatchEntry interp r S g .recv b v initIds :=
  ⟨bytesMatchEntry_of_eventMatchesEntry hv hpk, eventMatchesEntry_of_bytesMatchEntry (e := .recv b)⟩

theorem eventMatchesEntry_rng_iff {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {b : HwBytes} {v : VisEntry}
    {initIds : Option BundlePreKeyIds}
    (hv : v.layout ≠ .preKeySend) (hv2 : ∀ eks, v.layout ≠ .preKeyInner eks) :
    EventMatchesEntry interp r S g (.rng b) v ↔ BytesMatchEntry interp r S g .rng b v initIds :=
  ⟨bytesMatchEntry_of_eventMatchesEntry hv (fun eks h => absurd h (hv2 eks)),
   eventMatchesEntry_of_bytesMatchEntry (e := .rng b)⟩

theorem eventMatchesEntry_accept_iff {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {b : HwBytes} {v : VisEntry}
    {initIds : Option BundlePreKeyIds}
    (hv : v.layout ≠ .preKeySend) (hv2 : ∀ eks, v.layout ≠ .preKeyInner eks) :
    EventMatchesEntry interp r S g (.accept b) v ↔
      BytesMatchEntry interp r S g .accept b v initIds :=
  ⟨bytesMatchEntry_of_eventMatchesEntry hv (fun eks h => absurd h (hv2 eks)),
   eventMatchesEntry_of_bytesMatchEntry (e := .accept b)⟩

theorem pendingPreKey_handles_of_reachable {tr : ExecTrace}
    (hreach : tr.Reachable reachability) {stateIdx : Nat} {ek ct : Bytes}
    (hppk : pendingPreKey tr stateIdx = some (ek, ct)) :
    ∃ ekIdx ctIdx, tr.getMessageSentAt ekIdx = some ek ∧ tr.getMessageSentAt ctIdx = some ct := by
  unfold pendingPreKey _root_.DY.ExecTrace.getLocalStateAt sessionHandshakeEvents at hppk
  split at hppk
  · dsimp only at hppk; split at hppk
    · simp at hppk
    · obtain ⟨pEv₀, hpq_mem, hi⟩ := List.exists_of_findSome?_eq_some hppk
      obtain ⟨i, _, hce_get⟩ := List.mem_filterMap.mp hpq_mem
      rcases hce : tr.getEventAt ComposedEvent i with _ | ⟨s, d⟩
      · simp [hce] at hce_get
      · simp only [hce] at hce_get; split at hce_get
        · rcases hpq : tr.getEventAt PQXDHEvent d with _ | pEv
          · simp [hpq] at hce_get
          · simp only [hpq, Option.some.injEq] at hce_get; subst pEv₀
            cases pEv with
            | AliceDone a b ikA ikB spk pqpk opk ek₀ ct₀ keys =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hi; rcases hi with ⟨rfl, rfl⟩
              have hlog := (_root_.DY.Trace.EventLoggedAt_eq_getEventAt _ d tr).mpr hpq
              obtain ⟨t, _, rfl, hslot, -⟩ :=
                (Symbolic.Swarm.COMPOSED.CompInv.spqrInv_of_reachable tr hreach).aliceDone
                  a b ikA ikB spk pqpk opk ek₀ ct₀ keys d hlog
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnet_ek, hnet_ct, hlog'⟩ := hslot
              have hpq' := (_root_.DY.Trace.EventLoggedAt_eq_getEventAt _ (t + 5) tr).mp hlog'
              rw [hpq] at hpq'; injection hpq' with had_eq; cases had_eq
              exact ⟨t + 3, t + 4,
                by simp [_root_.DY.Trace.getMessageSentAt_eq_1,
                    Symbolic.Swarm.COMPOSED.CompInv.NetAt] at hnet_ek ⊢; simp [hnet_ek],
                by simp [_root_.DY.Trace.getMessageSentAt_eq_1,
                    Symbolic.Swarm.COMPOSED.CompInv.NetAt] at hnet_ct ⊢; simp [hnet_ct]⟩
            | _ => simp at hi
        · simp at hce_get
  · simp at hppk

theorem encSend_some_eq_encSendEntry (tr tr' : ExecTrace) {stateIdx ekIdx ctIdx : Nat}
    {ek ct : Bytes} (hppk : pendingPreKey tr stateIdx = some (ek, ct))
    (hek : tr.getMessageSentAt ekIdx = some ek) (hct : tr.getMessageSentAt ctIdx = some ct) :
    encSend tr tr' (some (ekIdx, ctIdx)) = encSendEntry tr tr' stateIdx true := by
  unfold encSend encSendEntry received
  cases lastSent tr tr' <;> simp [hppk, hek, hct]

theorem gamma_randTerm_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (idx n : Nat) (hn : n ≠ 0) :
    gamma interp S g (randTerm idx n) = g.σ idx n :=
  Symbolic.Proofs.Swarm.UA.SlotInitTransfer.gamma_randTerm_eq interp S g idx n hn

private theorem exposures_mem_props {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') :
    v.kind = .leak ∧ v.layout ≠ .preKeySend ∧ ∀ eks, v.layout ≠ .preKeyInner eks := by
  unfold exposures at hv
  rcases List.mem_append.mp hv with h | h <;>
    (obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp h
     first | unfold pqExposureAt at hj | unfold trExposureAt at hj
     split at hj <;> simp at hj <;> subst hj <;> exact ⟨rfl, nofun, fun _ => nofun⟩)

theorem exposures_kind {tr tr' : ExecTrace} {v : VisEntry} (hv : v ∈ exposures tr tr') :
    v.kind = .leak := (exposures_mem_props hv).1

theorem exposures_layout_ne_preKeySend {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') : v.layout ≠ .preKeySend := (exposures_mem_props hv).2.1

theorem exposures_layout_ne_preKeyInner {tr tr' : ExecTrace} {v : VisEntry}
    (hv : v ∈ exposures tr tr') (eks : List Bytes) : v.layout ≠ .preKeyInner eks :=
  (exposures_mem_props hv).2.2 eks

private theorem decVis_mem_props {tr tr' : ExecTrace} {stateIdx msgIdx : Nat} {wrapped : Bool}
    {v : VisEntry} (hv : v ∈ decVis tr tr' stateIdx msgIdx wrapped) :
    v.layout ≠ .preKeySend ∧ (v.kind ≠ .recv → ∀ eks, v.layout ≠ .preKeyInner eks) := by
  unfold decVis at hv
  rcases List.mem_append.mp hv with h | h
  · rcases List.mem_append.mp h with h | h
    · cases hget : tr.getMessageSentAt msgIdx <;> simp [hget] at h; subst h
      exact ⟨by cases wrapped <;> exact nofun, fun hk => absurd rfl hk⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact ⟨nofun, fun _ _ => nofun⟩
  · cases hrp : receivedPlaintext tr tr' <;> simp [hrp] at h; subst h
    exact ⟨nofun, fun _ _ => nofun⟩

theorem decVis_layout_ne_preKeySend {tr tr' : ExecTrace} {stateIdx msgIdx : Nat} {wrapped : Bool}
    {v : VisEntry} (hv : v ∈ decVis tr tr' stateIdx msgIdx wrapped) : v.layout ≠ .preKeySend :=
  (decVis_mem_props hv).1

theorem decVis_layout_ne_preKeyInner_of_kind_ne_recv {tr tr' : ExecTrace} {stateIdx msgIdx : Nat}
    {wrapped : Bool} {v : VisEntry} (hv : v ∈ decVis tr tr' stateIdx msgIdx wrapped)
    (hk : v.kind ≠ .recv) (eks : List Bytes) : v.layout ≠ .preKeyInner eks :=
  (decVis_mem_props hv).2 hk eks

theorem encDraws_kind {rs : List (Bytes × Nat)} {v : VisEntry}
    (hv : v ∈ encDraws rs) : v.kind = .pt ∨ v.kind = .rng := by
  cases rs with
  | nil => cases hv
  | cons _ _ =>
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Or.inl rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; exact Or.inr rfl

theorem encSendEntry_kind {tr tr' : ExecTrace} {stateIdx : Nat} {wrapped : Bool}
    {v : VisEntry} (hv : v ∈ encSendEntry tr tr' stateIdx wrapped) : v.kind = .send := by
  unfold encSendEntry at hv
  rcases hls : lastSent tr tr' with _ | w
  · simp [hls] at hv
  · cases wrapped <;> (rcases hppk : pendingPreKey tr stateIdx with _ | _ <;> simp [hls, hppk] at hv) <;>
      (subst hv; rfl)

theorem encSend_kind {tr tr' : ExecTrace} {wrap : Option (Nat × Nat)} {v : VisEntry}
    (hv : v ∈ encSend tr tr' wrap) : v.kind = .send := by
  unfold encSend at hv
  rcases hls : lastSent tr tr' with _ | w
  · simp [hls] at hv
  · rcases wrap with _ | ⟨_, _⟩ <;> (simp only [hls, List.mem_singleton] at hv; subst hv; rfl)

theorem run_bind_pure_isSome {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => pure ()).run tr).1.isSome = (x.run tr).1.isSome := by
  rw [run_bind_fst]; rcases (x.run tr).1 with _ | _ <;> simp [Traceful.run_pure]

theorem run_bind_pure_snd {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => pure ()).run tr).2.val = (x.run tr).2.val := by
  rw [run_bind_snd]; rcases (x.run tr).1 with _ | _ <;> simp [Traceful.run_pure]

theorem messageEncrypt_fail_not_ok (me : Participant) (stateIdx coinsLen : Nat)
    (tr : ExecTrace) :
    (Step.messageEncrypt me stateIdx coinsLen (tr.length + 3)).ok tr = false := by
  dsimp only [Step.ok, Step.toInput]; erw [stepIn_ok]
  change ((_root_.DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen
      (tr.length + 3)).run tr).1.isSome = false
  unfold _root_.DY.Libsignal.TripleRatchet.messageEncrypt
  rw [run_bind_fst]
  rcases hst : ((getLocalState me stateIdx : Traceful TRState).run tr).1 with _ | st
  · rfl
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd me stateIdx tr]; dsimp only
    by_cases hns : st.ns = _root_.DY.Libsignal.TripleRatchet.u32Max
    · simp [_root_.guard, hns, run_bind_fst, Traceful.run_failure]
    · simp only [_root_.guard, hns, ne_eq, not_false_eq_true, ↓reduceIte]
      have hgen : ∀ (n : Nat) (t : ExecTrace),
          ((genRand n).run t).1 = some (randTerm t.length n) ∧
          ((genRand n).run t).2.val = t.append (RndE n) := fun n t => by
        simp [genRand_eq_1, _root_.DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk,
          Traceful.run_pure, randTerm]
      have hsend : ∀ (m : Bytes) (t : ExecTrace),
          ((sendMessage m).run t).1 = some t.length ∧
          ((sendMessage m).run t).2.val = t.append (NetE m) := fun m t => by
        simp [sendMessage_eq_1, _root_.DY.appendEntry_eq_1, Traceful.run_mk]
      rw [run_bind_fst, Traceful.run_pure]; dsimp only
      rw [run_bind_fst, (hgen 32 tr).1, (hgen 32 tr).2]; dsimp only
      rw [run_bind_fst, (hgen coinsLen _).1, (hgen coinsLen _).2]; dsimp only
      rw [run_bind_fst, (hsend _ _).1, (hsend _ _).2]; dsimp only
      rw [run_bind_fst, Symbolic.Swarm.COMPOSED.CompTrace.receiveMessage_fst,
        Symbolic.Swarm.CREF.at?_ge_length _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2])]
      rfl

theorem aliceStart_ok_trOfOut {a b : Participant} {idStateIdx regIdxB : Nat}
    {bh : BundleHandles} {tr : ExecTrace}
    (hok : (Step.aliceStart a b idStateIdx regIdxB bh).ok tr = true) :
    ∃ o, (Move.aliceStart a b idStateIdx regIdxB bh 35).next tr =
      Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b o := by
  dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok
  change ((_root_.DY.Libsignal.Composed.aliceStart a b idStateIdx regIdxB bh).run tr).1.isSome =
    true at hok
  have hlen_ge : tr.length + 4 ≤
      ((Move.aliceStart a b idStateIdx regIdxB bh 35).next tr).length := by
    rw [Symbolic.Swarm.CREF.b5_aliceStart_next]
    sym_zeta_simp [_root_.DY.Libsignal.Composed.aliceStart_eq_inline] at hok ⊢
    rw [run_bind_fst] at hok; rw [run_bind_snd]
    rcases h1 : ((_root_.DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).1
      with _ | o
    · simp [h1] at hok
    · have hle := _root_.DY.Trace.length_le _ _
        ((_root_.DY.Libsignal.PQXDH.aliceHandshake a b idStateIdx regIdxB bh).run tr).2.property
      dsimp only
      simp only [genRand_eq_1, sendMessage_eq_1, _root_.DY.Libsignal.TripleRatchet.traceLength,
        logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, _root_.DY.appendEntry_eq_1,
        Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, DY.Trace.append_eq_1,
        DY.Trace.length_eq_2]
      omega
  rcases Symbolic.Swarm.CREF.aliceStart_next_cases a b idStateIdx regIdxB bh 35 tr with
    h0 | h1 | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h3⟩
  · rw [h0] at hlen_ge; omega
  · rw [h1] at hlen_ge; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hlen_ge; omega
  · exact ⟨_, h3⟩

/-! ## Fresh 32-Byte Draw Preservation (`Rand32From`) -/

private def Rand32From (tr₀ tr' : ExecTrace) : Prop :=
  ∀ i, tr₀.length ≤ i → ∀ (e : _root_.DY.Random.ExecEntryT), tr'.at? i = some e → e.length = 32

private theorem rand32From_refl (tr₀ : ExecTrace) : Rand32From tr₀ tr₀ := fun i hi _ he => by
  rw [Symbolic.Swarm.CREF.at?_ge_length tr₀ hi] at he; cases he

private theorem r32_append {E : Type} [_root_.DY.ExecTraceTypes.Has E]
    {tr₀ tr : ExecTrace} (e : E)
    (he : ∀ r : _root_.DY.Random.ExecEntryT,
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
        Option _root_.DY.Random.ExecEntryT) = some r → r.length = 32)
    (h : Rand32From tr₀ tr) : Rand32From tr₀ (tr.append e) := by
  intro i hi r hr
  by_cases hlt : i < tr.length
  · rw [Symbolic.Swarm.CREF.TR.at?_append_of_lt tr e hlt] at hr; exact h i hi r hr
  · by_cases heq : i = tr.length
    · subst heq
      rw [Symbolic.Swarm.CREF.TR.at?_append_eq_of_proj tr e rfl _ rfl] at hr
      exact he r hr
    · have hge : (tr.append e).length ≤ i := by
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
      rw [Symbolic.Swarm.CREF.at?_ge_length _ hge] at hr; cases hr

private theorem r32_other {E : Type} [_root_.DY.ExecTraceTypes.Has E]
    {tr₀ tr : ExecTrace} (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option _root_.DY.Random.ExecEntryT) = none)
    (h : Rand32From tr₀ tr) : Rand32From tr₀ (tr.append e) :=
  r32_append e (by simp [hnone]) h

private theorem rand32_recv32Pres (tr₀ : ExecTrace) :
    Recv32Pres (Rand32From tr₀) (fun _ _ => True) where
  net _ := r32_other (NetE _) rfl
  rnd32 := r32_append (RndE 32) fun r hr => by
    change some (RndE 32) = some r at hr; injection hr with h1; rw [← h1]
  pqEv _ _ := r32_other (PQEvE _) rfl
  trEv _ := r32_other (TREvE _) rfl
  cEv _ := r32_other (CEvE _) rfl
  trSt _ _ _ := r32_other (TRStE _ _) rfl
  fromTrace _ _ _ _ _ := trivial

private theorem newRandoms_all_32_of_rand32From {tr tr' : ExecTrace} (h : Rand32From tr tr') :
    ∀ r ∈ newRandoms tr tr', ∃ ts, r = (randTerm ts 32, 32) := by
  intro r hr; unfold newRandoms newIndices at hr
  obtain ⟨i, hi, hmap⟩ := List.mem_filterMap.mp hr
  simp only [List.mem_range'_1] at hi
  rcases hat : (tr'.at? i : Option _root_.DY.Random.ExecEntryT) with _ | e
  · simp [hat] at hmap
  · simp only [hat, Option.map_some, Option.some.injEq] at hmap
    exact ⟨i, by rw [← hmap, h i hi.1 e hat]⟩

theorem bobStart_newRandoms_32 (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) (tr : ExecTrace) :
    ∀ r ∈ newRandoms tr ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr),
      ∃ ts, r = (randTerm ts 32, 32) := by
  apply newRandoms_all_32_of_rand32From
  dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
  exact (rand32_recv32Pres tr).bobStart b a kh regIdxA mh pqIdx spqrMsgIdx
    (fun _ _ => trivial) tr (rand32From_refl tr)

theorem messageDecrypt_newRandoms_32 (me : Participant) (stateIdx msgIdx pqIdx : Nat)
    (spqrMsgIdx : UInt32) (tr : ExecTrace) :
    ∀ r ∈ newRandoms tr ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr),
      ∃ ts, r = (randTerm ts 32, 32) := by
  apply newRandoms_all_32_of_rand32From
  dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
  exact (rand32_recv32Pres tr).messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx
    tr (rand32From_refl tr)

theorem messageDecryptSkipped_newRandoms_32 (me : Participant)
    (stateIdx msgIdx skIdx pqIdx : Nat) (spqrMsgIdx : UInt32) (tr : ExecTrace) :
    ∀ r ∈ newRandoms tr
        ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr),
      ∃ ts, r = (randTerm ts 32, 32) := by
  apply newRandoms_all_32_of_rand32From
  dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
  exact (rand32_recv32Pres tr).messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx
    tr (rand32From_refl tr)

theorem list_split_of_getElem? {α : Type} :
    ∀ {l : List α} {i : Nat} {x : α}, l[i]? = some x → l = l.take i ++ x :: l.drop (i + 1)
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h; subst h; rfl
  | a :: _, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    exact congrArg (a :: ·) (list_split_of_getElem? h)

theorem snoc_getElem?_cases {α : Type} {xs : List α} {x y : α} {i : Nat}
    (h : (xs ++ [x])[i]? = some y) :
    (i < xs.length ∧ xs[i]? = some y ∧ (xs ++ [x]).take i = xs.take i) ∨
      (i = xs.length ∧ y = x ∧ (xs ++ [x]).take i = xs) := by
  by_cases hlt : i < xs.length
  · rw [List.getElem?_append_left hlt] at h
    exact Or.inl ⟨hlt, h, List.take_append_of_le_length hlt.le⟩
  · have hi_lt : i < (xs ++ [x]).length := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_append, List.length_singleton] at hi_lt
    have hi_eq : i = xs.length := by omega
    subst hi_eq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, Option.some.injEq] at h
    exact Or.inr ⟨rfl, h.symm, by simp⟩

def NoReadColAt (interp : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (τ : List MachineEvent) : Prop :=
  ∀ (i : Nat) (τ₁ : List MachineEvent) (e : MachineEvent) (τ₂ : List MachineEvent) (m : Move),
    τ = τ₁ ++ e :: τ₂ → ms[i]? = some m →
    List.Forall₂ (EventMatchesEntry interp r S g) τ₁ (runVis r (ms.take i)) →
    ¬ MoveReadsCollidingMsg interp r S g (ms.take i) e m

theorem not_readCollision_of_noReadColAt {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {τ : List MachineEvent}
    (h : NoReadColAt interp r S g ms τ) : ¬ ReadCollision interp r S g ms τ :=
  fun ⟨i, τ₁, e, τ₂, m, hsplit, hmi, hF₁, _, hcol⟩ => h i τ₁ e τ₂ m hsplit hmi hF₁ hcol

theorem readColMove_vis_pos {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre : List Move} {e : MachineEvent} {m : Move}
    (hcol : MoveReadsCollidingMsg interp r S g pre e m) :
    0 < (m.vis (runTraceMoves r pre)).length := by
  cases m <;> simp only [MoveReadsCollidingMsg] at hcol
  case decrypt | decryptSkipped =>
    obtain ⟨_, _, _, hmsg, _⟩ := hcol; simp [Move.vis, decVis, hmsg]
  case bobStart shown =>
    obtain ⟨hsh, _⟩ := hcol
    obtain ⟨k, rfl⟩ : ∃ k, shown = k + 1 := ⟨shown - 1, by omega⟩
    simp [Move.vis, bobVis]

theorem noReadColAt_snoc {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move} {m : Move}
    {τ blk : List MachineEvent}
    (hmp : MatchedPrefix interp r S who g ms τ)
    (hnr : NoReadColAt interp r S g ms τ)
    (hm : ∀ e τ₂, blk = e :: τ₂ → ¬ MoveReadsCollidingMsg interp r S g ms e m) :
    NoReadColAt interp r S g (ms ++ [m]) (τ ++ blk) := by
  intro i τ₁ e τ₂ m_i hsplit hmi hF₁ hcol
  rcases snoc_getElem?_cases hmi with ⟨hlt, hmi', htk⟩ | ⟨rfl, rfl, htk⟩
  · rw [htk] at hF₁ hcol
    have hpos := readColMove_vis_pos hcol
    have hms_split := list_split_of_getElem? hmi'
    have hlen_lt : τ₁.length < τ.length := by
      rw [hF₁.length_eq, matchedPrefix_length_eq hmp]
      conv_rhs => rw [hms_split]
      rw [runVis_append]; simp only [runMoves, List.length_append]; omega
    have hτ₁_eq : τ.take τ₁.length = τ₁ := by
      rw [← List.take_append_of_le_length hlen_lt.le (l₂ := blk), hsplit]; simp
    have he_eq : τ[τ₁.length]? = some e := by
      rw [← List.getElem?_append_left hlen_lt (l₂ := blk), hsplit]; simp
    have hτ_split := list_split_of_getElem? he_eq; rw [hτ₁_eq] at hτ_split
    exact hnr i τ₁ e (τ.drop (τ₁.length + 1)) m_i hτ_split hmi' hF₁ hcol
  · rw [htk] at hF₁ hcol
    have hlen_eq : τ.length = τ₁.length := by rw [matchedPrefix_length_eq hmp, hF₁.length_eq]
    exact hm e τ₂ (List.append_inj hsplit hlen_eq).2 hcol

/-! ## Accumulator Invariant and Network Steppers -/

private theorem callStarts_rng_map :
    ∀ (ps : List HwBytes) (τ : List MachineEvent), callStarts (ps.map .rng ++ τ) = callStarts τ
  | [], _ => rfl
  | _ :: ps, τ => callStarts_rng_map ps τ

theorem callStarts_eq_of_coinSplit {σ τ : List MachineEvent} (hcs : CoinSplit σ τ) :
    callStarts τ = callStarts σ := by
  induction hcs with
  | nil => rfl
  | keep _ _ ih => simp only [callStarts] at ih ⊢; simp [List.filter_cons, ih]
  | split _ _ _ ih => rw [callStarts_rng_map]; simp only [callStarts, List.filter_cons]; exact ih

theorem honestKeysFrom_append :
    ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace),
      honestKeysFrom tr (ms₁ ++ ms₂) =
        honestKeysFrom tr ms₁ ++ honestKeysFrom (runMoves ms₁ tr).1 ms₂
  | [], _, _ => rfl
  | m :: ms₁, ms₂, tr => by
    simp only [List.cons_append, honestKeysFrom, runMoves, List.append_assoc]
    exact congrArg _ (honestKeysFrom_append ms₁ ms₂ (m.next tr))

theorem honestKeysOf_append :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      honestKeysOf tr (ss₁ ++ ss₂) =
        honestKeysOf tr ss₁ ++ honestKeysOf (runSteps ss₁ tr) ss₂
  | [], _, _ => rfl
  | s :: ss₁, ss₂, tr => by
    simp only [List.cons_append, honestKeysOf, runSteps, List.append_assoc]
    exact congrArg _ (honestKeysOf_append ss₁ ss₂ (s.next tr))

def PrekeyCallsPos (r : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ (i : Nat) (m : Move), ms[i]? = some m → m.prekeyPath?.isSome = true →
    0 < callCount (m.vis (runTraceMoves r (ms.take i)))

theorem prekeyCallsPos_snoc {r : ProtocolSetup} {ms : List Move} {m : Move}
    (h : PrekeyCallsPos r ms)
    (hm : m.prekeyPath?.isSome = true → 0 < callCount (m.vis (runTraceMoves r ms))) :
    PrekeyCallsPos r (ms ++ [m]) := fun i mi hmi hp => by
  rcases snoc_getElem?_cases hmi with ⟨_, hmi', htk⟩ | ⟨rfl, rfl, htk⟩
  · rw [htk]; exact h i mi hmi' hp
  · rw [htk]; exact hm hp

theorem pathFaithful_append_of_prekeyCallsPos {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost}
    {ms : List Move} {τ : List MachineEvent}
    (hmp : MatchedPrefix interp r S who g ms τ)
    (hpos : PrekeyCallsPos r ms) (blk : List MachineEvent) :
    PathFaithful interp r S g ms (τ ++ blk) := by
  intro i m promote b p hmi hp hcs hpw
  have hcpos := hpos i m hmi (by simp [hp])
  have hms_split := list_split_of_getElem? hmi
  have hcc_lt : callCount (runVis r (ms.take i)) < (callStarts τ).length := by
    rw [← matchedPrefix_callCount_eq hmp]
    conv_rhs => rw [hms_split]
    rw [runVis_append]; simp only [runMoves, callCount_append]; omega
  rw [callStarts_append, List.getElem?_append_left hcc_lt] at hcs
  exact hmp.2.2.2.1 i m promote b p hmi hp hcs hpw

@[expose] def OutcomeFaithfulCli2 (r : ProtocolSetup) (ok : Nat → Bool) (ms : List Move) : Prop :=
  ∀ (i : Nat) (m : Move), ms[i]? = some m →
    let tr := runTraceMoves r (ms.take i)
    let vs := m.vis tr
    vs.any (fun v => v.kind == .recv || v.kind == .pt) →
    ok (callCount (runVis r (ms.take i))) = true →
    vs.any (fun v => v.kind == .send || v.kind == .accept) ∨
      (eventIdx isAliceDone tr (m.next tr)).isSome

theorem outcomeFaithfulCli2_snoc {r : ProtocolSetup} {ok : Nat → Bool} {ms : List Move}
    {m : Move} (h : OutcomeFaithfulCli2 r ok ms)
    (hm : (m.vis (runTraceMoves r ms)).any (fun v => v.kind == .recv || v.kind == .pt) →
      ok (callCount (runVis r ms)) = true →
      (m.vis (runTraceMoves r ms)).any (fun v => v.kind == .send || v.kind == .accept) ∨
        (eventIdx isAliceDone (runTraceMoves r ms) (m.next (runTraceMoves r ms))).isSome) :
    OutcomeFaithfulCli2 r ok (ms ++ [m]) := fun i mi hmi => by
  rcases snoc_getElem?_cases hmi with ⟨_, hmi', htk⟩ | ⟨rfl, rfl, htk⟩
  · simpa [htk] using h i mi hmi'
  · simpa [htk] using hm

theorem rngLengthsFaithfulCli_snoc {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {m : Move}
    (h : RngLengthsFaithfulCli interp r S g ms)
    (hm : (m.vis (runTraceMoves r ms)).any (fun v => v.kind == .recv) →
      ∀ (v : VisEntry) (t : Bytes),
        v ∈ m.vis (runTraceMoves r ms) → v.kind = .rng → v.layout = .single → v.terms = [t] →
        (gamma interp S g t).length = 32) :
    RngLengthsFaithfulCli interp r S g (ms ++ [m]) := fun i mi hmi => by
  rcases snoc_getElem?_cases hmi with ⟨_, hmi', htk⟩ | ⟨rfl, rfl, htk⟩
  · simpa [htk] using h i mi hmi'
  · simpa [htk] using hm

@[expose] def StateLoadSub (r : ProtocolSetup) (ms : List Move) (ss : List Step) : Prop :=
  ∀ (j : Nat) (mj : Move) (p : Participant) (k : Nat) (b : Bool),
    ms[j]? = some mj → mj.stateLoad? = some (p, k, b) →
    ∃ (i : Nat) (si : Step), ss[i]? = some si ∧ si.stateLoad? = some (p, k, b) ∧
      ((mj.act.run (runTraceMoves r (ms.take j))).1.isSome = si.ok (runTrace r (ss.take i)))

theorem stateLoadSub_append_steps {r : ProtocolSetup} {ms : List Move} {ss : List Step}
    (h : StateLoadSub r ms ss) (ss' : List Step) : StateLoadSub r ms (ss ++ ss') := by
  intro j mj p k b hmj hld
  obtain ⟨i, si, hsi, hsil, hok⟩ := h j mj p k b hmj hld
  have hlt : i < ss.length := (List.getElem?_eq_some_iff.mp hsi).1
  exact ⟨i, si, by rwa [List.getElem?_append_left hlt], hsil,
    by rwa [List.take_append_of_le_length hlt.le]⟩

theorem stateLoadSub_snoc_none {r : ProtocolSetup} {ms : List Move} {ss : List Step}
    {m : Move} (h : StateLoadSub r ms ss) (hm : m.stateLoad? = none) :
    StateLoadSub r (ms ++ [m]) ss := fun j mj p k b hmj hld => by
  rcases snoc_getElem?_cases hmj with ⟨_, hmj', htk⟩ | ⟨rfl, rfl, _⟩
  · rw [htk]; exact h j mj p k b hmj' hld
  · simp [hm] at hld

theorem stateLoadSub_snoc_step {r : ProtocolSetup} {ms : List Move} {ss : List Step}
    {m : Move} {s : Step} (h : StateLoadSub r ms ss)
    (hld_eq : m.stateLoad? = s.stateLoad?)
    (hok_eq : (m.act.run (runTraceMoves r ms)).1.isSome = s.ok (runTrace r ss)) :
    StateLoadSub r (ms ++ [m]) (ss ++ [s]) := fun j mj p k b hmj hld => by
  rcases snoc_getElem?_cases hmj with ⟨_, hmj', htk⟩ | ⟨rfl, rfl, htk⟩
  · rw [htk]; exact stateLoadSub_append_steps h [s] j mj p k b hmj' hld
  · refine ⟨ss.length, s, by simp, hld_eq ▸ hld, ?_⟩
    rw [htk, List.take_left]; exact hok_eq

/-- Parametric translation accumulator relating a clean move trace `(τ, ms)` on
`flatEvents evs_acc` to a step trace `(ss_acc, vis_acc)` matching `evs_acc` under `UAMode m` with
identical `runTrace`, honest keys, and send/plaintext terms. -/
structure AccInvM (m : UAMode) (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool) (g : Ghost)
    (evs_acc : List CliEvent) (ss_acc : List Step) (vis_acc : List VisEntry)
    (τ : List MachineEvent) (ms : List Move) : Prop where
  cs : CoinSplit (flatEvents evs_acc) τ
  clean : Clean interp r S who ok g ms τ
  nr : NoReadColAt interp r S g ms τ
  ppos : PrekeyCallsPos r ms
  out2 : OutcomeFaithfulCli2 r ok ms
  rng32 : RngLengthsFaithfulCli interp r S g ms
  tr_eq : runTraceMoves r ms = runTrace r ss_acc
  keys_eq : honestKeysFrom (setupTrace r) ms = honestKeysOf (setupTrace r) ss_acc
  vpt : VisSendPtEq (runVis r ms) vis_acc
  mev : MatchesEventsM m interp r S g (setupTrace r) ss_acc evs_acc vis_acc
  sload : StateLoadSub r ms ss_acc

theorem accInvM_nil {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (hwf : ProtocolSetupWF r) (hS : SemReady interp r S)
    (who : List Participant) (ok : Nat → Bool) {g : Ghost}
    (hcompat : GhostAndSemMatchSetup interp r S g) :
    AccInvM m interp r S who ok g [] [] [] [] [] := by
  have hm0 := Symbolic.Swarm.CREF.CliPure.init_matchedPrefix_nil hwf hS who
  have hvis0 : runVis r [] = [] := List.eq_nil_of_length_eq_zero hm0.2.2.2.2.2.length_eq.symm
  have hmp : MatchedPrefix interp r S who g [] [] :=
    ⟨hcompat, Symbolic.Swarm.CREF.TR.modelRun_nil r hwf,
      by simp [RoleFaithful], by simp [PathFaithful], by simp [ReadFaithful],
      by rw [hvis0]; exact .nil⟩
  have hnr : NoReadColAt interp r S g [] [] := fun _ _ _ _ _ h => by simp at h
  exact ⟨.nil, ⟨⟨hmp, fun _ _ hi => nomatch hi⟩, not_readCollision_of_noReadColAt hnr⟩,
    hnr, (fun _ _ hi => nomatch hi), (fun _ _ hi => nomatch hi), (fun _ _ hi => nomatch hi),
    rfl, rfl, (by rw [hvis0]; exact visSendPtEq_refl []),
    matchesEventsAtM_nil (fun _ hx => nomatch hx), (fun _ _ _ _ _ hi => nomatch hi)⟩

/-- Extends `AccInvM` by a move `m` with no visible entries and a step `s` with the same next trace
whose CLI events flatten to `[]`. -/
theorem accInvM_step_hidden {mode : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc evs_new : List CliEvent} {ss_acc : List Step} {vis_acc v : List VisEntry}
    {τ : List MachineEvent} {ms : List Move} {m : Move} {s : Step}
    (h : AccInvM mode interp r S who ok g evs_acc ss_acc vis_acc τ ms)
    (hnext : m.next (runTraceMoves r ms) = s.next (runTraceMoves r ms))
    (hvis : m.vis (runTraceMoves r ms) = [])
    (hppath : m.prekeyPath? = none) (hsload : m.stateLoad? = none)
    (hkm : ∀ tr : ExecTrace, honestKeysFrom tr [m] = [])
    (hks : ∀ tr : ExecTrace, honestKeysOf tr [s] = [])
    (hfe : flatEvents evs_new = [])
    (hvpt : VisSendPtEq [] v)
    (hcl : Clean interp r S who ok g (ms ++ [m]) τ)
    (hmev : MatchesEventsM mode interp r S g (setupTrace r) (ss_acc ++ [s]) (evs_acc ++ evs_new)
      (vis_acc ++ v)) :
    AccInvM mode interp r S who ok g (evs_acc ++ evs_new) (ss_acc ++ [s]) (vis_acc ++ v) τ
      (ms ++ [m]) := by
  refine ⟨?_, hcl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmev, ?_⟩
  · rw [flatEvents_append, hfe, List.append_nil]; exact h.cs
  · simpa using noReadColAt_snoc (m := m) (blk := []) h.clean.1.1 h.nr (fun _ _ hb => nomatch hb)
  · exact prekeyCallsPos_snoc h.ppos (fun hp => by rw [hppath] at hp; cases hp)
  · exact outcomeFaithfulCli2_snoc h.out2 (by simp [hvis])
  · exact rngLengthsFaithfulCli_snoc h.rng32 (by simp [hvis])
  · rw [runTrace_snoc, Base.runTrace_append, runSteps, runSteps, hnext, h.tr_eq]
  · rw [honestKeysFrom_append, honestKeysOf_append, hkm, hks, h.keys_eq]
  · rw [runVis_snoc, hvis]; exact visSendPtEq_append h.vpt hvpt
  · exact stateLoadSub_append_steps (stateLoadSub_snoc_none h.sload hsload) [s]

private theorem attackerSend_clean_vis {mode : UAMode} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {evs_acc : List CliEvent} {ss_acc : List Step} {vis_acc : List VisEntry}
    {τ : List MachineEvent} {ms : List Move} {s : Step} (msg : Bytes)
    (h : AccInvM mode interp r S who ok g evs_acc ss_acc vis_acc τ ms)
    (hnext : (Move.attackerSend msg).next (runTraceMoves r ms) = s.next (runTraceMoves r ms))
    (hs_pre : s.PreCond (runTrace r ss_acc)) :
    Clean interp r S who ok g (ms ++ [.attackerSend msg]) τ ∧
      (Move.attackerSend msg).vis (runTraceMoves r ms) = [] := by
  have hreach' : (runTraceMoves r (ms ++ [.attackerSend msg])).Reachable reachability := by
    rw [runTrace_snoc, hnext, h.tr_eq]
    exact step_reachable (h.tr_eq ▸ h.clean.1.1.2.1.2.2.1.1) hs_pre
  have hcl' := clean_attackerSend h.clean hreach'
  have hlen1 := h.clean.1.1.2.2.2.2.2.length_eq
  have hlen2 := hcl'.1.1.2.2.2.2.2.length_eq
  rw [runVis_snoc, List.length_append] at hlen2
  exact ⟨hcl', List.eq_nil_of_length_eq_zero (by omega)⟩

theorem accInvM_step_network {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} {ss_acc : List Step} {vis_acc : List VisEntry}
    {τ : List MachineEvent} {ms : List Move} (msg : Bytes)
    (hpre : (Step.network msg).PreCond (runTrace r ss_acc))
    (h : AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    AccInvM m interp r S who ok g evs_acc (ss_acc ++ [.network msg]) vis_acc τ
      (ms ++ [.attackerSend msg]) := by
  obtain ⟨hcl', hvis_nil⟩ := attackerSend_clean_vis msg h (attackerSend_next_eq_network msg _) hpre
  simpa only [List.append_nil] using accInvM_step_hidden (evs_new := []) (v := []) h
    (attackerSend_next_eq_network msg _) hvis_nil rfl rfl (fun _ => rfl) (fun _ => rfl) rfl
    ⟨rfl, rfl⟩ hcl' (by
      simpa only [List.append_nil] using matchesEventsM_append_invisible
        (pre := [.network msg]) (fun x hx => by rcases List.mem_singleton.mp hx with rfl; rfl)
        h.mev)

theorem accInvM_step_invisible_list {m : UAMode} {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} :
    ∀ {pre rest : List Step} (_hinv : ∀ x ∈ pre, x.cls = .invisible)
      {ss_acc : List Step} (_hwf : StepsWF (pre ++ rest) (runTrace r ss_acc))
      {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move},
      AccInvM m interp r S who ok g evs_acc ss_acc vis_acc τ ms →
      ∃ ms', AccInvM m interp r S who ok g evs_acc (ss_acc ++ pre) vis_acc τ ms'
  | [], _, _, _, _, _, _, ms, h => ⟨ms, by simpa using h⟩
  | s :: pre, rest, hinv, ss_acc, hwf, vis_acc, τ, ms, h => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv s (List.mem_cons_self ..))
    have h1 := accInvM_step_network msg hwf.1 h
    have hwf' : StepsWF (pre ++ rest) (runTrace r (ss_acc ++ [.network msg])) := by
      simpa [Base.runTrace_append, runSteps] using hwf.2.2
    obtain ⟨ms', h2⟩ := accInvM_step_invisible_list (rest := rest)
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hwf' h1
    exact ⟨ms', by simpa [List.append_assoc] using h2⟩

/-! ## Invert and Break Accumulator Steps (`.full` Mode) -/

private theorem invert_prefix_run {α : Type} (P : ExecTrace → Bool) (pkIdx : Nat)
    (k : Bytes → Traceful α) {tr : ExecTrace}
    (hok : ((guardTrace P >>= fun _ => receiveMessage pkIdx >>= k).run tr).1.isSome = true) :
    ∃ pk, ((k pk).run tr).1.isSome = true ∧
      ((guardTrace P >>= fun _ => receiveMessage pkIdx >>= k).run tr).2.val =
        ((k pk).run tr).2.val := by
  have hg : ((guardTrace P).run tr).2.val = tr := by unfold guardTrace; rw [Traceful.run_mk]
  rw [run_bind_fst, hg] at hok; rw [run_bind_snd, hg]
  rcases h1 : ((guardTrace P).run tr).1 with _ | ⟨⟩
  · simp [h1] at hok
  · simp only [h1] at hok ⊢
    have hr : ((receiveMessage pkIdx).run tr).2.val = tr :=
      Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveMessage (Inv := fun t => t = tr) pkIdx tr rfl
    rw [run_bind_fst, hr] at hok; rw [run_bind_snd, hr]
    rcases h2 : ((receiveMessage pkIdx).run tr).1 with _ | pk
    · simp [h2] at hok
    · simp only [h2] at hok ⊢; exact ⟨pk, hok, rfl⟩

theorem exists_network_next_of_invert {s : Step} {tr : ExecTrace}
    (hs : (∃ h, s = .invertDH h) ∨ ∃ h, s = .invertKEM h) (hok : s.ok tr = true) :
    ∃ sk : Bytes, s.next tr = (Step.network sk).next tr := by
  have hnet (sk : Bytes) : ((sendMessage sk).run tr).2.val = (Step.network sk).next tr := by
    simp [Symbolic.Proofs.Swarm.UA.BI.Step.next_network, sendMessage_eq_1,
      _root_.DY.appendEntry_eq_1, Traceful.run_mk]
  rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [Symbolic.Proofs.Swarm.UA.BI.Step.ok_invertDH_eq] at hok
    rw [Symbolic.Proofs.Swarm.UA.BI.Step.next_invertDH_eq]
    unfold _root_.DY.Libsignal.PQXDH.invertDH at hok ⊢
    obtain ⟨pk, hok', heq⟩ := invert_prefix_run _ h _ hok; rw [heq]
    cases hsk : _root_.DY.Libsignal.PQXDH.extractDhSecretKey (_root_.DY.X25519.normalizeX25519Key pk) with
    | none => simp [hsk, Traceful.run_failure] at hok'
    | some sk => exact ⟨sk, hnet sk⟩
  · rw [Symbolic.Proofs.Swarm.UA.BI.Step.ok_invertKEM_eq] at hok
    rw [Symbolic.Proofs.Swarm.UA.BI.Step.next_invertKEM_eq]
    unfold _root_.DY.Libsignal.PQXDH.invertKEM at hok ⊢
    obtain ⟨pk, hok', heq⟩ := invert_prefix_run _ h _ hok; rw [heq]
    have hl : ((liftM (_root_.DY.PQKem.invertKemPublicKey pk) : Traceful Bytes).run tr).2.val =
        tr := by erw [Traceful.run_mk]
    rw [run_bind_fst, hl] at hok'; rw [run_bind_snd, hl]
    rcases hsk : ((liftM (_root_.DY.PQKem.invertKemPublicKey pk) : Traceful Bytes).run tr).1 with
      _ | sk
    · simp [hsk] at hok'
    · exact ⟨sk, hnet sk⟩

private theorem matchesEventsM_snoc_env_nil {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss_acc : List Step} {evs_acc : List CliEvent}
    {vis_acc v : List VisEntry} {s : Step} {ev : EnvEvent}
    (hmev : MatchesEventsM .full interp r S g (setupTrace r) ss_acc evs_acc vis_acc)
    (hem : EnvMatches interp r S g (runTrace r ss_acc) s ev v) :
    MatchesEventsM .full interp r S g (setupTrace r) (ss_acc ++ [s]) (evs_acc ++ [.env ev])
      (vis_acc ++ v) := by
  have hsn := matchesEventsM_snoc_env (m := .full) (pre := []) hmev (fun _ hx => nomatch hx) (by
    change EnvMatches interp r S g (runSteps [] (runSteps ss_acc (setupTrace r))) s ev v
    simpa [runTrace, runSteps] using hem)
  simpa only [List.append_assoc, List.nil_append] using hsn

/-- Extends `AccInvM .full` across a successful `invertDH` or `invertKEM` step by translating it to
`Move.attackerSend` of the inverted secret. -/
theorem accInvM_step_invert {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} {ev : EnvEvent} {s : Step} {ss_acc : List Step}
    {vis_acc v : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hs : (∃ h, s = .invertDH h) ∨ ∃ h, s = .invertKEM h)
    (hok : s.ok (runTrace r ss_acc) = true)
    (hs_pre : s.PreCond (runTrace r ss_acc))
    (hfe : flatEvents [.env ev] = [])
    (hvpt : VisSendPtEq [] v)
    (hem : EnvMatches interp r S g (runTrace r ss_acc) s ev v)
    (h : AccInvM .full interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    ∃ m, AccInvM .full interp r S who ok g (evs_acc ++ [.env ev]) (ss_acc ++ [s]) (vis_acc ++ v) τ
      (ms ++ [m]) := by
  obtain ⟨sk, hsk⟩ := exists_network_next_of_invert hs hok
  have hnext : (Move.attackerSend sk).next (runTraceMoves r ms) = s.next (runTraceMoves r ms) := by
    rw [attackerSend_next_eq_network, h.tr_eq, hsk]
  obtain ⟨hcl', hvis_nil⟩ := attackerSend_clean_vis sk h hnext hs_pre
  have hks : ∀ tr : ExecTrace, honestKeysOf tr [s] = [] := fun _ => by
    rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  exact ⟨.attackerSend sk, accInvM_step_hidden h hnext hvis_nil rfl rfl (fun _ => rfl) hks hfe
    hvpt hcl' (matchesEventsM_snoc_env_nil h.mev hem)⟩

theorem eventIdx_brk_none {s : Step} (hs : s = .breakDH ∨ s = .breakKEM)
    (p : PQXDHEvent → Bool) (hpDH : p .BrokenDH = false) (hpKEM : p .BrokenKEM = false)
    (tr : ExecTrace) : eventIdx p tr (s.next tr) = none := by
  have hlen : ∀ (e : _root_.DY.ProtocolEvent.ExecEntryT PQXDHEvent),
      (tr.append e).length = tr.length + 1 := fun e => by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  rcases hs with rfl | rfl <;> (
    unfold eventIdx
    first | rw [Symbolic.Proofs.Swarm.UA.BI.Step.next_breakDH]
          | rw [Symbolic.Proofs.Swarm.UA.BI.Step.next_breakKEM]
    simp [newIndices, hlen, _root_.DY.Trace.getEventAt_eq_1, _root_.DY.Trace.at?_append,
      hpDH, hpKEM])

/-- Extends `AccInvM .full` across a `breakDH` or `breakKEM` step using a move satisfying
`BrkMoveFor`. -/
theorem accInvM_step_brk {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {evs_acc : List CliEvent} {ev : EnvEvent} {s : Step} {m : Move} {ss_acc : List Step}
    {vis_acc : List VisEntry} {τ : List MachineEvent} {ms : List Move}
    (hm : BrkMoveFor m s) (hs : s = .breakDH ∨ s = .breakKEM)
    (hs_pre : s.PreCond (runTrace r ss_acc))
    (hfe : flatEvents [.env ev] = [])
    (hem : EnvMatches interp r S g (runTrace r ss_acc) s ev [])
    (h : AccInvM .full interp r S who ok g evs_acc ss_acc vis_acc τ ms) :
    AccInvM .full interp r S who ok g (evs_acc ++ [.env ev]) (ss_acc ++ [s]) vis_acc τ (ms ++ [m]) := by
  have hreach' : (runTraceMoves r (ms ++ [m])).Reachable reachability := by
    rw [runTrace_snoc, hm.next_eq, h.tr_eq]
    exact step_reachable (h.tr_eq ▸ h.clean.1.1.2.1.2.2.1.1) hs_pre
  have hmp' : MatchedPrefix interp r S who g (ms ++ [m]) τ :=
    matchedPrefix_snoc_hidden h.clean.1.1 (hm.move_ok r _) hreach' (hm.vis_nil _)
      hm.party_none hm.ppath_none hm.sload_none
  have hof' : OutcomeFaithful r ok (ms ++ [m]) :=
    outcomeFaithful_snoc_neutral h.clean.1.2 hm.not_reject (by
      rw [hm.next_eq]; exact eventIdx_brk_none hs _ rfl rfl _)
  have hnrc' : ¬ ReadCollision interp r S g (ms ++ [m]) τ := by
    simpa using not_readCollision_append_noAccept (ms' := [m]) (blk := []) h.clean.2
      (fun _ he => nomatch he) (fun m' hm' pre e => by
        rcases List.mem_singleton.mp hm' with rfl; exact hm.no_readcol interp r S g pre e)
  have hks : ∀ tr : ExecTrace, honestKeysOf tr [s] = [] := fun _ => by
    rcases hs with rfl | rfl <;> rfl
  simpa only [List.append_nil] using accInvM_step_hidden (evs_new := [.env ev]) (v := []) h
    (hm.next_eq _) (hm.vis_nil _) hm.ppath_none hm.sload_none hm.keys_nil hks hfe ⟨rfl, rfl⟩
    ⟨⟨hmp', hof'⟩, hnrc'⟩ (matchesEventsM_snoc_env_nil h.mev hem)

end Symbolic.Proofs.Swarm.UA.XlateSteps
