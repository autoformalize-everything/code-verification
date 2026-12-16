/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecordsBridgePure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure -- proof-setup: allow-public-import
import DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.RelPure
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix
import Symbolic.Proofs.Swarm.CREF.MacInv -- shake: keep
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Pre-Key Representations and `bobStart` Visible Trace Lemmas

Proves non-emptiness and trace monotonicity of `preKeyRepresentations` on an accepting pre-key
wire, and computes the random draws, completion event index, received plaintext, and visible trace
entries of `Move.bobStart`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure

open DY.Libsignal.TripleRatchet (RecvChain SessionInfo TREvent TRSignalMsg logSkippedKeys)
open DY.Libsignal.TripleRatchet.TREvent (SkippedKeyStored)
open DY.ProtocolEvent (logEvent_eq_1)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace (TREvE)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoGames.LibsignalSession (SignalMessage)
open DY.Libsignal.HwEvents (StateAndMessage)

theorem rpk_parsePreKeyWire_inv {b : HwBytes} {p : PreKeyFields}
    (h : parsePreKeyWire b = some p) :
    ecKeyParses p.baseKey = true ∧ ecKeyParses p.identityKey = true ∧
    SignalMessage.tryFrom protoSignalCodec p.message = .ok p.inner := by
  unfold parsePreKeyWire at h
  rcases b with _ | ⟨_, _ | ⟨_, body⟩⟩
  · cases h
  · simp only at h; split at h <;> cases h
  · simp only at h; split at h
    · unfold parsePreKey at h; dsimp only at h; split at h
      · cases h
      · rcases hd : decodePreKey body with _ | m <;> rw [hd] at h
        · cases h
        · dsimp only at h
          rcases hbk : m.baseKey with _ | bk <;> rcases hik : m.identityKey with _ | ik <;>
            rcases hmsg : m.message with _ | msg <;> rcases hsid : m.signedPreKeyId with _ | sid <;>
            simp only [hbk, hik, hmsg, hsid] at h
          all_goals try cases h
          split at h
          · next hcond =>
            rcases htry : SignalMessage.tryFrom protoSignalCodec msg with _ | inner <;>
              rw [htry] at h
            · cases h
            · cases Option.some.inj h
              simp only [Bool.and_eq_true] at hcond
              exact ⟨hcond.1.2, hcond.2, htry⟩
          · cases h
    · cases h

/-- `preKeyRepresentations` is non-empty for any well-formed v4 pre-key wire carrying an honest
peer identity and matching pre-key identifiers. -/
theorem rpk_reps_nonempty (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (b : HwBytes) (p : PreKeyFields)
    (ct_bytes : HwBytes) (hp : parsePreKeyWire b = some p) (hv4 : p.version = 4)
    (hspk : p.signedPreKeyId = r.spkId) (hkpk : p.kyberPreKeyId = some r.kpkId)
    (hct : p.kyberCiphertext = some (kyberKey ct_bytes)) (hhon : HonestIdentity interpretation r b)
    (hopk : p.preKeyId = none ∨ (r.withOpk = true ∧ p.preKeyId = some r.opkId)) :
    ∃ x, x ∈ preKeyRepresentations interpretation r S g ms b := by
  obtain ⟨hbk, _, htry⟩ := rpk_parsePreKeyWire_inv hp
  have hbk_eq : p.baseKey.take 33 = ecKey ((p.baseKey.drop 1).take 32) := by
    unfold ecKeyParses at hbk
    rcases hpk : p.baseKey with _ | ⟨b0, rest⟩
    · rw [hpk] at hbk; simp at hbk
    · rw [hpk] at hbk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.head?_cons,
        Option.some.injEq] at hbk
      rw [hbk.1]; rfl
  obtain ⟨t, msg, ⟨ht_ak, ht_gamma, _, ht_fields⟩, hparse, _, _, _⟩ :=
    TR.RecvRep.decrypt_recvRepresentations_nonempty_of_tryFrom interpretation r S g ms
      p.message p.inner htry
  obtain ⟨hw, hmac, hspqr, hinner⟩ := ht_fields msg hparse
  obtain ⟨hcipher, hrk, hpq, hctr, hver⟩ := hinner p.inner htry
  let ek_bytes := (p.baseKey.drop 1).take 32
  have hopk_named : ∃ used, OpkNamed r b used :=
    hopk.elim (fun h => ⟨false, p, hp, h⟩) fun ⟨hw_opk, hsome⟩ => ⟨true, p, hp, hsome, hw_opk⟩
  refine ⟨{ ek := litOf ek_bytes, ct := litOf ct_bytes, msg := t },
    TR.RecvRep.knows_litOf ek_bytes _, TR.RecvRep.knows_litOf ct_bytes _, ht_ak,
    ⟨p, hp, ?_, ?_, ht_gamma.symm, hv4, hspk, hkpk, hhon p hp, hopk_named⟩,
    p, hp, msg, hparse, hw, hmac, hspqr, hcipher, hrk, hpq, hctr, hver⟩
  · rw [TR.RecvRep.gamma_litOf]; exact hbk_eq
  · rw [TR.RecvRep.gamma_litOf]; exact hct

theorem rpk_reps_nonempty_of_contract {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (g : Ghost) (ms : List Move) {used : Bool} {b : HwBytes}
    {sm : StateAndMessage} {p : PreKeyFields} {d ct_bytes pt : HwBytes}
    (hhon : HonestIdentity interpretation r b)
    (hC : RecvAcceptContractPure interpretation r used b sm p d ct_bytes pt) :
    ∃ x, x ∈ preKeyRepresentations interpretation r S g ms b :=
  rpk_reps_nonempty interpretation r S g ms b p ct_bytes hC.parse hC.outer_ver
    hC.spkId_eq hC.kpkId_eq hC.kyber_ct hhon (hC.opk_ok.imp id fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩)

theorem preKeyRepresentations_mono_append {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move}
    {b : HwBytes} {x : PreKeyRep} (hx : x ∈ preKeyRepresentations interpretation r S g ms b) :
    x ∈ preKeyRepresentations interpretation r S g (ms ++ ms') b := by
  have hle := runTrace_le_append r ms ms'
  exact ⟨DY.Bytes.AttackerKnows_le _ _ _ hle hx.1, DY.Bytes.AttackerKnows_le _ _ _ hle hx.2.1,
    DY.Bytes.AttackerKnows_le _ _ _ hle hx.2.2.1, hx.2.2.2⟩

/-! ## Visible trace helpers over `newIndices` -/

private theorem newIndices_trans {tr₀ tr₁ tr₂ : ExecTrace} (h01 : tr₀ ≤ tr₁) (h12 : tr₁ ≤ tr₂) :
    newIndices tr₀ tr₂ = newIndices tr₀ tr₁ ++ newIndices tr₁ tr₂ := by
  unfold newIndices
  have hlen01 := Trace.length_le tr₀ tr₁ h01
  have hlen12 := Trace.length_le tr₁ tr₂ h12
  rw [show tr₂.length - tr₀.length = (tr₁.length - tr₀.length) + (tr₂.length - tr₁.length) by omega,
    ← List.range'_append_1, show tr₀.length + (tr₁.length - tr₀.length) = tr₁.length by omega]

private theorem mem_newIndices_lt {tr₀ tr₁ : ExecTrace} {i : Nat}
    (hi : i ∈ newIndices tr₀ tr₁) : i < tr₁.length := by
  unfold newIndices at hi; rw [List.mem_range'] at hi; rcases hi with ⟨_, _, rfl⟩; omega

private theorem newIndices_append_singleton {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) : newIndices tr (tr.append e) = [tr.length] := by
  unfold newIndices
  rw [show (tr.append e).length - tr.length = 1 by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]]
  rfl

theorem at?_append_self_proj {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    (tr : ExecTrace) (e : E1) :
    ((tr.append e).at? tr.length : Option E2) =
      (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E2) := by
  have hlt : tr.length < (tr.snoc (TraceEntryHas.inj e)).length := by simp [DY.Trace.length_eq_2]
  simp only [Trace.at?, DY.Trace.append_eq_1, hlt, ↓reduceDIte, DY.Trace.at_eq_2]

private theorem append_le_of_le {E : Type} [ExecTraceTypes.Has E] {tr₀ tr : ExecTrace}
    {e : E} (hle : tr₀ ≤ tr) : tr₀ ≤ tr.append e :=
  Trace.le_trans tr₀ tr (tr.append e) hle (Trace.append_le tr e)

local macro "rpk_le_tac" : tactic => `(tactic|
  repeat (first | exact Trace.le_refl _ | assumption | apply append_le_of_le))

private theorem logSkippedKeys_empty {α : Type} (F : ExecTrace → ExecTrace → α) (emp : α)
    (hrefl : ∀ tr, F tr tr = emp)
    (hstep : ∀ tr s' pk' n' seed' r' src',
      F tr (tr.append (TREvE (.SkippedKeyStored s' pk' n' seed' r' src'))) = emp)
    (htrans : ∀ {t0 t1 t2}, t0 ≤ t1 → t1 ≤ t2 → F t0 t1 = emp → F t1 t2 = emp → F t0 t2 = emp)
    (s : SessionInfo) (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (idx : UInt32) (tr : ExecTrace),
      F tr ((logSkippedKeys s pk rIdx srcIdx ck idx k).run tr).2.val = emp
  | 0, _, _, tr => by unfold logSkippedKeys; simp only [DY.Traceful.run_pure]; exact hrefl tr
  | k + 1, ck, idx, tr => by
    unfold logSkippedKeys
    let ev := SkippedKeyStored s pk idx (DY.Libsignal.TripleRatchet.kdfCk ck).2 rIdx srcIdx
    have hlog : (DY.ProtocolEvent.logEvent ev).run tr =
        (some (), ⟨tr.append (TREvE ev), Trace.append_le tr _⟩) := by
      simp only [logEvent_eq_1, DY.appendEntry_eq_1, DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]; rfl
    rw [DY.Traceful.run_bind, hlog]; dsimp only
    exact htrans (Trace.append_le tr _) ((logSkippedKeys _ _ _ _ _ _ _).run _).2.property
      (hstep tr s pk idx (DY.Libsignal.TripleRatchet.kdfCk ck).2 rIdx srcIdx)
      (logSkippedKeys_empty F emp hrefl hstep htrans s pk rIdx srcIdx k _ _ _)

private theorem newRandoms_trans {tr₀ tr₁ tr₂ : ExecTrace} (h01 : tr₀ ≤ tr₁) (h12 : tr₁ ≤ tr₂) :
    newRandoms tr₀ tr₂ = newRandoms tr₀ tr₁ ++ newRandoms tr₁ tr₂ := by
  unfold newRandoms; rw [newIndices_trans h01 h12, List.filterMap_append]; congr 1
  exact List.filterMap_congr fun i hi => by rw [at?_of_le h12 (mem_newIndices_lt hi)]

private theorem newRandoms_snoc_other {E : Type} [ExecTraceTypes.Has E] {tr₀ tr : ExecTrace}
    {e : E} (hle : tr₀ ≤ tr := by rpk_le_tac)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option DY.Random.ExecEntryT) = none := by rfl) :
    newRandoms tr₀ (tr.append e) = newRandoms tr₀ tr := by
  rw [newRandoms_trans hle (Trace.append_le tr e)]
  have h1 : newRandoms tr (tr.append e) = [] := by
    unfold newRandoms
    rw [newIndices_append_singleton, List.filterMap_cons, List.filterMap_nil,
      at?_append_self_proj, hnone]; rfl
  rw [h1, List.append_nil]

private theorem getEventAt_of_le (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    {tr₁ tr₂ : ExecTrace} (h12 : tr₁ ≤ tr₂) {i : Nat} (hi : i < tr₁.length) :
    tr₂.getEventAt Ev i = tr₁.getEventAt Ev i := by
  simp only [DY.Trace.getEventAt_eq_1]; rw [at?_of_le h12 hi]

private theorem getEventAt_append_self (Ev : Type) [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (tr : ExecTrace) (ev : Ev) :
    (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev)).getEventAt Ev tr.length = some ev := by
  simp only [DY.Trace.getEventAt_eq_1]
  rw [at?_append_self_proj, Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq]

private theorem list_find?_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.find?_cons, h x List.mem_cons_self]
    rw [list_find?_congr_mem fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem list_findSome?_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.findSome?_cons, h x List.mem_cons_self]
    rw [list_findSome?_congr_mem fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem eventIdx_trans {p : PQXDH.PQXDHEvent → Bool} {tr₀ tr₁ tr₂ : ExecTrace}
    (h01 : tr₀ ≤ tr₁) (h12 : tr₁ ≤ tr₂) :
    eventIdx p tr₀ tr₂ = (eventIdx p tr₀ tr₁).or (eventIdx p tr₁ tr₂) := by
  unfold eventIdx; rw [newIndices_trans h01 h12, List.find?_append]; congr 1
  exact list_find?_congr_mem fun i hi => by rw [getEventAt_of_le _ h12 (mem_newIndices_lt hi)]

private theorem eventIdx_snoc_other {p : PQXDH.PQXDHEvent → Bool}
    {E : Type} [ExecTraceTypes.Has E] {tr₀ tr : ExecTrace} {e : E} (hle : tr₀ ≤ tr := by rpk_le_tac)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDH.PQXDHEvent)) = none := by rfl) :
    eventIdx p tr₀ (tr.append e) = eventIdx p tr₀ tr := by
  rw [eventIdx_trans hle (Trace.append_le tr e)]
  have h1 : eventIdx p tr (tr.append e) = none := by
    unfold eventIdx
    rw [newIndices_append_singleton, List.find?_cons, List.find?_nil,
      DY.Trace.getEventAt_eq_1, at?_append_self_proj, hnone]; rfl
  rw [h1, Option.or_none]

private theorem receivedPlaintext_trans {tr₀ tr₁ tr₂ : ExecTrace} (h01 : tr₀ ≤ tr₁) (h12 : tr₁ ≤ tr₂) :
    receivedPlaintext tr₀ tr₂ = (receivedPlaintext tr₀ tr₁).or (receivedPlaintext tr₁ tr₂) := by
  unfold receivedPlaintext; rw [newIndices_trans h01 h12, List.findSome?_append]; congr 1
  exact list_findSome?_congr_mem fun i hi => by rw [getEventAt_of_le _ h12 (mem_newIndices_lt hi)]

private theorem receivedPlaintext_append_tr (tr : ExecTrace) (ev : TREvent) :
    receivedPlaintext tr (tr.append (TREvE ev)) =
      match ev with | .Received _ _ _ _ m => some m | _ => none := by
  unfold receivedPlaintext
  rw [newIndices_append_singleton, List.findSome?_cons, List.findSome?_nil, getEventAt_append_self]
  cases ev <;> rfl

private theorem receivedPlaintext_snoc_other {E : Type} [ExecTraceTypes.Has E] {tr₀ tr : ExecTrace}
    {e : E} (hle : tr₀ ≤ tr := by rpk_le_tac)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by rfl) :
    receivedPlaintext tr₀ (tr.append e) = receivedPlaintext tr₀ tr := by
  rw [receivedPlaintext_trans hle (Trace.append_le tr e)]
  have h1 : receivedPlaintext tr (tr.append e) = none := by
    unfold receivedPlaintext
    rw [newIndices_append_singleton, List.findSome?_cons, List.findSome?_nil,
      DY.Trace.getEventAt_eq_1, at?_append_self_proj, hnone]
  rw [h1, Option.or_none]

private theorem bobStartPreSkipTr_le (tr : ExecTrace) (b a : Participant) (o : PQXDH.BobHandshakeOut)
    (msg : TRSignalMsg) (key : DY.Bytes) :
    tr ≤ bobStartPreSkipTr tr b a o msg key := by
  unfold bobStartPreSkipTr; dsimp only; cases o.opk <;> rpk_le_tac

private abbrev bobSkipTr (tr : ExecTrace) (b a : Participant) (o : PQXDH.BobHandshakeOut)
    (msg : TRSignalMsg) (key : DY.Bytes) : ExecTrace :=
  let tr_pre := bobStartPreSkipTr tr b a o msg key
  let st := bobRatchetedSt a o.ikB o.ikA o.keys o.spkSk msg.ratchetKey (randTerm tr.length 32)
  let c := bobRatchetedChain o.keys msg.ratchetKey o.spkSk
  let skipped := msg.counter.toNat - c.index.toNat
  ((logSkippedKeys (st.sessionInfo b) msg.ratchetKey c.rIdx
    (tr_pre.length + skipped + 2) c.chainKey c.index skipped).run tr_pre).2.val

private theorem bobStartPreSkipTr_le_bobSkipTr (tr : ExecTrace) (b a : Participant)
    (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg) (key : DY.Bytes) :
    bobStartPreSkipTr tr b a o msg key ≤ bobSkipTr tr b a o msg key :=
  ((logSkippedKeys _ _ _ _ _ _ _).run _).2.property

theorem newRandoms_bobStartTr (tr : ExecTrace) (b a : Participant)
    (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg)
    (c' : RecvChain) (spqr' key seed pqSalt m : DY.Bytes) :
    newRandoms tr (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) =
      [(randTerm tr.length 32, 32)] := by
  have hrnd : newRandoms tr (tr.append (RndE 32)) = [(randTerm tr.length 32, 32)] := by
    unfold newRandoms
    rw [newIndices_append_singleton, List.filterMap_cons, List.filterMap_nil,
      at?_append_self_proj, Symbolic.Swarm.COMPOSED.CompTrace.proj_inj_eq]; rfl
  have hpre_val : newRandoms tr (bobStartPreSkipTr tr b a o msg key) = [(randTerm tr.length 32, 32)] := by
    unfold bobStartPreSkipTr; dsimp only; cases o.opk <;> dsimp only <;>
      ((repeat rw [newRandoms_snoc_other]); exact hrnd)
  have hskip_val : ∀ s pk rIdx srcIdx k ck idx t,
      newRandoms t ((logSkippedKeys s pk rIdx srcIdx ck idx k).run t).2.val = [] :=
    logSkippedKeys_empty newRandoms []
      (fun t => by unfold newRandoms; rw [newIndices_self]; rfl)
      (fun t _ _ _ _ _ _ => by rw [newRandoms_snoc_other (Trace.le_refl t)]; unfold newRandoms; rw [newIndices_self]; rfl)
      (fun h01 h12 h1 h2 => by rw [newRandoms_trans h01 h12, h1, h2]; rfl)
  unfold bobStartTr; dsimp only
  have hpre := bobStartPreSkipTr_le tr b a o msg key
  have hskip := bobStartPreSkipTr_le_bobSkipTr tr b a o msg key
  have hle1 := Trace.le_trans _ _ _ hpre hskip
  rw [newRandoms_snoc_other, newRandoms_snoc_other, newRandoms_snoc_other,
    newRandoms_trans hpre hskip, hskip_val, hpre_val, List.append_nil]

private theorem eventIdx_bobDone_bobStartTr (tr : ExecTrace) (b a : Participant)
    (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg)
    (c' : RecvChain) (spqr' key seed pqSalt m : DY.Bytes) :
    eventIdx isBobDone tr (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) = some (match o.opk with
        | some opkPk => ((tr.append (RndE 32)).append (NetE key)).append (EvE (.OPKUsed b opkPk))
        | none => (tr.append (RndE 32)).append (NetE key)).length := by
  have hpq : ∀ t ev, eventIdx isBobDone t (t.append (EvE ev)) =
      if isBobDone ev then some t.length else none := fun t ev => by
    unfold eventIdx
    rw [newIndices_append_singleton, List.find?_cons, List.find?_nil, getEventAt_append_self]
    cases h : isBobDone ev <;> simp [h]
  have hrefl : ∀ t, eventIdx isBobDone t t = none := fun t => by unfold eventIdx; rw [newIndices_self]; rfl
  have hpre_val : eventIdx isBobDone tr (bobStartPreSkipTr tr b a o msg key) = some (match o.opk with
      | some opkPk => ((tr.append (RndE 32)).append (NetE key)).append (EvE (.OPKUsed b opkPk))
      | none => (tr.append (RndE 32)).append (NetE key)).length := by
    unfold bobStartPreSkipTr; dsimp only; cases o.opk <;> dsimp only
    · rw [eventIdx_snoc_other, eventIdx_snoc_other, eventIdx_snoc_other,
        eventIdx_trans (by rpk_le_tac) (Trace.append_le _ _), hpq,
        eventIdx_snoc_other, eventIdx_snoc_other (Trace.le_refl tr), hrefl]; rfl
    · rw [eventIdx_snoc_other, eventIdx_snoc_other, eventIdx_snoc_other,
        eventIdx_trans (by rpk_le_tac) (Trace.append_le _ _), hpq,
        eventIdx_trans (by rpk_le_tac) (Trace.append_le _ _), hpq,
        eventIdx_snoc_other, eventIdx_snoc_other (Trace.le_refl tr), hrefl]; rfl
  have hskip_val : ∀ s pk rIdx srcIdx k ck idx t,
      eventIdx isBobDone t ((logSkippedKeys s pk rIdx srcIdx ck idx k).run t).2.val = none :=
    logSkippedKeys_empty (eventIdx isBobDone) none hrefl
      (fun t _ _ _ _ _ _ => by rw [eventIdx_snoc_other (Trace.le_refl t), hrefl])
      (fun h01 h12 h1 h2 => by rw [eventIdx_trans h01 h12, h1, h2]; rfl)
  unfold bobStartTr; dsimp only
  have hpre := bobStartPreSkipTr_le tr b a o msg key
  have hskip := bobStartPreSkipTr_le_bobSkipTr tr b a o msg key
  have hle1 := Trace.le_trans _ _ _ hpre hskip
  rw [eventIdx_snoc_other, eventIdx_snoc_other, eventIdx_snoc_other,
    eventIdx_trans hpre hskip, hskip_val, hpre_val, Option.or_none]

theorem receivedPlaintext_bobStartTr (tr : ExecTrace) (b a : Participant)
    (o : PQXDH.BobHandshakeOut) (msg : TRSignalMsg)
    (c' : RecvChain) (spqr' key seed pqSalt m : DY.Bytes) :
    receivedPlaintext tr (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) = some m := by
  have hrefl : ∀ t, receivedPlaintext t t = none := fun t => by
    unfold receivedPlaintext; rw [newIndices_self]; rfl
  have hpre_val : receivedPlaintext tr (bobStartPreSkipTr tr b a o msg key) = none := by
    unfold bobStartPreSkipTr; dsimp only; cases o.opk <;> dsimp only <;>
    · rw [receivedPlaintext_snoc_other,
        receivedPlaintext_trans (by rpk_le_tac) (Trace.append_le _ _),
        receivedPlaintext_append_tr, Option.or_none,
        receivedPlaintext_trans (by rpk_le_tac) (Trace.append_le _ _),
        receivedPlaintext_append_tr, Option.or_none]
      repeat rw [receivedPlaintext_snoc_other]
      exact hrefl tr
  have hskip_val : ∀ s pk rIdx srcIdx k ck idx t,
      receivedPlaintext t ((logSkippedKeys s pk rIdx srcIdx ck idx k).run t).2.val = none :=
    logSkippedKeys_empty receivedPlaintext none hrefl
      (fun t _ _ _ _ _ _ => receivedPlaintext_append_tr t _)
      (fun h01 h12 h1 h2 => by rw [receivedPlaintext_trans h01 h12, h1, h2]; rfl)
  unfold bobStartTr; dsimp only
  have hpre := bobStartPreSkipTr_le tr b a o msg key
  have hskip := bobStartPreSkipTr_le_bobSkipTr tr b a o msg key
  have hle1 := Trace.le_trans _ _ _ hpre hskip
  rw [receivedPlaintext_snoc_other, receivedPlaintext_trans (by rpk_le_tac) (Trace.append_le _ _),
    receivedPlaintext_append_tr, Option.or_none, receivedPlaintext_trans hle1 (Trace.append_le _ _),
    receivedPlaintext_append_tr, receivedPlaintext_trans hpre hskip, hskip_val, hpre_val]; rfl

theorem vis_bobStart {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regIdxA pqIdx : Nat} {mh : PQXDH.PreKeyMsgHandles} {spqrMsgIdx : UInt32}
    {o : PQXDH.BobHandshakeOut} {msg : TRSignalMsg} {c' : RecvChain}
    {spqr' key seed pqSalt m raw : DY.Bytes} {opk : Option DY.Bytes}
    (hnext : (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).next tr =
      bobStartTr tr b a o msg c' spqr' key seed pqSalt m)
    (hopk : bobOpkPk b kh tr = opk) (hek : tr.getMessageSentAt mh.ek = some o.ek)
    (hct : tr.getMessageSentAt mh.ct = some o.ct) (hmsg : tr.getMessageSentAt mh.msg = some raw) :
    (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).vis tr =
      [⟨.recv, [o.ek, o.ct, raw] ++ opk.toList, .preKeyRecv, none⟩,
       ⟨.rng, [randTerm tr.length 32], .single, none⟩,
       ⟨.accept, [m], .single, some (match o.opk with
           | some opkPk => ((tr.append (RndE 32)).append (NetE key)).append (EvE (.OPKUsed b opkPk))
           | none => (tr.append (RndE 32)).append (NetE key)).length⟩] := by
  have hrecv : received tr [mh.ek, mh.ct, mh.msg] = [o.ek, o.ct, raw] := by
    simp [received, hek, hct, hmsg]
  unfold Move.vis; dsimp only
  rw [exposures_nil_of_not_leakKind rfl (by rintro ⟨⟩), hnext, List.append_nil, hopk]
  unfold bobVis rngEntry
  rw [hrecv, newRandoms_bobStartTr, eventIdx_bobDone_bobStartTr, receivedPlaintext_bobStartTr]; rfl

theorem rpk_getMessageSentAt_of_at? {tr : ExecTrace} {i : Nat} {b : DY.Bytes}
    (h : tr.at? i = some (NetE b)) : tr.getMessageSentAt i = some b := by
  simp only [DY.Trace.getMessageSentAt_eq_1]; rw [h]

theorem anchored_bobStart {tr : ExecTrace} {b a : Participant} {kh : PQXDH.BobKeyHandles}
    {regIdxA pqIdx : Nat} {mh : PQXDH.PreKeyMsgHandles} {spqrMsgIdx : UInt32}
    {o : PQXDH.BobHandshakeOut} {msg : TRSignalMsg} {c' : RecvChain}
    {spqr' key seed pqSalt m raw : DY.Bytes} {opk : Option DY.Bytes}
    (hnext : (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).next tr =
      bobStartTr tr b a o msg c' spqr' key seed pqSalt m)
    (hopk : bobOpkPk b kh tr = opk) (hek : tr.getMessageSentAt mh.ek = some o.ek)
    (hct : tr.getMessageSentAt mh.ct = some o.ct) (hmsg : tr.getMessageSentAt mh.msg = some raw) :
    (Move.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx 3).LogsSessionCompletion tr := by
  refine ⟨by decide, fun i hi => ?_⟩
  rw [vis_bobStart hnext hopk hek hct hmsg]
  rw [hnext, eventIdx_bobDone_bobStartTr, Option.some.injEq] at hi; subst hi
  exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), rfl⟩

end Symbolic.Swarm.CREF.CliPure
