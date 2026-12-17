/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import DY.Trace.Basic
import DY.Actions.Network
import DY.Bytes.AttackerKnowledge
import DY.EquationalTheory.Concat
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.DyWP.MoveEntryWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# Stored Ratchet-Key Knowledge and Double-Ratchet Key Spine

Defines `DRKeySpine`, `TrStateStoredRkKnown`, and `StoredRkKnown`, and proves by induction over
all protocol moves via `MoveEntryWP` that every stored `TRState` on `runTraceMoves r₀ ms` derives
its root and chain keys along `DRKeySpine` from PQXDH handshake outputs and known or initial
ratchet public keys.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

open DY.Libsignal.PQXDH (HandshakeKeys)

cref_open
open DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain setRecvChain consumeMessageKey chainKeyAt kdfCk
  createChain)
open DY.Libsignal.TripleRatchet
open Symbolic.Proofs.DyWP.MoveEntryWP (EntrySpec TracefulAt MoveHooks)

abbrev StEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)

abbrev PQStEntry :=
  PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)

/-- A stored PQXDH signed-prekey secret is a 32-byte random draw `randTerm t 32`. -/
@[expose] def PQStateSpkRand (st : DY.Libsignal.PQXDH.PQXDHState) : Prop :=
  st.kind = .signedPrekey → ∃ t : Nat, st.sk = randTerm t 32

/-- A KEM shared secret from a PQXDH handshake: an encapsulation output, a successful
decapsulation output, or an implicit-rejection key. -/
def IsKemSS (ss : DY.Bytes) : Prop :=
  (∃ pk e : DY.Bytes, ss = (DY.PQKem.kemEncap pk e).2) ∨
  (∃ sk ct : DY.Bytes, DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap sk ct) = some ss) ∨
  (∃ sk ct : DY.Bytes, ss = DY.PQKem.kemRejKey sk ct)

/-- Handshake keys derived by `pqxdhKdf` from a `pqxdhIkm` input whose KEM component satisfies
`IsKemSS`. -/
def HsKeysOk (k : HandshakeKeys) : Prop :=
  ∃ (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes),
    k = DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm dh1 dh2 dh3 dh4 ss) ∧
    IsKemSS ss

/-! ## Parse Projection on Network Entries -/

theorem attackerKnows_of_at?_network
    {tr : ExecTrace} {msgIdx : Nat} {e : Network.ExecEntryT}
    (hat : (tr.at? msgIdx : Option Network.ExecEntryT) = some e) :
    e.msg.AttackerKnows tr :=
  getMessageSentAt_attackerKnows (i := msgIdx)
    (by simp only [DY.Trace.getMessageSentAt_eq_1]; rw [hat])

theorem attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg
    {tr : ExecTrace} {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg) :
    msg.ratchetKey.AttackerKnows tr ∧ msg.wire.AttackerKnows tr := by
  unfold parseTrSignalMsg at hparse; dsimp only [bind, Option.bind] at hparse
  rcases hsp : Concat.split t (t.length - Trunc.trunc8Length) with _ | ⟨wire, mac⟩ <;> rw [hsp] at hparse
  · cases hparse
  · dsimp only at hparse
    rcases hfw : DY.TrWire.trWireMsgFields? wire with _ | x <;> rw [hfw] at hparse
    · cases hparse
    · injection hparse with hmsg; subst hmsg
      have hsp_ak := Concat.attacker_knows_split t (t.length - Trunc.trunc8Length) tr ht
      rw [hsp] at hsp_ak
      have hwire_ak : wire.AttackerKnows tr := hsp_ak.1
      rw [DY.TrWire.trWireMsg_of_fields? hfw] at hsp_ak
      exact ⟨(DY.TrWire.attacker_knows_trWireMsg_args x.version x.senderRatchetKey x.counter
        x.previousCounter x.ciphertext x.pqRatchet x.encodingVariation tr hsp_ak.1).1, hwire_ak⟩

/-! ## Key-Spine and Stored Ratchet-Key Predicates -/

/-- A ratchet public key `pk` is either attacker-known on `tr` or equal to `dhPk (randTerm 2 32)`. -/
@[expose] def RkKnownOrInit (tr : ExecTrace) (pk : DY.Bytes) : Prop :=
  pk.AttackerKnows tr ∨ pk = dhPk (randTerm 2 32)

theorem RkKnownOrInit.mono {tr₁ tr₂ : ExecTrace} {pk : DY.Bytes}
    (hle : tr₁ ≤ tr₂) (h : RkKnownOrInit tr₁ pk) : RkKnownOrInit tr₂ pk :=
  h.imp (DY.Bytes.AttackerKnows_le pk tr₁ tr₂ hle) id

/-- Inductive characterization of Double Ratchet root, chain, and message-seed terms whose
`createChain` public-key inputs satisfy `RkKnownOrInit tr`. -/
inductive DRKeySpine (tr : ExecTrace) : DY.Bytes → Prop
  | rand (t : Nat) : DRKeySpine tr (randTerm t 32)
  | hsRk {k : HandshakeKeys} : HsKeysOk k → DRKeySpine tr k.rk
  | hsCk {k : HandshakeKeys} : HsKeysOk k → DRKeySpine tr k.ck
  | kdfCk_fst {ck : DY.Bytes} : DRKeySpine tr ck → DRKeySpine tr (kdfCk ck).1
  | kdfCk_snd {ck : DY.Bytes} : DRKeySpine tr ck → DRKeySpine tr (kdfCk ck).2
  | createChain_fst {rk pk : DY.Bytes} (t : Nat) : DRKeySpine tr rk → RkKnownOrInit tr pk →
      DRKeySpine tr (createChain rk pk (randTerm t 32)).1
  | createChain_snd {rk pk : DY.Bytes} (t : Nat) : DRKeySpine tr rk → RkKnownOrInit tr pk →
      DRKeySpine tr (createChain rk pk (randTerm t 32)).2

theorem DRKeySpine.mono {tr₁ tr₂ : ExecTrace} {u : DY.Bytes}
    (hle : tr₁ ≤ tr₂) (h : DRKeySpine tr₁ u) : DRKeySpine tr₂ u := by
  induction h with
  | rand t => exact .rand t
  | hsRk hk => exact .hsRk hk
  | hsCk hk => exact .hsCk hk
  | kdfCk_fst _ ih => exact .kdfCk_fst ih
  | kdfCk_snd _ ih => exact .kdfCk_snd ih
  | createChain_fst t _ hpk ih => exact .createChain_fst t ih (hpk.mono hle)
  | createChain_snd t _ hpk ih => exact .createChain_snd t ih (hpk.mono hle)

theorem DRKeySpine.chainKeyAt {tr : ExecTrace} {ck : DY.Bytes}
    (hck : DRKeySpine tr ck) : ∀ n : Nat, DRKeySpine tr (chainKeyAt ck n)
  | 0 => hck
  | n + 1 => (DRKeySpine.kdfCk_fst hck).chainKeyAt n

structure TrStateStoredRkKnown (tr : ExecTrace) (st : TRState) : Prop where
  rk : DRKeySpine tr st.rk
  cks : DRKeySpine tr st.cks
  dhs : ∃ t : Nat, st.dhs = randTerm t 32
  recv : ∀ c ∈ st.recv, RkKnownOrInit tr c.ratchetKey ∧ DRKeySpine tr c.chainKey

theorem TrStateStoredRkKnown.ratchetKey {tr : ExecTrace} {st : TRState}
    (hst : TrStateStoredRkKnown tr st) {c : RecvChain} (hc : c ∈ st.recv) :
    RkKnownOrInit tr c.ratchetKey := (hst.recv c hc).1

theorem TrStateStoredRkKnown.chainKey {tr : ExecTrace} {st : TRState}
    (hst : TrStateStoredRkKnown tr st) {c : RecvChain} (hc : c ∈ st.recv) :
    DRKeySpine tr c.chainKey := (hst.recv c hc).2

theorem TrStateStoredRkKnown.mono {tr₁ tr₂ : ExecTrace} {st : TRState}
    (hle : tr₁ ≤ tr₂) (hst : TrStateStoredRkKnown tr₁ st) :
    TrStateStoredRkKnown tr₂ st where
  rk := hst.rk.mono hle
  cks := hst.cks.mono hle
  dhs := hst.dhs
  recv := fun c hc => ⟨(hst.recv c hc).1.mono hle, (hst.recv c hc).2.mono hle⟩

@[expose] def StoredRkKnown (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), TrStateStoredRkKnown (runTraceMoves r₀ ms) st

/-! ## `MoveEntryWP` Instantiation -/

private def rkSpec : EntrySpec where
  Bound _ := True
  PTR tr _ _ st := TrStateStoredRkKnown tr st
  PPQ _ _ _ st := PQStateSpkRand st
  PEv _ _ _ := True
  bound_le _ h := h
  ptr_mono {_ _} hle {_ _ _} h := h.mono hle
  ppq_mono {_ _} _ {_ _ _} h := h
  pev_mono {_ _} _ {_ _} h := h

/-- Every stored state entry on `tr` satisfies `TrStateStoredRkKnown` / `PQStateSpkRand`. -/
def TraceStatesStoredRkKnown (tr : ExecTrace) : Prop := rkSpec.TraceOk tr

theorem traceStatesStoredRkKnown_nil : TraceStatesStoredRkKnown (DY.Trace.nil : ExecTrace) :=
  EntrySpec.TraceOk.nil rkSpec

private theorem rk_consumeMessageKey {tr : ExecTrace} {c c' : RecvChain} {ctr : UInt32}
    {seed : DY.Bytes} (hc : RkKnownOrInit tr c.ratchetKey ∧ DRKeySpine tr c.chainKey)
    (hcm : consumeMessageKey c ctr = some (seed, c')) :
    RkKnownOrInit tr c'.ratchetKey ∧ DRKeySpine tr c'.chainKey := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  cases hcm; exact ⟨hc.1, .kdfCk_fst (hc.2.chainKeyAt _)⟩

private theorem rk_setRecvChain {tr : ExecTrace} {st : TRState} {c' : RecvChain} (spqr' : DY.Bytes)
    (hst : TrStateStoredRkKnown tr st)
    (hc' : RkKnownOrInit tr c'.ratchetKey ∧ DRKeySpine tr c'.chainKey) :
    TrStateStoredRkKnown tr { st with recv := setRecvChain st.recv c', spqr := spqr' } :=
  ⟨hst.rk, hst.cks, hst.dhs, fun c hc => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    by_cases h : (x.ratchetKey == c'.ratchetKey) = true <;> simp [h]
    · exact hc'
    · exact hst.recv x hx⟩

private theorem rk_ratchetStep {tr : ExecTrace} {st : TRState} {pk rk1 dhs' spqr' seed : DY.Bytes}
    {c c' : RecvChain} {ctr : UInt32} {t_dhs t_new : Nat}
    (hrk : DRKeySpine tr st.rk) (hdhs : st.dhs = randTerm t_dhs 32)
    (hdhs' : dhs' = randTerm t_new 32) (hpk : RkKnownOrInit tr pk)
    (hrecv : ∀ x ∈ st.recv, RkKnownOrInit tr x.ratchetKey ∧ DRKeySpine tr x.chainKey)
    (hhalf : recvHalfStep st.toDRState pk = some (rk1, c))
    (hcm : consumeMessageKey c ctr = some (seed, c')) :
    let st1 : TRState :=
      { st with rk := (createChain rk1 pk dhs').1, dhs := dhs',
                cks := (createChain rk1 pk dhs').2, ns := 0,
                pn := if st.ns = 0 then 0 else st.ns - 1, rIdx := st.rIdx + 2,
                recv := pushRecvChain st.recv c }
    TrStateStoredRkKnown tr { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } := by
  unfold recvHalfStep at hhalf; split at hhalf; · cases hhalf
  cases hhalf; subst hdhs'
  have hrk1 : DRKeySpine tr (createChain st.rk pk st.dhs).1 := hdhs ▸ .createChain_fst t_dhs hrk hpk
  have hckr : DRKeySpine tr (createChain st.rk pk st.dhs).2 := hdhs ▸ .createChain_snd t_dhs hrk hpk
  refine rk_setRecvChain spqr'
    ⟨.createChain_fst _ hrk1 hpk, .createChain_snd _ hrk1 hpk, ⟨_, rfl⟩, fun x hx => ?_⟩
    (rk_consumeMessageKey ⟨hpk, hckr⟩ hcm)
  rcases List.mem_append.mp (List.mem_of_mem_drop hx) with h1 | h2
  · exact hrecv x h1
  · simp at h2; subst h2; exact ⟨hpk, hckr⟩

private theorem rkHooks : MoveHooks rkSpec :=
  { nonReg := fun _ _ _ _ => trivial
    aliceStart := fun tr a b idStateIdx regIdxB bh =>
      TracefulAt.aliceStart_of (fun _ _ _ _ => trivial) a b idStateIdx regIdxB bh
        fun _ _ _ o _ tr₈ _ _ _ _ hspk _ _ _ _ hag hle06 hle68 _ _ _ => by
          refine TrStateStoredRkKnown.mono (DY.Trace.append_le tr₈ _) ?_
          have hhs : HsKeysOk o.keys := by
            unfold DY.Libsignal.PQXDH.aliceAgreement at hag
            rcases hke : DY.PQKem.kemEncap o.pqpk (randTerm (tr.length + 1) 32) with ⟨_, ss⟩
            simp only [hke, Prod.mk.injEq] at hag
            exact ⟨_, _, _, _, ss, hag.2.symm, .inl ⟨_, _, by rw [hke]⟩⟩
          have hspkm : RkKnownOrInit tr₈ o.spk :=
            .inl (DY.Bytes.AttackerKnows_le _ _ _ (DY.Trace.le_trans _ _ _ hle06 hle68) hspk)
          refine ⟨.createChain_fst _ (.hsRk hhs) hspkm, .createChain_snd _ (.hsRk hhs) hspkm,
            ⟨_, rfl⟩, fun c hc => ?_⟩
          simp only [initAliceState, List.mem_singleton] at hc; subst hc; exact ⟨hspkm, .hsCk hhs⟩
    bobStart := fun tr b a kh regIdxA mh pqIdx spqrMsgIdx =>
      TracefulAt.bobStart_of (fun _ _ _ _ => trivial) b a kh regIdxA mh pqIdx spqrMsgIdx
        fun _ pqsk _ _ _ o msg rk1 c c' _ spqr' _ _ tr_st _ _ _ hppq_spk _ _ _ _ _ _ _ hpk
            _ _ _ _ hba hhalf hcm _ hle_r hle_bd _ _ => by
          refine TrStateStoredRkKnown.mono (DY.Trace.append_le tr_st _) ?_
          have hle : tr ≤ tr_st :=
            DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr _) (DY.Trace.le_trans _ _ _ hle_r hle_bd)
          have hhs : HsKeysOk o.keys := by
            unfold DY.Libsignal.PQXDH.bobAgreement at hba
            rcases hss : DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqsk o.ct) with _ | ss <;>
              simp only [hss, Option.getD_none, Option.getD_some, Option.pure_def, Option.some.injEq] at hba
            · exact ⟨_, _, _, _, _, hba.symm, .inr (.inr ⟨pqsk, o.ct, rfl⟩)⟩
            · exact ⟨_, _, _, _, ss, hba.symm, .inr (.inl ⟨pqsk, o.ct, hss⟩)⟩
          obtain ⟨t_spk, hspk_eq⟩ := hppq_spk rfl
          exact rk_ratchetStep (spqr' := spqr') (.hsRk hhs) hspk_eq rfl
            (.inl (DY.Bytes.AttackerKnows_le _ _ _ hle hpk)) (fun _ h => nomatch h) hhalf hcm
    encrypt := fun _ _ _ _ _ _ _ hst hle _ =>
      let hst' := hst.mono (DY.Trace.le_trans _ _ _ hle (DY.Trace.append_le _ _))
      ⟨hst'.rk, .kdfCk_fst hst'.cks, hst'.dhs, hst'.recv⟩
    noRatchet := fun _ _ _ _ _ _ _ _ _ spqr' _ _ _ hst hle _ hfind hcm _ _ =>
      let hst' := hst.mono (DY.Trace.le_trans _ _ _ hle (DY.Trace.append_le _ _))
      rk_setRecvChain spqr' hst'
        (rk_consumeMessageKey (hst'.recv _ (List.mem_of_find?_eq_some hfind)) hcm)
    ratchet := fun tr₀ tr₁ _ _ _ msg _ _ _ _ spqr' _ _ _ hst hle hpk _ hhalf hcm _ _ => by
      refine TrStateStoredRkKnown.mono (DY.Trace.append_le tr₁ _) ?_
      have hle' := DY.Trace.le_trans _ _ _ (DY.Trace.append_le tr₀ _) hle
      have hst' := hst.mono hle'
      obtain ⟨_, hdhs⟩ := hst'.dhs
      exact rk_ratchetStep (spqr' := spqr') hst'.rk hdhs rfl
        (.inl (DY.Bytes.AttackerKnows_le _ _ _ hle' hpk)) hst'.recv hhalf hcm
    decryptSkipped := fun _ _ _ _ _ _ _ _ _ _ hst hle _ _ =>
      let hst' := hst.mono (DY.Trace.le_trans _ _ _ hle (DY.Trace.append_le _ _))
      ⟨hst'.rk, hst'.cks, hst'.dhs, hst'.recv⟩ }

/-- Every move `m` unconditionally preserves `TraceStatesStoredRkKnown`. -/
theorem traceStatesStoredRkKnown_move_next {tr : ExecTrace} {m : Move}
    (htr : TraceStatesStoredRkKnown tr) : TraceStatesStoredRkKnown (m.next tr) :=
  rkHooks.move_next (fun _ a b withOpk =>
    TracefulAt.setupAct_of (S := rkSpec)
      (fun _ p => TracefulAt.registerIdentity_of p (fun _ _ _ => trivial) (fun _ _ _ h => by cases h))
      (fun _ b j => TracefulAt.genSignedPrekey_of b j (fun _ _ _ => trivial) (fun _ _ _ _ => ⟨_, rfl⟩))
      (fun _ b j => TracefulAt.genPQPrekey_of b j (fun _ _ _ => trivial) (fun _ _ _ h => by cases h))
      (fun _ b => TracefulAt.genOneTimePrekey_of b (fun _ _ _ => trivial) (fun _ _ _ h => by cases h))
      a b withOpk) htr trivial

theorem traceStatesStoredRkKnown_runMoves : ∀ (L : List Move) (tr : ExecTrace),
      TraceStatesStoredRkKnown tr → TraceStatesStoredRkKnown (runMoves L tr).1 :=
  fun L tr htr => rkSpec.runMoves_of (fun _ _ h _ => traceStatesStoredRkKnown_move_next h) L tr htr trivial

theorem traceStatesStoredRkKnown_runTrace (r₀ : ProtocolSetup) (ms : List Move) :
    TraceStatesStoredRkKnown (runTraceMoves r₀ ms) :=
  traceStatesStoredRkKnown_runMoves (r₀.setupMove :: ms) DY.Trace.nil traceStatesStoredRkKnown_nil

theorem storedRkKnown_of_traceStatesStoredRkKnown {r₀ : ProtocolSetup} {ms : List Move}
    (htr : TraceStatesStoredRkKnown (runTraceMoves r₀ ms)) : StoredRkKnown r₀ ms :=
  fun _ hst => let ⟨_, _, _, hP⟩ := EntrySpec.TraceOk.of_mem_availableStates (S := rkSpec) htr hst; hP

theorem storedRkKnown_all (r₀ : ProtocolSetup) (ms : List Move) : StoredRkKnown r₀ ms :=
  storedRkKnown_of_traceStatesStoredRkKnown (traceStatesStoredRkKnown_runTrace r₀ ms)

theorem storedRkKnown_of_modelRun {r₀ : ProtocolSetup} {ms : List Move}
    (_hRun : ModelRun r₀ ms) : StoredRkKnown r₀ ms :=
  storedRkKnown_all r₀ ms

end Symbolic.Swarm.CREF.TR
