/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import DyLeanLemmas.DY.Trace.Basic
public import DyLeanLemmas.DY.Trace.Manipulation
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Specifications.Security.Model
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Swarm.COMPOSED.CompFsTop
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Specifications.Model.EquationalTheory.Spqr
import Symbolic.Specifications.Model.EquationalTheory.SymEnc
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Composed Post-Compromise Security

Proves `DY.Libsignal.Composed.Security.PostCompromiseSecurity` (`post_compromise_security`) via
a single witness-based closure `CompTrClosed (StructuredExposure MsgEncWitnessAt tr)` combined
with `CompScheduleInv`, `CompDhsOriginInv`, and the shared handshake-excuse bridge.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain KeyComponent createChain kdfCk chainKeyAt
  findRecvChain setRecvChain consumeMessageKey u32Max TRState TREvent TRSignalMsg
  parseTrSignalMsg receiveSignalMsg messageEncrypt messageDecrypt)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles pqxdhKdf brokenDHB)
open DY.Libsignal.TripleRatchet.Cheval
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.Proofs.Swarm.COMPOSED.CompStep

/-! ## `IsCompDhsOf`, `AllowedRand`, and `CompPcsClosed` -/

/-- A secret DH ratchet share `dhs` belongs to session `s` at ratchet index `rIdx` on `tr`. -/
@[expose] def IsCompDhsOf (tr : ExecTrace) (dhs : Bytes) (s : SessionInfo) (rIdx : Nat) : Prop :=
  (∃ st idx, StateStoredAt s.me st idx tr ∧ st.sessionInfo s.me = s ∧ st.dhs = dhs ∧ st.rIdx = rIdx) ∨
  (∃ prevRIdx, tr.EventLogged (TREvent.HonestDH s dhs prevRIdx) ∧ rIdx = prevRIdx + 2) ∨
  tr.EventLogged (TREvent.ExposedDHs s dhs rIdx)

theorem IsCompDhsOf.mono {tr tr' : ExecTrace} (hle : tr ≤ tr')
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat} (h : IsCompDhsOf tr dhs s rIdx) :
    IsCompDhsOf tr' dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hd, hr⟩ | ⟨p, hev, hr⟩ | hev
  · exact .inl ⟨st, idx, trStateStoredAt_mono hle hst, hs, hd, hr⟩
  · exact .inr (.inl ⟨p, eventLogged_mono hle hev, hr⟩)
  · exact .inr (.inr (eventLogged_mono hle hev))

private theorem isCompDhsOf_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {e : E}
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl)
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat} (h : IsCompDhsOf (tr.append e) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hd, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl ⟨st, idx, trStateStoredAt_append_other hnone_st hst, hs, hd, hr⟩
  · exact .inr (.inl ⟨prev, ⟨k, eventLoggedAt_append_other hnone_tr hk⟩, hr⟩)
  · exact .inr (.inr ⟨k, eventLoggedAt_append_other hnone_tr hk⟩)

private theorem isCompDhsOf_append_tr_inert {tr : ExecTrace} {ev : TREvent}
    (hne_hon : ∀ s dhs r, ev ≠ .HonestDH s dhs r := by intro _ _ _ h; cases h)
    (hne_exp : ∀ s dhs r, ev ≠ .ExposedDHs s dhs r := by intro _ _ _ h; cases h)
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat} (h : IsCompDhsOf (tr.append (TREvE ev)) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hd, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl ⟨st, idx, trStateStoredAt_append_other rfl hst, hs, hd, hr⟩
  · exact (eventLoggedAt_append_same hk).elim (fun ⟨_, h⟩ => .inr (.inl ⟨prev, ⟨k, h⟩, hr⟩))
      fun ⟨_, h⟩ => (hne_hon s dhs prev h).elim
  · exact (eventLoggedAt_append_same hk).elim (fun ⟨_, h⟩ => .inr (.inr ⟨k, h⟩))
      fun ⟨_, h⟩ => (hne_exp s dhs rIdx h).elim

private theorem isCompDhsOf_append_trSt {tr : ExecTrace} {me : Participant} {st₀ : TRState}
    {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append (TRStE me st₀)) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx ∨ (dhs = st₀.dhs ∧ s = st₀.sessionInfo me ∧ rIdx = st₀.rIdx) := by
  rcases h with ⟨st, idx, hst, hs, hd, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact (trStateStoredAt_append_same hst).elim
      (fun ⟨_, h⟩ => .inl (.inl ⟨st, idx, h, hs, hd, hr⟩))
      fun ⟨_, hme, rfl⟩ => .inr ⟨hd.symm, (hme ▸ hs).symm, hr.symm⟩
  · exact .inl (.inr (.inl ⟨prev, ⟨k, eventLoggedAt_append_other rfl hk⟩, hr⟩))
  · exact .inl (.inr (.inr ⟨k, eventLoggedAt_append_other rfl hk⟩))

private theorem isCompDhsOf_append_honestDH {tr : ExecTrace} {s₀ : SessionInfo} {dhs₀ : Bytes}
    {prev₀ : Nat} {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append (TREvE (.HonestDH s₀ dhs₀ prev₀))) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx ∨ (dhs = dhs₀ ∧ s = s₀ ∧ rIdx = prev₀ + 2) := by
  rcases h with ⟨st, idx, hst, hs, hd, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl (.inl ⟨st, idx, trStateStoredAt_append_other rfl hst, hs, hd, hr⟩)
  · exact (eventLoggedAt_append_same hk).elim (fun ⟨_, h⟩ => .inl (.inr (.inl ⟨prev, ⟨k, h⟩, hr⟩)))
      fun ⟨_, h⟩ => by injection h with h1 h2 h3; subst h1 h2 h3; exact .inr ⟨rfl, rfl, hr⟩
  · exact (eventLoggedAt_append_same hk).elim (fun ⟨_, h⟩ => .inl (.inr (.inr ⟨k, h⟩)))
      fun ⟨_, h⟩ => by cases h

private theorem isCompDhsOf_append_exposedDHs {tr : ExecTrace} {s₀ : SessionInfo} {dhs₀ : Bytes}
    {r₀ : Nat} (hex : IsCompDhsOf tr dhs₀ s₀ r₀) {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append (TREvE (.ExposedDHs s₀ dhs₀ r₀))) dhs s rIdx) :
    IsCompDhsOf tr dhs s rIdx := by
  rcases h with ⟨st, idx, hst, hs, hd, hr⟩ | ⟨prev, ⟨k, hk⟩, hr⟩ | ⟨k, hk⟩
  · exact .inl ⟨st, idx, trStateStoredAt_append_other rfl hst, hs, hd, hr⟩
  · exact (eventLoggedAt_append_same hk).elim (fun ⟨_, h⟩ => .inr (.inl ⟨prev, ⟨k, h⟩, hr⟩))
      fun ⟨_, h⟩ => by cases h
  · exact (eventLoggedAt_append_same hk).elim (fun ⟨_, h⟩ => .inr (.inr ⟨k, h⟩))
      fun ⟨_, h⟩ => by injection h with h1 h2 h3; subst h1 h2 h3; exact hex

/-- Random draw `mkRand t sz` allowed to be attacker-known on `tr`. -/
@[expose] def AllowedRand (tr : ExecTrace) (t sz : Nat) : Prop :=
  RandAt tr t sz ∧
  ((∀ s rIdx, ¬ IsCompDhsOf tr (mkRand t sz) s rIdx) ∨
   (∃ s rIdx, tr.EventLogged (TREvent.ExposedDHs s (mkRand t sz) rIdx)) ∨
   tr.EventLogged PQXDHEvent.BrokenDH)

private theorem randAt_lt_length {tr : ExecTrace} {t sz : Nat} (h : RandAt tr t sz) :
    t < tr.length := by
  have hlt := Trace.at?_eq_some_implies_length_le (EntryT := Random.ExecEntryT) tr t
  unfold RandAt at h; rw [h] at hlt; exact hlt

private theorem AllowedRand.mono_of_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    {t sz : Nat} (h : AllowedRand tr t sz) : AllowedRand tr' t sz := by
  refine ⟨randAt_mono hle h.1, ?_⟩
  have hlt := randAt_lt_length h.1
  rcases h.2 with hnot | ⟨s, rIdx, hexp⟩ | hbrk
  · exact .inl fun s rIdx hd => (hfresh _ s rIdx hd).elim (hnot s rIdx) fun hne => hne t hlt sz rfl
  · exact .inr (.inl ⟨s, rIdx, eventLogged_mono hle hexp⟩)
  · exact .inr (.inr (eventLogged_mono hle hbrk))

/-- Atomic exposure set for `CompPcsClosed`: either an `AllowedRand` draw or `BrokenDH` logged. -/
@[expose] def PcsAtom (tr : ExecTrace) (b : Bytes) : Prop :=
  (∃ t sz, b = mkRand t sz ∧ AllowedRand tr t sz) ∨ tr.EventLogged PQXDHEvent.BrokenDH

private theorem pcsAtom_atomic_or_all (tr : ExecTrace) :
    IsAtomicExposure (PcsAtom tr) ∨ ∀ x, PcsAtom tr x := by
  by_cases hbrk : tr.EventLogged PQXDHEvent.BrokenDH
  · exact .inr fun _ => .inr hbrk
  · exact .inl fun _ h => h.elim (fun ⟨_, _, hq, _⟩ => hq ▸ isAtomic_mkRand _ _)
      fun hb => (hbrk hb).elim

/-- Over-approximation of attacker-known terms on `tr` tracking `AllowedRand` and `kemPk`
inversion (via `GenClosed`). -/
abbrev CompPcsClosed (tr : ExecTrace) : Bytes → Prop :=
  GenClosed (PcsAtom tr) (fun _ => True) (fun _ => False) true

theorem CompPcsClosed.mono_of_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    {b : Bytes} (h : CompPcsClosed tr b) : CompPcsClosed tr' b :=
  GenClosed.mono (fun _ ha => ha.imp (fun ⟨t, sz, hb, hr⟩ => ⟨t, sz, hb, hr.mono_of_fresh hle hfresh⟩)
    (eventLogged_mono hle)) (fun _ h => h) (fun _ h => h) id h

theorem CompPcsClosed.inv_rnd {tr : ExecTrace} {t sz : Nat} (h : CompPcsClosed tr (mkRand t sz)) :
    AllowedRand tr t sz ∨ tr.EventLogged PQXDHEvent.BrokenDH :=
  (GenClosed.inv_rnd h).imp (fun ⟨_, _, heq, hr⟩ => let ⟨rfl, rfl⟩ := mkRand_inj heq; hr) id

theorem CompPcsClosed.inv_kemPk {tr : ExecTrace} {sk : Bytes}
    (h : CompPcsClosed tr (PQKem.kemPk sk)) : CompPcsClosed tr sk :=
  (GenClosed.inv_kemPk (fun _ ha => ha.elim
    (fun ⟨_, _, hq, _⟩ => by
      dsimp [PQKem.kemPk, mkRand] at hq
      exact (DY.BytesView.pack_ne_pack_of_proj_none hq).elim)
    (fun hbrk => .inr (.exposed (.inr hbrk)))) h).elim False.elim id

theorem CompPcsClosed.inv_concat {tr : ExecTrace} {lhs rhs : Bytes}
    (h : CompPcsClosed tr (Concat.concat lhs rhs)) : CompPcsClosed tr lhs ∧ CompPcsClosed tr rhs :=
  GenClosed.inv_concat (pcsAtom_atomic_or_all tr) h

theorem CompPcsClosed.inv_symEnc {tr : ExecTrace} {k iv msg : Bytes}
    (h : CompPcsClosed tr (DY.SymEnc.symEnc k iv msg)) : CompPcsClosed tr msg :=
  GenClosed.inv_symEnc (pcsAtom_atomic_or_all tr) h

theorem CompPcsClosed.inv_trWireMsg {tr : ExecTrace}
    {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : DY.TrWire.EncodingVariation}
    (h : CompPcsClosed tr (DY.TrWire.trWireMsg v rk c pc ct pq ev)) :
    CompPcsClosed tr rk ∧ CompPcsClosed tr ct ∧ CompPcsClosed tr pq :=
  GenClosed.inv_trWireMsg (pcsAtom_atomic_or_all tr) h

theorem CompPcsClosed.inv_spqrSendState {tr : ExecTrace} {x : DY.Spqr.SendState.SubF Bytes}
    (h : CompPcsClosed tr x.pack) : CompPcsClosed tr x.st ∧ CompPcsClosed tr x.coins :=
  GenClosed.inv_spqrSendState (pcsAtom_atomic_or_all tr) h

theorem CompPcsClosed.of_attackerKnows {tr : ExecTrace}
    (hbase : ∀ b, tr.BaseAttackerKnows b → CompPcsClosed tr b) {b : Bytes} (hk : b.AttackerKnows tr) :
    CompPcsClosed tr b := GenClosed.of_attackerKnows (pcsAtom_atomic_or_all tr) hbase hk

private theorem CompPcsClosed.parseTrSignalMsg_pqRatchet {tr : ExecTrace} {t : Bytes}
    {msg : TRSignalMsg} (ht : CompPcsClosed tr t) (hp : parseTrSignalMsg t = some msg) :
    CompPcsClosed tr msg.pqRatchet :=
  (composed_parseTrSignalMsg_fields CompPcsClosed.inv_concat CompPcsClosed.inv_trWireMsg ht hp).2.2.2.2

/-- Structural closure of a stored `TRState` snapshot under `CompPcsClosed`. -/
@[expose] def TRStateClosed (tr : ExecTrace) (st : TRState) : Prop :=
  1 ≤ st.rIdx ∧ CompPcsClosed tr st.rk ∧ CompPcsClosed tr st.cks ∧
  (∀ c ∈ st.recv, CompPcsClosed tr c.chainKey) ∧ CompPcsClosed tr st.spqr

private theorem TRStateClosed.mono_of_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    {st : TRState} (h : TRStateClosed tr st) : TRStateClosed tr' st :=
  ⟨h.1, h.2.1.mono_of_fresh hle hfresh, h.2.2.1.mono_of_fresh hle hfresh,
   fun c hc => (h.2.2.2.1 c hc).mono_of_fresh hle hfresh, h.2.2.2.2.mono_of_fresh hle hfresh⟩

/-! ## `CompDhsOriginInv` and Preservation Lemmas -/

/-- Inductive invariant on reachable composed traces stating that every session DH ratchet secret
(`IsCompDhsOf`) is a 32-byte random draw uniquely bound to `(s, rIdx)`, and every stored state
field and network message is in `CompPcsClosed`. -/
structure CompDhsOriginInv (tr : ExecTrace) : Prop where
  dhs_rand : ∀ dhs s rIdx, IsCompDhsOf tr dhs s rIdx → ∃ t, RandAt tr t 32 ∧ dhs = mkRand t 32
  dhs_unique : ∀ dhs s₁ r₁ s₂ r₂,
    IsCompDhsOf tr dhs s₁ r₁ → IsCompDhsOf tr dhs s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂
  trSt_ok : ∀ p st idx, StateStoredAt p st idx tr → TRStateClosed tr st
  skipped_ok : ∀ s pk n seed rIdx src,
    tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) → CompPcsClosed tr seed
  pqxSt_ok : ∀ p st idx, PQXDHStoredAt tr p st idx → CompPcsClosed tr st.sk
  base_ok : ∀ b, tr.BaseAttackerKnows b → CompPcsClosed tr b

private theorem not_isCompDhsOf_nil {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf Trace.nil dhs s rIdx) : False := by
  rcases h with ⟨_, k, h, _⟩ | ⟨_, ⟨k, h⟩, _⟩ | ⟨k, h⟩
  · exact absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) k _).mp h).1 (DY.Trace.nil_length_not_lt k)
  · exact absurd (Trace.EventLoggedAt_implies_i_le_length _ k Trace.nil h) (DY.Trace.nil_length_not_lt k)
  · exact absurd (Trace.EventLoggedAt_implies_i_le_length _ k Trace.nil h) (DY.Trace.nil_length_not_lt k)

private theorem CompDhsOriginInv.nil : CompDhsOriginInv Trace.nil where
  dhs_rand _ _ _ h := (not_isCompDhsOf_nil h).elim
  dhs_unique _ _ _ _ _ h _ := (not_isCompDhsOf_nil h).elim
  trSt_ok _ _ k h :=
    absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) k _).mp h).1 (DY.Trace.nil_length_not_lt k)
  skipped_ok _ _ _ _ _ _ h :=
    let ⟨k, hk⟩ := h
    absurd (Trace.EventLoggedAt_implies_i_le_length _ k Trace.nil hk) (DY.Trace.nil_length_not_lt k)
  pqxSt_ok _ _ k h :=
    absurd ((Trace.at?_eq_some (Trace.nil : ExecTrace) k _).mp h).1 (DY.Trace.nil_length_not_lt k)
  base_ok _ h := ((DY.Trace.BaseAttackerKnows_eq_1 _).mp h).elim

private theorem CompDhsOriginInv.not_isCompDhsOf_of_ge {tr : ExecTrace} (hInv : CompDhsOriginInv tr)
    {t sz : Nat} (ht : tr.length ≤ t) (s : SessionInfo) (rIdx : Nat) :
    ¬ IsCompDhsOf tr (mkRand t sz) s rIdx := fun hdhs => by
  obtain ⟨t', hrnd', heq⟩ := hInv.dhs_rand _ s rIdx hdhs
  have hlt := randAt_lt_length hrnd'; obtain ⟨rfl, _⟩ := mkRand_inj heq; omega

private theorem CompDhsOriginInv.preserve_core {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hfresh : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz)
    (hdhs_rand : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx → ∃ t, RandAt tr' t 32 ∧ dhs = mkRand t 32)
    (hdhs_unique : ∀ dhs s₁ r₁ s₂ r₂,
      IsCompDhsOf tr' dhs s₁ r₁ → IsCompDhsOf tr' dhs s₂ r₂ → s₁ = s₂ ∧ r₁ = r₂)
    (htrSt : ∀ p st idx, StateStoredAt p st idx tr' → StateStoredAt p st idx tr ∨ TRStateClosed tr' st)
    (hsk : ∀ s pk n seed rIdx src, tr'.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) →
      tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) ∨ CompPcsClosed tr' seed)
    (hpqx : ∀ p st idx, PQXDHStoredAt tr' p st idx → PQXDHStoredAt tr p st idx ∨ CompPcsClosed tr' st.sk)
    (hbase : ∀ b, tr'.BaseAttackerKnows b → tr.BaseAttackerKnows b ∨ CompPcsClosed tr' b)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv tr' :=
  ⟨hdhs_rand, hdhs_unique,
   fun p st idx h => (htrSt p st idx h).elim
     (fun h₀ => (hInv.trSt_ok p st idx h₀).mono_of_fresh hle hfresh) id,
   fun s pk n seed rIdx src h => (hsk s pk n seed rIdx src h).elim
     (fun h₀ => (hInv.skipped_ok s pk n seed rIdx src h₀).mono_of_fresh hle hfresh) id,
   fun p st idx h => (hpqx p st idx h).elim
     (fun h₀ => (hInv.pqxSt_ok p st idx h₀).mono_of_fresh hle hfresh) id,
   fun b h => (hbase b h).elim (fun h₀ => (hInv.base_ok b h₀).mono_of_fresh hle hfresh) id⟩

private theorem CompDhsOriginInv.preserve_fresh {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (t₀ : Nat) (s₀ : SessionInfo) (r₀ : Nat) (ht₀ : tr.length ≤ t₀) (hrnd₀ : RandAt tr' t₀ 32)
    (hdhs : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx →
      IsCompDhsOf tr dhs s rIdx ∨ (dhs = mkRand t₀ 32 ∧ s = s₀ ∧ rIdx = r₀))
    (htrSt : ∀ p st idx, StateStoredAt p st idx tr' → StateStoredAt p st idx tr ∨ TRStateClosed tr' st)
    (hsk : ∀ s pk n seed rIdx src, tr'.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) →
      tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) ∨ CompPcsClosed tr' seed)
    (hpqx : ∀ p st idx, PQXDHStoredAt tr' p st idx → PQXDHStoredAt tr p st idx ∨ CompPcsClosed tr' st.sk)
    (hbase : ∀ b, tr'.BaseAttackerKnows b → tr.BaseAttackerKnows b ∨ CompPcsClosed tr' b)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv tr' :=
  hInv.preserve_core hle
    (fun dhs s rIdx h => (hdhs dhs s rIdx h).imp id fun ⟨hd, _, _⟩ t hlt sz heq => by
      obtain ⟨rfl, _⟩ := mkRand_inj (hd.symm.trans heq); omega)
    (fun dhs s rIdx h => (hdhs dhs s rIdx h).elim
      (fun h₀ => let ⟨t, hrnd, heq⟩ := hInv.dhs_rand dhs s rIdx h₀; ⟨t, randAt_mono hle hrnd, heq⟩)
      fun ⟨hd, _, _⟩ => ⟨t₀, hrnd₀, hd⟩)
    (fun dhs s₁ r₁ s₂ r₂ h₁ h₂ => by
      rcases hdhs dhs s₁ r₁ h₁ with h₁₀ | ⟨hdhs₁, rfl, rfl⟩ <;>
        rcases hdhs dhs s₂ r₂ h₂ with h₂₀ | ⟨hdhs₂, rfl, rfl⟩
      · exact hInv.dhs_unique dhs s₁ r₁ s₂ r₂ h₁₀ h₂₀
      · exact (hInv.not_isCompDhsOf_of_ge ht₀ s₁ r₁ (hdhs₂ ▸ h₁₀)).elim
      · exact (hInv.not_isCompDhsOf_of_ge ht₀ s₂ r₂ (hdhs₁ ▸ h₂₀)).elim
      · exact ⟨rfl, rfl⟩)
    htrSt hsk hpqx hbase

private theorem CompDhsOriginInv.preserve_same {tr tr' : ExecTrace} (hle : tr ≤ tr')
    (hdhs : ∀ dhs s rIdx, IsCompDhsOf tr' dhs s rIdx → IsCompDhsOf tr dhs s rIdx)
    (htrSt : ∀ p st idx, StateStoredAt p st idx tr' → StateStoredAt p st idx tr ∨ TRStateClosed tr' st)
    (hsk : ∀ s pk n seed rIdx src, tr'.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) →
      tr.EventLogged (TREvent.SkippedKeyStored s pk n seed rIdx src) ∨ CompPcsClosed tr' seed)
    (hpqx : ∀ p st idx, PQXDHStoredAt tr' p st idx → PQXDHStoredAt tr p st idx ∨ CompPcsClosed tr' st.sk)
    (hbase : ∀ b, tr'.BaseAttackerKnows b → tr.BaseAttackerKnows b ∨ CompPcsClosed tr' b)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv tr' :=
  hInv.preserve_core hle (fun dhs s rIdx h => .inl (hdhs dhs s rIdx h))
    (fun dhs s rIdx h =>
      let ⟨t, hrnd, heq⟩ := hInv.dhs_rand dhs s rIdx (hdhs dhs s rIdx h)
      ⟨t, randAt_mono hle hrnd, heq⟩)
    (fun dhs s₁ r₁ s₂ r₂ h₁ h₂ =>
      hInv.dhs_unique dhs s₁ r₁ s₂ r₂ (hdhs dhs s₁ r₁ h₁) (hdhs dhs s₂ r₂ h₂))
    htrSt hsk hpqx hbase

private theorem CompPcsClosed.mono_append_other {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hnone_tr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (hnone_st : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl)
    {b : Bytes} (h : CompPcsClosed tr b) : CompPcsClosed (tr.append e) b :=
  h.mono_of_fresh (by dy_le) fun _ _ _ hdhs => .inl (isCompDhsOf_append_other hnone_tr hnone_st hdhs)

private theorem CompDhsOriginInv.append_inert_nonTR {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (h1 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (h2 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none := by rfl)
    (h3 : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHStEntry) = none := by rfl)
    (hb : ∀ b, (tr.append e).BaseAttackerKnows b → tr.BaseAttackerKnows b ∨ CompPcsClosed (tr.append e) b)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv (tr.append e) :=
  hInv.preserve_same (by dy_le) (fun _ _ _ => isCompDhsOf_append_other h1 h2)
    (fun _ _ _ h => .inl (trStateStoredAt_append_other h2 h))
    (fun _ _ _ _ _ _ h => .inl ((eventLogged_append_other_iff h1).mp h))
    (fun _ _ _ h => .inl (pqxdhStoredAt_append_other h3 h)) hb

private theorem CompDhsOriginInv.append_rnd {tr : ExecTrace} (n : Nat) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (RndE n)) :=
  hInv.append_inert_nonTR (hb := fun b h => .inl ((baseAttackerKnows_append_rnd tr n b).mp h))

private theorem CompDhsOriginInv.fresh_rand_closed {tr : ExecTrace} (n : Nat)
    (hInv : CompDhsOriginInv tr) : CompPcsClosed (tr.append (RndE n)) (mkRand tr.length n) :=
  .exposed (.inl ⟨tr.length, n, rfl, randAt_here tr n, .inl fun s rIdx h =>
    hInv.not_isCompDhsOf_of_ge (Nat.le_refl _) s rIdx (isCompDhsOf_append_other (h := h))⟩)

private theorem CompDhsOriginInv.append_pqEv {tr : ExecTrace} (ev : PQXDHEvent)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv (tr.append (PQEvE ev)) :=
  hInv.append_inert_nonTR (hb := fun b h => .inl ((baseAttackerKnows_append_pqEv tr ev b).mp h))

private theorem CompDhsOriginInv.append_net {tr : ExecTrace} {msg : Bytes}
    (hmsg : CompPcsClosed (tr.append (NetE msg)) msg) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (NetE msg)) :=
  hInv.append_inert_nonTR (hb := fun b h =>
    ((baseAttackerKnows_append_net tr msg b).mp h).elim (fun h' => .inr (h' ▸ hmsg)) .inl)

private theorem CompDhsOriginInv.append_net_of {tr : ExecTrace} {msg : Bytes}
    (hmsg : CompPcsClosed tr msg) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (NetE msg)) :=
  hInv.append_net hmsg.mono_append_other

private theorem CompDhsOriginInv.append_pqSt {tr : ExecTrace} (p : Participant) (st : PQXDHState)
    (hsk : CompPcsClosed tr st.sk) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (PQStE p st)) :=
  hInv.preserve_same (by dy_le) (fun _ _ _ => isCompDhsOf_append_other)
    (fun _ _ _ h => .inl (trStateStoredAt_append_other rfl h))
    (fun _ _ _ _ _ _ h => .inl ((eventLogged_append_other_iff rfl).mp h))
    (fun _ _ _ h => (pqxdhStoredAt_append_same h).elim (fun ⟨_, h₀⟩ => .inl h₀)
      fun ⟨_, _, rfl⟩ => .inr hsk.mono_append_other)
    (fun b h => .inl ((baseAttackerKnows_append_pqSt tr p st b).mp h))

private def isTrInert : TREvent → Bool
  | .HonestDH _ _ _ | .ExposedDHs _ _ _ | .SkippedKeyStored _ _ _ _ _ _ => false
  | _ => true

private theorem isCompDhsOf_append_tr_inertB {tr : ExecTrace} {ev : TREvent}
    (hinert : isTrInert ev = true) {dhs : Bytes} {s : SessionInfo} {rIdx : Nat}
    (h : IsCompDhsOf (tr.append (TREvE ev)) dhs s rIdx) : IsCompDhsOf tr dhs s rIdx :=
  isCompDhsOf_append_tr_inert (fun _ _ _ heq => by subst heq; cases hinert)
    (fun _ _ _ heq => by subst heq; cases hinert) h

private theorem CompDhsOriginInv.append_trEv {tr : ExecTrace} {ev : TREvent}
    (hdhs : ∀ dhs s rIdx, IsCompDhsOf (tr.append (TREvE ev)) dhs s rIdx → IsCompDhsOf tr dhs s rIdx)
    (hsk : ∀ s pk n seed rIdx src, ev = .SkippedKeyStored s pk n seed rIdx src →
      CompPcsClosed (tr.append (TREvE ev)) seed := by intro _ _ _ _ _ _ h; cases h)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv (tr.append (TREvE ev)) :=
  hInv.preserve_same (by dy_le) hdhs (fun _ _ _ h => .inl (trStateStoredAt_append_other rfl h))
    (fun s pk n seed rIdx src h => ((eventLogged_append_same_iff (tr := tr) (ev₀ := ev)).mp h).elim .inl
      fun heq => .inr (hsk s pk n seed rIdx src heq))
    (fun _ _ _ h => .inl (pqxdhStoredAt_append_other rfl h))
    (fun b h => .inl ((baseAttackerKnows_append_trEv tr ev b).mp h))

private theorem CompDhsOriginInv.append_tr_inert {tr : ExecTrace} {ev : TREvent}
    (hinert : isTrInert ev = true := by rfl) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (TREvE ev)) :=
  hInv.append_trEv (fun _ _ _ => isCompDhsOf_append_tr_inertB hinert)
    (fun _ _ _ _ _ _ heq => by subst heq; cases hinert)

private theorem CompDhsOriginInv.append_trSt_existing {tr : ExecTrace} {me : Participant}
    {st₀ : TRState} (hdhs₀ : IsCompDhsOf tr st₀.dhs (st₀.sessionInfo me) st₀.rIdx)
    (hst₀ : TRStateClosed (tr.append (TRStE me st₀)) st₀) (hInv : CompDhsOriginInv tr) :
    CompDhsOriginInv (tr.append (TRStE me st₀)) :=
  hInv.preserve_same (by dy_le)
    (fun _ _ _ h => (isCompDhsOf_append_trSt h).elim id fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; exact hdhs₀)
    (fun _ _ _ h => (trStateStoredAt_append_same h).elim (fun ⟨_, h₀⟩ => .inl h₀) fun ⟨_, rfl, rfl⟩ => .inr hst₀)
    (fun _ _ _ _ _ _ h => .inl ((eventLogged_append_other_iff rfl).mp h))
    (fun _ _ _ h => .inl (pqxdhStoredAt_append_other rfl h))
    (fun b h => .inl ((baseAttackerKnows_append_trSt tr me st₀ b).mp h))

private theorem CompDhsOriginInv.append_compromise {tr : ExecTrace} {p : Participant}
    {st : PQXDHState} {idx : Nat} (ev : PQXDHEvent) (hst : PQXDHStoredAt tr p st idx)
    (hInv : CompDhsOriginInv tr) : CompDhsOriginInv ((tr.append (PQEvE ev)).append (NetE st.sk)) :=
  (hInv.append_pqEv ev).append_net_of (hInv.pqxSt_ok p st idx hst).mono_append_other

/-! ## Transition Preservation and `compDhsOriginInv_reachable` -/

private theorem brokenDHB_eq_true_imp_eventLogged {tr : ExecTrace} (h : brokenDHB tr = true) :
    tr.EventLogged PQXDHEvent.BrokenDH := by
  unfold brokenDHB at h
  rw [DY.Libsignal.TripleRatchet.anyEventOnTrace_eq_at?, List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h
  rcases hat : (tr.at? i : Option PQXDHEntry) with _ | ⟨⟨ev⟩⟩ <;> rw [hat] at hi
  · cases hi
  · dsimp only at hi; cases ev with
    | BrokenDH => exact ⟨i, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr hat⟩
    | _ => cases hi

private theorem pcs_log_inert_send {tr₀ : ExecTrace} (ev : TREvent) (hinert : isTrInert ev = true)
    (k : Bytes) (hk : CompPcsClosed tr₀ k) (hInv₀ : CompDhsOriginInv tr₀) :
    CompDhsOriginInv ((tr₀.append (TREvE ev)).append (NetE k)) :=
  (hInv₀.append_tr_inert hinert).append_net_of
    (hk.mono_of_fresh (by dy_le) fun _ _ _ h => .inl (isCompDhsOf_append_tr_inertB hinert h))

private theorem fresh_of_dhs_at_len {tr₀ tr' : ExecTrace} {s₀ : SessionInfo} {r₀ : Nat}
    (hdhs : ∀ dhs s' r', IsCompDhsOf tr' dhs s' r' →
      IsCompDhsOf tr₀ dhs s' r' ∨ (dhs = mkRand tr₀.length 32 ∧ s' = s₀ ∧ r' = r₀)) :
    ∀ dhs s' r', IsCompDhsOf tr' dhs s' r' →
      IsCompDhsOf tr₀ dhs s' r' ∨ ∀ t < tr₀.length, ∀ sz, dhs ≠ mkRand t sz :=
  fun dhs s' r' h => (hdhs dhs s' r' h).imp id fun ⟨hd, _, _⟩ t hlt sz heq => by
    obtain ⟨rfl, _⟩ := mkRand_inj (hd.symm.trans heq); omega

private theorem consumeMessageKey_chainKey_closed {tr : ExecTrace} {c c' : RecvChain}
    {counter : UInt32} {seed : Bytes} (hcons : consumeMessageKey c counter = some (seed, c')) :
    CompPcsClosed tr c'.chainKey := by
  unfold consumeMessageKey at hcons; repeat (split at hcons; · cases hcons)
  cases hcons; exact .kdfUncond rfl _ _

private theorem setRecvChain_closed {tr : ExecTrace} {recv : List RecvChain} {c' : RecvChain}
    (hrecv : ∀ x ∈ recv, CompPcsClosed tr x.chainKey) (hc' : CompPcsClosed tr c'.chainKey) :
    ∀ x ∈ setRecvChain recv c', CompPcsClosed tr x.chainKey := fun x hx => by
  unfold setRecvChain at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  split; exact hc'; exact hrecv y hy

local macro "peel_step" h:ident : tactic =>
  `(tactic| first
    | replace $h := trStateStoredAt_append_other rfl $h
    | replace $h := pqxdhStoredAt_append_other rfl $h
    | replace $h := isCompDhsOf_append_other rfl rfl $h
    | replace $h := isCompDhsOf_append_tr_inertB rfl $h
    | replace $h := (eventLogged_append_other_iff rfl).mp $h
    | replace $h := (baseAttackerKnows_append_trSt _ _ _ _).mp $h
    | replace $h := (baseAttackerKnows_append_cEv _ _ _).mp $h
    | replace $h := (baseAttackerKnows_append_trEv _ _ _).mp $h
    | replace $h := (baseAttackerKnows_append_pqEv _ _ _).mp $h
    | replace $h := (baseAttackerKnows_append_rnd _ _ _).mp $h)
local macro "peel_other" h:ident : tactic => `(tactic| repeat peel_step $h)
local macro "peel_done" h:ident : tactic => `(tactic| repeat (first | exact .inl $h | exact $h | peel_step $h))

private theorem pcs_decrypt_tail (me : Participant) (srcIdx : Nat) (msg : TRSignalMsg)
    (st : TRState) (c c' : RecvChain) (seed pqSalt m spqr' : Bytes) (tr : ExecTrace)
    (hInv : CompDhsOriginInv tr) (hdhs : IsCompDhsOf tr st.dhs (st.sessionInfo me) st.rIdx)
    (hrIdx_pos : 1 ≤ st.rIdx) (hrk : CompPcsClosed tr st.rk) (hcks : CompPcsClosed tr st.cks)
    (hrecv : ∀ x ∈ st.recv, CompPcsClosed tr x.chainKey)
    (hcons : consumeMessageKey c msg.counter = some (seed, c')) (hspqr' : CompPcsClosed tr spqr') :
    CompDhsOriginInv ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr).2.val :=
  step_decryptTail
    (P := fun t' => CompDhsOriginInv t' ∧ ∀ dhs s' r', IsCompDhsOf t' dhs s' r' → IsCompDhsOf tr dhs s' r')
    me srcIdx st msg c c' seed pqSalt m spqr' hcons ⟨hInv, fun _ _ _ h => h⟩
    (fun _ _ _ _ _ _ ⟨hI, hd⟩ =>
      ⟨hI.append_trEv (fun _ _ _ h => isCompDhsOf_append_tr_inert (h := h))
        (fun _ _ _ _ _ _ heq => by injection heq with _ _ _ hseed _ _; subst hseed; exact .kdfUncond rfl _ _),
       fun _ _ _ h => hd _ _ _ (isCompDhsOf_append_tr_inert (h := h))⟩)
    fun tSkip hle_sk _ ⟨hI_sk, hd_sk⟩ => by
      let stOut : TRState := { st with recv := setRecvChain st.recv c', spqr := spqr' }
      let tFinal := ((tSkip.append (TREvE (.Received me st.peer msg.ratchetKey msg.counter m))).append
        (TREvE (.MessageKey (st.sessionInfo me) .receiver seed pqSalt msg.counter c.rIdx srcIdx))).append
        (TRStE me stOut)
      have hle_final : tr ≤ tFinal := Trace.le_trans _ _ _ hle_sk (by dy_le)
      have hfresh : ∀ dhs s' r', IsCompDhsOf tFinal dhs s' r' →
          IsCompDhsOf tr dhs s' r' ∨ ∀ t < tr.length, ∀ sz, dhs ≠ mkRand t sz := fun dhs s' r' h => by
        rcases isCompDhsOf_append_trSt h with h | ⟨hd, hs, hr⟩
        · peel_other h; exact .inl (hd_sk dhs s' r' h)
        · rw [hd, hs, hr]; exact .inl hdhs
      exact (hI_sk.append_tr_inert.append_tr_inert).append_trSt_existing
        (hdhs.mono (Trace.le_trans _ _ _ hle_sk (by dy_le)))
        ⟨hrIdx_pos, hrk.mono_of_fresh hle_final hfresh, hcks.mono_of_fresh hle_final hfresh,
         setRecvChain_closed (fun x hx => (hrecv x hx).mono_of_fresh hle_final hfresh)
           (consumeMessageKey_chainKey_closed hcons),
         hspqr'.mono_of_fresh hle_final hfresh⟩

private theorem pcs_preserves_aliceStart (a b : Participant) (idStateIdx regIdxB : Nat)
    (bh : BundleHandles) : Preserves CompDhsOriginInv (aliceStart a b idStateIdx regIdxB bh) :=
  fun tr₀ hInv₀ =>
  step_aliceStart a b idStateIdx regIdxB bh hInv₀ (hInv₀.append_rnd 32)
    fun ikA ikB _ spk _ pqpk _ opk _ _ _ _ _ _ _ _ _ _ _ _ => by
      let o := aliceOut tr₀ ikA ikB spk pqpk opk
      let tr₁ := (tr₀.append (RndE 32)).append (RndE 32)
      let dhsA := mkRand tr₁.length 32
      let tr₂ := tr₁.append (RndE 32); let tr₃ := tr₂.append (NetE o.ek)
      let stA := aliceInitSt b o dhsA
      let evInit := TREvent.InitSession a b (dhPk dhsA) o.spk
      refine ((hInv₀.append_rnd 32).append_rnd 32).preserve_fresh (by dy_le) tr₁.length
        (stA.sessionInfo a) 1 (Nat.le_refl _) (randAt_mono (by dy_le) (randAt_here tr₁ 32))
        (fun _ _ _ h => (isCompDhsOf_append_trSt h).elim (fun h => by peel_done h)
          fun ⟨h1, h2, h3⟩ => .inr ⟨h1, h2, h3⟩)
        (fun _ _ _ h => (trStateStoredAt_append_same h).elim (fun ⟨_, h⟩ => by peel_done h)
          fun ⟨_, rfl, rfl⟩ =>
            .inr ⟨Nat.le_refl 1, .kdfUncond rfl _ _, .kdfUncond rfl _ _,
              fun _ hc => by dsimp [stA, aliceInitSt] at hc; rw [List.mem_singleton] at hc; subst hc; exact .kdfUncond rfl _ _,
              .spqrInit (.kdfUncond rfl _ _) (.literal _)⟩)
        (fun _ _ _ _ _ _ h => by
          peel_other h
          rcases (eventLogged_append_same_iff (ev₀ := evInit)).mp h with h | heq
          · peel_done h
          · nomatch heq)
        (fun _ _ _ h => by peel_done h)
        (fun msg h => by
          peel_other h
          rcases (baseAttackerKnows_append_net tr₃ o.ct msg).mp h with rfl | h
          · exact .inr (.kemEncap _ _)
          · rcases (baseAttackerKnows_append_net tr₂ o.ek msg).mp h with rfl | h
            · exact .inr (.dhPkPred trivial)
            · peel_done h)

private theorem pcs_preserves_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    Preserves CompDhsOriginInv (bobStart b a kh regIdxA mh pqIdx spqrMsgIdx) := fun tr₀ hInv₀ =>
  step_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx hInv₀ (hInv₀.append_rnd 32)
    (fun _ _ _ _ hspqr => (hInv₀.append_rnd 32).append_net (GenClosed.spqrRecvKey_of hspqr))
    (fun _ _ _ _ _ hspqr _ =>
      ((hInv₀.append_rnd 32).append_net (GenClosed.spqrRecvKey_of hspqr)).append_pqEv _)
    fun ikB spkSk pqsk opkSk ikA _ ek ct _ keys msg raw seed c' spqr' key pqSalt m t4
      _ _ _ _ _ _ _ _ hagree hraw _ hparse _ hcons hspqr _ _ _ hle₃₄ _ hopk₄ => by
      have hkeys : keys = pqxdhKdf _ := bobAgreement_eq_some_iff.mp hagree
      have hpq₀ := CompPcsClosed.parseTrSignalMsg_pqRatchet
        (hInv₀.base_ok raw hraw.baseAttackerKnows) hparse
      let dhs' := mkRand tr₀.length 32
      let c := bobRecvChain keys msg.ratchetKey spkSk
      let st := bobRatchetSt a ikB ikA keys spkSk msg.ratchetKey dhs'
      let tr₁ := tr₀.append (RndE 32)
      let evBob := PQXDHEvent.BobDone b a (dhPk ikB) ikA (dhPk spkSk) (kemPk pqsk)
        (opkSk.map dhPk) ek ct keys
      let evDH := TREvent.DHRatchet b a msg.ratchetKey (dhPk dhs')
      let evHon := TREvent.HonestDH (st.sessionInfo b) dhs' 0
      let tr₅ := (t4.append (PQEvE evBob)).append (TREvE evDH)
      let tr₇ := (tr₅.append (TREvE evHon)).append (CEvE (.HandshakeSession (st.sessionInfo b) t4.length))
      have hle₁₇ : tr₁ ≤ tr₇ := Trace.le_trans _ _ _ (by dy_le) (Trace.le_trans _ _ _ hle₃₄ (by dy_le))
      have hle₀₇ : tr₀ ≤ tr₇ := Trace.le_trans _ _ _ (by dy_le) hle₁₇
      have hdhs₀₇ : ∀ dhs s' r', IsCompDhsOf tr₇ dhs s' r' →
          IsCompDhsOf tr₀ dhs s' r' ∨ (dhs = mkRand tr₀.length 32 ∧ s' = st.sessionInfo b ∧ r' = 2) :=
        fun dhs s' r' h => by
          peel_other h
          rcases isCompDhsOf_append_honestDH h with h | ⟨rfl, rfl, rfl⟩
          · peel_other h
            rcases hopk₄ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> peel_done h
          · exact .inr ⟨rfl, rfl, rfl⟩
      have hInv₇ := hInv₀.preserve_fresh hle₀₇ tr₀.length (st.sessionInfo b) 2 (Nat.le_refl _)
        (randAt_mono hle₁₇ (randAt_here tr₀ 32)) hdhs₀₇
        (fun _ _ _ h => by peel_other h; rcases hopk₄ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> peel_done h)
        (fun _ _ _ _ _ _ h => by
          peel_other h
          rcases (eventLogged_append_same_iff (tr := tr₅) (ev₀ := evHon)).mp h with h | heq
          · rcases (eventLogged_append_same_iff (ev₀ := evDH)).mp h with h | heq
            · peel_other h; rcases hopk₄ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> peel_done h
            · nomatch heq
          · nomatch heq)
        (fun _ _ _ h => by peel_other h; rcases hopk₄ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> peel_done h)
        (fun b' h => by
          peel_other h
          have h2 : (tr₁.append (NetE key)).BaseAttackerKnows b' := by
            rcases hopk₄ with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
            · exact h
            · exact (baseAttackerKnows_append_pqEv _ _ _).mp h
          rcases (baseAttackerKnows_append_net tr₁ key b').mp h2 with rfl | h
          · exact .inr (GenClosed.spqrRecvKey_of hspqr)
          · peel_done h)
      have hspqr'₇ := GenClosed.spqrRecvState_of hspqr
        (.spqrInit (by rw [hkeys]; exact .kdfUncond rfl _ _) (.literal _))
        (hpq₀.mono_of_fresh hle₀₇ (fresh_of_dhs_at_len hdhs₀₇))
      exact pcs_decrypt_tail b _ msg st c c' seed pqSalt m spqr' tr₇ hInv₇
        (.inr (.inl ⟨0, eventLogged_mono (by dy_le) (eventLogged_here tr₅ evHon), rfl⟩))
        (Nat.le_add_left 1 1) (.kdfUncond rfl _ _) (.kdfUncond rfl _ _)
        (fun _ hx => by
          dsimp [st, bobRatchetSt, bobRecvChain] at hx
          rw [List.mem_singleton] at hx; subst hx; exact .kdfUncond rfl _ _)
        hcons hspqr'₇

private theorem pcs_preserves_messageEncrypt (me : Participant) (stH coinsSz pqIdx : Nat) :
    Preserves CompDhsOriginInv (messageEncrypt me stH coinsSz pqIdx) := fun tr₀ hInv₀ =>
  step_messageEncrypt me stH coinsSz pqIdx hInv₀
    (fun st _ _ =>
      ((hInv₀.append_rnd 32).append_rnd coinsSz).append_net (GenClosed.spqrSendKey_of st.spqr _))
    fun st pqSalt hst₀ _ _ _ => by
      have hdhs₀ : IsCompDhsOf tr₀ st.dhs (st.sessionInfo me) st.rIdx :=
        .inl ⟨st, stH, hst₀, rfl, rfl, rfl⟩
      have hst_closed₀ := hInv₀.trSt_ok me st stH hst₀
      let m := mkRand tr₀.length 32; let tr₁ := tr₀.append (RndE 32)
      let coins := mkRand tr₁.length coinsSz; let tr₂ := tr₁.append (RndE coinsSz)
      let tr₃ := tr₂.append (NetE (Spqr.spqrSend st.spqr coins).2.1)
      let st' : TRState := {
        st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (Spqr.spqrSend st.spqr coins).1 }
      let tr₆ := ((tr₃.append (TREvE (.Sent me st.peer (dhPk st.dhs) st.ns m))).append
        (TREvE (.MessageKey (st.sessionInfo me) .sender (kdfCk st.cks).2 pqSalt st.ns st.rIdx stH))).append
        (TRStE me st')
      have hdhs_same₃₆ : ∀ dhs s rIdx, IsCompDhsOf tr₆ dhs s rIdx → IsCompDhsOf tr₃ dhs s rIdx :=
        fun dhs s rIdx h => by
          rcases isCompDhsOf_append_trSt h with h | ⟨rfl, rfl, rfl⟩
          · peel_done h
          · exact hdhs₀.mono (by dy_le)
      have hst₀_₆ : TRStateClosed tr₆ st := hst_closed₀.mono_of_fresh (by dy_le) fun dhs s rIdx h => by
        have h₃ := hdhs_same₃₆ dhs s rIdx h; peel_done h₃
      have hcoins₆ : CompPcsClosed tr₆ coins :=
        ((hInv₀.append_rnd 32).fresh_rand_closed coinsSz).mono_append_other.mono_of_fresh (by dy_le)
          fun dhs s rIdx h => .inl (hdhs_same₃₆ dhs s rIdx h)
      have hm₆ : CompPcsClosed tr₆ m :=
        ((hInv₀.fresh_rand_closed 32).mono_append_other.mono_append_other).mono_of_fresh (by dy_le)
          fun dhs s rIdx h => .inl (hdhs_same₃₆ dhs s rIdx h)
      have hInv₃ := ((hInv₀.append_rnd 32).append_rnd coinsSz).append_net
        (GenClosed.spqrSendKey_of st.spqr coins)
      have hInv₆ := (hInv₃.append_tr_inert.append_tr_inert).append_trSt_existing
        (st₀ := st') (hdhs₀.mono (by dy_le))
        ⟨hst₀_₆.1, hst₀_₆.2.1, .kdfUncond rfl _ _, hst₀_₆.2.2.2.1,
          .spqrSendState hst₀_₆.2.2.2.2 hcoins₆⟩
      exact hInv₆.append_net_of
        (.concat (.trWireMsg (.dhPkPred trivial) (.symEnc hm₆) (.spqrSendMsg _ _)) (.trunc8 _))

private theorem pcs_preserves_messageDecrypt (me : Participant) (stH msgH pqIdx : Nat)
    (spqrMsgIdx : UInt32) : Preserves CompDhsOriginInv (messageDecrypt me stH msgH pqIdx spqrMsgIdx) :=
  fun tr₀ hInv₀ =>
  step_messageDecrypt me stH msgH pqIdx spqrMsgIdx hInv₀ (hInv₀.append_rnd 32)
    (fun t _ _ _ _ ht hspqr => by
      rcases ht with rfl | rfl
      · exact hInv₀.append_net (GenClosed.spqrRecvKey_of hspqr)
      · exact (hInv₀.append_rnd 32).append_net (GenClosed.spqrRecvKey_of hspqr))
    (fun st₀ msg raw c c' seed spqr' key pqSalt m hst₀ hraw _ hparse _ hcons hspqr _ _ _ => by
      have hdhs₀ : IsCompDhsOf tr₀ st₀.dhs (st₀.sessionInfo me) st₀.rIdx :=
        .inl ⟨st₀, stH, hst₀, rfl, rfl, rfl⟩
      have hpq₀ := CompPcsClosed.parseTrSignalMsg_pqRatchet
        (hInv₀.base_ok raw hraw.baseAttackerKnows) hparse
      have hst₀_₁ : TRStateClosed (tr₀.append (NetE key)) st₀ := (hInv₀.trSt_ok me st₀ stH hst₀).mono_of_fresh
        (by dy_le) fun _ _ _ h => .inl (isCompDhsOf_append_other (h := h))
      exact pcs_decrypt_tail me stH msg st₀ c c' seed pqSalt m spqr' (tr₀.append (NetE key))
        (hInv₀.append_net (GenClosed.spqrRecvKey_of hspqr)) (hdhs₀.mono (by dy_le))
        hst₀_₁.1 hst₀_₁.2.1 hst₀_₁.2.2.1 hst₀_₁.2.2.2.1 hcons
        (GenClosed.spqrRecvState_of hspqr hst₀_₁.2.2.2.2 hpq₀.mono_append_other))
    (fun st₀ msg raw c' seed spqr' key pqSalt m hst₀ hraw _ hparse _ _ hcons hspqr _ _ _ => by
      have hpq₀ := CompPcsClosed.parseTrSignalMsg_pqRatchet
        (hInv₀.base_ok raw hraw.baseAttackerKnows) hparse
      let dhs' := mkRand tr₀.length 32
      let c := nextRecvChain st₀ msg.ratchetKey
      let st := ratchetNextSt st₀ msg.ratchetKey dhs'
      let tr₁ := tr₀.append (RndE 32); let tr₂ := tr₁.append (NetE key)
      let evDH := TREvent.DHRatchet me st.peer msg.ratchetKey (dhPk dhs')
      let tr₃ := tr₂.append (TREvE evDH)
      let evHon := TREvent.HonestDH (st.sessionInfo me) dhs' (st.rIdx - 2)
      let tr₄ := tr₃.append (TREvE evHon)
      have hrIdx_eq : (st.rIdx - 2) + 2 = st.rIdx := by dsimp [st, ratchetNextSt]; omega
      have hdhs₀₄ : ∀ dhs s' r', IsCompDhsOf tr₄ dhs s' r' →
          IsCompDhsOf tr₀ dhs s' r' ∨ (dhs = mkRand tr₀.length 32 ∧ s' = st.sessionInfo me ∧ r' = st.rIdx) :=
        fun dhs s' r' h => by
          rcases isCompDhsOf_append_honestDH h with h | ⟨rfl, rfl, rfl⟩
          · peel_done h
          · exact .inr ⟨rfl, rfl, hrIdx_eq⟩
      have hInv₄ := hInv₀.preserve_fresh (by dy_le) tr₀.length (st.sessionInfo me) st.rIdx
        (Nat.le_refl _) (randAt_mono (by dy_le) (randAt_here tr₀ 32)) hdhs₀₄
        (fun _ _ _ h => by peel_done h)
        (fun _ _ _ _ _ _ h => by
          rcases (eventLogged_append_same_iff (tr := tr₃) (ev₀ := evHon)).mp h with h | heq
          · rcases (eventLogged_append_same_iff (tr := tr₂) (ev₀ := evDH)).mp h with h | heq
            · peel_done h
            · nomatch heq
          · nomatch heq)
        (fun _ _ _ h => by peel_done h)
        (fun b' h => by
          peel_other h
          rcases (baseAttackerKnows_append_net tr₁ key b').mp h with rfl | h
          · exact .inr (GenClosed.spqrRecvKey_of hspqr)
          · peel_done h)
      have hfresh₀₄ := fresh_of_dhs_at_len hdhs₀₄
      have hst₀_₄ := (hInv₀.trSt_ok me st₀ stH hst₀).mono_of_fresh (by dy_le) hfresh₀₄
      exact pcs_decrypt_tail me stH msg st c c' seed pqSalt m spqr' tr₄ hInv₄
        (.inr (.inl ⟨st.rIdx - 2, eventLogged_here tr₃ evHon, hrIdx_eq.symm⟩))
        (by dsimp [st, ratchetNextSt]; omega) (.kdfUncond rfl _ _) (.kdfUncond rfl _ _)
        (fun x hx => by
          dsimp [st, ratchetNextSt] at hx
          rcases List.mem_append.mp (List.mem_of_mem_drop hx) with hx' | hx'
          · exact hst₀_₄.2.2.2.1 x hx'
          · rw [List.mem_singleton] at hx'; subst hx'; exact .kdfUncond rfl _ _)
        hcons (GenClosed.spqrRecvState_of hspqr hst₀_₄.2.2.2.2
          (hpq₀.mono_of_fresh (by dy_le) hfresh₀₄)))

/-- Every trace reachable under `Composed.reachability` satisfies `CompDhsOriginInv`. -/
theorem compDhsOriginInv_reachable {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability) : CompDhsOriginInv tr :=
  composed_reachable_induction CompDhsOriginInv.nil
    (fun _ _ hk hInv => hInv.append_net_of (CompPcsClosed.of_attackerKnows hInv.base_ok hk))
    (fun p tr₀ hInv₀ => step_registerIdentity p hInv₀
      (((((hInv₀.append_rnd 32).append_pqEv _).append_net (.dhPkPred trivial)).append_net (.vk _)).append_pqSt
        p _ (hInv₀.fresh_rand_closed 32).mono_append_other.mono_append_other.mono_append_other))
    (Symbolic.Proofs.DyWP.CompStepWP.preserves_registerCorruptIdentity
      (fun _ _ _ _ h => h.append_pqEv _) (fun _ _ _ h => h.append_pqEv _))
    (fun b idIdx tr₀ hInv₀ => step_genSignedPrekey b idIdx hInv₀ fun _ _ =>
      (((((hInv₀.append_rnd 32).append_rnd 64).append_pqEv _).append_pqSt b _
        (hInv₀.fresh_rand_closed 32).mono_append_other.mono_append_other).append_net
        (.dhPkPred trivial)).append_net (.sign _ _ _))
    (fun b idIdx tr₀ hInv₀ => step_genPQPrekey b idIdx hInv₀ fun _ _ =>
      (((((hInv₀.append_rnd 64).append_rnd 64).append_pqEv _).append_pqSt b _
        (hInv₀.fresh_rand_closed 64).mono_append_other.mono_append_other).append_net_of
        (.kemPk (hInv₀.fresh_rand_closed 64).mono_append_other.mono_append_other.mono_append_other)).append_net
        (.sign _ _ _))
    (fun b tr₀ hInv₀ => step_genOneTimePrekey b
      ((((hInv₀.append_rnd 32).append_pqEv _).append_pqSt b _
        (hInv₀.fresh_rand_closed 32).mono_append_other).append_net (.dhPkPred trivial)))
    pcs_preserves_aliceStart pcs_preserves_bobStart pcs_preserves_messageEncrypt
    (Symbolic.Proofs.DyWP.CompStepWP.preserves_messageEncryptAbort (fun _ n h => h.append_rnd n))
    pcs_preserves_messageDecrypt
    (fun me stH msgH evH pqIdx spqrMsgIdx tr₀ hInv₀ =>
      step_messageDecryptSkipped me stH msgH evH pqIdx spqrMsgIdx hInv₀
        (fun _ _ _ _ hspqr => hInv₀.append_net (GenClosed.spqrRecvKey_of hspqr))
        fun st _ raw s pk n seed rIdx _ spqr' key pqSalt m hst₀ hraw _ hparse _ _ _ _ _ hspqr _ _ _ => by
          have hdhs₀ : IsCompDhsOf tr₀ st.dhs (st.sessionInfo me) st.rIdx :=
            .inl ⟨st, stH, hst₀, rfl, rfl, rfl⟩
          have hpq₀ := CompPcsClosed.parseTrSignalMsg_pqRatchet
            (hInv₀.base_ok raw hraw.baseAttackerKnows) hparse
          let tr₄ := (((tr₀.append (NetE key)).append (TREvE (.SkippedKeyUsed s evH))).append
            (TREvE (.Received me st.peer pk n m))).append
            (TREvE (.MessageKey s .receiver seed pqSalt n rIdx stH))
          have hfresh₀₅ : ∀ dhs s' r', IsCompDhsOf (tr₄.append (TRStE me { st with spqr := spqr' }))
              dhs s' r' → IsCompDhsOf tr₀ dhs s' r' ∨ ∀ t < tr₀.length, ∀ sz, dhs ≠ mkRand t sz :=
            fun _ _ _ h => (isCompDhsOf_append_trSt h).elim (fun h => by peel_done h)
              fun ⟨h1, h2, h3⟩ => by subst h1 h2 h3; exact .inl hdhs₀
          have hst₀_₅ := (hInv₀.trSt_ok me st stH hst₀).mono_of_fresh (by dy_le) hfresh₀₅
          exact ((hInv₀.append_net (GenClosed.spqrRecvKey_of hspqr)).append_tr_inert.append_tr_inert.append_tr_inert).append_trSt_existing
            (hdhs₀.mono (by dy_le))
            ⟨hst₀_₅.1, hst₀_₅.2.1, hst₀_₅.2.2.1, hst₀_₅.2.2.2.1,
              GenClosed.spqrRecvState_of hspqr hst₀_₅.2.2.2.2 (hpq₀.mono_of_fresh (by dy_le) hfresh₀₅)⟩)
    (fun me stH kc tr₀ hInv₀ =>
      step_exposeKey me stH kc hInv₀
        (fun st hst => pcs_log_inert_send _ rfl st.rk (hInv₀.trSt_ok me st stH hst).2.1 hInv₀)
        (fun st hst => by
          have hdhs₀ : IsCompDhsOf tr₀ st.dhs (st.sessionInfo me) st.rIdx :=
            .inl ⟨st, stH, hst, rfl, rfl, rfl⟩
          obtain ⟨t, hrnd, hdhs_eq⟩ := hInv₀.dhs_rand _ _ _ hdhs₀
          have hdhs₁ : CompPcsClosed (tr₀.append (TREvE (.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx)))
              st.dhs :=
            hdhs_eq ▸ .exposed (.inl ⟨t, 32, rfl, randAt_mono (by dy_le) hrnd,
              .inr (.inl ⟨st.sessionInfo me, st.rIdx,
                hdhs_eq ▸ eventLogged_here tr₀ (TREvent.ExposedDHs (st.sessionInfo me) st.dhs st.rIdx)⟩)⟩)
          exact (hInv₀.append_trEv (fun _ _ _ => isCompDhsOf_append_exposedDHs hdhs₀)).append_net_of hdhs₁)
        (fun st hst => pcs_log_inert_send _ rfl st.cks (hInv₀.trSt_ok me st stH hst).2.2.1 hInv₀)
        (fun st _ c hst hfind => pcs_log_inert_send _ rfl c.chainKey
          ((hInv₀.trSt_ok me st stH hst).2.2.2.1 c (List.mem_of_find?_eq_some hfind)) hInv₀))
    (fun me stH tr₀ hInv₀ => step_exposeSpqr me stH hInv₀ fun st hst =>
      pcs_log_inert_send _ rfl st.spqr (hInv₀.trSt_ok me st stH hst).2.2.2.2 hInv₀)
    (fun idx tr₀ hInv₀ => step_exposeSkipped idx hInv₀ fun s pk n seed rIdx src hev =>
      pcs_log_inert_send _ rfl seed (hInv₀.skipped_ok s pk n seed rIdx src ⟨idx, hev⟩) hInv₀)
    (fun p sIdx tr₀ hInv₀ => step_compromiseIK p sIdx hInv₀ fun _ hst => hInv₀.append_compromise _ hst)
    (fun b sIdx tr₀ hInv₀ => step_compromiseSPK b sIdx hInv₀ fun _ hst => hInv₀.append_compromise _ hst)
    (fun b sIdx tr₀ hInv₀ => step_compromisePQSPK b sIdx hInv₀ fun _ hst => hInv₀.append_compromise _ hst)
    (fun b sIdx tr₀ hInv₀ => step_compromiseOPK b sIdx hInv₀ fun _ hst _ => hInv₀.append_compromise _ hst)
    (Symbolic.Proofs.DyWP.CompStepWP.preserves_breakDH (fun _ h => h.append_pqEv _))
    (Symbolic.Proofs.DyWP.CompStepWP.preserves_breakKEM (fun _ h => h.append_pqEv _))
    (fun pkIdx tr₀ hInv₀ => step_invertDH pkIdx hInv₀ fun _ _ hbrkB _ _ _ =>
      hInv₀.append_net_of (.exposed (.inr (brokenDHB_eq_true_imp_eventLogged hbrkB))))
    (fun pkIdx tr₀ hInv₀ => step_invertKEM pkIdx hInv₀ fun pk _ _ hpk _ hinv =>
      hInv₀.append_net_of (CompPcsClosed.inv_kemPk
        ((kemPkInvert_eq_some_iff.mp hinv) ▸ hInv₀.base_ok pk hpk.baseAttackerKnows)))
    hreach

end Symbolic.Swarm.COMPOSED.CompRatchet

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.X25519 DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo TREvent hmac hkdfBlock1 createChain kdfCk chainKeyAt
  DerivesMsgKey RootDescends DerivesChain zeroSalt trMsgKeys)
open DY.Libsignal.PQXDH (PQXDHEvent pqxdhKdf HandshakeKeysAt)
open DY.Libsignal.TripleRatchet.Cheval (StateStoredAt TRKeyKnown HandshakeRootCompromised
  CompromisedKey HonestDHKey PCSQuery)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompTermAlgebra

/-! ## `MsgEncWitnessAt`, Witness Closure, and Honest DH Inversion -/

/-- Monotone witness that `r` was stored as SPQR send coins in a `TRState` or sent as a
`SymEnc.symEnc` plaintext inside a `TrWireMsg` on `tr`. -/
private def MsgEncWitnessAt (tr : ExecTrace) (r : Bytes) : Prop :=
  (∃ me st idx s, StateStoredAt me st idx tr ∧ st.spqr = (Spqr.spqrSend s r).1) ∨
  (∃ v rk c pc k iv pq ev mac, tr.BaseAttackerKnows (Concat.concat
      (TrWire.trWireMsg v rk c pc (SymEnc.symEnc k iv r) pq ev) mac))

private theorem MsgEncWitnessAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {r : Bytes}
    (h : MsgEncWitnessAt tr r) : MsgEncWitnessAt tr' r :=
  h.imp (fun ⟨me, st, idx, s, hst, hs⟩ => ⟨me, st, idx, s, CompTrace.trStateStoredAt_mono hle hst, hs⟩)
    (fun ⟨v, rk, c, pc, k, iv, pq, ev, mac, hb⟩ =>
      ⟨v, rk, c, pc, k, iv, pq, ev, mac, baseAttackerKnows_mono hle hb⟩)

private theorem msgEncWitnessAt_implies_compPcsClosed {tr : ExecTrace} (hInv : CompDhsOriginInv tr)
    {r : Bytes} (hw : MsgEncWitnessAt tr r) : CompPcsClosed tr r := by
  rcases hw with ⟨me, st, idx, s, hst, hspqr⟩ | ⟨_, _, _, _, _, _, _, _, _, hbase⟩
  · have hspqr_c := (hInv.trSt_ok me st idx hst).2.2.2.2
    rw [hspqr] at hspqr_c; exact (CompPcsClosed.inv_spqrSendState hspqr_c).2
  · exact CompPcsClosed.inv_symEnc
      (CompPcsClosed.inv_trWireMsg (CompPcsClosed.inv_concat (hInv.base_ok _ hbase)).1).2.1

private theorem compClosedInvW_of_reachable {tr : ExecTrace}
    (hr : tr.Reachable DY.Libsignal.Composed.reachability) : TightClosedInv MsgEncWitnessAt tr :=
  tightClosedInv_of_reachable MsgEncWitnessAt.mono
    (tight_preserves_messageEncrypt_of MsgEncWitnessAt.mono fun me st _ _ _ _ =>
      ⟨.inl ⟨me, _, _, st.spqr, CompTrace.at?_append_here _ (TRStE me _), rfl⟩,
       .inr ⟨_, _, _, _, _, _, _, _, _, (CompTrace.baseAttackerKnows_append_net _ _ _).mpr (.inl rfl)⟩⟩)
    hr

private theorem attackerKnows_implies_compTrClosed_witness {tr : ExecTrace}
    (hr : tr.Reachable DY.Libsignal.Composed.reachability) {t : Bytes} (hk : t.AttackerKnows tr) :
    CompTrClosed (StructuredExposure MsgEncWitnessAt tr) t :=
  (TightClosedInv.of_attackerKnows (compClosedInvW_of_reachable hr) hk).to_compTrClosed

section WitnessPub
unseal Bytes

private theorem pub_of_msgEncWitnessAt {tr : ExecTrace} (hinv : SpqrInv tr) {r : Bytes}
    (hw : MsgEncWitnessAt tr r) : Pub tr r := by
  rcases hw with ⟨me, st, idx, s, hst, hspqr⟩ | ⟨_, _, _, _, _, _, _, _, _, hbase⟩
  · obtain ⟨_, _, _, _, _, _, hspqr_from, _, _, _⟩ := hinv.trStOK me st idx hst
    rw [hspqr] at hspqr_from
    generalize hq : (Spqr.spqrSend s r).1 = q at hspqr_from
    cases hspqr_from with
    | send _ hc =>
      have hv := congrArg (fun b : Bytes => b.view? Spqr.SendState.SubF) hq
      simp only [Spqr.spqrSend, BytesView.view_pack, Option.some.injEq,
        Spqr.SendState.SubF.mk.injEq] at hv
      exact hv.2 ▸ hc
    | _ =>
      dsimp [Spqr.spqrSend, Spqr.spqrInit] at hq
      exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none hq)
  · exact CompPubInv.Pub.inv_enc hinv
      (CompPubInv.Pub.inv_trWire hinv (CompPubInv.Pub.inv_cat hinv (hinv.netPub _ hbase)).1).2.1

end WitnessPub

private theorem ratchetSecret_compromised_of_witnessClosure {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {d : Bytes} (hhon : HonestDHKey tr d)
    (hcl : CompTrClosed (StructuredExposure MsgEncWitnessAt tr) d) : CompromisedKey tr d := by
  have hInv := compDhsOriginInv_reachable hreach
  have hdhs : ∃ s rIdx, IsCompDhsOf tr d s rIdx := hhon.elim
    (fun ⟨s, i, hev⟩ => ⟨s, i + 2, .inr (.inl ⟨i, hev, rfl⟩)⟩)
    (fun ⟨me, st, idx, hst, hd⟩ => ⟨st.sessionInfo me, st.rIdx, .inl ⟨st, idx, hst, rfl, hd, rfl⟩⟩)
  obtain ⟨s, rIdx, hdhs⟩ := hdhs
  obtain ⟨t, _, rfl⟩ := hInv.dhs_rand d s rIdx hdhs
  have hk := (structuredExposure_mkRand_iff MsgEncWitnessAt tr t 32).mp (CompTrClosed.inv_rnd hcl)
  have hclPcs : CompPcsClosed tr (mkRand t 32) :=
    hk.elim (CompPcsClosed.of_attackerKnows hInv.base_ok) (msgEncWitnessAt_implies_compPcsClosed hInv)
  rcases CompPcsClosed.inv_rnd hclPcs with ⟨_, hnot | ⟨s', r', hexp⟩ | hbrk⟩ | hbrk
  · exact False.elim (hnot s rIdx hdhs)
  · exact .inr (.inl ⟨s', r', hexp⟩)
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hhon, hbrk⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hhon, hbrk⟩)))))

private theorem healShare_compromised_of_witnessClosure {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    {ownSk peerSk : Bytes} (hOwn : HonestDHKey tr ownSk) (hPeer : HonestDHKey tr peerSk)
    (hcl : CompTrClosed (StructuredExposure MsgEncWitnessAt tr)
      (X25519.agree (DiffieHellman.dhPk peerSk) ownSk)) :
    CompromisedKey tr ownSk ∨ CompromisedKey tr peerSk := by
  dsimp only [X25519.agree] at hcl; rw [x25519Key_dhPk] at hcl
  exact (CompTrClosed.inv_dh_dhPk_of_nonDh (not_structuredExposure_dh_pack MsgEncWitnessAt tr) hcl).elim
    (fun hP => .inr (ratchetSecret_compromised_of_witnessClosure hreach hPeer hP))
    (fun hO => .inl (ratchetSecret_compromised_of_witnessClosure hreach hOwn hO))

/-! ## `RootDescends` Genealogy and `post_compromise_security` -/

private theorem rootDescends_of_pqxdhKdf_rk_createChain_fst {ikm rk_prev pk sk : Bytes}
    (h : RootDescends (pqxdhKdf ikm).rk (createChain rk_prev pk sk).1) :
    RootDescends (pqxdhKdf ikm).rk rk_prev := by
  generalize htarget : (createChain rk_prev pk sk).1 = target at h
  cases h with
  | refl => exact False.elim (pqxdhKdf_rk_ne_createChain_fst ikm rk_prev pk sk htarget.symm)
  | step hprev => obtain ⟨rfl, _⟩ := createChain_fst_inj htarget; exact hprev

private theorem rootDescends_pqxdhKdf_rk_of_right {ikm r₁ r₂ : Bytes}
    (h₁ : RootDescends r₁ r₂) (h₂ : RootDescends (pqxdhKdf ikm).rk r₂) :
    RootDescends (pqxdhKdf ikm).rk r₁ := by
  induction h₁ with
  | refl => exact h₂
  | step _ ih => exact ih (rootDescends_of_pqxdhKdf_rk_createChain_fst h₂)

private theorem rootDescends_of_eq_createChain_snd {dh₁ ikm ck₀ rk_prev pk sk : Bytes} {m : Nat}
    (hd : ∃ p₀ sk₀, dh₁ = DiffieHellman.dh (X25519.normalizeX25519Key p₀) sk₀)
    (hroot : CompChainRootFrom1 dh₁ ikm m ck₀) (heq : ck₀ = (createChain rk_prev pk sk).2) :
    RootDescends (pqxdhKdf ikm).rk rk_prev := by
  rcases m with _ | _ | _
  · exact False.elim (pqxdhLabel_ne_whisperRatchet (hkdfBlock2_inj (hroot.symm.trans heq)).2)
  · obtain ⟨hrk, _⟩ := kdfRk_snd_inj (hroot.symm.trans heq); exact hrk ▸ .refl
  · obtain ⟨rk₁, _, _, hrk₁, hck₁⟩ := hroot
    obtain ⟨hrk, _⟩ := createChain_snd_inj (hck₁.symm.trans heq); exact hrk ▸ hrk₁.to_rootDescends hd

private theorem inv_createChain_both {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s))) {rk pk sk : Bytes} :
    (CompTrClosed E (createChain rk pk sk).1 →
      E (createChain rk pk sk).1 ∨ (CompTrClosed E rk ∧ CompTrClosed E (X25519.agree pk sk))) ∧
    (CompTrClosed E (createChain rk pk sk).2 →
      E (createChain rk pk sk).2 ∨ (CompTrClosed E rk ∧ CompTrClosed E (X25519.agree pk sk))) :=
  ⟨fun h => (CompTrClosed.inv_kdfExtract h).elim .inl fun ⟨h1, _⟩ =>
     (CompTrClosed.inv_kdfExtract h1).elim (fun e => False.elim (hprk _ _ _ e)) .inr,
   fun h => (CompTrClosed.inv_kdfExtract h).elim .inl fun ⟨h1, _⟩ =>
     (CompTrClosed.inv_kdfExtract h1).elim (fun e => False.elim (hprk _ _ _ e)) .inr⟩

private theorem inv_rootDescends {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s))) {r₀ r : Bytes}
    (hdesc : RootDescends r₀ r) (hcl : CompTrClosed E r) :
    (∃ r_mid, RootDescends r₀ r_mid ∧ RootDescends r_mid r ∧ E r_mid) ∨ CompTrClosed E r₀ := by
  induction hdesc with
  | refl => exact .inr hcl
  | @step rk' theirPk ourSk hprev ih =>
    rcases CompTrClosed.inv_createChain_fst hprk hcl with hexp | hprev_c
    · exact .inl ⟨(createChain rk' theirPk ourSk).1, .step hprev, .refl, hexp⟩
    · exact (ih hprev_c).elim
        (fun ⟨r_mid, h₁, h₂, hexp⟩ => .inl ⟨r_mid, h₁, .step h₂, hexp⟩) .inr

private theorem exists_compromised_ancestor {tr : ExecTrace} (hinv : SpqrInv tr)
    (hevOK : ∀ ev, tr.EventLogged ev → CompEventScheduleOK tr ev)
    {doneIdx : Nat} {ikm rk_prev : Bytes} (hhk : HandshakeKeysAt tr doneIdx (pqxdhKdf ikm))
    (hdesc : RootDescends (pqxdhKdf ikm).rk rk_prev)
    (hcl : CompTrClosed (StructuredExposure MsgEncWitnessAt tr) rk_prev) :
    ∃ rk, RootDescends rk rk_prev ∧ CompromisedKey tr rk := by
  rcases inv_rootDescends (not_structuredExposure_kdfExtract_dh MsgEncWitnessAt tr) hdesc hcl with
      ⟨r_mid, h₀_mid, h_mid_prev, hexp⟩ | hrk₀
  · have hb1 : ∃ p i, r_mid = hkdfBlock1 p i := by cases h₀_mid <;> exact ⟨_, _, rfl⟩
    exact ⟨r_mid, h_mid_prev, inv_structuredExposure_hkdfBlock1 hevOK hb1 hexp⟩
  · rcases CompTrClosed.inv_kdfExtract_salt hrk₀ with hexp | hprk
    · exact False.elim (not_structuredExposure_pqxdhKdf_rk MsgEncWitnessAt tr ikm hexp)
    · exact ⟨(pqxdhKdf ikm).rk, hdesc, .inr (.inr (.inr (.inr (.inr (.inl
        (handshakeRootCompromised_of_structured_hmac_zeroSalt hinv
          (fun _ _ => pub_of_msgEncWitnessAt hinv) hhk hprk (.inl rfl)))))))⟩

/-- `PCSQuery tr` holds on every reachable trace `tr` of `DY.Libsignal.Composed`. -/
theorem post_compromise_security : DY.Libsignal.Composed.Security.PostCompromiseSecurity :=
  fun tr hreach => by
  have hinv := spqrInv_of_reachable tr hreach
  have hevOK := (compScheduleInv_reachable hreach).eventOK
  have hprk := not_structuredExposure_kdfExtract_dh MsgEncWitnessAt tr
  intro mk pqSalt rk_prev ownSk peerSk ⟨_, dir, n, _, _, hev⟩ htrkn hOwn hPeer hGen
  have hknown := htrkn.imp (attackerKnows_implies_compTrClosed_witness hreach)
    (attackerKnows_implies_compTrClosed_witness hreach)
  cases dir <;> {
    obtain ⟨_, _, doneIdx, ikm, dh₁, ck₀, hs, hroot, hseed⟩ := hevOK _ hev
    subst hseed
    have hdm₀ : DerivesMsgKey ck₀ (kdfCk (chainKeyAt ck₀ n.toNat)).2 := ⟨n.toNat, rfl⟩
    have hseed_c := CompTrClosed.inv_trKeyKnown
      (not_structuredExposure_trMsgKeys_cipherKey MsgEncWitnessAt tr)
      (not_structuredExposure_hmac_kdfCk_snd MsgEncWitnessAt tr) hknown
    rcases CompTrClosed.inv_kdfCk_snd_chainKeyAt hseed_c with hexp | ⟨j, hj, hexp⟩ | hck₀
    · exact .inl (inv_structuredExposure_kdfCk_snd hevOK _ hexp)
    · exact .inr (.inl ⟨chainKeyAt ck₀ j, derivesMsgKey_of_chainKeyAt_le hj rfl,
        inv_structuredExposure_chainKeyAt hroot hexp⟩)
    · rcases hGen with ⟨_, hmk_eq⟩ | ⟨ck, ⟨rk_end, pk_end, sk_end, hdesc_heal, hck_end⟩, ⟨_, hmk_eq⟩⟩
      · have hck_eq : ck₀ = (createChain rk_prev (DiffieHellman.dhPk peerSk) ownSk).2 :=
          (chainKeyAt_root_inj hroot.isChainRoot (isChainRoot_hkdfBlock2 _ _) (kdfCk_snd_inj hmk_eq)).1
        have hdesc_prev := rootDescends_of_eq_createChain_snd hs.exists_dh hroot hck_eq
        rcases (inv_createChain_both hprk).2 (hck_eq ▸ hck₀) with hexp | ⟨hrk_prev_c, hdh_c⟩
        · exact .inr (.inl ⟨ck₀, hdm₀,
            inv_structuredExposure_chainKeyAt (j := 0) hroot (by rw [chainKeyAt, hck_eq]; exact hexp)⟩)
        · exact .inr (.inr (.inr
            ⟨exists_compromised_ancestor hinv hevOK hs.2.1 hdesc_prev hrk_prev_c,
             healShare_compromised_of_witnessClosure hreach hOwn hPeer hdh_c⟩))
      · obtain ⟨hck_eq, _⟩ :=
          chainKeyAt_root_inj hroot.isChainRoot (hck_end ▸ isChainRoot_hkdfBlock2 _ _) (kdfCk_snd_inj hmk_eq)
        have hck₀_end : ck₀ = (createChain rk_end pk_end sk_end).2 := hck_eq.trans hck_end
        have hdc₀ : DerivesChain (createChain rk_prev (DiffieHellman.dhPk peerSk) ownSk).1 ck₀ :=
          ⟨rk_end, pk_end, sk_end, hdesc_heal, hck₀_end⟩
        have hrk_heal := rootDescends_pqxdhKdf_rk_of_right hdesc_heal
          (rootDescends_of_eq_createChain_snd hs.exists_dh hroot hck₀_end)
        have hdesc_prev := rootDescends_of_pqxdhKdf_rk_createChain_fst hrk_heal
        rcases CompTrClosed.inv_createChain_snd hprk (hck₀_end ▸ hck₀) with hexp | hrk_end_c
        · exact .inr (.inl ⟨ck₀, hdm₀,
            inv_structuredExposure_chainKeyAt (j := 0) hroot (by rw [chainKeyAt, hck₀_end]; exact hexp)⟩)
        · rcases inv_rootDescends hprk hdesc_heal hrk_end_c with
            ⟨r_mid, h_heal_mid, h_mid_end, hexp⟩ | hrk_heal_c
          · have hb1 : ∃ p i, r_mid = hkdfBlock1 p i := by cases h_heal_mid <;> exact ⟨_, _, rfl⟩
            exact .inr (.inr (.inl ⟨r_mid, ck₀, h_heal_mid,
              ⟨rk_end, pk_end, sk_end, h_mid_end, hck₀_end⟩, hdm₀,
              inv_structuredExposure_hkdfBlock1 hevOK hb1 hexp⟩))
          · rcases (inv_createChain_both hprk).1 hrk_heal_c with hexp | ⟨hrk_prev_c, hdh_c⟩
            · exact .inr (.inr (.inl ⟨(createChain rk_prev (DiffieHellman.dhPk peerSk) ownSk).1,
                ck₀, .refl, hdc₀, hdm₀,
                inv_structuredExposure_hkdfBlock1 hevOK ⟨_, _, rfl⟩ hexp⟩))
            · exact .inr (.inr (.inr
                ⟨exists_compromised_ancestor hinv hevOK hs.2.1 hdesc_prev hrk_prev_c,
                 healShare_compromised_of_witnessClosure hreach hOwn hPeer hdh_c⟩)) }

end Symbolic.Swarm.COMPOSED.CompRatchet
