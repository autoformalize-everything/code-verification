/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac

/-!
# Shape Inversions and KEM Ciphertext Closure

Proves `gamma'`-shape inversion for `Concat`- and `Dh`-headed terms (`concat_shape_eq_inv`,
`dhPack_shape_eq_inv`) together with the `CtClosed` invariant for attacker-known KEM ciphertexts,
shared secrets, and implicit-rejection keys on reachable composed traces.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1.Spine

open Symbolic.Proofs.DyWP.CompStepWP (preserves_aliceStart)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep (step_genPQPrekey step_bobStart step_decryptTail)
open Symbolic.Proofs.Swarm.Compress.CompPres (NonDonePQPres)

cref_open
open DY.DiffieHellman
open CryptoProofLib.Refinement (ExternInterpretation)

/-! ## `Concat`- and `Dh`-headed shape inversions -/

/-- If `u` has the shape of `concat l₁ r₁`, then `u = concat l₀ r₀` with matching child shapes. -/
theorem concat_shape_eq_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {u l₁ r₁ : DY.Bytes}
    (hsh : (gamma' i S g u).shape = (gamma' i S g (Concat.concat l₁ r₁)).shape) :
    ∃ l₀ r₀ : DY.Bytes, u = Concat.concat l₀ r₀ ∧
      (gamma' i S g l₀).shape = (gamma' i S g l₁).shape ∧
      (gamma' i S g r₀).shape = (gamma' i S g r₁).shape :=
  Symbolic.Swarm.CREF.gamma'_view?_concat_shape_inv i S g u _ _ (by
    rw [hsh, Symbolic.Swarm.CREF.TR.RecvDecStep.shape_concat_tr]
    exact DY.BytesView.view_pack (SubF := DY.Concat.Concat.SubF) _)

theorem view?_dhPack_shape_eq_some_inv_c (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (u sh_pk sh_sk : DY.Bytes) :
    DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.Dh.SubF =
        some { pk := sh_pk, sk := sh_sk } →
      ∃ pk₀ sk₀ : DY.Bytes, u = (({ pk := pk₀, sk := sk₀ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) ∧
        (gamma' i S g pk₀).shape = sh_pk ∧ (gamma' i S g sk₀).shape = sh_sk :=
  Symbolic.Swarm.CREF.gamma'_view?_dh_shape_inv i S g u sh_pk sh_sk

theorem shape_dhPack_c (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (p s : DY.Bytes) :
    (gamma' i S g (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape =
      ({ pk := (gamma' i S g p).shape, sk := (gamma' i S g s).shape } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  unfold gamma'; rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; rfl

/-- If `u` has the shape of the `Dh` pack `{p₁, s₁}`, then `u` is a `Dh` pack with matching child
shapes. -/
theorem dhPack_shape_eq_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {u p₁ s₁ : DY.Bytes}
    (hsh : (gamma' i S g u).shape =
      (gamma' i S g (({ pk := p₁, sk := s₁ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape) :
    ∃ pk₀ sk₀ : DY.Bytes, u = (({ pk := pk₀, sk := sk₀ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) ∧
      (gamma' i S g pk₀).shape = (gamma' i S g p₁).shape ∧
      (gamma' i S g sk₀).shape = (gamma' i S g s₁).shape :=
  view?_dhPack_shape_eq_some_inv_c i S g u _ _ (by
    rw [hsh, shape_dhPack_c]; exact DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF) _)

/-! ## KEM ciphertext and shared-secret provenance (`CtClosed`) -/

section Stage1CtClosed

open DY DY.Comparse
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg computeMac)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys genPQPrekey)
open Symbolic.Proofs.DyWP.CompStepWP
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace (Preserves)
open Symbolic.Swarm.COMPOSED.CompInv hiding Preserves
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

private abbrev KemEncapProv (T : ExecTrace) (pk e : DY.Bytes) : Prop :=
  e.AttackerKnows T ∨ ∃ t a b ikA ikB spk pqpk opk ek ct keys,
    T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
    pk = pqpk ∧ e = randTerm (t + 1) 32

private theorem kemEncapProv_mono {T T' : ExecTrace} (hle : T ≤ T') {pk e : DY.Bytes}
    (h : KemEncapProv T pk e) : KemEncapProv T' pk e :=
  h.elim (fun ha => .inl (DY.Bytes.AttackerKnows_le _ _ _ hle ha))
    fun ⟨t, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, hev, hpk, he⟩ =>
      .inr ⟨t, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, evAt_mono hle hev, hpk, he⟩

private abbrev ctClosedSpec : SafeSpec where
  PEncap T x := KemEncapProv T x.pk x.entropy
  PKemSS T x := KemEncapProv T x.pk x.entropy
  PRejKey T sk ct := sk.AttackerKnows T ∧ ct.AttackerKnows T
  encap_mono hle h := kemEncapProv_mono hle h
  kemSS_mono hle h := kemEncapProv_mono hle h
  rejKey_mono hle h :=
    ⟨DY.Bytes.AttackerKnows_le _ _ _ hle h.1, DY.Bytes.AttackerKnows_le _ _ _ hle h.2⟩
  encap_ak _ he := .inl he
  kemSS_ak _ he := .inl he
  kemDecap_ok h := h
  rejKey_ak hsk hct := ⟨hsk, hct⟩

private theorem ctClosedReachSpec : SafeReachSpec ctClosedSpec :=
  SafeReachSpec.ofTrueKdf (hkdf_all := fun _ _ _ => trivial)
    (hencrypt_mac := fun _ _ _ _ _ _ _ _ hmac _ => by rw [hmac, computeMac]; exact .trunc8 trivial)
    (halice_ct := fun {tr _ a b ikA ikB spk pqpk opk ek ct keys} had6 hct => by
      rw [hct]
      exact .encap { pk := pqpk, entropy := randTerm (tr.length + 1) 32 }
        (.inr ⟨tr.length, a, b, ikA, ikB, spk, pqpk, opk, ek, ct, keys, had6, rfl, rfl⟩))

private structure BobDoneAkInv (tr : ExecTrace) : Prop where
  pqSkPkAk : ∀ b sk idx, CompTrace.PQXDHStoredAt tr b { kind := .pqPrekey, sk := sk } idx →
    (DY.PQKem.kemPk sk).AttackerKnows tr
  bobDoneAk : ∀ b a ikB ikA spk pqpk opk ek ct keys i,
    tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
      ct.AttackerKnows tr ∧ pqpk.AttackerKnows tr

private theorem BobDoneAkInv.lift {tr tr' : ExecTrace} (hc : BobDoneAkInv tr) (hle : tr ≤ tr')
    (hpq : ∀ b sk idx, CompTrace.PQXDHStoredAt tr' b { kind := .pqPrekey, sk := sk } idx →
      CompTrace.PQXDHStoredAt tr b { kind := .pqPrekey, sk := sk } idx ∨
        (DY.PQKem.kemPk sk).AttackerKnows tr')
    (hbob : ∀ b a ikB ikA spk pqpk opk ek ct keys i,
      tr'.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i →
      tr.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) i ∨
        (ct.AttackerKnows tr' ∧ pqpk.AttackerKnows tr')) : BobDoneAkInv tr' :=
  ⟨fun b sk idx hst => (hpq b sk idx hst).elim
      (fun h => DY.Bytes.AttackerKnows_le _ _ _ hle (hc.pqSkPkAk b sk idx h)) id,
   fun b a ikB ikA spk pqpk opk ek ct keys i hev => (hbob b a ikB ikA spk pqpk opk ek ct keys i hev).elim
      (fun h => let ⟨h1, h2⟩ := hc.bobDoneAk b a ikB ikA spk pqpk opk ek ct keys i h
        ⟨DY.Bytes.AttackerKnows_le _ _ _ hle h1, DY.Bytes.AttackerKnows_le _ _ _ hle h2⟩) id⟩

private theorem BobDoneAkInv.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    (hc : BobDoneAkInv tr) (e : E)
    (hpq : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.PQXDHStEntry) = none := by rfl)
    (hev : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) = none := by rfl) :
    BobDoneAkInv (tr.append e) :=
  hc.lift (Trace.append_le tr e)
    (fun _ _ _ h => .inl (CompTrace.pqxdhStoredAt_append_other hpq h))
    (fun _ _ _ _ _ _ _ _ _ _ _ h => .inl (eventLoggedAt_append_other h hev))

private theorem BobDoneAkInv.append_st_nonPq {tr : ExecTrace} (hc : BobDoneAkInv tr)
    (me : Participant) (st : PQXDHState) (hnp : st.kind ≠ .pqPrekey) :
    BobDoneAkInv (tr.append (StE me st)) :=
  hc.lift (Trace.append_le tr _)
    (fun _ _ _ h => (CompTrace.pqxdhStoredAt_append_same h).elim
      (fun h' => .inl h'.2) fun ⟨_, _, hEq⟩ => absurd (hEq ▸ rfl) hnp)
    (fun _ _ _ _ _ _ _ _ _ _ _ h => .inl (eventLoggedAt_append_other h rfl))

private theorem BobDoneAkInv.append_ev_nonBob {tr : ExecTrace} (hc : BobDoneAkInv tr)
    (ev : PQXDHEvent)
    (hnb : ∀ b a ikB ikA spk pqpk opk ek ct keys, ev ≠ .BobDone b a ikB ikA spk pqpk opk ek ct keys) :
    BobDoneAkInv (tr.append (EvE ev)) :=
  hc.lift (Trace.append_le tr _)
    (fun _ _ _ h => .inl (CompTrace.pqxdhStoredAt_append_other rfl h))
    (fun b a ikB ikA spk pqpk opk ek ct keys _ h => (eventLoggedAt_append_ev_iff.mp h).elim
      (fun h' => .inl h'.2) fun ⟨_, hEq⟩ => absurd hEq (hnb b a ikB ikA spk pqpk opk ek ct keys))

private theorem bobDoneAkInv_of_reachable {tr : ExecTrace} (hr : ReachableTrace tr) :
    BobDoneAkInv tr :=
  let hND : NonDonePQPres BobDoneAkInv :=
    { net := fun m h => h.append_other (NetE m)
      rnd := fun n h => h.append_other (RndE n)
      pqEv := fun ev hne h => h.append_ev_nonBob ev fun _ _ _ _ _ _ _ _ _ _ heq => by
        subst heq; exact hne }
  hND.reachable_induction_trInert
    ⟨fun _ _ _ h => by
        unfold CompTrace.PQXDHStoredAt at h; rw [Trace.at?_eq_some] at h
        exact (DY.Trace.nil_length_not_lt _ h.1).elim,
     fun _ _ _ _ _ _ _ _ _ _ _ h => by
        rw [DY.Trace.EventLoggedAt_eq_1, Trace.at?_eq_some] at h
        exact (DY.Trace.nil_length_not_lt _ h.1).elim⟩
    (fun e h => h.append_other (TREvE e))
    (fun p s h => h.append_other (TRStE p s))
    (hND.registerIdentity fun p _ h => h.append_st_nonPq p _ (fun h => by cases h))
    (hND.genSignedPrekey fun b _ h => h.append_st_nonPq b _ (fun h => by cases h))
    (fun b idIdx tr h => step_genPQPrekey b idIdx h fun _ _ => by
      let sk := Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd tr.length 64
      let pk := DY.PQKem.kemPk sk
      let tr3 := ((tr.append (RndE 64)).append (RndE 64)).append (EvE (.PQPrekeyPublished b pk))
      let tr4 := tr3.append (StE b { kind := .pqPrekey, sk := sk }); let tr5 := tr4.append (NetE pk)
      have hc3 : BobDoneAkInv tr3 :=
        ((h.append_other _).append_other _).append_ev_nonBob _ (by intros; rintro ⟨⟩)
      have hle35 := Trace.le_trans tr3 tr4 tr5 (Trace.append_le tr3 _) (Trace.append_le tr4 _)
      have hpk5 : pk.AttackerKnows tr5 :=
        DY.Bytes.AttackerKnows.prove_from_base pk tr5
          ((CompTrace.baseAttackerKnows_append_net tr4 pk pk).mpr (.inl rfl))
      have hc5 : BobDoneAkInv tr5 := hc3.lift hle35
        (fun _ _ _ hst => (CompTrace.pqxdhStoredAt_append_same
          (CompTrace.pqxdhStoredAt_append_other rfl hst)).elim (fun h' => .inl h'.2)
          fun ⟨_, _, hEq⟩ => by injection hEq with _ hsk; subst hsk; exact .inr hpk5)
        (fun _ _ _ _ _ _ _ _ _ _ _ hev =>
          .inl (eventLoggedAt_append_other (eventLoggedAt_append_other hev rfl) rfl))
      exact hc5.append_other (NetE _))
    (hND.genOneTimePrekey fun b _ h => h.append_st_nonPq b _ (fun h => by cases h))
    (preserves_aliceStart (fun _ m h => h.append_other (NetE m))
      (fun _ n h => h.append_other (RndE n))
      (fun _ _ _ _ _ _ _ _ _ _ _ h => h.append_ev_nonBob _ (by intros; rintro ⟨⟩))
      (fun _ e h => h.append_other (TREvE e))
      (fun _ e h => h.append_other (CEvE e))
      (fun _ p s h => h.append_other (TRStE p s)))
    (fun b a kh regA mh pqIdx spqrMsgIdx tr h => step_bobStart b a kh regA mh pqIdx spqrMsgIdx h
      (h.append_other _) (fun _ _ _ _ _ => (h.append_other _).append_other _)
      (fun _ _ _ _ _ _ _ => ((h.append_other _).append_other _).append_ev_nonBob _ (by intros; rintro ⟨⟩))
      fun _ _ sQ _ _ _ _ ct _ _ _ _ _ _ _ _ _ _ _ _ _ hpq _ _ _ hctNet _ _ _ _ _ _ hcons _ _ _ _ hle34 h4 _ => by
        have hctAk0 := DY.Bytes.AttackerKnows.prove_from_base ct tr hctNet.baseAttackerKnows
        have hpqAk0 := h.pqSkPkAk b sQ kh.pqspk hpq
        have hle04 := Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le _ _) (Trace.append_le _ _)) hle34
        refine step_decryptTail (P := BobDoneAkInv) b _ _ _ _ _ _ _ _ _ hcons
          ((((h4.lift (Trace.append_le _ _)
            (fun _ _ _ hst => .inl (CompTrace.pqxdhStoredAt_append_other rfl hst))
            (fun _ _ _ _ _ _ _ _ _ _ _ hev => (eventLoggedAt_append_ev_iff.mp hev).elim
              (fun h' => .inl h'.2) fun ⟨_, hEq⟩ => by
                injection hEq with _ _ _ _ _ hpqEq _ _ hctEq _; subst hpqEq hctEq
                exact .inr ⟨DY.Bytes.AttackerKnows_le _ _ _
                  (Trace.le_trans _ _ _ hle04 (Trace.append_le _ _)) hctAk0,
                  DY.Bytes.AttackerKnows_le _ _ _
                  (Trace.le_trans _ _ _ hle04 (Trace.append_le _ _)) hpqAk0⟩)).append_other _).append_other _).append_other _)
          (fun _ _ _ _ _ _ hPt => hPt.append_other _)
          (fun _ _ _ hPs => ((hPs.append_other _).append_other _).append_other _))
    hr

/-- Every `BobDone` event on a reachable trace `T` carries an attacker-known `ct` and `pqpk`. -/
theorem bobDone_ct_pqpk_attackerKnows_of_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b a : Participant} {ikB ikA spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : HandshakeKeys} {idx : Nat}
    (hev : T.EventLoggedAt (PQXDHEvent.BobDone b a ikB ikA spk pqpk opk ek ct keys) idx) :
    ct.AttackerKnows T ∧ pqpk.AttackerKnows T :=
  (bobDoneAkInv_of_reachable hT).bobDoneAk b a ikB ikA spk pqpk opk ek ct keys idx hev

theorem kemEncap_fst_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T)
    {pk e : DY.Bytes} (hk : (DY.PQKem.kemEncap pk e).1.AttackerKnows T) :
    e.AttackerKnows T ∨ ∃ t a b ikA ikB spk pqpk opk ek ct keys,
      T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
      pk = pqpk ∧ e = randTerm (t + 1) 32 :=
  (safeTerm_encap_iff (S := ctClosedSpec) { pk := pk, entropy := e }).mp
    (safeTerm_of_attackerKnows_reachable ctClosedReachSpec hT hk)

theorem kemEncap_snd_attackerKnows_inv {T : ExecTrace} (hT : ReachableTrace T)
    {pk e : DY.Bytes} (hk : (DY.PQKem.kemEncap pk e).2.AttackerKnows T) :
    e.AttackerKnows T ∨ ∃ t a b ikA ikB spk pqpk opk ek ct keys,
      T.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (t + 5) ∧
      pk = pqpk ∧ e = randTerm (t + 1) 32 :=
  (safeTerm_kemSS_iff (S := ctClosedSpec) { pk := pk, entropy := e }).mp
    (safeTerm_of_attackerKnows_reachable ctClosedReachSpec hT hk)

theorem kemRejKey_attackerKnows_iff_of_reachable {T : ExecTrace} (hreach : ReachableTrace T)
    (sk ct : DY.Bytes) :
    (DY.PQKem.kemRejKey sk ct).AttackerKnows T ↔ sk.AttackerKnows T ∧ ct.AttackerKnows T :=
  ⟨fun hk => (safeTerm_rejKey_iff (S := ctClosedSpec) sk ct).mp
      (safeTerm_of_attackerKnows_reachable ctClosedReachSpec hreach hk),
   fun ⟨hsk, hct⟩ => DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ T
      ⟨sk, ct, rfl, hsk, hct⟩⟩

end Stage1CtClosed

end Symbolic.Swarm.CREF.TR.G1.Spine
