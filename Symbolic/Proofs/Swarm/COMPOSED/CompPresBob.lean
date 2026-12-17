/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
public import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv -- proof-setup: allow-public-import
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.ComposedWP
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.ProtocolEvent
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Compromised Identity-Key Network Invariant, Composed MAC Origin, and `bobStart` Preservation

Establishes `CikNetOK` / `CikOK` on reachable composed traces, proves `comp_mac_origin` (Bob's
key confirmation yields `AliceMatch` or an authentication excuse), and deduces `preserves_bobStart`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompInv

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.PQKem DY.Signature DY.X25519
open DY.Libsignal.TripleRatchet
open DY.Libsignal.PQXDH hiding x25519LowOrder
open DY.Libsignal.Composed
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv.CompPubInv
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.DyWP

/-! ## Compromised Identity-Key Network Invariant (`CikNetOK` / `CikOK`) -/

/-- Every `CompromisedIK p ik` event on `tr` has `ik = dhPk s` for some `Pub tr s`. -/
def CikOK (tr : ExecTrace) : Prop :=
  ∀ p ik r, tr.EventLoggedAt (PQXDHEvent.CompromisedIK p ik) r →
    ∃ s, Pub tr s ∧ ik = dhPk s

/-- Every `CompromisedIK p ik` event on `tr` has `ik = dhPk s` for some `s` on the network. -/
private def CikNetOK (tr : ExecTrace) : Prop :=
  ∀ p ik r, tr.EventLoggedAt (PQXDHEvent.CompromisedIK p ik) r →
    ∃ s idx, NetAt tr s idx ∧ ik = dhPk s

private theorem cikNetOK_append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    (hcik : CikNetOK tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option EvEntry) = none := by rfl) :
    CikNetOK (tr.append e) := fun p ik r hev =>
  let ⟨s, idx, hs, hik⟩ := hcik p ik r (CompTrace.eventLoggedAt_append_other hnone hev)
  ⟨s, idx, hs.mono (Trace.append_le tr e), hik⟩

private theorem cikNetOK_append_ev_nonCik {tr : ExecTrace} (hcik : CikNetOK tr) {ev : PQXDHEvent}
    (hno : ∀ p ik, ev ≠ .CompromisedIK p ik := by intro _ _ h; cases h) :
    CikNetOK (tr.append (EvE ev)) := fun p ik r hev =>
  (CompTrace.eventLoggedAt_append_same hev).elim
    (fun ⟨_, h0⟩ => let ⟨s, idx, hs, hik⟩ := hcik p ik r h0; ⟨s, idx, hs.mono (by dy_le), hik⟩)
    (fun ⟨_, hEq⟩ => (hno p ik hEq).elim)

theorem cikOK_of_reachable {tr : ExecTrace}
    (hreach : tr.Reachable DY.Libsignal.Composed.reachability)
    (hinv : SpqrInv tr) : CikOK tr := by
  have hnet : ∀ t m, CikNetOK t → CikNetOK (t.append (NetE m)) :=
    fun _ _ h => cikNetOK_append_other h _
  have hrnd : ∀ t n, CikNetOK t → CikNetOK (t.append (RndE n)) :=
    fun _ _ h => cikNetOK_append_other h _
  have htrEv : ∀ t ev, CikNetOK t → CikNetOK (t.append (TREvE ev)) :=
    fun _ _ h => cikNetOK_append_other h _
  have hcEv : ∀ t ev, CikNetOK t → CikNetOK (t.append (CEvE ev)) :=
    fun _ _ h => cikNetOK_append_other h _
  have htrSt : ∀ t p st, CikNetOK t → CikNetOK (t.append (TRStE p st)) :=
    fun _ _ _ h => cikNetOK_append_other h _
  have hnetOK : CikNetOK tr := CompTrace.composed_reachable_induction
    (fun _ _ _ h => (eventLoggedAt_nil h).elim)
    (fun msg tr _ h => hnet tr msg h)
    (CompStepWP.preserves_registerIdentity hnet hrnd
      (fun _ _ _ _ h => cikNetOK_append_ev_nonCik h)
      (fun _ _ _ h => cikNetOK_append_other h _))
    (fun p skIdx tr hcik => by
      unfold registerCorruptIdentity
      refine CompTrace.CompRun.bind_guardOnTrace_at _ tr hcik fun _ =>
        CompTrace.bind_receiveMessage_at skIdx tr hcik fun sk hs _ => ?_
      rw [CompTrace.CompRun.run_logEvent_bind_snd,
        DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1,
        Traceful.run_bind, Traceful.run_mk]
      dsimp only
      rw [Traceful.run_pure]
      intro p' ik' r hev
      rcases CompTrace.eventLoggedAt_append_same hev with ⟨_, h1⟩ | ⟨_, hEq⟩
      · rcases CompTrace.eventLoggedAt_append_same h1 with ⟨_, h0⟩ | ⟨_, hEq⟩
        · obtain ⟨s, idx, h, hik⟩ := hcik p' ik' r h0
          exact ⟨s, idx, h.mono (by dy_le), hik⟩
        · cases hEq
      · cases hEq; exact ⟨sk, skIdx, hs.mono (by dy_le), rfl⟩)
    (CompStepWP.preserves_genSignedPrekey hnet hrnd
      (fun _ _ _ h => cikNetOK_append_ev_nonCik h)
      (fun _ _ _ h => cikNetOK_append_other h _))
    (CompStepWP.preserves_genPQPrekey hnet hrnd
      (fun _ _ _ h => cikNetOK_append_ev_nonCik h)
      (fun _ _ _ h => cikNetOK_append_other h _))
    (CompStepWP.preserves_genOneTimePrekey hnet hrnd
      (fun _ _ _ h => cikNetOK_append_ev_nonCik h)
      (fun _ _ _ h => cikNetOK_append_other h _))
    (CompStepWP.preserves_aliceStart hnet hrnd
      (fun _ _ _ _ _ _ _ _ _ _ _ h => cikNetOK_append_ev_nonCik h)
      htrEv hcEv htrSt)
    (CompStepWP.preserves_bobStart hnet hrnd
      (fun _ _ _ h => cikNetOK_append_ev_nonCik h)
      (fun _ _ _ _ _ _ _ _ _ _ _ h => cikNetOK_append_ev_nonCik h)
      htrEv hcEv htrSt)
    (CompStepWP.preserves_messageEncrypt hnet hrnd htrEv htrSt)
    (CompStepWP.preserves_messageEncryptAbort hrnd)
    (CompStepWP.preserves_messageDecrypt hnet hrnd htrEv htrSt)
    (CompStepWP.preserves_messageDecryptSkipped hnet htrEv htrSt)
    (CompStepWP.preserves_exposeKey hnet htrEv)
    (CompStepWP.preserves_exposeSpqr hnet htrEv)
    (CompStepWP.preserves_exposeSkipped hnet htrEv)
    (fun p stateIdx tr hcik =>
      step_compromiseIK p stateIdx hcik fun sk _ p' ik' r hev => by
        rcases CompTrace.eventLoggedAt_append_same
            (CompTrace.eventLoggedAt_append_other rfl hev) with ⟨_, h0⟩ | ⟨_, hEq⟩
        · obtain ⟨s, idx, h, hik⟩ := hcik p' ik' r h0
          exact ⟨s, idx, h.mono (by dy_le), hik⟩
        · cases hEq; exact ⟨sk, _, Trace.at?_append _ (NetE sk), rfl⟩)
    (CompStepWP.preserves_compromiseSPK hnet
      (fun _ _ _ h => cikNetOK_append_ev_nonCik h))
    (CompStepWP.preserves_compromisePQSPK hnet
      (fun _ _ _ h => cikNetOK_append_ev_nonCik h))
    (CompStepWP.preserves_compromiseOPK hnet
      (fun _ _ _ h => cikNetOK_append_ev_nonCik h))
    (CompStepWP.preserves_breakDH (fun _ h => cikNetOK_append_ev_nonCik h))
    (CompStepWP.preserves_breakKEM (fun _ h => cikNetOK_append_ev_nonCik h))
    (CompStepWP.preserves_invertDH hnet)
    (CompStepWP.preserves_invertKEM hnet) hreach
  exact fun p ik r hev =>
    let ⟨s, _, hs, hik⟩ := hnetOK p ik r hev
    ⟨s, hinv.netPub s (CompTrace.NetMsgAt.baseAttackerKnows hs), hik⟩

namespace CompPresBob

/-! ## Trace Entry Append Re-exports -/

abbrev at?_append_of_lt := @CompTrace.at?_append_of_lt
abbrev at?_append_here := @CompTrace.at?_append_here
abbrev trStoredAt_append_other := @CompTrace.trStateStoredAt_append_other
abbrev trStoredAt_append_same := @CompTrace.trStateStoredAt_append_same

private theorem loggedBefore_of_eventLogged {tr : ExecTrace} {ev : PQXDHEvent}
    (h : tr.EventLogged ev) : LoggedBefore ev tr.length tr :=
  let ⟨j, hj⟩ := h; ⟨j, hj, Trace.EventLoggedAt_implies_i_le_length ev j tr hj⟩

private theorem loggedBefore_mono_idx {tr : ExecTrace} {ev : PQXDHEvent} {i i' : Nat}
    (h : LoggedBefore ev i tr) (hle : i ≤ i') : LoggedBefore ev i' tr :=
  let ⟨j, hj, hlt⟩ := h; ⟨j, hj, by omega⟩

private theorem bobDoneFacts_mono_idx {tr : ExecTrace} {b a : Participant}
    {ikB ikA spk pqpk : Bytes} {opk : Option Bytes} {ek ct : Bytes}
    {keys : HandshakeKeys} {i i' : Nat}
    (h : BobDoneFacts tr b a ikB ikA spk pqpk opk ek ct keys i) (hle : i ≤ i') :
    BobDoneFacts tr b a ikB ikA spk pqpk opk ek ct keys i' :=
  let ⟨sB, sS, sQ, o, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨r, vkA, hon, hr, hir⟩, hm⟩ := h
  ⟨sB, sS, sQ, o, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    ⟨r, vkA, hon, by omega, hir⟩,
    hm.imp (fun ⟨j, a', b', spk', opk', hj, hev⟩ =>
        ⟨j, a', b', spk', opk', by omega, hev⟩)
      (Or.imp (fun h => loggedBefore_mono_idx h hle)
        (Or.imp (fun h => loggedBefore_mono_idx h hle)
          (fun h => loggedBefore_mono_idx h hle)))⟩

private theorem spqrInv_append_bobDone {tr : ExecTrace} (hinv : SpqrInv tr)
    {b a : Participant} {ikB ikA spk pqpk : Bytes} {opk : Option Bytes}
    {ek ct : Bytes} {keys : HandshakeKeys}
    (hFacts : BobDoneFacts tr b a ikB ikA spk pqpk opk ek ct keys tr.length)
    (hopkUsed : ∀ o, opk = some o → LoggedBefore (.OPKUsed b o) tr.length tr) :
    SpqrInv (tr.append (EvE (.BobDone b a ikB ikA spk pqpk opk ek ct keys))) :=
  hinv.append_ev (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ hEq => by cases hEq; exact hFacts.mono (by dy_le))
    (hinv.opkOrder.append_ev
      (fun _ _ _ _ _ _ o' _ _ _ hEq => by cases hEq; exact hopkUsed o' rfl)
      (fun _ _ h => by cases h))

/-! ## `Pub` Inversion Along the Confirmation Key Schedule -/

open Symbolic.Swarm.COMPOSED.CompTermAlgebra (concat_inj hmac_inj hkdfBlock2_inj
  hkdfBlock1_ne_hkdfBlock2 hkdfBlock2_ne_hkdfBlock3 pqxdhKdf_rk_inj
  pqxdhLabel_ne_whisperMessageKeys lit_whisperRatchet_ne_whisperMessageKeys
  createChain_snd_inj pqxdhKdf_rk_ne_createChain_fst
  pqxdhKdf_ck_ne_createChain_snd kdfCk_snd_inj kdfCk_fst_ne_snd
  hkdfBlock1_ne_kdfCk_fst hkdfBlock1_ne_kdfCk_snd hkdfBlock2_ne_kdfCk_fst
  hkdfBlock2_ne_kdfCk_snd hkdfBlock3_ne_kdfCk_fst hkdfBlock3_ne_kdfCk_snd
  chainKeyAt_createChain_snd_inj chainKeyAt_createChain_snd_ne_chainKeyAt_pqxdhKdf_ck
  trMsgKeys_macKey_inj kemPk_inj kemDecap_eq_some_iff pqxdhIkm_inj_kem dhPk_inj
  x25519Key_dhPk x25519Key_of_isCanonicalKey agree_eq_of_sk_ne
  sameDHKey_of_agree_right_eq consumeMessageKey_seed_eq
  bobAgreement_rk_eq_aliceAgreement_rk)

private theorem agree_view_dh_isSome (pk sk : Bytes) :
    ((agree pk sk).view? DiffieHellman.Dh.SubF).isSome = true := by
  dsimp only [agree, DiffieHellman.dh, DiffieHellman.CanDH.dh]
  rcases (X25519.normalizeX25519Key pk).view? DiffieHellman.DhPk.SubF with _ | ⟨⟨_⟩⟩
  · rw [BytesView.view_pack]; rfl
  · dsimp only; split <;> (rw [BytesView.view_pack]; rfl)

private theorem compExposure_kdf_of_exp {tr : ExecTrace} (hinv : SpqrInv tr)
    {keys : HandshakeKeys} {k : Bytes} (hexp : SessionStateExposed tr keys k) :
    ∃ ikm, keys = pqxdhKdf ikm :=
  let ⟨_, _, _, hk, _⟩ := hexp; handshakeKeysAt_eq_pqxdhKdf hinv hk

private theorem compExposure_hmac_msg_shape {tr : ExecTrace} (hinv : SpqrInv tr)
    {b : Bytes} (h : CompExposure tr b) :
    ∃ s m, b = hmac s m ∧
      ((∃ l r, m = Concat.concat l r) ∨ (∃ bs, m = Literal.literalToBytes bs)) := by
  cases h with
  | pqr hexp | ck0 hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    exact ⟨_, _, rfl, .inl ⟨_, _, rfl⟩⟩
  | ckStep _ _ =>
    rw [chainKeyAt_succ_eq_kdfCk_fst]; exact ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩
  | rkRatchet _ _ _ => exact ⟨_, _, rfl, .inl ⟨_, _, rfl⟩⟩
  | @chainRatchet _ _ n _ _ _ _ _ _ =>
    cases n with
    | zero => exact ⟨_, _, rfl, .inl ⟨_, _, rfl⟩⟩
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst]; exact ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩
  | seedCk _ _ | seedRatchet _ _ _ => exact ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩

private theorem not_compExposure_hmac_agree {tr : ExecTrace} (hinv : SpqrInv tr)
    {rk pk sk : Bytes} (h : CompExposure tr (hmac rk (agree pk sk))) : False := by
  obtain ⟨_, _, hkm, ⟨l, r, rfl⟩ | ⟨bs, rfl⟩⟩ := compExposure_hmac_msg_shape hinv h
  · have hv := congrArg (fun b : Bytes => (b.view? DiffieHellman.Dh.SubF).isSome)
      (hmac_inj hkm).2
    have hnone : (Concat.concat l r).view? DiffieHellman.Dh.SubF = none :=
      DY.BytesView.view?_pack_eq_none DiffieHellman.Dh.SubF
        ({ lhs := l, rhs := r } : Concat.Concat.SubF Bytes)
    rw [agree_view_dh_isSome, hnone] at hv; cases hv
  · have hv := congrArg (fun b : Bytes => (b.view? DiffieHellman.Dh.SubF).isSome)
      (hmac_inj hkm).2
    have hnone : (Literal.literalToBytes bs : Bytes).view? DiffieHellman.Dh.SubF = none :=
      DY.BytesView.view?_pack_eq_none DiffieHellman.Dh.SubF
        (⟨bs⟩ : DY.Literal.Literal.SubF Bytes)
    rw [agree_view_dh_isSome, hnone] at hv; cases hv

private theorem not_compExposure_hmac_seed {tr : ExecTrace} (hinv : SpqrInv tr)
    {pqSalt ck : Bytes} (h : CompExposure tr (hmac pqSalt (kdfCk ck).2)) : False := by
  obtain ⟨_, _, hkm, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ := compExposure_hmac_msg_shape hinv h <;>
    exact DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj hkm).2

private theorem not_compExposure_hmac_trMac {tr : ExecTrace} (hinv : SpqrInv tr)
    {pqSalt seed ikA ikB wire : Bytes}
    (h : CompExposure tr (hmac (trMsgKeys pqSalt seed).macKey
      (Concat.concat (serializedIk ikA) (Concat.concat (serializedIk ikB) wire)))) :
    False := by
  generalize hkm : hmac (trMsgKeys pqSalt seed).macKey
      (Concat.concat (serializedIk ikA) (Concat.concat (serializedIk ikB) wire)) =
    km at h
  cases h with
  | pqr hexp | ck0 hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    exact DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj (hmac_inj hkm).1).1
  | ckStep _ _ =>
    rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
    exact DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj hkm).2
  | rkRatchet _ _ _ =>
    exact DY.BytesView.pack_ne_pack_of_proj_none (concat_inj (hmac_inj hkm).2).1
  | @chainRatchet _ _ n _ _ _ _ _ _ =>
    cases n with
    | zero =>
      exact DY.BytesView.pack_ne_pack_of_proj_none (concat_inj (hmac_inj hkm).2).1
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
      exact DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj hkm).2
  | seedCk _ _ | seedRatchet _ _ _ =>
    exact DY.BytesView.pack_ne_pack_of_proj_none (hmac_inj hkm).2

private theorem not_compExposure_trMacKey {tr : ExecTrace} (hinv : SpqrInv tr)
    {pqSalt seed : Bytes} (h : CompExposure tr (trMsgKeys pqSalt seed).macKey) :
    False := by
  generalize hkm : (trMsgKeys pqSalt seed).macKey = km at h
  cases h with
  | pqr hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    exact hkdfBlock2_ne_hkdfBlock3 _ _ _ _ hkm
  | ck0 hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    exact pqxdhLabel_ne_whisperMessageKeys (hkdfBlock2_inj hkm).2.symm
  | ckStep _ _ =>
    rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
    exact hkdfBlock2_ne_kdfCk_fst _ _ _ hkm
  | rkRatchet _ _ _ => exact hkdfBlock1_ne_hkdfBlock2 _ _ _ _ hkm.symm
  | @chainRatchet _ _ n _ _ _ _ _ _ =>
    cases n with
    | zero => exact lit_whisperRatchet_ne_whisperMessageKeys (hkdfBlock2_inj hkm).2.symm
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
      exact hkdfBlock2_ne_kdfCk_fst _ _ _ hkm
  | seedCk _ _ | seedRatchet _ _ _ => exact hkdfBlock2_ne_kdfCk_snd _ _ _ hkm

private def RatchetChainExposed (tr : ExecTrace) (rk rt sS : Bytes) : Prop :=
  ∃ j keys₀ rkChain pk sk, j < tr.length ∧ HandshakeKeysAt tr j keys₀ ∧
    (rkChain = keys₀.rk ∨ ∃ r₀ p₀ s₀, rkChain = (createChain r₀ p₀ s₀).1) ∧
    rk = rkChain ∧ agree rt sS = agree pk sk

private theorem compExposure_kdfCk_snd_inv {tr : ExecTrace} (hinv : SpqrInv tr)
    {rk rt sS : Bytes} {n : Nat}
    (h : CompExposure tr (kdfCk (chainKeyAt (createChain rk rt sS).2 n)).2) :
    RatchetChainExposed tr rk rt sS := by
  generalize hkm : (kdfCk (chainKeyAt (createChain rk rt sS).2 n)).2 = km at h
  cases h with
  | pqr hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    exact (hkdfBlock3_ne_kdfCk_snd _ _ _ hkm.symm).elim
  | ck0 hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    exact (hkdfBlock2_ne_kdfCk_snd _ _ _ hkm.symm).elim
  | ckStep _ _ =>
    rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
    exact (kdfCk_fst_ne_snd _ _ hkm.symm).elim
  | rkRatchet _ _ _ => exact (hkdfBlock1_ne_kdfCk_snd _ _ _ hkm.symm).elim
  | @chainRatchet _ _ m _ _ _ _ _ _ =>
    cases m with
    | zero => exact (hkdfBlock2_ne_kdfCk_snd _ _ _ hkm.symm).elim
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
      exact (kdfCk_fst_ne_snd _ _ hkm.symm).elim
  | seedCk _ hk =>
    obtain ⟨_, rfl⟩ := handshakeKeysAt_eq_pqxdhKdf hinv hk
    exact (chainKeyAt_createChain_snd_ne_chainKeyAt_pqxdhKdf_ck
      rk rt sS _ _ _ (kdfCk_snd_inj hkm)).elim
  | @seedRatchet keys₀ j _ rkChain pk sk hj hk hrk =>
    obtain ⟨hrk_eq, hagr⟩ :=
      createChain_snd_inj (chainKeyAt_createChain_snd_inj (kdfCk_snd_inj hkm)).1
    exact ⟨j, keys₀, rkChain, pk, sk, hj, hk, hrk, hrk_eq, hagr⟩

private theorem compExposure_chainKeyAt_createChain_inv {tr : ExecTrace}
    (hinv : SpqrInv tr) {rk rt sS : Bytes} {n : Nat}
    (h : CompExposure tr (chainKeyAt (createChain rk rt sS).2 n)) :
    RatchetChainExposed tr rk rt sS := by
  generalize hkm : chainKeyAt (createChain rk rt sS).2 n = km at h
  cases h with
  | pqr hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    cases n with
    | zero => exact (hkdfBlock2_ne_hkdfBlock3 _ _ _ _ hkm).elim
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
      exact (hkdfBlock3_ne_kdfCk_fst _ _ _ hkm.symm).elim
  | ck0 hexp =>
    obtain ⟨_, rfl⟩ := compExposure_kdf_of_exp hinv hexp
    cases n with
    | zero => exact (pqxdhKdf_ck_ne_createChain_snd _ rk rt sS hkm.symm).elim
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
      exact (hkdfBlock2_ne_kdfCk_fst _ _ _ hkm.symm).elim
  | ckStep _ hk =>
    obtain ⟨_, rfl⟩ := handshakeKeysAt_eq_pqxdhKdf hinv hk
    exact (chainKeyAt_createChain_snd_ne_chainKeyAt_pqxdhKdf_ck
      rk rt sS _ n _ hkm).elim
  | rkRatchet _ _ _ =>
    cases n with
    | zero => exact (hkdfBlock1_ne_hkdfBlock2 _ _ _ _ hkm.symm).elim
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
      exact (hkdfBlock1_ne_kdfCk_fst _ _ _ hkm.symm).elim
  | @chainRatchet keys₀ j _ rkChain pk sk hj hk hrk =>
    obtain ⟨hrk_eq, hagr⟩ := createChain_snd_inj (chainKeyAt_createChain_snd_inj hkm).1
    exact ⟨j, keys₀, rkChain, pk, sk, hj, hk, hrk, hrk_eq, hagr⟩
  | seedCk _ _ | seedRatchet _ _ _ =>
    cases n with
    | zero => exact (hkdfBlock2_ne_kdfCk_snd _ _ _ hkm).elim
    | succ _ =>
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hkm
      exact (kdfCk_fst_ne_snd _ _ hkm).elim

private theorem pub_chainKeyAt_createChain_inv {tr : ExecTrace} (hinv : SpqrInv tr)
    {rk rt sS : Bytes} :
    ∀ {n : Nat}, Pub tr (chainKeyAt (createChain rk rt sS).2 n) →
      Pub tr rk ∨ RatchetChainExposed tr rk rt sS
  | 0, h => (Pub.inv_kdf h).elim
      (fun e => .inr (compExposure_chainKeyAt_createChain_inv hinv (n := 0) e))
      fun ⟨hp, _⟩ => (Pub.inv_kdf hp).elim
        (fun e => (not_compExposure_hmac_agree hinv e).elim) (.inl ·.1)
  | n + 1, h => by
    rw [chainKeyAt_succ_eq_kdfCk_fst] at h
    rcases Pub.inv_kdf h with hexp | ⟨hck, _⟩
    · change CompExposure tr (kdfCk (chainKeyAt (createChain rk rt sS).2 n)).1 at hexp
      rw [← chainKeyAt_succ_eq_kdfCk_fst] at hexp
      exact .inr (compExposure_chainKeyAt_createChain_inv hinv (n := n + 1) hexp)
    · exact pub_chainKeyAt_createChain_inv hinv hck

private theorem pub_hmac_trMac_inv {tr : ExecTrace} (hinv : SpqrInv tr)
    {rk rt sS pqSalt seed ikA ikB wire : Bytes} {n : Nat}
    (hseed : seed = (kdfCk (chainKeyAt (createChain rk rt sS).2 n)).2)
    (hhmac : Pub tr (hmac (trMsgKeys pqSalt seed).macKey
      (Concat.concat (serializedIk ikA) (Concat.concat (serializedIk ikB) wire)))) :
    Pub tr rk ∨ RatchetChainExposed tr rk rt sS :=
  (Pub.inv_kdf hhmac).elim (fun e => (not_compExposure_hmac_trMac hinv e).elim)
    fun ⟨hmk, _⟩ =>
  (Pub.inv_kdf hmk).elim (fun e => (not_compExposure_trMacKey hinv e).elim)
    fun ⟨hprk, _⟩ =>
  (Pub.inv_kdf (hseed ▸ hprk)).elim
    (fun e => (not_compExposure_hmac_seed hinv e).elim) fun ⟨_, hps⟩ =>
  (Pub.inv_kdf hps).elim (fun e => .inr (compExposure_kdfCk_snd_inv hinv e))
    fun ⟨hckn, _⟩ =>
  pub_chainKeyAt_createChain_inv hinv hckn

/-! ## Composed MAC Origin -/

abbrev evAt_unique := @BundleVerifyHelpers.evAt_unique

theorem randAt_unique {tr : ExecTrace} {t n n' : Nat} (h : RandAt tr t n)
    (h' : RandAt tr t n') : n = n' := HsClassHelpers.randAt_unique h h'

abbrev randAt_not_evAt := @BundleVerifyHelpers.randAt_not_evAt

private theorem HandshakeKeysAt.lt_length {tr : ExecTrace} {j : Nat} {keys : HandshakeKeys}
    (h : HandshakeKeysAt tr j keys) : j < tr.length := by
  rcases h with ⟨_, _, _, _, _, _, _, ⟨_, _, hA⟩ | ⟨_, _, hB⟩⟩ <;>
    exact Trace.EventLoggedAt_implies_i_le_length _ j tr ‹_›

private theorem sS_ne_alice_ek {tr : ExecTrace} {b : Participant} {sS : Bytes} {t : Nat}
    (hS : SPKAt tr b sS) (hslot : AliceSlot tr t) : sS ≠ rnd t 32 := fun hEq => by
  obtain ⟨_, rfl, _, hr64, _⟩ := hS; obtain ⟨_, hr32, _⟩ := hslot
  cases (rnd_inj hEq).1; have := randAt_unique hr64 hr32; omega

private theorem sB_ne_alice_ek {tr : ExecTrace} {b : Participant} {sB : Bytes} {t : Nat}
    (hB : IKAt tr b sB) (hslot : AliceSlot tr t) : sB ≠ rnd t 32 := fun hEq => by
  obtain ⟨_, rfl, _, hev⟩ := hB; obtain ⟨_, hr32, _⟩ := hslot
  cases (rnd_inj hEq).1; exact randAt_not_evAt hr32 hev

private theorem sA_ne_spk {tr : ExecTrace} {a b : Participant} {sA sS : Bytes}
    (hA : IKAt tr a sA) (hS : SPKAt tr b sS) : sA ≠ sS := fun hEq => by
  obtain ⟨_, rfl, _, hev⟩ := hA; obtain ⟨_, rfl, _, hr64, _⟩ := hS
  cases (rnd_inj hEq).1; exact randAt_not_evAt hr64 hev

private theorem eq_dhPk_of_sameDHKey_dhPk {sk₁ sk₂ : Bytes}
    (h : SameDHKey (dhPk sk₁) (dhPk sk₂)) : sk₁ = sk₂ := by
  unfold SameDHKey at h; rw [x25519Key_dhPk, x25519Key_dhPk] at h; exact dhPk_inj h

theorem kemDecap_of_bobAgreement {sB sS sQ : Bytes} {o : Option Bytes} {ikA ek ct : Bytes}
    {keys : HandshakeKeys} (hbob : bobAgreement sB sS sQ o ikA ek ct = some keys) :
    ∃ e, e = (DY.Libsignal.PQXDH.errToOption (PQKem.kemDecap sQ ct)).getD (PQKem.kemRejKey sQ ct) ∧
      keys = pqxdhKdf (pqxdhIkm (agree ikA sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e) :=
  ⟨_, rfl, bobAgreement_eq_some_iff.mp hbob⟩

private theorem origin_of_aliceDone_rk_eq {tr : ExecTrace} (hinv : SpqrInv tr) (hcik : CikOK tr)
    {b a : Participant} {sB sS sQ sA : Bytes} {o : Option Bytes} {ek ct e : Bytes} {i j : Nat}
    {a' b' : Participant} {ikA' ikB' spk' pqpk' : Bytes} {opk' : Option Bytes}
    {ek' ct' : Bytes} {keys₀ : HandshakeKeys} (hB : IKAt tr b sB) (hS : SPKAt tr b sS)
    (hek : isCanonicalKey ek = true)
    (hdec : e = (DY.Libsignal.PQXDH.errToOption (PQKem.kemDecap sQ ct)).getD (PQKem.kemRejKey sQ ct))
    (hj : j < i) (hAlice : tr.EventLoggedAt (PQXDHEvent.AliceDone a' b' ikA' ikB' spk' pqpk' opk' ek' ct' keys₀) j)
    (hrk : (pqxdhKdf (pqxdhIkm (agree (dhPk sA) sS) (agree ek sB) (agree ek sS)
      (o.map (agree ek ·)) e)).rk = keys₀.rk) :
    AliceMatch tr (dhPk sA) (dhPk sB) (kemPk sQ) ek ct
      (pqxdhKdf (pqxdhIkm (agree (dhPk sA) sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e)) i ∨
    tr.EventLogged (PQXDHEvent.CompromisedIK a (dhPk sA)) ∨
    tr.EventLogged (PQXDHEvent.CompromisedSPK b (dhPk sS)) ∨
    tr.EventLogged PQXDHEvent.BrokenDH := by
  obtain ⟨t, sA', rfl, hslot, hA', hikA', rfl, hAliceAgree, hbundle⟩ :=
    hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hAlice
  have hbob : bobAgreement sB sS sQ o (dhPk sA) ek ct =
      some (pqxdhKdf (pqxdhIkm (agree (dhPk sA) sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e)) := by
    rw [bobAgreement_eq_some, ← hdec]
  obtain ⟨hdh1, hdh2, hdh3, _, hpq, hct, hkeys⟩ :=
    bobAgreement_rk_eq_aliceAgreement_rk hbob (hrk.trans (congrArg (fun p => p.2.rk) hAliceAgree))
  have hikA_eq : dhPk sA = ikA' := by
    rw [eq_dhPk_of_sameDHKey_dhPk (agree_eq_of_sk_ne (sA_ne_spk hA' hS).symm hdh1).1, hikA']
  have hek_eq : ek = dhPk (rnd t 32) := by
    have h := (agree_eq_of_sk_ne (sS_ne_alice_ek hS hslot) hdh3).1
    unfold SameDHKey at h; rw [x25519Key_of_isCanonicalKey hek, x25519Key_dhPk] at h; exact h
  have hikB_same := (agree_eq_of_sk_ne (sB_ne_alice_ek hB hslot) hdh2).2
  have hfinish : ∀ sB', ikB' = dhPk sB' →
      AliceMatch tr (dhPk sA) (dhPk sB) (kemPk sQ) ek ct
        (pqxdhKdf (pqxdhIkm (agree (dhPk sA) sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e)) i :=
    fun sB' hikB' => by
      rw [hikB'] at hikB_same
      have hikB_eq : dhPk sB = ikB' := by rw [hikB', eq_dhPk_of_sameDHKey_dhPk hikB_same]
      refine ⟨t + 5, a', b', spk', opk', hj, ?_⟩
      rw [hkeys.trans (congrArg Prod.snd hAliceAgree).symm, hikA_eq, hikB_eq, ← hpq, hek_eq,
        hct.trans (congrArg Prod.fst hAliceAgree).symm]
      exact hAlice
  rcases hbundle with ⟨sB', _, _, _, hikB', _⟩ | ⟨_, hrc, _⟩ | ⟨rd, hrd, _⟩
  · exact .inl (hfinish sB' hikB')
  · obtain ⟨sB', _, hikB'⟩ := hcik _ _ _ hrc; exact .inl (hfinish sB' hikB')
  · exact .inr (.inr (.inr ⟨rd, hrd⟩))

theorem origin_of_handshakeKeysAt_rk_eq {tr : ExecTrace} (hinv : SpqrInv tr) (hcik : CikOK tr)
    {b a : Participant} {sB sS sQ sA : Bytes} {o : Option Bytes} {ek ct e : Bytes} {i j : Nat}
    {keys₀ : HandshakeKeys} (hB : IKAt tr b sB) (hS : SPKAt tr b sS) (hQ : PQAt tr b sQ)
    (hA : IKAt tr a sA) (hek : isCanonicalKey ek = true)
    (hdec : e = (DY.Libsignal.PQXDH.errToOption (PQKem.kemDecap sQ ct)).getD (PQKem.kemRejKey sQ ct))
    (hj : j < i) (hkeys₀ : HandshakeKeysAt tr j keys₀)
    (hrk : (pqxdhKdf (pqxdhIkm (agree (dhPk sA) sS) (agree ek sB) (agree ek sS)
      (o.map (agree ek ·)) e)).rk = keys₀.rk) :
    AliceMatch tr (dhPk sA) (dhPk sB) (kemPk sQ) ek ct
      (pqxdhKdf (pqxdhIkm (agree (dhPk sA) sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e)) i ∨
    tr.EventLogged (PQXDHEvent.CompromisedIK a (dhPk sA)) ∨
    tr.EventLogged (PQXDHEvent.CompromisedSPK b (dhPk sS)) ∨
    tr.EventLogged PQXDHEvent.BrokenDH := by
  have _ := hQ
  rcases hkeys₀ with ⟨_, _, _, _, _, _, _, ⟨_, _, hAlice⟩ | ⟨_, _, hBob⟩⟩
  · exact origin_of_aliceDone_rk_eq hinv hcik hB hS hek hdec hj hAlice hrk
  · obtain ⟨_, sS', _, _, _, _, rfl, hS', rfl, _, rfl, _, rfl, _, _, hkeys₀_eq, _, horigin'⟩ :=
      hinv.bobDone _ _ _ _ _ _ _ _ _ _ _ hBob
    have hdh1 := (pqxdhIkm_inj_parts (pqxdhKdf_rk_inj (hkeys₀_eq ▸ hrk))).1
    have hsS : sS = sS' := Classical.byContradiction fun hne =>
      sA_ne_spk hA hS' (eq_dhPk_of_sameDHKey_dhPk (agree_eq_of_sk_ne hne hdh1).1)
    subst hsS; cases SPKAt.owner_unique hS hS'
    have hikA'_same := sameDHKey_of_agree_right_eq hdh1.symm
    rcases horigin' with ⟨_, _, _, _, _, hj₀, hAlice₀⟩ | ⟨_, hrc, _⟩ | ⟨rc, hrc, _⟩ | ⟨rd, hrd, _⟩
    · exact origin_of_aliceDone_rk_eq hinv hcik hB hS hek hdec (Nat.lt_trans hj₀ hj) hAlice₀ hrk
    · obtain ⟨sk, hpub_sk, hikA'_eq⟩ := hcik _ _ _ hrc
      rw [hikA'_eq] at hikA'_same; cases eq_dhPk_of_sameDHKey_dhPk hikA'_same
      exact (pub_IK hinv hA hpub_sk).elim (fun ⟨jc, hjc⟩ => .inr (.inl ⟨jc, hjc⟩))
        fun ⟨jd, hjd⟩ => .inr (.inr (.inr ⟨jd, hjd⟩))
    · exact .inr (.inr (.inl ⟨rc, hrc⟩))
    · exact .inr (.inr (.inr ⟨rd, hrd⟩))

/-- Bob's key confirmation on an attacker-known `TRSignalMsg` inside `bobStart` yields
`AliceMatch` or one of `CompromisedIK a ikA`, `CompromisedSPK b (dhPk sS)`, or `BrokenDH`. -/
theorem comp_mac_origin {tr : ExecTrace} (hinv : SpqrInv tr) (hcik : CikOK tr) {b a : Participant}
    {sB sS sQ : Bytes} {o : Option Bytes} {ikA vkA ek ct e : Bytes} {hon : Bool} {r : Nat}
    (hB : IKAt tr b sB) (hS : SPKAt tr b sS) (hQ : PQAt tr b sQ)
    (hreg : tr.EventLoggedAt (PQXDHEvent.IdentityRegistered a ikA vkA hon) r)
    (hek : isCanonicalKey ek = true)
    (hdec : e = (DY.Libsignal.PQXDH.errToOption (PQKem.kemDecap sQ ct)).getD (PQKem.kemRejKey sQ ct))
    {msg : TRSignalMsg} {pqSalt seed : Bytes} {rcIdx : Nat} {c' : RecvChain}
    (hmac : msg.mac.AttackerKnows tr)
    (hConsume : consumeMessageKey
      { ratchetKey := msg.ratchetKey,
        chainKey := (createChain
          (pqxdhKdf (pqxdhIkm (agree ikA sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e)).rk
          msg.ratchetKey sS).2,
        index := 0, rIdx := rcIdx } msg.counter = some (seed, c'))
    (hMac : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (serializedIk ikA) (serializedIk (dhPk sB)) msg.wire) :
    AliceMatch tr ikA (dhPk sB) (kemPk sQ) ek ct
      (pqxdhKdf (pqxdhIkm (agree ikA sS) (agree ek sB) (agree ek sS) (o.map (agree ek ·)) e))
      tr.length ∨
    tr.EventLogged (PQXDHEvent.CompromisedIK a ikA) ∨
    tr.EventLogged (PQXDHEvent.CompromisedSPK b (dhPk sS)) ∨
    tr.EventLogged PQXDHEvent.BrokenDH := by
  cases hon with
  | false => exact .inr (.inl ⟨r + 1, hinv.irCorrupt a ikA vkA r hreg⟩)
  | true =>
    obtain ⟨sA, hA, rfl, _⟩ := hinv.irHonest a ikA vkA r hreg
    have hseed := consumeMessageKey_seed_eq hConsume
    rcases Pub.inv_trunc hinv (hMac ▸ pub_of_knows hinv hmac) with hpub_hmac | hhonest
    · rcases pub_hmac_trMac_inv hinv hseed hpub_hmac with
        hpub_rk | ⟨j, _, rkChain, _, _, hj, hkeys₀, hrkChain, hrk_eq, _⟩
      · rcases pub_handshakeBlock_inv hinv rfl (.inl rfl) hpub_rk with
          ⟨hpub_dh1, _, _, _, _⟩ | ⟨_, _, _, hkeys₀, _⟩
        · exact (pub_agree_dhPk hinv hpub_dh1).elim
            (fun hsA => (pub_IK hinv hA hsA).elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr h)))
            (fun hsS => (pub_SPK hinv hS hsS).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h)))
        · exact origin_of_handshakeKeysAt_rk_eq hinv hcik hB hS hQ hA hek hdec
            (HandshakeKeysAt.lt_length hkeys₀) hkeys₀ rfl
      · rcases hrkChain with rfl | ⟨_, _, _, rfl⟩
        · exact origin_of_handshakeKeysAt_rk_eq hinv hcik hB hS hQ hA hek hdec hj hkeys₀ hrk_eq
        · exact (pqxdhKdf_rk_ne_createChain_fst _ _ _ _ hrk_eq).elim
    · obtain ⟨j, _, rkChain, _, _, _, _, _, _, _, hj, hkeys₀, hrkChain, hhmac_eq⟩ := hhonest
      have hseed_eq := (trMsgKeys_macKey_inj (hmac_inj hhmac_eq).1).2
      have hrk_eq := (createChain_snd_inj (chainKeyAt_createChain_snd_inj
        (kdfCk_snd_inj (hseed.symm.trans hseed_eq))).1).1
      rcases hrkChain with rfl | ⟨_, _, _, rfl⟩
      · exact origin_of_handshakeKeysAt_rk_eq hinv hcik hB hS hQ hA hek hdec hj hkeys₀ hrk_eq
      · exact (pqxdhKdf_rk_ne_createChain_fst _ _ _ _ hrk_eq).elim

/-! ## `bobStart` Helpers and Re-exports -/

open Symbolic.Swarm.COMPOSED.CompTrace (run_bind_fst run_bind_snd run_bind_assoc_snd bind_guardP_at)

theorem attackerKnows_of_parseTrSignalMsg {tr : ExecTrace} (hinv : SpqrInv tr)
    {raw : Bytes} {msg : TRSignalMsg} (hraw : raw.AttackerKnows tr)
    (hparse : parseTrSignalMsg raw = some msg) :
    msg.mac.AttackerKnows tr ∧ Pub tr msg.pqRatchet := by
  unfold parseTrSignalMsg at hparse
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hparse
  rcases hparse with ⟨⟨wire, mac⟩, hsplit, ⟨_, _, _, _, _, _, _⟩, hx, rfl⟩
  have hsp := Concat.attacker_knows_split raw (raw.length - Trunc.trunc8Length) tr hraw
  rw [hsplit] at hsp
  have hpack := Bytes.pack_view? TrWire.TrWireMsg.SubF wire
  unfold TrWire.trWireMsgFields? at hx; rw [hx] at hpack
  exact ⟨hsp.2, (CompPubInv.Pub.inv_trWire hinv
    (hpack.symm ▸ pub_of_knows hinv hsp.1)).2.2⟩

theorem consumeMessageKey_out {rk pk : Bytes} {rcIdx : Nat} {counter : UInt32}
    {seed : Bytes} {c' : RecvChain}
    (h : consumeMessageKey { ratchetKey := rk, chainKey := pk, index := 0, rIdx := rcIdx } counter =
      some (seed, c')) :
    seed = (kdfCk (chainKeyAt pk counter.toNat)).2 ∧
    c' = { ratchetKey := rk, chainKey := (kdfCk (chainKeyAt pk counter.toNat)).1,
           index := counter + 1, rIdx := rcIdx } := by
  unfold consumeMessageKey at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  injection h with hpair
  exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩

theorem run_logSkippedKeys_fst (s : SessionInfo) (pk : Bytes) (rIdx srcIdx : Nat)
    (k : Nat) (ck : Bytes) (idx : UInt32) (tr : ExecTrace) :
    ((logSkippedKeys s pk rIdx srcIdx ck idx k).run tr).1 = some () :=
  (CompStepWP.logSkippedKeys_run_fst_and_len s pk rIdx srcIdx ck idx k tr).1

theorem run_logSkippedKeys_bind_snd {α : Type} (s : SessionInfo) (pk : Bytes) (rIdx srcIdx : Nat)
    (ck : Bytes) (idx : UInt32) (k : Nat) (f : Unit → Traceful α) (tr : ExecTrace) :
    ((logSkippedKeys s pk rIdx srcIdx ck idx k >>= f).run tr).2.val =
      ((f ()).run ((logSkippedKeys s pk rIdx srcIdx ck idx k).run tr).2.val).2.val :=
  Symbolic.Proofs.Swarm.COMPOSED.CompStep.run_logSkippedKeys_bind_snd s pk rIdx srcIdx ck idx k f tr

abbrev run_logEvent_bind_snd := @CompTrace.CompRun.run_logEvent_bind_snd

theorem bind_verifyMacAndDecrypt_at {Inv : ExecTrace → Prop} {α : Type}
    (st : TRState) (msg : TRSignalMsg) (pqSalt seed : Bytes) {f : Bytes → Traceful α}
    (tr : ExecTrace) (hInv : Inv tr)
    (hf : ∀ m, msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire →
      Inv ((f m).run tr).2.val) :
    Inv (((verifyMacAndDecrypt st msg pqSalt seed >>= f).run tr).2.val) := by
  unfold verifyMacAndDecrypt; rw [run_bind_assoc_snd]
  refine bind_guardP_at _ tr hInv fun hMac => ?_
  rcases SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
      (trMsgKeys pqSalt seed).iv msg.ciphertext with _ | m
  · rw [run_bind_snd]
    dsimp only [liftM, monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]; exact hInv
  · rw [run_bind_snd]
    dsimp only [liftM, monadLift, MonadLift.monadLift]
    rw [DY.Traceful.run_eq_1, DY.Traceful.mk_eq_1]; exact hf m hMac

@[expose] def bobInitSt (a : Participant) (ikB ikA : Bytes) (keys : HandshakeKeys)
    (sS rt : Bytes) : TRState :=
  { peer := a, myIk := serializedIk ikB, peerIk := serializedIk ikA, rk := keys.rk,
    dhs := sS, cks := keys.ck, ns := 0, pn := 0,
    sid := Concat.concat (X25519.normalizeX25519Key rt) keys.rk,
    initiator := false, rIdx := 0, recv := [], spqr := Spqr.spqrInit keys.pqr spqrB2A }

@[expose] def bobRatchetedChain (keys : HandshakeKeys) (rt sS : Bytes) : RecvChain :=
  { ratchetKey := rt, chainKey := (createChain keys.rk rt sS).2, index := 0, rIdx := 2 }

@[expose] def bobRatchetedSt (a : Participant) (ikB ikA : Bytes) (keys : HandshakeKeys)
    (sS rt dhs : Bytes) : TRState :=
  let (rk1, _) := createChain keys.rk rt sS
  let (rk2, cks) := createChain rk1 rt dhs
  { peer := a, myIk := serializedIk ikB, peerIk := serializedIk ikA, rk := rk2,
    dhs := dhs, cks := cks, ns := 0, pn := 0,
    sid := Concat.concat (X25519.normalizeX25519Key rt) keys.rk,
    initiator := false, rIdx := 2, recv := [bobRatchetedChain keys rt sS],
    spqr := Spqr.spqrInit keys.pqr spqrB2A }

theorem bind_ensureReceiverChain_bobInitSt {Inv : ExecTrace → Prop} {α : Type}
    (a : Participant) (ikB ikA : Bytes) (keys : HandshakeKeys) (sS rt : Bytes)
    {f : TRState × RecvChain × Bool → Traceful α} (tr : ExecTrace) (hInv : Inv tr)
    (hf : (!x25519LowOrder rt) = true →
      Inv ((f (bobRatchetedSt a ikB ikA keys sS rt (rnd tr.length 32),
        bobRatchetedChain keys rt sS, true)).run (tr.append (RndE 32))).2.val) :
    Inv (((ensureReceiverChain (bobInitSt a ikB ikA keys sS rt) rt >>= f).run tr).2.val) := by
  sym_zeta_simp [ensureReceiverChain_eq_recvChainFor]
  unfold recvChainFor findRecvChain; dsimp only [bobInitSt, List.find?_nil]
  rcases hlo : x25519LowOrder rt with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    sym_zeta_simp [dhRatchetStep_eq_guard]
    rw [run_bind_assoc_snd, run_bind_assoc_snd]
    refine bind_guardP_at _ tr hInv fun hlo' => ?_
    dsimp only [createChain]
    rw [run_bind_assoc_snd, CompTrace.run_genRand_bind_snd,
      CompTrace.run_pure_bind_snd, CompTrace.run_pure_bind_snd]
    exact hf hlo'
  · simp only [↓reduceIte]; rw [run_bind_snd, Traceful.run_failure]; exact hInv

private theorem verifyMacAndDecrypt_mac_eq {st : TRState} {msg : TRSignalMsg}
    {pqSalt seed m : Bytes} {tr : ExecTrace}
    (h : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).1 = some m) :
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire := by
  unfold verifyMacAndDecrypt at h; rw [run_bind_fst] at h
  by_cases hM : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk msg.wire
  · exact hM
  · simp only [_root_.guard, hM, ↓reduceIte, Traceful.run_failure] at h; cases h

end CompPresBob

open CompPresBob

/-- `bobStart` preserves `SpqrInv` on traces satisfying `CikOK`. -/
theorem preserves_bobStart (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32) :
    ∀ (tr : ExecTrace), SpqrInv tr → CikOK tr →
      SpqrInv ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val :=
  fun tr hinv hcik =>
  step_bobStart b a kh regIdxA mh pqIdx spqrMsgIdx hinv
    (CompPresTRExp.append_rnd 32 hinv)
    (fun _ _ _ _ hspqr => CompPresTRExp.append_net_of_pub
      (CompPresTRExp.append_rnd 32 hinv) (CompPubInv.Pub.spqrRecvKey_of hspqr))
    (fun _ _ _ _ _ hspqr _ =>
      let hi := CompPresTRExp.append_net_of_pub
        (CompPresTRExp.append_rnd 32 hinv) (CompPubInv.Pub.spqrRecvKey_of hspqr)
      hi.append_ev (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
        (hi.opkOrder.append_ev (fun _ _ _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ h => by cases h)))
    fun sB sS sQ o ikA vkA ek ct hon keys msg raw seed c' spqr' key pqSalt m t4
      hstB hstS hstQ hopk hregA _ _ hek hbob _ hrawAk hparse _
      hConsume hSpqr _ _ hm hle34 hinv4 hopkCase => by
    obtain ⟨hmac, hpq⟩ := attackerKnows_of_parseTrSignalMsg hinv hrawAk hparse
    have hMac := verifyMacAndDecrypt_mac_eq hm
    have hB := hinv.stOK b { kind := .identity, sk := sB } kh.ik hstB
    have hS := hinv.stOK b { kind := .signedPrekey, sk := sS } kh.spk hstS
    have hQ := hinv.stOK b { kind := .pqPrekey, sk := sQ } kh.pqspk hstQ
    have ho : ∀ x, o = some x → OPKAt tr b x := fun x hx => by
      rcases hopk with ⟨_, rfl⟩ | ⟨idx, o', _, rfl, hstO⟩
      · cases hx
      · cases hx; exact hinv.stOK b { kind := .oneTimePrekey, sk := x } idx hstO
    obtain ⟨e, hdec, hkeys⟩ := kemDecap_of_bobAgreement hbob
    have horigin := comp_mac_origin hinv hcik hB hS hQ hregA hek hdec hmac (hkeys ▸ hConsume) hMac
    have hFacts : BobDoneFacts tr b a (dhPk sB) ikA (dhPk sS) (kemPk sQ)
        (o.map dhPk) ek ct keys tr.length :=
      ⟨sB, sS, sQ, o, e, hB, rfl, hS, rfl, hQ, rfl, ho, rfl, hek, hdec, hkeys,
        ⟨regIdxA, vkA, hon, Trace.EventLoggedAt_implies_i_le_length _ regIdxA tr hregA, hregA⟩,
        horigin.imp (fun h => hkeys.symm ▸ h)
          (Or.imp loggedBefore_of_eventLogged
            (Or.imp loggedBefore_of_eventLogged loggedBefore_of_eventLogged))⟩
    have hle04 : tr ≤ t4 := Trace.le_trans _ _ _ (by dy_le) hle34
    have hFacts4 : BobDoneFacts t4 b a (dhPk sB) ikA (dhPk sS) (kemPk sQ)
        (o.map dhPk) ek ct keys t4.length :=
      bobDoneFacts_mono_idx (hFacts.mono hle04) (Trace.length_le tr t4 hle04)
    have hopkUsed4 : ∀ o_pk, o.map dhPk = some o_pk →
        LoggedBefore (.OPKUsed b o_pk) t4.length t4 := by
      intro o_pk hEq
      rcases hopkCase with ⟨rfl, _⟩ | ⟨oSk, rfl, _, rfl⟩
      · cases hEq
      · cases hEq
        refine ⟨_, CompTrace.eventLoggedAt_here _ _, ?_⟩
        simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    let dhs := rnd tr.length 32
    let st := bobRatchetSt a sB ikA keys sS msg.ratchetKey dhs
    let c := bobRecvChain keys msg.ratchetKey sS
    let t5 := t4.append (EvE (.BobDone b a (dhPk sB) ikA (dhPk sS) (kemPk sQ)
      (o.map dhPk) ek ct keys))
    let t6 := t5.append (TREvE (.DHRatchet b a msg.ratchetKey (dhPk dhs)))
    let t7 := t6.append (TREvE (.HonestDH (st.sessionInfo b) dhs 0))
    let t8 := t7.append (CEvE (.HandshakeSession (st.sessionInfo b) t4.length))
    have hinv8 : SpqrInv t8 := (CompPresTRExp.append_trEv_nonSkip
      (CompPresTRExp.append_trEv_nonSkip
        (spqrInv_append_bobDone hinv4 hFacts4 hopkUsed4))).append_cEv _
    have hkeys8 : HandshakeKeysAt t8 t4.length keys :=
      handshakeKeysAt_mono (by dy_le)
        ⟨a, b, _, _, _, _, _, .inr ⟨_, _, CompTrace.eventLoggedAt_here t4 _⟩⟩
    have hj8 : t4.length < t8.length := by
      have h58 := Trace.length_le t5 t8 (by dy_le)
      dsimp only [t5] at h58; rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at h58
      omega
    have hdhs4 : TRRatchetAt t4 dhs :=
      TRRatchetAt.mono hle34 ⟨tr.length, key, rfl,
        RandAt.mono (by dy_le) (at?_append_here tr (RndE 32)), by
          have hlen : (tr.append (RndE 32)).length = tr.length + 1 := by
            rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
          exact hlen ▸ at?_append_here (tr.append (RndE 32)) (NetE key)⟩
    have hspqr4 : SpqrStateFrom t4 keys.pqr spqr' :=
      (CompPubInv.SpqrStateFrom.of_spqrRecv hSpqr (.init (.literal _)) hpq).mono hle04
    obtain ⟨_, hc'⟩ := consumeMessageKey_out hConsume
    refine step_decryptTail (P := SpqrInv) b _ st msg c c' seed pqSalt m spqr'
      hConsume hinv8
      (fun t' k _ _ _ hle hinv' =>
        CompPresTRExp.append_trEv hinv' fun _ _ _ _ _ _ h => by
          cases h
          exact ⟨t4.length, keys, Nat.lt_of_lt_of_le hj8 (Trace.length_le _ _ hle),
            handshakeKeysAt_mono hle hkeys8,
            .inr ⟨keys.rk, msg.ratchetKey, sS, k, .inl rfl, rfl⟩⟩)
      fun tSkip hle8S _ hinvSkip => by
        intro tRcv tMK
        have hle8M : t8 ≤ tMK := Trace.le_trans _ _ _ hle8S (by dy_le)
        have hle4M : t4 ≤ tMK := Trace.le_trans _ _ _ (by dy_le) hle8M
        refine CompPresTRExp.append_trSt (CompPresTRExp.append_trEv_nonSkip
          (CompPresTRExp.append_trEv_nonSkip hinvSkip))
          ⟨t4.length, keys, Nat.lt_of_lt_of_le hj8 (Trace.length_le _ _ hle8M),
           handshakeKeysAt_mono hle8M hkeys8,
           ev_mono hle8M (CompTrace.eventLogged_here t7 _),
           .inr (hdhs4.mono hle4M), hspqr4.mono hle4M, ⟨_, _, _, rfl⟩,
           ⟨_, _, _, 0, .inr ⟨_, _, _, rfl⟩, rfl⟩, fun rc hrc => ?_⟩
        simp only [st, bobRecvChain, setRecvChain, List.map_cons, List.map_nil,
          List.mem_singleton] at hrc
        split at hrc <;> subst hrc
        · rw [hc', ← chainKeyAt_succ_eq_kdfCk_fst]
          exact .inr (.inr ⟨keys.rk, msg.ratchetKey, sS,
            msg.counter.toNat + 1, .inl rfl, rfl⟩)
        · exact .inr (.inr ⟨keys.rk, msg.ratchetKey, sS, 0, .inl rfl, rfl⟩)

end Symbolic.Swarm.COMPOSED.CompInv
