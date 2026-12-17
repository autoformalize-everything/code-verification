/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Model.Composed
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs
import Batteries.Tactic.SeqFocus
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv

/-!
# Unified Structural Safety Core (`SafeTerm`, `SafeAGOps`, `SafeInv`)

Shared infrastructure for all structural term-safety invariants over `DY.Libsignal.Composed`:
- Unsealed pack injectivity and constructor-disjointness helpers;
- Parametric attacker-knowledge closure `SafeAGOps` / `attackerKnows_imp_of_safeAGOps`;
- Parametric inductive `SafeTerm S T b` with inversion lemmas, atom constructors, monotonicity,
  and `AttackerKnows` closure;
- Parametric trace invariant `SafeInv S tr` with a single 23-transition reachability proof
  `safeInv_of_reachable` parameterized by `SafeReachSpec S`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

open DY DY.Comparse DY.DiffieHellman
open DY.Bytes.AttackerKnows (prove)
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg RecvChain SessionInfo KeyDir
  KeyComponent createChain consumeMessageKey computeMac setRecvChain findRecvChain kdfCk
  chainKeyAt trMsgKeys trHonestWireMsg parseTrSignalMsg spqrA2B spqrB2A messageVersion
  logMessageKeyAndStore logSkippedKeys)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles
  PreKeyMsgHandles pqxdhKdf registerIdentity registerCorruptIdentity genSignedPrekey
  genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK
  invertDH invertKEM)
open DY.Libsignal.Composed
open Symbolic.Proofs.DyWP
open Symbolic.Proofs.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompKeyInversion (rnd)
open Symbolic.Swarm.COMPOSED.CompInv (SpqrInv TRStoredAt NetE RndE TREvE EvE CEvE TRStE StE
  spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompInv.CompPresBob (trStoredAt_append_other)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (aliceOut dhSkOf_eq_some kemPkInvert_eq_some)
open Symbolic.Swarm.COMPOSED.CompPresTRExp (run_sendMessage_snd)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (kemDecap_eq_some_iff)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

/-! ## Unsealed injectivity and constructor helpers -/

section UnsealedInjectivity
unseal DY.Bytes

theorem pack_inj {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    {x₁ x₂ : SubF DY.Bytes} (h : BytesView.pack x₁ = BytesView.pack x₂) : x₁ = x₂ :=
  DY.BytesView.pack_inj.mp h

theorem symEnc_inj {k₁ iv₁ m₁ k₂ iv₂ m₂ : DY.Bytes}
    (h : SymEnc.symEnc k₁ iv₁ m₁ = SymEnc.symEnc k₂ iv₂ m₂) : k₁ = k₂ ∧ iv₁ = iv₂ ∧ m₁ = m₂ := by
  injection DY.BytesView.pack_inj.mp h with h1 h2 h3; exact ⟨h1, h2, h3⟩

theorem trWireMsg_pack_inj {w₁ w₂ : TrWire.TrWireMsg.SubF DY.Bytes} (h : w₁.pack = w₂.pack) :
    w₁ = w₂ :=
  DY.BytesView.pack_inj.mp h

theorem dhPk_inj {s₁ s₂ : DY.Bytes} (h : DiffieHellman.dhPk s₁ = DiffieHellman.dhPk s₂) :
    s₁ = s₂ := by
  injection DY.BytesView.pack_inj.mp h

theorem kemPk_inj {s₁ s₂ : DY.Bytes} (h : PQKem.kemPk s₁ = PQKem.kemPk s₂) : s₁ = s₂ := by
  injection DY.BytesView.pack_inj.mp h

theorem concat_inj {l₁ r₁ l₂ r₂ : DY.Bytes} (h : Concat.concat l₁ r₁ = Concat.concat l₂ r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  injection DY.BytesView.pack_inj.mp h with h1 h2; exact ⟨h1, h2⟩

theorem kdfExtract_inj {s₁ i₁ s₂ i₂ : DY.Bytes}
    (h : KdfExtract.kdfExtract s₁ i₁ = KdfExtract.kdfExtract s₂ i₂) : s₁ = s₂ ∧ i₁ = i₂ := by
  injection DY.BytesView.pack_inj.mp h with h1 h2; exact ⟨h1, h2⟩

theorem dh_eq_pack (p s : DY.Bytes) :
    ∃ pk' sk', DiffieHellman.dh p s = ({ pk := pk', sk := sk' } : DiffieHellman.Dh.SubF DY.Bytes).pack := by
  dsimp [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  split <;> [split <;> exact ⟨_, _, rfl⟩; exact ⟨_, _, rfl⟩]

theorem spqrSend_snd_fst_eq (st coins : DY.Bytes) :
    (∃ k p i, (Spqr.spqrSend st coins).2.1 = Spqr.spqrChainKey k p i) ∨
    (∃ x : Spqr.SendKey.SubF DY.Bytes, (Spqr.spqrSend st coins).2.1 = x.pack) := by
  dsimp only [Spqr.spqrSend]; split <;> [exact .inl ⟨_, _, _, rfl⟩; exact .inr ⟨_, rfl⟩]

theorem spqrRecv_snd_eq {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) :
    r.2 = Spqr.zeroKey ∨ (∃ k p i, r.2 = Spqr.spqrChainKey k p i) ∨
    (∃ x : Spqr.RecvKey.SubF DY.Bytes, r.2 = x.pack) :=
  Symbolic.Proofs.Swarm.SharedLowHelpers.spqrRecv_snd_eq hrecv

theorem concat_ne_literal (l r : DY.Bytes) (b : ByteArray) :
    Concat.concat l r ≠ Literal.literalToBytes b :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

theorem kdfExtract_ne_concat (s i l r : DY.Bytes) :
    KdfExtract.kdfExtract s i ≠ Concat.concat l r :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

theorem trWireMsg_pack_ne_literal (x : TrWire.TrWireMsg.SubF DY.Bytes) (b : ByteArray) :
    x.pack ≠ Literal.literalToBytes b :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

end UnsealedInjectivity

/-! ## Generic attacker-knowledge closure (`SafeAGOps`) -/

/-- Closure obligations under the 12 subtheories of `DY.Libsignal.Composed.attackerKnowledge`
for an arbitrary predicate `P : DY.Bytes → Prop` paired with `AttackerKnows tr`. -/
structure SafeAGOps (tr : ExecTrace) (P : DY.Bytes → Prop) : Prop where
  lit : ∀ bs, P (Literal.literalToBytes bs)
  concat : ∀ {l r}, P l → P r → P (Concat.concat l r)
  concat_inv : ∀ {l r}, P (Concat.concat l r) → P l ∧ P r
  dhPk : ∀ {sk}, sk.AttackerKnows tr → P sk → P (DiffieHellman.dhPk sk)
  dh : ∀ {pk sk}, pk.AttackerKnows tr → sk.AttackerKnows tr → P (DiffieHellman.dh pk sk)
  kdfExtract : ∀ {s i}, s.AttackerKnows tr → i.AttackerKnows tr → P s → P i →
    P (KdfExtract.kdfExtract s i)
  symEnc : ∀ {k iv m}, P m → P (SymEnc.symEnc k iv m)
  symEnc_inv : ∀ {k iv m}, P (SymEnc.symEnc k iv m) → P m
  trunc8 : ∀ {m}, m.AttackerKnows tr → P (Trunc.trunc8 m)
  x25519Variant : ∀ {k} (v : Fin 4) (t : Fin 8), P k → P (X25519.x25519TorsionVariant k v t)
  variant_inv : ∀ (v : X25519.Variant.SubF DY.Bytes), P v.pack → P v.key
  kemPk : ∀ {sk}, P sk → P (PQKem.kemPk sk)
  kemEncap_fst : ∀ pk e, pk.AttackerKnows tr → e.AttackerKnows tr → P (PQKem.kemEncap pk e).1
  kemEncap_snd : ∀ pk e, pk.AttackerKnows tr → e.AttackerKnows tr → P (PQKem.kemEncap pk e).2
  kemDecap : ∀ sk ct r, sk.AttackerKnows tr → ct.AttackerKnows tr → P sk → P ct →
    PQKem.kemDecap sk ct = some r → P r
  kemRejKey : ∀ sk ct, sk.AttackerKnows tr → ct.AttackerKnows tr → P (PQKem.kemRejKey sk ct)
  vk : ∀ sk, P (Signature.vk sk)
  sign : ∀ sk n m, P (Signature.sign sk n m)
  spqrInit : ∀ x : Spqr.InitState.SubF DY.Bytes, P x.authKey → P x.params → P x.pack
  spqrChainKey : ∀ k p i, P (Spqr.spqrChainKey k p i)
  spqrSend_state : ∀ {st coins}, P st → P coins → P (Spqr.spqrSend st coins).1
  spqrSend_key : ∀ st coins, P (Spqr.spqrSend st coins).2.1
  spqrSend_msg : ∀ st coins, P (Spqr.spqrSend st coins).2.2
  spqrRecv_state : ∀ {st msg idx r}, Spqr.spqrRecv st msg idx = some r → P st → P msg → P r.1
  spqrRecv_key : ∀ {st msg idx r}, Spqr.spqrRecv st msg idx = some r → P r.2
  spqrInit_inv : ∀ s : Spqr.InitState.SubF DY.Bytes, P s.pack → P s.authKey ∧ P s.params
  spqrSendState_inv : ∀ s : Spqr.SendState.SubF DY.Bytes, P s.pack → P s.st ∧ P s.coins
  spqrRecvState_inv : ∀ s : Spqr.RecvState.SubF DY.Bytes, P s.pack → P s.st ∧ P s.msg
  trWireMsg : ∀ w : TrWire.TrWireMsg.SubF DY.Bytes,
    P w.senderRatchetKey → P w.ciphertext → P w.pqRatchet → P w.pack
  trWireMsg_inv : ∀ w : TrWire.TrWireMsg.SubF DY.Bytes,
    P w.pack → P w.senderRatchetKey ∧ P w.ciphertext ∧ P w.pqRatchet

private theorem closed_concat {tr : ExecTrace} {P : DY.Bytes → Prop} (ops : SafeAGOps tr P) :
    SubAttackerKnowledge.Implies Concat.attackerKnowledge (fun b => b.AttackerKnows tr ∧ P b) := by
  dsimp [Concat.attackerKnowledge]
  apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _ | n, _⟩ <;> try omega
  · intro b hb; dsimp [Concat.attackerKnowledge.internal] at hb
    rw [DY.Concat.concat.attackerKnowledge_pred] at hb
    rcases hb with ⟨lhs, rhs, rfl, ⟨hl_ak, hl_s⟩, ⟨hr_ak, hr_s⟩⟩
    exact ⟨Concat.attacker_knows_concat lhs rhs tr hl_ak hr_ak, ops.concat hl_s hr_s⟩
  · intro b hb; dsimp [Concat.attackerKnowledge.internal] at hb
    rw [DY.Concat.splitLeft.attackerKnowledge_pred] at hb
    rcases hb with ⟨inp, rhs, i, hsplit, ⟨hinp_ak, hinp_s⟩⟩
    have heq := Concat.concat_split inp i b rhs hsplit.symm
    exact ⟨prove Concat.splitLeft.attackerKnowledge b tr
      (by rw [DY.Concat.splitLeft.attackerKnowledge_pred]; exact ⟨inp, rhs, i, hsplit, hinp_ak⟩),
      (ops.concat_inv (heq ▸ hinp_s)).1⟩
  · intro b hb; dsimp [Concat.attackerKnowledge.internal] at hb
    rw [DY.Concat.splitRight.attackerKnowledge_pred] at hb
    rcases hb with ⟨inp, lhs, i, hsplit, ⟨hinp_ak, hinp_s⟩⟩
    have heq := Concat.concat_split inp i lhs b hsplit.symm
    exact ⟨prove Concat.splitRight.attackerKnowledge b tr
      (by rw [DY.Concat.splitRight.attackerKnowledge_pred]; exact ⟨inp, lhs, i, hsplit, hinp_ak⟩),
      (ops.concat_inv (heq ▸ hinp_s)).2⟩

private theorem closed_pqkem {tr : ExecTrace} {P : DY.Bytes → Prop} (ops : SafeAGOps tr P) :
    SubAttackerKnowledge.Implies PQKem.attackerKnowledge (fun b => b.AttackerKnows tr ∧ P b) := by
  dsimp [PQKem.attackerKnowledge]
  apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _ | _ | _ | n, _⟩ <;> try omega
  · rintro b ⟨sk, rfl, ⟨hsk_ak, hsk_s⟩⟩
    exact ⟨prove PQKem.kemPk.attackerKnowledge _ tr ⟨sk, rfl, hsk_ak⟩, ops.kemPk hsk_s⟩
  · rintro b ⟨pk, e, rhs, heq, ⟨hpk_ak, _⟩, ⟨he_ak, _⟩⟩
    have h1 : b = (PQKem.kemEncap pk e).1 := congrArg Prod.fst heq
    refine ⟨prove PQKem.kemEncapCipher.attackerKnowledge b tr ⟨pk, e, rhs, heq, hpk_ak, he_ak⟩, ?_⟩
    rw [h1]; exact ops.kemEncap_fst pk e hpk_ak he_ak
  · rintro b ⟨pk, e, lhs, heq, ⟨hpk_ak, _⟩, ⟨he_ak, _⟩⟩
    have h2 : b = (PQKem.kemEncap pk e).2 := congrArg Prod.snd heq
    refine ⟨prove PQKem.kemEncapSS.attackerKnowledge b tr ⟨pk, e, lhs, heq, hpk_ak, he_ak⟩, ?_⟩
    rw [h2]; exact ops.kemEncap_snd pk e hpk_ak he_ak
  · rintro b ⟨sk, ct, hdec, ⟨hsk_ak, hsk_s⟩, ⟨hct_ak, hct_s⟩⟩
    exact ⟨prove PQKem.kemDecap.attackerKnowledge b tr ⟨sk, ct, hdec, hsk_ak, hct_ak⟩,
      ops.kemDecap sk ct b hsk_ak hct_ak hsk_s hct_s hdec.symm⟩
  · rintro b ⟨sk, ct, rfl, ⟨hsk_ak, _⟩, ⟨hct_ak, _⟩⟩
    exact ⟨prove PQKem.kemRejKey.attackerKnowledge _ tr ⟨sk, ct, rfl, hsk_ak, hct_ak⟩,
      ops.kemRejKey sk ct hsk_ak hct_ak⟩

private theorem closed_spqr {tr : ExecTrace} {P : DY.Bytes → Prop} (ops : SafeAGOps tr P) :
    SubAttackerKnowledge.Implies Spqr.attackerKnowledge (fun b => b.AttackerKnows tr ∧ P b) := by
  dsimp [Spqr.attackerKnowledge]
  apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, _⟩ <;> try omega
  · rintro b ⟨authKey, params, rfl, ⟨hk_ak, hk_s⟩, ⟨hp_ak, hp_s⟩⟩
    exact ⟨prove Spqr.spqrInit.attackerKnowledge _ tr ⟨authKey, params, rfl, hk_ak, hp_ak⟩,
      ops.spqrInit { authKey := authKey, params := params } hk_s hp_s⟩
  · rintro b ⟨authKey, params, idx, rfl, ⟨hk_ak, _⟩, ⟨hp_ak, _⟩, ⟨hi_ak, _⟩⟩
    exact ⟨prove Spqr.spqrChainKey.attackerKnowledge _ tr ⟨authKey, params, idx, rfl, hk_ak, hp_ak, hi_ak⟩,
      ops.spqrChainKey authKey params idx⟩
  · rintro b ⟨st, coins, rfl, ⟨hst_ak, hst_s⟩, ⟨hc_ak, hc_s⟩⟩
    exact ⟨prove Spqr.spqrSendState.attackerKnowledge _ tr ⟨st, coins, rfl, hst_ak, hc_ak⟩,
      ops.spqrSend_state hst_s hc_s⟩
  · rintro b ⟨st, coins, rfl, ⟨hst_ak, _⟩, ⟨hc_ak, _⟩⟩
    exact ⟨prove Spqr.spqrSendKey.attackerKnowledge _ tr ⟨st, coins, rfl, hst_ak, hc_ak⟩,
      ops.spqrSend_key st coins⟩
  · rintro b ⟨st, coins, rfl, ⟨hst_ak, _⟩, ⟨hc_ak, _⟩⟩
    exact ⟨prove Spqr.spqrSendMsg.attackerKnowledge _ tr ⟨st, coins, rfl, hst_ak, hc_ak⟩,
      ops.spqrSend_msg st coins⟩
  · rintro b ⟨st, msg, idx, r, hrecv, rfl, ⟨hst_ak, hst_s⟩, ⟨hm_ak, hm_s⟩⟩
    exact ⟨prove Spqr.spqrRecvState.attackerKnowledge _ tr ⟨st, msg, idx, r, hrecv, rfl, hst_ak, hm_ak⟩,
      ops.spqrRecv_state hrecv hst_s hm_s⟩
  · rintro b ⟨st, msg, idx, r, hrecv, rfl, ⟨hst_ak, _⟩, ⟨hm_ak, _⟩⟩
    exact ⟨prove Spqr.spqrRecvKey.attackerKnowledge _ tr ⟨st, msg, idx, r, hrecv, rfl, hst_ak, hm_ak⟩,
      ops.spqrRecv_key hrecv⟩
  · rintro b (⟨s, ⟨hs_ak, hs_s⟩, harg⟩ | ⟨s, ⟨hs_ak, hs_s⟩, harg⟩ | ⟨s, ⟨hs_ak, hs_s⟩, harg⟩)
    · have hargs := ops.spqrInit_inv s hs_s
      refine ⟨prove Spqr.spqrStateArg.attackerKnowledge b tr (.inl ⟨s, hs_ak, harg⟩), ?_⟩
      rcases harg with rfl | rfl <;> [exact hargs.1; exact hargs.2]
    · have hargs := ops.spqrSendState_inv s hs_s
      refine ⟨prove Spqr.spqrStateArg.attackerKnowledge b tr (.inr (.inl ⟨s, hs_ak, harg⟩)), ?_⟩
      rcases harg with rfl | rfl <;> [exact hargs.1; exact hargs.2]
    · have hargs := ops.spqrRecvState_inv s hs_s
      refine ⟨prove Spqr.spqrStateArg.attackerKnowledge b tr (.inr (.inr ⟨s, hs_ak, harg⟩)), ?_⟩
      rcases harg with rfl | rfl <;> [exact hargs.1; exact hargs.2]

theorem closed_under_attackerKnowledge_of_safeAGOps {tr : ExecTrace} {P : DY.Bytes → Prop}
    (ops : SafeAGOps tr P) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge
      (fun b => b.AttackerKnows tr ∧ P b) := by
  change SubAttackerKnowledge.Implies DY.Libsignal.Composed.attackerKnowledge _
  dsimp [DY.Libsignal.Composed.attackerKnowledge]
  apply SubAttackerKnowledge.combine.implies
  rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, _⟩
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Random.attackerKnowledge]
    intro b hb; rw [DY.Random.attKnowsRand_pred] at hb; exact hb.elim
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Literal.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | n, _⟩ <;> [skip; omega]
    intro b hb; dsimp [Literal.attackerKnowledge.internal] at hb
    rw [DY.Literal.literalToBytes.attackerKnowledge_pred] at hb
    rcases hb with ⟨bs, rfl⟩; exact ⟨Literal.attacker_knows_literalToBytes bs tr, ops.lit bs⟩
  · exact closed_concat ops
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DiffieHellman.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | n, _⟩ <;> try omega
    · intro b hb; dsimp [DiffieHellman.attackerKnowledge.internal] at hb
      rw [DY.DiffieHellman.dhPk.attackerKnowledge_pred] at hb
      rcases hb with ⟨sk, rfl, ⟨hsk_ak, hsk_s⟩⟩
      exact ⟨DiffieHellman.attacker_knows_dhPk sk tr hsk_ak, ops.dhPk hsk_ak hsk_s⟩
    · intro b hb; dsimp [DiffieHellman.attackerKnowledge.internal] at hb
      rw [DY.DiffieHellman.dh.attackerKnowledge_pred] at hb
      rcases hb with ⟨pk, sk, rfl, ⟨hpk_ak, _⟩, ⟨hsk_ak, _⟩⟩
      exact ⟨DiffieHellman.attacker_knows_dh pk sk tr hpk_ak hsk_ak, ops.dh hpk_ak hsk_ak⟩
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, KdfExtract.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | n, _⟩ <;> [skip; omega]
    intro b hb; dsimp [KdfExtract.attackerKnowledge.internal] at hb
    rw [DY.KdfExtract.kdfExtract.attackerKnowledge_pred] at hb
    rcases hb with ⟨salt, ikm, rfl, ⟨hs_ak, hs_s⟩, ⟨hi_ak, hi_s⟩⟩
    exact ⟨KdfExtract.attacker_knows_kdfExtract salt ikm tr hs_ak hi_ak,
      ops.kdfExtract hs_ak hi_ak hs_s hi_s⟩
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, SymEnc.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | n, _⟩ <;> try omega
    · rintro b ⟨k, iv, msg, rfl, ⟨hk_ak, _⟩, ⟨hiv_ak, _⟩, ⟨hm_ak, hm_s⟩⟩
      exact ⟨SymEnc.attacker_knows_symEnc k iv msg tr hk_ak hiv_ak hm_ak, ops.symEnc hm_s⟩
    · rintro b ⟨key, iv, ct, hdec, ⟨hk_ak, _⟩, ⟨hiv_ak, _⟩, ⟨hct_ak, hct_s⟩⟩
      have heq := SymEnc.symDec_eq_some key iv ct b hdec.symm; rw [heq] at hct_s
      exact ⟨SymEnc.attacker_knows_symDec key iv ct b tr hk_ak hiv_ak hct_ak hdec.symm,
        ops.symEnc_inv hct_s⟩
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Trunc.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | n, _⟩ <;> [skip; omega]
    rintro b ⟨m, rfl, ⟨hm_ak, _⟩⟩
    exact ⟨Trunc.attacker_knows_trunc8 m tr hm_ak, ops.trunc8 hm_ak⟩
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, X25519.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | n, _⟩ <;> try omega
    · rintro b ⟨key, v, t, rfl, ⟨hk_ak, hk_s⟩⟩
      exact ⟨prove X25519.x25519Variant.attackerKnowledge _ tr ⟨key, v, t, rfl, hk_ak⟩,
        ops.x25519Variant v t hk_s⟩
    · rintro b ⟨v, ⟨hv_ak, hv_s⟩, rfl⟩
      exact ⟨prove X25519.normalizeX25519Key.attackerKnowledge _ tr ⟨v, hv_ak, rfl⟩,
        ops.variant_inv v hv_s⟩
  · exact closed_pqkem ops
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Signature.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | n, _⟩ <;> try omega
    · intro b hb; dsimp [Signature.attackerKnowledge.internal] at hb
      rw [DY.Signature.vk.attackerKnowledge_pred] at hb
      rcases hb with ⟨sk, rfl, ⟨hsk_ak, _⟩⟩
      exact ⟨Signature.attacker_knows_vk sk tr hsk_ak, ops.vk sk⟩
    · intro b hb; dsimp [Signature.attackerKnowledge.internal] at hb
      rw [DY.Signature.sign.attackerKnowledge_pred] at hb
      rcases hb with ⟨sk, nonce, msg, rfl, ⟨hsk_ak, _⟩, ⟨hnonce_ak, _⟩, ⟨hmsg_ak, _⟩⟩
      exact ⟨Signature.attacker_knows_sign sk nonce msg tr hsk_ak hnonce_ak hmsg_ak,
        ops.sign sk nonce msg⟩
  · exact closed_spqr ops
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, TrWire.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | n, _⟩ <;> try omega
    · rintro b ⟨w, rfl, ⟨h1_ak, h1_s⟩, ⟨h2_ak, h2_s⟩, ⟨h3_ak, h3_s⟩⟩
      exact ⟨prove TrWire.trWireMsg.attackerKnowledge _ tr ⟨w, rfl, h1_ak, h2_ak, h3_ak⟩,
        ops.trWireMsg w h1_s h2_s h3_s⟩
    · rintro b ⟨w, ⟨hw_ak, hw_s⟩, hmem⟩
      have hargs := ops.trWireMsg_inv w hw_s
      refine ⟨prove TrWire.trWireMsgArg.attackerKnowledge b tr ⟨w, hw_ak, hmem⟩, ?_⟩
      rcases hmem with rfl | rfl | rfl <;> [exact hargs.1; exact hargs.2.1; exact hargs.2.2]
  · omega

theorem attackerKnows_imp_of_safeAGOps {tr : ExecTrace} {P : DY.Bytes → Prop}
    (ops : SafeAGOps tr P) (hbase : ∀ b : DY.Bytes, tr.BaseAttackerKnows b → P b)
    {b : DY.Bytes} (hAK : b.AttackerKnows tr) : P b := by
  refine (DY.Bytes.AttackerKnows.is_least_fixpoint (fun x => x.AttackerKnows tr ∧ P x) b tr
    (closed_under_attackerKnowledge_of_safeAGOps ops) (fun x hx => ?_) hAK).2
  simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hx
  exact ⟨DY.Bytes.AttackerKnows.prove_from_base x tr hx, hbase x hx⟩

/-! ## Parametric `SafeSpec` and `SafeTerm` -/

/-- Specification of leaf-node side conditions for `SafeTerm`. Unspecified predicates default to `True`. -/
structure SafeSpec where
  PKdf : ExecTrace → DY.Bytes → DY.Bytes → Prop := fun _ _ _ => True
  PTrunc : ExecTrace → DY.Bytes → Prop := fun _ _ => True
  PDhPk : ExecTrace → DY.Bytes → Prop := fun _ _ => True
  PDh : ExecTrace → DiffieHellman.Dh.SubF DY.Bytes → Prop := fun _ _ => True
  PEncap : ExecTrace → PQKem.Encap.SubF DY.Bytes → Prop := fun _ _ => True
  PKemSS : ExecTrace → PQKem.SharedSecret.SubF DY.Bytes → Prop := fun _ _ => True
  PRejKey : ExecTrace → DY.Bytes → DY.Bytes → Prop := fun _ _ _ => True
  kdf_mono : ∀ {T T' : ExecTrace} {s i}, T ≤ T' → PKdf T s i → PKdf T' s i := by intros; trivial
  trunc_mono : ∀ {T T' : ExecTrace} {inp}, T ≤ T' → PTrunc T inp → PTrunc T' inp := by intros; trivial
  dhPk_mono : ∀ {T T' : ExecTrace} {sk}, T ≤ T' → PDhPk T sk → PDhPk T' sk := by intros; trivial
  dh_mono : ∀ {T T' : ExecTrace} {x}, T ≤ T' → PDh T x → PDh T' x := by intros; trivial
  encap_mono : ∀ {T T' : ExecTrace} {x}, T ≤ T' → PEncap T x → PEncap T' x := by intros; trivial
  kemSS_mono : ∀ {T T' : ExecTrace} {x}, T ≤ T' → PKemSS T x → PKemSS T' x := by intros; trivial
  rejKey_mono : ∀ {T T' : ExecTrace} {sk ct}, T ≤ T' → PRejKey T sk ct → PRejKey T' sk ct := by intros; trivial
  kdf_ak : ∀ {T : ExecTrace} {s i}, s.AttackerKnows T → i.AttackerKnows T → PKdf T s i := by intros; trivial
  trunc_ak : ∀ {T : ExecTrace} {inp}, inp.AttackerKnows T → PTrunc T inp := by intros; trivial
  dhPk_ak : ∀ {T : ExecTrace} {sk}, sk.AttackerKnows T → PDhPk T sk := by intros; trivial
  dh_ak : ∀ {T : ExecTrace} {pk sk} {x : DiffieHellman.Dh.SubF DY.Bytes},
      x.pack = DiffieHellman.dh pk sk → pk.AttackerKnows T → sk.AttackerKnows T → PDh T x := by intros; trivial
  encap_ak : ∀ {T : ExecTrace} {pk e}, pk.AttackerKnows T → e.AttackerKnows T →
      PEncap T { pk := pk, entropy := e } := by intros; trivial
  kemSS_ak : ∀ {T : ExecTrace} {pk e}, pk.AttackerKnows T → e.AttackerKnows T →
      PKemSS T { pk := pk, entropy := e } := by intros; trivial
  kemDecap_ok : ∀ {T : ExecTrace} {sk e},
      PEncap T { pk := PQKem.kemPk sk, entropy := e } → PKemSS T { pk := PQKem.kemPk sk, entropy := e } := by intros; trivial
  rejKey_ak : ∀ {T : ExecTrace} {sk ct}, sk.AttackerKnows T → ct.AttackerKnows T → PRejKey T sk ct := by intros; trivial

/-- Unified structural term-safety predicate over the composed term algebra. -/
inductive SafeTerm (S : SafeSpec) (T : ExecTrace) : DY.Bytes → Prop
  | atom {b : DY.Bytes} : DY.Bytes.view? b DY.Concat.Concat.SubF = none →
      DY.Bytes.view? b DY.KdfExtract.KdfExtract.SubF = none →
      DY.Bytes.view? b DY.SymEnc.Enc.SubF = none →
      DY.Bytes.view? b DY.Trunc.Trunc8.SubF = none →
      DY.Bytes.view? b DY.TrWire.TrWireMsg.SubF = none →
      DY.Bytes.view? b DY.X25519.Variant.SubF = none →
      DY.Bytes.view? b DY.Spqr.InitState.SubF = none →
      DY.Bytes.view? b DY.Spqr.SendState.SubF = none →
      DY.Bytes.view? b DY.Spqr.RecvState.SubF = none →
      DY.Bytes.view? b DY.DiffieHellman.DhPk.SubF = none →
      DY.Bytes.view? b DY.DiffieHellman.Dh.SubF = none →
      DY.Bytes.view? b DY.PQKem.Pk.SubF = none →
      DY.Bytes.view? b DY.PQKem.Encap.SubF = none →
      DY.Bytes.view? b DY.PQKem.SharedSecret.SubF = none →
      DY.Bytes.view? b DY.PQKem.RejKey.SubF = none →
      SafeTerm S T b
  | concat {l r : DY.Bytes} : SafeTerm S T l → SafeTerm S T r → SafeTerm S T (Concat.concat l r)
  | kdfExtract {s i : DY.Bytes} : S.PKdf T s i → SafeTerm S T (KdfExtract.kdfExtract s i)
  | symEnc {k iv m : DY.Bytes} : SafeTerm S T m → SafeTerm S T (SymEnc.symEnc k iv m)
  | trunc8 {inp : DY.Bytes} : S.PTrunc T inp → SafeTerm S T (Trunc.trunc8 inp)
  | trWireMsg (x : TrWire.TrWireMsg.SubF DY.Bytes) :
      SafeTerm S T x.senderRatchetKey → SafeTerm S T x.ciphertext → SafeTerm S T x.pqRatchet →
      SafeTerm S T x.pack
  | variant (x : X25519.Variant.SubF DY.Bytes) : SafeTerm S T x.key → SafeTerm S T x.pack
  | spqrInit (x : Spqr.InitState.SubF DY.Bytes) : SafeTerm S T x.authKey → SafeTerm S T x.params → SafeTerm S T x.pack
  | spqrSendState (x : Spqr.SendState.SubF DY.Bytes) : SafeTerm S T x.st → SafeTerm S T x.coins → SafeTerm S T x.pack
  | spqrRecvState (x : Spqr.RecvState.SubF DY.Bytes) : SafeTerm S T x.st → SafeTerm S T x.msg → SafeTerm S T x.pack
  | dhPk {sk : DY.Bytes} : SafeTerm S T sk → S.PDhPk T sk → SafeTerm S T (DiffieHellman.dhPk sk)
  | dh (x : DiffieHellman.Dh.SubF DY.Bytes) : S.PDh T x → SafeTerm S T x.pack
  | kemPk {sk : DY.Bytes} : SafeTerm S T sk → SafeTerm S T (PQKem.kemPk sk)
  | encap (x : PQKem.Encap.SubF DY.Bytes) : S.PEncap T x → SafeTerm S T x.pack
  | kemSS (x : PQKem.SharedSecret.SubF DY.Bytes) : S.PKemSS T x → SafeTerm S T x.pack
  | rejKey {sk ct : DY.Bytes} : S.PRejKey T sk ct → SafeTerm S T (PQKem.kemRejKey sk ct)

section SafeTermLemmas
unseal DY.Bytes

local macro "atom_pack" : tactic =>
  `(tactic| (refine .atom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact DY.BytesView.view?_pack_eq_none _ _))

theorem safeTerm_random {S : SafeSpec} (T : ExecTrace) (r : DY.Random.SubF DY.Bytes) :
    SafeTerm S T (DY.Random.Random.pack r) := by atom_pack

theorem safeTerm_literal {S : SafeSpec} (T : ExecTrace) (b : ByteArray) :
    SafeTerm S T (Literal.literalToBytes b) := by atom_pack

theorem safeTerm_vk {S : SafeSpec} (T : ExecTrace) (sk : DY.Bytes) :
    SafeTerm S T (Signature.vk sk) := by atom_pack

theorem safeTerm_sign {S : SafeSpec} (T : ExecTrace) (sk nonce msg : DY.Bytes) :
    SafeTerm S T (Signature.sign sk nonce msg) := by atom_pack

theorem safeTerm_spqrChainKey {S : SafeSpec} (T : ExecTrace) (k p i : DY.Bytes) :
    SafeTerm S T (Spqr.spqrChainKey k p i) := by atom_pack

theorem safeTerm_spqrSend_state {S : SafeSpec} {T : ExecTrace} {st coins : DY.Bytes}
    (hst : SafeTerm S T st) (hc : SafeTerm S T coins) : SafeTerm S T (Spqr.spqrSend st coins).1 :=
  .spqrSendState { st := st, coins := coins } hst hc

theorem safeTerm_spqrSend_key {S : SafeSpec} (T : ExecTrace) (st coins : DY.Bytes) :
    SafeTerm S T (Spqr.spqrSend st coins).2.1 := by
  rcases spqrSend_snd_fst_eq st coins with ⟨k, p, i, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact safeTerm_spqrChainKey T k p i
  · atom_pack

theorem safeTerm_spqrSend_msg {S : SafeSpec} (T : ExecTrace) (st coins : DY.Bytes) :
    SafeTerm S T (Spqr.spqrSend st coins).2.2 := by atom_pack

theorem safeTerm_spqrRecv_state {S : SafeSpec} {T : ExecTrace} {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r)
    (hst : SafeTerm S T st) (hmsg : SafeTerm S T msg) : SafeTerm S T r.1 := by
  rw [Spqr.spqrRecv_state st msg idx r hrecv]
  exact .spqrRecvState { st := st, msg := msg } hst hmsg

theorem safeTerm_spqrRecv_key {S : SafeSpec} {T : ExecTrace} {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r) : SafeTerm S T r.2 := by
  rcases spqrRecv_snd_eq hrecv with h | ⟨k, p, i, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact safeTerm_literal T _
  · exact safeTerm_spqrChainKey T k p i
  · atom_pack

theorem safeTerm_trHonestWireMsg {S : SafeSpec} {T : ExecTrace} {rk ct pqMsg : DY.Bytes}
    (ns pn : UInt32) (hrk : SafeTerm S T rk) (hct : SafeTerm S T ct) (hpq : SafeTerm S T pqMsg) :
    SafeTerm S T (trHonestWireMsg rk ns pn ct pqMsg) :=
  .trWireMsg
    { version := messageVersion, senderRatchetKey := rk, counter := ns,
      previousCounter := pn, ciphertext := ct, pqRatchet := pqMsg,
      encodingVariation := DY.TrWire.canonicalVariation } hrk hct hpq

theorem safeTerm_dh_of_ak {S : SafeSpec} {T : ExecTrace} {pk sk : DY.Bytes}
    (hpk : pk.AttackerKnows T) (hsk : sk.AttackerKnows T) : SafeTerm S T (DiffieHellman.dh pk sk) := by
  obtain ⟨pk', sk', h⟩ := dh_eq_pack pk sk
  rw [h]; exact .dh { pk := pk', sk := sk' } (S.dh_ak h.symm hpk hsk)

local macro "safe_inv" hx:ident ":" lhs:term "," rhs:term "," subF:term "," val:term : tactic =>
  `(tactic| (
    refine ⟨fun hs => ?_, $rhs⟩
    generalize $hx : $lhs = x at hs
    have hview : DY.Bytes.view? x $subF = some $val := by
      rw [← $hx]; exact DY.BytesView.view_pack _
    cases hs <;> first
      | (exfalso; simp_all)
      | (exfalso; erw [DY.BytesView.view?_pack_eq_none _ _] at hview; cases hview)
      | clear hview))

theorem safeTerm_concat_iff {S : SafeSpec} {T : ExecTrace} (l r : DY.Bytes) :
    SafeTerm S T (Concat.concat l r) ↔ SafeTerm S T l ∧ SafeTerm S T r := by
  safe_inv hx : (Concat.concat l r), (fun ⟨hl, hr⟩ => .concat hl hr),
    DY.Concat.Concat.SubF, { lhs := l, rhs := r }
  rename_i hl hr; rcases concat_inj hx with ⟨rfl, rfl⟩; exact ⟨hl, hr⟩

theorem safeTerm_kdfExtract_iff {S : SafeSpec} {T : ExecTrace} (s i : DY.Bytes) :
    SafeTerm S T (KdfExtract.kdfExtract s i) ↔ S.PKdf T s i := by
  safe_inv hx : (KdfExtract.kdfExtract s i), .kdfExtract,
    DY.KdfExtract.KdfExtract.SubF, { salt := s, ikm := i }
  rename_i h; rcases kdfExtract_inj hx with ⟨rfl, rfl⟩; exact h

theorem safeTerm_symEnc_iff {S : SafeSpec} {T : ExecTrace} (k iv m : DY.Bytes) :
    SafeTerm S T (SymEnc.symEnc k iv m) ↔ SafeTerm S T m := by
  safe_inv hx : (SymEnc.symEnc k iv m), .symEnc,
    DY.SymEnc.Enc.SubF, { key := k, iv := iv, msg := m }
  rename_i hm; rcases symEnc_inj hx with ⟨rfl, rfl, rfl⟩; exact hm

theorem safeTerm_trunc8_iff {S : SafeSpec} {T : ExecTrace} (inp : DY.Bytes) :
    SafeTerm S T (Trunc.trunc8 inp) ↔ S.PTrunc T inp := by
  safe_inv hx : (Trunc.trunc8 inp), .trunc8, DY.Trunc.Trunc8.SubF, { input := inp }
  rename_i h; obtain rfl := Trunc.trunc8_inj _ _ hx; exact h

theorem safeTerm_trWireMsg_iff {S : SafeSpec} {T : ExecTrace} (w : TrWire.TrWireMsg.SubF DY.Bytes) :
    SafeTerm S T w.pack ↔
      SafeTerm S T w.senderRatchetKey ∧ SafeTerm S T w.ciphertext ∧ SafeTerm S T w.pqRatchet := by
  safe_inv hx : w.pack, (fun ⟨h1, h2, h3⟩ => .trWireMsg w h1 h2 h3), DY.TrWire.TrWireMsg.SubF, w
  rename_i h1 h2 h3; obtain rfl := trWireMsg_pack_inj hx; exact ⟨h1, h2, h3⟩

theorem safeTerm_variant_iff {S : SafeSpec} {T : ExecTrace} (v : X25519.Variant.SubF DY.Bytes) :
    SafeTerm S T v.pack ↔ SafeTerm S T v.key := by
  safe_inv hx : v.pack, (.variant v), DY.X25519.Variant.SubF, v
  rename_i hk; obtain rfl := pack_inj hx; exact hk

theorem safeTerm_spqrInit_iff {S : SafeSpec} {T : ExecTrace} (x : Spqr.InitState.SubF DY.Bytes) :
    SafeTerm S T x.pack ↔ SafeTerm S T x.authKey ∧ SafeTerm S T x.params := by
  safe_inv hx : x.pack, (fun ⟨hk, hp⟩ => .spqrInit x hk hp), DY.Spqr.InitState.SubF, x
  rename_i hk hp; obtain rfl := pack_inj hx; exact ⟨hk, hp⟩

theorem safeTerm_spqrSendState_iff {S : SafeSpec} {T : ExecTrace} (x : Spqr.SendState.SubF DY.Bytes) :
    SafeTerm S T x.pack ↔ SafeTerm S T x.st ∧ SafeTerm S T x.coins := by
  safe_inv hx : x.pack, (fun ⟨hst, hc⟩ => .spqrSendState x hst hc), DY.Spqr.SendState.SubF, x
  rename_i hst hc; obtain rfl := pack_inj hx; exact ⟨hst, hc⟩

theorem safeTerm_spqrRecvState_iff {S : SafeSpec} {T : ExecTrace} (x : Spqr.RecvState.SubF DY.Bytes) :
    SafeTerm S T x.pack ↔ SafeTerm S T x.st ∧ SafeTerm S T x.msg := by
  safe_inv hx : x.pack, (fun ⟨hst, hm⟩ => .spqrRecvState x hst hm), DY.Spqr.RecvState.SubF, x
  rename_i hst hm; obtain rfl := pack_inj hx; exact ⟨hst, hm⟩

theorem safeTerm_dhPk_iff {S : SafeSpec} {T : ExecTrace} (sk : DY.Bytes) :
    SafeTerm S T (DiffieHellman.dhPk sk) ↔ SafeTerm S T sk ∧ S.PDhPk T sk := by
  safe_inv hx : (DiffieHellman.dhPk sk), (fun ⟨hsk, hp⟩ => .dhPk hsk hp),
    DY.DiffieHellman.DhPk.SubF, { sk := sk }
  rename_i hsk hp; obtain rfl := dhPk_inj hx; exact ⟨hsk, hp⟩

theorem safeTerm_dh_iff {S : SafeSpec} {T : ExecTrace} (d : DiffieHellman.Dh.SubF DY.Bytes) :
    SafeTerm S T d.pack ↔ S.PDh T d := by
  safe_inv hx : d.pack, (.dh d), DY.DiffieHellman.Dh.SubF, d
  rename_i h; obtain rfl := pack_inj hx; exact h

theorem safeTerm_kemPk_iff {S : SafeSpec} {T : ExecTrace} (sk : DY.Bytes) :
    SafeTerm S T (PQKem.kemPk sk) ↔ SafeTerm S T sk := by
  safe_inv hx : (PQKem.kemPk sk), .kemPk, DY.PQKem.Pk.SubF, { sk := sk }
  rename_i hsk; obtain rfl := kemPk_inj hx; exact hsk

theorem safeTerm_encap_iff {S : SafeSpec} {T : ExecTrace} (x : PQKem.Encap.SubF DY.Bytes) :
    SafeTerm S T x.pack ↔ S.PEncap T x := by
  safe_inv hx : x.pack, (.encap x), DY.PQKem.Encap.SubF, x
  rename_i h; obtain rfl := pack_inj hx; exact h

theorem safeTerm_kemSS_iff {S : SafeSpec} {T : ExecTrace} (x : PQKem.SharedSecret.SubF DY.Bytes) :
    SafeTerm S T x.pack ↔ S.PKemSS T x := by
  safe_inv hx : x.pack, (.kemSS x), DY.PQKem.SharedSecret.SubF, x
  rename_i h; obtain rfl := pack_inj hx; exact h

theorem safeTerm_rejKey_iff {S : SafeSpec} {T : ExecTrace} (sk ct : DY.Bytes) :
    SafeTerm S T (PQKem.kemRejKey sk ct) ↔ S.PRejKey T sk ct := by
  safe_inv hx : (PQKem.kemRejKey sk ct), .rejKey, DY.PQKem.RejKey.SubF, { sk := sk, cipher := ct }
  rename_i h
  have hinj : ({ sk := sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes) = _ := pack_inj hx
  injection hinj with h1 h2; subst h1 h2; exact h

theorem safeTerm_x25519Key {S : SafeSpec} {T : ExecTrace} {pk : DY.Bytes} (h : SafeTerm S T pk) :
    SafeTerm S T (X25519.normalizeX25519Key pk) := by
  unfold X25519.normalizeX25519Key; have hpack := DY.Bytes.pack_view? X25519.Variant.SubF pk
  rcases hv : pk.view? X25519.Variant.SubF with _ | x; · exact h
  rw [hv] at hpack; dsimp only at hpack; rw [← hpack] at h; exact (safeTerm_variant_iff x).mp h

theorem safeTerm_x25519TorsionVariant {S : SafeSpec} {T : ExecTrace} {key : DY.Bytes}
    (v : Fin 4) (t : Fin 8 := 0) (h : SafeTerm S T key) :
    SafeTerm S T (X25519.x25519TorsionVariant key v t) := by
  dsimp only [X25519.x25519TorsionVariant]; split
  · exact safeTerm_x25519Key h
  · exact .variant { key := X25519.normalizeX25519Key key, variation := v, torsion := t }
      (safeTerm_x25519Key h)

end SafeTermLemmas

theorem SafeTerm.mono {S : SafeSpec} {T T' : ExecTrace} {b : DY.Bytes}
    (h : SafeTerm S T b) (hle : T ≤ T') : SafeTerm S T' b := by
  induction h with
  | atom h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 =>
    exact .atom h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  | concat _ _ ih1 ih2 => exact .concat ih1 ih2
  | kdfExtract h => exact .kdfExtract (S.kdf_mono hle h)
  | symEnc _ ih => exact .symEnc ih
  | trunc8 h => exact .trunc8 (S.trunc_mono hle h)
  | trWireMsg x _ _ _ ih1 ih2 ih3 => exact .trWireMsg x ih1 ih2 ih3
  | variant x _ ih => exact .variant x ih
  | spqrInit x _ _ ih1 ih2 => exact .spqrInit x ih1 ih2
  | spqrSendState x _ _ ih1 ih2 => exact .spqrSendState x ih1 ih2
  | spqrRecvState x _ _ ih1 ih2 => exact .spqrRecvState x ih1 ih2
  | dhPk _ hp ih => exact .dhPk ih (S.dhPk_mono hle hp)
  | dh x hp => exact .dh x (S.dh_mono hle hp)
  | kemPk _ ih => exact .kemPk ih
  | encap x hp => exact .encap x (S.encap_mono hle hp)
  | kemSS x hp => exact .kemSS x (S.kemSS_mono hle hp)
  | rejKey hp => exact .rejKey (S.rejKey_mono hle hp)

theorem safeTerm_safeAGOps (S : SafeSpec) (T : ExecTrace) : SafeAGOps T (SafeTerm S T) where
  lit := safeTerm_literal T
  concat := .concat
  concat_inv h := (safeTerm_concat_iff _ _).mp h
  dhPk hsk hs := .dhPk hs (S.dhPk_ak hsk)
  dh hpk hsk := safeTerm_dh_of_ak hpk hsk
  kdfExtract hs hi _ _ := .kdfExtract (S.kdf_ak hs hi)
  symEnc := .symEnc
  symEnc_inv h := (safeTerm_symEnc_iff _ _ _).mp h
  trunc8 hm := .trunc8 (S.trunc_ak hm)
  x25519Variant v t h := safeTerm_x25519TorsionVariant v t h
  variant_inv v h := (safeTerm_variant_iff v).mp h
  kemPk := .kemPk
  kemEncap_fst pk e hpk he := .encap { pk := pk, entropy := e } (S.encap_ak hpk he)
  kemEncap_snd pk e hpk he := .kemSS { pk := pk, entropy := e } (S.kemSS_ak hpk he)
  kemDecap sk ct _ _ _ _ hct hdec := by
    obtain ⟨e, hct_eq, rfl⟩ := kemDecap_eq_some_iff.mp hdec
    rw [hct_eq] at hct
    exact .kemSS { pk := PQKem.kemPk sk, entropy := e }
      (S.kemDecap_ok ((safeTerm_encap_iff { pk := PQKem.kemPk sk, entropy := e }).mp hct))
  kemRejKey sk ct hsk hct := .rejKey (S.rejKey_ak hsk hct)
  vk := safeTerm_vk T
  sign := safeTerm_sign T
  spqrInit := .spqrInit
  spqrChainKey := safeTerm_spqrChainKey T
  spqrSend_state := safeTerm_spqrSend_state
  spqrSend_key := safeTerm_spqrSend_key T
  spqrSend_msg := safeTerm_spqrSend_msg T
  spqrRecv_state := safeTerm_spqrRecv_state
  spqrRecv_key := safeTerm_spqrRecv_key
  spqrInit_inv s h := (safeTerm_spqrInit_iff s).mp h
  spqrSendState_inv s h := (safeTerm_spqrSendState_iff s).mp h
  spqrRecvState_inv s h := (safeTerm_spqrRecvState_iff s).mp h
  trWireMsg := .trWireMsg
  trWireMsg_inv w h := (safeTerm_trWireMsg_iff w).mp h

theorem attackerKnows_imp_safeTerm {S : SafeSpec} {T : ExecTrace}
    (hbase : ∀ b : DY.Bytes, T.BaseAttackerKnows b → SafeTerm S T b)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : SafeTerm S T b :=
  attackerKnows_imp_of_safeAGOps (safeTerm_safeAGOps S T) hbase hAK

theorem parseTrSignalMsg_pqRatchet_safeTerm {S : SafeSpec} {T : ExecTrace} {t : DY.Bytes}
    {msg : TRSignalMsg} (ht : SafeTerm S T t) (hparse : parseTrSignalMsg t = some msg) :
    SafeTerm S T msg.pqRatchet := by
  unfold parseTrSignalMsg at hparse
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hparse
  rcases hparse with ⟨⟨wire, mac⟩, hsplit, x, hx, rfl⟩; dsimp only at hx ⊢
  rw [← Concat.concat_split t (t.length - Trunc.trunc8Length) wire mac hsplit] at ht
  have hwire : SafeTerm S T wire := ((safeTerm_concat_iff wire mac).mp ht).1
  rw [TrWire.trWireMsg_of_fields? hx] at hwire; exact ((safeTerm_trWireMsg_iff x).mp hwire).2.2

/-! ## Parametric trace invariant `SafeInv` and 23-transition reachability -/

/-- Trace-level invariant pairing `SafeTerm S tr` on base attacker knowledge and stored SPQR states. -/
structure SafeInv (S : SafeSpec) (tr : ExecTrace) : Prop where
  baseSafe : ∀ b, tr.BaseAttackerKnows b → SafeTerm S tr b
  spqrSafe : ∀ me st idx, TRStoredAt tr me st idx → SafeTerm S tr st.spqr

theorem safeInv_nil (S : SafeSpec) : SafeInv S Trace.nil :=
  { baseSafe := fun b h => False.elim (DY.Trace.BaseAttackerKnows_eq_1 b ▸ h)
    spqrSafe := fun _ _ _ h => by
      unfold TRStoredAt at h; rw [Trace.at?_eq_some] at h
      exact False.elim (DY.Trace.nil_length_not_lt _ h.1) }

theorem SafeInv.of_attackerKnows {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr)
    {b : DY.Bytes} (hk : b.AttackerKnows tr) : SafeTerm S tr b :=
  attackerKnows_imp_safeTerm hc.baseSafe hk

private theorem SafeInv.append_inert {S : SafeSpec} {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (hc : SafeInv S tr) (e : E)
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → tr.BaseAttackerKnows b)
    (htr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = none) :
    SafeInv S (tr.append e) :=
  ⟨fun b hb => (hc.baseSafe b (hbase b hb)).mono (Trace.append_le tr e),
   fun me st idx hst => (hc.spqrSafe me st idx (trStoredAt_append_other htr hst)).mono (Trace.append_le tr e)⟩

theorem SafeInv.append_rnd {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr) (n : Nat) :
    SafeInv S (tr.append (RndE n)) :=
  hc.append_inert _ (fun b => (Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_rnd tr n b).mp) rfl

theorem SafeInv.append_ev {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr) (ev : PQXDHEvent) :
    SafeInv S (tr.append (EvE ev)) :=
  hc.append_inert _ (fun b => (Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_pqEv tr ev b).mp) rfl

theorem SafeInv.append_trEv {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr) (ev : TREvent) :
    SafeInv S (tr.append (TREvE ev)) :=
  hc.append_inert _ (fun b => (Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trEv tr ev b).mp) rfl

theorem SafeInv.append_cEv {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr) (ev : ComposedEvent) :
    SafeInv S (tr.append (CEvE ev)) :=
  hc.append_inert _ (fun b => (Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_cEv tr ev b).mp) rfl

theorem SafeInv.append_st {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr)
    (me : Participant) (st : PQXDHState) : SafeInv S (tr.append (StE me st)) :=
  hc.append_inert _ (fun b => (Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_pqSt tr me st b).mp) rfl

theorem SafeInv.append_net {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr) {msg : DY.Bytes}
    (hmsg : SafeTerm S (tr.append (NetE msg)) msg) : SafeInv S (tr.append (NetE msg)) := by
  have hle := Trace.append_le tr (NetE msg)
  refine ⟨fun b hb => ?_, fun me st idx hst =>
    (hc.spqrSafe me st idx (trStoredAt_append_other rfl hst)).mono hle⟩
  rcases (Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net tr msg b).mp hb with rfl | hb' <;>
    [exact hmsg; exact (hc.baseSafe b hb').mono hle]

theorem SafeInv.append_net_of_safe {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr) {msg : DY.Bytes}
    (hmsg : SafeTerm S tr msg) : SafeInv S (tr.append (NetE msg)) :=
  hc.append_net (hmsg.mono (Trace.append_le tr (NetE msg)))

theorem SafeInv.append_net_rnd {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr) (t n : Nat) :
    SafeInv S (tr.append (NetE (rnd t n))) :=
  hc.append_net (safeTerm_random _ { timestamp := t, size := n })

theorem SafeInv.append_trSt {S : SafeSpec} {tr : ExecTrace} (hc : SafeInv S tr)
    {me : Participant} {st : TRState} (hspqr : SafeTerm S tr st.spqr) :
    SafeInv S (tr.append (TRStE me st)) := by
  have hle := Trace.append_le tr (TRStE me st)
  refine ⟨fun b hb => (hc.baseSafe b
      ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_trSt tr me st b).mp hb)).mono hle,
    fun me' st' idx hst => ?_⟩
  rcases Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.trStoredAt_append_same hst with ⟨_, hst'⟩ | ⟨_, _, rfl⟩
  · exact (hc.spqrSafe me' st' idx hst').mono hle
  · exact hspqr.mono hle

theorem SafeInv.logSkippedKeys_preserves {S : SafeSpec} (s : SessionInfo) (pk : DY.Bytes)
    (rIdx src k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace) (hc : SafeInv S tr) :
    SafeInv S ((logSkippedKeys s pk rIdx src ck n k).run tr).2.val :=
  StepWP.logSkippedKeys_preserves (P := fun _ _ => True)
    (fun _ h => h) (fun h => h) (fun _ hI => hI.append_trEv _)
    s pk rIdx src k ck n tr trivial hc

abbrev EncryptMacObl (S : SafeSpec) : Prop :=
  ∀ {tr tr3 tr6 tr7 : ExecTrace} {me : Participant} {stateIdx coinsLen : Nat}
    {st : TRState} {pqSalt m coins wire mac : DY.Bytes},
    SpqrInv tr → TRStoredAt tr me st stateIdx →
    tr ≤ tr3 → tr3 ≤ tr6 → tr6 ≤ tr7 →
    tr7 = tr6.append (NetE (Concat.concat wire mac)) →
    pqSalt.AttackerKnows tr3 →
    wire = trHonestWireMsg (DiffieHellman.dhPk st.dhs) st.ns st.pn
      (SymEnc.symEnc (trMsgKeys pqSalt (kdfCk st.cks).2).cipherKey (trMsgKeys pqSalt (kdfCk st.cks).2).iv m)
      (Spqr.spqrSend st.spqr coins).2.2 →
    mac = computeMac (trMsgKeys pqSalt (kdfCk st.cks).2).macKey st.myIk st.peerIk wire →
    coins = rnd (tr.length + 1) coinsLen →
    SafeTerm S tr7 mac

abbrev AliceCtObl (S : SafeSpec) : Prop :=
  ∀ {tr tr6 : ExecTrace} {a b : Participant} {ikA ikB spk pqpk : DY.Bytes}
    {opk : Option DY.Bytes} {ek ct : DY.Bytes} {keys : HandshakeKeys},
    tr6.EventLoggedAt (PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) (tr.length + 5) →
    ct = ({ pk := pqpk, entropy := rnd (tr.length + 1) 32 } : PQKem.Encap.SubF DY.Bytes).pack →
    SafeTerm S tr6 ct

/-- Predicate-specific reachability obligations for `safeInv_of_reachable`. -/
structure SafeReachSpec (S : SafeSpec) : Prop where
  dhPk_rand : ∀ (T : ExecTrace) (t : Nat), S.PDhPk T (rnd t 32) := by intros; trivial
  alice_ct : AliceCtObl S := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ hct; rw [hct]; exact .encap _ trivial
  pqxdh_pqr : ∀ (T : ExecTrace) (ikm : DY.Bytes), SafeTerm S T (pqxdhKdf ikm).pqr
  encrypt_mac : EncryptMacObl S
  expose_rk : ∀ {tr tr1 : ExecTrace} {me : Participant} {stateIdx : Nat} {st : TRState},
      SpqrInv tr → TRStoredAt tr me st stateIdx → tr ≤ tr1 → SafeTerm S tr1 st.rk
  expose_cks : ∀ {tr tr1 : ExecTrace} {me : Participant} {stateIdx : Nat} {st : TRState},
      SpqrInv tr → TRStoredAt tr me st stateIdx → tr ≤ tr1 → SafeTerm S tr1 st.cks
  expose_ckr : ∀ {tr tr1 : ExecTrace} {me : Participant} {stateIdx : Nat} {st : TRState} {c : RecvChain},
      SpqrInv tr → TRStoredAt tr me st stateIdx → c ∈ st.recv → tr ≤ tr1 → SafeTerm S tr1 c.chainKey
  expose_skipped : ∀ {tr tr1 : ExecTrace} {s : SessionInfo} {pk seed : DY.Bytes}
      {n : UInt32} {rIdx src skippedKeyEventIdx : Nat},
      SpqrInv tr →
      tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) skippedKeyEventIdx →
      tr ≤ tr1 → SafeTerm S tr1 seed

/-- Build a `SafeReachSpec` from trace-indexed KDF-output safety rules (covering both
`ofTrueKdf` and provenance-carrying invariants like `MacKdfSafeTR`, `CkSafeTR`, `KdfProvNon01`). -/
theorem SafeReachSpec.ofKdfRules {S : SafeSpec}
    (hpqxdh_pqr : ∀ T ikm, SafeTerm S T (pqxdhKdf ikm).pqr)
    (hrk : ∀ {T me st idx r p s}, TRStoredAt T me st idx → st.rk = (createChain r p s).1 →
      SafeTerm S T (createChain r p s).1)
    (hcks0 : ∀ {T me st idx r p s}, TRStoredAt T me st idx →
      (st.cks = (createChain r p s).2 ∨ ∃ c ∈ st.recv, c.chainKey = (createChain r p s).2) →
      SafeTerm S T (createChain r p s).2)
    (hpqck : ∀ {T me st idx ikm}, TRStoredAt T me st idx →
      (∃ c ∈ st.recv, c.chainKey = (pqxdhKdf ikm).ck) → SafeTerm S T (pqxdhKdf ikm).ck)
    (hck_step : ∀ {T me st idx c}, TRStoredAt T me st idx →
      (st.cks = (kdfCk c).1 ∨ ∃ rc ∈ st.recv, rc.chainKey = (kdfCk c).1) →
      SafeTerm S T (kdfCk c).1)
    (hskip : ∀ {T s pk n rIdx src idx c},
      T.EventLoggedAt (TREvent.SkippedKeyStored s pk n (kdfCk c).2 rIdx src) idx →
      SafeTerm S T (kdfCk c).2)
    (hencrypt_mac : EncryptMacObl S)
    (hdhPk_rand : ∀ (T : ExecTrace) (t : Nat), S.PDhPk T (rnd t 32) := by intros; trivial)
    (halice_ct : AliceCtObl S := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ hct; rw [hct]; exact .encap _ trivial) :
    SafeReachSpec S where
  dhPk_rand := hdhPk_rand
  alice_ct := halice_ct
  pqxdh_pqr := hpqxdh_pqr
  encrypt_mac := hencrypt_mac
  expose_rk hinv hst hle := by
    obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, hrk'⟩, _, _⟩ := hinv.trStOK _ _ _ hst
    exact hrk' ▸ hrk (hst.mono hle) hrk'
  expose_cks hinv hst hle := by
    obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, n, _, hcks⟩, _⟩ := hinv.trStOK _ _ _ hst
    cases n with
    | zero => exact hcks ▸ hcks0 (hst.mono hle) (.inl hcks)
    | succ n =>
      rw [Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_succ_eq_kdfCk_fst] at hcks
      exact hcks ▸ hck_step (hst.mono hle) (.inl hcks)
  expose_ckr hinv hst hmem hle := by
    obtain ⟨_, _, _, hkeys, _, _, _, _, _, hrecv⟩ := hinv.trStOK _ _ _ hst
    obtain ⟨ikm, hikm⟩ := Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hkeys
    rcases hrecv _ hmem with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨_, _, _, n, _, hck⟩
    · rw [hikm] at hck; exact hck ▸ hpqck (hst.mono hle) ⟨_, hmem, hck⟩
    · rw [hikm, Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_succ_eq_kdfCk_fst] at hck
      exact hck ▸ hck_step (hst.mono hle) (.inr ⟨_, hmem, hck⟩)
    · cases n with
      | zero => exact hck ▸ hcks0 (hst.mono hle) (.inr ⟨_, hmem, hck⟩)
      | succ n =>
        rw [Symbolic.Swarm.COMPOSED.CompTermAlgebra.chainKeyAt_succ_eq_kdfCk_fst] at hck
        exact hck ▸ hck_step (hst.mono hle) (.inr ⟨_, hmem, hck⟩)
  expose_skipped := fun {_ _ _ _ seed _ _ _ _} hinv hev hle => by
    obtain ⟨_, _, _, _, hseed⟩ := hinv.skipOK _ _ _ _ _ _ _ hev
    have ⟨c, hc⟩ : ∃ c, seed = (kdfCk c).2 := by
      rcases hseed with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
    subst hc; exact hskip (Symbolic.Swarm.COMPOSED.CompInv.evAt_mono hle hev)

/-- Build a `SafeReachSpec` when `S.PKdf` holds universally (e.g. `TruncSafeStrong`, `DhSafe`, `TruncSafeGen`). -/
theorem SafeReachSpec.ofTrueKdf {S : SafeSpec} (hkdf_all : ∀ T s i, S.PKdf T s i)
    (hdhPk_rand : ∀ (T : ExecTrace) (t : Nat), S.PDhPk T (rnd t 32) := by intros; trivial)
    (hencrypt_mac : EncryptMacObl S)
    (halice_ct : AliceCtObl S := by intro _ _ _ _ _ _ _ _ _ _ _ _ _ hct; rw [hct]; exact .encap _ trivial) :
    SafeReachSpec S :=
  ofKdfRules (fun T _ => .kdfExtract (hkdf_all T _ _)) (fun _ _ => .kdfExtract (hkdf_all _ _ _))
    (fun _ _ => .kdfExtract (hkdf_all _ _ _)) (fun _ _ => .kdfExtract (hkdf_all _ _ _))
    (fun _ _ => .kdfExtract (hkdf_all _ _ _)) (fun _ => .kdfExtract (hkdf_all _ _ _))
    hencrypt_mac hdhPk_rand halice_ct

private theorem safeInv_preserves_aliceStart {S : SafeSpec} (R : SafeReachSpec S)
    (a b : Participant) (idStateIdx regIdxB : Nat) (bh : BundleHandles)
    (tr : ExecTrace) (hc : SafeInv S tr) :
    SafeInv S ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val := by
  refine preserves_aliceStart_at a b idStateIdx regIdxB bh hc (hc.append_rnd 32)
    fun ikA ikB _ spk pqpk opk _ _ _ _ _ _ _ _ => ?_
  let hs := aliceOut tr ikA ikB spk pqpk opk
  let tr3 := ((tr.append (RndE 32)).append (RndE 32)).append (RndE 32)
  let tr4 := tr3.append (NetE hs.ek)
  let tr5 := tr4.append (NetE hs.ct)
  let tr6 := tr5.append (EvE (.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys))
  have hc4 : SafeInv S tr4 := (((hc.append_rnd 32).append_rnd 32).append_rnd 32).append_net_of_safe
    (.dhPk (safeTerm_random _ _) (R.dhPk_rand _ _))
  have hle46 : tr4 ≤ tr6 := Trace.le_trans tr4 tr5 tr6 (Trace.append_le tr4 _) (Trace.append_le tr5 _)
  have hlen5 : tr5.length = tr.length + 5 := by
    simp only [tr5, tr4, tr3, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have had6 : tr6.EventLoggedAt
      (PQXDHEvent.AliceDone a b hs.ikA hs.ikB hs.spk hs.pqpk hs.opk hs.ek hs.ct hs.keys)
      (tr.length + 5) := by
    rw [DY.Trace.EventLoggedAt_eq_1, ← hlen5]; exact Symbolic.Swarm.COMPOSED.CompPresPQXDH.at?_append_eq tr5 _
  have hct6 : SafeTerm S tr6 hs.ct := R.alice_ct had6 rfl
  have hc6 : SafeInv S tr6 :=
    { baseSafe := fun x hx =>
        ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_net tr4 hs.ct x).mp
          ((Symbolic.Swarm.COMPOSED.CompTrace.baseAttackerKnows_append_pqEv tr5 _ x).mp hx)).elim
          (· ▸ hct6) (fun hx4 => (hc4.baseSafe x hx4).mono hle46)
      spqrSafe := fun me st idx hst =>
        (hc4.spqrSafe me st idx (trStoredAt_append_other rfl (trStoredAt_append_other rfl hst))).mono hle46 }
  exact ((hc6.append_trEv _).append_cEv _).append_trSt
    (.spqrInit { authKey := hs.keys.pqr, params := spqrA2B }
      (by dsimp [hs, aliceOut, DY.Libsignal.PQXDH.aliceAgreement]; exact R.pqxdh_pqr _ _)
      (safeTerm_literal _ _))

private theorem safeInv_preserves_bobStart {S : SafeSpec} (R : SafeReachSpec S)
    (b a : Participant) (kh : BobKeyHandles) (regIdxA : Nat)
    (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqrMsgIdx : UInt32)
    (tr : ExecTrace) (hc : SafeInv S tr) :
    SafeInv S ((bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).run tr).2.val :=
  preserves_bobStart_at b a kh regIdxA mh pqIdx spqrMsgIdx hc
    (·.append_rnd 32)
    (fun _ _ _ _ hSpqr h => h.append_net_of_safe (safeTerm_spqrRecv_key hSpqr))
    (fun _ ev h => h.append_ev ev) (fun _ ev _ h => h.append_trEv ev)
    (fun _ ev h => h.append_cEv ev)
    fun _ _ _ _ _ _ _ keys raw msg _ _ spqr' _ _ _ _ _ hbob hraw_ak hparse _ hSpqr _
      _ _ _ _ hle04 hle47 _ hc4 =>
      ⟨SafeInv.logSkippedKeys_preserves _ _ _ _ _ _ _ _ hc4, fun hc7 => by
        have hkeys_eq := bobAgreement_eq_pqxdhKdf hbob
        have hpq := parseTrSignalMsg_pqRatchet_safeTerm (hc.of_attackerKnows hraw_ak) hparse
        have hspqr0 : SafeTerm S tr spqr' := safeTerm_spqrRecv_state hSpqr
          (.spqrInit { authKey := keys.pqr, params := spqrB2A }
            (by rw [hkeys_eq]; exact R.pqxdh_pqr tr _) (safeTerm_literal _ _)) hpq
        exact hc7.append_trSt (hspqr0.mono (Trace.le_trans _ _ _ hle04 hle47))⟩

private theorem safeInv_preserves_messageEncrypt {S : SafeSpec} (R : SafeReachSpec S)
    (me : Participant) (stateIdx coinsLen pqIdx : Nat) (tr : ExecTrace)
    (hinv : SpqrInv tr) (hc : SafeInv S tr) :
    SafeInv S ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val :=
  preserves_messageEncrypt_at me stateIdx coinsLen pqIdx hc
    (fun _ n h => h.append_rnd n)
    (fun st coins _ h => h.append_net_of_safe (safeTerm_spqrSend_key _ st.spqr coins))
    (fun _ ev _ h => h.append_trEv ev)
    fun st pqSalt hst hpq_ak3 hle03 hle35 hc5 => by
      obtain ⟨_, _, _, _, _, hdhs, _, _, _, _⟩ := hinv.trStOK me st stateIdx hst
      refine (hc5.append_trSt (safeTerm_spqrSend_state
        ((hc.spqrSafe me st stateIdx hst).mono (Trace.le_trans _ _ _ hle03 hle35))
        (safeTerm_random _ _))).append_net (.concat (safeTerm_trHonestWireMsg st.ns st.pn
          (by rcases hdhs with ⟨_, hdhs_eq, _⟩ | ⟨_, _, hdhs_eq, _, _⟩ <;> rw [hdhs_eq] <;>
                exact .dhPk (safeTerm_random _ _) (R.dhPk_rand _ _))
          (.symEnc (safeTerm_random _ _)) (safeTerm_spqrSend_msg _ st.spqr _))
        (R.encrypt_mac hinv hst hle03 (Trace.le_trans _ _ _ hle35 (Trace.append_le _ _))
          (Trace.append_le _ _) rfl hpq_ak3 rfl rfl
          (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; rfl)))

private theorem safeInv_preserves_exposeKey {S : SafeSpec} (R : SafeReachSpec S)
    (me : Participant) (stateIdx : Nat) (k : KeyComponent) (tr : ExecTrace)
    (hinv : SpqrInv tr) (hc : SafeInv S tr) :
    SafeInv S ((DY.Libsignal.TripleRatchet.exposeKey me stateIdx k).run tr).2.val :=
  CompStep.step_exposeKey me stateIdx k hc
    (fun _ hst => (hc.append_trEv _).append_net_of_safe (R.expose_rk hinv hst (Trace.append_le _ _)))
    (fun st hst => by
      obtain ⟨_, _, _, _, _, hdhs, _, _, _, _⟩ := hinv.trStOK me st stateIdx hst
      rcases hdhs with ⟨_, h, _⟩ | ⟨_, _, h, _, _⟩ <;> exact h ▸ (hc.append_trEv _).append_net_rnd _ 32)
    (fun _ hst => (hc.append_trEv _).append_net_of_safe (R.expose_cks hinv hst (Trace.append_le _ _)))
    (fun _ _ _ hst hfind => (hc.append_trEv _).append_net_of_safe
      (R.expose_ckr hinv hst (Symbolic.Swarm.COMPOSED.CompPresTRExp.findRecvChain_mem hfind)
        (Trace.append_le _ _)))

/-- Master 23-transition reachability proof for `SafeInv S` from a `SafeReachSpec S`. -/
theorem safeInv_of_reachable {S : SafeSpec} (R : SafeReachSpec S) {tr : ExecTrace}
    (hr : tr.Reachable reachability) : SafeInv S tr := by
  induction hr with
  | Base => exact safeInv_nil S
  | @Step tr_prev input hPre hReachPre hc =>
    have hinv : SpqrInv _ := spqrInv_of_reachable _ hReachPre
    rcases input with ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, _⟩, inp⟩
    · change DY.Bytes at inp; change SafeInv S ((Network.sendMessage inp).run _).2.val
      rw [run_sendMessage_snd]; exact hc.append_net_of_safe (hc.of_attackerKnows hPre)
    · exact CompStep.step_registerIdentity inp hc
        (((((hc.append_rnd 32).append_ev _).append_net_of_safe
          (.dhPk (safeTerm_random _ _) (R.dhPk_rand _ _))).append_net_of_safe
          (safeTerm_vk _ _)).append_st inp _)
    · rcases inp with ⟨p, skIdx⟩
      exact CompStepWP.preserves_registerCorruptIdentity
        (fun _ _ _ _ h => h.append_ev _) (fun _ _ _ h => h.append_ev _) p skIdx _ hc
    · rcases inp with ⟨b, idStateIdx⟩
      exact CompStep.step_genSignedPrekey b idStateIdx hc fun _ _ =>
        (((((hc.append_rnd 32).append_rnd 64).append_ev _).append_st b _).append_net_of_safe
          (.dhPk (safeTerm_random _ _) (R.dhPk_rand _ _))).append_net_of_safe (safeTerm_sign _ _ _ _)
    · rcases inp with ⟨b, idStateIdx⟩
      exact CompStep.step_genPQPrekey b idStateIdx hc fun _ _ =>
        (((((hc.append_rnd 64).append_rnd 64).append_ev _).append_st b _).append_net_of_safe
          (.kemPk (safeTerm_random _ _))).append_net_of_safe (safeTerm_sign _ _ _ _)
    · exact CompStep.step_genOneTimePrekey inp
        ((((hc.append_rnd 32).append_ev _).append_st inp _).append_net_of_safe
          (.dhPk (safeTerm_random _ _) (R.dhPk_rand _ _)))
    · rcases inp with ⟨a, b, idStateIdx, regIdxB, bh⟩
      exact safeInv_preserves_aliceStart R a b idStateIdx regIdxB bh _ hc
    · rcases inp with ⟨b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx⟩
      exact safeInv_preserves_bobStart R b a kh regIdxA mh pqIdx spqrMsgIdx _ hc
    · rcases inp with ⟨me, stateIdx, coinsLen, pqIdx⟩
      exact safeInv_preserves_messageEncrypt R me stateIdx coinsLen pqIdx _ hinv hc
    · rcases inp with ⟨me, stateIdx⟩
      exact CompStepWP.preserves_messageEncryptAbort (fun _ n h => h.append_rnd n) me stateIdx _ hc
    · rcases inp with ⟨me, stateIdx, msgIdx, pqIdx, spqrMsgIdx⟩
      exact preserves_messageDecrypt_at me stateIdx msgIdx pqIdx spqrMsgIdx hc
        (·.append_rnd 32)
        (fun _ _ _ _ _ hSpqr h => h.append_net_of_safe (safeTerm_spqrRecv_key hSpqr))
        (fun _ ev _ h => h.append_trEv ev)
        fun st0 st _ _ _ msg _ spqr' _ _ _ _ _ hst0 hraw_ak hparse hspec _ hSpqr _
          hle_t _ _ hle_t7 _ hc_t =>
          ⟨SafeInv.logSkippedKeys_preserves _ _ _ _ _ _ _ _ hc_t, fun hc7 => by
            have hspqr_eq : st.spqr = st0.spqr := by rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
            have hspqr0 := safeTerm_spqrRecv_state hSpqr
              (hspqr_eq ▸ hc.spqrSafe me st0 stateIdx hst0)
              (parseTrSignalMsg_pqRatchet_safeTerm (hc.of_attackerKnows hraw_ak) hparse)
            exact hc7.append_trSt (hspqr0.mono (Trace.le_trans _ _ _ hle_t hle_t7))⟩
    · rcases inp with ⟨me, stateIdx, msgIdx, skippedKeyEventIdx, pqIdx, spqrMsgIdx⟩
      exact preserves_messageDecryptSkipped_at me stateIdx msgIdx skippedKeyEventIdx pqIdx spqrMsgIdx hc
        (fun _ _ _ _ hSpqr h => h.append_net_of_safe (safeTerm_spqrRecv_key hSpqr))
        (fun _ ev _ h => h.append_trEv ev)
        fun st _ msg _ _ _ _ _ spqr' _ _ _ hst hraw_ak hparse hSpqr hle04 hc4 =>
          hc4.append_trSt ((safeTerm_spqrRecv_state hSpqr (hc.spqrSafe me st stateIdx hst)
            (parseTrSignalMsg_pqRatchet_safeTerm (hc.of_attackerKnows hraw_ak) hparse)).mono hle04)
    · rcases inp with ⟨me, stateIdx, k⟩
      exact safeInv_preserves_exposeKey R me stateIdx k _ hinv hc
    · rcases inp with ⟨me, stateIdx⟩
      exact CompStep.step_exposeSpqr me stateIdx hc fun st hst =>
        (hc.append_trEv _).append_net_of_safe ((hc.spqrSafe me st stateIdx hst).mono (Trace.append_le _ _))
    · exact CompStep.step_exposeSkipped inp hc fun _ _ _ _ _ _ hev =>
        (hc.append_trEv _).append_net_of_safe (R.expose_skipped hinv hev (Trace.append_le _ _))
    · exact CompStep.step_compromiseIK inp.1 inp.2 hc fun sk hst => by
        obtain ⟨t, rfl, _⟩ := hinv.stOK inp.1 { kind := .identity, sk } inp.2 hst
        exact (hc.append_ev _).append_net_rnd t 32
    · exact CompStep.step_compromiseSPK inp.1 inp.2 hc fun sk hst => by
        obtain ⟨t, rfl, _⟩ := hinv.stOK inp.1 { kind := .signedPrekey, sk } inp.2 hst
        exact (hc.append_ev _).append_net_rnd t 32
    · exact CompStep.step_compromisePQSPK inp.1 inp.2 hc fun sk hst => by
        obtain ⟨t, rfl, _⟩ := hinv.stOK inp.1 { kind := .pqPrekey, sk } inp.2 hst
        exact (hc.append_ev _).append_net_rnd t 64
    · exact CompStep.step_compromiseOPK inp.1 inp.2 hc fun sk hst _ => by
        obtain ⟨t, rfl, _⟩ := hinv.stOK inp.1 { kind := .oneTimePrekey, sk } inp.2 hst
        exact (hc.append_ev _).append_net_rnd t 32
    · exact CompStepWP.preserves_breakDH (fun _ h => h.append_ev _) _ hc
    · exact CompStepWP.preserves_breakKEM (fun _ h => h.append_ev _) _ hc
    · exact CompStep.step_invertDH inp hc fun pk sk _ _ hpk hdh =>
        hc.append_net_of_safe
          ((safeTerm_dhPk_iff sk).mp (dhSkOf_eq_some hdh ▸ safeTerm_x25519Key (hc.of_attackerKnows hpk))).1
    · exact CompStep.step_invertKEM inp hc fun pk sk _ _ hpk hkem =>
        hc.append_net_of_safe ((safeTerm_kemPk_iff sk).mp (kemPkInvert_eq_some hkem ▸ hc.of_attackerKnows hpk))
    · omega

theorem safeTerm_of_attackerKnows_reachable {S : SafeSpec} (R : SafeReachSpec S) {T : ExecTrace}
    (hT : T.Reachable reachability) {b : DY.Bytes} (hAK : b.AttackerKnows T) : SafeTerm S T b :=
  (safeInv_of_reachable R hT).of_attackerKnows hAK

end Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
