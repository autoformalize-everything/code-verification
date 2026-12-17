/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.GammaBridge -- proof-setup: allow-public-import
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
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Init.Data.String.Defs
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.X25519 -- shake: keep
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeIdInv
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv

/-!
# Root-Key KDF Safety and Stored Root-Key Tree Invariant

Defines the root-key tree `RkTree` and the KDF safety predicate `KdfRkSafe` over
`DY.Libsignal.Composed`, and proves `JRk_reachable` and `kdfRkSafe_of_attackerKnows_reachable` on
all reachable traces.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY DY.Comparse DY.DiffieHellman DY.Libsignal.TripleRatchet
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.PQXDH (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles
  pqxdhKdf pqxdhIkm pqxdhLabel registerIdentity registerCorruptIdentity genSignedPrekey
  genPQPrekey genOneTimePrekey compromiseIK compromiseSPK compromisePQSPK compromiseOPK invertDH
  invertKEM)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompPresPQXDH (dhSkOf_eq_some kemPkInvert_eq_some)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE TRStE PQEvE TREvE CEvE TREntry TRStEntry
  TRStateStoredAt trStateStoredAt_mono trStateStoredAt_append_other trStateStoredAt_append_same
  eventLoggedAt_append_other eventLoggedAt_append_same)
open Symbolic.Proofs.DyWP.CompStepWP (preserves_registerCorruptIdentity
  preserves_messageEncryptAbort preserves_breakDH preserves_breakKEM)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep (step_registerIdentity step_genSignedPrekey
  step_genPQPrekey step_genOneTimePrekey step_exposeKey step_exposeSpqr step_exposeSkipped
  step_compromiseIK step_compromiseSPK step_compromisePQSPK step_compromiseOPK
  step_invertDH step_invertKEM)
open Symbolic.Swarm.COMPOSED.CompInv (SpqrInv spqrInv_of_reachable)
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase (spqrSend_snd_fst_eq spqrRecv_snd_eq
  dhPk_inj kemPk_inj symEnc_inj dh_eq_pack attackerKnows_imp_of_safeAGOps)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

private theorem recvSeed_eq_some_inv {st₀ : TRState} {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes}
    (hseed : recvSeed st₀ msg₀ = some mkSeed) :
    ∃ c b, recvChainFor st₀.toDRState msg₀.ratchetKey = some (c, b) ∧
      mkSeed = (kdfCk (chainKeyAt c.chainKey (msg₀.counter.toNat - c.index.toNat))).2 := by
  unfold recvSeed at hseed; split at hseed <;> [skip; cases hseed]
  rcases hrc : recvChainFor st₀.toDRState msg₀.ratchetKey with _ | ⟨c, b⟩ <;> rw [hrc] at hseed
  · cases hseed
  simp only [Option.map_eq_some_iff] at hseed; obtain ⟨⟨_, _⟩, hcmk, rfl⟩ := hseed
  unfold consumeMessageKey at hcmk
  split at hcmk <;> [cases hcmk; (split at hcmk <;> [cases hcmk; (split at hcmk <;> [cases hcmk; skip])])]
  cases hcmk; exact ⟨c, b, rfl, rfl⟩

theorem recvSeed_eq_of_findRecvChain_some {st₀ : TRState} {msg₀ : TRSignalMsg} {c : RecvChain}
    {mkSeed : DY.Bytes} (hfind : findRecvChain st₀.recv msg₀.ratchetKey = some c)
    (hseed : recvSeed st₀ msg₀ = some mkSeed) :
    c ∈ st₀.recv ∧ c.ratchetKey = msg₀.ratchetKey ∧
      mkSeed = (kdfCk (chainKeyAt c.chainKey (msg₀.counter.toNat - c.index.toNat))).2 := by
  obtain ⟨hmem, hrk_eq⟩ := mem_recv_of_findRecvChain_eq_some hfind
  obtain ⟨c₀, _, hrc, hmk⟩ := recvSeed_eq_some_inv hseed
  unfold recvChainFor at hrc
  have hfind' : findRecvChain st₀.toDRState.recv msg₀.ratchetKey = some c := hfind
  rw [hfind'] at hrc; cases hrc; exact ⟨hmem, hrk_eq, hmk⟩

theorem recvSeed_eq_of_findRecvChain_none {st₀ : TRState} {msg₀ : TRSignalMsg} {mkSeed : DY.Bytes}
    (hfind : findRecvChain st₀.recv msg₀.ratchetKey = none)
    (hseed : recvSeed st₀ msg₀ = some mkSeed) :
    mkSeed = (kdfCk (chainKeyAt (createChain st₀.rk msg₀.ratchetKey st₀.dhs).2
      msg₀.counter.toNat)).2 := by
  obtain ⟨c, _, hrc, hmk⟩ := recvSeed_eq_some_inv hseed
  unfold recvChainFor at hrc
  have hfind' : findRecvChain st₀.toDRState.recv msg₀.ratchetKey = none := hfind
  rw [hfind'] at hrc; dsimp only at hrc; split at hrc; · cases hrc
  cases hrc; simpa using hmk

theorem view?_dh_shape_eq_some_inv (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (u sh_pk sh_sk : DY.Bytes)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.Dh.SubF =
      some { pk := sh_pk, sk := sh_sk }) :
    ∃ pk₀ sk₀ : DY.Bytes,
      u = ({ pk := pk₀, sk := sk₀ } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack ∧
      (gamma' i S g pk₀).shape = sh_pk ∧ (gamma' i S g sk₀).shape = sh_sk :=
  Spine.view?_dhPack_shape_eq_some_inv_c i S g u sh_pk sh_sk h

theorem pack_inj_rk {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    {x₁ x₂ : SubF DY.Bytes} (h : BytesView.pack x₁ = BytesView.pack x₂) : x₁ = x₂ :=
  Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase.pack_inj h

theorem concat_inj_rk {l₁ r₁ l₂ r₂ : DY.Bytes}
    (h : Concat.concat l₁ r₁ = Concat.concat l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase.concat_inj h

theorem kdfExtract_inj_rk {s₁ i₁ s₂ i₂ : DY.Bytes}
    (h : KdfExtract.kdfExtract s₁ i₁ = KdfExtract.kdfExtract s₂ i₂) : s₁ = s₂ ∧ i₁ = i₂ :=
  Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase.kdfExtract_inj h

inductive KdfRkSafe (T : ExecTrace) : DY.Bytes → Prop
  | atom {b : DY.Bytes} : DY.Bytes.view? b DY.DiffieHellman.DhPk.SubF = none →
      DY.Bytes.view? b DY.DiffieHellman.Dh.SubF = none →
      DY.Bytes.view? b DY.Concat.Concat.SubF = none →
      DY.Bytes.view? b DY.KdfExtract.KdfExtract.SubF = none →
      DY.Bytes.view? b DY.SymEnc.Enc.SubF = none →
      DY.Bytes.view? b DY.TrWire.TrWireMsg.SubF = none →
      DY.Bytes.view? b DY.X25519.Variant.SubF = none →
      DY.Bytes.view? b DY.Spqr.InitState.SubF = none →
      DY.Bytes.view? b DY.Spqr.SendState.SubF = none →
      DY.Bytes.view? b DY.Spqr.RecvState.SubF = none →
      DY.Bytes.view? b DY.PQKem.Pk.SubF = none → KdfRkSafe T b
  | dhPk {sk : DY.Bytes} : KdfRkSafe T sk →
      ((∃ t, sk = randTerm t 32) ∨ sk.AttackerKnows T) → KdfRkSafe T (DiffieHellman.dhPk sk)
  | kemPk {sk : DY.Bytes} : KdfRkSafe T sk → KdfRkSafe T (PQKem.kemPk sk)
  | dh (x : DiffieHellman.Dh.SubF DY.Bytes) :
      (∃ p0 s0, x.pack = DiffieHellman.dh p0 s0 ∧ p0.AttackerKnows T ∧ s0.AttackerKnows T) →
      KdfRkSafe T x.pack
  | concat {l r : DY.Bytes} : KdfRkSafe T l → KdfRkSafe T r → KdfRkSafe T (Concat.concat l r)
  | kdfExtract_ak {s i : DY.Bytes} : s.AttackerKnows T → i.AttackerKnows T →
      KdfRkSafe T s → KdfRkSafe T i → KdfRkSafe T (KdfExtract.kdfExtract s i)
  | kdfExtract_01 {s : DY.Bytes} : KdfRkSafe T s → KdfRkSafe T (KdfExtract.kdfExtract s (litByte 0x01))
  | kdfExtract_02 {s : DY.Bytes} : KdfRkSafe T s → KdfRkSafe T (KdfExtract.kdfExtract s (litByte 0x02))
  | kdfExtract_rk {s i : DY.Bytes} : i = Concat.concat (lit "WhisperRatchet") (litByte 1) →
      (∃ p st idx, TRStateStoredAt p st idx T ∧ KdfExtract.kdfExtract s i = st.rk) →
      KdfRkSafe T (KdfExtract.kdfExtract s i)
  | kdfExtract_dhPk {s i : DY.Bytes} :
      (∃ p st0 idx t_a t_sk, TRStateStoredAt p st0 idx T ∧
        KdfExtract.kdfExtract s i = (createChain st0.rk (dhPk (randTerm t_a 32)) (randTerm t_sk 32)).2) →
      KdfRkSafe T (KdfExtract.kdfExtract s i)
  | kdfExtract_step {s i : DY.Bytes} :
      (∃ rk0 pk t_old t_new, t_old < t_new ∧
        ((∃ p st0 idx, TRStateStoredAt p st0 idx T ∧ rk0 = st0.rk) ∨
         ∃ ikm, rk0 = (pqxdhKdf ikm).rk) ∧
        KdfExtract.kdfExtract s i =
          (createChain (createChain rk0 pk (randTerm t_old 32)).1 pk (randTerm t_new 32)).2) →
      KdfRkSafe T (KdfExtract.kdfExtract s i)
  | kdfExtract_pqxdh23 {s i : DY.Bytes} :
      (∃ b1, i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 2)) ∨
        i = Concat.concat b1 (Concat.concat pqxdhLabel (litByte 3))) →
      KdfRkSafe T (KdfExtract.kdfExtract s i)
  | kdfExtract_alice {s i : DY.Bytes} :
      (∃ ikm pk sk, KdfExtract.kdfExtract s i = (createChain (pqxdhKdf ikm).rk pk sk).2) →
      KdfRkSafe T (KdfExtract.kdfExtract s i)
  | symEnc {k iv m : DY.Bytes} : KdfRkSafe T m → KdfRkSafe T (SymEnc.symEnc k iv m)
  | trWireMsg (x : TrWire.TrWireMsg.SubF DY.Bytes) :
      KdfRkSafe T x.senderRatchetKey → KdfRkSafe T x.ciphertext → KdfRkSafe T x.pqRatchet →
      KdfRkSafe T x.pack
  | variant (x : X25519.Variant.SubF DY.Bytes) : ¬(x.variation = 0 ∧ x.torsion = 0) →
      DY.Bytes.view? x.key DY.X25519.Variant.SubF = none → KdfRkSafe T x.key → KdfRkSafe T x.pack
  | spqrInit (x : Spqr.InitState.SubF DY.Bytes) :
      KdfRkSafe T x.authKey → KdfRkSafe T x.params → KdfRkSafe T x.pack
  | spqrSendState (x : Spqr.SendState.SubF DY.Bytes) :
      KdfRkSafe T x.st → KdfRkSafe T x.coins → KdfRkSafe T x.pack
  | spqrRecvState (x : Spqr.RecvState.SubF DY.Bytes) :
      KdfRkSafe T x.st → KdfRkSafe T x.msg → KdfRkSafe T x.pack

section UnsealedKdfRkLemmas
unseal DY.Bytes

local macro "atom_rk" : tactic =>
  `(tactic| (refine KdfRkSafe.atom ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact DY.BytesView.view?_pack_eq_none _ _))

local macro "rk_inv" hx:ident ":" lhs:term "," rhs:term "," subF:term "," val:term : tactic =>
  `(tactic| (
    refine ⟨fun hs => ?_, $rhs⟩
    generalize $hx : $lhs = x at hs
    have hview : DY.Bytes.view? x $subF = some $val := by
      rw [← $hx]; exact DY.BytesView.view_pack _
    cases hs <;> first
      | (exfalso; simp_all; done)
      | (exfalso; erw [DY.BytesView.view?_pack_eq_none _ _] at hview; cases hview; done)
      | clear hview))

private theorem kdfRkSafe_random (T : ExecTrace) (r : DY.Random.SubF DY.Bytes) :
    KdfRkSafe T (DY.Random.Random.pack r) := by atom_rk

private theorem kdfRkSafe_literal (T : ExecTrace) (b : ByteArray) :
    KdfRkSafe T (Literal.literalToBytes b) := by atom_rk

private theorem kdfRkSafe_trunc8 (T : ExecTrace) (inp : DY.Bytes) :
    KdfRkSafe T (Trunc.trunc8 inp) := by atom_rk

private theorem kdfRkSafe_kemEncap_fst (T : ExecTrace) (pk e : DY.Bytes) :
    KdfRkSafe T (PQKem.kemEncap pk e).1 := by atom_rk

private theorem kdfRkSafe_kemEncap_snd (T : ExecTrace) (pk e : DY.Bytes) :
    KdfRkSafe T (PQKem.kemEncap pk e).2 := by atom_rk

private theorem kdfRkSafe_kemRejKey (T : ExecTrace) (sk ct : DY.Bytes) :
    KdfRkSafe T (PQKem.kemRejKey sk ct) := by atom_rk

private theorem kdfRkSafe_vk (T : ExecTrace) (sk : DY.Bytes) :
    KdfRkSafe T (Signature.vk sk) := by atom_rk

private theorem kdfRkSafe_sign (T : ExecTrace) (sk m r : DY.Bytes) :
    KdfRkSafe T (Signature.sign sk m r) := by atom_rk

private theorem kdfRkSafe_spqrChainKey (T : ExecTrace) (k p i : DY.Bytes) :
    KdfRkSafe T (Spqr.spqrChainKey k p i) := by atom_rk

private theorem kdfRkSafe_spqrSend_state {T : ExecTrace} {st coins : DY.Bytes}
    (hst : KdfRkSafe T st) (hc : KdfRkSafe T coins) : KdfRkSafe T (Spqr.spqrSend st coins).1 :=
  .spqrSendState { st := st, coins := coins } hst hc

private theorem kdfRkSafe_spqrSend_key (T : ExecTrace) (st coins : DY.Bytes) :
    KdfRkSafe T (Spqr.spqrSend st coins).2.1 := by
  rcases spqrSend_snd_fst_eq st coins with ⟨k, p, i, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact kdfRkSafe_spqrChainKey T k p i
  · atom_rk

private theorem kdfRkSafe_spqrSend_msg (T : ExecTrace) (st coins : DY.Bytes) :
    KdfRkSafe T (Spqr.spqrSend st coins).2.2 := by atom_rk

private theorem kdfRkSafe_spqrRecv_state {T : ExecTrace} {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r)
    (hst : KdfRkSafe T st) (hmsg : KdfRkSafe T msg) : KdfRkSafe T r.1 := by
  rw [Spqr.spqrRecv_state st msg idx r hrecv]
  exact .spqrRecvState { st := st, msg := msg } hst hmsg

private theorem kdfRkSafe_spqrRecv_key {T : ExecTrace} {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes} (hrecv : Spqr.spqrRecv st msg idx = some r) : KdfRkSafe T r.2 := by
  rcases spqrRecv_snd_eq hrecv with h | ⟨k, p, i, h⟩ | ⟨_, h⟩ <;> rw [h]
  · exact kdfRkSafe_literal T _
  · exact kdfRkSafe_spqrChainKey T k p i
  · atom_rk

theorem kdfRkSafe_dhPk_iff {T : ExecTrace} (sk : DY.Bytes) :
    KdfRkSafe T (DiffieHellman.dhPk sk) ↔
      KdfRkSafe T sk ∧ ((∃ t, sk = randTerm t 32) ∨ sk.AttackerKnows T) := by
  rk_inv hx : (DiffieHellman.dhPk sk), (fun ⟨hsk, h⟩ => .dhPk hsk h),
    DY.DiffieHellman.DhPk.SubF, { sk := sk }
  rename_i hsk h; obtain rfl := dhPk_inj hx; exact ⟨hsk, h⟩

private theorem kdfRkSafe_kemPk_iff {T : ExecTrace} (sk : DY.Bytes) :
    KdfRkSafe T (PQKem.kemPk sk) ↔ KdfRkSafe T sk := by
  rk_inv hx : (PQKem.kemPk sk), .kemPk, DY.PQKem.Pk.SubF, { sk := sk }
  rename_i h; obtain rfl := kemPk_inj hx; exact h

theorem kdfRkSafe_dh_iff {T : ExecTrace} (d : DiffieHellman.Dh.SubF DY.Bytes) :
    KdfRkSafe T d.pack ↔
      (∃ p0 s0, d.pack = DiffieHellman.dh p0 s0 ∧ p0.AttackerKnows T ∧ s0.AttackerKnows T) := by
  rk_inv hx : d.pack, (.dh d), DY.DiffieHellman.Dh.SubF, d
  rename_i h; obtain rfl := pack_inj_rk hx; exact h

private theorem kdfRkSafe_concat_iff {T : ExecTrace} (l r : DY.Bytes) :
    KdfRkSafe T (Concat.concat l r) ↔ KdfRkSafe T l ∧ KdfRkSafe T r := by
  rk_inv hx : (Concat.concat l r), (fun ⟨hl, hr⟩ => .concat hl hr),
    DY.Concat.Concat.SubF, { lhs := l, rhs := r }
  rename_i hl hr; rcases concat_inj_rk hx with ⟨rfl, rfl⟩; exact ⟨hl, hr⟩

private theorem kdfRkSafe_symEnc_iff {T : ExecTrace} (k iv m : DY.Bytes) :
    KdfRkSafe T (SymEnc.symEnc k iv m) ↔ KdfRkSafe T m := by
  rk_inv hx : (SymEnc.symEnc k iv m), .symEnc, DY.SymEnc.Enc.SubF, { key := k, iv := iv, msg := m }
  rename_i hm; rcases symEnc_inj hx with ⟨_, _, rfl⟩; exact hm

private theorem kdfRkSafe_trWireMsg_iff {T : ExecTrace} (w : TrWire.TrWireMsg.SubF DY.Bytes) :
    KdfRkSafe T w.pack ↔
      KdfRkSafe T w.senderRatchetKey ∧ KdfRkSafe T w.ciphertext ∧ KdfRkSafe T w.pqRatchet := by
  rk_inv hx : w.pack, (fun ⟨h1, h2, h3⟩ => .trWireMsg w h1 h2 h3), DY.TrWire.TrWireMsg.SubF, w
  rename_i h1 h2 h3; obtain rfl := pack_inj_rk hx; exact ⟨h1, h2, h3⟩

theorem kdfRkSafe_variant_iff {T : ExecTrace} (v : X25519.Variant.SubF DY.Bytes) :
    KdfRkSafe T v.pack ↔
      ¬(v.variation = 0 ∧ v.torsion = 0) ∧
      DY.Bytes.view? v.key DY.X25519.Variant.SubF = none ∧ KdfRkSafe T v.key := by
  rk_inv hx : v.pack, (fun ⟨hvar, hkv, hk⟩ => .variant v hvar hkv hk), DY.X25519.Variant.SubF, v
  rename_i hvar hkv hk; obtain rfl := pack_inj_rk hx; exact ⟨hvar, hkv, hk⟩

private theorem kdfRkSafe_spqrInit_iff {T : ExecTrace} (x : Spqr.InitState.SubF DY.Bytes) :
    KdfRkSafe T x.pack ↔ KdfRkSafe T x.authKey ∧ KdfRkSafe T x.params := by
  rk_inv hx : x.pack, (fun ⟨hk, hp⟩ => .spqrInit x hk hp), DY.Spqr.InitState.SubF, x
  rename_i hk hp; obtain rfl := pack_inj_rk hx; exact ⟨hk, hp⟩

private theorem kdfRkSafe_spqrSendState_iff {T : ExecTrace} (x : Spqr.SendState.SubF DY.Bytes) :
    KdfRkSafe T x.pack ↔ KdfRkSafe T x.st ∧ KdfRkSafe T x.coins := by
  rk_inv hx : x.pack, (fun ⟨hst, hc⟩ => .spqrSendState x hst hc), DY.Spqr.SendState.SubF, x
  rename_i hst hc; obtain rfl := pack_inj_rk hx; exact ⟨hst, hc⟩

private theorem kdfRkSafe_spqrRecvState_iff {T : ExecTrace} (x : Spqr.RecvState.SubF DY.Bytes) :
    KdfRkSafe T x.pack ↔ KdfRkSafe T x.st ∧ KdfRkSafe T x.msg := by
  rk_inv hx : x.pack, (fun ⟨hst, hm⟩ => .spqrRecvState x hst hm), DY.Spqr.RecvState.SubF, x
  rename_i hst hm; obtain rfl := pack_inj_rk hx; exact ⟨hst, hm⟩

theorem concat_ne_literal_rk (l r : DY.Bytes) (b : ByteArray) :
    Concat.concat l r ≠ Literal.literalToBytes b :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

theorem kdfExtract_ne_literal_rk (s i : DY.Bytes) (b : ByteArray) :
    KdfExtract.kdfExtract s i ≠ Literal.literalToBytes b :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

theorem kdfExtract_ne_concat_rk (s i l r : DY.Bytes) :
    KdfExtract.kdfExtract s i ≠ Concat.concat l r :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

theorem trWireMsg_pack_ne_literal_rk (x : TrWire.TrWireMsg.SubF DY.Bytes) (b : ByteArray) :
    x.pack ≠ Literal.literalToBytes b :=
  fun h => DY.BytesView.pack_ne_pack_of_proj_none h

private theorem kdfRkSafe_kdfExtract_litByte_only {T : ExecTrace} {s : DY.Bytes} {b : UInt8}
    (hs : KdfRkSafe T (KdfExtract.kdfExtract s (litByte b))) : KdfRkSafe T s := by
  generalize hx : KdfExtract.kdfExtract s (litByte b) = x at hs
  have hview : DY.Bytes.view? x DY.KdfExtract.KdfExtract.SubF =
      some { salt := s, ikm := litByte b } := by rw [← hx]; exact DY.BytesView.view_pack _
  cases hs
  case atom => simp_all
  case kdfExtract_ak _ _ hs_s _ => exact (kdfExtract_inj_rk hx).1 ▸ hs_s
  case kdfExtract_01 hs_s => exact (kdfExtract_inj_rk hx).1 ▸ hs_s
  case kdfExtract_02 hs_s => exact (kdfExtract_inj_rk hx).1 ▸ hs_s
  case kdfExtract_rk hi _ => exact absurd (hi.symm.trans (kdfExtract_inj_rk hx).2.symm) (concat_ne_literal_rk _ _ _)
  case kdfExtract_dhPk h =>
    rcases h with ⟨_, _, _, _, _, _, heq⟩
    exact absurd (kdfExtract_inj_rk (hx.trans heq)).2.symm (concat_ne_literal_rk _ _ _)
  case kdfExtract_step h =>
    rcases h with ⟨_, _, _, _, _, _, heq⟩
    exact absurd (kdfExtract_inj_rk (hx.trans heq)).2.symm (concat_ne_literal_rk _ _ _)
  case kdfExtract_pqxdh23 h =>
    rcases h with ⟨_, hi | hi⟩ <;>
      exact absurd (hi.symm.trans (kdfExtract_inj_rk hx).2.symm) (concat_ne_literal_rk _ _ _)
  case kdfExtract_alice h =>
    rcases h with ⟨_, _, _, heq⟩
    exact absurd (kdfExtract_inj_rk (hx.trans heq)).2.symm (concat_ne_literal_rk _ _ _)
  all_goals erw [DY.BytesView.view?_pack_eq_none _ _] at hview; cases hview

end UnsealedKdfRkLemmas

private theorem kdfRkSafe_x25519Key {T : ExecTrace} {pk : DY.Bytes} (h : KdfRkSafe T pk) :
    KdfRkSafe T (X25519.normalizeX25519Key pk) := by
  unfold X25519.normalizeX25519Key; have hpack := DY.Bytes.pack_view? X25519.Variant.SubF pk
  rcases hv : pk.view? X25519.Variant.SubF with _ | x; · exact h
  rw [hv] at hpack; dsimp only at hpack; rw [← hpack] at h
  exact ((kdfRkSafe_variant_iff x).mp h).2.2

private theorem x25519Key_view_variant_eq_none_of_kdfRkSafe {T : ExecTrace} {pk : DY.Bytes}
    (h : KdfRkSafe T pk) : DY.Bytes.view? (X25519.normalizeX25519Key pk) DY.X25519.Variant.SubF = none := by
  unfold X25519.normalizeX25519Key; have hpack := DY.Bytes.pack_view? X25519.Variant.SubF pk
  rcases hv : pk.view? X25519.Variant.SubF with _ | x; · exact hv
  rw [hv] at hpack; dsimp only at hpack; rw [← hpack] at h
  exact ((kdfRkSafe_variant_iff x).mp h).2.1

private theorem kdfRkSafe_x25519TorsionVariant {T : ExecTrace} {key : DY.Bytes}
    (v : Fin 4) (t : Fin 8) (h : KdfRkSafe T key) :
    KdfRkSafe T (X25519.x25519TorsionVariant key v t) := by
  change KdfRkSafe T (if v = 0 ∧ t = 0 then X25519.normalizeX25519Key key else
    ({ key := X25519.normalizeX25519Key key, variation := v, torsion := t } :
      X25519.Variant.SubF DY.Bytes).pack)
  split
  · exact kdfRkSafe_x25519Key h
  · rename_i hvt
    exact .variant _ hvt (x25519Key_view_variant_eq_none_of_kdfRkSafe h) (kdfRkSafe_x25519Key h)

theorem pqxdhLabel_ne_whisperRatchet_rk : pqxdhLabel ≠ lit "WhisperRatchet" := by
  intro h
  have h1 : pqxdhLabel.length = 46 := by
    unfold pqxdhLabel lit
    rw [Literal.length_literalToBytes, String.toUTF8_eq_toByteArray,
      ← String.ofList_toList (s := "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"),
      String.toByteArray_ofList]; decide
  have h2 : (lit "WhisperRatchet").length = 14 := by
    unfold lit
    rw [Literal.length_literalToBytes, String.toUTF8_eq_toByteArray,
      ← String.ofList_toList (s := "WhisperRatchet"), String.toByteArray_ofList]; decide
  rw [h, h2] at h1; cases h1

private theorem kdfRkSafe_kdfCk_fst_iff {T : ExecTrace} (ck : DY.Bytes) :
    KdfRkSafe T (kdfCk ck).1 ↔ KdfRkSafe T ck :=
  ⟨kdfRkSafe_kdfExtract_litByte_only, .kdfExtract_02⟩

private theorem kdfRkSafe_kdfCk_snd_iff {T : ExecTrace} (ck : DY.Bytes) :
    KdfRkSafe T (kdfCk ck).2 ↔ KdfRkSafe T ck :=
  ⟨kdfRkSafe_kdfExtract_litByte_only, .kdfExtract_01⟩

private theorem kdfRkSafe_chainKeyAt_iff {T : ExecTrace} (ck : DY.Bytes) (k : Nat) :
    KdfRkSafe T (chainKeyAt ck k) ↔ KdfRkSafe T ck := by
  induction k generalizing ck with
  | zero => rfl
  | succ k ih => exact (ih (kdfCk ck).1).trans (kdfRkSafe_kdfCk_fst_iff ck)

private theorem consumeMessageKey_eq_and_kdfRkSafe {T : ExecTrace} {c c' : RecvChain}
    {counter : UInt32} {seed : DY.Bytes} (h : consumeMessageKey c counter = some (seed, c')) :
    seed = KdfExtract.kdfExtract (chainKeyAt c.chainKey (counter.toNat - c.index.toNat)) (litByte 0x01) ∧
    (KdfRkSafe T seed ↔ KdfRkSafe T c.chainKey) ∧
    (KdfRkSafe T c'.chainKey ↔ KdfRkSafe T c.chainKey) := by
  unfold consumeMessageKey at h
  split at h <;> [cases h; (split at h <;> [cases h; (split at h <;> [cases h; skip])])]
  injection h with h; injection h with h1 h2; subst h1 h2
  exact ⟨rfl, (kdfRkSafe_kdfCk_snd_iff _).trans (kdfRkSafe_chainKeyAt_iff c.chainKey _),
    (kdfRkSafe_kdfCk_fst_iff _).trans (kdfRkSafe_chainKeyAt_iff c.chainKey _)⟩

theorem messageDecrypt_honest_or_seed_attackerKnows {tr : ExecTrace} (hreach : ReachableTrace tr)
    {t pqSalt seed ck peerIk myIk : DY.Bytes} {msg : TRSignalMsg}
    (ht_ak : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey peerIk myIk msg.wire)
    (hseed : seed = KdfExtract.kdfExtract ck (litByte 0x01)) :
    (∃ (me : Participant) (st_s : TRState) (stH t_a : Nat),
      TRStateStoredAt me st_s stH tr ∧ st_s.cks = ck ∧ msg.ratchetKey = dhPk (randTerm t_a 32)) ∨
    seed.AttackerKnows tr := by
  obtain ⟨x, hsplit, _, hpack, hrk_eq, _, _⟩ := parseTrSignalMsg_unpack hparse
  have hsp_ak := Concat.attacker_knows_split t (t.length - Trunc.trunc8Length) tr ht_ak
  rw [hsplit] at hsp_ak
  have hmac_ak : (computeMac (trMsgKeys pqSalt seed).macKey peerIk myIk msg.wire).AttackerKnows tr :=
    hmac_eq ▸ hsp_ak.2
  let inp₀ := hmac (trMsgKeys pqSalt seed).macKey (Concat.concat peerIk (Concat.concat myIk msg.wire))
  rcases (truncSafeStrong_trunc8_iff inp₀).mp (truncSafeStrong_of_attackerKnows_reachable hreach hmac_ak) with
    hinp_ak | ⟨pqSalt', seed', _, _, _, ns, pn, m, pqMsg, t_s, stH, me, st_s, hinp_eq, _, _, rfl, hst_s, _, _, hcks_seed⟩
  · right
    rcases (macKdfSafeTR_kdfExtract_iff _ _).mp (macKdfSafeTR_of_attackerKnows_reachable hreach hinp_ak) with
      ⟨hmackey_ak, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
    · have hmackey_s := macKdfSafeTR_of_attackerKnows_reachable hreach hmackey_ak
      dsimp [trMsgKeys, hkdfBlock2, hmac] at hmackey_s
      rcases (macKdfSafeTR_kdfExtract_iff _ _).mp hmackey_s with
        ⟨hprk_ak, _⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
      · rcases (macKdfSafeTR_kdfExtract_iff _ _).mp (macKdfSafeTR_of_attackerKnows_reachable hreach hprk_ak) with
          ⟨_, hseed_ak⟩ | ⟨h01, _⟩ | h02 | hwr1 | ⟨_, hwr2⟩
        · exact hseed_ak
        · rw [hseed] at h01; exact absurd h01 (kdfExtract_ne_literal_rk _ _ _)
        · rw [hseed] at h02; exact absurd h02 (kdfExtract_ne_literal_rk _ _ _)
        · rw [hseed] at hwr1; exact absurd hwr1 (kdfExtract_ne_concat_rk _ _ _ _)
        · rw [hseed] at hwr2; exact hwr2.ne_kdfExtract.elim
      · exact absurd h01 (concat_ne_literal_rk _ _ _)
      · exact absurd h02 (concat_ne_literal_rk _ _ _)
      · exact absurd (concat_inj_rk hwr1).2 (concat_ne_literal_rk _ _ _)
      · exact hwr2.ne_whisperMessageKeys.elim
    · exact absurd h01 (concat_ne_literal_rk _ _ _)
    · exact absurd h02 (concat_ne_literal_rk _ _ _)
    · exact absurd (concat_inj_rk hwr1).2 (concat_ne_literal_rk _ _ _)
    · rcases hwr2 with hwr2 | hwr2 | hwr2 <;>
        (have hwire_lit := (concat_inj_rk (concat_inj_rk hwr2).2).2
         rw [hpack] at hwire_lit; exact absurd hwire_lit (trWireMsg_pack_ne_literal_rk x _))
  · left
    have hseed_eq : seed = seed' := (kdfExtract_inj_rk (kdfExtract_inj_rk (kdfExtract_inj_rk hinp_eq).1).1).2
    have hwire_eq : msg.wire = trHonestWireMsg (dhPk (randTerm t_s 32)) ns pn
        (SymEnc.symEnc (trMsgKeys pqSalt' seed').cipherKey (trMsgKeys pqSalt' seed').iv m) pqMsg :=
      (concat_inj_rk (concat_inj_rk (kdfExtract_inj_rk hinp_eq).2).2).2
    rw [hpack] at hwire_eq
    exact ⟨me, st_s, stH, t_s, hst_s,
      (kdfExtract_inj_rk (hcks_seed.trans (hseed_eq.symm.trans hseed))).1,
      hrk_eq.trans (congrArg TrWire.TrWireMsg.SubF.senderRatchetKey (pack_inj_rk hwire_eq))⟩

theorem messageDecrypt_dhPk_or_seed_attackerKnows {tr : ExecTrace} (hreach : ReachableTrace tr)
    {t pqSalt seed ck peerIk myIk : DY.Bytes} {msg : TRSignalMsg}
    (ht_ak : t.AttackerKnows tr) (hparse : parseTrSignalMsg t = some msg)
    (hmac_eq : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey peerIk myIk msg.wire)
    (hseed : seed = KdfExtract.kdfExtract ck (litByte 0x01)) :
    (∃ t_a, msg.ratchetKey = dhPk (randTerm t_a 32)) ∨ seed.AttackerKnows tr :=
  (messageDecrypt_honest_or_seed_attackerKnows hreach ht_ak hparse hmac_eq hseed).imp
    (fun ⟨_, _, _, t_a, _, _, hrk⟩ => ⟨t_a, hrk⟩) id

/-! ## `RkTree`, `StRkDhsInv`, `JRk`, and Reachability -/

def ValidRkPk (T : ExecTrace) (pk : DY.Bytes) : Prop :=
  (∃ t_sk : Nat, pk = dhPk (randTerm t_sk 32)) ∨ pk.AttackerKnows T

inductive RkTree (T : ExecTrace) : DY.Bytes → Prop
  | rand (t : Nat) : RkTree T (randTerm t 32)
  | pqxdh (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes) :
      RkTree T (pqxdhKdf (pqxdhIkm dh1 dh2 dh3 dh4 ss)).rk
  | create {rk pk : DY.Bytes} (t_dhs : Nat) :
      RkTree T rk → ValidRkPk T pk → RkTree T (createChain rk pk (randTerm t_dhs 32)).1

@[expose] def StRkDhsInv (T : ExecTrace) (bound : Nat) (st : TRState) : Prop :=
  RkTree T st.rk ∧ ∃ t < bound, st.dhs = randTerm t 32 ∧
    ((∃ t_rk, st.rk = randTerm t_rk 32) ∨ ∃ rk_p pk_p, st.rk = (createChain rk_p pk_p (randTerm t 32)).1)

private theorem stRkDhsInv_mono {T : ExecTrace} {bound bound' : Nat} {st : TRState}
    (hle : bound ≤ bound') (h : StRkDhsInv T bound st) : StRkDhsInv T bound' st := by
  rcases h with ⟨hrk, t, ht, hdhs, hform⟩; exact ⟨hrk, t, Nat.lt_of_lt_of_le ht hle, hdhs, hform⟩

private theorem kdfRkSafe_dhs_of_stRkDhsInv {T : ExecTrace} {bound : Nat} {st : TRState}
    (h : StRkDhsInv T bound st) : KdfRkSafe T st.dhs ∧ KdfRkSafe T (dhPk st.dhs) := by
  rcases h with ⟨_, t, _, hdhs, _⟩; rw [hdhs]
  have hr : KdfRkSafe T (randTerm t 32) := kdfRkSafe_random T { timestamp := t, size := 32 }
  exact ⟨hr, .dhPk hr (.inl ⟨t, rfl⟩)⟩

private theorem kdfRkSafe_rk_of_stRkDhsInv {T : ExecTrace} {bound : Nat} {p : Participant}
    {st : TRState} {idx : Nat} (h : StRkDhsInv T bound st) (hstored : TRStateStoredAt p st idx T) :
    KdfRkSafe T st.rk := by
  rcases h with ⟨_, t, _, _, ⟨t_rk, hrk⟩ | ⟨rk_p, pk_p, hrk⟩⟩
  · rw [hrk]; exact kdfRkSafe_random T { timestamp := t_rk, size := 32 }
  have hcc : (createChain rk_p pk_p (randTerm t 32)).1 =
      KdfExtract.kdfExtract (hmac rk_p (DiffieHellman.dh (X25519.normalizeX25519Key pk_p) (randTerm t 32)))
        (Concat.concat (lit "WhisperRatchet") (litByte 1)) := rfl
  rw [hrk, hcc]; exact .kdfExtract_rk rfl ⟨p, st, idx, hstored, (hrk.trans hcc).symm⟩

@[expose] def StSafeRk (T : ExecTrace) (bound : Nat) (st : TRState) : Prop :=
  StRkDhsInv T bound st ∧ KdfRkSafe T st.cks ∧ KdfRkSafe T st.spqr ∧ ∀ c ∈ st.recv, KdfRkSafe T c.chainKey

private theorem stSafeRk_mono {T : ExecTrace} {bound bound' : Nat} {st : TRState}
    (hle : bound ≤ bound') (h : StSafeRk T bound st) : StSafeRk T bound' st :=
  ⟨stRkDhsInv_mono hle h.1, h.2⟩

private theorem stSafeRk_setRecvChain {T : ExecTrace} {bound : Nat} {st : TRState}
    {c : RecvChain} {spqr' : DY.Bytes} (hst : StSafeRk T bound st) (hc : KdfRkSafe T c.chainKey)
    (hspqr : KdfRkSafe T spqr') : StSafeRk T bound { st with recv := setRecvChain st.recv c, spqr := spqr' } := by
  refine ⟨hst.1, hst.2.1, hspqr, fun c0 hc0 => ?_⟩
  unfold setRecvChain at hc0; rw [List.mem_map] at hc0; obtain ⟨c1, hc1, rfl⟩ := hc0
  by_cases hk : (c1.ratchetKey == c.ratchetKey) = true
  · simp only [hk, ↓reduceIte]; exact hc
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]; exact hst.2.2.2 c1 hc1

@[expose] def JRk (T tr : ExecTrace) : Prop :=
  (∀ b, Trace.BaseAttackerKnows tr b → KdfRkSafe T b) ∧
  (∀ p st i, TRStateStoredAt p st i tr → StSafeRk T tr.length st) ∧
  (∀ i s pk n seed rIdx src, tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i →
    KdfRkSafe T seed)

private theorem parseTrSignalMsg_fields_rk {T tr : ExecTrace} {t : DY.Bytes} {msg : TRSignalMsg}
    (ht_ak : t.AttackerKnows tr) (ht : KdfRkSafe T t) (hparse : parseTrSignalMsg t = some msg) :
    KdfRkSafe T msg.pqRatchet ∧ msg.ratchetKey.AttackerKnows tr := by
  obtain ⟨x, hsplit, _, hpack, hrk_eq, _, hpq_eq⟩ := parseTrSignalMsg_unpack hparse
  have hsp_ak := Concat.attacker_knows_split t (t.length - Trunc.trunc8Length) tr ht_ak
  rw [hsplit] at hsp_ak
  rw [← Concat.concat_split t (t.length - Trunc.trunc8Length) msg.wire msg.mac hsplit] at ht
  have hwire : KdfRkSafe T msg.wire := ((kdfRkSafe_concat_iff msg.wire msg.mac).mp ht).1
  rw [hpack] at hwire; have hwire_ak := hsp_ak.1; rw [hpack] at hwire_ak
  have hrk_ak : x.senderRatchetKey.AttackerKnows tr :=
    DY.Bytes.AttackerKnows.prove TrWire.trWireMsgArg.attackerKnowledge x.senderRatchetKey tr
      ⟨x, hwire_ak, Or.inl rfl⟩
  exact ⟨hpq_eq ▸ ((kdfRkSafe_trWireMsg_iff x).mp hwire).2.2, hrk_eq ▸ hrk_ak⟩

private theorem attackerKnows_imp_kdfRkSafe {tr T : ExecTrace} (hle : tr ≤ T)
    (h_base : ∀ msg, Trace.BaseAttackerKnows tr msg → KdfRkSafe T msg)
    {b : DY.Bytes} (hak : b.AttackerKnows tr) : KdfRkSafe T b :=
  attackerKnows_imp_of_safeAGOps
    { lit := kdfRkSafe_literal T
      concat := .concat
      concat_inv := fun {l r} h => (kdfRkSafe_concat_iff l r).mp h
      dhPk := fun {sk} hsk_ak hsk_s => .dhPk hsk_s (.inr (DY.Bytes.AttackerKnows_le sk tr T hle hsk_ak))
      dh := fun {pk sk} hpk_ak hsk_ak => by
        obtain ⟨p₀, s₀, hdheq⟩ := dh_eq_pack pk sk
        rw [hdheq]
        exact .dh { pk := p₀, sk := s₀ } ⟨pk, sk, hdheq.symm,
          DY.Bytes.AttackerKnows_le pk tr T hle hpk_ak,
          DY.Bytes.AttackerKnows_le sk tr T hle hsk_ak⟩
      kdfExtract := fun {s i} hs_ak hi_ak hs_s hi_s =>
        .kdfExtract_ak (DY.Bytes.AttackerKnows_le s tr T hle hs_ak)
          (DY.Bytes.AttackerKnows_le i tr T hle hi_ak) hs_s hi_s
      symEnc := .symEnc
      symEnc_inv := fun {k iv m} h => (kdfRkSafe_symEnc_iff k iv m).mp h
      trunc8 := fun {m} _ => kdfRkSafe_trunc8 T m
      x25519Variant := fun v t hk_s => kdfRkSafe_x25519TorsionVariant v t hk_s
      variant_inv := fun v hv_s => ((kdfRkSafe_variant_iff v).mp hv_s).2.2
      kemPk := .kemPk
      kemEncap_fst := fun pk e _ _ => kdfRkSafe_kemEncap_fst T pk e
      kemEncap_snd := fun pk e _ _ => kdfRkSafe_kemEncap_snd T pk e
      kemDecap := fun sk _ _ _ _ _ _ hdec => by
        obtain ⟨e, _, rfl⟩ := CompTermAlgebra.kemDecap_eq_some_iff.mp hdec
        exact kdfRkSafe_kemEncap_snd T (PQKem.kemPk sk) e
      kemRejKey := fun sk ct _ _ => kdfRkSafe_kemRejKey T sk ct
      vk := kdfRkSafe_vk T
      sign := kdfRkSafe_sign T
      spqrInit := .spqrInit
      spqrChainKey := kdfRkSafe_spqrChainKey T
      spqrSend_state := kdfRkSafe_spqrSend_state
      spqrSend_key := kdfRkSafe_spqrSend_key T
      spqrSend_msg := kdfRkSafe_spqrSend_msg T
      spqrRecv_state := kdfRkSafe_spqrRecv_state
      spqrRecv_key := kdfRkSafe_spqrRecv_key
      spqrInit_inv := fun s h => (kdfRkSafe_spqrInit_iff s).mp h
      spqrSendState_inv := fun s h => (kdfRkSafe_spqrSendState_iff s).mp h
      spqrRecvState_inv := fun s h => (kdfRkSafe_spqrRecvState_iff s).mp h
      trWireMsg := .trWireMsg
      trWireMsg_inv := fun w h => (kdfRkSafe_trWireMsg_iff w).mp h }
    h_base hak

private theorem jrk_append_other {T tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E] {e : E}
    (hdr : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (hst : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none)
    (hbase : ∀ b, Trace.BaseAttackerKnows (tr.append e) b → KdfRkSafe T b) (h : JRk T tr) :
    JRk T (tr.append e) :=
  ⟨hbase,
   fun p st i hs => stSafeRk_mono (Trace.length_le _ _ (Trace.append_le tr _))
     (h.2.1 p st i (trStateStoredAt_append_other hst hs)),
   fun i s pk n seed rIdx src hev => h.2.2 i s pk n seed rIdx src (eventLoggedAt_append_other hdr hev)⟩

private theorem jrk_append_pqEv {T tr : ExecTrace} (ev : PQXDHEvent) (h : JRk T tr) :
    JRk T (tr.append (PQEvE ev)) :=
  jrk_append_other rfl rfl (fun b hb => h.1 b ((CompTrace.baseAttackerKnows_append_pqEv tr ev b).mp hb)) h

private theorem jrk_append_cEv {T tr : ExecTrace} (ev : ComposedEvent) (h : JRk T tr) :
    JRk T (tr.append (CEvE ev)) :=
  jrk_append_other rfl rfl (fun b hb => h.1 b ((CompTrace.baseAttackerKnows_append_cEv tr ev b).mp hb)) h

private theorem jrk_append_pqSt {T tr : ExecTrace} (me : Participant) (st : DY.Libsignal.PQXDH.PQXDHState)
    (h : JRk T tr) : JRk T (tr.append (CompInv.StE me st)) :=
  jrk_append_other rfl rfl (fun b hb => h.1 b ((CompTrace.baseAttackerKnows_append_pqSt tr me st b).mp hb)) h

private theorem jrk_append_rand {T tr : ExecTrace} (n : Nat) (h : JRk T tr) :
    JRk T (tr.append (RndE n)) :=
  jrk_append_other rfl rfl (fun b hb => h.1 b ((CompTrace.baseAttackerKnows_append_rnd tr n b).mp hb)) h

private theorem jrk_append_net {T tr : ExecTrace} {m : DY.Bytes} (hm : KdfRkSafe T m) (h : JRk T tr) :
    JRk T (tr.append (NetE m)) :=
  jrk_append_other rfl rfl
    (fun b hb => (CompTrace.baseAttackerKnows_append_net tr m b).mp hb |>.elim (· ▸ hm) (h.1 b)) h

private theorem jrk_append_ev {T tr : ExecTrace} (ev : TREvent)
    (hev : ∀ s pk n seed rIdx src, ev = .SkippedKeyStored s pk n seed rIdx src → KdfRkSafe T seed)
    (h : JRk T tr) : JRk T (tr.append (TREvE ev)) := by
  refine ⟨fun b hb => h.1 b ((CompTrace.baseAttackerKnows_append_trEv tr ev b).mp hb),
    fun p st i hs => stSafeRk_mono (Trace.length_le _ _ (Trace.append_le tr _))
      (h.2.1 p st i (trStateStoredAt_append_other rfl hs)), fun i s pk n seed rIdx src hevl => ?_⟩
  rcases eventLoggedAt_append_same hevl with ⟨_, hevl⟩ | ⟨_, hp⟩
  · exact h.2.2 i s pk n seed rIdx src hevl
  · exact hev s pk n seed rIdx src hp

private theorem jrk_append_nonSkip {T tr : ExecTrace} (ev : TREvent)
    (hne : ∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) (h : JRk T tr) :
    JRk T (tr.append (TREvE ev)) :=
  jrk_append_ev ev (fun s pk n seed rIdx src hp => absurd hp (hne s pk n seed rIdx src)) h

private theorem jrk_append_st {T tr : ExecTrace} (p : Participant) {st : TRState}
    (hst : StSafeRk T tr.length st) (h : JRk T tr) : JRk T (tr.append (TRStE p st)) := by
  refine ⟨fun b hb => h.1 b ((CompTrace.baseAttackerKnows_append_trSt tr p st b).mp hb),
    fun p' st' i hs => ?_,
    fun i s pk n seed rIdx src hevl => h.2.2 i s pk n seed rIdx src (eventLoggedAt_append_other rfl hevl)⟩
  rcases trStateStoredAt_append_same hs with ⟨_, hs⟩ | ⟨_, rfl, rfl⟩
  · exact stSafeRk_mono (Trace.length_le _ _ (Trace.append_le tr _)) (h.2.1 p' st' i hs)
  · exact stSafeRk_mono (Trace.length_le _ _ (Trace.append_le tr _)) hst

private theorem jrk_logSkippedKeys {T : ExecTrace} (s : SessionInfo) (pk : DY.Bytes)
    (rIdx src k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace)
    (hck : KdfRkSafe T ck) (hJ : JRk T tr) :
    JRk T ((DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k).run tr).2.val :=
  logSkippedKeys_preserves (P := fun _ c => KdfRkSafe T c)
    (fun _ hc => hc) (fun hc => (kdfRkSafe_kdfCk_fst_iff _).mpr hc)
    (fun hc hI => jrk_append_ev _ (fun _ _ _ _ _ _ h => by cases h; exact (kdfRkSafe_kdfCk_snd_iff _).mpr hc) hI)
    s pk rIdx src k ck n tr hck hJ

theorem JRk_reachable {T tr : ExecTrace} (hreach : ReachableTrace tr) (hle : tr ≤ T) : JRk T tr := by
  induction hreach with
  | Base =>
    refine ⟨fun b h => False.elim (DY.Trace.BaseAttackerKnows_eq_1 b ▸ h), fun _ _ _ hst => ?_,
      fun _ _ _ _ _ _ _ hk => ?_⟩
    · unfold TRStateStoredAt at hst; rw [Trace.at?_eq_some] at hst
      exact False.elim (DY.Trace.nil_length_not_lt _ hst.1)
    · rw [DY.Trace.EventLoggedAt_eq_1, Trace.at?_eq_some] at hk
      exact False.elim (DY.Trace.nil_length_not_lt _ hk.1)
  | @Step tr_prev input hPre hReachPre ih =>
    have hprev_le : tr_prev ≤ T :=
      Trace.le_trans _ _ _ ((reachability.step input).snd.run _).2.property hle
    have hJ : JRk T tr_prev := ih hprev_le
    have hinv : SpqrInv tr_prev := spqrInv_of_reachable _ hReachPre
    rcases input with ⟨⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k, _⟩, inp⟩
    · change DY.Bytes at inp; change JRk T ((Network.sendMessage inp).run tr_prev).2.val
      rw [CompPresTRExp.run_sendMessage_snd]
      exact jrk_append_net (attackerKnows_imp_kdfRkSafe hprev_le hJ.1 hPre) hJ
    · exact step_registerIdentity inp hJ
        (jrk_append_pqSt inp _ (jrk_append_net (kdfRkSafe_vk T _)
          (jrk_append_net (.dhPk (kdfRkSafe_random T _) (.inl ⟨tr_prev.length, rfl⟩))
            (jrk_append_pqEv _ (jrk_append_rand 32 hJ)))))
    · rcases inp with ⟨p, skIdx⟩
      exact preserves_registerCorruptIdentity (fun _ _ _ _ => jrk_append_pqEv _)
        (fun _ _ _ => jrk_append_pqEv _) p skIdx _ hJ
    · rcases inp with ⟨b, idStateIdx⟩
      exact step_genSignedPrekey b idStateIdx hJ fun _ _ =>
        jrk_append_net (kdfRkSafe_sign T _ _ _)
          (jrk_append_net (.dhPk (kdfRkSafe_random T _) (.inl ⟨tr_prev.length, rfl⟩))
            (jrk_append_pqSt b _ (jrk_append_pqEv _ (jrk_append_rand 64 (jrk_append_rand 32 hJ)))))
    · rcases inp with ⟨b, idStateIdx⟩
      exact step_genPQPrekey b idStateIdx hJ fun _ _ =>
        jrk_append_net (kdfRkSafe_sign T _ _ _)
          (jrk_append_net (.kemPk (kdfRkSafe_random T _))
            (jrk_append_pqSt b _ (jrk_append_pqEv _ (jrk_append_rand 64 (jrk_append_rand 64 hJ)))))
    · exact step_genOneTimePrekey inp
        (jrk_append_net (.dhPk (kdfRkSafe_random T _) (.inl ⟨tr_prev.length, rfl⟩))
          (jrk_append_pqSt inp _ (jrk_append_pqEv _ (jrk_append_rand 32 hJ))))
    · rcases inp with ⟨a, b, idStateIdx, regIdxB, bh⟩
      refine preserves_aliceStart_at a b idStateIdx regIdxB bh hJ (jrk_append_rand 32 hJ)
        fun ikA ikB _ spk pqpk opk _ _ _ hspk _ _ _ _ => ?_
      let hs := CompTrace.aliceOut tr_prev ikA ikB spk pqpk opk
      let tr2 := (tr_prev.append (RndE 32)).append (RndE 32)
      have hspk_v : ValidRkPk T hs.spk :=
        .inr (DY.Bytes.AttackerKnows_le _ tr_prev T hprev_le hspk.attackerKnows)
      have hrk0 : RkTree T hs.keys.rk := by
        dsimp [hs, CompTrace.aliceOut, DY.Libsignal.PQXDH.aliceAgreement]; exact .pqxdh _ _ _ _ _
      refine jrk_append_st a
        ⟨⟨.create tr2.length hrk0 hspk_v, tr2.length,
          by simp [tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2], rfl, .inr ⟨_, _, rfl⟩⟩,
         by dsimp [aliceInitSt, hs, CompTrace.aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
            exact .kdfExtract_alice ⟨_, _, _, rfl⟩,
         .spqrInit { authKey := hs.keys.pqr, params := spqrA2B }
           (by dsimp [hs, CompTrace.aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
               exact .kdfExtract_pqxdh23 ⟨_, .inr rfl⟩)
           (kdfRkSafe_literal T _),
         fun c hc => by
           dsimp only [aliceInitSt] at hc; rw [List.mem_singleton] at hc; subst hc
           dsimp [hs, CompTrace.aliceOut, DY.Libsignal.PQXDH.aliceAgreement]
           exact .kdfExtract_pqxdh23 ⟨_, .inl rfl⟩⟩
        (jrk_append_cEv _ (jrk_append_nonSkip _ (by intros; rintro ⟨⟩) (jrk_append_pqEv _
          (jrk_append_net (kdfRkSafe_kemEncap_fst T pqpk _)
            (jrk_append_net (.dhPk (kdfRkSafe_random T _) (.inl ⟨tr_prev.length, rfl⟩))
              (jrk_append_rand 32 (jrk_append_rand 32 (jrk_append_rand 32 hJ))))))))
    · rcases inp with ⟨b, a, kh, regIdxA, mh, pqIdx, spqrMsgIdx⟩
      refine preserves_bobStart_at b a kh regIdxA mh pqIdx spqrMsgIdx hJ
        (jrk_append_rand 32) (fun _ _ _ _ hSpqr => jrk_append_net (kdfRkSafe_spqrRecv_key hSpqr))
        (fun _ => jrk_append_pqEv) (fun _ => jrk_append_nonSkip) (fun _ => jrk_append_cEv)
        fun sB sS sQ o ikA ek ct keys raw msg seed c' spqr' _ pqSalt m tr_pre
          hspk hbob hraw_ak hparse hCons hSpqr _ _ hlt_pre _ hle14 _ hle47 _ hJ4 => by
          obtain ⟨t_sS, rfl, ht_sS, _, _⟩ := hinv.stOK b { kind := .signedPrekey, sk := sS } kh.spk hspk
          have hkeys_eq := bobAgreement_eq_pqxdhKdf hbob
          have hf_msg := parseTrSignalMsg_fields_rk hraw_ak
            (attackerKnows_imp_kdfRkSafe hprev_le hJ.1 hraw_ak) hparse
          have hck_safe : KdfRkSafe T
              (CompInv.CompPresBob.bobRatchetedChain keys msg.ratchetKey (randTerm t_sS 32)).chainKey := by
            dsimp [CompInv.CompPresBob.bobRatchetedChain]; rw [hkeys_eq]
            exact .kdfExtract_alice ⟨_, _, _, rfl⟩
          refine ⟨jrk_logSkippedKeys _ _ _ _ _ _ _ _ hck_safe hJ4, fun hJ7 => ?_⟩
          have hc'_safe := (consumeMessageKey_eq_and_kdfRkSafe (T := T) hCons).2.2.mpr hck_safe
          have hpqr : KdfRkSafe T keys.pqr := by rw [hkeys_eq]; exact .kdfExtract_pqxdh23 ⟨_, .inr rfl⟩
          have hspqr' := kdfRkSafe_spqrRecv_state hSpqr
            (.spqrInit { authKey := keys.pqr, params := spqrB2A } hpqr (kdfRkSafe_literal T _)) hf_msg.1
          have hpk_v : ValidRkPk T msg.ratchetKey :=
            .inr (DY.Bytes.AttackerKnows_le _ tr_prev T hprev_le hf_msg.2)
          have hrk0 : RkTree T keys.rk := by rw [hkeys_eq]; exact .pqxdh _ _ _ _ _
          have ht_lt : t_sS < tr_prev.length := by
            unfold CompInv.RandAt at ht_sS; rw [Trace.at?_eq_some] at ht_sS; exact ht_sS.1
          have hlt7 := Nat.lt_of_lt_of_le hlt_pre (Trace.length_le _ _
            (Trace.le_trans _ _ _ (Trace.append_le tr_pre _) (Trace.le_trans _ _ _ hle14 hle47)))
          have hst_base : StSafeRk T _
              (CompInv.CompPresBob.bobRatchetedSt a (dhPk sB) ikA keys (randTerm t_sS 32)
                msg.ratchetKey (CompKeyInversion.rnd tr_prev.length 32)) :=
            ⟨⟨.create tr_prev.length (.create t_sS hrk0 hpk_v) hpk_v, tr_prev.length, hlt7,
              rfl, .inr ⟨_, msg.ratchetKey, rfl⟩⟩,
             .kdfExtract_step ⟨keys.rk, msg.ratchetKey, t_sS, tr_prev.length, ht_lt,
               .inr ⟨_, congrArg HandshakeKeys.rk hkeys_eq⟩, rfl⟩,
             .spqrInit { authKey := keys.pqr, params := spqrB2A } hpqr (kdfRkSafe_literal T _),
             fun c0 hc0 => by
               dsimp [CompInv.CompPresBob.bobRatchetedSt] at hc0
               rw [List.mem_singleton] at hc0; subst hc0; exact hck_safe⟩
          exact jrk_append_st b (stSafeRk_setRecvChain hst_base hc'_safe hspqr') hJ7
    · rcases inp with ⟨me, stateIdx, coinsLen, pqIdx⟩
      refine preserves_messageEncrypt_at me stateIdx coinsLen pqIdx hJ
        (fun _ => jrk_append_rand) (fun st coins _ => jrk_append_net (kdfRkSafe_spqrSend_key T st.spqr coins))
        (fun _ => jrk_append_nonSkip) fun st pqSalt hst _ hle03 hle35 hJ5 => ?_
      have hst_s := hJ.2.1 me st stateIdx hst
      exact jrk_append_net (.concat (.trWireMsg _ (kdfRkSafe_dhs_of_stRkDhsInv hst_s.1).2
        (.symEnc (kdfRkSafe_random T _)) (kdfRkSafe_spqrSend_msg T st.spqr _))
        (kdfRkSafe_trunc8 T _))
        (jrk_append_st me
          ⟨stRkDhsInv_mono (Trace.length_le _ _ (Trace.le_trans _ _ _ hle03 hle35)) hst_s.1,
           (kdfRkSafe_kdfCk_fst_iff st.cks).mpr hst_s.2.1,
           kdfRkSafe_spqrSend_state hst_s.2.2.1 (kdfRkSafe_random T _), hst_s.2.2.2⟩ hJ5)
    · rcases inp with ⟨me, stateIdx⟩
      exact preserves_messageEncryptAbort (fun _ => jrk_append_rand) me stateIdx _ hJ
    · rcases inp with ⟨me, stateIdx, msgIdx, pqIdx, spqrMsgIdx⟩
      refine preserves_messageDecrypt_at me stateIdx msgIdx pqIdx spqrMsgIdx hJ
        (jrk_append_rand 32) (fun _ _ _ _ _ hSpqr => jrk_append_net (kdfRkSafe_spqrRecv_key hSpqr))
        (fun _ => jrk_append_nonSkip)
        fun st0 st c c' raw msg seed spqr' _ pqSalt m _ tr_t
          hst0 hraw_ak hparse hspec hCons hSpqr hmac hle_t hlt_t _ hle_t7 _ hJt => by
          have hst0_s := hJ.2.1 me st0 stateIdx hst0
          have hst0_T := trStateStoredAt_mono hprev_le hst0
          have hf_msg := parseTrSignalMsg_fields_rk hraw_ak
            (attackerKnows_imp_kdfRkSafe hprev_le hJ.1 hraw_ak) hparse
          have hcons_iff := consumeMessageKey_eq_and_kdfRkSafe (T := T) hCons
          have hck_safe : KdfRkSafe T c.chainKey := by
            rcases hspec with ⟨_, rfl, hfind⟩ | ⟨_, rfl, rfl⟩
            · exact hst0_s.2.2.2 c (List.mem_of_find?_eq_some hfind)
            · rcases messageDecrypt_dhPk_or_seed_attackerKnows hReachPre hraw_ak hparse hmac hcons_iff.1 with
                ⟨a, hrk_dhPk⟩ | hseed_ak
              · obtain ⟨_, t_old, _, hdhs0, _⟩ := hst0_s.1
                exact .kdfExtract_dhPk ⟨me, st0, stateIdx, a, t_old, hst0_T,
                  by rw [hrk_dhPk, hdhs0]; rfl⟩
              · exact hcons_iff.2.1.mp (attackerKnows_imp_kdfRkSafe hprev_le hJ.1 hseed_ak)
          refine ⟨jrk_logSkippedKeys _ _ _ _ _ _ _ _ hck_safe hJt, fun hJ7 => ?_⟩
          have hc'_safe := hcons_iff.2.2.mpr hck_safe
          have hspqr_eq : st.spqr = st0.spqr := by rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
          have hspqr' := kdfRkSafe_spqrRecv_state hSpqr (hspqr_eq ▸ hst0_s.2.2.1) hf_msg.1
          refine jrk_append_st me (stSafeRk_setRecvChain (?_ : StSafeRk T _ st) hc'_safe hspqr') hJ7
          rcases hspec with ⟨_, rfl, _⟩ | ⟨_, rfl, rfl⟩
          · exact stSafeRk_mono (Trace.length_le _ _ (Trace.le_trans _ _ _ hle_t hle_t7)) hst0_s
          · obtain ⟨hrk0, t_old, ht_old, hdhs0, _⟩ := hst0_s.1
            have hpk_v : ValidRkPk T msg.ratchetKey :=
              .inr (DY.Bytes.AttackerKnows_le _ tr_prev T hprev_le hf_msg.2)
            have hrk1 : RkTree T (createChain st0.rk msg.ratchetKey st0.dhs).1 := by
              rw [hdhs0]; exact .create t_old hrk0 hpk_v
            refine ⟨⟨.create tr_prev.length hrk1 hpk_v, tr_prev.length,
                Nat.lt_of_lt_of_le hlt_t (Trace.length_le _ _ hle_t7), rfl, .inr ⟨_, msg.ratchetKey, rfl⟩⟩,
              .kdfExtract_step ⟨st0.rk, msg.ratchetKey, t_old, tr_prev.length, ht_old,
                .inl ⟨me, st0, stateIdx, hst0_T, rfl⟩, by rw [← hdhs0]; rfl⟩,
              hst0_s.2.2.1, fun c0 hc0 => ?_⟩
            have hmem := List.mem_of_mem_drop hc0
            rw [List.mem_append, List.mem_singleton] at hmem
            rcases hmem with hmem | rfl
            · exact hst0_s.2.2.2 c0 hmem
            · exact hck_safe
    · rcases inp with ⟨me, stateIdx, msgIdx, evIdx, pqIdx, spqrMsgIdx⟩
      refine preserves_messageDecryptSkipped_at me stateIdx msgIdx evIdx pqIdx spqrMsgIdx hJ
        (fun _ _ _ _ hSpqr => jrk_append_net (kdfRkSafe_spqrRecv_key hSpqr))
        (fun _ => jrk_append_nonSkip)
        fun st raw msg _ _ _ _ _ spqr' _ _ _ hst hraw_ak hparse hSpqr hle04 hJ4 => ?_
      have hst_s := hJ.2.1 me st stateIdx hst
      have hf_msg := parseTrSignalMsg_fields_rk hraw_ak
        (attackerKnows_imp_kdfRkSafe hprev_le hJ.1 hraw_ak) hparse
      exact jrk_append_st me
        ⟨stRkDhsInv_mono (Trace.length_le _ _ hle04) hst_s.1, hst_s.2.1,
         kdfRkSafe_spqrRecv_state hSpqr hst_s.2.2.1 hf_msg.1, hst_s.2.2.2⟩ hJ4
    · rcases inp with ⟨me, stateIdx, k⟩
      exact step_exposeKey me stateIdx k hJ
        (fun st hst => jrk_append_net
          (kdfRkSafe_rk_of_stRkDhsInv (hJ.2.1 me st stateIdx hst).1 (trStateStoredAt_mono hprev_le hst))
          (jrk_append_nonSkip _ (by intros; rintro ⟨⟩) hJ))
        (fun st hst => jrk_append_net (kdfRkSafe_dhs_of_stRkDhsInv (hJ.2.1 me st stateIdx hst).1).1
          (jrk_append_nonSkip _ (by intros; rintro ⟨⟩) hJ))
        (fun st hst => jrk_append_net (hJ.2.1 me st stateIdx hst).2.1
          (jrk_append_nonSkip _ (by intros; rintro ⟨⟩) hJ))
        (fun st _ c hst hfind => jrk_append_net
          ((hJ.2.1 me st stateIdx hst).2.2.2 c (List.mem_of_find?_eq_some hfind))
          (jrk_append_nonSkip _ (by intros; rintro ⟨⟩) hJ))
    · rcases inp with ⟨me, stateIdx⟩
      exact step_exposeSpqr me stateIdx hJ fun st hst =>
        jrk_append_net (hJ.2.1 me st stateIdx hst).2.2.1 (jrk_append_nonSkip _ (by intros; rintro ⟨⟩) hJ)
    · exact step_exposeSkipped inp hJ fun s pk n seed rIdx src hev =>
        jrk_append_net (hJ.2.2 inp s pk n seed rIdx src hev) (jrk_append_nonSkip _ (by intros; rintro ⟨⟩) hJ)
    · exact step_compromiseIK inp.1 inp.2 hJ fun sk hst => by
        obtain ⟨_, rfl, _⟩ := hinv.stOK inp.1 { kind := .identity, sk } inp.2 hst
        exact jrk_append_net (kdfRkSafe_random T _) (jrk_append_pqEv _ hJ)
    · exact step_compromiseSPK inp.1 inp.2 hJ fun sk hst => by
        obtain ⟨_, rfl, _⟩ := hinv.stOK inp.1 { kind := .signedPrekey, sk } inp.2 hst
        exact jrk_append_net (kdfRkSafe_random T _) (jrk_append_pqEv _ hJ)
    · exact step_compromisePQSPK inp.1 inp.2 hJ fun sk hst => by
        obtain ⟨_, rfl, _⟩ := hinv.stOK inp.1 { kind := .pqPrekey, sk } inp.2 hst
        exact jrk_append_net (kdfRkSafe_random T _) (jrk_append_pqEv _ hJ)
    · exact step_compromiseOPK inp.1 inp.2 hJ fun sk hst _ => by
        obtain ⟨_, rfl, _⟩ := hinv.stOK inp.1 { kind := .oneTimePrekey, sk } inp.2 hst
        exact jrk_append_net (kdfRkSafe_random T _) (jrk_append_pqEv _ hJ)
    · exact preserves_breakDH (fun _ => jrk_append_pqEv _) _ hJ
    · exact preserves_breakKEM (fun _ => jrk_append_pqEv _) _ hJ
    · exact step_invertDH inp hJ fun pk sk _ _ hpk hdh =>
        jrk_append_net ((kdfRkSafe_dhPk_iff sk).mp
          (dhSkOf_eq_some hdh ▸ kdfRkSafe_x25519Key (attackerKnows_imp_kdfRkSafe hprev_le hJ.1 hpk))).1 hJ
    · exact step_invertKEM inp hJ fun pk sk _ _ hpk hkem =>
        jrk_append_net ((kdfRkSafe_kemPk_iff sk).mp
          (kemPkInvert_eq_some hkem ▸ attackerKnows_imp_kdfRkSafe hprev_le hJ.1 hpk)) hJ
    · omega

theorem kdfRkSafe_of_attackerKnows_reachable {T : ExecTrace} (hT : ReachableTrace T)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : KdfRkSafe T b :=
  attackerKnows_imp_kdfRkSafe (Trace.le_refl T) (JRk_reachable hT (Trace.le_refl T)).1 hAK

/-! ## Shape-Equality and Attacker-Knowledge Helpers -/

theorem shape_dh_pack_hsb (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    (gamma' i S g x.pack).shape =
      ({ pk := (gamma' i S g x.pk).shape, sk := (gamma' i S g x.sk).shape } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack :=
  Spine.shape_dhPack_c i S g x.pk x.sk

private theorem attackerKnows_hkdfBlock1_srk {tr : ExecTrace} {prk info : DY.Bytes}
    (hp : prk.AttackerKnows tr) (hi : info.AttackerKnows tr) :
    (hkdfBlock1 prk info).AttackerKnows tr :=
  KdfExtract.attacker_knows_kdfExtract prk _ tr hp
    (Concat.attacker_knows_concat info (litByte 1) tr hi (Literal.attacker_knows_literalToBytes _ tr))

private theorem attackerKnows_hkdfBlock2_srk {tr : ExecTrace} {prk info : DY.Bytes}
    (hp : prk.AttackerKnows tr) (hi : info.AttackerKnows tr) :
    (hkdfBlock2 prk info).AttackerKnows tr :=
  KdfExtract.attacker_knows_kdfExtract prk _ tr hp
    (Concat.attacker_knows_concat _ _ tr (attackerKnows_hkdfBlock1_srk hp hi)
      (Concat.attacker_knows_concat info (litByte 2) tr hi (Literal.attacker_knows_literalToBytes _ tr)))

theorem attackerKnows_createChain_of_prk {tr : ExecTrace} {rk pk sk : DY.Bytes}
    (hprk : (hmac rk (DiffieHellman.dh (X25519.normalizeX25519Key pk) sk)).AttackerKnows tr) :
    (createChain rk pk sk).1.AttackerKnows tr ∧ (createChain rk pk sk).2.AttackerKnows tr :=
  have hinfo : (lit "WhisperRatchet").AttackerKnows tr := Literal.attacker_knows_literalToBytes _ tr
  ⟨attackerKnows_hkdfBlock1_srk hprk hinfo, attackerKnows_hkdfBlock2_srk hprk hinfo⟩

theorem eq_randTerm32_of_shape_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : Nat) {u : DY.Bytes}
    (hsh : (gamma' i S g (randTerm t 32)).shape = (gamma' i S g u).shape) :
    randTerm t 32 = u := by
  rw [termShapeId_randTerm32 t i S g] at hsh
  exact (view?_random32_shape_eq_some_inv i S g u t
    (hsh ▸ DY.BytesView.view_pack (SubF := DY.Random.Random) { timestamp := t, size := 32 })).symm

section UnsealedSection3Helpers
unseal DY.Bytes

theorem trStateStoredAt_of_mem_availableStates {r₀ : ProtocolSetup} {ms : List Move} {st : TRState}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) :
    ∃ p j, TRStateStoredAt p st j (runTraceMoves r₀ ms) := by
  unfold availableStates storedStates DY.ExecTrace.getLocalStateAt at hst
  obtain ⟨⟨p, st'⟩, hls, rfl⟩ := List.mem_map.mp hst
  obtain ⟨j, _, he⟩ := List.mem_filterMap.mp hls
  simp only [Option.map_eq_some_iff] at he
  obtain ⟨⟨⟨p', st''⟩⟩, hat, heq⟩ := he; cases heq; exact ⟨p, j, hat⟩

end UnsealedSection3Helpers

end Symbolic.Swarm.CREF.TR.G1
