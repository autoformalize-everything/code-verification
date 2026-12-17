/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.X25519Covered -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.ModelSplit -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Bytes.AttackerKnowledge
import DY.ALaCarte.Basic
import DY.ALaCarte.Ordering
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Trace.BaseAttackerKnowledge
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.EquationalTheory.Literal
import DY.EquationalTheory.DiffieHellman
import Symbolic.Specifications.Model.EquationalTheory.X25519
public import Symbolic.Proofs.Swarm.CREF.ModelBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.Literal
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# `session_initiate` Accept Trace, X25519 OPK Variations, and OPK Choice

Characterizes `setupTrace` entry lookups and concretized bundle keys, relates X25519 u-coordinate
variations to `DY.X25519.x25519Variant`, evaluates the 9-entry `Composed.aliceStart` trace at
`shown = 35` with its 34-draw RNG correspondence, and selects the model OPK move (`ini_opkChoice`).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY DY.Comparse DY.Libsignal
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState BundleHandles AliceHandshakeOut encodeEC encodeKEM)
open DY.Libsignal.PQXDH.Refinement (preKeyBundleByteLength X25519TorsionShiftsRejected)
open DY.Libsignal.Refinement (ExternCryptoLawsHold torsionShift)
open DY.Libsignal.TripleRatchet (TREvent TRState x25519LowOrder)
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)

/-! ## `IniOkBin`, `setupTrace` lookups, and signed bundle keys -/

/-- Binary postcondition facts of an accepted `session_initiate` call used on the model side. -/
structure IniOkBin (bundle : HwBytes) (ds : List HwBytes) : Prop where
  lens : ds.map List.length = initiateFullDrawLengths
  bundle_len : bundle.length = preKeyBundleByteLength
  opk : BundleOpkAccepted bundle

theorem at?_of_setupTrace {T : Type} [ExecTraceTypes.Has T] {r : ProtocolSetup} {ms : List Move}
    {i : Nat} {e : T} (hat : (setupTrace r).at? i = some e) :
    (runTraceMoves r ms).at? i = some e := by
  have h := Trace.at?_le (EntryT := T) (setupTrace r) (runTraceMoves r ms) i
    (Symbolic.Swarm.Leaves.IC12Stage1MP.setupTrace_le_runTrace r ms)
  rwa [hat] at h

theorem setupRandomsAt_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupRandomsAt r =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        (if r.withOpk then [(22, 32)] else []) :=
  b1_setupRandomsAt_eq r hNe

private def ini_sentList (tr : ExecTrace) : List DY.Bytes :=
  List.filterMap (fun i => tr.getMessageSentAt i) (newIndices Trace.nil tr)

private theorem ini_sentList_append {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E) :
    ini_sentList (tr.append e) = ini_sentList tr ++
      ((TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Network.ExecEntryT).map
        (·.msg)).toList := by
  unfold ini_sentList; rw [TR.newIndices_nil_append, List.filterMap_append]
  have hc : List.filterMap (fun i => (tr.append e).getMessageSentAt i) (newIndices Trace.nil tr) =
      List.filterMap (fun i => tr.getMessageSentAt i) (newIndices Trace.nil tr) :=
    List.filterMap_congr fun i hi => by
      simp only [newIndices, DY.Trace.length_eq_1, Nat.sub_zero, List.mem_range'_1, Nat.zero_add] at hi
      simp only [DY.Trace.getMessageSentAt_eq_1, at?_append_of_lt tr e hi.2]
  rw [hc]; simp only [List.filterMap_cons, List.filterMap_nil, DY.Trace.getMessageSentAt_eq_1,
    at?_append_eq_of_eq tr e rfl]
  cases (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Network.ExecEntryT) <;> rfl

private theorem ini_sentList_append_net (tr : ExecTrace) (b : DY.Bytes) :
    ini_sentList (tr.append (TR.NetE b)) = ini_sentList tr ++ [b] := ini_sentList_append tr (TR.NetE b)

private theorem ini_sentList_append_nonNet {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hproj : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Network.ExecEntryT) = none) :
    ini_sentList (tr.append e) = ini_sentList tr := by
  rw [ini_sentList_append, hproj]; simp

local macro "ini_sent_tac" : tactic =>
  `(tactic| (
    simp only [Bool.false_eq_true, ↓reduceIte, TR.setupTr5, TR.setupTr4, TR.setupTr3, TR.setupTr2, TR.setupTr1]
    repeat first | rw [ini_sentList_append_net] | rw [ini_sentList_append_nonNet _ _ rfl]
    rw [show ini_sentList Trace.nil = [] by simp [ini_sentList, newIndices, DY.Trace.length_eq_1]]; rfl))

theorem setupPublic_4 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 4 = DY.DiffieHellman.dhPk (randTerm 10 32) := by
  change (ini_sentList (setupTrace r)).getD 4 _ = _
  rw [TR.setupTrace_eq r hNe]; cases r.withOpk <;> ini_sent_tac

abbrev setupPublic_5 := b1_setupPublic_5
abbrev setupPublic_6 := b1_setupPublic_6
abbrev setupPublic_7 := b1_setupPublic_7

theorem setupPublic_8 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) (hOpk : r.withOpk = true) :
    setupPublic r 8 = DY.DiffieHellman.dhPk (randTerm 22 32) := by
  change (ini_sentList (setupTrace r)).getD 8 _ = _
  rw [TR.setupTrace_eq r hNe, hOpk]; ini_sent_tac

theorem setupSecret_0 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupSecret r 0 = randTerm 0 32 :=
  (TR.setupSecret_eq r hNe).1
theorem setupSecret_1 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupSecret r 1 = randTerm 5 32 :=
  (TR.setupSecret_eq r hNe).2.1
theorem setupSecret_2 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupSecret r 2 = randTerm 10 32 :=
  (TR.setupSecret_eq r hNe).2.2.1
theorem setupSecret_4 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupSecret r 4 = randTerm 16 64 :=
  (TR.setupSecret_eq r hNe).2.2.2.1

private theorem ini_at?_append_of_some {E E' : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has E']
    {tr : ExecTrace} {e : E'} {i : Nat} {res : E} (h : tr.at? i = some res) :
    (tr.append e).at? i = some res := by
  have hle := Trace.at?_le (EntryT := E) tr (tr.append e) i (Trace.append_le tr e); rwa [h] at hle

local macro "setup_at?_tac" : tactic =>
  `(tactic| (
    dsimp only [Bool.false_eq_true, ↓reduceIte, TR.setupTr5, TR.setupTr4, TR.setupTr3, TR.setupTr2, TR.setupTr1]
    repeat' first
      | exact TR.at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1])
      | apply ini_at?_append_of_some))

theorem setupTrace_at?_4 (r : ProtocolSetup) (_hNe : r.alice ≠ r.bob) :
    ((setupTrace r).at? 4 : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) =
      some (ini_StE r.alice { kind := .identity, sk := randTerm 0 32 }) := by
  rw [TR.setupTrace_eq r _hNe]; cases r.withOpk <;> setup_at?_tac

theorem setupTrace_at?_6 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    ((setupTrace r).at? 6 : Option (DY.ProtocolEvent.ExecEntryT PQXDHEvent)) =
      some (ini_EvE (.IdentityRegistered r.bob (DY.DiffieHellman.dhPk (randTerm 5 32))
        (DY.Signature.vk (randTerm 5 32)) true)) := by
  rw [TR.setupTrace_eq r hNe]; cases r.withOpk <;> setup_at?_tac

theorem setupTrace_at?_14 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    ((setupTrace r).at? 14 : Option DY.Network.ExecEntryT) = some (ini_NetE (setupPublic r 4)) := by
  rw [setupPublic_4 r hNe, TR.setupTrace_eq r hNe]; cases r.withOpk <;> setup_at?_tac

theorem setupTrace_at?_15 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    ((setupTrace r).at? 15 : Option DY.Network.ExecEntryT) = some (ini_NetE (setupPublic r 5)) := by
  rw [setupPublic_5 r hNe, TR.setupTrace_eq r hNe]; cases r.withOpk <;> setup_at?_tac

theorem setupTrace_at?_20 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    ((setupTrace r).at? 20 : Option DY.Network.ExecEntryT) = some (ini_NetE (setupPublic r 6)) := by
  rw [setupPublic_6 r hNe, TR.setupTrace_eq r hNe]; cases r.withOpk <;> setup_at?_tac

theorem setupTrace_at?_21 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    ((setupTrace r).at? 21 : Option DY.Network.ExecEntryT) = some (ini_NetE (setupPublic r 7)) := by
  rw [setupPublic_7 r hNe, TR.setupTrace_eq r hNe]; cases r.withOpk <;> setup_at?_tac

theorem setupTrace_at?_25 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) (hOpk : r.withOpk = true) :
    ((setupTrace r).at? 25 : Option DY.Network.ExecEntryT) = some (ini_NetE (setupPublic r 8)) := by
  rw [setupPublic_8 r hNe hOpk, TR.setupTrace_eq r hNe, hOpk]; setup_at?_tac

theorem received_setupHandles (r : ProtocolSetup) (ms : List Move) (hNe : r.alice ≠ r.bob) :
    received (runTraceMoves r ms) [14, 15, 20, 21] =
      [setupPublic r 4, setupPublic r 5, setupPublic r 6, setupPublic r 7] := by
  simp [received,
    getMessageSentAt_of_at? (at?_of_setupTrace (ms := ms) (setupTrace_at?_14 r hNe)),
    getMessageSentAt_of_at? (at?_of_setupTrace (ms := ms) (setupTrace_at?_15 r hNe)),
    getMessageSentAt_of_at? (at?_of_setupTrace (ms := ms) (setupTrace_at?_20 r hNe)),
    getMessageSentAt_of_at? (at?_of_setupTrace (ms := ms) (setupTrace_at?_21 r hNe))]

theorem ini_gamma_sign (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (sk nonce msg : DY.Bytes) :
    gamma i S g (DY.Signature.sign sk nonce msg) = S.sign (gamma i S g sk) (gamma i S g nonce) (gamma i S g msg) := by
  unfold gamma gamma' DY.Signature.sign
  show ((({ sk := sk, nonce := nonce, msg := msg } : DY.Signature.Sign.SubF DY.Bytes).pack).rec
    (concretizeAll i S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign S) (concretizeAll i S g)]; rfl

theorem ini_gamma_encodeEC (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (pk : DY.Bytes) :
    gamma i S g (encodeEC pk) = 0x05#8 :: gamma i S g pk := by
  unfold encodeEC; rw [TR.gamma_concat, TR.gamma_litByte]; rfl

theorem ini_gamma_encodeKEM (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (pk : DY.Bytes) :
    gamma i S g (encodeKEM pk) = 0x08#8 :: gamma i S g pk := by
  unfold encodeKEM; rw [TR.gamma_concat, TR.gamma_litByte]; rfl

theorem compat_of_sigma_eq_lt {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (hNe : r.alice ≠ r.bob) (ms : List Move) {g g' : Ghost}
    (hC : GhostAndSemMatchSetup interpretation r S g) (_haddr : g'.addr = g.addr)
    (hσ : ∀ i j, i < (runTraceMoves r ms).length → g'.σ i j = g.σ i j) :
    GhostAndSemMatchSetup interpretation r S g' := by
  have hle := Trace.length_le _ _ (Symbolic.Swarm.Leaves.IC12Stage1MP.setupTrace_le_runTrace r ms)
  have hlen : (setupTrace r).length = if r.withOpk then 26 else 22 := by
    rw [TR.setupTrace_eq r hNe]
    cases r.withOpk <;> simp [TR.setupTr5, TR.setupTr4, TR.setupTr3, TR.setupTr2, TR.setupTr1,
      DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.length_eq_1]
  have hσ_s : ∀ p ∈ setupRandomsAt r, g'.σ p.1 p.2 = g.σ p.1 p.2 := fun ⟨i, sz⟩ hp =>
    hσ i sz (Nat.lt_of_lt_of_le (by
      rw [setupRandomsAt_eq r hNe] at hp; rw [hlen]
      cases hopk : r.withOpk <;>
        simp only [hopk, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp ⊢ <;> omega) hle)
  have hs : ∀ i sz, (i, sz) ∈ [(5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] → g'.σ i sz = g.σ i sz :=
    fun i sz h => hσ_s (i, sz) (by rw [setupRandomsAt_eq r hNe]; exact List.mem_append_left _ (List.mem_cons_of_mem _ h))
  have hkem : ∀ g₀ seed, gamma interpretation S g₀ (DY.PQKem.kemPk seed) = S.kemPk (gamma interpretation S g₀ seed) :=
    fun g₀ seed => by
      unfold gamma gamma' DY.PQKem.kemPk
      show ((({ sk := seed } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll interpretation S g₀)).bytes = _
      rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interpretation S g₀)]; rfl
  refine ⟨fun p hp => (hσ_s p hp).trans (hC.1 p hp), fun t ht => ?_, hC.2.2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · refine Eq.trans ?_ (hC.2.1 r.spkSigTerm (by simp))
    change gamma interpretation S g' (setupPublic r 5) = gamma interpretation S g (setupPublic r 5)
    rw [setupPublic_5 r hNe]
    simp only [ini_gamma_sign, ini_gamma_encodeEC, ini_gamma_dhPk, gamma_randTerm,
      hs 5 32 (by simp), hs 11 64 (by simp), hs 10 32 (by simp)]
  · refine Eq.trans ?_ (hC.2.1 r.pqpkPubTerm (by simp))
    change gamma interpretation S g' (setupPublic r 6) = gamma interpretation S g (setupPublic r 6)
    rw [setupPublic_6 r hNe]; simp only [hkem, gamma_randTerm, hs 16 64 (by simp)]
  · refine Eq.trans ?_ (hC.2.1 r.pqpkSigTerm (by simp))
    change gamma interpretation S g' (setupPublic r 7) = gamma interpretation S g (setupPublic r 7)
    rw [setupPublic_7 r hNe]
    simp only [ini_gamma_sign, ini_gamma_encodeKEM, hkem, gamma_randTerm,
      hs 5 32 (by simp), hs 17 64 (by simp), hs 16 64 (by simp)]

theorem gamma_setupSecret (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (hNe : r.alice ≠ r.bob) (S : OpaqueSymbolSemantics) (g : Ghost)
    (hC : GhostAndSemMatchSetup interpretation r S g) :
    gamma interpretation S g (setupSecret r 0) = secretBytes r 0 ∧
    gamma interpretation S g (setupSecret r 1) = secretBytes r 1 ∧
    gamma interpretation S g (setupSecret r 2) = secretBytes r 2 ∧
    gamma interpretation S g (setupSecret r 4) = secretBytes r 4 ∧
    (r.withOpk = true → gamma interpretation S g (setupSecret r 6) = secretBytes r 6) :=
  TR.gamma_setupSecret interpretation r S g hC hNe

theorem gamma_setupPublic_4 (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (hNe : r.alice ≠ r.bob) (S : OpaqueSymbolSemantics) (g : Ghost)
    (hC : GhostAndSemMatchSetup interpretation r S g) :
    gamma interpretation S g (setupPublic r 4) = pubBytes interpretation (secretBytes r 2) := by
  rw [setupPublic_4 r hNe, ← setupSecret_2 r hNe, ini_gamma_dhPk,
    (gamma_setupSecret interpretation r hNe S g hC).2.2.1]; rfl

theorem gamma_setupPublic_8 (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (hNe : r.alice ≠ r.bob) (hOpk : r.withOpk = true) (S : OpaqueSymbolSemantics) (g : Ghost)
    (hC : GhostAndSemMatchSetup interpretation r S g) :
    gamma interpretation S g (setupPublic r 8) = pubBytes interpretation (secretBytes r 6) := by
  rw [setupPublic_8 r hNe hOpk, ← (TR.setupSecret_eq r hNe).2.2.2.2 hOpk, ini_gamma_dhPk,
    (gamma_setupSecret interpretation r hNe S g hC).2.2.2.2 hOpk]; rfl

theorem bundleCore_of_honestBundle (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (hNe : r.alice ≠ r.bob) (S : OpaqueSymbolSemantics) (g : Ghost)
    (hC : GhostAndSemMatchSetup interpretation r S g) (bundle : HwBytes)
    (hbundle : HonestBundle interpretation r bundle) (hlen : bundle.length = preKeyBundleByteLength) :
    BundleSignedKeysMatch interpretation S g bundle
      (setupPublic r 4) (setupPublic r 5) (setupPublic r 6) (setupPublic r 7) := by
  obtain ⟨h46, h79, h147, h1716, _⟩ := hbundle hlen
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · rw [gamma_setupPublic_4 interpretation r hNe S g hC]; exact h46
  · rw [show setupPublic r 5 = r.spkSigTerm from rfl, hC.2.1 r.spkSigTerm (by simp)]; exact h79
  · rw [show setupPublic r 6 = r.pqpkPubTerm from rfl, hC.2.1 r.pqpkPubTerm (by simp)]; exact h147
  · rw [show setupPublic r 7 = r.pqpkSigTerm from rfl, hC.2.1 r.pqpkSigTerm (by simp)]; exact h1716

/-! ## Canonical X25519 OPK variations and attacker knowledge -/

theorem attackerKnows_compHwLit (bs : HwBytes) (tr : ExecTrace) : (compHwLit bs).AttackerKnows tr :=
  DY.Literal.attacker_knows_literalToBytes ⟨(bs.map UInt8.ofBitVec).toArray⟩ tr

theorem baseAttackerKnows_of_at?_net {msg : DY.Bytes} {idx : Nat} {tr : ExecTrace}
    (h : (tr.at? idx : Option DY.Network.ExecEntryT) = some (ini_NetE msg)) :
    DY.Trace.BaseAttackerKnows tr msg :=
  DY.Trace.prove_BaseAttackerKnows DY.Network.baseAttackerKnowledge tr (ini_NetE msg) msg idx h
    (by rw [DY.Network.baseAttackerKnowledge_attackerKnows])

private theorem ini_normalizeX25519Key_dhPk (sk : DY.Bytes) :
    DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk sk) = DY.DiffieHellman.dhPk sk := by
  have hv : (DY.DiffieHellman.dhPk sk).view? DY.X25519.Variant.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF ({ sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  unfold DY.X25519.normalizeX25519Key; rw [hv]

private theorem ini_bytesToLiteral_dhPk (sk : DY.Bytes) :
    DY.Literal.bytesToLiteral (DY.DiffieHellman.dhPk sk) = none := by
  have hv : (DY.DiffieHellman.dhPk sk).view? DY.Literal.Literal.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF ({ sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hv]

private theorem ini_x25519LowOrder_dhPk (sk : DY.Bytes) :
    x25519LowOrder (DY.DiffieHellman.dhPk sk) = false := by
  unfold x25519LowOrder; rw [ini_normalizeX25519Key_dhPk, ini_bytesToLiteral_dhPk]

theorem x25519LowOrder_x25519Variant_opkPub (r : ProtocolSetup) (hNe : r.alice ≠ r.bob)
    (hWith : r.withOpk = true) (v : Fin 4) :
    x25519LowOrder (DY.X25519.x25519Variant (setupPublic r 8) v) = false := by
  have hkey : DY.X25519.normalizeX25519Key (setupPublic r 8) = setupPublic r 8 := by
    rw [setupPublic_8 r hNe hWith]; exact ini_normalizeX25519Key_dhPk _
  have hnorm : DY.X25519.normalizeX25519Key (DY.X25519.x25519Variant (setupPublic r 8) v) = setupPublic r 8 := by
    simp only [DY.X25519.x25519Variant, hkey]; split
    · exact hkey
    · simp [DY.X25519.normalizeX25519Key, DY.BytesView.view_pack]
  unfold x25519LowOrder; rw [hnorm, setupPublic_8 r hNe hWith, ini_bytesToLiteral_dhPk]

unseal DY.Bytes in
local instance (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeVariant i) (concretizeAll i S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, x25519Funs, DY.Bytes.PartialFunction.combine_eq]; rfl⟩

theorem gamma_variant_pack (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (v : DY.X25519.Variant.SubF DY.Bytes) :
    gamma interpretation S g v.pack =
      variantBytes (torsionShift interpretation (gamma interpretation S g v.key) v.torsion) v.variation := by
  unfold gamma gamma'
  show ((v.pack).rec (concretizeAll interpretation S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeVariant interpretation) (concretizeAll interpretation S g)]; rfl

theorem gamma_x25519Variant_opkPub {interpretation : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interpretation) (hPubCanon : X25519PubCanonical interpretation)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) (hWith : r.withOpk = true)
    (S : OpaqueSymbolSemantics) (g : Ghost) (hC : GhostAndSemMatchSetup interpretation r S g)
    {opkBytes : HwBytes} (hlen32 : opkBytes.length = 32)
    (hu : x25519UCoord opkBytes = x25519UCoord (pubBytes interpretation (secretBytes r 6))) :
    gamma interpretation S g (DY.X25519.x25519Variant (setupPublic r 8) (keyVariation opkBytes)) =
      opkBytes := by
  set b₀ := pubBytes interpretation (secretBytes r 6)
  have hb₀ : b₀.length = 32 := hEq.x25519_public_key_length _
  have hle_b₀ : leBytes 32 (x25519UCoord b₀) = b₀ := by
    have hp := p25519_lt
    have hc : DY.X25519.leValue (b₀.map BitVec.toNat) < DY.X25519.p25519 :=
      hPubCanon (clamp (secretBytes r 6))
    have hmod : x25519UCoord b₀ = DY.X25519.leValue (b₀.map BitVec.toNat) := by
      unfold x25519UCoord DY.X25519.uCoord
      rw [Nat.mod_eq_of_lt (b := 2 ^ 255) (by omega), Nat.mod_eq_of_lt hc]
    rw [hmod, ← hb₀]; exact leBytes_leValue b₀
  have hvar : (if keyVariation opkBytes = 0 then leBytes 32 (x25519UCoord b₀)
      else variantBytes b₀ (keyVariation opkBytes)) = opkBytes := by
    have hL : keyValue opkBytes < 2 ^ 256 := by
      have := leValue_lt opkBytes; rw [hlen32] at this; unfold keyValue; omega
    have hb' : leBytes 32 (keyValue opkBytes) = opkBytes := hlen32 ▸ leBytes_leValue opkBytes
    have hu_def : x25519UCoord opkBytes = keyValue opkBytes % 2 ^ 255 % DY.X25519.p25519 := rfl
    have hp : DY.X25519.p25519 = 2 ^ 255 - 19 := rfl
    refine Eq.trans ?_ hb'
    unfold variantBytes keyVariation; simp only [hb₀, ↓reduceIte, ← hu]
    by_cases h1 : 2 ^ 255 ≤ keyValue opkBytes <;>
      by_cases h2 : DY.X25519.p25519 ≤ keyValue opkBytes % 2 ^ 255 <;>
      simp only [h1, h2, ↓reduceIte]
    all_goals
      try simp only [show (3 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 0 by decide,
        show (2 : Fin 4) ≠ 0 by decide, ↓reduceIte]
      apply congrArg (leBytes 32)
      try rw [show ((3 : Fin 4) : Nat) = 3 from rfl]
      try rw [show ((1 : Fin 4) : Nat) = 1 from rfl]
      try rw [show ((2 : Fin 4) : Nat) = 2 from rfl]
      rw [hp] at hu_def h2; try rw [hp]
      generalize keyValue opkBytes = L at *
      first
        | omega
        | (generalize x25519UCoord opkBytes = u at *;
           by_cases hc : u + (2 ^ 255 - 19) < 2 ^ 255 <;>
             simp (config := { decide := true }) only [hc, and_true, and_false, ↓reduceIte] <;> omega)
  have hkey_opk : DY.X25519.normalizeX25519Key (setupPublic r 8) = setupPublic r 8 := by
    rw [setupPublic_8 r hwf.1 hWith]; exact ini_normalizeX25519Key_dhPk _
  have hgam_opk := gamma_setupPublic_8 interpretation r hwf.1 hWith S g hC
  simp only [DY.X25519.x25519Variant, hkey_opk]
  by_cases hv : keyVariation opkBytes = 0 <;> simp only [hv, ↓reduceIte] at hvar ⊢
  · exact hgam_opk.trans (hle_b₀.symm.trans hvar)
  · rw [gamma_variant_pack]; unfold torsionShift; simpa [hgam_opk] using hvar

theorem slice_9_33_eq_ecKey {b : HwBytes} (hlen : b.length = preKeyBundleByteLength)
    (hb9 : b[9]? = some 5#8) :
    slice b 9 33 = ecKey (slice b 10 32) ∧ (slice b 10 32).length = 32 := by
  unfold preKeyBundleByteLength at hlen
  have hlt9 : 9 < b.length := by omega
  have h9 : b[9] = 5#8 := Option.some.inj ((List.getElem?_eq_getElem hlt9).symm.trans hb9)
  exact ⟨by unfold slice ecKey; rw [List.drop_eq_getElem_cons hlt9, h9]; rfl,
    by unfold slice; simp [List.length_take, List.length_drop, hlen]⟩

/-! ## Composed `aliceStart` symbolic execution -/

section AliceStartExec

attribute [local irreducible] Bind.bind

/-- The `AliceHandshakeOut` returned by `PQXDH.aliceHandshake` starting at `tr`. -/
def iniAliceOut (tr : ExecTrace) (ikA ikBPk spkPk pqPk : DY.Bytes) (opk : Option DY.Bytes) :
    AliceHandshakeOut :=
  let ek := randTerm tr.length 32
  let e := randTerm (tr.length + 1) 32
  { ikA := DY.DiffieHellman.dhPk ikA, ikB := ikBPk, spk := spkPk, pqpk := pqPk, opk,
    ek := DY.DiffieHellman.dhPk ek,
    ct := (DY.Libsignal.PQXDH.aliceAgreement ikA ek ikBPk spkPk pqPk opk e).1,
    keys := (DY.Libsignal.PQXDH.aliceAgreement ikA ek ikBPk spkPk pqPk opk e).2 }

theorem Runs.aliceHandshake {tr : ExecTrace} {a b : DY.Participant} {idH regB : Nat}
    {h : BundleHandles}
    {ikA ikBPk vkB spkPk spkSig pqPk pqSig : DY.Bytes} {opk : Option DY.Bytes} {honest : Bool}
    (hid : tr.at? idH = some (ini_StE a { kind := .identity, sk := ikA }))
    (hreg : tr.at? regB = some (ini_EvE (.IdentityRegistered b ikBPk vkB honest)))
    (hspk : tr.at? h.spk = some (ini_NetE spkPk)) (hspkSig : tr.at? h.spkSig = some (ini_NetE spkSig))
    (hpq : tr.at? h.pqpk = some (ini_NetE pqPk)) (hpqSig : tr.at? h.pqpkSig = some (ini_NetE pqSig))
    (hv1 : DY.Signature.verify vkB (encodeEC spkPk) spkSig = true)
    (hv2 : DY.Signature.verify vkB (encodeKEM pqPk) pqSig = true) (hopk : NetOpt tr h.opk opk)
    (hlow : x25519LowOrder spkPk = false) (hlowO : (opk.all fun o => !x25519LowOrder o) = true) :
    Runs (DY.Libsignal.PQXDH.aliceHandshake a b idH regB h) tr (iniAliceOut tr ikA ikBPk spkPk pqPk opk)
      ((tr.append (ini_RndE 32)).append (ini_RndE 32)) := by
  rcases h with ⟨_, _, _, _, oi⟩
  rcases oi with _ | i <;> rcases opk with _ | o <;> simp only [NetOpt] at hopk
  all_goals
    unfold DY.Libsignal.PQXDH.aliceHandshake
    refine Runs.bind (Runs.getKey hid) (Runs.bind (Runs.ini_lookupIdentity hreg)
      (Runs.bind (Runs.ini_receiveMessage hspk) (Runs.bind (Runs.ini_receiveMessage hspkSig)
        (Runs.bind (Runs.ini_receiveMessage hpq) (Runs.bind (Runs.ini_receiveMessage hpqSig)
          (Runs.bind (Runs.guard _ hv1) (Runs.bind (Runs.guard _ hv2) ?_)))))))
    dsimp only; try refine Runs.bind (Runs.ini_receiveMessage hopk) ?_
    have hlow' : (!DY.Libsignal.PQXDH.x25519LowOrder spkPk) = true := by
      change (!x25519LowOrder spkPk) = true; rw [hlow]; rfl
    exact Runs.bind (Runs.pure _ _) (Runs.bind (Runs.genRand _ _)
      (Runs.bind (Runs.guard _ hlow') (Runs.bind (Runs.guard _ hlowO) (Runs.bind (Runs.genRand _ _) (by
        convert Runs.pure (iniAliceOut tr ikA ikBPk spkPk pqPk _)
          ((tr.append (ini_RndE 32)).append (ini_RndE 32)) using 2
        simp [iniAliceOut, DY.Trace.append_eq_1, DY.Trace.length_eq_2])))))

/-- Initial `TRState` stored by `Composed.aliceStart` starting at `tr`. -/
@[expose] def iniAliceStartState (tr : ExecTrace) (b : DY.Participant) (o : AliceHandshakeOut) :
    TRState :=
  let dhsA := randTerm (tr.length + 2) 32
  let (rkA, cksA) := DY.Libsignal.TripleRatchet.createChain o.keys.rk o.spk dhsA
  { peer := b, myIk := DY.Libsignal.PQXDH.serializedIk o.ikA,
    peerIk := DY.Libsignal.PQXDH.serializedIk o.ikB,
    rk := rkA, dhs := dhsA, cks := cksA, ns := 0, pn := 0,
    sid := Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk,
    initiator := true, rIdx := 1,
    recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
    spqr := DY.Spqr.spqrInit o.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B }

/-- Exact 9-entry post-trace produced by `Composed.aliceStart` starting at `tr`. -/
@[expose] def iniAliceStartTr (tr : ExecTrace) (a b : DY.Participant) (o : AliceHandshakeOut) :
    ExecTrace :=
  let dhsA := randTerm (tr.length + 2) 32
  let stA := iniAliceStartState tr b o
  ((((((((tr.append (ini_RndE 32)).append (ini_RndE 32)).append (ini_RndE 32)).append
    (ini_NetE o.ek)).append (ini_NetE o.ct)).append
    (ini_EvE (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys))).append
    (ini_TREvE (.InitSession a b (DY.DiffieHellman.dhPk dhsA) o.spk))).append
    (ini_CEvE (.HandshakeSession (stA.sessionInfo a) (tr.length + 5)))).append
    (ini_TRStE a stA)

theorem Runs.aliceStart {tr : ExecTrace} {a b : DY.Participant} {idH regB : Nat}
    {h : BundleHandles}
    {ikA ikBPk vkB spkPk spkSig pqPk pqSig : DY.Bytes} {opk : Option DY.Bytes} {honest : Bool}
    (hid : tr.at? idH = some (ini_StE a { kind := .identity, sk := ikA }))
    (hreg : tr.at? regB = some (ini_EvE (.IdentityRegistered b ikBPk vkB honest)))
    (hspk : tr.at? h.spk = some (ini_NetE spkPk)) (hspkSig : tr.at? h.spkSig = some (ini_NetE spkSig))
    (hpq : tr.at? h.pqpk = some (ini_NetE pqPk)) (hpqSig : tr.at? h.pqpkSig = some (ini_NetE pqSig))
    (hv1 : DY.Signature.verify vkB (encodeEC spkPk) spkSig = true)
    (hv2 : DY.Signature.verify vkB (encodeKEM pqPk) pqSig = true) (hopk : NetOpt tr h.opk opk)
    (hlow : x25519LowOrder spkPk = false) (hlowO : (opk.all fun o => !x25519LowOrder o) = true) :
    Runs (DY.Libsignal.Composed.aliceStart a b idH regB h) tr (tr.length + 8)
      (iniAliceStartTr tr a b (iniAliceOut tr ikA ikBPk spkPk pqPk opk)) := by
  sym_zeta_simp [DY.Libsignal.Composed.aliceStart_eq_inline]
  refine Runs.bind (Runs.aliceHandshake hid hreg hspk hspkSig hpq hpqSig hv1 hv2 hopk hlow hlowO) ?_
  dsimp only
  refine Runs.bind (Runs.genRand _ 32) (Runs.bind (Runs.sendMessage _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.ini_traceLength _)
      (Runs.bind (Runs.logPQEvent _ _) (Runs.bind (Runs.logTREvent _ _)
        (Runs.bind (Runs.logCEvent _ _) ?_))))))
  convert Runs.storeTRState _ a (iniAliceStartState tr b (iniAliceOut tr ikA ikBPk spkPk pqPk opk)) using 1 <;>
    simp [iniAliceStartTr, iniAliceStartState, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.add_assoc]

private theorem next_aliceStart_on_runTrace {r : ProtocolSetup} {ms : List Move} (hNe : r.alice ≠ r.bob)
    (shown : Nat) {oi : Option Nat} {opk : Option DY.Bytes} (hopk : NetOpt (runTraceMoves r ms) oi opk)
    (hlow : (opk.all fun o => !x25519LowOrder o) = true) :
    let tr := runTraceMoves r ms
    let h : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi }
    (Move.aliceStart r.alice r.bob 4 6 h shown).next tr = iniAliceStartTr tr r.alice r.bob
        (iniAliceOut tr (randTerm 0 32) (DY.DiffieHellman.dhPk (randTerm 5 32))
          (DY.DiffieHellman.dhPk (randTerm 10 32)) (DY.PQKem.kemPk (randTerm 16 64)) opk) :=
  (Runs.bind (Runs.aliceStart (h := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi })
    (at?_of_setupTrace (setupTrace_at?_4 r hNe)) (at?_of_setupTrace (setupTrace_at?_6 r hNe))
    (setupPublic_4 r hNe ▸ at?_of_setupTrace (setupTrace_at?_14 r hNe))
    (setupPublic_5 r hNe ▸ at?_of_setupTrace (setupTrace_at?_15 r hNe))
    (setupPublic_6 r hNe ▸ at?_of_setupTrace (setupTrace_at?_20 r hNe))
    (setupPublic_7 r hNe ▸ at?_of_setupTrace (setupTrace_at?_21 r hNe))
    (DY.Signature.verify_sign _ _ _) (DY.Signature.verify_sign _ _ _)
    hopk (ini_x25519LowOrder_dhPk _) hlow) (Runs.pure () _)).2

end AliceStartExec

theorem length_iniAliceStartTr (tr : ExecTrace) (a b : DY.Participant) (o : AliceHandshakeOut) :
    (iniAliceStartTr tr a b o).length = tr.length + 9 := length_aliceStartTrOfOut tr a b o

theorem newIndices_iniAliceStartTr (tr : ExecTrace) (a b : DY.Participant) (o : AliceHandshakeOut) :
    newIndices tr (iniAliceStartTr tr a b o) =
      [tr.length, tr.length + 1, tr.length + 2, tr.length + 3, tr.length + 4,
       tr.length + 5, tr.length + 6, tr.length + 7, tr.length + 8] :=
  newIndices_aliceStartTrOfOut tr a b o

theorem newRandoms_iniAliceStartTr (tr : ExecTrace) (a b : DY.Participant) (o : AliceHandshakeOut) :
    newRandoms tr (iniAliceStartTr tr a b o) =
      [(randTerm tr.length 32, 32), (randTerm (tr.length + 1) 32, 32),
       (randTerm (tr.length + 2) 32, 32)] :=
  newRandoms_aliceStartTrOfOut tr a b o

theorem getEventAt_pq_iniAliceStartTr (tr : ExecTrace) (a b : DY.Participant) (o : AliceHandshakeOut) :
    let tr' := iniAliceStartTr tr a b o
    tr'.getEventAt PQXDHEvent tr.length = none ∧ tr'.getEventAt PQXDHEvent (tr.length + 1) = none ∧
    tr'.getEventAt PQXDHEvent (tr.length + 2) = none ∧ tr'.getEventAt PQXDHEvent (tr.length + 3) = none ∧
    tr'.getEventAt PQXDHEvent (tr.length + 4) = none ∧
    tr'.getEventAt PQXDHEvent (tr.length + 5) =
      some (.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) ∧
    tr'.getEventAt PQXDHEvent (tr.length + 6) = none ∧ tr'.getEventAt PQXDHEvent (tr.length + 7) = none ∧
    tr'.getEventAt PQXDHEvent (tr.length + 8) = none :=
  getEventAt_pq_aliceStartTrOfOut tr a b o

theorem eventIdx_isAliceDone_iniAliceStartTr (tr : ExecTrace) (a b : DY.Participant) (o : AliceHandshakeOut) :
    eventIdx isAliceDone tr (iniAliceStartTr tr a b o) = some (tr.length + 5) :=
  eventIdx_isAliceDone_aliceStartTrOfOut tr a b o

theorem exposures_iniAliceStartTr (tr : ExecTrace) (a b : DY.Participant) (o : AliceHandshakeOut) :
    exposures tr (iniAliceStartTr tr a b o) = [] :=
  exposures_aliceStartTrOfOut tr a b o

theorem vis_aliceStart_35_on_runTrace {r : ProtocolSetup} {ms : List Move} (hNe : r.alice ≠ r.bob)
    {oi : Option Nat} {opk : Option DY.Bytes} (hopk : NetOpt (runTraceMoves r ms) oi opk)
    (hlow : (opk.all fun o => !x25519LowOrder o) = true) :
    let tr := runTraceMoves r ms
    let h : BundleHandles := { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi }
    (Move.aliceStart r.alice r.bob 4 6 h 35).vis tr =
      (⟨.recv, received tr ([14, 15, 20, 21] ++ oi.toList), .bundle, none⟩ : VisEntry) ::
        (rngEntry (randTerm tr.length 32) :: kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) :=
  vis_aliceStart_35 (next_aliceStart_on_runTrace hNe 35 hopk hlow)

theorem moveOK_aliceStart_35_on_runTrace {r : ProtocolSetup} {ms : List Move} (hNe : r.alice ≠ r.bob)
    {oi : Option Nat} {opk : Option DY.Bytes} (hopk : NetOpt (runTraceMoves r ms) oi opk)
    (hlow : (opk.all fun o => !x25519LowOrder o) = true) :
    Symbolic.Swarm.Leaves.IC12Stage1MP.MoveOK r (.aliceStart r.alice r.bob 4 6
        { spk := 14, spkSig := 15, pqpk := 20, pqpkSig := 21, opk := oi } 35)
      (runTraceMoves r ms) := by
  refine ⟨rfl, ⟨by decide, fun i hi => ?_⟩, rfl, trivial, trivial⟩
  rw [next_aliceStart_on_runTrace hNe 35 hopk hlow, eventIdx_isAliceDone_iniAliceStartTr] at hi
  cases hi; rw [vis_aliceStart_35_on_runTrace hNe hopk hlow]
  exact ⟨{ rngEntry (randTerm ((runTraceMoves r ms).length + 2) 32) with
    anchor := some ((runTraceMoves r ms).length + 5) }, by simp, rfl⟩

theorem ini_forall₂_initiate_rng_34 (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ts : Nat) (ds : List HwBytes)
    (hds : ds.map List.length = initiateFullDrawLengths) (hσ0 : g.σ ts 32 = ds.getD 0 [])
    (hσ1 : g.σ (ts + 1) 32 = entropyBytes ds) (hσ2 : g.σ (ts + 2) 32 = ds.getD 33 []) :
    List.Forall₂ (EventMatchesEntry interpretation r S g) (ds.map MachineEvent.rng)
      (rngEntry (randTerm ts 32) :: kyberCoinEntries (randTerm (ts + 1) 32) ++
        [{ rngEntry (randTerm (ts + 2) 32) with anchor := some (ts + 5) }]) := by
  have hds_len : ds.length = 34 := by simpa [initiateFullDrawLengths] using congrArg List.length hds
  have hkc_len : (kyberCoinEntries (randTerm (ts + 1) 32)).length = 32 := by simp [kyberCoinEntries]
  refine forall₂_of_getElem? (by simp [hds_len, hkc_len]) fun i e v he hv => ?_
  rw [List.getElem?_map] at he; obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp he
  have hd_getD : ds.getD i [] = d := by rw [List.getD_eq_getElem?_getD, hd, Option.getD_some]
  have hd_len : d.length = initiateFullDrawLengths.getD i 0 := hd_getD ▸ length_getD_of_map_length hds i
  rcases i with _ | j
  · simp only [List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hv; subst hv
    refine ⟨rfl, ?_⟩; dsimp only [rngEntry, List.map]; rw [gamma_randTerm]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hσ0, hd_getD]; rfl
  · simp only [List.cons_append, List.getElem?_cons_succ] at hv
    by_cases hj : j < 32
    · rw [List.getElem?_append_left (by simp [hkc_len, hj])] at hv; unfold kyberCoinEntries at hv
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hv; subst hv
      have hd4 : d.length = 4 := hd_len.trans (initiateFullDrawLengths_getD_succ hj)
      refine ⟨rfl, hd4, randTerm (ts + 1) 32, rfl, by rw [gamma_randTerm]; simp [hσ1], ?_⟩
      dsimp only [eventBytes]; rw [List.head?_eq_getElem?, gamma_randTerm]
      simp only [Nat.reduceEqDiff, ↓reduceIte, hσ1, ← hd_getD]
      exact (getElem?_entropyBytes ds hj (hd_getD.symm ▸ hd4)).symm
    · rw [List.getElem?_append_right (by simp [hkc_len]; omega), hkc_len] at hv
      rcases hsub : j - 32 with _ | _
      · have hj32 : j = 32 := by have := (List.getElem?_eq_some_iff.mp hd).1; omega
        subst hj32; rw [hsub] at hv; cases hv
        refine ⟨rfl, ?_⟩; dsimp only [rngEntry, List.map]; rw [gamma_randTerm]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hσ2, hd_getD]; rfl
      · rw [hsub] at hv; cases hv

abbrev aliceStart_reachable := @b5_aliceStart_reachable

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF.CliPure.IniPure

open Symbolic.Swarm.CREF
open DY DY.Comparse DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.PQXDH.Refinement (X25519TorsionShiftsRejected)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.TripleRatchet (x25519LowOrder)
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.Leaves.IC12Stage1MP (runTrace_snoc)

/-- External primitive laws required by `session_initiate` (`ExternContractsHoldCli`). -/
abbrev PureExternContracts (interp : ExternInterpretation) : Prop :=
  ExternCryptoLawsHold interp ∧ X25519PubCanonical interp ∧ X25519TorsionShiftsRejected interp

theorem ini_opkChoice (interpretation : ExternInterpretation)
    (hext : PureExternContracts interpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r)
    {S : OpaqueSymbolSemantics} (who : List Participant) (g : Ghost) (ms : List Move)
    (acc : List MachineEvent) (bundle : HwBytes) (ds : List HwBytes)
    (hm : MatchedPrefix interpretation r S who g ms acc)
    (hhon : HonestBundle interpretation r bundle) (hok : IniOkBin bundle ds) :
    ∃ (ms_opk : List Move) (oi : Option Nat) (opk : Option DY.Bytes),
      (ms_opk = [] ∨ ∃ t, ms_opk = [.attackerSend t] ∧ t.AttackerKnows (runTraceMoves r ms)) ∧
      MatchedPrefix interpretation r S who g (ms ++ ms_opk) acc ∧
      NetOpt (runTraceMoves r (ms ++ ms_opk)) oi opk ∧
      (opk.all fun o => !x25519LowOrder o) = true ∧
      ∀ g' : Ghost, g'.addr = g.addr →
        (∀ i j, i < (runTraceMoves r (ms ++ ms_opk)).length → g'.σ i j = g.σ i j) →
        PreKeyBundleLayoutMatches interpretation S g' bundle
          (received (runTraceMoves r (ms ++ ms_opk)) ([14, 15, 20, 21] ++ oi.toList)) := by
  have hNe := hwf.1
  rcases hok.opk with h0 | ⟨h1, hb9, hlowLit⟩
  · refine ⟨[], none, none, Or.inl rfl, by simpa using hm, trivial, rfl, fun g' haddr hσ => ?_⟩
    have hC' := compat_of_sigma_eq_lt hNe (ms ++ []) hm.1 haddr hσ
    rw [List.append_nil, Option.toList, List.append_nil, received_setupHandles r ms hNe]
    exact ⟨bundleCore_of_honestBundle interpretation r hNe _ g' hC' bundle hhon hok.bundle_len, h0⟩
  · obtain ⟨hslice, hlen32⟩ := slice_9_33_eq_ecKey hok.bundle_len hb9
    let opkBytes := slice bundle 10 32
    by_cases hDirect : r.withOpk = true ∧ opkBytes = pubBytes interpretation (secretBytes r 6)
    · rcases hDirect with ⟨hWith, hBytes⟩
      refine ⟨[], some 25, some (setupPublic r 8), Or.inl rfl, by simpa using hm,
        by simp only [NetOpt, List.append_nil]; exact at?_of_setupTrace (setupTrace_at?_25 r hNe hWith),
        by simp only [Option.all, setupPublic_8 r hNe hWith, ini_x25519LowOrder_dhPk]; rfl,
        fun g' haddr hσ => ?_⟩
      have hC' := compat_of_sigma_eq_lt hNe (ms ++ []) hm.1 haddr hσ
      rw [show received (runTraceMoves r (ms ++ [])) ([14, 15, 20, 21] ++ (some 25).toList) =
            received (runTraceMoves r (ms ++ [])) [14, 15, 20, 21] ++
            received (runTraceMoves r (ms ++ [])) [25] from List.filterMap_append,
        received_setupHandles r (ms ++ []) hNe]
      simp only [received, getMessageSentAt_of_at? (at?_of_setupTrace (ms := ms ++ []) (setupTrace_at?_25 r hNe hWith)),
        List.filterMap_cons, List.filterMap_nil, List.cons_append, List.nil_append]
      exact ⟨bundleCore_of_honestBundle interpretation r hNe _ g' hC' bundle hhon hok.bundle_len, h1,
        by rw [gamma_setupPublic_8 interpretation r hNe hWith _ g' hC', ← hBytes]; exact hslice⟩
    · suffices ∃ opkTerm : DY.Bytes, opkTerm.AttackerKnows (runTraceMoves r ms) ∧
          x25519LowOrder opkTerm = false ∧
          (∀ g' : Ghost, GhostAndSemMatchSetup interpretation r S g' →
            gamma interpretation S g' opkTerm = opkBytes) by
        obtain ⟨opkTerm, hknows, hlow, hγ⟩ := this
        let ms_opk : List Move := [.attackerSend opkTerm]
        have hreach' : (runTraceMoves r (ms ++ ms_opk)).Reachable reachability :=
          runTrace_snoc r ms (.attackerSend opkTerm) ▸ attackerSend_reachable hm.2.1.2.2.1.1 hknows
        have hsent : (runTraceMoves r (ms ++ ms_opk)).getMessageSentAt (runTraceMoves r ms).length =
            some opkTerm := runTrace_snoc r ms _ ▸ getMessageSentAt_attackerSend _ _
        refine ⟨ms_opk, some (runTraceMoves r ms).length, some opkTerm, Or.inr ⟨opkTerm, rfl, hknows⟩,
          Symbolic.Swarm.Leaves.IC12Stage1MP.matchedPrefix_attackerSend hm hreach', ?_,
          by simp [Option.all, hlow], fun g' haddr hσ => ?_⟩
        · simp only [ms_opk, NetOpt, runTrace_snoc, Symbolic.Swarm.Leaves.IC12Stage1MP.attackerSend_next]
          exact at?_append_self _ _
        · have hC' := compat_of_sigma_eq_lt hNe (ms ++ ms_opk) hm.1 haddr hσ
          rw [show received (runTraceMoves r (ms ++ ms_opk)) ([14, 15, 20, 21] ++ (some (runTraceMoves r ms).length).toList) =
                received (runTraceMoves r (ms ++ ms_opk)) [14, 15, 20, 21] ++
                received (runTraceMoves r (ms ++ ms_opk)) [(runTraceMoves r ms).length] from List.filterMap_append,
            received_setupHandles r (ms ++ ms_opk) hNe]
          simp only [received, hsent, List.filterMap_cons, List.filterMap_nil, List.cons_append, List.nil_append]
          exact ⟨bundleCore_of_honestBundle interpretation r hNe _ g' hC' bundle hhon hok.bundle_len, h1,
            by rw [hγ g' hC']; exact hslice⟩
      by_cases hHonU : r.withOpk = true ∧ x25519UCoord opkBytes = x25519UCoord (pubBytes interpretation (secretBytes r 6))
      · rcases hHonU with ⟨hWith, huOf⟩
        exact ⟨DY.X25519.x25519Variant (setupPublic r 8) (keyVariation opkBytes),
          DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ _
            ⟨setupPublic r 8, keyVariation opkBytes, 0,
              by simp [DY.X25519.x25519Variant, DY.X25519.x25519TorsionVariant],
              DY.Bytes.AttackerKnows.prove_from_base _ _
                (baseAttackerKnows_of_at?_net (at?_of_setupTrace (setupTrace_at?_25 r hNe hWith)))⟩,
          x25519LowOrder_x25519Variant_opkPub r hNe hWith _,
          fun g' hC' => gamma_x25519Variant_opkPub hext.1 hext.2.1 hwf hWith _ g' hC' hlen32 huOf⟩
      · exact ⟨compHwLit opkBytes, attackerKnows_compHwLit opkBytes _, hlowLit,
          fun g' _ => gamma_compHwLit interpretation _ g' opkBytes⟩

end Symbolic.Swarm.CREF.CliPure.IniPure
