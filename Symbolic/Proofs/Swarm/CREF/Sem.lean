/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.ModelProofDefs
public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
import DY.Bytes.Basic
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil

/-!
# Composed Opaque Symbol Semantics

Defines `SemReady` and the concrete `OpaqueSymbolSemantics` instance `compSemOf` built from shared
SPQR byte operations and setup KEM/signature tables, and proves `compSemOf_ready` under
`ProtocolSetupWF`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.SHARED.SpqrBytes
  (spqrInitOf spqrChainKeyOf spqrSendStateOf spqrSendKeyOf spqrSendMsgOf spqrRecvStateOf spqrRecvKeyOf)
open DY.Bytes.PartialFunction (combine_eq)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState encodeEC encodeKEM)
open DY.TraceEntryHas (proj)

/-- `S` is compatible with every ghost that agrees with the records on the setup's fresh values. -/
@[expose] def SemReady (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics) : Prop :=
  ∀ g : Ghost, (∀ p ∈ setupRandomsAt r, g.σ p.1 p.2 = r.fresh p.1 p.2) → GhostAndSemMatchSetup interpretation r S g

/-- Concrete `OpaqueSymbolSemantics` for composed refinement, combining SPQR byte operations from
`Symbolic.Swarm.SHARED.SpqrBytes` with setup-compatible KEM and signature functions. -/
@[expose] def compSemOf (interpretation : ExternInterpretation) (r : ProtocolSetup) : OpaqueSymbolSemantics where
  init := spqrInitOf interpretation
  chainKey := spqrChainKeyOf interpretation
  sendState := spqrSendStateOf interpretation
  sendKey := spqrSendKeyOf interpretation
  sendMsg := spqrSendMsgOf interpretation
  recvState := spqrRecvStateOf interpretation
  recvKey := spqrRecvKeyOf interpretation
  kemPk := fun sk => if sk = r.fresh 16 64 then r.opaqueBytes (setupPublic r 6) else 0xFF#8 :: sk
  kemDecap := fun _ ct => (kyberDecapsBytes interpretation r ct).getD []
  vk := fun sk => pubBytes interpretation (clamp sk)
  sign := fun _sk nonce msg =>
    match msg with
    | 0x05#8 :: _ => r.opaqueBytes (setupPublic r 5)
    | 0x08#8 :: _ => r.opaqueBytes (setupPublic r 7)
    | _ => if nonce = r.fresh 11 64 then r.opaqueBytes (setupPublic r 5) else r.opaqueBytes (setupPublic r 7)

/-! ## Private helpers for `gamma` unfolding -/

unseal DY.Bytes in
private instance (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction concretizeLit (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, litFuns, combine_eq]; rfl⟩

unseal DY.Bytes in
private instance (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction concretizeConcat (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, concatFuns, combine_eq]; rfl⟩

unseal DY.Bytes in
private instance (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeKemPk S) (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, kemFuns, combine_eq]; rfl⟩

unseal DY.Bytes in
private instance (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.SubFunction (concretizeSign S) (concretizeAll interpretation S g) :=
  @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [concretizeAll, allFuns, sigFuns, combine_eq]; rfl⟩

private theorem b1_gamma_kemPk (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (seed : DY.Bytes) :
    gamma interpretation S g (DY.PQKem.kemPk seed) = S.kemPk (gamma interpretation S g seed) := by
  unfold gamma gamma' DY.PQKem.kemPk
  show ((({ sk := seed } : DY.PQKem.Pk.SubF DY.Bytes).pack).rec (concretizeAll interpretation S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interpretation S g)]
  rfl

private theorem b1_gamma_sign (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (sk nonce msg : DY.Bytes) :
    gamma interpretation S g (DY.Signature.sign sk nonce msg) =
      S.sign (gamma interpretation S g sk) (gamma interpretation S g nonce) (gamma interpretation S g msg) := by
  unfold gamma gamma' DY.Signature.sign
  show ((({ sk := sk, nonce := nonce, msg := msg } : DY.Signature.Sign.SubF DY.Bytes).pack).rec
    (concretizeAll interpretation S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign S) (concretizeAll interpretation S g)]
  rfl

private theorem b1_gamma_lit_concat (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (b : ByteArray) (pk : DY.Bytes) :
    gamma interpretation S g (DY.Concat.concat (DY.Literal.literalToBytes b) pk) =
      ofByteArray b ++ gamma interpretation S g pk := by
  have hcat : ∀ l r, gamma interpretation S g (DY.Concat.concat l r) =
      gamma interpretation S g l ++ gamma interpretation S g r := fun l r => by
    unfold gamma gamma'
    show ((({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack).rec
      (concretizeAll interpretation S g)).bytes = _
    rw [DY.Bytes.rec_eq concretizeConcat (concretizeAll interpretation S g)]
    rfl
  rw [hcat]
  congr 1
  unfold gamma gamma' DY.Literal.literalToBytes
  show ((({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack).rec (concretizeAll interpretation S g)).bytes = _
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll interpretation S g)]
  rfl

/-! ## Explicit setup traces and setup evaluation lemmas -/

abbrev b1_EvE (ev : PQXDHEvent) : DY.ProtocolEvent.ExecEntryT PQXDHEvent := DY.ProtocolEvent.ExecEntryT.mk ev
abbrev b1_NetE (b : DY.Bytes) : DY.Network.ExecEntryT := DY.Network.ExecEntryT.mk b
abbrev b1_StE (me : DY.Participant) (st : PQXDHState) :=
  DY.PersistentGlobalState.State.ExecEntryT.mk
    ({ participant := me, state := st } : DY.PersistentLocalState.LocalState PQXDHState)
abbrev b1_RndE (n : Nat) : DY.Random.ExecEntryT := DY.Random.ExecEntryT.mk n

@[expose] def b1_setupTr1 (a : DY.Participant) : ExecTrace :=
  ((((Trace.nil.append (b1_RndE 32)).append (b1_EvE (.IdentityRegistered a (DY.DiffieHellman.dhPk (randTerm 0 32))
      (DY.Signature.vk (randTerm 0 32)) true))).append
    (b1_NetE (DY.DiffieHellman.dhPk (randTerm 0 32)))).append
    (b1_NetE (DY.Signature.vk (randTerm 0 32)))).append
    (b1_StE a { kind := .identity, sk := randTerm 0 32 })

@[expose] def b1_setupTr2 (a b : DY.Participant) : ExecTrace :=
  (((((b1_setupTr1 a).append (b1_RndE 32)).append
    (b1_EvE (.IdentityRegistered b (DY.DiffieHellman.dhPk (randTerm 5 32))
      (DY.Signature.vk (randTerm 5 32)) true))).append
    (b1_NetE (DY.DiffieHellman.dhPk (randTerm 5 32)))).append
    (b1_NetE (DY.Signature.vk (randTerm 5 32)))).append
    (b1_StE b { kind := .identity, sk := randTerm 5 32 })

@[expose] def b1_setupTr3 (a b : DY.Participant) : ExecTrace :=
  ((((((b1_setupTr2 a b).append (b1_RndE 32)).append (b1_RndE 64)).append
    (b1_EvE (.SignedPrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 10 32))))).append
    (b1_StE b { kind := .signedPrekey, sk := randTerm 10 32 })).append
    (b1_NetE (DY.DiffieHellman.dhPk (randTerm 10 32)))).append
    (b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64) (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))))

@[expose] def b1_setupTr4 (a b : DY.Participant) : ExecTrace :=
  ((((((b1_setupTr3 a b).append (b1_RndE 64)).append (b1_RndE 64)).append
    (b1_EvE (.PQPrekeyPublished b (DY.PQKem.kemPk (randTerm 16 64))))).append
    (b1_StE b { kind := .pqPrekey, sk := randTerm 16 64 })).append
    (b1_NetE (DY.PQKem.kemPk (randTerm 16 64)))).append
    (b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))))

@[expose] def b1_setupTr5 (a b : DY.Participant) : ExecTrace :=
  ((((b1_setupTr4 a b).append (b1_RndE 32)).append
    (b1_EvE (.OneTimePrekeyPublished b (DY.DiffieHellman.dhPk (randTerm 22 32))))).append
    (b1_StE b { kind := .oneTimePrekey, sk := randTerm 22 32 })).append
    (b1_NetE (DY.DiffieHellman.dhPk (randTerm 22 32)))

theorem b1_setupTrace_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupTrace r = if r.withOpk then b1_setupTr5 r.alice r.bob else b1_setupTr4 r.alice r.bob :=
  Symbolic.Swarm.CREF.TR.setupTrace_eq r hNe

private theorem b1_filterMap_append {α E T : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has T]
    (g : Nat → T → α) (tr : ExecTrace) (e : E) :
    (newIndices Trace.nil (tr.append e)).filterMap (fun i => ((tr.append e).at? i : Option T).map (g i)) =
      (newIndices Trace.nil tr).filterMap (fun i => (tr.at? i : Option T).map (g i)) ++
        ((proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option T).map (g tr.length)).toList := by
  have hcongr : ∀ (l : List Nat) (f₁ f₂ : Nat → Option α), (∀ i ∈ l, f₁ i = f₂ i) → l.filterMap f₁ = l.filterMap f₂ := by
    intro l f₁ f₂ hfg
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.filterMap_cons, hfg x (.head _), ih fun i hi => hfg i (.tail _ hi)]
  have hni : newIndices Trace.nil (tr.append e) = newIndices Trace.nil tr ++ [tr.length] := by
    simp only [newIndices, DY.Trace.length_eq_1, Nat.sub_zero, DY.Trace.append_eq_1,
      DY.Trace.length_eq_2, List.range'_concat, Nat.zero_add, Nat.one_mul]
  rw [hni, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  congr 1
  · refine hcongr _ _ _ fun i hi => ?_
    simp only [newIndices, DY.Trace.length_eq_1, Nat.sub_zero, List.mem_range'_1, Nat.zero_add] at hi
    have hi2 : i < (tr.append e).length := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    simp only [DY.Trace.at?, hi.2, hi2, ↓reduceDIte, DY.Trace.at_le tr (tr.append e) i hi.2 (DY.Trace.append_le tr e)]
  · simp only [DY.Trace.at?, DY.Trace.append_eq_1, DY.Trace.length_eq_2, Nat.lt_succ_self, ↓reduceDIte, DY.Trace.at_eq_2]
    cases (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option T) <;> rfl

private def b1_rndList (tr : ExecTrace) : List (Nat × Nat) :=
  (newIndices Trace.nil tr).filterMap
    (fun i => (tr.at? i : Option DY.Random.ExecEntryT).map fun x => (i, x.length))

private def b1_netList (tr : ExecTrace) : List DY.Bytes :=
  (newIndices Trace.nil tr).filterMap
    (fun i => (tr.at? i : Option DY.Network.ExecEntryT).map (·.msg))

theorem b1_setupRandomsAt_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupRandomsAt r =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        (if r.withOpk then [(22, 32)] else []) := by
  have hstep : ∀ {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      b1_rndList (tr.append e) = b1_rndList tr ++
        ((proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Random.ExecEntryT).map
          fun x => (tr.length, x.length)).toList :=
    fun tr e => b1_filterMap_append (T := DY.Random.ExecEntryT) (fun i x => (i, x.length)) tr e
  have hnil : b1_rndList Trace.nil = [] := by simp [b1_rndList, newIndices, DY.Trace.length_eq_1]
  have hrnd : ∀ tr n, b1_rndList (tr.append (b1_RndE n)) = b1_rndList tr ++ [(tr.length, n)] :=
    fun tr n => hstep tr (b1_RndE n)
  have hnet : ∀ tr m, b1_rndList (tr.append (b1_NetE m)) = b1_rndList tr :=
    fun tr m => (hstep tr (b1_NetE m)).trans (List.append_nil _)
  have hev : ∀ tr ev, b1_rndList (tr.append (b1_EvE ev)) = b1_rndList tr :=
    fun tr ev => (hstep tr (b1_EvE ev)).trans (List.append_nil _)
  have hst : ∀ tr me s, b1_rndList (tr.append (b1_StE me s)) = b1_rndList tr :=
    fun tr me s => (hstep tr (b1_StE me s)).trans (List.append_nil _)
  change b1_rndList (setupTrace r) = _
  rw [b1_setupTrace_eq r hNe]
  cases r.withOpk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, b1_setupTr5, b1_setupTr4, b1_setupTr3, b1_setupTr2, b1_setupTr1,
      hnet, hrnd, hev, hst, hnil, List.nil_append, List.cons_append, List.append_nil]
     simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])

private theorem b1_setupSent_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupSent r =
      [DY.DiffieHellman.dhPk (randTerm 0 32), DY.Signature.vk (randTerm 0 32), DY.DiffieHellman.dhPk (randTerm 5 32),
       DY.Signature.vk (randTerm 5 32),
       DY.DiffieHellman.dhPk (randTerm 10 32),
       DY.Signature.sign (randTerm 5 32) (randTerm 11 64) (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))),
       DY.PQKem.kemPk (randTerm 16 64),
       DY.Signature.sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))] ++
        (if r.withOpk then [DY.DiffieHellman.dhPk (randTerm 22 32)] else []) := by
  have hgm : ∀ (tr : ExecTrace) i, tr.getMessageSentAt i = (tr.at? i : Option DY.Network.ExecEntryT).map (·.msg) :=
    fun tr i => by simp only [DY.Trace.getMessageSentAt_eq_1]; cases (tr.at? i : Option DY.Network.ExecEntryT) <;> rfl
  have hstep : ∀ {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      b1_netList (tr.append e) = b1_netList tr ++
        ((proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option DY.Network.ExecEntryT).map (·.msg)).toList :=
    fun tr e => b1_filterMap_append (T := DY.Network.ExecEntryT) (fun _ x => x.msg) tr e
  have hnil : b1_netList Trace.nil = [] := by simp [b1_netList, newIndices, DY.Trace.length_eq_1]
  have hnet : ∀ tr m, b1_netList (tr.append (b1_NetE m)) = b1_netList tr ++ [m] :=
    fun tr m => hstep tr (b1_NetE m)
  have hrnd : ∀ tr n, b1_netList (tr.append (b1_RndE n)) = b1_netList tr :=
    fun tr n => (hstep tr (b1_RndE n)).trans (List.append_nil _)
  have hev : ∀ tr ev, b1_netList (tr.append (b1_EvE ev)) = b1_netList tr :=
    fun tr ev => (hstep tr (b1_EvE ev)).trans (List.append_nil _)
  have hst : ∀ tr me s, b1_netList (tr.append (b1_StE me s)) = b1_netList tr :=
    fun tr me s => (hstep tr (b1_StE me s)).trans (List.append_nil _)
  rw [setupSent, b1_setupTrace_eq r hNe]
  simp only [hgm]
  change b1_netList _ = _
  cases r.withOpk <;>
    simp only [Bool.false_eq_true, ↓reduceIte, b1_setupTr5, b1_setupTr4, b1_setupTr3, b1_setupTr2, b1_setupTr1,
      hnet, hrnd, hev, hst, hnil, List.nil_append, List.cons_append, List.append_nil]

theorem b1_setupPublic_5 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupPublic r 5 =
      DY.Signature.sign (randTerm 5 32) (randTerm 11 64) (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) := by
  rw [setupPublic, b1_setupSent_eq r hNe]; cases r.withOpk <;> rfl

theorem b1_setupPublic_6 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupPublic r 6 = DY.PQKem.kemPk (randTerm 16 64) := by
  rw [setupPublic, b1_setupSent_eq r hNe]; cases r.withOpk <;> rfl

theorem b1_setupPublic_7 (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) : setupPublic r 7 =
      DY.Signature.sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) := by
  rw [setupPublic, b1_setupSent_eq r hNe]; cases r.withOpk <;> rfl

/-- `compSemOf interpretation r` is compatible with every ghost that agrees with `r` on the setup's
fresh values (`r.alice ≠ r.bob` version). -/
theorem compSemOf_ready_of_ne (interpretation : ExternInterpretation) (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    SemReady interpretation r (compSemOf interpretation r) := fun g hσ => by
  refine ⟨hσ, fun t ht => ?_, fun _ => rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · unfold ProtocolSetup.spkSigTerm
    conv_lhs => rw [b1_setupPublic_5 r hNe, b1_gamma_sign, encodeEC, DY.Libsignal.TripleRatchet.litByte, b1_gamma_lit_concat]
    rfl
  · unfold ProtocolSetup.pqpkPubTerm
    have h16 : g.σ 16 64 = r.fresh 16 64 := hσ (16, 64) (by rw [b1_setupRandomsAt_eq r hNe]; simp)
    conv_lhs => rw [b1_setupPublic_6 r hNe, b1_gamma_kemPk, _root_.Symbolic.Swarm.CREF.gamma_randTerm]
    change (if g.σ 16 64 = r.fresh 16 64 then r.opaqueBytes (setupPublic r 6) else 0xFF#8 :: g.σ 16 64) = _
    simp only [h16, ↓reduceIte]
  · unfold ProtocolSetup.pqpkSigTerm
    conv_lhs => rw [b1_setupPublic_7 r hNe, b1_gamma_sign, encodeKEM, DY.Libsignal.TripleRatchet.litByte, b1_gamma_lit_concat]
    rfl

/-- `compSemOf interpretation r` satisfies `SemReady interpretation r` under `ProtocolSetupWF r`. -/
theorem compSemOf_ready (interpretation : ExternInterpretation) (r : ProtocolSetup) (hwf : ProtocolSetupWF r) :
    SemReady interpretation r (compSemOf interpretation r) :=
  compSemOf_ready_of_ne interpretation r hwf.1

end Symbolic.Swarm.CREF
