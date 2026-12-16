/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.WsIdx1CensusDefs
public import BugInjection.Proofs.Spec.Common443.CompRFaithfulInner
public import BugInjection.Proofs.Spec.Common443.CompRNbscTable
public import BugInjection.Proofs.Spec.Common443.CompRTag
public import BugInjection.Proofs.Spec.Common443.CompI0Laws
public import BugInjection.Proofs.Spec.Common443.CompRGamma
public import BugInjection.Proofs.Spec.Common443.CompRI0Census
public import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
public import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire

@[expose] public section
set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1Split40OwnSalt

open ByteSpecs CryptoProofLib.Refinement DY DY.Libsignal DY.Libsignal.HwEvents
open DY.Libsignal.Refinement
  (sha256CompressFunction shaStateBytes shaStateOfBytes sha256CompressSymbol)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg parseTrSignalMsg trMsgKeys computeMac)
open Symbolic.BugInjection Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1 (setup)
open Symbolic.BugInjection.Proofs.Common443.Census443Defs
open Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws
open Symbolic.BugInjection.Proofs.Common443.CompRGamma
open Symbolic.BugInjection.Proofs.Common443.CompRI0Census
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire

theorem gamma_concat0 {i : ExternInterpretation} {S : Sem} {g : Ghost}
    (a b : DY.Bytes) :
    gamma i S g (DY.Concat.concat a b) = gamma i S g a ++ gamma i S g b := by
  unfold gamma
  show (gamma' i S g (({ lhs := a, rhs := b } : DY.Concat.Concat.SubF DY.Bytes).pack)).bytes = _
  rw [ms_pack_concat]
  rfl

theorem gamma_hmac_gen {i : ExternInterpretation} {S : Sem} {g : Ghost}
    (k m : DY.Bytes) :
    gamma i S g (DY.Libsignal.TripleRatchet.hmac k m) =
      hmacWith (sha256CompressFunction i) (gamma i S g k) (gamma i S g m) := by
  unfold gamma DY.Libsignal.TripleRatchet.hmac
  show (gamma' i S g
    (({ salt := k, ikm := m } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack)).bytes = _
  rw [ms_pack_kdf]
  rfl

theorem trMsgKeys_gamma_congr_salt {i : ExternInterpretation} {S : Sem}
    {g : Ghost} {salt₁ salt₂ : DY.Bytes} (seed : DY.Bytes)
    (hs : gamma i S g salt₁ = gamma i S g salt₂) :
    (gamma i S g (trMsgKeys salt₁ seed).cipherKey,
      gamma i S g (trMsgKeys salt₁ seed).macKey,
      gamma i S g (trMsgKeys salt₁ seed).iv) =
    (gamma i S g (trMsgKeys salt₂ seed).cipherKey,
      gamma i S g (trMsgKeys salt₂ seed).macKey,
      gamma i S g (trMsgKeys salt₂ seed).iv) := by
  unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock3
    DY.Libsignal.TripleRatchet.hkdfBlock2 DY.Libsignal.TripleRatchet.hkdfBlock1
  dsimp only
  simp only [gamma_hmac_gen, gamma_concat0, hs]

theorem gamma_spqrChainKey_length {i : ExternInterpretation} {S : Sem}
    {g : Ghost} (a p idx : DY.Bytes) :
    (gamma i S g (DY.Spqr.spqrChainKey a p idx)).length = 32 := by
  unfold gamma gamma' DY.Spqr.spqrChainKey
  rw [DY.Bytes.rec_eq (gSpqrChainKey S) (gAll i S g)]
  show (spqrKeyBytes _).length = 32
  simp [spqrKeyBytes]

theorem gamma_spqrSendKey_length {i : ExternInterpretation} {S : Sem}
    {g : Ghost} (st c : DY.Bytes) :
    (gamma i S g (DY.Spqr.spqrSend st c).2.1).length = 32 := by
  unfold DY.Spqr.spqrSend
  dsimp only
  cases st.view? DY.Spqr.InitState.SubF with
  | some x => exact gamma_spqrChainKey_length x.authKey x.params _
  | none =>
    unfold gamma gamma'
    rw [DY.Bytes.rec_eq (gSpqrSendKey S) (gAll i S g)]
    show (spqrKeyBytes _).length = 32
    simp [spqrKeyBytes]

open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable

export Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
  (F0 OnTab tagW compI0_sha256Compress sha256CompressFunction_compI0_head
   compDefaultSha256_take4 compSha256_row_of_untagged leBytes_bytesToNat
   toBEBytes_tagW shaStateOfBytes_compTag4_head hstep0
   shaStateBytes_take4_of_head hT1_0 onTab_of_sha256With_untagged kblk
   kblk_length hmacWith_eq hmac_outer_first_onTab ivNat map_xor_xor digestOfOut
   rowOfTake8 rowByOut keyOfRow1 keyOfTake8 rows_out_nodup rows_take8_nodup
   rows_out_roundtrip find?_eq_some_of_nodup F0_eq row_step keyOfTake8_hmacWith)

theorem gamma_hmac_length (S : Sem) (g : Ghost) (k m : DY.Bytes) :
    (gamma compI0 S g (DY.Libsignal.TripleRatchet.hmac k m)).length = 32 := by
  rw [gamma_hmac_gen]
  exact sha256With_length F0 _

def msgMac8 (p : PreKeyFields) : HwBytes :=
  p.message.drop (p.message.length - 8)

def macChainOk (k P : HwBytes) (p : PreKeyFields) : Bool :=
  ((msgMac8 p).take 4 != compTag4) &&
    (keyOfTake8 (msgMac8 p) == some k) &&
    (k.take 4 != compTag4) &&
    (keyOfTake8 (k.take 8) == some P)

def wireMacChainOk (k P w : HwBytes) : Bool :=
  match parsePreKeyWire w with
  | some p => macChainOk k P p
  | none => false

theorem macChainOk_spec {k P : HwBytes} {p : PreKeyFields}
    (h : macChainOk k P p = true) :
    (msgMac8 p).take 4 ≠ compTag4 ∧ keyOfTake8 (msgMac8 p) = some k ∧
      k.take 4 ≠ compTag4 ∧ keyOfTake8 (k.take 8) = some P := by
  simp only [macChainOk, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem macChainOk_of_wire {k P w : HwBytes}
    (h : wireMacChainOk k P w = true) {p : PreKeyFields}
    (hp : parsePreKeyWire w = some p) : macChainOk k P p = true := by
  unfold wireMacChainOk at h
  rw [hp] at h
  exact h

theorem hexBytes_ofList (cs : List Char) :
    hexBytes (String.ofList cs) = hexBytes.go hexDigit cs := by
  unfold hexBytes hexDigit
  rw [String.toList_ofList]

section FastWire40

attribute [local irreducible] Symbolic.BugInjection.hexBytes

elab "chars_of_hex_def" id:ident : term => do
  let eWhnf ← Lean.Meta.whnf (Lean.mkConst (← Lean.resolveGlobalConstNoOverload id))
  let sLit ← Lean.Meta.whnf eWhnf.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

elab "str_of_hex_def" id:ident : term => do
  let eWhnf ← Lean.Meta.whnf (Lean.mkConst (← Lean.resolveGlobalConstNoOverload id))
  Lean.Meta.whnf eWhnf.getAppArgs[0]!

end FastWire40

theorem take4_take8 (l : HwBytes) : (l.take 8).take 4 = l.take 4 := by
  rw [List.take_take]
  rfl

@[simp] theorem length_append_entry {T : Type} [ExecTraceTypes.Has T]
    (tr : ExecTrace) (x : T) : (tr.append x).length = tr.length + 1 :=
  Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq tr x

theorem at?_append_eq_of_eq {T S : Type} [ExecTraceTypes.Has T]
    [ExecTraceTypes.Has S] (tr : ExecTrace) (x : S) {i : Nat}
    (hi : i = tr.length) :
    ((tr.append x).at? i : Option T) =
      TraceEntryHas.proj (TraceEntryHas.inj x : ExecTrace.Entry) := by
  subst hi
  exact Symbolic.Swarm.CREF.at?_append_length tr x

private theorem at?_append_of_lt {T S : Type} [ExecTraceTypes.Has T]
    [ExecTraceTypes.Has S] (tr : ExecTrace) (x : S) {i : Nat}
    (hi : i < tr.length) :
    ((tr.append x).at? i : Option T) = (tr.at? i : Option T) :=
  Symbolic.Swarm.CREF.at?_append_lt tr x hi

theorem encPreSaltTr_getMessageSentAt_self (tr₂ : ExecTrace) (stA : TRState)
    (cl : Nat) :
    (encPreSaltTr tr₂ stA cl).getMessageSentAt (tr₂.length + 2) =
      some (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.1 := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?]
  unfold encPreSaltTr
  dsimp only
  rw [at?_append_eq_of_eq (T := DY.Network.ExecEntryT) _ (NetE _)
    (i := tr₂.length + 2) (by simp)]
  rfl

@[simp] theorem encSalt_self (tr₂ : ExecTrace) (stA : TRState) (cl : Nat) :
    encSalt tr₂ stA cl (tr₂.length + 2) =
      (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.1 := by
  unfold encSalt
  rw [encPreSaltTr_getMessageSentAt_self]
  rfl

theorem encNextTr_getMessageSentAt_salt (tr₂ : ExecTrace) (me : Participant)
    (sIdx : Nat) (stA : TRState) (cl pq : Nat) :
    (encNextTr tr₂ me sIdx stA cl pq).getMessageSentAt (tr₂.length + 2) =
      some (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.1 := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?]
  unfold encNextTr
  dsimp only
  rw [at?_append_of_lt _ _ (by simp [encPreSaltTr]),
    at?_append_of_lt _ _ (by simp [encPreSaltTr]),
    at?_append_of_lt _ _ (by simp [encPreSaltTr]),
    at?_append_of_lt _ _ (by simp [encPreSaltTr]),
    ← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getMessageSentAt_eq_at?]
  exact encPreSaltTr_getMessageSentAt_self tr₂ stA cl

theorem honestKeysFrom_append :
    ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace),
      honestKeysFrom tr (ms₁ ++ ms₂) =
        honestKeysFrom tr ms₁ ++ honestKeysFrom (runMoves ms₁ tr).1 ms₂
  | [], ms₂, tr => by simp [honestKeysFrom, runMoves]
  | m :: ms₁, ms₂, tr => by
    simp only [List.cons_append, honestKeysFrom, runMoves,
      honestKeysFrom_append ms₁ ms₂ (m.next tr), List.append_assoc]

theorem spqrSend_mem_honestSalts_of_getElem? {r : Records} {ms' : List Move}
    {k : Nat} {tr : ExecTrace} {me : Participant} {sIdx cl pq : Nat}
    {wr : Option (Nat × Nat)} {stA : TRState}
    (htr : runTraceMoves r (ms'.take k) = tr)
    (hget : ms'[k]? = some (.encrypt me sIdx cl pq wr))
    (henc : (Move.encrypt me sIdx cl pq wr).next tr =
      encNextTr tr me sIdx stA cl pq) :
    (DY.Spqr.spqrSend stA.spqr (randTerm (tr.length + 1) cl)).2.1 ∈
      honestSalts r ms' := by
  obtain ⟨hk, hmk⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : ms' = ms'.take k ++ Move.encrypt me sIdx cl pq wr :: ms'.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k ms', List.drop_eq_getElem_cons hk, hmk]
  unfold honestSalts
  rw [List.mem_cons]
  right
  rw [hsplit, honestKeysFrom_append]
  change _ ∈ honestKeysFrom (setupTrace r) (ms'.take k) ++
    honestKeysFrom (runTraceMoves r (ms'.take k))
      (Move.encrypt me sIdx cl pq wr :: ms'.drop (k + 1))
  rw [htr, List.mem_append]
  right
  simp [honestKeysFrom, henc, encNextTr_getMessageSentAt_salt]

end Symbolic.BugInjection.Proofs.Common443.WsIdx1Split40OwnSalt
