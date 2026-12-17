/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber
public import Symbolic.Specifications.Refinement.ModelTraces
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.OpkSent
import Symbolic.Proofs.Tests.CliNonvacuity.Witness -- shake: keep
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Trace-Randomness Constructors, Serialization, and `TRand` Primitives

Defines `RandAt`, `MemoRandAt`, `TermRandAt`, and `TraceEntriesRand`, proves constructor,
attacker-knowledge, and Comparse serialization preservation (`termRandAt_serialize_tr`,
`termRandAt_serialize_pq`), and provides `TRand` combinators for composed protocol transitions.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase

open DY
open DY.Bytes (AttackerKnows)
open DY.Literal (literalToBytes)
open DY.Concat (concat)
open DY.DiffieHellman (dhPk dh)
open DY.KdfExtract (kdfExtract)
open DY.SymEnc (symEnc symDec)
open DY.Trunc (trunc8)
open DY.X25519 (normalizeX25519Key)
open DY.PQKem (kemPk kemEncap kemDecap kemRejKey)
open DY.Signature (vk sign)
open DY.Spqr (spqrInit spqrChainKey spqrSend spqrRecv encodeSpqrDirectionParams)
open DY.TrWire (trWireMsg)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet
  (SessionInfo KeyDir RecvChain TRState TREvent TRSignalMsg parseTrSignalMsg
   lit hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 kdfRk createChain kdfCk chainKeyAt
   trMsgKeys computeMac trHonestWireMsg findRecvChain setRecvChain recvChainFor consumeMessageKey)
open DY.Libsignal.PQXDH (KeyKind PQXDHState PQXDHEvent)
open DY.Libsignal.Composed (ComposedEvent)
open scoped DY.Libsignal.Composed
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (kemDecap_eq_some_iff)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost ConcretizedTerm node opaqueNode spqrKeyNode
   concretizeRandom concretizeLit concretizeConcat concretizeDhPk concretizeDh
   concretizeKdf concretizeSym concretizeTrunc concretizeVariant
   concretizeKemPk concretizeKemEncap concretizeKemSS concretizeKemRej concretizeVk concretizeSign
   concretizeSpqrInit concretizeSpqrSendState concretizeSpqrSendKey concretizeSpqrSendMsg
   concretizeSpqrRecvState concretizeSpqrRecvKey concretizeSpqrChainKey concretizeTrWire
   concretizeAll gamma' randTerm)

/-! ## `RandAt`, `MemoRandAt`, and `TermRandAt` Constructor Lemmas -/

@[expose] def RandAt (tr : ExecTrace) (ts sz : Nat) : Prop :=
  (tr.at? ts : Option DY.Random.ExecEntryT) = some ⟨sz⟩

theorem RandAt.mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {ts sz : Nat} (h : RandAt tr ts sz) :
    RandAt tr' ts sz := by
  have hat := DY.Trace.at?_le (EntryT := DY.Random.ExecEntryT) tr tr' ts hle
  unfold RandAt at h ⊢; rw [h] at hat; exact hat

@[expose] def MemoRandAt (tr : ExecTrace) (ct : ConcretizedTerm) : Prop :=
  ∀ (t sh : DY.Bytes) (v : HwBytes) (r : DY.Random.Random DY.Bytes),
    (t, sh, v) ∈ ct.memo → t.view? DY.Random.Random = some r → RandAt tr r.timestamp r.size

@[expose] def TermRandAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (tr : ExecTrace) (b : DY.Bytes) : Prop := MemoRandAt tr (gamma' i S g b)

theorem TermRandAt.mono {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : DY.Bytes} (h : TermRandAt i S g tr b) :
    TermRandAt i S g tr' b := fun t sh v r hm hv => RandAt.mono hle (h t sh v r hm hv)

private theorem memoRandAt_node {tr : ExecTrace} {v : HwBytes} {self sh : DY.Bytes}
    {cs : List ConcretizedTerm} (hself : self.view? DY.Random.Random = none) :
    MemoRandAt tr (node v self sh cs) ↔ ∀ c ∈ cs, MemoRandAt tr c := by
  refine ⟨fun h c hc t sh' v' r hm hv =>
      h t sh' v' r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hm⟩)) hv,
    fun h t sh' v' r hm hv => ?_⟩
  rcases List.mem_cons.mp hm with ⟨rfl, rfl, rfl⟩ | hm'
  · rw [hself] at hv; cases hv
  · obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hm'; exact h c hc t sh' v' r hcm hv

private theorem memoRandAt_opaqueNode {tr : ExecTrace} {v : HwBytes} {cs : List ConcretizedTerm} :
    MemoRandAt tr (opaqueNode v cs) ↔ ∀ c ∈ cs, MemoRandAt tr c :=
  ⟨fun h c hc t sh' v' r hm hv => h t sh' v' r (List.mem_flatMap.mpr ⟨c, hc, hm⟩) hv,
   fun h t sh' v' r hm hv => by
     obtain ⟨c, hc, hcm⟩ := List.mem_flatMap.mp hm; exact h c hc t sh' v' r hcm hv⟩

private theorem memoRandAt_spqrKeyNode {tr : ExecTrace} {v : HwBytes} {cs : List ConcretizedTerm} :
    MemoRandAt tr (spqrKeyNode v cs) ↔ ∀ c ∈ cs, MemoRandAt tr c := memoRandAt_opaqueNode

unseal DY.Bytes in
private theorem rec_eq_concretizeAll (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F ConcretizedTerm) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (concretizeAll i S g) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [concretizeAll, DY.Libsignal.Composed.Refinement.allFuns,
        DY.Libsignal.Composed.Refinement.litFuns, DY.Libsignal.Composed.Refinement.concatFuns,
        DY.Libsignal.Composed.Refinement.dhFuns, DY.Libsignal.Composed.Refinement.kdfFuns,
        DY.Libsignal.Composed.Refinement.symFuns, DY.Libsignal.Composed.Refinement.truncFuns,
        DY.Libsignal.Composed.Refinement.x25519Funs, DY.Libsignal.Composed.Refinement.kemFuns,
        DY.Libsignal.Composed.Refinement.sigFuns, DY.Libsignal.Composed.Refinement.spqrFuns,
        DY.Libsignal.Composed.Refinement.trWireFuns, DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    DY.Bytes.rec (concretizeAll i S g) (DY.BytesView.pack x) =
      pf x (fun y _ => DY.Bytes.rec (concretizeAll i S g) y) := by
  have := hsub; exact DY.Bytes.rec_eq pf (concretizeAll i S g) x

local macro "rand_pack" f:term : tactic =>
  `(tactic| (
    unfold TermRandAt gamma' at *
    rw [rec_eq_concretizeAll _ _ _ $f]
    dsimp only [concretizeLit, concretizeConcat, concretizeDhPk, concretizeDh,
      concretizeKdf, concretizeSym, concretizeTrunc, concretizeVariant,
      concretizeKemPk, concretizeKemEncap, concretizeKemSS, concretizeKemRej,
      concretizeVk, concretizeSign, concretizeSpqrInit, concretizeSpqrSendState,
      concretizeSpqrSendKey, concretizeSpqrSendMsg, concretizeSpqrRecvState,
      concretizeSpqrRecvKey, concretizeSpqrChainKey, concretizeTrWire]
    first
      | (rw [memoRandAt_node (DY.BytesView.view?_pack_eq_none DY.Random.Random _)]; simp [*])
      | (rw [memoRandAt_opaqueNode]; simp [*])
      | (rw [memoRandAt_spqrKeyNode]; simp [*])
      | (split <;> first
          | (rw [memoRandAt_node (DY.BytesView.view?_pack_eq_none DY.Random.Random _)]; simp [*])
          | (rw [memoRandAt_opaqueNode]; simp [*]))))

section UnsealedRandAt
unseal DY.Bytes
variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem termRandAt_rand {tr : ExecTrace} {ts sz : Nat} (h : RandAt tr ts sz) :
    TermRandAt i S g tr (randTerm ts sz) := by
  unfold TermRandAt gamma' randTerm
  rw [rec_eq_concretizeAll i S g (concretizeRandom g)
    ({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes)]
  dsimp only [concretizeRandom]; split
  · intro _ _ _ _ hm _; cases hm
  · intro t sh v r hm hv; rcases List.mem_singleton.mp hm with ⟨rfl, _, _⟩
    rw [BytesView.view_pack ({ timestamp := ts, size := sz } : DY.Random.Random DY.Bytes)] at hv
    injection hv with hr; subst hr; exact h

local notation "TRA" => TermRandAt i S g

private theorem termRandAt_concat_pack (tr : ExecTrace) (x : DY.Concat.Concat.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.lhs ∧ TRA tr x.rhs := by rand_pack concretizeConcat
theorem termRandAt_dhPk_pack (tr : ExecTrace) (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.sk := by rand_pack (concretizeDhPk i)
private theorem termRandAt_dh_pack (tr : ExecTrace) (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.pk ∧ TRA tr x.sk := by rand_pack (concretizeDh i)
private theorem termRandAt_sym_pack (tr : ExecTrace) (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.key ∧ TRA tr x.iv ∧ TRA tr x.msg := by rand_pack (concretizeSym i)
private theorem termRandAt_variant_pack (tr : ExecTrace) (x : DY.X25519.Variant.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.key := by rand_pack (concretizeVariant i)
theorem termRandAt_kemPk_pack (tr : ExecTrace) (x : DY.PQKem.Pk.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.sk := by rand_pack (concretizeKemPk S)
private theorem termRandAt_kemEncap_pack (tr : ExecTrace) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.pk ∧ TRA tr x.entropy := by rand_pack (concretizeKemEncap i)
private theorem termRandAt_spqrInit_pack (tr : ExecTrace) (x : DY.Spqr.InitState.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.authKey ∧ TRA tr x.params := by rand_pack (concretizeSpqrInit S)
private theorem termRandAt_spqrSendState_pack (tr : ExecTrace) (x : DY.Spqr.SendState.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.st ∧ TRA tr x.coins := by rand_pack (concretizeSpqrSendState S)
private theorem termRandAt_spqrRecvState_pack (tr : ExecTrace) (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.st ∧ TRA tr x.msg := by rand_pack (concretizeSpqrRecvState S)
private theorem termRandAt_trWire_pack (tr : ExecTrace) (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.senderRatchetKey ∧ TRA tr x.ciphertext ∧ TRA tr x.pqRatchet := by
  rand_pack (concretizeTrWire g)
theorem termRandAt_kemRej_pack (tr : ExecTrace) (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    TRA tr x.pack ↔ TRA tr x.sk ∧ TRA tr x.cipher := by rand_pack (concretizeKemRej S)
theorem termRandAt_literalToBytes (T : ExecTrace) (b : ByteArray) :
    TRA T (DY.Literal.literalToBytes b) := by
  change TRA T ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack; rand_pack concretizeLit
private theorem termRandAt_kdfExtract {T : ExecTrace} {s ikm : DY.Bytes} (hs : TRA T s)
    (hikm : TRA T ikm) : TRA T (DY.KdfExtract.kdfExtract s ikm) := by
  change TRA T ({ salt := s, ikm := ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack
  rand_pack (concretizeKdf i)
private theorem termRandAt_trunc8 {T : ExecTrace} {x : DY.Bytes} (hx : TRA T x) :
    TRA T (DY.Trunc.trunc8 x) := by
  change TRA T ({ input := x } : DY.Trunc.Trunc8.SubF DY.Bytes).pack; rand_pack concretizeTrunc
private theorem termRandAt_kemSS {T : ExecTrace} {pk e : DY.Bytes} (hpk : TRA T pk) (he : TRA T e) :
    TRA T (DY.PQKem.kemEncap pk e).2 := by
  change TRA T ({ pk := pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack
  rand_pack (concretizeKemSS i S)
private theorem termRandAt_spqrSendKey {T : ExecTrace} {st c : DY.Bytes} (hst : TRA T st)
    (hc : TRA T c) : TRA T ({ st := st, coins := c } : DY.Spqr.SendKey.SubF DY.Bytes).pack := by
  rand_pack (concretizeSpqrSendKey S)
private theorem termRandAt_spqrSendMsg {T : ExecTrace} {st c : DY.Bytes} (hst : TRA T st)
    (hc : TRA T c) : TRA T (DY.Spqr.spqrSend st c).2.2 := by
  change TRA T ({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack
  rand_pack (concretizeSpqrSendMsg S)
private theorem termRandAt_spqrRecvKey {T : ExecTrace} {st m : DY.Bytes} (hst : TRA T st)
    (hm : TRA T m) : TRA T ({ st := st, msg := m } : DY.Spqr.RecvKey.SubF DY.Bytes).pack := by
  rand_pack (concretizeSpqrRecvKey S)
private theorem termRandAt_spqrChainKey {T : ExecTrace} {a p idx : DY.Bytes} (ha : TRA T a)
    (hp : TRA T p) (hi : TRA T idx) : TRA T (DY.Spqr.spqrChainKey a p idx) := by
  change TRA T ({ authKey := a, params := p, idx := idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack
  rand_pack (concretizeSpqrChainKey S)
end UnsealedRandAt

/-! ## Derived Constructors, `AttackerKnows`, and Serialization -/

section Core
variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {T : ExecTrace}
local notation "TRA" => TermRandAt i S g T
local notation "trLit" => termRandAt_literalToBytes i S g T _

private theorem spqrSend_key_cases (st coins : DY.Bytes) :
    (spqrSend st coins).2.1 = ({ st := st, coins := coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack ∨
    ∃ (x : DY.Spqr.InitState.SubF DY.Bytes) (ib : ByteArray), st = x.pack ∧
      (spqrSend st coins).2.1 = spqrChainKey x.authKey x.params (literalToBytes ib) := by
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold spqrSend; dsimp only; cases hv : st.view? DY.Spqr.InitState.SubF with
  | none => exact .inl rfl
  | some x => rw [hv] at hpv; exact .inr ⟨x, _, hpv.symm, rfl⟩

private theorem spqrRecv_eq_some_cases {st msg st' key : DY.Bytes} {idx : UInt32}
    (h : spqrRecv st msg idx = some (st', key)) :
    st' = ({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack ∧
    (key = ({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
      ∃ x : DY.Spqr.InitState.SubF DY.Bytes, st = x.pack ∧
        ((∃ b : ByteArray, key = literalToBytes b) ∨
          ∃ (d : DY.Spqr.Direction) (ib : ByteArray),
            key = spqrChainKey x.authKey (encodeSpqrDirectionParams d.flip) (literalToBytes ib))) := by
  have hpv := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st
  unfold spqrRecv at h; split at h; · cases h
  dsimp only at h
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    rw [hv] at h; injection h with h; injection h with h1 h2; exact ⟨h1.symm, .inl h2.symm⟩
  | some x =>
    rw [hv] at h hpv; dsimp only at h hpv
    cases hd : DY.Spqr.spqrParamsDir? x.params with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h; injection h with h; injection h with h1 h2
      refine ⟨h1.symm, .inr ⟨x, hpv.symm, ?_⟩⟩
      split at h2
      · exact .inl ⟨_, h2.symm⟩
      · exact .inr ⟨d, _, h2.symm⟩

theorem termRandAt_x25519Key {pk : DY.Bytes} (h : TRA pk) : TRA (normalizeX25519Key pk) := by
  have hpv := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  unfold normalizeX25519Key; split
  · next x hx => rw [hx] at hpv; rw [← hpv] at h; exact (termRandAt_variant_pack i S g T x).mp h
  · exact h

theorem termRandAt_dh {pk sk : DY.Bytes} (hpk : TRA pk) (hsk : TRA sk) : TRA (dh pk sk) := by
  have hpv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  dsimp [dh, DY.DiffieHellman.CanDH.dh]; split
  · next sk2 hx =>
    rw [hx] at hpv; rw [← hpv] at hpk
    have hsk2 := (termRandAt_dhPk_pack i S g T ⟨sk2⟩).mp hpk; split
    · exact (termRandAt_dh_pack i S g T _).mpr ⟨(termRandAt_dhPk_pack i S g T ⟨sk2⟩).mpr hsk2, hsk⟩
    · exact (termRandAt_dh_pack i S g T _).mpr ⟨(termRandAt_dhPk_pack i S g T ⟨sk⟩).mpr hsk, hsk2⟩
  · exact (termRandAt_dh_pack i S g T ⟨pk, sk⟩).mpr ⟨hpk, hsk⟩

theorem termRandAt_concat {a b : DY.Bytes} (ha : TRA a) (hb : TRA b) : TRA (concat a b) :=
  (termRandAt_concat_pack i S g T ⟨a, b⟩).mpr ⟨ha, hb⟩
theorem termRandAt_dhPk {sk : DY.Bytes} (hsk : TRA sk) : TRA (dhPk sk) :=
  (termRandAt_dhPk_pack i S g T ⟨sk⟩).mpr hsk
theorem termRandAt_kemPk {sk : DY.Bytes} (hsk : TRA sk) : TRA (kemPk sk) :=
  (termRandAt_kemPk_pack i S g T ⟨sk⟩).mpr hsk
theorem termRandAt_kemEncap {pk e : DY.Bytes} (hpk : TRA pk) (he : TRA e) :
    TRA (kemEncap pk e).1 ∧ TRA (kemEncap pk e).2 :=
  ⟨(termRandAt_kemEncap_pack i S g T ⟨pk, e⟩).mpr ⟨hpk, he⟩, termRandAt_kemSS i S g hpk he⟩
theorem termRandAt_kemDecap {sk ct ss : DY.Bytes} (hdec : kemDecap sk ct = some ss) (hct : TRA ct) :
    TRA ss := by
  obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec
  obtain ⟨hpk, he⟩ := (termRandAt_kemEncap_pack i S g T ⟨kemPk sk, e⟩).mp hct
  exact termRandAt_kemSS i S g hpk he
theorem termRandAt_kemRej {sk ct : DY.Bytes} (hsk : TRA sk) (hct : TRA ct) : TRA (kemRejKey sk ct) :=
  (termRandAt_kemRej_pack i S g T ⟨sk, ct⟩).mpr ⟨hsk, hct⟩
unseal DY.Bytes in
theorem termRandAt_vk {sk : DY.Bytes} (hsk : TRA sk) : TRA (vk sk) := by
  change TRA ({ sk := sk } : DY.Signature.Vk.SubF DY.Bytes).pack; rand_pack (concretizeVk S)
unseal DY.Bytes in
theorem termRandAt_sign {sk n m : DY.Bytes} (hsk : TRA sk) (hn : TRA n) (hm : TRA m) :
    TRA (sign sk n m) := by
  change TRA ({ sk := sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes).pack
  rand_pack (concretizeSign S)
theorem termRandAt_symEnc {k iv m : DY.Bytes} (hk : TRA k) (hiv : TRA iv) (hm : TRA m) :
    TRA (symEnc k iv m) := (termRandAt_sym_pack i S g T ⟨k, iv, m⟩).mpr ⟨hk, hiv, hm⟩
private theorem termRandAt_symDec {k iv ct m : DY.Bytes} (hdec : symDec k iv ct = some m)
    (hct : TRA ct) : TRA m := by
  rw [DY.SymEnc.symDec_eq_some k iv ct m hdec] at hct
  exact ((termRandAt_sym_pack i S g T ⟨k, iv, m⟩).mp hct).2.2
theorem termRandAt_spqrParams (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (dir : DY.Spqr.Direction) :
    TermRandAt i S g T (encodeSpqrDirectionParams dir) := termRandAt_literalToBytes i S g T _
theorem termRandAt_spqrInit {authKey params : DY.Bytes} (ha : TRA authKey) (hp : TRA params) :
    TRA (spqrInit authKey params) := (termRandAt_spqrInit_pack i S g T ⟨authKey, params⟩).mpr ⟨ha, hp⟩

theorem termRandAt_spqrSend {st coins : DY.Bytes} (hst : TRA st) (hc : TRA coins) :
    TRA (spqrSend st coins).1 ∧ TRA (spqrSend st coins).2.1 ∧ TRA (spqrSend st coins).2.2 := by
  refine ⟨(termRandAt_spqrSendState_pack i S g T ⟨st, coins⟩).mpr ⟨hst, hc⟩, ?_,
    termRandAt_spqrSendMsg i S g hst hc⟩
  rcases spqrSend_key_cases st coins with h | ⟨x, _, hx, h⟩ <;> rw [h]
  · exact termRandAt_spqrSendKey i S g hst hc
  · obtain ⟨ha, hp⟩ := (termRandAt_spqrInit_pack i S g T x).mp (hx ▸ hst)
    exact termRandAt_spqrChainKey i S g ha hp trLit

theorem termRandAt_spqrRecv {st msg st' key : DY.Bytes} {idx : UInt32} (hst : TRA st)
    (hmsg : TRA msg) (hrecv : spqrRecv st msg idx = some (st', key)) : TRA st' ∧ TRA key := by
  obtain ⟨rfl, hk⟩ := spqrRecv_eq_some_cases hrecv
  refine ⟨(termRandAt_spqrRecvState_pack i S g T ⟨st, msg⟩).mpr ⟨hst, hmsg⟩, ?_⟩
  rcases hk with rfl | ⟨x, hx, ⟨_, rfl⟩ | ⟨d, _, rfl⟩⟩
  · exact termRandAt_spqrRecvKey i S g hst hmsg
  · exact trLit
  · exact termRandAt_spqrChainKey i S g ((termRandAt_spqrInit_pack i S g T x).mp (hx ▸ hst)).1
      (termRandAt_spqrParams i S g T d.flip) trLit

theorem composed_attackerKnows_ind {tr : ExecTrace} {Q : DY.Bytes → Prop}
    (hlit : ∀ bs, AttackerKnows (literalToBytes bs) tr → Q (literalToBytes bs))
    (hconcat : ∀ a c, AttackerKnows (concat a c) tr → Q a → Q c → Q (concat a c))
    (hconcat_elim : ∀ a c, Q (concat a c) → Q a ∧ Q c)
    (hdhPk : ∀ sk, AttackerKnows (dhPk sk) tr → Q sk → Q (dhPk sk))
    (hdh_pack : ∀ pk sk, AttackerKnows (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) tr →
      Q pk → Q sk → Q (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack))
    (hdhPk_elim : ∀ sk, Q (dhPk sk) → Q sk)
    (hkdf : ∀ salt ikm, AttackerKnows (kdfExtract salt ikm) tr → Q salt → Q ikm → Q (kdfExtract salt ikm))
    (hsymEnc : ∀ k iv msg, AttackerKnows (symEnc k iv msg) tr → Q k → Q iv → Q msg → Q (symEnc k iv msg))
    (hsymEnc_elim : ∀ e : DY.SymEnc.Enc.SubF DY.Bytes, Q e.pack → Q e.msg)
    (htrunc8 : ∀ m, AttackerKnows (trunc8 m) tr → Q m → Q (trunc8 m))
    (hx25519Key : ∀ key, Q key → Q (normalizeX25519Key key))
    (hvariant_pack : ∀ v : DY.X25519.Variant.SubF DY.Bytes, AttackerKnows v.pack tr → Q v.key → Q v.pack)
    (hvariant_elim : ∀ v : DY.X25519.Variant.SubF DY.Bytes, Q v.pack → Q v.key)
    (hkemPk : ∀ sk, Q sk → Q (kemPk sk))
    (hkemEncap_fst : ∀ pk e, AttackerKnows (kemEncap pk e).1 tr → Q pk → Q e → Q (kemEncap pk e).1)
    (hkemEncap_fst_elim : ∀ c : DY.PQKem.Encap.SubF DY.Bytes, Q c.pack → Q c.pk ∧ Q c.entropy)
    (hkemEncap_snd : ∀ pk e, AttackerKnows (kemEncap pk e).2 tr → Q pk → Q e → Q (kemEncap pk e).2)
    (hkemRej : ∀ sk ct, AttackerKnows (kemRejKey sk ct) tr → Q sk → Q ct → Q (kemRejKey sk ct))
    (hvk : ∀ sk, Q sk → Q (vk sk))
    (hsign : ∀ sk n m, Q sk → Q n → Q m → Q (sign sk n m))
    (hspqrInit : ∀ authKey params, Q authKey → Q params → Q (spqrInit authKey params))
    (hspqrInit_elim : ∀ s : DY.Spqr.InitState.SubF DY.Bytes, Q s.pack → Q s.authKey ∧ Q s.params)
    (hspqrChainKey : ∀ authKey params idx, Q authKey → Q params → Q idx → Q (spqrChainKey authKey params idx))
    (hspqrSendState : ∀ st coins, Q st → Q coins → Q (spqrSend st coins).1)
    (hspqrSendState_elim : ∀ s : DY.Spqr.SendState.SubF DY.Bytes, Q s.pack → Q s.st ∧ Q s.coins)
    (hspqrSendKey_pack : ∀ st coins, Q st → Q coins →
      Q (({ st := st, coins := coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack))
    (hspqrSendMsg : ∀ st coins, Q st → Q coins → Q (spqrSend st coins).2.2)
    (hspqrRecvState_pack : ∀ st msg, Q st → Q msg →
      Q (({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack))
    (hspqrRecvState_elim : ∀ s : DY.Spqr.RecvState.SubF DY.Bytes, Q s.pack → Q s.st ∧ Q s.msg)
    (hspqrRecvKey_pack : ∀ st msg, Q st → Q msg →
      Q (({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack))
    (hlit_uncond : ∀ bs, Q (literalToBytes bs))
    (htrWire : ∀ (v : UInt8) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes)
      (ev : DY.TrWire.EncodingVariation),
      AttackerKnows (trWireMsg v rk c pc ct pq ev) tr →
      Q rk → Q ct → Q pq → Q (trWireMsg v rk c pc ct pq ev))
    (htrWire_elim : ∀ w : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      Q w.pack → Q w.senderRatchetKey ∧ Q w.ciphertext ∧ Q w.pqRatchet)
    (hbase : ∀ y, tr.BaseAttackerKnows y → Q y)
    {t : DY.Bytes} (ht : AttackerKnows t tr) : Q t := by
  refine (DY.Bytes.AttackerKnows.is_least_fixpoint (fun x => x.AttackerKnows tr ∧ Q x) t tr
    (Symbolic.Proofs.DyWP.ComposedWP.attackerKnowledge_implies_and
      (fun b hb => DY.Bytes.AttackerKnows.prove DY.AttackerKnowledge.attackerKnowledge b tr hb)
      { lit := hlit
        concat := fun l r hRb _ _ => hconcat l r hRb
        splitLeft := fun l r _ _ h => (hconcat_elim l r h).1
        splitRight := fun l r _ _ h => (hconcat_elim l r h).2
        dhPk := fun sk hRb _ => hdhPk sk hRb
        dh := fun pk sk hRb _ hskR hpk hsk => by
          have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
          cases hv : pk.view? DY.DiffieHellman.DhPk.SubF with
          | none =>
            simp only [dh, DY.DiffieHellman.CanDH.dh, hv] at hRb ⊢; exact hdh_pack pk sk hRb hpk hsk
          | some x =>
            rcases x with ⟨sk2⟩; rw [hv] at hp; dsimp only at hp; rw [← hp] at hpk
            have hsk2 : Q sk2 := hdhPk_elim sk2 hpk
            have hdhpk_ak : (dhPk sk).AttackerKnows tr :=
              DY.Bytes.AttackerKnows.prove DY.DiffieHellman.attackerKnowledge (dhPk sk) tr (by
                rw [DY.DiffieHellman.attackerKnowledge, DY.SubAttackerKnowledge.combine'_pred]
                exact ⟨⟨0, by decide⟩, by
                  dsimp [DY.DiffieHellman.attackerKnowledge.internal]
                  rw [DY.DiffieHellman.dhPk.attackerKnowledge_pred]; exact ⟨sk, rfl, hskR⟩⟩)
            by_cases hle : sk ≤ sk2 <;>
              simp only [dh, DY.DiffieHellman.CanDH.dh, hv, hle, ↓reduceIte] at hRb ⊢
            · exact hdh_pack _ sk hRb hpk hsk
            · exact hdh_pack _ sk2 hRb (hdhPk sk hdhpk_ak hsk) hsk2
        kdf := fun s m hRb _ _ => hkdf s m hRb
        symEnc := fun k iv m hRb _ _ _ => hsymEnc k iv m hRb
        symDec := fun k iv ct m hdec _ _ _ _ _ _ hct => by
          rw [DY.SymEnc.symDec_eq_some k iv ct m hdec] at hct; exact hsymEnc_elim ⟨k, iv, m⟩ hct
        trunc := fun m hRb _ => htrunc8 m hRb
        x25519Var := fun key v t hRb _ hkey => by
          dsimp [DY.X25519.x25519TorsionVariant] at hRb ⊢
          by_cases hvt : v = 0 ∧ t = 0 <;> simp only [hvt, ↓reduceIte] at hRb ⊢
          · exact hx25519Key key hkey
          · exact hvariant_pack ⟨normalizeX25519Key key, v, t⟩ hRb (hx25519Key key hkey)
        x25519Unvar := fun x _ _ => hvariant_elim x
        kemPk := fun sk _ _ => hkemPk sk
        kemEncapFst := fun pk e hRb _ _ => hkemEncap_fst pk e hRb
        kemEncapSnd := fun pk e hRb _ _ => hkemEncap_snd pk e hRb
        kemDecap := fun sk ct ss hdec hRb _ _ hsk hct => by
          obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec
          exact hkemEncap_snd (kemPk sk) e hRb (hkemPk sk hsk) (hkemEncap_fst_elim ⟨kemPk sk, e⟩ hct).2
        kemRej := fun sk ct hRb _ _ => hkemRej sk ct hRb
        vk := fun sk _ _ => hvk sk
        sign := fun sk n m _ _ _ _ => hsign sk n m
        spqrInit := fun a p _ _ _ => hspqrInit a p
        spqrChainKey := fun a p idx _ _ _ _ => hspqrChainKey a p idx
        spqrSendState := fun st c _ _ _ => hspqrSendState st c
        spqrSendKey := fun st c _ _ _ hst hc => by
          rcases spqrSend_key_cases st c with h | ⟨x, _, hx, h⟩ <;> rw [h]
          · exact hspqrSendKey_pack st c hst hc
          · obtain ⟨hk, hp⟩ := hspqrInit_elim x (hx ▸ hst)
            exact hspqrChainKey x.authKey x.params _ hk hp (hlit_uncond _)
        spqrSendMsg := fun st c _ _ _ => hspqrSendMsg st c
        spqrRecvState := fun st m _ ⟨_, _⟩ hrecv _ _ _ hst hm =>
          (spqrRecv_eq_some_cases hrecv).1 ▸ hspqrRecvState_pack st m hst hm
        spqrRecvKey := fun st m _ ⟨_, _⟩ hrecv _ _ _ hst hm => by
          rcases (spqrRecv_eq_some_cases hrecv).2 with h | ⟨x, hx, ⟨_, h⟩ | ⟨_, _, h⟩⟩ <;> rw [h]
          · exact hspqrRecvKey_pack st m hst hm
          · exact hlit_uncond _
          · exact hspqrChainKey x.authKey _ _ (hspqrInit_elim x (hx ▸ hst)).1
              (hlit_uncond _) (hlit_uncond _)
        spqrInitProj := fun x _ => hspqrInit_elim x
        spqrSendProj := fun x _ => hspqrSendState_elim x
        spqrRecvProj := fun x _ => hspqrRecvState_elim x
        trWire := fun ⟨v, rk, c, pc, ct, pq, ev⟩ hRb _ _ _ => htrWire v rk c pc ct pq ev hRb
        trWireProj := fun w _ => htrWire_elim w })
    (fun y hy => by
      simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, DY.SubAttackerKnowledge.fromPred] at hy
      exact ⟨DY.Bytes.AttackerKnows.prove_from_base y tr hy, hbase y hy⟩) ht).2

theorem attackerKnows_termRandAt {tr : ExecTrace}
    (hbase : ∀ m, tr.BaseAttackerKnows m → TRA m) {b : DY.Bytes} (hkn : b.AttackerKnows tr) : TRA b :=
  composed_attackerKnows_ind (Q := TRA)
    (fun bs _ => termRandAt_literalToBytes i S g T bs) (fun _ _ _ => termRandAt_concat)
    (fun a c => (termRandAt_concat_pack i S g T ⟨a, c⟩).mp) (fun _ _ => termRandAt_dhPk)
    (fun pk sk _ hp hs => (termRandAt_dh_pack i S g T ⟨pk, sk⟩).mpr ⟨hp, hs⟩)
    (fun sk => (termRandAt_dhPk_pack i S g T ⟨sk⟩).mp) (fun _ _ _ => termRandAt_kdfExtract i S g)
    (fun _ _ _ _ => termRandAt_symEnc) (fun e h => ((termRandAt_sym_pack i S g T e).mp h).2.2)
    (fun _ _ => termRandAt_trunc8 i S g) (fun _ => termRandAt_x25519Key)
    (fun v _ => (termRandAt_variant_pack i S g T v).mpr) (fun v => (termRandAt_variant_pack i S g T v).mp)
    (fun _ => termRandAt_kemPk) (fun _ _ _ hp he => (termRandAt_kemEncap hp he).1)
    (fun c => (termRandAt_kemEncap_pack i S g T c).mp) (fun _ _ _ hp he => (termRandAt_kemEncap hp he).2)
    (fun _ _ _ => termRandAt_kemRej) (fun _ => termRandAt_vk) (fun _ _ _ => termRandAt_sign)
    (fun _ _ => termRandAt_spqrInit) (fun s => (termRandAt_spqrInit_pack i S g T s).mp)
    (fun _ _ _ => termRandAt_spqrChainKey i S g) (fun _ _ hs hc => (termRandAt_spqrSend hs hc).1)
    (fun s => (termRandAt_spqrSendState_pack i S g T s).mp) (fun _ _ => termRandAt_spqrSendKey i S g)
    (fun _ _ hs hc => (termRandAt_spqrSend hs hc).2.2)
    (fun st m hs hm => (termRandAt_spqrRecvState_pack i S g T ⟨st, m⟩).mpr ⟨hs, hm⟩)
    (fun s => (termRandAt_spqrRecvState_pack i S g T s).mp) (fun _ _ => termRandAt_spqrRecvKey i S g)
    (termRandAt_literalToBytes i S g T)
    (fun v rk c pc ct pq ev _ hrk hct hpq =>
      (termRandAt_trWire_pack i S g T ⟨v, rk, c, pc, ct, pq, ev⟩).mpr ⟨hrk, hct, hpq⟩)
    (fun w => (termRandAt_trWire_pack i S g T w).mp) hbase hkn

local instance termRandAt_compat (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (T : ExecTrace) : Comparse.BytesCompatiblePred (TermRandAt i S g T) where
  pred_empty := by simp only [Comparse.BytesLike.empty]; exact termRandAt_literalToBytes i S g T _
  pred_concat := by simp only [Comparse.BytesLike.concat]; intro _ _ h1 h2; exact termRandAt_concat h1 h2
  pred_split := by
    intro buf j hbuf; simp only [Comparse.BytesLike.split]
    rcases hsp : DY.Concat.split buf j with _ | ⟨b1, b2⟩
    · trivial
    · rw [← DY.Concat.concat_split buf j b1 b2 hsp] at hbuf; exact (termRandAt_concat_pack i S g T ⟨b1, b2⟩).mp hbuf
  pred_fromByteArray := fun b => by simp only [Comparse.BytesLike.fromByteArray]; exact termRandAt_literalToBytes i S g T b

/-! ## Trace-Entry Invariant and `TRand` Primitives -/

abbrev StEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState TRState)
abbrev TREntry := DY.ProtocolEvent.ExecEntryT TREvent
abbrev PQStEntry := PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState)
abbrev PQEvEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent
abbrev CEvEntry := DY.ProtocolEvent.ExecEntryT ComposedEvent

@[expose] def StateRandAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (st : TRState) : Prop :=
  TermRandAt i S g T st.myIk ∧ TermRandAt i S g T st.peerIk ∧ TermRandAt i S g T st.rk ∧
  TermRandAt i S g T st.dhs ∧ TermRandAt i S g T st.cks ∧ TermRandAt i S g T st.sid ∧
  TermRandAt i S g T st.spqr ∧
  ∀ c ∈ st.recv, TermRandAt i S g T c.ratchetKey ∧ TermRandAt i S g T c.chainKey

theorem termRandAt_serialize_tr (ls : PersistentLocalState.LocalState TRState)
    (hst : StateRandAt i S g T ls.state) : TRA (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1, ← Comparse.ExtensibleMessageFormat.wf_eq _ TRA ls]
  obtain ⟨hmy, hpeer, hrk, hdhs, hcks, hsid, hspqr, hrecv⟩ := hst
  simp [Comparse.ParseableSerializeable.mf, Comparse.ParseableSerializeableNE.mf]
  exact ⟨hmy, hpeer, hrk, hdhs, hcks, hsid, hspqr, hrecv⟩

theorem termRandAt_serialize_pq (ls : PersistentLocalState.LocalState PQXDHState)
    (hsk : TRA ls.state.sk) : TRA (Comparse.serialize ls) := by
  rw [DY.Comparse.serialize_eq_1, ← Comparse.ExtensibleMessageFormat.wf_eq _ TRA ls]
  simp [Comparse.ParseableSerializeable.mf]; exact hsk

@[expose] def EventRandAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) : TREvent → Prop
  | .SkippedKeyStored _ pk _ seed _ _ => TermRandAt i S g T seed ∧ TermRandAt i S g T pk
  | .ExposedMK _ seed _ _ => TermRandAt i S g T seed
  | .ExposedSpqr _ spqr _ => TermRandAt i S g T spqr
  | .Received _ _ _ _ m => TermRandAt i S g T m
  | _ => True

@[expose] def PQEventRandAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) : PQXDHEvent → Prop
  | .IdentityRegistered _ ikPk vk _ => TermRandAt i S g T ikPk ∧ TermRandAt i S g T vk
  | .BobDone _ _ _ _ _ _ _ ek _ _ => TermRandAt i S g T ek
  | _ => True

@[expose] def EntryRandAt (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T : ExecTrace) (ent : ExecTrace.Entry) : Prop :=
  (∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → TermRandAt i S g T e.msg) ∧
  (∀ e : StEntry, TraceEntryHas.proj ent = some e → StateRandAt i S g T e.st.state) ∧
  (∀ e : TREntry, TraceEntryHas.proj ent = some e → EventRandAt i S g T e.ev) ∧
  (∀ e : PQStEntry, TraceEntryHas.proj ent = some e → TermRandAt i S g T e.st.state.sk) ∧
  (∀ e : PQEvEntry, TraceEntryHas.proj ent = some e → PQEventRandAt i S g T e.ev)

@[expose] def TraceEntriesRand (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (T tr : ExecTrace) : Prop :=
  (∀ b, tr.BaseAttackerKnows b → TermRandAt i S g T b) ∧
  (∀ j (hj : j < tr.length), EntryRandAt i S g T (tr.at j hj))

theorem traceEntriesRand_nil : TraceEntriesRand i S g T (DY.Trace.nil : ExecTrace) :=
  ⟨fun _ h => by rw [DY.Trace.BaseAttackerKnows_eq_1] at h; exact h.elim,
   fun _ hj => by simp [DY.Trace.length_eq_1] at hj⟩

theorem traceEntriesRand_knows {tr : ExecTrace} (htr : TraceEntriesRand i S g T tr)
    {b : DY.Bytes} (hkn : b.AttackerKnows tr) : TRA b := attackerKnows_termRandAt htr.1 hkn

private theorem traceEntriesRand_append {tr : ExecTrace} {E : Type} [ExecTraceTypes.Has E]
    {e : E} (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → TRA b)
    (hent : EntryRandAt i S g T (TraceEntryHas.inj e)) (htr : TraceEntriesRand i S g T tr) :
    TraceEntriesRand i S g T (tr.append e) := by
  refine ⟨hbase, fun j hj => ?_⟩
  by_cases hlt : j < tr.length
  · rw [← DY.Trace.at_le tr (tr.append e) j hlt (DY.Trace.append_le tr e)]; exact htr.2 j hlt
  · have heq : j = tr.length := by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2] at hj; omega
    subst heq; simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2,
      DY.Trace.nil_length_not_lt, DY.Trace.length_eq_1, DY.Trace.length_eq_2] using hent

private theorem traceEntriesRand_at?_of {E : Type} [ExecTraceTypes.Has E] {P : E → Prop}
    (hp : ∀ ent, EntryRandAt i S g T ent → ∀ e : E, TraceEntryHas.proj ent = some e → P e)
    {tr : ExecTrace} (htr : TraceEntriesRand i S g T tr) {j : Nat} {e : E}
    (h : (tr.at? j : Option E) = some e) : P e := by
  unfold DY.Trace.at? at h; split at h
  · next hj => exact hp _ (htr.2 j hj) e h
  · cases h

theorem traceEntriesRand_at?_net {tr : ExecTrace} (htr : TraceEntriesRand i S g T tr)
    {j : Nat} {e : Network.ExecEntryT} (h : (tr.at? j : Option Network.ExecEntryT) = some e) :
    TRA e.msg := traceEntriesRand_at?_of (fun _ h => h.1) htr h
theorem traceEntriesRand_at?_st {tr : ExecTrace} (htr : TraceEntriesRand i S g T tr)
    {j : Nat} {e : StEntry} (h : (tr.at? j : Option StEntry) = some e) :
    StateRandAt i S g T e.st.state := traceEntriesRand_at?_of (fun _ h => h.2.1) htr h
private theorem traceEntriesRand_at?_tr {tr : ExecTrace} (htr : TraceEntriesRand i S g T tr)
    {j : Nat} {e : TREntry} (h : (tr.at? j : Option TREntry) = some e) :
    EventRandAt i S g T e.ev := traceEntriesRand_at?_of (fun _ h => h.2.2.1) htr h
theorem traceEntriesRand_at?_pqst {tr : ExecTrace} (htr : TraceEntriesRand i S g T tr)
    {j : Nat} {e : PQStEntry} (h : (tr.at? j : Option PQStEntry) = some e) :
    TRA e.st.state.sk := traceEntriesRand_at?_of (fun _ h => h.2.2.2.1) htr h
private theorem traceEntriesRand_at?_pqev {tr : ExecTrace} (htr : TraceEntriesRand i S g T tr)
    {j : Nat} {e : PQEvEntry} (h : (tr.at? j : Option PQEvEntry) = some e) :
    PQEventRandAt i S g T e.ev := traceEntriesRand_at?_of (fun _ h => h.2.2.2.2) htr h

@[expose] def TRand {α : Type} (Q : α → Prop) (x : Traceful α) : Prop :=
  ∀ tr : ExecTrace, (x.run tr).2.val ≤ T → TraceEntriesRand i S g T tr →
    TraceEntriesRand i S g T (x.run tr).2.val ∧ ∀ a, (x.run tr).1 = some a → Q a

local notation "TRnd" => TRand (i := i) (S := S) (g := g) (T := T)

theorem TRand.pure {α : Type} {Q : α → Prop} {a : α} (ha : Q a) : TRnd Q (pure a) := fun tr _ htr => by
  rw [Traceful.run_pure]; exact ⟨htr, fun _ hb => Option.some.inj hb ▸ ha⟩

theorem TRand.failure {α : Type} {Q : α → Prop} : TRnd Q (failure : Traceful α) := fun tr _ htr => by
  rw [Traceful.run_failure]; exact ⟨htr, fun _ hb => by cases hb⟩

theorem TRand.bind {α β : Type} {Q₁ : α → Prop} {Q₂ : β → Prop} {x : Traceful α}
    {f : α → Traceful β} (hx : TRnd Q₁ x) (hf : ∀ a, Q₁ a → TRnd Q₂ (f a)) : TRnd Q₂ (x >>= f) := by
  intro tr hle htr
  rw [Symbolic.Proofs.DyWP.ComposedWP.run_bind_snd] at hle ⊢
  rw [Symbolic.Proofs.DyWP.ComposedWP.run_bind_fst]; revert hle
  cases h1 : (x.run tr).1 with
  | none => intro hle; exact ⟨(hx tr hle htr).1, fun _ hb => by cases hb⟩
  | some a =>
    intro hle
    have h1' := hx tr (DY.Trace.le_trans _ _ _ ((f a).run (x.run tr).2.val).2.property hle) htr
    exact hf a (h1'.2 a h1) (x.run tr).2.val hle h1'.1

local infixr:55 " >>=ᵀ " => TRand.bind

theorem TRand.guardP (p : Prop) {_ : Decidable p} :
    TRnd (fun _ => True) (@_root_.guard Traceful _ p _) := by
  unfold _root_.guard; split <;> [exact TRand.pure trivial; exact TRand.failure]

theorem TRand.guardTrace (p : ExecTrace → Bool) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.guardTrace p) := fun tr _ htr => by
  unfold DY.Libsignal.TripleRatchet.guardTrace; erw [Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

theorem TRand.requireTracePredicate (p : ExecTrace → Bool) :
    TRnd (fun _ => True) (DY.Libsignal.PQXDH.guardTrace p) := fun tr _ htr => by
  unfold DY.Libsignal.PQXDH.guardTrace; simp only [Traceful.run_mk]; split <;> exact ⟨htr, fun _ _ => trivial⟩

theorem TRand.traceLength : TRnd (fun _ => True) DY.Libsignal.TripleRatchet.traceLength :=
  fun tr _ htr => by unfold DY.Libsignal.TripleRatchet.traceLength; erw [Traceful.run_mk]; exact ⟨htr, fun _ _ => trivial⟩

private theorem TRand.getEntry_of {E : Type} [ExecTraceTypes.Has E] {P : E → Prop}
    (hp : ∀ tr, TraceEntriesRand i S g T tr → ∀ j e, (tr.at? j : Option E) = some e → P e)
    (j : Nat) : TRnd P (DY.getEntry j) := fun tr _ htr => by
  rw [DY.getEntry_eq_1, Traceful.run_mk]; exact ⟨htr, fun _ he => hp tr htr j _ he⟩

theorem TRand.getEntry_tr (j : Nat) :
    TRnd (fun e : TREntry => EventRandAt i S g T e.ev) (DY.getEntry j) :=
  TRand.getEntry_of (fun _ htr _ _ => traceEntriesRand_at?_tr htr) j

theorem TRand.receiveMessage (j : Nat) : TRnd TRA (Network.receiveMessage j) := by
  rw [DY.Network.receiveMessage_eq_1]
  exact TRand.getEntry_of (fun _ htr _ _ => traceEntriesRand_at?_net htr) j >>=ᵀ fun _ => TRand.pure

private theorem TRand.getLocalState_aux {St : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)] {P : St → Prop}
    (hp : ∀ tr, TraceEntriesRand i S g T tr → ∀ j (e : PersistentGlobalState.State.ExecEntryT
      (PersistentLocalState.LocalState St)), tr.at? j = some e → P e.st.state)
    (p : Participant) (j : Nat) : TRnd P (PersistentLocalState.getLocalState p j) := by
  rw [DY.PersistentLocalState.getLocalState_eq_1, DY.PersistentGlobalState.getGlobalState_eq_1]
  exact (TRand.getEntry_of hp j >>=ᵀ fun _ he =>
    TRand.pure (Q := fun ls : PersistentLocalState.LocalState St => P ls.state) he) >>=ᵀ
    fun _ hst => TRand.guardP _ >>=ᵀ fun _ _ => TRand.pure hst

theorem TRand.getLocalState (p : Participant) (j : Nat) :
    TRnd (StateRandAt i S g T) (PersistentLocalState.getLocalState p j) :=
  TRand.getLocalState_aux (fun _ htr _ _ => traceEntriesRand_at?_st htr) p j

theorem TRand.getKey (p : Participant) (stateIdx : Nat) (kind : KeyKind) :
    TRnd TRA (DY.Libsignal.PQXDH.getKey p stateIdx kind) :=
  TRand.getLocalState_aux (fun _ htr _ _ => traceEntriesRand_at?_pqst htr) p stateIdx >>=ᵀ
    fun _ hst => TRand.guardP _ >>=ᵀ fun _ _ => TRand.pure hst

theorem TRand.lookupIdentity (p : Participant) (regIdx : Nat) :
    TRnd (fun kv : DY.Bytes × DY.Bytes => TRA kv.1 ∧ TRA kv.2)
      (DY.Libsignal.PQXDH.lookupIdentity p regIdx) := by
  unfold DY.Libsignal.PQXDH.lookupIdentity
  refine TRand.getEntry_of (fun _ htr _ _ => traceEntriesRand_at?_pqev htr) regIdx >>=ᵀ fun e he => ?_
  cases hev : e.ev with
  | IdentityRegistered p' _ _ _ => rw [hev] at he; exact TRand.guardP (p' = p) >>=ᵀ fun _ _ => TRand.pure he
  | _ => exact TRand.failure

private theorem proj_inj {E : Type} [ExecTraceTypes.Has E] (e : E) :
    (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e := by
  rw [TraceEntryHas.inj_proj_eq]

private theorem proj_inj_of {E : Type} [ExecTraceTypes.Has E] {P : E → Prop} {e : E} (hP : P e) :
    ∀ e' : E, TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) = some e' → P e' :=
  fun _ h => Option.some.inj ((proj_inj e).symm.trans h) ▸ hP

private theorem entryRandAt_mk {ent : ExecTrace.Entry}
    (h1 : ∀ e : Network.ExecEntryT, TraceEntryHas.proj ent = some e → TRA e.msg := by intro _ h; cases h)
    (h2 : ∀ e : StEntry, TraceEntryHas.proj ent = some e → StateRandAt i S g T e.st.state := by intro _ h; cases h)
    (h3 : ∀ e : TREntry, TraceEntryHas.proj ent = some e → EventRandAt i S g T e.ev := by intro _ h; cases h)
    (h4 : ∀ e : PQStEntry, TraceEntryHas.proj ent = some e → TRA e.st.state.sk := by intro _ h; cases h)
    (h5 : ∀ e : PQEvEntry, TraceEntryHas.proj ent = some e → PQEventRandAt i S g T e.ev := by intro _ h; cases h) :
    EntryRandAt i S g T ent := ⟨h1, h2, h3, h4, h5⟩

private theorem randAt_append_self (tr : ExecTrace) (n : Nat) :
    RandAt (tr.append (DY.Random.ExecEntryT.mk n)) tr.length n := by
  have hlt : tr.length < (tr.append (DY.Random.ExecEntryT.mk n)).length := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  unfold RandAt; simp only [DY.Trace.at?, hlt, ↓reduceDIte]
  simpa [DY.Trace.append_eq_1, DY.Trace.snoc, DY.Trace.at_eq_2, DY.Trace.nil_length_not_lt,
    DY.Trace.length_eq_1, DY.Trace.length_eq_2] using proj_inj (DY.Random.ExecEntryT.mk n)

theorem TRand.genRand (n : Nat) : TRnd TRA (DY.Random.genRand n) := by
  intro tr hle htr
  rw [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk] at hle ⊢
  dsimp only at hle ⊢; rw [Traceful.run_pure] at hle ⊢
  refine ⟨traceEntriesRand_append (fun b hb => htr.1 b ((Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_rnd tr n b).mp hb))
    entryRandAt_mk htr, fun _ ha => by
    injection ha with ha; subst ha; exact termRandAt_rand i S g (RandAt.mono hle (randAt_append_self tr n))⟩

theorem TRand.sendMessage {msg : DY.Bytes} (hm : TRA msg) : TRnd (fun _ => True) (Network.sendMessage msg) := by
  intro tr _ htr; rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesRand_append (fun b hb => ((Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_net tr msg b).mp hb).elim
      (fun heq => heq ▸ hm) (htr.1 b)) (entryRandAt_mk (h1 := proj_inj_of hm)) htr, fun _ _ => trivial⟩

private theorem TRand.storeLocalState_aux {St : Type}
    [ExecTraceTypes.Has (PersistentLocalState.State.ExecEntryT St)] (p : Participant) (st : St)
    (hent : EntryRandAt i S g T
      (TraceEntryHas.inj (⟨⟨p, st⟩⟩ : PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState St))))
    (hbk : ∀ tr b, DY.Trace.BaseAttackerKnows (tr.append
        (⟨⟨p, st⟩⟩ : PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState St))) b ↔
      DY.Trace.BaseAttackerKnows tr b) :
    TRnd (fun _ => True) (PersistentLocalState.storeLocalState p st) := fun tr _ htr => by
  rw [DY.PersistentLocalState.storeLocalState_eq_1, DY.PersistentGlobalState.storeGlobalState_eq_1,
    DY.appendEntry_eq_1, Traceful.run_mk]
  exact ⟨traceEntriesRand_append (fun b hb => htr.1 b ((hbk tr b).mp hb)) hent htr, fun _ _ => trivial⟩

theorem TRand.storeLocalState (p : Participant) {st : TRState} (hst : StateRandAt i S g T st) :
    TRnd (fun _ => True) (PersistentLocalState.storeLocalState p st) :=
  TRand.storeLocalState_aux p st (entryRandAt_mk (h2 := proj_inj_of (e := (⟨⟨p, st⟩⟩ : StEntry)) hst))
    (fun tr b => Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_trSt tr ⟨⟨p, st⟩⟩ b)

theorem TRand.storePQLocalState (p : Participant) {st : PQXDHState} (hsk : TRA st.sk) :
    TRnd (fun _ => True) (PersistentLocalState.storeLocalState p st) :=
  TRand.storeLocalState_aux p st (entryRandAt_mk (h4 := proj_inj_of (e := (⟨⟨p, st⟩⟩ : PQStEntry)) hsk))
    (fun tr b => Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_pqSt tr ⟨⟨p, st⟩⟩ b)

private theorem TRand.logEvent_aux {Ev : Type} [ExecTraceTypes.Has (DY.ProtocolEvent.ExecEntryT Ev)]
    (ev : Ev) (hent : EntryRandAt i S g T (TraceEntryHas.inj (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev)))
    (hbk : ∀ tr b, DY.Trace.BaseAttackerKnows (tr.append (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT Ev)) b ↔
      DY.Trace.BaseAttackerKnows tr b) :
    TRnd (fun _ => True) (DY.ProtocolEvent.logEvent ev) := fun tr _ htr => by
  rw [DY.ProtocolEvent.logEvent_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]
  exact ⟨traceEntriesRand_append (fun b hb => htr.1 b ((hbk tr b).mp hb)) hent htr, fun _ _ => trivial⟩

theorem TRand.logEvent {ev : TREvent} (hev : EventRandAt i S g T ev) :
    TRnd (fun _ => True) (DY.ProtocolEvent.logEvent ev) :=
  TRand.logEvent_aux ev (entryRandAt_mk (h3 := proj_inj_of (e := (⟨ev⟩ : TREntry)) hev))
    (fun tr b => Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_trEv tr ev b)

theorem TRand.logPQEvent {ev : PQXDHEvent} (hev : PQEventRandAt i S g T ev) :
    TRnd (fun _ => True) (DY.ProtocolEvent.logEvent ev) :=
  TRand.logEvent_aux ev (entryRandAt_mk (h5 := proj_inj_of (e := (⟨ev⟩ : PQEvEntry)) hev))
    (fun tr b => Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_pqEv tr ev b)

theorem TRand.logCEvent (ev : ComposedEvent) : TRnd (fun _ => True) (DY.ProtocolEvent.logEvent ev) :=
  TRand.logEvent_aux ev entryRandAt_mk
    (fun tr b => Symbolic.Proofs.DyWP.ComposedWP.baseAttackerKnows_append_cEv tr ev b)

/-! ## Protocol Helpers and Ratchet Operations -/

theorem termRandAt_hmac {k m : DY.Bytes} (hk : TRA k) (hm : TRA m) : TRA (hmac k m) :=
  termRandAt_kdfExtract i S g hk hm
theorem termRandAt_hkdfBlock1 {prk info : DY.Bytes} (hp : TRA prk) (hi : TRA info) : TRA (hkdfBlock1 prk info) :=
  termRandAt_hmac hp (termRandAt_concat hi trLit)
theorem termRandAt_hkdfBlock2 {prk info : DY.Bytes} (hp : TRA prk) (hi : TRA info) : TRA (hkdfBlock2 prk info) :=
  termRandAt_hmac hp (termRandAt_concat (termRandAt_hkdfBlock1 hp hi) (termRandAt_concat hi trLit))
theorem termRandAt_hkdfBlock3 {prk info : DY.Bytes} (hp : TRA prk) (hi : TRA info) : TRA (hkdfBlock3 prk info) :=
  termRandAt_hmac hp (termRandAt_concat (termRandAt_hkdfBlock2 hp hi) (termRandAt_concat hi trLit))
private theorem termRandAt_kdfRk {rk dhOut : DY.Bytes} (hrk : TRA rk) (hdh : TRA dhOut) :
    TRA (kdfRk rk dhOut).1 ∧ TRA (kdfRk rk dhOut).2 :=
  ⟨termRandAt_hkdfBlock1 (termRandAt_hmac hrk hdh) trLit, termRandAt_hkdfBlock2 (termRandAt_hmac hrk hdh) trLit⟩
theorem termRandAt_createChain {rk pk sk : DY.Bytes} (hrk : TRA rk) (hpk : TRA pk) (hsk : TRA sk) :
    TRA (createChain rk pk sk).1 ∧ TRA (createChain rk pk sk).2 :=
  termRandAt_kdfRk hrk (termRandAt_dh (termRandAt_x25519Key hpk) hsk)
theorem termRandAt_kdfCk {ck : DY.Bytes} (hck : TRA ck) : TRA (kdfCk ck).1 ∧ TRA (kdfCk ck).2 :=
  ⟨termRandAt_hmac hck trLit, termRandAt_hmac hck trLit⟩
private theorem termRandAt_chainKeyAt : ∀ {ck : DY.Bytes} (n : Nat), TRA ck → TRA (chainKeyAt ck n)
  | _, 0, hck => hck
  | _, n + 1, hck => termRandAt_chainKeyAt n (termRandAt_kdfCk hck).1
theorem termRandAt_trMsgKeys {pqSalt seed : DY.Bytes} (hpq : TRA pqSalt) (hs : TRA seed) :
    TRA (trMsgKeys pqSalt seed).cipherKey ∧ TRA (trMsgKeys pqSalt seed).macKey ∧
      TRA (trMsgKeys pqSalt seed).iv :=
  ⟨termRandAt_hkdfBlock1 (termRandAt_hmac hpq hs) trLit,
   termRandAt_hkdfBlock2 (termRandAt_hmac hpq hs) trLit,
   termRandAt_hkdfBlock3 (termRandAt_hmac hpq hs) trLit⟩
theorem termRandAt_computeMac {mk sik rik w : DY.Bytes} (hmk : TRA mk) (hsik : TRA sik)
    (hrik : TRA rik) (hw : TRA w) : TRA (computeMac mk sik rik w) :=
  termRandAt_trunc8 i S g (termRandAt_hmac hmk (termRandAt_concat hsik (termRandAt_concat hrik hw)))
theorem termRandAt_trHonestWireMsg {rk ct pq : DY.Bytes} (hrk : TRA rk) (c pc : UInt32)
    (hct : TRA ct) (hpq : TRA pq) : TRA (trHonestWireMsg rk c pc ct pq) :=
  (termRandAt_trWire_pack i S g T _).mpr ⟨hrk, hct, hpq⟩

@[expose] def TRSignalMsgRandAt (msg : TRSignalMsg) : Prop :=
  TRA msg.wire ∧ TRA msg.mac ∧ TRA msg.ratchetKey ∧ TRA msg.ciphertext ∧ TRA msg.pqRatchet

local notation "TRS" => TRSignalMsgRandAt (i := i) (S := S) (g := g) (T := T)

private theorem termRandAt_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : TRA t) (hp : parseTrSignalMsg t = some msg) : TRS msg := by
  unfold parseTrSignalMsg at hp; simp only [bind, Option.bind] at hp
  split at hp <;> try cases hp
  next p hsp =>
  rcases p with ⟨wire, mac⟩
  rw [← DY.Concat.concat_split t (t.length - DY.Trunc.trunc8Length) wire mac hsp] at ht
  obtain ⟨hw, hm⟩ := (termRandAt_concat_pack i S g T ⟨wire, mac⟩).mp ht
  dsimp only at hp; split at hp <;> try cases hp
  next x hx =>
  have hpv := DY.Bytes.pack_view? DY.TrWire.TrWireMsg.SubF wire
  change wire.view? DY.TrWire.TrWireMsg.SubF = some x at hx; rw [hx] at hpv
  have hwf := hw; rw [← hpv] at hwf
  have h3 := (termRandAt_trWire_pack i S g T x).mp hwf; exact ⟨hw, hm, h3.1, h3.2.1, h3.2.2⟩

theorem TRand.receiveSignalMsg (msgIdx : Nat) :
    TRnd TRS (DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx) := by
  unfold DY.Libsignal.TripleRatchet.receiveSignalMsg
  refine TRand.receiveMessage msgIdx >>=ᵀ fun t ht => ?_; split
  · next msg hp => exact TRand.guardP _ >>=ᵀ fun _ _ => TRand.pure (termRandAt_parseTrSignalMsg ht hp)
  · exact TRand.failure

@[expose] def ChainRandAt (c : RecvChain) : Prop := TRA c.ratchetKey ∧ TRA c.chainKey

local notation "ChR" => ChainRandAt (i := i) (S := S) (g := g) (T := T)

theorem termRandAt_findRecvChain {st : TRState} {pk : DY.Bytes} {c : RecvChain}
    (hst : StateRandAt i S g T st) (hf : findRecvChain st.recv pk = some c) : ChR c :=
  hst.2.2.2.2.2.2.2 c (List.mem_of_find?_eq_some hf)

private theorem termRandAt_recvChainFor {st : TRState} {pk : DY.Bytes} {c : RecvChain} {b : Bool}
    (hst : StateRandAt i S g T st) (hpk : TRA pk) (hr : recvChainFor st.toDRState pk = some (c, b)) :
    ChR c := by
  unfold recvChainFor at hr; split at hr
  · next c' hf => injection hr with hr; injection hr with hc _; subst hc; exact termRandAt_findRecvChain hst hf
  · split at hr
    · cases hr
    · injection hr with hr; injection hr with hc _; subst hc
      exact ⟨hpk, (termRandAt_createChain hst.2.2.1 hpk hst.2.2.2.1).2⟩

private theorem TRand.dhRatchetStep {st : TRState} {pk : DY.Bytes} (hst : StateRandAt i S g T st)
    (hpk : TRA pk) :
    TRnd (fun p : TRState × RecvChain => StateRandAt i S g T p.1 ∧ ChR p.2)
      (DY.Libsignal.TripleRatchet.dhRatchetStep st pk) := by
  rw [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
  refine TRand.guardP _ >>=ᵀ fun _ _ => TRand.genRand 32 >>=ᵀ fun dhs hdhs => ?_
  have hc1 := termRandAt_createChain hst.2.2.1 hpk hst.2.2.2.1
  have hc2 := termRandAt_createChain hc1.1 hpk hdhs
  have hc_new : ChR (RecvChain.mk pk (createChain st.rk pk st.dhs).2 0 (st.rIdx + 2)) := ⟨hpk, hc1.2⟩
  refine TRand.pure ⟨⟨hst.1, hst.2.1, hc2.1, hdhs, hc2.2, hst.2.2.2.2.2.1,
    hst.2.2.2.2.2.2.1, fun c' hc' => ?_⟩, hc_new⟩
  rcases List.mem_append.mp (List.mem_of_mem_drop hc') with hmem | hmem
  · exact hst.2.2.2.2.2.2.2 c' hmem
  · rcases List.mem_singleton.mp hmem with rfl; exact hc_new

theorem TRand.ensureReceiverChain {st : TRState} {pk : DY.Bytes} (hst : StateRandAt i S g T st)
    (hpk : TRA pk) :
    TRnd (fun p : TRState × RecvChain × Bool => StateRandAt i S g T p.1 ∧ ChR p.2.1)
      (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := by
  rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]; split
  · next c hr => exact TRand.pure ⟨hst, termRandAt_recvChainFor hst hpk hr⟩
  · exact TRand.dhRatchetStep hst hpk >>=ᵀ fun ⟨_, _⟩ h => TRand.pure h
  · exact TRand.failure

theorem termRandAt_consumeMessageKey {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (hc : ChR c) (hcm : consumeMessageKey c counter = some (seed, c')) : TRA seed ∧ ChR c' := by
  unfold consumeMessageKey at hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  split at hcm; · cases hcm
  injection hcm with hcm; injection hcm with hs hc'; subst hs hc'
  have hck := termRandAt_kdfCk (termRandAt_chainKeyAt (counter.toNat - c.index.toNat) hc.2)
  exact ⟨hck.2, hc.1, hck.1⟩

theorem stateRandAt_setRecvChain {st : TRState} {c' : RecvChain} {spqr' : DY.Bytes}
    (hst : StateRandAt i S g T st) (hc' : ChR c') (hspqr' : TRA spqr') :
    StateRandAt i S g T { st with recv := setRecvChain st.recv c', spqr := spqr' } := by
  refine ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hspqr', fun c hc => ?_⟩
  unfold setRecvChain at hc; obtain ⟨c₀, hc₀, heq⟩ := List.mem_map.mp hc; split at heq <;> subst heq
  · exact hc'
  · exact hst.2.2.2.2.2.2.2 c₀ hc₀

theorem TRand.verifyMacAndDecrypt {st : TRState} {msg : TRSignalMsg} {pqSalt seed : DY.Bytes}
    (hmsg : TRS msg) : TRnd TRA (DY.Libsignal.TripleRatchet.verifyMacAndDecrypt st msg pqSalt seed) := by
  unfold DY.Libsignal.TripleRatchet.verifyMacAndDecrypt
  exact TRand.guardP _ >>=ᵀ fun _ _ _ _ htr => by
    erw [Traceful.run_mk]; exact ⟨htr, fun _ hm => termRandAt_symDec hm hmsg.2.2.2.1⟩

theorem TRand.logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx src : Nat) (hpk : TRA pk) :
    ∀ (ck : DY.Bytes) (n : UInt32) (k : Nat), TRA ck →
      TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.logSkippedKeys s pk rIdx src ck n k)
  | _, _, 0, _ => by unfold DY.Libsignal.TripleRatchet.logSkippedKeys; exact TRand.pure trivial
  | ck, n, k + 1, hck => by
    unfold DY.Libsignal.TripleRatchet.logSkippedKeys; have hkdf := termRandAt_kdfCk hck
    exact TRand.logEvent ⟨hkdf.2, hpk⟩ >>=ᵀ fun _ _ =>
      TRand.logSkippedKeys s pk rIdx src hpk (kdfCk ck).1 (n + 1) k hkdf.1

theorem TRand.logMessageKeyAndStore (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : DY.Bytes) (n : UInt32) (rIdx par : Nat) {st : TRState} (hst : StateRandAt i S g T st) :
    TRnd (fun _ => True) (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s dir seed pqSalt n rIdx par st) :=
  TRand.logEvent trivial >>=ᵀ fun _ _ => TRand.storeLocalState me hst

end Core

end Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase

-- AUTO-BRIDGE BEGIN
namespace Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
export Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase
  (RandAt MemoRandAt TermRandAt termRandAt_rand termRandAt_dhPk_pack
   termRandAt_kemPk_pack termRandAt_x25519Key termRandAt_dh
   termRandAt_literalToBytes termRandAt_concat termRandAt_dhPk termRandAt_kemPk
   termRandAt_kemEncap termRandAt_kemDecap termRandAt_kemRej termRandAt_vk termRandAt_sign
   termRandAt_symEnc termRandAt_spqrParams termRandAt_spqrInit termRandAt_spqrSend
   termRandAt_spqrRecv attackerKnows_termRandAt termRandAt_compat StEntry TREntry
   PQStEntry PQEvEntry CEvEntry StateRandAt termRandAt_serialize_tr
   termRandAt_serialize_pq EventRandAt PQEventRandAt EntryRandAt TraceEntriesRand
   traceEntriesRand_nil traceEntriesRand_knows traceEntriesRand_at?_net
   traceEntriesRand_at?_st traceEntriesRand_at?_pqst TRand termRandAt_hmac
   termRandAt_hkdfBlock1 termRandAt_hkdfBlock2 termRandAt_hkdfBlock3
   termRandAt_createChain termRandAt_kdfCk termRandAt_trMsgKeys
   termRandAt_computeMac termRandAt_trHonestWireMsg TRSignalMsgRandAt ChainRandAt
   termRandAt_findRecvChain termRandAt_consumeMessageKey stateRandAt_setRecvChain)
end Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux
namespace Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux.RandAt
export Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase.RandAt (mono)
end Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux.RandAt
namespace Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux.TermRandAt
export Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase.TermRandAt (mono)
end Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux.TermRandAt
namespace Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux.TRand
export Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAuxBase.TRand
  (pure failure bind guardP guardTrace requireTracePredicate traceLength
   getEntry_tr receiveMessage getLocalState getKey lookupIdentity genRand
   sendMessage storeLocalState storePQLocalState logEvent logPQEvent logCEvent
   receiveSignalMsg ensureReceiverChain verifyMacAndDecrypt logSkippedKeys
   logMessageKeyAndStore)
end Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionAux.TRand
-- AUTO-BRIDGE END
