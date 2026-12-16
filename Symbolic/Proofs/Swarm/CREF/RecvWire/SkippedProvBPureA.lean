/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.CaseSplit -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.G1Rep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTRStrong -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSep -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkSeedSepGood -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeIdInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.ByteChainReselect.C16 -- proof-setup: allow-public-import
import Comparse.Basic
import DY.ALaCarte.Basic
import DY.Actions.Network
import DY.Actions.PersistentGlobalState
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
import DY.Bytes.AttackerKnowledge
import DY.Bytes.Basic
import DY.Comparse
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DY.Trace.BaseAttackerKnowledge
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.Comparse.Basic
import DyLeanLemmas.DY.ALaCarte.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Comparse
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepSpqrHonestPure
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkBobGuard
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkAkRootTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.RkTwin
import Symbolic.Proofs.Swarm.CREF.TR.G1.SpineLink
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedProvTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Specifications.Model.EquationalTheory.Trunc

/-!
# Skipped-Key `ProvB` Base Provenance and Non-Junk Helpers

Provides `SkippedKeyStored` provenance (`good_of_skippedKeyStored`, `exists_kdfCk_of_skippedKeyStored`,
`pk_attackerKnows_of_skippedKeyStored`, `seedSepAK_good_of_reachable`), `SpineRkK` chain-key stepping,
`spb_compSessionAt_resp_ikm_dh_eq`, and the `SkippedFreshAliasExclB` non-junk helpers.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR.G1

open DY.Libsignal.Refinement (x25519AgreementSymbol)

cref_open
open DY DY.Comparse DY.DiffieHellman DY.Literal DY.X25519
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet (RecvChain hmac hkdfBlock1 hkdfBlock2 lit createChain x25519LowOrder
  kdfRk messageVersion findRecvChain recvChainFor)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open Symbolic.Swarm.CREF (gamma'_pack_kdf)
open Symbolic.Swarm.CREF.TR

/-! ## `ShapeRigid`, `CaseA'`, and `CaseB'` -/

/-- A term `u` is `ShapeRigid` if `TermShapeId u` holds and `u` is its own unique shape preimage. -/
@[expose] def ShapeRigid (u : DY.Bytes) : Prop :=
  TermShapeId u ∧ ∀ i S g v, (gamma' i S g v).shape = u → v = u

/-- The stripped key `normalizeX25519Key pk` is `ShapeRigid` and `dhPk`-headed. -/
@[expose] def CaseA' (pk : DY.Bytes) : Prop :=
  ShapeRigid (DY.X25519.normalizeX25519Key pk) ∧
  ∃ a : DY.Bytes, DY.X25519.normalizeX25519Key pk = DY.DiffieHellman.dhPk a

/-- Complement of `CaseA'`. -/
@[expose] def CaseB' (pk : DY.Bytes) : Prop := ¬ CaseA' pk

theorem assumedInjective_dhPk_tr (a : DY.Bytes) :
    assumedInjective (DY.DiffieHellman.dhPk a) = true := by
  change assumedInjective (({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) = true
  simp only [assumedInjective, BytesView.view_pack, Option.isSome_some, Bool.true_or, Bool.or_true]

/-- If `ShapeRigid pk` holds and `(gamma' interpretation S g u).shape = pk`, then `u = pk`. -/
theorem eq_of_shape_eq_shapeRigid (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {u pk : DY.Bytes} (hrigid : ShapeRigid pk)
    (hshape : (gamma' interpretation S g u).shape = pk) : u = pk :=
  hrigid.2 interpretation S g u hshape

/-! ## Stored ratchet-key memo membership via `Comparse.BytesCompatiblePred` -/

private theorem memo_lhs_subset_memo_concat (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (l r : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g l).memo) : e ∈ (gamma' i S g (Concat.concat l r)).memo := by
  unfold gamma' at he ⊢
  rw [show Concat.concat l r = ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g)]
  simp [concretizeConcat, node, he]

private inductive MemOrLitConcat (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (M : List (DY.Bytes × DY.Bytes × HwBytes)) : DY.Bytes → Prop
  | memo {b : DY.Bytes} : (∀ e ∈ (gamma' i S g b).memo, e ∈ M) → MemOrLitConcat i S g M b
  | lit (bs : ByteArray) : MemOrLitConcat i S g M (Literal.literalToBytes bs)
  | concat {a b : DY.Bytes} : MemOrLitConcat i S g M a → MemOrLitConcat i S g M b →
      MemOrLitConcat i S g M (Concat.concat a b)

private instance memOrLitConcat_compat (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (M : List (DY.Bytes × DY.Bytes × HwBytes)) :
    Comparse.BytesCompatiblePred (MemOrLitConcat i S g M) where
  pred_empty := .lit _
  pred_fromByteArray bs := .lit bs
  pred_concat _ _ ha hb := .concat ha hb
  pred_split buf j hbuf := by
    simp only [Comparse.BytesLike.split]
    rcases hsp : DY.Concat.split buf j with _ | ⟨b1, b2⟩
    · trivial
    · rw [← DY.Concat.concat_split buf j b1 b2 hsp] at hbuf
      generalize hu : Concat.concat b1 b2 = u at hbuf
      cases hbuf with
      | memo hm =>
        exact ⟨.memo fun e he => hm e (hu ▸ memo_lhs_subset_memo_concat i S g b1 b2 he),
          .memo fun e he => hm e (hu ▸ memo_rhs_subset_memo_concat i S g b1 b2 he)⟩
      | lit bs =>
        exact (DY.BytesView.pack_ne_pack_of_proj_none
          (F1 := DY.Concat.Concat.SubF) (F2 := DY.Literal.Literal.SubF) hu).elim
      | concat ha hb =>
        cases (DY.BytesView.pack_inj (SubF := DY.Concat.Concat.SubF)).mp hu; exact ⟨ha, hb⟩

private theorem self_mem_memo_of_caseA' (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {pk : DY.Bytes} (hCaseA' : CaseA' pk) :
    (pk, pk, gamma i S g pk) ∈ (gamma' i S g pk).memo ∧
      pk.view? DY.Literal.Literal.SubF = none ∧ pk.view? DY.Concat.Concat.SubF = none := by
  have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
  rcases hv : pk.view? DY.X25519.Variant.SubF with _ | v
  · obtain ⟨a, ha⟩ := hCaseA'.2
    have hpk : pk = dhPk a := by simpa [DY.X25519.normalizeX25519Key, hv] using ha
    have hsid : (gamma' i S g pk).shape = pk := by
      simpa [DY.X25519.normalizeX25519Key, hv] using hCaseA'.1.1 i S g
    rw [hpk] at hsid ⊢
    refine ⟨?_, DY.BytesView.view?_pack_eq_none _ ({ sk := a } : DY.DiffieHellman.DhPk.SubF _),
      DY.BytesView.view?_pack_eq_none _ ({ sk := a } : DY.DiffieHellman.DhPk.SubF _)⟩
    have hself : (dhPk a, (gamma' i S g (dhPk a)).shape, gamma i S g (dhPk a)) ∈
        (gamma' i S g (dhPk a)).memo := by
      change (dhPk a, (gamma' i S g (dhPk a)).shape, (gamma' i S g (dhPk a)).bytes) ∈ _
      unfold gamma'
      rw [show dhPk a = ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
        DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)]
      simp [concretizeDhPk, node]
    rwa [hsid] at hself
  · rw [hv] at hp; dsimp only at hp
    have hkey : (gamma' i S g v.key).shape = v.key := by
      simpa [DY.X25519.normalizeX25519Key, hv] using hCaseA'.1.1 i S g
    have hsid : (gamma' i S g v.pack).shape = v.pack := by
      rw [shape_variant_pack_sid, hkey]
    rw [← hp]
    refine ⟨?_, DY.BytesView.view?_pack_eq_none _ v, DY.BytesView.view?_pack_eq_none _ v⟩
    have hself : (v.pack, (gamma' i S g v.pack).shape, gamma i S g v.pack) ∈
        (gamma' i S g v.pack).memo := by
      change (v.pack, (gamma' i S g v.pack).shape, (gamma' i S g v.pack).bytes) ∈ _
      unfold gamma'; rw [DY.Bytes.rec_eq (concretizeVariant i) (concretizeAll i S g)]
      simp [concretizeVariant, node]
    rwa [hsid] at hself

/-- Every stored receiver chain key `c.ratchetKey` with `CaseA' c.ratchetKey` appears as a
self-memo entry in `prefixTerms`. -/
theorem rk_mem_prefixTerms_memo_tr (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {r₀ : ProtocolSetup} {tr : ExecTrace}
    {vis : List VisEntry} {st : TRState} {c : RecvChain}
    (hst : st ∈ availableStates r₀ tr) (hc : c ∈ st.recv) (hCaseA' : CaseA' c.ratchetKey) :
    (c.ratchetKey, c.ratchetKey, gamma interpretation S g c.ratchetKey) ∈
      (prefixTerms r₀ tr vis).flatMap (fun u => (gamma' interpretation S g u).memo) := by
  obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp (hst : st ∈ (storedStates r₀ tr).map (·.state))
  let M := (gamma' interpretation S g (Comparse.serialize ls : DY.Bytes)).memo
  have hwf : (Comparse.ParseableSerializeable.mf (a := PersistentLocalState.LocalState TRState)).wf
      (MemOrLitConcat interpretation S g M) ls :=
    (Comparse.ExtensibleMessageFormat.wf_eq _ (MemOrLitConcat interpretation S g M) ls).mpr
      (by rw [← DY.Comparse.serialize_eq_1]; exact .memo fun _ h => h)
  simp [Comparse.ParseableSerializeable.mf, Comparse.ParseableSerializeableNE.mf] at hwf
  have hmem : MemOrLitConcat interpretation S g M c.ratchetKey := (hwf.2.2.2.2.2.2.2 c hc).1
  obtain ⟨hself, hnl, hnc⟩ := self_mem_memo_of_caseA' interpretation S g hCaseA'
  have hinM : (c.ratchetKey, c.ratchetKey, gamma interpretation S g c.ratchetKey) ∈ M := by
    generalize hu : c.ratchetKey = u at hmem hnl hnc
    cases hmem with
    | memo hm => exact hm _ (hu ▸ hself)
    | lit bs =>
      change (({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes).pack).view? _ = none at hnl
      rw [DY.BytesView.view_pack] at hnl; cases hnl
    | concat _ _ =>
      change (({ lhs := _, rhs := _ } : DY.Concat.Concat.SubF DY.Bytes).pack).view? _ = none at hnc
      rw [DY.BytesView.view_pack] at hnc; cases hnc
  refine List.mem_flatMap.mpr ⟨Comparse.serialize ls, ?_, hinM⟩
  unfold prefixTerms principalTerms
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem hls)))

/-! ## `InstallWitnessTR` and `JunkTR` -/

/-- Every receiver chain `c ∈ st.recv` of an available state `st` has an available state `H` whose
`H.rk` was derived by a sending half-step on `c.ratchetKey` with secret key `H.dhs` and whose
`H.recv` contains a chain with `ratchetKey = c.ratchetKey`. -/
@[expose] def InstallWitnessTR (r₀ : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ st ∈ availableStates r₀ tr, ∀ c ∈ st.recv, ∃ H ∈ availableStates r₀ tr, ∃ rk1,
    H.rk = (createChain rk1 c.ratchetKey H.dhs).1 ∧
    ∃ c₁ ∈ H.recv, c₁.ratchetKey = c.ratchetKey

/-- A ratchet key `pk` whose stripped X25519 key is not an honest `dhPk (randTerm i 32)`. -/
@[expose] def JunkTR (pk : DY.Bytes) : Prop :=
  ∀ i : Nat, DY.X25519.normalizeX25519Key pk ≠ DY.DiffieHellman.dhPk (randTerm i 32)

theorem junkTR_of_caseB' {pk : DY.Bytes} (hB : CaseB' pk) : JunkTR pk := fun i heq =>
  hB ⟨heq ▸ ⟨termShapeId_dhPk (termShapeId_randTerm32 i), fun interp S g _ h =>
      (eq_dhPk_randTerm32_of_shape_eq interp S g i
        ((termShapeId_dhPk (termShapeId_randTerm32 i) interp S g).trans h.symm)).symm⟩,
    randTerm i 32, heq⟩

/-! ## Ratchet-key agreement under `CaseA'` -/

theorem findRecvChain_none_of_hist_tr {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {r₀ : ProtocolSetup} {ms : List Move}
    (hHist : RecvHistInvTR interpretation S g r₀ ms) {H : TRState}
    (hH : H ∈ availableStates r₀ (runTraceMoves r₀ ms)) {c₁ : RecvChain} {pk rk : DY.Bytes}
    (h₁ : c₁ ∈ H.recv) (hc₁ : c₁.ratchetKey = pk) (hne : rk ≠ pk)
    (hγ : gamma interpretation S g rk = gamma interpretation S g pk) :
    findRecvChain H.recv rk = none := by
  cases hf : findRecvChain H.recv rk with
  | none => rfl
  | some c₂ =>
    obtain ⟨h₂, hc₂⟩ := mem_recv_of_findRecvChain_eq_some hf
    have heq := List.inj_on_of_nodup_map (hHist H hH) h₁ h₂ (by rw [hc₁, hc₂, hγ])
    exact absurd (by rw [← hc₂, ← heq, hc₁]) hne

theorem parse_rk_mem_memo_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    {t : DY.Bytes} {msg : TRSignalMsg} (hparse : parseTrSignalMsg t = some msg)
    (hne : gamma i S g msg.ratchetKey ≠ [])
    (hns : notSpqrHeaded msg.ratchetKey) (hno : notOpaqueHeaded msg.ratchetKey) :
    (msg.ratchetKey, (gamma' i S g msg.ratchetKey).shape, gamma i S g msg.ratchetKey) ∈
      (gamma' i S g t).memo := by
  have ht := parseTrSignalMsg_eq_concat hparse
  obtain ⟨v₀, pc₀, ev₀, hwire, _⟩ := parseTrSignalMsg_eq_some_inv hparse
  rw [ht, hwire]
  refine memo_lhs_subset_memo_concat i S g _ _ ?_
  have he := self_mem_memo_of_notSpqrHeaded i S g msg.ratchetKey hne hns hno
  unfold gamma' at he ⊢
  rw [show DY.TrWire.trWireMsg v₀ msg.ratchetKey msg.counter pc₀ msg.ciphertext msg.pqRatchet ev₀ =
      ({ version := v₀, senderRatchetKey := msg.ratchetKey, counter := msg.counter,
         previousCounter := pc₀, ciphertext := msg.ciphertext, pqRatchet := msg.pqRatchet,
         encodingVariation := ev₀ } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll i S g)]
  simp [concretizeTrWire, node, he]

private theorem gamma_dhPk_raw_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk : DY.Bytes) :
    gamma i S g (DY.DiffieHellman.dhPk sk) =
      (i DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp (gamma i S g sk)]).getD [] := by
  unfold gamma gamma'
  rw [show DY.DiffieHellman.dhPk sk = ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g)]
  rfl

private theorem gamma_dh_raw_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pk sk : DY.Bytes) :
    gamma i S g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) =
      (i x25519AgreementSymbol [clamp (gamma i S g sk), gamma i S g pk]).getD [] := by
  unfold gamma gamma'; rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; rfl

private theorem gamma_dh_eq_tr (i : ExternInterpretation) (hEq : ExternCryptoLawsHold i)
    (S : OpaqueSymbolSemantics) (g : Ghost) (pk sk : DY.Bytes) :
    gamma i S g (DY.DiffieHellman.dh pk sk) =
      (i x25519AgreementSymbol [clamp (gamma i S g sk), gamma i S g pk]).getD [] := by
  have hv := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
  simp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 heq; rw [heq] at hv; simp only at hv; subst hv
    split
    · rw [gamma_dh_raw_tr]
    · rw [gamma_dh_raw_tr]
      show (i x25519AgreementSymbol [clamp (gamma i S g sk2),
          gamma i S g (DY.DiffieHellman.dhPk sk)]).getD [] =
        (i x25519AgreementSymbol [clamp (gamma i S g sk),
          gamma i S g (DY.DiffieHellman.dhPk sk2)]).getD []
      rw [gamma_dhPk_raw_tr, gamma_dhPk_raw_tr,
        hEq.x25519_agreement_commutes (clamp (gamma i S g sk2)) (clamp (gamma i S g sk))]
  · rw [gamma_dh_raw_tr]

private def NonDhPkPlain (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u : DY.Bytes) : Prop :=
  u.view? DY.X25519.Variant.SubF = none ∧
  u.view? DY.Literal.Literal.SubF = none ∧
  u.view? DY.DiffieHellman.DhPk.SubF = none ∧
  ((gamma' i S g u).shape).view? DY.DiffieHellman.DhPk.SubF = none

private theorem nonDhPkPlain_of_view {SubF : Type → Type} [SubBytesFunctor SubF]
    [BytesFunctor.Has SubF] {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {u : DY.Bytes} {x : SubF DY.Bytes} (hv : u.view? SubF = some x)
    (h1 : (BytesView.pack x : DY.Bytes).view? DY.X25519.Variant.SubF = none)
    (h2 : (BytesView.pack x : DY.Bytes).view? DY.Literal.Literal.SubF = none)
    (h3 : (BytesView.pack x : DY.Bytes).view? DY.DiffieHellman.DhPk.SubF = none)
    (h4 : ((gamma' i S g (BytesView.pack x)).shape).view? DY.DiffieHellman.DhPk.SubF = none) :
    NonDhPkPlain i S g u := by
  have hp := DY.Bytes.pack_view? SubF u; rw [hv] at hp; dsimp only at hp; rw [← hp]
  exact ⟨h1, h2, h3, h4⟩

private theorem nonDhPkPlain_of_leaf {SubF : Type → Type} [SubBytesFunctor SubF]
    [BytesFunctor.Has SubF] {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    (gF : DY.Bytes.PartialFunction SubF ConcretizedTerm)
    [DY.Bytes.SubFunction gF (concretizeAll i S g)]
    {u : DY.Bytes} {x : SubF DY.Bytes} (hv : u.view? SubF = some x)
    (h1 : (BytesView.pack x : DY.Bytes).view? DY.X25519.Variant.SubF = none)
    (h2 : (BytesView.pack x : DY.Bytes).view? DY.Literal.Literal.SubF = none)
    (h3 : (BytesView.pack x : DY.Bytes).view? DY.DiffieHellman.DhPk.SubF = none)
    (hleaf : ∀ rec : ∀ y : DY.Bytes, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x → ConcretizedTerm,
      (gF x rec).shape = litOf (gF x rec).bytes) :
    NonDhPkPlain i S g u :=
  nonDhPkPlain_of_view hv h1 h2 h3 (by
    unfold gamma'; rw [DY.Bytes.rec_eq gF (concretizeAll i S g) x, hleaf]
    exact DY.BytesView.view?_pack_eq_none _ ({ lit := _ } : DY.Literal.Literal.SubF _))

private theorem nonDhPkPlain_randTerm (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (j n : Nat) : NonDhPkPlain i S g (randTerm j n) := by
  refine ⟨DY.BytesView.view?_pack_eq_none _ ({ timestamp := j, size := n } : DY.Random.SubF _),
    DY.BytesView.view?_pack_eq_none _ ({ timestamp := j, size := n } : DY.Random.SubF _),
    DY.BytesView.view?_pack_eq_none _ ({ timestamp := j, size := n } : DY.Random.SubF _), ?_⟩
  unfold gamma' randTerm; rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g)]
  dsimp only [concretizeRandom]; split
  · exact DY.BytesView.view?_pack_eq_none _ ({ lit := _ } : DY.Literal.Literal.SubF _)
  · exact DY.BytesView.view?_pack_eq_none _ ({ timestamp := j, size := n } : DY.Random.SubF _)

local macro "ndp_leaf" gF:term "," hv:ident "," x:ident : tactic =>
  `(tactic| exact nonDhPkPlain_of_leaf $gF $hv
    (DY.BytesView.view?_pack_eq_none _ $x) (DY.BytesView.view?_pack_eq_none _ $x)
    (DY.BytesView.view?_pack_eq_none _ $x) fun _ => rfl)

private theorem nonDhPkPlain_of_not_notSpqrHeaded (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {u : DY.Bytes} (h : ¬ notSpqrHeaded u) :
    NonDhPkPlain i S g u := by
  unfold notSpqrHeaded at h
  rcases hv1 : u.view? DY.Spqr.InitState.SubF with _ | x; swap; · ndp_leaf (concretizeSpqrInit S), hv1, x
  rcases hv2 : u.view? DY.Spqr.SendState.SubF with _ | x; swap; · ndp_leaf (concretizeSpqrSendState S), hv2, x
  rcases hv3 : u.view? DY.Spqr.SendKey.SubF with _ | x; swap; · ndp_leaf (concretizeSpqrSendKey S), hv3, x
  rcases hv4 : u.view? DY.Spqr.SendMsg.SubF with _ | x; swap; · ndp_leaf (concretizeSpqrSendMsg S), hv4, x
  rcases hv5 : u.view? DY.Spqr.RecvState.SubF with _ | x; swap; · ndp_leaf (concretizeSpqrRecvState S), hv5, x
  rcases hv6 : u.view? DY.Spqr.RecvKey.SubF with _ | x; swap; · ndp_leaf (concretizeSpqrRecvKey S), hv6, x
  rcases hv7 : u.view? DY.Spqr.ChainKey.SubF with _ | x; swap; · ndp_leaf (concretizeSpqrChainKey S), hv7, x
  exact (h ⟨by simp [hv1], by simp [hv2], by simp [hv3], by simp [hv4],
    by simp [hv5], by simp [hv6], by simp [hv7]⟩).elim

private theorem nonDhPkPlain_of_not_notOpaqueHeaded (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {u : DY.Bytes} (h : ¬ notOpaqueHeaded u) :
    NonDhPkPlain i S g u := by
  unfold notOpaqueHeaded at h
  rcases hv1 : u.view? DY.PQKem.Pk.SubF with _ | x; swap; · ndp_leaf (concretizeKemPk S), hv1, x
  rcases hv4 : u.view? DY.Signature.Vk.SubF with _ | x; swap; · ndp_leaf (concretizeVk S), hv4, x
  rcases hv5 : u.view? DY.Signature.Sign.SubF with _ | x; swap; · ndp_leaf (concretizeSign S), hv5, x
  rcases hv2 : u.view? DY.PQKem.Encap.SubF with _ | x
  · rcases hv3 : u.view? DY.PQKem.SharedSecret.SubF with _ | x
    · exact (h ⟨by simp [hv1], by simp [hv2], by simp [hv3], by simp [hv4], by simp [hv5]⟩).elim
    · exact nonDhPkPlain_of_view hv3 (DY.BytesView.view?_pack_eq_none _ x)
        (DY.BytesView.view?_pack_eq_none _ x) (DY.BytesView.view?_pack_eq_none _ x) (by
          unfold gamma'; rw [DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)]
          dsimp only [concretizeKemSS]; split
          · exact DY.BytesView.view?_pack_eq_none _ ({ pk := _, entropy := _ } :
              DY.PQKem.SharedSecret.SubF _)
          · exact DY.BytesView.view?_pack_eq_none _ ({ lit := _ } : DY.Literal.Literal.SubF _))
  · exact nonDhPkPlain_of_view hv2 (DY.BytesView.view?_pack_eq_none _ x)
      (DY.BytesView.view?_pack_eq_none _ x) (DY.BytesView.view?_pack_eq_none _ x) (by
        unfold gamma'; rw [DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)]
        dsimp only [concretizeKemEncap]; split
        · exact DY.BytesView.view?_pack_eq_none _ ({ pk := _, entropy := _ } :
            DY.PQKem.Encap.SubF _)
        · exact DY.BytesView.view?_pack_eq_none _ ({ lit := _ } : DY.Literal.Literal.SubF _))

private theorem dh_pack_exists (pk sk : DY.Bytes) : ∃ p s, DY.DiffieHellman.dh pk sk =
    ({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]
  rcases pk.view? DY.DiffieHellman.DhPk.SubF with _ | p
  · exact ⟨pk, sk, rfl⟩
  · dsimp only; split <;> exact ⟨_, _, rfl⟩

private theorem shape_dh_pack_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pk sk : DY.Bytes) :
    (gamma' i S g (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape =
      ({ pk := (gamma' i S g pk).shape, sk := (gamma' i S g sk).shape } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
  unfold gamma'; rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; rfl

private theorem shape_dh_ne_of_nonDhPkPlain (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {u a sk : DY.Bytes} (hu : NonDhPkPlain i S g u) :
    (gamma' i S g (DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key u) sk)).shape ≠
      (gamma' i S g (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) sk)).shape := by
  have hnorm : DY.X25519.normalizeX25519Key u = u := by
    unfold DY.X25519.normalizeX25519Key; rw [hu.1]
  have hdh1 : DY.DiffieHellman.dh u sk =
      ({ pk := u, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh]; rw [hu.2.2.1]
  have ⟨s, sk', hdh2⟩ : ∃ s sk', DY.DiffieHellman.dh (dhPk a) sk =
      ({ pk := dhPk s, sk := sk' } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.dhPk,
      DY.DiffieHellman.CanDH.dhPk]
    rw [DY.BytesView.view_pack (SubF := DY.DiffieHellman.DhPk.SubF)]
    dsimp only; split <;> exact ⟨_, _, rfl⟩
  rw [hnorm, hdh1, shape_dh_pack_tr, hdh2, shape_dh_pack_tr, shape_dhPk_tr]
  intro heq
  have hpk := congrArg DY.DiffieHellman.Dh.SubF.pk (DY.BytesView.pack_inj.mp heq)
  have hv2 := congrArg (fun b : DY.Bytes => b.view? DY.DiffieHellman.DhPk.SubF) hpk
  rw [hu.2.2.2, show dhPk (gamma' i S g s).shape =
      ({ sk := (gamma' i S g s).shape } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
    DY.BytesView.view_pack] at hv2
  cases hv2

private theorem mem_memo_dh_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pk sk : DY.Bytes) :
    let d := DY.DiffieHellman.dh pk sk
    (d, (gamma' i S g d).shape, gamma i S g d) ∈ (gamma' i S g d).memo := by
  intro d; dsimp only [d]; obtain ⟨p, s, heq⟩ := dh_pack_exists pk sk; rw [heq]
  change (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack,
    ((({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).rec (concretizeAll i S g)).shape,
    ((({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).rec (concretizeAll i S g)).bytes) ∈
    ((({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack).rec (concretizeAll i S g)).memo
  rw [DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g)]; exact List.Mem.head _

/-- The new terms `RecvCollision` compares at a parsed received term `t`
(`parseTrSignalMsg t = some msg`): `t` and all expanded `whisperTrials` terms. -/
abbrev recvNewTerms (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move) (t : DY.Bytes) (msg : TRSignalMsg) :
    List DY.Bytes :=
  t :: (whisperTrials interpretation r₀ S g (runTraceMoves r₀ ms) msg).flatMap
    (trialTerms (honestSalts r₀ ms) msg)

private theorem false_of_noncolliding_nonDhPkPlain
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (hHist : RecvHistInvTR interpretation S g r₀ ms) (hIW : InstallWitnessTR r₀ (runTraceMoves r₀ ms))
    {st : TRState} {c : RecvChain} {t : DY.Bytes} {msg : TRSignalMsg} {a : DY.Bytes}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) (hc : c ∈ st.recv)
    (hca : c.ratchetKey = DY.DiffieHellman.dhPk a)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hu : NonDhPkPlain interpretation S g msg.ratchetKey)
    (hγ : gamma interpretation S g msg.ratchetKey = gamma interpretation S g c.ratchetKey)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t) : False := by
  obtain ⟨H, hH, rk1, hHrk, c₁, h₁, hc₁⟩ := hIW st hst c hc
  have hne : msg.ratchetKey ≠ c.ratchetKey := fun heq => by
    have hv := hu.2.2.1
    rw [heq, hca, show dhPk a = ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
      DY.BytesView.view_pack] at hv; cases hv
  have hfind := findRecvChain_none_of_hist_tr hHist hH h₁ hc₁ hne hγ
  have hlow : x25519LowOrder msg.ratchetKey = false := by
    dsimp only [x25519LowOrder, DY.X25519.normalizeX25519Key, DY.Literal.bytesToLiteral,
      DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hu.1, hu.2.1]
  have hrc : recvChainFor H.toDRState msg.ratchetKey =
      some ({ ratchetKey := msg.ratchetKey, chainKey := (createChain H.rk msg.ratchetKey H.dhs).2,
              index := 0, rIdx := H.rIdx + 2 }, true) := by
    unfold recvChainFor
    have hfind' : findRecvChain H.toDRState.recv msg.ratchetKey = none := hfind
    simp only [hfind', hlow, Bool.false_eq_true, ↓reduceIte]
  let ckr := (createChain H.rk msg.ratchetKey H.dhs).2
  have hckr_entry : ckr ∈ recvNewTerms interpretation r₀ S g ms t msg :=
    List.mem_cons_of_mem _ (Symbolic.Swarm.Stage1Trials.chainKey_mem_whisperTrialTerms_of_recvChainFor
      hver hH hrc)
  let d1 := DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key msg.ratchetKey) H.dhs
  let d2 := DY.DiffieHellman.dh (DY.X25519.normalizeX25519Key c.ratchetKey) H.dhs
  have hL : ∀ s k {e}, e ∈ (gamma' interpretation S g s).memo →
      e ∈ (gamma' interpretation S g (KdfExtract.kdfExtract s k)).memo := fun s k _ he => by
    change _ ∈ (gamma' interpretation S g
      ({ salt := s, ikm := k } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).memo
    rw [gamma'_pack_kdf]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.mem_cons_self, he⟩)
  have hR : ∀ s k {e}, e ∈ (gamma' interpretation S g k).memo →
      e ∈ (gamma' interpretation S g (KdfExtract.kdfExtract s k)).memo := fun s k _ he => by
    change _ ∈ (gamma' interpretation S g
      ({ salt := s, ikm := k } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).memo
    rw [gamma'_pack_kdf]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, he⟩)
  have hx1_memo : (d1, (gamma' interpretation S g d1).shape, gamma interpretation S g d1) ∈
      (gamma' interpretation S g ckr).memo :=
    hL _ _ (hR _ _ (mem_memo_dh_tr interpretation S g _ H.dhs))
  have hx2_memo : (d2, (gamma' interpretation S g d2).shape, gamma interpretation S g d2) ∈
      (gamma' interpretation S g ckr).memo := by
    refine hL _ _ (hL _ _ ?_); rw [hHrk]
    exact hL _ _ (hR _ _ (mem_memo_dh_tr interpretation S g _ H.dhs))
  have hnorm_a : DY.X25519.normalizeX25519Key (dhPk a) = dhPk a := by
    unfold DY.X25519.normalizeX25519Key
    rw [show (dhPk a).view? DY.X25519.Variant.SubF = none from
      DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
        ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes)]
  have hnorm_u : DY.X25519.normalizeX25519Key msg.ratchetKey = msg.ratchetKey := by
    unfold DY.X25519.normalizeX25519Key; rw [hu.1]
  have hsh_ne : (gamma' interpretation S g d1).shape ≠ (gamma' interpretation S g d2).shape := by
    dsimp only [d1, d2]; rw [hca, hnorm_a]
    exact shape_dh_ne_of_nonDhPkPlain interpretation S g hu
  have hγeq : gamma interpretation S g d1 = gamma interpretation S g d2 := by
    dsimp only [d1, d2]
    rw [hnorm_u, hca, hnorm_a, gamma_dh_eq_tr interpretation hEq S g,
      gamma_dh_eq_tr interpretation hEq S g, hγ, hca]
  have hnot_pt : ∀ pk sk, DY.DiffieHellman.dh pk sk ∉ plaintextTerms (runVis r₀ ms) ++ [] := by
    intro pk sk hpt; obtain ⟨p, s, heq⟩ := dh_pack_exists pk sk; rw [heq] at hpt
    exact not_mem_ptAtoms_of_view_random_isNone r₀ ms [] (by simp) _
      (by rw [DY.BytesView.view?_pack_eq_none _ ({ pk := p, sk := s } :
            DY.DiffieHellman.Dh.SubF _)]; rfl) (by simpa using hpt)
  have hinj : assumedInjective d1 = true := by
    obtain ⟨p, s, heq⟩ := dh_pack_exists (DY.X25519.normalizeX25519Key msg.ratchetKey) H.dhs
    dsimp only [d1]; rw [heq]; unfold assumedInjective
    rw [DY.BytesView.view_pack (SubF := DY.DiffieHellman.Dh.SubF)]; simp
  apply hNotCol; unfold RecvCollision; simp only [hparse]; left
  exact ⟨_, List.mem_flatMap.mpr ⟨ckr, hckr_entry, hx1_memo⟩, _,
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨ckr, hckr_entry, hx2_memo⟩),
    hsh_ne, Or.inl hinj, fun h => (hnot_pt _ _ h).elim, fun h => (hnot_pt _ _ h).elim, hγeq⟩

/-- When `c ∈ st.recv` of an available state `st` has `CaseA' c.ratchetKey` and is non-`Variant`,
any non-colliding representation `t` with `parseTrSignalMsg t = some msg`,
`msg.version = messageVersion`, and `gamma msg.ratchetKey = gamma c.ratchetKey` satisfies
`msg.ratchetKey = c.ratchetKey`. -/
theorem rk_eq_of_noncolliding_caseA'
    (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (hHist : RecvHistInvTR interpretation S g r₀ ms) (hIW : InstallWitnessTR r₀ (runTraceMoves r₀ ms))
    {st : TRState} {c : RecvChain} {t : DY.Bytes} {msg : TRSignalMsg}
    (hst : st ∈ availableStates r₀ (runTraceMoves r₀ ms)) (hc : c ∈ st.recv)
    (hCaseA' : CaseA' c.ratchetKey) (hPlain : c.ratchetKey.view? DY.X25519.Variant.SubF = none)
    (hparse : parseTrSignalMsg t = some msg) (hver : msg.version = messageVersion)
    (hγ : gamma interpretation S g msg.ratchetKey = gamma interpretation S g c.ratchetKey)
    (hNotCol : ¬RecvCollision interpretation r₀ S g ms t) :
    msg.ratchetKey = c.ratchetKey := by
  have hxk : DY.X25519.normalizeX25519Key c.ratchetKey = c.ratchetKey := by
    unfold DY.X25519.normalizeX25519Key; rw [hPlain]
  have hrigid : ShapeRigid c.ratchetKey := hxk ▸ hCaseA'.1
  obtain ⟨a, ha⟩ := hCaseA'.2
  have hca : c.ratchetKey = DY.DiffieHellman.dhPk a := hxk.symm.trans ha
  have hfail := fun hu => false_of_noncolliding_nonDhPkPlain interpretation hEq r₀ S g ms
    hHist hIW hst hc hca hparse hver hu hγ hNotCol
  refine eq_of_shape_eq_shapeRigid interpretation S g hrigid ?_
  by_contra hsh_ne
  by_cases hns : notSpqrHeaded msg.ratchetKey
  · by_cases hpt : msg.ratchetKey ∈ plaintextTerms (runVis r₀ ms) ++ []
    · obtain ⟨j, hjn⟩ := ptAtoms_runVis_mem_inv_tr32 r₀ ms [] (by simp)
        (p := msg.ratchetKey) (by simpa using hpt)
      exact hfail (hjn ▸ nonDhPkPlain_randTerm interpretation S g j 32)
    by_cases hno : notOpaqueHeaded msg.ratchetKey
    swap
    · exact hfail (nonDhPkPlain_of_not_notOpaqueHeaded interpretation S g hno)
    · apply hNotCol; unfold RecvCollision; simp only [hparse]; left
      have hne_nil : gamma interpretation S g msg.ratchetKey ≠ [] := fun hnil => by
        have hlen : (gamma interpretation S g (dhPk a)).length = 32 := by
          rw [gamma_dhPk_raw_tr]; exact hEq.x25519_public_key_length _
        rw [hγ, hca] at hnil; rw [hnil] at hlen; cases hlen
      have hx₂ := rk_mem_prefixTerms_memo_tr (vis := runVis r₀ ms) interpretation S g hst hc hCaseA'
      have hc_not_pt : c.ratchetKey ∉ plaintextTerms (runVis r₀ ms) ++ [] := fun h =>
        not_mem_ptAtoms_of_view_random_isNone r₀ ms [] (by simp) c.ratchetKey
          (by rw [hca]; change ((({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).view?
                DY.Random.Random).isNone = true
              rw [DY.BytesView.view?_pack_eq_none DY.Random.Random]; rfl) (by simpa using h)
      exact ⟨_, List.mem_flatMap.mpr ⟨t, List.mem_cons_self ..,
          parse_rk_mem_memo_tr interpretation S g hparse hne_nil hns hno⟩,
        _, List.mem_append_left _ hx₂, hsh_ne,
        Or.inr (hca ▸ assumedInjective_dhPk_tr a), fun h1 => (hpt h1).elim,
        fun h2 => (hc_not_pt h2).elim, hγ⟩
  · exact hfail (nonDhPkPlain_of_not_notSpqrHeaded interpretation S g hns)

end Symbolic.Swarm.CREF.TR.G1

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.TripleRatchet (RecvChain recvChainFor consumeMessageKey computeMac messageVersion)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcDecryptSymbol)
open DY.Libsignal.TripleRatchet
open CryptoGames.LibsignalSession (SignalMessage)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF.TR.RecvRep

local notation "SpqrSem" => OpaqueSymbolSemantics

namespace RecvDecStep.SkippedVarKnownCk

abbrev SkippedVarConcl (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : SpqrSem)
    (g' : Ghost) (ms₁ : List Move) (body ptext : HwBytes) (m : SignalMessage) (st₀_src : TRState)
    (pk seed k_own : DY.Bytes) : Prop :=
  ∃ (t₁ : DY.Bytes) (msg₁ : TRSignalMsg), t₁ ∈ recvRepresentations interpretation r₀ S g' ms₁ body ∧
    parseTrSignalMsg t₁ = some msg₁ ∧ msg₁.version = messageVersion ∧
    msg₁.ratchetKey = pk ∧ msg₁.counter = UInt32.ofBitVec m.counter ∧
    body.drop (body.length - 8) =
      gamma interpretation S g'
        (computeMac (trMsgKeys k_own seed).macKey st₀_src.peerIk st₀_src.myIk msg₁.wire) ∧
    (seed.AttackerKnows (runTraceMoves r₀ ms₁) ∨
      G1.AuthenticDecryptRepB3_g1 interpretation r₀ S g' ms₁ body ptext msg₁ st₀_src seed k_own)

theorem svk_rk_switch_of_seedKnown
    (interpretation : ExternInterpretation) (_hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (S : SpqrSem) (g : Ghost) (ms : List Move) (b : HwBytes)
    (parsed : SignalMessage) (hTryFrom : SignalMessage.tryFrom protoSignalCodec b = .ok parsed)
    {st : TRState} {t₀ : DY.Bytes} {msg₀ : TRSignalMsg} {pk k_own seed : DY.Bytes}
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (hrkK : pk.AttackerKnows (runTraceMoves r₀ ms))
    (hSeedK : seed.AttackerKnows (runTraceMoves r₀ ms))
    (hMacBytes : b.drop (b.length - 8) =
      gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st.peerIk st.myIk msg₀.wire))
    (hPeerK : st.peerIk.AttackerKnows (runTraceMoves r₀ ms))
    (hMyK : st.myIk.AttackerKnows (runTraceMoves r₀ ms))
    (hγ_rk : gamma interpretation S g pk = parsed.senderRatchetKey.bytes.toList) :
    ∃ (t' : DY.Bytes) (msg' : TRSignalMsg), t' ∈ recvRepresentations interpretation r₀ S g ms b ∧
      parseTrSignalMsg t' = some msg' ∧ msg'.version = msg₀.version ∧
      msg'.ratchetKey = pk ∧ msg'.counter = msg₀.counter ∧
      b.drop (b.length - 8) =
        gamma interpretation S g (computeMac (trMsgKeys k_own seed).macKey st.peerIk st.myIk msg'.wire) := by
  let tr := runTraceMoves r₀ ms
  let pqSalt := litOf (gamma interpretation S g k_own)
  have hprk_kn : (DY.Libsignal.TripleRatchet.hmac pqSalt seed).AttackerKnows tr :=
    KdfExtract.attacker_knows_kdfExtract _ _ _ (Literal.attacker_knows_literalToBytes _ _) hSeedK
  have hinfo_kn : (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys").AttackerKnows tr :=
    Literal.attacker_knows_literalToBytes _ _
  have hck_kn : (trMsgKeys pqSalt seed).cipherKey.AttackerKnows tr :=
    KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn
      (Concat.attacker_knows_concat _ _ _ hinfo_kn (Literal.attacker_knows_literalToBytes _ _))
  have hmk_kn : (trMsgKeys pqSalt seed).macKey.AttackerKnows tr :=
    KdfExtract.attacker_knows_kdfExtract _ _ _ hprk_kn (Concat.attacker_knows_concat _ _ _ hck_kn
      (Concat.attacker_knows_concat _ _ _ hinfo_kn (Literal.attacker_knows_literalToBytes _ _)))
  have hwire₀_kn : msg₀.wire.AttackerKnows tr := by
    have hsp := Concat.attacker_knows_split t₀ (t₀.length - Trunc.trunc8Length) tr ht₀.1
    unfold parseTrSignalMsg at hparse₀
    rcases hsplit : Concat.split t₀ (t₀.length - Trunc.trunc8Length) with _ | ⟨w₀, m₀⟩
    · rw [hsplit] at hparse₀; cases hparse₀
    · rw [hsplit] at hsp hparse₀; dsimp only [Bind.bind, Option.bind] at hparse₀
      rcases hwf : DY.TrWire.trWireMsgFields? w₀ with _ | x₀
      · rw [hwf] at hparse₀; cases hparse₀
      · rw [hwf] at hparse₀; injection hparse₀ with hmsg; subst hmsg; exact hsp.1
  obtain ⟨v₀, pc₀, ev₀, hwire₀_eq, _⟩ := G1.parseTrSignalMsg_eq_some_inv hparse₀
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args v₀ msg₀.ratchetKey msg₀.counter pc₀
    msg₀.ciphertext msg₀.pqRatchet ev₀ tr (hwire₀_eq ▸ hwire₀_kn)
  obtain ⟨hwire₀_take, _, _, htry₀⟩ := ht₀.2.2.2 msg₀ hparse₀
  obtain ⟨hct₀_gam, _, hpq₀_gam, hctr₀_nat, hver₀_nat⟩ := htry₀ parsed hTryFrom
  obtain ⟨v, _, hwire'_kn, hwire'_take, _, _, hforged⟩ :=
    Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep.exists_trWire_rep_with_pqTerm
      interpretation r₀ S g ms b parsed hTryFrom pk msg₀.ciphertext msg₀.pqRatchet
      hrkK hargs₀.2.1 hargs₀.2.2 hγ_rk hct₀_gam
  let wire' := DY.TrWire.trWireMsg (UInt8.ofNat parsed.messageVersion.toNat) pk
    (UInt32.ofNat parsed.counter.toNat) (UInt32.ofNat parsed.previousCounter.toNat)
    msg₀.ciphertext msg₀.pqRatchet v
  let mac' := computeMac (trMsgKeys pqSalt seed).macKey st.peerIk st.myIk wire'
  have hmac'_kn : mac'.AttackerKnows tr :=
    Trunc.attacker_knows_trunc8 _ tr (KdfExtract.attacker_knows_kdfExtract _ _ tr hmk_kn
      (Concat.attacker_knows_concat _ _ tr hPeerK (Concat.attacker_knows_concat _ _ tr hMyK hwire'_kn)))
  have hmac'_len : mac'.length = Trunc.trunc8Length := by
    have hhm : (DY.Libsignal.TripleRatchet.hmac (trMsgKeys pqSalt seed).macKey
        (Concat.concat st.peerIk (Concat.concat st.myIk wire'))).length = 32 := by
      simp only [DY.Libsignal.TripleRatchet.hmac, KdfExtract.kdfExtract]
      grind [DY.KdfExtract.KdfExtract.SubF.length_eq_1]
    simp [mac', computeMac, Trunc.length_trunc8, hhm, Trunc.trunc8Length]
  have hw_eq : gamma interpretation S g wire' = gamma interpretation S g msg₀.wire :=
    hwire'_take.trans hwire₀_take.symm
  have hmk_eq := (G1.gamma_trMsgKeys_eq_of_gamma_eq interpretation S g
    (RecvRep.gamma_litOf interpretation S g (gamma interpretation S g k_own))
    (rfl : gamma interpretation S g seed = gamma interpretation S g seed)).2.1
  have hmac'_gam : gamma interpretation S g mac' = b.drop (b.length - 8) := by
    rw [hMacBytes]; dsimp only [mac']; rw [gamma_computeMac, gamma_computeMac, hmk_eq, hw_eq]
  have hmac'_nsh : spqrHeaded mac' = false := by
    change spqrHeaded (({ input := _ } : DY.Trunc.Trunc8.SubF DY.Bytes).pack) = false
    unfold spqrHeaded
    rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF,
        DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF,
        DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF,
        DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF,
        DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF,
        DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF,
        DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF]
    rfl
  obtain ⟨_, _, hparse', hver', hrk', hctr', _, _, hmem_fn⟩ :=
    hforged mac' hmac'_kn hmac'_len hmac'_gam hmac'_nsh
  refine ⟨Concat.concat wire' mac', _, hmem_fn hpq₀_gam, hparse',
    UInt8.toNat_inj.mp (hver'.trans hver₀_nat.symm), hrk',
    UInt32.toNat_inj.mp (hctr'.trans hctr₀_nat.symm), ?_⟩
  rw [hMacBytes, gamma_computeMac, gamma_computeMac, hw_eq]

end RecvDecStep.SkippedVarKnownCk

namespace RecvDecStep.SkippedVarFresh

open Symbolic.Swarm.CREF.TR.G1
open Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarKnownCk (SkippedVarConcl)

private theorem not_mem_ptAtoms_of_view_random_none (r₀ : ProtocolSetup) (ms : List Move)
    {u : DY.Bytes} (h : u.view? DY.Random.Random = none) :
    u ∉ plaintextTerms (runVis r₀ ms) ++ [] := fun hp => by
  rw [List.append_nil] at hp
  exact not_mem_ptAtoms_of_view_random_isNone r₀ ms [] (fun _ hv => nomatch hv) u
    (Option.isNone_iff_eq_none.mpr h) (by rwa [List.append_nil])

unseal DY.Bytes in
private theorem dhPk_headers_and_pt (r₀ : ProtocolSetup) (ms : List Move) (a : DY.Bytes) :
    notSpqrHeaded (DY.DiffieHellman.dhPk a) ∧ notOpaqueHeaded (DY.DiffieHellman.dhPk a) ∧
    DY.DiffieHellman.dhPk a ∉ plaintextTerms (runVis r₀ ms) ++ [] := by
  change notSpqrHeaded (({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) ∧
    notOpaqueHeaded (({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack) ∧ _
  refine ⟨?_, ?_, not_mem_ptAtoms_of_view_random_none r₀ ms
    (DY.BytesView.view?_pack_eq_none DY.Random.Random ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes))⟩
  · unfold notSpqrHeaded
    exact ⟨by rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Spqr.SendState.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Spqr.SendKey.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Spqr.SendMsg.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Spqr.RecvState.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Spqr.RecvKey.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Spqr.ChainKey.SubF]; rfl⟩
  · unfold notOpaqueHeaded
    exact ⟨by rw [DY.BytesView.view?_pack_eq_none DY.PQKem.Pk.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Signature.Vk.SubF]; rfl,
      by rw [DY.BytesView.view?_pack_eq_none DY.Signature.Sign.SubF]; rfl⟩

unseal DY.Bytes in
private theorem variant_not_mem_pt (r₀ : ProtocolSetup) (ms : List Move)
    (x : DY.X25519.Variant.SubF DY.Bytes) :
    x.pack ∉ plaintextTerms (runVis r₀ ms) ++ [] :=
  not_mem_ptAtoms_of_view_random_none r₀ ms (DY.BytesView.view?_pack_eq_none DY.Random.Random x)

/-- Rules out a non-colliding wire representation whose ratchet key is a plain `dhPk` sharing the
same normalized X25519 base as an installed variant ratchet key `pk`. -/
theorem skippedVar_of_fresh_dhPk (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation)
    (r₀ : ProtocolSetup) (_hwf : ProtocolSetupWF r₀) (S : SpqrSem)
    (g' : Ghost) (ms₁ : List Move) (body ptext : HwBytes) (m : SignalMessage)
    (st₀_src st₁_post : TRState) (c₁ _c₀ _c₀' : RecvChain) (t₀ pk seed k_own : DY.Bytes)
    (msg₀ : TRSignalMsg) (x : DY.X25519.Variant.SubF DY.Bytes) (_hRun : ModelRun r₀ ms₁)
    (_hreach : (runTraceMoves r₀ ms₁).Reachable reachability)
    (htry : SignalMessage.tryFrom protoSignalCodec body = .ok m)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g' ms₁ body)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀)
    (_hver₀ : msg₀.version = messageVersion) (_hctr₀ : msg₀.counter = UInt32.ofBitVec m.counter)
    (hNotCol : ¬RecvCollision interpretation r₀ S g' ms₁ t₀)
    (_hst₀_src : st₀_src ∈ availableStates r₀ (runTraceMoves r₀ ms₁))
    (hst₁_post : st₁_post ∈ availableStates r₀ (runTraceMoves r₀ ms₁))
    (hc₁ : c₁ ∈ st₁_post.recv) (hcpk : c₁.ratchetKey = pk) (hCaseA' : CaseA' pk)
    (hVar : pk.view? DY.X25519.Variant.SubF = some x) (_hJunk : ¬JunkTR pk)
    (hrk_ne : msg₀.ratchetKey ≠ pk)
    (_hrcf : recvChainFor st₀_src.toDRState pk = some (_c₀, true))
    (_hcons : consumeMessageKey _c₀ (UInt32.ofBitVec m.counter) = some (seed, _c₀'))
    (_hk_own : k_own ∈ ownKeys r₀ (runTraceMoves r₀ ms₁) st₀_src msg₀)
    (_hHist : RecvHistInvTR interpretation S g' r₀ ms₁)
    (_hIW : InstallWitnessTR r₀ (runTraceMoves r₀ ms₁))
    (_hrkK : pk.AttackerKnows (runTraceMoves r₀ ms₁))
    (hγ_pk : gamma interpretation S g' pk = m.senderRatchetKey.bytes.toList)
    (_hMacBytes : body.drop (body.length - 8) =
      gamma interpretation S g'
        (computeMac (trMsgKeys k_own seed).macKey st₀_src.peerIk st₀_src.myIk msg₀.wire))
    (_hPeerK : st₀_src.peerIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (_hMyK : st₀_src.myIk.AttackerKnows (runTraceMoves r₀ ms₁))
    (_hDecOk : interpretation aesCbcDecryptSymbol
      [m.ciphertext, gamma interpretation S g' (trMsgKeys k_own seed).cipherKey,
       (gamma interpretation S g' (trMsgKeys k_own seed).iv).take 16] = some ptext)
    (hbase : DY.X25519.normalizeX25519Key msg₀.ratchetKey = DY.X25519.normalizeX25519Key pk)
    (hPlain₀ : msg₀.ratchetKey.view? DY.X25519.Variant.SubF = none) :
    SkippedVarConcl interpretation r₀ S g' ms₁ body ptext m st₀_src pk seed k_own := by
  exfalso
  have hxk₀ : DY.X25519.normalizeX25519Key msg₀.ratchetKey = msg₀.ratchetKey := by
    unfold DY.X25519.normalizeX25519Key; rw [hPlain₀]
  obtain ⟨a, ha⟩ := hCaseA'.2
  have hmsg_dhPk : msg₀.ratchetKey = DY.DiffieHellman.dhPk a := hxk₀.symm.trans (hbase.trans ha)
  have hsid_msg₀ : TermShapeId msg₀.ratchetKey := hxk₀ ▸ hbase.symm ▸ hCaseA'.1.1
  obtain ⟨hns_dh, hno_dh, hpt_dh⟩ := dhPk_headers_and_pt r₀ ms₁ a
  have hns_msg₀ : notSpqrHeaded msg₀.ratchetKey := hmsg_dhPk ▸ hns_dh
  have hno_msg₀ : notOpaqueHeaded msg₀.ratchetKey := hmsg_dhPk ▸ hno_dh
  have hne_nil : gamma interpretation S g' msg₀.ratchetKey ≠ [] := by
    intro hnil
    have hlen : (gamma interpretation S g' (DY.DiffieHellman.dhPk a)).length = 32 := by
      rw [gamma_dhPk]; exact hEq.x25519_public_key_length _
    rw [hmsg_dhPk] at hnil; rw [hnil] at hlen; cases hlen
  have hx₁ : (msg₀.ratchetKey, (gamma' interpretation S g' msg₀.ratchetKey).shape,
      gamma interpretation S g' msg₀.ratchetKey) ∈
      ([t₀] : List DY.Bytes).flatMap (fun u => (gamma' interpretation S g' u).memo) :=
    List.mem_flatMap.mpr ⟨t₀, List.mem_cons_self ..,
      parse_rk_mem_memo_tr interpretation S g' hparse₀ hne_nil hns_msg₀ hno_msg₀⟩
  have hx₂ : (c₁.ratchetKey, c₁.ratchetKey, gamma interpretation S g' c₁.ratchetKey) ∈
      (prefixTerms r₀ (runTraceMoves r₀ ms₁) (runVis r₀ ms₁)).flatMap
        (fun u => (gamma' interpretation S g' u).memo) :=
    rk_mem_prefixTerms_memo_tr interpretation S g' hst₁_post hc₁ (hcpk ▸ hCaseA')
  have hmsg_not_pt : msg₀.ratchetKey ∉ plaintextTerms (runVis r₀ ms₁) ++ [] := hmsg_dhPk ▸ hpt_dh
  have hc₁_not_pt : c₁.ratchetKey ∉ plaintextTerms (runVis r₀ ms₁) ++ [] := by
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk
    rw [hVar] at hp; rw [hcpk, ← hp]; exact variant_not_mem_pt r₀ ms₁ x
  have hγ_msg₀ : gamma interpretation S g' msg₀.ratchetKey = m.senderRatchetKey.bytes.toList :=
    ((ht₀.2.2.2 msg₀ hparse₀).2.2.2 m htry).2.1
  apply hNotCol
  refine Symbolic.Swarm.CREF.Stage1Wire.recvCollision_of_memoCollisionOn_sub (ns := [t₀]) hparse₀
    (fun u hu => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu; exact List.mem_cons_self ..)
    ⟨_, hx₁, _, List.mem_append_left _ hx₂,
      by rw [hsid_msg₀ interpretation S g', hcpk]; exact hrk_ne,
      Or.inl (hmsg_dhPk ▸ assumedInjective_dhPk_tr a),
      fun h1 => False.elim (hmsg_not_pt h1), fun h2 => False.elim (hc₁_not_pt h2),
      by rw [hγ_msg₀, hcpk, hγ_pk]⟩

end RecvDecStep.SkippedVarFresh

end Symbolic.Swarm.CREF.TR

namespace Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPureRcv

open Symbolic.Swarm.COMPOSED.CompRatchet (litByte_ne_concat)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (kdfExtract_inj)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.DiffieHellman
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain findRecvChain recvChainFor consumeMessageKey
  computeMac messageVersion chainKeyAt kdfCk litByte TRState TREvent TRSignalMsg
  parseTrSignalMsg trMsgKeys)
open Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.RecvDec hiding StEntry TREntry
open Symbolic.Swarm.CREF.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR.RecvDecStep.SkippedVarKnownCk (SkippedVarConcl)
open Symbolic.Swarm.CREF.TR.G1

theorem good_of_skippedKeyStored {T : ExecTrace} (hT : ReachableTrace T)
    {ses : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx srcIdx) skIdx) :
    TR.G1.Spine.Good T seed := by
  obtain ⟨pk', R, j, rfl, hR⟩ := TR.G1.Spine.recvLinkSkipped_of_reachable hT hlog
  exact .inl ⟨pk', R, j, true, hR, rfl⟩

theorem exists_kdfCk_of_skippedKeyStored {T : ExecTrace} (hT : ReachableTrace T)
    {ses : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx srcIdx) skIdx) :
    ∃ ck, seed = (DY.Libsignal.TripleRatchet.kdfCk ck).2 := by
  obtain ⟨_, R, j, rfl, _⟩ := TR.G1.Spine.recvLinkSkipped_of_reachable hT hlog
  exact ⟨DY.Libsignal.TripleRatchet.chainKeyAt R j, rfl⟩

theorem pk_attackerKnows_of_skippedKeyStored {T : ExecTrace} (hT : ReachableTrace T)
    {ses : SessionInfo} {pk seed : DY.Bytes} {n : UInt32} {rIdx srcIdx skIdx : Nat}
    (hlog : T.EventLoggedAt (TREvent.SkippedKeyStored ses pk n seed rIdx srcIdx) skIdx) :
    pk.AttackerKnows T :=
  (provEvTR_reachable hT ses pk n seed rIdx srcIdx skIdx hlog).1

/-- `SeedSepAK` for `Good T` holds on any reachable trace `T` satisfying `AliceKemLen32`. -/
theorem seedSepAK_good_of_reachable (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {T : ExecTrace} (hT : ReachableTrace T)
    (hKem32 : TR.G1.Spine.AliceKemLen32 interpretation S g T) (t₁ t₂ : DY.Bytes) :
    TR.G1.Spine.SeedSepAK interpretation S g T (TR.G1.Spine.Good T) t₁ t₂ := by
  have hRkTwin : TR.G1.Spine.RkTwinStmt interpretation S g T :=
    TR.G1.Spine.rkTwin interpretation S g hT
      (TR.G1.Spine.aliceBobTwin_of_reachable interpretation S g hT hKem32)
  exact TR.G1.Spine.seedSepAK_good interpretation S g hT (TR.G1.Spine.recvLinkStored_of_reachable hT)
    hRkTwin (TR.G1.Spine.rkTwinStored interpretation S g hT)
    (TR.G1.Spine.rootTwin interpretation S g hT hKem32 hRkTwin) t₁ t₂

theorem spineRkK_chainKeyAt {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {c : Bool} :
    ∀ (n : Nat) {ck : DY.Bytes},
      TR.G1.Spine.SpineRkK K B c ck → TR.G1.Spine.SpineRkK K B c (chainKeyAt ck n)
  | 0, _, h => h
  | n + 1, _, h => spineRkK_chainKeyAt n (.ckStep1 h)

theorem spineRkK_of_kdfCk_fst {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop}
    {c : Bool} {ck : DY.Bytes} (h : TR.G1.Spine.SpineRkK K B c (kdfCk ck).1) :
    TR.G1.Spine.SpineRkK K B c ck := by
  generalize hv : (kdfCk ck).1 = v at h
  change KdfExtract.kdfExtract ck (litByte 0x02) = v at hv
  cases h with
  | hsRk _ | hsCk _ | rkStep1 _ _ | rkStep2 _ _ =>
    exact False.elim (litByte_ne_concat _ _ _ (kdfExtract_inj hv.symm).2.symm)
  | ckStep1 hck => exact (kdfExtract_inj hv.symm).1 ▸ hck
  | ckStep2 _ =>
    have h2' := DY.BytesView.pack_inj.mp (kdfExtract_inj hv.symm).2; simp at h2'

theorem spineRkK_of_chainKeyAt {K : DY.Bytes → Prop} {B : Bool → DY.Bytes → Prop} {c : Bool} :
    ∀ (n : Nat) {ck : DY.Bytes},
      TR.G1.Spine.SpineRkK K B c (chainKeyAt ck n) → TR.G1.Spine.SpineRkK K B c ck
  | 0, _, h => h
  | n + 1, _, h => spineRkK_of_kdfCk_fst (spineRkK_of_chainKeyAt n h)

open Symbolic.Swarm.COMPOSED.CompTermAlgebra Symbolic.Swarm.COMPOSED.CompKeyInversion in
theorem spb_compSessionAt_resp_ikm_dh_eq {tr : ExecTrace} {s : SessionInfo}
    {d₁ d₂ : Nat} {ikm₁ ikm₂ dh₁ dh₂ : DY.Bytes}
    (hs₁ : Symbolic.Swarm.COMPOSED.CompRatchet.CompSessionAt tr s d₁ ikm₁ dh₁)
    (hs₂ : Symbolic.Swarm.COMPOSED.CompRatchet.CompSessionAt tr s d₂ ikm₂ dh₂)
    (hinit : s.initiator = false) :
    ikm₁ = ikm₂ ∧ dh₁ = dh₂ := by
  obtain ⟨_, _, hrole₁⟩ := hs₁; obtain ⟨_, _, hrole₂⟩ := hs₂
  simp only [hinit, Bool.false_eq_true, ↓reduceIte] at hrole₁ hrole₂
  obtain ⟨_, _, _, _, _, spkSk₁, _, _, _, _, _, _, _, _, hne₁, _, _, _, hikm₁, _, hsid₁, hdh₁⟩ := hrole₁
  obtain ⟨_, _, _, _, _, spkSk₂, _, _, _, _, _, _, _, _, _, _, _, _, hikm₂, _, hsid₂, hdh₂⟩ := hrole₂
  obtain ⟨hpk_eq, hrk_eq⟩ := concat_inj (hsid₁.symm.trans hsid₂)
  have hikm_eq : ikm₁ = ikm₂ := pqxdhKdf_rk_inj hrk_eq
  obtain ⟨_, hdh2_eq, hdh3_eq, _⟩ := pqxdhIkm_inj_parts (hikm₁.symm.trans (hikm_eq.trans hikm₂))
  have hspk_eq : spkSk₁ = spkSk₂ := Classical.byContradiction fun hne_spk => by
    obtain ⟨hek₁, hek₂⟩ := dh_eq_of_sk_ne hne_spk hdh3_eq
    rw [hek₁, hek₂] at hdh2_eq
    rcases dh_eq_dh_dhPk_cases hdh2_eq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hne_spk (dhPk_inj h1).symm
    · exact hne₁ h2
  exact ⟨hikm_eq, by rw [hdh₁, hdh₂, hpk_eq, hspk_eq]⟩

/-! ## Non-Junk `recvSeed` Inversion and `SkippedFreshAliasExclB` -/

theorem snjf_recvChainFor_of_recvSeed {st : TRState} {msg : TRSignalMsg} {seed : DY.Bytes}
    (h : recvSeed st msg = some seed) :
    ∃ (c₀ : RecvChain) (b : Bool) (c₀' : RecvChain),
      recvChainFor st.toDRState msg.ratchetKey = some (c₀, b) ∧
      consumeMessageKey c₀ msg.counter = some (seed, c₀') := by
  unfold recvSeed at h
  split at h
  · split at h
    · cases h
    · next c₀ b hrcf =>
      rcases hcons : consumeMessageKey c₀ msg.counter with _ | ⟨_, c₀'⟩
      · rw [hcons] at h; cases h
      · rw [hcons] at h; simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨c₀, b, c₀', hrcf, h ▸ hcons⟩
  · cases h

/-- `SkippedVarConcl` depends on the `TRState` argument only through `peerIk` and `myIk`. -/
theorem snjf_skippedVarConcl_congr_ik
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {body ptBytes : HwBytes} {m : SignalMessage}
    {st st' : TRState} {pk seed k_own : DY.Bytes}
    (hpeer : st.peerIk = st'.peerIk) (hmy : st.myIk = st'.myIk)
    (h : SkippedVarConcl interpretation r S g ms body ptBytes m st pk seed k_own) :
    SkippedVarConcl interpretation r S g ms body ptBytes m st' pk seed k_own := by
  obtain ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, hctr₁, hMac₁, hDisj⟩ := h
  refine ⟨t₁, msg₁, ht₁, hparse₁, hver₁, hrk₁, hctr₁, hpeer ▸ hmy ▸ hMac₁, ?_⟩
  rcases hDisj with hK | ⟨salt₁, hsalt, hkeys, t', msg', ptTerm, pqSalt, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
    h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃⟩
  · exact Or.inl hK
  · exact Or.inr ⟨salt₁, hsalt, hkeys, t', msg', ptTerm, pqSalt, h₁, h₂, h₃, h₄, h₅, h₆, h₇,
      h₈, h₉, h₁₀, hpeer ▸ hmy ▸ h₁₁, h₁₂, h₁₃⟩

/-- Exclusion of fresh-chain ratchet-key aliasing for a responder-stored skipped key. -/
@[expose] def SkippedFreshAliasExclB
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms₁ : List Move) (_τ₁ : List MachineEvent) : Prop :=
  ∀ (p : Participant) (stateIdx₀ : Nat) (body : HwBytes) (m : SignalMessage) (st₀ st_prov : TRState)
    (t₀ pk seed k_own : DY.Bytes) (msg₀ : TRSignalMsg) (rIdx srcIdx skIdx : Nat) (c₀ c_ex : RecvChain),
    SignalMessage.tryFrom protoSignalCodec body = .ok m →
    t₀ ∈ recvRepresentations interpretation r₀ S g ms₁ body →
    parseTrSignalMsg t₀ = some msg₀ →
    msg₀.version = messageVersion →
    msg₀.counter = UInt32.ofBitVec m.counter →
    ¬RecvCollision interpretation r₀ S g ms₁ t₀ →
    ((PersistentLocalState.getLocalState p stateIdx₀ : Traceful TRState).run
      (runTraceMoves r₀ ms₁)).1 = some st₀ →
    st_prov ∈ availableStates r₀ (runTraceMoves r₀ ms₁) →
    (st_prov.peerIk = st₀.peerIk ∧ st_prov.myIk = st₀.myIk) →
    (∀ msg, msg.version = messageVersion → msg.ratchetKey = pk → msg.counter = msg₀.counter →
      recvSeed st_prov msg = some seed) →
    k_own = ({ st := st₀.spqr, msg := msg₀.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack →
    (runTraceMoves r₀ ms₁).EventLoggedAt
      (TREvent.SkippedKeyStored (st₀.sessionInfo p) pk (UInt32.ofBitVec m.counter) seed rIdx srcIdx)
      skIdx →
    gamma interpretation S g pk = m.senderRatchetKey.bytes.toList →
    body.drop (body.length - 8) = gamma interpretation S g
      (computeMac (trMsgKeys k_own seed).macKey st_prov.peerIk st_prov.myIk msg₀.wire) →
    recvChainFor st_prov.toDRState pk = some (c₀, true) →
    findRecvChain st_prov.recv msg₀.ratchetKey = some c_ex →
    msg₀.ratchetKey ≠ pk →
    ¬TR.G1.JunkTR pk →
    (∃ x, pk.view? DY.X25519.Variant.SubF = some x) →
    pk.AttackerKnows (runTraceMoves r₀ ms₁) →
    ¬seed.AttackerKnows (runTraceMoves r₀ ms₁) →
    (∃ (p₀ : Participant) (st₀_src : TRState) (c_src : RecvChain),
      TR.G1.TRStateStoredAt p₀ st₀_src srcIdx (runTraceMoves r₀ ms₁) ∧
      st₀_src.sessionInfo p₀ = st₀.sessionInfo p ∧
      st₀_src.initiator = false ∧ c_src ∈ st₀_src.recv ∧ c_src.ratchetKey = pk ∧
      c_src.rIdx = rIdx ∧ UInt32.ofBitVec m.counter < c_src.index) →
    False

end Symbolic.Swarm.CREF.CliPureRcv.RecvWirePure
