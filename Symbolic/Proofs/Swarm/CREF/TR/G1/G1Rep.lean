/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj -- proof-setup: allow-public-import
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Specifications.Model.EquationalTheory.Trunc

/-!
# Self-Memo Membership for Non-SPQR Non-Opaque Terms and MAC Shape Agreement

Defines `notSpqrHeaded` and `notOpaqueHeaded`, proves that every non-empty term satisfying both
carries a self-memo entry (`self_mem_memo_of_notSpqrHeaded`), proves `g1_rep_of_recvRepresentations`,
and derives MAC shape agreement under `¬MemoCollisionOn` (`g1_noSelfMemo_len8_of_notSpqrHeaded`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY.ALaCarte.Container (PartialFunDep)

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg parseTrSignalMsg trMsgKeys computeMac hmac)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF (bytes_rec_composed)

/-! ## `notSpqrHeaded`, `notOpaqueHeaded`, and self-memo membership -/

/-- `u` is not headed by any of the seven SPQR constructors. -/
@[expose] def notSpqrHeaded (u : DY.Bytes) : Prop :=
  (u.view? DY.Spqr.InitState.SubF).isNone = true ∧
  (u.view? DY.Spqr.SendState.SubF).isNone = true ∧
  (u.view? DY.Spqr.SendKey.SubF).isNone = true ∧
  (u.view? DY.Spqr.SendMsg.SubF).isNone = true ∧
  (u.view? DY.Spqr.RecvState.SubF).isNone = true ∧
  (u.view? DY.Spqr.RecvKey.SubF).isNone = true ∧
  (u.view? DY.Spqr.ChainKey.SubF).isNone = true

theorem notSpqrHeaded_computeMac (mk ik1 ik2 w : DY.Bytes) :
    notSpqrHeaded (computeMac mk ik1 ik2 w) := by
  let x : DY.Trunc.Trunc8.SubF DY.Bytes := ⟨hmac mk (Concat.concat ik1 (Concat.concat ik2 w))⟩
  change notSpqrHeaded x.pack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [DY.BytesView.view?_pack_eq_none _ x]; rfl)

/-- `u` is not headed by an opaque KEM or signature constructor. -/
@[expose] def notOpaqueHeaded (u : DY.Bytes) : Prop :=
  (u.view? DY.PQKem.Pk.SubF).isNone = true ∧
  (u.view? DY.PQKem.Encap.SubF).isNone = true ∧
  (u.view? DY.PQKem.SharedSecret.SubF).isNone = true ∧
  (u.view? DY.Signature.Vk.SubF).isNone = true ∧
  (u.view? DY.Signature.Sign.SubF).isNone = true

theorem notOpaqueHeaded_computeMac (mk ik1 ik2 w : DY.Bytes) :
    notOpaqueHeaded (computeMac mk ik1 ik2 w) := by
  let x : DY.Trunc.Trunc8.SubF DY.Bytes := ⟨hmac mk (Concat.concat ik1 (Concat.concat ik2 w))⟩
  change notOpaqueHeaded x.pack
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [DY.BytesView.view?_pack_eq_none _ x]; rfl)

private abbrev SelfMemoM (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u : DY.Bytes) : Prop :=
  gamma i S g u ≠ [] → notSpqrHeaded u → notOpaqueHeaded u →
    (u, (gamma' i S g u).shape, gamma i S g u) ∈ (gamma' i S g u).memo

unseal DY.Bytes in
private theorem pfd_node_self_memo
    {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (gF : DY.Bytes.PartialFunction SubF ConcretizedTerm) [DY.Bytes.SubFunction gF (concretizeAll i S g)]
    (hg : ∀ (x : SubF DY.Bytes)
      (rec : ∀ y : DY.Bytes, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x → ConcretizedTerm),
      ((BytesView.pack x : DY.Bytes), (gF x rec).shape, (gF x rec).bytes) ∈ (gF x rec).memo) :
    PartialFunDep SubF (g := DY.BytesF) (SelfMemoM i S g) := by
  intro x _
  refine (DY.BytesView.pack_eq_container_pack x) ▸ fun _ _ _ => ?_
  change (BytesView.pack x, ((BytesView.pack x).rec (concretizeAll i S g)).shape,
    ((BytesView.pack x).rec (concretizeAll i S g)).bytes) ∈
    ((BytesView.pack x).rec (concretizeAll i S g)).memo
  rw [DY.Bytes.rec_eq gF (concretizeAll i S g) x]; exact hg x _

unseal DY.Bytes in
private theorem pfd_view_absurd
    {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (hproj : ∀ u : DY.Bytes, notSpqrHeaded u → notOpaqueHeaded u → (u.view? SubF).isNone = true) :
    PartialFunDep SubF (g := DY.BytesF) (SelfMemoM i S g) := by
  intro x _
  refine (DY.BytesView.pack_eq_container_pack x) ▸ fun _ hns hno => ?_
  let x' : SubF DY.Bytes := x
  have hnone : ((BytesView.pack x').view? SubF).isNone = true := hproj (BytesView.pack x') hns hno
  rw [DY.BytesView.view_pack (SubF := SubF) x'] at hnone; cases hnone

unseal DY.Bytes in
/-- Every `u : DY.Bytes` with `gamma i S g u ≠ []`, `notSpqrHeaded u`, and `notOpaqueHeaded u` has
a self-memo entry `(u, (gamma' i S g u).shape, gamma i S g u) ∈ (gamma' i S g u).memo`. -/
theorem self_mem_memo_of_notSpqrHeaded
    (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (u : DY.Bytes)
    (hne : gamma i S g u ≠ []) (hns : notSpqrHeaded u) (hno : notOpaqueHeaded u) :
    (u, (gamma' i S g u).shape, gamma i S g u) ∈ (gamma' i S g u).memo := by
  refine bytes_rec_composed (SelfMemoM i S g)
    (fun x _ => (DY.BytesView.pack_eq_container_pack x) ▸ fun hne _ _ => by
      change ((BytesView.pack x).rec (concretizeAll i S g)).bytes ≠ [] at hne
      change (BytesView.pack x, ((BytesView.pack x).rec (concretizeAll i S g)).shape,
        ((BytesView.pack x).rec (concretizeAll i S g)).bytes) ∈
        ((BytesView.pack x).rec (concretizeAll i S g)).memo
      rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g) x] at hne ⊢
      dsimp only [concretizeRandom] at hne ⊢; split at hne
      · exact (hne rfl).elim
      · next hsz => simp only [hsz, ↓reduceIte, node, List.mem_cons, true_or])
    (pfd_node_self_memo i S g concretizeLit fun _ _ => by simp [concretizeLit, node])
    (pfd_node_self_memo i S g concretizeConcat fun _ _ => by simp [concretizeConcat, node])
    (pfd_node_self_memo i S g (concretizeDhPk i) fun _ _ => by simp [concretizeDhPk, node])
    (pfd_node_self_memo i S g (concretizeDh i) fun _ _ => by simp [concretizeDh, node])
    (pfd_node_self_memo i S g (concretizeKdf i) fun _ _ => by simp [concretizeKdf, node])
    (pfd_node_self_memo i S g (concretizeSym i) fun _ _ => by simp [concretizeSym, node])
    (pfd_node_self_memo i S g concretizeTrunc fun _ _ => by simp [concretizeTrunc, node])
    (pfd_node_self_memo i S g (concretizeVariant i) fun _ _ => by simp [concretizeVariant, node])
    (pfd_view_absurd i S g fun _ _ h => h.1)
    (pfd_view_absurd i S g fun _ _ h => h.2.1)
    (pfd_view_absurd i S g fun _ _ h => h.2.2.1)
    (pfd_node_self_memo i S g (concretizeKemRej S) fun _ _ => by simp [concretizeKemRej, node])
    (pfd_view_absurd i S g fun _ _ h => h.2.2.2.1)
    (pfd_view_absurd i S g fun _ _ h => h.2.2.2.2)
    (pfd_view_absurd i S g fun _ h _ => h.1)
    (pfd_view_absurd i S g fun _ h _ => h.2.1)
    (pfd_view_absurd i S g fun _ h _ => h.2.2.1)
    (pfd_view_absurd i S g fun _ h _ => h.2.2.2.1)
    (pfd_view_absurd i S g fun _ h _ => h.2.2.2.2.1)
    (pfd_view_absurd i S g fun _ h _ => h.2.2.2.2.2.1)
    (pfd_view_absurd i S g fun _ h _ => h.2.2.2.2.2.2)
    (pfd_node_self_memo i S g (concretizeTrWire g) fun _ _ => by simp [concretizeTrWire, node])
    u hne hns hno

/-! ## Memo propagation for `computeMac`, `whisperTrials`, and `recvRepresentations` -/

theorem parseTrSignalMsg_eq_concat
    {t : DY.Bytes} {msg : TRSignalMsg} (hparse : parseTrSignalMsg t = some msg) :
    t = Concat.concat msg.wire msg.mac :=
  (parseTrSignalMsg_eq_some_concat_and_mac_length_le_8_tr32 hparse).1

private theorem g1Rep_length_hmacWith (F : ByteSpecs.ShaState → List (BitVec 8) → ByteSpecs.ShaState)
    (k m : List (BitVec 8)) : (ByteSpecs.hmacWith F k m).length = 32 := by
  unfold ByteSpecs.hmacWith ByteSpecs.sha256With
  generalize (ByteSpecs.chunks64 (ByteSpecs.sha256Pad _)).foldl F ByteSpecs.sha256IV = s
  rcases s with ⟨l, _⟩; simp [ByteSpecs.toBEBytes, List.length_flatMap]

theorem gamma_computeMac_ne_nil (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (mk ik1 ik2 w : DY.Bytes) :
    gamma i S g (computeMac mk ik1 ik2 w) ≠ [] := by
  have hlen : (gamma i S g (computeMac mk ik1 ik2 w)).length = 8 := by
    unfold computeMac hmac gamma gamma'
    show (((({ input := KdfExtract.kdfExtract mk (Concat.concat ik1 (Concat.concat ik2 w)) } :
      DY.Trunc.Trunc8.SubF DY.Bytes).pack).rec (concretizeAll i S g)).bytes).length = 8
    rw [DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g)]; dsimp only [concretizeTrunc, node]
    show (((({ salt := mk, ikm := Concat.concat ik1 (Concat.concat ik2 w) } :
      DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack).rec (concretizeAll i S g)).bytes.take 8).length = 8
    rw [DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g)]; dsimp only [concretizeKdf, node]
    rw [List.length_take, g1Rep_length_hmacWith]; rfl
  intro hnil; rw [hnil] at hlen; cases hlen

theorem memo_rhs_subset_memo_concat (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (l r : DY.Bytes) {e : DY.Bytes × DY.Bytes × HwBytes}
    (he : e ∈ (gamma' i S g r).memo) :
    e ∈ (gamma' i S g (Concat.concat l r)).memo := by
  unfold gamma' at he ⊢
  rw [show Concat.concat l r = ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g)]
  simp [concretizeConcat, node, he]

theorem self_mem_memo_computeMac_tr (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (mk ik1 ik2 w : DY.Bytes) :
    let cmac := computeMac mk ik1 ik2 w
    (cmac, (gamma' i S g cmac).shape, gamma i S g cmac) ∈ (gamma' i S g cmac).memo := by
  intro cmac
  change (cmac, (gamma' i S g cmac).shape, (gamma' i S g cmac).bytes) ∈ (gamma' i S g cmac).memo
  unfold cmac computeMac gamma'
  rw [show DY.Trunc.trunc8 (hmac mk (Concat.concat ik1 (Concat.concat ik2 w))) =
      ({ input := hmac mk (Concat.concat ik1 (Concat.concat ik2 w)) } :
        DY.Trunc.Trunc8.SubF DY.Bytes).pack from rfl,
    DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g)]
  simp [concretizeTrunc, node]

theorem computeMac_mem_whisperTrialTerms
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {tr : ExecTrace} {salts : List DY.Bytes} {st : TRState} {msg : TRSignalMsg}
    {salt seed : DY.Bytes} (hst : st ∈ availableStates r tr) (hsalt : salt ∈ salts)
    (hseed : recvSeed st msg = some seed) :
    computeMac (trMsgKeys salt seed).macKey st.peerIk st.myIk msg.wire ∈
      (whisperTrials interpretation r S g tr msg).flatMap (trialTerms salts msg) := by
  unfold recvSeed at hseed; split at hseed <;> [skip; cases hseed]
  next hver =>
    split at hseed
    · cases hseed
    · next c fresh hrc =>
      simp only [Option.map_eq_some_iff] at hseed; obtain ⟨⟨s, c'⟩, hcmk, rfl⟩ := hseed
      exact Symbolic.Swarm.Stage1Trials.computeMac_mem_whisperTrialTerms_of_recvChainFor
        hver hst hrc hcmk hsalt

/-! ## Plaintext-atom exclusion, `spqrHeaded` conversion, and MAC shape agreement -/

theorem not_mem_ptAtoms_of_view_random_isNone
    (r₀ : ProtocolSetup) (ms : List Move) (extra : List VisEntry)
    (hextra : ∀ v ∈ extra, v.kind ≠ .pt) (u : DY.Bytes)
    (hview : (u.view? DY.Random.Random).isNone = true) :
    u ∉ plaintextTerms (runVis r₀ ms ++ extra) := fun hu => by
  obtain ⟨j, rfl⟩ := ptAtoms_runVis_mem_inv_tr32 r₀ ms extra hextra hu
  unfold randTerm at hview; rw [DY.BytesView.view_pack (SubF := DY.Random.Random)] at hview
  cases hview

theorem computeMac_not_mem_ptAtoms
    (r₀ : ProtocolSetup) (ms : List Move) (extra : List VisEntry)
    (hextra : ∀ v ∈ extra, v.kind ≠ .pt) (mk ik1 ik2 w : DY.Bytes) :
    computeMac mk ik1 ik2 w ∉ plaintextTerms (runVis r₀ ms ++ extra) :=
  not_mem_ptAtoms_of_view_random_isNone r₀ ms extra hextra _ (by
    change ((({ input := hmac mk (Concat.concat ik1 (Concat.concat ik2 w)) } :
      DY.Trunc.Trunc8.SubF DY.Bytes).pack).view? DY.Random.Random).isNone = true
    rw [DY.BytesView.view?_pack_eq_none DY.Random.Random]; rfl)

theorem notSpqrHeaded_of_spqrHeaded_eq_false {u : DY.Bytes} (h : spqrHeaded u = false) :
    notSpqrHeaded u := by
  have iso : ∀ {α : Type} {o : Option α}, o.isSome = false → o.isNone = true := by
    intro _ o; cases o <;> simp
  simp only [spqrHeaded, Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨iso h1, iso h2, iso h3, iso h4, iso h5, iso h6, iso h7⟩

/-- A received representation's parsed MAC satisfies `notSpqrHeaded` and is disjoint from
`plaintextTerms (runVis r₀ ms)`. -/
theorem g1_rep_of_recvRepresentations
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (b : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) :
    notSpqrHeaded msg₀.mac ∧ msg₀.mac ∉ plaintextTerms (runVis r₀ ms) := by
  refine ⟨notSpqrHeaded_of_spqrHeaded_eq_false (ht₀.2.2.2 msg₀ hparse₀).2.2.1, ?_⟩
  have h := g1_rep_ptAtoms_tr r₀ ms [] (fun _ h => absurd h List.not_mem_nil) hparse₀
  rwa [List.append_nil] at h

/-- Under `notSpqrHeaded msg₀.mac`, `notOpaqueHeaded msg₀.mac`, and `¬MemoCollisionOn` over
`whisperTrials`, byte equality `gamma msg₀.mac = gamma cmac` implies
`(gamma' msg₀.mac).shape = (gamma' cmac).shape` whenever `msg₀.mac` is not a plaintext atom or
`cmac` is not attacker-known. -/
theorem g1_noSelfMemo_len8_of_notSpqrHeaded (interpretation : ExternInterpretation)
    (r₀ : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms : List Move)
    (b : HwBytes) (t₀ : DY.Bytes) (msg₀ : TRSignalMsg)
    (_ht₀ : t₀ ∈ recvRepresentations interpretation r₀ S g ms b)
    (hparse₀ : parseTrSignalMsg t₀ = some msg₀) (hns : notSpqrHeaded msg₀.mac)
    (hno : notOpaqueHeaded msg₀.mac)
    (hNotMemo : ¬MemoCollisionOn interpretation r₀ S g
      (fun u => u.AttackerKnows (runTraceMoves r₀ ms)) (runTraceMoves r₀ ms) (runVis r₀ ms)
      (t₀ :: (whisperTrials interpretation r₀ S g (runTraceMoves r₀ ms) msg₀).flatMap
        (trialTerms (honestSalts r₀ ms) msg₀)) [])
    (st₁ : TRState) (hst₁ : st₁ ∈ availableStates r₀ (runTraceMoves r₀ ms))
    (salt₁ : DY.Bytes) (hsalt₁ : salt₁ ∈ honestSalts r₀ ms)
    (seed₁ : DY.Bytes) (hseed₁ : recvSeed st₁ msg₀ = some seed₁)
    (hpt : msg₀.mac ∉ plaintextTerms (runVis r₀ ms) ∨
      ¬(computeMac (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire).AttackerKnows
        (runTraceMoves r₀ ms))
    (hMacEq : gamma interpretation S g msg₀.mac = gamma interpretation S g
        (computeMac (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire)) :
    (gamma' interpretation S g msg₀.mac).shape = (gamma' interpretation S g
        (computeMac (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire)).shape := by
  by_contra hne; apply hNotMemo; unfold MemoCollisionOn; dsimp only
  let cmac := computeMac (trMsgKeys salt₁ seed₁).macKey st₁.peerIk st₁.myIk msg₀.wire
  have hmac_mem_t₀ := parseTrSignalMsg_eq_concat hparse₀ ▸
    memo_rhs_subset_memo_concat interpretation S g msg₀.wire msg₀.mac
      (self_mem_memo_of_notSpqrHeaded interpretation S g msg₀.mac
        (hMacEq ▸ gamma_computeMac_ne_nil interpretation S g _ _ _ _) hns hno)
  have hinj : assumedInjective cmac = true := by
    have hv : (cmac.view? DY.Trunc.Trunc8.SubF).isSome = true := by
      dsimp only [cmac, computeMac, DY.Trunc.trunc8, DY.Trunc.CanTrunc8.trunc8]
      rw [DY.BytesView.view_pack]; rfl
    unfold assumedInjective; rw [hv]; simp
  have hcmac_not_pt : cmac ∉ plaintextTerms (runVis r₀ ms) ++ [] := by
    simpa using computeMac_not_mem_ptAtoms r₀ ms [] (fun _ h => absurd h List.not_mem_nil) _ _ _ _
  refine ⟨_, List.mem_flatMap.mpr ⟨t₀, List.mem_cons_self .., hmac_mem_t₀⟩, _,
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨cmac, List.mem_cons_of_mem _ (computeMac_mem_whisperTrialTerms hst₁ hsalt₁ hseed₁),
        self_mem_memo_computeMac_tr interpretation S g _ _ _ _⟩),
    hne, Or.inr hinj, ?_, fun h2 => False.elim (hcmac_not_pt h2), hMacEq⟩
  intro h1
  rcases hpt with hmac_not_pt | hcmac_not_ak
  · rw [List.append_nil] at h1; exact False.elim (hmac_not_pt h1)
  · exact ⟨hcmac_not_pt, hinj, hcmac_not_ak⟩

end Symbolic.Swarm.CREF.TR.G1
