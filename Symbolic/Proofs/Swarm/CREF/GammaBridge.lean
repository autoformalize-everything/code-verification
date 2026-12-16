/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Bytes.Basic
import DY.ALaCarte.Basic
public import Symbolic.Specifications.Refinement.Concretization
import Symbolic.Proofs.Swarm.SharedLowHelpers
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.ALaCarte.Basic

/-!
# Composed Concretization `gamma'` Unfold & Shape-Inversion Lemmas

Registers public `DY.Bytes.SubFunction` instances into `concretizeAll`, provides the shared
23-constructor `DY.Bytes` induction principle `bytes_rec_composed`, and proves `gamma'` unfolding
and shape-head inversion lemmas.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY
open DY.Libsignal
open DY.Libsignal.Composed.Refinement
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.ALaCarte.Container (PartialFunDep)
open Symbolic.Proofs.Swarm.SharedLowHelpers (lift_partialFunDep)

section Unfold

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

local macro "mk_subf" : term =>
  `(@DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by
    simp only [concretizeAll, allFuns, litFuns, concatFuns, dhFuns, kdfFuns, symFuns,
      truncFuns, x25519Funs, kemFuns, sigFuns, spqrFuns, trWireFuns,
      DY.Bytes.PartialFunction.combine_eq]; rfl⟩)

unseal DY.Bytes in
instance b2_subRandom : DY.Bytes.SubFunction (concretizeRandom g) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subLit : DY.Bytes.SubFunction concretizeLit (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subConcat : DY.Bytes.SubFunction concretizeConcat (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subDhPk : DY.Bytes.SubFunction (concretizeDhPk i) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subDh : DY.Bytes.SubFunction (concretizeDh i) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subKdf : DY.Bytes.SubFunction (concretizeKdf i) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSym : DY.Bytes.SubFunction (concretizeSym i) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subTrunc : DY.Bytes.SubFunction concretizeTrunc (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subVariant : DY.Bytes.SubFunction (concretizeVariant i) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subKemPk : DY.Bytes.SubFunction (concretizeKemPk S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subKemEncap : DY.Bytes.SubFunction (concretizeKemEncap i) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subKemSS : DY.Bytes.SubFunction (concretizeKemSS i S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subKemRej : DY.Bytes.SubFunction (concretizeKemRej S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subVk : DY.Bytes.SubFunction (concretizeVk S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSign : DY.Bytes.SubFunction (concretizeSign S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSpqrInit : DY.Bytes.SubFunction (concretizeSpqrInit S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSpqrSendState : DY.Bytes.SubFunction (concretizeSpqrSendState S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSpqrSendKey : DY.Bytes.SubFunction (concretizeSpqrSendKey S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSpqrSendMsg : DY.Bytes.SubFunction (concretizeSpqrSendMsg S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSpqrRecvState : DY.Bytes.SubFunction (concretizeSpqrRecvState S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSpqrRecvKey : DY.Bytes.SubFunction (concretizeSpqrRecvKey S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subSpqrChainKey : DY.Bytes.SubFunction (concretizeSpqrChainKey S) (concretizeAll i S g) := mk_subf
unseal DY.Bytes in
instance b2_subTrWire : DY.Bytes.SubFunction (concretizeTrWire g) (concretizeAll i S g) := mk_subf

theorem gamma'_pack_concat (x : DY.Concat.Concat.SubF DY.Bytes) :
    gamma' i S g x.pack = concretizeConcat x (fun y _ => gamma' i S g y) := by
  unfold gamma'; rw [DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g)]

theorem gamma'_pack_kdf (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    gamma' i S g x.pack = concretizeKdf i x (fun y _ => gamma' i S g y) := by
  unfold gamma'; rw [DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g)]

unseal DY.Bytes in
/-- Shared 23-constructor structural induction principle over `DY.Libsignal.Composed.BytesF`. -/
theorem bytes_rec_composed (motive : DY.Bytes → Prop) (hRand : PartialFunDep DY.Random.Random (g := DY.BytesF) motive)
    (hLit : PartialFunDep DY.Literal.Literal.SubF (g := DY.BytesF) motive)
    (hConcat : PartialFunDep DY.Concat.Concat.SubF (g := DY.BytesF) motive)
    (hDhPk : PartialFunDep DY.DiffieHellman.DhPk.SubF (g := DY.BytesF) motive)
    (hDh : PartialFunDep DY.DiffieHellman.Dh.SubF (g := DY.BytesF) motive)
    (hKdf : PartialFunDep DY.KdfExtract.KdfExtract.SubF (g := DY.BytesF) motive)
    (hSym : PartialFunDep DY.SymEnc.Enc.SubF (g := DY.BytesF) motive)
    (hTrunc : PartialFunDep DY.Trunc.Trunc8.SubF (g := DY.BytesF) motive)
    (hVar : PartialFunDep DY.X25519.Variant.SubF (g := DY.BytesF) motive)
    (hKemPk : PartialFunDep DY.PQKem.Pk.SubF (g := DY.BytesF) motive)
    (hKemEnc : PartialFunDep DY.PQKem.Encap.SubF (g := DY.BytesF) motive)
    (hKemSS : PartialFunDep DY.PQKem.SharedSecret.SubF (g := DY.BytesF) motive)
    (hKemRej : PartialFunDep DY.PQKem.RejKey.SubF (g := DY.BytesF) motive)
    (hVk : PartialFunDep DY.Signature.Vk.SubF (g := DY.BytesF) motive)
    (hSign : PartialFunDep DY.Signature.Sign.SubF (g := DY.BytesF) motive)
    (hSpqrInit : PartialFunDep DY.Spqr.InitState.SubF (g := DY.BytesF) motive)
    (hSpqrSS : PartialFunDep DY.Spqr.SendState.SubF (g := DY.BytesF) motive)
    (hSpqrSK : PartialFunDep DY.Spqr.SendKey.SubF (g := DY.BytesF) motive)
    (hSpqrSM : PartialFunDep DY.Spqr.SendMsg.SubF (g := DY.BytesF) motive)
    (hSpqrRS : PartialFunDep DY.Spqr.RecvState.SubF (g := DY.BytesF) motive)
    (hSpqrRK : PartialFunDep DY.Spqr.RecvKey.SubF (g := DY.BytesF) motive)
    (hSpqrCK : PartialFunDep DY.Spqr.ChainKey.SubF (g := DY.BytesF) motive)
    (hTrWire : PartialFunDep DY.TrWire.TrWireMsg.SubF (g := DY.BytesF) motive) (u : DY.Bytes) : motive u := by
  refine DY.ALaCarte.Container.rec (f := DY.BytesF) (motive := motive) ?_ u
  rintro ⟨⟨id, _⟩, val⟩ rec
  match id with
  | 0 => exact lift_partialFunDep hRand val rec
  | 1 => rcases val with ⟨⟨_ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hLit v rec; omega]
  | 2 => rcases val with ⟨⟨_ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hConcat v rec; omega]
  | 3 => rcases val with ⟨⟨_ | _ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hDhPk v rec; exact lift_partialFunDep hDh v rec; omega]
  | 4 => rcases val with ⟨⟨_ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hKdf v rec; omega]
  | 5 => rcases val with ⟨⟨_ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hSym v rec; omega]
  | 6 => rcases val with ⟨⟨_ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hTrunc v rec; omega]
  | 7 => rcases val with ⟨⟨_ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hVar v rec; omega]
  | 8 => rcases val with ⟨⟨_ | _ | _ | _ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hKemPk v rec; exact lift_partialFunDep hKemEnc v rec; exact lift_partialFunDep hKemSS v rec; exact lift_partialFunDep hKemRej v rec; omega]
  | 9 => rcases val with ⟨⟨_ | _ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hVk v rec; exact lift_partialFunDep hSign v rec; omega]
  | 10 => rcases val with ⟨⟨_ | _ | _ | _ | _ | _ | _ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hSpqrInit v rec; exact lift_partialFunDep hSpqrSS v rec; exact lift_partialFunDep hSpqrSK v rec; exact lift_partialFunDep hSpqrSM v rec; exact lift_partialFunDep hSpqrRS v rec; exact lift_partialFunDep hSpqrRK v rec; exact lift_partialFunDep hSpqrCK v rec; omega]
  | 11 => rcases val with ⟨⟨_ | _, _⟩, v⟩ <;> [exact lift_partialFunDep hTrWire v rec; omega]
  | _ + 12 => omega

unseal DY.Bytes in
private theorem pfd_not_target
    {TargetF SubF : Type → Type} [SubBytesFunctor TargetF] [BytesFunctor.Has TargetF]
    [SubBytesFunctor SubF] [BytesFunctor.Has SubF] (t : TargetF DY.Bytes) (P : DY.Bytes → Prop)
    (gF : DY.Bytes.PartialFunction SubF ConcretizedTerm) [DY.Bytes.SubFunction gF (concretizeAll i S g)]
    (hg : ∀ (x : SubF DY.Bytes) rec, DY.Bytes.view? (gF x rec).shape TargetF = none) :
    PartialFunDep SubF (g := DY.BytesF) (fun u => DY.Bytes.view? (gamma' i S g u).shape TargetF = some t → P u) := by
  intro x _ hview
  rw [← DY.BytesView.pack_eq_container_pack x] at hview; unfold gamma' at hview
  rw [DY.Bytes.rec_eq gF (concretizeAll i S g) x, hg x _] at hview; contradiction

local macro "close_not_target" gF:term : tactic =>
  `(tactic| (
    refine pfd_not_target i S g _ _ $gF fun _ _ => ?_
    first
    | exact DY.BytesView.view?_pack_eq_none _ _
    | (dsimp only [concretizeRandom, concretizeKemEncap, concretizeKemSS]
       split <;> exact DY.BytesView.view?_pack_eq_none _ _)))

local macro "bytes_view_elim" u:ident h:ident : tactic =>
  `(tactic| (
    revert $h; revert $u; apply bytes_rec_composed
    on_goal 23 => try close_not_target (concretizeTrWire g)
    on_goal 22 => try close_not_target (concretizeSpqrChainKey S)
    on_goal 21 => try close_not_target (concretizeSpqrRecvKey S)
    on_goal 20 => try close_not_target (concretizeSpqrRecvState S)
    on_goal 19 => try close_not_target (concretizeSpqrSendMsg S)
    on_goal 18 => try close_not_target (concretizeSpqrSendKey S)
    on_goal 17 => try close_not_target (concretizeSpqrSendState S)
    on_goal 16 => try close_not_target (concretizeSpqrInit S)
    on_goal 15 => try close_not_target (concretizeSign S)
    on_goal 14 => try close_not_target (concretizeVk S)
    on_goal 13 => try close_not_target (concretizeKemRej S)
    on_goal 12 => try close_not_target (concretizeKemSS i S)
    on_goal 11 => try close_not_target (concretizeKemEncap i)
    on_goal 10 => try close_not_target (concretizeKemPk S)
    on_goal 9 => try close_not_target (concretizeVariant i)
    on_goal 8 => try close_not_target concretizeTrunc
    on_goal 7 => try close_not_target (concretizeSym i)
    on_goal 6 => try close_not_target (concretizeKdf i)
    on_goal 5 => try close_not_target (concretizeDh i)
    on_goal 4 => try close_not_target (concretizeDhPk i)
    on_goal 3 => try close_not_target concretizeConcat
    on_goal 2 => try close_not_target concretizeLit
    on_goal 1 => try close_not_target (concretizeRandom g)))

local macro "peel_node" "(" gF:term "," subF:term ")" : tactic =>
  `(tactic| (
    intro x _ hview
    rw [← DY.BytesView.pack_eq_container_pack x] at hview ⊢
    unfold gamma' at hview
    rw [DY.Bytes.rec_eq $gF (concretizeAll i S g) x] at hview
    dsimp only [concretizeConcat, concretizeDhPk, concretizeDh, concretizeKdf, concretizeTrunc, node] at hview
    rw [DY.BytesView.view_pack (SubF := $subF)] at hview
    cases hview))

unseal DY.Bytes in
theorem gamma'_view?_random_shape_inv (u : DY.Bytes) (t sz : Nat)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.Random.Random = some { timestamp := t, size := sz }) :
    sz ≠ 0 ∧ u = ({ timestamp := t, size := sz } : DY.Random.Random DY.Bytes).pack := by
  bytes_view_elim u h
  intro (x : DY.Random.Random DY.Bytes) _ hview
  rw [← DY.BytesView.pack_eq_container_pack x] at hview ⊢; unfold gamma' at hview
  rw [DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g) x] at hview
  dsimp only [concretizeRandom] at hview
  split at hview
  · dsimp only [litOf, DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes] at hview
    rw [DY.BytesView.view?_pack_eq_none DY.Random.Random] at hview; contradiction
  · next hne =>
    dsimp only [node] at hview; rw [DY.BytesView.view_pack (SubF := DY.Random.Random)] at hview
    cases hview; exact ⟨hne, rfl⟩

unseal DY.Bytes in
theorem gamma'_view?_concat_shape_inv (u sh_l sh_r : DY.Bytes)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.Concat.Concat.SubF = some { lhs := sh_l, rhs := sh_r }) :
    ∃ l r : DY.Bytes, u = DY.Concat.concat l r ∧ (gamma' i S g l).shape = sh_l ∧ (gamma' i S g r).shape = sh_r := by
  bytes_view_elim u h; peel_node (concretizeConcat, DY.Concat.Concat.SubF); exact ⟨_, _, rfl, rfl, rfl⟩

unseal DY.Bytes in
theorem gamma'_view?_dhPk_shape_inv (u sh_sk : DY.Bytes)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.DhPk.SubF = some { sk := sh_sk }) :
    ∃ sk : DY.Bytes, u = DY.DiffieHellman.dhPk sk ∧ (gamma' i S g sk).shape = sh_sk := by
  bytes_view_elim u h; peel_node (concretizeDhPk i, DY.DiffieHellman.DhPk.SubF); exact ⟨_, rfl, rfl⟩

unseal DY.Bytes in
theorem gamma'_view?_dh_shape_inv (u sh_pk sh_sk : DY.Bytes)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.DiffieHellman.Dh.SubF = some { pk := sh_pk, sk := sh_sk }) :
    ∃ pk sk : DY.Bytes, u = (({ pk := pk, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) ∧
      (gamma' i S g pk).shape = sh_pk ∧ (gamma' i S g sk).shape = sh_sk := by
  bytes_view_elim u h; peel_node (concretizeDh i, DY.DiffieHellman.Dh.SubF); exact ⟨_, _, rfl, rfl, rfl⟩

unseal DY.Bytes in
theorem gamma'_view?_kdf_shape_inv (u sh_s sh_i : DY.Bytes)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.KdfExtract.KdfExtract.SubF = some { salt := sh_s, ikm := sh_i }) :
    ∃ s ik : DY.Bytes, u = DY.KdfExtract.kdfExtract s ik ∧
      (gamma' i S g s).shape = sh_s ∧ (gamma' i S g ik).shape = sh_i := by
  bytes_view_elim u h; peel_node (concretizeKdf i, DY.KdfExtract.KdfExtract.SubF); exact ⟨_, _, rfl, rfl, rfl⟩

unseal DY.Bytes in
theorem gamma'_view?_trunc8_shape_inv (u sh_inp : DY.Bytes)
    (h : DY.Bytes.view? (gamma' i S g u).shape DY.Trunc.Trunc8.SubF = some { input := sh_inp }) :
    ∃ inp : DY.Bytes, u = DY.Trunc.trunc8 inp ∧ (gamma' i S g inp).shape = sh_inp := by
  bytes_view_elim u h; peel_node (concretizeTrunc, DY.Trunc.Trunc8.SubF); exact ⟨_, rfl, rfl⟩

end Unfold

end Symbolic.Swarm.CREF
