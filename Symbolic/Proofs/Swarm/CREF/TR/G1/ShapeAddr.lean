/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.Concretization
import DY.ALaCarte.Basic
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DyLeanLemmas.DY.Bytes.Basic
import Symbolic.Proofs.Swarm.CREF.GammaBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg

/-!
# Wire-Message Shape Address Determination and Universal Shape Evaluation

Proves `trWireMsg_shape_eq_imp_addr_eq` (two `trWireMsg` terms with equal `.shape` under `gamma'`
have equal `g.addr`, scalar fields, and child shapes) and `gamma_eq_of_shape_eq` (any two `DY.Bytes`
terms with equal `.shape` under `gamma'` evaluate to the same `gamma` byte sequence via `evalShape`).
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

open DY.ALaCarte.Container (PartialFunDep)
open DY.Bytes.PartialFunction (combine combine_eq)

cref_open
open DY DY.Comparse DY.Literal DY.Libsignal
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF (bytes_rec_composed)
open Symbolic.Swarm.CREF.TR.RecvRep

theorem concat_injective {a₁ b₁ a₂ b₂ : DY.Bytes}
    (h : Concat.concat a₁ b₁ = Concat.concat a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg (fun x => x.view? DY.Concat.Concat.SubF) h
  change Bytes.view? (({ lhs := a₁, rhs := b₁ } : DY.Concat.Concat.SubF DY.Bytes).pack) _ =
    Bytes.view? (({ lhs := a₂, rhs := b₂ } : DY.Concat.Concat.SubF DY.Bytes).pack) _ at h1
  rw [BytesView.view_pack, BytesView.view_pack, Option.some.injEq] at h1
  cases h1
  exact ⟨rfl, rfl⟩

private theorem trWireMsg_injective
    {v₁ : UInt8} {rk₁ : DY.Bytes} {c₁ pc₁ : UInt32} {ct₁ pq₁ : DY.Bytes}
    {ev₁ : DY.TrWire.EncodingVariation}
    {v₂ : UInt8} {rk₂ : DY.Bytes} {c₂ pc₂ : UInt32} {ct₂ pq₂ : DY.Bytes}
    {ev₂ : DY.TrWire.EncodingVariation}
    (h : DY.TrWire.trWireMsg v₁ rk₁ c₁ pc₁ ct₁ pq₁ ev₁ =
      DY.TrWire.trWireMsg v₂ rk₂ c₂ pc₂ ct₂ pq₂ ev₂) :
    v₁ = v₂ ∧ rk₁ = rk₂ ∧ c₁ = c₂ ∧ pc₁ = pc₂ ∧ ct₁ = ct₂ ∧ pq₁ = pq₂ ∧ ev₁ = ev₂ := by
  have h1 := congrArg (fun b => b.view? DY.TrWire.TrWireMsg.SubF) h
  change Bytes.view?
      (({ version := v₁, senderRatchetKey := rk₁, counter := c₁, previousCounter := pc₁,
          ciphertext := ct₁, pqRatchet := pq₁, encodingVariation := ev₁ } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack) _ =
    Bytes.view?
      (({ version := v₂, senderRatchetKey := rk₂, counter := c₂, previousCounter := pc₂,
          ciphertext := ct₂, pqRatchet := pq₂, encodingVariation := ev₂ } :
        DY.TrWire.TrWireMsg.SubF DY.Bytes).pack) _ at h1
  rw [BytesView.view_pack, BytesView.view_pack, Option.some.injEq] at h1
  cases h1
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- If two `trWireMsg` terms have equal `.shape` under `gamma'`, then their `g.addr` values are
equal, their scalar/variation fields are equal, and all three `DY.Bytes` child `.shape`s are equal. -/
theorem trWireMsg_shape_eq_imp_addr_eq (interpretation₁ interpretation₂ : ExternInterpretation)
    (S₁ S₂ : OpaqueSymbolSemantics) (g₁ g₂ : Ghost)
    (v₁ : UInt8) (rk₁ : DY.Bytes) (c₁ pc₁ : UInt32) (ct₁ pq₁ : DY.Bytes)
    (ev₁ : DY.TrWire.EncodingVariation)
    (v₂ : UInt8) (rk₂ : DY.Bytes) (c₂ pc₂ : UInt32) (ct₂ pq₂ : DY.Bytes)
    (ev₂ : DY.TrWire.EncodingVariation)
    (hsh : (gamma' interpretation₁ S₁ g₁ (DY.TrWire.trWireMsg v₁ rk₁ c₁ pc₁ ct₁ pq₁ ev₁)).shape =
      (gamma' interpretation₂ S₂ g₂ (DY.TrWire.trWireMsg v₂ rk₂ c₂ pc₂ ct₂ pq₂ ev₂)).shape) :
    g₁.addr (DY.TrWire.trWireMsg v₁ rk₁ c₁ pc₁ ct₁ pq₁ ev₁) =
      g₂.addr (DY.TrWire.trWireMsg v₂ rk₂ c₂ pc₂ ct₂ pq₂ ev₂) ∧
    v₁ = v₂ ∧
    (gamma' interpretation₁ S₁ g₁ rk₁).shape = (gamma' interpretation₂ S₂ g₂ rk₂).shape ∧
    c₁ = c₂ ∧ pc₁ = pc₂ ∧
    (gamma' interpretation₁ S₁ g₁ ct₁).shape = (gamma' interpretation₂ S₂ g₂ ct₂).shape ∧
    (gamma' interpretation₁ S₁ g₁ pq₁).shape = (gamma' interpretation₂ S₂ g₂ pq₂).shape ∧
    ev₁ = ev₂ := by
  change (gamma' interpretation₁ S₁ g₁
      ((⟨v₁, rk₁, c₁, pc₁, ct₁, pq₁, ev₁⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack)).shape =
    (gamma' interpretation₂ S₂ g₂
      ((⟨v₂, rk₂, c₂, pc₂, ct₂, pq₂, ev₂⟩ : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack)).shape at hsh
  unfold gamma' at hsh
  rw [DY.Bytes.rec_eq (concretizeTrWire g₁) (concretizeAll interpretation₁ S₁ g₁),
      DY.Bytes.rec_eq (concretizeTrWire g₂) (concretizeAll interpretation₂ S₂ g₂)] at hsh
  obtain ⟨hv, hrk, hc, hpc, hct, hpq, hev_addr⟩ := trWireMsg_injective hsh
  have hfields := congrArg DY.TrWire.EncodingVariation.fields hev_addr
  injection hfields with hhead htail
  injection hhead with _ hpb _ _
  injection hpb with haddr
  have hev : ev₁ = ev₂ := by
    cases ev₁; cases ev₂
    dsimp only at hev_addr htail
    injection hev_addr with h1 h2 h3 h4 _
    subst h1 h2 h3 h4 htail
    rfl
  exact ⟨haddr, hv, hrk, hc, hpc, hct, hpq, hev⟩

abbrev trWire_shape_eq_imp_addr_eq := @trWireMsg_shape_eq_imp_addr_eq

/-! ## Universal Shape-to-Value Determination -/

private structure EvalG where
  val : HwBytes

private def liftPF {SubF : Type → Type} [SubBytesFunctor SubF]
    (pf : DY.Bytes.PartialFunction SubF ConcretizedTerm) :
    DY.Bytes.PartialFunction SubF EvalG :=
  fun x rec =>
    { val := (pf x (fun y hy => { bytes := (rec y hy).val, shape := y, memo := [] })).bytes }

private def evalTrWire0 : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF EvalG :=
  fun x rec =>
    let rk := rec x.senderRatchetKey (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
    let ct := rec x.ciphertext (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
    let pq := rec x.pqRatchet (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
    match x.encodingVariation.fields with
    | .extra 6 (.bytes addr) 0 0 :: rest =>
      { val := trWireBytes addr { x.encodingVariation with fields := rest }
          { version := x.version.toNat, ratchetKey := rk.val, counter := x.counter.toNat,
            previousCounter := x.previousCounter.toNat, ciphertext := ct.val } pq.val }
    | _ => { val := [] }

private def evalAll (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DY.Bytes.Function EvalG :=
  combine fun
    | 0 => liftPF (concretizeRandom g)
    | 1 => combine fun (0 : Fin 1) => liftPF concretizeLit
    | 2 => combine fun (0 : Fin 1) => liftPF concretizeConcat
    | 3 => combine fun | (0 : Fin 2) => liftPF (concretizeDhPk i) | 1 => liftPF (concretizeDh i)
    | 4 => combine fun (0 : Fin 1) => liftPF (concretizeKdf i)
    | 5 => combine fun (0 : Fin 1) => liftPF (concretizeSym i)
    | 6 => combine fun (0 : Fin 1) => liftPF concretizeTrunc
    | 7 => combine fun (0 : Fin 1) => liftPF (concretizeVariant i)
    | 8 => combine fun
        | (0 : Fin 4) => liftPF (concretizeKemPk S)
        | 1 => liftPF (concretizeKemEncap i)
        | 2 => liftPF (concretizeKemSS i S)
        | 3 => liftPF (concretizeKemRej S)
    | 9 => combine fun | (0 : Fin 2) => liftPF (concretizeVk S) | 1 => liftPF (concretizeSign S)
    | 10 => combine fun
        | (0 : Fin 7) => liftPF (concretizeSpqrInit S)
        | 1 => liftPF (concretizeSpqrSendState S)
        | 2 => liftPF (concretizeSpqrSendKey S)
        | 3 => liftPF (concretizeSpqrSendMsg S)
        | 4 => liftPF (concretizeSpqrRecvState S)
        | 5 => liftPF (concretizeSpqrRecvKey S)
        | 6 => liftPF (concretizeSpqrChainKey S)
    | 11 => combine fun (0 : Fin 1) => evalTrWire0

private def evalShape (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (b : DY.Bytes) : EvalG :=
  b.rec (evalAll i S g)

section EvalShapeProofs
variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

local macro "mk_sub_eval" : term =>
  `(@DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => by simp only [evalAll, combine_eq]; rfl⟩)

unseal DY.Bytes in
private theorem eval_rec_eq {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (gF : DY.Bytes.PartialFunction SubF EvalG) (hsub : DY.Bytes.SubFunction gF (evalAll i S g))
    (x : SubF DY.Bytes) :
    (BytesView.pack x).rec (evalAll i S g) = gF x (fun y _ => y.rec (evalAll i S g)) :=
  DY.Bytes.rec_eq gF (evalAll i S g) x

unseal DY.Bytes in
private theorem evalShape_litOf (bs : HwBytes) : (evalShape i S g (litOf bs)).val = bs := by
  have h1 := RecvRep.gamma_litOf i S g bs
  change ((({ lit := _ } : DY.Literal.Literal.SubF DY.Bytes).pack).rec (evalAll i S g)).val = bs
  change ((({ lit := _ } : DY.Literal.Literal.SubF DY.Bytes).pack).rec (concretizeAll i S g)).bytes = bs at h1
  rw [eval_rec_eq i S g (liftPF concretizeLit) mk_sub_eval]
  rw [DY.Bytes.rec_eq concretizeLit (concretizeAll i S g)] at h1
  exact h1

unseal DY.Bytes in
private theorem pfd_eval_leaf
    {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (gF : DY.Bytes.PartialFunction SubF ConcretizedTerm) [DY.Bytes.SubFunction gF (concretizeAll i S g)]
    (hleaf : ∀ (x : SubF DY.Bytes)
      (rec : ∀ y : DY.Bytes, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x → ConcretizedTerm),
      (gF x rec).shape = litOf (gF x rec).bytes) :
    PartialFunDep SubF (g := DY.BytesF)
      (fun u => (evalShape i S g (gamma' i S g u).shape).val = (gamma' i S g u).bytes) := by
  intro x _
  rw [← DY.BytesView.pack_eq_container_pack x]
  change (evalShape i S g ((BytesView.pack x).rec (concretizeAll i S g)).shape).val =
    ((BytesView.pack x).rec (concretizeAll i S g)).bytes
  rw [DY.Bytes.rec_eq gF (concretizeAll i S g) x, hleaf x _, evalShape_litOf]

unseal DY.Bytes in
private theorem pfd_eval_step
    {SubF : Type → Type} [SubBytesFunctor SubF] [BytesFunctor.Has SubF]
    (gF : DY.Bytes.PartialFunction SubF ConcretizedTerm) [DY.Bytes.SubFunction gF (concretizeAll i S g)]
    (hstep : ∀ (x : SubF DY.Bytes)
      (_ih : ∀ y : DY.Bytes, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x →
        (evalShape i S g (gamma' i S g y).shape).val = (gamma' i S g y).bytes),
      (evalShape i S g (gF x (fun y _ => gamma' i S g y)).shape).val =
        (gF x (fun y _ => gamma' i S g y)).bytes) :
    PartialFunDep SubF (g := DY.BytesF)
      (fun u => (evalShape i S g (gamma' i S g u).shape).val = (gamma' i S g u).bytes) := by
  intro x ih
  rw [← DY.BytesView.pack_eq_container_pack x]
  change (evalShape i S g ((BytesView.pack x).rec (concretizeAll i S g)).shape).val =
    ((BytesView.pack x).rec (concretizeAll i S g)).bytes
  rw [DY.Bytes.rec_eq gF (concretizeAll i S g) x]
  exact hstep x ih

local macro "eval_node" f:term "," pf:term "," hs:term,* : tactic =>
  `(tactic| (
    dsimp only [$f:term, node]
    unfold evalShape at *
    rw [eval_rec_eq _ _ _ (liftPF $pf) mk_sub_eval]
    dsimp only [liftPF, $f:term, node]
    rw [$[$hs:term],*]))

local macro "eval_kem32" f:term "," pf:term "," h1:term "," h2:term : tactic =>
  `(tactic| (
    dsimp only [$f:term]
    split
    · next h32 =>
      dsimp only [node]; unfold evalShape at *
      rw [eval_rec_eq _ _ _ (liftPF $pf) mk_sub_eval]
      simp only [liftPF, $f:term, $h1:term, $h2:term, h32, ↓reduceIte, node]
    · dsimp only [opaqueNode]; exact evalShape_litOf _ _ _ _))

unseal DY.Bytes in
private theorem evalShape_shape (u : DY.Bytes) :
    (evalShape i S g (gamma' i S g u).shape).val = gamma i S g u := by
  change (evalShape i S g (gamma' i S g u).shape).val = (gamma' i S g u).bytes
  refine bytes_rec_composed _
    (pfd_eval_step i S g (concretizeRandom g) fun x _ => by
      dsimp only [concretizeRandom]; split
      · exact evalShape_litOf i S g []
      · next h0 =>
        dsimp only [node]; unfold evalShape
        rw [eval_rec_eq i S g (liftPF (concretizeRandom g)) mk_sub_eval x]
        simp only [liftPF, concretizeRandom, h0, ↓reduceIte, node])
    (pfd_eval_step i S g concretizeLit fun x _ => by
      dsimp only [concretizeLit, node]; unfold evalShape
      rw [eval_rec_eq i S g (liftPF concretizeLit) mk_sub_eval x]; rfl)
    (pfd_eval_step i S g concretizeConcat fun x ih => by
      have h1 := ih x.lhs (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      have h2 := ih x.rhs (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeConcat, concretizeConcat, h1, h2)
    (pfd_eval_step i S g (concretizeDhPk i) fun x ih => by
      have h1 := ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeDhPk, (concretizeDhPk i), h1)
    (pfd_eval_step i S g (concretizeDh i) fun x ih => by
      have h1 := ih x.pk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      have h2 := ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeDh, (concretizeDh i), h1, h2)
    (pfd_eval_step i S g (concretizeKdf i) fun x ih => by
      have h1 := ih x.salt (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      have h2 := ih x.ikm (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeKdf, (concretizeKdf i), h1, h2)
    (pfd_eval_step i S g (concretizeSym i) fun x ih => by
      have h1 := ih x.key (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
      have h2 := ih x.iv (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
      have h3 := ih x.msg (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeSym, (concretizeSym i), h1, h2, h3)
    (pfd_eval_step i S g concretizeTrunc fun x ih => by
      have h1 := ih x.input (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeTrunc, concretizeTrunc, h1)
    (pfd_eval_step i S g (concretizeVariant i) fun x ih => by
      have h1 := ih x.key (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeVariant, (concretizeVariant i), h1)
    (pfd_eval_leaf i S g (concretizeKemPk S) fun _ _ => rfl)
    (pfd_eval_step i S g (concretizeKemEncap i) fun x ih => by
      have h1 := ih x.pk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      have h2 := ih x.entropy (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_kem32 concretizeKemEncap, (concretizeKemEncap i), h1, h2)
    (pfd_eval_step i S g (concretizeKemSS i S) fun x ih => by
      have h1 := ih x.pk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      have h2 := ih x.entropy (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_kem32 concretizeKemSS, (concretizeKemSS i S), h1, h2)
    (pfd_eval_step i S g (concretizeKemRej S) fun x ih => by
      have h1 := ih x.sk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      have h2 := ih x.cipher (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      eval_node concretizeKemRej, (concretizeKemRej S), h1, h2)
    (pfd_eval_leaf i S g (concretizeVk S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSign S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSpqrInit S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSpqrSendState S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSpqrSendKey S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSpqrSendMsg S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSpqrRecvState S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSpqrRecvKey S) fun _ _ => rfl)
    (pfd_eval_leaf i S g (concretizeSpqrChainKey S) fun _ _ => rfl)
    (pfd_eval_step i S g (concretizeTrWire g) fun x ih => by
      rcases x with ⟨ver, rk, ctr, pctr, ct, pq, ⟨vln, rktb, ch, pch, flds⟩⟩
      have h1 := ih rk (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
      have h2 := ih ct (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
      have h3 := ih pq (by simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      dsimp only [concretizeTrWire, node]; unfold evalShape at h1 h2 h3 ⊢
      rw [eval_rec_eq i S g evalTrWire0 mk_sub_eval]
      simp only [evalTrWire0]; rw [h1, h2, h3])
    u

end EvalShapeProofs

/-- Any two `DY.Bytes` terms with equal `.shape` under `gamma'` have equal `gamma` bytes. -/
theorem gamma_eq_of_shape_eq (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (u₁ u₂ : DY.Bytes) (hsh : (gamma' i S g u₁).shape = (gamma' i S g u₂).shape) :
    gamma i S g u₁ = gamma i S g u₂ := by
  rw [← evalShape_shape i S g u₁, ← evalShape_shape i S g u₂, hsh]

end Symbolic.Swarm.CREF.TR.G1
