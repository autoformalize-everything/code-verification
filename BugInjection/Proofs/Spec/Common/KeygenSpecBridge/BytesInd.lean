/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Composed `DY.Bytes` Recursion, Induction, Constructor Index, Depth, and Zero-Byte Tagging

Shared structural machinery used across `KeygenSpecBridge`:
1. `composedBytes_ind`: exhaustive 23-constructor structural induction over `DY.Libsignal.Composed`;
2. `ComposedRecSpec` / `composedRec` (+ `ComposedPredSpec` / `ComposedHomSpec`): single reusable
   23-constructor recursion builder eliminating per-function `SubFunction` / `combine` boilerplate;
3. `ctorIdx` & `ctorIdx_inv`: constructor-tag classifier and `view?` inversion across all 23 forms;
4. `termDepth`: positive structural depth (`≥ 1`) on `DY.Bytes`;
5. `zeroPad`, `zeroList`, `zeroTree`, and `tagTerm`: injective zero-byte encodings.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics gamma gamma' litOf ofByteArray)

/-! ## 1. Exhaustive 23-Constructor Structural Induction on `DY.Bytes` -/

section IndProof
unseal DY.Bytes

private theorem container_pack_eq_top {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F] (v : F DY.Bytes) :
    DY.ALaCarte.Container.pack DY.BytesF
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) v) =
      DY.ALaCarte.Container.pack F v := by
  have h1 := DY.ALaCarte.Container.view_pack_cross F DY.BytesF v
  have h2 := DY.ALaCarte.Container.pack_view DY.BytesF (DY.ALaCarte.Container.pack F v)
  rw [h1] at h2
  exact h2

/-- Exhaustive 23-constructor structural induction over composed `DY.Bytes`. -/
theorem composedBytes_ind {P : DY.Bytes → Prop}
    (hRand : ∀ x : DY.Random.Random DY.Bytes, P x.pack)
    (hLit : ∀ x : DY.Literal.Literal.SubF DY.Bytes, P x.pack)
    (hConcat : ∀ x : DY.Concat.Concat.SubF DY.Bytes, P x.lhs → P x.rhs → P x.pack)
    (hDhPk : ∀ x : DY.DiffieHellman.DhPk.SubF DY.Bytes, P x.sk → P x.pack)
    (hDh : ∀ x : DY.DiffieHellman.Dh.SubF DY.Bytes, P x.pk → P x.sk → P x.pack)
    (hKdf : ∀ x : DY.KdfExtract.KdfExtract.SubF DY.Bytes, P x.salt → P x.ikm → P x.pack)
    (hSym : ∀ x : DY.SymEnc.Enc.SubF DY.Bytes, P x.key → P x.iv → P x.msg → P x.pack)
    (hTrunc : ∀ x : DY.Trunc.Trunc8.SubF DY.Bytes, P x.input → P x.pack)
    (hVar : ∀ x : DY.X25519.Variant.SubF DY.Bytes, P x.key → P x.pack)
    (hKemPk : ∀ x : DY.PQKem.Pk.SubF DY.Bytes, P x.sk → P x.pack)
    (hKemEncap : ∀ x : DY.PQKem.Encap.SubF DY.Bytes, P x.pk → P x.entropy → P x.pack)
    (hKemSS : ∀ x : DY.PQKem.SharedSecret.SubF DY.Bytes, P x.pk → P x.entropy → P x.pack)
    (hKemRej : ∀ x : DY.PQKem.RejKey.SubF DY.Bytes, P x.sk → P x.cipher → P x.pack)
    (hVk : ∀ x : DY.Signature.Vk.SubF DY.Bytes, P x.sk → P x.pack)
    (hSign : ∀ x : DY.Signature.Sign.SubF DY.Bytes, P x.sk → P x.nonce → P x.msg → P x.pack)
    (hSpqrInit : ∀ x : DY.Spqr.InitState.SubF DY.Bytes, P x.authKey → P x.params → P x.pack)
    (hSpqrSendSt : ∀ x : DY.Spqr.SendState.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrSendKey : ∀ x : DY.Spqr.SendKey.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrSendMsg : ∀ x : DY.Spqr.SendMsg.SubF DY.Bytes, P x.st → P x.coins → P x.pack)
    (hSpqrRecvSt : ∀ x : DY.Spqr.RecvState.SubF DY.Bytes, P x.st → P x.msg → P x.pack)
    (hSpqrRecvKey : ∀ x : DY.Spqr.RecvKey.SubF DY.Bytes, P x.st → P x.msg → P x.pack)
    (hSpqrChainKey : ∀ x : DY.Spqr.ChainKey.SubF DY.Bytes,
      P x.authKey → P x.params → P x.idx → P x.pack)
    (hTrWire : ∀ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      P x.senderRatchetKey → P x.ciphertext → P x.pqRatchet → P x.pack)
    (t : DY.Bytes) : P t := by
  let wrap (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
      (f : DY.ALaCarte.Container.PartialFunDep F P) (v : F DY.Bytes)
      (ih : ∀ y, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf v → P y) :
      P (DY.ALaCarte.Container.pack DY.BytesF
        (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) v)) :=
    (container_pack_eq_top (F := F) v).symm ▸ f v ih
  let w0 (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
      (h : ∀ x : F DY.Bytes, P (DY.BytesView.pack x)) (v : F DY.Bytes)
      (ih : ∀ y, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf v → P y) :=
    wrap F (fun x _ => DY.BytesView.pack_eq_container_pack x ▸ h x) v ih
  let w1 (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
      (f1 : F DY.Bytes → DY.Bytes) (h : ∀ x : F DY.Bytes, P (f1 x) → P (DY.BytesView.pack x))
      (v : F DY.Bytes) (ih : ∀ y, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf v → P y)
      (h1 : ∀ x : F DY.Bytes, sizeOf (f1 x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
        intro x; simp [DY.ALaCarte.FunctorSizeOf.sizeOf]) :=
    wrap F (fun x ih => DY.BytesView.pack_eq_container_pack x ▸ h x (ih (f1 x) (h1 x))) v ih
  let w2 (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
      (f1 f2 : F DY.Bytes → DY.Bytes)
      (h : ∀ x : F DY.Bytes, P (f1 x) → P (f2 x) → P (DY.BytesView.pack x))
      (v : F DY.Bytes) (ih : ∀ y, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf v → P y)
      (h1 : ∀ x : F DY.Bytes, sizeOf (f1 x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
        intro x; simp [DY.ALaCarte.FunctorSizeOf.sizeOf])
      (h2 : ∀ x : F DY.Bytes, sizeOf (f2 x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
        intro x; simp [DY.ALaCarte.FunctorSizeOf.sizeOf]) :=
    wrap F (fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      h x (ih (f1 x) (h1 x)) (ih (f2 x) (h2 x))) v ih
  let w3 (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
      (f1 f2 f3 : F DY.Bytes → DY.Bytes)
      (h : ∀ x : F DY.Bytes, P (f1 x) → P (f2 x) → P (f3 x) → P (DY.BytesView.pack x))
      (v : F DY.Bytes) (ih : ∀ y, sizeOf y ≤ DY.ALaCarte.FunctorSizeOf.sizeOf v → P y)
      (h1 : ∀ x : F DY.Bytes, sizeOf (f1 x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
        intro x; simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
      (h2 : ∀ x : F DY.Bytes, sizeOf (f2 x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
        intro x; simp [DY.ALaCarte.FunctorSizeOf.sizeOf]; omega)
      (h3 : ∀ x : F DY.Bytes, sizeOf (f3 x) ≤ DY.ALaCarte.FunctorSizeOf.sizeOf x := by
        intro x; simp [DY.ALaCarte.FunctorSizeOf.sizeOf]) :=
    wrap F (fun x ih => DY.BytesView.pack_eq_container_pack x ▸
      h x (ih (f1 x) (h1 x)) (ih (f2 x) (h2 x)) (ih (f3 x) (h3 x))) v ih
  let pAll : DY.ALaCarte.Container.PartialFunDep DY.BytesF P := fun x ih =>
    match x with
    | ⟨⟨0, _⟩, v⟩ => w0 DY.Random.Random hRand v ih
    | ⟨⟨1, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w0 DY.Literal.Literal.SubF hLit v ih
    | ⟨⟨2, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w2 DY.Concat.Concat.SubF (·.lhs) (·.rhs) hConcat v ih
    | ⟨⟨3, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w1 DY.DiffieHellman.DhPk.SubF (·.sk) hDhPk v ih
    | ⟨⟨3, _⟩, ⟨⟨1, _⟩, v⟩⟩ => w2 DY.DiffieHellman.Dh.SubF (·.pk) (·.sk) hDh v ih
    | ⟨⟨4, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w2 DY.KdfExtract.KdfExtract.SubF (·.salt) (·.ikm) hKdf v ih
    | ⟨⟨5, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w3 DY.SymEnc.Enc.SubF (·.key) (·.iv) (·.msg) hSym v ih
    | ⟨⟨6, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w1 DY.Trunc.Trunc8.SubF (·.input) hTrunc v ih
    | ⟨⟨7, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w1 DY.X25519.Variant.SubF (·.key) hVar v ih
    | ⟨⟨8, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w1 DY.PQKem.Pk.SubF (·.sk) hKemPk v ih
    | ⟨⟨8, _⟩, ⟨⟨1, _⟩, v⟩⟩ => w2 DY.PQKem.Encap.SubF (·.pk) (·.entropy) hKemEncap v ih
    | ⟨⟨8, _⟩, ⟨⟨2, _⟩, v⟩⟩ => w2 DY.PQKem.SharedSecret.SubF (·.pk) (·.entropy) hKemSS v ih
    | ⟨⟨8, _⟩, ⟨⟨3, _⟩, v⟩⟩ => w2 DY.PQKem.RejKey.SubF (·.sk) (·.cipher) hKemRej v ih
    | ⟨⟨9, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w1 DY.Signature.Vk.SubF (·.sk) hVk v ih
    | ⟨⟨9, _⟩, ⟨⟨1, _⟩, v⟩⟩ => w3 DY.Signature.Sign.SubF (·.sk) (·.nonce) (·.msg) hSign v ih
    | ⟨⟨10, _⟩, ⟨⟨0, _⟩, v⟩⟩ => w2 DY.Spqr.InitState.SubF (·.authKey) (·.params) hSpqrInit v ih
    | ⟨⟨10, _⟩, ⟨⟨1, _⟩, v⟩⟩ => w2 DY.Spqr.SendState.SubF (·.st) (·.coins) hSpqrSendSt v ih
    | ⟨⟨10, _⟩, ⟨⟨2, _⟩, v⟩⟩ => w2 DY.Spqr.SendKey.SubF (·.st) (·.coins) hSpqrSendKey v ih
    | ⟨⟨10, _⟩, ⟨⟨3, _⟩, v⟩⟩ => w2 DY.Spqr.SendMsg.SubF (·.st) (·.coins) hSpqrSendMsg v ih
    | ⟨⟨10, _⟩, ⟨⟨4, _⟩, v⟩⟩ => w2 DY.Spqr.RecvState.SubF (·.st) (·.msg) hSpqrRecvSt v ih
    | ⟨⟨10, _⟩, ⟨⟨5, _⟩, v⟩⟩ => w2 DY.Spqr.RecvKey.SubF (·.st) (·.msg) hSpqrRecvKey v ih
    | ⟨⟨10, _⟩, ⟨⟨6, _⟩, v⟩⟩ =>
      w3 DY.Spqr.ChainKey.SubF (·.authKey) (·.params) (·.idx) hSpqrChainKey v ih
    | ⟨⟨11, _⟩, ⟨⟨0, _⟩, v⟩⟩ =>
      w3 DY.TrWire.TrWireMsg.SubF (·.senderRatchetKey) (·.ciphertext) (·.pqRatchet) hTrWire v ih
  exact DY.ALaCarte.Container.rec (motive := P) pAll t

end IndProof

/-! ## 2. Generic 23-Constructor Recursion Builder (`ComposedRecSpec`, `ComposedPredSpec`, `ComposedHomSpec`) -/

/-- Specification of a 23-constructor structural recursion over composed `DY.Bytes`. -/
structure ComposedRecSpec (α : Type) where
  onRand : DY.Bytes.PartialFunction DY.Random.Random α
  onLit : DY.Bytes.PartialFunction DY.Literal.Literal.SubF α
  onConcat : DY.Bytes.PartialFunction DY.Concat.Concat.SubF α
  onDhPk : DY.Bytes.PartialFunction DY.DiffieHellman.DhPk.SubF α
  onDh : DY.Bytes.PartialFunction DY.DiffieHellman.Dh.SubF α
  onKdf : DY.Bytes.PartialFunction DY.KdfExtract.KdfExtract.SubF α
  onSym : DY.Bytes.PartialFunction DY.SymEnc.Enc.SubF α
  onTrunc : DY.Bytes.PartialFunction DY.Trunc.Trunc8.SubF α
  onVar : DY.Bytes.PartialFunction DY.X25519.Variant.SubF α
  onKemPk : DY.Bytes.PartialFunction DY.PQKem.Pk.SubF α
  onKemEncap : DY.Bytes.PartialFunction DY.PQKem.Encap.SubF α
  onKemSS : DY.Bytes.PartialFunction DY.PQKem.SharedSecret.SubF α
  onKemRej : DY.Bytes.PartialFunction DY.PQKem.RejKey.SubF α
  onVk : DY.Bytes.PartialFunction DY.Signature.Vk.SubF α
  onSign : DY.Bytes.PartialFunction DY.Signature.Sign.SubF α
  onSpqrInit : DY.Bytes.PartialFunction DY.Spqr.InitState.SubF α
  onSpqrSendSt : DY.Bytes.PartialFunction DY.Spqr.SendState.SubF α
  onSpqrSendKey : DY.Bytes.PartialFunction DY.Spqr.SendKey.SubF α
  onSpqrSendMsg : DY.Bytes.PartialFunction DY.Spqr.SendMsg.SubF α
  onSpqrRecvSt : DY.Bytes.PartialFunction DY.Spqr.RecvState.SubF α
  onSpqrRecvKey : DY.Bytes.PartialFunction DY.Spqr.RecvKey.SubF α
  onSpqrChainKey : DY.Bytes.PartialFunction DY.Spqr.ChainKey.SubF α
  onTrWire : DY.Bytes.PartialFunction DY.TrWire.TrWireMsg.SubF α

private abbrev crLit {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.Literal.SubF.internal id) α
  | 0 => s.onLit
private abbrev crConcat {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.Concat.SubF.internal id) α
  | 0 => s.onConcat
private abbrev crDh {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.DiffieHellman.SubF.internal id) α
  | 0 => s.onDhPk | 1 => s.onDh
private abbrev crKdf {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.KdfExtract.SubF.internal id) α
  | 0 => s.onKdf
private abbrev crSym {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.SymEnc.SubF.internal id) α
  | 0 => s.onSym
private abbrev crTrunc {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.Trunc.SubF.internal id) α
  | 0 => s.onTrunc
private abbrev crVar {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.X25519.SubF.internal id) α
  | 0 => s.onVar
private abbrev crKem {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 4) → DY.Bytes.PartialFunction (DY.PQKem.SubF.internal id) α
  | 0 => s.onKemPk | 1 => s.onKemEncap | 2 => s.onKemSS | 3 => s.onKemRej
private abbrev crSig {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 2) → DY.Bytes.PartialFunction (DY.Signature.SubF.internal id) α
  | 0 => s.onVk | 1 => s.onSign
private abbrev crSpqr {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 7) → DY.Bytes.PartialFunction (DY.Spqr.SubF.internal id) α
  | 0 => s.onSpqrInit | 1 => s.onSpqrSendSt | 2 => s.onSpqrSendKey
  | 3 => s.onSpqrSendMsg | 4 => s.onSpqrRecvSt | 5 => s.onSpqrRecvKey
  | 6 => s.onSpqrChainKey
private abbrev crTrWire {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 1) → DY.Bytes.PartialFunction (DY.TrWire.SubF.internal id) α
  | 0 => s.onTrWire

private abbrev crAll {α : Type} (s : ComposedRecSpec α) :
    (id : Fin 12) → DY.Bytes.PartialFunction (DY.Libsignal.Composed.SubF.internal id) α
  | 0 => s.onRand
  | 1 => DY.Bytes.PartialFunction.combine (crLit s)
  | 2 => DY.Bytes.PartialFunction.combine (crConcat s)
  | 3 => DY.Bytes.PartialFunction.combine (crDh s)
  | 4 => DY.Bytes.PartialFunction.combine (crKdf s)
  | 5 => DY.Bytes.PartialFunction.combine (crSym s)
  | 6 => DY.Bytes.PartialFunction.combine (crTrunc s)
  | 7 => DY.Bytes.PartialFunction.combine (crVar s)
  | 8 => DY.Bytes.PartialFunction.combine (crKem s)
  | 9 => DY.Bytes.PartialFunction.combine (crSig s)
  | 10 => DY.Bytes.PartialFunction.combine (crSpqr s)
  | 11 => DY.Bytes.PartialFunction.combine (crTrWire s)

private abbrev composedRecFn {α : Type} (s : ComposedRecSpec α) : DY.Bytes.Function α :=
  DY.Bytes.PartialFunction.combine (crAll s)

/-- Evaluates a `ComposedRecSpec` on a composed `DY.Bytes` term. -/
def composedRec {α : Type} (s : ComposedRecSpec α) (t : DY.Bytes) : α :=
  t.rec (composedRecFn s)

section ComposedRecUnfold
unseal DY.Bytes

private theorem rec_eq_composedRec {α : Type} (s : ComposedRecSpec α)
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F α) (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (composedRecFn s) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [composedRecFn, crAll, crLit, crConcat, crDh, crKdf,
        crSym, crTrunc, crVar, crKem, crSig, crSpqr, crTrWire,
        DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    composedRec s (DY.BytesView.pack x) = pf x (fun y _ => composedRec s y) :=
  @DY.Bytes.rec_eq _ F _ _ α pf (composedRecFn s) hsub x

theorem pack_concat (x : DY.Concat.Concat.SubF DY.Bytes) :
    x.pack = DY.Concat.concat x.lhs x.rhs := rfl
theorem pack_dhPk (x : DY.DiffieHellman.DhPk.SubF DY.Bytes) :
    x.pack = DY.DiffieHellman.dhPk x.sk := rfl
theorem pack_kdf (x : DY.KdfExtract.KdfExtract.SubF DY.Bytes) :
    x.pack = DY.KdfExtract.kdfExtract x.salt x.ikm := rfl
theorem pack_sym (x : DY.SymEnc.Enc.SubF DY.Bytes) :
    x.pack = DY.SymEnc.symEnc x.key x.iv x.msg := rfl
theorem pack_trunc (x : DY.Trunc.Trunc8.SubF DY.Bytes) :
    x.pack = DY.Trunc.trunc8 x.input := rfl
theorem pack_kemPk (x : DY.PQKem.Pk.SubF DY.Bytes) :
    x.pack = DY.PQKem.kemPk x.sk := rfl
theorem pack_vk (x : DY.Signature.Vk.SubF DY.Bytes) :
    x.pack = DY.Signature.vk x.sk := rfl

local macro "def_crec_pack " n:ident "(" ty:term ")" f:ident : command => `(
  theorem $n {α : Type} (s : ComposedRecSpec α) (x : $ty) :
      composedRec s x.pack = s.$f x (fun y _ => composedRec s y) :=
    rec_eq_composedRec s s.$f x)

def_crec_pack composedRec_rand (DY.Random.Random DY.Bytes) onRand
def_crec_pack composedRec_lit (DY.Literal.Literal.SubF DY.Bytes) onLit
theorem composedRec_concat {α : Type} (s : ComposedRecSpec α) (l r : DY.Bytes) :
    composedRec s (DY.Concat.concat l r) =
      s.onConcat { lhs := l, rhs := r } (fun y _ => composedRec s y) :=
  rec_eq_composedRec s s.onConcat { lhs := l, rhs := r }
theorem composedRec_dhPk {α : Type} (s : ComposedRecSpec α) (k : DY.Bytes) :
    composedRec s (DY.DiffieHellman.dhPk k) =
      s.onDhPk { sk := k } (fun y _ => composedRec s y) :=
  rec_eq_composedRec s s.onDhPk { sk := k }
def_crec_pack composedRec_dh_pack (DY.DiffieHellman.Dh.SubF DY.Bytes) onDh
theorem composedRec_kdf {α : Type} (s : ComposedRecSpec α) (a b : DY.Bytes) :
    composedRec s (DY.KdfExtract.kdfExtract a b) =
      s.onKdf { salt := a, ikm := b } (fun y _ => composedRec s y) :=
  rec_eq_composedRec s s.onKdf { salt := a, ikm := b }
theorem composedRec_sym {α : Type} (s : ComposedRecSpec α) (k i m : DY.Bytes) :
    composedRec s (DY.SymEnc.symEnc k i m) =
      s.onSym { key := k, iv := i, msg := m } (fun y _ => composedRec s y) :=
  rec_eq_composedRec s s.onSym { key := k, iv := i, msg := m }
theorem composedRec_trunc {α : Type} (s : ComposedRecSpec α) (a : DY.Bytes) :
    composedRec s (DY.Trunc.trunc8 a) =
      s.onTrunc { input := a } (fun y _ => composedRec s y) :=
  rec_eq_composedRec s s.onTrunc { input := a }
def_crec_pack composedRec_var (DY.X25519.Variant.SubF DY.Bytes) onVar
theorem composedRec_kemPk {α : Type} (s : ComposedRecSpec α) (k : DY.Bytes) :
    composedRec s (DY.PQKem.kemPk k) =
      s.onKemPk { sk := k } (fun y _ => composedRec s y) :=
  rec_eq_composedRec s s.onKemPk { sk := k }
def_crec_pack composedRec_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) onKemEncap
def_crec_pack composedRec_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) onKemSS
def_crec_pack composedRec_kemRej (DY.PQKem.RejKey.SubF DY.Bytes) onKemRej
theorem composedRec_vk {α : Type} (s : ComposedRecSpec α) (k : DY.Bytes) :
    composedRec s (DY.Signature.vk k) =
      s.onVk { sk := k } (fun y _ => composedRec s y) :=
  rec_eq_composedRec s s.onVk { sk := k }
def_crec_pack composedRec_sign (DY.Signature.Sign.SubF DY.Bytes) onSign
def_crec_pack composedRec_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) onSpqrInit
def_crec_pack composedRec_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) onSpqrSendSt
def_crec_pack composedRec_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) onSpqrSendKey
def_crec_pack composedRec_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) onSpqrSendMsg
def_crec_pack composedRec_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) onSpqrRecvSt
def_crec_pack composedRec_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) onSpqrRecvKey
def_crec_pack composedRec_spqrChainKey (DY.Spqr.ChainKey.SubF DY.Bytes) onSpqrChainKey
def_crec_pack composedRec_trWire (DY.TrWire.TrWireMsg.SubF DY.Bytes) onTrWire

end ComposedRecUnfold

/-- Predicate specification defaulting every constructor to structural conjunction of children. -/
structure ComposedPredSpec extends ComposedRecSpec Prop where
  onRand := fun _ _ => True
  onLit := fun _ _ => True
  onConcat := fun x rec => rec x.lhs ∧ rec x.rhs
  onDhPk := fun x rec => rec x.sk
  onDh := fun x rec => rec x.pk ∧ rec x.sk
  onKdf := fun x rec => rec x.salt ∧ rec x.ikm
  onSym := fun x rec => rec x.key ∧ rec x.iv ∧ rec x.msg
  onTrunc := fun x rec => rec x.input
  onVar := fun x rec => rec x.key
  onKemPk := fun x rec => rec x.sk
  onKemEncap := fun x rec => rec x.pk ∧ rec x.entropy
  onKemSS := fun x rec => rec x.pk ∧ rec x.entropy
  onKemRej := fun x rec => rec x.sk ∧ rec x.cipher
  onVk := fun x rec => rec x.sk
  onSign := fun x rec => rec x.sk ∧ rec x.nonce ∧ rec x.msg
  onSpqrInit := fun x rec => rec x.authKey ∧ rec x.params
  onSpqrSendSt := fun x rec => rec x.st ∧ rec x.coins
  onSpqrSendKey := fun x rec => rec x.st ∧ rec x.coins
  onSpqrSendMsg := fun x rec => rec x.st ∧ rec x.coins
  onSpqrRecvSt := fun x rec => rec x.st ∧ rec x.msg
  onSpqrRecvKey := fun x rec => rec x.st ∧ rec x.msg
  onSpqrChainKey := fun x rec => rec x.authKey ∧ rec x.params ∧ rec x.idx
  onTrWire := fun x rec => rec x.senderRatchetKey ∧ rec x.ciphertext ∧ rec x.pqRatchet

@[expose] def composedPred (s : ComposedPredSpec) (t : DY.Bytes) : Prop :=
  composedRec s.toComposedRecSpec t

/-- Homomorphism specification defaulting every constructor to structural reconstruction. -/
structure ComposedHomSpec extends ComposedRecSpec DY.Bytes where
  onRand := fun x _ => x.pack
  onLit := fun x _ => x.pack
  onConcat := fun x rec => DY.Concat.concat (rec x.lhs) (rec x.rhs)
  onDhPk := fun x rec => DY.DiffieHellman.dhPk (rec x.sk)
  onDh := fun x rec => DY.DiffieHellman.dh (rec x.pk) (rec x.sk)
  onKdf := fun x rec => DY.KdfExtract.kdfExtract (rec x.salt) (rec x.ikm)
  onSym := fun x rec => DY.SymEnc.symEnc (rec x.key) (rec x.iv) (rec x.msg)
  onTrunc := fun x rec => DY.Trunc.trunc8 (rec x.input)
  onVar := fun x rec => ({ x with key := rec x.key } : DY.X25519.Variant.SubF DY.Bytes).pack
  onKemPk := fun x rec => DY.PQKem.kemPk (rec x.sk)
  onKemEncap := fun x rec =>
    ({ pk := rec x.pk, entropy := rec x.entropy } : DY.PQKem.Encap.SubF DY.Bytes).pack
  onKemSS := fun x rec =>
    ({ pk := rec x.pk, entropy := rec x.entropy } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack
  onKemRej := fun x rec =>
    ({ sk := rec x.sk, cipher := rec x.cipher } : DY.PQKem.RejKey.SubF DY.Bytes).pack
  onVk := fun x rec => DY.Signature.vk (rec x.sk)
  onSign := fun x rec => DY.Signature.sign (rec x.sk) (rec x.nonce) (rec x.msg)
  onSpqrInit := fun x rec =>
    ({ authKey := rec x.authKey, params := rec x.params } : DY.Spqr.InitState.SubF DY.Bytes).pack
  onSpqrSendSt := fun x rec =>
    ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendState.SubF DY.Bytes).pack
  onSpqrSendKey := fun x rec =>
    ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendKey.SubF DY.Bytes).pack
  onSpqrSendMsg := fun x rec =>
    ({ st := rec x.st, coins := rec x.coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack
  onSpqrRecvSt := fun x rec =>
    ({ st := rec x.st, msg := rec x.msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack
  onSpqrRecvKey := fun x rec =>
    ({ st := rec x.st, msg := rec x.msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack
  onSpqrChainKey := fun x rec =>
    ({ authKey := rec x.authKey, params := rec x.params, idx := rec x.idx } :
      DY.Spqr.ChainKey.SubF DY.Bytes).pack
  onTrWire := fun x rec =>
    ({ x with
        senderRatchetKey := rec x.senderRatchetKey,
        ciphertext := rec x.ciphertext,
        pqRatchet := rec x.pqRatchet } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack

@[expose] def composedHom (s : ComposedHomSpec) (t : DY.Bytes) : DY.Bytes :=
  composedRec s.toComposedRecSpec t

/-! ## 3. Shared Constructor Index (`ctorIdx`) & `view?` Inversion -/

private def ctorIdxSpec : ComposedRecSpec Nat where
  onRand _ _ := 0
  onLit _ _ := 1
  onConcat _ _ := 2
  onDhPk _ _ := 3
  onDh _ _ := 4
  onKdf _ _ := 5
  onSym _ _ := 6
  onTrunc _ _ := 7
  onVar _ _ := 8
  onKemPk _ _ := 9
  onKemEncap _ _ := 10
  onKemSS _ _ := 11
  onKemRej _ _ := 12
  onVk _ _ := 13
  onSign _ _ := 14
  onSpqrInit _ _ := 15
  onSpqrSendSt _ _ := 16
  onSpqrSendKey _ _ := 17
  onSpqrSendMsg _ _ := 18
  onSpqrRecvSt _ _ := 19
  onSpqrRecvKey _ _ := 20
  onSpqrChainKey _ _ := 21
  onTrWire _ _ := 22

/-- Top-level constructor index (`0..22`) of a composed `DY.Bytes` term. -/
def ctorIdx (t : DY.Bytes) : Nat := composedRec ctorIdxSpec t

local macro "def_cidx " n:ident "(" ty:term ")" k:num f:ident : command => `(
  theorem $n (x : $ty) : ctorIdx x.pack = $k := $f ctorIdxSpec x)
local macro "def_cidx1 " n:ident "(" ty:term ")" k:num a:ident f:ident : command => `(
  theorem $n (x : $ty) : ctorIdx x.pack = $k := $f ctorIdxSpec x.$a)
local macro "def_cidx2 " n:ident "(" ty:term ")" k:num a:ident b:ident f:ident : command => `(
  theorem $n (x : $ty) : ctorIdx x.pack = $k := $f ctorIdxSpec x.$a x.$b)
local macro "def_cidx3 " n:ident "(" ty:term ")" k:num a:ident b:ident c:ident f:ident : command => `(
  theorem $n (x : $ty) : ctorIdx x.pack = $k := $f ctorIdxSpec x.$a x.$b x.$c)

def_cidx ctorIdx_rand (DY.Random.Random DY.Bytes) 0 composedRec_rand
def_cidx ctorIdx_lit (DY.Literal.Literal.SubF DY.Bytes) 1 composedRec_lit
def_cidx2 ctorIdx_concat (DY.Concat.Concat.SubF DY.Bytes) 2 lhs rhs composedRec_concat
def_cidx1 ctorIdx_dhPk (DY.DiffieHellman.DhPk.SubF DY.Bytes) 3 sk composedRec_dhPk
def_cidx ctorIdx_dh (DY.DiffieHellman.Dh.SubF DY.Bytes) 4 composedRec_dh_pack
def_cidx2 ctorIdx_kdf (DY.KdfExtract.KdfExtract.SubF DY.Bytes) 5 salt ikm composedRec_kdf
def_cidx3 ctorIdx_sym (DY.SymEnc.Enc.SubF DY.Bytes) 6 key iv msg composedRec_sym
def_cidx1 ctorIdx_trunc (DY.Trunc.Trunc8.SubF DY.Bytes) 7 input composedRec_trunc
def_cidx ctorIdx_var (DY.X25519.Variant.SubF DY.Bytes) 8 composedRec_var
def_cidx1 ctorIdx_kemPk (DY.PQKem.Pk.SubF DY.Bytes) 9 sk composedRec_kemPk
def_cidx ctorIdx_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) 10 composedRec_kemEncap
def_cidx ctorIdx_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) 11 composedRec_kemSS
def_cidx ctorIdx_kemRej (DY.PQKem.RejKey.SubF DY.Bytes) 12 composedRec_kemRej
def_cidx1 ctorIdx_vk (DY.Signature.Vk.SubF DY.Bytes) 13 sk composedRec_vk
def_cidx ctorIdx_sign (DY.Signature.Sign.SubF DY.Bytes) 14 composedRec_sign
def_cidx ctorIdx_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) 15 composedRec_spqrInit
def_cidx ctorIdx_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) 16 composedRec_spqrSendSt
def_cidx ctorIdx_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) 17 composedRec_spqrSendKey
def_cidx ctorIdx_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) 18 composedRec_spqrSendMsg
def_cidx ctorIdx_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) 19 composedRec_spqrRecvSt
def_cidx ctorIdx_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) 20 composedRec_spqrRecvKey
def_cidx ctorIdx_spqrChainKey (DY.Spqr.ChainKey.SubF DY.Bytes) 21 composedRec_spqrChainKey
def_cidx ctorIdx_trWire (DY.TrWire.TrWireMsg.SubF DY.Bytes) 22 composedRec_trWire

theorem ctorIdx_dh_fun (p s : DY.Bytes) : ctorIdx (DY.DiffieHellman.dh p s) = 4 := by
  simp only [DY.DiffieHellman.dh]
  cases p.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact ctorIdx_dh _
  | some _ => dsimp only; split <;> exact ctorIdx_dh _

/-- Named `ctorIdx → (t.view? F).isSome = true` witnesses for all 23 constructors. -/
structure CtorIdxInv (t : DY.Bytes) : Prop where
  rand : ctorIdx t = 0 → (t.view? DY.Random.Random).isSome = true
  lit : ctorIdx t = 1 → (t.view? DY.Literal.Literal.SubF).isSome = true
  concat : ctorIdx t = 2 → (t.view? DY.Concat.Concat.SubF).isSome = true
  dhPk : ctorIdx t = 3 → (t.view? DY.DiffieHellman.DhPk.SubF).isSome = true
  dh : ctorIdx t = 4 → (t.view? DY.DiffieHellman.Dh.SubF).isSome = true
  kdf : ctorIdx t = 5 → (t.view? DY.KdfExtract.KdfExtract.SubF).isSome = true
  sym : ctorIdx t = 6 → (t.view? DY.SymEnc.Enc.SubF).isSome = true
  trunc : ctorIdx t = 7 → (t.view? DY.Trunc.Trunc8.SubF).isSome = true
  var : ctorIdx t = 8 → (t.view? DY.X25519.Variant.SubF).isSome = true
  kemPk : ctorIdx t = 9 → (t.view? DY.PQKem.Pk.SubF).isSome = true
  kemEncap : ctorIdx t = 10 → (t.view? DY.PQKem.Encap.SubF).isSome = true
  kemSS : ctorIdx t = 11 → (t.view? DY.PQKem.SharedSecret.SubF).isSome = true
  kemRej : ctorIdx t = 12 → (t.view? DY.PQKem.RejKey.SubF).isSome = true
  vk : ctorIdx t = 13 → (t.view? DY.Signature.Vk.SubF).isSome = true
  sign : ctorIdx t = 14 → (t.view? DY.Signature.Sign.SubF).isSome = true
  spqrInit : ctorIdx t = 15 → (t.view? DY.Spqr.InitState.SubF).isSome = true
  spqrSendSt : ctorIdx t = 16 → (t.view? DY.Spqr.SendState.SubF).isSome = true
  spqrSendKey : ctorIdx t = 17 → (t.view? DY.Spqr.SendKey.SubF).isSome = true
  spqrSendMsg : ctorIdx t = 18 → (t.view? DY.Spqr.SendMsg.SubF).isSome = true
  spqrRecvSt : ctorIdx t = 19 → (t.view? DY.Spqr.RecvState.SubF).isSome = true
  spqrRecvKey : ctorIdx t = 20 → (t.view? DY.Spqr.RecvKey.SubF).isSome = true
  spqrChainKey : ctorIdx t = 21 → (t.view? DY.Spqr.ChainKey.SubF).isSome = true
  trWire : ctorIdx t = 22 → (t.view? DY.TrWire.TrWireMsg.SubF).isSome = true

theorem ctorIdx_inv (t : DY.Bytes) : CtorIdxInv t := by
  refine composedBytes_ind (P := CtorIdxInv)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros x
    try intros _
    try intros _
    try intros _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro h
      first
      | (rw [DY.BytesView.view_pack]; rfl)
      | (simp only [ctorIdx_rand, ctorIdx_lit, ctorIdx_concat, ctorIdx_dhPk, ctorIdx_dh,
          ctorIdx_kdf, ctorIdx_sym, ctorIdx_trunc, ctorIdx_var, ctorIdx_kemPk,
          ctorIdx_kemEncap, ctorIdx_kemSS, ctorIdx_kemRej, ctorIdx_vk, ctorIdx_sign,
          ctorIdx_spqrInit, ctorIdx_spqrSendSt, ctorIdx_spqrSendKey, ctorIdx_spqrSendMsg,
          ctorIdx_spqrRecvSt, ctorIdx_spqrRecvKey, ctorIdx_spqrChainKey,
          ctorIdx_trWire] at h; cases h)

theorem exists_pack_of_view?_isSome {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F] {t : DY.Bytes} (h : (t.view? F).isSome = true) :
    ∃ x : F DY.Bytes, t = DY.BytesView.pack x := by
  cases hv : t.view? F with
  | none => rw [hv] at h; cases h
  | some x =>
    have hp := DY.Bytes.pack_view? F t
    rw [hv] at hp
    exact ⟨x, hp.symm⟩

theorem view?_eq_map_of_ctorIdx {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F] (k : Nat)
    (hCtor : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (fn : DY.Bytes → DY.Bytes) (hPres : ∀ t, ctorIdx (fn t) = ctorIdx t)
    (g : F DY.Bytes → F DY.Bytes)
    (hPack : ∀ x : F DY.Bytes, fn (DY.BytesView.pack x) = DY.BytesView.pack (g x))
    (t : DY.Bytes) :
    (fn t).view? F = (t.view? F).map g := by
  cases hv : t.view? F with
  | some x =>
    have hp := DY.Bytes.pack_view? F t
    rw [hv] at hp
    rw [← hp, hPack, DY.BytesView.view_pack]
    rfl
  | none =>
    cases hv' : (fn t).view? F with
    | none => rfl
    | some y =>
      have hp := DY.Bytes.pack_view? F (fn t)
      rw [hv'] at hp
      have hc : ctorIdx t = k := by rw [← hPres t, ← hp, hCtor]
      have hs := hInv t hc
      rw [hv] at hs
      cases hs

theorem isSome_view?_of_ctorIdx {F : Type → Type} [DY.SubBytesFunctor F]
    [DY.BytesFunctor.Has F] (k : Nat)
    (hCtor : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (fn : DY.Bytes → DY.Bytes) (hPres : ∀ t, ctorIdx (fn t) = ctorIdx t) (t : DY.Bytes) :
    ((fn t).view? F).isSome = (t.view? F).isSome := by
  have hiff : ∀ u : DY.Bytes, (u.view? F).isSome = true ↔ ctorIdx u = k := by
    intro u
    constructor
    · intro hs
      obtain ⟨x, rfl⟩ := exists_pack_of_view?_isSome hs
      exact hCtor x
    · exact hInv u
  apply Bool.eq_iff_iff.mpr
  rw [hiff, hiff, hPres]

/-! ## 4. Structural Depth (`termDepth : DY.Bytes → Nat`) -/

private def depthSpec : ComposedRecSpec Nat where
  onRand _ _ := 1
  onLit _ _ := 1
  onConcat x rec := 1 + max (rec x.lhs) (rec x.rhs)
  onDhPk x rec := 1 + rec x.sk
  onDh x rec := 1 + max (rec x.pk) (rec x.sk)
  onKdf x rec := 1 + max (rec x.salt) (rec x.ikm)
  onSym x rec := 1 + max (rec x.key) (max (rec x.iv) (rec x.msg))
  onTrunc x rec := 1 + rec x.input
  onVar x rec := 1 + rec x.key
  onKemPk x rec := 1 + rec x.sk
  onKemEncap x rec := 1 + max (rec x.pk) (rec x.entropy)
  onKemSS x rec := 1 + max (rec x.pk) (rec x.entropy)
  onKemRej x rec := 1 + max (rec x.sk) (rec x.cipher)
  onVk x rec := 1 + rec x.sk
  onSign x rec := 1 + max (rec x.sk) (max (rec x.nonce) (rec x.msg))
  onSpqrInit x rec := 1 + max (rec x.authKey) (rec x.params)
  onSpqrSendSt x rec := 1 + max (rec x.st) (rec x.coins)
  onSpqrSendKey x rec := 1 + max (rec x.st) (rec x.coins)
  onSpqrSendMsg x rec := 1 + max (rec x.st) (rec x.coins)
  onSpqrRecvSt x rec := 1 + max (rec x.st) (rec x.msg)
  onSpqrRecvKey x rec := 1 + max (rec x.st) (rec x.msg)
  onSpqrChainKey x rec := 1 + max (rec x.authKey) (max (rec x.params) (rec x.idx))
  onTrWire x rec := 1 + max (rec x.senderRatchetKey) (max (rec x.ciphertext) (rec x.pqRatchet))

/-- Positive structural depth (`≥ 1`) of a composed `DY.Bytes` term. -/
def termDepth (t : DY.Bytes) : Nat := composedRec depthSpec t

local macro "def_td0 " n:ident "(" ty:term ")" f:ident : command => `(
  theorem $n (x : $ty) : termDepth x.pack = 1 := $f depthSpec x)
local macro "def_td1 " n:ident "(" ty:term ")" a:ident f:ident : command => `(
  theorem $n (x : $ty) : termDepth x.pack = 1 + termDepth x.$a := $f depthSpec x)
local macro "def_td2 " n:ident "(" ty:term ")" a:ident b:ident f:ident : command => `(
  theorem $n (x : $ty) : termDepth x.pack = 1 + max (termDepth x.$a) (termDepth x.$b) :=
    $f depthSpec x)
local macro "def_td3 " n:ident "(" ty:term ")" a:ident b:ident c:ident f:ident : command => `(
  theorem $n (x : $ty) :
      termDepth x.pack = 1 + max (termDepth x.$a) (max (termDepth x.$b) (termDepth x.$c)) :=
    $f depthSpec x)

def_td0 termDepth_rand (DY.Random.Random DY.Bytes) composedRec_rand
def_td0 termDepth_lit (DY.Literal.Literal.SubF DY.Bytes) composedRec_lit
theorem termDepth_concat (l r : DY.Bytes) :
    termDepth (DY.Concat.concat l r) = 1 + max (termDepth l) (termDepth r) :=
  composedRec_concat depthSpec l r
theorem termDepth_dhPk (s : DY.Bytes) :
    termDepth (DY.DiffieHellman.dhPk s) = 1 + termDepth s :=
  composedRec_dhPk depthSpec s
def_td2 termDepth_dh_pack (DY.DiffieHellman.Dh.SubF DY.Bytes) pk sk composedRec_dh_pack
theorem termDepth_kdf (s i : DY.Bytes) :
    termDepth (DY.KdfExtract.kdfExtract s i) = 1 + max (termDepth s) (termDepth i) :=
  composedRec_kdf depthSpec s i
theorem termDepth_sym (k i m : DY.Bytes) :
    termDepth (DY.SymEnc.symEnc k i m) =
      1 + max (termDepth k) (max (termDepth i) (termDepth m)) :=
  composedRec_sym depthSpec k i m
theorem termDepth_trunc (a : DY.Bytes) :
    termDepth (DY.Trunc.trunc8 a) = 1 + termDepth a :=
  composedRec_trunc depthSpec a
def_td1 termDepth_var (DY.X25519.Variant.SubF DY.Bytes) key composedRec_var
theorem termDepth_kemPk (s : DY.Bytes) :
    termDepth (DY.PQKem.kemPk s) = 1 + termDepth s :=
  composedRec_kemPk depthSpec s
def_td2 termDepth_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) pk entropy composedRec_kemEncap
def_td2 termDepth_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) pk entropy composedRec_kemSS
def_td2 termDepth_kemRej (DY.PQKem.RejKey.SubF DY.Bytes) sk cipher composedRec_kemRej
theorem termDepth_vk (s : DY.Bytes) :
    termDepth (DY.Signature.vk s) = 1 + termDepth s :=
  composedRec_vk depthSpec s
def_td3 termDepth_sign (DY.Signature.Sign.SubF DY.Bytes) sk nonce msg composedRec_sign
def_td2 termDepth_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) authKey params composedRec_spqrInit
def_td2 termDepth_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) st coins composedRec_spqrSendSt
def_td2 termDepth_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) st coins composedRec_spqrSendKey
def_td2 termDepth_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) st coins composedRec_spqrSendMsg
def_td2 termDepth_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) st msg composedRec_spqrRecvSt
def_td2 termDepth_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) st msg composedRec_spqrRecvKey
def_td3 termDepth_spqrChainKey (DY.Spqr.ChainKey.SubF DY.Bytes)
  authKey params idx composedRec_spqrChainKey
def_td3 termDepth_trWire (DY.TrWire.TrWireMsg.SubF DY.Bytes)
  senderRatchetKey ciphertext pqRatchet composedRec_trWire

theorem termDepth_pos (t : DY.Bytes) : 1 ≤ termDepth t := by
  refine composedBytes_ind (P := fun t => 1 ≤ termDepth t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk,
      termDepth_rand, termDepth_lit, termDepth_concat, termDepth_dhPk, termDepth_dh_pack,
      termDepth_kdf, termDepth_sym, termDepth_trunc, termDepth_var, termDepth_kemPk,
      termDepth_kemEncap, termDepth_kemSS, termDepth_kemRej, termDepth_vk, termDepth_sign,
      termDepth_spqrInit, termDepth_spqrSendSt, termDepth_spqrSendKey, termDepth_spqrSendMsg,
      termDepth_spqrRecvSt, termDepth_spqrRecvKey, termDepth_spqrChainKey, termDepth_trWire]
    omega

/-! ## 5. Basic `gamma` and `length` Helpers for `litOf` and `concat` -/

section GammaUnfold
unseal DY.Bytes

theorem rec_eq_concretizeAll
    {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (pf : DY.Bytes.PartialFunction F DY.Libsignal.Composed.Refinement.ConcretizedTerm)
    (x : F DY.Bytes)
    (hsub : DY.Bytes.SubFunction pf (DY.Libsignal.Composed.Refinement.concretizeAll i S g) := by
      refine @DY.Bytes.SubFunction.mk _ _ _ _ _ _ _ ⟨fun _ _ => ?_⟩
      simp -failIfUnchanged only [DY.Libsignal.Composed.Refinement.concretizeAll,
        DY.Libsignal.Composed.Refinement.allFuns,
        DY.Libsignal.Composed.Refinement.litFuns,
        DY.Libsignal.Composed.Refinement.concatFuns,
        DY.Libsignal.Composed.Refinement.dhFuns,
        DY.Libsignal.Composed.Refinement.kdfFuns,
        DY.Libsignal.Composed.Refinement.symFuns,
        DY.Libsignal.Composed.Refinement.truncFuns,
        DY.Libsignal.Composed.Refinement.x25519Funs,
        DY.Libsignal.Composed.Refinement.kemFuns,
        DY.Libsignal.Composed.Refinement.sigFuns,
        DY.Libsignal.Composed.Refinement.spqrFuns,
        DY.Libsignal.Composed.Refinement.trWireFuns,
        DY.Bytes.PartialFunction.combine_eq]
      rfl) :
    DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g) (DY.BytesView.pack x) =
      pf x (fun y _ => DY.Bytes.rec (DY.Libsignal.Composed.Refinement.concretizeAll i S g) y) :=
  @DY.Bytes.rec_eq _ F _ _ _ pf (DY.Libsignal.Composed.Refinement.concretizeAll i S g) hsub x

theorem gamma_litOf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (v : HwBytes) : gamma interp S g (litOf v) = v := by
  unfold gamma gamma' litOf
  rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeLit]
  simp only [DY.Libsignal.Composed.Refinement.concretizeLit, DY.Libsignal.Composed.Refinement.node,
    ofByteArray, List.map_map]
  have hfn : (UInt8.toBitVec ∘ UInt8.ofBitVec) = id := by
    funext b; exact UInt8.toBitVec_ofBitVec b
  rw [hfn, List.map_id]

theorem gamma_concat (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (l r : DY.Bytes) :
    gamma interp S g (DY.Concat.concat l r) = gamma interp S g l ++ gamma interp S g r := by
  unfold gamma gamma'
  change (({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack.rec
    (DY.Libsignal.Composed.Refinement.concretizeAll interp S g)).bytes = _
  rw [rec_eq_concretizeAll DY.Libsignal.Composed.Refinement.concretizeConcat]
  rfl

end GammaUnfold

theorem length_litOf (v : HwBytes) : (litOf v).length = v.length := by
  unfold litOf
  change (DY.Literal.literalToBytes (Bytes := DY.Bytes) ⟨(v.map UInt8.ofBitVec).toArray⟩).length =
    v.length
  rw [DY.Literal.length_literalToBytes]
  simp [ByteArray.size]

theorem attackerKnows_litOf (tr : ExecTrace) (v : HwBytes) : (litOf v).AttackerKnows tr := by
  unfold litOf
  exact DY.Literal.attacker_knows_literalToBytes ⟨(v.map UInt8.ofBitVec).toArray⟩ tr

theorem attackerKnows_concat {tr : ExecTrace} {l r : DY.Bytes}
    (hl : l.AttackerKnows tr) (hr : r.AttackerKnows tr) :
    (DY.Concat.concat l r).AttackerKnows tr :=
  DY.Concat.attacker_knows_concat l r tr hl hr

theorem concat_inj {l₁ r₁ l₂ r₂ : DY.Bytes}
    (h : DY.Concat.concat l₁ r₁ = DY.Concat.concat l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have h' : ({ lhs := l₁, rhs := r₁ } : DY.Concat.Concat.SubF DY.Bytes).pack =
      ({ lhs := l₂, rhs := r₂ } : DY.Concat.Concat.SubF DY.Bytes).pack := h
  rw [DY.BytesView.pack_inj] at h'
  cases h'
  exact ⟨rfl, rfl⟩

theorem litOf_ne_concat (v : HwBytes) (l r : DY.Bytes) :
    litOf v ≠ DY.Concat.concat l r := by
  intro h
  exact DY.BytesView.pack_ne_pack_of_proj_none
    (F1 := DY.Literal.Literal.SubF) (F2 := DY.Concat.Concat.SubF) h

/-! ## 6. Injective Zero-Byte Encodings (`zeroPad`, `zeroList`, `zeroTree`, `tagTerm`) -/

/-- `n`-deep left-nested empty-literal concatenation (`gamma = []`, `length = 0`,
`termDepth = n + 1`, `AttackerKnows = True`). -/
@[expose] def zeroPad : Nat → DY.Bytes
  | 0 => litOf []
  | n + 1 => DY.Concat.concat (zeroPad n) (litOf [])

theorem zeroPad_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) :
    ∀ n, gamma interp S g (zeroPad n) = []
  | 0 => gamma_litOf interp S g []
  | n + 1 => by simp [zeroPad, gamma_concat, zeroPad_gamma interp S g n, gamma_litOf]

theorem zeroPad_length : ∀ n, (zeroPad n).length = 0
  | 0 => by simp [zeroPad, length_litOf]
  | n + 1 => by simp [zeroPad, DY.Concat.length_concat, zeroPad_length n, length_litOf]

theorem zeroPad_attackerKnows (tr : ExecTrace) : ∀ n, (zeroPad n).AttackerKnows tr
  | 0 => attackerKnows_litOf tr []
  | n + 1 => attackerKnows_concat (zeroPad_attackerKnows tr n) (attackerKnows_litOf tr [])

private theorem zeroPad_termDepth : ∀ n, termDepth (zeroPad n) = n + 1
  | 0 => termDepth_lit _
  | n + 1 => by
    simp only [zeroPad, termDepth_concat, zeroPad_termDepth n]
    have h0 : termDepth (litOf []) = 1 := termDepth_lit _
    omega

theorem zeroPad_inj : ∀ {m n : Nat}, zeroPad m = zeroPad n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => nomatch litOf_ne_concat [] (zeroPad n) (litOf []) h
  | m + 1, 0, h => nomatch litOf_ne_concat [] (zeroPad m) (litOf []) h.symm
  | m + 1, n + 1, h => by
    obtain ⟨hl, _⟩ := concat_inj h
    exact congrArg Nat.succ (zeroPad_inj hl)

/-- Injective zero-byte encoding of `List Nat`. -/
@[expose] def zeroList : List Nat → DY.Bytes
  | [] => litOf []
  | n :: ns => DY.Concat.concat (DY.Concat.concat (litOf []) (zeroPad n)) (zeroList ns)

private theorem zeroList_inj : ∀ {xs ys : List Nat}, zeroList xs = zeroList ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch litOf_ne_concat [] _ _ h
  | _ :: _, [], h => nomatch litOf_ne_concat [] _ _ h.symm
  | x :: xs, y :: ys, h => by
    obtain ⟨hl, hr⟩ := concat_inj h
    obtain ⟨_, hxy⟩ := concat_inj hl
    rw [zeroPad_inj hxy, zeroList_inj hr]

/-- Injective zero-byte encoding of `List (List Nat)`. -/
@[expose] def zeroListList : List (List Nat) → DY.Bytes
  | [] => litOf []
  | xs :: xss => DY.Concat.concat (DY.Concat.concat (litOf []) (zeroList xs)) (zeroListList xss)

private theorem zeroListList_inj :
    ∀ {xs ys : List (List Nat)}, zeroListList xs = zeroListList ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch litOf_ne_concat [] _ _ h
  | _ :: _, [], h => nomatch litOf_ne_concat [] _ _ h.symm
  | x :: xs, y :: ys, h => by
    obtain ⟨hl, hr⟩ := concat_inj h
    obtain ⟨_, hxy⟩ := concat_inj hl
    rw [zeroList_inj hxy, zeroListList_inj hr]

private def zeroNode0 (tag : Nat) (hdr : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag) hdr
private def zeroNode1 (tag : Nat) (hdr a : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag) (DY.Concat.concat hdr a)
private def zeroNode2 (tag : Nat) (hdr a b : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag) (DY.Concat.concat hdr (DY.Concat.concat a b))
private def zeroNode3 (tag : Nat) (hdr a b c : DY.Bytes) : DY.Bytes :=
  DY.Concat.concat (zeroPad tag)
    (DY.Concat.concat hdr (DY.Concat.concat a (DY.Concat.concat b c)))

private abbrev zeroTreeSpec : ComposedRecSpec DY.Bytes where
  onRand x _ := zeroNode0 0 (zeroList [x.timestamp, x.size])
  onLit x _ := zeroNode0 1 (zeroList (x.lit.data.toList.map UInt8.toNat))
  onConcat x rec := zeroNode2 2 (litOf []) (rec x.lhs) (rec x.rhs)
  onDhPk x rec := zeroNode1 3 (litOf []) (rec x.sk)
  onDh x rec := zeroNode2 4 (litOf []) (rec x.pk) (rec x.sk)
  onKdf x rec := zeroNode2 5 (litOf []) (rec x.salt) (rec x.ikm)
  onSym x rec := zeroNode3 6 (litOf []) (rec x.key) (rec x.iv) (rec x.msg)
  onTrunc x rec := zeroNode1 7 (litOf []) (rec x.input)
  onVar x rec := zeroNode1 8 (zeroList [x.variation.val, x.torsion.val]) (rec x.key)
  onKemPk x rec := zeroNode1 9 (litOf []) (rec x.sk)
  onKemEncap x rec := zeroNode2 10 (litOf []) (rec x.pk) (rec x.entropy)
  onKemSS x rec := zeroNode2 11 (litOf []) (rec x.pk) (rec x.entropy)
  onKemRej x rec := zeroNode2 12 (litOf []) (rec x.sk) (rec x.cipher)
  onVk x rec := zeroNode1 13 (litOf []) (rec x.sk)
  onSign x rec := zeroNode3 14 (litOf []) (rec x.sk) (rec x.nonce) (rec x.msg)
  onSpqrInit x rec := zeroNode2 15 (litOf []) (rec x.authKey) (rec x.params)
  onSpqrSendSt x rec := zeroNode2 16 (litOf []) (rec x.st) (rec x.coins)
  onSpqrSendKey x rec := zeroNode2 17 (litOf []) (rec x.st) (rec x.coins)
  onSpqrSendMsg x rec := zeroNode2 18 (litOf []) (rec x.st) (rec x.coins)
  onSpqrRecvSt x rec := zeroNode2 19 (litOf []) (rec x.st) (rec x.msg)
  onSpqrRecvKey x rec := zeroNode2 20 (litOf []) (rec x.st) (rec x.msg)
  onSpqrChainKey x rec := zeroNode3 21 (litOf []) (rec x.authKey) (rec x.params) (rec x.idx)
  onTrWire x rec :=
    zeroNode3 22
      (zeroListList (DY.TrWire.TrWireMsg.TrWireHeaderData.code
        (x.version, x.counter, x.previousCounter, x.encodingVariation)))
      (rec x.senderRatchetKey) (rec x.ciphertext) (rec x.pqRatchet)

/-- Globally injective zero-byte encoding of any `DY.Bytes` term (`gamma = []`, `length = 0`,
unconditionally `AttackerKnows`). -/
def zeroTree (t : DY.Bytes) : DY.Bytes := composedRec zeroTreeSpec t

private theorem zeroTree_closed_nil {P : DY.Bytes → Prop}
    (hnil : P (litOf []))
    (hcat : ∀ l r, P l → P r → P (DY.Concat.concat l r))
    (t : DY.Bytes) : P (zeroTree t) := by
  have hpad : ∀ n, P (zeroPad n) := by
    intro n; induction n with
    | zero => exact hnil
    | succ n ih => exact hcat _ _ ih hnil
  have hlist : ∀ ns, P (zeroList ns) := by
    intro ns; induction ns with
    | nil => exact hnil
    | cons n ns ih => exact hcat _ _ (hcat _ _ hnil (hpad n)) ih
  have hll : ∀ xss, P (zeroListList xss) := by
    intro xss; induction xss with
    | nil => exact hnil
    | cons xs xss ih => exact hcat _ _ (hcat _ _ hnil (hlist xs)) ih
  have h0 : ∀ tag hdr, P hdr → P (zeroNode0 tag hdr) := fun tag _ h => hcat _ _ (hpad tag) h
  have h1 : ∀ tag hdr a, P hdr → P a → P (zeroNode1 tag hdr a) :=
    fun tag _ _ hh ha => hcat _ _ (hpad tag) (hcat _ _ hh ha)
  have h2 : ∀ tag hdr a b, P hdr → P a → P b → P (zeroNode2 tag hdr a b) :=
    fun tag _ _ _ hh ha hb => hcat _ _ (hpad tag) (hcat _ _ hh (hcat _ _ ha hb))
  have h3 : ∀ tag hdr a b c, P hdr → P a → P b → P c → P (zeroNode3 tag hdr a b c) :=
    fun tag _ _ _ _ hh ha hb hc => hcat _ _ (hpad tag) (hcat _ _ hh (hcat _ _ ha (hcat _ _ hb hc)))
  refine composedBytes_ind (P := fun u => P (zeroTree u))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    simp only [zeroTree, pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk,
      pack_vk, composedRec_rand, composedRec_lit, composedRec_concat, composedRec_dhPk,
      composedRec_dh_pack, composedRec_kdf, composedRec_sym, composedRec_trunc, composedRec_var,
      composedRec_kemPk, composedRec_kemEncap, composedRec_kemSS, composedRec_kemRej,
      composedRec_vk, composedRec_sign, composedRec_spqrInit, composedRec_spqrSendSt,
      composedRec_spqrSendKey, composedRec_spqrSendMsg, composedRec_spqrRecvSt,
      composedRec_spqrRecvKey, composedRec_spqrChainKey, composedRec_trWire]
    first
    | exact h0 _ _ (hlist _)
    | exact h1 _ _ _ (hlist _) ‹_›
    | exact h1 _ _ _ hnil ‹_›
    | exact h2 _ _ _ _ hnil ‹_› ‹_›
    | exact h3 _ _ _ _ _ (hll _) ‹_› ‹_› ‹_›
    | exact h3 _ _ _ _ _ hnil ‹_› ‹_› ‹_›

/-- Any property closed under `literalToBytes` and `DY.Concat.concat` holds for `zeroTree t`. -/
theorem zeroTree_closed {P : DY.Bytes → Prop}
    (hlit : ∀ b : ByteArray, P (DY.Literal.literalToBytes b))
    (hcat : ∀ l r, P l → P r → P (DY.Concat.concat l r))
    (t : DY.Bytes) : P (zeroTree t) :=
  zeroTree_closed_nil (hlit _) hcat t

theorem zeroTree_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) : gamma interp S g (zeroTree t) = [] :=
  zeroTree_closed_nil (P := fun u => gamma interp S g u = [])
    (gamma_litOf interp S g []) (fun l r hl hr => by rw [gamma_concat, hl, hr]; rfl) t

theorem zeroTree_length (t : DY.Bytes) : (zeroTree t).length = 0 :=
  zeroTree_closed_nil (P := fun u => u.length = 0)
    (length_litOf []) (fun l r hl hr => by rw [DY.Concat.length_concat, hl, hr]) t

theorem zeroTree_attackerKnows (tr : ExecTrace) (t : DY.Bytes) :
    (zeroTree t).AttackerKnows tr :=
  zeroTree_closed_nil (P := fun u => u.AttackerKnows tr)
    (attackerKnows_litOf tr []) (fun _ _ => attackerKnows_concat) t

private theorem trWireHeaderData_code_inj
    {x y : DY.TrWire.TrWireMsg.TrWireHeaderData}
    (hcode : DY.TrWire.TrWireMsg.TrWireHeaderData.code x =
      DY.TrWire.TrWireMsg.TrWireHeaderData.code y) : x = y := by
  have map_bv : ∀ {l₁ l₂ : List (BitVec 8)},
      l₁.map BitVec.toNat = l₂.map BitVec.toNat → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ hm; cases l₂ <;> simp at hm ⊢
    | cons a as ih =>
      intro l₂ hm; cases l₂ with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map, List.cons.injEq] at hm
        rw [BitVec.eq_of_toNat_eq hm.1, ih hm.2]
  have item_inj : ∀ {a b : DY.TrWire.FieldItem}, a.toNats = b.toNats → a = b := by
    intro a b hi
    rcases a with ⟨t₁, kp₁, vp₁⟩ | ⟨t₁, n₁ | b₁ | ⟨wt₁, p₁⟩, kp₁, vp₁⟩ <;>
    rcases b with ⟨t₂, kp₂, vp₂⟩ | ⟨t₂, n₂ | b₂ | ⟨wt₂, p₂⟩, kp₂, vp₂⟩ <;>
    simp only [DY.TrWire.FieldItem.toNats, List.cons.injEq, and_true] at hi <;>
    try (exfalso; exact absurd hi.1 (by decide))
    · obtain ⟨_, rfl, rfl, rfl⟩ := hi; rfl
    · obtain ⟨_, rfl, rfl, rfl, rfl⟩ := hi; rfl
    · obtain ⟨_, rfl, rfl, rfl, hbv⟩ := hi; rw [map_bv hbv]
    · obtain ⟨_, rfl, rfl, rfl, rfl, hbv⟩ := hi; rw [map_bv hbv]
  have map_item : ∀ {l₁ l₂ : List DY.TrWire.FieldItem},
      l₁.map DY.TrWire.FieldItem.toNats = l₂.map DY.TrWire.FieldItem.toNats → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ hm; cases l₂ <;> simp at hm ⊢
    | cons a as ih =>
      intro l₂ hm; cases l₂ with
      | nil => simp at hm
      | cons b bs =>
        simp only [List.map, List.cons.injEq] at hm
        rw [item_inj hm.1, ih hm.2]
  rcases x with ⟨v₁, c₁, pc₁, ⟨low₁, tr₁, ch₁, pch₁, fs₁⟩⟩
  rcases y with ⟨v₂, c₂, pc₂, ⟨low₂, tr₂, ch₂, pch₂, fs₂⟩⟩
  simp only [DY.TrWire.TrWireMsg.TrWireHeaderData.code, List.cons.injEq, and_true] at hcode
  obtain ⟨⟨hv, hc, hpc, rfl, rfl, rfl⟩, htr, hfs⟩ := hcode
  rw [UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hv),
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hc),
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hpc),
      map_bv htr, map_item hfs]

private theorem byteArray_ext_toNat {a b : ByteArray}
    (h : a.data.toList.map UInt8.toNat = b.data.toList.map UInt8.toNat) : a = b := by
  have hlist : a.data.toList = b.data.toList := by
    induction ha : a.data.toList generalizing a b with
    | nil => rw [ha] at h; cases hb : b.data.toList <;> simp_all
    | cons x xs ih =>
      rw [ha] at h
      cases hb : b.data.toList with
      | nil => rw [hb] at h; simp at h
      | cons y ys =>
        rw [hb] at h
        simp only [List.map_cons, List.cons.injEq] at h
        have hxy : x = y := UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h.1)
        subst hxy
        have htl := @ih ⟨xs.toArray⟩ ⟨ys.toArray⟩ (by simpa using h.2) (by simp)
        simpa using htl
  cases a; cases b; congr 1; exact Array.ext' hlist

private def zeroTreeTag (b : DY.Bytes) : Nat :=
  match b.view? DY.Concat.Concat.SubF with
  | some { lhs, .. } => termDepth lhs - 1
  | none => 99

private theorem zeroTreeTag_concat (k : Nat) (rhs : DY.Bytes) :
    zeroTreeTag (DY.Concat.concat (zeroPad k) rhs) = k := by
  simp [zeroTreeTag, DY.Concat.concat, DY.BytesView.view_pack, zeroPad_termDepth]

private theorem zeroTreeTag_eq_ctorIdx (t : DY.Bytes) :
    zeroTreeTag (zeroTree t) = ctorIdx t := by
  refine composedBytes_ind (P := fun u => zeroTreeTag (zeroTree u) = ctorIdx u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    simp only [ctorIdx_rand, ctorIdx_lit, ctorIdx_concat, ctorIdx_dhPk, ctorIdx_dh,
      ctorIdx_kdf, ctorIdx_sym, ctorIdx_trunc, ctorIdx_var, ctorIdx_kemPk, ctorIdx_kemEncap,
      ctorIdx_kemSS, ctorIdx_kemRej, ctorIdx_vk, ctorIdx_sign, ctorIdx_spqrInit,
      ctorIdx_spqrSendSt, ctorIdx_spqrSendKey, ctorIdx_spqrSendMsg, ctorIdx_spqrRecvSt,
      ctorIdx_spqrRecvKey, ctorIdx_spqrChainKey, ctorIdx_trWire]
    simp only [zeroTree, pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk,
      pack_vk, composedRec_rand, composedRec_lit, composedRec_concat, composedRec_dhPk,
      composedRec_dh_pack, composedRec_kdf, composedRec_sym, composedRec_trunc, composedRec_var,
      composedRec_kemPk, composedRec_kemEncap, composedRec_kemSS, composedRec_kemRej,
      composedRec_vk, composedRec_sign, composedRec_spqrInit, composedRec_spqrSendSt,
      composedRec_spqrSendKey, composedRec_spqrSendMsg, composedRec_spqrRecvSt,
      composedRec_spqrRecvKey, composedRec_spqrChainKey, composedRec_trWire]
    exact zeroTreeTag_concat _ _

private theorem zeroNode1_inj {k : Nat} {h₁ h₂ a₁ a₂ : DY.Bytes}
    (h : zeroNode1 k h₁ a₁ = zeroNode1 k h₂ a₂) : h₁ = h₂ ∧ a₁ = a₂ :=
  concat_inj (concat_inj h).2

private theorem zeroNode2_inj {k : Nat} {h₁ h₂ a₁ a₂ b₁ b₂ : DY.Bytes}
    (h : zeroNode2 k h₁ a₁ b₁ = zeroNode2 k h₂ a₂ b₂) : h₁ = h₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨hh, hr⟩ := concat_inj (concat_inj h).2
  exact ⟨hh, concat_inj hr⟩

private theorem zeroNode3_inj {k : Nat} {h₁ h₂ a₁ a₂ b₁ b₂ c₁ c₂ : DY.Bytes}
    (h : zeroNode3 k h₁ a₁ b₁ c₁ = zeroNode3 k h₂ a₂ b₂ c₂) :
    h₁ = h₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  obtain ⟨hh, hr1⟩ := concat_inj (concat_inj h).2
  obtain ⟨ha, hr2⟩ := concat_inj hr1
  exact ⟨hh, ha, concat_inj hr2⟩

private theorem zt_eq {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    {x : F DY.Bytes} {t₂ : DY.Bytes} {k : Nat} (h : zeroTree (DY.BytesView.pack x) = zeroTree t₂)
    (hc1 : ctorIdx (DY.BytesView.pack x) = k)
    (hinv : ctorIdx t₂ = k → (t₂.view? F).isSome = true)
    (pf : DY.Bytes.PartialFunction F DY.Bytes)
    (hrec : ∀ z : F DY.Bytes, zeroTree (DY.BytesView.pack z) = pf z (fun u _ => zeroTree u)) :
    ∃ y : F DY.Bytes, t₂ = DY.BytesView.pack y ∧
      pf x (fun u _ => zeroTree u) = pf y (fun u _ => zeroTree u) := by
  obtain ⟨y, rfl⟩ := exists_pack_of_view?_isSome
    (hinv (by rw [← zeroTreeTag_eq_ctorIdx, ← h, zeroTreeTag_eq_ctorIdx, hc1]))
  exact ⟨y, rfl, by rw [← hrec x, ← hrec y]; exact h⟩

local macro "zt1 " c:ident f:ident onF:ident r:term : tactic => `(tactic| (
  intro x ih1 t₂ h
  obtain ⟨y, hy, h'⟩ := zt_eq h ($c x) (ctorIdx_inv t₂).$f zeroTreeSpec.$onF $r
  subst hy; obtain ⟨_, ha⟩ := zeroNode1_inj h'
  cases x; cases y; dsimp only at ha ih1; rw [ih1 _ ha]))

local macro "zt2 " c:ident f:ident onF:ident r:term : tactic => `(tactic| (
  intro x ih1 ih2 t₂ h
  obtain ⟨y, hy, h'⟩ := zt_eq h ($c x) (ctorIdx_inv t₂).$f zeroTreeSpec.$onF $r
  subst hy; obtain ⟨_, ha, hb⟩ := zeroNode2_inj h'
  cases x; cases y; dsimp only at ha hb ih1 ih2; rw [ih1 _ ha, ih2 _ hb]))

local macro "zt3 " c:ident f:ident onF:ident r:term : tactic => `(tactic| (
  intro x ih1 ih2 ih3 t₂ h
  obtain ⟨y, hy, h'⟩ := zt_eq h ($c x) (ctorIdx_inv t₂).$f zeroTreeSpec.$onF $r
  subst hy; obtain ⟨_, ha, hb, hcc⟩ := zeroNode3_inj h'
  cases x; cases y; dsimp only at ha hb hcc ih1 ih2 ih3; rw [ih1 _ ha, ih2 _ hb, ih3 _ hcc]))

theorem zeroTree_inj {t₁ t₂ : DY.Bytes} (h : zeroTree t₁ = zeroTree t₂) : t₁ = t₂ := by
  refine (composedBytes_ind (P := fun t₁ => ∀ t₂, zeroTree t₁ = zeroTree t₂ → t₁ = t₂)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t₁) t₂ h
  · intro x t₂ h
    obtain ⟨y, rfl, h'⟩ := zt_eq h (ctorIdx_rand x) (ctorIdx_inv t₂).rand zeroTreeSpec.onRand
      (fun z => composedRec_rand zeroTreeSpec z)
    have hl := zeroList_inj (concat_inj h').2
    cases x; cases y; simp only [List.cons.injEq, and_true] at hl; rw [hl.1, hl.2]
  · intro x t₂ h
    obtain ⟨y, rfl, h'⟩ := zt_eq h (ctorIdx_lit x) (ctorIdx_inv t₂).lit zeroTreeSpec.onLit
      (fun z => composedRec_lit zeroTreeSpec z)
    have hl := zeroList_inj (concat_inj h').2
    cases x; cases y; congr 1; congr 1; exact byteArray_ext_toNat hl
  · zt2 ctorIdx_concat concat onConcat (fun z => composedRec_concat zeroTreeSpec z.lhs z.rhs)
  · zt1 ctorIdx_dhPk dhPk onDhPk (fun z => composedRec_dhPk zeroTreeSpec z.sk)
  · zt2 ctorIdx_dh dh onDh (fun z => composedRec_dh_pack zeroTreeSpec z)
  · zt2 ctorIdx_kdf kdf onKdf (fun z => composedRec_kdf zeroTreeSpec z.salt z.ikm)
  · zt3 ctorIdx_sym sym onSym (fun z => composedRec_sym zeroTreeSpec z.key z.iv z.msg)
  · zt1 ctorIdx_trunc trunc onTrunc (fun z => composedRec_trunc zeroTreeSpec z.input)
  · intro x ih1 t₂ h
    obtain ⟨y, rfl, h'⟩ := zt_eq h (ctorIdx_var x) (ctorIdx_inv t₂).var zeroTreeSpec.onVar
      (fun z => composedRec_var zeroTreeSpec z)
    obtain ⟨hl1, ha⟩ := zeroNode1_inj h'
    have hl := zeroList_inj hl1
    cases x; cases y; simp only [List.cons.injEq, and_true] at hl
    dsimp only at ha ih1; rw [ih1 _ ha, Fin.ext hl.1, Fin.ext hl.2]
  · zt1 ctorIdx_kemPk kemPk onKemPk (fun z => composedRec_kemPk zeroTreeSpec z.sk)
  · zt2 ctorIdx_kemEncap kemEncap onKemEncap (fun z => composedRec_kemEncap zeroTreeSpec z)
  · zt2 ctorIdx_kemSS kemSS onKemSS (fun z => composedRec_kemSS zeroTreeSpec z)
  · zt2 ctorIdx_kemRej kemRej onKemRej (fun z => composedRec_kemRej zeroTreeSpec z)
  · zt1 ctorIdx_vk vk onVk (fun z => composedRec_vk zeroTreeSpec z.sk)
  · zt3 ctorIdx_sign sign onSign (fun z => composedRec_sign zeroTreeSpec z)
  · zt2 ctorIdx_spqrInit spqrInit onSpqrInit (fun z => composedRec_spqrInit zeroTreeSpec z)
  · zt2 ctorIdx_spqrSendSt spqrSendSt onSpqrSendSt (fun z => composedRec_spqrSendSt zeroTreeSpec z)
  · zt2 ctorIdx_spqrSendKey spqrSendKey onSpqrSendKey (fun z => composedRec_spqrSendKey zeroTreeSpec z)
  · zt2 ctorIdx_spqrSendMsg spqrSendMsg onSpqrSendMsg (fun z => composedRec_spqrSendMsg zeroTreeSpec z)
  · zt2 ctorIdx_spqrRecvSt spqrRecvSt onSpqrRecvSt (fun z => composedRec_spqrRecvSt zeroTreeSpec z)
  · zt2 ctorIdx_spqrRecvKey spqrRecvKey onSpqrRecvKey (fun z => composedRec_spqrRecvKey zeroTreeSpec z)
  · zt3 ctorIdx_spqrChainKey spqrChainKey onSpqrChainKey
      (fun z => composedRec_spqrChainKey zeroTreeSpec z)
  · intro x ih1 ih2 ih3 t₂ h
    obtain ⟨y, rfl, h'⟩ := zt_eq h (ctorIdx_trWire x) (ctorIdx_inv t₂).trWire zeroTreeSpec.onTrWire
      (fun z => composedRec_trWire zeroTreeSpec z)
    obtain ⟨hl1, ha, hb, hcc⟩ := zeroNode3_inj h'
    have hdeq := trWireHeaderData_code_inj (zeroListList_inj hl1)
    cases x; cases y; dsimp only at hdeq ha hb hcc ih1 ih2 ih3
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hdeq
    rw [ih1 _ ha, ih2 _ hb, ih3 _ hcc]

/-! ## 7. `tagTerm` and Basic Properties -/

/-- Tagged `Concat`-headed term carrying concrete bytes `v` and an injective zero-byte payload
guarded by `zeroPad M` (disjoint from every term of depth `≤ M` when `M ≥ 1`). -/
@[expose] def tagTerm (M : Nat) (payload : DY.Bytes) (v : HwBytes) : DY.Bytes :=
  DY.Concat.concat (litOf v) (DY.Concat.concat (zeroPad M) payload)

theorem tagTerm_gamma (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (M : Nat) {payload : DY.Bytes} (hp : gamma interp S g payload = []) (v : HwBytes) :
    gamma interp S g (tagTerm M payload v) = v := by
  simp [tagTerm, gamma_concat, gamma_litOf, zeroPad_gamma, hp]

theorem tagTerm_length (M : Nat) {payload : DY.Bytes} (hp : payload.length = 0) (v : HwBytes) :
    (tagTerm M payload v).length = v.length := by
  simp [tagTerm, DY.Concat.length_concat, length_litOf, zeroPad_length, hp]

theorem tagTerm_attackerKnows (tr : ExecTrace) (M : Nat) {payload : DY.Bytes}
    (hp : payload.AttackerKnows tr) (v : HwBytes) :
    (tagTerm M payload v).AttackerKnows tr :=
  attackerKnows_concat (attackerKnows_litOf tr v)
    (attackerKnows_concat (zeroPad_attackerKnows tr M) hp)

theorem tagTerm_view?_none (F : Type → Type) [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (M : Nat) (payload : DY.Bytes) (v : HwBytes)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := F)
      (DY.ALaCarte.SubFunctorTC.inj (f := DY.Concat.Concat.SubF) (g := DY.BytesF)
        ({ lhs := litOf v, rhs := DY.Concat.concat (zeroPad M) payload } :
          DY.Concat.Concat.SubF DY.Bytes)) = none := by rfl) :
    (tagTerm M payload v).view? F = none := by
  change (({ lhs := litOf v, rhs := DY.Concat.concat (zeroPad M) payload } :
    DY.Concat.Concat.SubF DY.Bytes).pack).view? F = none
  exact DY.BytesView.view?_pack_eq_none F _ h

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
