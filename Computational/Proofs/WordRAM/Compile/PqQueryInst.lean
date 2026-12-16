/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.PqQueryCodes  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroE2E  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # PQXDH query-tag codes and interface shape facts (`PqQueryInst`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqQueryInst

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Ty Iface pqAtomicSig)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqPrfMkIface pqPrfHmacIface)
open DslBitCodecProofs (tyNodes)
open OracleSpec

@[expose] def pbTy : Ty pqAtomicSig → Bool
  | .base (.pbytes _) | .unit | .bool => true
  | .opt t => pbTy t
  | .prod t u => pbTy t && pbTy u
  | _ => false

@[expose] def hasPB : Ty pqAtomicSig → Bool
  | .base (.pbytes _) => true
  | .opt t => hasPB t
  | .prod t u => hasPB t || hasPB u
  | _ => false

theorem encode_uint8_list_length : ∀ x : List UInt8,
    (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) x).length = 9 * x.length + 1
  | [] => rfl
  | _ :: l => by
      have := encode_uint8_list_length l
      simp only [BitCodec.encode, MainSecurity.instBitCodecList.encodeList, List.length_cons,
        List.length_append, List.length_ofFn] at *; bound_solve

structure TagCode (τ : Type) where
  enc : τ → Nat
  dec : Nat → Option τ
  dec_enc : ∀ g, dec (enc g) = some g

structure PqShape {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) : Prop where
  dom : ∀ g, pbTy (I.dom g) = true
  cod : ∀ g, pbTy (I.cod g) = true
  has : ∀ g, hasPB (I.dom g) = true
  nd : ∀ g, tyNodes (I.dom g) ≤ 9
  nc : ∀ g, tyNodes (I.cod g) ≤ 9

private def shapeB (d c : Ty pqAtomicSig) : Bool :=
  pbTy d && pbTy c && hasPB d && Nat.ble (tyNodes d) 9 && Nat.ble (tyNodes c) 9

private theorem PqShape.of_shapeB {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (h : ∀ g, shapeB (I.dom g) (I.cod g) = true) : PqShape I :=
  have h' : ∀ g, pbTy (I.dom g) = true ∧ pbTy (I.cod g) = true ∧ hasPB (I.dom g) = true ∧
      tyNodes (I.dom g) ≤ 9 ∧ tyNodes (I.cod g) ≤ 9 := fun g => by
    have := h g; simp only [shapeB, Bool.and_eq_true, Nat.ble_eq] at this
    exact ⟨this.1.1.1.1, this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩
  ⟨fun g => (h' g).1, fun g => (h' g).2.1, fun g => (h' g).2.2.1, fun g => (h' g).2.2.2.1,
   fun g => (h' g).2.2.2.2⟩

private theorem authP_shapeB : ∀ t : AuthPTag, shapeB t.dom t.cod = true
  | .inl t => by cases t <;> rfl
  | .inr t => by cases t <;> rfl

theorem pqAuthPrimIface_shape : PqShape pqAuthPrimIface := PqShape.of_shapeB authP_shapeB
theorem pqPrfMkIface_shape : PqShape pqPrfMkIface :=
  PqShape.of_shapeB fun | .inl t => authP_shapeB t | .inr _ => rfl
theorem pqPrfHmacIface_shape : PqShape pqPrfHmacIface :=
  PqShape.of_shapeB fun | .inl t => authP_shapeB t | .inr _ => rfl

end Computational.Proofs.WordRAM.Compile.PqQueryInst
