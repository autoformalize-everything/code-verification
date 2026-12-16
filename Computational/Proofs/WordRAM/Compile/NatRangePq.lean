/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRangeHooks  -- proof-setup: allow-public-import
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs

/-!
# `NatRange` operator hooks for `pqAtomicOps` (`NatRangePq`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.NatRange (OpHooks Shp)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (CapSound fitB genOpHooks genOpHooks_sound
  lenCap ofB overrideHooks override_sound)
open ReductionDsl (AtomicPureOp OpsSizeHonest SigIoCapSound pqAtomicOps pqAtomicSig)

namespace Computational.Proofs.WordRAM.Compile.NatRangePq

open _root_.ReductionDsl (Ty Ops OpsSizeHonest SigIoCapSound pqAtomicSig pqAtomicOps AtomicPureOp)

@[expose] def isLenOp : AtomicPureOp → Bool
  | .pbytesLen _ | .bytesLen _ | .finVal _ => true
  | _ => false

@[expose] def lenShp (cap : pqAtomicSig.Base → Nat → Nat) :
    (o : AtomicPureOp) → Shp (pqAtomicOps.dom o) → Shp (pqAtomicOps.cod o)
  | .pbytesLen w, s | .bytesLen w, s => (w : Nat) * (show Nat × Nat from s).1
  | .finVal n, _ => n
  | o, s => (genOpHooks pqAtomicOps cap).opShp o s

@[expose] def pqLenHooks (cap : pqAtomicSig.Base → Nat → Nat) : OpHooks pqAtomicOps where
  opShp := lenShp cap
  opIo := (genOpHooks pqAtomicOps cap).opIo

@[expose] def pqOpHooks (cap : pqAtomicSig.Base → Nat → Nat) : OpHooks pqAtomicOps :=
  overrideHooks (genOpHooks pqAtomicOps cap) (pqLenHooks cap) isLenOp

private theorem len_le_blocks (n w : Nat) (hw : 0 < w) : n ≤ w * ((n + w - 1) / w) := by
  have := Nat.div_add_mod (n + w - 1) w; have := Nat.mod_lt (n + w - 1) hw; omega

theorem pqOpHooks_sound (enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool)
    (cap : pqAtomicSig.Base → Nat → Nat) (hcap : CapSound enc cap)
    (hO : OpsSizeHonest pqAtomicOps) (hSig : SigIoCapSound pqAtomicSig) :
    (pqOpHooks cap).Sound enc := by
  have hG := genOpHooks_sound enc pqAtomicOps cap hcap hO hSig
  refine override_sound enc (genOpHooks pqAtomicOps cap) (pqLenHooks cap) isLenOp hG
    fun o ho s x hx => ⟨?_, (hG o s x hx).2⟩
  cases o <;> simp only [isLenOp, Bool.false_eq_true] at ho
  · rename_i w; change x.length ≤ _
    exact Nat.le_trans (len_le_blocks _ _ w.pos)
      (Nat.mul_le_mul_left _ (by simpa [pqAtomicSig, _root_.ReductionDsl.atomicSig,
        _root_.ReductionDsl.AtomicSort.blocks] using hx.1))
  · rename_i w; change x.length ≤ _
    exact Nat.le_trans (len_le_blocks _ _ w.pos)
      (Nat.mul_le_mul_left _ (by simpa [pqAtomicSig, _root_.ReductionDsl.atomicSig,
        _root_.ReductionDsl.AtomicSort.blocks] using hx.1))
  · exact Nat.le_of_lt x.isLt

theorem pqOpHooks_opShp (cap : pqAtomicSig.Base → Nat → Nat) (o : AtomicPureOp)
    (s : Shp (pqAtomicOps.dom o)) :
    (pqOpHooks cap).opShp o s =
      if isLenOp o then lenShp cap o s
      else ofB cap (fitB _ s + pqAtomicOps.cost o) (pqAtomicOps.cod o) := rfl

theorem pqOpHooks_opIo (cap : pqAtomicSig.Base → Nat → Nat) (o : AtomicPureOp)
    (s : Shp (pqAtomicOps.dom o)) :
    (pqOpHooks cap).opIo o s =
      (pqAtomicOps.dom o).ioCap (fitB _ s) +
        (pqAtomicOps.cod o).ioCap (fitB _ s + pqAtomicOps.cost o) := by
  simp only [pqOpHooks, overrideHooks, pqLenHooks, genOpHooks]; split <;> rfl

@[expose] def pqCap : pqAtomicSig.Base → Nat → Nat := lenCap 768

theorem atomicSort_ioCap_mono (b : _root_.ReductionDsl.AtomicSort) {W W' : Nat} (h : W ≤ W') :
    b.ioCap W ≤ b.ioCap W' := by
  have hp : ∀ k, (W + 1) ^ k ≤ (W' + 1) ^ k := fun k => Nat.pow_le_pow_left (by omega) k
  have hd : ∀ n, (n * W + 31) / 32 ≤ (n * W' + 31) / 32 := fun n =>
    Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)
  have hf : W / 256 ≤ W' / 256 := Nat.div_le_div_right h
  cases b <;> simp only [_root_.ReductionDsl.AtomicSort.ioCap] <;>
    first | omega | exact Nat.add_le_add_right (hd _) _ | exact Nat.mul_le_mul_left _ (hp _)

theorem pqCap_mono : ∀ b B B', B ≤ B' → pqCap b B ≤ pqCap b B' := fun b _ _ h =>
  Nat.mul_le_mul_left 768 (atomicSort_ioCap_mono b h)

@[expose] def pbW : pqAtomicSig.Base → Nat
  | .pbytes w | .bytes w => w.val
  | .ghostSt | .binSt => 2 ^ 32
  | _ => 0

end Computational.Proofs.WordRAM.Compile.NatRangePq
