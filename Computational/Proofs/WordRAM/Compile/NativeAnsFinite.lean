/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Native.PqAnsBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import

/-! # Finiteness of native answer caps (`NativeAnsFinite`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NativeAnsFinite

open _root_.ReductionDsl (Sig Ty Iface SigCodec pqAtomicSig)
open _root_.MainSecurity (BitCodec)
open OracleSpec
open MacroWord.Ser (sEnc)
open Native.Layout (Lay layEnc)
open Native.PqAnsBridge (layNoNat PqIfaceAnsBridge)

private theorem layEnc_finite {S : Sig} (enc : (b : S.Base) → S.den b → List Bool)
    (hinj : ∀ b, Function.Injective (enc b)) :
    ∀ {t : Ty S} (L : Lay t), layNoNat L = true →
      ∀ N : Nat, {v : t.denote | (layEnc enc L v).length ≤ N}.Finite
  | _, .unit, _, _ | _, .bool, _, _ => Set.toFinite _
  | _, .base b _, _, N => ((List.finite_length_le Bool N).preimage (hinj b).injOn).subset fun _ hv => by
      simp only [Set.mem_ofPred_eq, layEnc] at hv; exact hv
  | _, .opt L, h, N =>
      ((Set.finite_singleton none).union ((layEnc_finite enc hinj L h N).image some)).subset fun
        | none, _ => Or.inl rfl
        | some a, ha => Or.inr ⟨a, by simp only [Set.mem_ofPred_eq, layEnc, List.length_cons] at ha ⊢; omega, rfl⟩
  | _, .prod L M, h, N => by
      simp only [layNoNat, Bool.and_eq_true] at h
      refine ((layEnc_finite enc hinj L h.1 N).prod (layEnc_finite enc hinj M h.2 N)).subset fun ⟨a, b⟩ hab => ?_
      simp only [Set.mem_ofPred_eq, layEnc, List.length_append] at hab
      exact ⟨by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega⟩
  | _, .sum L M, h, N => by
      simp only [layNoNat, Bool.and_eq_true] at h
      refine (((layEnc_finite enc hinj L h.1 N).image Sum.inl).union
        ((layEnc_finite enc hinj M h.2 N).image Sum.inr)).subset fun
        | .inl a, hab => Or.inl ⟨a, by simp only [Set.mem_ofPred_eq, layEnc, List.length_cons] at hab ⊢; omega, rfl⟩
        | .inr b, hab => Or.inr ⟨b, by simp only [Set.mem_ofPred_eq, layEnc, List.length_cons] at hab ⊢; omega, rfl⟩
  | _, .nat, h, _ | _, .natFix _, h, _ | _, .list _, h, _ | _, .tag _, h, _ =>
      absurd h (by simp only [layNoNat]; decide)

private theorem sEnc_injective {S : Sig} [SigCodec S] (hS : DslBitCodecProofs.SigCodec.Lawful S)
    (b : S.Base) : Function.Injective (sEnc (S := S) b) := fun x y hxy => by
  have hx := hS b x []; have hy := hS b y []
  change (SigCodec.codec b).encode x = (SigCodec.codec b).encode y at hxy
  rw [hxy, hy] at hx; exact (Prod.mk.inj (Option.some.inj hx)).1.symm

/-- `nativeAnsA cap` accepts finitely many answers per query, for every PQ answer bridge. -/
theorem nativeAnsA_finite {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : PqIfaceAnsBridge I W) (cap : Nat) (g : I.Tag) (x : (I.dom g).denote) :
    {y | B.nativeAnsA cap g x y}.Finite :=
  layEnc_finite sEnc (sEnc_injective PqSingleStage.pqLawful) (B.codLay g) (B.noNat g) cap

end Computational.Proofs.WordRAM.Compile.NativeAnsFinite
