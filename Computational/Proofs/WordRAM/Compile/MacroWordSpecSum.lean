/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroE2E  -- proof-setup: allow-public-import

/-! # `MacroSpec` for the combined op + sampler macro table (`MacroWordSpecSum`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroWordSpecSum

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Sig Ops SigCodec Samplers opSampMacros)
open DslBitCodecProofs (SigCodec.Lawful)
open DslWordCodecProofs (wFits_of_valFitsW opSampMacros_run_op opSampMacros_cost)
open MacroWord.Ser (sEnc)
open MacroWord.OpNonFlat (serNoTbl desNoTbl)
open MacroExt (MacroSpec macroW0 macroOpX)
open MacroWordSpec (wordMacroSpec LeafIO SerI.toExt DesI.toExt)

section Inst
variable {S : Sig} [SigCodec S] {O : Ops S} {X : Samplers S}

@[expose] def decL (dec : Nat → Option (O.Op ⊕ X.Samp)) : Nat → Option O.Op :=
  fun n => match dec n with | some (.inl o) => some o | _ => none

omit [SigCodec S] in
theorem decL_enc (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i) (o : O.Op) : decL dec (enc (.inl o)) = some o := by
  simp [decL, hdec]

@[expose] def wordMacroSpecSum (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i) (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl) (o : O.Op) :
    MacroSpec w (opSampMacros w O X enc dec) sEnc o where
  ImgD := (O.dom o).LooseWordEnc w
  ImgC := (O.cod o).LooseWordEnc w
  ser := SerI.toExt (serNoTbl w (by unfold macroW0 at hw; omega) (O.dom o) (hno o).1)
  des := DesI.toExt (desNoTbl w (by unfold macroW0 at hw; omega) (O.cod o) (hno o).2)
  id := enc (.inl o)
  resBits y := @BitCodec.encode _ ((O.cod o).wordCodec w) y
  cost_le := (opSampMacros_cost w O X enc dec (.inl o) (hdec _)).le
  run x ws hx hl := by
    have h64 : 64 ≤ w := hw; have hm : max w 1 = w := by omega
    have h := opSampMacros_run_op w hS O X enc dec o (hdec _) (hno o).1 x ws []
      (by rw [hm]; exact wFits_of_valFitsW (by omega) _ x hx) (by rw [hm]; exact hl)
    rwa [hm, List.append_nil] at h
  img y hy := (wordMacroSpec w hw hS hL (fun o => enc (.inl o)) (decL dec) (decL_enc enc dec hdec) hno o).img y hy
  words_le x hx hy := (wordMacroSpec w hw hS hL (fun o => enc (.inl o)) (decL dec) (decL_enc enc dec hdec) hno o).words_le x hx hy
  w0_le := hw

theorem macroOpX_sum_eq (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S) (hL : LeafIO S)
    (enc : O.Op ⊕ X.Samp → Nat) (dec : Nat → Option (O.Op ⊕ X.Samp))
    (hdec : ∀ i, dec (enc i) = some i) (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl) (o : O.Op)
    (x : (O.dom o).denote) :
    macroOpX (wordMacroSpecSum w hw hS hL enc dec hdec hno o) x =
      macroOpX (wordMacroSpec w hw hS hL (fun o => enc (.inl o)) (decL dec) (decL_enc enc dec hdec) hno o) x := rfl
end Inst

end Computational.Proofs.WordRAM.Compile.MacroWordSpecSum
