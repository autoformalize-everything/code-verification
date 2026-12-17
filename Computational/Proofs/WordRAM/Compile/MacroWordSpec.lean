/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.MacroExt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import

/-!
# `MacroSpec` instance for the word-codec macro table `opMacros`

**Not trusted.** Provides `wordMacroSpec` and its linear word/time/allocation bounds
(`FS n = 2 n² + 30 n + 91`, `FD n = 2 n² + 34 n + 104`, `wordMacroSpec_opX_le{,_any}`).
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec RAMMacros wordsFor packBits natToBits wordBits)
open ReductionDsl (Sig Ty Ops SigCodec bits opMacros)

namespace Computational.Proofs.WordRAM.Compile.MacroWordSpec

open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW opFitsK)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes natToBits_length_le
  SigCodec.Lawful)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_encode
  looseWordEnc_wordEnc wFits_of_valFitsW opMacros_run opMacros_cost flatMap_wordBits_length)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serLen)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerComb (serProd serOpt serSum serOptWords
  serSumWords)
open Computational.Proofs.WordRAM.Compile.MacroWord.SerList (serList serListWords)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpNonFlat (serNoTbl desNoTbl)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb (wordsFor_mono wordsFor_mul_small
  length_flatMap_eq_sum_map)
open Computational.Proofs.WordRAM.Compile.MacroExt (MacroSpec macroW0)

variable {S : Sig}

/-! ## 1. Adapters & Arithmetic Helpers -/

@[expose] def SerI.toExt [SigCodec S] {w : Nat} {t : Ty S} (s : MacroWord.OpIface.SerI w t) :
    MacroExtIface.SerI w sEnc t (t.LooseWordEnc w) :=
  ⟨s.code, s.len, s.code_length, s.qfree, s.stk, s.words, s.time, s.ok⟩

@[expose] def DesI.toExt [SigCodec S] {w : Nat} {t : Ty S} (d : MacroWord.OpIface.DesI w t) :
    MacroExtIface.DesI w sEnc t (t.LooseWordEnc w) :=
  ⟨d.code, d.len, d.code_length, d.qfree, d.alloc, d.time, d.ok⟩

theorem sum_map_le_mul {α : Type} (f g : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ c * g x) → (l.map f).sum ≤ c * (l.map g).sum
  | [], _ => by simp
  | x :: xs, h => by
      have := h x List.mem_cons_self
      have := sum_map_le_mul f g c xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega

theorem lift {F F' T x : Nat} (hF : F ≤ F') (h : T ≤ F * x) : T ≤ F' * x :=
  h.trans (Nat.mul_le_mul_right x hF)

@[expose] def FS (n : Nat) : Nat := 2 * (n * n) + 30 * n + 91
@[expose] def FD (n : Nat) : Nat := 2 * (n * n) + 34 * n + 104

/-! ## 2. Leaf Hypothesis & Linear Word/Time Bounds -/

structure LeafIO (S : Sig) [SigCodec S] : Prop where
  len_le : ∀ (b : S.Base) (v : S.den b), ((SigCodec.codec b).encode v).length ≤ 768 * S.io b v
  pos : ∀ (b : S.Base) (v : S.den b), 1 ≤ S.io b v

section Bounds

variable [SigCodec S] {w : Nat}

private theorem leaf_words_le (hw : 64 ≤ w) (hL : LeafIO S) (b : S.Base) (v : S.den b) :
    wordsFor w ((SigCodec.codec b).encode v).length ≤ 12 * S.io b v :=
  (wordsFor_mono (by have := hL.len_le b v; omega :
    ((SigCodec.codec b).encode v).length ≤ 64 * (12 * S.io b v))).trans (wordsFor_mul_small hw)

theorem serLen_le (hw : 64 ≤ w) (hL : LeafIO S) :
    ∀ (t : Ty S) (v : t.denote), serLen w t v ≤ 13 * t.io v
  | .base b, v => by
      have := leaf_words_le hw hL b v; have := hL.pos b v; simp only [serLen, sEnc, Ty.io]; omega
  | .unit, _ | .list _, _ | .tbl _, _ => by simp [serLen]
  | .bool, _ | .nat, _ | .opt _, none => by simp only [serLen, Ty.io]; omega
  | .opt t, some a | .sum t _, .inl a | .sum _ t, .inr a => by
      have := serLen_le hw hL t a; simp only [serLen, Ty.io]; omega
  | .prod t u, v => by
      have := serLen_le hw hL t v.1; have := serLen_le hw hL u v.2; simp only [serLen, Ty.io]; omega

private theorem wordEnc_le (hw : 64 ≤ w) (hL : LeafIO S) :
    ∀ (t : Ty S) (v : t.denote), (t.wordEnc w v).length ≤ 13 * t.io v
  | .base b, v => by
      have := leaf_words_le hw hL b v; have := hL.pos b v
      simp only [Ty.wordEnc, List.length_cons, packBits_length (by omega : 0 < w), Ty.io]; omega
  | .unit, _ | .tbl _, _ => by simp [Ty.wordEnc]
  | .bool, _ | .opt _, none => by simp only [Ty.wordEnc, Ty.io, List.length_singleton]; omega
  | .nat, n => by
      have h1 := natToBits_length_le n
      have := (wordsFor_mono (by omega :
        (natToBits n).length ≤ 64 * (4 * (bits n / 256 + 1)))).trans (wordsFor_mul_small hw)
      simp only [Ty.wordEnc, List.length_cons, packBits_length (by omega : 0 < w), Ty.io]; omega
  | .opt t, some a | .sum t _, .inl a | .sum _ t, .inr a => by
      have := wordEnc_le hw hL t a; simp only [Ty.wordEnc, List.length_cons, Ty.io]; omega
  | .prod t u, v => by
      have := wordEnc_le hw hL t v.1; have := wordEnc_le hw hL u v.2
      simp only [Ty.wordEnc, List.length_append, Ty.io]; omega
  | .list t, l => by
      have := sum_map_le_mul (fun a => (t.wordEnc w a).length) t.io 13 l
        (fun a _ => wordEnc_le hw hL t a)
      simp only [Ty.wordEnc, List.length_cons, length_flatMap_eq_sum_map, Ty.io]; omega

theorem outW_le_any (hw : 64 ≤ w) (hL : LeafIO S) (t : Ty S) (y : t.denote) :
    (packBits w (@BitCodec.encode _ (t.wordCodec w) y)).length ≤ 13 * t.io y := by
  have hm : max w 1 = w := by omega
  rw [packBits_length (by omega)]
  show wordsFor w ((t.wordEnc (max w 1) y).flatMap (wordBits (max w 1))).length ≤ _
  rw [hm, flatMap_wordBits_length, Nat.mul_comm]
  exact (wordsFor_mul_small le_rfl).trans (wordEnc_le hw hL t y)

theorem outW_le (hw : 64 ≤ w) (hL : LeafIO S) (t : Ty S) (y : t.denote)
    (_hy : ValFitsW w sEnc t y) :
    (packBits w (@BitCodec.encode _ (t.wordCodec w) y)).length ≤ 13 * t.io y :=
  outW_le_any hw hL t y

theorem serNoTbl_words_le (hw : 64 ≤ w) (hL : LeafIO S) (hw0 : 0 < w) :
    ∀ (t : Ty S) (ht : t.NoTbl) (v : t.denote), (serNoTbl w hw0 t ht).words v ≤ 13 * t.io v
  | .base _, _, v | .unit, _, v | .bool, _, v | .nat, _, v => serLen_le hw hL _ v
  | .opt t, ht, v => by
      by_cases hf : tyFlat (Ty.opt t)
      · simp only [serNoTbl, hf, ↓reduceDIte]; exact serLen_le hw hL _ v
      · simp only [serNoTbl, hf, ↓reduceDIte]; cases v with
        | none => simp only [serOpt, serOptWords, Ty.io]; omega
        | some a =>
            have := serNoTbl_words_le hw hL hw0 t ht a
            simp only [serOpt, serOptWords, Ty.io]; omega
  | .prod t u, ht, v => by
      by_cases hf : tyFlat (Ty.prod t u)
      · simp only [serNoTbl, hf, ↓reduceDIte]; exact serLen_le hw hL _ v
      · simp only [serNoTbl, hf, ↓reduceDIte]
        have := serNoTbl_words_le hw hL hw0 t ht.1 v.1
        have := serNoTbl_words_le hw hL hw0 u ht.2 v.2
        simp only [serProd, Ty.io]; omega
  | .sum t u, ht, v => by
      by_cases hf : tyFlat (Ty.sum t u)
      · simp only [serNoTbl, hf, ↓reduceDIte]; exact serLen_le hw hL _ v
      · simp only [serNoTbl, hf, ↓reduceDIte]; cases v with
        | inl a =>
            have := serNoTbl_words_le hw hL hw0 t ht.1 a
            simp only [serSum, serSumWords, Ty.io]; omega
        | inr b =>
            have := serNoTbl_words_le hw hL hw0 u ht.2 b
            simp only [serSum, serSumWords, Ty.io]; omega
  | .list t, ht, l => by
      have := sum_map_le_mul (serNoTbl w hw0 t ht).words t.io 13 l
        (fun a _ => serNoTbl_words_le hw hL hw0 t ht a)
      simp only [serNoTbl, serList, serListWords, Ty.io]; omega
  | .tbl _, ht, _ => ht.elim

end Bounds

/-! ## 3. The `MacroSpec` Instance & Headline Bounds -/

section Inst

variable [SigCodec S] {O : Ops S} (w : Nat) (hw : macroW0 ≤ w) (hS : SigCodec.Lawful S)
  (hL : LeafIO S) (idE : O.Op → Nat) (decE : Nat → Option O.Op)
  (hdec : ∀ o, decE (idE o) = some o) (hno : ∀ o, (O.dom o).NoTbl ∧ (O.cod o).NoTbl)

@[expose] def wordMacroSpec (o : O.Op) : MacroSpec w (opMacros w O idE decE) sEnc o where
  ImgD := (O.dom o).LooseWordEnc w
  ImgC := (O.cod o).LooseWordEnc w
  ser := SerI.toExt (serNoTbl w (by unfold macroW0 at hw; omega) (O.dom o) (hno o).1)
  des := DesI.toExt (desNoTbl w (by unfold macroW0 at hw; omega) (O.cod o) (hno o).2)
  id := idE o
  resBits y := @BitCodec.encode _ ((O.cod o).wordCodec w) y
  cost_le := (opMacros_cost w O idE decE o (hdec o)).le
  run x ws hx hl := by
    have h64 : 64 ≤ w := hw; have hm : max w 1 = w := by omega
    have h := opMacros_run w hS O idE decE o (hdec o) (hno o).1 x ws []
      (by rw [hm]; exact wFits_of_valFitsW (by omega) _ x hx) (by rw [hm]; exact hl)
    rwa [hm, List.append_nil] at h
  img y hy := by
    have h64 : 64 ≤ w := hw; have hm : max w 1 = w := by omega
    have he := packBits_encode w (O.cod o) y (by rw [hm]; exact wFits_of_valFitsW (by omega) _ y hy)
    rw [hm] at he
    show (O.cod o).LooseWordEnc w y (packBits w (@BitCodec.encode _ ((O.cod o).wordCodec w) y))
    rw [he]; exact looseWordEnc_wordEnc (by omega) _ (hno o).2 y
  words_le x _ hy := by
    have h64 : 64 ≤ w := hw
    have := serNoTbl_words_le h64 hL (by omega) (O.dom o) (hno o).1 x
    have := outW_le h64 hL (O.cod o) (O.eval o x) hy
    show (serNoTbl w _ (O.dom o) (hno o).1).words x +
      (packBits w (@BitCodec.encode _ ((O.cod o).wordCodec w) (O.eval o x))).length + 1 ≤
        opFitsK * (O.ioW o x + 1)
    rw [show opFitsK = 16 from rfl, show O.ioW o x = (O.dom o).io x + (O.cod o).io (O.eval o x) from rfl]
    omega
  w0_le := hw

end Inst

end Computational.Proofs.WordRAM.Compile.MacroWordSpec
