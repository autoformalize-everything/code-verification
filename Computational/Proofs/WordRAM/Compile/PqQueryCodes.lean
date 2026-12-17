/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.QueryCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LenGuard  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.UnifSamp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompileOn  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Generic word-capped query code with a global answer-length guard (`PqQueryCodes`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqQueryCodes

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Iface SigCodec wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Interface (numRegs ValFitsW wireSpec)
open Phase (regC regT)
open SpecG (AGuardOK)
open QueryG (regQ)
open QueryCodec (NoNatTbl ValFlat valFlat_of_tyFlat)
open MacroWord.Ser (sEnc)
open DslWordCodecProofs (encode_length le_wordsFor_mul packBits_length)
open CodeSizeCompile (SmallP)
open LenGuard (lenGuardBlk lenGuardOK)
open UnifSamp (wordCap)
open GsuppFiniteA (fsWordA)
open DslBitCodecProofs (tyFlat)
open OracleSpec

theorem wordCap_lt_two_pow (w : Nat) : wordCap w < 2 ^ w := by
  unfold wordCap; have := Nat.two_pow_pos w; bound_solve

private theorem valFitsW_of_wordEnc_lt {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) :
    ∀ (t : Ty S), NoNatTbl t → ∀ (y : t.denote), ValFlat t y →
      (t.wordEnc w y).length * w < 2 ^ w → ValFitsW w sEnc t y
  | .base b, _, y, _, hy => by
      have hlen : ((Ty.base b : Ty S).wordEnc w y).length =
          wordsFor w ((SigCodec.codec b).encode y).length + 1 := by
        simp only [Ty.wordEnc, List.length_cons, packBits_length hw]
      have := le_wordsFor_mul hw ((SigCodec.codec b).encode y).length
      rw [hlen, Nat.add_mul, Nat.one_mul] at hy
      show ((SigCodec.codec b).encode y).length < 2 ^ w; bound_solve
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, h, _, _, _ | .tbl _, h, _, _, _ => h.elim
  | .list _, _, _, hvf, _ => hvf.elim
  | .opt t, h, some a, hvf, hy => valFitsW_of_wordEnc_lt hw t h a hvf
      (by simp only [Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hy; bound_solve)
  | .prod t u, h, y, hvf, hy => by
      simp only [Ty.wordEnc, List.length_append, Nat.add_mul] at hy
      exact ⟨valFitsW_of_wordEnc_lt hw t h.1 y.1 hvf.1 (by bound_solve),
        valFitsW_of_wordEnc_lt hw u h.2 y.2 hvf.2 (by bound_solve)⟩
  | .sum t _, h, .inl a, hvf, hy => valFitsW_of_wordEnc_lt hw t h.1 a hvf
      (by simp only [Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hy; bound_solve)
  | .sum _ u, h, .inr b, hvf, hy => valFitsW_of_wordEnc_lt hw u h.2 b hvf
      (by simp only [Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hy; bound_solve)

variable {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}

@[expose] def capTag (w : Nat) {τ : Type} (tagEnc : τ → Nat) (g : τ) : Nat := min (tagEnc g) (wordCap w)

theorem capTag_le (w : Nat) {τ : Type} (tagEnc : τ → Nat) (g : τ) :
    capTag w tagEnc g ≤ wordCap w := Nat.min_le_right _ _

theorem capTag_of_le {w : Nat} {τ : Type} {tagEnc : τ → Nat} {g : τ} (h : tagEnc g ≤ wordCap w) :
    capTag w tagEnc g = tagEnc g := Nat.min_eq_left h

@[expose] def pqGuardD : Fin numRegs := ⟨2, by decide⟩
@[expose] def pqGuardK : Fin numRegs := ⟨9, by decide⟩

@[expose] def pqLenGuardBlk (B o : Nat) : List (RAMInstr numRegs) :=
  lenGuardBlk o B regQ regT pqGuardD pqGuardK

theorem pqLenGuardBlk_length (B o : Nat) : (pqLenGuardBlk B o).length = 5 := rfl

theorem sp_pqLenGuardBlk {N B o : Nat} (hB : B ≤ N) (ho : o + 5 ≤ N) :
    (pqLenGuardBlk B o).length = 5 ∧ SmallP N (pqLenGuardBlk B o) :=
  ⟨rfl, by simp only [pqLenGuardBlk, lenGuardBlk, SmallP,
    Computational.Proofs.WordRAM.Compile.CodeSizeCompile.SmallF, true_and, and_true]; bound_solve⟩

theorem pqLenGuardOK {I : Iface S T} {w B : Nat} {M : RAMMacros}
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (hB : Fits w B)
    {p : RAMProgram numRegs} {o : Nat} (hblk : BlockAt p o (pqLenGuardBlk B o)) :
    @AGuardOK _ _ _ I w M (fsWordA w B I)
      (wordSigmaCodec w I.dom tagEnc tagDec) (wordAnsCodec w I.dom I.cod tagEnc tagDec)
      p o 5 regQ regC regT (fun _ => 4) :=
  letI := wordSigmaCodec w I.dom tagEnc tagDec
  letI : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tagEnc tagDec
  lenGuardOK (fun g _ y => (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => List.length_append) hB hblk (by decide)
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ⟨by decide, by decide⟩ ⟨by decide, by decide⟩

theorem fsWordA_valFits {I : Iface S T} {w B : Nat} (hw : 0 < w) (hB : Fits w B) (g : I.Tag)
    (hcodFlat : tyFlat (I.cod g)) (hcodNo : NoNatTbl (I.cod g))
    (x : (I.dom g).denote) (y : (I.cod g).denote) (hy : fsWordA w B I g x y) :
    ValFitsW w sEnc (I.cod g) y ∧ ValFlat (I.cod g) y := by
  have hflat := valFlat_of_tyFlat (I.cod g) hcodFlat y
  refine ⟨valFitsW_of_wordEnc_lt hw (I.cod g) hcodNo y hflat ?_, hflat⟩
  have he := encode_length w (I.cod g) y
  rw [Nat.max_eq_left hw] at he; unfold fsWordA at hy; unfold Fits at hB; bound_solve

@[expose] def TagSmall (w : Nat) {τ : Type} (tagEnc : τ → Nat) (g : τ) : Prop := tagEnc g ≤ wordCap w

end Computational.Proofs.WordRAM.Compile.PqQueryCodes
