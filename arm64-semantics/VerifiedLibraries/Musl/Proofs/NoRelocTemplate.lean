/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import ProofLib.Arm64.V4.Arm64AtomBridge

/-!
# Canonical Zero-Relocation `CodeAtom` Template Matcher (`VerifiedLibraries.Musl.Proofs.NoRelocTemplate`)

Provides a decidable byte/relocation/alignment matcher `matchesNoRelocAtom` and a placement-transport
entailment `codeAtomLoaded_of_matchesNoRelocAtom` so any zero-relocation `CodeAtom` in a downstream
static binary matching a canonical verified template inherits its V4 lowering and `AbiCallOk`
contracts regardless of `AtomId`, `debugName`, or stronger alignment (`8`, `16`, ...).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4

public section

/-- Decidable check that `atom` matches a zero-relocation canonical template `canon`:
    identical machine-code bytes, zero relocations, and effective alignment divisible by `4`. -/
@[expose] def matchesNoRelocAtom (canon atom : CodeAtom) : Bool :=
  atom.bytes == canon.bytes && atom.relocs.isEmpty && (Nat.max atom.align 4 % 4 == 0)

/-- Remapped `LinkPlacement` sending every `AtomId` to `pl.atomAddr id` (used to transport
    zero-relocation canonical template proofs onto arbitrary `CodeAtom`s). -/
@[expose] def constAtomAddrPlacement (id : AtomId) (pl : LinkPlacement) : LinkPlacement :=
  { pl with atomAddr := fun _ => pl.atomAddr id }

/-- AAPCS64 calling conventions for 1-, 2-, 3-, and 5-argument integer-returning templates. -/
@[expose] def tplCc1_1 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
@[expose] def tplCc2_1 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
@[expose] def tplCc3_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false
@[expose] def tplCc5_1 : CallConv Arm64Loc := aapcs64CallConv 5 1 0 0 false

theorem callConvToCallSig?_tplCc1_1 (sn : Nat) :
    callConvToCallSig? tplCc1_1 sn .sysv = some (CallSig.c 1 1 sn .sysv) := rfl

theorem callConvToCallSig?_tplCc2_1 (sn : Nat) :
    callConvToCallSig? tplCc2_1 sn .sysv = some (CallSig.c 2 1 sn .sysv) := rfl

theorem callConvToCallSig?_tplCc3_1 (sn : Nat) :
    callConvToCallSig? tplCc3_1 sn .sysv = some (CallSig.c 3 1 sn .sysv) := rfl

theorem callConvToCallSig?_tplCc5_1 (sn : Nat) :
    callConvToCallSig? tplCc5_1 sn .sysv = some (CallSig.c 5 1 sn .sysv) := rfl

end

private theorem relaxableAdrpAddAt_nil (atom : CodeAtom) (hrel : atom.relocs = []) (off : Nat) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt relocSiteAt
  rw [hrel]; rfl

private theorem relaxableGotPairAt_nil (atom : CodeAtom) (hrel : atom.relocs = []) (off : Nat) :
    relaxableGotPairAt atom off = none := by
  unfold relaxableGotPairAt relocSiteAt
  rw [hrel]; rfl

private theorem relaxableTlsIePairAt_nil (atom : CodeAtom) (hrel : atom.relocs = []) (off : Nat) :
    relaxableTlsIePairAt atom off = none := by
  unfold relaxableTlsIePairAt relocSiteAt
  rw [hrel]; rfl

private theorem codeAtomRealizesWords_noReloc_eq (a b : CodeAtom) (pl1 pl2 : LinkPlacement)
    (base : BitVec 64) (hrel1 : a.relocs = []) (hrel2 : b.relocs = []) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a pl1 base n off atomRest sliceRest =
        codeAtomRealizesWords b pl2 base n off atomRest sliceRest := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    cases n with
    | zero =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords relocSiteAt
      rw [hrel1, hrel2]; rfl
    | succ k' =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords
      rw [relaxableAdrpAddAt_nil a hrel1 off, relaxableAdrpAddAt_nil b hrel2 off,
          relaxableGotPairAt_nil a hrel1 off, relaxableGotPairAt_nil b hrel2 off,
          relaxableTlsIePairAt_nil a hrel1 off, relaxableTlsIePairAt_nil b hrel2 off]
      dsimp only []
      rw [ih (off + 4) (atomRest.drop 4) (sliceRest.drop 4)]
      congr 1
      unfold relocSiteAt
      rw [hrel1, hrel2]; rfl

public section

/-- Transport `CodeAtomLoaded atom pl` onto a canonical zero-relocation template `canon`
    (with `canon.align = 4`, `canon.relocs = []`) at `constAtomAddrPlacement atom.id pl`. -/
theorem codeAtomLoaded_of_matchesNoRelocAtom
    {canon atom : CodeAtom} {pl : LinkPlacement}
    (hCanonAlign : canon.align = 4)
    (hCanonRelocs : canon.relocs = [])
    (hMatch : matchesNoRelocAtom canon atom = true) :
    CodeAtomLoaded atom pl ⊢ CodeAtomLoaded canon (constAtomAddrPlacement atom.id pl) := by
  unfold matchesNoRelocAtom at hMatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hMatch
  obtain ⟨⟨hBytes, hRelocs⟩, hAlign4⟩ := hMatch
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hReal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ Entails.rfl
  unfold codeAtomRealizesSlice at hReal ⊢
  simp only [hCanonAlign, hCanonRelocs, List.all_nil, Bool.and_true,
    Bool.and_eq_true, beq_iff_eq] at hReal ⊢
  obtain ⟨⟨⟨⟨⟨hLen4, hSliceLen⟩, hBaseMod⟩, hBound⟩, _⟩, hWords⟩ := hReal
  have hAddr : (constAtomAddrPlacement atom.id pl).atomAddr canon.id = pl.atomAddr atom.id := rfl
  rw [hAddr]
  refine ⟨⟨⟨⟨by rw [← hBytes]; exact hLen4, by rw [← hBytes]; exact hSliceLen⟩, ?_⟩,
    by rw [← hBytes]; exact hBound⟩, ?_⟩
  · have hDiv : 4 ∣ Nat.max atom.align 4 := Nat.dvd_of_mod_eq_zero hAlign4
    have hBaseDiv : Nat.max atom.align 4 ∣ (pl.atomAddr atom.id).toNat :=
      Nat.dvd_of_mod_eq_zero hBaseMod
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hDiv hBaseDiv)
  · rw [← hBytes, ← codeAtomRealizesWords_noReloc_eq atom canon pl
      (constAtomAddrPlacement atom.id pl) (pl.atomAddr atom.id) hRelocs hCanonRelocs]
    exact hWords

end

end VerifiedLibraries.Musl
