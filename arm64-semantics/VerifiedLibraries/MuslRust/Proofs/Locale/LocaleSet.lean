/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleC
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleGetPure
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleGet
public import VerifiedLibraries.MuslRust.Proofs.Locale.LocaleSetPure

import ProofLib.Pure.Bytes
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# Musl `setlocale` (`LocaleSet`)

Machine-code correctness proof for musl 1.2.5's `setlocale(cat, name)`
(`setlocaleAtom`, 147 instructions, `0xb0` stack frame) under single-threaded
`__libc.need_locks == 0`, `__locale_lock == 0`, and unset `MUSL_LOCPATH`:
- `cat > 6`: returns `NULL` immediately;
- `cat < 6`, `name = NULL`: queries `__libc.global_locale.cat[cat]`;
- `cat < 6`, `name ≠ NULL`: calls `__get_locale(cat, name)`, updates category `cat`;
- `cat = 6` (`LC_ALL`), `name = NULL`: formats all 6 categories into static `buf`;
- `cat = 6` (`LC_ALL`), `name ≠ NULL`: splits `name` on `';'`, calls `__get_locale` for
  categories `0..5`, commits all 6 into `__libc.global_locale`, and formats into `buf`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ABI AtomSep.ObjLink

/-! ## 1. Public Context, Specification, & Interface -/

public section

/-- Address of `setlocale`'s static `"C\0"` string literal. -/
@[expose] def setlocaleCStrAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr setlocale_str1_8AtomId

/-- Address of `setlocale`'s static 144-byte formatting buffer `buf`. -/
@[expose] def setlocaleBufAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr setlocale_bufAtomId

/-- Persistent rodata context for `setlocale`: padded `"C"` literal and `"C.UTF-8"` name inside
    `__c_dot_utf8 + 16`. -/
@[expose] def localeSetRodataCtx (pl : LinkPlacement) : SepProp :=
  (sepExists fun padC : List (BitVec 8) =>
    cstrPaddedPtsTo (setlocaleCStrAddr pl) .discarded strBytesC padC) ∗
  (sepExists fun padU : List (BitVec 8) =>
    cstrPaddedPtsTo (pl.symAddr "__c_dot_utf8" + 16#64) .discarded strBytesCDotUtf8 padU)

instance instSepPersistentLocaleSetRodataCtx (pl : LinkPlacement) :
    SepPersistent (localeSetRodataCtx pl) := by
  unfold localeSetRodataCtx; infer_instance

/-- Persistent code + rodata context for `setlocale`. -/
@[expose] def localeSetCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded setlocaleAtom pl ∗ localeSetRodataCtx pl

instance instSepPersistentLocaleSetCodeCtx (pl : LinkPlacement) :
    SepPersistent (localeSetCodeCtx pl) := by
  unfold localeSetCodeCtx; infer_instance

/-- Outcome predicate for `setlocale(cat, name)` linking initial/final locale categories,
    cache nodes, and return pointer `ret`. -/
@[expose] def SetlocaleOutcome (pl : LinkPlacement) (cat : BitVec 32) (namePtr : BitVec 64)
    (name : List (BitVec 8)) (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (nodes newNodes : List (BitVec 64 × List (BitVec 8)))
    (cats newCats : Fin 6 → BitVec 64) (ret : BitVec 64) : Prop :=
  if hGt : 6 < cat.toNat then
    newNodes = nodes ∧ newCats = cats ∧ ret = 0#64
  else if hEq : cat.toNat = 6 then
    if namePtr = 0#64 then
      newNodes = nodes ∧ newCats = cats ∧
      ret = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats
    else
      SetlocaleAllOutcome pl name envp entries nodes newNodes newCats ∧
      ret = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats
  else
    let idx : Fin 6 := ⟨cat.toNat, by omega⟩
    if namePtr = 0#64 then
      newNodes = nodes ∧ newCats = cats ∧
      ret = localeCatNamePtr (setlocaleCStrAddr pl) (cats idx)
    else
      ∃ lm : BitVec 64,
        GetLocaleOutcome pl cat (localeNormalizeName (localeSelectRaw cat.toNat name envp entries))
          nodes newNodes lm ∧
        newCats = updateCat cats idx lm ∧
        ret = localeCatNamePtr (setlocaleCStrAddr pl) lm

/-- Unified `AbiSpec` for `setlocale(cat, name)` when `need_locks == 0`, `__locale_lock == 0`,
    and `MUSL_LOCPATH` is unset. -/
@[expose] def setlocaleSpec (pl : LinkPlacement)
    (cat : BitVec 32) (namePtr : BitVec 64)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) : AbiSpec where
  stackNeed := 0xb0 + (0x170 + max 80 malStk)
  pre rb :=
    ⌜rb.x0.truncate 32 = cat ∧ rb.x1 = namePtr ∧
      (namePtr ≠ 0#64 → envLookup strBytesMuslLocpath entries = 0#64) ∧
      pl.symAddr "__c_dot_utf8" ≠ 0#64 ∧ pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64 ∧
      LocaleCatsValid pl nodes cats ∧ bufBs.length = 144 ∧
      (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64⌝ ∗
    (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
    ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
    ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
    ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
    (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
    ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
    ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
    localeCachePtsTo head nodes ∗
    muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
      (cats 0) (cats 1) (cats 2) (cats 3) (cats 4) (cats 5) ∗
    ptsTo (setlocaleBufAddr pl) .full bufBs ∗
    Pmal nodes
  post _ rb' :=
    sepExists fun newHead : BitVec 64 =>
    sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
    sepExists fun newCats : Fin 6 → BitVec 64 =>
    sepExists fun newBufBs : List (BitVec 8) =>
      ⌜SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats rb'.x0 ∧
        LocaleCatsValid pl newNodes newCats ∧ newBufBs.length = 144⌝ ∗
      (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
      ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
      ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
      ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
      (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
      ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
      ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
      localeCachePtsTo newHead newNodes ∗
      muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
        (newCats 0) (newCats 1) (newCats 2) (newCats 3) (newCats 4) (newCats 5) ∗
      ptsTo (setlocaleBufAddr pl) .full newBufBs ∗
      Pmal newNodes

/-- Placement conditions for `setlocale`. -/
@[expose] def LocaleSetPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "setlocale" = pl.atomAddr setlocaleAtom.id ∧
  pl.veneerAt setlocaleAtom.id 0x30 = none ∧
  pl.veneerAt setlocaleAtom.id 0x48 = none ∧
  pl.veneerAt setlocaleAtom.id 0x7c = none ∧
  pl.veneerAt setlocaleAtom.id 0xe4 = none ∧
  pl.veneerAt setlocaleAtom.id 0x104 = none ∧
  pl.veneerAt setlocaleAtom.id 0x124 = none ∧
  pl.veneerAt setlocaleAtom.id 0x144 = none ∧
  pl.veneerAt setlocaleAtom.id 0x1c8 = none ∧
  pl.veneerAt setlocaleAtom.id 0x1dc = none ∧
  pl.veneerAt setlocaleAtom.id 0x1fc = none ∧
  pl.veneerAt setlocaleAtom.id 0x22c = none

/-- Compositional interface for `setlocale`. -/
structure LocaleSetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  ctx : SepProp
  [ctx_persistent : SepPersistent ctx]
  setlocale :
    ∀ (cat : BitVec 32) (namePtr : BitVec 64)
      (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
      (name namePad : List (BitVec 8))
      (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
      (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
      (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
      (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp),
      (∀ (curNodes : List (BitVec 64 × List (BitVec 8))) (norm : List (BitVec 8)),
        namePtr ≠ 0#64 ∧
        ((cat.toNat = 6 ∧ ∃ k : Nat, k < 6 ∧
            norm = localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries)) ∨
         (cat.toNat < 6 ∧
            norm = localeNormalizeName (localeSelectRaw cat.toNat name envp entries))) ∧
        norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm curNodes = none →
        AbiCallOk onExit (pl.symAddr "__libc_malloc") ctx
          (localeMalloc48Spec malStk (Pmal curNodes)
            (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, norm) :: curNodes)))) →
      AbiCallOk onExit (pl.symAddr "setlocale") ctx
        (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
          name namePad envp entries secByte head nodes cats bufBs malStk Pmal)

end

/-! ## 2. Local Pure & Spatial Helpers -/

private theorem sp_sub_b0_mod16 {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hbd : 0xb0 ≤ sp.toNat) :
    (sp - 0xb0#64).toNat % 16 = 0 := by
  have h1 : (sp - 0xb0#64).toNat = sp.toNat - 0xb0 := by
    rw [BitVec.toNat_sub_of_le (by show (0xb0#64 : BitVec 64).toNat ≤ sp.toNat; exact hbd)]; rfl
  omega

private theorem sxtw_lsl3_eq (cat : BitVec 32) (hcat : cat.toNat < 6) :
    BitVec.signExtend 64 cat <<< 3 = BitVec.ofNat 64 (8 * cat.toNat) := by
  have h1 : BitVec.signExtend 64 cat = BitVec.ofNat 64 cat.toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend, BitVec.toNat_ofNat]
    have hmsb : cat.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
    simp [hmsb]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

private theorem leBytes64_pair_len (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by
  rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]

private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [AtomSep.Pure.readSlice, leBytes64]

private theorem word64OfBytesLE_leBytes64_zero (a : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a) 0 8) 0 = a := by
  have hr : AtomSep.Pure.readSlice (leBytes64 a) 0 8 = leBytes64 a := by
    simp [AtomSep.Pure.readSlice, leBytes64]
  rw [hr]
  exact AtomSep.Pure.word64OfBytesLE_leBytes64 a

private theorem mov32_zext32 (w : BitVec 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 w)) =
    BitVec.zeroExtend 64 w := by
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := by decide
  rw [h0, BitVec.zero_or]
  bv_omega

private theorem part_init_bytes :
    leBytes64 (0x00382d4654552e43#64) ++ leBytes64 0#64 ++ leBytes64 0#64 =
    strBytesCDotUtf8 ++ [0#8] ++ List.replicate 16 0#8 := by
  decide

private theorem cstrPadded_split_prefix (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (len : Nat) (hle : len ≤ s.length) :
    cstrPaddedPtsTo ptr dq s pad ⊢
      sepExists fun R : SepProp =>
        ⌜(ptsTo ptr dq (s.take len) ∗ R) ⊢ cstrPaddedPtsTo ptr dq s pad⌝ ∗
        ptsTo ptr dq (s.take len) ∗ R := by
  unfold cstrPaddedPtsTo
  refine pure_sepConj_elim_left fun ⟨hp0, h0, hpad, hbd⟩ => ?_
  have hsplit : s ++ [0#8] ++ pad = s.take len ++ (s.drop len ++ [0#8] ++ pad) := by
    rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop]
  have hApp := ptsTo_append (addr := ptr) (dq := dq) (bs1 := s.take len)
    (bs2 := s.drop len ++ [0#8] ++ pad) (by simp; omega)
  rw [← hsplit] at hApp
  let R := ptsTo (ptr + BitVec.ofNat 64 (s.take len).length) dq (s.drop len ++ [0#8] ++ pad)
  have hBack : (ptsTo ptr dq (s.take len) ∗ R) ⊢
      ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      ptsTo ptr dq (s ++ [0#8] ++ pad) := by
    refine Entails.trans (Entails.of_eq hApp.symm) ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hp0, h0, hpad, hbd⟩) (Entails.refl _))
  refine Entails.trans ?_ (sepExists_intro _ R)
  refine Entails.trans (Entails.of_eq hApp) ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro hBack) (Entails.refl _))

private theorem cstrPadded_read_byte_at (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (off : Nat) (hoff : off ≤ s.length) :
    cstrPaddedPtsTo ptr dq s pad ⊢
      sepExists fun R : SepProp =>
        ⌜(ptsTo (ptr + BitVec.ofNat 64 off) dq [(s ++ [0#8] ++ pad).getD off 0#8] ∗ R) ⊢
          cstrPaddedPtsTo ptr dq s pad⌝ ∗
        ptsTo (ptr + BitVec.ofNat 64 off) dq [(s ++ [0#8] ++ pad).getD off 0#8] ∗ R := by
  unfold cstrPaddedPtsTo
  refine pure_sepConj_elim_left fun ⟨hp0, h0, hpad, hbd⟩ => ?_
  have hlen : off < (s ++ [0#8] ++ pad).length := by simp; omega
  let bs := s ++ [0#8] ++ pad
  have hpre : (bs.take off).length = off := by simp [bs]; omega
  have hsplit : bs = bs.take off ++ ([bs.getD off 0#8] ++ bs.drop (off + 1)) := by
    have hget : bs[off]'hlen = bs.getD off 0#8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl
    calc bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
      _ = bs.take off ++ (bs[off]'hlen :: bs.drop (off + 1)) := by rw [List.drop_eq_getElem_cons hlen]
      _ = bs.take off ++ ([bs.getD off 0#8] ++ bs.drop (off + 1)) := by rw [hget]; rfl
  have hApp1 := ptsTo_append (addr := ptr) (dq := dq) (bs1 := bs.take off)
    (bs2 := [bs.getD off 0#8] ++ bs.drop (off + 1)) (by simp [bs]; omega)
  rw [← hsplit, hpre] at hApp1
  have hApp2 := ptsTo_append (addr := ptr + BitVec.ofNat 64 off) (dq := dq)
    (bs1 := [bs.getD off 0#8]) (bs2 := bs.drop (off + 1)) (by simp [bs]; omega)
  let R := ptsTo ptr dq (bs.take off) ∗
    ptsTo (ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 1) dq (bs.drop (off + 1))
  have hBack : (ptsTo (ptr + BitVec.ofNat 64 off) dq [bs.getD off 0#8] ∗ R) ⊢
      ⌜ptr ≠ 0#64 ∧ 0#8 ∉ s ∧ 7 ≤ pad.length ∧ ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
      ptsTo ptr dq bs := by
    refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo ptr dq (bs.take off) ∗
        (ptsTo (ptr + BitVec.ofNat 64 off) dq [bs.getD off 0#8] ∗
         ptsTo (ptr + BitVec.ofNat 64 off + BitVec.ofNat 64 1) dq (bs.drop (off + 1)))) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (Entails.of_eq hApp2.symm)) ?_
    refine Entails.trans (Entails.of_eq hApp1.symm) ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨hp0, h0, hpad, hbd⟩) (Entails.refl _))
  refine Entails.trans ?_ (sepExists_intro _ R)
  refine Entails.trans (Entails.of_eq hApp1) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (Entails.of_eq hApp2)) ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro hBack) (by dsimp only [R]; sep_perm))

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (n : Nat) (hn : n ≤ bs.length) (hbd : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo base dq (bs.take n) ∗ ptsTo (base + BitVec.ofNat 64 n) dq (bs.drop n) := by
  have hApp := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n)
    (by simp; omega)
  have ht : (bs.take n).length = n := by simp; omega
  rw [List.take_append_drop, ht] at hApp
  exact Entails.of_eq hApp

private theorem ptsTo_merge_at (base : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8))
    (hbd : bs1.length + bs2.length ≤ 2 ^ 64) :
    (ptsTo base dq bs1 ∗ ptsTo (base + BitVec.ofNat 64 bs1.length) dq bs2) ⊢
      ptsTo base dq (bs1 ++ bs2) :=
  Entails.of_eq (ptsTo_append hbd).symm

private theorem merge_mal_post_nodes (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (pl : LinkPlacement) (cat : BitVec 32) (norm : List (BitVec 8))
    (nodes newNodes : List (BitVec 64 × List (BitVec 8))) (res : BitVec 64)
    (hOut : GetLocaleOutcome pl cat norm nodes newNodes res) :
    (if norm = strBytesC ∨ norm = strBytesPosix ∨ norm = strBytesCDotUtf8 ∨
        (localeCacheFind norm nodes).isSome
      then Pmal nodes
      else sepExists fun mRes : BitVec 64 =>
        ⌜(mRes = 0#64 → newNodes = nodes) ∧ (mRes ≠ 0#64 → newNodes = (mRes, norm) :: nodes)⌝ ∗
        Pmal (if mRes = 0#64 then nodes else (mRes, norm) :: nodes)) ⊢ Pmal newNodes := by
  by_cases hc : norm = strBytesC ∨ norm = strBytesPosix ∨ norm = strBytesCDotUtf8 ∨
      (localeCacheFind norm nodes).isSome
  · simp only [hc, ↓reduceIte]
    have hEq : newNodes = nodes := by
      unfold GetLocaleOutcome at hOut
      rcases hc with hC | hP | hU | hF
      · simp [hC] at hOut; exact hOut.2.2
      · simp [hP] at hOut; exact hOut.2.2
      · by_cases hCP : norm = strBytesC ∨ norm = strBytesPosix
        · simp [hCP] at hOut; exact hOut.2.2
        · simp [hU] at hOut; exact hOut.2.2
      · by_cases hCP : norm = strBytesC ∨ norm = strBytesPosix
        · simp [hCP] at hOut; exact hOut.2.2
        · by_cases hU : norm = strBytesCDotUtf8
          · simp [hU] at hOut; exact hOut.2.2
          · simp [hCP, hU] at hOut
            cases hf : localeCacheFind norm nodes with
            | none => simp [hf] at hF
            | some p => simp [hf] at hOut; exact hOut.2.2
    rw [hEq]; exact Entails.refl _
  · simp only [hc, ↓reduceIte]
    refine sepExists_elim fun mRes => pure_sepConj_elim_left fun ⟨h0, hne⟩ => ?_
    by_cases hm : mRes = 0#64
    · simp only [hm, ↓reduceIte, h0 hm]; exact Entails.refl _
    · simp only [hm, ↓reduceIte, hne hm]; exact Entails.refl _

private theorem extract_c_rodata (pl : LinkPlacement) :
    localeSetRodataCtx pl ⊢
      localeSetRodataCtx pl ∗
      sepExists fun padC : List (BitVec 8) =>
        cstrPaddedPtsTo (setlocaleCStrAddr pl) .discarded strBytesC padC := by
  refine Entails.trans (by sep_perm : _ ⊢ localeSetRodataCtx pl ∗ localeSetRodataCtx pl) ?_
  refine sepConj_mono (Entails.refl _) ?_
  unfold localeSetRodataCtx; exact sepConj_elim_left _ _

private theorem extract_utf8_rodata (pl : LinkPlacement) :
    localeSetRodataCtx pl ⊢
      localeSetRodataCtx pl ∗
      sepExists fun padU : List (BitVec 8) =>
        cstrPaddedPtsTo (pl.symAddr "__c_dot_utf8" + 16#64) .discarded strBytesCDotUtf8 padU := by
  refine Entails.trans (by sep_perm : _ ⊢ localeSetRodataCtx pl ∗ localeSetRodataCtx pl) ?_
  refine sepConj_mono (Entails.refl _) ?_
  unfold localeSetRodataCtx; exact Entails.trans (by sep_perm) (sepConj_elim_left _ _)

private theorem localeCats_split_3pairs (base : BitVec 64) (dq : Dfrac) (cats : Fin 6 → BitVec 64) :
    ptsTo base dq (localeCatsBytes cats) =
      (ptsTo base dq (leBytes64 (cats 0) ++ leBytes64 (cats 1)) ∗
       ptsTo (base + 16#64) dq (leBytes64 (cats 2) ++ leBytes64 (cats 3)) ∗
       ptsTo (base + 32#64) dq (leBytes64 (cats 4) ++ leBytes64 (cats 5))) := by
  have h1 : localeCatsBytes cats =
      (leBytes64 (cats 0) ++ leBytes64 (cats 1)) ++
      ((leBytes64 (cats 2) ++ leBytes64 (cats 3)) ++
       (leBytes64 (cats 4) ++ leBytes64 (cats 5))) := by
    unfold localeCatsBytes; simp [List.append_assoc]
  rw [h1]
  have hA := ptsTo_append (addr := base) (dq := dq)
    (bs1 := leBytes64 (cats 0) ++ leBytes64 (cats 1))
    (bs2 := (leBytes64 (cats 2) ++ leBytes64 (cats 3)) ++ (leBytes64 (cats 4) ++ leBytes64 (cats 5)))
    (by simp [AtomSep.Pure.leBytes64_length])
  have hB := ptsTo_append (addr := base + 16#64) (dq := dq)
    (bs1 := leBytes64 (cats 2) ++ leBytes64 (cats 3))
    (bs2 := leBytes64 (cats 4) ++ leBytes64 (cats 5))
    (by simp [AtomSep.Pure.leBytes64_length])
  have hl1 : (leBytes64 (cats 0) ++ leBytes64 (cats 1)).length = 16 := by
    simp [AtomSep.Pure.leBytes64_length]
  have hl2 : (leBytes64 (cats 2) ++ leBytes64 (cats 3)).length = 16 := by
    simp [AtomSep.Pure.leBytes64_length]
  rw [hl1] at hA
  rw [hl2] at hB
  have h16 : BitVec.ofNat 64 16 = 16#64 := rfl
  have h32 : base + 16#64 + 16#64 = base + 32#64 := by bv_omega
  rw [h16] at hA hB
  rw [h32] at hB
  rw [hA, hB]

private theorem pack_setlocale_post (pl : LinkPlacement)
    (cat : BitVec 32) (namePtr : BitVec 64)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (nodes newNodes : List (BitVec 64 × List (BitVec 8)))
    (cats newCats : Fin 6 → BitVec 64)
    (newHead : BitVec 64) (newBufBs : List (BitVec 8))
    (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (rb0 rb' : MachineRegs) (retVal : BitVec 64) (hret : rb'.x0 = retVal)
    (hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats retVal)
    (hValid : LocaleCatsValid pl newNodes newCats) (hBufLen : newBufBs.length = 144) :
    ((if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
     ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
     ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
     ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
     (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
     ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
     ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
     localeCachePtsTo newHead newNodes ∗
     muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
       (newCats 0) (newCats 1) (newCats 2) (newCats 3) (newCats 4) (newCats 5) ∗
     ptsTo (setlocaleBufAddr pl) .full newBufBs ∗
     Pmal newNodes) ⊢
    (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
      name namePad envp entries secByte newHead nodes cats newBufBs 0 Pmal).post rb0 rb' := by
  dsimp only [setlocaleSpec]
  rw [hret]
  refine Entails.trans ?_ (sepExists_intro _ newHead)
  refine Entails.trans ?_ (sepExists_intro _ newNodes)
  refine Entails.trans ?_ (sepExists_intro _ newCats)
  refine Entails.trans ?_ (sepExists_intro _ newBufBs)
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨hOut, hValid, hBufLen⟩) (Entails.refl _))

private theorem cstrPadded_to_cstr (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    cstrPaddedPtsTo ptr dq s pad ⊢ cstrPtsTo ptr dq s pad := by
  unfold cstrPaddedPtsTo cstrPtsTo
  refine pure_sepConj_elim_left fun ⟨_, h0, _, hbd⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro ⟨h0, hbd⟩) (Entails.refl _))

private theorem cstr_to_cstrPadded (ptr : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8))
    (hp0 : ptr ≠ 0#64) (hpad : 7 ≤ pad.length) :
    cstrPtsTo ptr dq s pad ⊢ cstrPaddedPtsTo ptr dq s pad := by
  unfold cstrPaddedPtsTo cstrPtsTo
  refine pure_sepConj_elim_left fun ⟨h0, hbd⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨hp0, h0, hpad, hbd⟩) (Entails.refl _))

private theorem Reaches_cstrPadded_props {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {s pad : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (h : ptr ≠ 0#64 → 0#8 ∉ s → 7 ≤ pad.length → ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64 →
      s.length < 2 ^ 63 → Reaches onExit pc (cstrPaddedPtsTo ptr dq s pad ∗ R) Q) :
    Reaches onExit pc (cstrPaddedPtsTo ptr dq s pad ∗ R) Q := by
  refine Reaches.mono_pre (by unfold cstrPaddedPtsTo; rw [sepConj_assoc]; exact Entails.refl _) ?_
  sym_open_inv as ⟨hp0, h0, hpad, hbd⟩
  refine Reaches_ptsTo_va_bound (by simp : s ++ [0#8] ++ pad ≠ []) fun hva => ?_
  have hlt : USER_VA_LIMIT < 2 ^ 63 := by decide
  have hslt : s.length < 2 ^ 63 := by simp at hva; omega
  refine Reaches.mono_pre (by
    unfold cstrPaddedPtsTo
    refine Entails.trans (by sep_perm : _ ⊢ (emp ∗ ptsTo ptr dq (s ++ [0#8] ++ pad)) ∗ R) ?_
    exact sepConj_mono (sepConj_mono (pure_intro ⟨hp0, h0, hpad, hbd⟩) (Entails.refl _)) (Entails.refl _))
    (h hp0 h0 hpad hbd hslt)

private theorem setlocaleAllOutcome_of_fin6 {pl : LinkPlacement} {name : List (BitVec 8)}
    {envp : BitVec 64} {entries : List (BitVec 64 × List (BitVec 8))}
    {nodes newNodes : List (BitVec 64 × List (BitVec 8))} {newCats : Fin 6 → BitVec 64}
    (seqN : Fin 7 → List (BitVec 64 × List (BitVec 8)))
    (h0 : seqN ⟨0, by omega⟩ = nodes) (h6 : seqN ⟨6, by omega⟩ = newNodes)
    (hSteps : ∀ i : Fin 6,
      GetLocaleOutcome pl (BitVec.ofNat 32 (0 + i.val))
        (localeNormalizeName (localeSelectRaw (0 + i.val)
          (setlocaleAllPart name (0 + i.val)).2 envp entries))
        (seqN ⟨i.val, by omega⟩) (seqN ⟨i.val + 1, by omega⟩)
        (newCats ⟨0 + i.val, by omega⟩)) :
    SetlocaleAllOutcome pl name envp entries nodes newNodes newCats := by
  refine ⟨seqN ⟨1, by omega⟩, seqN ⟨2, by omega⟩, seqN ⟨3, by omega⟩,
    seqN ⟨4, by omega⟩, seqN ⟨5, by omega⟩, seqN ⟨6, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, h6.symm⟩
  · have h := hSteps ⟨0, by omega⟩; rw [h0] at h; exact h
  · exact hSteps ⟨1, by omega⟩
  · exact hSteps ⟨2, by omega⟩
  · exact hSteps ⟨3, by omega⟩
  · exact hSteps ⟨4, by omega⟩
  · exact hSteps ⟨5, by omega⟩

/-! ## 3. Shared Epilogue (`+0084`) & `LC_ALL` Formatting Loop (`+017c`) -/

/-- Shared epilogue at `+0084`: moves `x19` to `x0`, restores `x19, x20, x29, x30`,
    frees `0xb0`, returns to `rb0.x30`. -/
private theorem setlocale_epilogue_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (retVal : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hspE : rbE.sp = rb0.sp - 0xb0#64)
    (hsp_bd : 0xb0 ≤ rb0.sp.toNat) (hx19 : rbE.x19 = retVal)
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.atomAddr setlocaleAtom.id + 0x84#64)
      (CodeAtomLoaded setlocaleAtom pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (rb0.sp - 0x90#64) 0x90 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ P := by
  have hrbE : rbE = { rbE with sp := rb0.sp - 0xb0#64, x19 := retVal } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hspE⟩
  rw [hrbE]
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_b0_mod16 hsp0 hsp_bd
  sym_steps 3
  simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xb0#64)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (leBytes64_pair_len _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xa0#64)
    (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len _ _))
  stack_frame join (rb0.sp - 0xb0#64)
  sym_stack_free
  sym_steps 1
  sym_bind_regs rb'
  refine Reaches.mono_post (fun pc' => ?_) (Reaches.refl _ _ _)
  refine pure_sepConj_elim_left fun hpc => ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  have hcs' : CalleeSavedPreserved rb0 rb' := {
    x19_eq := rfl, x20_eq := rfl,
    x21_eq := hcsE.x21_eq, x22_eq := hcsE.x22_eq, x23_eq := hcsE.x23_eq,
    x24_eq := hcsE.x24_eq, x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq,
    x27_eq := hcsE.x27_eq, x28_eq := hcsE.x28_eq, x29_eq := rfl, sp_eq := rfl,
    d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
    d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
    (sepConj_mono (pure_intro ⟨hcs', rfl⟩) (by sep_frame))

/-- Formatting loop (`+01a4..+0220`) for `LC_ALL`. -/
private theorem setlocale_fmt_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (dqLock : Dfrac) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (hCatsValid : LocaleCatsValid pl nodes cats)
    (hBufBd : (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (P : SepProp) :
    ∀ (rem k : Nat), k + rem = 6 → ∀ (rbL : MachineRegs)
      (written remBuf : List (BitVec 8)) (sameCnt : Nat) (lastNm : BitVec 64),
      written.length + remBuf.length = 144 →
      written.length ≤ 24 * k →
      (0 < k → 1 ≤ written.length) →
      sameCnt ≤ k →
      (sameCnt = k ↔ ∀ j : Fin 6, j.val < k → cats j = cats 0) →
      (k = 6 → lastNm = localeCatNamePtr (setlocaleCStrAddr pl) (cats 5)) →
      rbL.sp = rb0.sp - 0xb0#64 →
      rbL.x19 = lastNm →
      rbL.x21 = Obj.pageOf (pl.symAddr "__locale_lock") →
      rbL.x22 = setlocaleBufAddr pl + BitVec.ofNat 64 written.length →
      rbL.x23 = setlocaleCStrAddr pl →
      rbL.x24 = pl.symAddr "__libc" + 0x38#64 →
      rbL.x25 = 0x3b#64 →
      rbL.x26 = pl.symAddr "__libc" →
      rbL.x27 = BitVec.ofNat 64 (8 * k) →
      rbL.x28 = BitVec.ofNat 64 sameCnt →
      CalleeSavedPreserved rb0 { rbL with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr setlocaleAtom.id + (if rem = 0 then 0x1f4#64 else 0x1a4#64))
        (localeSetCodeCtx pl ∗ ctxDeps ∗ regsOwn rbL ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x50#64) 0x50 ∗
          ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
          localeCachePtsTo head nodes ∗
          ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
          ptsTo (setlocaleBufAddr pl) .full written ∗
          ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 written.length) .full remBuf ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧
              rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            sepExists fun newBufBs : List (BitVec 8) =>
              ⌜newBufBs.length = 144⌝ ∗
              ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
              localeCachePtsTo head nodes ∗
              ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
              ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ P := by
  have ⟨_, _, _, _, _, _, _, _, hVenStrlen, hVenMemcpy, hVenUnlock, _⟩ := hPl
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_b0_mod16 hsp0 hsp_bd
  intro rem
  induction rem with
  | zero =>
    intro k hk rbL written remBuf sameCnt lastNm hTot hLe hPos hSameLe hSameIff hLastNm
      hspL hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hcsL
    have hk6 : k = 6 := by omega
    subst hk6
    simp only [↓reduceIte]
    have hrbL : rbL =
        { rbL with
          sp := rb0.sp - 0xb0#64, x19 := lastNm,
          x21 := Obj.pageOf (pl.symAddr "__locale_lock"),
          x22 := setlocaleBufAddr pl + BitVec.ofNat 64 written.length,
          x28 := BitVec.ofNat 64 sameCnt } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]
      exact ⟨hx19, hx21, hx22, hx28, hspL⟩
    rw [hrbL]
    unfold localeSetCodeCtx
    have hwPos : 1 ≤ written.length := hPos (by omega)
    let wPre := written.take (written.length - 1)
    let wLast := written.drop (written.length - 1)
    have hwSplit := ptsTo_split_at (setlocaleBufAddr pl) .full written (written.length - 1)
      (by omega) (by omega)
    have hwLastLen : wLast.length = 1 := by simp [wLast]; omega
    have hwAddr : setlocaleBufAddr pl + BitVec.ofNat 64 (written.length - 1) =
        setlocaleBufAddr pl + BitVec.ofNat 64 (written.length + 18446744073709551615) := by bv_omega
    sep_apply hwSplit
    rw [hwAddr]
    sym_steps 2
    rw [← hwAddr]
    have hpageLock : Add.add (Obj.pageOf (pl.symAddr "__locale_lock"))
        (Obj.lo12Of (pl.symAddr "__locale_lock")) = pl.symAddr "__locale_lock" :=
      Pure.pageOf_add_lo12Of _
    rw [hpageLock]
    sym_call (hUnlock dqLock)
    have hcsU : CalleeSavedPreserved _ rb_ret := hcs
    sym_steps 9
    have hBufPage : Add.add (Obj.pageOf (setlocaleBufAddr pl)) (Obj.lo12Of (setlocaleBufAddr pl)) =
        setlocaleBufAddr pl := Pure.pageOf_add_lo12Of _
    simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
      word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
    let newWritten := wPre ++ [0#8]
    have hnwLen : newWritten.length = written.length := by
      simp [newWritten, wPre]; omega
    have hW1 : (ptsTo (setlocaleBufAddr pl) .full wPre ∗
        ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 (written.length - 1)) .full [0#8]) ⊢
        ptsTo (setlocaleBufAddr pl) .full newWritten := by
      have hpreLen : wPre.length = written.length - 1 := by simp [wPre]
      have h := ptsTo_merge_at (setlocaleBufAddr pl) .full wPre [0#8] (by simp [wPre]; omega)
      rw [hpreLen] at h; exact h
    have hW2 : (ptsTo (setlocaleBufAddr pl) .full newWritten ∗
        ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 written.length) .full remBuf) ⊢
        ptsTo (setlocaleBufAddr pl) .full (newWritten ++ remBuf) := by
      have h := ptsTo_merge_at (setlocaleBufAddr pl) .full newWritten remBuf (by omega)
      rw [hnwLen] at h; exact h
    have hSturb : AtomSep.Pure.writeSlice (written.drop (written.length - 1)) 0 [BitVec.truncate 8 0#64] = [0#8] := by
      cases h : written.drop (written.length - 1) with
      | nil => exfalso; have := congrArg List.length h; simp at this; omega
      | cons _ tl =>
        cases tl with
        | nil => rfl
        | cons _ _ => exfalso; have := congrArg List.length h; simp at this; omega
    rw [hSturb]
    sep_apply hW1
    sep_apply hW2
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x90#64)
      (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len _ _))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x80#64)
      (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (leBytes64_pair_len _ _))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x70#64)
      (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (leBytes64_pair_len _ _))
    sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x60#64)
      (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (leBytes64_pair_len _ _))
    stack_frame join (rb0.sp - 0x90#64)
    sym_bind_regs rbE
    have hRetEq : rbE.x19 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats := by
      dsimp only [rbE, setlocaleAllRetPtr, setlocaleBufAddr]
      have hBufP : Add.add (Obj.pageOf (pl.atomAddr setlocale_bufAtomId)) (Obj.lo12Of (pl.atomAddr setlocale_bufAtomId)) =
          pl.atomAddr setlocale_bufAtomId := Pure.pageOf_add_lo12Of _
      rw [hBufP, hLastNm rfl]
      have hSameBool : localeCatsAllSame cats = decide (sameCnt = 6) := by
        cases hEq6 : decide (sameCnt = 6) with
        | true =>
          have hAll := hSameIff.mp (of_decide_eq_true hEq6)
          unfold localeCatsAllSame
          have h1 : cats 1 = cats 0 := hAll 1 (by decide)
          have h2 : cats 2 = cats 0 := hAll 2 (by decide)
          have h3 : cats 3 = cats 0 := hAll 3 (by decide)
          have h4 : cats 4 = cats 0 := hAll 4 (by decide)
          have h5 : cats 5 = cats 0 := hAll 5 (by decide)
          simp [h1, h2, h3, h4, h5]
        | false =>
          have hNe6 : sameCnt ≠ 6 := of_decide_eq_false hEq6
          cases hB : localeCatsAllSame cats with
          | false => rfl
          | true =>
            exfalso; apply hNe6; apply hSameIff.mpr
            unfold localeCatsAllSame at hB
            simp only [Bool.and_eq_true, beq_iff_eq] at hB
            intro j _
            rcases j with ⟨jv, hjv⟩
            match jv with
            | 0 => rfl
            | 1 => exact hB.1.1.1.1.2
            | 2 => exact hB.1.1.1.2
            | 3 => exact hB.1.1.2
            | 4 => exact hB.1.2
            | 5 => exact hB.2
            | _ + 6 => omega
      rw [hSameBool]
      by_cases h6 : sameCnt = 6
      · subst h6; simp
      · have hLt6 : sameCnt < 6 := by omega
        have hNe32 : BitVec.ofNat 32 sameCnt ≠ 6#32 := by bv_omega
        simp [h6, hNe32]
    refine Reaches.mono_pre (by sep_frame)
      (Reaches.mono_post (fun pc' => by
        refine pure_sepConj_elim_left fun hpc => ?_
        refine sepExists_elim fun rb' => ?_
        refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
        refine Entails.trans ?_ (sepExists_intro _ rb')
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro ⟨hcs', hret'⟩) ?_)
        refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
        refine Entails.trans ?_ (sepExists_intro _ (newWritten ++ remBuf))
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro (by simp [hnwLen, hTot])) (by sep_perm)))
        (setlocale_epilogue_ok onExit pl rb0 rbE
          (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats)
          hsp0 rfl hsp_bd hRetEq
          { x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl,
            x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcsU.d8_eq.trans hcsL.d8_eq, d9_eq := hcsU.d9_eq.trans hcsL.d9_eq,
            d10_eq := hcsU.d10_eq.trans hcsL.d10_eq, d11_eq := hcsU.d11_eq.trans hcsL.d11_eq,
            d12_eq := hcsU.d12_eq.trans hcsL.d12_eq, d13_eq := hcsU.d13_eq.trans hcsL.d13_eq,
            d14_eq := hcsU.d14_eq.trans hcsL.d14_eq, d15_eq := hcsU.d15_eq.trans hcsL.d15_eq }
          cap
          (ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
            localeCachePtsTo head nodes ∗
            ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
            ptsTo (setlocaleBufAddr pl) .full (newWritten ++ remBuf) ∗ P)))
  | succ rem' ih =>
    intro k hk rbL written remBuf sameCnt lastNm hTot hLe hPos hSameLe hSameIff hLastNm
      hspL hx19 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hcsL
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hkLt : k < 6 := by omega
    let idx : Fin 6 := ⟨k, hkLt⟩
    have hrbL : rbL =
        { rbL with
          sp := rb0.sp - 0xb0#64, x19 := lastNm,
          x21 := Obj.pageOf (pl.symAddr "__locale_lock"),
          x22 := setlocaleBufAddr pl + BitVec.ofNat 64 written.length,
          x23 := setlocaleCStrAddr pl, x24 := pl.symAddr "__libc" + 0x38#64,
          x25 := 0x3b#64, x26 := pl.symAddr "__libc",
          x27 := BitVec.ofNat 64 (8 * k), x28 := BitVec.ofNat 64 sameCnt } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]
      exact ⟨hx19, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hspL⟩
    rw [hrbL]
    unfold localeSetCodeCtx
    sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats idx)
    sym_open_inv as ⟨RcatK, hCatKRead, _⟩
    have haddrK : pl.symAddr "__libc" + 0x38#64 + BitVec.ofNat 64 (8 * idx.val) =
        BitVec.ofNat 64 (8 * k) + (pl.symAddr "__libc" + 0x38#64) := by
      simp only [idx]; bv_omega
    rw [haddrK] at hCatKRead ⊢
    sym_steps 2
    sep_apply hCatKRead
    sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats 0)
    sym_open_inv as ⟨Rcat0, hCat0Read, _⟩
    have haddr0 : pl.symAddr "__libc" + 0x38#64 + BitVec.ofNat 64 (8 * (0 : Fin 6).val) =
        pl.symAddr "__libc" + 0x38#64 := by bv_omega
    rw [haddr0] at hCat0Read ⊢
    sym_steps 1
    sep_apply hCat0Read
    sym_steps 6
    let nmPtr := localeCatNamePtr (setlocaleCStrAddr pl) (cats idx)
    let sameNext := if cats idx = cats 0 then sameCnt + 1 else sameCnt
    have hNmEq : (if (cats idx == 0#64) = true then setlocaleCStrAddr pl else cats idx + 16#64) = nmPtr := by
      unfold nmPtr localeCatNamePtr
      by_cases h0 : cats idx = 0#64 <;> simp [h0]
    have hFocusNm :
        (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes) ⊢
        sepExists fun dqNm : Dfrac => sepExists fun nm : List (BitVec 8) =>
        sepExists fun padNm : List (BitVec 8) => sepExists fun Rnm : SepProp =>
          ⌜nm.length ≤ 23 ∧
            ((cstrPaddedPtsTo nmPtr dqNm nm padNm ∗ Rnm) ⊢
              localeSetRodataCtx pl ∗ localeCachePtsTo head nodes)⌝ ∗
          cstrPaddedPtsTo nmPtr dqNm nm padNm ∗ Rnm := by
      rcases hCatsValid idx with h0 | hU | ⟨nm, hMem⟩
      · have hnp : nmPtr = setlocaleCStrAddr pl := by simp [nmPtr, localeCatNamePtr, h0]
        rw [hnp]
        refine Entails.trans (sepConj_mono (extract_c_rodata pl) (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            (sepExists fun padC : List (BitVec 8) =>
              cstrPaddedPtsTo (setlocaleCStrAddr pl) .discarded strBytesC padC) ∗
            (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes)) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun padC => ?_
        refine Entails.trans ?_ (sepExists_intro _ .discarded)
        refine Entails.trans ?_ (sepExists_intro _ strBytesC)
        refine Entails.trans ?_ (sepExists_intro _ padC)
        refine Entails.trans ?_ (sepExists_intro _ (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes))
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨by decide, by sep_frame⟩) (by sep_perm))
      · have hnp : nmPtr = pl.symAddr "__c_dot_utf8" + 16#64 := by
          simp [nmPtr, localeCatNamePtr, hU, hcUtf8_0]
        rw [hnp]
        refine Entails.trans (sepConj_mono (extract_utf8_rodata pl) (Entails.refl _)) ?_
        refine Entails.trans (by sep_perm : _ ⊢
            (sepExists fun padU : List (BitVec 8) =>
              cstrPaddedPtsTo (pl.symAddr "__c_dot_utf8" + 16#64) .discarded strBytesCDotUtf8 padU) ∗
            (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes)) ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun padU => ?_
        refine Entails.trans ?_ (sepExists_intro _ .discarded)
        refine Entails.trans ?_ (sepExists_intro _ strBytesCDotUtf8)
        refine Entails.trans ?_ (sepExists_intro _ padU)
        refine Entails.trans ?_ (sepExists_intro _ (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes))
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨by decide, by sep_frame⟩) (by sep_perm))
      · refine Entails.trans (sepConj_mono (Entails.refl _) (localeCachePtsTo_focus_name hMem)) ?_
        rw [sepConj_comm, sepExists_sepConj_left]
        refine sepExists_elim fun padFull => ?_
        rw [sepExists_sepConj_left]
        refine sepExists_elim fun R => ?_
        rw [sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hlen, _, hp16, hBack⟩ => ?_
        by_cases h0 : cats idx = 0#64
        · have hnp : nmPtr = setlocaleCStrAddr pl := by simp [nmPtr, localeCatNamePtr, h0]
          rw [hnp]
          refine Entails.trans (by sep_perm : _ ⊢
              localeSetRodataCtx pl ∗ (cstrPaddedPtsTo (cats idx + 16#64) .full nm padFull ∗ R)) ?_
          refine Entails.trans (sepConj_mono (extract_c_rodata pl) hBack) ?_
          refine Entails.trans (by sep_perm : _ ⊢
              (sepExists fun padC : List (BitVec 8) =>
                cstrPaddedPtsTo (setlocaleCStrAddr pl) .discarded strBytesC padC) ∗
              (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes)) ?_
          rw [sepExists_sepConj_left]
          refine sepExists_elim fun padC => ?_
          refine Entails.trans ?_ (sepExists_intro _ .discarded)
          refine Entails.trans ?_ (sepExists_intro _ strBytesC)
          refine Entails.trans ?_ (sepExists_intro _ padC)
          refine Entails.trans ?_ (sepExists_intro _ (localeSetRodataCtx pl ∗ localeCachePtsTo head nodes))
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (sepConj_mono (pure_intro ⟨by decide, by sep_frame⟩) (by sep_perm))
        · have hnp : nmPtr = cats idx + 16#64 := by simp [nmPtr, localeCatNamePtr, h0]
          rw [hnp]
          refine Entails.trans ?_ (sepExists_intro _ .full)
          refine Entails.trans ?_ (sepExists_intro _ nm)
          refine Entails.trans ?_ (sepExists_intro _ padFull)
          refine Entails.trans ?_ (sepExists_intro _ (R ∗ localeSetRodataCtx pl))
          have hBackAll : (cstrPaddedPtsTo (cats idx + 16#64) .full nm padFull ∗ (R ∗ localeSetRodataCtx pl)) ⊢
              localeSetRodataCtx pl ∗ localeCachePtsTo head nodes := by
            refine Entails.trans (by sep_perm : _ ⊢
                localeSetRodataCtx pl ∗ (cstrPaddedPtsTo (cats idx + 16#64) .full nm padFull ∗ R)) ?_
            exact sepConj_mono (Entails.refl _) hBack
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (sepConj_mono (pure_intro ⟨hlen, hBackAll⟩) (by sep_perm))
    sep_apply hFocusNm
    sym_open_inv as ⟨dqNm, nm, padNm, Rnm, hNmLen, hNmBack⟩
    refine Reaches.mono_pre (by sep_perm : _ ⊢ cstrPaddedPtsTo nmPtr dqNm nm padNm ∗ _) ?_
    refine Reaches_cstrPadded_props fun _ _ _ hNmBd _ => ?_
    rw [hNmEq]
    sym_call (hStrlen nmPtr dqNm nm padNm)
    sym_open_inv as ⟨hLenRet⟩
    have hcs1 : CalleeSavedPreserved _ rb_ret := hcs
    rw [hLenRet]
    sym_steps 4
    -- Focus `nm` prefix from `cstrPaddedPtsTo` and `nm.length` + 1 bytes from `remBuf`
    have hRemGe : nm.length + 1 ≤ remBuf.length := by omega
    have hNmPtrBd : nmPtr.toNat + nm.length ≤ 2 ^ 64 := by omega
    sep_apply (cstrPadded_split_prefix nmPtr dqNm nm padNm nm.length (Nat.le_refl _))
    sym_open_inv as ⟨Rsrc, hSrcBack⟩
    have hTakeSelf : nm.take nm.length = nm := List.take_length
    rw [hTakeSelf] at hSrcBack ⊢
    sep_apply (ptsTo_split_at (setlocaleBufAddr pl + BitVec.ofNat 64 written.length) .full remBuf
      nm.length (by omega) (by omega))
    sym_call (hMemcpy dqNm (remBuf.take nm.length) nm)
    have hcs2 : CalleeSavedPreserved _ rb_ret := hcs
    sep_apply hSrcBack
    sep_apply hNmBack
    -- Split 1 byte from `remBuf.drop nm.length` for `strb w25, [x22, x20]`
    let remAfterNm := remBuf.drop nm.length
    have hRemAfterLen : 1 ≤ remAfterNm.length := by simp [remAfterNm]; omega
    sep_apply (ptsTo_split_at (setlocaleBufAddr pl + BitVec.ofNat 64 written.length +
      BitVec.ofNat 64 nm.length) .full remAfterNm 1 hRemAfterLen (by simp [remAfterNm]; omega))
    have hSemiAddr : setlocaleBufAddr pl + BitVec.ofNat 64 written.length + BitVec.ofNat 64 nm.length =
        setlocaleBufAddr pl + BitVec.ofNat 64 (written.length + nm.length) := by bv_omega
    rw [hSemiAddr]
    sym_steps 4
    rw [← hSemiAddr]
    have hByte59 : BitVec.truncate 8 0x3b#64 = 0x3b#8 := by decide
    rw [hByte59]
    -- Merge `written ++ nm ++ [0x3b#8]`
    let written' := written ++ nm ++ [0x3b#8]
    let remBuf' := remAfterNm.drop 1
    have hMerge1 : (ptsTo (setlocaleBufAddr pl) .full written ∗
        ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 written.length) .full nm) ⊢
        ptsTo (setlocaleBufAddr pl) .full (written ++ nm) :=
      ptsTo_merge_at (setlocaleBufAddr pl) .full written nm (by omega)
    have hMerge2 : (ptsTo (setlocaleBufAddr pl) .full (written ++ nm) ∗
        ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 written.length + BitVec.ofNat 64 nm.length) .full [0x3b#8]) ⊢
        ptsTo (setlocaleBufAddr pl) .full written' := by
      have h := ptsTo_merge_at (setlocaleBufAddr pl) .full (written ++ nm) [0x3b#8] (by simp; omega)
      have ha : setlocaleBufAddr pl + BitVec.ofNat 64 (written ++ nm).length =
          setlocaleBufAddr pl + BitVec.ofNat 64 written.length + BitVec.ofNat 64 nm.length := by
        simp only [List.length_append]; bv_omega
      rw [ha] at h; exact h
    sep_apply hMerge1
    sep_apply hMerge2
    have hAddrRem' : setlocaleBufAddr pl + BitVec.ofNat 64 written.length +
        BitVec.ofNat 64 nm.length + BitVec.ofNat 64 1 =
        setlocaleBufAddr pl + BitVec.ofNat 64 written'.length := by
      simp [written']; bv_omega
    rw [hAddrRem']
    -- Step the `b.ne 0x1a4` branch (`x27 = 8 * (k + 1)` vs `0x30`)
    have hx27Next : BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (8 * (k + 1)) := by bv_omega
    have hSameNextEq : BitVec.zeroExtend 64 (BitVec.truncate 32
        (if (cats 0 != cats idx) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sameCnt))
        else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sameCnt)) + 1#64)) =
        BitVec.ofNat 64 sameNext := by
      unfold sameNext
      by_cases heq : cats idx = cats 0
      · simp only [heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; bv_omega
      · have hne : (cats 0 != cats idx) = true := bne_iff_ne.mpr (Ne.symm heq)
        simp only [heq, hne, ↓reduceIte]; bv_omega
    have hSameIff' : sameNext = k + 1 ↔ ∀ j : Fin 6, j.val < k + 1 → cats j = cats 0 := by
      unfold sameNext
      constructor
      · intro hs j hj
        by_cases heq : cats idx = cats 0
        · simp only [heq, ↓reduceIte] at hs
          by_cases hjk : j.val < k
          · exact hSameIff.mp (by omega) j hjk
          · have hjeq : j = idx := Fin.ext (by dsimp only [idx]; omega)
            rw [hjeq]; exact heq
        · simp only [heq, ↓reduceIte] at hs; omega
      · intro hAll
        have hidx : cats idx = cats 0 := hAll idx (by simp [idx])
        simp only [hidx, ↓reduceIte]
        have hkEq : sameCnt = k := hSameIff.mpr (fun j hj => hAll j (by omega))
        omega
    have hCallNext : ∀ (rbNext : MachineRegs),
        rbNext.sp = rb0.sp - 0xb0#64 →
        rbNext.x19 = nmPtr →
        rbNext.x21 = Obj.pageOf (pl.symAddr "__locale_lock") →
        rbNext.x22 = setlocaleBufAddr pl + BitVec.ofNat 64 written'.length →
        rbNext.x23 = setlocaleCStrAddr pl →
        rbNext.x24 = pl.symAddr "__libc" + 0x38#64 →
        rbNext.x25 = 0x3b#64 →
        rbNext.x26 = pl.symAddr "__libc" →
        rbNext.x27 = BitVec.ofNat 64 (8 * (k + 1)) →
        rbNext.x28 = BitVec.ofNat 64 sameNext →
        CalleeSavedPreserved rb0 { rbNext with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr setlocaleAtom.id + (if rem' = 0 then 0x1f4#64 else 0x1a4#64))
          (localeSetCodeCtx pl ∗ ctxDeps ∗ regsOwn rbNext ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 0x50 ∗
            ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
            localeCachePtsTo head nodes ∗
            ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
            ptsTo (setlocaleBufAddr pl) .full written' ∗
            ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 written'.length) .full remBuf' ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              sepExists fun newBufBs : List (BitVec 8) =>
                ⌜newBufBs.length = 144⌝ ∗
                ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
                localeCachePtsTo head nodes ∗
                ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
                ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ P :=
      fun rbNext hspN hx19N hx21N hx22N hx23N hx24N hx25N hx26N hx27N hx28N hcsN =>
        ih (k + 1) (by omega) rbNext written' remBuf' sameNext nmPtr
          (by simp [written', remBuf', remAfterNm]; omega)
          (by simp [written']; omega)
          (fun _ => by simp [written']; omega)
          (by unfold sameNext; split <;> omega)
          hSameIff'
          (fun hk6 => by
            have hk5 : k = 5 := by omega
            have hidx5 : idx = 5 := Fin.ext (by simp [idx, hk5]; rfl)
            rw [← hidx5])
          hspN hx19N hx21N hx22N hx23N hx24N hx25N hx26N hx27N hx28N hcsN
    sym_branch hNe48
    · -- taken (`x27 + 8 ≠ 48`, so `rem' ≠ 0`, jump to `+01a4`)
      have hRemNZ : rem' ≠ 0 := by
        intro h0; subst h0
        have hk5 : k = 5 := by omega
        subst hk5
        exact bne_iff_ne.mp hNe48 (by decide)
      sym_bind_regs rbNext
      have hStep := hCallNext rbNext rfl rfl rfl (by dsimp only [rbNext, written']; simp; bv_omega)
        rfl rfl rfl rfl hx27Next hSameNextEq
        { d8_eq := hcs2.d8_eq.trans (hcs1.d8_eq.trans hcsL.d8_eq),
          d9_eq := hcs2.d9_eq.trans (hcs1.d9_eq.trans hcsL.d9_eq),
          d10_eq := hcs2.d10_eq.trans (hcs1.d10_eq.trans hcsL.d10_eq),
          d11_eq := hcs2.d11_eq.trans (hcs1.d11_eq.trans hcsL.d11_eq),
          d12_eq := hcs2.d12_eq.trans (hcs1.d12_eq.trans hcsL.d12_eq),
          d13_eq := hcs2.d13_eq.trans (hcs1.d13_eq.trans hcsL.d13_eq),
          d14_eq := hcs2.d14_eq.trans (hcs1.d14_eq.trans hcsL.d14_eq),
          d15_eq := hcs2.d15_eq.trans (hcs1.d15_eq.trans hcsL.d15_eq) }
      simp only [hRemNZ, ↓reduceIte] at hStep
      exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame) hStep
    · -- not taken (`x27 + 8 = 48`, so `rem' = 0`, fall through to `+01f4`)
      have hRem0 : rem' = 0 := by
        have hEq48 : BitVec.ofNat 64 (8 * k) + 8#64 = 48#64 := bne_eq_false_iff_eq.mp hNe48
        have hToNat : (BitVec.ofNat 64 (8 * k) + 8#64).toNat = 48 := by rw [hEq48]; rfl
        simp [BitVec.toNat_add, BitVec.toNat_ofNat] at hToNat; omega
      sym_bind_regs rbNext
      have hStep := hCallNext rbNext rfl rfl rfl (by dsimp only [rbNext, written']; simp; bv_omega)
        rfl rfl rfl rfl hx27Next hSameNextEq
        { d8_eq := hcs2.d8_eq.trans (hcs1.d8_eq.trans hcsL.d8_eq),
          d9_eq := hcs2.d9_eq.trans (hcs1.d9_eq.trans hcsL.d9_eq),
          d10_eq := hcs2.d10_eq.trans (hcs1.d10_eq.trans hcsL.d10_eq),
          d11_eq := hcs2.d11_eq.trans (hcs1.d11_eq.trans hcsL.d11_eq),
          d12_eq := hcs2.d12_eq.trans (hcs1.d12_eq.trans hcsL.d12_eq),
          d13_eq := hcs2.d13_eq.trans (hcs1.d13_eq.trans hcsL.d13_eq),
          d14_eq := hcs2.d14_eq.trans (hcs1.d14_eq.trans hcsL.d14_eq),
          d15_eq := hcs2.d15_eq.trans (hcs1.d15_eq.trans hcsL.d15_eq) }
      simp only [hRem0, ↓reduceIte] at hStep
      exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame) hStep

/-- Entry to `LC_ALL` formatting at `+017c` (used by both `cat = 6, name = NULL` and
    `cat = 6, name ≠ NULL` after committing `new[0..5]`). -/
private theorem setlocale_format_all_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (dqLock : Dfrac) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (hCatsValid : LocaleCatsValid pl nodes cats)
    (bufBs : List (BitVec 8)) (hBufLen : bufBs.length = 144)
    (hBufBd : (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64)
    (rb0 rbF : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hspF : rbF.sp = rb0.sp - 0xb0#64)
    (hsp_bd : 0xb0 ≤ rb0.sp.toNat)
    (hx3F : rbF.x3 = Obj.pageOf (pl.symAddr "__libc"))
    (hx21F : rbF.x21 = Obj.pageOf (pl.symAddr "__locale_lock"))
    (hcsF : CalleeSavedPreserved rb0 { rbF with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.atomAddr setlocaleAtom.id + 0x17c#64)
      (localeSetCodeCtx pl ∗ ctxDeps ∗ regsOwn rbF ∗
        StackBelow (rb0.sp - 0xb0#64) cap ∗
        ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x50#64) 0x50 ∗
        ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
        localeCachePtsTo head nodes ∗
        ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
        ptsTo (setlocaleBufAddr pl) .full bufBs ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧
            rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
          sepExists fun newBufBs : List (BitVec 8) =>
            ⌜newBufBs.length = 144⌝ ∗
            ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
            localeCachePtsTo head nodes ∗
            ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes cats) ∗
            ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ P := by
  have hrbF : rbF =
      { rbF with
        sp := rb0.sp - 0xb0#64,
        x3 := Obj.pageOf (pl.symAddr "__libc"),
        x21 := Obj.pageOf (pl.symAddr "__locale_lock") } := by
    cases rbF; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx3F, hx21F, hspF⟩
  rw [hrbF]
  unfold localeSetCodeCtx
  sym_steps 10
  sym_bind_regs rbL
  have hL := setlocale_fmt_loop_ok onExit pl hPl hUnlock hStrlen hMemcpy hcUtf8_0
    dqLock head nodes cats hCatsValid hBufBd rb0 hsp0 hsp_bd cap P
    6 0 rfl rbL [] bufBs 0 rbL.x19
    (by simp [hBufLen]) (by simp) (fun h => by omega) (by omega)
    ⟨fun _ j hj => by omega, fun _ => rfl⟩ (fun h => by omega)
    rfl rfl rfl
    (by dsimp only [rbL, setlocaleBufAddr]
        have hP : Add.add (Obj.pageOf (pl.atomAddr setlocale_bufAtomId)) (Obj.lo12Of (pl.atomAddr setlocale_bufAtomId)) =
            pl.atomAddr setlocale_bufAtomId := Pure.pageOf_add_lo12Of _
        simp only [List.length_nil]
        rw [hP]; bv_omega)
    (by dsimp only [rbL, setlocaleCStrAddr]; exact Pure.pageOf_add_lo12Of _)
    (by dsimp only [rbL]; exact Pure.pageOf_add_lo12Of _)
    rfl
    (by dsimp only [rbL]; exact Pure.pageOf_add_lo12Of _)
    rfl rfl
    { d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
      d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq }
  have hSplit0 : ptsTo (setlocaleBufAddr pl) .full bufBs ⊢
      ptsTo (setlocaleBufAddr pl) .full [] ∗
      ptsTo (setlocaleBufAddr pl + BitVec.ofNat 64 ([] : List (BitVec 8)).length) .full bufBs := by
    simpa using ptsTo_split_at (setlocaleBufAddr pl) .full bufBs 0 (by omega) (by omega)
  sep_apply hSplit0
  exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame) hL

/-! ## 4. `LC_ALL` 6-Category Parsing & Update Loop (`+011c..+017c`) -/

private theorem setlocale_all_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hGetLocale : ∀ cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries
      secByte head nodes malStk Pmal Qmal,
      (let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
       norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
         localeCacheFind norm nodes = none →
       AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
         (localeMalloc48Spec malStk Pmal Qmal)) →
      AbiCallOk onExit (pl.symAddr "__get_locale") (localeSetCodeCtx pl ∗ ctxDeps)
        (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
          envp entries secByte head nodes malStk Pmal Qmal))
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (namePtr : BitVec 64) (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (hNoLocpath : envLookup strBytesMuslLocpath entries = 0#64)
    (hcUtf8_0 : pl.symAddr "__c_dot_utf8" ≠ 0#64)
    (hcUtf8_neg : pl.symAddr "__c_dot_utf8" ≠ 0xffffffffffffffff#64)
    (secByte : BitVec 8) (oldCats : Fin 6 → BitVec 64)
    (bufBs : List (BitVec 8)) (hBufLen : bufBs.length = 144)
    (hBufBd : (setlocaleBufAddr pl).toNat + 144 ≤ 2 ^ 64)
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (hMalloc48 : ∀ (curNodes : List (BitVec 64 × List (BitVec 8))) (norm : List (BitVec 8)),
      (∃ k : Nat, k < 6 ∧
        norm = localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries)) ∧
      norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
      localeCacheFind norm curNodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk (Pmal curNodes)
          (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, norm) :: curNodes))))
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0xb0 ≤ rb0.sp.toNat)
    (cap : Nat) (hcap : 0x170 + max 80 malStk ≤ cap) :
    ∀ (rem k : Nat) (hk : k + rem = 6) (rbL : MachineRegs)
      (curPtr : BitVec 64) (curS : List (BitVec 8)) (Rname : SepProp)
      (part partTail : List (BitVec 8))
      (curHead : BitVec 64) (curNodes : List (BitVec 64 × List (BitVec 8)))
      (accCats : Fin 6 → BitVec 64),
      ((cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname) ⊢
        cstrPaddedPtsTo namePtr dqName name namePad) →
      (0#8 ∉ part ∧ part.length + 1 + partTail.length = 24) →
      (∀ j : Fin 6, j.val < k → LocaleCatPtrValid pl curNodes (accCats j)) →
      (k = 0 → curS = name ∧ part = strBytesCDotUtf8) →
      (0 < k → curS = (setlocaleAllPart name (k - 1)).1 ∧
        part = (setlocaleAllPart name (k - 1)).2) →
      rbL.sp = rb0.sp - 0xb0#64 →
      rbL.x19 = curPtr →
      rbL.x21 = Obj.pageOf (pl.symAddr "__locale_lock") →
      rbL.x22 = BitVec.ofNat 64 k →
      rbL.x23 = (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k) →
      rbL.x24 = (rb0.sp - 0xb0#64) + 0x68#64 →
      CalleeSavedPreserved rb0 { rbL with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr setlocaleAtom.id + (if rem = 0 then 0x158#64 else 0x11c#64))
        (localeSetCodeCtx pl ∗ ctxDeps ∗ regsOwn rbL ∗
          StackBelow (rb0.sp - 0xb0#64) cap ∗
          ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsToUninit (rb0.sp - 0x60#64) 24 ∗
          ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (part ++ [0#8] ++ partTail) ∗
          ptsTo ((rb0.sp - 0xb0#64) + 0x80#64) .full ((localeCatsBytes accCats).take (8 * k)) ∗
          ptsToUninit ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k)) (48 - 8 * k) ∗
          cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname ∗
          ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
          ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
          ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
          (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
          ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
          ptsTo (localeCacheHeadAddr pl) .full (leBytes64 curHead) ∗
          localeCachePtsTo curHead curNodes ∗
          ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes oldCats) ∗
          ptsTo (setlocaleBufAddr pl) .full bufBs ∗ Pmal curNodes)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
            sepExists fun newHead : BitVec 64 =>
            sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
            sepExists fun newCats : Fin 6 → BitVec 64 =>
            sepExists fun newBufBs : List (BitVec 8) =>
              ⌜(∀ j : Fin 6, j.val < k → newCats j = accCats j) ∧
                (∃ seqNodes : Fin (rem + 1) → List (BitVec 64 × List (BitVec 8)),
                  seqNodes ⟨0, by omega⟩ = curNodes ∧
                  seqNodes ⟨rem, by omega⟩ = newNodes ∧
                  ∀ i : Fin rem,
                    GetLocaleOutcome pl (BitVec.ofNat 32 (k + i.val))
                      (localeNormalizeName (localeSelectRaw (k + i.val)
                        (setlocaleAllPart name (k + i.val)).2 envp entries))
                      (seqNodes ⟨i.val, by omega⟩) (seqNodes ⟨i.val + 1, by omega⟩)
                      (newCats ⟨k + i.val, by omega⟩)) ∧
                LocaleCatsValid pl newNodes newCats ∧
                newBufBs.length = 144 ∧
                rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats⌝ ∗
              cstrPaddedPtsTo namePtr dqName name namePad ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
              ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
              ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
              ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
              localeCachePtsTo newHead newNodes ∗
              ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes newCats) ∗
              ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ Pmal newNodes := by
  have ⟨_, _, _, _, hVenMemcpy, hVenGetLoc, hVenStrchr, _, _, _, _, _⟩ := hPl
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_b0_mod16 hsp0 hsp_bd
  have hPartBd : ((rb0.sp - 0xb0#64) + 0x68#64).toNat + 24 ≤ 2 ^ 64 := by
    have h1 : (rb0.sp - 0xb0#64).toNat = rb0.sp.toNat - 0xb0 := by
      rw [BitVec.toNat_sub_of_le (by show (0xb0#64 : BitVec 64).toNat ≤ rb0.sp.toNat; exact hsp_bd)]; rfl
    have h2 : ((rb0.sp - 0xb0#64) + 0x68#64).toNat = rb0.sp.toNat - 0xb0 + 0x68 := by
      rw [BitVec.toNat_add, h1]; have : (0x68#64 : BitVec 64).toNat = 0x68 := rfl
      have := rb0.sp.isLt; omega
    have := rb0.sp.isLt; omega
  intro rem
  induction rem with
  | zero =>
    intro k hk rbL curPtr curS Rname part partTail curHead curNodes accCats
      hNameBack ⟨_, hPartSum⟩ hAccValid _ _ hspL hx19 hx21 hx22 hx23 hx24 hcsL
    have hk6 : k = 6 := by omega
    subst hk6
    simp only [↓reduceIte]
    have hrbL : rbL = { rbL with sp := rb0.sp - 0xb0#64, x21 := Obj.pageOf (pl.symAddr "__locale_lock") } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx21, hspL⟩
    rw [hrbL]
    sep_apply hNameBack
    have hTake48 : (localeCatsBytes accCats).take (8 * 6) = localeCatsBytes accCats :=
      List.take_of_length_le (by rw [localeCatsBytes_length]; omega)
    rw [hTake48]
    -- Split `ptsToUninit (rb0.sp - 0x60) 24` into `[16, 8]` so `stp x27, x28, [sp, #0x50]` has exact slot
    stack_frame split (rb0.sp - 0x60#64) [16, 8]
    -- Split `new[0..5]` and `oldCats` into 3 × 16-byte pairs for the 3 `ldp`/`stp` instructions
    have hNew3 := localeCats_split_3pairs ((rb0.sp - 0xb0#64) + 0x80#64) .full accCats
    have hOld3 := localeCats_split_3pairs (pl.symAddr "__libc" + 0x38#64) .full oldCats
    have hNewBase : (rb0.sp - 0xb0#64) + 0x80#64 = rb0.sp - 0x30#64 := by bv_omega
    rw [hNewBase] at hNew3 ⊢
    rw [hNew3, hOld3]
    unfold localeSetCodeCtx
    sym_steps 4
    have hLibcP : Add.add (Obj.pageOf (pl.symAddr "__libc")) (Obj.lo12Of (pl.symAddr "__libc")) =
        pl.symAddr "__libc" := Pure.pageOf_add_lo12Of _
    rw [hLibcP]
    sym_steps 5
    simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
      word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
    -- Re-merge `accCats` at `__libc + 0x38`, convert stack slots `[0x60..0xb0)` back to `ptsToUninit 0x50`
    have hMergeCats : (ptsTo (pl.symAddr "__libc" + 0x38#64) .full (leBytes64 (accCats 0) ++ leBytes64 (accCats 1)) ∗
        ptsTo (pl.symAddr "__libc" + 0x38#64 + 16#64) .full (leBytes64 (accCats 2) ++ leBytes64 (accCats 3)) ∗
        ptsTo (pl.symAddr "__libc" + 0x38#64 + 32#64) .full (leBytes64 (accCats 4) ++ leBytes64 (accCats 5))) ⊢
        ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes accCats) :=
      Entails.of_eq (localeCats_split_3pairs (pl.symAddr "__libc" + 0x38#64) .full accCats).symm
    sep_apply hMergeCats
    have hUnPart : ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (part ++ [0#8] ++ partTail) ⊢
        |==> ptsToUninit (rb0.sp - 0x48#64) 24 := by
      have ha : (rb0.sp - 0xb0#64) + 0x68#64 = rb0.sp - 0x48#64 := by bv_omega
      rw [ha]; exact stackFrame_ptsTo_to_uninit_len (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    have hUnN0 : ptsTo (rb0.sp - 0x30#64) .full (leBytes64 (accCats 0) ++ leBytes64 (accCats 1)) ⊢
        |==> ptsToUninit (rb0.sp - 0x30#64) 16 :=
      stackFrame_ptsTo_to_uninit_len (leBytes64_pair_len _ _)
    have hUnN1 : ptsTo (rb0.sp - 0x30#64 + 16#64) .full (leBytes64 (accCats 2) ++ leBytes64 (accCats 3)) ⊢
        |==> ptsToUninit (rb0.sp - 0x20#64) 16 := by
      have ha : rb0.sp - 0x30#64 + 16#64 = rb0.sp - 0x20#64 := by bv_omega
      rw [ha]; exact stackFrame_ptsTo_to_uninit_len (leBytes64_pair_len _ _)
    have hUnN2 : ptsTo (rb0.sp - 0x30#64 + 32#64) .full (leBytes64 (accCats 4) ++ leBytes64 (accCats 5)) ⊢
        |==> ptsToUninit (rb0.sp - 0x10#64) 16 := by
      have ha : rb0.sp - 0x30#64 + 32#64 = rb0.sp - 0x10#64 := by bv_omega
      rw [ha]; exact stackFrame_ptsTo_to_uninit_len (leBytes64_pair_len _ _)
    sep_apply hUnPart; sep_apply hUnN0; sep_apply hUnN1; sep_apply hUnN2
    have hsp50 : rb0.sp - 0x60#64 + 16#64 = rb0.sp - 0x50#64 := by bv_omega
    rw [hsp50]
    stack_frame join (rb0.sp - 0x50#64)
    have hUnEmpty48 : ptsToUninit (rb0.sp - 0x30#64 + BitVec.ofNat 64 (8 * 6)) (48 - 8 * 6) ⊢ emp := by
      have h0 : 48 - 8 * 6 = 0 := rfl
      rw [h0, ptsToUninit_zero]; exact Entails.refl _
    sep_apply hUnEmpty48
    rw [hcsL.x27_eq, hcsL.x28_eq]
    sym_bind_regs rbF
    have hAccValidAll : LocaleCatsValid pl curNodes accCats := fun j => hAccValid j j.isLt
    refine Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
      (Reaches.mono_post (fun pc' => by
        refine pure_sepConj_elim_left fun hpc => ?_
        refine sepExists_elim fun rb' => ?_
        refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
        refine Entails.trans ?_ (sepExists_intro _ rb')
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
        refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
        refine sepExists_elim fun newBufBs => ?_
        refine pure_sepConj_elim_left fun hnbLen => ?_
        refine Entails.trans ?_ (sepExists_intro _ curHead)
        refine Entails.trans ?_ (sepExists_intro _ curNodes)
        refine Entails.trans ?_ (sepExists_intro _ accCats)
        refine Entails.trans ?_ (sepExists_intro _ newBufBs)
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨fun _ _ => rfl, ⟨fun _ => curNodes, rfl, rfl, fun i => Fin.elim0 i⟩,
            hAccValidAll, hnbLen, hret'⟩) (by sep_perm)))
        (setlocale_format_all_ok onExit pl hPl hUnlock hStrlen hMemcpy hcUtf8_0
          dqLock curHead curNodes accCats hAccValidAll bufBs hBufLen hBufBd
          rb0 rbF hsp0 rfl hsp_bd rfl rfl
          { d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }
          cap
          (cstrPaddedPtsTo namePtr dqName name namePad ∗
            ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 curHead) ∗ Pmal curNodes)))
  | succ rem' ih =>
    intro k hk rbL curPtr curS Rname part partTail curHead curNodes accCats
      hNameBack ⟨hPart0, hPartSum⟩ hAccValid hk0 hkPos hspL hx19 hx21 hx22 hx23 hx24 hcsL
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hkLt : k < 6 := by omega
    let idx : Fin 6 := ⟨k, hkLt⟩
    have hrbL : rbL =
        { rbL with
          sp := rb0.sp - 0xb0#64, x19 := curPtr,
          x21 := Obj.pageOf (pl.symAddr "__locale_lock"), x22 := BitVec.ofNat 64 k,
          x23 := (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k),
          x24 := (rb0.sp - 0xb0#64) + 0x68#64 } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]
      exact ⟨hx19, hx21, hx22, hx23, hx24, hspL⟩
    rw [hrbL]
    -- Helper at `+00f8` after updating `(curPtr, curS, part, partTail)` for iteration `k`
    have hStepEq : setlocalePartStep curS part = setlocaleAllPart name k := by
      cases k with
      | zero =>
        have ⟨hs, hp⟩ := hk0 rfl
        rw [hs, hp]; rfl
      | succ k' =>
        have ⟨hs, hp⟩ := hkPos (by omega)
        simp only [Nat.add_sub_cancel] at hs hp
        rw [hs, hp]; rfl
    have hAtF8 : ∀ (rbF8 : MachineRegs) (nextPtr : BitVec 64) (nextS : List (BitVec 8))
        (Rnext : SepProp) (nextPart nextPartTail : List (BitVec 8)),
        ((cstrPaddedPtsTo nextPtr dqName nextS namePad ∗ Rnext) ⊢
          cstrPaddedPtsTo namePtr dqName name namePad) →
        nextS = (setlocaleAllPart name k).1 →
        nextPart = (setlocaleAllPart name k).2 →
        (0#8 ∉ nextPart ∧ nextPart.length + 1 + nextPartTail.length = 24) →
        rbF8.sp = rb0.sp - 0xb0#64 →
        rbF8.x19 = nextPtr →
        rbF8.x21 = Obj.pageOf (pl.symAddr "__locale_lock") →
        rbF8.x22 = BitVec.ofNat 64 k →
        rbF8.x23 = (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k) →
        rbF8.x24 = (rb0.sp - 0xb0#64) + 0x68#64 →
        CalleeSavedPreserved rb0 { rbF8 with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr setlocaleAtom.id + 0xf8#64)
          (localeSetCodeCtx pl ∗ ctxDeps ∗ regsOwn rbF8 ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsToUninit (rb0.sp - 0x60#64) 24 ∗
            ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (nextPart ++ [0#8] ++ nextPartTail) ∗
            ptsTo ((rb0.sp - 0xb0#64) + 0x80#64) .full ((localeCatsBytes accCats).take (8 * k)) ∗
            ptsToUninit ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k)) (48 - 8 * k) ∗
            cstrPaddedPtsTo nextPtr dqName nextS namePad ∗ Rnext ∗
            ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
            ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 curHead) ∗
            localeCachePtsTo curHead curNodes ∗
            ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes oldCats) ∗
            ptsTo (setlocaleBufAddr pl) .full bufBs ∗ Pmal curNodes)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              sepExists fun newHead : BitVec 64 =>
              sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
              sepExists fun newCats : Fin 6 → BitVec 64 =>
              sepExists fun newBufBs : List (BitVec 8) =>
                ⌜(∀ j : Fin 6, j.val < k → newCats j = accCats j) ∧
                  (∃ seqNodes : Fin (rem' + 2) → List (BitVec 64 × List (BitVec 8)),
                    seqNodes ⟨0, by omega⟩ = curNodes ∧
                    seqNodes ⟨rem' + 1, by omega⟩ = newNodes ∧
                    ∀ i : Fin (rem' + 1),
                      GetLocaleOutcome pl (BitVec.ofNat 32 (k + i.val))
                        (localeNormalizeName (localeSelectRaw (k + i.val)
                          (setlocaleAllPart name (k + i.val)).2 envp entries))
                        (seqNodes ⟨i.val, by omega⟩) (seqNodes ⟨i.val + 1, by omega⟩)
                        (newCats ⟨k + i.val, by omega⟩)) ∧
                  LocaleCatsValid pl newNodes newCats ∧
                  newBufBs.length = 144 ∧
                  rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats⌝ ∗
                cstrPaddedPtsTo namePtr dqName name namePad ∗
                ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
                ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                localeCachePtsTo newHead newNodes ∗
                ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes newCats) ∗
                ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ Pmal newNodes := by
      intro rbF8 nextPtr nextS Rnext nextPart nextPartTail hNextBack hNS hNP ⟨hNP0, hNPSum⟩
        hspF8 hx19F8 hx21F8 hx22F8 hx23F8 hx24F8 hcsF8
      have hrbF8 : rbF8 =
          { rbF8 with
            sp := rb0.sp - 0xb0#64, x19 := nextPtr,
            x21 := Obj.pageOf (pl.symAddr "__locale_lock"), x22 := BitVec.ofNat 64 k,
            x23 := (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k),
            x24 := (rb0.sp - 0xb0#64) + 0x68#64 } := by
        cases rbF8; simp only [MachineRegs.mk.injEq, true_and, and_true]
        exact ⟨hx19F8, hx21F8, hx22F8, hx23F8, hx24F8, hspF8⟩
      rw [hrbF8]
      -- Pack `part` into `cstrPtsTo`, call `__get_locale(k, sp' + 0x68)`
      have hPackPart : ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (nextPart ++ [0#8] ++ nextPartTail) ⊢
          cstrPtsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full nextPart nextPartTail := by
        unfold cstrPtsTo
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (sepConj_mono (pure_intro ⟨hNP0, by omega⟩) (Entails.refl _))
      sep_apply hPackPart
      unfold localeSetCodeCtx
      sym_steps 3
      have hK32 : (BitVec.ofNat 32 k).toNat < 6 := by simp [BitVec.toNat_ofNat]; omega
      let normK := localeNormalizeName (localeSelectRaw (BitVec.ofNat 32 k).toNat nextPart envp entries)
      have hGetCtx : AbiCallOk onExit (pl.symAddr "__get_locale")
          (CodeAtomLoaded setlocaleAtom pl ∗ localeSetRodataCtx pl ∗ ctxDeps)
          (getLocaleSpec pl (BitVec.ofNat 32 k) ((rb0.sp - 0xb0#64) + 0x68#64) .full
            dqEnvPtr dqArr dqStr dqSec nextPart nextPartTail envp entries secByte curHead curNodes
            malStk (Pmal curNodes) (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, normK) :: curNodes))) :=
        AbiCallOk.mono_ctx (by unfold localeSetCodeCtx; sep_perm)
          (hGetLocale (BitVec.ofNat 32 k) ((rb0.sp - 0xb0#64) + 0x68#64) .full
            dqEnvPtr dqArr dqStr dqSec nextPart nextPartTail envp entries secByte curHead curNodes
            malStk (Pmal curNodes) (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, normK) :: curNodes))
            (fun h => hMalloc48 curNodes normK
              ⟨⟨k, hkLt, by dsimp only [normK]; rw [hNP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩, h⟩))
      sym_call hGetCtx
      sym_open_inv as ⟨midHead, midNodes, hOut⟩
      have hcsG : CalleeSavedPreserved _ rb_ret := hcs
      have hMalDrop := merge_mal_post_nodes Pmal pl (BitVec.ofNat 32 k) normK curNodes midNodes rb_ret.x0 hOut
      sep_apply hMalDrop
      have hUnpackPart : cstrPtsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full nextPart nextPartTail ⊢
          ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (nextPart ++ [0#8] ++ nextPartTail) := by
        unfold cstrPtsTo; exact pure_sepConj_elim_left fun _ => Entails.refl _
      sep_apply hUnpackPart
      have hNeNeg1 : rb_ret.x0 ≠ 0xffffffffffffffff#64 := getLocaleOutcome_ne_neg1 hOut
      -- Split 8 bytes from `ptsToUninit (sp'+0x80+8*k) (48 - 8*k)` for `str x0, [x23], #8`
      have hSplitUn : ptsToUninit ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k)) (48 - 8 * k) ⊢
          ptsToUninit ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k)) 8 ∗
          ptsToUninit ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * (k + 1))) (48 - 8 * (k + 1)) :=
        stackFrame_split_step (by omega) (by omega) (by bv_omega)
      sep_apply hSplitUn
      sym_steps 1
      sym_branch hEqNeg1
      · exfalso
        have hAdd0 : rb_ret.x0 + 1#64 = 0#64 := of_decide_eq_true hEqNeg1
        exact hNeNeg1 (by bv_omega)
      · have hSlotK : (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k) =
            rb0.sp - 176#64 + BitVec.ofNat 64 (128 + 8 * k) := by bv_omega
        rw [hSlotK]
        sym_steps 3
        rw [← hSlotK]
        let accCats' := updateCat accCats idx rb_ret.x0
        have hTakeNext : (localeCatsBytes accCats).take (8 * k) ++ leBytes64 rb_ret.x0 =
            (localeCatsBytes accCats').take (8 * (k + 1)) := by
          have hl : ∀ x : BitVec 64, (leBytes64 x).length = 8 := AtomSep.Pure.leBytes64_length
          have ht : ∀ (x : BitVec 64) (n : Nat), 8 ≤ n → (leBytes64 x).take n = leBytes64 x :=
            fun x n hn => List.take_of_length_le (by rw [hl]; omega)
          have h0 : ∀ (x : BitVec 64), (leBytes64 x).take 0 = [] := fun _ => rfl
          have hEqFin : ∀ i : Fin 6, (i = idx) ↔ i.val = k :=
            fun i => ⟨fun h => by subst h; rfl, fun h => Fin.ext h⟩
          have h3 : (3 : Fin 6).val = 3 := rfl
          have h4 : (4 : Fin 6).val = 4 := rfl
          have h5 : (5 : Fin 6).val = 5 := rfl
          unfold accCats' localeCatsBytes updateCat
          simp only [hEqFin]
          match k with
          | 0 | 1 | 2 | 3 | 4 | 5 =>
            simp [List.take_append, hl, ht, h0, h3, h4, h5,
              List.append_assoc, List.append_nil, List.nil_append]
          | _ + 6 => omega
        have hMergeAcc : (ptsTo ((rb0.sp - 0xb0#64) + 0x80#64) .full ((localeCatsBytes accCats).take (8 * k)) ∗
            ptsTo ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k)) .full (leBytes64 rb_ret.x0)) ⊢
            ptsTo ((rb0.sp - 0xb0#64) + 0x80#64) .full ((localeCatsBytes accCats').take (8 * (k + 1))) := by
          have h := ptsTo_merge_at ((rb0.sp - 0xb0#64) + 0x80#64) .full
            ((localeCatsBytes accCats).take (8 * k)) (leBytes64 rb_ret.x0)
            (by simp [localeCatsBytes_length, AtomSep.Pure.leBytes64_length]; omega)
          have hlenK : ((localeCatsBytes accCats).take (8 * k)).length = 8 * k := by
            simp [localeCatsBytes_length]; omega
          rw [hlenK, hTakeNext] at h; exact h
        sep_apply hMergeAcc
        have hAccValid' : ∀ j : Fin 6, j.val < k + 1 → LocaleCatPtrValid pl midNodes (accCats' j) := by
          intro j hj
          by_cases hjeq : j = idx
          · subst hjeq; simp only [accCats', updateCat, ↓reduceIte]
            exact getLocaleOutcome_valid hOut
          · simp only [accCats', updateCat, hjeq, ↓reduceIte]
            have hlt : j.val < k := by
              have hne : j.val ≠ k := fun h => hjeq (Fin.ext h)
              omega
            rcases hAccValid j hlt with h0 | hU | ⟨nm, hMem⟩
            · exact Or.inl h0
            · exact Or.inr (Or.inl hU)
            · exact Or.inr (Or.inr ⟨nm, getLocaleOutcome_mono hOut _ hMem⟩)
        have hPostLift : ∀ (pc' : BitVec 64),
            (⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
                sepExists fun newHead : BitVec 64 =>
                sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
                sepExists fun newCats : Fin 6 → BitVec 64 =>
                sepExists fun newBufBs : List (BitVec 8) =>
                  ⌜(∀ j : Fin 6, j.val < k + 1 → newCats j = accCats' j) ∧
                    (∃ seqNodes : Fin (rem' + 1) → List (BitVec 64 × List (BitVec 8)),
                      seqNodes ⟨0, by omega⟩ = midNodes ∧
                      seqNodes ⟨rem', by omega⟩ = newNodes ∧
                      ∀ i : Fin rem',
                        GetLocaleOutcome pl (BitVec.ofNat 32 (k + 1 + i.val))
                          (localeNormalizeName (localeSelectRaw (k + 1 + i.val)
                            (setlocaleAllPart name (k + 1 + i.val)).2 envp entries))
                          (seqNodes ⟨i.val, by omega⟩) (seqNodes ⟨i.val + 1, by omega⟩)
                          (newCats ⟨k + 1 + i.val, by omega⟩)) ∧
                    LocaleCatsValid pl newNodes newCats ∧
                    newBufBs.length = 144 ∧
                    rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats⌝ ∗
                  cstrPaddedPtsTo namePtr dqName name namePad ∗
                  ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
                  ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
                  ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                  (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                  ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                  ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                  localeCachePtsTo newHead newNodes ∗
                  ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes newCats) ∗
                  ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ Pmal newNodes) ⊢
            (⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
                sepExists fun newHead : BitVec 64 =>
                sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
                sepExists fun newCats : Fin 6 → BitVec 64 =>
                sepExists fun newBufBs : List (BitVec 8) =>
                  ⌜(∀ j : Fin 6, j.val < k → newCats j = accCats j) ∧
                    (∃ seqNodes : Fin (rem' + 2) → List (BitVec 64 × List (BitVec 8)),
                      seqNodes ⟨0, by omega⟩ = curNodes ∧
                      seqNodes ⟨rem' + 1, by omega⟩ = newNodes ∧
                      ∀ i : Fin (rem' + 1),
                        GetLocaleOutcome pl (BitVec.ofNat 32 (k + i.val))
                          (localeNormalizeName (localeSelectRaw (k + i.val)
                            (setlocaleAllPart name (k + i.val)).2 envp entries))
                          (seqNodes ⟨i.val, by omega⟩) (seqNodes ⟨i.val + 1, by omega⟩)
                          (newCats ⟨k + i.val, by omega⟩)) ∧
                    LocaleCatsValid pl newNodes newCats ∧
                    newBufBs.length = 144 ∧
                    rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats⌝ ∗
                  cstrPaddedPtsTo namePtr dqName name namePad ∗
                  ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
                  ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
                  ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                  (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                  ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                  ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                  localeCachePtsTo newHead newNodes ∗
                  ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes newCats) ∗
                  ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ Pmal newNodes) := fun pc' => by
          refine pure_sepConj_elim_left fun hpc => ?_
          refine sepExists_elim fun rb' => ?_
          refine pure_sepConj_elim_left fun hcs' => ?_
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
          refine Entails.trans ?_ (sepExists_intro _ rb')
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
          refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ _)
            (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
          refine sepExists_elim fun nh => sepExists_elim fun nn =>
            sepExists_elim fun nc => sepExists_elim fun nb => ?_
          refine pure_sepConj_elim_left fun ⟨hAgree, ⟨seqN, hS0, hSE, hSteps⟩, hVal', hBL', hRet'⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ nh)
          refine Entails.trans ?_ (sepExists_intro _ nn)
          refine Entails.trans ?_ (sepExists_intro _ nc)
          refine Entails.trans ?_ (sepExists_intro _ nb)
          have hAgree' : ∀ j : Fin 6, j.val < k → nc j = accCats j := fun j hj => by
            have h1 := hAgree j (by omega)
            have hne : j ≠ idx := fun h => by subst h; simp [idx] at hj
            rw [h1]; simp [accCats', updateCat, hne]
          have hNcK : nc idx = rb_ret.x0 := by
            have h1 := hAgree idx (by simp [idx])
            rw [h1]; simp [accCats', updateCat]
          let seqN' : Fin (rem' + 2) → List (BitVec 64 × List (BitVec 8)) := fun i =>
            if h : i.val = 0 then curNodes else seqN ⟨i.val - 1, by omega⟩
          have hSeqOk : ∃ sN : Fin (rem' + 2) → List (BitVec 64 × List (BitVec 8)),
              sN ⟨0, by omega⟩ = curNodes ∧ sN ⟨rem' + 1, by omega⟩ = nn ∧
              ∀ i : Fin (rem' + 1),
                GetLocaleOutcome pl (BitVec.ofNat 32 (k + i.val))
                  (localeNormalizeName (localeSelectRaw (k + i.val)
                    (setlocaleAllPart name (k + i.val)).2 envp entries))
                  (sN ⟨i.val, by omega⟩) (sN ⟨i.val + 1, by omega⟩)
                  (nc ⟨k + i.val, by omega⟩) := by
            refine ⟨seqN', rfl, by simp [seqN', hSE], fun i => ?_⟩
            rcases i with ⟨iv, hiv⟩
            cases iv with
            | zero =>
              have hS0' : seqN' ⟨0, by omega⟩ = curNodes := rfl
              have hS1' : seqN' ⟨0 + 1, by omega⟩ = midNodes := by
                simp only [seqN', Nat.zero_add, Nat.one_ne_zero, ↓reduceDIte, Nat.sub_self]; exact hS0
              rw [hS0', hS1']
              simp only [Nat.add_zero]
              have hFinEq : (⟨k, by omega⟩ : Fin 6) = idx := rfl
              rw [hFinEq, hNcK]
              have hKToNat : (BitVec.ofNat 32 k).toNat = k := by simp [BitVec.toNat_ofNat]; omega
              rw [hKToNat, hNP] at hOut
              exact hOut
            | succ iv' =>
              have hS1' : seqN' ⟨iv' + 1, by omega⟩ = seqN ⟨iv', by omega⟩ := by
                simp only [seqN', Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
              have hS2' : seqN' ⟨iv' + 1 + 1, by omega⟩ = seqN ⟨iv' + 1, by omega⟩ := by
                simp only [seqN', Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
              rw [hS1', hS2']
              have hSt := hSteps ⟨iv', by omega⟩
              have hAdd1 : k + (iv' + 1) = (k + 1) + iv' := by omega
              simpa only [hAdd1] using hSt
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (sepConj_mono (pure_intro ⟨hAgree', hSeqOk, hVal', hBL', hRet'⟩) (by sep_perm))
        sym_branch hEq6
        · -- taken (`k + 1 == 6`, so `rem' = 0`, jump to `+0158`)
          have hRem0 : rem' = 0 := by
            have h1 := beq_iff_eq.mp hEq6
            bv_omega
          sym_bind_regs rbNext
          have hNext := ih (k + 1) (by omega) rbNext nextPtr nextS Rnext nextPart nextPartTail
            midHead midNodes accCats' hNextBack ⟨hNP0, hNPSum⟩ hAccValid'
            (fun h => by omega) (fun _ => by simp only [Nat.add_sub_cancel]; exact ⟨hNS, hNP⟩)
            rfl rfl rfl (by dsimp only [rbNext]; bv_omega) (by dsimp only [rbNext]; bv_omega) rfl
            { x27_eq := hcsF8.x27_eq, x28_eq := hcsF8.x28_eq,
              d8_eq := hcsG.d8_eq.trans hcsF8.d8_eq, d9_eq := hcsG.d9_eq.trans hcsF8.d9_eq,
              d10_eq := hcsG.d10_eq.trans hcsF8.d10_eq, d11_eq := hcsG.d11_eq.trans hcsF8.d11_eq,
              d12_eq := hcsG.d12_eq.trans hcsF8.d12_eq, d13_eq := hcsG.d13_eq.trans hcsF8.d13_eq,
              d14_eq := hcsG.d14_eq.trans hcsF8.d14_eq, d15_eq := hcsG.d15_eq.trans hcsF8.d15_eq }
          have hPc0 : (if rem' = 0 then (0x158#64 : BitVec 64) else 0x11c#64) = 0x158#64 := by
            simp only [hRem0, ↓reduceIte]
          rw [hPc0] at hNext
          exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
            (Reaches.mono_post hPostLift hNext)
        · -- not taken (`k + 1 ≠ 6`, so `rem' ≠ 0`, fall through to `+011c`)
          have hRemNZ : rem' ≠ 0 := by
            intro h0; subst h0
            have hk5 : k = 5 := by omega
            subst hk5
            exact beq_eq_false_iff_ne.mp hEq6 (by bv_omega)
          sym_bind_regs rbNext
          have hNext := ih (k + 1) (by omega) rbNext nextPtr nextS Rnext nextPart nextPartTail
            midHead midNodes accCats' hNextBack ⟨hNP0, hNPSum⟩ hAccValid'
            (fun h => by omega) (fun _ => by simp only [Nat.add_sub_cancel]; exact ⟨hNS, hNP⟩)
            rfl rfl rfl (by dsimp only [rbNext]; bv_omega) (by dsimp only [rbNext]; bv_omega) rfl
            { x27_eq := hcsF8.x27_eq, x28_eq := hcsF8.x28_eq,
              d8_eq := hcsG.d8_eq.trans hcsF8.d8_eq, d9_eq := hcsG.d9_eq.trans hcsF8.d9_eq,
              d10_eq := hcsG.d10_eq.trans hcsF8.d10_eq, d11_eq := hcsG.d11_eq.trans hcsF8.d11_eq,
              d12_eq := hcsG.d12_eq.trans hcsF8.d12_eq, d13_eq := hcsG.d13_eq.trans hcsF8.d13_eq,
              d14_eq := hcsG.d14_eq.trans hcsF8.d14_eq, d15_eq := hcsG.d15_eq.trans hcsF8.d15_eq }
          simp only [hRemNZ, ↓reduceIte] at hNext
          exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
            (Reaches.mono_post hPostLift hNext)
    -- Execute `+011c`: extract string VA/non-null properties, then call `__strchrnul(curPtr, ';')`
    refine Reaches.mono_pre (by sep_perm : _ ⊢ cstrPaddedPtsTo curPtr dqName curS namePad ∗ _) ?_
    refine Reaches_cstrPadded_props fun hCurNZ hCur0 hCurPad hCurBd hCurLt => ?_
    -- Shared helper for `+00d8..+00f8` (`l ≤ 23` copy-and-advance path)
    have hCopyD8 : ∀ (rbD8 : MachineRegs) (l : Nat) (hle : l ≤ curS.length) (hl23 : l ≤ 23)
        (b : BitVec 8) (hb : (curS ++ [0#8] ++ namePad).getD l 0#8 = b)
        (nextPtr : BitVec 64) (nextS : List (BitVec 8)) (Rnext : SepProp)
        (hAdv : cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname ⊢
          cstrPaddedPtsTo nextPtr dqName nextS namePad ∗ Rnext)
        (hNextBack : cstrPaddedPtsTo nextPtr dqName nextS namePad ∗ Rnext ⊢
          cstrPaddedPtsTo namePtr dqName name namePad)
        (hNextPtr : nextPtr = if b = 0#8 then curPtr else curPtr + BitVec.ofNat 64 l + 1#64)
        (hNS : nextS = (setlocaleAllPart name k).1)
        (hNP : curS.take l = (setlocaleAllPart name k).2),
        rbD8.sp = rb0.sp - 0xb0#64 →
        rbD8.x19 = curPtr →
        rbD8.x20 = curPtr + BitVec.ofNat 64 l →
        rbD8.x21 = Obj.pageOf (pl.symAddr "__locale_lock") →
        rbD8.x22 = BitVec.ofNat 64 k →
        rbD8.x23 = (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k) →
        rbD8.x24 = (rb0.sp - 0xb0#64) + 0x68#64 →
        rbD8.x25 = BitVec.ofNat 64 l →
        CalleeSavedPreserved rb0 { rbD8 with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr setlocaleAtom.id + 0xd8#64)
          (localeSetCodeCtx pl ∗ ctxDeps ∗ regsOwn rbD8 ∗
            StackBelow (rb0.sp - 0xb0#64) cap ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x80#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsToUninit (rb0.sp - 0x60#64) 24 ∗
            ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (part ++ [0#8] ++ partTail) ∗
            ptsTo ((rb0.sp - 0xb0#64) + 0x80#64) .full ((localeCatsBytes accCats).take (8 * k)) ∗
            ptsToUninit ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k)) (48 - 8 * k) ∗
            cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname ∗
            ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
            ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
            ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
            (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
            ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
            ptsTo (localeCacheHeadAddr pl) .full (leBytes64 curHead) ∗
            localeCachePtsTo curHead curNodes ∗
            ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes oldCats) ∗
            ptsTo (setlocaleBufAddr pl) .full bufBs ∗ Pmal curNodes)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
              sepExists fun newHead : BitVec 64 =>
              sepExists fun newNodes : List (BitVec 64 × List (BitVec 8)) =>
              sepExists fun newCats : Fin 6 → BitVec 64 =>
              sepExists fun newBufBs : List (BitVec 8) =>
                ⌜(∀ j : Fin 6, j.val < k → newCats j = accCats j) ∧
                  (∃ seqNodes : Fin (rem' + 2) → List (BitVec 64 × List (BitVec 8)),
                    seqNodes ⟨0, by omega⟩ = curNodes ∧
                    seqNodes ⟨rem' + 1, by omega⟩ = newNodes ∧
                    ∀ i : Fin (rem' + 1),
                      GetLocaleOutcome pl (BitVec.ofNat 32 (k + i.val))
                        (localeNormalizeName (localeSelectRaw (k + i.val)
                          (setlocaleAllPart name (k + i.val)).2 envp entries))
                        (seqNodes ⟨i.val, by omega⟩) (seqNodes ⟨i.val + 1, by omega⟩)
                        (newCats ⟨k + i.val, by omega⟩)) ∧
                  LocaleCatsValid pl newNodes newCats ∧
                  newBufBs.length = 144 ∧
                  rb'.x0 = setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) newCats⌝ ∗
                cstrPaddedPtsTo namePtr dqName name namePad ∗
                ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
                ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
                localeCachePtsTo newHead newNodes ∗
                ptsTo (pl.symAddr "__libc" + 0x38#64) .full (localeCatsBytes newCats) ∗
                ptsTo (setlocaleBufAddr pl) .full newBufBs ∗ Pmal newNodes := by
      intro rbD8 l hle hl23 b hb nextPtr nextS Rnext hAdv hNextBack hNextPtr hNS hNP
        hspD8 hx19D8 hx20D8 hx21D8 hx22D8 hx23D8 hx24D8 hx25D8 hcsD8
      have hrbD8 : rbD8 =
          { rbD8 with
            sp := rb0.sp - 0xb0#64, x19 := curPtr,
            x20 := curPtr + BitVec.ofNat 64 l, x21 := Obj.pageOf (pl.symAddr "__locale_lock"),
            x22 := BitVec.ofNat 64 k, x23 := (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * k),
            x24 := (rb0.sp - 0xb0#64) + 0x68#64, x25 := BitVec.ofNat 64 l } := by
        cases rbD8; simp only [MachineRegs.mk.injEq, true_and, and_true]
        exact ⟨hx19D8, hx20D8, hx21D8, hx22D8, hx23D8, hx24D8, hx25D8, hspD8⟩
      rw [hrbD8]
      unfold localeSetCodeCtx
      let oldPart := part ++ [0#8] ++ partTail
      have hOldLen : oldPart.length = 24 := by simp [oldPart]; omega
      sep_apply (cstrPadded_split_prefix curPtr dqName curS namePad l hle)
      sym_open_inv as ⟨Rsrc, hSrcBack⟩
      sep_apply (ptsTo_split_at ((rb0.sp - 0xb0#64) + 0x68#64) .full oldPart l (by omega) (by omega))
      sym_steps 3
      sym_call (hMemcpy dqName (oldPart.take l) (curS.take l))
      have hcsM : CalleeSavedPreserved _ rb_ret := hcs
      sep_apply hSrcBack
      -- Split 1 byte from `oldPart.drop l` for `strb wzr, [x24, x25]`
      let partAfterL := oldPart.drop l
      have hPartAfterPos : 1 ≤ partAfterL.length := by simp [partAfterL, hOldLen]; omega
      sep_apply (ptsTo_split_at ((rb0.sp - 0xb0#64) + 0x68#64 + BitVec.ofNat 64 l) .full partAfterL 1
        hPartAfterPos (by simp [partAfterL, hOldLen]; omega))
      have hStrbAddr : (rb0.sp - 0xb0#64) + 0x68#64 + BitVec.ofNat 64 l =
          rb0.sp - 176#64 + BitVec.ofNat 64 (104 + l) := by bv_omega
      rw [hStrbAddr]
      sym_steps 1
      rw [← hStrbAddr]
      -- Merge `curS.take l ++ [0#8] ++ partAfterL.drop 1`
      let newPartTail := partAfterL.drop 1
      have hTakeLen : (curS.take l).length = l := by simp; omega
      have hM1 : (ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (curS.take l) ∗
          ptsTo ((rb0.sp - 0xb0#64) + 0x68#64 + BitVec.ofNat 64 l) .full [0#8]) ⊢
          ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (curS.take l ++ [0#8]) := by
        have h := ptsTo_merge_at ((rb0.sp - 0xb0#64) + 0x68#64) .full (curS.take l) [0#8]
          (by simp [hTakeLen]; omega)
        rw [hTakeLen] at h; exact h
      have hM2 : (ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (curS.take l ++ [0#8]) ∗
          ptsTo ((rb0.sp - 0xb0#64) + 0x68#64 + BitVec.ofNat 64 l + BitVec.ofNat 64 1) .full newPartTail) ⊢
          ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (curS.take l ++ [0#8] ++ newPartTail) := by
        have h := ptsTo_merge_at ((rb0.sp - 0xb0#64) + 0x68#64) .full (curS.take l ++ [0#8]) newPartTail
          (by simp [newPartTail, partAfterL, hOldLen, hTakeLen]; omega)
        have ha : (rb0.sp - 0xb0#64) + 0x68#64 + BitVec.ofNat 64 (curS.take l ++ [0#8]).length =
            (rb0.sp - 0xb0#64) + 0x68#64 + BitVec.ofNat 64 l + BitVec.ofNat 64 1 := by
          simp [hTakeLen]; bv_omega
        rw [ha] at h; exact h
      sep_apply hM1
      sep_apply hM2
      -- Read byte `b` at `[curPtr + l]` (`+00ec..+00f4`)
      sep_apply (cstrPadded_read_byte_at curPtr dqName curS namePad l hle)
      sym_open_inv as ⟨Rbyte, hByteBack⟩
      rw [hb] at hByteBack ⊢
      sym_steps 3
      sep_apply hByteBack
      sep_apply hAdv
      sym_bind_regs rbF8
      have hx19Next : rbF8.x19 = nextPtr := by
        dsimp only [rbF8]
        rw [hNextPtr]
        by_cases hb0 : b = 0#8
        · subst hb0; simp
        · have hne32 : BitVec.zeroExtend 32 b ≠ 0#32 := by
            intro h; apply hb0; bv_omega
          have hcond : (BitVec.zeroExtend 32 b != BitVec.truncate 32 0#64) = true := bne_iff_ne.mpr hne32
          simp only [hb0, ↓reduceIte, hcond]
          bv_omega
      have hNP0 : 0#8 ∉ curS.take l := fun hm => hCur0 (List.mem_of_mem_take hm)
      have hNPSum : (curS.take l).length + 1 + newPartTail.length = 24 := by
        simp [newPartTail, partAfterL, hOldLen, hTakeLen]; omega
      exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
        (hAtF8 rbF8 nextPtr nextS Rnext (curS.take l) newPartTail hNextBack hNS hNP ⟨hNP0, hNPSum⟩
          rfl hx19Next rfl rfl (by dsimp only [rbF8]; bv_omega) rfl
          { x27_eq := hcsD8.x27_eq, x28_eq := hcsD8.x28_eq,
            d8_eq := hcsM.d8_eq.trans hcsD8.d8_eq, d9_eq := hcsM.d9_eq.trans hcsD8.d9_eq,
            d10_eq := hcsM.d10_eq.trans hcsD8.d10_eq, d11_eq := hcsM.d11_eq.trans hcsD8.d11_eq,
            d12_eq := hcsM.d12_eq.trans hcsD8.d12_eq, d13_eq := hcsM.d13_eq.trans hcsD8.d13_eq,
            d14_eq := hcsM.d14_eq.trans hcsD8.d14_eq, d15_eq := hcsM.d15_eq.trans hcsD8.d15_eq })
    -- Call `__strchrnul(curPtr, ';')`
    unfold localeSetCodeCtx
    sym_steps 2
    sym_call (hStrchrnul curPtr dqName curS namePad)
    sym_open_inv as ⟨hChrRet⟩
    have hcsS : CalleeSavedPreserved _ rb_ret := hcs
    cases hFind : bytesFindIdx curS 0x3b#8 with
    | none =>
      have hRes : rb_ret.x0 = curPtr + BitVec.ofNat 64 curS.length := by
        rw [hChrRet]; simp [hFind]
      have hSub : curPtr + BitVec.ofNat 64 curS.length - curPtr = BitVec.ofNat 64 curS.length := by bv_omega
      rw [hRes]
      sym_steps 3
      rw [hSub]
      sym_branch hGt23
      · have hGtNat : ¬ curS.length ≤ 23 := by
          intro hle
          have h1 := of_decide_eq_true hGt23
          have h2 : (BitVec.ofNat 64 curS.length).toInt = curS.length := by
            rw [BitVec.toInt_eq_toNat_of_lt] <;> (simp [BitVec.toNat_ofNat]; omega)
          have h23 : (23#64 : BitVec 64).toInt = 23 := by decide
          have : ¬ BitVec.slt 23#64 (BitVec.ofNat 64 curS.length) := by
            simp [BitVec.slt, h2, h23]; omega
          exact this (by simpa [BitVec.slt] using h1)
        have hPartStep : setlocaleAllPart name k = (curS, part) := by
          rw [← hStepEq]; simp [setlocalePartStep, hFind, hGtNat]
        sym_bind_regs rbF8
        exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
          (hAtF8 rbF8 curPtr curS Rname part partTail hNameBack
            (by rw [hPartStep]) (by rw [hPartStep]) ⟨hPart0, hPartSum⟩
            rfl rfl rfl rfl (by dsimp only [rbF8]; bv_omega) rfl
            { x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              d8_eq := hcsS.d8_eq.trans hcsL.d8_eq, d9_eq := hcsS.d9_eq.trans hcsL.d9_eq,
              d10_eq := hcsS.d10_eq.trans hcsL.d10_eq, d11_eq := hcsS.d11_eq.trans hcsL.d11_eq,
              d12_eq := hcsS.d12_eq.trans hcsL.d12_eq, d13_eq := hcsS.d13_eq.trans hcsL.d13_eq,
              d14_eq := hcsS.d14_eq.trans hcsL.d14_eq, d15_eq := hcsS.d15_eq.trans hcsL.d15_eq })
      · have hLe23 : curS.length ≤ 23 := Classical.byContradiction fun hgt => by
          have h1 := of_decide_eq_false hGt23
          have h2 : (BitVec.ofNat 64 curS.length).toInt = curS.length := by
            rw [BitVec.toInt_eq_toNat_of_lt] <;> (simp [BitVec.toNat_ofNat]; omega)
          have h23 : (23#64 : BitVec 64).toInt = 23 := by decide
          have hslt : BitVec.slt 23#64 (BitVec.ofNat 64 curS.length) = true := by
            simp [BitVec.slt, h2, h23]; omega
          exact h1 (by simpa [BitVec.slt] using hslt)
        have hPartStep : setlocaleAllPart name k = (curS, curS) := by
          rw [← hStepEq]; simp [setlocalePartStep, hFind, hLe23]
        have hbNul : (curS ++ [0#8] ++ namePad).getD curS.length 0#8 = 0#8 := by
          rw [List.append_assoc]
          simp [List.getD_eq_getElem?_getD]
        sym_steps 1
        sym_bind_regs rbD8
        exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
          (hCopyD8 rbD8 curS.length (Nat.le_refl _) hLe23 0#8 hbNul curPtr curS Rname
            (Entails.refl _) hNameBack (by simp) (by rw [hPartStep])
            (by rw [hPartStep, List.take_length])
            rfl rfl rfl rfl rfl (by dsimp only [rbD8]; bv_omega) rfl rfl
            { x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              d8_eq := hcsS.d8_eq.trans hcsL.d8_eq, d9_eq := hcsS.d9_eq.trans hcsL.d9_eq,
              d10_eq := hcsS.d10_eq.trans hcsL.d10_eq, d11_eq := hcsS.d11_eq.trans hcsL.d11_eq,
              d12_eq := hcsS.d12_eq.trans hcsL.d12_eq, d13_eq := hcsS.d13_eq.trans hcsL.d13_eq,
              d14_eq := hcsS.d14_eq.trans hcsL.d14_eq, d15_eq := hcsS.d15_eq.trans hcsL.d15_eq })
    | some idxS =>
      have ⟨hIdxLt, hIdxSemi, hAdvSemi⟩ := cstrPadded_advance_semi (ptr := curPtr) (dq := dqName)
        (s := curS) (pad := namePad) hFind
      have hRes : rb_ret.x0 = curPtr + BitVec.ofNat 64 idxS := by
        rw [hChrRet]; simp [hFind]
      have hSub : curPtr + BitVec.ofNat 64 idxS - curPtr = BitVec.ofNat 64 idxS := by bv_omega
      rw [hRes]
      sym_steps 3
      rw [hSub]
      sym_branch hGt23
      · have hGtNat : ¬ idxS ≤ 23 := by
          intro hle
          have h1 := of_decide_eq_true hGt23
          have h2 : (BitVec.ofNat 64 idxS).toInt = idxS := by
            rw [BitVec.toInt_eq_toNat_of_lt] <;> (simp [BitVec.toNat_ofNat]; omega)
          have h23 : (23#64 : BitVec 64).toInt = 23 := by decide
          have : ¬ BitVec.slt 23#64 (BitVec.ofNat 64 idxS) := by
            simp [BitVec.slt, h2, h23]; omega
          exact this (by simpa [BitVec.slt] using h1)
        have hPartStep : setlocaleAllPart name k = (curS, part) := by
          rw [← hStepEq]; simp [setlocalePartStep, hFind, hGtNat]
        sym_bind_regs rbF8
        exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
          (hAtF8 rbF8 curPtr curS Rname part partTail hNameBack
            (by rw [hPartStep]) (by rw [hPartStep]) ⟨hPart0, hPartSum⟩
            rfl rfl rfl rfl (by dsimp only [rbF8]; bv_omega) rfl
            { x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              d8_eq := hcsS.d8_eq.trans hcsL.d8_eq, d9_eq := hcsS.d9_eq.trans hcsL.d9_eq,
              d10_eq := hcsS.d10_eq.trans hcsL.d10_eq, d11_eq := hcsS.d11_eq.trans hcsL.d11_eq,
              d12_eq := hcsS.d12_eq.trans hcsL.d12_eq, d13_eq := hcsS.d13_eq.trans hcsL.d13_eq,
              d14_eq := hcsS.d14_eq.trans hcsL.d14_eq, d15_eq := hcsS.d15_eq.trans hcsL.d15_eq })
      · have hLe23 : idxS ≤ 23 := Classical.byContradiction fun hgt => by
          have h1 := of_decide_eq_false hGt23
          have h2 : (BitVec.ofNat 64 idxS).toInt = idxS := by
            rw [BitVec.toInt_eq_toNat_of_lt] <;> (simp [BitVec.toNat_ofNat]; omega)
          have h23 : (23#64 : BitVec 64).toInt = 23 := by decide
          have hslt : BitVec.slt 23#64 (BitVec.ofNat 64 idxS) = true := by
            simp [BitVec.slt, h2, h23]; omega
          exact h1 (by simpa [BitVec.slt] using hslt)
        have hPartStep : setlocaleAllPart name k = (curS.drop (idxS + 1), curS.take idxS) := by
          rw [← hStepEq]; simp [setlocalePartStep, hFind, hLe23]
        sym_steps 1
        sym_bind_regs rbD8
        let Rsemi := ptsTo curPtr dqName (curS.take (idxS + 1))
        have hAdv : (cstrPaddedPtsTo curPtr dqName curS namePad ∗ Rname) ⊢
            cstrPaddedPtsTo (curPtr + BitVec.ofNat 64 (idxS + 1)) dqName (curS.drop (idxS + 1)) namePad ∗
              (Rsemi ∗ Rname) := by
          have hSplit1 : cstrPaddedPtsTo curPtr dqName curS namePad ⊢
              cstrPaddedPtsTo (curPtr + BitVec.ofNat 64 (idxS + 1)) dqName (curS.drop (idxS + 1)) namePad ∗
                Rsemi := by
            unfold cstrPaddedPtsTo
            refine pure_sepConj_elim_left fun ⟨hp0, h0, hpad, hbd⟩ => ?_
            have h0d : 0#8 ∉ curS.drop (idxS + 1) := fun hm => h0 (List.mem_of_mem_drop hm)
            have hnz : curPtr + BitVec.ofNat 64 (idxS + 1) ≠ 0#64 := by
              intro h
              have h1 : (curPtr + BitVec.ofNat 64 (idxS + 1)).toNat = 0 := by rw [h]; rfl
              rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
              have := curPtr.isLt; omega
            have hbdD : (curPtr + BitVec.ofNat 64 (idxS + 1)).toNat +
                (curS.drop (idxS + 1)).length + 1 + namePad.length ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, List.length_drop]; omega
            have hsp : curS ++ [0#8] ++ namePad =
                curS.take (idxS + 1) ++ (curS.drop (idxS + 1) ++ [0#8] ++ namePad) := by
              rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop]
            have htl : (curS.take (idxS + 1)).length = idxS + 1 := by simp; omega
            have hApp := ptsTo_append (addr := curPtr) (dq := dqName)
              (bs1 := curS.take (idxS + 1)) (bs2 := curS.drop (idxS + 1) ++ [0#8] ++ namePad)
              (by simp; omega)
            rw [← hsp, htl] at hApp
            refine Entails.trans (Entails.of_eq hApp) ?_
            refine Entails.trans (by dsimp only [Rsemi]; sep_perm : _ ⊢
                (emp ∗ ptsTo (curPtr + BitVec.ofNat 64 (idxS + 1)) dqName
                  (curS.drop (idxS + 1) ++ [0#8] ++ namePad)) ∗ Rsemi) ?_
            exact sepConj_mono (sepConj_mono (pure_intro ⟨hnz, h0d, hpad, hbdD⟩) (Entails.refl _)) (Entails.refl _)
          exact Entails.trans (sepConj_mono hSplit1 (Entails.refl _)) (by sep_perm)
        have hBackSemi : (cstrPaddedPtsTo (curPtr + BitVec.ofNat 64 (idxS + 1)) dqName
            (curS.drop (idxS + 1)) namePad ∗ (Rsemi ∗ Rname)) ⊢
            cstrPaddedPtsTo namePtr dqName name namePad := by
          refine Entails.trans (by sep_perm : _ ⊢
              (cstrPaddedPtsTo (curPtr + BitVec.ofNat 64 (idxS + 1)) dqName
                (curS.drop (idxS + 1)) namePad ∗ Rsemi) ∗ Rname) ?_
          refine Entails.trans (sepConj_mono ?_ (Entails.refl _)) hNameBack
          unfold cstrPaddedPtsTo
          rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨_, _, hpad, hbdD⟩ => ?_
          have hsp : curS ++ [0#8] ++ namePad =
              curS.take (idxS + 1) ++ (curS.drop (idxS + 1) ++ [0#8] ++ namePad) := by
            rw [← List.append_assoc, ← List.append_assoc, List.take_append_drop]
          have htl : (curS.take (idxS + 1)).length = idxS + 1 := by simp; omega
          have hApp := ptsTo_append (addr := curPtr) (dq := dqName)
            (bs1 := curS.take (idxS + 1)) (bs2 := curS.drop (idxS + 1) ++ [0#8] ++ namePad)
            (by simp; omega)
          rw [← hsp, htl] at hApp
          refine Entails.trans (by dsimp only [Rsemi]; sep_perm : _ ⊢
              ptsTo curPtr dqName (curS.take (idxS + 1)) ∗
              ptsTo (curPtr + BitVec.ofNat 64 (idxS + 1)) dqName
                (curS.drop (idxS + 1) ++ [0#8] ++ namePad)) ?_
          refine Entails.trans (Entails.of_eq hApp.symm) ?_
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (sepConj_mono (pure_intro ⟨hCurNZ, hCur0, hpad, hCurBd⟩) (Entails.refl _))
        exact Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
          (hCopyD8 rbD8 idxS (by omega) hLe23 0x3b#8 hIdxSemi
            (curPtr + BitVec.ofNat 64 (idxS + 1)) (curS.drop (idxS + 1)) (Rsemi ∗ Rname)
            hAdv hBackSemi (by simp)
            (by rw [hPartStep]) (by rw [hPartStep])
            rfl rfl rfl rfl rfl (by dsimp only [rbD8]; bv_omega) rfl rfl
            { x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              d8_eq := hcsS.d8_eq.trans hcsL.d8_eq, d9_eq := hcsS.d9_eq.trans hcsL.d9_eq,
              d10_eq := hcsS.d10_eq.trans hcsL.d10_eq, d11_eq := hcsS.d11_eq.trans hcsL.d11_eq,
              d12_eq := hcsS.d12_eq.trans hcsL.d12_eq, d13_eq := hcsS.d13_eq.trans hcsL.d13_eq,
              d14_eq := hcsS.d14_eq.trans hcsL.d14_eq, d15_eq := hcsS.d15_eq.trans hcsL.d15_eq })

/-! ## 5. Top-Level `setlocale` Atom Proof & Interface Constructor -/

private theorem setlocale_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (cat : BitVec 32) (namePtr : BitVec 64)
    (hGetLocale : namePtr ≠ 0#64 →
      ∀ cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail envp entries
        secByte head nodes malStk Pmal Qmal,
        (let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
         norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
           localeCacheFind norm nodes = none →
         AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
           (localeMalloc48Spec malStk Pmal Qmal)) →
        AbiCallOk onExit (pl.symAddr "__get_locale") (localeSetCodeCtx pl ∗ ctxDeps)
          (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
            envp entries secByte head nodes malStk Pmal Qmal))
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (hMalloc48 : ∀ (curNodes : List (BitVec 64 × List (BitVec 8))) (norm : List (BitVec 8)),
      namePtr ≠ 0#64 ∧
      ((cat.toNat = 6 ∧ ∃ k : Nat, k < 6 ∧
          norm = localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries)) ∨
       (cat.toNat < 6 ∧
          norm = localeNormalizeName (localeSelectRaw cat.toNat name envp entries))) ∧
      norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
      localeCacheFind norm curNodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk (Pmal curNodes)
          (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, norm) :: curNodes)))) :
    AbiCallOk onExit (pl.symAddr "setlocale") (localeSetCodeCtx pl ∗ ctxDeps)
      (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
        name namePad envp entries secByte head nodes cats bufBs malStk Pmal) := by
  have ⟨hSym, hVenLock, hVenGetLoc1, hVenUnlock1, _, _, _, _, _, _, _, _⟩ := hPl
  rw [hSym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [setlocaleSpec]
  sym_open_inv as ⟨hcat0, hname1, hNoLocpath, hcUtf8_0, hcUtf8_neg, hCatsValid, hBufLen, hBufBd⟩
  let cap := 0x170 + max 80 malStk
  have hcap' : 0x170 + max 80 malStk ≤ cap := Nat.le_refl _
  unfold localeSetCodeCtx
  sym_stack_alloc 0xb0
  have hstkComm : 0xb0 + (0x170 + max 80 malStk) = cap + 0xb0 := Nat.add_comm _ _
  rw [hstkComm]
  have hsp_bd : 0xb0 ≤ rb0.sp.toNat := hsp_bound
  have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_b0_mod16 hsp0 hsp_bd
  stack_frame split (rb0.sp - 0xb0#64) [16, 16, 0x90]
  sym_steps 5
  rw [hcat0]
  sym_branch hGt6
  · -- `cat.toNat > 6`: jump straight to `+0084`, return `0`
    have hGtNat : 6 < cat.toNat := by
      have h1 := of_decide_eq_true hGt6
      have h2 := BitVec.lt_def.mp h1
      show (6#32 : BitVec 32).toNat < cat.toNat; exact h2
    sym_bind_regs rbE
    have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes nodes cats cats 0#64 := by
      unfold SetlocaleOutcome; simp [hGtNat]
    refine Reaches.mono_pre (by sep_frame)
      (Reaches.mono_post (fun pc' => by
        refine pure_sepConj_elim_left fun hpc => ?_
        refine sepExists_elim fun rb' => ?_
        refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
        refine Entails.trans ?_ (sepExists_intro _ rb')
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
        refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ _)
          (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
        exact pack_setlocale_post pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
          name namePad envp entries secByte nodes nodes cats cats head bufBs Pmal
          rb0 rb' 0#64 hret' hOut hCatsValid hBufLen)
        (setlocale_epilogue_ok onExit pl rb0 rbE 0#64 hsp0 rfl hsp_bd rfl {} cap
          ((if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
           ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
           ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
           ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
           (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
           ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
           ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗
           localeCachePtsTo head nodes ∗
           muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
             (cats 0) (cats 1) (cats 2) (cats 3) (cats 4) (cats 5) ∗
           ptsTo (setlocaleBufAddr pl) .full bufBs ∗ Pmal nodes)))
  · -- `cat.toNat ≤ 6`: save `x21, x22`, lock `__locale_lock`
    have hLe6 : cat.toNat ≤ 6 := by
      have h1 : ¬ BitVec.truncate 32 6#64 < cat := of_decide_eq_false hGt6
      have h6 : (BitVec.truncate 32 6#64).toNat = 6 := by decide
      by_cases hle : cat.toNat ≤ 6
      · exact hle
      · exfalso; apply h1; rw [BitVec.lt_def, h6]; omega
    have hsp90 : (rb0.sp - 0xb0#64) + 32#64 = rb0.sp - 0x90#64 := by bv_omega
    rw [hsp90]
    stack_frame split (rb0.sp - 0x90#64) [16, 0x80]
    sym_steps 6
    rw [hcat0, mov32_zext32, hname1]
    have hLockPage : Add.add (Obj.pageOf (pl.symAddr "__locale_lock"))
        (Obj.lo12Of (pl.symAddr "__locale_lock")) = pl.symAddr "__locale_lock" :=
      Pure.pageOf_add_lo12Of _
    rw [hLockPage]
    sym_call (hLock dqLibc3)
    have hcsLock : CalleeSavedPreserved _ rb_ret := hcs
    sym_steps 1
    sym_branch hEq6
    · -- `cat = 6` (`LC_ALL`) at `+0094`
      have hCat6 : cat = 6#32 := beq_iff_eq.mp hEq6
      have hCatEq6 : cat.toNat = 6 := by rw [hCat6]; rfl
      have hsp80 : rb0.sp - 0x90#64 + 16#64 = rb0.sp - 0x80#64 := by bv_omega
      rw [hsp80]
      stack_frame split (rb0.sp - 0x80#64) [16, 16, 0x60]
      have hsp60 : rb0.sp - 0x80#64 + 32#64 = rb0.sp - 0x60#64 := by bv_omega
      rw [hsp60]
      sym_steps 2
      sym_branch hNameZ
      · -- `cat = 6, name = NULL`: `+00cc..+00d4 -> +017c` (`setlocale_format_all_ok`)
        have hName0 : namePtr = 0#64 := of_decide_eq_true hNameZ
        stack_frame split (rb0.sp - 0x60#64) [16, 0x50]
        sym_steps 3
        sym_bind_regs rbF
        rw [muslLocaleStructPtsTo_eq_catsBytes]
        have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes nodes cats cats
            (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats) := by
          unfold SetlocaleOutcome; simp [hCatEq6, hName0]
        refine Reaches.mono_pre (by unfold localeSetCodeCtx; sep_frame)
          (Reaches.mono_post (fun pc' => by
            refine pure_sepConj_elim_left fun hpc => ?_
            refine sepExists_elim fun rb' => ?_
            refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
            refine Entails.trans ?_ (sepExists_intro _ rb')
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
            refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ _)
              (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
            refine sepExists_elim fun newBufBs => ?_
            refine pure_sepConj_elim_left fun hnbLen => ?_
            rw [← muslLocaleStructPtsTo_eq_catsBytes]
            exact Entails.trans (by sep_perm)
              (pack_setlocale_post pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
                name namePad envp entries secByte nodes nodes cats cats head newBufBs Pmal
                rb0 rb' (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) cats)
                hret' hOut hCatsValid hnbLen))
            (setlocale_format_all_ok onExit pl hPl hUnlock hStrlen hMemcpy hcUtf8_0
              dqLock head nodes cats hCatsValid bufBs hBufLen hBufBd
              rb0 rbF hsp0 rfl hsp_bd rfl rfl
              { d8_eq := hcsLock.d8_eq, d9_eq := hcsLock.d9_eq, d10_eq := hcsLock.d10_eq,
                d11_eq := hcsLock.d11_eq, d12_eq := hcsLock.d12_eq, d13_eq := hcsLock.d13_eq,
                d14_eq := hcsLock.d14_eq, d15_eq := hcsLock.d15_eq }
              cap
              ((if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
                ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
                ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
                (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
                ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
                ptsTo (localeCacheHeadAddr pl) .full (leBytes64 head) ∗ Pmal nodes)))
      · -- `cat = 6, name ≠ NULL`: `+00a0..+00c8 -> +011c` (`setlocale_all_loop_ok 6 0`)
        have hNameNZ : namePtr ≠ 0#64 := of_decide_eq_false hNameZ
        have hOpenName : (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ⊢
            cstrPaddedPtsTo namePtr dqName name namePad := by simp [hNameNZ]; exact Entails.refl _
        sep_apply hOpenName
        stack_frame split (rb0.sp - 0x60#64) [24, 16, 8, 48]
        sym_steps 11
        -- Merge `[sp+0x68..+0x77]` (16B) and `[sp+0x78..+0x7f]` (8B) into 24-byte `"C.UTF-8\0..."`
        have hPartMerge : (ptsTo (rb0.sp - 0x48#64) .full (leBytes64 0x00382d4654552e43#64 ++ leBytes64 0#64) ∗
            ptsTo (rb0.sp - 0x38#64) .full (leBytes64 0#64)) ⊢
            ptsTo ((rb0.sp - 0xb0#64) + 0x68#64) .full (strBytesCDotUtf8 ++ [0#8] ++ List.replicate 16 0#8) := by
          have ha : (rb0.sp - 0xb0#64) + 0x68#64 = rb0.sp - 0x48#64 := by bv_omega
          rw [ha, ← part_init_bytes]
          have h := ptsTo_merge_at (rb0.sp - 0x48#64) .full
            (leBytes64 0x00382d4654552e43#64 ++ leBytes64 0#64) (leBytes64 0#64)
            (by simp [AtomSep.Pure.leBytes64_length])
          have h16 : (leBytes64 0x00382d4654552e43#64 ++ leBytes64 0#64).length = 16 := by
            simp [AtomSep.Pure.leBytes64_length]
          have ha2 : rb0.sp - 0x48#64 + BitVec.ofNat 64 16 = rb0.sp - 0x38#64 := by bv_omega
          rw [h16, ha2] at h; exact h
        sep_apply hPartMerge
        have hUnEmpty : emp ⊢ ptsTo ((rb0.sp - 0xb0#64) + 0x80#64) .full ((localeCatsBytes cats).take 0) :=
          Entails.of_eq (ptsTo_nil _ _).symm
        have hUn48Addr : ptsToUninit (rb0.sp - 0x30#64) 48 ⊢
            ptsToUninit ((rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * 0)) (48 - 8 * 0) := by
          have ha : (rb0.sp - 0xb0#64) + 0x80#64 + BitVec.ofNat 64 (8 * 0) = rb0.sp - 0x30#64 := by bv_omega
          rw [ha]; exact Entails.refl _
        sep_apply hUn48Addr
        rw [muslLocaleStructPtsTo_eq_catsBytes]
        sym_bind_regs rbL
        have hLoop := setlocale_all_loop_ok onExit pl hPl hUnlock hStrlen hMemcpy hStrchrnul (hGetLocale hNameNZ)
          dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec namePtr name namePad envp entries
          (hNoLocpath hNameNZ) hcUtf8_0 hcUtf8_neg secByte cats bufBs hBufLen hBufBd malStk Pmal
          (fun cn nm ⟨hk, hrest⟩ => hMalloc48 cn nm ⟨hNameNZ, Or.inl ⟨hCatEq6, hk⟩, hrest⟩)
          rb0 hsp0 hsp_bd cap hcap'
          6 0 rfl rbL namePtr name emp strBytesCDotUtf8 (List.replicate 16 0#8) head nodes cats
          (by sep_perm) (by decide) (fun _ h => by omega) (fun _ => ⟨rfl, rfl⟩) (fun h => by omega)
          rfl rfl rfl rfl (by dsimp only [rbL]; bv_omega) rfl
          { d8_eq := hcsLock.d8_eq, d9_eq := hcsLock.d9_eq, d10_eq := hcsLock.d10_eq,
            d11_eq := hcsLock.d11_eq, d12_eq := hcsLock.d12_eq, d13_eq := hcsLock.d13_eq,
            d14_eq := hcsLock.d14_eq, d15_eq := hcsLock.d15_eq }
        refine Reaches.mono_pre (by
          refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
            (Entails.trans (sepConj_mono hUnEmpty (Entails.refl _)) (by unfold localeSetCodeCtx; sep_frame)))
          (Reaches.mono_post (fun pc' => by
            refine pure_sepConj_elim_left fun hpc => ?_
            refine sepExists_elim fun rb' => ?_
            refine pure_sepConj_elim_left fun hcs' => ?_
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
            refine Entails.trans ?_ (sepExists_intro _ rb')
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
            refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ _)
              (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
            refine sepExists_elim fun nh => sepExists_elim fun nn =>
              sepExists_elim fun nc => sepExists_elim fun nb => ?_
            refine pure_sepConj_elim_left fun ⟨_, ⟨seqN, hS0, hS6, hSteps⟩, hVal', hBL', hRet'⟩ => ?_
            have hAllOut := setlocaleAllOutcome_of_fin6 seqN hS0 hS6 hSteps
            have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes nn cats nc
                (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) nc) := by
              unfold SetlocaleOutcome; simp [hCatEq6, hNameNZ, hAllOut]
            rw [← muslLocaleStructPtsTo_eq_catsBytes]
            have hCloseName : cstrPaddedPtsTo namePtr dqName name namePad ⊢
                (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) := by
              simp [hNameNZ]; exact Entails.refl _
            refine Entails.trans (by sep_perm : _ ⊢ cstrPaddedPtsTo namePtr dqName name namePad ∗ _)
              (Entails.trans (sepConj_mono hCloseName (Entails.refl _)) ?_)
            exact Entails.trans (by sep_perm)
              (pack_setlocale_post pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
                name namePad envp entries secByte nodes nn cats nc nh nb Pmal
                rb0 rb' (setlocaleAllRetPtr (setlocaleCStrAddr pl) (setlocaleBufAddr pl) nc)
                hRet' hOut hVal' hBL')) hLoop)
    · -- `cat.toNat < 6` at `+003c`
      have hNe6 : cat ≠ 6#32 := beq_eq_false_iff_ne.mp hEq6
      have hCatLt6 : cat.toNat < 6 := by
        have hne : cat.toNat ≠ 6 := fun h => hNe6 (BitVec.eq_of_toNat_eq (by simpa using h))
        omega
      have hsp80 : rb0.sp - 0x90#64 + 16#64 = rb0.sp - 0x80#64 := by bv_omega
      rw [hsp80]
      let idx : Fin 6 := ⟨cat.toNat, hCatLt6⟩
      -- Shared tail at `+0064..+0084`: select `"C"` or `lm + 16`, unlock, restore `x21, x22`, jump `+0084`
      have hAt64 : ∀ (rb64 : MachineRegs) (lm : BitVec 64)
          (newHead : BitVec 64) (newNodes : List (BitVec 64 × List (BitVec 8)))
          (newCats : Fin 6 → BitVec 64),
          SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats
            (localeCatNamePtr (setlocaleCStrAddr pl) lm) →
          LocaleCatsValid pl newNodes newCats →
          rb64.sp = rb0.sp - 0xb0#64 →
          rb64.x0 = lm →
          rb64.x21 = Obj.pageOf (pl.symAddr "__locale_lock") →
          CalleeSavedPreserved rb0 { rb64 with
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x29 := rb0.x29, sp := rb0.sp } →
          Reaches onExit (pl.atomAddr setlocaleAtom.id + 0x64#64)
            (CodeAtomLoaded setlocaleAtom pl ∗ localeSetRodataCtx pl ∗ ctxDeps ∗ regsOwn rb64 ∗
              StackBelow (rb0.sp - 0xb0#64) cap ∗
              ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
              ptsToUninit (rb0.sp - 0x80#64) 0x80 ∗
              (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
              ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
              ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
              ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
              (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
              ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
              ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
              localeCachePtsTo newHead newNodes ∗
              muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
                (newCats 0) (newCats 1) (newCats 2) (newCats 3) (newCats 4) (newCats 5) ∗
              ptsTo (setlocaleBufAddr pl) .full bufBs ∗ Pmal newNodes)
            fun pc' =>
              ⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗
                (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
                  name namePad envp entries secByte head nodes cats bufBs malStk Pmal).post rb0 rb' := by
        intro rb64 lm newHead newNodes newCats hOut hVal' hsp64 hx0_64 hx21_64 hcs64
        have hrb64 : rb64 =
            { rb64 with
              sp := rb0.sp - 0xb0#64, x0 := lm,
              x21 := Obj.pageOf (pl.symAddr "__locale_lock") } := by
          cases rb64; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0_64, hx21_64, hsp64⟩
        rw [hrb64]
        sym_steps 5
        have hLockP : Add.add (Obj.pageOf (pl.symAddr "__locale_lock"))
            (Obj.lo12Of (pl.symAddr "__locale_lock")) = pl.symAddr "__locale_lock" :=
          Pure.pageOf_add_lo12Of _
        rw [hLockP]
        sym_call (hUnlock dqLock)
        have hcsU : CalleeSavedPreserved _ rb_ret := hcs
        sym_steps 1
        simp only [readSlice_leBytes64_pair, word64OfBytesLE_append_leBytes64_zero,
          word64OfBytesLE_append_leBytes64_eight, AtomSep.Pure.word64OfBytesLE_leBytes64]
        sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x90#64)
          (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len _ _))
        stack_frame join (rb0.sp - 0x90#64)
        sym_bind_regs rbE
        have hRetEq : rbE.x19 = localeCatNamePtr (setlocaleCStrAddr pl) lm := by
          dsimp only [rbE, localeCatNamePtr, setlocaleCStrAddr]
          by_cases h0 : lm = 0#64 <;> simp [h0]
        refine Reaches.mono_pre (by sep_frame)
          (Reaches.mono_post (fun pc' => by
            refine pure_sepConj_elim_left fun hpc => ?_
            refine sepExists_elim fun rb' => ?_
            refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
            refine Entails.trans ?_ (sepExists_intro _ rb')
            refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
            refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp (cap + 0xb0) ∗ _)
              (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) ?_))
            exact pack_setlocale_post pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
              name namePad envp entries secByte nodes newNodes cats newCats newHead bufBs Pmal
              rb0 rb' (localeCatNamePtr (setlocaleCStrAddr pl) lm) hret' hOut hVal' hBufLen)
            (setlocale_epilogue_ok onExit pl rb0 rbE (localeCatNamePtr (setlocaleCStrAddr pl) lm)
              hsp0 rfl hsp_bd hRetEq
              { x21_eq := rfl, x22_eq := rfl,
                x23_eq := hcs64.x23_eq, x24_eq := hcs64.x24_eq, x25_eq := hcs64.x25_eq,
                x26_eq := hcs64.x26_eq, x27_eq := hcs64.x27_eq, x28_eq := hcs64.x28_eq,
                d8_eq := hcsU.d8_eq.trans hcs64.d8_eq, d9_eq := hcsU.d9_eq.trans hcs64.d9_eq,
                d10_eq := hcsU.d10_eq.trans hcs64.d10_eq, d11_eq := hcsU.d11_eq.trans hcs64.d11_eq,
                d12_eq := hcsU.d12_eq.trans hcs64.d12_eq, d13_eq := hcsU.d13_eq.trans hcs64.d13_eq,
                d14_eq := hcsU.d14_eq.trans hcs64.d14_eq, d15_eq := hcsU.d15_eq.trans hcs64.d15_eq }
              cap
              ((if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ∗
               ptsTo (pl.symAddr "__libc" + 3#64) dqLibc3 [0#8] ∗
               ptsToU32 (pl.symAddr "__locale_lock") dqLock 0#32 ∗
               ptsTo (pl.symAddr "__environ") dqEnvPtr (leBytes64 envp) ∗
               (if envp = 0#64 then emp else envArrayPtsTo envp dqArr dqStr entries) ∗
               ptsTo (pl.symAddr "__libc" + 2#64) dqSec [secByte] ∗
               ptsTo (localeCacheHeadAddr pl) .full (leBytes64 newHead) ∗
               localeCachePtsTo newHead newNodes ∗
               muslLocaleStructPtsTo (pl.symAddr "__libc" + 0x38#64) .full
                 (newCats 0) (newCats 1) (newCats 2) (newCats 3) (newCats 4) (newCats 5) ∗
               ptsTo (setlocaleBufAddr pl) .full bufBs ∗ Pmal newNodes)))
      sym_branch hNameZ
      · -- `cat < 6, name = NULL`: `+0238..+0248 -> +0064`
        have hName0 : namePtr = 0#64 := of_decide_eq_true hNameZ
        rw [muslLocaleStructPtsTo_eq_catsBytes]
        sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats idx)
        sym_open_inv as ⟨Rcat, hCatRead, _⟩
        sym_steps 2
        rw [sxtw_lsl3_eq cat hCatLt6]
        have hSlotAddr : pl.symAddr "__libc" + 0x38#64 + BitVec.ofNat 64 (8 * idx.val) =
            pl.symAddr "__libc" + BitVec.ofNat 64 (8 * cat.toNat + 56) := by
          simp only [idx]; bv_omega
        rw [hSlotAddr] at hCatRead ⊢
        sym_steps 2
        sep_apply hCatRead
        rw [← muslLocaleStructPtsTo_eq_catsBytes]
        sym_bind_regs rb64
        have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes nodes cats cats
            (localeCatNamePtr (setlocaleCStrAddr pl) (cats idx)) := by
          unfold SetlocaleOutcome
          have hNotGt : ¬ (6 < cat.toNat) := by omega
          have hNotEq : cat.toNat ≠ 6 := by omega
          simp [hNotGt, hNotEq, hName0, idx]
        exact Reaches.mono_pre (by sep_perm)
          (hAt64 rb64 (cats idx) head nodes cats hOut hCatsValid rfl rfl rfl
            { d8_eq := hcsLock.d8_eq, d9_eq := hcsLock.d9_eq, d10_eq := hcsLock.d10_eq,
              d11_eq := hcsLock.d11_eq, d12_eq := hcsLock.d12_eq, d13_eq := hcsLock.d13_eq,
              d14_eq := hcsLock.d14_eq, d15_eq := hcsLock.d15_eq })
      · -- `cat < 6, name ≠ NULL`: `+0040..+0060 -> +0064`
        have hNameNZ : namePtr ≠ 0#64 := of_decide_eq_false hNameZ
        have hOpenName : (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) ⊢
            cstrPaddedPtsTo namePtr dqName name namePad := by simp [hNameNZ]; exact Entails.refl _
        sep_apply hOpenName
        refine Reaches.mono_pre (by sep_perm : _ ⊢ cstrPaddedPtsTo namePtr dqName name namePad ∗ _) ?_
        refine Reaches_cstrPadded_props fun hnp0 _ hpad7 _ _ => ?_
        sep_apply (cstrPadded_to_cstr namePtr dqName name namePad)
        sym_steps 2
        let normC := localeNormalizeName (localeSelectRaw cat.toNat name envp entries)
        have hGetCtx : AbiCallOk onExit (pl.symAddr "__get_locale")
            (CodeAtomLoaded setlocaleAtom pl ∗ localeSetRodataCtx pl ∗ ctxDeps)
            (getLocaleSpec pl cat namePtr dqName dqEnvPtr dqArr dqStr dqSec name namePad
              envp entries secByte head nodes malStk (Pmal nodes)
              (fun mRes => Pmal (if mRes = 0#64 then nodes else (mRes, normC) :: nodes))) :=
          AbiCallOk.mono_ctx (by unfold localeSetCodeCtx; sep_perm)
            (hGetLocale hNameNZ cat namePtr dqName dqEnvPtr dqArr dqStr dqSec name namePad
              envp entries secByte head nodes malStk (Pmal nodes)
              (fun mRes => Pmal (if mRes = 0#64 then nodes else (mRes, normC) :: nodes))
              (fun h => hMalloc48 nodes normC ⟨hNameNZ, Or.inr ⟨hCatLt6, rfl⟩, h⟩))
        have hNoLocpath' : envLookup strBytesMuslLocpath entries = 0#64 := hNoLocpath hNameNZ
        sym_call hGetCtx
        sym_open_inv as ⟨newHead, newNodes, hGetOut⟩
        have hcsG : CalleeSavedPreserved _ rb_ret := hcs
        have hMalDrop := merge_mal_post_nodes Pmal pl cat normC nodes newNodes rb_ret.x0 hGetOut
        sep_apply hMalDrop
        sep_apply (cstr_to_cstrPadded namePtr dqName name namePad hnp0 hpad7)
        have hCloseName : cstrPaddedPtsTo namePtr dqName name namePad ⊢
            (if namePtr = 0#64 then emp else cstrPaddedPtsTo namePtr dqName name namePad) := by
          simp [hNameNZ]; exact Entails.refl _
        sep_apply hCloseName
        have hNeNeg1 : rb_ret.x0 ≠ 0xffffffffffffffff#64 := getLocaleOutcome_ne_neg1 hGetOut
        sym_steps 1
        sym_branch hEqNeg1
        · exfalso
          have hAdd0 : rb_ret.x0 + 1#64 = 0#64 := of_decide_eq_true hEqNeg1
          exact hNeNeg1 (by bv_omega)
        · rw [muslLocaleStructPtsTo_eq_catsBytes]
          sep_apply (localeCats_focus_slot (pl.symAddr "__libc" + 0x38#64) .full cats idx)
          sym_open_inv as ⟨Rcat, _, hCatWrite⟩
          sym_steps 2
          rw [sxtw_lsl3_eq cat hCatLt6]
          have hSlotAddr : pl.symAddr "__libc" + 0x38#64 + BitVec.ofNat 64 (8 * idx.val) =
              pl.symAddr "__libc" + BitVec.ofNat 64 (8 * cat.toNat + 56) := by
            simp only [idx]; bv_omega
          rw [hSlotAddr] at hCatWrite ⊢
          sym_steps 1
          sep_apply (hCatWrite rb_ret.x0)
          rw [← muslLocaleStructPtsTo_eq_catsBytes]
          sym_bind_regs rb64
          let newCats := updateCat cats idx rb_ret.x0
          have hOut : SetlocaleOutcome pl cat namePtr name envp entries nodes newNodes cats newCats
              (localeCatNamePtr (setlocaleCStrAddr pl) rb_ret.x0) := by
            unfold SetlocaleOutcome
            have hNotGt : ¬ (6 < cat.toNat) := by omega
            have hNotEq : cat.toNat ≠ 6 := by omega
            simp [hNotGt, hNotEq, hNameNZ]
            exact ⟨rb_ret.x0, hGetOut, rfl, rfl⟩
          have hVal' : LocaleCatsValid pl newNodes newCats :=
            localeCatsValid_update (localeCatsValid_mono (getLocaleOutcome_mono hGetOut) hCatsValid)
              idx (getLocaleOutcome_valid hGetOut)
          exact Reaches.mono_pre (by sep_frame)
            (hAt64 rb64 rb_ret.x0 newHead newNodes newCats hOut hVal' rfl rfl rfl
              { d8_eq := hcsG.d8_eq.trans hcsLock.d8_eq, d9_eq := hcsG.d9_eq.trans hcsLock.d9_eq,
                d10_eq := hcsG.d10_eq.trans hcsLock.d10_eq, d11_eq := hcsG.d11_eq.trans hcsLock.d11_eq,
                d12_eq := hcsG.d12_eq.trans hcsLock.d12_eq, d13_eq := hcsG.d13_eq.trans hcsLock.d13_eq,
                d14_eq := hcsG.d14_eq.trans hcsLock.d14_eq, d15_eq := hcsG.d15_eq.trans hcsLock.d15_eq })

/-! ## 6. Public Interface Constructor -/

public abbrev LocaleSetGetLocaleHyp (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctxDeps : SepProp) : Prop :=
  ∀ (cat : BitVec 32) (valPtr : BitVec 64)
    (dqVal dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (val valTail : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (malStk : Nat) (Pmal : SepProp) (Qmal : BitVec 64 → SepProp),
    (let norm := localeNormalizeName (localeSelectRaw cat.toNat val envp entries)
     norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
       localeCacheFind norm nodes = none →
     AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
       (localeMalloc48Spec malStk Pmal Qmal)) →
    AbiCallOk onExit (pl.symAddr "__get_locale") (localeSetCodeCtx pl ∗ ctxDeps)
      (getLocaleSpec pl cat valPtr dqVal dqEnvPtr dqArr dqStr dqSec val valTail
        envp entries secByte head nodes malStk Pmal Qmal)

public def mkLocaleSetIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hGetLocale : LocaleSetGetLocaleHyp onExit pl ctxDeps) :
    LocaleSetIface onExit pl where
  ctx := localeSetCodeCtx pl ∗ ctxDeps
  ctx_persistent := inferInstance
  setlocale := fun cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
      name namePad envp entries secByte head nodes cats bufBs malStk Pmal hMalloc48 =>
    setlocale_atom_ok onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul cat namePtr
      (fun _ => hGetLocale) dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name namePad
      envp entries secByte head nodes cats bufBs malStk Pmal hMalloc48

/-- Standalone `setlocale(cat, NULL)` query proof: never invokes `__get_locale` or `__libc_malloc`,
    so `localeGetCodeCtx` is not needed in the context. -/
@[fn_spec "setlocale"]
public theorem setlocale_query_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (cat : BitVec 32)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp) :
    AbiCallOk onExit (pl.symAddr "setlocale") (localeSetCodeCtx pl ∗ ctxDeps)
      (setlocaleSpec pl cat 0#64 dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
        name namePad envp entries secByte head nodes cats bufBs malStk Pmal) :=
  setlocale_atom_ok onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul cat 0#64
    (fun h => absurd rfl h) dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name namePad
    envp entries secByte head nodes cats bufBs malStk Pmal (fun _ _ h => absurd rfl h.1)

public theorem mkLocaleSetIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hGetLocale : LocaleSetGetLocaleHyp onExit pl ctxDeps) :
    (mkLocaleSetIface onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul hGetLocale).ctx =
      localeSetCodeCtx pl ∗ ctxDeps := by rfl

@[fn_spec "setlocale"]
public theorem setlocale_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : LocaleSetPlacement pl)
    (hLock : ∀ dqLibc, AbiCallOk onExit (pl.symAddr "__lock") ctxDeps (lockNoopSpec (pl.symAddr "__libc") dqLibc))
    (hUnlock : ∀ dqLock, AbiCallOk onExit (pl.symAddr "__unlock") ctxDeps (unlockNoopSpec dqLock))
    (hStrlen : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "strlen") ctxDeps (strlenPaddedSpec ptr dq s pad))
    (hMemcpy : ∀ dq dstBs srcBs, AbiCallOk onExit (pl.symAddr "memcpy") ctxDeps (memcpySpec dq dstBs srcBs))
    (hStrchrnul : ∀ ptr dq s pad, AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hGetLocale : LocaleSetGetLocaleHyp onExit pl ctxDeps)
    (cat : BitVec 32) (namePtr : BitVec 64)
    (dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec : Dfrac)
    (name namePad : List (BitVec 8))
    (envp : BitVec 64) (entries : List (BitVec 64 × List (BitVec 8)))
    (secByte : BitVec 8) (head : BitVec 64) (nodes : List (BitVec 64 × List (BitVec 8)))
    (cats : Fin 6 → BitVec 64) (bufBs : List (BitVec 8))
    (malStk : Nat) (Pmal : List (BitVec 64 × List (BitVec 8)) → SepProp)
    (hMalloc48 : ∀ (curNodes : List (BitVec 64 × List (BitVec 8))) (norm : List (BitVec 8)),
      namePtr ≠ 0#64 ∧
        ((cat.toNat = 6 ∧
            ∃ k, k < 6 ∧ norm = localeNormalizeName (localeSelectRaw k (setlocaleAllPart name k).2 envp entries)) ∨
          cat.toNat < 6 ∧ norm = localeNormalizeName (localeSelectRaw cat.toNat name envp entries)) ∧
        norm ≠ strBytesC ∧ norm ≠ strBytesPosix ∧ norm ≠ strBytesCDotUtf8 ∧
        localeCacheFind norm curNodes = none →
      AbiCallOk onExit (pl.symAddr "__libc_malloc") (localeSetCodeCtx pl ∗ ctxDeps)
        (localeMalloc48Spec malStk (Pmal curNodes)
          (fun mRes => Pmal (if mRes = 0#64 then curNodes else (mRes, norm) :: curNodes)))) :
    AbiCallOk onExit (pl.symAddr "setlocale") (localeSetCodeCtx pl ∗ ctxDeps)
      (setlocaleSpec pl cat namePtr dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec
        name namePad envp entries secByte head nodes cats bufBs malStk Pmal) :=
  setlocale_atom_ok onExit pl hPl hLock hUnlock hStrlen hMemcpy hStrchrnul cat namePtr
    (fun _ => hGetLocale) dqName dqLibc3 dqLock dqEnvPtr dqArr dqStr dqSec name namePad
    envp entries secByte head nodes cats bufBs malStk Pmal hMalloc48

end VerifiedLibraries.MuslRust
