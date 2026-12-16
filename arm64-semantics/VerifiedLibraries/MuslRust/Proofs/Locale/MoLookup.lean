/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# Musl `__mo_lookup` Machine Proof

Placement-generic AtomSep machine-code proof for musl's `__mo_lookup(const void *p, size_t size, const char *s)`
(`mo_lookupAtom`, `96` insns, `112`B stack, calling `strcmp`). Covers both native little-endian
(`magic = 0x950412de`) and byte-swapped (`REV32`) GNU `.mo` catalogs, header bounds/alignment checks,
binary search over original strings, and translation string bounds/NUL validation.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-! ## 1. Pure GNU `.mo` Lookup Model & Spec -/

public section

/-- Conditional 32-bit byte-swap matching AArch64 `rev w` when `swapped = true`. -/
@[expose] def moRev32 (swapped : Bool) (x : BitVec 32) : BitVec 32 :=
  if swapped then (Arm64.rev32_64 (x.zeroExtend 64)).truncate 32 else x

/-- Little-endian 32-bit word at byte offset `off` in `bs`. -/
@[expose] def moU32At (bs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  word32OfBytesLE ((bs.drop off).take 4) 0

/-- Endian-adjusted 32-bit word at byte offset `off` in `bs`. -/
@[expose] def moReadU32 (swapped : Bool) (bs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  moRev32 swapped (moU32At bs off)

/-- Leading NUL-free C string starting at byte offset `off` in `bs`. -/
@[expose] def moCstrAt (bs : List (BitVec 8)) (off : Nat) : List (BitVec 8) :=
  (bs.drop off).takeWhile (fun b => b != 0#8)

/-- Pure binary-search loop of musl's `__mo_lookup` over `[b, b + n)`. -/
@[expose] def moSearchLoop (swapped : Bool) (bs : List (BitVec 8))
    (origoff : Nat) (key : List (BitVec 8)) (b n : Nat) : Option Nat :=
  if n = 0 then none
  else
    let half := n / 2
    let mid := b + half
    let entryOff := origoff + 8 * mid
    let strLen := (moReadU32 swapped bs entryOff).toNat
    let strOff := (moReadU32 swapped bs (entryOff + 4)).toNat
    if bs.length ≤ strOff ∨ bs.length - strOff ≤ strLen ∨ bs.getD (strOff + strLen) 1#8 ≠ 0#8 then
      none
    else
      let cmp := bytesCmp key (moCstrAt bs strOff)
      if cmp = 0#32 then some mid
      else if n = 1 then none
      else if cmp.msb then moSearchLoop swapped bs origoff key b half
      else moSearchLoop swapped bs origoff key mid (n - half)
termination_by n

/-- Decoded `.mo` header fields `(swapped, n, origoff, transoff)`. -/
@[expose] def moHeaderFields (bs : List (BitVec 8)) : Bool × BitVec 32 × BitVec 32 × BitVec 32 :=
  let magic := moU32At bs 0
  let swapped := (magic + 0x6afbed22#32) != 0#32
  let n := moRev32 swapped (moU32At bs 8)
  let origoff := moRev32 swapped (moU32At bs 12)
  let transoff := moRev32 swapped (moU32At bs 16)
  (swapped, n, origoff, transoff)

/-- Header passes musl's fast validation checks. -/
@[expose] def moHeaderChecksPass (bs : List (BitVec 8)) : Prop :=
  let (_, n, origoff, transoff) := moHeaderFields bs
  n.toNat < bs.length / 4 ∧
  origoff.toNat < bs.length - (n <<< 2).toNat ∧
  transoff.toNat < bs.length - (n <<< 2).toNat ∧
  ((transoff ||| origoff) &&& 3#32) = 0#32

/-- Well-formedness of a `.mo` catalog buffer for `__mo_lookup`: at least a 20-byte header,
    and whenever the header checks pass, `n ≥ 1` and both 8-byte-per-entry descriptor tables
    fit in-bounds and within 32-bit offsets. -/
@[expose] def MoCatalogWf (bs : List (BitVec 8)) : Prop :=
  20 ≤ bs.length ∧ bs.length ≤ 2 ^ 32 ∧
  (moHeaderChecksPass bs →
    let (_, n, origoff, transoff) := moHeaderFields bs
    1 ≤ n.toNat ∧
    origoff.toNat + 8 * n.toNat ≤ bs.length ∧
    transoff.toNat + 8 * n.toNat ≤ bs.length ∧
    origoff.toNat + 8 * n.toNat < 2 ^ 32 ∧
    transoff.toNat + 8 * n.toNat < 2 ^ 32)

/-- Pure result of `__mo_lookup(p, bs.length, key)`: returns `some transOff` on match,
    or `none` (`NULL`) on header rejection, mismatch, or invalid string descriptor. -/
@[expose] def moLookupPure (bs key : List (BitVec 8)) : Option Nat :=
  let (swapped, n, origoff, transoff) := moHeaderFields bs
  if n.toNat < bs.length / 4 ∧
      origoff.toNat < bs.length - (n <<< 2).toNat ∧
      transoff.toNat < bs.length - (n <<< 2).toNat ∧
      ((transoff ||| origoff) &&& 3#32) = 0#32 then
    match moSearchLoop swapped bs origoff.toNat key 0 n.toNat with
    | none => none
    | some mid =>
      let tOff := transoff.toNat + 8 * mid
      let tLen := (moReadU32 swapped bs tOff).toNat
      let tStrOff := (moReadU32 swapped bs (tOff + 4)).toNat
      if bs.length ≤ tStrOff ∨ bs.length - tStrOff ≤ tLen ∨ bs.getD (tStrOff + tLen) 1#8 ≠ 0#8 then
        none
      else
        some tStrOff
  else
    none

/-- `AbiSpec` for musl's `__mo_lookup(p, size, s)`. -/
@[expose] def moLookupSpec (p s : BitVec 64) (dqP dqS : Dfrac)
    (bs key tailS : List (BitVec 8)) : AbiSpec where
  stackNeed := 0x70
  pre rb :=
    ⌜rb.x0 = p ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = s ∧
      p.toNat + bs.length ≤ 2 ^ 64 ∧ MoCatalogWf bs⌝ ∗
    ptsTo p dqP bs ∗
    cstrPtsTo s dqS key tailS
  post _ rb' :=
    ⌜rb'.x0 = match moLookupPure bs key with
      | some off => p + BitVec.ofNat 64 off
      | none => 0#64⌝ ∗
    ptsTo p dqP bs ∗
    cstrPtsTo s dqS key tailS

/-- Persistent code context for `__mo_lookup`. -/
@[expose] def moLookupCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mo_lookupAtom pl

instance instSepPersistentMoLookupCodeCtx (pl : LinkPlacement) :
    SepPersistent (moLookupCodeCtx pl) := by
  unfold moLookupCodeCtx; infer_instance

/-- Placement conditions for `__mo_lookup`. -/
@[expose] def MoLookupPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__mo_lookup" = pl.atomAddr mo_lookupAtom.id ∧
  pl.veneerAt mo_lookupAtom.id 0xcc = none

/-- Compositional interface for `__mo_lookup`. -/
structure MoLookupIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  mo_lookup_ok : ∀ {ctxStrcmp : SepProp} [SepPersistent ctxStrcmp]
      (p s : BitVec 64) (dqP dqS : Dfrac) (bs key tailS : List (BitVec 8)),
    (∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxStrcmp (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2)) →
    AbiCallOk onExit (pl.symAddr "__mo_lookup") (Ctx ∗ ctxStrcmp)
      (moLookupSpec p s dqP dqS bs key tailS)

attribute [instance] MoLookupIface.isPers

end

/-! ## 2. Pure Memory-Focus & BitVec Helpers -/

private theorem ptsTo_focus_slice {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (off len : Nat) (hEnd : off + len ≤ bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      sepExists fun R => R ∗
        ⌜ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗ R ⊢ ptsTo base dq bs⌝ := by
  have hSplit : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have h2 : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
      have h := (List.take_append_drop len (bs.drop off)).symm
      rw [List.drop_drop] at h; exact h
    rw [← h2]; exact h1
  have hLenTake : (bs.take off).length = off := by simp [List.length_take]; omega
  have hLenMid : ((bs.drop off).take len).length = len := by
    simp [List.length_take, List.length_drop]; omega
  have hLenRest : (bs.drop (off + len)).length = bs.length - (off + len) := by simp [List.length_drop]
  have h1 : ptsTo base dq bs =
      ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)) := by
    rw [show ptsTo base dq bs = ptsTo base dq (bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len))) from
      congrArg (ptsTo base dq) hSplit]
    rw [ptsTo_append (by simp only [List.length_append, hLenTake, hLenMid, hLenRest]; omega), hLenTake,
        ptsTo_append (by simp only [hLenMid, hLenRest]; bv_omega)]
    rw [hLenMid, show base + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
        base + BitVec.ofNat 64 (off + len) by bv_omega]
  rw [h1]
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      (ptsTo base dq (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))))
    (sepConj_mono (Entails.refl _) (Entails.trans ?_
      (sepExists_intro _ (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))))))
  refine Entails.trans (by sep_perm : _ ⊢ _ ∗ emp)
    (sepConj_mono (Entails.refl _) (pure_intro (by sep_perm)))

private theorem list_drop_takeWhile_nul {bs : List (BitVec 8)} {off len : Nat}
    (hLt : off + len < bs.length) (hNul : bs.getD (off + len) 1#8 = 0#8) :
    ∃ tail, bs.drop off = moCstrAt bs off ++ [0#8] ++ tail ∧ 0#8 ∉ moCstrAt bs off := by
  have hMem : 0#8 ∈ bs.drop off := by
    have hGet : (bs.drop off)[len]'(by simp; omega) = 0#8 := by
      rw [List.getElem_drop]
      have h1 : bs.getD (off + len) 1#8 = bs[off + len]'hLt := by
        simp [List.getD, List.getElem?_eq_getElem hLt]
      rw [← h1]; exact hNul
    rw [← hGet]; exact List.getElem_mem _
  have hRec : ∀ l : List (BitVec 8), 0#8 ∈ l →
      ∃ tail, l = l.takeWhile (fun b => b != 0#8) ++ [0#8] ++ tail ∧
        0#8 ∉ l.takeWhile (fun b => b != 0#8) := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons b rest ih =>
      by_cases hb : b = 0#8
      · subst hb; exact ⟨rest, by simp [List.takeWhile], by simp [List.takeWhile]⟩
      · have hne : (b != 0#8) = true := bne_iff_ne.mpr hb
        have hMemRest : 0#8 ∈ rest := by
          rcases List.mem_cons.mp hl with rfl | h
          · exact absurd rfl hb
          · exact h
        obtain ⟨t, ht, hnot⟩ := ih hMemRest
        refine ⟨t, ?_, ?_⟩
        · simp only [List.takeWhile, hne, List.cons_append]; exact congrArg (b :: ·) ht
        · simp [List.takeWhile, hne]; exact ⟨Ne.symm hb, hnot⟩
  exact hRec (bs.drop off) hMem

private theorem ptsTo_focus_cstr {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hLt : off + len < bs.length) (hNul : bs.getD (off + len) 1#8 = 0#8)
    (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      sepExists fun tail =>
        cstrPtsTo (base + BitVec.ofNat 64 off) dq (moCstrAt bs off) tail ∗
        sepExists fun R => R ∗
          ⌜cstrPtsTo (base + BitVec.ofNat 64 off) dq (moCstrAt bs off) tail ∗ R ⊢ ptsTo base dq bs⌝ := by
  obtain ⟨tail, hDrop, hNoNul⟩ := list_drop_takeWhile_nul hLt hNul
  have hSplit : bs = bs.take off ++ (moCstrAt bs off ++ [0#8] ++ tail) := by
    have h1 := (List.take_append_drop off bs).symm
    rw [hDrop] at h1; exact h1
  have hLenTake : (bs.take off).length = off := by simp [List.length_take]; omega
  have hLenAll : off + ((moCstrAt bs off).length + 1 + tail.length) = bs.length := by
    have h := congrArg List.length hSplit
    simp only [List.length_append, List.length_singleton, hLenTake] at h; omega
  have hOffBd : (base + BitVec.ofNat 64 off).toNat + (moCstrAt bs off).length + 1 + tail.length ≤ 2 ^ 64 := by
    have : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by bv_omega
    omega
  have h1 : ptsTo base dq bs =
      ptsTo base dq (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) dq (moCstrAt bs off ++ [0#8] ++ tail) := by
    rw [show ptsTo base dq bs = ptsTo base dq (bs.take off ++ (moCstrAt bs off ++ [0#8] ++ tail)) from
      congrArg (ptsTo base dq) hSplit]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hLenTake]; omega), hLenTake]
  rw [h1]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine Entails.trans (by sep_perm : _ ⊢
      emp ∗ ptsTo (base + BitVec.ofNat 64 off) dq (moCstrAt bs off ++ [0#8] ++ tail) ∗
      ptsTo base dq (bs.take off)) ?_
  have hPure : 0#8 ∉ moCstrAt bs off ∧
      (base + BitVec.ofNat 64 off).toNat + (moCstrAt bs off).length + 1 + tail.length ≤ 2 ^ 64 :=
    ⟨hNoNul, hOffBd⟩
  refine Entails.trans (sepConj_mono (pure_intro hPure) (Entails.refl _)) ?_
  refine Entails.trans (by unfold cstrPtsTo; sep_perm : _ ⊢
      cstrPtsTo (base + BitVec.ofNat 64 off) dq (moCstrAt bs off) tail ∗
      ptsTo base dq (bs.take off))
    (sepConj_mono (Entails.refl _) (Entails.trans ?_ (sepExists_intro _ (ptsTo base dq (bs.take off)))))
  refine Entails.trans (by sep_perm : _ ⊢ _ ∗ emp)
    (sepConj_mono (Entails.refl _) (pure_intro (by
      unfold cstrPtsTo; rw [sepConj_assoc]
      exact pure_sepConj_elim_left fun _ => by sep_perm)))

private theorem ptsTo_focus_byte_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (hlt : idx < bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      sepExists fun R => R ∗
        ⌜ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R ⊢ ptsTo base dq bs⌝ := by
  have h1 : (bs.drop idx).take 1 = [bs[idx]'hlt] := by
    rw [List.drop_eq_getElem_cons hlt]; rfl
  simpa [h1] using ptsTo_focus_slice (base := base) (dq := dq) (bs := bs) idx 1 (by omega) hbd

private theorem u32_align4_mul4 (x : BitVec 32) (h : (x &&& 3#32) = 0#32) :
    (x >>> 2).toNat * 4 = x.toNat := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h1
  simp only [BitVec.toNat_zero] at h1
  rw [BitVec.toNat_ushiftRight]; omega

private theorem word64_pair_lo_mo (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  rw [← hlen, readSlice_full]
  have h : word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = word64OfBytesLE (leBytes64 a) 0 := by
    simp [word64OfBytesLE, word32OfBytesLE, leBytes64]
  rw [h, word64OfBytesLE_leBytes64]

private theorem readSlice_take4 (bs : List (BitVec 8)) (off : Nat) :
    readSlice ((bs.drop off).take 4) 0 4 = (bs.drop off).take 4 := by
  simp only [readSlice, List.drop_zero]
  exact List.take_of_length_le (by simp [List.length_take]; omega)

private theorem readSlice_take8_0 (bs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE (readSlice ((bs.drop off).take 8) 0 8) 0 = word32OfBytesLE ((bs.drop off).take 4) 0 := by
  have hrs : readSlice ((bs.drop off).take 8) 0 8 = (bs.drop off).take 8 := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [List.length_take]; omega)
  rw [hrs]
  have hget : ∀ i < 4, (((bs.drop off).take 8).getD i 0#8) = (((bs.drop off).take 4).getD i 0#8) := by
    intro i hi
    simp only [List.getD, List.getElem?_take_of_lt (show i < 8 by omega), List.getElem?_take_of_lt hi]
  simp only [word32OfBytesLE, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

private theorem readSlice_take8_4 (bs : List (BitVec 8)) (off : Nat) :
    word32OfBytesLE (readSlice ((bs.drop off).take 8) 0 8) 4 = word32OfBytesLE ((bs.drop (off + 4)).take 4) 0 := by
  have hrs : readSlice ((bs.drop off).take 8) 0 8 = (bs.drop off).take 8 := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [List.length_take]; omega)
  rw [hrs]
  have hget : ∀ i < 4, (((bs.drop off).take 8).getD (4 + i) 0#8) = (((bs.drop (off + 4)).take 4).getD i 0#8) := by
    intro i hi
    simp only [List.getD, List.getElem?_take_of_lt (show 4 + i < 8 by omega), List.getElem?_take_of_lt hi,
      List.getElem?_drop, Nat.add_assoc]
  have hget0 : (((bs.drop off).take 8).getD 4 0#8) = (((bs.drop (off + 4)).take 4).getD 0 0#8) :=
    hget 0 (by omega)
  simp only [word32OfBytesLE, hget 3 (by omega), hget 2 (by omega), hget 1 (by omega), hget0]

private theorem truncate32_zext64_ushr2 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x >>> 2) = x >>> 2 := by bv_omega

private theorem word64_pair_hi_mo (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp [leBytes64]
  rw [← hlen, readSlice_full, word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]

private theorem ubfm_beq_self : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl

private theorem truncate32_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_omega

private theorem truncate32_zext64_ushr1 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x >>> 1) = x >>> 1 := by bv_omega

private theorem truncate32_zext64_shl1 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x <<< 1) = x <<< 1 := by bv_omega

private theorem truncate32_zext64_shl2 (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x <<< 2) = x <<< 2 := by bv_omega

private theorem zext64_eq_zero_byte {b : BitVec 8} (h : BitVec.zeroExtend 64 b = 0#64) :
    b = 0#8 := by bv_omega

private theorem sp_sub_0x70_align16 {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) :
    (sp - 0x70#64).toNat % 16 = 0 := by bv_omega

private theorem ofNat32_sub (a b : Nat) (hle : b ≤ a) (ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by bv_omega

private theorem u64_le_zext32_iff {n : Nat} (hn : n < 2 ^ 64) (v : BitVec 32) :
    (BitVec.ofNat 64 n ≤ BitVec.zeroExtend 64 v) ↔ n ≤ v.toNat := by
  simp only [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show v.toNat < 2 ^ 64 by omega)]

private theorem u64_sub_le_zext32_iff {n : Nat} (hn : n < 2 ^ 64) (v1 v2 : BitVec 32) (hlt : v1.toNat < n) :
    (BitVec.ofNat 64 n - BitVec.zeroExtend 64 v1 ≤ BitVec.zeroExtend 64 v2) ↔ n - v1.toNat ≤ v2.toNat := by
  have h1 : (BitVec.ofNat 64 n - BitVec.zeroExtend 64 v1).toNat = n - v1.toNat := by bv_omega
  simp only [BitVec.le_def, h1, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show v2.toNat < 2 ^ 64 by omega)]

private theorem u64_add_zext32_sum (p : BitVec 64) (v1 v2 : BitVec 32) (hsum : v1.toNat + v2.toNat < 2 ^ 32) :
    p + BitVec.zeroExtend 64 (v1 + v2) = p + BitVec.ofNat 64 (v1.toNat + v2.toNat) := by
  bv_omega

private theorem u64_add_zext32_eq (p : BitVec 64) (v : BitVec 32) :
    p + BitVec.zeroExtend 64 v = p + BitVec.ofNat 64 v.toNat := by
  bv_omega

private theorem or_and3_eq_zero_left (a b : BitVec 32) (h : ((a ||| b) &&& 3#32) = 0#32) :
    (a &&& 3#32) = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h1 ⊢
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hc : (3#32 : BitVec 32).getLsbD i <;> simp_all

private theorem or_and3_eq_zero_right (a b : BitVec 32) (h : ((a ||| b) &&& 3#32) = 0#32) :
    (b &&& 3#32) = 0#32 := by
  rw [BitVec.or_comm] at h; exact or_and3_eq_zero_left b a h

/-! ## 3. Machine-Code Proof of `__mo_lookup` -/

private theorem mo_lookup_ret_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (retVal : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x70 ≤ rb0.sp.toNat)
    (hsp : rbE.sp = rb0.sp - 0x70#64) (hx0 : rbE.x0 = retVal)
    (hcsE : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0x164#64)
      (CodeAtomLoaded mo_lookupAtom pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x70#64) cap ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x10#64) 16 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x70) ∗ P := by
  have hPairLen : ∀ a b : BitVec 64, (leBytes64 a ++ leBytes64 b).length = 16 := by
    intro a b; simp [leBytes64]
  have hrbE : rbE = { rbE with x0 := retVal, sp := rb0.sp - 0x70#64 } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0, hsp⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_steps 6
  simp only [word64_pair_lo_mo, word64_pair_hi_mo]
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x70#64) (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x60#64) (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x50#64) (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64) (bs := leBytes64 rb0.x23 ++ leBytes64 rb0.x24) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64) (bs := leBytes64 rb0.x25 ++ leBytes64 rb0.x26) (len := 16) (hPairLen _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64) (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (hPairLen _ _))
  stack_frame join (rb0.sp - 0x70#64)
  sym_stack_free
  sym_steps 1
  sym_bind_regs rbRet
  refine Reaches.mono_post (fun pc' => by
    refine pure_sepConj_elim_left fun hpc => ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
    refine Entails.trans ?_ (sepExists_intro _ rbRet)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro ?_) (by sep_perm))
    exact ⟨{ x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
             x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
             x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
             d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
             d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }, rfl⟩)
    (Reaches.refl _ _ _)

private theorem mo_lookup_null_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbN : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x70 ≤ rb0.sp.toNat)
    (hsp : rbN.sp = rb0.sp - 0x70#64)
    (hcsN : CalleeSavedPreserved rb0 { rbN with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0x160#64)
      (CodeAtomLoaded mo_lookupAtom pl ∗ regsOwn rbN ∗
        StackBelow (rb0.sp - 0x70#64) cap ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x10#64) 16 ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = 0#64⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x70) ∗ P := by
  sym_steps 1
  sym_bind_regs rbE
  exact mo_lookup_ret_ok onExit pl rb0 rbE 0#64 hsp0 hsp_le hsp rfl
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := hcsN.d8_eq, d9_eq := hcsN.d9_eq, d10_eq := hcsN.d10_eq, d11_eq := hcsN.d11_eq,
      d12_eq := hcsN.d12_eq, d13_eq := hcsN.d13_eq, d14_eq := hcsN.d14_eq, d15_eq := hcsN.d15_eq }
    cap P

private theorem mo_lookup_found_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (p s : BitVec 64) (dqP dqS : Dfrac) (bs key tailS : List (BitVec 8))
    (swapped : Bool) (transoff : BitVec 32) (mid : Nat)
    (hbd : p.toNat + bs.length ≤ 2 ^ 64) (hSize : bs.length ≤ 2 ^ 32)
    (hTransAlign : (transoff &&& 3#32) = 0#32)
    (hTransBd : transoff.toNat + 8 * (mid + 1) ≤ bs.length)
    (hTrans32 : transoff.toNat + 8 * (mid + 1) < 2 ^ 32)
    (rb0 rbF : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x70 ≤ rb0.sp.toNat)
    (hsp : rbF.sp = rb0.sp - 0x70#64)
    (hx19 : rbF.x19 = p)
    (hx22 : (BitVec.truncate 32 rbF.x22 != 0#32) = swapped)
    (hx25 : rbF.x25 = BitVec.ofNat 64 bs.length)
    (hx26 : BitVec.truncate 32 rbF.x26 = BitVec.ofNat 32 (2 * mid))
    (hcsF : CalleeSavedPreserved rb0 { rbF with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    let tOff := transoff.toNat + 8 * mid
    let tLen := (moReadU32 swapped bs tOff).toNat
    let tStrOff := (moReadU32 swapped bs (tOff + 4)).toNat
    let res : BitVec 64 :=
      if bs.length ≤ tStrOff ∨ bs.length - tStrOff ≤ tLen ∨ bs.getD (tStrOff + tLen) 1#8 ≠ 0#8 then
        0#64
      else p + BitVec.ofNat 64 tStrOff
    Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0x114#64)
      (CodeAtomLoaded mo_lookupAtom pl ∗ regsOwn rbF ∗
        StackBelow (rb0.sp - 0x70#64) cap ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x10#64) 12 ∗
        ptsTo (rb0.sp - 0x04#64) .full (leBytes32 transoff) ∗
        ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = res⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x70) ∗
          ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P := by
  have hrbF : rbF = { rbF with x19 := p, x25 := BitVec.ofNat 64 bs.length, sp := rb0.sp - 0x70#64 } := by
    cases rbF; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hx25, hsp⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbF))
  sym_steps 3
  -- Load transLen at `tOff = transoff + 8*mid` and transOff at `tOff + 4`
  have hTAlign := u32_align4_mul4 transoff hTransAlign
  have hOffEq1 : p + (BitVec.zeroExtend 64 (BitVec.truncate 32 rbF.x26 + (transoff >>> 2)) <<< 2) =
      p + BitVec.ofNat 64 (transoff.toNat + 8 * mid) := by
    rw [hx26]; apply congrArg (p + ·); apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hOffEq2 : p + (BitVec.zeroExtend 64 (BitVec.truncate 32 rbF.x26 + (transoff >>> 2) + 1#32) <<< 2) =
      p + BitVec.ofNat 64 (transoff.toNat + 8 * mid + 4) := by
    rw [hx26]; apply congrArg (p + ·); apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  sep_apply (ptsTo_focus_slice (transoff.toNat + 8 * mid) 4 (by omega) hbd)
  sym_open_inv as ⟨R1, hR1⟩
  rw [← hOffEq1]
  sym_steps 1
  rw [hOffEq1]; sep_apply hR1
  sep_apply (ptsTo_focus_slice (transoff.toNat + 8 * mid + 4) 4 (by omega) hbd)
  sym_open_inv as ⟨R2, hR2⟩
  rw [← hOffEq2]
  sym_steps 1
  rw [hOffEq2]; sep_apply hR2
  -- Helper to finish from `+0134` with `w1 = tLen`, `w0 = tStrOff`
  have hCheck : ∀ (rbC : MachineRegs),
      rbC.sp = rb0.sp - 0x70#64 →
      rbC.x19 = p →
      rbC.x25 = BitVec.ofNat 64 bs.length →
      BitVec.truncate 32 rbC.x1 = moReadU32 swapped bs (transoff.toNat + 8 * mid) →
      BitVec.truncate 32 rbC.x0 = moReadU32 swapped bs (transoff.toNat + 8 * mid + 4) →
      CalleeSavedPreserved rb0 { rbC with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0x134#64)
        (CodeAtomLoaded mo_lookupAtom pl ∗ regsOwn rbC ∗
          StackBelow (rb0.sp - 0x70#64) cap ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x10#64) 12 ∗
          ptsTo (rb0.sp - 0x04#64) .full (leBytes32 transoff) ∗
          ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb' ∧
              rb'.x0 =
                if bs.length ≤ (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat ∨
                    bs.length - (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat ≤
                      (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat ∨
                    bs.getD ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
                      (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) 1#8 ≠ 0#8 then
                  0#64
                else p + BitVec.ofNat 64 (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x70) ∗
            ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P := by
    intro rbC hspC hx19C hx25C hw1C hw0C hcsC
    have hrbC : rbC = { rbC with x19 := p, x25 := BitVec.ofNat 64 bs.length, sp := rb0.sp - 0x70#64 } := by
      cases rbC; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19C, hx25C, hspC⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbC))
    sym_steps 2
    sym_branch hOob1
    · have hLe1 : bs.length ≤ (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat := by
        have h1 : BitVec.ofNat 64 bs.length ≤ BitVec.zeroExtend 64 (BitVec.truncate 32 rbC.x0) :=
          of_decide_eq_true hOob1
        rw [hw0C] at h1; exact (u64_le_zext32_iff (by omega) _).mp h1
      simp only [hLe1, true_or, ↓reduceIte]
      stack_frame join (rb0.sp - 0x10#64)
      sym_bind_regs rbN
      exact Reaches.mono_pre (by sep_perm)
        (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
        (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
            d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
          cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
    · have hLt1 : (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat < bs.length := by
        have h1 : ¬ (BitVec.ofNat 64 bs.length ≤ BitVec.zeroExtend 64 (BitVec.truncate 32 rbC.x0)) :=
          of_decide_eq_false hOob1
        rw [hw0C] at h1; have h2 := mt (u64_le_zext32_iff (by omega) _).mpr h1; omega
      sym_steps 2
      sym_branch hOob2
      · have hLe2 : bs.length - (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat ≤
            (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat := by
          have h1 : BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbC.x0) ≤
              BitVec.zeroExtend 64 (BitVec.truncate 32 rbC.x1) := by simpa using of_decide_eq_true hOob2
          rw [hw0C, hw1C] at h1; exact (u64_sub_le_zext32_iff (by omega) _ _ hLt1).mp h1
        simp only [hLe2, true_or, or_true, ↓reduceIte]
        stack_frame join (rb0.sp - 0x10#64)
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_perm)
          (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
          (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
              d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
            cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
      · have hLt2 : (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat <
            bs.length - (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat := by
          have h1 : ¬ (BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbC.x0) ≤
              BitVec.zeroExtend 64 (BitVec.truncate 32 rbC.x1)) := by simpa using of_decide_eq_false hOob2
          rw [hw0C, hw1C] at h1; have h2 := mt (u64_sub_le_zext32_iff (by omega) _ _ hLt1).mpr h1; omega
        have hSumLt : (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
            (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat < bs.length := by omega
        sym_steps 1
        have hIdxEq : p + BitVec.zeroExtend 64 (BitVec.truncate 32 rbC.x0 + BitVec.truncate 32 rbC.x1) =
            p + BitVec.ofNat 64 ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
              (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) := by
          rw [hw0C, hw1C]; exact u64_add_zext32_sum p _ _ (by omega)
        sep_apply (ptsTo_focus_byte_at p dqP bs
          ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
            (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) hSumLt hbd)
        sym_open_inv as ⟨Rbyte, hByteBack⟩
        rw [← hIdxEq]
        sym_steps 1
        rw [hIdxEq]; sep_apply hByteBack
        have hGetD : bs.getD ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
            (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) 1#8 =
            bs[(moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
              (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat]'hSumLt := by
          simp [List.getD, List.getElem?_eq_getElem hSumLt]
        sym_branch hNz
        · have hNe0 : bs.getD ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
              (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) 1#8 ≠ 0#8 := by
            rw [hGetD]; intro h
            have h1 := bne_iff_ne.mp hNz
            rw [h] at h1; exact h1 rfl
          have hCond : bs.length ≤ (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat ∨
              bs.length - (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat ≤
                (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat ∨
              bs.getD ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
                (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) 1#8 ≠ 0#8 :=
            Or.inr (Or.inr hNe0)
          simp only [hCond, ↓reduceIte]
          stack_frame join (rb0.sp - 0x10#64)
          sym_bind_regs rbN
          exact Reaches.mono_pre (by sep_perm)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
            (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le rfl
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
                d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
              cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
        · have hEq0 : bs.getD ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
              (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) 1#8 = 0#8 := by
            rw [hGetD]
            have h1 : BitVec.zeroExtend 64
                (bs[(moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
                  (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat]'hSumLt) = 0#64 :=
              bne_eq_false_iff_eq.mp hNz
            exact zext64_eq_zero_byte h1
          have hNotCond : ¬ (bs.length ≤ (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat ∨
              bs.length - (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat ≤
                (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat ∨
              bs.getD ((moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat +
                (moReadU32 swapped bs (transoff.toNat + 8 * mid)).toNat) 1#8 ≠ 0#8) := by
            intro h; rcases h with h | h | h
            · omega
            · omega
            · exact h hEq0
          simp only [hNotCond, ↓reduceIte]
          sym_steps 2
          stack_frame join (rb0.sp - 0x10#64)
          sym_bind_regs rbE
          exact Reaches.mono_pre (by sep_perm)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
            (mo_lookup_ret_ok onExit pl rb0 rbE
              (p + BitVec.ofNat 64 (moReadU32 swapped bs (transoff.toNat + 8 * mid + 4)).toNat)
              hsp0 hsp_le rfl
              (by dsimp only [rbE]
                  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
                      BitVec.zero_or, truncate32_zext64, hw0C]
                  exact u64_add_zext32_eq p _)
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsC.d8_eq, d9_eq := hcsC.d9_eq, d10_eq := hcsC.d10_eq, d11_eq := hcsC.d11_eq,
                d12_eq := hcsC.d12_eq, d13_eq := hcsC.d13_eq, d14_eq := hcsC.d14_eq, d15_eq := hcsC.d15_eq }
              cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
  -- Branch on `w22 == 0` (`swapped = false` vs `true`)
  sym_branch hNoSwap
  · have hSwF : swapped = false := by
      rw [← hx22]; exact bne_eq_false_iff_eq.mpr (by simpa using hNoSwap)
    sym_bind_regs rbC
    exact Reaches.mono_pre (by sep_perm)
      (hCheck rbC rfl rfl rfl
        (by dsimp only [rbC]; simp only [moReadU32, moRev32, hSwF, Bool.false_eq_true, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
        (by dsimp only [rbC]; simp only [moReadU32, moRev32, hSwF, Bool.false_eq_true, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
          d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq })
  · have hSwT : swapped = true := by
      rw [← hx22]; exact bne_iff_ne.mpr (by simpa using hNoSwap)
    sym_steps 2
    sym_bind_regs rbC
    exact Reaches.mono_pre (by sep_perm)
      (hCheck rbC rfl rfl rfl
        (by dsimp only [rbC]; simp only [moReadU32, moRev32, hSwT, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
        (by dsimp only [rbC]; simp only [moReadU32, moRev32, hSwT, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
          d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq })

private theorem mo_lookup_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrcmp : SepProp} [SepPersistent ctxStrcmp]
    (hVen : pl.veneerAt mo_lookupAtom.id 0xcc = none)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxStrcmp (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (p s : BitVec 64) (dqP dqS : Dfrac) (bs key tailS : List (BitVec 8))
    (swapped : Bool) (origoff transoff : BitVec 32)
    (hbd : p.toNat + bs.length ≤ 2 ^ 64) (hSize : bs.length ≤ 2 ^ 32)
    (hOrigAlign : (origoff &&& 3#32) = 0#32)
    (hTransAlign : (transoff &&& 3#32) = 0#32)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x70 ≤ rb0.sp.toNat)
    (cap : Nat) (P : SepProp) :
    ∀ (n b : Nat), 1 ≤ n →
      origoff.toNat + 8 * (b + n) ≤ bs.length →
      transoff.toNat + 8 * (b + n) ≤ bs.length →
      origoff.toNat + 8 * (b + n) < 2 ^ 32 →
      transoff.toNat + 8 * (b + n) < 2 ^ 32 →
      ∀ (rbL : MachineRegs),
        rbL.sp = rb0.sp - 0x70#64 →
        rbL.x19 = p →
        BitVec.truncate 32 rbL.x20 = BitVec.ofNat 32 n →
        BitVec.truncate 32 rbL.x21 = BitVec.ofNat 32 b →
        (BitVec.truncate 32 rbL.x22 != 0#32) = swapped →
        rbL.x23 = s →
        rbL.x25 = BitVec.ofNat 64 bs.length →
        BitVec.truncate 32 rbL.x27 = (origoff >>> 2) →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let res : BitVec 64 :=
          match moSearchLoop swapped bs origoff.toNat key b n with
          | none => 0#64
          | some mid =>
            let tOff := transoff.toNat + 8 * mid
            let tLen := (moReadU32 swapped bs tOff).toNat
            let tStrOff := (moReadU32 swapped bs (tOff + 4)).toNat
            if bs.length ≤ tStrOff ∨ bs.length - tStrOff ≤ tLen ∨ bs.getD (tStrOff + tLen) 1#8 ≠ 0#8 then
              0#64
            else p + BitVec.ofNat 64 tStrOff
        Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0xe8#64)
          (CodeAtomLoaded mo_lookupAtom pl ∗ ctxStrcmp ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x70#64) cap ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x10#64) 12 ∗
            ptsTo (rb0.sp - 0x04#64) .full (leBytes32 transoff) ∗
            ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = res⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x70) ∗
              ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b hn hOBd hTBd hO32 hT32 rbL hspL hx19L hx20L hx21L hx22L hx23L hx25L hx27L hcsL
    have hrbL : rbL = { rbL with x19 := p, x23 := s, x25 := BitVec.ofNat 64 bs.length, sp := rb0.sp - 0x70#64 } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19L, hx23L, hx25L, hspL⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
    sym_steps 7
    let half := n / 2
    let mid := b + half
    have hMidLt : mid < b + n := by omega
    have hOAlign := u32_align4_mul4 origoff hOrigAlign
    have hOffEq1 : p + (BitVec.zeroExtend 64 (
        ((BitVec.truncate 32 rbL.x20 >>> 1) + BitVec.truncate 32 rbL.x21) <<< 1 +
        BitVec.truncate 32 rbL.x27) <<< 2) = p + BitVec.ofNat 64 (origoff.toNat + 8 * mid) := by
      rw [hx20L, hx21L, hx27L]; apply congrArg (p + ·); apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega
    have hOffEq2 : p + (BitVec.zeroExtend 64 (
        ((BitVec.truncate 32 rbL.x20 >>> 1) + BitVec.truncate 32 rbL.x21) <<< 1 +
        BitVec.truncate 32 rbL.x27 + 1#32) <<< 2) = p + BitVec.ofNat 64 (origoff.toNat + 8 * mid + 4) := by
      rw [hx20L, hx21L, hx27L]; apply congrArg (p + ·); apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega
    sep_apply (ptsTo_focus_slice (origoff.toNat + 8 * mid) 4 (by omega) hbd)
    sym_open_inv as ⟨R1, hR1⟩
    simp only [ubfm_beq_self, decide_true, Bool.and_self, ↓reduceIte, truncate32_zext64, truncate32_zext64_ushr1, truncate32_zext64_shl1]
    rw [← hOffEq1]
    sym_steps 1
    rw [hOffEq1]; sep_apply hR1
    sep_apply (ptsTo_focus_slice (origoff.toNat + 8 * mid + 4) 4 (by omega) hbd)
    sym_open_inv as ⟨R2, hR2⟩
    rw [← hOffEq2]
    sym_steps 1
    rw [hOffEq2]; sep_apply hR2
    -- Shared continuation from `+00a4` with `w4 = strLen`, `w3 = strOff`
    have hAtA4 : ∀ (rbA : MachineRegs),
        rbA.sp = rb0.sp - 0x70#64 →
        rbA.x0 = s →
        rbA.x19 = p →
        BitVec.truncate 32 rbA.x20 = BitVec.ofNat 32 n →
        BitVec.truncate 32 rbA.x21 = BitVec.ofNat 32 b →
        (BitVec.truncate 32 rbA.x22 != 0#32) = swapped →
        rbA.x23 = s →
        BitVec.truncate 32 rbA.x24 = BitVec.ofNat 32 half →
        rbA.x25 = BitVec.ofNat 64 bs.length →
        BitVec.truncate 32 rbA.x26 = BitVec.ofNat 32 (2 * mid) →
        BitVec.truncate 32 rbA.x27 = (origoff >>> 2) →
        BitVec.truncate 32 rbA.x28 = BitVec.ofNat 32 mid →
        BitVec.truncate 32 rbA.x4 = moReadU32 swapped bs (origoff.toNat + 8 * mid) →
        BitVec.truncate 32 rbA.x3 = moReadU32 swapped bs (origoff.toNat + 8 * mid + 4) →
        CalleeSavedPreserved rb0 { rbA with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0xa4#64)
          (CodeAtomLoaded mo_lookupAtom pl ∗ ctxStrcmp ∗ regsOwn rbA ∗
            StackBelow (rb0.sp - 0x70#64) cap ∗
            ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x10#64) 12 ∗
            ptsTo (rb0.sp - 0x04#64) .full (leBytes32 transoff) ∗
            ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.x0 =
                  match moSearchLoop swapped bs origoff.toNat key b n with
                  | none => 0#64
                  | some m =>
                    let tOff := transoff.toNat + 8 * m
                    let tLen := (moReadU32 swapped bs tOff).toNat
                    let tStrOff := (moReadU32 swapped bs (tOff + 4)).toNat
                    if bs.length ≤ tStrOff ∨ bs.length - tStrOff ≤ tLen ∨ bs.getD (tStrOff + tLen) 1#8 ≠ 0#8 then
                      0#64
                    else p + BitVec.ofNat 64 tStrOff⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x70) ∗
              ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P := by
      intro rbA hspA hx0A hx19A hx20A hx21A hx22A hx23A hx24A hx25A hx26A hx27A hx28A hw4A hw3A hcsA
      rw [moSearchLoop]; simp only [show ¬ (n = 0) by omega, ↓reduceIte]
      have hrbA : rbA = { rbA with x0 := s, x19 := p, x23 := s, x25 := BitVec.ofNat 64 bs.length, sp := rb0.sp - 0x70#64 } := by
        cases rbA; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0A, hx19A, hx23A, hx25A, hspA⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbA))
      sym_steps 5
      sym_branch hOob1
      · have hLe1 : bs.length ≤ (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat := by
          have h1 : BitVec.ofNat 64 bs.length ≤ BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x3) :=
            of_decide_eq_true hOob1
          rw [hw3A] at h1; exact (u64_le_zext32_iff (by omega) _).mp h1
        have hCond : bs.length ≤ (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ∨
            bs.length - (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ≤
              (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat ∨
            bs.getD ((moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat +
              (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat) 1#8 ≠ 0#8 :=
          Or.inl hLe1
        simp only [hCond, ↓reduceIte]
        stack_frame join (rb0.sp - 0x10#64)
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_frame)
          (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
          (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
              d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
            cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
      · have hLt1 : (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat < bs.length := by
          have h1 : ¬ (BitVec.ofNat 64 bs.length ≤ BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x3)) :=
            of_decide_eq_false hOob1
          rw [hw3A] at h1; have h2 := mt (u64_le_zext32_iff (by omega) _).mpr h1; omega
        sym_steps 1
        sym_branch hOob2
        · have hLe2 : bs.length - (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat ≤
              (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat := by
            have h1 : BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x3) ≤
                BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x4) := by simpa using of_decide_eq_true hOob2
            rw [hw3A, hw4A] at h1; exact (u64_sub_le_zext32_iff (by omega) _ _ hLt1).mp h1
          have hCond : bs.length ≤ (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ∨
              bs.length - (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ≤
                (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat ∨
              bs.getD ((moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat +
                (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat) 1#8 ≠ 0#8 :=
            Or.inr (Or.inl hLe2)
          simp only [hCond, ↓reduceIte]
          stack_frame join (rb0.sp - 0x10#64)
          sym_bind_regs rbN
          exact Reaches.mono_pre (by sep_frame)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
            (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le rfl
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
              cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
        · have hLt2 : (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat <
              bs.length - (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat := by
            have h1 : ¬ (BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x3) ≤
                BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x4)) := by simpa using of_decide_eq_false hOob2
            rw [hw3A, hw4A] at h1; have h2 := mt (u64_sub_le_zext32_iff (by omega) _ _ hLt1).mpr h1; omega
          have hSumLt : (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
              (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat < bs.length := by omega
          have hIdxEq : p + BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x3 + BitVec.truncate 32 rbA.x4) =
              p + BitVec.ofNat 64 ((moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
                (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat) := by
            rw [hw3A, hw4A]; exact u64_add_zext32_sum p _ _ (by omega)
          sep_apply (ptsTo_focus_byte_at p dqP bs
            ((moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
              (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat) hSumLt hbd)
          sym_open_inv as ⟨Rbyte, hByteBack⟩
          rw [← hIdxEq]
          sym_steps 1
          rw [hIdxEq]; sep_apply hByteBack
          have hGetD : bs.getD ((moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
              (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat) 1#8 =
              bs[(moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
                (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat]'hSumLt := by
            simp [List.getD, List.getElem?_eq_getElem hSumLt]
          sym_branch hNz
          · have hNe0 : bs.getD ((moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
                (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat) 1#8 ≠ 0#8 := by
              rw [hGetD]; intro h; have h1 := bne_iff_ne.mp hNz; rw [h] at h1; exact h1 rfl
            have hCond : bs.length ≤ (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ∨
                bs.length - (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ≤
                  (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat ∨
                bs.getD ((moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat +
                  (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat) 1#8 ≠ 0#8 :=
              Or.inr (Or.inr hNe0)
            simp only [hCond, ↓reduceIte]
            stack_frame join (rb0.sp - 0x10#64)
            sym_bind_regs rbN
            exact Reaches.mono_pre (by sep_frame)
              (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
              (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le rfl
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                  d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
                cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
          · have hEq0 : bs.getD ((moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
                (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat) 1#8 = 0#8 := by
              rw [hGetD]
              have h1 : BitVec.zeroExtend 64
                  (bs[(moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat +
                    (moReadU32 swapped bs (origoff.toNat + 8 * mid)).toNat]'hSumLt) = 0#64 :=
                bne_eq_false_iff_eq.mp hNz
              exact zext64_eq_zero_byte h1
            have hNotCond : ¬ (bs.length ≤ (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ∨
                bs.length - (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat ≤
                  (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat ∨
                bs.getD ((moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat +
                  (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2))).toNat) 1#8 ≠ 0#8) := by
              dsimp only [mid, half] at hLt1 hLt2 hEq0
              intro h; rcases h with h | h | h
              · omega
              · omega
              · exact h hEq0
            simp only [hNotCond, ↓reduceIte]
            -- Focus C string at `p + strOff` and call `strcmp(s, p + strOff)`
            sep_apply (ptsTo_focus_cstr hSumLt hEq0 hbd)
            sym_open_inv as ⟨tailM, Rbs, hBsBack⟩
            have hStrPtr : p + BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x3) =
                p + BitVec.ofNat 64 (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat := by
              rw [hw3A]; exact u64_add_zext32_eq p _
            rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
                BitVec.zero_or, truncate32_zext64, hStrPtr]
            have hsp16 : (rb0.sp - 0x70#64).toNat % 16 = 0 := sp_sub_0x70_align16 hsp0
            have hCmpCtx := AbiCallOk.mono_ctx
              (by sep_perm : (CodeAtomLoaded mo_lookupAtom pl ∗ ctxStrcmp) ⊢ ctxStrcmp)
              (hStrcmp s (p + BitVec.ofNat 64 (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat)
                dqS dqP key (moCstrAt bs (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat) tailS tailM)
            sym_call hCmpCtx
            have hcs1 : CalleeSavedPreserved _ rb_ret := hcs
            sym_open_inv as ⟨hCmpRet⟩
            sep_apply hBsBack
            have hcsPost : CalleeSavedPreserved rb0 { rb_ret with
                x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
                x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } :=
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcs1.d8_eq.trans hcsA.d8_eq, d9_eq := hcs1.d9_eq.trans hcsA.d9_eq,
                d10_eq := hcs1.d10_eq.trans hcsA.d10_eq, d11_eq := hcs1.d11_eq.trans hcsA.d11_eq,
                d12_eq := hcs1.d12_eq.trans hcsA.d12_eq, d13_eq := hcs1.d13_eq.trans hcsA.d13_eq,
                d14_eq := hcs1.d14_eq.trans hcsA.d14_eq, d15_eq := hcs1.d15_eq.trans hcsA.d15_eq }
            have hCmp32 : BitVec.truncate 32 rb_ret.x0 =
                bytesCmp key (moCstrAt bs (moReadU32 swapped bs (origoff.toNat + 8 * mid + 4)).toNat) := by
              rw [hCmpRet, truncate32_zext64]
            sym_branch hCmpEq0
            · have hEq : bytesCmp key (moCstrAt bs (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat) = 0#32 := by
                rw [← hCmp32]; simpa using hCmpEq0
              simp only [hEq, ↓reduceIte]
              sym_bind_regs rbF
              exact Reaches.mono_pre (by sep_frame)
                (mo_lookup_found_ok onExit pl p s dqP dqS bs key tailS swapped transoff mid
                  hbd hSize hTransAlign (by omega) (by omega) rb0 rbF hsp0 hsp_le
                  rfl rfl hx22A rfl hx26A hcsPost cap P)
            · have hNe : bytesCmp key (moCstrAt bs (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat) ≠ 0#32 := by
                rw [← hCmp32]; simpa using hCmpEq0
              simp only [hNe, ↓reduceIte]
              sym_steps 1
              sym_branch hN1
              · have hEq1 : n = 1 := by
                  have h1 : BitVec.truncate 32 rbA.x20 = 1#32 := by simpa using hN1
                  rw [hx20A] at h1
                  have h2 := congrArg BitVec.toNat h1
                  simp only [BitVec.toNat_ofNat] at h2; omega
                simp only [hEq1, ↓reduceIte]
                stack_frame join (rb0.sp - 0x10#64)
                sym_bind_regs rbN
                exact Reaches.mono_pre (by sep_frame)
                  (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm))
                  (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le rfl
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsPost.d8_eq, d9_eq := hcsPost.d9_eq, d10_eq := hcsPost.d10_eq, d11_eq := hcsPost.d11_eq,
                      d12_eq := hcsPost.d12_eq, d13_eq := hcsPost.d13_eq, d14_eq := hcsPost.d14_eq, d15_eq := hcsPost.d15_eq }
                    cap (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ P)))
              · have hNe1 : n ≠ 1 := by
                  intro h; rw [hx20A, h] at hN1; exact absurd hN1 (by decide)
                simp only [hNe1, ↓reduceIte]
                sym_steps 1
                sym_branch hNeg
                · have hMsb : (bytesCmp key (moCstrAt bs (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat)).msb = true := by
                    rw [← hCmp32]; simpa [BitVec.msb_eq_getLsbD_last] using hNeg
                  simp only [hMsb, ↓reduceIte]
                  sym_steps 2
                  sym_bind_regs rbNext
                  exact Reaches.mono_pre (by sep_perm)
                    (ih half (by omega) b (by omega) (by omega) (by omega) (by omega) (by omega)
                      rbNext rfl rfl
                      (by dsimp only [rbNext]; rw [truncate32_zext64, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, truncate32_zext64, hx24A])
                      hx21A hx22A rfl rfl hx27A
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcsPost.d8_eq, d9_eq := hcsPost.d9_eq, d10_eq := hcsPost.d10_eq, d11_eq := hcsPost.d11_eq,
                        d12_eq := hcsPost.d12_eq, d13_eq := hcsPost.d13_eq, d14_eq := hcsPost.d14_eq, d15_eq := hcsPost.d15_eq })
                · have hMsb : (bytesCmp key (moCstrAt bs (moReadU32 swapped bs (origoff.toNat + 8 * (b + n / 2) + 4)).toNat)).msb = false := by
                    rw [← hCmp32]; simpa [BitVec.msb_eq_getLsbD_last] using hNeg
                  simp only [hMsb, Bool.false_eq_true, ↓reduceIte]
                  sym_steps 1
                  sym_bind_regs rbNext
                  exact Reaches.mono_pre (by sep_perm)
                    (ih (n - half) (by omega) mid (by omega) (by omega) (by omega) (by omega) (by omega)
                      rbNext rfl rfl (by dsimp only [rbNext]; rw [truncate32_zext64, hx20A, hx24A]; exact ofNat32_sub n half (by omega) (by omega))
                      (by dsimp only [rbNext]; rw [truncate32_zext64, show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or, truncate32_zext64, hx28A])
                      hx22A rfl rfl hx27A
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcsPost.d8_eq, d9_eq := hcsPost.d9_eq, d10_eq := hcsPost.d10_eq, d11_eq := hcsPost.d11_eq,
                        d12_eq := hcsPost.d12_eq, d13_eq := hcsPost.d13_eq, d14_eq := hcsPost.d14_eq, d15_eq := hcsPost.d15_eq })
    -- Branch on `w22 == 0` at `+010c`
    have hX24 : BitVec.truncate 32 rbL.x20 >>> 1 = BitVec.ofNat 32 half := by
      rw [hx20L]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
      omega
    have hX28 : (BitVec.truncate 32 rbL.x20 >>> 1) + BitVec.truncate 32 rbL.x21 = BitVec.ofNat 32 mid := by
      rw [hX24, hx21L]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hX26 : ((BitVec.truncate 32 rbL.x20 >>> 1) + BitVec.truncate 32 rbL.x21) <<< 1 = BitVec.ofNat 32 (2 * mid) := by
      rw [hX28]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    sym_branch hNoSwap
    · have hSwF : swapped = false := by
        rw [← hx22L]; exact bne_eq_false_iff_eq.mpr (by simpa using hNoSwap)
      sym_bind_regs rbA
      exact Reaches.mono_pre (by sep_perm)
        (hAtA4 rbA rfl rfl rfl hx20L hx21L hx22L rfl
          (by dsimp only [rbA]; rw [truncate32_zext64, hX24]) rfl
          (by dsimp only [rbA]; rw [truncate32_zext64, hX26]) hx27L
          (by dsimp only [rbA]; rw [truncate32_zext64, hX28])
          (by dsimp only [rbA]; simp only [moReadU32, moRev32, hSwF, Bool.false_eq_true, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
          (by dsimp only [rbA]; simp only [moReadU32, moRev32, hSwF, Bool.false_eq_true, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
    · have hSwT : swapped = true := by
        rw [← hx22L]; exact bne_iff_ne.mpr (by simpa using hNoSwap)
      sym_steps 3
      sym_bind_regs rbA
      exact Reaches.mono_pre (by sep_perm)
        (hAtA4 rbA rfl rfl rfl hx20L hx21L hx22L rfl
          (by dsimp only [rbA]; rw [truncate32_zext64, hX24]) rfl
          (by dsimp only [rbA]; rw [truncate32_zext64, hX26]) hx27L
          (by dsimp only [rbA]; rw [truncate32_zext64, hX28])
          (by dsimp only [rbA]; simp only [moReadU32, moRev32, hSwT, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
          (by dsimp only [rbA]; simp only [moReadU32, moRev32, hSwT, ↓reduceIte, moU32At, truncate32_zext64, readSlice_take4])
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
            d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })

private theorem moLookupPure_fail (bs key : List (BitVec 8))
    (swapped : Bool) (n origoff transoff : BitVec 32)
    (hHdr : moHeaderFields bs = (swapped, n, origoff, transoff))
    (hFail : ¬ (n.toNat < bs.length / 4 ∧ origoff.toNat < bs.length - (n <<< 2).toNat ∧
        transoff.toNat < bs.length - (n <<< 2).toNat ∧ ((transoff ||| origoff) &&& 3#32) = 0#32)) :
    moLookupPure bs key = none := by
  unfold moLookupPure; rw [hHdr]; simp only [hFail, ↓reduceIte]

private theorem match_option_ite (p : BitVec 64) (cond : Prop) [Decidable cond] (off : Nat) :
    (match (if cond then (none : Option Nat) else some off) with
      | some o => p + BitVec.ofNat 64 o
      | none => 0#64) = (if cond then 0#64 else p + BitVec.ofNat 64 off) := by
  by_cases h : cond <;> simp [h]

private theorem match_option_bind (p : BitVec 64) (o : Option Nat)
    (f : Nat → Option Nat) (g : Nat → BitVec 64)
    (h : ∀ mid, (match f mid with | some off => p + BitVec.ofNat 64 off | none => 0#64) = g mid) :
    (match (match o with | none => none | some mid => f mid) with
      | some off => p + BitVec.ofNat 64 off
      | none => 0#64) =
    (match o with | none => 0#64 | some mid => g mid) := by
  cases o with
  | none => rfl
  | some mid => exact h mid

private theorem moLookupPure_pass_addr (p : BitVec 64) (bs key : List (BitVec 8))
    (swapped : Bool) (n origoff transoff : BitVec 32)
    (hHdr : moHeaderFields bs = (swapped, n, origoff, transoff))
    (hOk1 : n.toNat < bs.length / 4)
    (hOk2 : origoff.toNat < bs.length - (n <<< 2).toNat)
    (hOk3 : transoff.toNat < bs.length - (n <<< 2).toNat)
    (hOk4 : ((transoff ||| origoff) &&& 3#32) = 0#32) :
    (match moLookupPure bs key with
      | some off => p + BitVec.ofNat 64 off
      | none => 0#64) =
    (match moSearchLoop swapped bs origoff.toNat key 0 n.toNat with
      | none => 0#64
      | some mid =>
        let tOff := transoff.toNat + 8 * mid
        let tLen := (moReadU32 swapped bs tOff).toNat
        let tStrOff := (moReadU32 swapped bs (tOff + 4)).toNat
        if bs.length ≤ tStrOff ∨ bs.length - tStrOff ≤ tLen ∨ bs.getD (tStrOff + tLen) 1#8 ≠ 0#8 then
          0#64
        else p + BitVec.ofNat 64 tStrOff) := by
  have hUnf : moLookupPure bs key =
      match moSearchLoop swapped bs origoff.toNat key 0 n.toNat with
      | none => none
      | some mid =>
        let tOff := transoff.toNat + 8 * mid
        let tLen := (moReadU32 swapped bs tOff).toNat
        let tStrOff := (moReadU32 swapped bs (tOff + 4)).toNat
        if bs.length ≤ tStrOff ∨ bs.length - tStrOff ≤ tLen ∨ bs.getD (tStrOff + tLen) 1#8 ≠ 0#8 then
          none
        else some tStrOff := by
    unfold moLookupPure; rw [hHdr]; simp only [hOk1, hOk2, hOk3, hOk4, and_self, ↓reduceIte]
  rw [hUnf]
  exact match_option_bind p _ _ _ fun mid => match_option_ite p _ _

private theorem mo_lookup_header_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrcmp : SepProp} [SepPersistent ctxStrcmp]
    (hVen : pl.veneerAt mo_lookupAtom.id 0xcc = none)
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxStrcmp (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2))
    (p s : BitVec 64) (dqP dqS : Dfrac) (bs key tailS : List (BitVec 8))
    (swapped : Bool) (n origoff transoff : BitVec 32)
    (hHdr : moHeaderFields bs = (swapped, n, origoff, transoff))
    (hbd : p.toNat + bs.length ≤ 2 ^ 64) (hSize64 : bs.length ≤ 2 ^ 32)
    (hWfPass : moHeaderChecksPass bs →
      1 ≤ n.toNat ∧
      origoff.toNat + 8 * n.toNat ≤ bs.length ∧
      transoff.toNat + 8 * n.toNat ≤ bs.length ∧
      origoff.toNat + 8 * n.toNat < 2 ^ 32 ∧
      transoff.toNat + 8 * n.toNat < 2 ^ 32)
    (rb0 rbH : MachineRegs) (cap : Nat)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x70 ≤ rb0.sp.toNat) (hsp_bd : 0x70 ≤ cap)
    (hspH : rbH.sp = rb0.sp - 0x70#64)
    (hx19H : rbH.x19 = p)
    (hx20H : BitVec.truncate 32 rbH.x20 = n)
    (hx22H : (BitVec.truncate 32 rbH.x22 != 0#32) = swapped)
    (hx23H : rbH.x23 = s)
    (hx25H : rbH.x25 = BitVec.ofNat 64 bs.length)
    (hx27H : BitVec.truncate 32 rbH.x27 = origoff)
    (hcsH : CalleeSavedPreserved rb0 { rbH with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
      x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp }) :
    Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0x58#64)
      (CodeAtomLoaded mo_lookupAtom pl ∗ ctxStrcmp ∗ regsOwn rbH ∗
        StackBelow (rb0.sp - 0x70#64) (cap - 0x70) ∗
        ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
        ptsToUninit (rb0.sp - 0x10#64) 12 ∗
        ptsTo (rb0.sp - 0x04#64) .full (leBytes32 transoff) ∗
        ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = match moLookupPure bs key with
            | some off => p + BitVec.ofNat 64 off
            | none => 0#64⌝ ∗
          ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS := by
  have hPack : ∀ (retVal : BitVec 64) (pc' : BitVec 64),
      (⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp ((cap - 0x70) + 0x70) ∗
        ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ emp) ⊢
      (⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        ⌜rb'.x0 = retVal⌝ ∗ ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS) := by
    intro retVal pc'
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' => ?_)
    rw [show (cap - 0x70) + 0x70 = cap by omega]
    refine pure_sepConj_elim_left fun ⟨h1, h2⟩ => ?_
    refine (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro h1)
      (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro h2) (Entails.refl _))))).trans
      (by sep_frame)
  have hLenShift : (BitVec.ofNat 64 bs.length >>> 2) = BitVec.ofNat 64 (bs.length / 4) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show bs.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show bs.length / 4 < 2 ^ 64 by omega)]
  have hNullExit : ∀ (rbN : MachineRegs),
      rbN.sp = rb0.sp - 0x70#64 →
      CalleeSavedPreserved rb0 { rbN with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
        x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
      Reaches onExit (pl.atomAddr mo_lookupAtom.id + 0x160#64)
        (CodeAtomLoaded mo_lookupAtom pl ∗ regsOwn rbN ∗
          StackBelow (rb0.sp - 0x70#64) (cap - 0x70) ∗
          ptsTo (rb0.sp - 0x70#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 0x50#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (rb0.sp - 0x40#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
          ptsToUninit (rb0.sp - 0x10#64) 16 ∗
          ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ ctxStrcmp)
        fun pc' =>
          ⌜pc' = rb0.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            ⌜rb'.x0 = 0#64⌝ ∗ ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS := by
    intro rbN hspN hcsN
    exact Reaches.mono_pre (by sep_frame)
      (Reaches.mono_post (hPack 0#64)
      (mo_lookup_null_ok onExit pl rb0 rbN hsp0 hsp_le hspN hcsN (cap - 0x70)
        (ptsTo p dqP bs ∗ cstrPtsTo s dqS key tailS ∗ emp)))
  have hrbH : rbH = { rbH with x19 := p, x23 := s, x25 := BitVec.ofNat 64 bs.length, sp := rb0.sp - 0x70#64 } := by
    cases rbH; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19H, hx23H, hx25H, hspH⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbH))
  sym_steps 2
  sym_branch hFail1
  · have hNot1 : ¬ (n.toNat < bs.length / 4) := by
      have h1 : (BitVec.ofNat 64 bs.length >>> 2) ≤ BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x20) := by
        simp only [ubfm_beq_self, ↓reduceIte] at hFail1; exact of_decide_eq_true hFail1
      rw [hx20H, hLenShift] at h1
      have h3 := (u64_le_zext32_iff (by omega) n).mp h1; omega
    rw [moLookupPure_fail bs key swapped n origoff transoff hHdr (fun ⟨h, _⟩ => hNot1 h)]
    stack_frame join (rb0.sp - 0x10#64)
    sym_bind_regs rbN
    exact Reaches.mono_pre (by sep_perm) (hNullExit rbN rfl
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
        d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
  · have hOk1 : n.toNat < bs.length / 4 := by
      have h1 : ¬ ((BitVec.ofNat 64 bs.length >>> 2) ≤ BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x20)) := by
        simp only [ubfm_beq_self, ↓reduceIte] at hFail1; exact of_decide_eq_false hFail1
      rw [hx20H, hLenShift] at h1
      have h3 := mt (u64_le_zext32_iff (by omega) n).mpr h1; omega
    have hNShiftLt : (n <<< 2).toNat < bs.length := by
      have h1 : (n <<< 2).toNat = (n.toNat * 4) % 2 ^ 32 := by simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      have h2 : (n.toNat * 4) % 2 ^ 32 ≤ n.toNat * 4 := Nat.mod_le _ _
      omega
    sym_steps 3
    sym_branch hFail2
    · have hNot2 : ¬ (origoff.toNat < bs.length - (n <<< 2).toNat) := by
        simp only [ubfm_beq_self, decide_true, Bool.and_self, ↓reduceIte, truncate32_zext64, truncate32_zext64_shl2] at hFail2
        have h1 : BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x20 <<< 2) ≤
            BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x27) := of_decide_eq_true hFail2
        rw [hx20H, hx27H] at h1
        have h2 := (u64_sub_le_zext32_iff (by omega) (n <<< 2) origoff hNShiftLt).mp h1; omega
      rw [moLookupPure_fail bs key swapped n origoff transoff hHdr (fun ⟨_, h, _⟩ => hNot2 h)]
      stack_frame join (rb0.sp - 0x10#64)
      sym_bind_regs rbN
      exact Reaches.mono_pre (by sep_perm) (hNullExit rbN rfl
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
          d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
    · have hOk2 : origoff.toNat < bs.length - (n <<< 2).toNat := by
        simp only [ubfm_beq_self, decide_true, Bool.and_self, ↓reduceIte, truncate32_zext64, truncate32_zext64_shl2] at hFail2
        have h1 : ¬ (BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x20 <<< 2) ≤
            BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x27)) := of_decide_eq_false hFail2
        rw [hx20H, hx27H] at h1
        have h2 := mt (u64_sub_le_zext32_iff (by omega) (n <<< 2) origoff hNShiftLt).mpr h1; omega
      sym_steps 2
      sym_branch hFail3
      · have hNot3 : ¬ (transoff.toNat < bs.length - (n <<< 2).toNat) := by
          simp only [ubfm_beq_self, decide_true, Bool.and_self, ↓reduceIte, truncate32_zext64, truncate32_zext64_shl2] at hFail3
          have h1 : BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x20 <<< 2) ≤
              BitVec.zeroExtend 64 transoff := of_decide_eq_true hFail3
          rw [hx20H] at h1
          have h2 := (u64_sub_le_zext32_iff (by omega) (n <<< 2) transoff hNShiftLt).mp h1; omega
        rw [moLookupPure_fail bs key swapped n origoff transoff hHdr (fun ⟨_, _, h, _⟩ => hNot3 h)]
        stack_frame join (rb0.sp - 0x10#64)
        sym_bind_regs rbN
        exact Reaches.mono_pre (by sep_perm) (hNullExit rbN rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
            d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
      · have hOk3 : transoff.toNat < bs.length - (n <<< 2).toNat := by
          simp only [ubfm_beq_self, decide_true, Bool.and_self, ↓reduceIte, truncate32_zext64, truncate32_zext64_shl2] at hFail3
          have h1 : ¬ (BitVec.ofNat 64 bs.length - BitVec.zeroExtend 64 (BitVec.truncate 32 rbH.x20 <<< 2) ≤
              BitVec.zeroExtend 64 transoff) := of_decide_eq_false hFail3
          rw [hx20H] at h1
          have h2 := mt (u64_sub_le_zext32_iff (by omega) (n <<< 2) transoff hNShiftLt).mpr h1; omega
        sym_steps 2
        sym_branch hFail4
        · have hNot4 : ((transoff ||| origoff) &&& 3#32) ≠ 0#32 := by
            have h1 : ((transoff ||| BitVec.truncate 32 rbH.x27) &&& 3#32) ≠ 0#32 := by simpa using hFail4
            rw [hx27H] at h1; exact h1
          rw [moLookupPure_fail bs key swapped n origoff transoff hHdr (fun ⟨_, _, _, h⟩ => hNot4 h)]
          stack_frame join (rb0.sp - 0x10#64)
          sym_bind_regs rbN
          exact Reaches.mono_pre (by sep_perm) (hNullExit rbN rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
              d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq })
        · have hOk4 : ((transoff ||| origoff) &&& 3#32) = 0#32 := by
            have h1 : ((transoff ||| BitVec.truncate 32 rbH.x27) &&& 3#32) = 0#32 := by simpa using hFail4
            rw [hx27H] at h1; exact h1
          have hOrigAlign : (origoff &&& 3#32) = 0#32 := or_and3_eq_zero_right transoff origoff hOk4
          have hTransAlign : (transoff &&& 3#32) = 0#32 := or_and3_eq_zero_left transoff origoff hOk4
          have hPass : moHeaderChecksPass bs := by
            unfold moHeaderChecksPass; rw [hHdr]
            exact ⟨hOk1, hOk2, hOk3, hOk4⟩
          have ⟨hn1, hOBd, hTBd, hO32, hT32⟩ := hWfPass hPass
          sym_steps 2
          sym_bind_regs rbL
          rw [moLookupPure_pass_addr p bs key swapped n origoff transoff hHdr hOk1 hOk2 hOk3 hOk4]
          exact Reaches.mono_pre (by sep_frame)
            (Reaches.mono_post (hPack _)
            (mo_lookup_loop_ok onExit pl hVen hStrcmp p s dqP dqS bs key tailS
              swapped origoff transoff hbd hSize64 hOrigAlign hTransAlign
              rb0 hsp0 hsp_le (cap - 0x70) emp n.toNat 0 hn1 (by omega) (by omega) (by omega) (by omega)
              rbL rfl rfl (by dsimp only [rbL]; rw [hx20H, BitVec.ofNat_toNat]; rfl)
              (by dsimp only [rbL]; simpa [truncate32_zext64] using hFail4) hx22H rfl rfl
              (by dsimp only [rbL]; simp only [ubfm_beq_self, ↓reduceIte, truncate32_zext64, truncate32_zext64_ushr2, hx27H])
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hcsH.d8_eq, d9_eq := hcsH.d9_eq, d10_eq := hcsH.d10_eq, d11_eq := hcsH.d11_eq,
                d12_eq := hcsH.d12_eq, d13_eq := hcsH.d13_eq, d14_eq := hcsH.d14_eq, d15_eq := hcsH.d15_eq }))

private theorem mo_lookup_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxStrcmp : SepProp} [SepPersistent ctxStrcmp]
    (hPl : MoLookupPlacement pl)
    (p s : BitVec 64) (dqP dqS : Dfrac) (bs key tailS : List (BitVec 8))
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxStrcmp (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2)) :
    AbiCallOk onExit (pl.symAddr "__mo_lookup") (moLookupCodeCtx pl ∗ ctxStrcmp)
      (moLookupSpec p s dqP dqS bs key tailS) := by
  have ⟨hSym, hVen⟩ := hPl
  intro rb0 cap hsp0 hsp_bd
  dsimp only [moLookupSpec] at hsp_bd ⊢
  sym_open_inv as ⟨hx0, hx1, hx2, hbd, hWf⟩
  have ⟨hLen20, hSize64, hWfPass⟩ := hWf
  rw [hSym]; unfold moLookupCodeCtx
  sym_stack_alloc 0x70
  have hsp_le : 0x70 ≤ rb0.sp.toNat := by omega
  stack_frame split (rb0.sp - 0x70#64) [16, 16, 16, 16, 16, 16, 12, 4]
  have hrb0 : rb0 = { rb0 with x0 := p, x1 := BitVec.ofNat 64 bs.length, x2 := s } := by
    cases rb0; simp only [MachineRegs.mk.injEq, and_true]; exact ⟨hx0, hx1, hx2⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrb0))
  sym_steps 12
  -- Load magic at `p + 0`, `(n, origoff)` at `p + 8`, `transoff` at `p + 16`
  sep_apply (ptsTo_focus_slice 0 4 (by omega) hbd)
  sym_open_inv as ⟨R0, hR0⟩
  have hp0 : p + BitVec.ofNat 64 0 = p := by bv_omega
  sep_apply (Entails.of_eq (congrArg (fun a => ptsTo a dqP ((bs.drop 0).take 4)) hp0))
  sym_steps 1
  sep_apply (Entails.of_eq (congrArg (fun a => ptsTo a dqP ((bs.drop 0).take 4)) hp0.symm))
  sep_apply hR0
  sep_apply (ptsTo_focus_slice 8 8 (by omega) hbd)
  sym_open_inv as ⟨R8, hR8⟩
  sym_steps 2
  sep_apply hR8
  sep_apply (ptsTo_focus_slice 16 4 (by omega) hbd)
  sym_open_inv as ⟨R16, hR16⟩
  sym_steps 2
  sep_apply hR16
  generalize hHdr : moHeaderFields bs = hdr
  rcases hdr with ⟨swapped, n, origoff, transoff⟩
  have hWfPass' : moHeaderChecksPass bs →
      1 ≤ n.toNat ∧ origoff.toNat + 8 * n.toNat ≤ bs.length ∧
      transoff.toNat + 8 * n.toNat ≤ bs.length ∧
      origoff.toNat + 8 * n.toNat < 2 ^ 32 ∧ transoff.toNat + 8 * n.toNat < 2 ^ 32 := by
    intro hP; have h := hWfPass hP; rwa [hHdr] at h
  have hHdrParts := hHdr
  unfold moHeaderFields at hHdrParts
  simp only [Prod.mk.injEq] at hHdrParts
  obtain ⟨hSwDef, hNDef, hOrigDef, hTransDef⟩ := hHdrParts
  have hSp16 : rb0.sp - 0x70#64 + 16#64 = rb0.sp - 0x60#64 := by bv_omega
  have hSp32 : rb0.sp - 0x70#64 + 32#64 = rb0.sp - 0x50#64 := by bv_omega
  have hSp48 : rb0.sp - 0x70#64 + 48#64 = rb0.sp - 0x40#64 := by bv_omega
  have hSp64 : rb0.sp - 0x70#64 + 64#64 = rb0.sp - 0x30#64 := by bv_omega
  have hSp80 : rb0.sp - 0x70#64 + 80#64 = rb0.sp - 0x20#64 := by bv_omega
  have hSp96 : rb0.sp - 0x70#64 + 96#64 = rb0.sp - 0x10#64 := by bv_omega
  have hSp108 : rb0.sp - 0x70#64 + 108#64 = rb0.sp - 0x04#64 := by bv_omega
  sym_branch hEqMagic
  · have hMagic0 : moU32At bs 0 + 0x6afbed22#32 = 0#32 := by
      have h1 : word32OfBytesLE (readSlice ((bs.drop 0).take 4) 0 4) 0 + 0x6afbed22#32 = 0#32 := by
        simpa [truncate32_zext64] using hEqMagic
      rw [readSlice_take4] at h1; exact h1
    have hSwF : swapped = false := by rw [← hSwDef]; exact bne_eq_false_iff_eq.mpr hMagic0
    have hNF : n = moU32At bs 8 := by
      rw [← hNDef]; simp only [moRev32, show (moU32At bs 0 + 0x6afbed22#32 != 0#32) = false from bne_eq_false_iff_eq.mpr hMagic0, Bool.false_eq_true, ↓reduceIte]
    have hOrigF : origoff = moU32At bs 12 := by
      rw [← hOrigDef]; simp only [moRev32, show (moU32At bs 0 + 0x6afbed22#32 != 0#32) = false from bne_eq_false_iff_eq.mpr hMagic0, Bool.false_eq_true, ↓reduceIte]
    have hTransF : transoff = moU32At bs 16 := by
      rw [← hTransDef]; simp only [moRev32, show (moU32At bs 0 + 0x6afbed22#32 != 0#32) = false from bne_eq_false_iff_eq.mpr hMagic0, Bool.false_eq_true, ↓reduceIte]
    sym_bind_regs rbH
    have hTransBytes : word32OfBytesLE (readSlice ((bs.drop 16).take 4) 0 4) 0 = transoff := by
      rw [readSlice_take4, hTransF]; rfl
    exact Reaches.mono_pre (by rw [hSp16, hSp32, hSp48, hSp64, hSp80, hSp96, hSp108, hTransBytes]; sep_perm)
      (mo_lookup_header_ok onExit pl hVen hStrcmp p s dqP dqS bs key tailS
        swapped n origoff transoff hHdr hbd hSize64 hWfPass' rb0 rbH cap hsp0 hsp_le hsp_bd rfl rfl
        (by dsimp only [rbH]; rw [hNF, truncate32_zext64, readSlice_take8_0]; rfl)
        (by dsimp only [rbH]; rw [hSwF]; exact bne_eq_false_iff_eq.mpr (by simpa using hEqMagic))
        rfl rfl
        (by dsimp only [rbH]; rw [hOrigF, truncate32_zext64, readSlice_take8_4]; rfl)
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
          d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })
  · have hMagicNe0 : moU32At bs 0 + 0x6afbed22#32 ≠ 0#32 := by
      have h1 : word32OfBytesLE (readSlice ((bs.drop 0).take 4) 0 4) 0 + 0x6afbed22#32 ≠ 0#32 := by
        simpa [truncate32_zext64] using hEqMagic
      rw [readSlice_take4] at h1; exact h1
    have hSwT : swapped = true := by rw [← hSwDef]; exact bne_iff_ne.mpr hMagicNe0
    have hNT : n = BitVec.truncate 32 (Arm64.rev32_64 (BitVec.zeroExtend 64 (moU32At bs 8))) := by
      rw [← hNDef]; simp only [moRev32, show (moU32At bs 0 + 0x6afbed22#32 != 0#32) = true from bne_iff_ne.mpr hMagicNe0, ↓reduceIte]
    have hOrigT : origoff = BitVec.truncate 32 (Arm64.rev32_64 (BitVec.zeroExtend 64 (moU32At bs 12))) := by
      rw [← hOrigDef]; simp only [moRev32, show (moU32At bs 0 + 0x6afbed22#32 != 0#32) = true from bne_iff_ne.mpr hMagicNe0, ↓reduceIte]
    have hTransT : transoff = BitVec.truncate 32 (Arm64.rev32_64 (BitVec.zeroExtend 64 (moU32At bs 16))) := by
      rw [← hTransDef]; simp only [moRev32, show (moU32At bs 0 + 0x6afbed22#32 != 0#32) = true from bne_iff_ne.mpr hMagicNe0, ↓reduceIte]
    sym_steps 4
    sym_bind_regs rbH
    have hTransBytes : BitVec.truncate 32 (Arm64.rev32_64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice ((bs.drop 16).take 4) 0 4) 0))) = transoff := by
      rw [readSlice_take4, hTransT]; rfl
    exact Reaches.mono_pre (by rw [hSp16, hSp32, hSp48, hSp64, hSp80, hSp96, hSp108, hTransBytes]; sep_perm)
      (mo_lookup_header_ok onExit pl hVen hStrcmp p s dqP dqS bs key tailS
        swapped n origoff transoff hHdr hbd hSize64 hWfPass' rb0 rbH cap hsp0 hsp_le hsp_bd rfl rfl
        (by dsimp only [rbH]; rw [hNT, truncate32_zext64, readSlice_take8_0]; rfl)
        (by dsimp only [rbH]; rw [hSwT]; exact bne_iff_ne.mpr (by simpa using hEqMagic))
        rfl rfl
        (by dsimp only [rbH]; rw [hOrigT, truncate32_zext64, readSlice_take8_4]; rfl)
        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
          d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })

public section

/-- Construct the verified `MoLookupIface` for musl's `__mo_lookup`. -/
def mkMoLookupIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : MoLookupPlacement pl) : MoLookupIface onExit pl where
  Ctx := moLookupCodeCtx pl
  mo_lookup_ok p s dqP dqS bs key tailS hStrcmp :=
    mo_lookup_abi_ok onExit pl hPl p s dqP dqS bs key tailS hStrcmp

@[fn_spec "__mo_lookup"]
theorem mo_lookup_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxStrcmp : SepProp} [SepPersistent ctxStrcmp]
    (hPl : MoLookupPlacement pl)
    (p s : BitVec 64) (dqP dqS : Dfrac) (bs key tailS : List (BitVec 8))
    (hStrcmp : ∀ p1 p2 dq1 dq2 s1 s2 t1 t2,
      AbiCallOk onExit (pl.symAddr "strcmp") ctxStrcmp (strcmpSpec p1 p2 dq1 dq2 s1 s2 t1 t2)) :
    AbiCallOk onExit (pl.symAddr "__mo_lookup") (moLookupCodeCtx pl ∗ ctxStrcmp)
      (moLookupSpec p s dqP dqS bs key tailS) :=
  mo_lookup_abi_ok onExit pl hPl p s dqP dqS bs key tailS hStrcmp

end

end VerifiedLibraries.MuslRust
