/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

/-!
# Musl `scanexp` Machine Proof

Verifies musl's static `scanexp(FILE *f, int pok)` (`scanexpAtom`, 128 insns, 48B stack)
from `src/internal/floatscan.c` on any string-backed `FILE` whose unread buffer `bs`
does not hit `f->shend` and contains a terminating non-digit byte (such as NUL `0#8`)
after any optional leading `'+'`/`'-'`.
-/

namespace VerifiedLibraries.MuslRust

public section

/-- Address of musl's static `scanexp` helper atom. -/
@[expose] def scanexpAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr scanexpAtom.id

/-- Pure ASCII digit test (`'0' ≤ b ≤ '9'`). -/
@[expose] def isAsciiDigitByte (b : BitVec 8) : Bool :=
  decide ((b - 0x30#8).toNat ≤ 9)

/-- Pure decimal exponent digit accumulator matching `scanexp`'s 3 loops:
    accumulates `10 * acc + d` while `acc ≤ 92233720368547757` (`LLONG_MAX / 100 - 1`),
    then drains remaining decimal digits without modifying `acc`.
    Returns `(finalAcc, digitsConsumed)`. -/
@[expose] def scanexpAccum (acc : Nat) : List (BitVec 8) → Nat × Nat
  | [] => (acc, 0)
  | b :: rest =>
    if isAsciiDigitByte b then
      let d := (b - 0x30#8).toNat
      let acc' := if acc ≤ 92233720368547757 then 10 * acc + d else acc
      let (res, cnt) := scanexpAccum acc' rest
      (res, cnt + 1)
    else
      (acc, 0)

/-- Pure model of `scanexp(f, pok)` over unread buffer bytes `bs`.
    Returns `(returnValue, bytesConsumedFromRpos)`. -/
@[expose] def scanexpPure (bs : List (BitVec 8)) (pok : BitVec 32) : BitVec 64 × Nat :=
  match bs with
  | [] => (0x8000000000000000#64, 0)
  | b0 :: rest =>
    if b0 = 0x2b#8 ∨ b0 = 0x2d#8 then
      let neg := b0 == 0x2d#8
      match rest with
      | [] => (0x8000000000000000#64, if pok = 0#32 then 1 else 0)
      | b1 :: rest' =>
        if isAsciiDigitByte b1 then
          let (acc, cnt) := scanexpAccum 0 (b1 :: rest')
          (if neg then -BitVec.ofNat 64 acc else BitVec.ofNat 64 acc, 1 + cnt)
        else
          (0x8000000000000000#64, if pok = 0#32 then 1 else 0)
    else if isAsciiDigitByte b0 then
      let (acc, cnt) := scanexpAccum 0 (b0 :: rest)
      (BitVec.ofNat 64 acc, cnt)
    else
      (0x8000000000000000#64, 0)

/-- Buffer termination side-condition guaranteeing `scanexp` stays strictly inside `bs`
    without invoking `__shgetc`: there is a non-digit byte in `bs` (and if `bs` starts
    with `'+'` or `'-'`, a non-digit byte strictly after the sign). -/
@[expose] def ScanexpHasStop (bs : List (BitVec 8)) : Prop :=
  match bs with
  | [] => False
  | b0 :: rest =>
    if b0 = 0x2b#8 ∨ b0 = 0x2d#8 then
      ∃ b ∈ rest, isAsciiDigitByte b = false
    else
      ∃ b ∈ (b0 :: rest), isAsciiDigitByte b = false

/-- Specification of `scanexp(f, pok)` on a string-backed `FILE` with non-negative `shlim`
    (`shlim.msb = false`), unread buffer `bs` at `rpos` satisfying `ScanexpHasStop bs`,
    and `shend` strictly disjoint from all addresses in `rpos .. rpos + bs.length - 1`. -/
@[expose] def scanexpSpec (f rpos shend shlim : BitVec 64) (pok : BitVec 32)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8)) : AbiSpec :=
  let (retVal, consumed) := scanexpPure bs pok
  { stackNeed := 48,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = pok ∧
        shlim.msb = false ∧ ScanexpHasStop bs ∧
        rpos.toNat + bs.length ≤ 2 ^ 64 ∧
        (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos) ∗
      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
      ptsTo rpos dqBuf bs,
    post := fun _ rb' =>
      ⌜rb'.x0 = retVal⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 consumed)) ∗
      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
      ptsTo rpos dqBuf bs }

/-- Persistent code context for `scanexp`. -/
@[expose] def scanExpCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded scanexpAtom pl

instance instSepPersistentScanExpCodeCtx (pl : LinkPlacement) :
    SepPersistent (scanExpCodeCtx pl) := by
  unfold scanExpCodeCtx; infer_instance

/-- Existential interface bundle for `scanexp`. -/
structure ScanExpIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  scanexp_ok : ∀ (f rpos shend shlim : BitVec 64) (pok : BitVec 32)
      (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8)),
    AbiCallOk onExit (scanexpAddr pl) Ctx
      (scanexpSpec f rpos shend shlim pok dqBuf dqShend dqShlim bs)

attribute [instance] ScanExpIface.isPers

end

/-! ## 2. Pure Bit-Vector & Buffer Helpers -/

private theorem leBytes64_pair_len_se (a b : BitVec 64) :
    (leBytes64 a ++ leBytes64 b).length = 16 := by
  simp [AtomSep.Pure.leBytes64_length]

private theorem word64_pair_lo (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  rw [htake]
  exact word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

private theorem word64_pair_hi (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  rw [htake, word64OfBytesLE_append_leBytes64_eight a (leBytes64 b),
    AtomSep.Pure.word64OfBytesLE_leBytes64]

private theorem sign_mask_eq (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - BitVec.truncate 32 43#64) &&&
      18446744065119617021#64) =
    BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 b - 0x2b#32) &&& 0xfffffffd#32) := by
  revert b; decide

private theorem digit_toNat_eq (b : BitVec 8) (hd : isAsciiDigitByte b = true) :
    48 ≤ b.toNat ∧ b.toNat ≤ 57 ∧ (b - 0x30#8).toNat = b.toNat - 48 := by
  unfold isAsciiDigitByte at hd
  have h := of_decide_eq_true hd
  bv_omega

private theorem sxtw_of_small_u32 (x : BitVec 64) (n : Nat)
    (h32 : BitVec.truncate 32 x = BitVec.ofNat 32 n) (hn : n < 2 ^ 31) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 n := by
  have hmod : x.toNat % 2 ^ 32 = n := by bv_omega
  have hbit : x.getLsbD 31 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega)]
    change (x.toNat.testBit 31) = false
    rw [Nat.testBit_eq_decide_div_mod_eq]
    apply decide_eq_false
    have hdiv : x.toNat / 2 ^ 31 % 2 = (x.toNat % 2 ^ 32) / 2 ^ 31 := by omega
    rw [hdiv, hmod]; omega
  rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hmask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
  rw [hmask, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod, hmod, Nat.mod_eq_of_lt (by omega)]

private theorem ptsTo_read_byte_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      sepExists fun R =>
        ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
        ⌜(ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗ R) ⊢ ptsTo base dq bs⌝ ∗ R := by
  have hlen1 : (bs.take i).length = i := by simp; omega
  have hDrop : bs.drop i = [bs[i]] ++ bs.drop (i + 1) := by
    rw [List.drop_eq_getElem_cons hi]; rfl
  have hSplit1 : ptsTo base dq bs ⊢
      ptsTo base dq (bs.take i) ∗ ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i) := by
    have h := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take i) (bs2 := bs.drop i)
      (by simp; omega)
    rw [List.take_append_drop, hlen1] at h
    exact Entails.of_eq h
  have hSplit2 : ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i) ⊢
      ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
      ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1)) := by
    rw [hDrop]
    have h := ptsTo_append (addr := base + BitVec.ofNat 64 i) (dq := dq)
      (bs1 := [bs[i]]) (bs2 := bs.drop (i + 1)) (by simp; omega)
    exact Entails.of_eq (by simpa using h)
  have hBack : (ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
      (ptsTo base dq (bs.take i) ∗ ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1)))) ⊢
      ptsTo base dq bs := by
    have hM2 : (ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗
        ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1))) ⊢
        ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i) := by
      rw [hDrop]
      have h := ptsTo_append (addr := base + BitVec.ofNat 64 i) (dq := dq)
        (bs1 := [bs[i]]) (bs2 := bs.drop (i + 1)) (by simp; omega)
      exact Entails.of_eq (by simpa using h.symm)
    have hM1 : (ptsTo base dq (bs.take i) ∗
        ptsTo (base + BitVec.ofNat 64 i) dq (bs.drop i)) ⊢ ptsTo base dq bs := by
      have h := ptsTo_append (addr := base) (dq := dq) (bs1 := bs.take i) (bs2 := bs.drop i)
        (by simp; omega)
      rw [List.take_append_drop, hlen1] at h
      exact Entails.of_eq h.symm
    exact Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono (Entails.refl _) hM2) hM1)
  refine Entails.trans hSplit1 ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) hSplit2) ?_
  refine Entails.trans ?_ (sepExists_intro _ (ptsTo base dq (bs.take i) ∗
    ptsTo (base + BitVec.ofNat 64 i + 1#64) dq (bs.drop (i + 1))))
  refine Entails.trans (by sep_perm : _ ⊢
      ptsTo (base + BitVec.ofNat 64 i) dq [bs[i]] ∗ emp ∗ _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (pure_intro hBack) (Entails.refl _)))

private theorem isDigit_iff_sub32 (b : BitVec 8) :
    isAsciiDigitByte b = true ↔
      (BitVec.zeroExtend 32 b - 0x30#32 ≤ 9#32) := by
  unfold isAsciiDigitByte
  simp only [decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega

private theorem sign_tst_iff (b : BitVec 8) :
    ((BitVec.zeroExtend 32 b - 0x2b#32) &&& 0xfffffffd#32 = 0#32) ↔
      (b = 0x2b#8 ∨ b = 0x2d#8) := by
  revert b; decide

private theorem scanexpAccum_cons_digit (acc : Nat) (b : BitVec 8) (rest : List (BitVec 8))
    (hd : isAsciiDigitByte b = true) :
    scanexpAccum acc (b :: rest) =
      let acc' := if acc ≤ 92233720368547757 then 10 * acc + (b - 0x30#8).toNat else acc
      let (res, cnt) := scanexpAccum acc' rest
      (res, cnt + 1) := by
  simp only [scanexpAccum, hd, ↓reduceIte]

private theorem scanexpAccum_cons_nondigit (acc : Nat) (b : BitVec 8) (rest : List (BitVec 8))
    (hd : isAsciiDigitByte b = false) :
    scanexpAccum acc (b :: rest) = (acc, 0) := by
  simp only [scanexpAccum, hd, Bool.false_eq_true, ↓reduceIte]

private theorem scanexpAccum_gt_limit (acc : Nat) (hgt : 92233720368547757 < acc) :
    ∀ (l : List (BitVec 8)), (scanexpAccum acc l).1 = acc
  | [] => rfl
  | b :: rest => by
    cases hd : isAsciiDigitByte b
    · simp [scanexpAccum, hd]
    · simp only [scanexpAccum, hd, ↓reduceIte]
      have hnot : ¬ acc ≤ 92233720368547757 := by omega
      simp only [hnot, ↓reduceIte]
      exact scanexpAccum_gt_limit acc hgt rest

private theorem exists_nondigit_drop (bs : List (BitVec 8)) (i : Nat)
    (hi : i ≤ bs.length)
    (hStop : ∃ b ∈ bs.drop i, isAsciiDigitByte b = false) :
    i < bs.length := by
  by_cases h : i < bs.length
  · exact h
  · have hnil : bs.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at hStop
    rcases hStop with ⟨_, hmem, _⟩
    cases hmem

private theorem nondigit_mem_drop_succ (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length)
    (hd : isAsciiDigitByte bs[i] = true)
    (hStop : ∃ b ∈ bs.drop i, isAsciiDigitByte b = false) :
    ∃ b ∈ bs.drop (i + 1), isAsciiDigitByte b = false := by
  rw [List.drop_eq_getElem_cons hi] at hStop
  rcases hStop with ⟨b, hmem, hnd⟩
  rcases List.mem_cons.mp hmem with rfl | hmem'
  · rw [hd] at hnd; cases hnd
  · exact ⟨b, hmem', hnd⟩

/-! ## 3. Epilogue & Three Loop Lemmas -/

private theorem scanexp_epilogue_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rbE : MachineRegs) (retVal : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hspE : rbE.sp = rb0.sp - 0x30#64)
    (hsp_bd : 0x30 ≤ rb0.sp.toNat) (hx19 : rbE.x19 = retVal)
    (hcs : CalleeSavedPreserved rb0 { rbE with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x29 := rb0.x29, sp := rb0.sp })
    (cap : Nat) (P : SepProp) :
    Reaches onExit (pl.atomAddr scanexpAtom.id + 0x1e4#64)
      (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbE ∗
        StackBelow (rb0.sp - 0x30#64) cap ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗ P)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗ P := by
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x30#64, x19 := retVal } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hspE⟩
  rw [hrbE]
  sym_steps 4
  simp only [word64_pair_lo, word64_pair_hi]
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x30#64)
    (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (leBytes64_pair_len_se _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x20#64)
    (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (leBytes64_pair_len_se _ _))
  sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x10#64)
    (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (leBytes64_pair_len_se _ _))
  stack_frame join (rb0.sp - 0x30#64)
  sym_stack_free
  sym_steps 1
  sym_bind_regs rbRet
  refine Reaches.mono_post (fun pc' => by
    refine pure_sepConj_elim_left fun hpc => ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
    refine Entails.trans ?_ (sepExists_intro _ rbRet)
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
      (sepConj_mono (pure_intro ⟨{
        x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
        x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
        x29_eq := rfl, sp_eq := rfl,
        d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
        d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq },
        rfl⟩) (by sep_perm)))
    (Reaches.refl _ _ _)

/-- Epilogue from `+01c8` (`shunget(f)` + conditional negate + jump to `+01e4`). -/
private theorem scanexp_finish_c8_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend shlim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (hshlim : shlim.msb = false)
    (rb0 rbC8 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x30 ≤ rb0.sp.toNat)
    (cap : Nat) (acc : Nat) (neg : Bool) (idx : Nat)
    (hsp : rbC8.sp = rb0.sp - 0x30#64)
    (hx19 : rbC8.x19 = BitVec.ofNat 64 acc)
    (hx20 : BitVec.truncate 32 rbC8.x20 = if neg then 1#32 else 0#32)
    (hx21 : rbC8.x21 = f)
    (hcs : CalleeSavedPreserved rb0 { rbC8 with
      x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
      x29 := rb0.x29, sp := rb0.sp }) :
    Reaches onExit (pl.atomAddr scanexpAtom.id + 0x1c8#64)
      (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbC8 ∗
        StackBelow (rb0.sp - 0x30#64) cap ∗
        ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs)
      fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧
            rb'.x0 = (if neg then -BitVec.ofNat 64 acc else BitVec.ofNat 64 acc)⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs := by
  have hrb : rbC8 = { rbC8 with sp := rb0.sp - 0x30#64, x19 := BitVec.ofNat 64 acc, x21 := f } := by
    cases rbC8; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hx21, hsp⟩
  rw [hrb]
  sym_steps 1
  sym_branch hMsb
  · exfalso
    rw [← BitVec.msb_eq_getLsbD_last] at hMsb
    simp [hshlim] at hMsb
  · sym_steps 5
    have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by bv_omega
    rw [hSub]
    sym_bind_regs rbE
    have hRetEq : rbE.x19 = (if neg then -BitVec.ofNat 64 acc else BitVec.ofNat 64 acc) := by
      dsimp only [rbE]
      rw [hx20]
      cases neg <;> simp
    exact Reaches.mono_pre (by sep_frame)
      (scanexp_epilogue_ok onExit pl rb0 rbE _ hsp0 rfl hsp_bd hRetEq
        { x23_eq := hcs.x23_eq, x24_eq := hcs.x24_eq, x25_eq := hcs.x25_eq,
          x26_eq := hcs.x26_eq, x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq,
          d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq,
          d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq, d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
        cap _)

/-- Loop 3 (`+01a0`): drain remaining decimal digits after `acc > 92233720368547757`
    (or immediately exit to `+01c8` when the current byte `b` is already non-digit). -/
private theorem scanexp_loop3_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend shlim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x30 ≤ rb0.sp.toNat)
    (cap : Nat) (acc : Nat) (neg : Bool) :
    ∀ (rem idx : Nat), idx + rem = bs.length →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        (∃ b ∈ bs.drop idx, isAsciiDigitByte b = false) →
        (isAsciiDigitByte bs[idx] = true → 92233720368547757 < acc) →
        rbL.sp = rb0.sp - 0x30#64 →
        BitVec.truncate 32 rbL.x2 = BitVec.zeroExtend 32 bs[idx] - 0x30#32 →
        rbL.x19 = BitVec.ofNat 64 acc →
        BitVec.truncate 32 rbL.x20 = (if neg then 1#32 else 0#32) →
        rbL.x21 = f →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr scanexpAtom.id + 0x1a0#64)
          (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x30#64) cap ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.x0 = (if neg then -BitVec.ofNat 64 (scanexpAccum acc (bs.drop idx)).1
                          else BitVec.ofNat 64 (scanexpAccum acc (bs.drop idx)).1)⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗
              ptsTo (f + 0x08#64) .full
                (leBytes64 (rpos + BitVec.ofNat 64 (idx + (scanexpAccum acc (bs.drop idx)).2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs := by
  intro rem
  induction rem with
  | zero => intro idx hlen _ hlt; omega
  | succ rem' ih =>
    intro idx hlen rbL hlt hStop hAccGt hspL hx2 hx19 hx20 hx21 hcsL
    have hrbL : rbL = { rbL with sp := rb0.sp - 0x30#64, x19 := BitVec.ofNat 64 acc, x21 := f } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19, hx21, hspL⟩
    rw [hrbL]
    sym_steps 1
    sym_branch hHi
    · -- Non-digit (`bs[idx] - '0' > 9`): exit to `+01c8`
      have hnd : isAsciiDigitByte bs[idx] = false := by
        have h1 : (9#32 : BitVec 32) < BitVec.truncate 32 rbL.x2 := of_decide_eq_true hHi
        rw [hx2] at h1
        cases hd : isAsciiDigitByte bs[idx]
        · rfl
        · exfalso; have h2 := (isDigit_iff_sub32 bs[idx]).mp hd; bv_omega
      have hDropEq : scanexpAccum acc (bs.drop idx) = (acc, 0) := by
        rw [List.drop_eq_getElem_cons hlt, scanexpAccum_cons_nondigit _ _ _ hnd]
      rw [hDropEq]; simp only [Nat.add_zero]
      sym_bind_regs rbC8
      exact scanexp_finish_c8_ok onExit pl f rpos shend shlim dqBuf dqShend dqShlim bs hshlim
        rb0 rbC8 hsp0 hsp_bd cap acc neg idx rfl rfl hx20 rfl
        { x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq,
          x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
          d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
          d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq }
    · -- Digit (`bs[idx] - '0' ≤ 9`): read next byte `bs[idx + 1]` and continue Loop 3
      have hd : isAsciiDigitByte bs[idx] = true := by
        have h1 : ¬ ((9#32 : BitVec 32) < BitVec.truncate 32 rbL.x2) := of_decide_eq_false hHi
        rw [hx2] at h1
        exact (isDigit_iff_sub32 bs[idx]).mpr (by bv_omega)
      have hStop' := nondigit_mem_drop_succ bs idx hlt hd hStop
      have hlt' : idx + 1 < bs.length := exists_nondigit_drop bs (idx + 1) (by omega) hStop'
      have hGt : 92233720368547757 < acc := hAccGt hd
      sym_steps 4
      sym_branch hEqShend
      · exfalso
        have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
          have h1 := beq_iff_eq.mp hEqShend
          simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
        exact hNoShend (idx + 1) hlt' hEq
      · sep_apply (ptsTo_read_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
        sym_open_inv as ⟨Rbuf, hBufBack⟩
        sym_steps 4
        sep_apply hBufBack
        have hDropEq : scanexpAccum acc (bs.drop idx) =
            ((scanexpAccum acc (bs.drop (idx + 1))).1,
             (scanexpAccum acc (bs.drop (idx + 1))).2 + 1) := by
          rw [List.drop_eq_getElem_cons hlt, scanexpAccum_cons_digit _ _ _ hd]
          have hnot : ¬ acc ≤ 92233720368547757 := by omega
          simp only [hnot, ↓reduceIte]
        rw [hDropEq]
        have hIdxAdd : idx + ((scanexpAccum acc (bs.drop (idx + 1))).2 + 1) =
            (idx + 1) + (scanexpAccum acc (bs.drop (idx + 1))).2 := by omega
        rw [hIdxAdd]
        sym_bind_regs rbNext
        exact Reaches.mono_pre (by sep_frame)
          (ih (idx + 1) (by omega) rbNext hlt' hStop' (fun _ => hGt) rfl
            (by dsimp only [rbNext]; bv_omega) rfl hx20 rfl
            { x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq,
              x26_eq := hcsL.x26_eq, x27_eq := hcsL.x27_eq, x28_eq := hcsL.x28_eq,
              d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
              d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })

/-- Loop 2 (`+0158`): 64-bit accumulation while `w2 ≤ 9 ∧ x19 ≤ 92233720368547757`. -/
private theorem scanexp_loop2_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend shlim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x30 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        acc ≤ 922337203685477579 →
        (∃ b ∈ bs.drop idx, isAsciiDigitByte b = false) →
        rbL.sp = rb0.sp - 0x30#64 →
        BitVec.truncate 32 rbL.x0 = BitVec.zeroExtend 32 bs[idx] →
        BitVec.truncate 32 rbL.x2 = BitVec.zeroExtend 32 bs[idx] - 0x30#32 →
        rbL.x19 = BitVec.ofNat 64 acc →
        BitVec.truncate 32 rbL.x20 = (if neg then 1#32 else 0#32) →
        rbL.x21 = f →
        rbL.x22 = 0x0147ae147ae147ad#64 →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr scanexpAtom.id + 0x158#64)
          (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x30#64) cap ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.x0 = (if neg then -BitVec.ofNat 64 (scanexpAccum acc (bs.drop idx)).1
                          else BitVec.ofNat 64 (scanexpAccum acc (bs.drop idx)).1)⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗
              ptsTo (f + 0x08#64) .full
                (leBytes64 (rpos + BitVec.ofNat 64 (idx + (scanexpAccum acc (bs.drop idx)).2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs := by
  intro rem
  induction rem with
  | zero => intro idx _ hlen _ hlt; omega
  | succ rem' ih =>
    intro idx acc hlen rbL hlt hAccLe hStop hspL hx0 hx2 hx19 hx20 hx21 hx22 hcsL
    have hrbL : rbL = { rbL with
        sp := rb0.sp - 0x30#64, x19 := BitVec.ofNat 64 acc,
        x21 := f, x22 := 0x0147ae147ae147ad#64 } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]
      exact ⟨hx19, hx21, hx22, hspL⟩
    rw [hrbL]
    sym_steps 4
    sym_steps 1
    have hcsSame : ∀ (rb' : MachineRegs),
        rb'.x23 = rbL.x23 → rb'.x24 = rbL.x24 → rb'.x25 = rbL.x25 →
        rb'.x26 = rbL.x26 → rb'.x27 = rbL.x27 → rb'.x28 = rbL.x28 →
        rb'.simd = rbL.simd →
        CalleeSavedPreserved rb0 { rb' with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp } := fun rb' h23 h24 h25 h26 h27 h28 hsimd =>
      { x23_eq := h23.trans hcsL.x23_eq, x24_eq := h24.trans hcsL.x24_eq,
        x25_eq := h25.trans hcsL.x25_eq, x26_eq := h26.trans hcsL.x26_eq,
        x27_eq := h27.trans hcsL.x27_eq, x28_eq := h28.trans hcsL.x28_eq,
        d8_eq := by simp [hsimd, hcsL.d8_eq], d9_eq := by simp [hsimd, hcsL.d9_eq],
        d10_eq := by simp [hsimd, hcsL.d10_eq], d11_eq := by simp [hsimd, hcsL.d11_eq],
        d12_eq := by simp [hsimd, hcsL.d12_eq], d13_eq := by simp [hsimd, hcsL.d13_eq],
        d14_eq := by simp [hsimd, hcsL.d14_eq], d15_eq := by simp [hsimd, hcsL.d15_eq] }
    cases hd : isAsciiDigitByte bs[idx] with
    | false =>
      have hGt9 : decide (BitVec.truncate 32 rbL.x2 ≤ BitVec.truncate 32 9#64) = false := by
        rw [hx2]
        apply decide_eq_false
        intro hle
        have hT := (isDigit_iff_sub32 bs[idx]).mpr (by bv_omega)
        rw [hd] at hT; cases hT
      rw [hGt9]; simp only [Bool.false_eq_true, ↓reduceIte]
      sym_steps 1
      sym_bind_regs rb3
      exact scanexp_loop3_ok onExit pl f rpos shend shlim dqBuf dqShend dqShlim bs hshlim
        hbd hNoShend rb0 hsp0 hsp_bd cap acc neg (rem' + 1) idx hlen rb3 hlt hStop
        (fun h => by rw [hd] at h; cases h) rfl hx2 rfl hx20 rfl
        (hcsSame rb3 rfl rfl rfl rfl rfl rfl rfl)
    | true =>
      have hLe9 : decide (BitVec.truncate 32 rbL.x2 ≤ BitVec.truncate 32 9#64) = true := by
        rw [hx2]
        have h1 := (isDigit_iff_sub32 bs[idx]).mp hd
        exact decide_eq_true (by bv_omega)
      rw [hLe9]; simp only [↓reduceIte]
      sym_branch hExit2
      · -- Exit to Loop 3 (`+01a0`): `acc > 92233720368547757`
        have hGt : 92233720368547757 < acc := by
          have h1 : (92233720368547757#64 : BitVec 64).toInt < (BitVec.ofNat 64 acc).toInt := by
            simpa [BitVec.slt] using hExit2
          rw [BitVec.toInt_eq_toNat_of_lt (by decide),
              BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)] at h1
          simp only [BitVec.toNat_ofNat] at h1
          omega
        sym_bind_regs rb3
        exact scanexp_loop3_ok onExit pl f rpos shend shlim dqBuf dqShend dqShlim bs hshlim
          hbd hNoShend rb0 hsp0 hsp_bd cap acc neg (rem' + 1) idx hlen rb3 hlt hStop
          (fun _ => hGt) rfl hx2 rfl hx20 rfl
          (hcsSame rb3 rfl rfl rfl rfl rfl rfl rfl)
      · -- Continue Loop 2: `acc ≤ 92233720368547757`
        have hAccLim : acc ≤ 92233720368547757 := by
          have h1 : ¬ ((92233720368547757#64 : BitVec 64).toInt < (BitVec.ofNat 64 acc).toInt) := by
            simpa [BitVec.slt] using hExit2
          rw [BitVec.toInt_eq_toNat_of_lt (by decide),
              BitVec.toInt_eq_toNat_of_lt (by simp [BitVec.toNat_ofNat]; omega)] at h1
          simp only [BitVec.toNat_ofNat] at h1
          omega
        have hStop' := nondigit_mem_drop_succ bs idx hlt hd hStop
        have hlt' : idx + 1 < bs.length := exists_nondigit_drop bs (idx + 1) (by omega) hStop'
        let d := (bs[idx] - 0x30#8).toNat
        have hdLe9 : d ≤ 9 := by
          unfold isAsciiDigitByte at hd; exact of_decide_eq_true hd
        let acc' := 10 * acc + d
        sym_steps 5
        sym_branch hEqShend
        · exfalso
          have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
            have h1 := beq_iff_eq.mp hEqShend
            simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
          exact hNoShend (idx + 1) hlt' hEq
        · sep_apply (ptsTo_read_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
          sym_open_inv as ⟨Rbuf, hBufBack⟩
          sym_steps 4
          sep_apply hBufBack
          have hDropEq : scanexpAccum acc (bs.drop idx) =
              ((scanexpAccum acc' (bs.drop (idx + 1))).1,
               (scanexpAccum acc' (bs.drop (idx + 1))).2 + 1) := by
            rw [List.drop_eq_getElem_cons hlt, scanexpAccum_cons_digit _ _ _ hd]
            simp only [hAccLim, ↓reduceIte, acc', d]
          rw [hDropEq]
          have hIdxAdd : idx + ((scanexpAccum acc' (bs.drop (idx + 1))).2 + 1) =
              (idx + 1) + (scanexpAccum acc' (bs.drop (idx + 1))).2 := by omega
          rw [hIdxAdd]
          sym_bind_regs rbNext
          have hx19Next : rbNext.x19 = BitVec.ofNat 64 acc' := by
            dsimp only [rbNext, acc', d]
            have ⟨h48, h57, hdEq⟩ := digit_toNat_eq bs[idx] hd
            have h0eq : BitVec.truncate 32 rbL.x0 = BitVec.ofNat 32 bs[idx].toNat := by
              rw [hx0]; bv_omega
            rw [sxtw_of_small_u32 rbL.x0 bs[idx].toNat h0eq (by omega), hdEq]
            bv_omega
          exact Reaches.mono_pre (by sep_frame)
            (ih (idx + 1) acc' (by omega) rbNext hlt' (by omega) hStop' rfl
              (by dsimp only [rbNext]; bv_omega) (by dsimp only [rbNext]; bv_omega)
              hx19Next hx20 rfl rfl
              (hcsSame rbNext rfl rfl rfl rfl rfl rfl rfl))

/-- Loop 1 (`+0100`): 32-bit accumulation while `w2 ≤ 9 ∧ w19 ≤ 0x0ccccccb`,
    entered with `bs[idx]` guaranteed to be a digit and `acc ≤ 0x0ccccccb`. -/
private theorem scanexp_loop1_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend shlim : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (rb0 : MachineRegs) (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bd : 0x30 ≤ rb0.sp.toNat)
    (cap : Nat) (neg : Bool) :
    ∀ (rem idx acc : Nat), idx + rem = bs.length →
      ∀ (rbL : MachineRegs) (hlt : idx < bs.length),
        isAsciiDigitByte bs[idx] = true →
        acc ≤ 214748363 →
        (∃ b ∈ bs.drop idx, isAsciiDigitByte b = false) →
        rbL.sp = rb0.sp - 0x30#64 →
        BitVec.truncate 32 rbL.x0 = BitVec.zeroExtend 32 bs[idx] →
        rbL.x3 = shend →
        BitVec.truncate 32 rbL.x19 = BitVec.ofNat 32 acc →
        BitVec.truncate 32 rbL.x20 = (if neg then 1#32 else 0#32) →
        rbL.x21 = f →
        BitVec.truncate 32 rbL.x22 = 0x0ccccccb#32 →
        CalleeSavedPreserved rb0 { rbL with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr scanexpAtom.id + 0x100#64)
          (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbL ∗
            StackBelow (rb0.sp - 0x30#64) cap ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.x0 = (if neg then -BitVec.ofNat 64 (scanexpAccum acc (bs.drop idx)).1
                          else BitVec.ofNat 64 (scanexpAccum acc (bs.drop idx)).1)⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗
              ptsTo (f + 0x08#64) .full
                (leBytes64 (rpos + BitVec.ofNat 64 (idx + (scanexpAccum acc (bs.drop idx)).2))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs := by
  intro rem
  induction rem with
  | zero => intro idx _ hlen _ hlt; omega
  | succ rem' ih =>
    intro idx acc hlen rbL hlt hd hAccLe hStop hspL hx0 hx3 hx19 hx20 hx21 hx22 hcsL
    have hrbL : rbL = { rbL with sp := rb0.sp - 0x30#64, x3 := shend, x21 := f } := by
      cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx3, hx21, hspL⟩
    rw [hrbL]
    have hStop' := nondigit_mem_drop_succ bs idx hlt hd hStop
    have hlt' : idx + 1 < bs.length := exists_nondigit_drop bs (idx + 1) (by omega) hStop'
    let d := (bs[idx] - 0x30#8).toNat
    have hdLe9 : d ≤ 9 := by
      unfold isAsciiDigitByte at hd; exact of_decide_eq_true hd
    let acc' := 10 * acc + d
    have hAccLim : acc ≤ 92233720368547757 := by omega
    have hDropEq : scanexpAccum acc (bs.drop idx) =
        ((scanexpAccum acc' (bs.drop (idx + 1))).1,
         (scanexpAccum acc' (bs.drop (idx + 1))).2 + 1) := by
      rw [List.drop_eq_getElem_cons hlt, scanexpAccum_cons_digit _ _ _ hd]
      simp only [hAccLim, ↓reduceIte, acc', d]
    rw [hDropEq]
    have hIdxAdd : idx + ((scanexpAccum acc' (bs.drop (idx + 1))).2 + 1) =
        (idx + 1) + (scanexpAccum acc' (bs.drop (idx + 1))).2 := by omega
    rw [hIdxAdd]
    sym_steps 6
    sym_branch hEqShend
    · exfalso
      have hEq : rpos + BitVec.ofNat 64 (idx + 1) = shend := by
        have h1 := beq_iff_eq.mp hEqShend
        simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
      exact hNoShend (idx + 1) hlt' hEq
    · sep_apply (ptsTo_read_byte_at rpos dqBuf bs (idx + 1) hlt' hbd)
      sym_open_inv as ⟨Rbuf, hBufBack⟩
      sym_steps 4
      sym_steps 1
      sep_apply hBufBack
      have hcsSame : ∀ (rb' : MachineRegs),
          rb'.x23 = rbL.x23 → rb'.x24 = rbL.x24 → rb'.x25 = rbL.x25 →
          rb'.x26 = rbL.x26 → rb'.x27 = rbL.x27 → rb'.x28 = rbL.x28 →
          rb'.simd = rbL.simd →
          CalleeSavedPreserved rb0 { rb' with
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x29 := rb0.x29, sp := rb0.sp } := fun rb' h23 h24 h25 h26 h27 h28 hsimd =>
        { x23_eq := h23.trans hcsL.x23_eq, x24_eq := h24.trans hcsL.x24_eq,
          x25_eq := h25.trans hcsL.x25_eq, x26_eq := h26.trans hcsL.x26_eq,
          x27_eq := h27.trans hcsL.x27_eq, x28_eq := h28.trans hcsL.x28_eq,
          d8_eq := by simp [hsimd, hcsL.d8_eq], d9_eq := by simp [hsimd, hcsL.d9_eq],
          d10_eq := by simp [hsimd, hcsL.d10_eq], d11_eq := by simp [hsimd, hcsL.d11_eq],
          d12_eq := by simp [hsimd, hcsL.d12_eq], d13_eq := by simp [hsimd, hcsL.d13_eq],
          d14_eq := by simp [hsimd, hcsL.d14_eq], d15_eq := by simp [hsimd, hcsL.d15_eq] }
      have hFall2 : ∀ (rbF : MachineRegs),
          rbF.sp = rb0.sp - 0x30#64 →
          BitVec.truncate 32 rbF.x0 = BitVec.zeroExtend 32 bs[idx + 1] →
          BitVec.truncate 32 rbF.x2 = BitVec.zeroExtend 32 bs[idx + 1] - 0x30#32 →
          BitVec.truncate 32 rbF.x19 = BitVec.ofNat 32 acc' →
          BitVec.truncate 32 rbF.x20 = (if neg then 1#32 else 0#32) →
          rbF.x21 = f →
          CalleeSavedPreserved rb0 { rbF with
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x29 := rb0.x29, sp := rb0.sp } →
          Reaches onExit (pl.atomAddr scanexpAtom.id + 0x134#64)
            (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbF ∗
              StackBelow (rb0.sp - 0x30#64) cap ∗
              ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1 + 1))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs)
            fun pc' =>
              ⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb' ∧
                  rb'.x0 = (if neg then -BitVec.ofNat 64 (scanexpAccum acc' (bs.drop (idx + 1))).1
                            else BitVec.ofNat 64 (scanexpAccum acc' (bs.drop (idx + 1))).1)⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗
                ptsTo (f + 0x08#64) .full
                  (leBytes64 (rpos + BitVec.ofNat 64 ((idx + 1) + (scanexpAccum acc' (bs.drop (idx + 1))).2))) ∗
                ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
                ptsTo rpos dqBuf bs := by
        intro rbF hspF hx0F hx2F hx19F hx20F hx21F hcsF
        sym_steps 6
        sym_bind_regs rb2
        have hx19_2 : rb2.x19 = BitVec.ofNat 64 acc' := by
          dsimp only [rb2]
          exact sxtw_of_small_u32 rbF.x19 acc' hx19F (by dsimp only [acc', d]; omega)
        have hx22_2 : rb2.x22 = 0x0147ae147ae147ad#64 := rfl
        exact scanexp_loop2_ok onExit pl f rpos shend shlim dqBuf dqShend dqShlim bs hshlim
          hbd hNoShend rb0 hsp0 hsp_bd cap neg rem' (idx + 1) acc' (by omega) rb2 hlt'
          (by omega) hStop' hspF hx0F hx2F hx19_2 hx20F hx21F hx22_2
          { x23_eq := hcsF.x23_eq, x24_eq := hcsF.x24_eq, x25_eq := hcsF.x25_eq,
            x26_eq := hcsF.x26_eq, x27_eq := hcsF.x27_eq, x28_eq := hcsF.x28_eq,
            d8_eq := hcsF.d8_eq, d9_eq := hcsF.d9_eq, d10_eq := hcsF.d10_eq, d11_eq := hcsF.d11_eq,
            d12_eq := hcsF.d12_eq, d13_eq := hcsF.d13_eq, d14_eq := hcsF.d14_eq, d15_eq := hcsF.d15_eq }
      have ⟨h48, h57, hdEq⟩ := digit_toNat_eq bs[idx] hd
      have hw19Eq : BitVec.truncate 32 rbL.x0 +
          (BitVec.truncate 32 rbL.x19 + BitVec.truncate 32 rbL.x19 <<< 2) <<< 1 -
          BitVec.truncate 32 48#64 = BitVec.ofNat 32 acc' := by
        rw [hx0, hx19]; dsimp only [acc', d]; rw [hdEq]; bv_omega
      cases hd' : isAsciiDigitByte bs[idx + 1] with
      | false =>
        have hGt9' : decide (BitVec.zeroExtend 32 bs[idx + 1] - BitVec.truncate 32 48#64 ≤
            BitVec.truncate 32 9#64) = false := by
          apply decide_eq_false; intro hle
          have hT := (isDigit_iff_sub32 bs[idx + 1]).mpr (by bv_omega)
          rw [hd'] at hT; cases hT
        rw [hGt9']; simp only [Bool.false_eq_true, ↓reduceIte]
        sym_steps 1
        sym_bind_regs rbF
        exact Reaches.mono_pre (by sep_frame) (hFall2 rbF rfl (by dsimp only [rbF]; bv_omega)
          (by dsimp only [rbF]; bv_omega)
          (by dsimp only [rbF]; rw [hw19Eq]; bv_omega)
          hx20 rfl (hcsSame rbF rfl rfl rfl rfl rfl rfl rfl))
      | true =>
        have hLe9' : decide (BitVec.zeroExtend 32 bs[idx + 1] - BitVec.truncate 32 48#64 ≤
            BitVec.truncate 32 9#64) = true := by
          have h1 := (isDigit_iff_sub32 bs[idx + 1]).mp hd'
          exact decide_eq_true (by bv_omega)
        rw [hLe9']; simp only [↓reduceIte]
        sym_branch hCont1
        · -- Taken (`b.le 0x100`): `acc' ≤ 214748363`
          have hAccLe' : acc' ≤ 214748363 := by
            have h1 : (BitVec.truncate 32 rbL.x0 +
                (BitVec.truncate 32 rbL.x19 + BitVec.truncate 32 rbL.x19 <<< 2) <<< 1 -
                BitVec.truncate 32 48#64).toInt ≤ (BitVec.truncate 32 rbL.x22).toInt := by
              simpa [BitVec.sle] using hCont1
            have haccLt : acc' < 2 ^ 31 := by dsimp only [acc']; omega
            rw [hx22, hw19Eq,
                BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega),
                BitVec.toInt_eq_toNat_of_lt (by decide)] at h1
            simp only [BitVec.toNat_ofNat] at h1
            omega
          sym_bind_regs rbNext
          exact Reaches.mono_pre (by sep_frame)
            (ih (idx + 1) acc' (by omega) rbNext hlt' hd' hAccLe' hStop' rfl
              (by dsimp only [rbNext]; bv_omega) rfl
              (by dsimp only [rbNext]; rw [hw19Eq]; bv_omega)
              hx20 rfl hx22
              (hcsSame rbNext rfl rfl rfl rfl rfl rfl rfl))
        · -- Not taken: fall through to `+0134`
          sym_bind_regs rbF
          exact Reaches.mono_pre (by sep_frame) (hFall2 rbF rfl (by dsimp only [rbF]; bv_omega)
            (by dsimp only [rbF]; bv_omega)
            (by dsimp only [rbF]; rw [hw19Eq]; bv_omega)
            hx20 rfl (hcsSame rbF rfl rfl rfl rfl rfl rfl rfl))

/-! ## 4. Top-Level `scanexp` Atom Proof -/

public theorem scanexp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend shlim : BitVec 64) (pok : BitVec 32)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr scanexpAtom.id)
      (CodeAtomLoaded scanexpAtom pl)
      (scanexpSpec f rpos shend shlim pok dqBuf dqShend dqShlim bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [scanexpSpec]
  sym_open_inv as ⟨hx0, hx1, hshlim, hStop, hbd, hNoShend⟩
  sym_stack_alloc 48
  have hsp_bd : 0x30 ≤ rb0.sp.toNat := by omega
  let cap : Nat := 0
  have hrb0 : rb0 = { rb0 with x0 := f } := by
    cases rb0; simp only [MachineRegs.mk.injEq, and_true]; exact hx0
  have hRegsPre : regsOwn rb0 ⊢ regsOwn { rb0 with x0 := f } :=
    Entails.of_eq (congrArg regsOwn hrb0)
  sep_apply hRegsPre
  have hPostPack : ∀ (retVal : BitVec 64) (consumed : Nat) (pc' : BitVec 64),
      (⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.x0 = retVal⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 consumed)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs) ⊢
      (⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 48 ∗
          ⌜rb'.x0 = retVal⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 consumed)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
          ptsTo rpos dqBuf bs) := by
    intro retVal consumed pc'
    refine pure_sepConj_elim_left fun hpc => ?_
    refine sepExists_elim fun rb' => ?_
    refine pure_sepConj_elim_left fun ⟨hcs', hret'⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hpc) ?_)
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (pure_intro hcs') ?_)
    refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb' ∗ StackBelow rb0.sp 48 ∗ emp ∗ _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (sepConj_mono (pure_intro hret') (Entails.refl _))))
  -- Unpack `bs = b0 :: rest` from `ScanexpHasStop bs`
  cases bs with
  | nil => simp [ScanexpHasStop] at hStop
  | cons b0 rest =>
    have hlt0 : 0 < (b0 :: rest).length := by simp
    -- Helper for `+00b8` (entry to digit-check / Loop 1 or single-unget `LLONG_MIN`)
    have hAtB8 : ∀ (rbB8 : MachineRegs) (idx : Nat) (neg : Bool)
        (hlt : idx < (b0 :: rest).length)
        (hStopIdx : ∃ b ∈ (b0 :: rest).drop idx, isAsciiDigitByte b = false),
        rbB8.sp = rb0.sp - 0x30#64 →
        BitVec.truncate 32 rbB8.x0 = BitVec.zeroExtend 32 (b0 :: rest)[idx] →
        BitVec.truncate 32 rbB8.x1 = BitVec.zeroExtend 32 (b0 :: rest)[idx] - 0x30#32 →
        BitVec.truncate 32 rbB8.x20 = (if neg then 1#32 else 0#32) →
        rbB8.x21 = f →
        CalleeSavedPreserved rb0 { rbB8 with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr scanexpAtom.id + 0xb8#64)
          (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbB8 ∗
            StackBelow (rb0.sp - 0x30#64) cap ∗
            ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (idx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf (b0 :: rest))
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧
                rb'.x0 =
                  (if isAsciiDigitByte (b0 :: rest)[idx] then
                    (if neg then -BitVec.ofNat 64 (scanexpAccum 0 ((b0 :: rest).drop idx)).1
                     else BitVec.ofNat 64 (scanexpAccum 0 ((b0 :: rest).drop idx)).1)
                   else 0x8000000000000000#64)⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (cap + 0x30) ∗
              ptsTo (f + 0x08#64) .full
                (leBytes64 (rpos + BitVec.ofNat 64
                  (if isAsciiDigitByte (b0 :: rest)[idx] then
                    idx + (scanexpAccum 0 ((b0 :: rest).drop idx)).2
                   else idx))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf (b0 :: rest) := by
      intro rbB8 idx neg hlt hStopIdx hspB8 hx0B8 hx1B8 hx20B8 hx21B8 hcsB8
      have hrbB8 : rbB8 = { rbB8 with sp := rb0.sp - 0x30#64, x21 := f } := by
        cases rbB8; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx21B8, hspB8⟩
      rw [hrbB8]
      sym_steps 1
      sym_branch hHi
      · -- Not a digit -> `+00d4` -> single `shunget` -> `+008c` -> return `LLONG_MIN`
        have hnd : isAsciiDigitByte (b0 :: rest)[idx] = false := by
          have h1 : (9#32 : BitVec 32) < BitVec.truncate 32 rbB8.x1 := of_decide_eq_true hHi
          rw [hx1B8] at h1
          cases hd : isAsciiDigitByte (b0 :: rest)[idx]
          · rfl
          · exfalso; have h2 := (isDigit_iff_sub32 _).mp hd; bv_omega
        simp only [hnd, Bool.false_eq_true, ↓reduceIte]
        sym_steps 1
        sym_branch hMsb
        · exfalso
          rw [← BitVec.msb_eq_getLsbD_last] at hMsb
          simp [hshlim] at hMsb
        · sym_steps 6
          have hSub : rpos + BitVec.ofNat 64 (idx + 1) - 1#64 = rpos + BitVec.ofNat 64 idx := by
            bv_omega
          rw [hSub]
          sym_bind_regs rbE
          exact Reaches.mono_pre (by sep_frame)
            (scanexp_epilogue_ok onExit pl rb0 rbE 0x8000000000000000#64 hsp0 rfl hsp_bd rfl
              { x23_eq := hcsB8.x23_eq, x24_eq := hcsB8.x24_eq, x25_eq := hcsB8.x25_eq,
                x26_eq := hcsB8.x26_eq, x27_eq := hcsB8.x27_eq, x28_eq := hcsB8.x28_eq,
                d8_eq := hcsB8.d8_eq, d9_eq := hcsB8.d9_eq, d10_eq := hcsB8.d10_eq,
                d11_eq := hcsB8.d11_eq, d12_eq := hcsB8.d12_eq, d13_eq := hcsB8.d13_eq,
                d14_eq := hcsB8.d14_eq, d15_eq := hcsB8.d15_eq }
              cap _)
      · -- Digit -> initialize `w22 := 0x0ccccccb`, `w19 := 0`, `x3 := shend`, jump to `+0100`
        have hd : isAsciiDigitByte (b0 :: rest)[idx] = true := by
          have h1 : ¬ ((9#32 : BitVec 32) < BitVec.truncate 32 rbB8.x1) := of_decide_eq_false hHi
          rw [hx1B8] at h1
          exact (isDigit_iff_sub32 _).mpr (by bv_omega)
        simp only [hd, ↓reduceIte]
        sym_steps 5
        sym_bind_regs rb1
        have hx22_1 : BitVec.truncate 32 rb1.x22 = 0x0ccccccb#32 := by dsimp only [rb1]; decide
        exact Reaches.mono_pre (by sep_frame)
          (scanexp_loop1_ok onExit pl f rpos shend shlim dqBuf dqShend dqShlim (b0 :: rest)
            hshlim hbd hNoShend rb0 hsp0 hsp_bd cap neg ((b0 :: rest).length - idx) idx 0
            (by omega) rb1 hlt hd (by omega) hStopIdx rfl hx0B8 rfl
            rfl hx20B8 rfl hx22_1
            { x23_eq := hcsB8.x23_eq, x24_eq := hcsB8.x24_eq, x25_eq := hcsB8.x25_eq,
              x26_eq := hcsB8.x26_eq, x27_eq := hcsB8.x27_eq, x28_eq := hcsB8.x28_eq,
              d8_eq := hcsB8.d8_eq, d9_eq := hcsB8.d9_eq, d10_eq := hcsB8.d10_eq,
              d11_eq := hcsB8.d11_eq, d12_eq := hcsB8.d12_eq, d13_eq := hcsB8.d13_eq,
              d14_eq := hcsB8.d14_eq, d15_eq := hcsB8.d15_eq })
    -- Execute prologue `+0000..+0024`
    stack_frame split (rb0.sp - 0x30#64) [16, 16, 16]
    sym_steps 9
    sym_branch hEqShend0
    · exfalso
      have hEq : rpos = shend := by
        have h1 := beq_iff_eq.mp hEqShend0
        simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
      have h0 := hNoShend 0 hlt0
      simp only [BitVec.add_zero] at h0
      exact h0 hEq
    · -- Fast-path read of `b0` at `rpos + 0`
      sep_apply (ptsTo_read_byte_at rpos dqBuf (b0 :: rest) 0 hlt0 hbd)
      sym_open_inv as ⟨Rbuf0, hBufBack0⟩
      have hAddr0 : rpos + BitVec.ofNat 64 0 = rpos := by bv_omega
      rw [hAddr0] at hBufBack0 ⊢
      sym_steps 5
      sep_apply hBufBack0
      have hRpos1 : rpos + 1#64 = rpos + BitVec.ofNat 64 (0 + 1) := by bv_omega
      rw [hRpos1]
      sym_branch hNotSign
      · -- `b0` is neither `'+'` nor `'-'` -> `+00b0` (`w1 := b0 - '0'`, `w20 := 0`) -> `+00b8`
        have hNoSign : ¬ (b0 = 0x2b#8 ∨ b0 = 0x2d#8) := by
          intro hS
          have hT := (sign_tst_iff b0).mpr hS
          have hNe := bne_iff_ne.mp hNotSign
          apply hNe
          simp only [List.getElem_cons_zero]
          rw [sign_mask_eq b0, hT]; decide
        have hStop0 : ∃ b ∈ (b0 :: rest).drop 0, isAsciiDigitByte b = false := by
          simpa [ScanexpHasStop, hNoSign] using hStop
        sym_steps 2
        sym_bind_regs rbB8
        have hRes := hAtB8 rbB8 0 false hlt0 hStop0 rfl (by dsimp only [rbB8]; bv_omega)
          (by dsimp only [rbB8]; bv_omega) rfl rfl
          { x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
            x28_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
            d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
        have hPure1 : (scanexpPure (b0 :: rest) pok).1 =
            if isAsciiDigitByte (b0 :: rest)[0] = true then
              BitVec.ofNat 64 (scanexpAccum 0 ((b0 :: rest).drop 0)).1
            else 0x8000000000000000#64 := by
          simp only [scanexpPure, hNoSign, ↓reduceIte, List.getElem_cons_zero, List.drop_zero]
          cases isAsciiDigitByte b0 <;> rfl
        have hPure2 : (scanexpPure (b0 :: rest) pok).2 =
            if isAsciiDigitByte (b0 :: rest)[0] = true then
              0 + (scanexpAccum 0 ((b0 :: rest).drop 0)).2
            else 0 := by
          simp only [scanexpPure, hNoSign, ↓reduceIte, List.getElem_cons_zero, List.drop_zero,
            Nat.zero_add]
          cases isAsciiDigitByte b0 <;> rfl
        have hLift := hPostPack (scanexpPure (b0 :: rest) pok).1 (scanexpPure (b0 :: rest) pok).2
        simp only [Bool.false_eq_true, ↓reduceIte] at hRes
        rw [← hPure1, ← hPure2] at hRes
        exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post hLift hRes)
      · -- `b0` IS `'+'` or `'-'`
        have hIsSign : b0 = 0x2b#8 ∨ b0 = 0x2d#8 := by
          have hEq0 := bne_eq_false_iff_eq.mp hNotSign
          simp only [List.getElem_cons_zero] at hEq0
          rw [sign_mask_eq b0] at hEq0
          exact (sign_tst_iff b0).mp (by bv_omega)
        have hStopRest : ∃ b ∈ rest, isAsciiDigitByte b = false := by
          simpa [ScanexpHasStop, hIsSign] using hStop
        cases rest with
        | nil => rcases hStopRest with ⟨_, hmem, _⟩; cases hmem
        | cons b1 rest' =>
          have hlt1 : 1 < (b0 :: b1 :: rest').length := by simp
          sym_steps 5
          sym_branch hEqShend1
          · exfalso
            have hEq : rpos + BitVec.ofNat 64 (0 + 1) = shend := by
              have h1 := beq_iff_eq.mp hEqShend1
              simpa [AtomSep.Pure.word64OfBytesLE_leBytes64] using h1
            exact hNoShend 1 hlt1 hEq
          · -- Fast-path read of `b1` at `rpos + 1`
            sep_apply (ptsTo_read_byte_at rpos dqBuf (b0 :: b1 :: rest') 1 hlt1 hbd)
            sym_open_inv as ⟨Rbuf1, hBufBack1⟩
            sym_steps 5
            sym_steps 1
            sep_apply hBufBack1
            have hNegEq : BitVec.truncate 32 (BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (if (BitVec.zeroExtend 32 (b0 :: b1 :: rest')[0] != BitVec.truncate 32 45#64) = true then
                    BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                  else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))) =
                if (b0 == 0x2d#8) = true then 1#32 else 0#32 := by
              simp only [List.getElem_cons_zero]
              rcases hIsSign with rfl | rfl <;> rfl
            have hGoB8 : ∀ (rbB8 : MachineRegs),
                (pok = 0#32 ∨ isAsciiDigitByte b1 = true) →
                rbB8.sp = rb0.sp - 0x30#64 →
                BitVec.truncate 32 rbB8.x0 = BitVec.zeroExtend 32 b1 →
                BitVec.truncate 32 rbB8.x1 = BitVec.zeroExtend 32 b1 - 0x30#32 →
                BitVec.truncate 32 rbB8.x20 = (if (b0 == 0x2d#8) = true then 1#32 else 0#32) →
                rbB8.x21 = f →
                CalleeSavedPreserved rb0 { rbB8 with
                  x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                  x29 := rb0.x29, sp := rb0.sp } →
                Reaches onExit (pl.atomAddr scanexpAtom.id + 0xb8#64)
                  (CodeAtomLoaded scanexpAtom pl ∗ regsOwn rbB8 ∗
                    StackBelow (rb0.sp - 0x30#64) cap ∗
                    ptsTo (rb0.sp - 0x30#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                    ptsTo (rb0.sp - 0x20#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
                    ptsTo (rb0.sp - 0x10#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
                    ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (1 + 1))) ∗
                    ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                    ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
                    ptsTo rpos dqBuf (b0 :: b1 :: rest'))
                  fun pc' =>
                    ⌜pc' = rb0.x30⌝ ∗
                    sepExists fun rb' =>
                      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                      regsOwn rb' ∗ StackBelow rb0.sp 48 ∗
                      ⌜rb'.x0 = (scanexpPure (b0 :: b1 :: rest') pok).1⌝ ∗
                      ptsTo (f + 0x08#64) .full
                        (leBytes64 (rpos + BitVec.ofNat 64 (scanexpPure (b0 :: b1 :: rest') pok).2)) ∗
                      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
                      ptsTo rpos dqBuf (b0 :: b1 :: rest') := by
              intro rbB8 hPokOrDig hspB8 hx0B8 hx1B8 hx20B8 hx21B8 hcsB8
              have hRes := hAtB8 rbB8 1 (b0 == 0x2d#8) hlt1
                (by simpa [List.drop_succ_cons] using hStopRest)
                hspB8 hx0B8 hx1B8 hx20B8 hx21B8 hcsB8
              have hPure1 : (scanexpPure (b0 :: b1 :: rest') pok).1 =
                  if isAsciiDigitByte (b0 :: b1 :: rest')[1] = true then
                    (if (b0 == 0x2d#8) = true then
                       -BitVec.ofNat 64 (scanexpAccum 0 ((b0 :: b1 :: rest').drop 1)).1
                     else BitVec.ofNat 64 (scanexpAccum 0 ((b0 :: b1 :: rest').drop 1)).1)
                  else 0x8000000000000000#64 := by
                simp only [scanexpPure, hIsSign, ↓reduceIte, List.getElem_cons_succ,
                  List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
                cases hd1 : isAsciiDigitByte b1 <;> rfl
              have hPure2 : (scanexpPure (b0 :: b1 :: rest') pok).2 =
                  if isAsciiDigitByte (b0 :: b1 :: rest')[1] = true then
                    1 + (scanexpAccum 0 ((b0 :: b1 :: rest').drop 1)).2
                  else 1 := by
                simp only [scanexpPure, hIsSign, ↓reduceIte, List.getElem_cons_succ,
                  List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
                cases hd1 : isAsciiDigitByte b1
                · rcases hPokOrDig with hpok0 | hdT
                  · simp [hpok0]
                  · rw [hd1] at hdT; cases hdT
                · rfl
              have hLift := hPostPack (scanexpPure (b0 :: b1 :: rest') pok).1
                (scanexpPure (b0 :: b1 :: rest') pok).2
              exact Reaches.mono_post hLift (by simpa only [← hPure1, ← hPure2] using hRes)
            by_cases hpok0 : pok = 0#32
            · have hPokEq : (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                    BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1)) !=
                  BitVec.truncate 32 0#64) = false := by
                rw [hx1, hpok0]; decide
              rw [hPokEq]; simp only [Bool.false_eq_true, ↓reduceIte]
              sym_steps 1
              sym_bind_regs rbB8
              exact Reaches.mono_pre (by sep_frame)
                (hGoB8 rbB8 (Or.inl hpok0) rfl
                  (by dsimp only [rbB8]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]; bv_omega)
                  (by dsimp only [rbB8]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]; bv_omega)
                  (by dsimp only [rbB8]; exact hNegEq) rfl
                  { x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
                    x28_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
                    d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })
            · have hPokNe : (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                    BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1)) !=
                  BitVec.truncate 32 0#64) = true := by
                have hne : BitVec.truncate 32
                    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                      BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1)) ≠
                    BitVec.truncate 32 0#64 := by
                  rw [hx1]
                  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
                  rw [h0, BitVec.zero_or]; bv_omega
                exact bne_iff_ne.mpr hne
              rw [hPokNe]; simp only [↓reduceIte]
              sym_branch hToB8
              · -- `b1` is a digit -> jump to `+00b8`
                have hd1 : isAsciiDigitByte b1 = true := by
                  have h1 := of_decide_eq_true hToB8
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
                  exact (isDigit_iff_sub32 b1).mpr (by bv_omega)
                sym_bind_regs rbB8
                exact Reaches.mono_pre (by sep_frame)
                  (hGoB8 rbB8 (Or.inr hd1) rfl
                    (by dsimp only [rbB8]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]; bv_omega)
                    (by dsimp only [rbB8]; simp only [List.getElem_cons_succ, List.getElem_cons_zero]; bv_omega)
                    (by dsimp only [rbB8]; exact hNegEq) rfl
                    { x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
                      x28_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
                      d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl })
              · -- `b1` is NOT a digit AND `pok ≠ 0` -> double `shunget` -> return `LLONG_MIN`
                have hnd1 : isAsciiDigitByte b1 = false := by
                  have h1 := of_decide_eq_false hToB8
                  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1
                  cases hd1 : isAsciiDigitByte b1
                  · rfl
                  · exfalso; have h2 := (isDigit_iff_sub32 b1).mp hd1; exact h1 (by bv_omega)
                sym_steps 2
                sym_branch hMsb
                · exfalso
                  rw [← BitVec.msb_eq_getLsbD_last] at hMsb
                  simp [hshlim] at hMsb
                · sym_steps 7
                  have hSub2 : rpos + BitVec.ofNat 64 (1 + 1) - 1#64 - 1#64 =
                      rpos + BitVec.ofNat 64 0 := by bv_omega
                  rw [hSub2]
                  have hPureEq : scanexpPure (b0 :: b1 :: rest') pok =
                      (0x8000000000000000#64, 0) := by
                    simp [scanexpPure, hIsSign, hnd1, hpok0]
                  rw [hPureEq]
                  sym_bind_regs rbE
                  exact Reaches.mono_pre (by sep_frame)
                    (Reaches.mono_post (hPostPack 0x8000000000000000#64 0)
                      (scanexp_epilogue_ok onExit pl rb0 rbE 0x8000000000000000#64 hsp0 rfl hsp_bd rfl
                        { x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl,
                          x28_eq := rfl, d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
                          d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
                        cap _))

public section

/-- Build `ScanExpIface` for `scanexp`. -/
def mkScanExpIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    ScanExpIface onExit pl where
  Ctx := scanExpCodeCtx pl
  scanexp_ok f rpos shend shlim pok dqBuf dqShend dqShlim bs :=
    scanexp_atom_ok onExit pl f rpos shend shlim pok dqBuf dqShend dqShlim bs

/-- Context projection for `mkScanExpIface`. -/
theorem mkScanExpIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    (mkScanExpIface onExit pl).Ctx = scanExpCodeCtx pl := by rfl

end

end VerifiedLibraries.MuslRust
