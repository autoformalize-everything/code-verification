/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Basic
public import ProofLib.Process.FastElf

/-!
# `Equivalence.Proofs.NoSvcTrace`: No-`SVC` / No-`MSR TPIDR_EL0` Preservation & Fast ELF Scanner

- **Layer / Role**: `Equivalence` untrusted proofs (`Role::Proof`); kernel-checked, zero TCB cost.
- **Purpose**:
  1. Proves that along any `Steps Program.pureMem s0 sf`, if every 4-byte-aligned word in every
     `Perm.rx` `PT_LOAD` segment of `img` does not decode to `SVC` (`RxNoSvc img`) or
     `MSR TPIDR_EL0, Xt` (`RxNoMsrTpidr img`), and `s0` satisfies `ElfCodeLoaded img s0.mem` and
     `execOnly`, then `sf.mem.perm = s0.mem.perm`, `sf.trace = s0.trace`,
     `sf.tpidrEl0 = s0.tpidrEl0`, every frozen byte retains its value
     (`∀ a, s0.mem.Frozen a → sf.mem.read8 a = s0.mem.read8 a`), and whenever `lr` is non-executable
     and `Returned s0 sf` holds, `StepsUntil Program.pureMem (SubroutineStop s0) s0 sf` holds.
  2. Provides a fast kernel-evaluable byte-level scanner `fastCheckRxNoSvcNoMsrTpidr` over raw
     ELF64 bytes using `AtomSep.Process.{withNat, withList, fastDropBytes, fastLenBytes}` together
     with its soundness theorem `rxNoSvcNoMsrTpidr_of_fastCheck`.
-/

set_option autoImplicit false

namespace Equivalence

open Arm64 Arm64.Process AtomSep.Process

/-! ## Instruction & Word Predicates -/

public section

/-- Whether `inst` is a supervisor call `SVC #imm16` (`Instr.system false _`). -/
@[expose] def isSvc (inst : Instr) : Bool :=
  match inst with
  | .system false _ => true
  | _ => false

/-- Whether `inst` is `SVC #0` (`Instr.system false 0#16`). -/
@[expose] def isSvc0 (inst : Instr) : Bool :=
  match inst with
  | .system false imm => imm == 0#16
  | _ => false

/-- Whether `inst` writes `TPIDR_EL0` (`MSR TPIDR_EL0, Xt`, `Instr.sysReg false 0x5e82#15 _`). -/
@[expose] def isMsrTpidrEl0 (inst : Instr) : Bool :=
  match inst with
  | .sysReg false sr _ => sr == 0x5e82#15
  | _ => false

/-- Every 4-byte-aligned word in every `Perm.rx` `PT_LOAD` segment of `img` does not decode to
    `SVC #imm16`. -/
@[expose] def RxNoSvc (img : ElfImage) : Prop :=
  ∀ reg ∈ img.segments, reg.perm = Perm.rx →
    ∀ k : Nat, (hk : 4 * k + 3 < reg.bytes.length) →
      let b0 := reg.bytes[4 * k]'(by omega)
      let b1 := reg.bytes[4 * k + 1]'(by omega)
      let b2 := reg.bytes[4 * k + 2]'(by omega)
      let b3 := reg.bytes[4 * k + 3]'hk
      ∀ inst, Arm64.decode (b3 ++ b2 ++ b1 ++ b0) = some inst → isSvc inst = false

/-- Every 4-byte-aligned word in every `Perm.rx` `PT_LOAD` segment of `img` does not decode to
    `MSR TPIDR_EL0, Xt`. -/
@[expose] def RxNoMsrTpidr (img : ElfImage) : Prop :=
  ∀ reg ∈ img.segments, reg.perm = Perm.rx →
    ∀ k : Nat, (hk : 4 * k + 3 < reg.bytes.length) →
      let b0 := reg.bytes[4 * k]'(by omega)
      let b1 := reg.bytes[4 * k + 1]'(by omega)
      let b2 := reg.bytes[4 * k + 2]'(by omega)
      let b3 := reg.bytes[4 * k + 3]'hk
      ∀ inst, Arm64.decode (b3 ++ b2 ++ b1 ++ b0) = some inst → isMsrTpidrEl0 inst = false

/-- Fast byte-level check that the 4-byte little-endian word `(b0, b1, b2, b3)` is neither
    `SVC #imm16` (`(w &&& 0xffe0001f) == 0xd4000001`) nor `MSR TPIDR_EL0, Xt`
    (`(w &&& 0xffffffe0) == 0xd51bd040`). Checks the top byte `b3` first via `Nat.beq` so >99%
    of instruction words pass in two comparisons with zero `BitVec` allocation. -/
@[expose] def wordBytesNoSvcNoMsrTpidr (b0 b1 b2 b3 : BitVec 8) : Bool :=
  bif Nat.beq b3.toFin.val 212 then
    !(Nat.beq (b2.toFin.val / 32) 0 && Nat.beq (b0.toFin.val % 32) 1)
  else bif Nat.beq b3.toFin.val 213 then
    !(Nat.beq b2.toFin.val 27 && Nat.beq b1.toFin.val 208 && Nat.beq (b0.toFin.val / 32) 2)
  else
    true

end

/-! ## Decoder Characterizations for `SVC` and `MSR TPIDR_EL0` -/

private def isSystemInstr (inst : Instr) : Bool := by
  cases inst
  case system _ _ => exact true
  all_goals exact false

private def isSysRegInstr (inst : Instr) : Bool := by
  cases inst
  case sysReg _ _ _ => exact true
  all_goals exact false

private theorem ite_some_skip {P : Instr → Bool} {c : Prop} [Decidable c]
    {t e : Option Instr} {x : Instr}
    (h : (if c then t else e) = some x) (hp : P x = true)
    (ht : ∀ y, t = some y → P y = false) :
    e = some x := by
  split at h
  · rw [ht x h] at hp
    contradiction
  · exact h

private theorem ite_some_peel {P : Instr → Bool} {G : Prop} {c : Prop} [Decidable c]
    {t e : Option Instr} {x : Instr} (hp : P x = true)
    (ht : ∀ y, t = some y → P y = false)
    (he : e = some x → G) :
    (if c then t else e) = some x → G := fun h =>
  he (ite_some_skip h hp ht)

local macro "peel_non_matching_branches" h:ident hp:ident : tactic =>
  `(tactic| (
    revert $h:ident
    repeat' (
      refine ite_some_peel $hp (fun y hy => ?_) ?_
      focus (
        try dsimp only [mkLoadStoreInst, Option.map] at hy
        repeat' (first | (cases hy <;> rfl) | split at hy)
        done))
    intro $h:ident))

private theorem decode_svc_only {w : BitVec 32} {imm : BitVec 16}
    (h : Arm64.decode w = some (.system false imm)) :
    w &&& 0xffe0001f#32 = 0xd4000001#32 := by
  have hp : isSystemInstr (.system false imm) = true := rfl
  unfold Arm64.decode at h
  dsimp only at h
  have h1 := ite_some_skip h hp fun y hy => by cases hy; rfl
  clear h
  cases hsvc : ((w &&& 0xffe0001f#32) == 0xd4000001#32)
  · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at h1
    cases hbrk : ((w &&& 0xffe0001f#32) == 0xd4200000#32)
    · simp only [hbrk, Bool.false_eq_true, ↓reduceIte] at h1
      peel_non_matching_branches h1 hp
      cases hde : decodeSimdElem w <;> cases hds : decodeSimdScalar w <;> simp [hde, hds] at h1
    · simp only [hbrk, ↓reduceIte] at h1
      cases h1
  · exact beq_iff_eq.mp hsvc

private theorem decode_sysReg_only {w : BitVec 32} {isRead : Bool} {sr : BitVec 15} {rt : Reg}
    (h : Arm64.decode w = some (.sysReg isRead sr rt)) :
    w &&& 0xffd00000#32 = 0xd5100000#32 ∧ w.getLsbD 21 = isRead ∧ w.extractLsb' 5 15 = sr := by
  have hp : isSysRegInstr (.sysReg isRead sr rt) = true := rfl
  unfold Arm64.decode at h
  dsimp only at h
  peel_non_matching_branches h hp
  cases hsr : ((w &&& 0xffd00000#32) == 0xd5100000#32)
  · simp only [hsr, Bool.false_eq_true, ↓reduceIte] at h
    peel_non_matching_branches h hp
    cases hde : decodeSimdElem w <;> cases hds : decodeSimdScalar w <;> simp [hde, hds] at h
  · simp only [hsr, ↓reduceIte, Option.some.injEq, Instr.sysReg.injEq] at h
    exact ⟨beq_iff_eq.mp hsr, h.1, h.2.1⟩

private theorem word4_extract_b3 (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  have h1 : ¬ (24 + i < 8) := by omega
  have h2 : ¬ (24 + i - 8 < 8) := by omega
  have h3 : ¬ (24 + i - 8 - 8 < 8) := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  congr 1; omega

private theorem word4_extract_b2 (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  have h1 : ¬ (16 + i < 8) := by omega
  have h2 : ¬ (16 + i - 8 < 8) := by omega
  have h3 : 16 + i - 8 - 8 < 8 := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  congr 1; omega

private theorem word4_extract_b1 (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  have h1 : ¬ (8 + i < 8) := by omega
  have h2 : 8 + i - 8 < 8 := by omega
  simp only [h1, h2, ↓reduceIte]
  congr 1; omega

private theorem word4_extract_b0 (b0 b1 b2 b3 : BitVec 8) :
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  have h1 : 0 + i < 8 := by omega
  simp only [h1, ↓reduceIte]
  congr 1; omega

private theorem extractLsb'_and (x y : BitVec 32) (start len : Nat) :
    (x &&& y).extractLsb' start len = x.extractLsb' start len &&& y.extractLsb' start len := by
  ext i hi
  simp [BitVec.getElem_extractLsb']

private theorem bv8_and_ff (x : BitVec 8) : x &&& 0xff#8 = x := by
  change x &&& BitVec.allOnes 8 = x
  exact BitVec.and_allOnes

private theorem bv8_and_e0_zero : ∀ x : BitVec 8, x &&& 0xe0#8 = 0#8 → x.toNat < 32 := by decide
private theorem bv8_and_1f_one : ∀ x : BitVec 8, x &&& 0x1f#8 = 1#8 → x.toNat % 32 = 1 := by decide
private theorem bv8_and_e0_40 : ∀ x : BitVec 8, x &&& 0xe0#8 = 0x40#8 → x.toNat / 32 = 2 := by decide

private theorem mask_lo5 : ∀ i : Fin 32, i.val < 5 →
    (0xffffffe0#32 : BitVec 32).getLsbD i.val = false ∧
    (0xd51bd040#32 : BitVec 32).getLsbD i.val = false := by decide

private theorem mask_mid15 : ∀ i : Fin 32, 5 ≤ i.val → i.val < 20 →
    ((0x5e82#15 : BitVec 15).getLsbD (i.val - 5) && (0xffffffe0#32 : BitVec 32).getLsbD i.val) =
      (0xd51bd040#32 : BitVec 32).getLsbD i.val := by decide

private theorem mask_hi : ∀ i : Fin 32, 20 ≤ i.val → i.val ≠ 21 →
    (0xffd00000#32 : BitVec 32).getLsbD i.val = true ∧
    ((0xd5100000#32 : BitVec 32).getLsbD i.val && (0xffffffe0#32 : BitVec 32).getLsbD i.val) =
      (0xd51bd040#32 : BitVec 32).getLsbD i.val := by decide

private theorem wordBytes_svc_false {b0 b1 b2 b3 : BitVec 8}
    (h : (b3 ++ b2 ++ b1 ++ b0) &&& 0xffe0001f#32 = 0xd4000001#32) :
    wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 = false := by
  have hb3_bv : b3 = 0xd4#8 := by
    have h1 := congrArg (BitVec.extractLsb' 24 8) h
    rw [extractLsb'_and, word4_extract_b3] at h1
    have hm : (0xffe0001f#32 : BitVec 32).extractLsb' 24 8 = 0xff#8 := rfl
    have hr : (0xd4000001#32 : BitVec 32).extractLsb' 24 8 = 0xd4#8 := rfl
    rw [hm, hr, bv8_and_ff] at h1
    exact h1
  have hb2_bv : b2 &&& 0xe0#8 = 0#8 := by
    have h1 := congrArg (BitVec.extractLsb' 16 8) h
    rw [extractLsb'_and, word4_extract_b2] at h1
    exact h1
  have hb0_bv : b0 &&& 0x1f#8 = 1#8 := by
    have h1 := congrArg (BitVec.extractLsb' 0 8) h
    rw [extractLsb'_and, word4_extract_b0] at h1
    exact h1
  have hb3 : b3.toNat = 212 := by rw [hb3_bv]; rfl
  have hb2 : b2.toNat < 32 := bv8_and_e0_zero b2 hb2_bv
  have hb0 : b0.toNat % 32 = 1 := bv8_and_1f_one b0 hb0_bv
  unfold wordBytesNoSvcNoMsrTpidr
  change (bif Nat.beq b3.toNat 212 then
      !(Nat.beq (b2.toNat / 32) 0 && Nat.beq (b0.toNat % 32) 1)
    else bif Nat.beq b3.toNat 213 then
      !(Nat.beq b2.toNat 27 && Nat.beq b1.toNat 208 && Nat.beq (b0.toNat / 32) 2)
    else true) = false
  rw [hb3, Nat.div_eq_of_lt hb2, hb0]
  rfl

private theorem wordBytes_msrTpidr_false {b0 b1 b2 b3 : BitVec 8}
    (hm : (b3 ++ b2 ++ b1 ++ b0) &&& 0xffd00000#32 = 0xd5100000#32)
    (hr : (b3 ++ b2 ++ b1 ++ b0).getLsbD 21 = false)
    (hsr : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 5 15 = 0x5e82#15) :
    wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 = false := by
  let w : BitVec 32 := b3 ++ b2 ++ b1 ++ b0
  have hw : w &&& 0xffffffe0#32 = 0xd51bd040#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    by_cases hlt5 : i < 5
    · obtain ⟨hm0, hr0⟩ := mask_lo5 ⟨i, hi⟩ hlt5
      rw [hm0, hr0, Bool.and_false]
    · by_cases hlt20 : i < 20
      · have hsr_i := congrArg (fun x : BitVec 15 => x.getLsbD (i - 5)) hsr
        simp only [BitVec.getLsbD_extractLsb', show i - 5 < 15 by omega, decide_true,
          Bool.true_and, show 5 + (i - 5) = i by omega] at hsr_i
        have hwi : w.getLsbD i = (0x5e82#15 : BitVec 15).getLsbD (i - 5) := hsr_i
        rw [hwi]
        exact mask_mid15 ⟨i, hi⟩ (show 5 ≤ i by omega) hlt20
      · by_cases h21 : i = 21
        · subst h21
          have hwi : w.getLsbD 21 = false := hr
          rw [hwi]; rfl
        · have hm_i := congrArg (fun x : BitVec 32 => x.getLsbD i) hm
          simp only [BitVec.getLsbD_and] at hm_i
          obtain ⟨hmask1, hres⟩ := mask_hi ⟨i, hi⟩ (show 20 ≤ i by omega) h21
          rw [hmask1, Bool.and_true] at hm_i
          have hwi : w.getLsbD i = (0xd5100000#32 : BitVec 32).getLsbD i := hm_i
          rw [hwi]
          exact hres
  have hb3_bv : b3 = 0xd5#8 := by
    have h1 := congrArg (BitVec.extractLsb' 24 8) hw
    rw [extractLsb'_and, word4_extract_b3] at h1
    have hma : (0xffffffe0#32 : BitVec 32).extractLsb' 24 8 = 0xff#8 := rfl
    have hra : (0xd51bd040#32 : BitVec 32).extractLsb' 24 8 = 0xd5#8 := rfl
    rw [hma, hra, bv8_and_ff] at h1
    exact h1
  have hb2_bv : b2 = 0x1b#8 := by
    have h1 := congrArg (BitVec.extractLsb' 16 8) hw
    rw [extractLsb'_and, word4_extract_b2] at h1
    have hma : (0xffffffe0#32 : BitVec 32).extractLsb' 16 8 = 0xff#8 := rfl
    have hra : (0xd51bd040#32 : BitVec 32).extractLsb' 16 8 = 0x1b#8 := rfl
    rw [hma, hra, bv8_and_ff] at h1
    exact h1
  have hb1_bv : b1 = 0xd0#8 := by
    have h1 := congrArg (BitVec.extractLsb' 8 8) hw
    rw [extractLsb'_and, word4_extract_b1] at h1
    have hma : (0xffffffe0#32 : BitVec 32).extractLsb' 8 8 = 0xff#8 := rfl
    have hra : (0xd51bd040#32 : BitVec 32).extractLsb' 8 8 = 0xd0#8 := rfl
    rw [hma, hra, bv8_and_ff] at h1
    exact h1
  have hb0_bv : b0 &&& 0xe0#8 = 0x40#8 := by
    have h1 := congrArg (BitVec.extractLsb' 0 8) hw
    rw [extractLsb'_and, word4_extract_b0] at h1
    exact h1
  have hb3 : b3.toNat = 213 := by rw [hb3_bv]; rfl
  have hb2 : b2.toNat = 27 := by rw [hb2_bv]; rfl
  have hb1 : b1.toNat = 208 := by rw [hb1_bv]; rfl
  have hb0_div : b0.toNat / 32 = 2 := bv8_and_e0_40 b0 hb0_bv
  unfold wordBytesNoSvcNoMsrTpidr
  change (bif Nat.beq b3.toNat 212 then
      !(Nat.beq (b2.toNat / 32) 0 && Nat.beq (b0.toNat % 32) 1)
    else bif Nat.beq b3.toNat 213 then
      !(Nat.beq b2.toNat 27 && Nat.beq b1.toNat 208 && Nat.beq (b0.toNat / 32) 2)
    else true) = false
  rw [hb3, hb2, hb1, hb0_div]
  rfl

public theorem decode_not_isSvc_of_wordBytes {b0 b1 b2 b3 : BitVec 8}
    (hw : wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 = true)
    {inst : Instr} (hd : Arm64.decode (b3 ++ b2 ++ b1 ++ b0) = some inst) :
    isSvc inst = false := by
  cases inst with
  | system isHalt imm =>
    cases isHalt with
    | true => rfl
    | false =>
      have hf := wordBytes_svc_false (decode_svc_only hd)
      rw [hf] at hw
      cases hw
  | _ => rfl

public theorem decode_not_isMsrTpidrEl0_of_wordBytes {b0 b1 b2 b3 : BitVec 8}
    (hw : wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 = true)
    {inst : Instr} (hd : Arm64.decode (b3 ++ b2 ++ b1 ++ b0) = some inst) :
    isMsrTpidrEl0 inst = false := by
  cases inst with
  | sysReg isRead sr rt =>
    cases isRead with
    | true => rfl
    | false =>
      by_cases hsr : sr = 0x5e82#15
      · subst hsr
        obtain ⟨hm, hr, hs⟩ := decode_sysReg_only hd
        have hf := wordBytes_msrTpidr_false hm hr hs
        rw [hf] at hw
        cases hw
      · simp [isMsrTpidrEl0, beq_false_of_ne hsr]
  | _ => rfl

/-! ## Fast Kernel Scanner for `.rx` `PT_LOAD` Segments -/

public noncomputable section

/-- Slow-path exact 4-byte word check (invoked only when `b3 ∈ {0xd4, 0xd5}` or at end-of-list). -/
@[expose] def check1WordSlow : List (BitVec 8) → Option (List (BitVec 8))
  | b0 :: b1 :: b2 :: b3 :: rest =>
    bif wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 then some rest else none
  | _ => none

/-- Fast-path 4-byte word check: drops 4 bytes and returns `rest` directly when
    `b3 ∉ {0xd4, 0xd5}` (checked via a single `b3 / 2 == 106` test) or `b3 = 0xd5 ∧ b2 ≠ 0x1b`,
    and returns `[]` to signal fallback to `check1WordSlow`. Zero `Option` allocations and direct
    `Bool.rec` dispatch in Lean's C++ kernel. -/
@[expose] def drop3FastB3 (xs : List (BitVec 8)) : List (BitVec 8) :=
  @List.rec (BitVec 8) (fun _ => List (BitVec 8)) []
    (fun _ x1 _ =>
    @List.rec (BitVec 8) (fun _ => List (BitVec 8)) []
      (fun _ x2 _ =>
      @List.rec (BitVec 8) (fun _ => List (BitVec 8)) []
        (fun b2 x3 _ =>
        @List.rec (BitVec 8) (fun _ => List (BitVec 8)) []
          (fun b3 rest _ =>
            @Bool.rec (fun _ => List (BitVec 8)) rest
              (@Bool.rec (fun _ => List (BitVec 8)) []
                (@Bool.rec (fun _ => List (BitVec 8)) rest [] (Nat.beq b2.toFin.val 27))
                (Nat.beq b3.toFin.val 213))
              (Nat.beq (Nat.div b3.toFin.val 2) 106))
        x3) x2) x1) xs

@[expose] def fast2W    (xs : List (BitVec 8)) : List (BitVec 8) := seqB drop3FastB3 xs
@[expose] def fast4W    (xs : List (BitVec 8)) : List (BitVec 8) := seqB fast2W xs
@[expose] def fast8W    (xs : List (BitVec 8)) : List (BitVec 8) := seqB fast4W xs
@[expose] def fast16W   (xs : List (BitVec 8)) : List (BitVec 8) := seqB fast8W xs
@[expose] def fast64W   (xs : List (BitVec 8)) : List (BitVec 8) := seqB (seqB fast16W) xs
@[expose] def fast256W  (xs : List (BitVec 8)) : List (BitVec 8) := seqB (seqB fast64W) xs
@[expose] def fast1024W (xs : List (BitVec 8)) : List (BitVec 8) := seqB (seqB fast256W) xs

/-- Check one 4-byte little-endian instruction word at the head of `xs` and return the remaining tail. -/
@[expose] def check1Word (xs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  @List.rec (BitVec 8) (fun _ => Option (List (BitVec 8)))
    (check1WordSlow xs) (fun h t _ => some (h :: t)) (drop3FastB3 xs)

/-- Sequence two word-block checks while forcing the intermediate tail to WHNF. -/
@[expose] def seqWordCheck (step : List (BitVec 8) → Option (List (BitVec 8)))
    (xs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  match step xs with
  | none => none
  | some ys => step ys

@[expose] def check2W    (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check1Word xs
@[expose] def check4W    (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check2W xs
@[expose] def check8W    (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check4W xs
@[expose] def check16W   (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check8W xs
@[expose] def check32W   (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check16W xs

/-- Fast 64-word (256-byte) block check: runs zero-allocation `fast64W` first, falling back to
    `seqWordCheck check32W` only on blocks containing a `0xd4`/`0xd5` candidate or hitting EOF. -/
@[expose] def check64W   (xs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  @List.rec (BitVec 8) (fun _ => Option (List (BitVec 8)))
    (seqWordCheck check32W xs) (fun h t _ => some (h :: t)) (fast64W xs)

@[expose] def check128W  (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check64W xs
@[expose] def check256W  (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check128W xs
@[expose] def check512W  (xs : List (BitVec 8)) : Option (List (BitVec 8)) := seqWordCheck check256W xs

/-- Fast 1024-word (4096-byte page) block check: runs zero-allocation `fast1024W` first, falling
    back to `seqWordCheck check512W` only on pages containing a `0xd4` / `0xd51b` word or EOF. -/
@[expose] def check1024W (xs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  @List.rec (BitVec 8) (fun _ => Option (List (BitVec 8)))
    (seqWordCheck check512W xs) (fun h t _ => some (h :: t)) (fast1024W xs)

/-- Repeat a word-block checker `q` times via primitive `Nat.rec`. -/
@[expose] def iterWordCheck (step : List (BitVec 8) → Option (List (BitVec 8))) :
    Nat → List (BitVec 8) → Option (List (BitVec 8)) :=
  @Nat.rec (fun _ => List (BitVec 8) → Option (List (BitVec 8)))
    (fun xs => some xs)
    (fun _ ih xs =>
      match step xs with
      | none => none
      | some ys => ih ys)

/-- Bounded-depth kernel scanner checking that the first `n` 4-byte little-endian words of `xs`
    satisfy `wordBytesNoSvcNoMsrTpidr`. -/
@[expose] def fastCheckWords (n : Nat) (xs : List (BitVec 8)) : Bool :=
  match iterWordCheck check1024W (n / 1024) xs with
  | none => false
  | some xs1 =>
    withNat (n % 1024) fun r1 =>
    match iterWordCheck check64W (r1 / 64) xs1 with
    | none => false
    | some xs2 =>
      withNat (r1 % 64) fun r2 =>
      match iterWordCheck check4W (r2 / 4) xs2 with
      | none => false
      | some xs3 =>
        (iterWordCheck check1Word (r2 % 4) xs3).isSome

/-- Walk `ePhnum` 56-byte program headers checking every `Perm.rx` `PT_LOAD` segment for absence of
    `SVC` and `MSR TPIDR_EL0`. -/
@[expose] def fastCheckRxPhdrs (bytes : List (BitVec 8)) (fileSize : Nat) :
    Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | n + 1, ph =>
    withNat (listReadU32LE ph 0) fun pType =>
    withNat (listReadU32LE ph 4) fun pFlags =>
    withNat (listReadU64LE ph 8) fun pOffset =>
    withNat (listReadU64LE ph 16) fun pVaddr =>
    withNat (listReadU64LE ph 40) fun pMemsz =>
    let ok :=
      if pType == 1 && pMemsz != 0 &&
         ((pFlags &&& 4) != 0) && ((pFlags &&& 2) == 0) && ((pFlags &&& 1) != 0) then
        withNat (pageAlignDown pVaddr) fun pageStart =>
        withNat (pVaddr - pageStart) fun lead =>
        withNat (Arm64.Process.pageAlignUp (pVaddr + pMemsz) - pageStart) fun regionSize =>
        withNat (pOffset - lead) fun fileStart =>
        withNat (Nat.min regionSize (fileSize - fileStart)) fun avail =>
        withList (fastDropBytes fileStart bytes) fun segBytes =>
        fastCheckWords (avail / 4) segBytes
      else true
    ok && withList (fastDropBytes 56 ph) (fastCheckRxPhdrs bytes fileSize n)

/-- Fast kernel-evaluable checker verifying that every 4-byte-aligned word in every `Perm.rx`
    `PT_LOAD` segment of `elfBytes` is neither `SVC` nor `MSR TPIDR_EL0`. -/
@[expose] def fastCheckRxNoSvcNoMsrTpidr (elfBytes : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes elfBytes) fun fileSize =>
  withNat (listReadU64LE elfBytes 32) fun ePhoff =>
  withNat (listReadU16LE elfBytes 56) fun ePhnum =>
  withList (fastDropBytes ePhoff elfBytes) fun phTable =>
  fastCheckRxPhdrs elfBytes fileSize ePhnum phTable

end

/-! ## Soundness of `fastCheckRxNoSvcNoMsrTpidr` -/

private def WordsOk (xs : List (BitVec 8)) (n : Nat) : Prop :=
  ∀ j : Nat, j < n →
    ∃ (hj : 4 * j + 3 < xs.length),
      wordBytesNoSvcNoMsrTpidr
        (xs[4 * j]'(by omega))
        (xs[4 * j + 1]'(by omega))
        (xs[4 * j + 2]'(by omega))
        (xs[4 * j + 3]'hj) = true

private def BlockCheckSound (step : List (BitVec 8) → Option (List (BitVec 8))) (k : Nat) : Prop :=
  ∀ xs ys, step xs = some ys → ys = xs.drop (4 * k) ∧ WordsOk xs k

private theorem wordsOk_append_drop {xs : List (BitVec 8)} {k1 k2 : Nat}
    (h1 : WordsOk xs k1) (h2 : WordsOk (xs.drop (4 * k1)) k2) :
    WordsOk xs (k1 + k2) := by
  intro j hj
  by_cases hlt : j < k1
  · exact h1 j hlt
  · obtain ⟨hdrop_lt, hok⟩ := h2 (j - k1) (by omega)
    rw [List.length_drop] at hdrop_lt
    have hidx : 4 * k1 + 4 * (j - k1) = 4 * j := by omega
    refine ⟨by omega, ?_⟩
    simpa only [List.getElem_drop, hidx, show 4 * k1 + (4 * (j - k1) + 1) = 4 * j + 1 by omega,
      show 4 * k1 + (4 * (j - k1) + 2) = 4 * j + 2 by omega,
      show 4 * k1 + (4 * (j - k1) + 3) = 4 * j + 3 by omega] using hok

private def FastBlockSound (step : List (BitVec 8) → List (BitVec 8)) (k : Nat) : Prop :=
  ∀ xs h t, step xs = h :: t → h :: t = xs.drop (4 * k) ∧ WordsOk xs k

private theorem drop3FastB3_sound : FastBlockSound drop3FastB3 1 := by
  intro xs h t heq
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · unfold drop3FastB3 at heq
    dsimp only at heq
    cases hdiv : Nat.beq (Nat.div b3.toFin.val 2) 106 with
    | false =>
      rw [hdiv] at heq; dsimp only at heq
      have hnd : b3.toFin.val / 2 ≠ 106 := by
        intro heq'; rw [show Nat.div b3.toFin.val 2 = 106 from heq'] at hdiv; cases hdiv
      have hne212 : Nat.beq b3.toFin.val 212 = false := by
        cases h212 : Nat.beq b3.toFin.val 212
        · rfl
        · have := Nat.eq_of_beq_eq_true h212; omega
      have hne213 : Nat.beq b3.toFin.val 213 = false := by
        cases h213 : Nat.beq b3.toFin.val 213
        · rfl
        · have := Nat.eq_of_beq_eq_true h213; omega
      refine ⟨heq.symm, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨by simp, ?_⟩
      change wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 = true
      unfold wordBytesNoSvcNoMsrTpidr
      rw [hne212, hne213]; rfl
    | true =>
      rw [hdiv] at heq; dsimp only at heq
      cases h213 : Nat.beq b3.toFin.val 213 with
      | false => rw [h213] at heq; cases heq
      | true =>
        rw [h213] at heq; dsimp only at heq
        have hne212 : Nat.beq b3.toFin.val 212 = false := by
          have hb : b3.toFin.val = 213 := Nat.eq_of_beq_eq_true h213
          rw [hb]; rfl
        cases h27 : Nat.beq b2.toFin.val 27 with
        | true => rw [h27] at heq; cases heq
        | false =>
          rw [h27] at heq; dsimp only at heq
          refine ⟨heq.symm, fun j hj => ?_⟩
          have hj0 : j = 0 := by omega
          subst hj0
          refine ⟨by simp, ?_⟩
          change wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 = true
          unfold wordBytesNoSvcNoMsrTpidr
          rw [hne212, h213, h27]; rfl

private theorem seqB_fast_sound {step : List (BitVec 8) → List (BitVec 8)} {k : Nat}
    (hs : FastBlockSound step k) : FastBlockSound (seqB step) (2 * k) := by
  intro xs h t heq
  unfold seqB at heq
  cases h1 : step xs with
  | nil => rw [h1] at heq; cases heq
  | cons h1' t1' =>
    rw [h1] at heq; dsimp only at heq
    obtain ⟨hdrop1, hw1⟩ := hs xs h1' t1' h1
    obtain ⟨hdrop2, hw2⟩ := hs (h1' :: t1') h t heq
    rw [hdrop1, List.drop_drop] at hdrop2
    have hmul : 4 * (2 * k) = 4 * k + 4 * k := by omega
    rw [← hmul] at hdrop2
    refine ⟨hdrop2, ?_⟩
    have h2k : 2 * k = k + k := by omega
    rw [h2k]
    exact wordsOk_append_drop hw1 (hdrop1 ▸ hw2)

private theorem fast2W_sound    : FastBlockSound fast2W 2       := seqB_fast_sound drop3FastB3_sound
private theorem fast4W_sound    : FastBlockSound fast4W 4       := seqB_fast_sound fast2W_sound
private theorem fast8W_sound    : FastBlockSound fast8W 8       := seqB_fast_sound fast4W_sound
private theorem fast16W_sound   : FastBlockSound fast16W 16     := seqB_fast_sound fast8W_sound
private theorem fast64W_sound   : FastBlockSound fast64W 64     := seqB_fast_sound (seqB_fast_sound fast16W_sound)
private theorem fast256W_sound  : FastBlockSound fast256W 256   := seqB_fast_sound (seqB_fast_sound fast64W_sound)
private theorem fast1024W_sound : FastBlockSound fast1024W 1024 := seqB_fast_sound (seqB_fast_sound fast256W_sound)

private theorem check1WordSlow_sound : BlockCheckSound check1WordSlow 1 := by
  intro xs ys h
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · unfold check1WordSlow at h
    dsimp only at h
    cases hw : wordBytesNoSvcNoMsrTpidr b0 b1 b2 b3 with
    | false => rw [hw] at h; cases h
    | true =>
      rw [hw] at h
      injection h with hys; subst hys
      refine ⟨rfl, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      exact ⟨by simp, hw⟩

private theorem check1Word_sound : BlockCheckSound check1Word 1 := by
  intro xs ys h
  unfold check1Word at h
  cases hf : drop3FastB3 xs with
  | nil => rw [hf] at h; exact check1WordSlow_sound xs ys h
  | cons hd tl =>
    rw [hf] at h; dsimp only at h
    injection h with hys; subst hys
    exact drop3FastB3_sound xs hd tl hf

private theorem seqWordCheck_sound {step : List (BitVec 8) → Option (List (BitVec 8))} {k : Nat}
    (hs : BlockCheckSound step k) : BlockCheckSound (seqWordCheck step) (2 * k) := by
  intro xs zs h
  unfold seqWordCheck at h
  cases h1 : step xs with
  | none => rw [h1] at h; cases h
  | some ys =>
    rw [h1] at h
    obtain ⟨hys, hw1⟩ := hs xs ys h1
    obtain ⟨hzs, hw2⟩ := hs ys zs h
    subst hys
    rw [List.drop_drop] at hzs
    have hmul : 4 * (2 * k) = 4 * k + 4 * k := by omega
    rw [← hmul] at hzs
    refine ⟨hzs, ?_⟩
    have h2k : 2 * k = k + k := by omega
    rw [h2k]
    exact wordsOk_append_drop hw1 hw2

private theorem check2W_sound    : BlockCheckSound check2W 2       := seqWordCheck_sound check1Word_sound
private theorem check4W_sound    : BlockCheckSound check4W 4       := seqWordCheck_sound check2W_sound
private theorem check8W_sound    : BlockCheckSound check8W 8       := seqWordCheck_sound check4W_sound
private theorem check16W_sound   : BlockCheckSound check16W 16     := seqWordCheck_sound check8W_sound
private theorem check32W_sound   : BlockCheckSound check32W 32     := seqWordCheck_sound check16W_sound
private theorem check64W_sound   : BlockCheckSound check64W 64 := by
  intro xs ys h
  unfold check64W at h
  cases hf : fast64W xs with
  | nil => rw [hf] at h; exact seqWordCheck_sound check32W_sound xs ys h
  | cons hd tl =>
    rw [hf] at h; dsimp only at h
    injection h with hys; subst hys
    exact fast64W_sound xs hd tl hf
private theorem check128W_sound  : BlockCheckSound check128W 128   := seqWordCheck_sound check64W_sound
private theorem check256W_sound  : BlockCheckSound check256W 256   := seqWordCheck_sound check128W_sound
private theorem check512W_sound  : BlockCheckSound check512W 512   := seqWordCheck_sound check256W_sound
private theorem check1024W_sound : BlockCheckSound check1024W 1024 := by
  intro xs ys h
  unfold check1024W at h
  cases hf : fast1024W xs with
  | nil => rw [hf] at h; exact seqWordCheck_sound check512W_sound xs ys h
  | cons hd tl =>
    rw [hf] at h; dsimp only at h
    injection h with hys; subst hys
    exact fast1024W_sound xs hd tl hf

private theorem iterWordCheck_sound {step : List (BitVec 8) → Option (List (BitVec 8))} {k : Nat}
    (hs : BlockCheckSound step k) :
    ∀ (q : Nat) (xs ys : List (BitVec 8)),
      iterWordCheck step q xs = some ys → ys = xs.drop (4 * (q * k)) ∧ WordsOk xs (q * k)
  | 0, xs, ys, h => by
    change some xs = some ys at h
    injection h with hys; subst hys
    exact ⟨by simp, fun _ hj => by omega⟩
  | q + 1, xs, ys, h => by
    change (match step xs with | none => none | some y => iterWordCheck step q y) = some ys at h
    cases h1 : step xs with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1] at h
      obtain ⟨hmid, hw1⟩ := hs xs mid h1
      obtain ⟨hys, hw2⟩ := iterWordCheck_sound hs q mid ys h
      subst hmid
      rw [List.drop_drop] at hys
      have hmul : 4 * ((q + 1) * k) = 4 * k + 4 * (q * k) := by
        rw [Nat.succ_mul q k, Nat.mul_add 4, Nat.add_comm]
      rw [← hmul] at hys
      refine ⟨hys, ?_⟩
      have hadd : (q + 1) * k = k + q * k := by rw [Nat.succ_mul q k, Nat.add_comm]
      rw [hadd]
      exact wordsOk_append_drop hw1 hw2

private theorem fastCheckWords_sound {n : Nat} {xs : List (BitVec 8)}
    (h : fastCheckWords n xs = true) : WordsOk xs n := by
  unfold fastCheckWords at h
  simp only [withNat_eq] at h
  cases h0 : iterWordCheck check1024W (n / 1024) xs with
  | none => rw [h0] at h; cases h
  | some xs1 =>
    rw [h0] at h; dsimp only at h
    obtain ⟨hxs1, hw0⟩ := iterWordCheck_sound check1024W_sound (n / 1024) xs xs1 h0
    cases h1 : iterWordCheck check64W ((n % 1024) / 64) xs1 with
    | none => rw [h1] at h; cases h
    | some xs2 =>
      rw [h1] at h; dsimp only at h
      obtain ⟨hxs2, hw1⟩ := iterWordCheck_sound check64W_sound ((n % 1024) / 64) xs1 xs2 h1
      cases h2 : iterWordCheck check4W (((n % 1024) % 64) / 4) xs2 with
      | none => rw [h2] at h; cases h
      | some xs3 =>
        rw [h2] at h; dsimp only at h
        obtain ⟨hxs3, hw2⟩ := iterWordCheck_sound check4W_sound (((n % 1024) % 64) / 4) xs2 xs3 h2
        cases h3 : iterWordCheck check1Word (((n % 1024) % 64) % 4) xs3 with
        | none => rw [h3] at h; cases h
        | some xs4 =>
          obtain ⟨_, hw3⟩ := iterWordCheck_sound check1Word_sound (((n % 1024) % 64) % 4) xs3 xs4 h3
          subst hxs1 hxs2 hxs3
          rw [List.drop_drop] at hw2 hw3
          rw [List.drop_drop] at hw3
          have hw01 := wordsOk_append_drop hw0 hw1
          have hw012 : WordsOk xs (n / 1024 * 1024 + (n % 1024) / 64 * 64 + ((n % 1024) % 64) / 4 * 4) :=
            wordsOk_append_drop hw01 (by
              have heq : 4 * (n / 1024 * 1024 + (n % 1024) / 64 * 64) =
                  4 * (n / 1024 * 1024) + 4 * ((n % 1024) / 64 * 64) := by omega
              rw [heq]; exact hw2)
          have hwAll := wordsOk_append_drop hw012 (by
            have heq : 4 * (n / 1024 * 1024 + (n % 1024) / 64 * 64 + ((n % 1024) % 64) / 4 * 4) =
                4 * (n / 1024 * 1024) + (4 * ((n % 1024) / 64 * 64) +
                  4 * (((n % 1024) % 64) / 4 * 4)) := by omega
            rw [heq]; exact hw3)
          have hsum : n / 1024 * 1024 + (n % 1024) / 64 * 64 + ((n % 1024) % 64) / 4 * 4 +
              ((n % 1024) % 64) % 4 * 1 = n := by omega
          rwa [hsum] at hwAll

private theorem except_ite_err_ok_ns {ε α : Type} {c : Prop} [Decidable c]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if c then Except.error msg else k) = Except.ok v) :
    ¬ c ∧ k = Except.ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem except_bind_ok_ns {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = Except.ok v) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok v := by
  cases m with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem insertRegionSorted_mem_elim_ns {reg : Snapshot.Region} {regs : List Snapshot.Region}
    {r : Snapshot.Region} (hr : r ∈ insertRegionSorted reg regs) :
    r = reg ∨ r ∈ regs := by
  induction regs with
  | nil => simpa [insertRegionSorted] using hr
  | cons q qs ih =>
    unfold insertRegionSorted at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih hrest with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hq)

private def SegWordsOk (reg : Snapshot.Region) : Prop :=
  ∀ k : Nat, (hk : 4 * k + 3 < reg.bytes.length) →
    wordBytesNoSvcNoMsrTpidr
      (reg.bytes[4 * k]'(by omega))
      (reg.bytes[4 * k + 1]'(by omega))
      (reg.bytes[4 * k + 2]'(by omega))
      (reg.bytes[4 * k + 3]'hk) = true

private theorem segWordsOk_of_fileBytes_pad {bytes : List (BitVec 8)} {fileStart regionSize : Nat}
    (hw : WordsOk (bytes.drop fileStart) (Nat.min regionSize (bytes.length - fileStart) / 4)) :
    let avail := Nat.min regionSize (bytes.length - fileStart)
    let fileBytes := (bytes.drop fileStart).take avail
    let padLen := regionSize - avail
    let regBytes := if padLen == 0 then fileBytes else fileBytes ++ List.replicate padLen 0#8
    ∀ k : Nat, (hk : 4 * k + 3 < regBytes.length) →
      wordBytesNoSvcNoMsrTpidr
        (regBytes[4 * k]'(by omega))
        (regBytes[4 * k + 1]'(by omega))
        (regBytes[4 * k + 2]'(by omega))
        (regBytes[4 * k + 3]'hk) = true := by
  intro avail fileBytes padLen regBytes k hk
  have hfb_len : fileBytes.length = avail := by
    dsimp only [fileBytes, avail]
    rw [List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.min_le_right _ _)
  by_cases hlt : 4 * k + 3 < avail
  · have hav_le : avail ≤ bytes.length - fileStart := Nat.min_le_right _ _
    have hk_div : k < Nat.min regionSize (bytes.length - fileStart) / 4 := by
      change 4 * k + 3 < Nat.min regionSize (bytes.length - fileStart) at hlt
      omega
    obtain ⟨hdrop_lt, hok⟩ := hw k hk_div
    have hidx : ∀ j, (hj : j < avail) → (hj' : j < regBytes.length) →
        regBytes[j]'hj' = (bytes.drop fileStart)[j]'(by
          rw [List.length_drop]; exact Nat.lt_of_lt_of_le hj hav_le) := by
      intro j hj hj'
      dsimp only [regBytes]
      by_cases hp : (padLen == 0) = true
      · simp only [hp, ↓reduceIte, fileBytes, List.getElem_take]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        rw [List.getElem_append_left (by omega)]
        simp only [fileBytes, List.getElem_take]
    rw [hidx (4 * k) (by omega) (by omega),
        hidx (4 * k + 1) (by omega) (by omega),
        hidx (4 * k + 2) (by omega) (by omega),
        hidx (4 * k + 3) (by omega) hk]
    exact hok
  · have hzero : regBytes[4 * k + 3]'hk = 0#8 := by
      dsimp only [regBytes] at hk ⊢
      by_cases hp : (padLen == 0) = true
      · simp only [hp, ↓reduceIte, hfb_len] at hk
        omega
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        rw [List.getElem_append_right (by omega), List.getElem_replicate]
    rw [hzero]
    rfl

private theorem parseProgramHeader_rx_wordsOk (bytes : List (BitVec 8))
    (ePhoff ePhBytes : Nat) (ph : List (BitVec 8))
    (accRegs regs' : List Snapshot.Region) (accPhdr phdr' : BitVec 64) (accMax mx' : Nat)
    (hacc : ∀ r ∈ accRegs, r.perm = Perm.rx → SegWordsOk r)
    (hok :
      (if (listReadU32LE ph 0 == 1 && listReadU64LE ph 40 != 0 &&
          ((listReadU32LE ph 4 &&& 4) != 0) && ((listReadU32LE ph 4 &&& 2) == 0) &&
          ((listReadU32LE ph 4 &&& 1) != 0)) = true then
        fastCheckWords
          (Nat.min
            (Arm64.Process.pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) -
              pageAlignDown (listReadU64LE ph 16))
            (bytes.length - (listReadU64LE ph 8 - (listReadU64LE ph 16 - pageAlignDown (listReadU64LE ph 16)))) / 4)
          (bytes.drop (listReadU64LE ph 8 - (listReadU64LE ph 16 - pageAlignDown (listReadU64LE ph 16))))
      else true) = true)
    (h : parseProgramHeader bytes bytes.length ph ePhoff ePhBytes accRegs accPhdr accMax =
      .ok (regs', phdr', mx')) :
    ∀ r ∈ regs', r.perm = Perm.rx → SegWordsOk r := by
  unfold parseProgramHeader parseProgramHeaderFor arm64ElfCfg at h
  dsimp only at h
  simp only [Bool.true_and] at h
  by_cases h0 : (listReadU32LE ph 0 == 0) = true
  · rw [h0] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at h0; rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (listReadU32LE ph 0 == 2) = true
  · rw [h2] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h2; rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (listReadU32LE ph 0 == 3) = true
  · rw [h3] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h3; rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (listReadU32LE ph 0 == 6) = true
  · rw [h6] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at h6; rw [h6] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hst : (listReadU32LE ph 0 == 0x6474e551) = true
  · rw [hst] at h; simp only [↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_ns h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at hst; rw [hst] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hign : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 || listReadU32LE ph 0 == 0x70000002) = true
  · rw [hign] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at hign; rw [hign] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (listReadU32LE ph 0 == 1) = true
  · rw [h1] at h; simp only [↓reduceIte] at h
    by_cases hmz : (listReadU64LE ph 40 == 0) = true
    · rw [hmz] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ hacc
    simp only [Bool.not_eq_true] at hmz; rw [hmz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_ns h; have ⟨hfle, h⟩ := except_ite_err_ok_ns h
    have ⟨_, h⟩ := except_ite_err_ok_ns h; have ⟨_, h⟩ := except_ite_err_ok_ns h
    have ⟨_, h⟩ := except_ite_err_ok_ns h; have ⟨_, h⟩ := except_ite_err_ok_ns h
    have ⟨hro_eq, h⟩ := except_ite_err_ok_ns h; have ⟨_, h⟩ := except_ite_err_ok_ns h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    intro r hr hrx
    rw [← h.1] at hr
    rcases insertRegionSorted_mem_elim_ns hr with rfl | hq
    · have hr_t : ((listReadU32LE ph 4 &&& 4) != 0) = true := congrArg (·.r) hrx
      have hw_f : ((listReadU32LE ph 4 &&& 2) != 0) = false := congrArg (·.w) hrx
      have hx_t : ((listReadU32LE ph 4 &&& 1) != 0) = true := congrArg (·.x) hrx
      have hw0 : ((listReadU32LE ph 4 &&& 2) == 0) = true := by simpa [bne] using hw_f
      have hmz_ne : (listReadU64LE ph 40 != 0) = true := by simp [bne, hmz]
      simp only [h1, hmz_ne, hr_t, hw0, hx_t, Bool.and_self, ↓reduceIte] at hok
      have hfm_eq : listReadU64LE ph 32 = listReadU64LE ph 40 := by
        simp only [hw_f, Bool.not_false, Bool.and_true, decide_eq_true_eq] at hro_eq
        omega
      have hfm_b : (listReadU64LE ph 32 == listReadU64LE ph 40) = true := beq_iff_eq.mpr hfm_eq
      unfold SegWordsOk
      dsimp only
      simp only [hfm_b, ↓reduceIte]
      exact segWordsOk_of_fileBytes_pad (fastCheckWords_sound hok)
    · exact hacc r hq hrx
  · simp only [Bool.not_eq_true] at h1; rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem fastCheckRxPhdrs_sound (bytes : List (BitVec 8)) (ePhoff ePhBytes : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMax mx' : Nat),
      (∀ r ∈ accRegs, r.perm = Perm.rx → SegWordsOk r) →
      parseProgramHeaders bytes bytes.length ePhoff ePhBytes n phTable accRegs accPhdr accMax =
        .ok (regs', phdr', mx') →
      fastCheckRxPhdrs bytes bytes.length n phTable = true →
      ∀ r ∈ regs', r.perm = Perm.rx → SegWordsOk r
  | 0, _, accRegs, _, _, _, _, _, hacc, h, _ => by
    simp only [parseProgramHeaders, parseProgramHeadersFor, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMax, mx', hacc, h, hf => by
    unfold fastCheckRxPhdrs at hf
    simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hf
    have ⟨hf1, hf2⟩ := (Bool.and_eq_true _ _).mp hf
    unfold parseProgramHeaders parseProgramHeadersFor at h
    obtain ⟨⟨r1, p1, m1⟩, h1, h2⟩ := except_bind_ok_ns h
    exact fastCheckRxPhdrs_sound bytes ePhoff ePhBytes n (phTable.drop 56)
      r1 regs' p1 phdr' m1 mx'
      (parseProgramHeader_rx_wordsOk bytes ePhoff ePhBytes phTable accRegs r1 accPhdr p1
        accMax m1 hacc hf1 h1)
      h2 hf2

/-- Soundness of `fastCheckRxNoSvcNoMsrTpidr`: derives `RxNoSvc img ∧ RxNoMsrTpidr img` from
    `ElfImage.parse elfBytes = .ok img` and `fastCheckRxNoSvcNoMsrTpidr elfBytes = true`. -/
public theorem rxNoSvcNoMsrTpidr_of_fastCheck {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastCheckRxNoSvcNoMsrTpidr elfBytes = true) :
    RxNoSvc img ∧ RxNoMsrTpidr img := by
  have hph : ∃ phdr maxEnd,
      parseProgramHeaders elfBytes elfBytes.length (listReadU64LE elfBytes 32)
        (listReadU16LE elfBytes 56 * 56) (listReadU16LE elfBytes 56)
        (elfBytes.drop (listReadU64LE elfBytes 32)) [] 0#64 0 = .ok (img.segments, phdr, maxEnd) := by
    unfold ElfImage.parse ElfImage.parseFor at hparse; dsimp only at hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
    obtain ⟨⟨regs, phdr, maxEnd⟩, h1, hrest⟩ := except_bind_ok_ns hparse
    obtain ⟨_, _, hfinal⟩ := except_bind_ok_ns hrest
    have ⟨_, hfinal⟩ := except_ite_err_ok_ns hfinal
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfinal
    subst hfinal
    exact ⟨phdr, maxEnd, h1⟩
  obtain ⟨phdr, maxEnd, hph⟩ := hph
  unfold fastCheckRxNoSvcNoMsrTpidr at hcheck
  simp only [withNat_eq, withList_eq, fastLenBytes_eq_length, fastDropBytes_eq_drop] at hcheck
  have hall := fastCheckRxPhdrs_sound elfBytes (listReadU64LE elfBytes 32)
    (listReadU16LE elfBytes 56 * 56) (listReadU16LE elfBytes 56)
    (elfBytes.drop (listReadU64LE elfBytes 32)) [] img.segments 0#64 phdr 0 maxEnd
    (fun _ h => nomatch h) hph hcheck
  refine ⟨fun reg hmem hrx k hk inst hd => ?_, fun reg hmem hrx k hk inst hd => ?_⟩
  · exact decode_not_isSvc_of_wordBytes (hall reg hmem hrx k hk) hd
  · exact decode_not_isMsrTpidrEl0_of_wordBytes (hall reg hmem hrx k hk) hd

/-! ## Single-Step & Multi-Step Preservation Under `Program.pureMem` -/

private theorem perm_write8_eq (m : Memory) (addr : BitVec 64) (val : BitVec 8) :
    (m.write8 addr val).perm = m.perm := by
  funext a
  unfold Mem.perm Mem.write8
  by_cases ha : a = addr
  · subst ha
    simp only [↓reduceIte]
    cases hc : m.cells a with
    | none => rfl
    | some p => rcases p with ⟨mp, b⟩; cases mp <;> rfl
  · simp [ha]

private theorem allPerm_write8_eq (m : Memory) (p : Option Perm → Bool)
    (addr : BitVec 64) (val : BitVec 8) :
    ∀ (n : Nat) (a : BitVec 64), (m.write8 addr val).allPerm p a n = m.allPerm p a n
  | 0, _ => rfl
  | n + 1, a => by simp [Mem.allPerm, perm_write8_eq, allPerm_write8_eq m p addr val n]

private theorem canWrite_write8_eq (m : Memory) (addr : BitVec 64) (val : BitVec 8)
    (a : BitVec 64) (n : Nat) :
    (m.write8 addr val).canWrite a n = m.canWrite a n :=
  allPerm_write8_eq m _ addr val n a

private theorem allPerm_add (m : Memory) (p : Option Perm → Bool) :
    ∀ (n1 n2 : Nat) (a : BitVec 64),
      m.allPerm p a (n1 + n2) = (m.allPerm p a n1 && m.allPerm p (a + BitVec.ofNat 64 n1) n2)
  | 0, n2, a => by simp [Mem.allPerm]
  | n1 + 1, n2, a => by
    rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
    simp only [Mem.allPerm, allPerm_add m p n1 n2 (a + 1#64), Bool.and_assoc]
    congr 2
    rw [BitVec.add_assoc]
    congr 1
    bv_omega

private theorem canWrite_split {m : Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h : m.canWrite a (n1 + n2) = true) :
    m.canWrite a n1 = true ∧ m.canWrite (a + BitVec.ofNat 64 n1) n2 = true := by
  unfold Mem.canWrite at h ⊢
  rw [allPerm_add] at h
  exact (Bool.and_eq_true _ _).mp h

private def MemInv (m m' : Memory) : Prop :=
  m'.perm = m.perm ∧ ∀ a, m.Frozen a → m'.cells a = m.cells a

private theorem memInv_refl (m : Memory) : MemInv m m := ⟨rfl, fun _ _ => rfl⟩

private theorem memInv_trans {m1 m2 m3 : Memory} (h12 : MemInv m1 m2) (h23 : MemInv m2 m3) :
    MemInv m1 m3 :=
  ⟨h23.1.trans h12.1, fun a hf =>
    have hf2 : m2.Frozen a := by unfold Mem.Frozen at hf ⊢; rw [h12.1]; exact hf
    (h23.2 a hf2).trans (h12.2 a hf)⟩

private theorem memInv_canWrite_eq {m1 m2 : Memory} (h : MemInv m1 m2) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  have hrec : ∀ k x, m2.allPerm (fun p => p.w && !p.x) x k = m1.allPerm (fun p => p.w && !p.x) x k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; simp [Mem.allPerm, h.1, ih]
  exact hrec n a

private theorem memInv_write8 {m : Memory} {addr : BitVec 64} (hcw : m.canWrite addr 1 = true)
    (val : BitVec 8) : MemInv m (m.write8 addr val) := by
  refine ⟨perm_write8_eq m addr val, fun a hf => ?_⟩
  unfold Mem.write8
  by_cases ha : a = addr
  · subst ha
    exfalso
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_true, Bool.and_eq_true] at hcw
    unfold Mem.Frozen at hf
    cases hp : m.perm a with
    | none => rw [hp] at hf; cases hf
    | some p =>
      rw [hp] at hcw hf
      simp only [Option.w] at hcw
      simp only [Option.frozen, Perm.frozen, hcw.1, Bool.not_true, Bool.and_false] at hf
      cases hf
  · simp [ha]

private theorem canWrite_at_offset {m : Memory} {addr : BitVec 64} {n i : Nat}
    (hcw : m.canWrite addr n = true) (hi : i < n) :
    m.canWrite (addr + BitVec.ofNat 64 i) 1 = true := by
  have h1 : n = i + (1 + (n - i - 1)) := by omega
  rw [h1] at hcw
  have h2 := (canWrite_split hcw).2
  exact (canWrite_split h2).1

private theorem memInv_write8_at {m : Memory} {addr : BitVec 64} {n i : Nat}
    (hcw : m.canWrite addr n = true) (hi : i < n) (val : BitVec 8) :
    MemInv m (m.write8 (addr + BitVec.ofNat 64 i) val) :=
  memInv_write8 (canWrite_at_offset hcw hi) val

private theorem memInv_write16 {m : Memory} {addr : BitVec 64} (hcw : m.canWrite addr 2 = true)
    (val : BitVec 16) : MemInv m (m.write16 addr val) := by
  have i0 := memInv_write8_at hcw (i := 0) (by omega) (val.extractLsb' 0 8)
  have i1 := memInv_write8_at (by rw [memInv_canWrite_eq i0]; exact hcw) (i := 1) (by omega) (val.extractLsb' 8 8)
  exact memInv_trans i0 i1

private theorem memInv_write32 {m : Memory} {addr : BitVec 64} (hcw : m.canWrite addr 4 = true)
    (val : BitVec 32) : MemInv m (m.write32 addr val) := by
  have i0 := memInv_write8_at hcw (i := 0) (by omega) (val.extractLsb' 0 8)
  have i1 := memInv_write8_at (by rw [memInv_canWrite_eq i0]; exact hcw) (i := 1) (by omega) (val.extractLsb' 8 8)
  have i01 := memInv_trans i0 i1
  have i2 := memInv_write8_at (by rw [memInv_canWrite_eq i01]; exact hcw) (i := 2) (by omega) (val.extractLsb' 16 8)
  have i012 := memInv_trans i01 i2
  have i3 := memInv_write8_at (by rw [memInv_canWrite_eq i012]; exact hcw) (i := 3) (by omega) (val.extractLsb' 24 8)
  exact memInv_trans i012 i3

private theorem memInv_write64 {m : Memory} {addr : BitVec 64} (hcw : m.canWrite addr 8 = true)
    (val : BitVec 64) : MemInv m (m.write64 addr val) := by
  have i0 := memInv_write8_at hcw (i := 0) (by omega) (val.extractLsb' 0 8)
  have i1 := memInv_write8_at (by rw [memInv_canWrite_eq i0]; exact hcw) (i := 1) (by omega) (val.extractLsb' 8 8)
  have i01 := memInv_trans i0 i1
  have i2 := memInv_write8_at (by rw [memInv_canWrite_eq i01]; exact hcw) (i := 2) (by omega) (val.extractLsb' 16 8)
  have i012 := memInv_trans i01 i2
  have i3 := memInv_write8_at (by rw [memInv_canWrite_eq i012]; exact hcw) (i := 3) (by omega) (val.extractLsb' 24 8)
  have i0123 := memInv_trans i012 i3
  have i4 := memInv_write8_at (by rw [memInv_canWrite_eq i0123]; exact hcw) (i := 4) (by omega) (val.extractLsb' 32 8)
  have i01234 := memInv_trans i0123 i4
  have i5 := memInv_write8_at (by rw [memInv_canWrite_eq i01234]; exact hcw) (i := 5) (by omega) (val.extractLsb' 40 8)
  have i012345 := memInv_trans i01234 i5
  have i6 := memInv_write8_at (by rw [memInv_canWrite_eq i012345]; exact hcw) (i := 6) (by omega) (val.extractLsb' 48 8)
  have i0123456 := memInv_trans i012345 i6
  have i7 := memInv_write8_at (by rw [memInv_canWrite_eq i0123456]; exact hcw) (i := 7) (by omega) (val.extractLsb' 56 8)
  exact memInv_trans i0123456 i7

private theorem memInv_write128 {m : Memory} {addr : BitVec 64} (hcw : m.canWrite addr 16 = true)
    (val : BitVec 128) : MemInv m (m.write128 addr val) := by
  obtain ⟨hlo, hhi⟩ := canWrite_split (n1 := 8) (n2 := 8) hcw
  have i0 := memInv_write64 hlo (val.extractLsb' 0 64)
  have i1 := memInv_write64 (by rw [memInv_canWrite_eq i0]; exact hhi) (val.extractLsb' 64 64)
  exact memInv_trans i0 i1

private theorem memInv_writeSized {m : Memory} {sz : MemWidth} {addr : BitVec 64}
    (hcw : m.canWrite addr sz.bytes = true) (val : BitVec 64) :
    MemInv m (m.writeSized sz addr val) := by
  cases sz with
  | B8  => exact memInv_write8 hcw _
  | H16 => exact memInv_write16 hcw _
  | W32 => exact memInv_write32 hcw _
  | X64 => exact memInv_write64 hcw _

private theorem memInv_writeSimdSized {m : Memory} {sz : SimdMemSize} {addr : BitVec 64}
    (hcw : m.canWrite addr sz.bytes = true) (val : BitVec 128) :
    MemInv m (m.writeSimdSized sz addr val) := by
  cases sz with
  | B8   => exact memInv_write8 hcw _
  | H16  => exact memInv_write16 hcw _
  | S32  => exact memInv_write32 hcw _
  | D64  => exact memInv_write64 hcw _
  | Q128 => exact memInv_write128 hcw _

private theorem memInv_simdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      m.canWrite ea (k * sz.bytes) = true →
      MemInv m (simdStoreRegs sz rd k vt ea m)
  | 0, _, _, m, _ => memInv_refl m
  | k + 1, vt, ea, m, hcw => by
    unfold simdStoreRegs
    have hadd : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by rw [Nat.succ_mul]; omega
    rw [hadd] at hcw
    obtain ⟨hhead, htail⟩ := canWrite_split hcw
    have i0 := memInv_writeSimdSized hhead (rd vt)
    have htail' : (m.writeSimdSized sz ea (rd vt)).canWrite (ea + BitVec.ofNat 64 sz.bytes) (k * sz.bytes) = true := by
      rw [memInv_canWrite_eq i0]; exact htail
    exact memInv_trans i0 (memInv_simdStoreRegs sz rd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _ htail')

private def StateInv (s s' : State) : Prop :=
  MemInv s.mem s'.mem ∧ s'.trace = s.trace ∧ s'.tpidrEl0 = s.tpidrEl0

private theorem stateInv_refl (s : State) : StateInv s s := ⟨memInv_refl s.mem, rfl, rfl⟩

private theorem stateInv_trans {s1 s2 s3 : State} (h1 : StateInv s1 s2) (h2 : StateInv s2 s3) :
    StateInv s1 s3 :=
  ⟨memInv_trans h1.1 h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

private theorem stateInv_advancePC {s s' : State} (h : StateInv s s') : StateInv s s'.advancePC := h
private theorem stateInv_setPC {s s' : State} {pc : BitVec 64} (h : StateInv s s') :
    StateInv s (s'.setPC pc) := h
private theorem stateInv_writeReg64 {s s' : State} {r : Reg} {v : BitVec 64} (h : StateInv s s') :
    StateInv s (s'.writeReg64 r v) := by cases r <;> exact h
private theorem stateInv_writeReg {s s' : State} {w : Width} {r : Reg} {v : BitVec 64}
    (h : StateInv s s') : StateInv s (s'.writeReg w r v) := stateInv_writeReg64 h
private theorem stateInv_writeVReg128 {s s' : State} {r : BitVec 5} {v : BitVec 128}
    (h : StateInv s s') : StateInv s (s'.writeVReg128 r v) := h
private theorem stateInv_writeVReg64 {s s' : State} {r : BitVec 5} {v : BitVec 64}
    (h : StateInv s s') : StateInv s (s'.writeVReg64 r v) := h
private theorem stateInv_writeVReg32 {s s' : State} {r : BitVec 5} {v : BitVec 32}
    (h : StateInv s s') : StateInv s (s'.writeVReg32 r v) := h
private theorem stateInv_setPState {s s' : State} {ps : PState} (h : StateInv s s') :
    StateInv s (s'.setPState ps) := h
private theorem stateInv_setFpsr {s s' : State} {f : BitVec 32} (h : StateInv s s') :
    StateInv s (s'.setFpsr f) := h
private theorem stateInv_orFpsr {s s' : State} {f : BitVec 32} (h : StateInv s s') :
    StateInv s (s'.orFpsr f) := h
private theorem stateInv_setDit {s s' : State} {d : Bool} (h : StateInv s s') :
    StateInv s (s'.setDit d) := h
private theorem stateInv_setStatus {s s' : State} {st : ExecStatus} (h : StateInv s s') :
    StateInv s (s'.setStatus st) := h
private theorem stateInv_stepExclOracle {s s' : State} (h : StateInv s s') :
    StateInv s s'.stepExclOracle := h
private theorem stateInv_setMem {s : State} {m' : Memory} (hm : MemInv s.mem m') :
    StateInv s (s.setMem m') := ⟨hm, rfl, rfl⟩
private theorem stateInv_applySimdResult (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    StateInv s (applySimdResult s rd r) := by cases r <;> exact stateInv_refl s
private theorem stateInv_applySimdSatResult (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    StateInv s (applySimdSatResult s rd r f) := by cases r <;> cases f <;> exact stateInv_refl s
private theorem stateInv_simdLoadRegs (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      StateInv s (simdLoadRegs sz m k vt ea s)
  | 0, _, _, s => stateInv_refl s
  | k + 1, vt, ea, s =>
    stateInv_trans (stateInv_writeVReg128 (stateInv_refl s))
      (stateInv_simdLoadRegs sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _)

private theorem stateInv_ite {c : Prop} [Decidable c] {s a b : State}
    (ha : c → StateInv s a) (hb : ¬ c → StateInv s b) :
    StateInv s (if c then a else b) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

private theorem stateInv_wb {s s1 : State} {wb : Option (Reg × BitVec 64)} (h : StateInv s s1) :
    StateInv s (match wb with | some (base, newBase) => s1.writeReg64 base newBase | none => s1) := by
  cases wb with
  | none => exact h
  | some p => exact stateInv_writeReg64 h

private theorem memInv_writeMemElem {m : Memory} {msz : SveElemSize} {addr val : BitVec 64}
    (hcw : m.canWrite addr msz.bytes = true) : MemInv m (Sve.writeMemElem m msz addr val) := by
  cases msz with
  | B8 => exact memInv_write8 hcw _
  | H16 => exact memInv_write16 hcw _
  | S32 => exact memInv_write32 hcw _
  | D64 => exact memInv_write64 hcw _

private theorem memInv_writeMemZ_go (zVal : BitVec 2048) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      curMem.canWrite curAddr rem = true →
      MemInv curMem (Sve.writeMemZ.go zVal rem i curAddr curMem)
  | 0, _, _, m, _ => memInv_refl m
  | k + 1, i, curAddr, curMem, hcw => by
    unfold Sve.writeMemZ.go
    have hadd : k + 1 = 1 + k := by omega
    rw [hadd] at hcw
    obtain ⟨h0, hrest⟩ := canWrite_split hcw
    have i0 := memInv_write8 h0 (zVal.extractLsb' (i * 8) 8)
    have hrest' : (curMem.write8 curAddr (zVal.extractLsb' (i * 8) 8)).canWrite (curAddr + 1#64) k = true := by
      rw [memInv_canWrite_eq i0]; exact hrest
    exact memInv_trans i0 (memInv_writeMemZ_go zVal k (i + 1) (curAddr + 1#64) _ hrest')

private theorem memInv_writeMemP_go (pVal : BitVec 256) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (curMem : Memory),
      curMem.canWrite curAddr rem = true →
      MemInv curMem (Sve.writeMemP.go pVal rem i curAddr curMem)
  | 0, _, _, m, _ => memInv_refl m
  | k + 1, i, curAddr, curMem, hcw => by
    unfold Sve.writeMemP.go
    have hadd : k + 1 = 1 + k := by omega
    rw [hadd] at hcw
    obtain ⟨h0, hrest⟩ := canWrite_split hcw
    have i0 := memInv_write8 h0 (pVal.extractLsb' (i * 8) 8)
    have hrest' : (curMem.write8 curAddr (pVal.extractLsb' (i * 8) 8)).canWrite (curAddr + 1#64) k = true := by
      rw [memInv_canWrite_eq i0]; exact hrest
    exact memInv_trans i0 (memInv_writeMemP_go pVal k (i + 1) (curAddr + 1#64) _ hrest')

private theorem sve_ite_eq_ok {ε α : Type _} {c : Prop} [inst : Decidable c] {e : ε}
    {x : Except ε α} {v : α} (h : (if c then Except.error e else x) = .ok v) :
    ¬ c ∧ x = .ok v := by
  cases inst with
  | isTrue hc => simp only [hc, ↓reduceIte] at h; cases h
  | isFalse hc => simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem sve_ite_eq_some_none {α : Type _} {c : Prop} [inst : Decidable c]
    {x : Option α} {v : α} (h : (if c then none else x) = some v) :
    ¬ c ∧ x = some v := by
  cases inst with
  | isTrue hc => simp only [hc, ↓reduceIte] at h; cases h
  | isFalse hc => simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

private theorem memInv_execSt1_go (es msz : SveElemSize) (pgVal : BitVec 256) (srcVal : BitVec 2048)
    (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execSt1.go es msz pgVal srcVal step rem e curAddr curMem = some m' →
      MemInv curMem m'
  | 0, _, _, curMem, _, h => by cases h; exact memInv_refl curMem
  | k + 1, e, curAddr, curMem, m', h => by
    unfold Sve.execSt1.go at h; dsimp only at h
    split at h
    · obtain ⟨hcw, h'⟩ := sve_ite_eq_some_none h
      exact memInv_trans (memInv_writeMemElem (by simpa using hcw))
        (memInv_execSt1_go es msz pgVal srcVal step k (e + 1) (curAddr + step) _ m' h')
    · exact memInv_execSt1_go es msz pgVal srcVal step k (e + 1) (curAddr + step) curMem m' h

private theorem stateInv_execLdN_goRegs (zt : BitVec 5) (loadOneReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (cur s' : State),
      Sve.execLdN.goRegs zt loadOneReg rem r cur = some s' →
      StateInv cur s'
  | 0, _, cur, _, h => by cases h; exact stateInv_refl cur
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOneReg r with
    | none => rw [hl] at h; cases h
    | some zVal =>
      rw [hl] at h
      exact stateInv_trans (stateInv_refl _)
        (stateInv_execLdN_goRegs zt loadOneReg k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) zVal) s' h)

private theorem memInv_execStN_goReg (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem m' : Memory) (nextAddr : BitVec 64),
      Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem = some (m', nextAddr) →
      MemInv curMem m'
  | 0, _, _, _, curMem, _, _, h => by cases h; exact memInv_refl curMem
  | k + 1, r, e, curAddr, curMem, m', nextAddr, h => by
    unfold Sve.execStN.goReg at h; dsimp only at h
    split at h
    · obtain ⟨hcw, h'⟩ := sve_ite_eq_some_none h
      exact memInv_trans (memInv_writeMemElem (by simpa using hcw))
        (memInv_execStN_goReg es zt s pgVal step k (r + 1) e (curAddr + step) _ m' nextAddr h')
    · exact memInv_execStN_goReg es zt s pgVal step k (r + 1) e (curAddr + step) curMem m' nextAddr h

private theorem memInv_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem m' : Memory),
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem = some m' →
      MemInv curMem m'
  | 0, _, _, curMem, _, h => by cases h; exact memInv_refl curMem
  | k + 1, e, curAddr, curMem, m', h => by
    unfold Sve.execStN.goLane at h
    cases hr : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h
      exact memInv_trans (memInv_execStN_goReg es zt s pgVal step nreg 0 e curAddr curMem p.1 p.2 hr)
        (memInv_execStN_goLane nreg es zt s pgVal step k (e + 1) p.2 p.1 m' h)

private theorem memInv_goScatterSV (msz : SveElemSize) (offSigned offIs64 : Bool) (es : SveElemSize)
    (pgVal : BitVec 256) (base : BitVec 64) (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (m m' : Memory),
      Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e m = .ok m' →
      MemInv m m'
  | 0, _, m, _, h => by cases h; exact memInv_refl m
  | k + 1, e, m, m', h => by
    unfold Sve.execMemOrCtrl?.goScatterSV at h
    split at h
    · obtain ⟨hcw, h'⟩ := sve_ite_eq_ok h
      exact memInv_trans (memInv_writeMemElem (by simpa using hcw))
        (memInv_goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) _ m' h')
    · exact memInv_goScatterSV msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) m m' h

private theorem memInv_goScatterVI (is64 : Bool) (msz : SveElemSize) (es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (m m' : Memory),
      Sve.execMemOrCtrl?.goScatterVI is64 msz es pgVal znVal ztVal immOff rem e m = .ok m' →
      MemInv m m'
  | 0, _, m, _, h => by cases h; exact memInv_refl m
  | k + 1, e, m, m', h => by
    unfold Sve.execMemOrCtrl?.goScatterVI at h
    split at h
    · obtain ⟨hcw, h'⟩ := sve_ite_eq_ok h
      exact memInv_trans (memInv_writeMemElem (by simpa using hcw))
        (memInv_goScatterVI is64 msz es pgVal znVal ztVal immOff k (e + 1) _ m' h')
    · exact memInv_goScatterVI is64 msz es pgVal znVal ztVal immOff k (e + 1) m m' h

private theorem stateInv_execMemOrCtrl? (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') : StateInv s s' := by
  cases op with
  | strZ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · split at h
      · cases h; exact stateInv_refl s
      · rename_i hcw; cases h
        exact stateInv_advancePC (stateInv_setMem (memInv_writeMemZ_go _ _ _ _ _ (by simpa using hcw)))
  | strP _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · split at h
      · cases h; exact stateInv_refl s
      · rename_i hcw; cases h
        exact stateInv_advancePC (stateInv_setMem (memInv_writeMemP_go _ _ _ _ _ (by simpa using hcw)))
  | ld1Imm kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases kind with
    | firstFault | nonFault => cases h; exact stateInv_refl s
    | normal | nonTemporal =>
      dsimp only at h
      split at h
      · cases h; exact stateInv_refl s
      · cases h; unfold Sve.execLd1; dsimp only [Sve.execLd1Normal]; split <;> exact stateInv_refl s
  | ld1Reg kind _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases kind with
    | firstFault | nonFault => cases h; exact stateInv_refl s
    | normal | nonTemporal =>
      dsimp only at h
      split at h
      · cases h; exact stateInv_refl s
      · cases h; unfold Sve.execLd1; dsimp only [Sve.execLd1Normal]; split <;> exact stateInv_refl s
  | st1Imm _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execSt1]
      cases hg : Sve.execSt1.go _ _ _ _ _ _ _ _ s.mem with
      | none => exact stateInv_refl s
      | some m' => exact stateInv_advancePC (stateInv_setMem (memInv_execSt1_go _ _ _ _ _ _ _ _ _ _ hg))
  | st1Reg _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execSt1]
      cases hg : Sve.execSt1.go _ _ _ _ _ _ _ _ s.mem with
      | none => exact stateInv_refl s
      | some m' => exact stateInv_advancePC (stateInv_setMem (memInv_execSt1_go _ _ _ _ _ _ _ _ _ _ hg))
  | ld1rqImm _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execLd1rq]; split <;> exact stateInv_refl s
  | ld1rqReg _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execLd1rq]; split <;> exact stateInv_refl s
  | ldNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execLdN]
      cases hg : Sve.execLdN.goRegs _ _ _ _ s with
      | none => exact stateInv_refl s
      | some st => exact stateInv_advancePC (stateInv_execLdN_goRegs _ _ _ _ _ _ hg)
  | ldNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execLdN]
      cases hg : Sve.execLdN.goRegs _ _ _ _ s with
      | none => exact stateInv_refl s
      | some st => exact stateInv_advancePC (stateInv_execLdN_goRegs _ _ _ _ _ _ hg)
  | stNImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execStN]
      cases hg : Sve.execStN.goLane _ _ _ _ _ _ _ _ _ s.mem with
      | none => exact stateInv_refl s
      | some m' => exact stateInv_advancePC (stateInv_setMem (memInv_execStN_goLane _ _ _ _ _ _ _ _ _ _ _ hg))
  | stNReg _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases h; dsimp only [Sve.execStN]
      cases hg : Sve.execStN.goLane _ _ _ _ _ _ _ _ _ s.mem with
      | none => exact stateInv_refl s
      | some m' => exact stateInv_advancePC (stateInv_setMem (memInv_execStN_goLane _ _ _ _ _ _ _ _ _ _ _ hg))
  | st1ScatterScalarVec _ _ _ _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    split at h
    · cases h; exact stateInv_refl s
    · cases hg : Sve.execMemOrCtrl?.goScatterSV _ _ _ _ _ _ _ _ _ _ _ s.mem with
      | error _ => rw [hg] at h; cases h; exact stateInv_refl s
      | ok m' => rw [hg] at h; cases h; exact stateInv_advancePC (stateInv_setMem (memInv_goScatterSV _ _ _ _ _ _ _ _ _ _ _ _ _ hg))
  | st1ScatterVecImm _ _ _ _ _ _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    cases hg : Sve.execMemOrCtrl?.goScatterVI _ _ _ _ _ _ _ _ _ s.mem with
    | error _ => rw [hg] at h; cases h; exact stateInv_refl s
    | ok m' => rw [hg] at h; cases h; exact stateInv_advancePC (stateInv_setMem (memInv_goScatterVI _ _ _ _ _ _ _ _ _ _ _ hg))
  | _ =>
    dsimp only [Sve.execMemOrCtrl?] at h
    repeat (first
      | (cases h; first
          | exact stateInv_refl s
          | exact stateInv_advancePC (stateInv_writeReg64 (stateInv_refl s))
          | (split <;> exact stateInv_refl s)
          | done)
      | split at h)

private theorem stateInv_execArith? (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') : StateInv s s' := by
  cases op <;> (
    dsimp only [Sve.execArith?] at h
    repeat (first
      | (cases h; first
          | exact stateInv_refl s
          | exact stateInv_advancePC (stateInv_writeReg64 (stateInv_refl s))
          | done)
      | split at h))

private theorem stateInv_execFp? (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') : StateInv s s' := by
  cases op <;> (
    dsimp only [Sve.execFp?] at h
    repeat (first | (cases h; first | exact stateInv_refl s | done) | split at h))

private theorem stateInv_execSveInst (op : SveInstr) (s : State) :
    StateInv s (execSveInst op s) := by
  unfold execSveInst
  cases h1 : Sve.execMemOrCtrl? op s with
  | some s' => exact stateInv_execMemOrCtrl? op s s' h1
  | none =>
    cases h2 : Sve.execArith? op s with
    | some s' => exact stateInv_execArith? op s s' h2
    | none =>
      cases h3 : Sve.execFp? op s with
      | some s' => exact stateInv_execFp? op s s' h3
      | none => exact stateInv_refl s

set_option maxHeartbeats 1600000 in
private theorem execInst_noSyscalls_stateInv {inst : Instr} (hmsr : isMsrTpidrEl0 inst = false)
    (s : State) : StateInv s (execInstPure inst s) := by
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [execInstPure, execLdr]
    repeat' (apply stateInv_ite <;> intro _)
    all_goals first | exact stateInv_refl s | exact stateInv_advancePC (stateInv_writeReg (stateInv_wb (stateInv_refl s)))
  | ldrLit w signed rt offset =>
    dsimp only [execInstPure, execLdrLit]
    apply stateInv_ite <;> intro _ <;> exact stateInv_refl s
  | str sz rt addr =>
    dsimp only [execInstPure, execStr]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    have hcw' : s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true := by simpa using hcw
    exact stateInv_advancePC (stateInv_wb (stateInv_setMem (memInv_writeSized hcw' _)))
  | ldp w signed rt1 rt2 addr =>
    dsimp only [execInstPure, execLdp]
    repeat' (apply stateInv_ite <;> intro _)
    all_goals first | exact stateInv_refl s | exact stateInv_advancePC (stateInv_writeReg (stateInv_writeReg (stateInv_wb (stateInv_refl s))))
  | stp w rt1 rt2 addr =>
    dsimp only [execInstPure, execStp]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have i1 := memInv_writeSized hcw.1 (s.readReg64 rt1)
    have i2 := memInv_writeSized (by rw [memInv_canWrite_eq i1]; exact hcw.2) (s.readReg64 rt2)
    exact stateInv_advancePC (stateInv_wb (stateInv_setMem (memInv_trans i1 i2)))
  | ldnp sz rn rt rt2 offset =>
    dsimp only [execInstPure, execLdp]
    repeat' (apply stateInv_ite <;> intro _)
    all_goals first | exact stateInv_refl s | exact stateInv_advancePC (stateInv_writeReg (stateInv_writeReg (stateInv_wb (stateInv_refl s))))
  | stnp sz rn rt rt2 offset =>
    dsimp only [execInstPure, execStp]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have i1 := memInv_writeSized hcw.1 (s.readReg64 rt)
    have i2 := memInv_writeSized (by rw [memInv_canWrite_eq i1]; exact hcw.2) (s.readReg64 rt2)
    exact stateInv_advancePC (stateInv_setMem (memInv_trans i1 i2))
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [execInstPure, execAddSubImm]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    | some _ => exact stateInv_advancePC (stateInv_setPState (stateInv_writeReg (stateInv_refl s)))
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [execInstPure, execAddSubExt]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    | some _ => exact stateInv_advancePC (stateInv_setPState (stateInv_writeReg (stateInv_refl s)))
  | addSubShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execAddSubShift]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    | some _ => exact stateInv_advancePC (stateInv_setPState (stateInv_writeReg (stateInv_refl s)))
  | addSubCarry w op rd rn rm =>
    dsimp only [execInstPure, execAddSubCarry]
    cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 with
    | none => exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    | some _ => exact stateInv_advancePC (stateInv_setPState (stateInv_writeReg (stateInv_refl s)))
  | logicalImm w op rd rn mask =>
    dsimp only [execInstPure, execLogicalImm]
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 with
    | none => exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    | some _ => exact stateInv_advancePC (stateInv_setPState (stateInv_writeReg (stateInv_refl s)))
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execLogicalShift]
    cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 with
    | none => exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    | some _ => exact stateInv_advancePC (stateInv_setPState (stateInv_writeReg (stateInv_refl s)))
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    apply stateInv_ite
    · intro _; cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> exact stateInv_refl s
    · intro _; exact stateInv_refl s
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    apply stateInv_ite
    · intro _; cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> exact stateInv_refl s
    · intro _; exact stateInv_refl s
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; cases isLoad with
    | true =>
      simp only [↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro _; exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro hcw
      exact stateInv_advancePC (stateInv_setMem (memInv_writeSized (by simpa using hcw) _))
  | stxr sz _rel rs rn rt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    apply stateInv_ite; · intro _; exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    intro _
    exact stateInv_advancePC (stateInv_writeReg (stateInv_setMem (memInv_writeSized (by simpa using hcw) _)))
  | sysReg isRead sr rt =>
    dsimp only [execInstPure]
    apply stateInv_ite
    · intro hsr
      cases isRead with
      | true => exact stateInv_advancePC (stateInv_writeReg64 (stateInv_refl s))
      | false =>
        simp only [isMsrTpidrEl0, hsr] at hmsr
        cases hmsr
    · intro _
      repeat' (apply stateInv_ite <;> intro _)
      all_goals first
        | exact stateInv_refl s
        | exact stateInv_advancePC (stateInv_refl s)
        | exact stateInv_advancePC (stateInv_writeReg64 (stateInv_refl s))
        | exact stateInv_advancePC (stateInv_setPState (stateInv_refl s))
        | exact stateInv_advancePC (stateInv_setFpsr (stateInv_refl s))
        | exact stateInv_advancePC (stateInv_setDit (stateInv_refl s))
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _
    exact stateInv_advancePC (stateInv_writeVReg128 (stateInv_writeVReg128 (stateInv_wb (stateInv_refl s))))
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have i1 := memInv_writeSimdSized hcw.1 (s.readVReg128 vt1)
    have i2 := memInv_writeSimdSized (by rw [memInv_canWrite_eq i1]; exact hcw.2) (s.readVReg128 vt2)
    exact stateInv_advancePC (stateInv_wb (stateInv_setMem (memInv_trans i1 i2)))
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _
    exact stateInv_advancePC (stateInv_writeVReg128 (stateInv_wb (stateInv_refl s)))
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    exact stateInv_advancePC (stateInv_wb (stateInv_setMem (memInv_writeSimdSized (by simpa using hcw) _)))
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    have hcw' : s.mem.canWrite (s.readReg64 rn)
        (if (opcode.extractLsb' 1 2 == 0#2) = true then 1
         else if (opcode.extractLsb' 1 2 == 1#2) = true then 2
         else if (size.extractLsb' 0 1 == 0#1) = true then 4 else 8) = true := by
      simpa using hcw
    by_cases h0 : (opcode.extractLsb' 1 2 == 0#2) = true
    · simp only [h0, ↓reduceIte] at hcw' ⊢
      exact stateInv_advancePC (stateInv_writeReg64 (stateInv_setMem (memInv_write8 hcw' _)))
    · simp only [h0] at hcw' ⊢
      by_cases h1 : (opcode.extractLsb' 1 2 == 1#2) = true
      · simp only [h1, ↓reduceIte] at hcw' ⊢
        exact stateInv_advancePC (stateInv_writeReg64 (stateInv_setMem (memInv_write16 hcw' _)))
      · simp only [h1] at hcw' ⊢
        by_cases h2 : (size.extractLsb' 0 1 == 0#1) = true
        · simp only [h2, ↓reduceIte] at hcw' ⊢
          exact stateInv_advancePC (stateInv_writeReg64 (stateInv_setMem (memInv_write32 hcw' _)))
        · simp only [h2] at hcw' ⊢
          exact stateInv_advancePC (stateInv_writeReg64 (stateInv_setMem (memInv_write64 hcw' _)))
  | stxp sz _rel rs rn rt rt2 =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    have hcw' : s.mem.canWrite (s.readReg64 rn) (sz.bytes + sz.bytes) = true := by
      have h1 : s.mem.canWrite (s.readReg64 rn) (2 * sz.bytes) = true := by simpa using hcw
      simpa [Nat.two_mul] using h1
    obtain ⟨hcw1, hcw2⟩ := canWrite_split hcw'
    apply stateInv_ite; · intro _; exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
    intro _
    have i1 := memInv_writeSized hcw1 (s.readReg64 rt)
    have i2 := memInv_writeSized (by rw [memInv_canWrite_eq i1]; exact hcw2) (s.readReg64 rt2)
    exact stateInv_advancePC (stateInv_writeReg (stateInv_setMem (memInv_trans i1 i2)))
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    apply stateInv_advancePC; apply stateInv_writeReg
    apply stateInv_ite
    · intro _; exact stateInv_setMem (memInv_writeSized hcw.2 _)
    · intro _; exact stateInv_refl s
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have hcw' : s.mem.canWrite (s.readReg64 rn) (sz.bytes + sz.bytes) = true := by
      simpa [Nat.two_mul] using hcw.2
    obtain ⟨hcw1, hcw2⟩ := canWrite_split hcw'
    apply stateInv_advancePC; apply stateInv_writeReg; apply stateInv_writeReg
    apply stateInv_ite
    · intro _
      have i1 := memInv_writeSized hcw1 (s.readReg64 rt)
      have i2 := memInv_writeSized (by rw [memInv_canWrite_eq i1]; exact hcw2) (s.readReg64 rt2)
      exact stateInv_setMem (memInv_trans i1 i2)
    · intro _; exact stateInv_refl s
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    exact stateInv_advancePC (stateInv_writeReg (stateInv_setMem (memInv_writeSized hcw.2 _)))
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite
    · intro _
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro hcw
      exact stateInv_advancePC (stateInv_setMem (memInv_writeSized (by simpa using hcw) _))
    · intro _
      repeat' (apply stateInv_ite <;> intro _)
      all_goals first | exact stateInv_refl s | exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have i1 := memInv_writeSimdSized hcw.1 (s.readVReg128 vt1)
    have i2 := memInv_writeSimdSized (by rw [memInv_canWrite_eq i1]; exact hcw.2) (s.readVReg128 vt2)
    exact stateInv_advancePC (stateInv_setMem (memInv_trans i1 i2))
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _
    cases isLoad with
    | true =>
      simp only [↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro _
      cases postIdx
      · exact stateInv_advancePC (stateInv_refl s)
      · exact stateInv_advancePC (stateInv_writeReg64 (stateInv_refl s))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro hcw
      have hcw' : s.mem.canWrite (s.readReg64 rn)
          (if (opcode.extractLsb' 1 2 == 0#2) = true then MemWidth.B8
           else if (opcode.extractLsb' 1 2 == 1#2) = true then MemWidth.H16
           else if (size.extractLsb' 0 1 == 0#1) = true then MemWidth.W32
           else MemWidth.X64).bytes = true := by
        simpa [Bool.not_eq_true'] using hcw
      cases postIdx
      · exact stateInv_advancePC (stateInv_setMem (memInv_writeSized hcw' _))
      · exact stateInv_advancePC (stateInv_writeReg64 (stateInv_setMem (memInv_writeSized hcw' _)))
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hbad
    have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      cases h2 : (selem == 2)
      · cases h3 : (selem == 3)
        · cases h4 : (selem == 4)
          · exfalso; apply hbad; simp [h2, h3, h4]
          · exact Or.inr (Or.inr (beq_iff_eq.mp h4))
        · exact Or.inr (Or.inl (beq_iff_eq.mp h3))
      · exact Or.inl (beq_iff_eq.mp h2)
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _
    cases isLoad with
    | true =>
      simp only [↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro _
      by_cases h3 : selem >= 3 <;> simp only [h3, ↓reduceIte] <;>
        by_cases h4 : selem >= 4 <;> simp only [h4, ↓reduceIte] <;>
        cases postIdx <;>
        first
        | exact stateInv_advancePC (stateInv_refl s)
        | exact stateInv_advancePC (stateInv_writeReg64 (stateInv_refl s))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro hcw
      have hcw' : s.mem.canWrite (s.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) = true := by
        simpa [Bool.not_eq_true'] using hcw
      let msz := simdLdStSingleWidth scale size
      let idx := simdLdStSingleLaneIdx q scale sBit size
      let l0 := (getSimdLane (s.readVReg128 vt) (msz.bytes * 8) idx).truncate 64
      let l1 := (getSimdLane (s.readVReg128 (vt + 1#5)) (msz.bytes * 8) idx).truncate 64
      let l2 := (getSimdLane (s.readVReg128 (vt + 2#5)) (msz.bytes * 8) idx).truncate 64
      let l3 := (getSimdLane (s.readVReg128 (vt + 3#5)) (msz.bytes * 8) idx).truncate 64
      rcases hselem with rfl | rfl | rfl
      · simp only [(by decide : ¬(2 ≥ 3)), (by decide : ¬(2 ≥ 4)), ↓reduceIte]
        have h2 : 2 * msz.bytes = msz.bytes + msz.bytes := by omega
        rw [h2] at hcw'
        obtain ⟨hcw0, hcw1⟩ := canWrite_split hcw'
        have i0 := memInv_writeSized hcw0 l0
        have i1 := memInv_writeSized (by rw [memInv_canWrite_eq i0]; exact hcw1) l1
        have hm := stateInv_setMem (memInv_trans i0 i1)
        cases postIdx
        · exact stateInv_advancePC hm
        · exact stateInv_advancePC (stateInv_writeReg64 hm)
      · simp only [(by decide : 3 ≥ 3), (by decide : ¬(3 ≥ 4)), ↓reduceIte]
        have h3 : 3 * msz.bytes = msz.bytes + (msz.bytes + msz.bytes) := by omega
        rw [h3] at hcw'
        obtain ⟨hcw0, hcw12⟩ := canWrite_split hcw'
        obtain ⟨hcw1, hcw2⟩ := canWrite_split hcw12
        have i0 := memInv_writeSized hcw0 l0
        have i1 := memInv_writeSized (by rw [memInv_canWrite_eq i0]; exact hcw1) l1
        have i01 := memInv_trans i0 i1
        have i2 := memInv_writeSized (by rw [memInv_canWrite_eq i01]; exact hcw2) l2
        have hm := stateInv_setMem (memInv_trans i01 i2)
        cases postIdx
        · exact stateInv_advancePC hm
        · exact stateInv_advancePC (stateInv_writeReg64 hm)
      · simp only [(by decide : 4 ≥ 3), (by decide : 4 ≥ 4), ↓reduceIte]
        have h4 : 4 * msz.bytes = msz.bytes + (msz.bytes + (msz.bytes + msz.bytes)) := by omega
        rw [h4] at hcw'
        obtain ⟨hcw0, hcw123⟩ := canWrite_split hcw'
        obtain ⟨hcw1, hcw23⟩ := canWrite_split hcw123
        obtain ⟨hcw2, hcw3⟩ := canWrite_split hcw23
        have i0 := memInv_writeSized hcw0 l0
        have i1 := memInv_writeSized (by rw [memInv_canWrite_eq i0]; exact hcw1) l1
        have i01 := memInv_trans i0 i1
        have i2 := memInv_writeSized (by rw [memInv_canWrite_eq i01]; exact hcw2) l2
        have i012 := memInv_trans i01 i2
        have i3 := memInv_writeSized (by rw [memInv_canWrite_eq i012]; exact hcw3) l3
        have hm := stateInv_setMem (memInv_trans i012 i3)
        cases postIdx
        · exact stateInv_advancePC hm
        · exact stateInv_advancePC (stateInv_writeReg64 hm)
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _
    cases isLoad with
    | true =>
      simp only [↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro _
      cases postIdx
      · exact stateInv_advancePC (stateInv_simdLoadRegs _ _ _ _ _ s)
      · exact stateInv_advancePC (stateInv_writeReg64 (stateInv_simdLoadRegs _ _ _ _ _ s))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro hcw
      have hcw' : s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes) = true := by
        simpa using hcw
      have hm := stateInv_setMem (memInv_simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 nregs vt (s.readReg64 rn) s.mem hcw')
      cases postIdx
      · exact stateInv_advancePC hm
      · exact stateInv_advancePC (stateInv_writeReg64 hm)
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _; apply stateInv_ite; · intro _; exact stateInv_refl s
    intro _
    cases isLoad with
    | true =>
      simp only [↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro _
      cases postIdx
      · exact stateInv_advancePC (stateInv_ite (fun _ => stateInv_ite (fun _ => stateInv_refl s) (fun _ => stateInv_refl s))
          (fun _ => stateInv_ite (fun _ => stateInv_refl s) (fun _ => stateInv_refl s)))
      · exact stateInv_advancePC (stateInv_writeReg64
          (stateInv_ite (fun _ => stateInv_ite (fun _ => stateInv_refl s) (fun _ => stateInv_refl s))
            (fun _ => stateInv_ite (fun _ => stateInv_refl s) (fun _ => stateInv_refl s))))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply stateInv_ite; · intro _; exact stateInv_refl s
      intro hcw
      have hcw' : s.mem.canWrite (s.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes) = true := by
        simpa using hcw
      cases postIdx
      · exact stateInv_advancePC (stateInv_setMem (memInv_simdStoreRegs (SimdMemSize.ofQ q) _ selem vt (s.readReg64 rn) s.mem hcw'))
      · exact stateInv_advancePC (stateInv_writeReg64 (stateInv_setMem (memInv_simdStoreRegs (SimdMemSize.ofQ q) _ selem vt (s.readReg64 rn) s.mem hcw')))
  | dcZva rt =>
    dsimp only [execInstPure]
    apply stateInv_ite; · intro _; exact stateInv_refl s
    intro hcw
    have hcw' : s.mem.canWrite (s.readReg64 rt &&& ~~~63#64) (4 * SimdMemSize.Q128.bytes) = true := by
      simpa using hcw
    exact stateInv_advancePC (stateInv_setMem (memInv_simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 _ s.mem hcw'))
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp only [execInstPure]
    apply stateInv_ite
    · intro _
      rcases u with _ | _ <;> rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩ <;>
        first | exact stateInv_refl s | exact stateInv_applySimdSatResult s rd _ _ | omega
    · intro _
      repeat' (apply stateInv_ite <;> intro _)
      all_goals first | exact stateInv_refl s | exact stateInv_applySimdSatResult s rd _ _
  | sve op =>
    dsimp only [execInstPure]
    exact stateInv_execSveInst op s
  | _ =>
    dsimp only [execInstPure]
    try dsimp only [execMoveWide, execBitfield, execCondSelect,
      execDataProc1, execDataProc2, execDataProc3]
    repeat' (first
      | apply stateInv_ite <;> intro _
      | exact stateInv_refl s
      | exact stateInv_advancePC (stateInv_refl s)
      | exact stateInv_advancePC (stateInv_writeReg (stateInv_refl s))
      | exact stateInv_advancePC (stateInv_writeReg64 (stateInv_refl s))
      | exact stateInv_applySimdResult s _ _
      | exact stateInv_applySimdSatResult s _ _ _)

private theorem elfCodeLoaded_of_memInv {img : ElfImage} {m m' : Memory}
    (hinv : MemInv m m') (hcode : ElfCodeLoaded img m) :
    ElfCodeLoaded img m' := by
  intro reg hmem hperm i hi
  have hc := hcode reg hmem hperm i hi
  have hfr : m.Frozen (reg.start + BitVec.ofNat 64 i) := by
    unfold Mem.Frozen
    rw [hc.1]
    rcases hperm with h | h <;> rw [h] <;> rfl
  have hcell := hinv.2 _ hfr
  refine ⟨?_, ?_, ?_⟩
  · unfold Mem.perm; rw [hcell]; exact hc.1
  · unfold Mem.isLazyFree; rw [hcell]; exact hc.2.1
  · unfold Mem.read8; rw [hcell]; exact hc.2.2

private theorem execOnly_of_perm_eq {img : ElfImage} {m m' : Memory}
    (hp : m'.perm = m.perm)
    (hexec : ∀ a, (m.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a) :
    ∀ a, (m'.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a := by
  intro a hx
  rw [hp] at hx
  exact hexec a hx

private theorem fetchMem_noSvc_noMsr {img : ElfImage} {m : Memory} {pc : BitVec 64} {inst : Instr}
    (halign : ∀ reg ∈ img.segments, reg.perm = Perm.rx →
      reg.start.toNat % 4 = 0 ∧ reg.bytes.length % 4 = 0)
    (hnoSvc : RxNoSvc img) (hnoMsr : RxNoMsrTpidr img)
    (hcode : ElfCodeLoaded img m)
    (hexec : ∀ a, (m.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a)
    (hfetch : Program.pureMem.fetchMem m pc = some inst) :
    isSvc inst = false ∧ isMsrTpidrEl0 inst = false := by
  unfold CpuProgram.fetchMem at hfetch
  by_cases hpc4 : pc.toNat % 4 ≠ 0
  · simp [hpc4] at hfetch
  simp only [hpc4, ↓reduceIte] at hfetch
  have hpc_mod : pc.toNat % 4 = 0 := Classical.not_not.mp hpc4
  cases hce : m.canExec pc 4 with
  | false => simp [hce] at hfetch
  | true =>
    simp only [hce, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfetch
    have hx0 : (m.perm pc).x = true := by
      simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hce
      exact hce.1
    obtain ⟨reg, hmem, hrx, hin⟩ := hexec pc hx0
    obtain ⟨hstart4, hlen4⟩ := halign reg hmem hrx
    unfold InRegion at hin
    let off := (pc - reg.start).toNat
    have hoff4 : off % 4 = 0 := by
      have : (pc - reg.start).toNat =
          if reg.start.toNat ≤ pc.toNat then pc.toNat - reg.start.toNat
          else 2 ^ 64 + pc.toNat - reg.start.toNat := by
        by_cases hle : reg.start.toNat ≤ pc.toNat
        · simp [hle, BitVec.toNat_sub_of_le hle]
        · simp only [hle, ↓reduceIte, BitVec.toNat_sub]
          have h1 := pc.isLt; have h2 := reg.start.isLt; omega
      change (pc - reg.start).toNat % 4 = 0
      rw [this]
      split <;> omega
    have hk_eq : 4 * (off / 4) = off := by omega
    have hk_lt : 4 * (off / 4) + 3 < reg.bytes.length := by omega
    have hbyte : ∀ j : Nat, (hj : j < 4) →
        m.read8 (pc + BitVec.ofNat 64 j) = reg.bytes[4 * (off / 4) + j]'(by omega) := by
      intro j hj
      have hc := hcode reg hmem (Or.inl hrx) (4 * (off / 4) + j) (by omega)
      have haddr : reg.start + BitVec.ofNat 64 (4 * (off / 4) + j) = pc + BitVec.ofNat 64 j := by
        have hsub : reg.start + BitVec.ofNat 64 (pc - reg.start).toNat = pc := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
        rw [hk_eq]
        change reg.start + BitVec.ofNat 64 ((pc - reg.start).toNat + j) = pc + BitVec.ofNat 64 j
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hsub]
      rw [haddr] at hc
      exact hc.2.2
    have hread32 : m.read32 pc =
        (reg.bytes[4 * (off / 4) + 3]'hk_lt) ++
        (reg.bytes[4 * (off / 4) + 2]'(by omega)) ++
        (reg.bytes[4 * (off / 4) + 1]'(by omega)) ++
        (reg.bytes[4 * (off / 4)]'(by omega)) := by
      unfold Mem.read32
      have h0 : m.read8 (pc + 0#64) = reg.bytes[4 * (off / 4)]'(by omega) := by
        simpa only [Nat.add_zero] using hbyte 0 (by omega)
      have h1 : m.read8 (pc + 1#64) = reg.bytes[4 * (off / 4) + 1]'(by omega) := hbyte 1 (by omega)
      have h2 : m.read8 (pc + 2#64) = reg.bytes[4 * (off / 4) + 2]'(by omega) := hbyte 2 (by omega)
      have h3 : m.read8 (pc + 3#64) = reg.bytes[4 * (off / 4) + 3]'hk_lt := hbyte 3 (by omega)
      rw [h0, h1, h2, h3]
    rw [hread32] at hfetch
    exact ⟨hnoSvc reg hmem hrx (off / 4) hk_lt inst hfetch,
           hnoMsr reg hmem hrx (off / 4) hk_lt inst hfetch⟩

private theorem step_stateInv_of_noSvc {img : ElfImage} {s s' : State}
    (halign : ∀ reg ∈ img.segments, reg.perm = Perm.rx →
      reg.start.toNat % 4 = 0 ∧ reg.bytes.length % 4 = 0)
    (hnoSvc : RxNoSvc img) (hnoMsr : RxNoMsrTpidr img)
    (hcode : ElfCodeLoaded img s.mem)
    (hexec : ∀ a, (s.mem.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a)
    (hstep : Step Program.pureMem s s') :
    StateInv s s' := by
  cases hstep with
  | exec _ hfetch _ =>
    obtain ⟨_, hnm⟩ := fetchMem_noSvc_noMsr halign hnoSvc hnoMsr hcode hexec hfetch
    exact execInst_noSyscalls_stateInv hnm s
  | exec_svc _ hfetch _ =>
    obtain ⟨hns, _⟩ := fetchMem_noSvc_noMsr halign hnoSvc hnoMsr hcode hexec hfetch
    cases hns
  | halt_unmapped _ _ => exact stateInv_refl s

private theorem steps_stateInv_of_rxNoSvc {img : ElfImage} {s0 sf : State}
    (halign : ∀ reg ∈ img.segments, reg.perm = Perm.rx →
      reg.start.toNat % 4 = 0 ∧ reg.bytes.length % 4 = 0)
    (hnoSvc : RxNoSvc img) (hnoMsr : RxNoMsrTpidr img)
    (hcode : ElfCodeLoaded img s0.mem)
    (hexec : ∀ a, (s0.mem.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a)
    (hsteps : Steps Program.pureMem s0 sf) :
    StateInv s0 sf := by
  induction hsteps with
  | refl _ => exact stateInv_refl _
  | step h1 _ ih =>
    have hinv1 := step_stateInv_of_noSvc halign hnoSvc hnoMsr hcode hexec h1
    have hinv2 := ih (elfCodeLoaded_of_memInv hinv1.1 hcode) (execOnly_of_perm_eq hinv1.1.1 hexec)
    exact stateInv_trans hinv1 hinv2

public section

/-- Every successfully parsed `ElfImage` satisfies `img.WellFormed = true`. -/
theorem elfImage_parse_wellFormed {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img) :
    img.WellFormed = true := by
  unfold ElfImage.parse ElfImage.parseFor at hparse; dsimp only at hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_ns hparse
  obtain ⟨_, _, hrest⟩ := except_bind_ok_ns hparse
  obtain ⟨_, _, hfinal⟩ := except_bind_ok_ns hrest
  have ⟨hwf, hok⟩ := except_ite_err_ok_ns hfinal
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hok
  rw [hok] at hwf
  cases hw : img.WellFormed with
  | true => rfl
  | false => exact absurd (by simp [hw]) hwf

/-- Every segment of a `WellFormed` `ElfImage` is page-aligned (hence 4-byte aligned in both start
    and byte length). -/
theorem rxAligned_of_wellFormed {img : ElfImage} (hwf : img.WellFormed = true) :
    ∀ reg ∈ img.segments, reg.perm = Perm.rx →
      reg.start.toNat % 4 = 0 ∧ reg.bytes.length % 4 = 0 := by
  unfold ElfImage.WellFormed ElfImage.WellFormedFor at hwf
  simp only [Bool.and_eq_true] at hwf
  have hdisj : regionsDisjointAndAligned img.segments = true := hwf.1.1.1.2
  have hall : ∀ regs : List Snapshot.Region, regionsDisjointAndAligned regs = true →
      ∀ r ∈ regs, r.start.toNat % 4 = 0 ∧ r.bytes.length % 4 = 0 := by
    intro regs
    induction regs with
    | nil => intro _ _ h; cases h
    | cons r rs ih =>
      intro hd x hx
      cases rs with
      | nil =>
        rw [List.mem_singleton] at hx; subst hx
        unfold regionsDisjointAndAligned regionsDisjointAndAlignedFor
          regionAlignedValidFor Obj.pageSize at hd
        simp only [Bool.and_eq_true, beq_iff_eq] at hd
        omega
      | cons r2 rs2 =>
        unfold regionsDisjointAndAligned regionsDisjointAndAlignedFor at hd
        simp only [Bool.and_eq_true] at hd
        rcases List.mem_cons.mp hx with rfl | hx'
        · have hv := hd.1.1
          unfold regionAlignedValidFor Obj.pageSize at hv
          simp only [Bool.and_eq_true, beq_iff_eq] at hv
          omega
        · exact ih hd.2 x hx'
  intro reg hmem _
  exact hall img.segments hdisj reg hmem

/-- **Main preservation theorem**: along any `Steps Program.pureMem s0 sf` of a `WellFormed` image
    with no `SVC` and no `MSR TPIDR_EL0` in `.rx` segments, `perm`, `trace`, `tpidrEl0`, and all
    frozen bytes are preserved. -/
theorem Steps.perm_trace_tpidr_frozen_of_rxNoSvc {img : ElfImage} {s0 sf : State}
    (hwf : img.WellFormed = true)
    (hnoSvc : RxNoSvc img) (hnoMsr : RxNoMsrTpidr img)
    (hcode : ElfCodeLoaded img s0.mem)
    (hexec : ∀ a, (s0.mem.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a)
    (hsteps : Steps Program.pureMem s0 sf) :
    sf.mem.perm = s0.mem.perm ∧
    sf.trace = s0.trace ∧
    sf.tpidrEl0 = s0.tpidrEl0 ∧
    (∀ a, s0.mem.Frozen a → sf.mem.read8 a = s0.mem.read8 a) := by
  have hinv := steps_stateInv_of_rxNoSvc (rxAligned_of_wellFormed hwf) hnoSvc hnoMsr hcode hexec hsteps
  refine ⟨hinv.1.1, hinv.2.1, hinv.2.2, fun a hf => ?_⟩
  unfold Mem.read8
  rw [hinv.1.2 a hf]

private theorem step_eq_halted_of_fetch_none {s s1 : State}
    (h1 : Step Program.pureMem s s1)
    (hfetch : Program.pureMem.fetchMem s.mem s.pc = none) :
    s1 = { s with status := .Halted } := by
  cases h1 with
  | exec _ hf1 _ => rw [hfetch] at hf1; cases hf1
  | exec_svc _ hf1 _ => rw [hfetch] at hf1; cases hf1
  | halt_unmapped _ _ => rfl

private theorem steps_trans_pureMem {a b c : State}
    (h1 : Steps Program.pureMem a b) (h2 : Steps Program.pureMem b c) :
    Steps Program.pureMem a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact .step hs (ih h2)

private theorem steps_eq_of_not_running_pureMem {s t : State}
    (hnot : s.status ≠ .Running) (h : Steps Program.pureMem s t) : t = s := by
  cases h with
  | refl _ => rfl
  | step hs _ => cases hs <;> exact absurd ‹_› hnot

/-- Upgrade `Steps Program.pureMem s0 sf` reaching `Returned s0 sf` to first-return
    `StepsUntil Program.pureMem (SubroutineStop s0) s0 sf` when `lr` is non-executable at entry
    and permissions are preserved along the run (`RxNoSvc` + `RxNoMsrTpidr`). -/
theorem steps_to_stepsUntil_subroutineStop {img : ElfImage} {s0 sf : State}
    (hwf : img.WellFormed = true)
    (hnoSvc : RxNoSvc img) (hnoMsr : RxNoMsrTpidr img)
    (hcode : ElfCodeLoaded img s0.mem)
    (hexec : ∀ a, (s0.mem.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a)
    (hlr : s0.mem.canExec (s0.readReg64 Reg.lr) 4 = false)
    (hret : Returned s0 sf)
    (hsteps : Steps Program.pureMem s0 sf) :
    StepsUntil Program.pureMem (SubroutineStop s0) s0 sf := by
  have hsent : ∀ u : State, Steps Program.pureMem s0 u →
      u.pc = s0.readReg64 Reg.lr → Program.pureMem.fetchMem u.mem u.pc = none := by
    intro u hsu hpc
    have hp := (Steps.perm_trace_tpidr_frozen_of_rxNoSvc hwf hnoSvc hnoMsr hcode hexec hsu).1
    have hce : u.mem.canExec u.pc 4 = false := by
      rw [hpc]
      have hcan : u.mem.canExec (s0.readReg64 Reg.lr) 4 = s0.mem.canExec (s0.readReg64 Reg.lr) 4 := by
        have hrec : ∀ k x, u.mem.allPerm (·.x) x k = s0.mem.allPerm (·.x) x k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro x; simp [Mem.allPerm, hp, ih]
        exact hrec 4 (s0.readReg64 Reg.lr)
      rw [hcan, hlr]
    unfold CpuProgram.fetchMem
    simp only [hce, Bool.not_false, ↓reduceIte]
    split <;> rfl
  suffices ∀ {u v : State}, Steps Program.pureMem s0 u → SubroutineStop s0 v →
      Steps Program.pureMem u v → StepsUntil Program.pureMem (SubroutineStop s0) u v from
    this (Steps.refl s0) (Or.inl hret) hsteps
  intro u v hsu hv huv
  induction huv with
  | refl _ => exact StepsUntil.refl _
  | @step a b c hab hbc ih =>
    refine StepsUntil.step ?_ hab (ih (steps_trans_pureMem hsu (.step hab (.refl _))) hv)
    intro hstop_a
    have hrun_a : a.status = .Running := by cases hab <;> assumption
    rcases hstop_a with ⟨hpc_a, _, _⟩ | hpan | ⟨_, hex⟩ | hoom
    · have hfetch := hsent a hsu hpc_a
      have hb_eq : b = { a with status := .Halted } := step_eq_halted_of_fetch_none hab hfetch
      have hb_not : b.status ≠ .Running := by rw [hb_eq]; intro h; cases h
      have hc_eq : c = b := steps_eq_of_not_running_pureMem hb_not hbc
      rw [hc_eq, hb_eq] at hv
      rcases hv with ⟨_, _, hst⟩ | hst | ⟨_, hst⟩ | hst <;> cases hst
    · rw [hrun_a] at hpan; cases hpan
    · rw [hrun_a] at hex; cases hex
    · rw [hrun_a] at hoom; cases hoom

end


/-! ## `rlimits`-Invariance Along No-`SVC` Execution -/

/-- Replace only the `rlimits` field of a `State`'s `LinuxOsState`. -/
@[expose] public def stateSetRlimits (s : State) (rl : ResourceLimits) : State :=
  { s with os := { s.os with rlimits := rl } }

private def RlimitsInv (f : State → State) : Prop :=
  ∀ s rl, f (stateSetRlimits s rl) = stateSetRlimits (f s) rl

private theorem setRlimits_readReg64 (s : State) (n : ResourceLimits) (r : Reg) :
    ((stateSetRlimits s n)).readReg64 r = s.readReg64 r := rfl
private theorem setRlimits_readReg32 (s : State) (n : ResourceLimits) (r : Reg) :
    ((stateSetRlimits s n)).readReg32 r = s.readReg32 r := rfl
private theorem setRlimits_readReg (s : State) (n : ResourceLimits) (w : Width) (r : Reg) :
    ((stateSetRlimits s n)).readReg w r = s.readReg w r := rfl
private theorem setRlimits_readVReg128_fn (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).readVReg128 = s.readVReg128 := rfl
private theorem setRlimits_readVReg64 (s : State) (n : ResourceLimits) (i : BitVec 5) :
    ((stateSetRlimits s n)).readVReg64 i = s.readVReg64 i := rfl
private theorem setRlimits_readVReg32 (s : State) (n : ResourceLimits) (i : BitVec 5) :
    ((stateSetRlimits s n)).readVReg32 i = s.readVReg32 i := rfl
private theorem setRlimits_readVReg16 (s : State) (n : ResourceLimits) (i : BitVec 5) :
    ((stateSetRlimits s n)).readVReg16 i = s.readVReg16 i := rfl
private theorem setRlimits_getSigAction (s : State) (n : ResourceLimits) (sig : BitVec 32) :
    ((stateSetRlimits s n)).getSigAction sig = s.getSigAction sig := rfl
private theorem setRlimits_exclWillFail (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).exclWillFail = s.exclWillFail := rfl
private theorem setRlimits_checkRegSPAligned (s : State) (n : ResourceLimits) (r : Reg) :
    checkRegSPAligned ((stateSetRlimits s n)) r = checkRegSPAligned s r := rfl
private theorem setRlimits_checkAddrSPAligned (s : State) (n : ResourceLimits) (a : AddrMode) :
    checkAddrSPAligned ((stateSetRlimits s n)) a = checkAddrSPAligned s a := rfl
private theorem setRlimits_evalAddrMode (s : State) (n : ResourceLimits) (a : AddrMode) :
    evalAddrMode ((stateSetRlimits s n)) a = evalAddrMode s a := rfl
private theorem setRlimits_mem (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).mem = s.mem := rfl
private theorem setRlimits_fs (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).fs = s.fs := rfl
private theorem setRlimits_pc (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).pc = s.pc := rfl
private theorem setRlimits_sp (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).sp = s.sp := rfl
private theorem setRlimits_regs (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).regs = s.regs := rfl
private theorem setRlimits_pstate (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).pstate = s.pstate := rfl
private theorem setRlimits_fpsr (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).fpsr = s.fpsr := rfl
private theorem setRlimits_tpidrEl0 (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).tpidrEl0 = s.tpidrEl0 := rfl
private theorem setRlimits_brkStart (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).brkStart = s.brkStart := rfl
private theorem setRlimits_brk (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).brk = s.brk := rfl
private theorem setRlimits_trace (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).trace = s.trace := rfl
private theorem setRlimits_status (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).status = s.status := rfl
private theorem setRlimits_sigAltStack (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).sigAltStack = s.sigAltStack := rfl
private theorem setRlimits_sigMask (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).sigMask = s.sigMask := rfl
private theorem setRlimits_sigPending (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).sigPending = s.sigPending := rfl
private theorem setRlimits_dit (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).dit = s.dit := rfl
private theorem setRlimits_writeReg64 (s : State) (n : ResourceLimits) (r : Reg) (v : BitVec 64) :
    ((stateSetRlimits s n)).writeReg64 r v = (stateSetRlimits (s.writeReg64 r v) n) := rfl
private theorem setRlimits_writeReg32 (s : State) (n : ResourceLimits) (r : Reg) (v : BitVec 32) :
    ((stateSetRlimits s n)).writeReg32 r v = (stateSetRlimits (s.writeReg32 r v) n) := rfl
private theorem setRlimits_writeReg (s : State) (n : ResourceLimits) (w : Width) (r : Reg) (v : BitVec 64) :
    ((stateSetRlimits s n)).writeReg w r v = (stateSetRlimits (s.writeReg w r v) n) := rfl
private theorem setRlimits_writeVReg128 (s : State) (n : ResourceLimits) (i : BitVec 5) (v : BitVec 128) :
    ((stateSetRlimits s n)).writeVReg128 i v = (stateSetRlimits (s.writeVReg128 i v) n) := rfl
private theorem setRlimits_writeVReg64 (s : State) (n : ResourceLimits) (i : BitVec 5) (v : BitVec 64) :
    ((stateSetRlimits s n)).writeVReg64 i v = (stateSetRlimits (s.writeVReg64 i v) n) := rfl
private theorem setRlimits_writeVReg32 (s : State) (n : ResourceLimits) (i : BitVec 5) (v : BitVec 32) :
    ((stateSetRlimits s n)).writeVReg32 i v = (stateSetRlimits (s.writeVReg32 i v) n) := rfl
private theorem setRlimits_writeVReg16 (s : State) (n : ResourceLimits) (i : BitVec 5) (v : BitVec 16) :
    ((stateSetRlimits s n)).writeVReg16 i v = (stateSetRlimits (s.writeVReg16 i v) n) := rfl
private theorem setRlimits_advancePC (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).advancePC = (stateSetRlimits s.advancePC n) := rfl
private theorem setRlimits_setPC (s : State) (n : ResourceLimits) (pc : BitVec 64) :
    ((stateSetRlimits s n)).setPC pc = (stateSetRlimits (s.setPC pc) n) := rfl
private theorem setRlimits_setPState (s : State) (n : ResourceLimits) (ps : PState) :
    ((stateSetRlimits s n)).setPState ps = (stateSetRlimits (s.setPState ps) n) := rfl
private theorem setRlimits_setFpsr (s : State) (n : ResourceLimits) (f : BitVec 32) :
    ((stateSetRlimits s n)).setFpsr f = (stateSetRlimits (s.setFpsr f) n) := rfl
private theorem setRlimits_orFpsr (s : State) (n : ResourceLimits) (f : BitVec 32) :
    ((stateSetRlimits s n)).orFpsr f = (stateSetRlimits (s.orFpsr f) n) := rfl
private theorem setRlimits_setMem (s : State) (n : ResourceLimits) (m : Memory) :
    ((stateSetRlimits s n)).setMem m = (stateSetRlimits (s.setMem m) n) := rfl
private theorem setRlimits_setStatus (s : State) (n : ResourceLimits) (st : ExecStatus) :
    ((stateSetRlimits s n)).setStatus st = (stateSetRlimits (s.setStatus st) n) := rfl
private theorem setRlimits_setBrk (s : State) (n : ResourceLimits) (b : BitVec 64) :
    ((stateSetRlimits s n)).setBrk b = (stateSetRlimits (s.setBrk b) n) := rfl
private theorem setRlimits_setFs (s : State) (n : ResourceLimits) (fs : FsState) :
    ((stateSetRlimits s n)).setFs fs = (stateSetRlimits (s.setFs fs) n) := rfl
private theorem setRlimits_setSigAction (s : State) (n : ResourceLimits) (sig : BitVec 32) (act : SigAction) :
    ((stateSetRlimits s n)).setSigAction sig act = (stateSetRlimits (s.setSigAction sig act) n) := rfl
private theorem setRlimits_setSigAltStack (s : State) (n : ResourceLimits) (sas : SigAltStack) :
    ((stateSetRlimits s n)).setSigAltStack sas = (stateSetRlimits (s.setSigAltStack sas) n) := rfl
private theorem setRlimits_setSigMask (s : State) (n : ResourceLimits) (m : BitVec 64) :
    ((stateSetRlimits s n)).setSigMask m = (stateSetRlimits (s.setSigMask m) n) := rfl
private theorem setRlimits_setSigPending (s : State) (n : ResourceLimits) (p : BitVec 64) :
    ((stateSetRlimits s n)).setSigPending p = (stateSetRlimits (s.setSigPending p) n) := rfl
private theorem setRlimits_setDit (s : State) (n : ResourceLimits) (d : Bool) :
    ((stateSetRlimits s n)).setDit d = (stateSetRlimits (s.setDit d) n) := rfl
private theorem setRlimits_stepExclOracle (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).stepExclOracle = (stateSetRlimits s.stepExclOracle n) := rfl
private theorem setRlimits_appendTrace (s : State) (n : ResourceLimits) (evs : List TraceEvent) :
    ((stateSetRlimits s n)).appendTrace evs = (stateSetRlimits (s.appendTrace evs) n) := rfl
private theorem setRlimits_vregs (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).vregs = s.vregs := rfl
private theorem setRlimits_exclFails (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).exclFails = s.exclFails := rfl
private theorem setRlimits_spAligned (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).spAligned = s.spAligned := rfl
private theorem setRlimits_readVReg128 (s : State) (n : ResourceLimits) (i : BitVec 5) :
    ((stateSetRlimits s n)).readVReg128 i = s.readVReg128 i := rfl
private theorem setRlimits_readReg64_fn (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).readReg64 = s.readReg64 := rfl
private theorem setRlimits_readReg32_fn (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).readReg32 = s.readReg32 := rfl
private theorem setRlimits_readReg_fn (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).readReg = s.readReg := rfl
private theorem setRlimits_readVReg64_fn (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).readVReg64 = s.readVReg64 := rfl
private theorem setRlimits_readVReg32_fn (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).readVReg32 = s.readVReg32 := rfl
private theorem setRlimits_readVReg16_fn (s : State) (n : ResourceLimits) :
    ((stateSetRlimits s n)).readVReg16 = s.readVReg16 := rfl
private theorem setRlimits_checkRegSPAligned_fn (s : State) (n : ResourceLimits) :
    checkRegSPAligned ((stateSetRlimits s n)) = checkRegSPAligned s := rfl
private theorem setRlimits_setRlimits (s : State) (m n : ResourceLimits) :
    (stateSetRlimits ((stateSetRlimits s m)) n) = (stateSetRlimits s n) := rfl
private theorem ite_eq_cond {α : Sort _} (b : Bool) (t e : α) :
    (if b = true then t else e) = cond b t e := by
  cases b <;> rfl
private theorem cond_setRlimits (b : Bool) (t e : State) (n : ResourceLimits) :
    (stateSetRlimits (cond b t e) n) = cond b ((stateSetRlimits t n)) ((stateSetRlimits e n)) := by
  cases b <;> rfl
private theorem cond_writeReg (b : Bool) (t e : State) (w : Width) (r : Reg) (v : BitVec 64) :
    (cond b t e).writeReg w r v = cond b (t.writeReg w r v) (e.writeReg w r v) := by
  cases b <;> rfl
private theorem cond_advancePC (b : Bool) (t e : State) :
    (cond b t e).advancePC = cond b t.advancePC e.advancePC := by
  cases b <;> rfl
private theorem ite_setRlimits {c : Prop} [Decidable c] (a b : State) (n : ResourceLimits) :
    (stateSetRlimits (if c then a else b) n) =
      if c then (stateSetRlimits a n) else (stateSetRlimits b n) := by
  split <;> rfl
private theorem setRlimits_mk (regs : RegFile) (vregs : VRegFile) (sp pc : BitVec 64)
    (pstate : PState) (mem : Memory) (tpidrEl0 : BitVec 64) (fpsr : BitVec 32)
    (dit : Bool) (exclFails : List Bool) (sve : SveState) (status : ExecStatus)
    (s : State) (n : ResourceLimits) :
    (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr dit exclFails sve status
      ((stateSetRlimits s n)).os) =
    (stateSetRlimits (CpuState.mk regs vregs sp pc pstate mem tpidrEl0 fpsr dit exclFails sve status
      s.os) n) := rfl

private theorem setRlimits_sve (s : State) (n : ResourceLimits) :
    (stateSetRlimits s n).sve = s.sve := rfl
private theorem setRlimits_readZReg (s : State) (n : ResourceLimits) (i : BitVec 5) :
    (stateSetRlimits s n).readZReg i = s.readZReg i := rfl
private theorem setRlimits_readPReg (s : State) (n : ResourceLimits) (i : BitVec 4) :
    (stateSetRlimits s n).readPReg i = s.readPReg i := rfl
private theorem setRlimits_readFfr (s : State) (n : ResourceLimits) :
    (stateSetRlimits s n).readFfr = s.readFfr := rfl
private theorem setRlimits_writeZReg (s : State) (n : ResourceLimits) (i : BitVec 5) (v : BitVec 2048) :
    (stateSetRlimits s n).writeZReg i v = stateSetRlimits (s.writeZReg i v) n := rfl
private theorem setRlimits_writePReg (s : State) (n : ResourceLimits) (i : BitVec 4) (v : BitVec 256) :
    (stateSetRlimits s n).writePReg i v = stateSetRlimits (s.writePReg i v) n := rfl
private theorem setRlimits_writeFfr (s : State) (n : ResourceLimits) (v : BitVec 256) :
    (stateSetRlimits s n).writeFfr v = stateSetRlimits (s.writeFfr v) n := rfl

private theorem rlimitsInv_execLd1Normal_go (es msz : SveElemSize) (signed : Bool)
    (s : State) (n : ResourceLimits) (pgVal : BitVec 256) (stride : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 2048),
      Sve.execLd1Normal.go es msz signed (stateSetRlimits s n) pgVal stride rem e curAddr acc =
      Sve.execLd1Normal.go es msz signed s pgVal stride rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, acc => by
    unfold Sve.execLd1Normal.go; dsimp only; simp only [setRlimits_mem]
    by_cases h1 : Sve.activePredElem pgVal e es.bytes = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead curAddr msz.bytes) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2]
        exact rlimitsInv_execLd1Normal_go es msz signed s n pgVal stride k _ _ _
    · simp only [h1]
      exact rlimitsInv_execLd1Normal_go es msz signed s n pgVal stride k _ _ _

private theorem rlimitsInv_execLd1rq_goQuad (es : SveElemSize)
    (s : State) (n : ResourceLimits) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (acc : BitVec 128),
      Sve.execLd1rq.goQuad es (stateSetRlimits s n) pgVal step rem e curAddr acc =
      Sve.execLd1rq.goQuad es s pgVal step rem e curAddr acc
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, acc => by
    unfold Sve.execLd1rq.goQuad; dsimp only; simp only [setRlimits_mem]
    by_cases h1 : Sve.activePredElem pgVal e es.bytes = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (!s.mem.canRead curAddr es.bytes) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2]
        exact rlimitsInv_execLd1rq_goQuad es s n pgVal step k _ _ _
    · simp only [h1]
      exact rlimitsInv_execLd1rq_goQuad es s n pgVal step k _ _ _

private theorem rlimitsInv_execLdN_goRegs (zt : BitVec 5) (loadReg : Nat → Option (BitVec 2048)) :
    ∀ (rem r : Nat) (s : State) (n : ResourceLimits),
      Sve.execLdN.goRegs zt loadReg rem r (stateSetRlimits s n) =
        (Sve.execLdN.goRegs zt loadReg rem r s).map (fun st => stateSetRlimits st n)
  | 0, _, _, _ => rfl
  | rem + 1, r, s, n => by
    unfold Sve.execLdN.goRegs
    cases loadReg r with
    | none => rfl
    | some v => exact rlimitsInv_execLdN_goRegs zt loadReg rem (r + 1) (s.writeZReg _ v) n

private theorem rlimitsInv_execLd1 (kind : SveLoadKind) (es msz : SveElemSize) (signed : Bool)
    (pg : BitVec 3) (zt : BitVec 5) (addr : BitVec 64) (s : State) (n : ResourceLimits) :
    Sve.execLd1 kind es msz signed pg zt addr (stateSetRlimits s n) =
      stateSetRlimits (Sve.execLd1 kind es msz signed pg zt addr s) n := by
  cases kind with
  | normal | nonTemporal =>
    unfold Sve.execLd1 Sve.execLd1Normal; dsimp only
    simp only [setRlimits_sve, setRlimits_readPReg, rlimitsInv_execLd1Normal_go]
    cases Sve.execLd1Normal.go es msz signed s (s.readPReg (pg.zeroExtend 4))
        (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr 0#2048 <;> rfl
  | firstFault | nonFault => rfl

private theorem rlimitsInv_execSt1 (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : ResourceLimits) :
    Sve.execSt1 es msz pg zt addr (stateSetRlimits s n) =
      stateSetRlimits (Sve.execSt1 es msz pg zt addr s) n := by
  unfold Sve.execSt1; dsimp only
  simp only [setRlimits_sve, setRlimits_mem, setRlimits_readPReg, setRlimits_readZReg]
  cases Sve.execSt1.go es msz (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem rlimitsInv_execLd1rq (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : ResourceLimits) :
    Sve.execLd1rq es pg zt addr (stateSetRlimits s n) =
      stateSetRlimits (Sve.execLd1rq es pg zt addr s) n := by
  unfold Sve.execLd1rq; dsimp only
  simp only [setRlimits_sve, setRlimits_readPReg, rlimitsInv_execLd1rq_goQuad]
  cases Sve.execLd1rq.goQuad es s (s.readPReg (pg.zeroExtend 4))
      (BitVec.ofNat 64 es.bytes) (16 / es.bytes) 0 addr 0#128 <;> rfl

private theorem rlimitsInv_execLdN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : ResourceLimits) :
    Sve.execLdN nreg es pg zt addr (stateSetRlimits s n) =
      stateSetRlimits (Sve.execLdN nreg es pg zt addr s) n := by
  unfold Sve.execLdN; dsimp only
  have hlane : ∀ r, Sve.execLdN.goLane nreg es addr (stateSetRlimits s n)
      ((stateSetRlimits s n).readPReg (pg.zeroExtend 4)) r (es.lanes (stateSetRlimits s n).sve.vlBytes) 0 0#2048 =
      Sve.execLdN.goLane nreg es addr s (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048 := by
    intro r
    have hgo : ∀ rem e acc,
        Sve.execLdN.goLane nreg es addr (stateSetRlimits s n) (s.readPReg (pg.zeroExtend 4)) r rem e acc =
        Sve.execLdN.goLane nreg es addr s (s.readPReg (pg.zeroExtend 4)) r rem e acc := by
      intro rem
      induction rem with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro e acc
        unfold Sve.execLdN.goLane; dsimp only; simp only [setRlimits_mem]
        by_cases h1 : Sve.activePredElem (s.readPReg (pg.zeroExtend 4)) e es.bytes = true
        · simp only [h1, ↓reduceIte]
          by_cases h2 : (!s.mem.canRead (addr + BitVec.ofNat 64 ((e * nreg + r) * es.bytes)) es.bytes) = true
          · simp only [h2, ↓reduceIte]
          · simp only [h2]; exact ih _ _
        · simp only [h1]; exact ih _ _
    exact hgo _ _ _
  have hfn : (fun r => Sve.execLdN.goLane nreg es addr (stateSetRlimits s n)
      ((stateSetRlimits s n).readPReg (pg.zeroExtend 4)) r (es.lanes (stateSetRlimits s n).sve.vlBytes) 0 0#2048) =
      (fun r => Sve.execLdN.goLane nreg es addr s (s.readPReg (pg.zeroExtend 4)) r (es.lanes s.sve.vlBytes) 0 0#2048) :=
    funext hlane
  rw [hfn, rlimitsInv_execLdN_goRegs]
  cases Sve.execLdN.goRegs zt _ nreg 0 s <;> rfl

private theorem rlimitsInv_execStN_goReg (es : SveElemSize) (zt : BitVec 5)
    (s : State) (n : ResourceLimits) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remR r e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goReg es zt (stateSetRlimits s n) pgVal step remR r e curAddr curMem =
      Sve.execStN.goReg es zt s pgVal step remR r e curAddr curMem
  | 0, _, _, _, _ => rfl
  | k + 1, r, e, curAddr, curMem => by
    unfold Sve.execStN.goReg; dsimp only; simp only [setRlimits_readZReg]
    by_cases h1 : Sve.activePredElem pgVal e es.bytes = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (!curMem.canWrite curAddr es.bytes) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2]
        exact rlimitsInv_execStN_goReg es zt s n pgVal step k _ _ _ _
    · simp only [h1]
      exact rlimitsInv_execStN_goReg es zt s n pgVal step k _ _ _ _

private theorem rlimitsInv_execStN_goLane (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (n : ResourceLimits) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (curMem : Memory),
      Sve.execStN.goLane nreg es zt (stateSetRlimits s n) pgVal step remE e curAddr curMem =
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr curMem
  | 0, _, _, _ => rfl
  | k + 1, e, curAddr, curMem => by
    unfold Sve.execStN.goLane
    rw [rlimitsInv_execStN_goReg]
    cases Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr curMem with
    | none => rfl
    | some p => exact rlimitsInv_execStN_goLane nreg es zt s n pgVal step k _ _ _

private theorem rlimitsInv_execStN (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) (n : ResourceLimits) :
    Sve.execStN nreg es pg zt addr (stateSetRlimits s n) =
      stateSetRlimits (Sve.execStN nreg es pg zt addr s) n := by
  unfold Sve.execStN; dsimp only
  simp only [setRlimits_sve, setRlimits_mem, setRlimits_readPReg, rlimitsInv_execStN_goLane]
  cases Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4))
      (BitVec.ofNat 64 es.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem ite_congr_eq {α : Sort _} {c : Prop} [Decidable c] {a1 a2 b1 b2 : α}
    (ha : a1 = a2) (hb : b1 = b2) : (if c then a1 else b1) = (if c then a2 else b2) := by
  split <;> assumption

private theorem option_map_ite {α β : Type} {c : Prop} [Decidable c] (f : α → β) (a b : Option α) :
    (if c then a else b).map f = if c then a.map f else b.map f := by
  split <;> rfl

private theorem rlimitsInv_goGatherSV (msz : SveElemSize) (signed offSigned offIs64 : Bool)
    (s : State) (n : ResourceLimits) (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64)
    (zmVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherSV (stateSetRlimits s n) msz signed offSigned offIs64
        es pgVal base zmVal scale rem e acc =
      Sve.execMemOrCtrl?.goGatherSV s msz signed offSigned offIs64
        es pgVal base zmVal scale rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execMemOrCtrl?.goGatherSV; dsimp only; simp only [setRlimits_mem]
    repeat (first
      | rfl
      | exact rlimitsInv_goGatherSV msz signed offSigned offIs64 s n es pgVal base zmVal scale k _ _
      | apply ite_congr_eq)

private theorem rlimitsInv_goGatherVI (is64 : Bool) (msz : SveElemSize) (signed : Bool)
    (s : State) (n : ResourceLimits) (es : SveElemSize) (pgVal : BitVec 256)
    (znVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (acc : BitVec 2048),
      Sve.execMemOrCtrl?.goGatherVI (stateSetRlimits s n) is64 msz signed
        es pgVal znVal immOff rem e acc =
      Sve.execMemOrCtrl?.goGatherVI s is64 msz signed
        es pgVal znVal immOff rem e acc
  | 0, _, _ => rfl
  | k + 1, e, acc => by
    unfold Sve.execMemOrCtrl?.goGatherVI; dsimp only; simp only [setRlimits_mem]
    repeat (first
      | rfl
      | exact rlimitsInv_goGatherVI is64 msz signed s n es pgVal znVal immOff k _ _
      | apply ite_congr_eq)

private theorem rlimitsInv_execMemOrCtrl? (op : SveInstr) (s : State) (n : ResourceLimits) :
    Sve.execMemOrCtrl? op (stateSetRlimits s n) =
      (Sve.execMemOrCtrl? op s).map (fun st => stateSetRlimits st n) := by
  cases op with
  | ld1GatherScalarVec is64 msz signed firstFault scaled offSigned offIs64 pg rn zm zt =>
    dsimp only [Sve.execMemOrCtrl?]
    cases firstFault with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, setRlimits_sve, setRlimits_spAligned,
        setRlimits_readReg64, setRlimits_readZReg, setRlimits_readPReg, rlimitsInv_goGatherSV]
      by_cases hsp : (rn == 31#5 && !s.spAligned) = true
      · simp only [hsp]; rfl
      · simp only [hsp]
        cases Sve.execMemOrCtrl?.goGatherSV s msz signed offSigned offIs64
            (if is64 = true then SveElemSize.D64 else SveElemSize.S32) (s.readPReg (pg.zeroExtend 4))
            (s.readReg64 (Reg.fromSPBits rn)) (s.readZReg zm) (if scaled = true then msz.shift else 0)
            ((if is64 = true then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 0#2048 <;> rfl
  | ld1GatherVecImm is64 msz signed firstFault pg zn zt imm5 =>
    dsimp only [Sve.execMemOrCtrl?]
    cases firstFault with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, setRlimits_sve, setRlimits_readZReg,
        setRlimits_readPReg, rlimitsInv_goGatherVI]
      cases Sve.execMemOrCtrl?.goGatherVI s is64 msz signed
          (if is64 = true then SveElemSize.D64 else SveElemSize.S32) (s.readPReg (pg.zeroExtend 4))
          (s.readZReg zn) (BitVec.ofNat 64 (imm5.toNat * msz.bytes))
          ((if is64 = true then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 0#2048 <;> rfl
  | st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm zt =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setRlimits_sve, setRlimits_spAligned, setRlimits_mem, setRlimits_readReg64,
      setRlimits_readZReg, setRlimits_readPReg]
    by_cases hsp : (rn == 31#5 && !s.spAligned) = true
    · simp only [hsp]; rfl
    · simp only [hsp]
      cases Sve.execMemOrCtrl?.goScatterSV msz offSigned offIs64
          (if is64 = true then SveElemSize.D64 else SveElemSize.S32) (s.readPReg (pg.zeroExtend 4))
          (s.readReg64 (Reg.fromSPBits rn)) (s.readZReg zm) (s.readZReg zt)
          (if scaled = true then msz.shift else 0)
          ((if is64 = true then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 s.mem <;> rfl
  | st1ScatterVecImm is64 msz pg zn zt imm5 =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setRlimits_sve, setRlimits_mem, setRlimits_readZReg, setRlimits_readPReg]
    cases Sve.execMemOrCtrl?.goScatterVI is64 msz (if is64 = true then SveElemSize.D64 else SveElemSize.S32)
        (s.readPReg (pg.zeroExtend 4)) (s.readZReg zn) (s.readZReg zt)
        (BitVec.ofNat 64 (imm5.toNat * msz.bytes))
        ((if is64 = true then SveElemSize.D64 else SveElemSize.S32).lanes s.sve.vlBytes) 0 s.mem <;> rfl
  | ldrZ _ rn _ | strZ _ rn _ | ldrP _ rn _ | strP _ rn _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setRlimits_sve, setRlimits_spAligned, setRlimits_mem, setRlimits_readReg64,
      setRlimits_readZReg, setRlimits_readPReg, option_map_ite]
    repeat (first | rfl | apply ite_congr_eq)
  | ld1Imm kind _ _ _ _ rn _ _ | ld1Reg kind _ _ _ _ rn _ _ =>
    cases kind with
    | firstFault | nonFault => dsimp only [Sve.execMemOrCtrl?]; rfl
    | normal | nonTemporal =>
      dsimp only [Sve.execMemOrCtrl?]
      simp only [setRlimits_sve, setRlimits_spAligned, setRlimits_readReg64,
        rlimitsInv_execLd1, option_map_ite]
      repeat (first | rfl | apply ite_congr_eq)
  | st1Imm _ _ _ _ rn _ _ | st1Reg _ _ _ _ rn _ _
  | ld1rqImm _ _ rn _ _ | ld1rqReg _ _ rn _ _
  | ldNImm _ _ _ rn _ _ | ldNReg _ _ _ rn _ _ | stNImm _ _ _ rn _ _ | stNReg _ _ _ rn _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setRlimits_sve, setRlimits_spAligned, setRlimits_readReg64,
      rlimitsInv_execSt1, rlimitsInv_execLd1rq,
      rlimitsInv_execLdN, rlimitsInv_execStN, option_map_ite]
    repeat (first | rfl | apply ite_congr_eq)
  | ld1r _ _ _ _ rn _ _ =>
    dsimp only [Sve.execMemOrCtrl?]
    simp only [setRlimits_sve, setRlimits_spAligned, setRlimits_mem, setRlimits_readReg64,
      setRlimits_readPReg, option_map_ite]
    repeat (first | rfl | apply ite_congr_eq)
  | rdffr pred setFlags _ =>
    cases pred <;> cases setFlags <;> (dsimp only [Sve.execMemOrCtrl?]; rfl)
  | ptrue _ setFlags _ _ | predLogic _ setFlags _ _ _ _ _ | predBrk _ setFlags _ _ _ _
  | predBrkp _ setFlags _ _ _ _ | predBrkn setFlags _ _ _ =>
    cases setFlags <;> (dsimp only [Sve.execMemOrCtrl?]; rfl)
  | _ =>
    dsimp only [Sve.execMemOrCtrl?]
    rfl

private theorem rlimitsInv_execArith? (op : SveInstr) (s : State) (n : ResourceLimits) :
    Sve.execArith? op (stateSetRlimits s n) =
      (Sve.execArith? op s).map (fun st => stateSetRlimits st n) := by
  cases op with
  | sraImm es sop _ _ _ =>
    cases sop <;> (dsimp only [Sve.execArith?]; simp only [setRlimits_sve, setRlimits_readZReg, setRlimits_writeZReg, setRlimits_advancePC, option_map_ite, Option.map_some]; repeat (first | rfl | apply ite_congr_eq))
  | clastVec es _ pg _ _ =>
    dsimp only [Sve.execArith?]
    simp only [setRlimits_sve, setRlimits_readPReg]
    cases Sve.Arith.lastActiveLane (s.readPReg (pg.zeroExtend 4)) (es.lanes s.sve.vlBytes) es.bytes <;> rfl
  | _ =>
    dsimp only [Sve.execArith?]
    try simp only [option_map_ite]
    first | rfl | (cases ‹SveElemSize› <;> rfl) | repeat (first | rfl | apply ite_congr_eq)

private theorem rlimitsInv_execFp? (op : SveInstr) (s : State) (n : ResourceLimits) :
    Sve.execFp? op (stateSetRlimits s n) =
      (Sve.execFp? op s).map (fun st => stateSetRlimits st n) := by
  cases op with
  | fpUnaryPred es uop _ _ _ =>
    cases es <;> cases uop <;> (dsimp only [Sve.execFp?]; repeat (first | rfl | split))
  | _ =>
    dsimp only [Sve.execFp?]
    first | rfl | (cases ‹SveElemSize› <;> rfl)

private theorem rlimitsInv_execSveInst (op : SveInstr) (s : State) (n : ResourceLimits) :
    execSveInst op (stateSetRlimits s n) = stateSetRlimits (execSveInst op s) n := by
  unfold execSveInst
  rw [rlimitsInv_execMemOrCtrl?]
  cases Sve.execMemOrCtrl? op s with
  | some s' => rfl
  | none =>
    dsimp only
    rw [rlimitsInv_execArith?]
    cases Sve.execArith? op s with
    | some s' => rfl
    | none =>
      dsimp only
      rw [rlimitsInv_execFp?]
      cases Sve.execFp? op s <;> rfl

private theorem simdLoadRegs_setRlimits (sz : SimdMemSize) (m : Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State) (n : ResourceLimits),
      simdLoadRegs sz m k vt ea ((stateSetRlimits s n)) =
        (stateSetRlimits (simdLoadRegs sz m k vt ea s) n)
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, s, n => by
    unfold simdLoadRegs
    rw [setRlimits_writeVReg128]
    exact simdLoadRegs_setRlimits sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _ n


private theorem eq_of_ite_rlimits {c : Prop} [inst : Decidable c] {a1 b1 a2 b2 : State} {n : ResourceLimits}
    (ht : a1 = (stateSetRlimits a2 n)) (hf : b1 = (stateSetRlimits b2 n)) :
    (if c then a1 else b1) = (stateSetRlimits (if c then a2 else b2) n) := by
  cases inst
  · exact hf
  · exact ht

private theorem eq_of_ite_writeReg_adv_rlimits {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : State} {w : Width} {r : Reg} {v1 v2 : BitVec 64} {n : ResourceLimits}
    (hv : v1 = v2) (ht : a1 = (stateSetRlimits a2 n)) (hf : b1 = (stateSetRlimits b2 n)) :
    ((if c then a1 else b1).writeReg w r v1).advancePC =
      (stateSetRlimits ((if c then a2 else b2).writeReg w r v2).advancePC n) := by
  subst hv
  cases inst
  · change (b1.writeReg w r v1).advancePC = (stateSetRlimits (b2.writeReg w r v1).advancePC n)
    rw [hf]; rfl
  · change (a1.writeReg w r v1).advancePC = (stateSetRlimits (a2.writeReg w r v1).advancePC n)
    rw [ht]; rfl

private theorem eq_of_ite_writeReg2_adv_rlimits {c : Prop} [inst : Decidable c]
    {a1 b1 a2 b2 : State} {w : Width} {r1 r2 : Reg} {u1 u2 v1 v2 : BitVec 64} {n : ResourceLimits}
    (hu : u1 = u2) (hv : v1 = v2)
    (ht : a1 = (stateSetRlimits a2 n)) (hf : b1 = (stateSetRlimits b2 n)) :
    (((if c then a1 else b1).writeReg w r1 u1).writeReg w r2 v1).advancePC =
      (stateSetRlimits (((if c then a2 else b2).writeReg w r1 u2).writeReg w r2 v2).advancePC n) := by
  subst hu; subst hv
  cases inst
  · change ((b1.writeReg w r1 u1).writeReg w r2 v1).advancePC =
      (stateSetRlimits ((b2.writeReg w r1 u1).writeReg w r2 v1).advancePC n)
    rw [hf]; rfl
  · change ((a1.writeReg w r1 u1).writeReg w r2 v1).advancePC =
      (stateSetRlimits ((a2.writeReg w r1 u1).writeReg w r2 v1).advancePC n)
    rw [ht]; rfl


private theorem applySimdResult_setRlimits (s : State) (n : ResourceLimits)
    (rd : BitVec 5) (r : Except String (BitVec 128)) :
    applySimdResult ((stateSetRlimits s n)) rd r = (stateSetRlimits (applySimdResult s rd r) n) := by
  cases r <;> rfl

private theorem applySimdSatResult_setRlimits (s : State) (n : ResourceLimits)
    (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32)) :
    applySimdSatResult ((stateSetRlimits s n)) rd r f =
      (stateSetRlimits (applySimdSatResult s rd r f) n) := by
  cases r <;> cases f <;> rfl

private theorem rlimitsInv_execAddSubImm (w : Width) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) :
    RlimitsInv (execAddSubImm w op rd rn imm12 shift12) := by
  intro s n; dsimp only [execAddSubImm]; repeat rw [setRlimits_readReg]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem rlimitsInv_execAddSubExt (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amount : Nat) :
    RlimitsInv (execAddSubExt w op rd rn rm ext amount) := by
  intro s n; dsimp only [execAddSubExt]
  repeat rw [setRlimits_readReg]
  repeat rw [setRlimits_readReg64]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem rlimitsInv_execAddSubShift (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) :
    RlimitsInv (execAddSubShift w op rd rn rm shift amount) := by
  intro s n; dsimp only [execAddSubShift]; repeat rw [setRlimits_readReg]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;> rfl

private theorem rlimitsInv_execAddSubCarry (w : Width) (op : AddSubOp) (rd rn rm : Reg) :
    RlimitsInv (execAddSubCarry w op rd rn rm) := by
  intro s n; dsimp only [execAddSubCarry]
  repeat rw [setRlimits_readReg]
  repeat rw [setRlimits_pstate]
  cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;> rfl

private theorem rlimitsInv_execLogicalImm (w : Width) (op : LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) : RlimitsInv (execLogicalImm w op rd rn mask) := by
  intro s n; dsimp only [execLogicalImm]
  repeat rw [setRlimits_readReg]
  repeat rw [setRlimits_pstate]
  cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;> rfl

private theorem rlimitsInv_execLogicalShift (w : Width) (op : LogicalOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) :
    RlimitsInv (execLogicalShift w op rd rn rm shift amount) := by
  intro s n; dsimp only [execLogicalShift]
  repeat rw [setRlimits_readReg]
  repeat rw [setRlimits_pstate]
  cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;> rfl

private theorem rlimitsInv_execCondCompare (w : Width) (isSub isImm : Bool)
    (rn : Reg) (rhs : BitVec 64) (rm : Reg) (nzcv : BitVec 4) (cond : CondCode) :
    RlimitsInv (execCondCompare w isSub isImm rn rhs rm nzcv cond) := by
  intro s n; dsimp only [execCondCompare]
  repeat rw [setRlimits_pstate]
  repeat rw [setRlimits_readReg]
  apply eq_of_ite_rlimits
  · cases (evalAddSub w _ (s.readReg w rn) _ none).2 <;> rfl
  · rfl

private theorem rlimitsInv_execLdr (w : Width) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (addr : AddrMode) : RlimitsInv (execLdr w sz signed rt addr) := by
  intro s n
  dsimp only [execLdr]
  rw [setRlimits_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_setStatus, setRlimits_writeReg,
      setRlimits_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_setStatus, setRlimits_writeReg,
      setRlimits_writeReg64, setRlimits_advancePC]

private theorem rlimitsInv_execStr (sz : MemWidth) (rt : Reg) (addr : AddrMode) :
    RlimitsInv (execStr sz rt addr) := by
  intro s n
  dsimp only [execStr]
  rw [setRlimits_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_readReg64, setRlimits_setStatus,
      setRlimits_setMem, setRlimits_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_readReg64, setRlimits_setStatus,
      setRlimits_setMem, setRlimits_writeReg64, setRlimits_advancePC]

private theorem rlimitsInv_execLdp (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) :
    RlimitsInv (execLdp w signed rt1 rt2 addr) := by
  intro s n
  dsimp only [execLdp]
  rw [setRlimits_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_setStatus, setRlimits_writeReg,
      setRlimits_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_setStatus, setRlimits_writeReg,
      setRlimits_writeReg64, setRlimits_advancePC]

private theorem rlimitsInv_execStp (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) :
    RlimitsInv (execStp w rt1 rt2 addr) := by
  intro s n
  dsimp only [execStp]
  rw [setRlimits_evalAddrMode]
  cases (evalAddrMode s addr).2 with
  | none =>
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_readReg64, setRlimits_setStatus,
      setRlimits_setMem, setRlimits_advancePC]
  | some p =>
    rcases p with ⟨_, _⟩
    simp only [ite_eq_cond]
    simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
      setRlimits_mem, setRlimits_readReg64, setRlimits_setStatus,
      setRlimits_setMem, setRlimits_writeReg64, setRlimits_advancePC]

private theorem rlimitsInv_ldarStlr (sz : MemWidth) (isLoad : Bool) (rn rt : Reg) :
    RlimitsInv (execInstPure (.ldarStlr sz isLoad rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_setStatus, setRlimits_writeReg,
    setRlimits_setMem, setRlimits_advancePC]

private theorem rlimitsInv_ldxr (sz : MemWidth) (acq : Bool) (rn rt : Reg) :
    RlimitsInv (execInstPure (.ldxr sz acq rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_setStatus, setRlimits_writeReg,
    setRlimits_advancePC]

private theorem rlimitsInv_stxr (sz : MemWidth) (rel : Bool) (rs rn rt : Reg) :
    RlimitsInv (execInstPure (.stxr sz rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_exclWillFail, setRlimits_stepExclOracle,
    setRlimits_setStatus, setRlimits_writeReg, setRlimits_setMem,
    setRlimits_advancePC]

private theorem rlimitsInv_ldxp (sz : MemWidth) (acq : Bool) (rn rt rt2 : Reg) :
    RlimitsInv (execInstPure (.ldxp sz acq rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_setStatus, setRlimits_writeReg,
    setRlimits_advancePC]

private theorem rlimitsInv_stxp (sz : MemWidth) (rel : Bool) (rs rn rt rt2 : Reg) :
    RlimitsInv (execInstPure (.stxp sz rel rs rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_exclWillFail, setRlimits_stepExclOracle,
    setRlimits_setStatus, setRlimits_writeReg, setRlimits_setMem,
    setRlimits_advancePC]

private theorem rlimitsInv_cas (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) :
    RlimitsInv (execInstPure (.cas sz acq rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, cond_writeReg, cond_advancePC,
    setRlimits_setStatus, setRlimits_setMem, setRlimits_writeReg,
    setRlimits_advancePC]

private theorem rlimitsInv_casp (sz : MemWidth) (acq rel : Bool) (rs rs2 rn rt rt2 : Reg) :
    RlimitsInv (execInstPure (.casp sz acq rel rs rs2 rn rt rt2)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_readReg_fn,
    setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, cond_writeReg, cond_advancePC,
    setRlimits_setStatus, setRlimits_setMem, setRlimits_writeReg,
    setRlimits_advancePC]

private theorem rlimitsInv_atomicRmw (op : AtomicOp) (sz : MemWidth) (acq rel : Bool) (rs rn rt : Reg) :
    RlimitsInv (execInstPure (.atomicRmw op sz acq rel rs rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_setStatus, setRlimits_setMem,
    setRlimits_writeReg, setRlimits_advancePC]

private theorem rlimitsInv_ldapr (sz : MemWidth) (rn rt : Reg) :
    RlimitsInv (execInstPure (.ldapr sz rn rt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_setStatus, setRlimits_writeReg,
    setRlimits_advancePC]

private theorem rlimitsInv_ldapurStlur (sz : MemWidth) (opc : BitVec 2) (rn rt : Reg) (offset : BitVec 64) :
    RlimitsInv (execInstPure (.ldapurStlur sz opc rn rt offset)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits, setRlimits_setStatus, setRlimits_setMem,
    setRlimits_writeReg, setRlimits_advancePC]

private theorem rlimitsInv_simdLdSt1Single (isLoad q postIdx : Bool) (rm : VReg)
    (opcode : BitVec 3) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) :
    RlimitsInv (execInstPure (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt)) := by
  intro s n; dsimp only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn,
    setRlimits_readVReg128_fn, setRlimits_mem]
  simp only [ite_eq_cond]
  simp only [cond_setRlimits,
    setRlimits_regs, setRlimits_vregs, setRlimits_sp, setRlimits_pc,
    setRlimits_pstate, setRlimits_tpidrEl0, setRlimits_fpsr,
    setRlimits_dit, setRlimits_exclFails, setRlimits_sve,
    setRlimits_setStatus, setRlimits_writeVReg128, setRlimits_writeReg64,
    setRlimits_setMem, setRlimits_advancePC, setRlimits_mk]

private theorem rlimitsInv_postIdx_finish (n : ResourceLimits) (postIdx : Bool)
    (rn : Reg) (eaInc : BitVec 64) {s1 s1' : State} (h1 : s1' = (stateSetRlimits s1 n)) :
    (if postIdx then (s1'.writeReg64 rn eaInc).advancePC else s1'.advancePC) =
    (stateSetRlimits (if postIdx then (s1.writeReg64 rn eaInc).advancePC else s1.advancePC) n) := by
  subst h1; cases postIdx <;> rfl

private theorem rlimitsInv_simdLdStSingle (isLoad q postIdx : Bool) (selem : Nat) (rm : VReg)
    (scale : BitVec 2) (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) :
    RlimitsInv (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn,
    setRlimits_readVReg128_fn, setRlimits_mem]
  apply eq_of_ite_rlimits; · rfl
  apply eq_of_ite_rlimits; · rfl
  dsimp only
  apply eq_of_ite_rlimits
  · apply eq_of_ite_rlimits; · rfl
    refine rlimitsInv_postIdx_finish n postIdx rn _ ?_
    by_cases h3 : selem >= 3 <;> by_cases h4 : selem >= 4 <;>
      simp only [h3, h4, ↓reduceIte, setRlimits_writeVReg128]
  · apply eq_of_ite_rlimits; · rfl
    exact rlimitsInv_postIdx_finish n postIdx rn _ (setRlimits_setMem _ _ _)

private theorem rlimitsInv_simdLdStMulti (isLoad q : Bool) (size : BitVec 2) (selem : Nat)
    (rn : Reg) (postIdx : Bool) (rm vt : VReg) :
    RlimitsInv (execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn,
    setRlimits_readVReg128_fn, setRlimits_mem]
  apply eq_of_ite_rlimits; · rfl
  apply eq_of_ite_rlimits; · rfl
  dsimp only
  apply eq_of_ite_rlimits
  · apply eq_of_ite_rlimits; · rfl
    refine rlimitsInv_postIdx_finish n postIdx rn _ ?_
    by_cases h3 : selem >= 3 <;> by_cases h4 : selem >= 4 <;>
      simp only [h3, h4, ↓reduceIte, setRlimits_writeVReg128]
  · apply eq_of_ite_rlimits; · rfl
    exact rlimitsInv_postIdx_finish n postIdx rn _ (setRlimits_setMem _ _ _)

private theorem rlimitsInv_simdLd1r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : RlimitsInv (execInstPure (.simdLd1r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  apply eq_of_ite_rlimits; · rfl
  apply eq_of_ite_rlimits; · rfl
  exact rlimitsInv_postIdx_finish n postIdx rn _ (setRlimits_writeVReg128 _ _ _ _)

private theorem setRlimits_writeVReg128_2 (s : State) (n : ResourceLimits)
    (i1 i2 : VReg) (v1 v2 : BitVec 128) :
    (((stateSetRlimits s n)).writeVReg128 i1 v1).writeVReg128 i2 v2 =
      (stateSetRlimits ((s.writeVReg128 i1 v1).writeVReg128 i2 v2) n) := rfl

private theorem setRlimits_writeVReg128_3 (s : State) (n : ResourceLimits)
    (i1 i2 i3 : VReg) (v1 v2 v3 : BitVec 128) :
    ((((stateSetRlimits s n)).writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3 =
      (stateSetRlimits (((s.writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3) n) := rfl

private theorem setRlimits_writeVReg128_4 (s : State) (n : ResourceLimits)
    (i1 i2 i3 i4 : VReg) (v1 v2 v3 v4 : BitVec 128) :
    (((((stateSetRlimits s n)).writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).writeVReg128 i4 v4 =
      (stateSetRlimits ((((s.writeVReg128 i1 v1).writeVReg128 i2 v2).writeVReg128 i3 v3).writeVReg128 i4 v4) n) := rfl

private theorem rlimitsInv_simdLd2r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : RlimitsInv (execInstPure (.simdLd2r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  apply eq_of_ite_rlimits; · rfl
  apply eq_of_ite_rlimits; · rfl
  exact rlimitsInv_postIdx_finish n postIdx rn _
    (setRlimits_writeVReg128_2 s n _ _ _ _)

private theorem rlimitsInv_simdLd3r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : RlimitsInv (execInstPure (.simdLd3r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  apply eq_of_ite_rlimits; · rfl
  apply eq_of_ite_rlimits; · rfl
  exact rlimitsInv_postIdx_finish n postIdx rn _
    (setRlimits_writeVReg128_3 s n _ _ _ _ _ _)

private theorem rlimitsInv_simdLd4r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : VReg) : RlimitsInv (execInstPure (.simdLd4r q size rn postIdx rm vt)) := by
  intro s n
  dsimp (config := { zeta := false }) only [execInstPure]
  rw [setRlimits_checkRegSPAligned_fn, setRlimits_readReg64_fn, setRlimits_mem]
  apply eq_of_ite_rlimits; · rfl
  apply eq_of_ite_rlimits; · rfl
  exact rlimitsInv_postIdx_finish n postIdx rn _
    (setRlimits_writeVReg128_4 s n _ _ _ _ _ _ _ _)

private theorem rlimitsInv_simdThreeSame (q u : Bool) (size : BitVec 2) (rm : VReg)
    (opcode : BitVec 5) (rn rd : VReg) :
    RlimitsInv (execInstPure (.simdThreeSame q u size rm opcode rn rd)) := by
  intro s n
  dsimp only [execInstPure]
  rw [setRlimits_readVReg128_fn]
  apply eq_of_ite_rlimits
  · rcases u with _ | _ <;> rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩ <;>
      first | rfl | exact applySimdSatResult_setRlimits s n rd _ _ | omega
  · repeat (first | apply eq_of_ite_rlimits | rw [applySimdSatResult_setRlimits] | rfl)

private theorem rlimitsInv_execInst_noSyscalls (inst : Instr) :
    RlimitsInv (execInstPure inst) := by
  intro s n
  cases inst with
  | ldarStlr sz isLoad rn rt => exact rlimitsInv_ldarStlr sz isLoad rn rt s n
  | ldxr sz acq rn rt => exact rlimitsInv_ldxr sz acq rn rt s n
  | stxr sz rel rs rn rt => exact rlimitsInv_stxr sz rel rs rn rt s n
  | ldxp sz acq rn rt rt2 => exact rlimitsInv_ldxp sz acq rn rt rt2 s n
  | stxp sz rel rs rn rt rt2 => exact rlimitsInv_stxp sz rel rs rn rt rt2 s n
  | cas sz acq rel rs rn rt => exact rlimitsInv_cas sz acq rel rs rn rt s n
  | casp sz acq rel rs rs2 rn rt rt2 => exact rlimitsInv_casp sz acq rel rs rs2 rn rt rt2 s n
  | atomicRmw op sz acq rel rs rn rt => exact rlimitsInv_atomicRmw op sz acq rel rs rn rt s n
  | ldapr sz rn rt => exact rlimitsInv_ldapr sz rn rt s n
  | ldapurStlur sz opc rn rt offset => exact rlimitsInv_ldapurStlur sz opc rn rt offset s n
  | addSubImm w op rd rn imm12 shift12 => exact rlimitsInv_execAddSubImm w op rd rn imm12 shift12 s n
  | addSubExt w op rd rn rm ext amount => exact rlimitsInv_execAddSubExt w op rd rn rm ext amount s n
  | addSubShift w op rd rn rm shift amount => exact rlimitsInv_execAddSubShift w op rd rn rm shift amount s n
  | addSubCarry w op rd rn rm => exact rlimitsInv_execAddSubCarry w op rd rn rm s n
  | logicalImm w op rd rn mask => exact rlimitsInv_execLogicalImm w op rd rn mask s n
  | logicalShift w op rd rn rm shift amount => exact rlimitsInv_execLogicalShift w op rd rn rm shift amount s n
  | condCompareReg w isSub rn rm nzcv cond =>
    exact rlimitsInv_execCondCompare w isSub false rn 0#64 rm nzcv cond s n
  | condCompareImm w isSub rn imm5 nzcv cond =>
    exact rlimitsInv_execCondCompare w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s n
  | ldr w sz signed rt addr => exact rlimitsInv_execLdr w sz signed rt addr s n
  | str sz rt addr => exact rlimitsInv_execStr sz rt addr s n
  | ldp w signed rt1 rt2 addr => exact rlimitsInv_execLdp w signed rt1 rt2 addr s n
  | stp w rt1 rt2 addr => exact rlimitsInv_execStp w rt1 rt2 addr s n
  | ldnp sz rn rt rt2 offset =>
    exact rlimitsInv_execLdp (match sz with | .X64 => .W64 | _ => .W32) false rt rt2 (.Offset rn offset) s n
  | stnp sz rn rt rt2 offset =>
    exact rlimitsInv_execStp (match sz with | .X64 => .W64 | _ => .W32) rt rt2 (.Offset rn offset) s n
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    rw [setRlimits_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_setStatus, setRlimits_writeVReg128,
        setRlimits_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_setStatus, setRlimits_writeVReg128,
        setRlimits_writeReg64, setRlimits_advancePC]
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    rw [setRlimits_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_readVReg128,
        setRlimits_setStatus, setRlimits_setMem, setRlimits_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_readVReg128,
        setRlimits_setStatus, setRlimits_setMem, setRlimits_writeReg64,
        setRlimits_advancePC]
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    rw [setRlimits_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_setStatus, setRlimits_writeVReg128,
        setRlimits_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_setStatus, setRlimits_writeVReg128,
        setRlimits_writeReg64, setRlimits_advancePC]
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    rw [setRlimits_evalAddrMode]
    cases (evalAddrMode s addr).2 with
    | none =>
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_readVReg128,
        setRlimits_setStatus, setRlimits_setMem, setRlimits_advancePC]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [ite_eq_cond]
      simp only [cond_setRlimits, setRlimits_checkAddrSPAligned,
        setRlimits_mem, setRlimits_readVReg128,
        setRlimits_setStatus, setRlimits_setMem, setRlimits_writeReg64,
        setRlimits_advancePC]
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    exact rlimitsInv_simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt s n
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact rlimitsInv_simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt s n
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    exact rlimitsInv_simdLdStMulti isLoad q size selem rn postIdx rm vt s n
  | simdLd1r q size rn postIdx rm vt => exact rlimitsInv_simdLd1r q size rn postIdx rm vt s n
  | simdLd2r q size rn postIdx rm vt => exact rlimitsInv_simdLd2r q size rn postIdx rm vt s n
  | simdLd3r q size rn postIdx rm vt => exact rlimitsInv_simdLd3r q size rn postIdx rm vt s n
  | simdLd4r q size rn postIdx rm vt => exact rlimitsInv_simdLd4r q size rn postIdx rm vt s n
  | simdThreeSame q u size rm opcode rn rd =>
    exact rlimitsInv_simdThreeSame q u size rm opcode rn rd s n
  | sve op => exact rlimitsInv_execSveInst op s n
  | _ =>
    dsimp only [execInstPure]
    try dsimp only [execLdrLit, execMoveWide, execBitfield,
      execCondSelect, execDataProc1, execDataProc2, execDataProc3]
    try rw [setRlimits_readVReg128_fn]
    try rw [setRlimits_readVReg64_fn]
    try rw [setRlimits_readVReg32_fn]
    try rw [setRlimits_readVReg16_fn]
    try rw [setRlimits_readReg64_fn]
    try rw [setRlimits_readReg32_fn]
    try rw [setRlimits_readReg_fn]
    try rw [setRlimits_checkRegSPAligned_fn]
    try rw [setRlimits_mem]
    try simp only [ite_eq_cond]
    simp only [
      cond_setRlimits, ite_setRlimits,
      setRlimits_pc, setRlimits_sp,
      setRlimits_regs, setRlimits_vregs, setRlimits_pstate,
      setRlimits_fpsr, setRlimits_tpidrEl0, setRlimits_status,
      setRlimits_dit, setRlimits_exclFails, setRlimits_sve,
      setRlimits_writeReg64, setRlimits_writeReg32, setRlimits_writeReg,
      setRlimits_writeVReg128, setRlimits_writeVReg64, setRlimits_writeVReg32,
      setRlimits_writeVReg16,
      setRlimits_advancePC, setRlimits_setPC, setRlimits_setPState,
      setRlimits_setFpsr, setRlimits_orFpsr, setRlimits_setMem,
      setRlimits_setStatus, setRlimits_setDit,
      applySimdResult_setRlimits, applySimdSatResult_setRlimits,
      simdLoadRegs_setRlimits, setRlimits_mk]
    try with_reducible rfl



private theorem step_setRlimits_of_noSvc {img : ElfImage} {s s' : State} (rl : ResourceLimits)
    (halign : ∀ reg ∈ img.segments, reg.perm = Perm.rx →
      reg.start.toNat % 4 = 0 ∧ reg.bytes.length % 4 = 0)
    (hnoSvc : RxNoSvc img) (hnoMsr : RxNoMsrTpidr img)
    (hcode : ElfCodeLoaded img s.mem)
    (hexec : ∀ a, (s.mem.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a)
    (hstep : Step Program.pureMem s s') :
    Step Program.pureMem (stateSetRlimits s rl) (stateSetRlimits s' rl) := by
  cases hstep with
  | exec hrun hfetch hne =>
    rw [← rlimitsInv_execInst_noSyscalls _ s rl]
    exact Step.exec hrun hfetch hne
  | exec_svc _ hfetch _ =>
    obtain ⟨hns, _⟩ := fetchMem_noSvc_noMsr halign hnoSvc hnoMsr hcode hexec hfetch
    cases hns
  | halt_unmapped hrun hnone =>
    exact Step.halt_unmapped hrun hnone

public section

/-- Along any `Steps Program.pureMem s0 sf` on a no-`SVC` / no-`MSR TPIDR_EL0` image, replacing
    `os.rlimits` commutes with multi-step execution because no syscall handler is ever invoked. -/
theorem steps_setRlimits_of_rxNoSvc {img : ElfImage} {s0 sf : State} (rl : ResourceLimits)
    (hwf : img.WellFormed = true)
    (hnoSvc : RxNoSvc img) (hnoMsr : RxNoMsrTpidr img)
    (hcode : ElfCodeLoaded img s0.mem)
    (hexec : ∀ a, (s0.mem.perm a).x = true →
      ∃ reg ∈ img.segments, reg.perm = Perm.rx ∧ InRegion reg.start reg.bytes.length a)
    (hsteps : Steps Program.pureMem s0 sf) :
    Steps Program.pureMem (stateSetRlimits s0 rl) (stateSetRlimits sf rl) := by
  have halign := rxAligned_of_wellFormed hwf
  induction hsteps with
  | refl _ => exact Steps.refl _
  | step h1 _ ih =>
    have hinv1 := step_stateInv_of_noSvc halign hnoSvc hnoMsr hcode hexec h1
    have hstep' := step_setRlimits_of_noSvc rl halign hnoSvc hnoMsr hcode hexec h1
    have hrest' := ih (elfCodeLoaded_of_memInv hinv1.1 hcode) (execOnly_of_perm_eq hinv1.1.1 hexec)
    exact Steps.step hstep' hrest'

end

end Equivalence
