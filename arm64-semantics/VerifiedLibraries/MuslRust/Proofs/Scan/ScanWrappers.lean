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

/-!
# Musl `strto*` Wrapper Machine Proofs

Placement-generic AtomSep specifications and proofs for musl's `strto*` wrapper atoms:
- `strtol_strtox` (34 insns, 304B stack): stack `FILE` setup + `__shlim` + `__intscan` + optional `*endptr`
- `strtol` / `strtoll` (`strtol_internal` / `strtoll_internal`, 2 insns): `lim := 0x8000000000000000`, tail-calls `strtol_strtox`
- `strtoul` / `strtoull` (`strtoul_internal` / `strtoull_internal`, 2 insns): `lim := 0xffffffffffffffff`, tail-calls `strtol_strtox`
- `strtoimax` / `strtoumax` (`strtoimax_internal` / `strtoumax_internal`, 1 insn): tail-calls `strtoll` / `strtoull`
- `strtox` (30 insns, 288B stack): stack `FILE` setup + `__shlim` + `__floatscan` + optional `*endptr`
- `strtod` (7 insns, 16B stack): `prec := 1`, calls `strtox` + `__trunctfdf2`
- `strtof` (7 insns, 16B stack): `prec := 0`, calls `strtox` + `__trunctfsf2`
- `strtold` (2 insns, 0 stack): `prec := 2`, tail-calls `strtox`
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Specifications -/

public section

/-- Abstract specification for `strtoll(s, endptr, base)` (and `strtoimax(s, endptr, base)`):
    parametric over `__shlim` and `__intscan` contracts on the stack-allocated `FILE` struct. -/
@[expose] def strtollSpec (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 304 + stk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = base⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = retVal⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }

/-- Abstract specification for `strtold(s, endptr)`: returns a 128-bit float in `v0`. -/
@[expose] def strtoldSpec (s endptr newEnd oldEnd : BitVec 64) (retV0 : BitVec 128)
    (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 288 + stk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.simd.v0 = retV0⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }

/-- Abstract specification for `strtod(s, endptr)`: calls `strtox(s, endptr, 1)` + `__trunctfdf2`. -/
@[expose] def strtodSpec (s endptr newEnd oldEnd : BitVec 64) (retD0 : BitVec 64)
    (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 16 + stk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 64 rb'.simd.v0 = retD0⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }

/-- Abstract specification for `strtof(s, endptr)`: calls `strtox(s, endptr, 0)` + `__trunctfsf2`. -/
@[expose] def strtofSpec (s endptr newEnd oldEnd : BitVec 64) (retS0 : BitVec 32)
    (stk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 16 + stk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = endptr⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 32 rb'.simd.v0 = retS0⌝ ∗
      (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem leBytes64_len_sw (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem split_ptsToUninit_304_sw (base : BitVec 64) :
    ptsToUninit base 304 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 8 ∗
      ptsToUninit (base + 56#64) 16 ∗ ptsToUninit (base + 72#64) 8 ∗
      ptsToUninit (base + 80#64) 16 ∗ ptsToUninit (base + 96#64) 64 ∗
      ptsToUninit (base + 160#64) 8 ∗ ptsToUninit (base + 168#64) 136 := by
  have splitU : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 304 →
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_split a m n (by omega)
  have s1 := splitU base 16 288 (by decide)
  have s2 := splitU (base + 16#64) 16 272 (by decide)
  have s3 := splitU (base + 32#64) 16 256 (by decide)
  have s4 := splitU (base + 48#64) 8 248 (by decide)
  have s5 := splitU (base + 56#64) 16 232 (by decide)
  have s6 := splitU (base + 72#64) 8 224 (by decide)
  have s7 := splitU (base + 80#64) 16 208 (by decide)
  have s8 := splitU (base + 96#64) 64 144 (by decide)
  have s9 := splitU (base + 160#64) 8 136 (by decide)
  have a2 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have a3 : base + 32#64 + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
  have a4 : base + 48#64 + BitVec.ofNat 64 8 = base + 56#64 := by bv_omega
  have a5 : base + 56#64 + BitVec.ofNat 64 16 = base + 72#64 := by bv_omega
  have a6 : base + 72#64 + BitVec.ofNat 64 8 = base + 80#64 := by bv_omega
  have a7 : base + 80#64 + BitVec.ofNat 64 16 = base + 96#64 := by bv_omega
  have a8 : base + 96#64 + BitVec.ofNat 64 64 = base + 160#64 := by bv_omega
  have a9 : base + 160#64 + BitVec.ofNat 64 8 = base + 168#64 := by bv_omega
  rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5
  rw [a6] at s6; rw [a7] at s7; rw [a8] at s8; rw [a9] at s9
  rw [show (304 : Nat) = 16 + 288 by rfl, s1]
  rw [show (288 : Nat) = 16 + 272 by rfl, s2]
  rw [show (272 : Nat) = 16 + 256 by rfl, s3]
  rw [show (256 : Nat) = 8 + 248 by rfl, s4]
  rw [show (248 : Nat) = 16 + 232 by rfl, s5]
  rw [show (232 : Nat) = 8 + 224 by rfl, s6]
  rw [show (224 : Nat) = 16 + 208 by rfl, s7]
  rw [show (208 : Nat) = 64 + 144 by rfl, s8]
  rw [show (144 : Nat) = 8 + 136 by rfl, s9]
  sep_perm

private theorem split_ptsToUninit_288_sw (base : BitVec 64) :
    ptsToUninit base 288 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 8 ∗
      ptsToUninit (base + 56#64) 8 ∗ ptsToUninit (base + 64#64) 16 ∗
      ptsToUninit (base + 80#64) 64 ∗ ptsToUninit (base + 144#64) 8 ∗
      ptsToUninit (base + 152#64) 136 := by
  have splitU : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 288 →
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_split a m n (by omega)
  have s1 := splitU base 16 272 (by decide)
  have s2 := splitU (base + 16#64) 16 256 (by decide)
  have s3 := splitU (base + 32#64) 16 240 (by decide)
  have s4 := splitU (base + 48#64) 8 232 (by decide)
  have s5 := splitU (base + 56#64) 8 224 (by decide)
  have s6 := splitU (base + 64#64) 16 208 (by decide)
  have s7 := splitU (base + 80#64) 64 144 (by decide)
  have s8 := splitU (base + 144#64) 8 136 (by decide)
  have a2 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have a3 : base + 32#64 + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
  have a4 : base + 48#64 + BitVec.ofNat 64 8 = base + 56#64 := by bv_omega
  have a5 : base + 56#64 + BitVec.ofNat 64 8 = base + 64#64 := by bv_omega
  have a6 : base + 64#64 + BitVec.ofNat 64 16 = base + 80#64 := by bv_omega
  have a7 : base + 80#64 + BitVec.ofNat 64 64 = base + 144#64 := by bv_omega
  have a8 : base + 144#64 + BitVec.ofNat 64 8 = base + 152#64 := by bv_omega
  rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5
  rw [a6] at s6; rw [a7] at s7; rw [a8] at s8
  rw [show (288 : Nat) = 16 + 272 by rfl, s1]
  rw [show (272 : Nat) = 16 + 256 by rfl, s2]
  rw [show (256 : Nat) = 16 + 240 by rfl, s3]
  rw [show (240 : Nat) = 8 + 232 by rfl, s4]
  rw [show (232 : Nat) = 8 + 224 by rfl, s5]
  rw [show (224 : Nat) = 16 + 208 by rfl, s6]
  rw [show (208 : Nat) = 64 + 144 by rfl, s7]
  rw [show (144 : Nat) = 8 + 136 by rfl, s8]
  sep_perm

private theorem uninit_of_file_body_304 (base : BitVec 64) :
    ptsToUninit (base + 56#64) 16 ∗ ptsToUninit (base + 72#64) 8 ∗
    ptsToUninit (base + 80#64) 16 ∗ ptsToUninit (base + 96#64) 64 ∗
    ptsToUninit (base + 160#64) 8 ∗ ptsToUninit (base + 168#64) 136 ⊢
    ptsToUninit (base + 56#64) 248 := by
  have splitU : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 248 →
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_split a m n (by omega)
  have s1 := splitU (base + 56#64) 16 232 (by decide)
  have s2 := splitU (base + 72#64) 8 224 (by decide)
  have s3 := splitU (base + 80#64) 16 208 (by decide)
  have s4 := splitU (base + 96#64) 64 144 (by decide)
  have s5 := splitU (base + 160#64) 8 136 (by decide)
  have a1 : base + 56#64 + BitVec.ofNat 64 16 = base + 72#64 := by bv_omega
  have a2 : base + 72#64 + BitVec.ofNat 64 8 = base + 80#64 := by bv_omega
  have a3 : base + 80#64 + BitVec.ofNat 64 16 = base + 96#64 := by bv_omega
  have a4 : base + 96#64 + BitVec.ofNat 64 64 = base + 160#64 := by bv_omega
  have a5 : base + 160#64 + BitVec.ofNat 64 8 = base + 168#64 := by bv_omega
  rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5
  rw [show (248 : Nat) = 16 + 232 by rfl, s1]
  rw [show (232 : Nat) = 8 + 224 by rfl, s2]
  rw [show (224 : Nat) = 16 + 208 by rfl, s3]
  rw [show (208 : Nat) = 64 + 144 by rfl, s4]
  rw [show (144 : Nat) = 8 + 136 by rfl, s5]
  sep_perm

private theorem uninit_of_file_body_288 (base : BitVec 64) :
    ptsToUninit (base + 48#64) 8 ∗ ptsToUninit (base + 56#64) 8 ∗
    ptsToUninit (base + 64#64) 16 ∗ ptsToUninit (base + 80#64) 64 ∗
    ptsToUninit (base + 144#64) 8 ∗ ptsToUninit (base + 152#64) 136 ⊢
    ptsToUninit (base + 48#64) 240 := by
  have splitU : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 240 →
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_split a m n (by omega)
  have s1 := splitU (base + 48#64) 8 232 (by decide)
  have s2 := splitU (base + 56#64) 8 224 (by decide)
  have s3 := splitU (base + 64#64) 16 208 (by decide)
  have s4 := splitU (base + 80#64) 64 144 (by decide)
  have s5 := splitU (base + 144#64) 8 136 (by decide)
  have a1 : base + 48#64 + BitVec.ofNat 64 8 = base + 56#64 := by bv_omega
  have a2 : base + 56#64 + BitVec.ofNat 64 8 = base + 64#64 := by bv_omega
  have a3 : base + 64#64 + BitVec.ofNat 64 16 = base + 80#64 := by bv_omega
  have a4 : base + 80#64 + BitVec.ofNat 64 64 = base + 144#64 := by bv_omega
  have a5 : base + 144#64 + BitVec.ofNat 64 8 = base + 152#64 := by bv_omega
  rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5
  rw [show (240 : Nat) = 8 + 232 by rfl, s1]
  rw [show (232 : Nat) = 8 + 224 by rfl, s2]
  rw [show (224 : Nat) = 16 + 208 by rfl, s3]
  rw [show (208 : Nat) = 64 + 144 by rfl, s4]
  rw [show (144 : Nat) = 8 + 136 by rfl, s5]
  sep_perm

/-! ## 3. Machine-Code Proofs: `strtol_strtox`, `strtoll`, `strtoimax` -/

private theorem strtol_strtox_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxInt : SepProp} [SepPersistent ctxSh] [SepPersistent ctxInt]
    (s endptr lim retVal rposOut bufOut shcntOut oldEnd : BitVec 64) (base : BitVec 32)
    (shStk intStk : Nat) (P Q : SepProp)
    (hVenSh : pl.veneerAt strtol_strtoxAtom.id 60 = none)
    (hVenInt : pl.veneerAt strtol_strtoxAtom.id 80 = none)
    (hSh : ∀ (f : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
        { stackNeed := shStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
            ptsToUninit f 8 ∗
            ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
            ptsToUninit (f + 24#64) 64 ∗
            ptsTo (f + 88#64) .full (leBytes64 s) ∗
            ptsToUninit (f + 96#64) 136 ∗ P,
          post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
            ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
            ptsToUninit (f + 96#64) 136 ∗ P })
    (hInt : ∀ (f : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__intscan") ctxInt
        { stackNeed := intStk,
          pre := fun rb =>
            ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = 1#32 ∧ rb.x3 = lim⌝ ∗
            ptsToUninit f 8 ∗
            ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
            ptsToUninit (f + 24#64) 64 ∗
            ptsTo (f + 88#64) .full (leBytes64 s) ∗
            ptsToUninit (f + 96#64) 136 ∗ P,
          post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗
            ptsToUninit f 8 ∗
            ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
            ptsToUninit (f + 16#64) 72 ∗
            ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
            ptsToUninit (f + 96#64) 104 ∗
            ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
            ptsToUninit (f + 208#64) 24 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr strtol_strtoxAtom.id)
      (CodeAtomLoaded strtol_strtoxAtom pl ∗ ctxSh ∗ ctxInt)
      { stackNeed := 304 + max shStk intStk,
        pre := fun rb =>
          ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = base ∧ rb.x3 = lim⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = retVal⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 (s + (rposOut - bufOut + shcntOut))) else emp) ∗ Q } := by
  intro rb0 cap hsp hcap
  dsimp only [AbiSpec.stackNeed, AbiSpec.pre, AbiSpec.post] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧ BitVec.truncate 32 rb0.x2 = base ∧ rb0.x3 = lim⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3⟩ => ?_)
  have hcap304 : 304 ≤ cap := by omega
  sym_stack_alloc 304
  rw [← hx0] at hSh hInt ⊢
  rw [← hx1]
  rw [← hx3] at hInt
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 304#64) 16 ∗ ptsToUninit (rb0.sp - 304#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 304#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 304#64 + 48#64) 8 ∗
            ptsToUninit (rb0.sp - 304#64 + 56#64) 16 ∗ ptsToUninit (rb0.sp - 304#64 + 72#64) 8 ∗
            ptsToUninit (rb0.sp - 304#64 + 80#64) 16 ∗ ptsToUninit (rb0.sp - 304#64 + 96#64) 64 ∗
            ptsToUninit (rb0.sp - 304#64 + 160#64) 8 ∗ ptsToUninit (rb0.sp - 304#64 + 168#64) 136) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_304_sw (rb0.sp - 304#64)) Entails.rfl)) ?_
  sym_steps
  have ha8 : rb0.sp - 304#64 + 72#64 + 8#64 = rb0.sp - 304#64 + 80#64 := by bv_omega
  have ha16 : rb0.sp - 304#64 + 72#64 + 16#64 = rb0.sp - 304#64 + 88#64 := by bv_omega
  have ha24 : rb0.sp - 304#64 + 72#64 + 24#64 = rb0.sp - 304#64 + 96#64 := by bv_omega
  have ha88 : rb0.sp - 304#64 + 72#64 + 88#64 = rb0.sp - 304#64 + 160#64 := by bv_omega
  have ha96 : rb0.sp - 304#64 + 72#64 + 96#64 = rb0.sp - 304#64 + 168#64 := by bv_omega
  have ha200 : rb0.sp - 304#64 + 72#64 + 200#64 = rb0.sp - 304#64 + 272#64 := by bv_omega
  have ha208 : rb0.sp - 304#64 + 72#64 + 208#64 = rb0.sp - 304#64 + 280#64 := by bv_omega
  have hneg1 : (18446744073709551615#64 : BitVec 64) = BitVec.ofInt 64 (-1) := by decide
  have hShF := hSh (rb0.sp - 304#64 + 72#64)
  have hIntF := hInt (rb0.sp - 304#64 + 72#64)
  simp only [ha8, ha16, ha24, ha88, ha96, ha200, ha208] at hShF hIntF
  rw [hneg1]
  sym_call hShF
  sym_steps
  have hbaseEq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2)))) = base := by
    rw [← hx2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  sym_call hIntF
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = retVal⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  rw [hret]
  have hlr : (leBytes64 rposOut).length = 8 := leBytes64_len_sw _
  have hlb : (leBytes64 bufOut).length = 8 := leBytes64_len_sw _
  have hls : (leBytes64 shcntOut).length = 8 := leBytes64_len_sw _
  by_cases he0 : rb0.x1 = 0#64
  · simp only [he0, ne_eq, not_true_eq_false, ↓reduceIte]
    have h1z : (rb0.x1 == 0#64) = true := by rw [he0]; rfl
    sym_steps
    sym_stack_free
    sym_ret
  · simp only [ite_eq_left_of_eq_true (h := eq_true he0)]
    have h1ne : (rb0.x1 == 0#64) = false := beq_false_of_ne he0
    have hle : (leBytes64 oldEnd).length = 8 := leBytes64_len_sw _
    sym_steps
    sym_stack_free
    sym_ret

private theorem strtoll_internal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBody : SepProp} [SepPersistent ctxBody]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt strtoll_internalAtom.id 4 = none)
    (hBody : AbiCallOk onExit (pl.atomAddr strtol_strtoxAtomId) ctxBody
      { stackNeed := 304 + stk,
        pre := fun rb =>
          ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = base ∧ rb.x3 = 0x8000000000000000#64⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = retVal⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr strtoll_internalAtom.id)
      (CodeAtomLoaded strtoll_internalAtom pl ∗ ctxBody)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtollSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧ BitVec.truncate 32 rb0.x2 = base⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  sym_steps
  sym_call hBody

private theorem strtoimax_internal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxToll : SepProp} [SepPersistent ctxToll]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt strtoimax_internalAtom.id 0 = none)
    (hToll : AbiCallOk onExit (pl.symAddr "strtoll") ctxToll
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q)) :
    AbiCallOk onExit (pl.atomAddr strtoimax_internalAtom.id)
      (CodeAtomLoaded strtoimax_internalAtom pl ∗ ctxToll)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtollSpec] at hcap hToll ⊢
  sym_call hToll


private theorem strtol_internal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBody : SepProp} [SepPersistent ctxBody]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt strtol_internalAtom.id 4 = none)
    (hBody : AbiCallOk onExit (pl.atomAddr strtol_strtoxAtomId) ctxBody
      { stackNeed := 304 + stk,
        pre := fun rb =>
          ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = base ∧ rb.x3 = 0x8000000000000000#64⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = retVal⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr strtol_internalAtom.id)
      (CodeAtomLoaded strtol_internalAtom pl ∗ ctxBody)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtollSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧ BitVec.truncate 32 rb0.x2 = base⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  sym_steps
  sym_call hBody

private theorem strtoul_internal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBody : SepProp} [SepPersistent ctxBody]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt strtoul_internalAtom.id 4 = none)
    (hBody : AbiCallOk onExit (pl.atomAddr strtol_strtoxAtomId) ctxBody
      { stackNeed := 304 + stk,
        pre := fun rb =>
          ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = base ∧ rb.x3 = 0xffffffffffffffff#64⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = retVal⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr strtoul_internalAtom.id)
      (CodeAtomLoaded strtoul_internalAtom pl ∗ ctxBody)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtollSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧ BitVec.truncate 32 rb0.x2 = base⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  sym_steps
  sym_call hBody

private theorem strtoull_internal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxBody : SepProp} [SepPersistent ctxBody]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt strtoull_internalAtom.id 4 = none)
    (hBody : AbiCallOk onExit (pl.atomAddr strtol_strtoxAtomId) ctxBody
      { stackNeed := 304 + stk,
        pre := fun rb =>
          ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = base ∧ rb.x3 = 0xffffffffffffffff#64⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.x0 = retVal⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr strtoull_internalAtom.id)
      (CodeAtomLoaded strtoull_internalAtom pl ∗ ctxBody)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtollSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧ BitVec.truncate 32 rb0.x2 = base⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  sym_steps
  sym_call hBody

private theorem strtoumax_internal_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxToull : SepProp} [SepPersistent ctxToull]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt strtoumax_internalAtom.id 0 = none)
    (hToull : AbiCallOk onExit (pl.symAddr "strtoull") ctxToull
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q)) :
    AbiCallOk onExit (pl.atomAddr strtoumax_internalAtom.id)
      (CodeAtomLoaded strtoumax_internalAtom pl ∗ ctxToull)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtollSpec] at hcap hToull ⊢
  sym_call hToull

/-! ## 4. Machine-Code Proofs: `strtox`, `strtod`, `strtof`, `strtold` -/

private theorem strtox_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxFl : SepProp} [SepPersistent ctxSh] [SepPersistent ctxFl]
    (s endptr rposOut bufOut shcntOut oldEnd : BitVec 64) (prec : BitVec 32)
    (retV0 : BitVec 128) (shStk flStk : Nat) (P Q : SepProp)
    (hVenSh : pl.veneerAt strtoxAtom.id 52 = none)
    (hVenFl : pl.veneerAt strtoxAtom.id 68 = none)
    (hSh : ∀ (f : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
        { stackNeed := shStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
            ptsToUninit f 8 ∗
            ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
            ptsToUninit (f + 24#64) 64 ∗
            ptsTo (f + 88#64) .full (leBytes64 s) ∗
            ptsToUninit (f + 96#64) 136 ∗ P,
          post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
            ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
            ptsToUninit (f + 96#64) 136 ∗ P })
    (hFl : ∀ (f : BitVec 64),
      AbiCallOk onExit (pl.symAddr "__floatscan") ctxFl
        { stackNeed := flStk,
          pre := fun rb =>
            ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = prec ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
            ptsToUninit f 8 ∗
            ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
            ptsToUninit (f + 24#64) 64 ∗
            ptsTo (f + 88#64) .full (leBytes64 s) ∗
            ptsToUninit (f + 96#64) 136 ∗ P,
          post := fun _ rb' => ⌜rb'.simd.v0 = retV0⌝ ∗
            ptsToUninit f 8 ∗
            ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
            ptsToUninit (f + 16#64) 72 ∗
            ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
            ptsToUninit (f + 96#64) 104 ∗
            ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
            ptsToUninit (f + 208#64) 24 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr strtoxAtom.id)
      (CodeAtomLoaded strtoxAtom pl ∗ ctxSh ∗ ctxFl)
      { stackNeed := 288 + max shStk flStk,
        pre := fun rb =>
          ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = prec⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' =>
          ⌜rb'.simd.v0 = retV0⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 (s + (rposOut - bufOut + shcntOut))) else emp) ∗ Q } := by
  intro rb0 cap hsp hcap
  dsimp only [AbiSpec.stackNeed, AbiSpec.pre, AbiSpec.post] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr ∧ BitVec.truncate 32 rb0.x2 = prec⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  have hcap288 : 288 ≤ cap := by omega
  sym_stack_alloc 288
  rw [← hx0] at hSh hFl ⊢
  rw [← hx1]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 288#64) 16 ∗ ptsToUninit (rb0.sp - 288#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 288#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 288#64 + 48#64) 8 ∗
            ptsToUninit (rb0.sp - 288#64 + 56#64) 8 ∗ ptsToUninit (rb0.sp - 288#64 + 64#64) 16 ∗
            ptsToUninit (rb0.sp - 288#64 + 80#64) 64 ∗ ptsToUninit (rb0.sp - 288#64 + 144#64) 8 ∗
            ptsToUninit (rb0.sp - 288#64 + 152#64) 136) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_288_sw (rb0.sp - 288#64)) Entails.rfl)) ?_
  sym_steps
  have ha8 : rb0.sp - 288#64 + 56#64 + 8#64 = rb0.sp - 288#64 + 64#64 := by bv_omega
  have ha16 : rb0.sp - 288#64 + 56#64 + 16#64 = rb0.sp - 288#64 + 72#64 := by bv_omega
  have ha24 : rb0.sp - 288#64 + 56#64 + 24#64 = rb0.sp - 288#64 + 80#64 := by bv_omega
  have ha88 : rb0.sp - 288#64 + 56#64 + 88#64 = rb0.sp - 288#64 + 144#64 := by bv_omega
  have ha96 : rb0.sp - 288#64 + 56#64 + 96#64 = rb0.sp - 288#64 + 152#64 := by bv_omega
  have ha200 : rb0.sp - 288#64 + 56#64 + 200#64 = rb0.sp - 288#64 + 256#64 := by bv_omega
  have ha208 : rb0.sp - 288#64 + 56#64 + 208#64 = rb0.sp - 288#64 + 264#64 := by bv_omega
  have hneg1 : (18446744073709551615#64 : BitVec 64) = BitVec.ofInt 64 (-1) := by decide
  have hShF := hSh (rb0.sp - 288#64 + 56#64)
  have hFlF := hFl (rb0.sp - 288#64 + 56#64)
  simp only [ha8, ha16, ha24, ha88, ha96, ha200, ha208] at hShF hFlF
  rw [hneg1]
  sym_call hShF
  sym_steps
  have hprecEq : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2)))) = prec := by
    rw [← hx2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate, BitVec.zeroExtend, hi]
  sym_call hFlF
  refine Reaches.mono_pre (P' := ⌜rb_ret.simd.v0 = retV0⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hret => ?_)
  have hlr : (leBytes64 rposOut).length = 8 := leBytes64_len_sw _
  have hlb : (leBytes64 bufOut).length = 8 := leBytes64_len_sw _
  have hls : (leBytes64 shcntOut).length = 8 := leBytes64_len_sw _
  by_cases he0 : rb0.x1 = 0#64
  · simp only [he0, ne_eq, not_true_eq_false, ↓reduceIte]
    have h1z : (rb0.x1 == 0#64) = true := by rw [he0]; rfl
    sym_steps
    sym_stack_free
    sym_ret
  · simp only [ite_eq_left_of_eq_true (h := eq_true he0)]
    have h1ne : (rb0.x1 == 0#64) = false := beq_false_of_ne he0
    have hle : (leBytes64 oldEnd).length = 8 := leBytes64_len_sw _
    sym_steps
    sym_stack_free
    sym_ret

private theorem strtod_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTox ctxTr : SepProp} [SepPersistent ctxTox] [SepPersistent ctxTr]
    (s endptr newEnd oldEnd : BitVec 64) (midV0 : BitVec 128) (retD0 : BitVec 64)
    (toxStk trStk : Nat) (P Q : SepProp)
    (hVenTox : pl.veneerAt strtodAtom.id 12 = none)
    (hVenTr : pl.veneerAt strtodAtom.id 16 = none)
    (hTox : AbiCallOk onExit (pl.atomAddr strtoxAtomId) ctxTox
      { stackNeed := toxStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = midV0⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q })
    (hTr : AbiCallOk onExit (pl.symAddr "__trunctfdf2") ctxTr
      { stackNeed := trStk,
        pre := fun rb => ⌜rb.simd.v0 = midV0⌝,
        post := fun _ rb' => ⌜BitVec.truncate 64 rb'.simd.v0 = retD0⌝ }) :
    AbiCallOk onExit (pl.atomAddr strtodAtom.id)
      (CodeAtomLoaded strtodAtom pl ∗ ctxTox ∗ ctxTr)
      (strtodSpec s endptr newEnd oldEnd retD0 (max toxStk trStk) P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtodSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap16 : 16 ≤ cap := by omega
  sym_stack_alloc 16
  sym_steps
  sym_call hTox
  sym_call hTr
  sym_steps
  sym_stack_free
  sym_ret

private theorem strtof_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTox ctxTr : SepProp} [SepPersistent ctxTox] [SepPersistent ctxTr]
    (s endptr newEnd oldEnd : BitVec 64) (midV0 : BitVec 128) (retS0 : BitVec 32)
    (toxStk trStk : Nat) (P Q : SepProp)
    (hVenTox : pl.veneerAt strtofAtom.id 12 = none)
    (hVenTr : pl.veneerAt strtofAtom.id 16 = none)
    (hTox : AbiCallOk onExit (pl.atomAddr strtoxAtomId) ctxTox
      { stackNeed := toxStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = 0#32⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = midV0⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q })
    (hTr : AbiCallOk onExit (pl.symAddr "__trunctfsf2") ctxTr
      { stackNeed := trStk,
        pre := fun rb => ⌜rb.simd.v0 = midV0⌝,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.simd.v0 = retS0⌝ }) :
    AbiCallOk onExit (pl.atomAddr strtofAtom.id)
      (CodeAtomLoaded strtofAtom pl ∗ ctxTox ∗ ctxTr)
      (strtofSpec s endptr newEnd oldEnd retS0 (max toxStk trStk) P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtofSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap16 : 16 ≤ cap := by omega
  sym_stack_alloc 16
  sym_steps
  sym_call hTox
  sym_call hTr
  sym_steps
  sym_stack_free
  sym_ret

private theorem strtold_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTox : SepProp} [SepPersistent ctxTox]
    (s endptr newEnd oldEnd : BitVec 64) (retV0 : BitVec 128)
    (stk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt strtoldAtom.id 4 = none)
    (hTox : AbiCallOk onExit (pl.atomAddr strtoxAtomId) ctxTox
      { stackNeed := 288 + stk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = endptr ∧ BitVec.truncate 32 rb.x2 = 2#32⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 oldEnd) else emp) ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = retV0⌝ ∗
          (if endptr ≠ 0#64 then ptsTo endptr .full (leBytes64 newEnd) else emp) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr strtoldAtom.id)
      (CodeAtomLoaded strtoldAtom pl ∗ ctxTox)
      (strtoldSpec s endptr newEnd oldEnd retV0 stk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [strtoldSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = endptr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  sym_steps
  sym_call hTox

/-! ## 5. Public Interface -/

public section

/-- Persistent code context for the 7 musl `strto*` wrapper atoms. -/
@[expose] def scanWrappersCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded strtol_strtoxAtom pl ∗
  CodeAtomLoaded strtoll_internalAtom pl ∗
  CodeAtomLoaded strtoimax_internalAtom pl ∗
  CodeAtomLoaded strtoxAtom pl ∗
  CodeAtomLoaded strtodAtom pl ∗
  CodeAtomLoaded strtofAtom pl ∗
  CodeAtomLoaded strtoldAtom pl

instance instSepPersistentScanWrappersCodeCtx (pl : LinkPlacement) :
    SepPersistent (scanWrappersCodeCtx pl) := by
  unfold scanWrappersCodeCtx; infer_instance

/-- Placement conditions for the 7 musl `strto*` wrapper atoms. -/
@[expose] def ScanWrappersPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "strtoll" = pl.atomAddr strtoll_internalAtom.id ∧
  pl.symAddr "strtoimax" = pl.atomAddr strtoimax_internalAtom.id ∧
  pl.symAddr "strtod" = pl.atomAddr strtodAtom.id ∧
  pl.symAddr "strtof" = pl.atomAddr strtofAtom.id ∧
  pl.symAddr "strtold" = pl.atomAddr strtoldAtom.id ∧
  pl.veneerAt strtol_strtoxAtom.id 60 = none ∧
  pl.veneerAt strtol_strtoxAtom.id 80 = none ∧
  pl.veneerAt strtoll_internalAtom.id 4 = none ∧
  pl.veneerAt strtoimax_internalAtom.id 0 = none ∧
  pl.veneerAt strtoxAtom.id 52 = none ∧
  pl.veneerAt strtoxAtom.id 68 = none ∧
  pl.veneerAt strtodAtom.id 12 = none ∧
  pl.veneerAt strtodAtom.id 16 = none ∧
  pl.veneerAt strtofAtom.id 12 = none ∧
  pl.veneerAt strtofAtom.id 16 = none ∧
  pl.veneerAt strtoldAtom.id 4 = none

/-- Existential interface bundle for `strtoll`, `strtoimax`, `strtod`, `strtof`, and `strtold`. -/
structure ScanWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  strtoll_ok : ∀ {ctxSh ctxInt : SepProp} [SepPersistent ctxSh] [SepPersistent ctxInt]
      (s endptr retVal rposOut bufOut shcntOut oldEnd : BitVec 64) (base : BitVec 32)
      (shStk intStk : Nat) (P Q : SepProp),
    (∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P }) →
    (∀ f, AbiCallOk onExit (pl.symAddr "__intscan") ctxInt
      { stackNeed := intStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = 1#32 ∧ rb.x3 = 0x8000000000000000#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "strtoll") (Ctx ∗ ctxSh ∗ ctxInt)
      (strtollSpec s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q)
  strtoimax_ok : ∀ {ctxToll : SepProp} [SepPersistent ctxToll]
      (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
      (stk : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "strtoll") ctxToll
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) →
    AbiCallOk onExit (pl.symAddr "strtoimax") (Ctx ∗ ctxToll)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q)
  strtold_ok : ∀ {ctxSh ctxFl : SepProp} [SepPersistent ctxSh] [SepPersistent ctxFl]
      (s endptr rposOut bufOut shcntOut oldEnd : BitVec 64) (retV0 : BitVec 128)
      (shStk flStk : Nat) (P Q : SepProp),
    (∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P }) →
    (∀ f, AbiCallOk onExit (pl.symAddr "__floatscan") ctxFl
      { stackNeed := flStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 2#32 ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = retV0⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "strtold") (Ctx ∗ ctxSh ∗ ctxFl)
      (strtoldSpec s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retV0 (max shStk flStk) P Q)
  strtod_ok : ∀ {ctxSh ctxFl ctxTr : SepProp}
      [SepPersistent ctxSh] [SepPersistent ctxFl] [SepPersistent ctxTr]
      (s endptr rposOut bufOut shcntOut oldEnd : BitVec 64) (midV0 : BitVec 128) (retD0 : BitVec 64)
      (shStk flStk trStk : Nat) (P Q : SepProp),
    (∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P }) →
    (∀ f, AbiCallOk onExit (pl.symAddr "__floatscan") ctxFl
      { stackNeed := flStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 1#32 ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = midV0⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "__trunctfdf2") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.simd.v0 = midV0⌝,
        post := fun _ rb' => ⌜BitVec.truncate 64 rb'.simd.v0 = retD0⌝ } →
    AbiCallOk onExit (pl.symAddr "strtod") (Ctx ∗ ctxSh ∗ ctxFl ∗ ctxTr)
      (strtodSpec s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retD0
        (max (288 + max shStk flStk) trStk) P Q)
  strtof_ok : ∀ {ctxSh ctxFl ctxTr : SepProp}
      [SepPersistent ctxSh] [SepPersistent ctxFl] [SepPersistent ctxTr]
      (s endptr rposOut bufOut shcntOut oldEnd : BitVec 64) (midV0 : BitVec 128) (retS0 : BitVec 32)
      (shStk flStk trStk : Nat) (P Q : SepProp),
    (∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P }) →
    (∀ f, AbiCallOk onExit (pl.symAddr "__floatscan") ctxFl
      { stackNeed := flStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = midV0⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "__trunctfsf2") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.simd.v0 = midV0⌝,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.simd.v0 = retS0⌝ } →
    AbiCallOk onExit (pl.symAddr "strtof") (Ctx ∗ ctxSh ∗ ctxFl ∗ ctxTr)
      (strtofSpec s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retS0
        (max (288 + max shStk flStk) trStk) P Q)

attribute [instance] ScanWrappersIface.isPers

/-- Build `ScanWrappersIface` from `ScanWrappersPlacement`. -/
def mkScanWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : ScanWrappersPlacement pl) : ScanWrappersIface onExit pl where
  Ctx := scanWrappersCodeCtx pl
  strtoll_ok s endptr retVal rposOut bufOut shcntOut oldEnd base shStk intStk P Q hSh hInt := by
    obtain ⟨hToll, _, _, _, _, hv1, hv2, hv3, _⟩ := hPl; rw [hToll]
    have hBody := strtol_strtox_atom_ok onExit pl s endptr 0x8000000000000000#64 retVal rposOut bufOut shcntOut oldEnd base shStk intStk P Q hv1 hv2 hSh hInt
    exact AbiCallOk.mono_ctx (by unfold scanWrappersCodeCtx; sep_cancel)
      (strtoll_internal_atom_ok onExit pl s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q hv3 hBody)
  strtoimax_ok s endptr retVal newEnd oldEnd base stk P Q hToll := by
    obtain ⟨_, hImax, _, _, _, _, _, _, hv4, _⟩ := hPl; rw [hImax]
    exact AbiCallOk.mono_ctx (by unfold scanWrappersCodeCtx; sep_cancel)
      (strtoimax_internal_atom_ok onExit pl s endptr retVal newEnd oldEnd base stk P Q hv4 hToll)
  strtold_ok s endptr rposOut bufOut shcntOut oldEnd retV0 shStk flStk P Q hSh hFl := by
    obtain ⟨_, _, _, _, hLd, _, _, _, _, hv5, hv6, _, _, _, _, hvLd⟩ := hPl; rw [hLd]
    have hTox := strtox_atom_ok onExit pl s endptr rposOut bufOut shcntOut oldEnd 2#32 retV0 shStk flStk P Q hv5 hv6 hSh hFl
    exact AbiCallOk.mono_ctx (by unfold scanWrappersCodeCtx; sep_cancel)
      (strtold_atom_ok onExit pl s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retV0 (max shStk flStk) P Q hvLd hTox)
  strtod_ok s endptr rposOut bufOut shcntOut oldEnd midV0 retD0 shStk flStk trStk P Q hSh hFl hTr := by
    obtain ⟨_, _, hD, _, _, _, _, _, _, hv5, hv6, hvD1, hvD2, _⟩ := hPl; rw [hD]
    have hTox := strtox_atom_ok onExit pl s endptr rposOut bufOut shcntOut oldEnd 1#32 midV0 shStk flStk P Q hv5 hv6 hSh hFl
    exact AbiCallOk.mono_ctx (by unfold scanWrappersCodeCtx; sep_cancel)
      (strtod_atom_ok onExit pl s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd midV0 retD0 (288 + max shStk flStk) trStk P Q hvD1 hvD2 hTox hTr)
  strtof_ok s endptr rposOut bufOut shcntOut oldEnd midV0 retS0 shStk flStk trStk P Q hSh hFl hTr := by
    obtain ⟨_, _, _, hF, _, _, _, _, _, hv5, hv6, _, _, hvF1, hvF2, _⟩ := hPl; rw [hF]
    have hTox := strtox_atom_ok onExit pl s endptr rposOut bufOut shcntOut oldEnd 0#32 midV0 shStk flStk P Q hv5 hv6 hSh hFl
    exact AbiCallOk.mono_ctx (by unfold scanWrappersCodeCtx; sep_cancel)
      (strtof_atom_ok onExit pl s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd midV0 retS0 (288 + max shStk flStk) trStk P Q hvF1 hvF2 hTox hTr)

theorem mkScanWrappersIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : ScanWrappersPlacement pl) :
    (mkScanWrappersIface onExit pl hPl).Ctx = scanWrappersCodeCtx pl := by rfl


/-- Registered `@[fn_spec "strtoll"]` theorem for musl's `strtoll`. -/
@[fn_spec "strtoll"]
theorem strtoll_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxInt : SepProp} [SepPersistent ctxSh] [SepPersistent ctxInt]
    (s endptr retVal rposOut bufOut shcntOut oldEnd : BitVec 64) (base : BitVec 32)
    (shStk intStk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtoll" = pl.atomAddr strtoll_internalAtom.id)
    (hVen1 : pl.veneerAt strtol_strtoxAtom.id 60 = none)
    (hVen2 : pl.veneerAt strtol_strtoxAtom.id 80 = none)
    (hVen3 : pl.veneerAt strtoll_internalAtom.id 4 = none)
    (hSh : ∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P })
    (hInt : ∀ f, AbiCallOk onExit (pl.symAddr "__intscan") ctxInt
      { stackNeed := intStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = 1#32 ∧ rb.x3 = 0x8000000000000000#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "strtoll")
      (CodeAtomLoaded strtoll_internalAtom pl ∗ CodeAtomLoaded strtol_strtoxAtom pl ∗ ctxSh ∗ ctxInt)
      (strtollSpec s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q) := by
  rw [hSym]
  have hBody := strtol_strtox_atom_ok onExit pl s endptr 0x8000000000000000#64 retVal rposOut bufOut shcntOut oldEnd base shStk intStk P Q hVen1 hVen2 hSh hInt
  exact AbiCallOk.mono_ctx (by sep_perm)
    (strtoll_internal_atom_ok onExit pl s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q hVen3 hBody)

/-- Registered `@[fn_spec "strtol"]` theorem for musl's `strtol`. -/
@[fn_spec "strtol"]
theorem strtol_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxInt : SepProp} [SepPersistent ctxSh] [SepPersistent ctxInt]
    (s endptr retVal rposOut bufOut shcntOut oldEnd : BitVec 64) (base : BitVec 32)
    (shStk intStk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtol" = pl.atomAddr strtol_internalAtom.id)
    (hVen1 : pl.veneerAt strtol_strtoxAtom.id 60 = none)
    (hVen2 : pl.veneerAt strtol_strtoxAtom.id 80 = none)
    (hVen3 : pl.veneerAt strtol_internalAtom.id 4 = none)
    (hSh : ∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P })
    (hInt : ∀ f, AbiCallOk onExit (pl.symAddr "__intscan") ctxInt
      { stackNeed := intStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = 1#32 ∧ rb.x3 = 0x8000000000000000#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "strtol")
      (CodeAtomLoaded strtol_internalAtom pl ∗ CodeAtomLoaded strtol_strtoxAtom pl ∗ ctxSh ∗ ctxInt)
      (strtollSpec s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q) := by
  rw [hSym]
  have hBody := strtol_strtox_atom_ok onExit pl s endptr 0x8000000000000000#64 retVal rposOut bufOut shcntOut oldEnd base shStk intStk P Q hVen1 hVen2 hSh hInt
  exact AbiCallOk.mono_ctx (by sep_perm)
    (strtol_internal_atom_ok onExit pl s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q hVen3 hBody)

/-- Registered `@[fn_spec "strtoul"]` theorem for musl's `strtoul`. -/
@[fn_spec "strtoul"]
theorem strtoul_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxInt : SepProp} [SepPersistent ctxSh] [SepPersistent ctxInt]
    (s endptr retVal rposOut bufOut shcntOut oldEnd : BitVec 64) (base : BitVec 32)
    (shStk intStk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtoul" = pl.atomAddr strtoul_internalAtom.id)
    (hVen1 : pl.veneerAt strtol_strtoxAtom.id 60 = none)
    (hVen2 : pl.veneerAt strtol_strtoxAtom.id 80 = none)
    (hVen3 : pl.veneerAt strtoul_internalAtom.id 4 = none)
    (hSh : ∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P })
    (hInt : ∀ f, AbiCallOk onExit (pl.symAddr "__intscan") ctxInt
      { stackNeed := intStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = 1#32 ∧ rb.x3 = 0xffffffffffffffff#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "strtoul")
      (CodeAtomLoaded strtoul_internalAtom pl ∗ CodeAtomLoaded strtol_strtoxAtom pl ∗ ctxSh ∗ ctxInt)
      (strtollSpec s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q) := by
  rw [hSym]
  have hBody := strtol_strtox_atom_ok onExit pl s endptr 0xffffffffffffffff#64 retVal rposOut bufOut shcntOut oldEnd base shStk intStk P Q hVen1 hVen2 hSh hInt
  exact AbiCallOk.mono_ctx (by sep_perm)
    (strtoul_internal_atom_ok onExit pl s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q hVen3 hBody)

/-- Registered `@[fn_spec "strtoull"]` theorem for musl's `strtoull`. -/
@[fn_spec "strtoull"]
theorem strtoull_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxInt : SepProp} [SepPersistent ctxSh] [SepPersistent ctxInt]
    (s endptr retVal rposOut bufOut shcntOut oldEnd : BitVec 64) (base : BitVec 32)
    (shStk intStk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtoull" = pl.atomAddr strtoull_internalAtom.id)
    (hVen1 : pl.veneerAt strtol_strtoxAtom.id 60 = none)
    (hVen2 : pl.veneerAt strtol_strtoxAtom.id 80 = none)
    (hVen3 : pl.veneerAt strtoull_internalAtom.id 4 = none)
    (hSh : ∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P })
    (hInt : ∀ f, AbiCallOk onExit (pl.symAddr "__intscan") ctxInt
      { stackNeed := intStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = base ∧ BitVec.truncate 32 rb.x2 = 1#32 ∧ rb.x3 = 0xffffffffffffffff#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = retVal⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "strtoull")
      (CodeAtomLoaded strtoull_internalAtom pl ∗ CodeAtomLoaded strtol_strtoxAtom pl ∗ ctxSh ∗ ctxInt)
      (strtollSpec s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q) := by
  rw [hSym]
  have hBody := strtol_strtox_atom_ok onExit pl s endptr 0xffffffffffffffff#64 retVal rposOut bufOut shcntOut oldEnd base shStk intStk P Q hVen1 hVen2 hSh hInt
  exact AbiCallOk.mono_ctx (by sep_perm)
    (strtoull_internal_atom_ok onExit pl s endptr retVal (s + (rposOut - bufOut + shcntOut)) oldEnd base (max shStk intStk) P Q hVen3 hBody)

/-- Registered `@[fn_spec "strtoimax"]` theorem for musl's `strtoimax`. -/
@[fn_spec "strtoimax"]
theorem strtoimax_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxToll : SepProp} [SepPersistent ctxToll]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtoimax" = pl.atomAddr strtoimax_internalAtom.id)
    (hVen : pl.veneerAt strtoimax_internalAtom.id 0 = none)
    (hToll : AbiCallOk onExit (pl.symAddr "strtoll") ctxToll
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q)) :
    AbiCallOk onExit (pl.symAddr "strtoimax")
      (CodeAtomLoaded strtoimax_internalAtom pl ∗ ctxToll)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  rw [hSym]
  exact strtoimax_internal_atom_ok onExit pl s endptr retVal newEnd oldEnd base stk P Q hVen hToll

/-- Registered `@[fn_spec "strtoumax"]` theorem for musl's `strtoumax`. -/
@[fn_spec "strtoumax"]
theorem strtoumax_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxToull : SepProp} [SepPersistent ctxToull]
    (s endptr retVal newEnd oldEnd : BitVec 64) (base : BitVec 32)
    (stk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtoumax" = pl.atomAddr strtoumax_internalAtom.id)
    (hVen : pl.veneerAt strtoumax_internalAtom.id 0 = none)
    (hToull : AbiCallOk onExit (pl.symAddr "strtoull") ctxToull
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q)) :
    AbiCallOk onExit (pl.symAddr "strtoumax")
      (CodeAtomLoaded strtoumax_internalAtom pl ∗ ctxToull)
      (strtollSpec s endptr retVal newEnd oldEnd base stk P Q) := by
  rw [hSym]
  exact strtoumax_internal_atom_ok onExit pl s endptr retVal newEnd oldEnd base stk P Q hVen hToull

/-- Registered `@[fn_spec "strtold"]` theorem for musl's `strtold`. -/
@[fn_spec "strtold"]
theorem strtold_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxFl : SepProp} [SepPersistent ctxSh] [SepPersistent ctxFl]
    (s endptr rposOut bufOut shcntOut oldEnd : BitVec 64) (retV0 : BitVec 128)
    (shStk flStk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtold" = pl.atomAddr strtoldAtom.id)
    (hVen1 : pl.veneerAt strtoxAtom.id 52 = none)
    (hVen2 : pl.veneerAt strtoxAtom.id 68 = none)
    (hVenLd : pl.veneerAt strtoldAtom.id 4 = none)
    (hSh : ∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P })
    (hFl : ∀ f, AbiCallOk onExit (pl.symAddr "__floatscan") ctxFl
      { stackNeed := flStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 2#32 ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = retV0⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "strtold")
      (CodeAtomLoaded strtoldAtom pl ∗ CodeAtomLoaded strtoxAtom pl ∗ ctxSh ∗ ctxFl)
      (strtoldSpec s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retV0 (max shStk flStk) P Q) := by
  rw [hSym]
  have hTox := strtox_atom_ok onExit pl s endptr rposOut bufOut shcntOut oldEnd 2#32 retV0 shStk flStk P Q hVen1 hVen2 hSh hFl
  exact AbiCallOk.mono_ctx (by sep_perm)
    (strtold_atom_ok onExit pl s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retV0 (max shStk flStk) P Q hVenLd hTox)

/-- Registered `@[fn_spec "strtod"]` theorem for musl's `strtod`. -/
@[fn_spec "strtod"]
theorem strtod_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxFl ctxTr : SepProp}
    [SepPersistent ctxSh] [SepPersistent ctxFl] [SepPersistent ctxTr]
    (s endptr rposOut bufOut shcntOut oldEnd : BitVec 64) (midV0 : BitVec 128) (retD0 : BitVec 64)
    (shStk flStk trStk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtod" = pl.atomAddr strtodAtom.id)
    (hVen1 : pl.veneerAt strtoxAtom.id 52 = none)
    (hVen2 : pl.veneerAt strtoxAtom.id 68 = none)
    (hVenD1 : pl.veneerAt strtodAtom.id 12 = none)
    (hVenD2 : pl.veneerAt strtodAtom.id 16 = none)
    (hSh : ∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P })
    (hFl : ∀ f, AbiCallOk onExit (pl.symAddr "__floatscan") ctxFl
      { stackNeed := flStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 1#32 ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = midV0⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q })
    (hTr : AbiCallOk onExit (pl.symAddr "__trunctfdf2") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.simd.v0 = midV0⌝,
        post := fun _ rb' => ⌜BitVec.truncate 64 rb'.simd.v0 = retD0⌝ }) :
    AbiCallOk onExit (pl.symAddr "strtod")
      (CodeAtomLoaded strtodAtom pl ∗ CodeAtomLoaded strtoxAtom pl ∗ ctxSh ∗ ctxFl ∗ ctxTr)
      (strtodSpec s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retD0
        (max (288 + max shStk flStk) trStk) P Q) := by
  rw [hSym]
  have hTox := strtox_atom_ok onExit pl s endptr rposOut bufOut shcntOut oldEnd 1#32 midV0 shStk flStk P Q hVen1 hVen2 hSh hFl
  exact AbiCallOk.mono_ctx (by sep_perm)
    (strtod_atom_ok onExit pl s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd midV0 retD0 (288 + max shStk flStk) trStk P Q hVenD1 hVenD2 hTox hTr)

/-- Registered `@[fn_spec "strtof"]` theorem for musl's `strtof`. -/
@[fn_spec "strtof"]
theorem strtof_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxSh ctxFl ctxTr : SepProp}
    [SepPersistent ctxSh] [SepPersistent ctxFl] [SepPersistent ctxTr]
    (s endptr rposOut bufOut shcntOut oldEnd : BitVec 64) (midV0 : BitVec 128) (retS0 : BitVec 32)
    (shStk flStk trStk : Nat) (P Q : SepProp)
    (hSym : pl.symAddr "strtof" = pl.atomAddr strtofAtom.id)
    (hVen1 : pl.veneerAt strtoxAtom.id 52 = none)
    (hVen2 : pl.veneerAt strtoxAtom.id 68 = none)
    (hVenF1 : pl.veneerAt strtofAtom.id 12 = none)
    (hVenF2 : pl.veneerAt strtofAtom.id 16 = none)
    (hSh : ∀ f, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ _ => ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P })
    (hFl : ∀ f, AbiCallOk onExit (pl.symAddr "__floatscan") ctxFl
      { stackNeed := flStk,
        pre := fun rb =>
          ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ BitVec.truncate 32 rb.x2 = 1#32⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 s ++ leBytes64 (BitVec.ofInt 64 (-1))) ∗
          ptsToUninit (f + 24#64) 64 ∗ ptsTo (f + 88#64) .full (leBytes64 s) ∗
          ptsToUninit (f + 96#64) 136 ∗ P,
        post := fun _ rb' => ⌜rb'.simd.v0 = midV0⌝ ∗
          ptsToUninit f 8 ∗ ptsTo (f + 8#64) .full (leBytes64 rposOut) ∗
          ptsToUninit (f + 16#64) 72 ∗ ptsTo (f + 88#64) .full (leBytes64 bufOut) ∗
          ptsToUninit (f + 96#64) 104 ∗ ptsTo (f + 200#64) .full (leBytes64 shcntOut) ∗
          ptsToUninit (f + 208#64) 24 ∗ Q })
    (hTr : AbiCallOk onExit (pl.symAddr "__trunctfsf2") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.simd.v0 = midV0⌝,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.simd.v0 = retS0⌝ }) :
    AbiCallOk onExit (pl.symAddr "strtof")
      (CodeAtomLoaded strtofAtom pl ∗ CodeAtomLoaded strtoxAtom pl ∗ ctxSh ∗ ctxFl ∗ ctxTr)
      (strtofSpec s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd retS0
        (max (288 + max shStk flStk) trStk) P Q) := by
  rw [hSym]
  have hTox := strtox_atom_ok onExit pl s endptr rposOut bufOut shcntOut oldEnd 0#32 midV0 shStk flStk P Q hVen1 hVen2 hSh hFl
  exact AbiCallOk.mono_ctx (by sep_perm)
    (strtof_atom_ok onExit pl s endptr (s + (rposOut - bufOut + shcntOut)) oldEnd midV0 retS0 (288 + max shStk flStk) trStk P Q hVenF1 hVenF2 hTox hTr)

end

end VerifiedLibraries.MuslRust
