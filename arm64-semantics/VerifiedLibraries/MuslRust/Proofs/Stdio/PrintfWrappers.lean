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
# Musl `printf` / `snprintf` / `sprintf` / `fprintf` / `vsnprintf` / `vsprintf` Wrapper Proofs

Placement-generic AtomSep specifications and proofs for the 6 musl printf wrapper atoms:
- `vsprintf` (13 insns, 48B stack): copies 32B `va_list` and calls `vsnprintf(s, 0x7fffffff, fmt, ap)`
- `vsnprintf` (40 insns, 352B stack): initializes stack `FILE` with `sn_write`, writes NUL, calls `vfprintf`
- `fprintf` (28 insns, 256B stack): builds AArch64 `va_list` (`gr_offs = -48`, `vr_offs = -128`) and calls `vfprintf`
- `printf` (33 insns, 272B stack): builds AArch64 `va_list` (`gr_offs = -56`, `vr_offs = -128`) and calls `vfprintf(__stdout_FILE, fmt, ap)`
- `snprintf` (28 insns, 256B stack): builds AArch64 `va_list` (`gr_offs = -40`, `vr_offs = -128`) and calls `vsnprintf`
- `sprintf` (28 insns, 256B stack): builds AArch64 `va_list` (`gr_offs = -48`, `vr_offs = -128`) and calls `vsprintf`
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public AArch64 `va_list` Predicates & Specifications -/

public section

/-- AArch64 `va_list` 32-byte representation (`__stack, __gr_top, __vr_top, __gr_offs, __vr_offs`). -/
@[expose] def aarch64VaListPtsTo (ap : BitVec 64) (dq : Dfrac)
    (stackPtr grTop vrTop : BitVec 64) (grOffs vrOffs : BitVec 32) : SepProp :=
  ptsTo ap dq (leBytes64 stackPtr ++ leBytes64 grTop) ∗
  ptsTo (ap + 16#64) dq (leBytes64 vrTop ++ leBytes32 grOffs ++ leBytes32 vrOffs)

/-- 128-byte AArch64 VR save area (`q0..q7`) laid out by variadic prologues at `base + 0..+0x70`. -/
@[expose] def aarch64VrSavePtsTo (base : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo base .full (leBytes128 rb.simd.v0) ∗
  ptsTo (base + 16#64) .full (leBytes128 rb.simd.v1) ∗
  ptsTo (base + 32#64) .full (leBytes128 rb.simd.v2) ∗
  ptsTo (base + 48#64) .full (leBytes128 rb.simd.v3) ∗
  ptsTo (base + 64#64) .full (leBytes128 rb.simd.v4) ∗
  ptsTo (base + 80#64) .full (leBytes128 rb.simd.v5) ∗
  ptsTo (base + 96#64) .full (leBytes128 rb.simd.v6) ∗
  ptsTo (base + 112#64) .full (leBytes128 rb.simd.v7)

/-- Address of musl's `sn_write` callback referenced by `vsnprintf`. -/
@[expose] def vsnprintfSnWriteAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr sn_writeAtom.id

/-- 232-byte `vsnprintf` stack `FILE` layout at `f`, with `write = snWriteAddr`, `buf = f - 0x20`,
    `lock = -1`, `lbf = -1`, and `cookie = f - 0x10`. -/
@[expose] def vsnprintfFilePtsTo (snWriteAddr f : BitVec 64) : SepProp :=
  ptsTo f .full (List.replicate 72 0#8) ∗
  ptsTo (f + 72#64) .full (leBytes64 snWriteAddr) ∗
  ptsTo (f + 80#64) .full (List.replicate 8 0#8) ∗
  ptsTo (f + 88#64) .full (leBytes64 (f - 32#64)) ∗
  ptsTo (f + 96#64) .full (List.replicate 44 0#8) ∗
  ptsTo (f + 140#64) .full (leBytes32 (BitVec.ofInt 32 (-1))) ∗
  ptsTo (f + 144#64) .full (leBytes32 (BitVec.ofInt 32 (-1))) ∗
  ptsTo (f + 148#64) .full (List.replicate 4 0#8) ∗
  ptsTo (f + 152#64) .full (leBytes64 (f - 16#64)) ∗
  ptsTo (f + 160#64) .full (List.replicate 72 0#8)

/-- `vsprintf(s, fmt, ap)`: copies 32B `va_list` and calls `vsnprintf(s, 0x7fffffff, fmt, apCopy)`. -/
@[expose] def vsprintfSpec (s fmt ap : BitVec 64) (apLo apHi : List (BitVec 8))
    (dqAp : Dfrac) (ret32 : BitVec 32) (vsnStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + vsnStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = fmt ∧ rb.x2 = ap ∧ apLo.length = 16 ∧ apHi.length = 16⌝ ∗
      ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
      ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗ Q }

/-- `vsnprintf(s, n, fmt, ap)` for `n > 0`: sets up `sn_write` `FILE` on stack, writes `s[0] = 0`,
    and calls `vfprintf`. -/
@[expose] def vsnprintfPosSpec (s n fmt ap : BitVec 64) (b0 : BitVec 8)
    (apLo apHi : List (BitVec 8)) (dqAp : Dfrac) (ret32 : BitVec 32)
    (memStk vfStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 352 + max memStk vfStk,
    pre := fun rb =>
      ⌜rb.x0 = s ∧ rb.x1 = n ∧ n ≠ 0#64 ∧ rb.x2 = fmt ∧ rb.x3 = ap ∧
        apLo.length = 16 ∧ apHi.length = 16⌝ ∗
      ptsTo s .full [b0] ∗ ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗ P,
    post := fun _ rb' =>
      ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
      ptsTo ap dqAp apLo ∗ ptsTo (ap + 16#64) dqAp apHi ∗ Q }

/-- `fprintf(f, fmt, ...)`: saves register varargs into an AArch64 `va_list` and calls `vfprintf`. -/
@[expose] def fprintfSpec (f fmt : BitVec 64) (ret32 : BitVec 32)
    (vfStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp) : AbiSpec :=
  { stackNeed := 256 + vfStk,
    pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt⌝ ∗ P rb,
    post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q }

/-- `printf(fmt, ...)`: saves register varargs into an AArch64 `va_list` and calls `vfprintf(__stdout_FILE, fmt, ap)`. -/
@[expose] def printfSpec (fmt : BitVec 64) (ret32 : BitVec 32)
    (vfStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp) : AbiSpec :=
  { stackNeed := 272 + vfStk,
    pre := fun rb => ⌜rb.x0 = fmt⌝ ∗ P rb,
    post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q }

/-- `snprintf(s, n, fmt, ...)`: saves register varargs into an AArch64 `va_list` and calls `vsnprintf`. -/
@[expose] def snprintfSpec (s n fmt : BitVec 64) (ret32 : BitVec 32)
    (vsnStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp) : AbiSpec :=
  { stackNeed := 256 + vsnStk,
    pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = n ∧ rb.x2 = fmt⌝ ∗ P rb,
    post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q }

/-- `sprintf(s, fmt, ...)`: saves register varargs into an AArch64 `va_list` and calls `vsprintf`. -/
@[expose] def sprintfSpec (s fmt : BitVec 64) (ret32 : BitVec 32)
    (vsStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp) : AbiSpec :=
  { stackNeed := 256 + vsStk,
    pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = fmt⌝ ∗ P rb,
    post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem pair16_word64OfBytesLE (bs : List (BitVec 8)) (h : bs.length = 16) :
    leBytes64 (word64OfBytesLE bs 0) ++ leBytes64 (word64OfBytesLE bs 8) = bs := by
  rw [leBytes64_word64OfBytesLE (by omega), leBytes64_word64OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have h1 : (bs.drop 8).take 8 = bs.drop 8 := List.take_of_length_le (by simp [h])
  rw [h1, List.take_append_drop]

private theorem pair8_word64OfBytesLE (bs : List (BitVec 8)) (h : bs.length = 8) :
    leBytes64 (word64OfBytesLE bs 0) = bs := by
  rw [leBytes64_word64OfBytesLE (by omega)]
  simp only [List.drop_zero]
  exact List.take_of_length_le (by omega)

private theorem split_ptsToUninit_48_pw (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have ha : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  rw [ha] at h2
  have heq : ptsToUninit base 48 =
      (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16)) :=
    calc ptsToUninit base 48 = ptsToUninit base (16 + 32) := rfl
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) (16 + 16)) := h1
      _ = (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16)) := by rw [h2]
  rw [heq]; sep_perm

private theorem split_ptsToUninit_256_va (base : BitVec 64) :
    ptsToUninit base 256 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
      ptsToUninit (base + 64#64) 8 ∗ ptsToUninit (base + 72#64) 8 ∗
      ptsToUninit (base + 80#64) 16 ∗ ptsToUninit (base + 96#64) 16 ∗
      ptsToUninit (base + 112#64) 16 ∗ ptsToUninit (base + 128#64) 16 ∗
      ptsToUninit (base + 144#64) 16 ∗ ptsToUninit (base + 160#64) 16 ∗
      ptsToUninit (base + 176#64) 16 ∗ ptsToUninit (base + 192#64) 16 ∗
      ptsToUninit (base + 208#64) 16 ∗ ptsToUninit (base + 224#64) 16 ∗
      ptsToUninit (base + 240#64) 16 := by
  have step : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 256 →
      ptsToUninit a (m + n) ⊢ ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n :=
    fun a m n h => by rw [ptsToUninit_split a m n (by omega)]; exact Entails.rfl
  have a1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have a2 : base + 32#64 + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
  have a3 : base + 48#64 + BitVec.ofNat 64 16 = base + 64#64 := by bv_omega
  have a4 : base + 64#64 + BitVec.ofNat 64 8 = base + 72#64 := by bv_omega
  have a4b : base + 72#64 + BitVec.ofNat 64 8 = base + 80#64 := by bv_omega
  have a5 : base + 80#64 + BitVec.ofNat 64 16 = base + 96#64 := by bv_omega
  have a6 : base + 96#64 + BitVec.ofNat 64 16 = base + 112#64 := by bv_omega
  have a7 : base + 112#64 + BitVec.ofNat 64 16 = base + 128#64 := by bv_omega
  have a8 : base + 128#64 + BitVec.ofNat 64 16 = base + 144#64 := by bv_omega
  have a9 : base + 144#64 + BitVec.ofNat 64 16 = base + 160#64 := by bv_omega
  have a10 : base + 160#64 + BitVec.ofNat 64 16 = base + 176#64 := by bv_omega
  have a11 : base + 176#64 + BitVec.ofNat 64 16 = base + 192#64 := by bv_omega
  have a12 : base + 192#64 + BitVec.ofNat 64 16 = base + 208#64 := by bv_omega
  have a13 : base + 208#64 + BitVec.ofNat 64 16 = base + 224#64 := by bv_omega
  have a14 : base + 224#64 + BitVec.ofNat 64 16 = base + 240#64 := by bv_omega
  have s0 := step base 16 240 (by decide)
  have s1 := step (base + 16#64) 16 224 (by decide); rw [a1] at s1
  have s2 := step (base + 32#64) 16 208 (by decide); rw [a2] at s2
  have s3 := step (base + 48#64) 16 192 (by decide); rw [a3] at s3
  have s4 := step (base + 64#64) 8 184 (by decide); rw [a4] at s4
  have s4b := step (base + 72#64) 8 176 (by decide); rw [a4b] at s4b
  have s5 := step (base + 80#64) 16 160 (by decide); rw [a5] at s5
  have s6 := step (base + 96#64) 16 144 (by decide); rw [a6] at s6
  have s7 := step (base + 112#64) 16 128 (by decide); rw [a7] at s7
  have s8 := step (base + 128#64) 16 112 (by decide); rw [a8] at s8
  have s9 := step (base + 144#64) 16 96 (by decide); rw [a9] at s9
  have s10 := step (base + 160#64) 16 80 (by decide); rw [a10] at s10
  have s11 := step (base + 176#64) 16 64 (by decide); rw [a11] at s11
  have s12 := step (base + 192#64) 16 48 (by decide); rw [a12] at s12
  have s13 := step (base + 208#64) 16 32 (by decide); rw [a13] at s13
  have s14 := step (base + 224#64) 16 16 (by decide); rw [a14] at s14
  refine Entails.trans s0 (Entails.trans (sepConj_mono Entails.rfl s1)
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s2))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s3)))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s4))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s4b)))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s5))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s6)))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s7))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s8)))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s9))))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s10)))))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s11))))))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s12)))))))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s13))))))))))))))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl s14)))))))))))))))
    (by sep_perm))))))))))))))))

private theorem split_ptsToUninit_256_sn (base : BitVec 64) :
    ptsToUninit base 256 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
      ptsToUninit (base + 64#64) 8 ∗ ptsToUninit (base + 72#64) 8 ∗
      ptsToUninit (base + 80#64) 16 ∗ ptsToUninit (base + 96#64) 16 ∗
      ptsToUninit (base + 112#64) 16 ∗ ptsToUninit (base + 128#64) 16 ∗
      ptsToUninit (base + 144#64) 16 ∗ ptsToUninit (base + 160#64) 16 ∗
      ptsToUninit (base + 176#64) 16 ∗ ptsToUninit (base + 192#64) 16 ∗
      ptsToUninit (base + 208#64) 8 ∗ ptsToUninit (base + 216#64) 16 ∗
      ptsToUninit (base + 232#64) 16 ∗ ptsToUninit (base + 248#64) 8 := by
  have h1 := split_ptsToUninit_256_va base
  have m1 : ptsToUninit (base + 208#64) 16 ∗ ptsToUninit (base + 224#64) 16 ∗ ptsToUninit (base + 240#64) 16 ⊢
      ptsToUninit (base + 208#64) 8 ∗ ptsToUninit (base + 216#64) 16 ∗
      ptsToUninit (base + 232#64) 16 ∗ ptsToUninit (base + 248#64) 8 := by
    have s1 := ptsToUninit_split (base + 208#64) 16 32 (by decide)
    have s2 := ptsToUninit_split (base + 224#64) 16 16 (by decide)
    have a1 : base + 208#64 + BitVec.ofNat 64 16 = base + 224#64 := by bv_omega
    have a2 : base + 224#64 + BitVec.ofNat 64 16 = base + 240#64 := by bv_omega
    rw [a1] at s1; rw [a2] at s2
    have h48 : ptsToUninit (base + 208#64) 48 =
        (ptsToUninit (base + 208#64) 16 ∗ (ptsToUninit (base + 224#64) 16 ∗ ptsToUninit (base + 240#64) 16)) :=
      calc ptsToUninit (base + 208#64) 48 = ptsToUninit (base + 208#64) (16 + 32) := rfl
        _ = (ptsToUninit (base + 208#64) 16 ∗ ptsToUninit (base + 224#64) (16 + 16)) := s1
        _ = (ptsToUninit (base + 208#64) 16 ∗ (ptsToUninit (base + 224#64) 16 ∗ ptsToUninit (base + 240#64) 16)) := by rw [s2]
    have t1 := ptsToUninit_split (base + 208#64) 8 40 (by decide)
    have t2 := ptsToUninit_split (base + 216#64) 16 24 (by decide)
    have t3 := ptsToUninit_split (base + 232#64) 16 8 (by decide)
    have b1 : base + 208#64 + BitVec.ofNat 64 8 = base + 216#64 := by bv_omega
    have b2 : base + 216#64 + BitVec.ofNat 64 16 = base + 232#64 := by bv_omega
    have b3 : base + 232#64 + BitVec.ofNat 64 16 = base + 248#64 := by bv_omega
    rw [b1] at t1; rw [b2] at t2; rw [b3] at t3
    have h48' : ptsToUninit (base + 208#64) 48 =
        (ptsToUninit (base + 208#64) 8 ∗ (ptsToUninit (base + 216#64) 16 ∗
         (ptsToUninit (base + 232#64) 16 ∗ ptsToUninit (base + 248#64) 8))) :=
      calc ptsToUninit (base + 208#64) 48 = ptsToUninit (base + 208#64) (8 + 40) := rfl
        _ = (ptsToUninit (base + 208#64) 8 ∗ ptsToUninit (base + 216#64) (16 + 24)) := t1
        _ = (ptsToUninit (base + 208#64) 8 ∗ (ptsToUninit (base + 216#64) 16 ∗ ptsToUninit (base + 232#64) (16 + 8))) := by rw [t2]
        _ = (ptsToUninit (base + 208#64) 8 ∗ (ptsToUninit (base + 216#64) 16 ∗
             (ptsToUninit (base + 232#64) 16 ∗ ptsToUninit (base + 248#64) 8))) := by rw [t3]
    have hEq := h48.symm.trans h48'
    refine Entails.trans (by sep_perm) (Entails.trans (by rw [hEq]; exact Entails.rfl) (by sep_perm))
  refine Entails.trans h1 (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono m1 Entails.rfl) (by sep_perm)))

private theorem split_ptsToUninit_272_pr (base : BitVec 64) :
    ptsToUninit base 272 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
      ptsToUninit (base + 64#64) 8 ∗ ptsToUninit (base + 72#64) 8 ∗
      ptsToUninit (base + 80#64) 16 ∗ ptsToUninit (base + 96#64) 16 ∗
      ptsToUninit (base + 112#64) 16 ∗ ptsToUninit (base + 128#64) 16 ∗
      ptsToUninit (base + 144#64) 16 ∗ ptsToUninit (base + 160#64) 16 ∗
      ptsToUninit (base + 176#64) 16 ∗ ptsToUninit (base + 192#64) 16 ∗
      ptsToUninit (base + 208#64) 8 ∗ ptsToUninit (base + 216#64) 16 ∗
      ptsToUninit (base + 232#64) 16 ∗ ptsToUninit (base + 248#64) 16 ∗
      ptsToUninit (base + 264#64) 8 := by
  have h208 := split_ptsToUninit_256_va base
  have sEnd := ptsToUninit_split base 256 16 (by decide)
  have m64 : ptsToUninit (base + 208#64) 16 ∗ ptsToUninit (base + 224#64) 16 ∗
      ptsToUninit (base + 240#64) 16 ∗ ptsToUninit (base + 256#64) 16 ⊢
      ptsToUninit (base + 208#64) 8 ∗ ptsToUninit (base + 216#64) 16 ∗
      ptsToUninit (base + 232#64) 16 ∗ ptsToUninit (base + 248#64) 16 ∗
      ptsToUninit (base + 264#64) 8 := by
    have p1 := ptsToUninit_split (base + 208#64) 16 48 (by decide)
    have p2 := ptsToUninit_split (base + 224#64) 16 32 (by decide)
    have p3 := ptsToUninit_split (base + 240#64) 16 16 (by decide)
    have c1 : base + 208#64 + BitVec.ofNat 64 16 = base + 224#64 := by bv_omega
    have c2 : base + 224#64 + BitVec.ofNat 64 16 = base + 240#64 := by bv_omega
    have c3 : base + 240#64 + BitVec.ofNat 64 16 = base + 256#64 := by bv_omega
    rw [c1] at p1; rw [c2] at p2; rw [c3] at p3
    have h64 : ptsToUninit (base + 208#64) 64 =
        (ptsToUninit (base + 208#64) 16 ∗ (ptsToUninit (base + 224#64) 16 ∗
         (ptsToUninit (base + 240#64) 16 ∗ ptsToUninit (base + 256#64) 16))) :=
      calc ptsToUninit (base + 208#64) 64 = ptsToUninit (base + 208#64) (16 + 48) := rfl
        _ = (ptsToUninit (base + 208#64) 16 ∗ ptsToUninit (base + 224#64) (16 + 32)) := p1
        _ = (ptsToUninit (base + 208#64) 16 ∗ (ptsToUninit (base + 224#64) 16 ∗ ptsToUninit (base + 240#64) (16 + 16))) := by rw [p2]
        _ = (ptsToUninit (base + 208#64) 16 ∗ (ptsToUninit (base + 224#64) 16 ∗
             (ptsToUninit (base + 240#64) 16 ∗ ptsToUninit (base + 256#64) 16))) := by rw [p3]
    have t1 := ptsToUninit_split (base + 208#64) 8 56 (by decide)
    have t2 := ptsToUninit_split (base + 216#64) 16 40 (by decide)
    have t3 := ptsToUninit_split (base + 232#64) 16 24 (by decide)
    have t4 := ptsToUninit_split (base + 248#64) 16 8 (by decide)
    have b1 : base + 208#64 + BitVec.ofNat 64 8 = base + 216#64 := by bv_omega
    have b2 : base + 216#64 + BitVec.ofNat 64 16 = base + 232#64 := by bv_omega
    have b3 : base + 232#64 + BitVec.ofNat 64 16 = base + 248#64 := by bv_omega
    have b4 : base + 248#64 + BitVec.ofNat 64 16 = base + 264#64 := by bv_omega
    rw [b1] at t1; rw [b2] at t2; rw [b3] at t3; rw [b4] at t4
    have h64' : ptsToUninit (base + 208#64) 64 =
        (ptsToUninit (base + 208#64) 8 ∗ (ptsToUninit (base + 216#64) 16 ∗
         (ptsToUninit (base + 232#64) 16 ∗ (ptsToUninit (base + 248#64) 16 ∗ ptsToUninit (base + 264#64) 8)))) :=
      calc ptsToUninit (base + 208#64) 64 = ptsToUninit (base + 208#64) (8 + 56) := rfl
        _ = (ptsToUninit (base + 208#64) 8 ∗ ptsToUninit (base + 216#64) (16 + 40)) := t1
        _ = (ptsToUninit (base + 208#64) 8 ∗ (ptsToUninit (base + 216#64) 16 ∗ ptsToUninit (base + 232#64) (16 + 24))) := by rw [t2]
        _ = (ptsToUninit (base + 208#64) 8 ∗ (ptsToUninit (base + 216#64) 16 ∗ (ptsToUninit (base + 232#64) 16 ∗ ptsToUninit (base + 248#64) (16 + 8)))) := by rw [t3]
        _ = (ptsToUninit (base + 208#64) 8 ∗ (ptsToUninit (base + 216#64) 16 ∗
             (ptsToUninit (base + 232#64) 16 ∗ (ptsToUninit (base + 248#64) 16 ∗ ptsToUninit (base + 264#64) 8)))) := by rw [t4]
    have hEq := h64.symm.trans h64'
    refine Entails.trans (by sep_perm) (Entails.trans (by rw [hEq]; exact Entails.rfl) (by sep_perm))
  have h272 : ptsToUninit base 272 = (ptsToUninit base 256 ∗ ptsToUninit (base + 256#64) 16) := sEnd
  rw [h272]
  refine Entails.trans (sepConj_mono h208 Entails.rfl)
    (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono m64 Entails.rfl) (by sep_perm)))

private theorem split_zero_232_vsn (f : BitVec 64) :
    ptsTo f .full (List.replicate 232 (0#8 : BitVec 8)) ⊢
      ptsTo f .full (List.replicate 72 0#8) ∗
      ptsTo (f + 72#64) .full (List.replicate 8 0#8) ∗
      ptsTo (f + 80#64) .full (List.replicate 8 0#8) ∗
      ptsTo (f + 88#64) .full (List.replicate 8 0#8) ∗
      ptsTo (f + 96#64) .full (List.replicate 44 0#8) ∗
      ptsTo (f + 140#64) .full (List.replicate 4 0#8) ∗
      ptsTo (f + 144#64) .full (List.replicate 4 0#8) ∗
      ptsTo (f + 148#64) .full (List.replicate 4 0#8) ∗
      ptsTo (f + 152#64) .full (List.replicate 8 0#8) ∗
      ptsTo (f + 160#64) .full (List.replicate 72 0#8) := by
  have splitRep : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 232 →
      ptsTo a .full (List.replicate (m + n) (0#8 : BitVec 8)) =
      (ptsTo a .full (List.replicate m 0#8) ∗
       ptsTo (a + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := fun a m n hle => by
    have hlen : (List.replicate m (0#8 : BitVec 8)).length + (List.replicate n (0#8 : BitVec 8)).length ≤ 2 ^ 64 := by
      simp; omega
    have hrep : List.replicate (m + n) (0#8 : BitVec 8) = List.replicate m 0#8 ++ List.replicate n 0#8 := by
      clear hle hlen; induction m with
      | zero => simp
      | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
    have happ := @ptsTo_append a .full (List.replicate m 0#8) (List.replicate n 0#8) hlen
    simp only [List.length_replicate] at happ
    rw [← hrep] at happ; exact happ
  have s1 := splitRep f 72 160 (by decide)
  have s2 := splitRep (f + 72#64) 8 152 (by decide)
  have s3 := splitRep (f + 80#64) 8 144 (by decide)
  have s4 := splitRep (f + 88#64) 8 136 (by decide)
  have s5 := splitRep (f + 96#64) 44 92 (by decide)
  have s6 := splitRep (f + 140#64) 4 88 (by decide)
  have s7 := splitRep (f + 144#64) 4 84 (by decide)
  have s8 := splitRep (f + 148#64) 4 80 (by decide)
  have s9 := splitRep (f + 152#64) 8 72 (by decide)
  have a2 : f + 72#64 + BitVec.ofNat 64 8 = f + 80#64 := by bv_omega
  have a3 : f + 80#64 + BitVec.ofNat 64 8 = f + 88#64 := by bv_omega
  have a4 : f + 88#64 + BitVec.ofNat 64 8 = f + 96#64 := by bv_omega
  have a5 : f + 96#64 + BitVec.ofNat 64 44 = f + 140#64 := by bv_omega
  have a6 : f + 140#64 + BitVec.ofNat 64 4 = f + 144#64 := by bv_omega
  have a7 : f + 144#64 + BitVec.ofNat 64 4 = f + 148#64 := by bv_omega
  have a8 : f + 148#64 + BitVec.ofNat 64 4 = f + 152#64 := by bv_omega
  have a9 : f + 152#64 + BitVec.ofNat 64 8 = f + 160#64 := by bv_omega
  rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5
  rw [a6] at s6; rw [a7] at s7; rw [a8] at s8; rw [a9] at s9
  rw [show (232 : Nat) = 72 + 160 by rfl, s1, show (160 : Nat) = 8 + 152 by rfl, s2,
      show (152 : Nat) = 8 + 144 by rfl, s3, show (144 : Nat) = 8 + 136 by rfl, s4,
      show (136 : Nat) = 44 + 92 by rfl, s5, show (92 : Nat) = 4 + 88 by rfl, s6,
      show (88 : Nat) = 4 + 84 by rfl, s7, show (84 : Nat) = 4 + 80 by rfl, s8,
      show (80 : Nat) = 8 + 72 by rfl, s9]
  sep_perm

private theorem split_ptsToUninit_352_vsn (base : BitVec 64) :
    ptsToUninit base 352 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 40#64) 8 ∗
      ptsToUninit (base + 48#64) 16 ∗ ptsToUninit (base + 64#64) 16 ∗
      ptsToUninit (base + 80#64) 24 ∗ ptsToUninit (base + 104#64) 16 ∗
      ptsToUninit (base + 120#64) 232 := by
  have s1 := ptsToUninit_split base 16 336 (by decide)
  have s2 := ptsToUninit_split (base + 16#64) 16 320 (by decide)
  have s3 := ptsToUninit_split (base + 32#64) 8 312 (by decide)
  have s4 := ptsToUninit_split (base + 40#64) 8 304 (by decide)
  have s5 := ptsToUninit_split (base + 48#64) 16 288 (by decide)
  have s6 := ptsToUninit_split (base + 64#64) 16 272 (by decide)
  have s7 := ptsToUninit_split (base + 80#64) 24 248 (by decide)
  have s8 := ptsToUninit_split (base + 104#64) 16 232 (by decide)
  have a2 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have a3 : base + 32#64 + BitVec.ofNat 64 8 = base + 40#64 := by bv_omega
  have a4 : base + 40#64 + BitVec.ofNat 64 8 = base + 48#64 := by bv_omega
  have a5 : base + 48#64 + BitVec.ofNat 64 16 = base + 64#64 := by bv_omega
  have a6 : base + 64#64 + BitVec.ofNat 64 16 = base + 80#64 := by bv_omega
  have a7 : base + 80#64 + BitVec.ofNat 64 24 = base + 104#64 := by bv_omega
  have a8 : base + 104#64 + BitVec.ofNat 64 16 = base + 120#64 := by bv_omega
  rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5; rw [a6] at s6; rw [a7] at s7; rw [a8] at s8
  rw [show (352 : Nat) = 16 + 336 by rfl, s1, show (336 : Nat) = 16 + 320 by rfl, s2,
      show (320 : Nat) = 8 + 312 by rfl, s3, show (312 : Nat) = 8 + 304 by rfl, s4,
      show (304 : Nat) = 16 + 288 by rfl, s5, show (288 : Nat) = 16 + 272 by rfl, s6,
      show (272 : Nat) = 24 + 248 by rfl, s7, show (248 : Nat) = 16 + 232 by rfl, s8]
  sep_perm

/-! ## 3. Machine-Code Proofs -/

private theorem vsprintf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxVsn : SepProp} [SepPersistent ctxVsn]
    (s fmt ap : BitVec 64) (apLo apHi : List (BitVec 8))
    (dqAp : Dfrac) (ret32 : BitVec 32) (vsnStk : Nat) (P Q : SepProp)
    (hVen : pl.veneerAt vsprintfAtom.id 40 = none)
    (hVsn : ∀ (apCopy : BitVec 64),
      AbiCallOk onExit (pl.symAddr "vsnprintf") ctxVsn
        { stackNeed := vsnStk,
          pre := fun rb =>
            ⌜rb.x0 = s ∧ rb.x1 = 0x7fffffff#64 ∧ rb.x2 = fmt ∧ rb.x3 = apCopy⌝ ∗
            ptsTo apCopy .full apLo ∗ ptsTo (apCopy + 16#64) .full apHi ∗ P,
          post := fun _ rb' =>
            ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsToUninit apCopy 32 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr vsprintfAtom.id)
      (CodeAtomLoaded vsprintfAtom pl ∗ ctxVsn)
      (vsprintfSpec s fmt ap apLo apHi dqAp ret32 vsnStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [vsprintfSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = fmt ∧ rb0.x2 = ap ∧ apLo.length = 16 ∧ apHi.length = 16⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hlo, hhi⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0, ← hx1] at hVsn ⊢
  rw [← hx2]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_pw (rb0.sp - 48#64)) Entails.rfl)) ?_
  sym_steps
  have hVsnAp := hVsn (rb0.sp - 48#64 + 16#64)
  have ha32 : rb0.sp - 48#64 + 16#64 + 16#64 = rb0.sp - 48#64 + 32#64 := by bv_omega
  have hloEq := pair16_word64OfBytesLE apLo hlo
  have hhiEq := pair16_word64OfBytesLE apHi hhi
  rw [ha32] at hVsnAp
  rw [hloEq, hhiEq]
  sym_call hVsnAp
  sym_steps
  sym_stack_free
  sym_ret

private theorem bv_add_add_pw (x a b : BitVec 64) : x + a + b = x + (a + b) := by bv_omega
private theorem bv_add_sub_pw (x a b : BitVec 64) : x + a - b = x + (a - b) := by bv_omega
private theorem pageOf_add_lo12Of_pw (a : BitVec 64) :
    Add.add (Arm64.Obj.pageOf a) (Arm64.Obj.lo12Of a) = a :=
  AtomSep.pageOf_add_lo12Of a

private theorem vsnprintf_pos_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMem ctxVf : SepProp} [SepPersistent ctxMem] [SepPersistent ctxVf]
    (s n fmt ap : BitVec 64) (b0 : BitVec 8) (apLo apHi : List (BitVec 8))
    (dqAp : Dfrac) (ret32 : BitVec 32) (memStk vfStk : Nat) (P Q : SepProp)
    (hVenMem : pl.veneerAt vsnprintfAtom.id 68 = none)
    (hVenVf : pl.veneerAt vsnprintfAtom.id 140 = none)
    (hMem : ∀ (f : BitVec 64),
      AbiCallOk onExit (pl.symAddr "memset") ctxMem
        { stackNeed := memStk,
          pre := fun rb => ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = 232#64⌝ ∗
            ptsToUninit f 232,
          post := fun _ rb' => ⌜rb'.x0 = f⌝ ∗ ptsTo f .full (List.replicate 232 0#8) })
    (hVf : ∀ (base : BitVec 64),
      let f := base + 120#64
      let apCopy := base + 48#64
      let cookie := base + 104#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = apCopy⌝ ∗
            vsnprintfFilePtsTo (vsnprintfSnWriteAddr pl) f ∗
            ptsTo cookie .full (leBytes64 s ++ leBytes64 (n - 1#64)) ∗
            ptsTo apCopy .full apLo ∗ ptsTo (apCopy + 16#64) .full apHi ∗
            ptsToUninit (base + 80#64) 24 ∗
            ptsTo s .full [0#8] ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsToUninit (base + 48#64) 304 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr vsnprintfAtom.id)
      (CodeAtomLoaded vsnprintfAtom pl ∗ ctxMem ∗ ctxVf)
      (vsnprintfPosSpec s n fmt ap b0 apLo apHi dqAp ret32 memStk vfStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [vsnprintfPosSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = n ∧ n ≠ 0#64 ∧ rb0.x2 = fmt ∧ rb0.x3 = ap ∧
      apLo.length = 16 ∧ apHi.length = 16⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hnNe, hx2, hx3, hlo, hhi⟩ => ?_)
  have hcap352 : 352 ≤ cap := by omega
  sym_stack_alloc 352
  rw [← hx0] at hVf ⊢
  rw [← hx1] at hnNe hVf
  rw [← hx2] at hVf
  rw [← hx3]
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 352#64) 16 ∗ ptsToUninit (rb0.sp - 352#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 352#64 + 32#64) 8 ∗ ptsToUninit (rb0.sp - 352#64 + 40#64) 8 ∗
            ptsToUninit (rb0.sp - 352#64 + 48#64) 16 ∗ ptsToUninit (rb0.sp - 352#64 + 64#64) 16 ∗
            ptsToUninit (rb0.sp - 352#64 + 80#64) 24 ∗ ptsToUninit (rb0.sp - 352#64 + 104#64) 16 ∗
            ptsToUninit (rb0.sp - 352#64 + 120#64) 232) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_352_vsn (rb0.sp - 352#64)) Entails.rfl)) ?_
  have hnB : (rb0.x1 == 0#64) = false := beq_false_of_ne hnNe
  sym_steps
  have hMemF := hMem (rb0.sp - 352#64 + 120#64)
  sym_call hMemF
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.sp - 352#64 + 120#64) .full (List.replicate 72 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 72#64) .full (List.replicate 8 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 80#64) .full (List.replicate 8 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 88#64) .full (List.replicate 8 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 96#64) .full (List.replicate 44 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 140#64) .full (List.replicate 4 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 144#64) .full (List.replicate 4 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 148#64) .full (List.replicate 4 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 152#64) .full (List.replicate 8 0#8) ∗
            ptsTo (rb0.sp - 352#64 + 120#64 + 160#64) .full (List.replicate 72 0#8)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_zero_232_vsn (rb0.sp - 352#64 + 120#64)) Entails.rfl)) ?_
  have a72 : rb0.sp - 352#64 + 120#64 + 72#64 = rb0.sp - 352#64 + 192#64 := bv_add_add_pw _ _ _
  have a80 : rb0.sp - 352#64 + 120#64 + 80#64 = rb0.sp - 352#64 + 200#64 := bv_add_add_pw _ _ _
  have a88 : rb0.sp - 352#64 + 120#64 + 88#64 = rb0.sp - 352#64 + 208#64 := bv_add_add_pw _ _ _
  have a96 : rb0.sp - 352#64 + 120#64 + 96#64 = rb0.sp - 352#64 + 216#64 := bv_add_add_pw _ _ _
  have a140 : rb0.sp - 352#64 + 120#64 + 140#64 = rb0.sp - 352#64 + 260#64 := bv_add_add_pw _ _ _
  have a144 : rb0.sp - 352#64 + 120#64 + 144#64 = rb0.sp - 352#64 + 264#64 := bv_add_add_pw _ _ _
  have a148 : rb0.sp - 352#64 + 120#64 + 148#64 = rb0.sp - 352#64 + 268#64 := bv_add_add_pw _ _ _
  have a152 : rb0.sp - 352#64 + 120#64 + 152#64 = rb0.sp - 352#64 + 272#64 := bv_add_add_pw _ _ _
  have a160 : rb0.sp - 352#64 + 120#64 + 160#64 = rb0.sp - 352#64 + 280#64 := bv_add_add_pw _ _ _
  have am32 : rb0.sp - 352#64 + 120#64 - 32#64 = rb0.sp - 352#64 + 88#64 := bv_add_sub_pw _ _ _
  have am16 : rb0.sp - 352#64 + 120#64 - 16#64 = rb0.sp - 352#64 + 104#64 := bv_add_sub_pw _ _ _
  have ap64 : rb0.sp - 352#64 + 48#64 + 16#64 = rb0.sp - 352#64 + 64#64 := bv_add_add_pw _ _ _
  rw [a72, a80, a88, a96, a140, a144, a148, a152, a160]
  sym_steps
  have hneg1 : BitVec.truncate 32 (18446744073709551615#64 : BitVec 64) = BitVec.ofInt 32 (-1) := by decide
  have hzero8 : BitVec.truncate 8 (0#64 : BitVec 64) = 0#8 := by decide
  have hloEq := pair16_word64OfBytesLE apLo hlo
  have hhiEq := pair16_word64OfBytesLE apHi hhi
  have hVfB := hVf (rb0.sp - 352#64)
  dsimp only [vsnprintfFilePtsTo, vsnprintfSnWriteAddr] at hVfB
  simp only [a72, a80, a88, a96, a140, a144, a148, a152, a160, am32, am16, ap64] at hVfB
  simp only [hneg1, hzero8, hloEq, hhiEq]
  sym_call hVfB
  sym_steps
  sym_stack_free
  sym_ret

private theorem fprintf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxVf : SepProp} [SepPersistent ctxVf]
    (f fmt : BitVec 64) (ret32 : BitVec 32) (vfStk : Nat)
    (P : MachineRegs → SepProp) (Q : SepProp)
    (hVen : pl.veneerAt fprintfAtom.id 100 = none)
    (hVf : ∀ (rb0 : MachineRegs),
      let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsTo (base + 208#64) .full (leBytes64 rb0.x2 ++ leBytes64 rb0.x3) ∗
            ptsTo (base + 224#64) .full (leBytes64 rb0.x4 ++ leBytes64 rb0.x5) ∗
            ptsTo (base + 240#64) .full (leBytes64 rb0.x6 ++ leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsToUninit (base + 16#64) 240 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr fprintfAtom.id)
      (CodeAtomLoaded fprintfAtom pl ∗ ctxVf)
      (fprintfSpec f fmt ret32 vfStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [fprintfSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = f ∧ rb0.x1 = fmt⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap256 : 256 ≤ cap := by omega
  sym_stack_alloc 256
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 256#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 64#64) 8 ∗ ptsToUninit (rb0.sp - 256#64 + 72#64) 8 ∗
            ptsToUninit (rb0.sp - 256#64 + 80#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 96#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 112#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 128#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 144#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 160#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 176#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 192#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 208#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 224#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 240#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_256_va (rb0.sp - 256#64)) Entails.rfl)) ?_
  sym_steps
  have hsp256 : rb0.sp - 256#64 + 256#64 = rb0.sp := by bv_omega
  have h16_16 : rb0.sp - 256#64 + 16#64 + 16#64 = rb0.sp - 256#64 + 32#64 := by bv_omega
  have h48_16 : rb0.sp - 256#64 + 48#64 + 16#64 = rb0.sp - 256#64 + 64#64 := by bv_omega
  have h80_16 : rb0.sp - 256#64 + 80#64 + 16#64 = rb0.sp - 256#64 + 96#64 := by bv_omega
  have h80_32 : rb0.sp - 256#64 + 80#64 + 32#64 = rb0.sp - 256#64 + 112#64 := by bv_omega
  have h80_48 : rb0.sp - 256#64 + 80#64 + 48#64 = rb0.sp - 256#64 + 128#64 := by bv_omega
  have h80_64 : rb0.sp - 256#64 + 80#64 + 64#64 = rb0.sp - 256#64 + 144#64 := by bv_omega
  have h80_80 : rb0.sp - 256#64 + 80#64 + 80#64 = rb0.sp - 256#64 + 160#64 := by bv_omega
  have h80_96 : rb0.sp - 256#64 + 80#64 + 96#64 = rb0.sp - 256#64 + 176#64 := by bv_omega
  have h80_112 : rb0.sp - 256#64 + 80#64 + 112#64 = rb0.sp - 256#64 + 192#64 := by bv_omega
  have hgr : BitVec.truncate 32 (18446744073709551568#64 : BitVec 64) = BitVec.ofInt 32 (-48) := by decide
  have hvr : BitVec.truncate 32 (18446744073709551488#64 : BitVec 64) = BitVec.ofInt 32 (-128) := by decide
  have hmerge64 : ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64)) ∗
      ptsTo (rb0.sp - 256#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) =
      ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64) ++ leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) := by
    have hlen : (leBytes64 (rb0.sp - 256#64 + 208#64)).length + (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))).length ≤ 2 ^ 64 := by
      simp [leBytes64, leBytes32]
    have happ := @ptsTo_append (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64))
      (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) hlen
    have ha : rb0.sp - 256#64 + 64#64 + BitVec.ofNat 64 (leBytes64 (rb0.sp - 256#64 + 208#64)).length = rb0.sp - 256#64 + 72#64 := by
      simp only [leBytes64, List.length_cons, List.length_nil]; bv_omega
    rw [ha, ← List.append_assoc] at happ; exact happ.symm
  have hVf0 := hVf rb0
  dsimp only [aarch64VaListPtsTo, aarch64VrSavePtsTo] at hVf0
  simp only [h16_16, h48_16, h80_16, h80_32, h80_48, h80_64, h80_80, h80_96, h80_112] at hVf0
  have hpairEq : leBytes64 (word64OfBytesLE (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) 0) =
      leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128)) :=
    pair8_word64OfBytesLE _ (by simp [leBytes32])
  simp only [hgr, hvr, hpairEq]
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64)) ∗
            ptsTo (rb0.sp - 256#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128)))) ∗ _)
    (by sep_perm) ?_
  rw [hmerge64, ← List.append_assoc]
  sym_call hVf0
  sym_steps
  sym_stack_free
  sym_ret

private theorem sprintf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxVs : SepProp} [SepPersistent ctxVs]
    (s fmt : BitVec 64) (ret32 : BitVec 32) (vsStk : Nat)
    (P : MachineRegs → SepProp) (Q : SepProp)
    (hVen : pl.veneerAt sprintfAtom.id 100 = none)
    (hVs : ∀ (rb0 : MachineRegs),
      let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vsprintf") ctxVs
        { stackNeed := vsStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsTo (base + 208#64) .full (leBytes64 rb0.x2 ++ leBytes64 rb0.x3) ∗
            ptsTo (base + 224#64) .full (leBytes64 rb0.x4 ++ leBytes64 rb0.x5) ∗
            ptsTo (base + 240#64) .full (leBytes64 rb0.x6 ++ leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsToUninit (base + 16#64) 240 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr sprintfAtom.id)
      (CodeAtomLoaded sprintfAtom pl ∗ ctxVs)
      (sprintfSpec s fmt ret32 vsStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [sprintfSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = fmt⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_)
  have hcap256 : 256 ≤ cap := by omega
  sym_stack_alloc 256
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 256#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 64#64) 8 ∗ ptsToUninit (rb0.sp - 256#64 + 72#64) 8 ∗
            ptsToUninit (rb0.sp - 256#64 + 80#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 96#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 112#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 128#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 144#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 160#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 176#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 192#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 208#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 224#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 240#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_256_va (rb0.sp - 256#64)) Entails.rfl)) ?_
  sym_steps
  have hsp256 : rb0.sp - 256#64 + 256#64 = rb0.sp := by bv_omega
  have h16_16 : rb0.sp - 256#64 + 16#64 + 16#64 = rb0.sp - 256#64 + 32#64 := by bv_omega
  have h48_16 : rb0.sp - 256#64 + 48#64 + 16#64 = rb0.sp - 256#64 + 64#64 := by bv_omega
  have h80_16 : rb0.sp - 256#64 + 80#64 + 16#64 = rb0.sp - 256#64 + 96#64 := by bv_omega
  have h80_32 : rb0.sp - 256#64 + 80#64 + 32#64 = rb0.sp - 256#64 + 112#64 := by bv_omega
  have h80_48 : rb0.sp - 256#64 + 80#64 + 48#64 = rb0.sp - 256#64 + 128#64 := by bv_omega
  have h80_64 : rb0.sp - 256#64 + 80#64 + 64#64 = rb0.sp - 256#64 + 144#64 := by bv_omega
  have h80_80 : rb0.sp - 256#64 + 80#64 + 80#64 = rb0.sp - 256#64 + 160#64 := by bv_omega
  have h80_96 : rb0.sp - 256#64 + 80#64 + 96#64 = rb0.sp - 256#64 + 176#64 := by bv_omega
  have h80_112 : rb0.sp - 256#64 + 80#64 + 112#64 = rb0.sp - 256#64 + 192#64 := by bv_omega
  have hgr : BitVec.truncate 32 (18446744073709551568#64 : BitVec 64) = BitVec.ofInt 32 (-48) := by decide
  have hvr : BitVec.truncate 32 (18446744073709551488#64 : BitVec 64) = BitVec.ofInt 32 (-128) := by decide
  have hmerge64 : ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64)) ∗
      ptsTo (rb0.sp - 256#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) =
      ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64) ++ leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) := by
    have hlen : (leBytes64 (rb0.sp - 256#64 + 208#64)).length + (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))).length ≤ 2 ^ 64 := by
      simp [leBytes64, leBytes32]
    have happ := @ptsTo_append (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64))
      (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) hlen
    have ha : rb0.sp - 256#64 + 64#64 + BitVec.ofNat 64 (leBytes64 (rb0.sp - 256#64 + 208#64)).length = rb0.sp - 256#64 + 72#64 := by
      simp only [leBytes64, List.length_cons, List.length_nil]; bv_omega
    rw [ha, ← List.append_assoc] at happ; exact happ.symm
  have hVs0 := hVs rb0
  dsimp only [aarch64VaListPtsTo, aarch64VrSavePtsTo] at hVs0
  simp only [h16_16, h48_16, h80_16, h80_32, h80_48, h80_64, h80_80, h80_96, h80_112] at hVs0
  have hpairEq : leBytes64 (word64OfBytesLE (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128))) 0) =
      leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128)) :=
    pair8_word64OfBytesLE _ (by simp [leBytes32])
  simp only [hgr, hvr, hpairEq]
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64)) ∗
            ptsTo (rb0.sp - 256#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-48)) ++ leBytes32 (BitVec.ofInt 32 (-128)))) ∗ _)
    (by sep_perm) ?_
  rw [hmerge64, ← List.append_assoc]
  sym_call hVs0
  sym_steps
  sym_stack_free
  sym_ret

private theorem snprintf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxVsn : SepProp} [SepPersistent ctxVsn]
    (s n fmt : BitVec 64) (ret32 : BitVec 32) (vsnStk : Nat)
    (P : MachineRegs → SepProp) (Q : SepProp)
    (hVen : pl.veneerAt snprintfAtom.id 100 = none)
    (hVsn : ∀ (rb0 : MachineRegs),
      let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vsnprintf") ctxVsn
        { stackNeed := vsnStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = n ∧ rb.x2 = fmt ∧ rb.x3 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-40)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-40)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsToUninit (base + 208#64) 8 ∗
            ptsTo (base + 216#64) .full (leBytes64 rb0.x3 ++ leBytes64 rb0.x4) ∗
            ptsTo (base + 232#64) .full (leBytes64 rb0.x5 ++ leBytes64 rb0.x6) ∗
            ptsTo (base + 248#64) .full (leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsToUninit (base + 16#64) 240 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr snprintfAtom.id)
      (CodeAtomLoaded snprintfAtom pl ∗ ctxVsn)
      (snprintfSpec s n fmt ret32 vsnStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [snprintfSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = s ∧ rb0.x1 = n ∧ rb0.x2 = fmt⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun ⟨hx0, hx1, hx2⟩ => ?_)
  have hcap256 : 256 ≤ cap := by omega
  sym_stack_alloc 256
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 256#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 64#64) 8 ∗ ptsToUninit (rb0.sp - 256#64 + 72#64) 8 ∗
            ptsToUninit (rb0.sp - 256#64 + 80#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 96#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 112#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 128#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 144#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 160#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 176#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 192#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 208#64) 8 ∗ ptsToUninit (rb0.sp - 256#64 + 216#64) 16 ∗
            ptsToUninit (rb0.sp - 256#64 + 232#64) 16 ∗ ptsToUninit (rb0.sp - 256#64 + 248#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_256_sn (rb0.sp - 256#64)) Entails.rfl)) ?_
  sym_steps
  have hsp256 : rb0.sp - 256#64 + 256#64 = rb0.sp := by bv_omega
  have h16_16 : rb0.sp - 256#64 + 16#64 + 16#64 = rb0.sp - 256#64 + 32#64 := by bv_omega
  have h48_16 : rb0.sp - 256#64 + 48#64 + 16#64 = rb0.sp - 256#64 + 64#64 := by bv_omega
  have h80_16 : rb0.sp - 256#64 + 80#64 + 16#64 = rb0.sp - 256#64 + 96#64 := by bv_omega
  have h80_32 : rb0.sp - 256#64 + 80#64 + 32#64 = rb0.sp - 256#64 + 112#64 := by bv_omega
  have h80_48 : rb0.sp - 256#64 + 80#64 + 48#64 = rb0.sp - 256#64 + 128#64 := by bv_omega
  have h80_64 : rb0.sp - 256#64 + 80#64 + 64#64 = rb0.sp - 256#64 + 144#64 := by bv_omega
  have h80_80 : rb0.sp - 256#64 + 80#64 + 80#64 = rb0.sp - 256#64 + 160#64 := by bv_omega
  have h80_96 : rb0.sp - 256#64 + 80#64 + 96#64 = rb0.sp - 256#64 + 176#64 := by bv_omega
  have h80_112 : rb0.sp - 256#64 + 80#64 + 112#64 = rb0.sp - 256#64 + 192#64 := by bv_omega
  have hgr : BitVec.truncate 32 (18446744073709551576#64 : BitVec 64) = BitVec.ofInt 32 (-40) := by decide
  have hvr : BitVec.truncate 32 (18446744073709551488#64 : BitVec 64) = BitVec.ofInt 32 (-128) := by decide
  have hmerge64 : ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64)) ∗
      ptsTo (rb0.sp - 256#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-40)) ++ leBytes32 (BitVec.ofInt 32 (-128))) =
      ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64) ++ leBytes32 (BitVec.ofInt 32 (-40)) ++ leBytes32 (BitVec.ofInt 32 (-128))) := by
    have hlen : (leBytes64 (rb0.sp - 256#64 + 208#64)).length + (leBytes32 (BitVec.ofInt 32 (-40)) ++ leBytes32 (BitVec.ofInt 32 (-128))).length ≤ 2 ^ 64 := by
      simp [leBytes64, leBytes32]
    have happ := @ptsTo_append (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64))
      (leBytes32 (BitVec.ofInt 32 (-40)) ++ leBytes32 (BitVec.ofInt 32 (-128))) hlen
    have ha : rb0.sp - 256#64 + 64#64 + BitVec.ofNat 64 (leBytes64 (rb0.sp - 256#64 + 208#64)).length = rb0.sp - 256#64 + 72#64 := by
      simp only [leBytes64, List.length_cons, List.length_nil]; bv_omega
    rw [ha, ← List.append_assoc] at happ; exact happ.symm
  have hVsn0 := hVsn rb0
  dsimp only [aarch64VaListPtsTo, aarch64VrSavePtsTo] at hVsn0
  simp only [h16_16, h48_16, h80_16, h80_32, h80_48, h80_64, h80_80, h80_96, h80_112] at hVsn0
  have hpairEq : leBytes64 (word64OfBytesLE (leBytes32 (BitVec.ofInt 32 (-40)) ++ leBytes32 (BitVec.ofInt 32 (-128))) 0) =
      leBytes32 (BitVec.ofInt 32 (-40)) ++ leBytes32 (BitVec.ofInt 32 (-128)) :=
    pair8_word64OfBytesLE _ (by simp [leBytes32])
  simp only [hgr, hvr, hpairEq]
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.sp - 256#64 + 64#64) .full (leBytes64 (rb0.sp - 256#64 + 208#64)) ∗
            ptsTo (rb0.sp - 256#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-40)) ++ leBytes32 (BitVec.ofInt 32 (-128)))) ∗ _)
    (by sep_perm) ?_
  rw [hmerge64, ← List.append_assoc]
  sym_call hVsn0
  sym_steps
  sym_stack_free
  sym_ret

private theorem printf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxVf : SepProp} [SepPersistent ctxVf]
    (fmt : BitVec 64) (ret32 : BitVec 32) (vfStk : Nat)
    (P : MachineRegs → SepProp) (Q : SepProp)
    (hVen : pl.veneerAt printfAtom.id 120 = none)
    (hVf : ∀ (rb0 : MachineRegs),
      let base := rb0.sp - 272#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-56)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-56)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsToUninit (base + 208#64) 8 ∗
            ptsTo (base + 216#64) .full (leBytes64 rb0.x1 ++ leBytes64 rb0.x2) ∗
            ptsTo (base + 232#64) .full (leBytes64 rb0.x3 ++ leBytes64 rb0.x4) ∗
            ptsTo (base + 248#64) .full (leBytes64 rb0.x5 ++ leBytes64 rb0.x6) ∗
            ptsTo (base + 264#64) .full (leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsToUninit (base + 16#64) 256 ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr printfAtom.id)
      (CodeAtomLoaded printfAtom pl ∗ ctxVf)
      (printfSpec fmt ret32 vfStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [printfSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = fmt⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun hx0 => ?_)
  have hcap272 : 272 ≤ cap := by omega
  sym_stack_alloc 272
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 272#64) 16 ∗ ptsToUninit (rb0.sp - 272#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 272#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 64#64) 8 ∗ ptsToUninit (rb0.sp - 272#64 + 72#64) 8 ∗
            ptsToUninit (rb0.sp - 272#64 + 80#64) 16 ∗ ptsToUninit (rb0.sp - 272#64 + 96#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 112#64) 16 ∗ ptsToUninit (rb0.sp - 272#64 + 128#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 144#64) 16 ∗ ptsToUninit (rb0.sp - 272#64 + 160#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 176#64) 16 ∗ ptsToUninit (rb0.sp - 272#64 + 192#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 208#64) 8 ∗ ptsToUninit (rb0.sp - 272#64 + 216#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 232#64) 16 ∗ ptsToUninit (rb0.sp - 272#64 + 248#64) 16 ∗
            ptsToUninit (rb0.sp - 272#64 + 264#64) 8) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_272_pr (rb0.sp - 272#64)) Entails.rfl)) ?_
  sym_steps
  have hsp272 : rb0.sp - 272#64 + 272#64 = rb0.sp := by bv_omega
  have h16_16 : rb0.sp - 272#64 + 16#64 + 16#64 = rb0.sp - 272#64 + 32#64 := by bv_omega
  have h48_16 : rb0.sp - 272#64 + 48#64 + 16#64 = rb0.sp - 272#64 + 64#64 := by bv_omega
  have h80_16 : rb0.sp - 272#64 + 80#64 + 16#64 = rb0.sp - 272#64 + 96#64 := by bv_omega
  have h80_32 : rb0.sp - 272#64 + 80#64 + 32#64 = rb0.sp - 272#64 + 112#64 := by bv_omega
  have h80_48 : rb0.sp - 272#64 + 80#64 + 48#64 = rb0.sp - 272#64 + 128#64 := by bv_omega
  have h80_64 : rb0.sp - 272#64 + 80#64 + 64#64 = rb0.sp - 272#64 + 144#64 := by bv_omega
  have h80_80 : rb0.sp - 272#64 + 80#64 + 80#64 = rb0.sp - 272#64 + 160#64 := by bv_omega
  have h80_96 : rb0.sp - 272#64 + 80#64 + 96#64 = rb0.sp - 272#64 + 176#64 := by bv_omega
  have h80_112 : rb0.sp - 272#64 + 80#64 + 112#64 = rb0.sp - 272#64 + 192#64 := by bv_omega
  have hgr : BitVec.truncate 32 (18446744073709551560#64 : BitVec 64) = BitVec.ofInt 32 (-56) := by decide
  have hvr : BitVec.truncate 32 (18446744073709551488#64 : BitVec 64) = BitVec.ofInt 32 (-128) := by decide
  have hmerge64 : ptsTo (rb0.sp - 272#64 + 64#64) .full (leBytes64 (rb0.sp - 272#64 + 208#64)) ∗
      ptsTo (rb0.sp - 272#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-56)) ++ leBytes32 (BitVec.ofInt 32 (-128))) =
      ptsTo (rb0.sp - 272#64 + 64#64) .full (leBytes64 (rb0.sp - 272#64 + 208#64) ++ leBytes32 (BitVec.ofInt 32 (-56)) ++ leBytes32 (BitVec.ofInt 32 (-128))) := by
    have hlen : (leBytes64 (rb0.sp - 272#64 + 208#64)).length + (leBytes32 (BitVec.ofInt 32 (-56)) ++ leBytes32 (BitVec.ofInt 32 (-128))).length ≤ 2 ^ 64 := by
      simp [leBytes64, leBytes32]
    have happ := @ptsTo_append (rb0.sp - 272#64 + 64#64) .full (leBytes64 (rb0.sp - 272#64 + 208#64))
      (leBytes32 (BitVec.ofInt 32 (-56)) ++ leBytes32 (BitVec.ofInt 32 (-128))) hlen
    have ha : rb0.sp - 272#64 + 64#64 + BitVec.ofNat 64 (leBytes64 (rb0.sp - 272#64 + 208#64)).length = rb0.sp - 272#64 + 72#64 := by
      simp only [leBytes64, List.length_cons, List.length_nil]; bv_omega
    rw [ha, ← List.append_assoc] at happ; exact happ.symm
  have hVf0 := hVf rb0
  dsimp only [aarch64VaListPtsTo, aarch64VrSavePtsTo] at hVf0
  simp only [h16_16, h48_16, h80_16, h80_32, h80_48, h80_64, h80_80, h80_96, h80_112] at hVf0
  have hpairEq : leBytes64 (word64OfBytesLE (leBytes32 (BitVec.ofInt 32 (-56)) ++ leBytes32 (BitVec.ofInt 32 (-128))) 0) =
      leBytes32 (BitVec.ofInt 32 (-56)) ++ leBytes32 (BitVec.ofInt 32 (-128)) :=
    pair8_word64OfBytesLE _ (by simp [leBytes32])
  simp only [hgr, hvr, hpairEq]
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.sp - 272#64 + 64#64) .full (leBytes64 (rb0.sp - 272#64 + 208#64)) ∗
            ptsTo (rb0.sp - 272#64 + 72#64) .full (leBytes32 (BitVec.ofInt 32 (-56)) ++ leBytes32 (BitVec.ofInt 32 (-128)))) ∗ _)
    (by sep_perm) ?_
  rw [hmerge64, ← List.append_assoc, pageOf_add_lo12Of_pw]
  sym_call hVf0
  sym_steps
  sym_stack_free
  sym_ret

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for the 6 musl printf wrapper atoms. -/
@[expose] def printfWrappersCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded vsprintfAtom pl ∗
  CodeAtomLoaded vsnprintfAtom pl ∗
  CodeAtomLoaded fprintfAtom pl ∗
  CodeAtomLoaded printfAtom pl ∗
  CodeAtomLoaded snprintfAtom pl ∗
  CodeAtomLoaded sprintfAtom pl

instance instSepPersistentPrintfWrappersCodeCtx (pl : LinkPlacement) :
    SepPersistent (printfWrappersCodeCtx pl) := by
  unfold printfWrappersCodeCtx; infer_instance

/-- Placement conditions for the 6 musl printf wrapper atoms. -/
@[expose] def PrintfWrappersPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "vsprintf" = pl.atomAddr vsprintfAtom.id ∧
  pl.symAddr "vsnprintf" = pl.atomAddr vsnprintfAtom.id ∧
  pl.symAddr "fprintf" = pl.atomAddr fprintfAtom.id ∧
  pl.symAddr "printf" = pl.atomAddr printfAtom.id ∧
  pl.symAddr "snprintf" = pl.atomAddr snprintfAtom.id ∧
  pl.symAddr "sprintf" = pl.atomAddr sprintfAtom.id ∧
  pl.veneerAt vsprintfAtom.id 40 = none ∧
  pl.veneerAt vsnprintfAtom.id 68 = none ∧
  pl.veneerAt vsnprintfAtom.id 140 = none ∧
  pl.veneerAt fprintfAtom.id 100 = none ∧
  pl.veneerAt printfAtom.id 120 = none ∧
  pl.veneerAt snprintfAtom.id 100 = none ∧
  pl.veneerAt sprintfAtom.id 100 = none

/-- Existential interface bundle for `vsprintf`, `vsnprintf`, `fprintf`, `printf`, `snprintf`, `sprintf`. -/
structure PrintfWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  vsprintf_ok : ∀ {ctxVsn : SepProp} [SepPersistent ctxVsn]
      (s fmt ap : BitVec 64) (apLo apHi : List (BitVec 8))
      (dqAp : Dfrac) (ret32 : BitVec 32) (vsnStk : Nat) (P Q : SepProp),
    (∀ apCopy, AbiCallOk onExit (pl.symAddr "vsnprintf") ctxVsn
      { stackNeed := vsnStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = 0x7fffffff#64 ∧ rb.x2 = fmt ∧ rb.x3 = apCopy⌝ ∗
          ptsTo apCopy .full apLo ∗ ptsTo (apCopy + 16#64) .full apHi ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit apCopy 32 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "vsprintf") (Ctx ∗ ctxVsn)
      (vsprintfSpec s fmt ap apLo apHi dqAp ret32 vsnStk P Q)
  vsnprintf_pos_ok : ∀ {ctxMem ctxVf : SepProp} [SepPersistent ctxMem] [SepPersistent ctxVf]
      (s n fmt ap : BitVec 64) (b0 : BitVec 8) (apLo apHi : List (BitVec 8))
      (dqAp : Dfrac) (ret32 : BitVec 32) (memStk vfStk : Nat) (P Q : SepProp),
    (∀ f, AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = 232#64⌝ ∗ ptsToUninit f 232,
        post := fun _ rb' => ⌜rb'.x0 = f⌝ ∗ ptsTo f .full (List.replicate 232 0#8) }) →
    (∀ base, AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
      { stackNeed := vfStk,
        pre := fun rb => ⌜rb.x0 = base + 120#64 ∧ rb.x1 = fmt ∧ rb.x2 = base + 48#64⌝ ∗
          vsnprintfFilePtsTo (vsnprintfSnWriteAddr pl) (base + 120#64) ∗
          ptsTo (base + 104#64) .full (leBytes64 s ++ leBytes64 (n - 1#64)) ∗
          ptsTo (base + 48#64) .full apLo ∗ ptsTo (base + 48#64 + 16#64) .full apHi ∗
          ptsToUninit (base + 80#64) 24 ∗ ptsTo s .full [0#8] ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 48#64) 304 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "vsnprintf") (Ctx ∗ ctxMem ∗ ctxVf)
      (vsnprintfPosSpec s n fmt ap b0 apLo apHi dqAp ret32 memStk vfStk P Q)
  fprintf_ok : ∀ {ctxVf : SepProp} [SepPersistent ctxVf]
      (f fmt : BitVec 64) (ret32 : BitVec 32) (vfStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp),
    (∀ rb0, let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsTo (base + 208#64) .full (leBytes64 rb0.x2 ++ leBytes64 rb0.x3) ∗
            ptsTo (base + 224#64) .full (leBytes64 rb0.x4 ++ leBytes64 rb0.x5) ∗
            ptsTo (base + 240#64) .full (leBytes64 rb0.x6 ++ leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 240 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "fprintf") (Ctx ∗ ctxVf) (fprintfSpec f fmt ret32 vfStk P Q)
  printf_ok : ∀ {ctxVf : SepProp} [SepPersistent ctxVf]
      (fmt : BitVec 64) (ret32 : BitVec 32) (vfStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp),
    (∀ rb0, let base := rb0.sp - 272#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-56)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-56)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsToUninit (base + 208#64) 8 ∗
            ptsTo (base + 216#64) .full (leBytes64 rb0.x1 ++ leBytes64 rb0.x2) ∗
            ptsTo (base + 232#64) .full (leBytes64 rb0.x3 ++ leBytes64 rb0.x4) ∗
            ptsTo (base + 248#64) .full (leBytes64 rb0.x5 ++ leBytes64 rb0.x6) ∗
            ptsTo (base + 264#64) .full (leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 256 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "printf") (Ctx ∗ ctxVf) (printfSpec fmt ret32 vfStk P Q)
  snprintf_ok : ∀ {ctxVsn : SepProp} [SepPersistent ctxVsn]
      (s n fmt : BitVec 64) (ret32 : BitVec 32) (vsnStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp),
    (∀ rb0, let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vsnprintf") ctxVsn
        { stackNeed := vsnStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = n ∧ rb.x2 = fmt ∧ rb.x3 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-40)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-40)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsToUninit (base + 208#64) 8 ∗
            ptsTo (base + 216#64) .full (leBytes64 rb0.x3 ++ leBytes64 rb0.x4) ∗
            ptsTo (base + 232#64) .full (leBytes64 rb0.x5 ++ leBytes64 rb0.x6) ∗
            ptsTo (base + 248#64) .full (leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 240 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "snprintf") (Ctx ∗ ctxVsn) (snprintfSpec s n fmt ret32 vsnStk P Q)
  sprintf_ok : ∀ {ctxVs : SepProp} [SepPersistent ctxVs]
      (s fmt : BitVec 64) (ret32 : BitVec 32) (vsStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp),
    (∀ rb0, let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vsprintf") ctxVs
        { stackNeed := vsStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsTo (base + 208#64) .full (leBytes64 rb0.x2 ++ leBytes64 rb0.x3) ∗
            ptsTo (base + 224#64) .full (leBytes64 rb0.x4 ++ leBytes64 rb0.x5) ∗
            ptsTo (base + 240#64) .full (leBytes64 rb0.x6 ++ leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 240 ∗ Q }) →
    AbiCallOk onExit (pl.symAddr "sprintf") (Ctx ∗ ctxVs) (sprintfSpec s fmt ret32 vsStk P Q)

attribute [instance] PrintfWrappersIface.isPers

/-- Build `PrintfWrappersIface` from `PrintfWrappersPlacement`. -/
def mkPrintfWrappersIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : PrintfWrappersPlacement pl) : PrintfWrappersIface onExit pl where
  Ctx := printfWrappersCodeCtx pl
  vsprintf_ok s fmt ap apLo apHi dqAp ret32 vsnStk P Q hVsn := by
    obtain ⟨h1, _, _, _, _, _, hv1, _⟩ := hPl; rw [h1]
    exact AbiCallOk.mono_ctx (by unfold printfWrappersCodeCtx; sep_cancel)
      (vsprintf_atom_ok onExit pl s fmt ap apLo apHi dqAp ret32 vsnStk P Q hv1 hVsn)
  vsnprintf_pos_ok s n fmt ap b0 apLo apHi dqAp ret32 memStk vfStk P Q hMem hVf := by
    obtain ⟨_, h2, _, _, _, _, _, hv2, hv3, _⟩ := hPl; rw [h2]
    exact AbiCallOk.mono_ctx (by unfold printfWrappersCodeCtx; sep_cancel)
      (vsnprintf_pos_atom_ok onExit pl s n fmt ap b0 apLo apHi dqAp ret32 memStk vfStk P Q hv2 hv3 hMem hVf)
  fprintf_ok f fmt ret32 vfStk P Q hVf := by
    obtain ⟨_, _, h3, _, _, _, _, _, _, hv4, _⟩ := hPl; rw [h3]
    exact AbiCallOk.mono_ctx (by unfold printfWrappersCodeCtx; sep_cancel)
      (fprintf_atom_ok onExit pl f fmt ret32 vfStk P Q hv4 hVf)
  printf_ok fmt ret32 vfStk P Q hVf := by
    obtain ⟨_, _, _, h4, _, _, _, _, _, _, hv5, _⟩ := hPl; rw [h4]
    exact AbiCallOk.mono_ctx (by unfold printfWrappersCodeCtx; sep_cancel)
      (printf_atom_ok onExit pl fmt ret32 vfStk P Q hv5 hVf)
  snprintf_ok s n fmt ret32 vsnStk P Q hVsn := by
    obtain ⟨_, _, _, _, h5, _, _, _, _, _, _, hv6, _⟩ := hPl; rw [h5]
    exact AbiCallOk.mono_ctx (by unfold printfWrappersCodeCtx; sep_cancel)
      (snprintf_atom_ok onExit pl s n fmt ret32 vsnStk P Q hv6 hVsn)
  sprintf_ok s fmt ret32 vsStk P Q hVs := by
    obtain ⟨_, _, _, _, _, h6, _, _, _, _, _, _, hv7⟩ := hPl; rw [h6]
    exact AbiCallOk.mono_ctx (by unfold printfWrappersCodeCtx; sep_cancel)
      (sprintf_atom_ok onExit pl s fmt ret32 vsStk P Q hv7 hVs)

theorem mkPrintfWrappersIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : PrintfWrappersPlacement pl) :
    (mkPrintfWrappersIface onExit pl hPl).Ctx = printfWrappersCodeCtx pl := by rfl

@[fn_spec "vsprintf"]
theorem vsprintf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxVsn : SepProp} [SepPersistent ctxVsn]
    (s fmt ap : BitVec 64) (apLo apHi : List (BitVec 8)) (dqAp : Dfrac)
    (ret32 : BitVec 32) (vsnStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "vsprintf" = pl.atomAddr vsprintfAtom.id)
    (hv1 : pl.veneerAt vsprintfAtom.id 40 = none)
    (hVsn : ∀ apCopy, AbiCallOk onExit (pl.symAddr "vsnprintf") ctxVsn
      { stackNeed := vsnStk,
        pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = 0x7fffffff#64 ∧ rb.x2 = fmt ∧ rb.x3 = apCopy⌝ ∗
          ptsTo apCopy .full apLo ∗ ptsTo (apCopy + 16#64) .full apHi ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit apCopy 32 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "vsprintf")
      (CodeAtomLoaded vsprintfAtom pl ∗ ctxVsn)
      (vsprintfSpec s fmt ap apLo apHi dqAp ret32 vsnStk P Q) := by
  rw [hsym]; exact vsprintf_atom_ok onExit pl s fmt ap apLo apHi dqAp ret32 vsnStk P Q hv1 hVsn

@[fn_spec "vsnprintf"]
theorem vsnprintf_pos_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMem ctxVf : SepProp} [SepPersistent ctxMem] [SepPersistent ctxVf]
    (s n fmt ap : BitVec 64) (b0 : BitVec 8) (apLo apHi : List (BitVec 8)) (dqAp : Dfrac)
    (ret32 : BitVec 32) (memStk vfStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "vsnprintf" = pl.atomAddr vsnprintfAtom.id)
    (hv2 : pl.veneerAt vsnprintfAtom.id 68 = none)
    (hv3 : pl.veneerAt vsnprintfAtom.id 140 = none)
    (hMem : ∀ f, AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = 232#64⌝ ∗ ptsToUninit f 232,
        post := fun _ rb' => ⌜rb'.x0 = f⌝ ∗ ptsTo f .full (List.replicate 232 0#8) })
    (hVf : ∀ base,
      let f := base + 120#64
      let apCopy := base + 48#64
      let cookie := base + 104#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = apCopy⌝ ∗
            vsnprintfFilePtsTo (vsnprintfSnWriteAddr pl) f ∗
            ptsTo cookie .full (leBytes64 s ++ leBytes64 (n - 1#64)) ∗
            ptsTo apCopy .full apLo ∗ ptsTo (apCopy + 16#64) .full apHi ∗
            ptsToUninit (base + 80#64) 24 ∗ ptsTo s .full [0#8] ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗
            ptsToUninit (base + 48#64) 304 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "vsnprintf")
      (CodeAtomLoaded vsnprintfAtom pl ∗ ctxMem ∗ ctxVf)
      (vsnprintfPosSpec s n fmt ap b0 apLo apHi dqAp ret32 memStk vfStk P Q) := by
  rw [hsym]
  exact vsnprintf_pos_atom_ok onExit pl s n fmt ap b0 apLo apHi dqAp ret32 memStk vfStk P Q hv2 hv3 hMem hVf

@[fn_spec "fprintf"]
theorem fprintf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxVf : SepProp} [SepPersistent ctxVf]
    (f fmt : BitVec 64) (ret32 : BitVec 32) (vfStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp)
    (hsym : pl.symAddr "fprintf" = pl.atomAddr fprintfAtom.id)
    (hv4 : pl.veneerAt fprintfAtom.id 100 = none)
    (hVf : ∀ rb0, let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsTo (base + 208#64) .full (leBytes64 rb0.x2 ++ leBytes64 rb0.x3) ∗
            ptsTo (base + 224#64) .full (leBytes64 rb0.x4 ++ leBytes64 rb0.x5) ∗
            ptsTo (base + 240#64) .full (leBytes64 rb0.x6 ++ leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 240 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "fprintf")
      (CodeAtomLoaded fprintfAtom pl ∗ ctxVf) (fprintfSpec f fmt ret32 vfStk P Q) := by
  rw [hsym]; exact fprintf_atom_ok onExit pl f fmt ret32 vfStk P Q hv4 hVf

@[fn_spec "printf"]
theorem printf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxVf : SepProp} [SepPersistent ctxVf]
    (fmt : BitVec 64) (ret32 : BitVec 32) (vfStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp)
    (hsym : pl.symAddr "printf" = pl.atomAddr printfAtom.id)
    (hv5 : pl.veneerAt printfAtom.id 120 = none)
    (hVf : ∀ rb0, let base := rb0.sp - 272#64
      AbiCallOk onExit (pl.symAddr "vfprintf") ctxVf
        { stackNeed := vfStk,
          pre := fun rb => ⌜rb.x0 = pl.symAddr "__stdout_FILE" ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-56)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-56)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsToUninit (base + 208#64) 8 ∗
            ptsTo (base + 216#64) .full (leBytes64 rb0.x1 ++ leBytes64 rb0.x2) ∗
            ptsTo (base + 232#64) .full (leBytes64 rb0.x3 ++ leBytes64 rb0.x4) ∗
            ptsTo (base + 248#64) .full (leBytes64 rb0.x5 ++ leBytes64 rb0.x6) ∗
            ptsTo (base + 264#64) .full (leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 256 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "printf")
      (CodeAtomLoaded printfAtom pl ∗ ctxVf) (printfSpec fmt ret32 vfStk P Q) := by
  rw [hsym]; exact printf_atom_ok onExit pl fmt ret32 vfStk P Q hv5 hVf

@[fn_spec "snprintf"]
theorem snprintf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxVsn : SepProp} [SepPersistent ctxVsn]
    (s n fmt : BitVec 64) (ret32 : BitVec 32) (vsnStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp)
    (hsym : pl.symAddr "snprintf" = pl.atomAddr snprintfAtom.id)
    (hv6 : pl.veneerAt snprintfAtom.id 100 = none)
    (hVsn : ∀ rb0, let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vsnprintf") ctxVsn
        { stackNeed := vsnStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = n ∧ rb.x2 = fmt ∧ rb.x3 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-40)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-40)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsToUninit (base + 208#64) 8 ∗
            ptsTo (base + 216#64) .full (leBytes64 rb0.x3 ++ leBytes64 rb0.x4) ∗
            ptsTo (base + 232#64) .full (leBytes64 rb0.x5 ++ leBytes64 rb0.x6) ∗
            ptsTo (base + 248#64) .full (leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 240 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "snprintf")
      (CodeAtomLoaded snprintfAtom pl ∗ ctxVsn) (snprintfSpec s n fmt ret32 vsnStk P Q) := by
  rw [hsym]; exact snprintf_atom_ok onExit pl s n fmt ret32 vsnStk P Q hv6 hVsn

@[fn_spec "sprintf"]
theorem sprintf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxVs : SepProp} [SepPersistent ctxVs]
    (s fmt : BitVec 64) (ret32 : BitVec 32) (vsStk : Nat) (P : MachineRegs → SepProp) (Q : SepProp)
    (hsym : pl.symAddr "sprintf" = pl.atomAddr sprintfAtom.id)
    (hv7 : pl.veneerAt sprintfAtom.id 100 = none)
    (hVs : ∀ rb0, let base := rb0.sp - 256#64
      AbiCallOk onExit (pl.symAddr "vsprintf") ctxVs
        { stackNeed := vsStk,
          pre := fun rb => ⌜rb.x0 = s ∧ rb.x1 = fmt ∧ rb.x2 = base + 16#64⌝ ∗
            aarch64VaListPtsTo (base + 16#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VaListPtsTo (base + 48#64) .full rb0.sp rb0.sp (base + 208#64) (BitVec.ofInt 32 (-48)) (BitVec.ofInt 32 (-128)) ∗
            aarch64VrSavePtsTo (base + 80#64) rb0 ∗
            ptsTo (base + 208#64) .full (leBytes64 rb0.x2 ++ leBytes64 rb0.x3) ∗
            ptsTo (base + 224#64) .full (leBytes64 rb0.x4 ++ leBytes64 rb0.x5) ∗
            ptsTo (base + 240#64) .full (leBytes64 rb0.x6 ++ leBytes64 rb0.x7) ∗ P rb0,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = ret32⌝ ∗ ptsToUninit (base + 16#64) 240 ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "sprintf")
      (CodeAtomLoaded sprintfAtom pl ∗ ctxVs) (sprintfSpec s fmt ret32 vsStk P Q) := by
  rw [hsym]; exact sprintf_atom_ok onExit pl s fmt ret32 vsStk P Q hv7 hVs

end

end VerifiedLibraries.MuslRust
