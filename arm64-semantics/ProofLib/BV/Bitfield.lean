/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.BitVecOps
public import ProofLib.BV.Norm
public meta import Lean
public meta import AsmCore.Pure.BitVecOps
public meta import ProofLib.BV.Norm

/-!
# Symbolic `AsmCore.evalBitfield` Reductions & O(1) Simproc (`ProofLib.BV.Bitfield`)

- **Layer / Role**: Untrusted bitvector proof automation (`ProofLib:Proof`, zero extra axioms).
- **Purpose**:
  - General symbolic reduction theorems for `AsmCore.evalBitfield` at `.W64` and `.W32` across all
    three opcodes (`.UBFM` `LSR`/`LSL`/`UBFX`/`UBFIZ`, `.SBFM` `ASR`/`SBFX`/`SBFIZ`/`SXTB`/
    `SXTH`/`SXTW`, and `.BFM` `immr ≤ imms` / `imms < immr`).
  - `UBFM` and `SBFM` reductions target pure `setWidth`/`signExtend`/shift expressions without
    bitwise masking so `bv_addr` and `bv_omega` discharge extracted/shifted/sign-extended fields
    directly without falling into bitwise tiers.
  - `bvEvalBitfieldSimproc`: fast O(1) `MetaM` simproc registered on `@[bv_norm]` that dispatches
    concrete `(w, op, immr, imms)` applications directly to the matching symbolic theorem without
    unfolding `AsmCore.evalBitfield`.
-/

set_option autoImplicit false

public section

namespace AtomSep.BV

open AsmCore

private theorem shiftLeft_one_eq_two_pow (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem ubfm_beq_ubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
private theorem ubfm_beq_sbfm : (BitfieldOp.UBFM == BitfieldOp.SBFM) = false := rfl
private theorem sbfm_beq_ubfm : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
private theorem sbfm_beq_sbfm : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl
private theorem bfm_beq_ubfm : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := rfl
private theorem bfm_beq_sbfm : (BitfieldOp.BFM == BitfieldOp.SBFM) = false := rfl

private theorem allOnes64_getLsbD (i : Nat) (hi : i < 64) :
    (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true := by
  have h : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [h, BitVec.getLsbD_allOnes, decide_eq_true hi]

private theorem w64_mask_getLsbD (len i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ len - 1)).getLsbD i = decide (i < len) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow_sub_one]

private theorem w32_mask_getLsbD (len i : Nat) (hi : i < 32) :
    (BitVec.ofNat 32 (2 ^ len - 1)).getLsbD i = decide (i < len) := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and, Nat.testBit_two_pow_sub_one]

/-! ## 1. Modulo Normalization for `immr` / `imms` -/

/-- Normalize `immr` and `imms` modulo `64` for `.W64` `evalBitfield`. -/
theorem evalBitfield_W64_mod (op : AsmCore.BitfieldOp) (dst src : BitVec 64) (immr imms : Nat) :
    AsmCore.evalBitfield .W64 op dst src immr imms =
      AsmCore.evalBitfield .W64 op dst src (immr % 64) (imms % 64) := by
  unfold AsmCore.evalBitfield
  simp only [Nat.mod_mod]

/-- Normalize `immr` and `imms` modulo `32` for `.W32` `evalBitfield`. -/
theorem evalBitfield_W32_mod (op : AsmCore.BitfieldOp) (dst src : BitVec 64) (immr imms : Nat) :
    AsmCore.evalBitfield .W32 op dst src immr imms =
      AsmCore.evalBitfield .W32 op dst src (immr % 32) (imms % 32) := by
  unfold AsmCore.evalBitfield
  simp only [Nat.mod_mod]

/-- Reduce `.W64` `evalBitfield` immediates to canonical values `< 64`. -/
theorem evalBitfield_W64_reduce_imms (op : AsmCore.BitfieldOp) (dst src : BitVec 64)
    (immr imms r s : Nat) (hr : immr % 64 = r) (hs : imms % 64 = s) :
    AsmCore.evalBitfield .W64 op dst src immr imms = AsmCore.evalBitfield .W64 op dst src r s := by
  have hr' : r % 64 = r := by rw [← hr]; exact Nat.mod_mod _ _
  have hs' : s % 64 = s := by rw [← hs]; exact Nat.mod_mod _ _
  rw [evalBitfield_W64_mod, hr, hs, evalBitfield_W64_mod, hr', hs']

/-- Reduce `.W32` `evalBitfield` immediates to canonical values `< 32`. -/
theorem evalBitfield_W32_reduce_imms (op : AsmCore.BitfieldOp) (dst src : BitVec 64)
    (immr imms r s : Nat) (hr : immr % 32 = r) (hs : imms % 32 = s) :
    AsmCore.evalBitfield .W32 op dst src immr imms = AsmCore.evalBitfield .W32 op dst src r s := by
  have hr' : r % 32 = r := by rw [← hr]; exact Nat.mod_mod _ _
  have hs' : s % 32 = s := by rw [← hs]; exact Nat.mod_mod _ _
  rw [evalBitfield_W32_mod, hr, hs, evalBitfield_W32_mod, hr', hs']

/-! ## 2. 64-Bit (`.W64`) `UBFM` Reductions (`LSR`, `LSL`, `UBFX`, `UBFIZ`) -/

/-- `.W64` `UBFM` (`ubfm64`) with `imms = 63` (`LSR`): `src >>> immr`. -/
theorem evalBitfield_W64_UBFM_lsr (dst src : BitVec 64) (immr : Nat) (hr : immr < 64) :
    AsmCore.evalBitfield .W64 .UBFM dst src immr 63 = src >>> immr := by
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, Nat.mod_eq_of_lt hr, show 63 % 64 = 63 by decide,
    show (63 + 1 == 64) = true by decide, Bool.and_self, ↓reduceIte]

/-- `.W64` `UBFM` (`ubfm64`) with `imms + 1 = immr` (`LSL`): `src <<< (64 - immr)`. -/
theorem evalBitfield_W64_UBFM_lsl (dst src : BitVec 64) (immr imms shift : Nat)
    (hr : immr < 64) (hs : imms + 1 = immr) (hsh : 64 - immr = shift) :
    AsmCore.evalBitfield .W64 .UBFM dst src immr imms = src <<< shift := by
  have himms : imms < 64 := by omega
  have hne : (imms + 1 == 64) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hgt : immr > imms := by omega
  have heq : (imms + 1 == immr) = true := beq_iff_eq.mpr hs
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, ubfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne, hgt, decide_true, heq, Bool.and_false, 
    Bool.true_and, Bool.false_eq_true, ↓reduceIte, hsh]

/-- `.W64` `UBFM` (`ubfm64`) with `immr ≤ imms < 63` (`UBFX`): `((src >>> immr).setWidth len).setWidth 64`. -/
theorem evalBitfield_W64_UBFM_ubfx (dst src : BitVec 64) (immr imms len : Nat)
    (hle : immr ≤ imms) (hs : imms < 63) (hlen : imms - immr + 1 = len) :
    AsmCore.evalBitfield .W64 .UBFM dst src immr imms =
      ((src >>> immr).setWidth len).setWidth 64 := by
  have hr : immr < 64 := by omega
  have himms : imms < 64 := by omega
  have hne64 : (imms + 1 == 64) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hngt : ¬ (immr > imms) := by omega
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, ubfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne64, hngt, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hle, hlen, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, w64_mask_getLsbD len i hi,
    hi, decide_true, Bool.true_and, Bool.and_comm]

/-- `.W64` `UBFM` (`ubfm64`) with `immr = 0`, `imms < 63` (`UXTB`/`UXTH`/`UXTW`/low-bit mask): `(src.setWidth len).setWidth 64`. -/
theorem evalBitfield_W64_UBFM_ubfx_zero (dst src : BitVec 64) (imms len : Nat)
    (hs : imms < 63) (hlen : imms + 1 = len) :
    AsmCore.evalBitfield .W64 .UBFM dst src 0 imms = (src.setWidth len).setWidth 64 := by
  rw [evalBitfield_W64_UBFM_ubfx dst src 0 imms len (Nat.zero_le _) hs (by omega),
    BitVec.ushiftRight_zero]

/-- `.W64` `UBFM` (`ubfm64`) with `imms < immr`, `imms + 1 ≠ immr` (`UBFIZ`): `((src.setWidth len).setWidth 64) <<< pos`. -/
theorem evalBitfield_W64_UBFM_ubfiz (dst src : BitVec 64) (immr imms len pos : Nat)
    (hlt : imms < immr) (hr : immr < 64) (hne : imms + 1 ≠ immr)
    (hlen : imms + 1 = len) (hpos : 64 - immr = pos) :
    AsmCore.evalBitfield .W64 .UBFM dst src immr imms =
      ((src.setWidth len).setWidth 64) <<< pos := by
  subst hlen; subst hpos
  have himms : imms < 64 := by omega
  have hne64 : (imms + 1 == 64) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hneR : (imms + 1 == immr) = false := beq_eq_false_iff_ne.mpr hne
  have hnge : ¬ (imms ≥ immr) := by omega
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, ubfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne64, hneR, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hnge, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases hpi : 64 - immr ≤ i
  · have hsub : i - (64 - immr) < 64 := by omega
    rw [w64_mask_getLsbD (imms + 1) (i - (64 - immr)) hsub]
    simp [show ¬ (i < 64 - immr) by omega, hsub, Bool.and_comm]
  · simp [show i < 64 - immr by omega]

/-! ## 3. 64-Bit (`.W64`) `SBFM` Reductions (`ASR`, `SBFX`, `SXTB`/`SXTH`/`SXTW`, `SBFIZ`) -/

/-- `.W64` `SBFM` (`sbfm64`) with `imms = 63` (`ASR`): `src.sshiftRight immr`. -/
theorem evalBitfield_W64_SBFM_asr (dst src : BitVec 64) (immr : Nat) (hr : immr < 64) :
    AsmCore.evalBitfield .W64 .SBFM dst src immr 63 = src.sshiftRight immr := by
  unfold AsmCore.evalBitfield
  simp only [sbfm_beq_ubfm, sbfm_beq_sbfm, Nat.mod_eq_of_lt hr, show 63 % 64 = 63 by decide,
    show (63 + 1 == 64) = true by decide, Bool.false_and, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]

/-- `.W64` `SBFM` (`sbfm64`) with `immr ≤ imms < 63` (`SBFX`): `((src >>> immr).setWidth len).signExtend 64`. -/
theorem evalBitfield_W64_SBFM_sbfx (dst src : BitVec 64) (immr imms len : Nat)
    (hle : immr ≤ imms) (hs : imms < 63) (hlen : imms - immr + 1 = len) :
    AsmCore.evalBitfield .W64 .SBFM dst src immr imms =
      ((src >>> immr).setWidth len).signExtend 64 := by
  have hr : immr < 64 := by omega
  have himms : imms < 64 := by omega
  have hne64 : (imms + 1 == 64) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold AsmCore.evalBitfield
  simp only [sbfm_beq_ubfm, sbfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne64, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hle, hlen, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, w64_mask_getLsbD len i hi,
    hi, decide_true, Bool.true_and]
  by_cases hil : i < len
  · simp [hil]
  · have hmsb : ((src >>> immr).setWidth len).msb = src.getLsbD imms := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      have h1 : len - 1 < len := by omega
      have h2 : immr + (len - 1) = imms := by omega
      simp [h1, h2]
    rw [hmsb]
    cases hb : src.getLsbD imms
    · simp [hil, hi]
    · simp only [hil, decide_false, Bool.and_false, Bool.false_or, Bool.not_false,
        Bool.and_true, ↓reduceIte, allOnes64_getLsbD i hi]

/-- `.W64` `SBFM` (`sbfm64`) with `immr = 0`, `imms < 63`: `(src.setWidth len).signExtend 64`. -/
theorem evalBitfield_W64_SBFM_sbfx_zero (dst src : BitVec 64) (imms len : Nat)
    (hs : imms < 63) (hlen : imms + 1 = len) :
    AsmCore.evalBitfield .W64 .SBFM dst src 0 imms = (src.setWidth len).signExtend 64 := by
  rw [evalBitfield_W64_SBFM_sbfx dst src 0 imms len (Nat.zero_le _) hs (by omega),
    BitVec.ushiftRight_zero]

/-- `.W64` `SXTB` (`SBFM 0 7`, `sbfm64`): `(src.setWidth 8).signExtend 64`. -/
theorem evalBitfield_W64_SBFM_sxtb (dst src : BitVec 64) :
    AsmCore.evalBitfield .W64 .SBFM dst src 0 7 = (src.setWidth 8).signExtend 64 :=
  evalBitfield_W64_SBFM_sbfx_zero dst src 7 8 (by decide) rfl

/-- `.W64` `SXTH` (`SBFM 0 15`, `sbfm64`): `(src.setWidth 16).signExtend 64`. -/
theorem evalBitfield_W64_SBFM_sxth (dst src : BitVec 64) :
    AsmCore.evalBitfield .W64 .SBFM dst src 0 15 = (src.setWidth 16).signExtend 64 :=
  evalBitfield_W64_SBFM_sbfx_zero dst src 15 16 (by decide) rfl

/-- `.W64` `SXTW` (`SBFM 0 31`, `sbfm64`): `(src.setWidth 32).signExtend 64`. -/
theorem evalBitfield_W64_SBFM_sxtw (dst src : BitVec 64) :
    AsmCore.evalBitfield .W64 .SBFM dst src 0 31 = (src.setWidth 32).signExtend 64 :=
  evalBitfield_W64_SBFM_sbfx_zero dst src 31 32 (by decide) rfl

/-- `.W64` `SBFM` (`sbfm64`) with `imms < immr` (`SBFIZ`): `((src.setWidth len).signExtend 64) <<< pos`. -/
theorem evalBitfield_W64_SBFM_sbfiz (dst src : BitVec 64) (immr imms len pos : Nat)
    (hlt : imms < immr) (hr : immr < 64) (hlen : imms + 1 = len) (hpos : 64 - immr = pos) :
    AsmCore.evalBitfield .W64 .SBFM dst src immr imms =
      ((src.setWidth len).signExtend 64) <<< pos := by
  subst hlen; subst hpos
  have himms : imms < 64 := by omega
  have hne64 : (imms + 1 == 64) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hnge : ¬ (imms ≥ immr) := by omega
  unfold AsmCore.evalBitfield
  simp only [sbfm_beq_ubfm, sbfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne64, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hnge, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hge : 64 - immr + (imms + 1) ≥ 64
  · simp only [hge, ↓reduceIte, BitVec.getLsbD_zero, Bool.and_false, Bool.or_false]
    by_cases hpi : 64 - immr ≤ i
    · have hsub : i - (64 - immr) < 64 := by omega
      have hsubL : i - (64 - immr) < imms + 1 := by omega
      rw [w64_mask_getLsbD (imms + 1) (i - (64 - immr)) hsub]
      simp [show ¬ (i < 64 - immr) by omega, hsub, hsubL]
    · simp [show i < 64 - immr by omega]
  · simp only [hge, ↓reduceIte, BitVec.getLsbD_not, w64_mask_getLsbD (64 - immr + (imms + 1)) i hi,
      hi, decide_true, Bool.true_and]
    by_cases hpi : 64 - immr ≤ i
    · have hsub : i - (64 - immr) < 64 := by omega
      rw [w64_mask_getLsbD (imms + 1) (i - (64 - immr)) hsub]
      by_cases hsubL : i - (64 - immr) < imms + 1
      · have hltPL : i < 64 - immr + (imms + 1) := by omega
        simp [show ¬ (i < 64 - immr) by omega, hltPL, hsub, hsubL]
      · have hnltPL : ¬ (i < 64 - immr + (imms + 1)) := by omega
        have hmsb : (src.setWidth (imms + 1)).msb = src.getLsbD imms := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
          simp
        rw [hmsb]
        cases hb : src.getLsbD imms
        · simp [show ¬ (i < 64 - immr) by omega, hnltPL, hsub, hsubL]
        · simp only [show ¬ (i < 64 - immr) by omega, hnltPL, hsub, hsubL, decide_true, decide_false,
            Bool.not_false, Bool.and_false, Bool.false_or, Bool.and_true,
            ↓reduceIte, allOnes64_getLsbD i hi]
    · have hltPL : i < 64 - immr + (imms + 1) := by omega
      simp [show i < 64 - immr by omega, hltPL]

/-! ## 4. 64-Bit (`.W64`) `BFM` Reductions -/

/-- `.W64` `BFM` (`bfm64`) with `immr ≤ imms`: `(dst &&& ~~~mask) ||| ((src >>> immr) &&& mask)`. -/
theorem evalBitfield_W64_BFM_ge (dst src : BitVec 64) (immr imms mask : Nat)
    (hle : immr ≤ imms) (hs : imms < 64) (hmask : 2 ^ (imms - immr + 1) - 1 = mask) :
    AsmCore.evalBitfield .W64 .BFM dst src immr imms =
      (dst &&& ~~~(BitVec.ofNat 64 mask)) ||| ((src >>> immr) &&& BitVec.ofNat 64 mask) := by
  have hr : immr < 64 := by omega
  unfold AsmCore.evalBitfield
  simp only [bfm_beq_ubfm, bfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hle, shiftLeft_one_eq_two_pow, hmask]

/-- `.W64` `BFM` (`bfm64`) with `imms < immr`: `(dst &&& ~~~(mask <<< pos)) ||| ((src &&& mask) <<< pos)`. -/
theorem evalBitfield_W64_BFM_lt (dst src : BitVec 64) (immr imms pos mask : Nat)
    (hlt : imms < immr) (hr : immr < 64) (hpos : 64 - immr = pos)
    (hmask : 2 ^ (imms + 1) - 1 = mask) :
    AsmCore.evalBitfield .W64 .BFM dst src immr imms =
      (dst &&& ~~~(BitVec.ofNat 64 mask <<< pos)) ||| ((src &&& BitVec.ofNat 64 mask) <<< pos) := by
  have hs : imms < 64 := by omega
  have hnge : ¬ (imms ≥ immr) := by omega
  unfold AsmCore.evalBitfield
  simp only [bfm_beq_ubfm, bfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnge, shiftLeft_one_eq_two_pow, hpos, hmask]

/-! ## 5. 32-Bit (`.W32`) `UBFM` Reductions (`LSR`, `LSL`, `UBFX`, `UBFIZ`) -/

/-- `.W32` `UBFM` (`ubfm32`) with `imms = 31` (`LSR`): `((src.setWidth 32) >>> immr).setWidth 64`. -/
theorem evalBitfield_W32_UBFM_lsr (dst src : BitVec 64) (immr : Nat) (hr : immr < 32) :
    AsmCore.evalBitfield .W32 .UBFM dst src immr 31 =
      ((src.setWidth 32) >>> immr).setWidth 64 := by
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, Nat.mod_eq_of_lt hr, show 31 % 32 = 31 by decide,
    show (31 + 1 == 32) = true by decide, Bool.and_self, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, 
    BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hsum : immr + i < 32
    · simp [h32, hsum, show immr + i < 64 by omega]
    · simp [h32, hsum]
  · have hni : ¬ immr + i < 32 := by omega
    simp [h32, hni]

/-- `.W32` `UBFM` (`ubfm32`) with `imms + 1 = immr` (`LSL`): `((src.setWidth 32) <<< shift).setWidth 64`. -/
theorem evalBitfield_W32_UBFM_lsl (dst src : BitVec 64) (immr imms shift : Nat)
    (hr : immr < 32) (hs : imms + 1 = immr) (hsh : 32 - immr = shift) :
    AsmCore.evalBitfield .W32 .UBFM dst src immr imms =
      ((src.setWidth 32) <<< shift).setWidth 64 := by
  have himms : imms < 32 := by omega
  have hne32 : (imms + 1 == 32) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hgt : immr > imms := by omega
  have heq : (imms + 1 == immr) = true := beq_iff_eq.mpr hs
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, ubfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne32, hgt, decide_true, heq, Bool.and_false, 
    Bool.true_and, Bool.false_eq_true, ↓reduceIte, hsh]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hlt : i < shift
    · simp [h32, hlt]
    · simp [h32, hlt, show i - shift < 32 by omega, show i - shift < 64 by omega]
  · simp [h32]

/-- `.W32` `UBFM` (`ubfm32`) with `immr ≤ imms < 31` (`UBFX`): `(((src.setWidth 32) >>> immr).setWidth len).setWidth 64`. -/
theorem evalBitfield_W32_UBFM_ubfx (dst src : BitVec 64) (immr imms len : Nat)
    (hle : immr ≤ imms) (hs : imms < 31) (hlen : imms - immr + 1 = len) :
    AsmCore.evalBitfield .W32 .UBFM dst src immr imms =
      (((src.setWidth 32) >>> immr).setWidth len).setWidth 64 := by
  have hr : immr < 32 := by omega
  have himms : imms < 32 := by omega
  have hne32 : (imms + 1 == 32) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hngt : ¬ (immr > imms) := by omega
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, ubfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne32, hngt, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, hle, hlen, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, 
    BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    w64_mask_getLsbD len i hi, hi, decide_true, Bool.true_and]
  by_cases hil : i < len
  · have h32 : i < 32 := by omega
    have hsum32 : immr + i < 32 := by omega
    have hsum64 : immr + i < 64 := by omega
    simp [hil, h32, hsum32, hsum64]
  · simp [hil]

/-- `.W32` `UBFM` (`ubfm32`) with `immr = 0`, `imms < 31`: `(src.setWidth len).setWidth 64`. -/
theorem evalBitfield_W32_UBFM_ubfx_zero (dst src : BitVec 64) (imms len : Nat)
    (hs : imms < 31) (hlen : imms + 1 = len) :
    AsmCore.evalBitfield .W32 .UBFM dst src 0 imms = (src.setWidth len).setWidth 64 := by
  rw [evalBitfield_W32_UBFM_ubfx dst src 0 imms len (Nat.zero_le _) hs (by omega),
    BitVec.ushiftRight_zero, BitVec.setWidth_setWidth_of_le src (show len ≤ 32 by omega)]

/-- `.W32` `UBFM` (`ubfm32`) with `imms < immr`, `imms + 1 ≠ immr` (`UBFIZ`): `(((src.setWidth len).setWidth 32) <<< pos).setWidth 64`. -/
theorem evalBitfield_W32_UBFM_ubfiz (dst src : BitVec 64) (immr imms len pos : Nat)
    (hlt : imms < immr) (hr : immr < 32) (hne : imms + 1 ≠ immr)
    (hlen : imms + 1 = len) (hpos : 32 - immr = pos) :
    AsmCore.evalBitfield .W32 .UBFM dst src immr imms =
      (((src.setWidth len).setWidth 32) <<< pos).setWidth 64 := by
  subst hlen; subst hpos
  have himms : imms < 32 := by omega
  have hne32 : (imms + 1 == 32) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hneR : (imms + 1 == immr) = false := beq_eq_false_iff_ne.mpr hne
  have hnge : ¬ (imms ≥ immr) := by omega
  unfold AsmCore.evalBitfield
  simp only [ubfm_beq_ubfm, ubfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne32, hneR, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hnge, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hpi : 32 - immr ≤ i
    · have hsub32 : i - (32 - immr) < 32 := by omega
      have hsub64 : i - (32 - immr) < 64 := by omega
      rw [w64_mask_getLsbD (imms + 1) (i - (32 - immr)) hsub64]
      simp [h32, show ¬ (i < 32 - immr) by omega, hsub32, hsub64, Bool.and_comm]
    · simp [h32, show i < 32 - immr by omega]
  · simp [h32]

/-! ## 6. 32-Bit (`.W32`) `SBFM` Reductions (`ASR`, `SBFX`, `SXTB`/`SXTH`, `SBFIZ`) -/

/-- `.W32` `SBFM` (`sbfm32`) with `imms = 31` (`ASR`): `((src.setWidth 32).sshiftRight immr).setWidth 64`. -/
theorem evalBitfield_W32_SBFM_asr (dst src : BitVec 64) (immr : Nat) (hr : immr < 32) :
    AsmCore.evalBitfield .W32 .SBFM dst src immr 31 =
      ((src.setWidth 32).sshiftRight immr).setWidth 64 := by
  unfold AsmCore.evalBitfield
  simp only [sbfm_beq_ubfm, sbfm_beq_sbfm, Nat.mod_eq_of_lt hr, show 31 % 32 = 31 by decide,
    show (31 + 1 == 32) = true by decide, Bool.false_and, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend_eq_setWidth]

/-- `.W32` `SBFM` (`sbfm32`) with `immr ≤ imms < 31` (`SBFX`): `((((src.setWidth 32) >>> immr).setWidth len).signExtend 32).setWidth 64`. -/
theorem evalBitfield_W32_SBFM_sbfx (dst src : BitVec 64) (immr imms len : Nat)
    (hle : immr ≤ imms) (hs : imms < 31) (hlen : imms - immr + 1 = len) :
    AsmCore.evalBitfield .W32 .SBFM dst src immr imms =
      ((((src.setWidth 32) >>> immr).setWidth len).signExtend 32).setWidth 64 := by
  have hr : immr < 32 := by omega
  have himms : imms < 32 := by omega
  have hne32 : (imms + 1 == 32) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold AsmCore.evalBitfield
  simp only [sbfm_beq_ubfm, sbfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne32, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hle, hlen, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, 
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend,
    w64_mask_getLsbD len i hi, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hil : i < len
    · have hsum32 : immr + i < 32 := by omega
      have hsum64 : immr + i < 64 := by omega
      simp [h32, hil, hsum32, hsum64]
    · have hsign : ((src.setWidth 32).setWidth 64).getLsbD imms = src.getLsbD imms := by
        simp [himms, show imms < 64 by omega]
      have hmsb : (((src.setWidth 32) >>> immr).setWidth len).msb = src.getLsbD imms := by
        rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
          BitVec.getLsbD_setWidth]
        have h1 : len - 1 < len := by omega
        have h2 : immr + (len - 1) = imms := by omega
        simp [h1, h2, himms]
      rw [hmsb]
      cases hb : src.getLsbD imms
      · simp [h32, hil, himms, show imms < 64 by omega]
      · simp only [h32, hil, himms, show imms < 64 by omega, decide_true, decide_false,
          Bool.and_false, Bool.false_or, Bool.not_false, Bool.and_true,
          ↓reduceIte, allOnes64_getLsbD i hi]
  · have hni : ¬ immr + i < 32 := by omega
    simp [h32, hni]

/-- `.W32` `SBFM` (`sbfm32`) with `immr = 0`, `imms < 31`: `((src.setWidth len).signExtend 32).setWidth 64`. -/
theorem evalBitfield_W32_SBFM_sbfx_zero (dst src : BitVec 64) (imms len : Nat)
    (hs : imms < 31) (hlen : imms + 1 = len) :
    AsmCore.evalBitfield .W32 .SBFM dst src 0 imms =
      ((src.setWidth len).signExtend 32).setWidth 64 := by
  rw [evalBitfield_W32_SBFM_sbfx dst src 0 imms len (Nat.zero_le _) hs (by omega),
    BitVec.ushiftRight_zero, BitVec.setWidth_setWidth_of_le _ (by omega)]

/-- `.W32` `SXTB` (`SBFM 0 7`, `sbfm32`): `((src.setWidth 8).signExtend 32).setWidth 64`. -/
theorem evalBitfield_W32_SBFM_sxtb (dst src : BitVec 64) :
    AsmCore.evalBitfield .W32 .SBFM dst src 0 7 = ((src.setWidth 8).signExtend 32).setWidth 64 :=
  evalBitfield_W32_SBFM_sbfx_zero dst src 7 8 (by decide) rfl

/-- `.W32` `SXTH` (`SBFM 0 15`, `sbfm32`): `((src.setWidth 16).signExtend 32).setWidth 64`. -/
theorem evalBitfield_W32_SBFM_sxth (dst src : BitVec 64) :
    AsmCore.evalBitfield .W32 .SBFM dst src 0 15 = ((src.setWidth 16).signExtend 32).setWidth 64 :=
  evalBitfield_W32_SBFM_sbfx_zero dst src 15 16 (by decide) rfl

/-- `.W32` `SBFM` (`sbfm32`) with `imms < immr` (`SBFIZ`): `(((src.setWidth len).signExtend 32) <<< pos).setWidth 64`. -/
theorem evalBitfield_W32_SBFM_sbfiz (dst src : BitVec 64) (immr imms len pos : Nat)
    (hlt : imms < immr) (hr : immr < 32) (hlen : imms + 1 = len) (hpos : 32 - immr = pos) :
    AsmCore.evalBitfield .W32 .SBFM dst src immr imms =
      (((src.setWidth len).signExtend 32) <<< pos).setWidth 64 := by
  subst hlen; subst hpos
  have himms : imms < 32 := by omega
  have hne32 : (imms + 1 == 32) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hnge : ¬ (imms ≥ immr) := by omega
  have hpl64 : ¬ (32 - immr + (imms + 1) ≥ 64) := by omega
  unfold AsmCore.evalBitfield
  simp only [sbfm_beq_ubfm, sbfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt himms,
    hne32, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hnge, hpl64, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
    w64_mask_getLsbD (32 - immr + (imms + 1)) i hi, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hpi : 32 - immr ≤ i
    · have hsub32 : i - (32 - immr) < 32 := by omega
      have hsub64 : i - (32 - immr) < 64 := by omega
      rw [w64_mask_getLsbD (imms + 1) (i - (32 - immr)) hsub64]
      by_cases hsubL : i - (32 - immr) < imms + 1
      · have hltPL : i < 32 - immr + (imms + 1) := by omega
        simp [h32, show ¬ (i < 32 - immr) by omega, hltPL, hsub32, hsub64, hsubL]
      · have hnltPL : ¬ (i < 32 - immr + (imms + 1)) := by omega
        have hsign : ((src.setWidth 32).setWidth 64).getLsbD imms = src.getLsbD imms := by
          simp [himms, show imms < 64 by omega]
        have hmsb : (src.setWidth (imms + 1)).msb = src.getLsbD imms := by
          rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
          simp
        rw [hmsb]
        cases hb : src.getLsbD imms
        · simp [h32, show ¬ (i < 32 - immr) by omega, hnltPL, hsub32, hsubL, himms, show imms < 64 by omega]
        · simp only [h32, show ¬ (i < 32 - immr) by omega, hnltPL, hsub32, hsubL, himms,
            show imms < 64 by omega, decide_true, decide_false, Bool.true_and, Bool.and_false,
            Bool.false_or, Bool.not_false, Bool.and_true, ↓reduceIte, allOnes64_getLsbD i hi]
    · have hltPL : i < 32 - immr + (imms + 1) := by omega
      simp [h32, show i < 32 - immr by omega, hltPL]
  · simp [h32]

/-! ## 7. 32-Bit (`.W32`) `BFM` Reductions -/

/-- `.W32` `BFM` (`bfm32`) with `immr ≤ imms`: `(((dst.setWidth 32) &&& ~~~mask) ||| (((src.setWidth 32) >>> immr) &&& mask)).setWidth 64`. -/
theorem evalBitfield_W32_BFM_ge (dst src : BitVec 64) (immr imms mask : Nat)
    (hle : immr ≤ imms) (hs : imms < 32) (hmask : 2 ^ (imms - immr + 1) - 1 = mask) :
    AsmCore.evalBitfield .W32 .BFM dst src immr imms =
      (((dst.setWidth 32) &&& ~~~(BitVec.ofNat 32 mask)) |||
        (((src.setWidth 32) >>> immr) &&& BitVec.ofNat 32 mask)).setWidth 64 := by
  have hr : immr < 32 := by omega
  unfold AsmCore.evalBitfield
  simp only [bfm_beq_ubfm, bfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hle, shiftLeft_one_eq_two_pow]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, 
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ushiftRight, w64_mask_getLsbD (imms - immr + 1) i hi,
    hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · rw [← hmask, w32_mask_getLsbD (imms - immr + 1) i h32]
    by_cases hlen : i < imms - immr + 1
    · have hsum32 : immr + i < 32 := by omega
      have hsum64 : immr + i < 64 := by omega
      simp [h32, hlen, hsum32, hsum64]
    · simp [h32, hlen]
  · have hni : ¬ immr + i < 32 := by omega
    simp [h32, hni]

/-- `.W32` `BFM` (`bfm32`) with `imms < immr`: `(((dst.setWidth 32) &&& ~~~(mask <<< pos)) ||| (((src.setWidth 32) &&& mask) <<< pos)).setWidth 64`. -/
theorem evalBitfield_W32_BFM_lt (dst src : BitVec 64) (immr imms pos mask : Nat)
    (hlt : imms < immr) (hr : immr < 32) (hpos : 32 - immr = pos)
    (hmask : 2 ^ (imms + 1) - 1 = mask) :
    AsmCore.evalBitfield .W32 .BFM dst src immr imms =
      (((dst.setWidth 32) &&& ~~~(BitVec.ofNat 32 mask <<< pos)) |||
        (((src.setWidth 32) &&& BitVec.ofNat 32 mask) <<< pos)).setWidth 64 := by
  have hs : imms < 32 := by omega
  have hnge : ¬ (imms ≥ immr) := by omega
  unfold AsmCore.evalBitfield
  simp only [bfm_beq_ubfm, bfm_beq_sbfm, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnge, shiftLeft_one_eq_two_pow, hpos]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, 
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hpi : pos ≤ i
    · have hsub32 : i - pos < 32 := by omega
      have hsub64 : i - pos < 64 := by omega
      rw [← hmask, w32_mask_getLsbD (imms + 1) (i - pos) hsub32,
        w64_mask_getLsbD (imms + 1) (i - pos) hsub64]
      simp [h32, show ¬ (i < pos) by omega, hsub32, hsub64]
    · simp [h32, show i < pos by omega]
  · have hni : ¬ immr + i < 32 := by omega
    simp [h32]

end AtomSep.BV

end

/-! ## 8. O(1) `MetaM` Simproc `bvEvalBitfieldSimproc` -/

public meta section

namespace AtomSep.BV

open Lean Meta Simp

/-- Construct `BitVec.setWidth v x` directly without extra elaboration. -/
private def mkSetWidth (w v : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit w) (mkNatLit v) x

/-- Construct `BitVec.signExtend v x` directly without extra elaboration. -/
private def mkSignExtend (w v : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.signExtend) (mkNatLit w) (mkNatLit v) x

/-- Construct a concrete `BitVec.ofNat w val` expression. -/
private def mkBvOfNat (w val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit val)

/-- Dispatch a canonical (`r < N`, `s < N`) `AsmCore.evalBitfield` call to the matching symbolic
    reduction theorem in O(1), proving concrete `Nat` side conditions via `mkKernelDecideProof`. -/
private def reduceBitfieldCanon (isW64 : Bool) (opKind : Nat) (dst src : Expr) (r s : Nat) :
    MetaM (Expr × Expr) := do
  let rE := mkNatLit r
  let sE := mkNatLit s
  if isW64 then
    match opKind with
    | 0 => -- UBFM
      if s == 63 then
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 64])
        let rhs ← mkAppM ``HShiftRight.hShiftRight #[src, rE]
        let prf := mkAppN (mkConst ``evalBitfield_W64_UBFM_lsr) #[dst, src, rE, hr]
        return (rhs, prf)
      else if s + 1 == r then
        let shift := 64 - r
        let shE := mkNatLit shift
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 64])
        let hs ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) rE)
        let hsh ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 64, rE]) shE)
        let rhs ← mkAppM ``HShiftLeft.hShiftLeft #[src, shE]
        let prf := mkAppN (mkConst ``evalBitfield_W64_UBFM_lsl) #[dst, src, rE, sE, shE, hr, hs, hsh]
        return (rhs, prf)
      else if r ≤ s then
        let len := s - r + 1
        let lenE := mkNatLit len
        if r == 0 then
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 63])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
          let rhs := mkSetWidth len 64 (mkSetWidth 64 len src)
          let prf := mkAppN (mkConst ``evalBitfield_W64_UBFM_ubfx_zero) #[dst, src, sE, lenE, hs, hlen]
          return (rhs, prf)
        else
          let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[rE, sE])
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 63])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[sE, rE], mkNatLit 1]) lenE)
          let shifted ← mkAppM ``HShiftRight.hShiftRight #[src, rE]
          let rhs := mkSetWidth len 64 (mkSetWidth 64 len shifted)
          let prf := mkAppN (mkConst ``evalBitfield_W64_UBFM_ubfx) #[dst, src, rE, sE, lenE, hle, hs, hlen]
          return (rhs, prf)
      else -- s < r, s + 1 ≠ r (UBFIZ)
        let len := s + 1
        let pos := 64 - r
        let lenE := mkNatLit len
        let posE := mkNatLit pos
        let hlt ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, rE])
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 64])
        let hne ← mkKernelDecideProof (← mkAppM ``Ne #[← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1], rE])
        let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
        let hpos ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 64, rE]) posE)
        let rhs ← mkAppM ``HShiftLeft.hShiftLeft #[mkSetWidth len 64 (mkSetWidth 64 len src), posE]
        let prf := mkAppN (mkConst ``evalBitfield_W64_UBFM_ubfiz)
          #[dst, src, rE, sE, lenE, posE, hlt, hr, hne, hlen, hpos]
        return (rhs, prf)
    | 1 => -- SBFM
      if s == 63 then
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 64])
        let rhs := mkApp3 (mkConst ``BitVec.sshiftRight) (mkNatLit 64) src rE
        let prf := mkAppN (mkConst ``evalBitfield_W64_SBFM_asr) #[dst, src, rE, hr]
        return (rhs, prf)
      else if r ≤ s then
        let len := s - r + 1
        let lenE := mkNatLit len
        if r == 0 then
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 63])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
          let rhs := mkSignExtend len 64 (mkSetWidth 64 len src)
          let prf := mkAppN (mkConst ``evalBitfield_W64_SBFM_sbfx_zero) #[dst, src, sE, lenE, hs, hlen]
          return (rhs, prf)
        else
          let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[rE, sE])
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 63])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[sE, rE], mkNatLit 1]) lenE)
          let shifted ← mkAppM ``HShiftRight.hShiftRight #[src, rE]
          let rhs := mkSignExtend len 64 (mkSetWidth 64 len shifted)
          let prf := mkAppN (mkConst ``evalBitfield_W64_SBFM_sbfx) #[dst, src, rE, sE, lenE, hle, hs, hlen]
          return (rhs, prf)
      else -- s < r (SBFIZ)
        let len := s + 1
        let pos := 64 - r
        let lenE := mkNatLit len
        let posE := mkNatLit pos
        let hlt ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, rE])
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 64])
        let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
        let hpos ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 64, rE]) posE)
        let rhs ← mkAppM ``HShiftLeft.hShiftLeft #[mkSignExtend len 64 (mkSetWidth 64 len src), posE]
        let prf := mkAppN (mkConst ``evalBitfield_W64_SBFM_sbfiz)
          #[dst, src, rE, sE, lenE, posE, hlt, hr, hlen, hpos]
        return (rhs, prf)
    | _ => -- BFM
      if r ≤ s then
        let len := s - r + 1
        let maskVal := (1 <<< len) - 1
        let maskE := mkNatLit maskVal
        let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[rE, sE])
        let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 64])
        let expE ← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[sE, rE], mkNatLit 1]
        let hmask ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, expE], mkNatLit 1]) maskE)
        let mBv := mkBvOfNat 64 maskVal
        let notM ← mkAppM ``Complement.complement #[mBv]
        let lhsPart ← mkAppM ``HAnd.hAnd #[dst, notM]
        let shifted ← mkAppM ``HShiftRight.hShiftRight #[src, rE]
        let rhsPart ← mkAppM ``HAnd.hAnd #[shifted, mBv]
        let rhs ← mkAppM ``HOr.hOr #[lhsPart, rhsPart]
        let prf := mkAppN (mkConst ``evalBitfield_W64_BFM_ge) #[dst, src, rE, sE, maskE, hle, hs, hmask]
        return (rhs, prf)
      else -- s < r
        let pos := 64 - r
        let maskVal := (1 <<< (s + 1)) - 1
        let posE := mkNatLit pos
        let maskE := mkNatLit maskVal
        let hlt ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, rE])
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 64])
        let hpos ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 64, rE]) posE)
        let expE ← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]
        let hmask ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, expE], mkNatLit 1]) maskE)
        let mBv := mkBvOfNat 64 maskVal
        let shMask ← mkAppM ``HShiftLeft.hShiftLeft #[mBv, posE]
        let notM ← mkAppM ``Complement.complement #[shMask]
        let lhsPart ← mkAppM ``HAnd.hAnd #[dst, notM]
        let maskedSrc ← mkAppM ``HAnd.hAnd #[src, mBv]
        let rhsPart ← mkAppM ``HShiftLeft.hShiftLeft #[maskedSrc, posE]
        let rhs ← mkAppM ``HOr.hOr #[lhsPart, rhsPart]
        let prf := mkAppN (mkConst ``evalBitfield_W64_BFM_lt) #[dst, src, rE, sE, posE, maskE, hlt, hr, hpos, hmask]
        return (rhs, prf)
  else
    -- W32
    let src32 := mkSetWidth 64 32 src
    let dst32 := mkSetWidth 64 32 dst
    match opKind with
    | 0 => -- UBFM
      if s == 31 then
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 32])
        let rhs := mkSetWidth 32 64 (← mkAppM ``HShiftRight.hShiftRight #[src32, rE])
        let prf := mkAppN (mkConst ``evalBitfield_W32_UBFM_lsr) #[dst, src, rE, hr]
        return (rhs, prf)
      else if s + 1 == r then
        let shift := 32 - r
        let shE := mkNatLit shift
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 32])
        let hs ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) rE)
        let hsh ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 32, rE]) shE)
        let rhs := mkSetWidth 32 64 (← mkAppM ``HShiftLeft.hShiftLeft #[src32, shE])
        let prf := mkAppN (mkConst ``evalBitfield_W32_UBFM_lsl) #[dst, src, rE, sE, shE, hr, hs, hsh]
        return (rhs, prf)
      else if r ≤ s then
        let len := s - r + 1
        let lenE := mkNatLit len
        if r == 0 then
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 31])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
          let rhs := mkSetWidth len 64 (mkSetWidth 64 len src)
          let prf := mkAppN (mkConst ``evalBitfield_W32_UBFM_ubfx_zero) #[dst, src, sE, lenE, hs, hlen]
          return (rhs, prf)
        else
          let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[rE, sE])
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 31])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[sE, rE], mkNatLit 1]) lenE)
          let shifted ← mkAppM ``HShiftRight.hShiftRight #[src32, rE]
          let rhs := mkSetWidth len 64 (mkSetWidth 32 len shifted)
          let prf := mkAppN (mkConst ``evalBitfield_W32_UBFM_ubfx) #[dst, src, rE, sE, lenE, hle, hs, hlen]
          return (rhs, prf)
      else -- UBFIZ
        let len := s + 1
        let pos := 32 - r
        let lenE := mkNatLit len
        let posE := mkNatLit pos
        let hlt ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, rE])
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 32])
        let hne ← mkKernelDecideProof (← mkAppM ``Ne #[← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1], rE])
        let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
        let hpos ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 32, rE]) posE)
        let inner ← mkAppM ``HShiftLeft.hShiftLeft #[mkSetWidth len 32 (mkSetWidth 64 len src), posE]
        let rhs := mkSetWidth 32 64 inner
        let prf := mkAppN (mkConst ``evalBitfield_W32_UBFM_ubfiz)
          #[dst, src, rE, sE, lenE, posE, hlt, hr, hne, hlen, hpos]
        return (rhs, prf)
    | 1 => -- SBFM
      if s == 31 then
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 32])
        let rhs := mkSetWidth 32 64 (mkApp3 (mkConst ``BitVec.sshiftRight) (mkNatLit 32) src32 rE)
        let prf := mkAppN (mkConst ``evalBitfield_W32_SBFM_asr) #[dst, src, rE, hr]
        return (rhs, prf)
      else if r ≤ s then
        let len := s - r + 1
        let lenE := mkNatLit len
        if r == 0 then
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 31])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
          let rhs := mkSetWidth 32 64 (mkSignExtend len 32 (mkSetWidth 64 len src))
          let prf := mkAppN (mkConst ``evalBitfield_W32_SBFM_sbfx_zero) #[dst, src, sE, lenE, hs, hlen]
          return (rhs, prf)
        else
          let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[rE, sE])
          let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 31])
          let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[sE, rE], mkNatLit 1]) lenE)
          let shifted ← mkAppM ``HShiftRight.hShiftRight #[src32, rE]
          let rhs := mkSetWidth 32 64 (mkSignExtend len 32 (mkSetWidth 32 len shifted))
          let prf := mkAppN (mkConst ``evalBitfield_W32_SBFM_sbfx) #[dst, src, rE, sE, lenE, hle, hs, hlen]
          return (rhs, prf)
      else -- SBFIZ
        let len := s + 1
        let pos := 32 - r
        let lenE := mkNatLit len
        let posE := mkNatLit pos
        let hlt ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, rE])
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 32])
        let hlen ← mkKernelDecideProof (← mkEq (← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]) lenE)
        let hpos ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 32, rE]) posE)
        let inner ← mkAppM ``HShiftLeft.hShiftLeft #[mkSignExtend len 32 (mkSetWidth 64 len src), posE]
        let rhs := mkSetWidth 32 64 inner
        let prf := mkAppN (mkConst ``evalBitfield_W32_SBFM_sbfiz)
          #[dst, src, rE, sE, lenE, posE, hlt, hr, hlen, hpos]
        return (rhs, prf)
    | _ => -- BFM
      if r ≤ s then
        let len := s - r + 1
        let maskVal := (1 <<< len) - 1
        let maskE := mkNatLit maskVal
        let hle ← mkKernelDecideProof (← mkAppM ``LE.le #[rE, sE])
        let hs ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, mkNatLit 32])
        let expE ← mkAppM ``HAdd.hAdd #[← mkAppM ``HSub.hSub #[sE, rE], mkNatLit 1]
        let hmask ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, expE], mkNatLit 1]) maskE)
        let mBv := mkBvOfNat 32 maskVal
        let notM ← mkAppM ``Complement.complement #[mBv]
        let lhsPart ← mkAppM ``HAnd.hAnd #[dst32, notM]
        let shifted ← mkAppM ``HShiftRight.hShiftRight #[src32, rE]
        let rhsPart ← mkAppM ``HAnd.hAnd #[shifted, mBv]
        let rhs := mkSetWidth 32 64 (← mkAppM ``HOr.hOr #[lhsPart, rhsPart])
        let prf := mkAppN (mkConst ``evalBitfield_W32_BFM_ge) #[dst, src, rE, sE, maskE, hle, hs, hmask]
        return (rhs, prf)
      else -- s < r
        let pos := 32 - r
        let maskVal := (1 <<< (s + 1)) - 1
        let posE := mkNatLit pos
        let maskE := mkNatLit maskVal
        let hlt ← mkKernelDecideProof (← mkAppM ``LT.lt #[sE, rE])
        let hr ← mkKernelDecideProof (← mkAppM ``LT.lt #[rE, mkNatLit 32])
        let hpos ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[mkNatLit 32, rE]) posE)
        let expE ← mkAppM ``HAdd.hAdd #[sE, mkNatLit 1]
        let hmask ← mkKernelDecideProof (← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, expE], mkNatLit 1]) maskE)
        let mBv := mkBvOfNat 32 maskVal
        let shMask ← mkAppM ``HShiftLeft.hShiftLeft #[mBv, posE]
        let notM ← mkAppM ``Complement.complement #[shMask]
        let lhsPart ← mkAppM ``HAnd.hAnd #[dst32, notM]
        let maskedSrc ← mkAppM ``HAnd.hAnd #[src32, mBv]
        let rhsPart ← mkAppM ``HShiftLeft.hShiftLeft #[maskedSrc, posE]
        let rhs := mkSetWidth 32 64 (← mkAppM ``HOr.hOr #[lhsPart, rhsPart])
        let prf := mkAppN (mkConst ``evalBitfield_W32_BFM_lt) #[dst, src, rE, sE, posE, maskE, hlt, hr, hpos, hmask]
        return (rhs, prf)

/-- Fast O(1) simproc: reduce `AsmCore.evalBitfield w op dst src immr imms` for concrete
    `(w, op, immr, imms)` without unfolding `AsmCore.evalBitfield`. -/
simproc_decl bvEvalBitfieldSimproc (AsmCore.evalBitfield _ _ _ _ _ _) := fun e => do
  unless e.isAppOfArity ``AsmCore.evalBitfield 6 do return .continue
  let wExpr := e.getArg! 0
  let opExpr := e.getArg! 1
  let dst := e.getArg! 2
  let src := e.getArg! 3
  let immrE := e.getArg! 4
  let immsE := e.getArg! 5
  let isW64 ←
    if wExpr.isConstOf ``AsmCore.RegWidth.W64 then pure true
    else if wExpr.isConstOf ``AsmCore.RegWidth.W32 then pure false
    else return .continue
  let opKind ←
    if opExpr.isConstOf ``AsmCore.BitfieldOp.UBFM then pure 0
    else if opExpr.isConstOf ``AsmCore.BitfieldOp.SBFM then pure 1
    else if opExpr.isConstOf ``AsmCore.BitfieldOp.BFM then pure 2
    else return .continue
  let some immr ← getNatValue? immrE | return .continue
  let some imms ← getNatValue? immsE | return .continue
  let widthN := if isW64 then 64 else 32
  let r := immr % widthN
  let s := imms % widthN
  let (rhs, prfCanon) ← reduceBitfieldCanon isW64 opKind dst src r s
  let prf ←
    if immr < widthN && imms < widthN then
      mkExpectedTypeHint prfCanon (← mkEq e rhs)
    else
      let rE := mkNatLit r
      let sE := mkNatLit s
      let nE := mkNatLit widthN
      let hr ← mkKernelDecideProof (← mkEq (← mkAppM ``HMod.hMod #[immrE, nE]) rE)
      let hs ← mkKernelDecideProof (← mkEq (← mkAppM ``HMod.hMod #[immsE, nE]) sE)
      let redThm := if isW64 then ``evalBitfield_W64_reduce_imms else ``evalBitfield_W32_reduce_imms
      let prfRed := mkAppN (mkConst redThm) #[opExpr, dst, src, immrE, immsE, rE, sE, hr, hs]
      let combined ← mkEqTrans prfRed prfCanon
      mkExpectedTypeHint combined (← mkEq e rhs)
  return .visit { expr := rhs, proof? := some prf }

end AtomSep.BV

end

public section

namespace AtomSep.BV

attribute [bv_norm] bvEvalBitfieldSimproc

end AtomSep.BV

end
