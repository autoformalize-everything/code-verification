/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatRoundBase
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.Floatscan
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatAfterExp
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatParse
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPost
import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPureBridge
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
# Full Musl `decfloat` Machine Proof (`+0000..+0cd8`)

Combines the banked `decfloat` shards (`DecfloatRoundBase`, `DecfloatRound`, `DecfloatShiftRight`,
`DecfloatShiftLeft`, `DecfloatShift`, `DecfloatAfterExp`, `DecfloatParse`, `DecfloatPost`) with
the prologue and leading-zero / fractional-zero loops (`+0000..+0110`) to prove the full
`decfloatSpec` contract at `decfloatAddr pl` and export `DecfloatIface` / `mkDecfloatIface`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Stack Decomposition & Existential Interface -/

public section

/-- Persistent code + rodata context for all stages of `decfloatAtom`. -/
@[expose] def decfloatFullCodeCtx (pl : LinkPlacement) : SepProp :=
  decfloatCodeCtx pl ∗ decfloatAfterExpCode pl ∗ decfloatParseCode pl ∗
  decfloatPostCode pl ∗ CodeAtomLoaded decfloatAtom pl

instance instSepPersistentDecfloatFullCodeCtx (pl : LinkPlacement) :
    SepPersistent (decfloatFullCodeCtx pl) := by
  unfold decfloatFullCodeCtx; infer_instance

/-- `decfloatStackNeed` decomposes into the `shStk = 0` base need and `0x20b0 + shStk`. -/
theorem decfloatStackNeed_eq_max (addStk subStk mulStk divStk fmodStk shStk : Nat) :
    decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk =
      max (decfloatStackNeed addStk subStk mulStk divStk fmodStk 0) (0x20b0 + shStk) := by
  unfold decfloatStackNeed decfloatCalleeStk; omega

/-- Existential interface bundle for musl's `decfloat(f, c, bits, emin, sign, pok)`. -/
structure DecfloatIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ops : F128Ops) (addStk subStk mulStk divStk fmodStk : Nat) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  decfloat_ok : ∀ {shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
      f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim bs cIdx oldErrno PSh QSh,
    (∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) →
    AbiCallOk onExit (decfloatAddr pl) (Ctx ∗ ctxSh)
      (decfloatSpec ops f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim
        bs cIdx oldErrno (decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk) PSh QSh)

attribute [instance] DecfloatIface.isPers

end

/-! ## 2. Private Pure & Separation-Logic Helpers -/

private theorem decfloatAtom_id_eq_df : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl

private theorem decfloatFullCodeCtx_materialize (pl : LinkPlacement) :
    decfloatFullCodeCtx pl ⊢
      decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗ decfloatParseCode pl ∗
      decfloatPostCode pl ∗ decfloatCode pl ∗ CodeAtomLoaded decfloatAtom pl := by
  unfold decfloatFullCodeCtx
  exact Entails.trans (sepConj_mono (decfloatCodeCtx_to_roundRodata pl) (Entails.refl _)) (by sep_perm)

private theorem decfloat_frame_split_20b0 (sp0 : BitVec 64) :
    ptsToUninit (sp0 - 0x20b0#64) 0x20b0 ⊢
      ptsToUninit (sp0 - 0x20b0#64) 16 ∗ ptsToUninit (sp0 - 0x20a0#64) 16 ∗
      ptsToUninit (sp0 - 0x2090#64) 16 ∗ ptsToUninit (sp0 - 0x2080#64) 16 ∗
      ptsToUninit (sp0 - 0x2070#64) 16 ∗ ptsToUninit (sp0 - 0x2060#64) 16 ∗
      ptsToUninit (sp0 - 0x2050#64) 4 ∗ ptsToUninit (sp0 - 0x204c#64) 12 ∗
      ptsToUninit (sp0 - 0x2040#64) 4 ∗ ptsToUninit (sp0 - 0x203c#64) 12 ∗
      ptsToUninit (sp0 - 0x2030#64) 4 ∗ ptsToUninit (sp0 - 0x202c#64) 12 ∗
      ptsToUninit (sp0 - 0x2020#64) 16 ∗ ptsToUninit (sp0 - 0x2010#64) 16 ∗
      ptsToUninit (sp0 - 0x2000#64) (4 * 2048) := by
  have spU : ∀ (a : BitVec 64) (m n : Nat), m + n ≤ 0x20b0 →
      ptsToUninit a (m + n) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) n) :=
    fun a m n h => ptsToUninit_split a m n (by omega)
  have s1 := spU (sp0 - 0x20b0#64) 16 (0x20b0 - 16) (by decide)
  have s2 := spU (sp0 - 0x20a0#64) 16 (0x20a0 - 16) (by decide)
  have s3 := spU (sp0 - 0x2090#64) 16 (0x2090 - 16) (by decide)
  have s4 := spU (sp0 - 0x2080#64) 16 (0x2080 - 16) (by decide)
  have s5 := spU (sp0 - 0x2070#64) 16 (0x2070 - 16) (by decide)
  have s6 := spU (sp0 - 0x2060#64) 16 (0x2060 - 16) (by decide)
  have s7 := spU (sp0 - 0x2050#64) 4 (0x2050 - 4) (by decide)
  have s8 := spU (sp0 - 0x204c#64) 12 (0x204c - 12) (by decide)
  have s9 := spU (sp0 - 0x2040#64) 4 (0x2040 - 4) (by decide)
  have s10 := spU (sp0 - 0x203c#64) 12 (0x203c - 12) (by decide)
  have s11 := spU (sp0 - 0x2030#64) 4 (0x2030 - 4) (by decide)
  have s12 := spU (sp0 - 0x202c#64) 12 (0x202c - 12) (by decide)
  have s13 := spU (sp0 - 0x2020#64) 16 (0x2020 - 16) (by decide)
  have s14 := spU (sp0 - 0x2010#64) 16 (4 * 2048) (by decide)
  have a1 : sp0 - 0x20b0#64 + BitVec.ofNat 64 16 = sp0 - 0x20a0#64 := by bv_omega
  have a2 : sp0 - 0x20a0#64 + BitVec.ofNat 64 16 = sp0 - 0x2090#64 := by bv_omega
  have a3 : sp0 - 0x2090#64 + BitVec.ofNat 64 16 = sp0 - 0x2080#64 := by bv_omega
  have a4 : sp0 - 0x2080#64 + BitVec.ofNat 64 16 = sp0 - 0x2070#64 := by bv_omega
  have a5 : sp0 - 0x2070#64 + BitVec.ofNat 64 16 = sp0 - 0x2060#64 := by bv_omega
  have a6 : sp0 - 0x2060#64 + BitVec.ofNat 64 16 = sp0 - 0x2050#64 := by bv_omega
  have a7 : sp0 - 0x2050#64 + BitVec.ofNat 64 4 = sp0 - 0x204c#64 := by bv_omega
  have a8 : sp0 - 0x204c#64 + BitVec.ofNat 64 12 = sp0 - 0x2040#64 := by bv_omega
  have a9 : sp0 - 0x2040#64 + BitVec.ofNat 64 4 = sp0 - 0x203c#64 := by bv_omega
  have a10 : sp0 - 0x203c#64 + BitVec.ofNat 64 12 = sp0 - 0x2030#64 := by bv_omega
  have a11 : sp0 - 0x2030#64 + BitVec.ofNat 64 4 = sp0 - 0x202c#64 := by bv_omega
  have a12 : sp0 - 0x202c#64 + BitVec.ofNat 64 12 = sp0 - 0x2020#64 := by bv_omega
  have a13 : sp0 - 0x2020#64 + BitVec.ofNat 64 16 = sp0 - 0x2010#64 := by bv_omega
  have a14 : sp0 - 0x2010#64 + BitVec.ofNat 64 16 = sp0 - 0x2000#64 := by bv_omega
  rw [a1] at s1; rw [a2] at s2; rw [a3] at s3; rw [a4] at s4; rw [a5] at s5; rw [a6] at s6
  rw [a7] at s7; rw [a8] at s8; rw [a9] at s9; rw [a10] at s10; rw [a11] at s11; rw [a12] at s12
  rw [a13] at s13; rw [a14] at s14
  exact Entails.of_eq (by
    change ptsToUninit (sp0 - 0x20b0#64) (16 + (0x20b0 - 16)) = _
    rw [s1, show (0x20b0 - 16 : Nat) = 16 + (0x20a0 - 16) from rfl, s2,
        show (0x20a0 - 16 : Nat) = 16 + (0x2090 - 16) from rfl, s3,
        show (0x2090 - 16 : Nat) = 16 + (0x2080 - 16) from rfl, s4,
        show (0x2080 - 16 : Nat) = 16 + (0x2070 - 16) from rfl, s5,
        show (0x2070 - 16 : Nat) = 16 + (0x2060 - 16) from rfl, s6,
        show (0x2060 - 16 : Nat) = 4 + (0x2050 - 4) from rfl, s7,
        show (0x2050 - 4 : Nat) = 12 + (0x204c - 12) from rfl, s8,
        show (0x204c - 12 : Nat) = 4 + (0x2040 - 4) from rfl, s9,
        show (0x2040 - 4 : Nat) = 12 + (0x203c - 12) from rfl, s10,
        show (0x203c - 12 : Nat) = 4 + (0x2030 - 4) from rfl, s11,
        show (0x2030 - 4 : Nat) = 12 + (0x202c - 12) from rfl, s12,
        show (0x202c - 12 : Nat) = 16 + (0x2020 - 16) from rfl, s13,
        show (0x2020 - 16 : Nat) = 16 + (4 * 2048) from rfl, s14])

private theorem byte_forall_df (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ i : Fin 256, P (BitVec.ofNat 8 i.val)) (c : BitVec 8) : P c := by
  have h1 := h ⟨c.toNat, c.isLt⟩
  simpa [BitVec.ofNat_toNat] using h1

private theorem zext32_ne_zero_iff_df (c : BitVec 8) :
    (BitVec.zeroExtend 32 c != BitVec.truncate 32 0x30#64) = decide (c ≠ 0x30#8) :=
  byte_forall_df (fun b => (BitVec.zeroExtend 32 b != BitVec.truncate 32 0x30#64) = decide (b ≠ 0x30#8)) (by decide +kernel) c

private theorem zext32_eq_dot_iff_df (c : BitVec 8) :
    (BitVec.zeroExtend 32 c == BitVec.truncate 32 0x2e#64) = decide (c = 0x2e#8) :=
  byte_forall_df (fun b => (BitVec.zeroExtend 32 b == BitVec.truncate 32 0x2e#64) = decide (b = 0x2e#8)) (by decide +kernel) c

private theorem trunc32_zext64_df (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_zext64_byte_df (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem trunc32_orr0_df (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 x) = x := by
  change BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 x) = x
  rw [BitVec.zero_or]
  exact trunc32_zext64_df x

private theorem trunc32_orr0_byte_df (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 b) =
      BitVec.zeroExtend 32 b := by
  change BitVec.truncate 32 (0#64 ||| BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b
  rw [BitVec.zero_or]
  exact trunc32_zext64_byte_df b

private theorem calleeSavedSimd_of_eq_df {rb0 rb1 rb2 : MachineRegs} (h : CalleeSavedSimd rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl)
    (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl)
    (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl)
    (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl)
    (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    CalleeSavedSimd rb0 rb2 := by
  rcases h with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact ⟨by rw [h8]; exact s8, by rw [h9]; exact s9, by rw [h10]; exact s10, by rw [h11]; exact s11,
    by rw [h12]; exact s12, by rw [h13]; exact s13, by rw [h14]; exact s14, by rw [h15]; exact s15⟩

private theorem sp_sub_20b0_add_b0 (sp0 : BitVec 64) : sp0 - 0x20b0#64 + 0xb0#64 = sp0 - 0x2000#64 := by bv_omega

/-! ## 3. Leading-Zero Skip Loops (`+0050..+0074` and `+00e0..+0108`) -/

private theorem decfloat_skip_zeros_50_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend : BitVec 64) (dqBuf dqShend : Dfrac) (bs : List (BitVec 8))
    (minIdx : Nat) (emin : BitVec 32) (rb0 : MachineRegs) (RFrame : SepProp)
    (Q : BitVec 8 × Nat × Bool → BitVec 64 → SepProp)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hExit78 : ∀ (c1 : BitVec 8) (idx1 : Nat) (gd1 : Bool) (rb1 : MachineRegs),
      minIdx ≤ idx1 →
      idx1 ≤ bs.length →
      (c1 ≠ 0#8 → 0#8 ∈ bs.drop idx1) →
      rb1.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rb1.x0 = BitVec.zeroExtend 32 c1 →
      BitVec.truncate 32 rb1.x19 = emin →
      rb1.x22 = f →
      BitVec.truncate 32 rb1.x26 = (if gd1 then 1#32 else 0#32) →
      CalleeSavedSimd rb0 rb1 →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x78#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb1 ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx1)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo rpos dqBuf bs ∗ RFrame) (Q (c1, idx1, gd1))) :
    ∀ (rem : Nat) (c : BitVec 8) (idx : Nat) (gd : Bool) (rbE : MachineRegs),
      bs.length - idx = rem →
      minIdx ≤ idx →
      idx ≤ bs.length →
      (c ≠ 0#8 → 0#8 ∈ bs.drop idx) →
      rbE.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 c →
      BitVec.truncate 32 rbE.x19 = emin →
      rbE.x22 = f →
      BitVec.truncate 32 rbE.x26 = (if gd then 1#32 else 0#32) →
      CalleeSavedSimd rb0 rbE →
      let (c1, n1, gd1) := decfloatSkipZeros c gd (bs.drop idx)
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x50#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbE ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo rpos dqBuf bs ∗ RFrame) (Q (c1, idx + n1, gd1)) := by
  intro rem
  induction rem with
  | zero =>
    intro c idx gd rbE hRem hMin hLe hZ hspE hw0E hw19E hx22E hw26E hSimdE
    have hNil : bs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hc0 : c = 0#8 :=
      Decidable.byContradiction fun hne => by
        have hlt := mem_zero_drop_lt_dp bs idx (hZ hne); omega
    subst hc0
    rw [hNil]; unfold decfloatSkipZeros; dsimp only; rw [Nat.add_zero]
    sym_steps 1
    rw [hw0E]
    sym_branch hNe30
    sym_bind_regs rb1
    exact Reaches.mono_pre (by sep_perm)
      (hExit78 0#8 idx gd rb1 hMin hLe hZ hspE hw0E hw19E hx22E hw26E
        (calleeSavedSimd_of_eq_df hSimdE))
  | succ rem ih =>
    intro c idx gd rbE hRem hMin hLe hZ hspE hw0E hw19E hx22E hw26E hSimdE
    have hLt : idx < bs.length := by omega
    let b := bs[idx]'hLt
    have hDrop : bs.drop idx = b :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hLt
    have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := f } := by
      cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
    sym_steps 1
    rw [hw0E]
    sym_branch hNe30
    · rw [zext32_ne_zero_iff_df] at hNe30
      have hcNe : c ≠ 0x30#8 := of_decide_eq_true hNe30
      rw [hDrop]; unfold decfloatSkipZeros; simp only [hcNe, ↓reduceIte, Nat.add_zero]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by sep_perm)
        (hExit78 c idx gd rb1 hMin hLe hZ rfl hw0E hw19E rfl hw26E (calleeSavedSimd_of_eq_df hSimdE))
    · rw [zext32_ne_zero_iff_df] at hNe30
      have hc30 : c = 0x30#8 := Decidable.not_not.mp (of_decide_eq_false hNe30)
      have hcNe0 : c ≠ 0#8 := by rw [hc30]; decide
      sym_steps 4
      sym_branch hEqShend
      · exfalso; exact hNoShend idx hLt (by simpa using hEqShend)
      · sep_apply (ptsTo_focus_byte_dp rpos dqBuf bs idx hLt hbd)
        sym_open_inv as ⟨Rbuf, hRestore⟩
        sym_steps 4
        sep_apply hRestore
        have hZ' : b ≠ 0#8 → 0#8 ∈ bs.drop (idx + 1) := fun hb =>
          mem_zero_drop_succ_dp hLt (hZ hcNe0) hb
        rw [hDrop]; unfold decfloatSkipZeros; simp only [hc30, ↓reduceIte]
        rcases hNext : decfloatSkipZeros b true (bs.drop (idx + 1)) with ⟨c1, n1, gd1⟩
        dsimp only
        rw [show idx + (n1 + 1) = (idx + 1) + n1 by omega]
        sym_bind_regs rbLoop
        have hRec := ih b (idx + 1) true rbLoop (by omega) (by omega) (by omega) hZ'
          rfl (by dsimp only [rbLoop]; exact trunc32_zext64_byte_df b) hw19E rfl
          (by dsimp only [rbLoop]; rfl) (calleeSavedSimd_of_eq_df hSimdE)
        rw [hNext] at hRec
        exact Reaches.mono_pre (by sep_perm) hRec

private theorem decfloat_skip_frac_zeros_e0_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (f rpos shend : BitVec 64) (dqBuf dqShend : Dfrac) (bs : List (BitVec 8))
    (minIdx : Nat) (emin : BitVec 32) (rb0 : MachineRegs) (RFrame : SepProp)
    (Q : BitVec 8 × Nat × BitVec 64 × Bool → BitVec 64 → SepProp)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hExit10c : ∀ (c2 : BitVec 8) (idx2 : Nat) (rp2 : BitVec 64) (gd2 : Bool) (rb2 : MachineRegs),
      minIdx ≤ idx2 →
      idx2 ≤ bs.length →
      (c2 ≠ 0#8 → 0#8 ∈ bs.drop idx2) →
      rb2.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rb2.x0 = BitVec.zeroExtend 32 c2 →
      BitVec.truncate 32 rb2.x19 = emin →
      rb2.x22 = f →
      BitVec.truncate 32 rb2.x26 = (if gd2 then 1#32 else 0#32) →
      rb2.x28 = rp2 →
      CalleeSavedSimd rb0 rb2 →
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0x10c#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rb2 ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx2)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo rpos dqBuf bs ∗ RFrame) (Q (c2, idx2, rp2, gd2))) :
    ∀ (rem : Nat) (c : BitVec 8) (idx : Nat) (rp : BitVec 64) (gd : Bool) (rbE : MachineRegs),
      bs.length - idx = rem →
      minIdx ≤ idx →
      idx ≤ bs.length →
      (c ≠ 0#8 → 0#8 ∈ bs.drop idx) →
      rbE.sp = rb0.sp - 0x20b0#64 →
      BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 c →
      BitVec.truncate 32 rbE.x19 = emin →
      rbE.x22 = f →
      BitVec.truncate 32 rbE.x26 = (if gd then 1#32 else 0#32) →
      rbE.x28 = rp →
      CalleeSavedSimd rb0 rbE →
      let (c2, n2, rp2, gd2) := decfloatSkipFracZeros c rp gd (bs.drop idx)
      Reaches onExit (pl.atomAddr decfloatAtom.id + 0xe0#64)
        (CodeAtomLoaded decfloatAtom pl ∗ regsOwn rbE ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo rpos dqBuf bs ∗ RFrame) (Q (c2, idx + n2, rp2, gd2)) := by
  intro rem
  induction rem with
  | zero =>
    intro c idx rp gd rbE hRem hMin hLe hZ hspE hw0E hw19E hx22E hw26E hx28E hSimdE
    have hNil : bs.drop idx = [] := List.drop_eq_nil_of_le (by omega)
    have hc0 : c = 0#8 :=
      Decidable.byContradiction fun hne => by
        have hlt := mem_zero_drop_lt_dp bs idx (hZ hne); omega
    subst hc0
    rw [hNil]; unfold decfloatSkipFracZeros; dsimp only; rw [Nat.add_zero]
    sym_steps 1
    rw [hw0E]
    sym_branch hNe30
    sym_bind_regs rb2
    exact Reaches.mono_pre (by sep_perm)
      (hExit10c 0#8 idx rp gd rb2 hMin hLe hZ hspE hw0E hw19E hx22E hw26E hx28E
        (calleeSavedSimd_of_eq_df hSimdE))
  | succ rem ih =>
    intro c idx rp gd rbE hRem hMin hLe hZ hspE hw0E hw19E hx22E hw26E hx28E hSimdE
    have hLt : idx < bs.length := by omega
    let b := bs[idx]'hLt
    have hDrop : bs.drop idx = b :: bs.drop (idx + 1) := List.drop_eq_getElem_cons hLt
    have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := f, x28 := rp } := by
      cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hx28E, hspE⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
    sym_steps 1
    rw [hw0E]
    sym_branch hNe30
    · rw [zext32_ne_zero_iff_df] at hNe30
      have hcNe : c ≠ 0x30#8 := of_decide_eq_true hNe30
      rw [hDrop]; unfold decfloatSkipFracZeros; simp only [hcNe, ↓reduceIte, Nat.add_zero]
      sym_bind_regs rb2
      exact Reaches.mono_pre (by sep_perm)
        (hExit10c c idx rp gd rb2 hMin hLe hZ rfl hw0E hw19E rfl hw26E rfl (calleeSavedSimd_of_eq_df hSimdE))
    · rw [zext32_ne_zero_iff_df] at hNe30
      have hc30 : c = 0x30#8 := Decidable.not_not.mp (of_decide_eq_false hNe30)
      have hcNe0 : c ≠ 0#8 := by rw [hc30]; decide
      sym_steps 5
      sym_branch hEqShend
      · exfalso; exact hNoShend idx hLt (by simpa using hEqShend)
      · sep_apply (ptsTo_focus_byte_dp rpos dqBuf bs idx hLt hbd)
        sym_open_inv as ⟨Rbuf, hRestore⟩
        sym_steps 4
        sep_apply hRestore
        have hZ' : b ≠ 0#8 → 0#8 ∈ bs.drop (idx + 1) := fun hb =>
          mem_zero_drop_succ_dp hLt (hZ hcNe0) hb
        rw [hDrop]; unfold decfloatSkipFracZeros; simp only [hc30, ↓reduceIte]
        rcases hNext : decfloatSkipFracZeros b (rp - 1#64) true (bs.drop (idx + 1)) with ⟨c2, n2, rp2, gd2⟩
        dsimp only
        rw [show idx + (n2 + 1) = (idx + 1) + n2 by omega]
        sym_bind_regs rbLoop
        have hRec := ih b (idx + 1) (rp - 1#64) true rbLoop (by omega) (by omega) (by omega) hZ'
          rfl (by dsimp only [rbLoop]; exact trunc32_zext64_byte_df b) hw19E rfl
          (by dsimp only [rbLoop]; rfl) rfl (calleeSavedSimd_of_eq_df hSimdE)
        rw [hNext] at hRec
        exact Reaches.mono_pre (by sep_perm) hRec

/-! ## 4. Full `decfloatAtom` Proof & Existential Interface -/

public section

/-- Complete placement-generic machine-code proof of musl's `decfloat(f, c, bits, emin, sign, pok)`
    (`decfloatAtom`), matching `decfloatSpec` / `decfloatPure`. -/
theorem decfloat_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (f rpos shend shlim tp : BitVec 64)
    (c0 : BitVec 8) (bits emin sign pok : BitVec 32)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (oldErrno : BitVec 32) (PSh QSh : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    AbiCallOk onExit (decfloatAddr pl) (decfloatFullCodeCtx pl ∗ C.hex.ctx ∗ C.ctxEx ∗ ctxSh)
      (decfloatSpec ops f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim
        bs cIdx oldErrno (decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk) PSh QSh) := by
  intro rb0 cap hsp0 hCap
  dsimp only [decfloatSpec, decfloatAddr] at hCap ⊢
  rw [decfloatAtom_id_eq_df]
  sym_open_inv as ⟨hx0, hx1, hx2, hx3, hx4, hx5, hshlim, hBitsLo, hBitsHi, hEminLo, hEminHi, hZ0, hLe0, hbd, hLen, hNoShend⟩
  have hBits : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113 := ⟨hBitsLo, hBitsHi⟩
  have hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0 := ⟨hEminLo, hEminHi⟩
  sep_apply (decfloatFullCodeCtx_materialize pl)
  have hCap20b0 : 0x20b0 ≤ cap := by unfold decfloatStackNeed at hCap; omega
  sym_stack_alloc 0x20b0
  have hsp_le : 0x20b0 ≤ rb0.sp.toNat := by omega
  sep_apply (decfloat_frame_split_20b0 rb0.sp)
  -- `+0000..+0040`: prologue (`17` insns) -> `+0050`
  sym_steps 17
  rw [hx0, hx1, hx2, hx3, hx4, hx5]
  -- Materialize the 8192-byte stack buffer `x[0..2047]` into arbitrary `initArr : List (BitVec 32)`
  refine Reaches.mono_pre (by sep_perm)
    (reaches_materialize_words32 (base := rb0.sp - 0x2000#64) (n := 2048) fun initArr hInitLen => ?_)
  -- Continuation at `+0088`: initialize `x[0] := 0`, run `decfloat_parse_digits_13c_ok`, conclude via agreement
  have hAt88 :
      ∀ (c2 : BitVec 8) (n1 n2 : Nat) (rp0 : BitVec 64) (gd2 gr2 : Bool) (rb88 : MachineRegs),
        cIdx + 1 + n1 + n2 ≤ bs.length →
        (c2 ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + 1 + n1 + n2)) →
        rb88.sp = rb0.sp - 0x20b0#64 →
        BitVec.truncate 32 rb88.x0 = BitVec.zeroExtend 32 c2 →
        BitVec.truncate 32 rb88.x19 = emin →
        BitVec.truncate 32 rb88.x20 = (if gr2 then 1#32 else 0#32) →
        rb88.x22 = f →
        BitVec.truncate 32 rb88.x26 = (if gd2 then 1#32 else 0#32) →
        rb88.x28 = rp0 →
        CalleeSavedSimd rb0 rb88 →
        let initPure : DecParseState :=
          { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp0,
            lastrp := 0#32, gotdig := gd2, gotrad := gr2, c := c2, consumed := 1 + n1 + n2 }
        Reaches onExit (pl.atomAddr decfloatAtom.id + 0x88#64)
          (CodeAtomLoaded decfloatAtom pl ∗ decfloatPostCode pl ∗ decfloatCode pl ∗
            decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗ decfloatParseCode pl ∗
            C.hex.ctx ∗ C.ctxEx ∗ ctxSh ∗
            regsOwn rb88 ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
            DecfloatSavedRegs rb0.sp rb0 ∗
            ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
            ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
            ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
            ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
            ptsToWords32 (rb0.sp - 0x2000#64) initArr ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 1 + n1 + n2))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh)
          (dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
            (decfloatPostRes ops bs cIdx
              (decfloatParseDigits initPure (bs.drop (cIdx + 1 + n1 + n2))) bits emin sign pok)) := by
    intro c2 n1 n2 rp0 gd2 gr2 rb88 hLe2 hZ2 hsp88 hw088 hw1988 hw2088 hx2288 hw2688 hx2888 hSimd88
    have hrb88 : rb88 = { rb88 with sp := rb0.sp - 0x20b0#64, x22 := f, x28 := rp0 } := by
      cases rb88; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx2288, hx2888, hsp88⟩
    sep_apply (Entails.of_eq (congrArg regsOwn hrb88))
    sep_apply (ptsTo_focus_u32_at (base := rb0.sp - 0x2000#64) (arr := initArr) 0 (by omega)
      (by rw [hInitLen]; bv_omega))
    sym_open_inv as ⟨Rw0, hRestoreW0⟩
    rw [show rb0.sp - 0x2000#64 + BitVec.ofNat 64 (4 * 0) = rb0.sp - 0x2000#64 by bv_omega] at hRestoreW0 ⊢
    sym_steps 7
    sep_apply (hRestoreW0 0#32)
    let stPhys : DecParseState :=
      { arr := initArr.set 0 0#32, k := 0, j := 0, l := 0#64, rp := rp0,
        lastrp := 0#32, gotdig := gd2, gotrad := gr2, c := c2, consumed := 1 + n1 + n2 }
    let stPure : DecParseState :=
      { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp0,
        lastrp := 0#32, gotdig := gd2, gotrad := gr2, c := c2, consumed := 1 + n1 + n2 }
    have hInv0 : ParseInv stPhys bs.length := parseInv_init initArr hInitLen rp0 gd2 gr2 c2 (1 + n1 + n2) bs.length
    have hAgree0 : ParseStateAgree stPhys stPure := by
      refine ⟨⟨by simp [stPhys, hInitLen], by exact List.length_replicate, fun i hi => ?_⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hi0 : i = 0 := by change i < max 1 0 at hi; omega
      subst hi0
      change (initArr.set 0 0#32).getD 0 0#32 = (List.replicate 2048 0#32).getD 0 0#32
      rw [List.getD, List.getD, List.getElem?_set_self (by omega : 0 < initArr.length),
        List.getElem?_replicate]
      simp
    have hAgreeFin : ParseStateAgree
        (decfloatParseDigits stPhys (bs.drop (cIdx + 1 + n1 + n2)))
        (decfloatParseDigits stPure (bs.drop (cIdx + 1 + n1 + n2))) :=
      decfloatParseDigits_congr (bs.drop (cIdx + 1 + n1 + n2)) stPhys stPure hAgree0
        (Nat.zero_le 2045) (fun _ => rfl)
    have hInvFin : ParseInv (decfloatParseDigits stPhys (bs.drop (cIdx + 1 + n1 + n2))) bs.length :=
      decfloatParseDigits_inv hInv0 hLen (by
        change (0#64).toNat + (bs.drop (cIdx + 1 + n1 + n2)).length ≤ bs.length
        simp only [BitVec.toNat_ofNat, List.length_drop]; omega)
    have hResEq :
        decfloatPostRes ops bs cIdx (decfloatParseDigits stPhys (bs.drop (cIdx + 1 + n1 + n2))) bits emin sign pok =
        decfloatPostRes ops bs cIdx (decfloatParseDigits stPure (bs.drop (cIdx + 1 + n1 + n2))) bits emin sign pok :=
      decfloatPostRes_congr ops bs cIdx bits emin sign pok hEmin hInvFin hAgreeFin
    rw [← hResEq]
    sym_bind_regs rb13c
    let RShared : SepProp :=
      decfloatPostCode pl ∗ decfloatCode pl ∗ decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗
      C.hex.ctx ∗ C.ctxEx ∗ ctxSh ∗
      StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
      DecfloatSavedRegs rb0.sp rb0 ∗
      ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
      ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
      ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
      ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
      tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh
    have hParse := decfloat_parse_digits_13c_ok onExit pl f rpos shend dqBuf dqShend bs cIdx emin
      rb0 RShared
      (fun stF => dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
        (decfloatPostRes ops bs cIdx stF bits emin sign pok))
      hsp0 (by bv_omega) hbd hLen hNoShend
      (fun stF rb1 hInvF hCons1F hLeF hZF _ _ hsp1 hw01 hw191 hw201 hx221 hw231 hx241 hw251 hw261 hw271 hx281 hSimd1 =>
        Reaches.mono_pre (by unfold RShared; sep_frame)
          (decfloat_post_digit_1d0_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx stF
            bits emin sign pok oldErrno rb0 rb1 cap PSh QSh hShlim hsp0 hsp_le hCap hBits hEmin hshlim
            hbd hNoShend hInvF hCons1F hLeF hZF hsp1 hw01 hw191 hw201 hx221 hw231 hx241 hw251 hw261 hw271 hx281 hSimd1))
      (fun stF rbA hInvF hCons1F _ _ hcDotF hGrTF hspA hw19A hx22A hw23A hx24A hw25A hw26A hw27A hx28A hSimdA =>
        Reaches.mono_pre (by unfold RShared; sep_frame)
          (decfloat_post_digit_af0_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx stF
            bits emin sign pok oldErrno rb0 rbA cap PSh QSh hShlim hsp0 hsp_le hCap hBits hEmin hshlim
            hInvF hCons1F hcDotF hGrTF hspA hw19A hx22A hw23A hx24A hw25A hw26A hw27A hx28A hSimdA))
      (bs.length - (cIdx + stPhys.consumed)) stPhys rb13c rfl hInv0
      (by dsimp only [stPhys]; omega) (by dsimp only [stPhys]; omega)
      (by change (0#64).toNat + (bs.length - (cIdx + (1 + n1 + n2))) ≤ bs.length
          simp only [BitVec.toNat_ofNat]; omega)
      (by dsimp only [stPhys]; rw [show cIdx + (1 + n1 + n2) = cIdx + 1 + n1 + n2 by omega]; exact hZ2)
      rfl hw088 hw1988 hw2088 (by dsimp only [rb13c]; exact sp_sub_20b0_add_b0 rb0.sp) rfl
      rfl rfl rfl hw2688 rfl rfl
      (calleeSavedSimd_of_eq_df hSimd88)
    unfold decfloatAddr at hParse; rw [decfloatAtom_id_eq_df] at hParse
    rw [show cIdx + stPhys.consumed = cIdx + 1 + n1 + n2 by dsimp only [stPhys]; omega] at hParse
    exact Reaches.mono_pre (by unfold RShared; sep_frame) hParse
  -- Continuation at `+0078` after `decfloat_skip_zeros_50_ok`
  let RSkip : SepProp :=
    decfloatPostCode pl ∗ decfloatCode pl ∗ decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗
    decfloatParseCode pl ∗ C.hex.ctx ∗ C.ctxEx ∗ ctxSh ∗
    StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
    DecfloatSavedRegs rb0.sp rb0 ∗
    ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
    ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
    ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
    ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
    ptsToWords32 (rb0.sp - 0x2000#64) initArr ∗
    ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
    tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh
  let QSkip : BitVec 8 × Nat × Bool → BitVec 64 → SepProp := fun ⟨c1, idx1, gd1⟩ =>
    let n1 := idx1 - (cIdx + 1)
    let bs1 := (bs.drop (cIdx + 1)).drop n1
    let (c2, n2, rp0, gd2, gr2) :=
      if c1 = 0x2e#8 then
        match bs1 with
        | [] => (c1, 0, 0#64, gd1, true)
        | b :: rest =>
          let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
          (c', m + 1, rp', gd', true)
      else (c1, 0, 0#64, gd1, false)
    let initPure : DecParseState :=
      { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp0,
        lastrp := 0#32, gotdig := gd2, gotrad := gr2, c := c2, consumed := 1 + n1 + n2 }
    dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
      (decfloatPostRes ops bs cIdx
        (decfloatParseDigits initPure (bs.drop (cIdx + 1 + n1 + n2))) bits emin sign pok)
  sym_bind_regs rb50
  have hSkip := decfloat_skip_zeros_50_ok onExit pl f rpos shend dqBuf dqShend bs (cIdx + 1) emin
    rb0 RSkip QSkip hbd hNoShend
    (fun c1 idx1 gd1 rb1 hMin1 hLe1 hZ1 hsp1 hw01 hw191 hx221 hw261 hSimd1 => by
      have hrb1 : rb1 = { rb1 with sp := rb0.sp - 0x20b0#64, x22 := f } := by
        cases rb1; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx221, hsp1⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrb1))
      -- `+0078..+0084`: `cmp w0, #0x2e; mov w20, #0; mov x28, #0; b.eq 0xa4`
      sym_steps 3
      rw [hw01]
      sym_branch hEqDot
      · rw [zext32_eq_dot_iff_df] at hEqDot
        have hcDot : c1 = 0x2e#8 := of_decide_eq_true hEqDot
        have hcNe0 : c1 ≠ 0#8 := by rw [hcDot]; decide
        have hZ1' : 0#8 ∈ bs.drop idx1 := hZ1 hcNe0
        have hLt1 : idx1 < bs.length := mem_zero_drop_lt_dp bs idx1 hZ1'
        let b := bs[idx1]'hLt1
        have hDrop1 : bs.drop idx1 = b :: bs.drop (idx1 + 1) := List.drop_eq_getElem_cons hLt1
        have hIdxEq : cIdx + 1 + (idx1 - (cIdx + 1)) = idx1 := by omega
        -- `+00a4..+00b0`: `ldr x0, [x22, #8]; ldr x1, [x22, #0xb8]; cmp x0, x1; b.eq 0xc8`
        sym_steps 3
        sym_branch hEqShend
        · exfalso; exact hNoShend idx1 hLt1 (by simpa using hEqShend)
        · sep_apply (ptsTo_focus_byte_dp rpos dqBuf bs idx1 hLt1 hbd)
          sym_open_inv as ⟨Rbuf, hRestore⟩
          -- `+00b4..+00c4`: advance `rpos`, read `b`, `mov x28, #0`, `b 0xe0`
          sym_steps 5
          sep_apply hRestore
          have hZb : b ≠ 0#8 → 0#8 ∈ bs.drop (idx1 + 1) := fun hb =>
            mem_zero_drop_succ_dp hLt1 hZ1' hb
          let QFrac : BitVec 8 × Nat × BitVec 64 × Bool → BitVec 64 → SepProp :=
            fun ⟨c2, idx2, rp2, gd2⟩ =>
              let n1 := idx1 - (cIdx + 1)
              let n2 := idx2 - idx1
              let initPure : DecParseState :=
                { arr := List.replicate 2048 0#32, k := 0, j := 0, l := 0#64, rp := rp2,
                  lastrp := 0#32, gotdig := gd2, gotrad := true, c := c2, consumed := 1 + n1 + n2 }
              dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
                (decfloatPostRes ops bs cIdx
                  (decfloatParseDigits initPure (bs.drop (cIdx + 1 + n1 + n2))) bits emin sign pok)
          sym_bind_regs rbE0
          have hFrac := decfloat_skip_frac_zeros_e0_ok onExit pl f rpos shend dqBuf dqShend bs
            (idx1 + 1) emin rb0 RSkip QFrac hbd hNoShend
            (fun c2 idx2 rp2 gd2 rb2 hMin2 hLe2 hZ2 hsp2 hw02 hw192 hx222 hw262 hx282 hSimd2 => by
              -- `+010c..+0110`: `mov w20, #1; b 0x88`
              sym_steps 2
              have hIdx2Eq : cIdx + 1 + (idx1 - (cIdx + 1)) + (idx2 - idx1) = idx2 := by omega
              sym_bind_regs rb88
              have hCall88 := hAt88 c2 (idx1 - (cIdx + 1)) (idx2 - idx1) rp2 gd2 true rb88
                (by omega) (by rw [hIdx2Eq]; exact hZ2)
                hsp2 hw02 hw192 (by dsimp only [rb88]; rfl) hx222 hw262 hx282
                (calleeSavedSimd_of_eq_df hSimd2)
              rw [hIdx2Eq] at hCall88
              exact Reaches.mono_pre (by unfold RSkip; sep_perm)
                (Reaches.mono_post (fun _ => by dsimp only [QFrac]; rw [hIdx2Eq]; exact Entails.refl _) hCall88))
            (bs.length - (idx1 + 1)) b (idx1 + 1) 0#64 gd1 rbE0 rfl (Nat.le_refl _) (by omega) hZb
            rfl (by dsimp only [rbE0]; exact trunc32_zext64_byte_df b) hw191 rfl hw261 rfl
            (calleeSavedSimd_of_eq_df hSimd1)
          refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hFrac)
          intro pc'
          dsimp only [QSkip, QFrac]
          rw [List.drop_drop, hIdxEq, hDrop1]
          simp only [hcDot, ↓reduceIte]
          rcases hSF : decfloatSkipFracZeros b 0#64 gd1 (bs.drop (idx1 + 1)) with ⟨c', m, rp', gd'⟩
          dsimp only
          rw [show idx1 + 1 + m - idx1 = m + 1 by omega]
          exact Entails.refl _
      · rw [zext32_eq_dot_iff_df] at hEqDot
        have hcNeDot : c1 ≠ 0x2e#8 := of_decide_eq_false hEqDot
        have hIdxEq : cIdx + 1 + (idx1 - (cIdx + 1)) + 0 = idx1 := by omega
        sym_bind_regs rb88
        have hCall88 := hAt88 c1 (idx1 - (cIdx + 1)) 0 0#64 gd1 false rb88
          (by omega) (by rw [hIdxEq]; exact hZ1)
          rfl hw01 hw191 (by dsimp only [rb88]; rfl) rfl hw261 rfl
          (calleeSavedSimd_of_eq_df hSimd1)
        rw [hIdxEq] at hCall88
        exact Reaches.mono_pre (by dsimp only [RSkip]; sep_perm)
          (Reaches.mono_post (fun _ => by
            dsimp only [QSkip]; simp only [hcNeDot, ↓reduceIte]; rw [hIdxEq]; exact Entails.refl _) hCall88))
    (bs.length - (cIdx + 1)) c0 (cIdx + 1) false rb50 rfl (Nat.le_refl _) hLe0 hZ0
    rfl (by dsimp only [rb50]; rw [trunc32_zext64_df, trunc32_orr0_byte_df])
    (by dsimp only [rb50]; rw [trunc32_zext64_df, trunc32_orr0_df]) rfl
    (by dsimp only [rb50]; rfl)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre (by dsimp only [RSkip, DecfloatSavedRegs]; sep_perm) (Reaches.mono_post ?_ hSkip)
  intro pc'
  rcases hSZ : decfloatSkipZeros c0 false (bs.drop (cIdx + 1)) with ⟨c1, n1, gd1⟩
  rcases hS2 : (if c1 = 0x2e#8 then
      match (bs.drop (cIdx + 1)).drop n1 with
      | [] => (c1, 0, 0#64, gd1, true)
      | b :: rest =>
        let (c', m, rp', gd') := decfloatSkipFracZeros b 0#64 gd1 rest
        (c', m + 1, rp', gd', true)
    else (c1, 0, 0#64, gd1, false)) with ⟨c2, n2, rp0, gd2, gr2⟩
  have hPureEq := decfloatPure_eq_postRes ops bs cIdx c0 bits emin sign pok c1 n1 gd1 hSZ c2 n2 rp0 gd2 gr2 hS2
  dsimp only [QSkip]
  rw [show cIdx + 1 + n1 - (cIdx + 1) = n1 by omega, hS2]
  dsimp only at hPureEq ⊢
  rw [← hPureEq]
  unfold dfSpecPost
  refine sepConj_mono (Entails.refl _) (sepExists_mono fun _ => ?_)
  refine pure_sepConj_elim_left fun ⟨hcs, hv0⟩ => ?_
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ emp ∗ _)
    (Entails.trans (sepConj_mono (pure_intro hcs) (sepConj_mono (pure_intro hv0) (Entails.refl _))) (by sep_perm))

/-- Build `DecfloatIface` from `DecfloatPlacement` and `DecfloatCallees`. -/
def mkDecfloatIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk : Nat}
    (hPl : DecfloatPlacement pl)
    (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk) :
    DecfloatIface onExit pl ops addStk subStk mulStk divStk fmodStk where
  Ctx := decfloatFullCodeCtx pl ∗ C.hex.ctx ∗ C.ctxEx
  decfloat_ok := fun f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim bs cIdx oldErrno PSh QSh hShlim =>
    AbiCallOk.mono_ctx (by sep_perm)
      (decfloat_atom_ok onExit pl hPl C f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim bs cIdx oldErrno PSh QSh hShlim)

end

end VerifiedLibraries.MuslRust
