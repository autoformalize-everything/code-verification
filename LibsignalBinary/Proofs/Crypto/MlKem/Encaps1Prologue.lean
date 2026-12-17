/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust -- proof-setup: allow-public-import
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import Lean
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Prologue, Short-`ss` Error Path, Epilogue, & `SHA3-512` Setup (`Encaps1Prologue`)

Proves three reusable building blocks on `encapsulate1SerializedAtom` (`LibsignalBinary`):
1. `step_ser_epilogue` (`+0x7b74 .. +0x7ba4`): restores callee-saved registers, frees the
   `17,056`-byte (`0x42a0`) stack frame, and returns.
2. `step_ser_short_ss` (`+0x0000 .. +0x0060 -> +0x7b74 .. +0x7ba4`): proves the `ssLen < 32`
   early-error path writing `[1#8, 1#8]` to `sretPtr` without touching `SampleNTT`.
3. `step_ser_prologue` (`+0x0000 .. +0x026c -> +0x0504`): proves stack allocation, `SHA3-512(m || H(ek))`
   via `KeccakNeonContracts.keccak2_72_06_single_ok`, zero-initialization of `A^T`, and `SampleNTT`
   outer-loop register/stack setup entering `+0x0504`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  MachineRegs SepProp Dfrac Reaches AbiCallOk CalleeSavedAt CalleeSavedBytes CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add mod16_sub_aligned
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memcpy_uninit_sym_ok memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_ser ctx_memcpy ctx_memset
  ctx_keccak ctx_sampleRo roData_cst16_ptsTo dup_ctx_roData uninitSlots16
  ptsToUninit_eq_uninitSlots16 vecSlotsFrom polySlots128 polySlots128_eq_ptsTo vecs128Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts keccakSlicePairBytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (dup2x64 subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (probe_encapsulate1_serialized)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (orr_11_eq_add_11)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step (ntt768ChunkStepsTac)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_512List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (sha3_512List_length)

/-! ## 1. Stack Frame Save Area, Spills, & `SampleNTT` Entry Bundles -/

/-- The `160`-byte (`0xa0`) callee-saved register save area at `[sp + 0x4200 .. sp + 0x42a0)`. -/
@[expose] def serSaveArea (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  CalleeSavedAt (sp + 0x4200#64) [rb0.simd.v15.truncate 64, rb0.simd.v14.truncate 64] ∗
  CalleeSavedAt (sp + 0x4210#64) [rb0.simd.v13.truncate 64, rb0.simd.v12.truncate 64] ∗
  CalleeSavedAt (sp + 0x4220#64) [rb0.simd.v11.truncate 64, rb0.simd.v10.truncate 64] ∗
  CalleeSavedAt (sp + 0x4230#64) [rb0.simd.v9.truncate 64, rb0.simd.v8.truncate 64] ∗
  CalleeSavedAt (sp + 0x4240#64) [rb0.x29, rb0.x30] ∗ CalleeSavedAt (sp + 0x4250#64) [rb0.x28, rb0.x27] ∗
  CalleeSavedAt (sp + 0x4260#64) [rb0.x26, rb0.x25] ∗ CalleeSavedAt (sp + 0x4270#64) [rb0.x24, rb0.x23] ∗
  CalleeSavedAt (sp + 0x4280#64) [rb0.x22, rb0.x21] ∗ CalleeSavedAt (sp + 0x4290#64) [rb0.x20, rb0.x19]

/-- The `40`-byte (`0x28`) spilled output-pointer & slice-length area at `[sp + 0x00 .. sp + 0x28)`. -/
@[expose] def serSpillSlots (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  CalleeSavedAt sp [rb0.x5, rb0.x0] ∗ ptsTo (sp + 0x10#64) .full (leBytes64 rb0.x2) ∗
  CalleeSavedAt (sp + 0x18#64) [rb0.x3, rb0.x4]

/-- Duplicated 64-bit `seed` word `dup2x64 (word64OfBytesLE seed (8 * idx))` for `idx ∈ {0, 1, 2, 3}`. -/
@[expose] def seedDupVec (seed : List (BitVec 8)) (idx : Nat) : BitVec 128 := dup2x64 (word64OfBytesLE seed (8 * idx))

/-- The `4 × 16`-byte duplicated `seed` vectors stored at `[sp + 0x160 .. sp + 0x1a0)`. -/
@[expose] def seedDupSlots (sp : BitVec 64) (seed : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x160#64) .full (leBytes128 (seedDupVec seed 3)) ∗ ptsTo (sp + 0x170#64) .full (leBytes128 (seedDupVec seed 2)) ∗
  ptsTo (sp + 0x180#64) .full (leBytes128 (seedDupVec seed 1)) ∗ ptsTo (sp + 0x190#64) .full (leBytes128 (seedDupVec seed 0))

/-- Read-only `SampleNTT` constant & pointer spill slots in `[sp + 0x28 .. sp + 0x1a0)`. -/
@[expose] def sampleNttConstSlots (sp : BitVec 64) (seed : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x28#64) .full (leBytes64 (sp + 0xdc8#64)) ∗ ptsTo (sp + 0x30#64) .full libcrux_ml_kem_cst16_off20Atom.bytes ∗
  ptsTo (sp + 0x40#64) .full libcrux_ml_kem_cst16_off10Atom.bytes ∗ ptsToUninit (sp + 0x50#64) 8 ∗
  ptsTo (sp + 0x58#64) .full (leBytes64 ((sp + 0x8b0#64) + 11#64)) ∗ ptsToUninit (sp + 0x60#64) 0xf0 ∗
  ptsTo (sp + 0x150#64) .full libcrux_ml_kem_cst16_off0Atom.bytes ∗ seedDupSlots sp seed

/-- Live-in outer-loop register invariant at `SampleNTT` row header `+0x0504` (and `+0x026c`). -/
@[expose] def sampleNttOuterRegs (rb : MachineRegs) (pl : LinkPlacement) (sp rowVal : BitVec 64) : MachineRegs :=
  { rb with
    sp := sp, x8 := rowVal, x19 := pl.atomAddr keccakRcAtom.id, x20 := sp + 0x10d0#64, x21 := sp + 0x30c0#64,
    x23 := sp + 0x9b8#64, x24 := 544#64, x25 := sp + 0x37c8#64, x26 := (sp + 0x36c0#64) + 11#64,
    x27 := 256#64, x28 := sp + 0x36c0#64, x29 := sp + 0x4240#64 }

/-! ## 2. Shared Frame Allocation (`+0x0000 .. +0x0050`) & Epilogue (`+0x7b74 .. +0x7ba4`) -/

private theorem merge_probed_frame (sp0 : BitVec 64) :
    let spSave := sp0 - 0xa0#64; let sp1 := spSave - 4096#64; let sp2 := sp1 - 4096#64
    let sp3 := sp2 - 4096#64; let sp4 := sp3 - 4096#64; let sp := sp4 - 0x200#64
    (ptsToUninit sp 512 ∗ ptsToUninit sp4 4096 ∗ ptsToUninit sp3 4096 ∗ ptsToUninit sp2 4096 ∗ ptsToUninit sp1 4096) =
    ptsToUninit (sp0 - 17056#64) 16896 := by
  intro spSave sp1 sp2 sp3 sp4 sp
  have hsp_eq : sp = sp0 - 17056#64 := by dsimp [sp, sp4, sp3, sp2, sp1, spSave]; bv_omega
  have m1 : (ptsToUninit sp 512 ∗ ptsToUninit sp4 4096) = ptsToUninit sp 4608 := by
    rw [show sp4 = sp + 512#64 by dsimp [sp]; bv_omega]; exact (ptsToUninit_add (by decide)).symm
  have m2 : (ptsToUninit sp 4608 ∗ ptsToUninit sp3 4096) = ptsToUninit sp 8704 := by
    rw [show sp3 = sp + 4608#64 by dsimp [sp, sp4]; bv_omega]; exact (ptsToUninit_add (by decide)).symm
  have m3 : (ptsToUninit sp 8704 ∗ ptsToUninit sp2 4096) = ptsToUninit sp 12800 := by
    rw [show sp2 = sp + 8704#64 by dsimp [sp, sp4, sp3]; bv_omega]; exact (ptsToUninit_add (by decide)).symm
  have m4 : (ptsToUninit sp 12800 ∗ ptsToUninit sp1 4096) = ptsToUninit sp 16896 := by
    rw [show sp1 = sp + 12800#64 by dsimp [sp, sp4, sp3, sp2]; bv_omega]; exact (ptsToUninit_add (by decide)).symm
  calc (ptsToUninit sp 512 ∗ ptsToUninit sp4 4096 ∗ ptsToUninit sp3 4096 ∗ ptsToUninit sp2 4096 ∗ ptsToUninit sp1 4096)
    _ = ((ptsToUninit sp 512 ∗ ptsToUninit sp4 4096) ∗ ptsToUninit sp3 4096 ∗ ptsToUninit sp2 4096 ∗ ptsToUninit sp1 4096) := by sep_perm
    _ = ((ptsToUninit sp 4608 ∗ ptsToUninit sp3 4096) ∗ ptsToUninit sp2 4096 ∗ ptsToUninit sp1 4096) := by rw [m1]; sep_perm
    _ = ((ptsToUninit sp 8704 ∗ ptsToUninit sp2 4096) ∗ ptsToUninit sp1 4096) := by rw [m2]; sep_perm
    _ = ptsToUninit (sp0 - 17056#64) 16896 := by rw [m3, m4, hsp_eq]

private theorem saveArea_shift (sp0 : BitVec 64) (rb0 : MachineRegs) :
    let spSave := sp0 - 160#64; let sp := sp0 - 17056#64
    (CalleeSavedAt spSave [rb0.simd.v15.truncate 64, rb0.simd.v14.truncate 64] ∗
     CalleeSavedAt (spSave + 0x10#64) [rb0.simd.v13.truncate 64, rb0.simd.v12.truncate 64] ∗
     CalleeSavedAt (spSave + 0x20#64) [rb0.simd.v11.truncate 64, rb0.simd.v10.truncate 64] ∗
     CalleeSavedAt (spSave + 0x30#64) [rb0.simd.v9.truncate 64, rb0.simd.v8.truncate 64] ∗
     CalleeSavedAt (spSave + 0x40#64) [rb0.x29, rb0.x30] ∗ CalleeSavedAt (spSave + 0x50#64) [rb0.x28, rb0.x27] ∗
     CalleeSavedAt (spSave + 0x60#64) [rb0.x26, rb0.x25] ∗ CalleeSavedAt (spSave + 0x70#64) [rb0.x24, rb0.x23] ∗
     CalleeSavedAt (spSave + 0x80#64) [rb0.x22, rb0.x21] ∗ CalleeSavedAt (spSave + 0x90#64) [rb0.x20, rb0.x19]) =
    serSaveArea sp rb0 := by
  intro spSave sp; have s0 : spSave = sp + 0x4200#64 := by dsimp [spSave, sp]; bv_omega
  have add_s : ∀ (k : Nat), spSave + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (0x4200 + k) := by
    intro k; rw [s0, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold serSaveArea
  rw [add_s 0x10, add_s 0x20, add_s 0x30, add_s 0x40, add_s 0x50,
      add_s 0x60, add_s 0x70, add_s 0x80, add_s 0x90, s0]

private theorem split_uninit_160 (base : BitVec 64) :
    ptsToUninit base 160 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 0x10#64) 16 ∗
       ptsToUninit (base + 0x20#64) 16 ∗ ptsToUninit (base + 0x30#64) 16 ∗
       ptsToUninit (base + 0x40#64) 16 ∗ ptsToUninit (base + 0x50#64) 16 ∗
       ptsToUninit (base + 0x60#64) 16 ∗ ptsToUninit (base + 0x70#64) 16 ∗
       ptsToUninit (base + 0x80#64) 16 ∗ ptsToUninit (base + 0x90#64) 16) := by
  have sp16 : ∀ (a : BitVec 64) (k : Nat), 16 + k ≤ 2 ^ 64 →
      ptsToUninit a (16 + k) = (ptsToUninit a 16 ∗ ptsToUninit (a + 0x10#64) k) :=
    fun _ _ h => ptsToUninit_add h
  have ao : ∀ (m : Nat), (base + BitVec.ofNat 64 m) + 0x10#64 = base + BitVec.ofNat 64 (m + 16) := by
    intro m; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show (160 : Nat) = 16 + 144 from rfl, sp16 _ _ (by decide),
      show (144 : Nat) = 16 + 128 from rfl, sp16 _ _ (by decide), ao 0x10,
      show (128 : Nat) = 16 + 112 from rfl, sp16 _ _ (by decide), ao 0x20,
      show (112 : Nat) = 16 + 96 from rfl, sp16 _ _ (by decide), ao 0x30,
      show (96 : Nat) = 16 + 80 from rfl, sp16 _ _ (by decide), ao 0x40,
      show (80 : Nat) = 16 + 64 from rfl, sp16 _ _ (by decide), ao 0x50]
  conv => lhs; rhs; rhs; rhs; rhs; rhs; rhs; arg 2; rw [show (64 : Nat) = 16 + 48 from rfl]
  rw [sp16 _ _ (by decide), ao 0x60,
      show (48 : Nat) = 16 + 32 from rfl, sp16 _ _ (by decide), ao 0x70,
      show (32 : Nat) = 16 + 16 from rfl, sp16 _ _ (by decide), ao 0x80]

private theorem step_probe_ser {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {cap : Nat} {P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 16384 ≤ cap)
    (hcont :
      let sp1 := rb.sp - 4096#64
      let sp2 := sp1 - 4096#64
      let sp3 := sp2 - 4096#64
      let sp4 := sp3 - 4096#64
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn { rb with sp := sp4 } ∗
          StackBelow sp4 (cap - 16384) ∗
          ptsToUninit sp4 4096 ∗ ptsToUninit sp3 4096 ∗
          ptsToUninit sp2 4096 ∗ ptsToUninit sp1 4096 ∗
          (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗ R)) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x2c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗
        StackBelow rb.sp cap ∗ R) post := by
  have hpre :
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗
        StackBelow rb.sp cap ∗ R) =
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (P1 ∗ P2 ∗ P3 ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8 ∗ P9 ∗ P10 ∗ R)) := by sep_perm
  rw [hpre]
  unfold encapsulate1SerializedAtom at hcont ⊢
  exact probe_encapsulate1_serialized (ctx_ser pl) hsp hcap (by
    dsimp only at hcont ⊢
    refine Reaches.mono_pre (by sep_cancel) hcont)

/-- Shared prologue frame allocation (`+0x0000 .. +0x0050`): saves `d8..d15, x19..x30`, probes
`4 × 4096` B, allocates `512` B, and passes a plain variable `sp` with `rb0.sp - 17056#64 = sp`. -/
theorem step_ser_alloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 17056 ≤ cap)
    (hcont : ∀ (sp : BitVec 64),
      rb0.sp - 17056#64 = sp → 17056 ≤ rb0.sp.toNat → sp.toNat % 16 = 0 → sp.toNat + 17056 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x50#64)
        (Encaps1LoadedCtx pl ∗ regsOwn { rb0 with sp := sp, x29 := sp + 0x4240#64 } ∗
          StackBelow sp (cap - 17056) ∗ ptsToUninit sp 16896 ∗ serSaveArea sp rb0 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id)
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ R) post := by
  have hperm_sb :
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ R) =
      (StackBelow rb0.sp cap ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ R)) := by sep_perm
  rw [hperm_sb]
  refine Reaches.alloc_stack_frame (frame := 17056) hcap fun hsp_ge =>
    Reaches.free_stack_frame_uninit_eq hsp_ge (Nat.sub_add_cancel hcap) ?_
  rw [← hperm_sb]; sym_stack_alloc 160
  rw [show BitVec.ofNat 64 160 = 160#64 from rfl, split_uninit_160 (rb0.sp - 160#64)]
  sym_block to 0x2c
  apply step_probe_ser (mod16_sub_aligned hsp0 rfl) (by omega)
  dsimp only; sym_stack_alloc 512; sym_step
  have hsp_eq : (((((rb0.sp - 160#64) - 4096#64) - 4096#64) - 4096#64) - 4096#64) - 512#64 =
      rb0.sp - 17056#64 := by bv_omega
  have hx29_eq : (rb0.sp - 160#64) + 64#64 = (rb0.sp - 17056#64) + 0x4240#64 := by bv_omega
  have hcap_eq : cap - 160 - 16384 - 512 = cap - 17056 := by omega
  have hsp_align : (rb0.sp - 17056#64).toNat % 16 = 0 := mod16_sub_aligned hsp0 rfl
  have hsp_bnd : (rb0.sp - 17056#64).toNat + 17056 ≤ 2 ^ 64 := by
    have hlt := rb0.sp.isLt
    have hle : 17056#64 ≤ rb0.sp := BitVec.le_def.mpr (by change 17056 ≤ rb0.sp.toNat; exact hsp_ge)
    rw [BitVec.toNat_sub_of_le hle]
    change rb0.sp.toNat - 17056 + 17056 ≤ 2 ^ 64
    omega
  have hm := merge_probed_frame rb0.sp
  dsimp only at hm
  have hsa := saveArea_shift rb0.sp rb0
  dsimp only at hsa
  refine Reaches.mono_pre ?_ (hcont (rb0.sp - 17056#64) rfl hsp_ge hsp_align hsp_bnd)
  rw [show BitVec.ofNat 64 512 = 512#64 from rfl, hsp_eq, hx29_eq, hcap_eq]
  have hm' :
      (ptsToUninit (rb0.sp - 17056#64) 512 ∗
        ptsToUninit ((((rb0.sp - 160#64) - 4096#64) - 4096#64) - 4096#64 - 4096#64) 4096 ∗
        ptsToUninit (((rb0.sp - 160#64) - 4096#64) - 4096#64 - 4096#64) 4096 ∗
        ptsToUninit ((rb0.sp - 160#64) - 4096#64 - 4096#64) 4096 ∗
        ptsToUninit ((rb0.sp - 160#64) - 4096#64) 4096) =
      ptsToUninit (rb0.sp - 17056#64) 16896 := by
    conv => lhs; arg 1; arg 1; rw [← hsp_eq]
    exact hm
  rw [← hm', ← hsa]
  dsimp only [CalleeSavedAt, CalleeSavedBytes]
  sep_cancel

private def epilogueBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x7b74 0x34
private def epilogueSubAtom := subAtom 240 epilogueBytes
private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

set_option maxRecDepth 262144 in
private theorem codeAtomLoaded_epilogue (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded epilogueSubAtom
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 240) (start := 0x7b74) (len := 0x34)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

/-- Shared epilogue (`+0x7b74 .. +0x7ba4`): deallocates `16,896` B, restores `d8..d15, x19..x30`,
frees the `17,056`-B frame back into `StackBelow rb0.sp cap`, and returns to `rb0.x30`. -/
theorem step_ser_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rb : MachineRegs) {sp : BitVec 64} {cap : Nat} {Q : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_def : rb0.sp - 17056#64 = sp)
    (hsp_ge : 17056 ≤ rb0.sp.toNat) (hcap : 17056 ≤ cap) (hrb_sp : rb.sp = sp) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp (cap - 17056) ∗
        ptsToUninit sp 16896 ∗ serSaveArea sp rb0 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ Q) := by
  subst hsp_def; rw [show rb = { rb with sp := rb0.sp - 17056#64 } by cases rb; simp_all]
  rw [← saveArea_shift rb0.sp rb0]; dsimp only [CalleeSavedAt, CalleeSavedBytes]
  let plSub := shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64)
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x7b74#64 = plSub.atomAddr epilogueSubAtom.id from rfl]
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (codeAtomLoaded_epilogue pl)) ?_
  sym_block to 0x30; sym_stack_free; sym_ret

/-! ## 3. Short-`ss` Error Path (`x6.toNat < 32`, `+0x0000 -> +0x7ba4`) -/

/-- When `rb0.x6.toNat < 32`, `encapsulate1_serialized` writes `[1#8, 1#8]` to `rb0.x0` (`sretPtr`)
and returns immediately via `+0x7b74 .. +0x7ba4` without touching `SampleNTT`. -/
theorem step_ser_short_ss {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {cap : Nat} {Q : SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 17056 ≤ cap) (hss : rb0.x6.toNat < 32) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id)
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ ptsToUninit rb0.x0 2 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗ ptsTo rb0.x0 .full [1#8, 1#8] ∗ Q) := by
  refine step_ser_alloc (R := ptsToUninit rb0.x0 2 ∗ Q) rb0 hsp0 hcap
    fun sp hsp_def hsp_ge _hsp_align _hsp_bnd => ?_
  sym_step; sym_branch hbr
  · exfalso; simp [BitVec.le_def] at hbr; omega
  · sym_block to 0x7b74
    refine Reaches.mono_pre ?_
      (step_ser_epilogue (Q := ptsTo rb0.x0 .full [1#8, 1#8] ∗ Q)
        rb0 { rb0 with x8 := 257#64, sp := sp, x29 := sp + 0x4240#64, pstate := AtomSep.subPState rb0.x6 32#64 }
        hsp0 hsp_def hsp_ge hcap rfl)
    sep_cancel

/-! ## 4. Valid Prologue, `SHA3-512(m || pkHash)`, `A^T` Zeroing, & `SampleNTT` Setup (`+0x0000 -> +0x0504`) -/

private theorem split_uninit_prologue (sp : BitVec 64) :
    ptsToUninit sp 16896 =
      (ptsToUninit sp 16 ∗ ptsToUninit (sp + 0x10#64) 8 ∗ ptsToUninit (sp + 0x18#64) 16 ∗
       ptsToUninit (sp + 0x28#64) 8 ∗ ptsToUninit (sp + 0x30#64) 16 ∗ ptsToUninit (sp + 0x40#64) 16 ∗
       ptsToUninit (sp + 0x50#64) 8 ∗ ptsToUninit (sp + 0x58#64) 8 ∗ ptsToUninit (sp + 0x60#64) 0xf0 ∗
       ptsToUninit (sp + 0x150#64) 16 ∗ ptsToUninit (sp + 0x160#64) 32 ∗
       ptsToUninit (sp + 0x180#64) 32 ∗ ptsToUninit (sp + 0x1a0#64) 0x710 ∗
       ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗ ptsToUninit (sp + 0x8d0#64) 16 ∗
       ptsToUninit (sp + 0x8e0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 0x7e0 ∗
       ptsToUninit (sp + 0x10d0#64) 16 ∗ ptsToUninit (sp + 0x10e0#64) 16 ∗ ptsToUninit (sp + 0x10f0#64) 16 ∗
       ptsToUninit (sp + 0x1100#64) 16 ∗ ptsToUninit (sp + 0x1110#64) 0x3c0 ∗
       ptsToUninit (sp + 0x14d0#64) 0x200 ∗ ptsToUninit (sp + 0x16d0#64) 0x3c0 ∗
       ptsToUninit (sp + 0x1a90#64) 16 ∗ ptsToUninit (sp + 0x1aa0#64) 16 ∗ ptsToUninit (sp + 0x1ab0#64) 16 ∗
       ptsToUninit (sp + 0x1ac0#64) 16 ∗ ptsToUninit (sp + 0x1ad0#64) 64 ∗ ptsToUninit (sp + 0x1b10#64) 0x5c0 ∗
       ptsToUninit (sp + 0x20d0#64) 0x600 ∗ ptsToUninit (sp + 0x26d0#64) 0x600 ∗
       ptsToUninit (sp + 0x2cd0#64) 0x9f0 ∗ ptsToUninit (sp + 0x36c0#64) 8 ∗ ptsToUninit (sp + 0x36c8#64) 8 ∗
       ptsToUninit (sp + 0x36d0#64) 8 ∗ ptsToUninit (sp + 0x36d8#64) 8 ∗ ptsToUninit (sp + 0x36e0#64) 0xb20) := by
  have split_at : ∀ (a : BitVec 64) (m k : Nat), m + k ≤ 2 ^ 64 →
      ptsToUninit a (m + k) = (ptsToUninit a m ∗ ptsToUninit (a + BitVec.ofNat 64 m) k) := fun _ _ _ h => ptsToUninit_add h
  have add_off : ∀ (m k : Nat), (sp + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (m + k) := by
    intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show (16896 : Nat) = 16 + 16880 from rfl, split_at _ _ _ (by decide),
      show (16880 : Nat) = 8 + 16872 from rfl, split_at _ _ _ (by decide), add_off 0x10 8,
      show (16872 : Nat) = 16 + 16856 from rfl, split_at _ _ _ (by decide), add_off 0x18 16,
      show (16856 : Nat) = 8 + 16848 from rfl, split_at _ _ _ (by decide), add_off 0x28 8,
      show (16848 : Nat) = 16 + 16832 from rfl, split_at _ _ _ (by decide), add_off 0x30 16,
      show (16832 : Nat) = 16 + 16816 from rfl, split_at _ _ _ (by decide), add_off 0x40 16,
      show (16816 : Nat) = 8 + 16808 from rfl, split_at _ _ _ (by decide), add_off 0x50 8,
      show (16808 : Nat) = 8 + 16800 from rfl, split_at _ _ _ (by decide), add_off 0x58 8,
      show (16800 : Nat) = 0xf0 + 16560 from rfl, split_at _ _ _ (by decide), add_off 0x60 0xf0,
      show (16560 : Nat) = 16 + 16544 from rfl, split_at _ _ _ (by decide), add_off 0x150 16,
      show (16544 : Nat) = 32 + 16512 from rfl, split_at _ _ _ (by decide), add_off 0x160 32,
      show (16512 : Nat) = 32 + 16480 from rfl, split_at _ _ _ (by decide), add_off 0x180 32,
      show (16480 : Nat) = 0x710 + 14672 from rfl, split_at _ _ _ (by decide), add_off 0x1a0 0x710,
      show (14672 : Nat) = 16 + 14656 from rfl, split_at _ _ _ (by decide), add_off 0x8b0 16,
      show (14656 : Nat) = 16 + 14640 from rfl, split_at _ _ _ (by decide), add_off 0x8c0 16,
      show (14640 : Nat) = 16 + 14624 from rfl, split_at _ _ _ (by decide), add_off 0x8d0 16,
      show (14624 : Nat) = 16 + 14608 from rfl, split_at _ _ _ (by decide), add_off 0x8e0 16,
      show (14608 : Nat) = 0x7e0 + 12592 from rfl, split_at _ _ _ (by decide), add_off 0x8f0 0x7e0]
  rw [show (12592 : Nat) = 16 + 12576 from rfl, split_at _ _ _ (by decide), add_off 0x10d0 16,
      show (12576 : Nat) = 16 + 12560 from rfl, split_at _ _ _ (by decide), add_off 0x10e0 16,
      show (12560 : Nat) = 16 + 12544 from rfl, split_at _ _ _ (by decide), add_off 0x10f0 16,
      show (12544 : Nat) = 16 + 12528 from rfl, split_at _ _ _ (by decide), add_off 0x1100 16,
      show (12528 : Nat) = 0x3c0 + 11568 from rfl, split_at _ _ _ (by decide), add_off 0x1110 0x3c0,
      show (11568 : Nat) = 0x200 + 11056 from rfl, split_at _ _ _ (by decide), add_off 0x14d0 0x200,
      show (11056 : Nat) = 0x3c0 + 10096 from rfl, split_at _ _ _ (by decide), add_off 0x16d0 0x3c0,
      show (10096 : Nat) = 16 + 10080 from rfl, split_at _ _ _ (by decide), add_off 0x1a90 16,
      show (10080 : Nat) = 16 + 10064 from rfl, split_at _ _ _ (by decide), add_off 0x1aa0 16,
      show (10064 : Nat) = 16 + 10048 from rfl, split_at _ _ _ (by decide), add_off 0x1ab0 16,
      show (10048 : Nat) = 16 + 10032 from rfl, split_at _ _ _ (by decide), add_off 0x1ac0 16,
      show (10032 : Nat) = 64 + 9968 from rfl, split_at _ _ _ (by decide), add_off 0x1ad0 64,
      show (9968 : Nat) = 0x5c0 + 8496 from rfl, split_at _ _ _ (by decide), add_off 0x1b10 0x5c0,
      show (8496 : Nat) = 0x600 + 6960 from rfl, split_at _ _ _ (by decide), add_off 0x20d0 0x600,
      show (6960 : Nat) = 0x600 + 5424 from rfl, split_at _ _ _ (by decide), add_off 0x26d0 0x600,
      show (5424 : Nat) = 0x9f0 + 2880 from rfl, split_at _ _ _ (by decide), add_off 0x2cd0 0x9f0,
      show (2880 : Nat) = 8 + 2872 from rfl, split_at _ _ _ (by decide), add_off 0x36c0 8,
      show (2872 : Nat) = 8 + 2864 from rfl, split_at _ _ _ (by decide), add_off 0x36c8 8,
      show (2864 : Nat) = 8 + 2856 from rfl, split_at _ _ _ (by decide), add_off 0x36d0 8,
      show (2856 : Nat) = 8 + 0xb20 from rfl, split_at _ _ _ (by decide), add_off 0x36d8 8]

private theorem leBytes128_pair_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 by simp [hbs], List.take_append_drop]

private theorem lane64_word128_0 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) 0 = word64OfBytesLE bs off := by
  dsimp only [lane64, word128OfBytesLE]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', show 64 * (0 : Fin 2).val + k = k from Nat.zero_add k, BitVec.getLsbD_append]
  simp [hk]

private theorem lane64_word128_1 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) 1 = word64OfBytesLE bs (off + 8) := by
  dsimp only [lane64, word128OfBytesLE]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', show 64 * (1 : Fin 2).val + k = 64 + k from rfl, BitVec.getLsbD_append]
  simp [hk]

private theorem sp_off_bnd {sp off : BitVec 64} {len : Nat}
    (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hlen : 0 < len) (h : off.toNat + len ≤ 17056) :
    (sp + off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega

private def pro0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x64 0x94
private def pro1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0xfc 0xb4

set_option maxRecDepth 262144 in
private theorem codeAtomLoaded_pro0 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 241 pro0Bytes)
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x64#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 241) (start := 0x64) (len := 0x94)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

set_option maxRecDepth 262144 in
private theorem codeAtomLoaded_pro1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 242 pro1Bytes)
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xfc#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 242) (start := 0xfc) (len := 0xb4)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

private theorem word128OfBytesLE_readSlice_16 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word128OfBytesLE bs off := by
  have h1 : leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) = (bs.drop off).take 16 := by
    dsimp only [AtomSep.Pure.readSlice]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp; omega), List.drop_zero, List.take_take, Nat.min_self]
  have hc := congrArg (fun l => word128OfBytesLE l 0) (h1.trans (AtomSep.Pure.leBytes128_word128OfBytesLE h).symm)
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128] at hc; exact hc

private theorem vecs128Bytes_zero_32 : vecs128Bytes (fun _ => 0#128) = List.replicate 512 0#8 := by decide

section GrabRegsMeta
open Lean Meta Elab Tactic

private meta partial def findRegsOwnInSep? (e : Expr) : Option Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    (findRegsOwnInSep? (ec.getArg! 0)).orElse fun _ => findRegsOwnInSep? (ec.getArg! 1)
  else if ec.isAppOfArity ``AtomSep.regsOwn 1 then some (ec.getArg! 0) else none

elab "grab_regs_own" id:ident : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let some rbExpr := findRegsOwnInSep? (tgt.getArg! 2) | throwError "grab_regs_own: no regsOwn found"
  let g ← getMainGoal
  let g' ← g.define id.getId (mkConst ``AtomSep.MachineRegs) rbExpr
  let (_, g'') ← g'.intro1P
  replaceMainGoal [g'']
end GrabRegsMeta

private theorem step_prologue_ro_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp hdrPtr : BitVec 64} {dqHdr : Dfrac} {seed : List (BitVec 8)}
    {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hseed : seed.length = 32)
    (hrb : rb.sp = sp ∧ rb.x19 = sp + 0x36c0#64 ∧ rb.x20 = sp + 0x10d0#64 ∧ rb.x21 = hdrPtr ∧
      rb.x23 = sp + 0x9b8#64 ∧ rb.x24 = sp + 0x8b0#64 ∧ rb.x25 = sp + 0x37c8#64 ∧
      rb.x28 = sp + 0x36c0#64 ∧ rb.x29 = sp + 0x4240#64)
    (hcont : ∀ rbP : MachineRegs,
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp 0#64) ∗
          ptsTo hdrPtr dqHdr seed ∗ sampleNttConstSlots sp seed ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1f4#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo hdrPtr dqHdr seed ∗
        ptsToUninit (sp + 0x28#64) 8 ∗ ptsToUninit (sp + 0x30#64) 16 ∗ ptsToUninit (sp + 0x40#64) 16 ∗
        ptsToUninit (sp + 0x50#64) 8 ∗ ptsToUninit (sp + 0x58#64) 8 ∗ ptsToUninit (sp + 0x60#64) 0xf0 ∗
        ptsToUninit (sp + 0x150#64) 16 ∗ ptsToUninit (sp + 0x160#64) 32 ∗ ptsToUninit (sp + 0x180#64) 32 ∗ Q) post := by
  rcases hrb with ⟨hsp, hx19, hx20, hx21, hx23, hx24, hx25, hx28, hx29⟩
  have hro0 := (ctx_sampleRo pl).trans ((AtomSep.sepConj_elim_left _ _).trans
    (roData_cst16_ptsTo (val := word128OfBytesLE libcrux_ml_kem_cst16_off0Atom.bytes 0)))
  have hro10 := (ctx_sampleRo pl).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_left _ _).trans (roData_cst16_ptsTo (val := word128OfBytesLE libcrux_ml_kem_cst16_off10Atom.bytes 0))))
  have hro20 := (ctx_sampleRo pl).trans ((AtomSep.sepConj_elim_right _ _).trans
    ((AtomSep.sepConj_elim_right _ _).trans (roData_cst16_ptsTo (val := word128OfBytesLE libcrux_ml_kem_cst16_off20Atom.bytes 0))))
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData hro0)) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _ (dup_ctx_roData hro10))) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (AtomSep.sepConj_mono_left _
    (AtomSep.sepConj_mono_left _ (dup_ctx_roData hro20)))) ?_
  rw [show rb = { rb with
      sp := sp, x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x21 := hdrPtr,
      x23 := sp + 0x9b8#64, x24 := sp + 0x8b0#64, x25 := sp + 0x37c8#64, x28 := sp + 0x36c0#64,
      x29 := sp + 0x4240#64 } by cases rb; simp_all]
  ntt768_chunk_steps to 0x504
  have hxdc8 : Add.add (sp + 0x8b0#64) 1304#64 = sp + 0xdc8#64 := by
    change (sp + 0x8b0#64) + 1304#64 = sp + 0xdc8#64; rw [BitVec.add_assoc]; rfl
  have hx30c0 : Add.add (sp + 12288#64) 192#64 = sp + 0x30c0#64 := by
    change (sp + 12288#64) + 192#64 = sp + 0x30c0#64; rw [BitVec.add_assoc]; rfl
  have horr1 : (sp + 0x8b0#64) ||| 11#64 = (sp + 0x8b0#64) + 11#64 :=
    orr_11_eq_add_11 (by rw [BitVec.toNat_add, show (0x8b0#64 : BitVec 64).toNat = 2224 from rfl]; omega)
  have horr2 : (sp + 0x36c0#64) ||| 11#64 = (sp + 0x36c0#64) + 11#64 :=
    orr_11_eq_add_11 (by rw [BitVec.toNat_add, show (0x36c0#64 : BitVec 64).toNat = 14016 from rfl]; omega)
  simp only [hxdc8, hx30c0, horr1, horr2, lane64_word128_0, lane64_word128_1, Nat.zero_add,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 11#64) = 11#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 544#64) = 544#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 256#64) = 256#64 from rfl]
  rw [show leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off0Atom.bytes 0) = libcrux_ml_kem_cst16_off0Atom.bytes by decide,
      show leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off10Atom.bytes 0) = libcrux_ml_kem_cst16_off10Atom.bytes by decide,
      show leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off20Atom.bytes 0) = libcrux_ml_kem_cst16_off20Atom.bytes by decide]
  have hs160 : ptsTo (sp + 0x160#64) .full (leBytes128 (seedDupVec seed 3) ++ leBytes128 (seedDupVec seed 2)) =
      (ptsTo (sp + 0x160#64) .full (leBytes128 (seedDupVec seed 3)) ∗
       ptsTo (sp + 0x170#64) .full (leBytes128 (seedDupVec seed 2))) := by
    rw [ptsTo_append (by simp), AtomSep.length_leBytes128,
        show (sp + 0x160#64) + BitVec.ofNat 64 16 = sp + 0x170#64 by rw [BitVec.add_assoc]; rfl]
  have hs180 : ptsTo (sp + 0x180#64) .full (leBytes128 (seedDupVec seed 1) ++ leBytes128 (seedDupVec seed 0)) =
      (ptsTo (sp + 0x180#64) .full (leBytes128 (seedDupVec seed 1)) ∗
       ptsTo (sp + 0x190#64) .full (leBytes128 (seedDupVec seed 0))) := by
    rw [ptsTo_append (by simp), AtomSep.length_leBytes128,
        show (sp + 0x180#64) + BitVec.ofNat 64 16 = sp + 0x190#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [seedDupVec] at hs160 hs180
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl] at hs160 hs180
  sep_rw [hs160, hs180]
  grab_regs_own rbEnd
  refine Reaches.bupd_left ?_ (hcont rbEnd)
  unfold sampleNttConstSlots seedDupSlots seedDupVec
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl]
  sep_frame

/-- Valid prologue (`+0x0000 .. +0x026c -> +0x0504`) when `32 ≤ rb0.x6.toNat`:
allocates the `17,056`-B frame, computes `hashed = sha3_512List (randBytes ++ hdr64.drop 32)`,
stores `ss = hashed.take 32` at `sp + 0x1a90` and `coins = hashed.drop 32` at `sp + 0x1ab0`,
zeroes `A^T` (`4,608` B at `sp + 0x1ad0`), spills `seed = hdr64.take 32` and `.rodata` constants,
and jumps to `+0x0504` with `x8 = 0#64`. -/
theorem step_ser_prologue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (rb0 : MachineRegs) {cap : Nat} {dqHdr dqRand : Dfrac}
    {hdr64 randBytes : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 18192 ≤ cap) (hss : 32 ≤ rb0.x6.toNat)
    (hhdr : hdr64.length = 64) (hrand : randBytes.length = 32)
    (hcont : ∀ (sp : BitVec 64),
      let hashed := sha3_512List (randBytes ++ hdr64.drop 32)
      rb0.sp - 17056#64 = sp → 17056 ≤ rb0.sp.toNat → sp.toNat % 16 = 0 → sp.toNat + 17056 ≤ 2 ^ 64 →
      ∀ rbP : MachineRegs,
        Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
          (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp 0#64) ∗
            StackBelow sp (cap - 17056) ∗ serSpillSlots sp rb0 ∗
            sampleNttConstSlots sp (hdr64.take 32) ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
            ptsTo (sp + 0x1a90#64) .full (hashed.take 32) ∗
            ptsTo (sp + 0x1ab0#64) .full (hashed.drop 32) ∗
            ptsTo (sp + 0x1ad0#64) .full (List.replicate 4608 0#8) ∗
            ptsToUninit (sp + 0x2cd0#64) 0x1530 ∗ serSaveArea sp rb0 ∗
            ptsTo rb0.x1 dqHdr hdr64 ∗ ptsTo rb0.x2 dqRand randBytes ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id)
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo rb0.x1 dqHdr hdr64 ∗ ptsTo rb0.x2 dqRand randBytes ∗ R) post := by
  refine step_ser_alloc (R := ptsTo rb0.x1 dqHdr hdr64 ∗ ptsTo rb0.x2 dqRand randBytes ∗ R)
    rb0 hsp0 (by omega) fun sp hsp_def hsp_ge hsp_align hsp_bnd => ?_
  sym_step; sym_branch hbr
  · rw [split_uninit_prologue sp]
    have hhdr_split : ptsTo rb0.x1 dqHdr hdr64 =
        (ptsTo rb0.x1 dqHdr (hdr64.take 32) ∗ ptsTo (rb0.x1 + 32#64) dqHdr (hdr64.drop 32)) := by
      conv => lhs; rw [← List.take_append_drop 32 hdr64]
      rw [ptsTo_append (by simp [hhdr]), show (hdr64.take 32).length = 32 by simp [hhdr]]
    rw [hhdr_split]
    refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (codeAtomLoaded_pro0 pl))) ?_
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x64#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x64#64)).atomAddr (subAtom 241 pro0Bytes).id from rfl]
    ntt768_chunk_steps to 0x94
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x64#64)).atomAddr (subAtom 241 pro0Bytes).id + 0x94#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0xf8#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x64#64) + 0x94#64 = _; rw [BitVec.add_assoc]; rfl]
    -- Assemble inputs for `keccak2_72_06_single_ok` at `+0x00f8`
    have hven_00f8 := hpl.ven_00f8
    have hcall_sha3 := AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_72_06_single_ok onExit .full .full (sp + 0x8b0#64) (randBytes ++ hdr64.drop 32))
    have hp_len : (List.drop 32 hdr64).length = 32 := by simp [hhdr]
    have hmsg_eq :
        (ptsTo (sp + 0x8b0#64) .full (leBytes128 (word128OfBytesLE randBytes 0)) ∗
         ptsTo (sp + 0x8c0#64) .full (leBytes128 (word128OfBytesLE randBytes 16)) ∗
         ptsTo (sp + 0x8d0#64) .full (leBytes128 (word128OfBytesLE (hdr64.drop 32) 0)) ∗
         ptsTo (sp + 0x8e0#64) .full (leBytes128 (word128OfBytesLE (hdr64.drop 32) 16))) =
        ptsTo (sp + 0x8b0#64) .full (randBytes ++ hdr64.drop 32) := by
      rw [ptsTo_append (by simp [hrand, hp_len]),
          show (sp + 0x8b0#64) + BitVec.ofNat 64 randBytes.length = sp + 0x8d0#64 by
            rw [hrand, BitVec.add_assoc]; rfl]
      conv => rhs; rw [← leBytes128_pair_32 hrand, ← leBytes128_pair_32 hp_len]
      rw [ptsTo_append (by simp), ptsTo_append (by simp)]; simp only [AtomSep.length_leBytes128]
      rw [show (sp + 0x8b0#64) + BitVec.ofNat 64 16 = sp + 0x8c0#64 by rw [BitVec.add_assoc]; rfl,
          show (sp + 0x8d0#64) + BitVec.ofNat 64 16 = sp + 0x8e0#64 by rw [BitVec.add_assoc]; rfl]
      sep_perm
    have hdesc_eq :
        (ptsTo (sp + 0x36c0#64) .full (leBytes64 (sp + 0x8b0#64)) ∗
         ptsTo (sp + 0x36c8#64) .full (leBytes64 64#64) ∗
         ptsTo (sp + 0x36d0#64) .full (leBytes64 (sp + 0x8b0#64)) ∗
         ptsTo (sp + 0x36d8#64) .full (leBytes64 64#64)) =
        ptsTo (sp + 0x36c0#64) .full
          (keccakSlicePairBytes (sp + 0x8b0#64) (randBytes.length + (List.drop 32 hdr64).length)
            (sp + 0x8b0#64) (randBytes.length + (List.drop 32 hdr64).length)) := by
      rw [hrand, hp_len]; unfold keccakSlicePairBytes
      rw [List.append_assoc, List.append_assoc,
          ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
      simp only [AtomSep.Pure.leBytes64_length]
      rw [show (sp + 0x36c0#64) + BitVec.ofNat 64 8 = sp + 0x36c8#64 by rw [BitVec.add_assoc]; rfl,
          show (sp + 0x36c8#64) + BitVec.ofNat 64 8 = sp + 0x36d0#64 by rw [BitVec.add_assoc]; rfl,
          show (sp + 0x36d0#64) + BitVec.ofNat 64 8 = sp + 0x36d8#64 by rw [BitVec.add_assoc]; rfl]
    -- Convert zeroed `[sp + 0x10d0..0x1110)` to `ptsToUninit (sp + 0x10d0#64) 64` and fold `msg` + `desc`
    have hx0_add : Add.add (sp + 12288#64) 1728#64 = sp + 0x36c0#64 := by
      change (sp + 12288#64) + 1728#64 = sp + 0x36c0#64; rw [BitVec.add_assoc]; rfl
    have hx1_add : Add.add (sp + 4096#64) 208#64 = sp + 0x10d0#64 := by
      change (sp + 4096#64) + 208#64 = sp + 0x10d0#64; rw [BitVec.add_assoc]; rfl
    have hx2_add : Add.add (sp + 4096#64) 2768#64 = sp + 0x1ad0#64 := by
      change (sp + 4096#64) + 2768#64 = sp + 0x1ad0#64; rw [BitVec.add_assoc]; rfl
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl,
        show Add.add sp 2224#64 = sp + 0x8b0#64 from rfl, hx0_add, hx1_add, hx2_add,
        show Add.add (sp + 0x8b0#64) 264#64 = sp + 0x9b8#64 by
          change (sp + 0x8b0#64) + 264#64 = sp + 0x9b8#64; rw [BitVec.add_assoc]; rfl,
        show Add.add (sp + 0x36c0#64) 264#64 = sp + 0x37c8#64 by
          change (sp + 0x36c0#64) + 264#64 = sp + 0x37c8#64; rw [BitVec.add_assoc]; rfl]
    have hu_10d0 :
        (ptsToUninit (sp + 0x10d0#64) 16 ∗ ptsToUninit (sp + 0x10e0#64) 16 ∗
         ptsToUninit (sp + 0x10f0#64) 16 ∗ ptsToUninit (sp + 0x1100#64) 16) =
        ptsToUninit (sp + 0x10d0#64) 64 := by
      have m3 : (ptsToUninit (sp + 0x10f0#64) 16 ∗ ptsToUninit (sp + 0x1100#64) 16) =
          ptsToUninit (sp + 0x10f0#64) 32 := by
        rw [show sp + 0x1100#64 = (sp + 0x10f0#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
        exact (ptsToUninit_add (by decide)).symm
      have m2 : (ptsToUninit (sp + 0x10e0#64) 16 ∗ ptsToUninit (sp + 0x10f0#64) 32) =
          ptsToUninit (sp + 0x10e0#64) 48 := by
        rw [show sp + 0x10f0#64 = (sp + 0x10e0#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
        exact (ptsToUninit_add (by decide)).symm
      rw [m3, m2, show sp + 0x10e0#64 = (sp + 0x10d0#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
      exact (ptsToUninit_add (by decide)).symm
    have hp_bnd : (sp + 0x8b0#64).toNat + (randBytes ++ hdr64.drop 32).length ≤ 2 ^ 64 := by
      rw [show (randBytes ++ hdr64.drop 32).length = 64 by simp [hrand, hhdr]]
      exact sp_off_bnd (off := 0x8b0#64) hsp_bnd (by decide) (by decide)
    have hp_bnd' : (sp + 0x8b0#64).toNat + (randBytes.length + (List.drop 32 hdr64).length) ≤ 2 ^ 64 := by
      simpa [List.length_append] using hp_bnd
    sep_rw [hmsg_eq, hdesc_eq]
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x10d0#64) (bs := leBytes128 0#128) (len := 16) rfl)
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x10e0#64) (bs := leBytes128 0#128) (len := 16) rfl)
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x10f0#64) (bs := leBytes128 0#128) (len := 16) rfl)
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x1100#64) (bs := leBytes128 0#128) (len := 16) rfl)
    sep_rw [hu_10d0]
    sym_call hcall_sha3
    generalize hhashed_def : sha3_512List (randBytes ++ hdr64.drop 32) = hashed
    have hhashed_len0 : hashed.length = 64 := hhashed_def ▸ sha3_512List_length _
    -- Split `ptsToUninit (sp + 0x14d0#64) 0x200` into `32 × 16`-byte slots for `+0x0130 .. +0x01ac`
    have h14d0_split : ptsToUninit (sp + 0x14d0#64) 0x200 = uninitSlots16 (sp + 0x14d0#64) 0 32 := by
      have h0 : sp + 0x14d0#64 = (sp + 0x14d0#64) + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
      conv => lhs; rw [h0]
      exact ptsToUninit_eq_uninitSlots16 (sp + 0x14d0#64) 0 32 (by decide)
    rw [h14d0_split]
    dsimp only [uninitSlots16, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
    refine Reaches.mono_pre (AtomSep.sepConj_mono_left _ (dup_ctx_roData (codeAtomLoaded_pro1 pl))) ?_
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0xfc#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xfc#64)).atomAddr (subAtom 242 pro1Bytes).id from rfl]
    ntt768_chunk_steps to 0xb4
    refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xfc#64)).atomAddr (subAtom 242 pro1Bytes).id + 0xb4#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x1b0#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0xfc#64) + 0xb4#64 = _; rw [BitVec.add_assoc]; rfl]
    -- Convert `ptsTo (sp + 0x10d0#64) .full hashed` (`64` B) + `ptsToUninit (sp + 0x1110#64) 0x3c0` -> `ptsToUninit (sp + 0x10d0#64) 1024`
    have hu_1024 :
        (ptsToUninit (sp + 0x10d0#64) 64 ∗ ptsToUninit (sp + 0x1110#64) 0x3c0) =
        ptsToUninit (sp + 0x10d0#64) 1024 := by
      rw [show sp + 0x1110#64 = (sp + 0x10d0#64) + BitVec.ofNat 64 64 by rw [BitVec.add_assoc]; rfl]
      exact (ptsToUninit_add (m := 64) (n := 0x3c0) (by decide)).symm
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x10d0#64) hhashed_len0)
    sep_rw [hu_1024]
    -- At `+0x01b0`: `memset(sp + 0x10d0, 0, 1024)`
    have hx1_zero : BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
         BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 := rfl
    have hx2_1024 : BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64) = 1024#64 := rfl
    have hx2_1536 : BitVec.zeroExtend 64 (BitVec.truncate 32 1536#64) = 1536#64 := rfl
    have hx20d0_add : Add.add (sp + 0x1ad0#64) 1536#64 = sp + 0x20d0#64 := by
      change (sp + 0x1ad0#64) + 1536#64 = sp + 0x20d0#64; rw [BitVec.add_assoc]; rfl
    have hx26d0_add : Add.add (sp + 0x1ad0#64) 3072#64 = sp + 0x26d0#64 := by
      change (sp + 0x1ad0#64) + 3072#64 = sp + 0x26d0#64; rw [BitVec.add_assoc]; rfl
    have hb_10d0_1024 := sp_off_bnd (off := 0x10d0#64) (len := 1024) hsp_bnd (by decide) (by decide)
    have hb_10d0_1536 := sp_off_bnd (off := 0x10d0#64) (len := 1536) hsp_bnd (by decide) (by decide)
    have hb_1ad0_1536 := sp_off_bnd (off := 0x1ad0#64) (len := 1536) hsp_bnd (by decide) (by decide)
    have hb_20d0_1536 := sp_off_bnd (off := 0x20d0#64) (len := 1536) hsp_bnd (by decide) (by decide)
    have hb_26d0_1536 := sp_off_bnd (off := 0x26d0#64) (len := 1536) hsp_bnd (by decide) (by decide)
    rw [hx1_add, hx1_zero, hx2_1024]
    have hven_01b0 := hpl.ven_01b0
    have hcall_memset0 := AbiCallOk.mono_ctx (ctx_memset pl)
      (memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset)
    sym_call hcall_memset0
    -- Merge `List.replicate 1024 0#8` at `sp + 0x10d0` + `List.replicate 512 0#8` at `sp + 0x14d0` -> `1536` zeros
    have h1536_merge :
        (ptsTo (sp + 0x10d0#64) .full (List.replicate 1024 ((0#64).truncate 8)) ∗
         polySlots128 (sp + 0x14d0#64) .full (fun _ => 0#128)) =
        ptsTo (sp + 0x10d0#64) .full (List.replicate 1536 0#8) := by
      change (ptsTo (sp + 0x10d0#64) .full (List.replicate 1024 0#8) ∗
        polySlots128 (sp + 0x14d0#64) .full (fun _ => 0#128)) = _
      rw [polySlots128_eq_ptsTo (sp + 0x14d0#64) .full (fun _ => 0#128), vecs128Bytes_zero_32,
          show List.replicate 1536 0#8 = List.replicate 1024 0#8 ++ List.replicate 512 0#8 by
            rw [List.replicate_append_replicate],
          ptsTo_append (by simp), List.length_replicate,
          show (sp + 0x10d0#64) + BitVec.ofNat 64 1024 = sp + 0x14d0#64 by rw [BitVec.add_assoc]; rfl]
    dsimp only [polySlots128, vecSlotsFrom, Nat.add_zero, Nat.reduceAdd, Nat.reduceMul] at h1536_merge
    have hu_1ad0 :
        (ptsToUninit (sp + 0x1ad0#64) 64 ∗ ptsToUninit (sp + 0x1b10#64) 0x5c0) =
        ptsToUninit (sp + 0x1ad0#64) 1536 := by
      rw [show sp + 0x1b10#64 = (sp + 0x1ad0#64) + BitVec.ofNat 64 64 by rw [BitVec.add_assoc]; rfl]
      exact (ptsToUninit_add (m := 64) (n := 0x5c0) (by decide)).symm
    ntt768_chunk_steps to 0x1c8
    rw [hx2_add, hx1_add, hx2_1536]
    sep_rw [h1536_merge]
    generalize hzeros_def : List.replicate 1536 (0#8 : BitVec 8) = zeros1536
    have hzeros_len : zeros1536.length = 1536 := by subst hzeros_def; rfl
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x1ad0#64) hhashed_len0)
    sep_rw [hu_1ad0]
    have hven_01c8 := hpl.ven_01c8
    have hcall_mc0 := AbiCallOk.mono_ctx (ctx_memcpy pl)
      (memcpy_uninit_sym_ok (onExit := onExit) .full zeros1536 hpl.sym_memcpy)
    sym_call hcall_mc0
    ntt768_chunk_steps to 0x1dc
    rw [hx20d0_add, hx1_add, hx2_1536]
    have hven_01dc := hpl.ven_01dc
    sym_call hcall_mc0
    ntt768_chunk_steps to 0x1f0
    rw [hx26d0_add, hx1_add, hx2_1536]
    have hven_01f0 := hpl.ven_01f0
    sym_call hcall_mc0
    simp only [
      word128OfBytesLE_readSlice_16 (bs := hashed) (off := 0) (by omega),
      word128OfBytesLE_readSlice_16 (bs := hashed) (off := 16) (by omega),
      word128OfBytesLE_readSlice_16 (bs := hashed) (off := 32) (by omega),
      word128OfBytesLE_readSlice_16 (bs := hashed) (off := 48) (by omega)]
    have hss_coins :
        (ptsTo (sp + 0x1a90#64) .full (leBytes128 (word128OfBytesLE hashed 0)) ∗
         ptsTo (sp + 0x1aa0#64) .full (leBytes128 (word128OfBytesLE hashed 16)) ∗
         ptsTo (sp + 0x1ab0#64) .full (leBytes128 (word128OfBytesLE hashed 32)) ∗
         ptsTo (sp + 0x1ac0#64) .full (leBytes128 (word128OfBytesLE hashed 48))) =
        (ptsTo (sp + 0x1a90#64) .full (hashed.take 32) ∗
         ptsTo (sp + 0x1ab0#64) .full (hashed.drop 32)) := by
      have hlo : leBytes128 (word128OfBytesLE hashed 0) ++ leBytes128 (word128OfBytesLE hashed 16) =
          hashed.take 32 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
            AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero]
        have ht := List.take_append_drop 16 (hashed.take 32)
        rw [List.take_take, Nat.min_eq_left (by decide), List.drop_take] at ht; simpa using ht
      have hhi : leBytes128 (word128OfBytesLE hashed 32) ++ leBytes128 (word128OfBytesLE hashed 48) =
          hashed.drop 32 := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
            AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
            show (hashed.drop 48).take 16 = hashed.drop 48 by simp [hhashed_len0]]
        have hd := List.take_append_drop 16 (hashed.drop 32)
        rw [List.drop_drop] at hd; simpa using hd
      rw [← hlo, ← hhi, ptsTo_append (by simp), ptsTo_append (by simp)]
      simp only [AtomSep.length_leBytes128]
      rw [show (sp + 0x1a90#64) + BitVec.ofNat 64 16 = sp + 0x1aa0#64 by rw [BitVec.add_assoc]; rfl,
          show (sp + 0x1ab0#64) + BitVec.ofNat 64 16 = sp + 0x1ac0#64 by rw [BitVec.add_assoc]; rfl]
      sep_perm
    generalize hz4 : List.replicate 4608 (0#8 : BitVec 8) = zeros4608
    have hat_eq :
        (ptsTo (sp + 0x1ad0#64) .full zeros1536 ∗
         ptsTo (sp + 0x20d0#64) .full zeros1536 ∗
         ptsTo (sp + 0x26d0#64) .full zeros1536) =
        ptsTo (sp + 0x1ad0#64) .full zeros4608 := by
      subst hzeros_def hz4
      rw [show List.replicate 4608 0#8 =
            List.replicate 1536 0#8 ++ (List.replicate 1536 0#8 ++ List.replicate 1536 0#8) by
            rw [List.replicate_append_replicate, List.replicate_append_replicate],
          ptsTo_append (by simp), ptsTo_append (by simp)]
      simp only [List.length_replicate]
      rw [show (sp + 0x1ad0#64) + BitVec.ofNat 64 1536 = sp + 0x20d0#64 by rw [BitVec.add_assoc]; rfl,
          show (sp + 0x20d0#64) + BitVec.ofNat 64 1536 = sp + 0x26d0#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [hss_coins, hat_eq]
    have hmsg_len : (randBytes ++ hdr64.drop 32).length = 0x40 := by simp [hrand, hhdr]
    have hdesc_len : (keccakSlicePairBytes (sp + 0x8b0#64) (randBytes.length + (List.drop 32 hdr64).length)
        (sp + 0x8b0#64) (randBytes.length + (List.drop 32 hdr64).length)).length = 0x20 := by
      unfold keccakSlicePairBytes; simp
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x8b0#64) hmsg_len)
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x10d0#64) hzeros_len)
    sep_apply (AtomSep.stackFrame_ptsTo_to_uninit_len (addr := sp + 0x36c0#64) hdesc_len)
    have hu_1a0 :
        (ptsToUninit (sp + 0x1a0#64) 0x710 ∗ ptsToUninit (sp + 0x8b0#64) 0x40 ∗
         ptsToUninit (sp + 0x8f0#64) 0x7e0 ∗ ptsToUninit (sp + 0x10d0#64) 0x600 ∗
         ptsToUninit (sp + 0x16d0#64) 0x3c0) = ptsToUninit (sp + 0x1a0#64) 0x18f0 := by
      have add_o : ∀ (m k : Nat), (sp + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (m + k) := by
        intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      symm
      rw [show (0x18f0 : Nat) = 0x710 + 0x11e0 from rfl, ptsToUninit_add (by decide), add_o 0x1a0 0x710,
          show (0x11e0 : Nat) = 0x40 + 0x11a0 from rfl, ptsToUninit_add (by decide), add_o 0x8b0 0x40,
          show (0x11a0 : Nat) = 0x7e0 + 0x9c0 from rfl, ptsToUninit_add (by decide), add_o 0x8f0 0x7e0,
          show (0x9c0 : Nat) = 0x600 + 0x3c0 from rfl, ptsToUninit_add (by decide), add_o 0x10d0 0x600]
    have hu_2cd0 :
        (ptsToUninit (sp + 0x2cd0#64) 0x9f0 ∗ ptsToUninit (sp + 0x36c0#64) 0x20 ∗
         ptsToUninit (sp + 0x36e0#64) 0xb20) = ptsToUninit (sp + 0x2cd0#64) 0x1530 := by
      have add_o : ∀ (m k : Nat), (sp + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (m + k) := by
        intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      symm
      rw [show (0x1530 : Nat) = 0x9f0 + 0xb40 from rfl, ptsToUninit_add (by decide), add_o 0x2cd0 0x9f0,
          show (0xb40 : Nat) = 0x20 + 0xb20 from rfl, ptsToUninit_add (by decide), add_o 0x36c0 0x20]
    sep_rw [hu_1a0, hu_2cd0]
    have hcont' := hcont sp hsp_def hsp_ge hsp_align hsp_bnd
    rw [hhashed_def, hz4] at hcont'
    grab_regs_own rbCur
    refine Reaches.bupd_left ?_
      (step_prologue_ro_setup (hdrPtr := rb0.x1) (dqHdr := dqHdr) (seed := hdr64.take 32)
        (Q := StackBelow sp (cap - 17056) ∗ serSpillSlots sp rb0 ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
          ptsTo (sp + 0x1a90#64) .full (hashed.take 32) ∗ ptsTo (sp + 0x1ab0#64) .full (hashed.drop 32) ∗
          ptsTo (sp + 0x1ad0#64) .full zeros4608 ∗ ptsToUninit (sp + 0x2cd0#64) 0x1530 ∗ serSaveArea sp rb0 ∗
          ptsTo (rb0.x1 + 32#64) dqHdr (hdr64.drop 32) ∗ ptsTo rb0.x2 dqRand randBytes ∗ R)
        rbCur hsp_align (by simp [hhdr]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ fun rbP =>
          Reaches.mono_pre (by rw [hhdr_split]; sep_perm) (hcont' rbP))
    unfold serSpillSlots CalleeSavedAt CalleeSavedBytes; sep_frame
  · exfalso; simp [BitVec.le_def] at hbr; omega

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
