/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8h
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# 3-Iteration `sHat` `cbd2` + Forward Binomial NTT Loop (`FromSeedNttS`)

Composes `FromSeedNttSSetup.step_nttS_setup`, `FromSeedCbd.step_cbd2S`,
`FromSeedNtt8h.step_ntt8hS`, and `FromSeedNtt42BS.step_ntt42BS` across the 3 `sHat` loop iterations
(`+0x349c .. +0x4dc8` of `generateKeypairAtom`), producing `polyVec3Sep (sp + 0x2110#64) .full sHat16`
and `Vec3Represents 1664 sHat16 ((sampleVecCbd2 3 sigma 0).map polyNtt)` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 400000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttS

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp SimdRegs StackBelow
  ptsTo ptsToUninit regsOwn subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom zetaAtom FromSeedPlacement FromSeedLoadedCtx
  ctx_genKp ctx_zeta vecSlotsFrom cbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len poly32Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecBinomAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  polyVec3Sep Vec3Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  cbdCstNtt cbdCstA cbdCstB cbdCst8b0 cbdCstC cbd2CstSlots_split
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  sampleVecCbd2_sHat_getD binomNtt_cbd2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd (step_cbd2S)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (SLoopInv)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (poly32Bytes_nttBinom_cbd2)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8h (step_ntt8hS)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS (step_ntt42BS)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup (step_nttS_setup)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. Loop Sub-Atom & Branch Helpers (`+0x4dc4: b.ne #-5580`) -/

private def sLoopBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x37f8 0x15d0

private def sLoopSubAtom : CodeAtom := subAtom 711 sLoopBytes
#derive_code_word_tree sLoopSubAtom

private theorem sLoop_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded sLoopSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x15d0) rfl (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide)

private theorem sLoop_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hBody : Reaches onExit
      ((shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)).atomAddr sLoopSubAtom.id + 0x15cc#64)
      (CodeAtomLoaded sLoopSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)) ∗
       regsOwn rb ∗ (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc4#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  have hSub := sLoop_sub pl
  have hDup : (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) ⊢
      CodeAtomLoaded sLoopSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)) ∗
      regsOwn rb ∗ (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded generateKeypairAtom pl)]
    exact Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _))
      (by sep_perm)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x4dc4#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)).atomAddr sLoopSubAtom.id + 0x15cc#64 by
        dsimp only [shiftPl]; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre hDup hBody

private theorem drop_loop_sub (subP mainP zP rP restP : SepProp) :
    (subP ∗ rP ∗ (mainP ∗ zP ∗ restP)) ⊢ mainP ∗ zP ∗ rP ∗ restP :=
  Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm)

private theorem step_nttS_branch_taken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {idx1 : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState idx1 3#64) (_hne : (idx1 != 3#64) = true)
    (hNext : Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc4#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine sLoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]; rw [BitVec.add_zero]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem step_nttS_branch_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState 3#64 3#64)
    (hNext : Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc4#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine sLoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr generateKeypairAtom.id + 0x37f8#64) + 0x15d0#64 =
      pl.atomAddr generateKeypairAtom.id + 0x4dc8#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

theorem sp_poly_align_bnd {sp : BitVec 64} {off : Nat}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hoff16 : off % 16 = 0 := by decide) (hoff_hi : off + 512 ≤ 0x75b0 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat % 16 = 0 ∧
      (sp + BitVec.ofNat 64 off).toNat + 512 ≤ 2 ^ 64 := by
  have hoff_v : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add_of_lt (by omega), hoff_v]
  omega

/-! ## 2. Single Iteration (`+0x37f8 -> +0x4dc4`) & 3-Iteration Loop (`+0x37f8 -> +0x4dc8`) -/

@[expose] def mkVec3Poly16 (p0 p1 p2 : Poly16) : Fin 3 → Poly16 :=
  fun i =>
    match i.val with
    | 0 => p0
    | 1 => p1
    | _ => p2

theorem mkVec3Poly16_val_0 (p0 p1 p2 : Poly16) (hi : 0 < 3) : mkVec3Poly16 p0 p1 p2 ⟨0, hi⟩ = p0 := rfl
theorem mkVec3Poly16_val_1 (p0 p1 p2 : Poly16) (hi : 1 < 3) : mkVec3Poly16 p0 p1 p2 ⟨1, hi⟩ = p1 := rfl
theorem mkVec3Poly16_val_2 (p0 p1 p2 : Poly16) (hi : 2 < 3) : mkVec3Poly16 p0 p1 p2 ⟨2, hi⟩ = p2 := rfl

theorem polyVec3Sep_mkVec3 (base : BitVec 64) (dq : Dfrac) (p0 p1 p2 : Poly16) :
    polyVec3Sep base dq (mkVec3Poly16 p0 p1 p2) =
      (ptsTo base dq (poly32Bytes (PolyVec128 p0)) ∗
       ptsTo (base + 0x0200#64) dq (poly32Bytes (PolyVec128 p1)) ∗
       ptsTo (base + 0x0400#64) dq (poly32Bytes (PolyVec128 p2))) := by
  unfold polyVec3Sep
  exact congrArg₂ AtomSep.sepConj
    (congrArg (ptsTo base dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
    (congrArg₂ AtomSep.sepConj
      (congrArg (ptsTo (base + 0x0200#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
      (congrArg (ptsTo (base + 0x0400#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl))))

section LoopIrreducible
attribute [local irreducible] neonPolyNttBinomial16 neonCbd2Poly16 polyNtt samplePolyCbd2
  sampleVecCbd2 zeroPoly shake256List poly32Bytes PolyVec128 vecBinomAfter8 vecSlotsFrom
  cbd2CstSlots cbdCstNtt cbdCstA cbdCstB cbdCst8b0 cbdCstC CodeAtomLoaded RODataAtomLoaded

/-- One iteration of the `sHat` `cbd2` + binomial NTT loop (`+0x37f8 .. +0x4dc4`). -/
theorem step_nttS_one_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr outPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit out0 : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : SLoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx4 : rb.x4 = prfPtr)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hx26 : rb.x26 = outPtr)
    (hout_shift : (sp + 0x2110#64) + (rb.x1 <<< 9) = outPtr)
    (hcont : ∀ (rb' : MachineRegs) (s23' zAfter : Fin 32 → BitVec 128),
      let sHatI := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
      SLoopInv sp (pl.atomAddr zetaAtom.id) rb' →
      rb'.x1 = rb.x1 + 1#64 →
      rb'.x4 = prfPtr + 128#64 →
      rb'.x8 = (outPtr + 512#64) + 16#64 →
      rb'.x26 = outPtr + 512#64 →
      rb'.pstate = subPState (rb.x1 + 1#64) 3#64 →
      PolyBounded16 1664 sHatI →
      PolyRepresents sHatI (polyNtt (samplePolyCbd2 bs)) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc4#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rb' ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
         cbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes zAfter) ∗
         ptsTo outPtr .full (poly32Bytes (PolyVec128 sHatI)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
       cbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes zInit) ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_cbd2S rb (dq := dq) hbs hsp16 hinv.hsp hinv.hx29 hinv.hx19 hx4
      (s23 := s23) (zInit := zInit) (old7508 := old7508)
      (Frame := RODataAtomLoaded zetaAtom pl ∗
        ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
        ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)
      fun simd1 s23_1 => ?_)
  let rb1 : MachineRegs :=
    { rb with x2 := rb.x1 + 1#64, x3 := 0x200#64, x5 := sp + 0x4510#64,
              x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simd1 }
  have hinv1 : SLoopInv sp (pl.atomAddr zetaAtom.id) rb1 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx10, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx27, hinv.hx28, hinv.hx30⟩
  rw [cbd2CstSlots_split sp]
  refine Reaches.mono_pre (by sep_perm)
    (step_ntt8hS rb1 hsp16 hinv1 hout_shift
      (v := PolyVec128 (neonCbd2Poly16 bs)) (s23 := s23_1) (out0 := out0)
      (Frame := RODataAtomLoaded zetaAtom pl ∗
        (cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp) ∗
        ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun s23_2 fp2 simd2 hv6 hv17 => ?_)
  let rb2 : MachineRegs :=
    { rb1 with x1 := outPtr, x3 := 0#64, x9 := rb1.x8, fpsr := fp2, simd := simd2 }
  have hinv2 : SLoopInv sp (pl.atomAddr zetaAtom.id) rb2 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx10, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine Reaches.mono_pre (by sep_perm)
    (step_ntt42BS rb2 hsp16 hout16 hz_bnd hout_bnd hinv2 rfl rfl hx8 hx8 hx26 hv6 hv17
      (u := vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 bs)))
      (Frame := (cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp) ∗
        ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
        ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
        vecSlotsFrom sp .full s23_2 0x600 0 23 ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun x3End x5End fp3 simd3 => ?_)
  rw [poly32Bytes_nttBinom_cbd2 bs]
  obtain ⟨hbnd, hrep⟩ := binomNtt_cbd2_spec hbs
  let rb3 : MachineRegs :=
    { rb2 with x1 := rb2.x2, x3 := x3End, x4 := rb2.x4 + 128#64, x5 := x5End,
               x8 := rb2.x8 + 512#64, x9 := 0x200#64, x26 := rb2.x26 + 512#64,
               pstate := subPState rb2.x2 3#64, fpsr := fp3, simd := simd3 }
  have hinv3 : SLoopInv sp (pl.atomAddr zetaAtom.id) rb3 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx0, hinv.hx6, hinv.hx7, hinv.hx10, hinv.hx11, hinv.hx12,
     hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx17, hinv.hx18, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx27, hinv.hx28, hinv.hx30⟩
  have hx4_3 : rb3.x4 = prfPtr + 128#64 := by dsimp only [rb3, rb2, rb1]; rw [hx4]
  have hx8_3 : rb3.x8 = (outPtr + 512#64) + 16#64 := by
    dsimp only [rb3, rb2, rb1]; rw [hx8, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hx26_3 : rb3.x26 = outPtr + 512#64 := by dsimp only [rb3, rb2, rb1]; rw [hx26]
  have hc := hcont rb3 s23_2 (PolyVec128 (neonCbd2Poly16 bs))
    hinv3 rfl hx4_3 hx8_3 hx26_3 rfl hbnd hrep
  rw [cbd2CstSlots_split sp] at hc
  refine Reaches.mono_pre ?_ hc
  dsimp only [rb3]
  sep_perm

private theorem step_nttS_loop_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 : List (BitVec 8)}
    {s23 zInit out0 out1 out2 : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hsp16 : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : SLoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = 0#64) (hx4 : rb.x4 = sp + 0x2730#64)
    (hx8 : rb.x8 = (sp + 0x2110#64) + 16#64) (hx26 : rb.x26 = sp + 0x2110#64)
    (hcont : ∀ (rbOut : MachineRegs) (s23Out zOut : Fin 32 → BitVec 128) (last7508 : BitVec 64),
      let p0 := neonPolyNttBinomial16 (neonCbd2Poly16 prf0)
      let p1 := neonPolyNttBinomial16 (neonCbd2Poly16 prf1)
      let p2 := neonPolyNttBinomial16 (neonCbd2Poly16 prf2)
      rbOut.sp = sp → rbOut.x29 = sp + 0x7550#64 → rbOut.x22 = pl.atomAddr zetaAtom.id →
      PolyBounded16 1664 p0 → PolyRepresents p0 (polyNtt (samplePolyCbd2 prf0)) →
      PolyBounded16 1664 p1 → PolyRepresents p1 (polyNtt (samplePolyCbd2 prf1)) →
      PolyBounded16 1664 p2 → PolyRepresents p2 (polyNtt (samplePolyCbd2 prf2)) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc8#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
         cbd2CstSlots sp ∗
         ptsTo (sp + 0x2730#64) .full prf0 ∗
         ptsTo (sp + 0x27b0#64) .full prf1 ∗
         ptsTo (sp + 0x2830#64) .full prf2 ∗
         vecSlotsFrom sp .full s23Out 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 last7508) ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes zOut) ∗
         polyVec3Sep (sp + 0x2110#64) .full (mkVec3Poly16 p0 p1 p2) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
       cbd2CstSlots sp ∗
       ptsTo (sp + 0x2730#64) .full prf0 ∗
       ptsTo (sp + 0x27b0#64) .full prf1 ∗
       ptsTo (sp + 0x2830#64) .full prf2 ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x2110#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x2310#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x2510#64) .full (poly32Bytes out2) ∗ Frame) post := by
  have ⟨ha0, hb0⟩ := sp_poly_align_bnd (off := 0x2110) hsp16 hsp_hi
  have ⟨ha1, hb1⟩ := sp_poly_align_bnd (off := 0x2310) hsp16 hsp_hi
  have ⟨ha2, hb2⟩ := sp_poly_align_bnd (off := 0x2510) hsp16 hsp_hi
  refine Reaches.mono_pre (by sep_perm)
    (step_nttS_one_iter rb (dq := .full) hp0 hsp16 ha0 hz_bnd hb0 hinv hx4 hx8 hx26
      (by rw [hx1]; change (sp + 0x2110#64) + 0#64 = _; exact BitVec.add_zero _)
      (s23 := s23) (zInit := zInit) (out0 := out0) (old7508 := old7508)
      (Frame := ptsTo (sp + 0x27b0#64) .full prf1 ∗ ptsTo (sp + 0x2830#64) .full prf2 ∗
        ptsTo (sp + 0x2310#64) .full (poly32Bytes out1) ∗
        ptsTo (sp + 0x2510#64) .full (poly32Bytes out2) ∗ Frame)
      fun rb_1 s23_1 z_1 hinv_1 hx1_1 hx4_1 hx8_1 hx26_1 hpst_1 hB0 hR0 => ?_)
  have hx1_1' : rb_1.x1 = 1#64 := by rw [hx1_1, hx1]; rfl
  have hpst_1' : rb_1.pstate = subPState 1#64 3#64 := by rw [hpst_1, hx1]; rfl
  have hx4_1' : rb_1.x4 = sp + 0x27b0#64 := by rw [hx4_1, BitVec.add_assoc]; congr 1
  have hx26_1' : rb_1.x26 = sp + 0x2310#64 := by rw [hx26_1, BitVec.add_assoc]; congr 1
  have hx8_1' : rb_1.x8 = (sp + 0x2310#64) + 16#64 := by
    rw [hx8_1, show (sp + 0x2110#64) + 512#64 = sp + 0x2310#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_nttS_branch_taken hpst_1' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_nttS_one_iter rb_1 (dq := .full) hp1 hsp16 ha1 hz_bnd hb1 hinv_1 hx4_1' hx8_1' hx26_1'
      (by rw [hx1_1']; change (sp + 0x2110#64) + 0x200#64 = sp + 0x2310#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_1) (zInit := z_1) (out0 := out1) (old7508 := rb.x8)
      (Frame := ptsTo (sp + 0x2730#64) .full prf0 ∗ ptsTo (sp + 0x2830#64) .full prf2 ∗
        ptsTo (sp + 0x2110#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)))) ∗
        ptsTo (sp + 0x2510#64) .full (poly32Bytes out2) ∗ Frame)
      fun rb_2 s23_2 z_2 hinv_2 hx1_2 hx4_2 hx8_2 hx26_2 hpst_2 hB1 hR1 => ?_)
  have hx1_2' : rb_2.x1 = 2#64 := by rw [hx1_2, hx1_1']; rfl
  have hpst_2' : rb_2.pstate = subPState 2#64 3#64 := by rw [hpst_2, hx1_1']; rfl
  have hx4_2' : rb_2.x4 = sp + 0x2830#64 := by rw [hx4_2, BitVec.add_assoc]; congr 1
  have hx26_2' : rb_2.x26 = sp + 0x2510#64 := by rw [hx26_2, BitVec.add_assoc]; congr 1
  have hx8_2' : rb_2.x8 = (sp + 0x2510#64) + 16#64 := by
    rw [hx8_2, show (sp + 0x2310#64) + 512#64 = sp + 0x2510#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_nttS_branch_taken hpst_2' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_nttS_one_iter rb_2 (dq := .full) hp2 hsp16 ha2 hz_bnd hb2 hinv_2 hx4_2' hx8_2' hx26_2'
      (by rw [hx1_2']; change (sp + 0x2110#64) + 0x400#64 = sp + 0x2510#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_2) (zInit := z_2) (out0 := out2) (old7508 := rb_1.x8)
      (Frame := ptsTo (sp + 0x2730#64) .full prf0 ∗ ptsTo (sp + 0x27b0#64) .full prf1 ∗
        ptsTo (sp + 0x2110#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)))) ∗
        ptsTo (sp + 0x2310#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf1)))) ∗ Frame)
      fun rb_3 s23_3 z_3 hinv_3 _ _ _ _ hpst_3 hB2 hR2 => ?_)
  have hpst_3' : rb_3.pstate = subPState 3#64 3#64 := by rw [hpst_3, hx1_2']; rfl
  refine step_nttS_branch_exit hpst_3' ?_
  refine Reaches.mono_pre ?_
    (hcont rb_3 s23_3 z_3 rb_2.x8 hinv_3.hsp hinv_3.hx29 hinv_3.hx22 hB0 hR0 hB1 hR1 hB2 hR2)
  rw [polyVec3Sep_mkVec3,
      show (sp + 0x2110#64) + 0x0200#64 = sp + 0x2310#64 by rw [BitVec.add_assoc]; congr 1,
      show (sp + 0x2110#64) + 0x0400#64 = sp + 0x2510#64 by rw [BitVec.add_assoc]; congr 1]
  sep_perm

/-- Complete 3-iteration `sHat` loop (`+0x37f8 -> +0x4dc8`). -/
theorem step_nttS_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {sigma : List (BitVec 8)}
    {s23 zInit out0 out1 out2 : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32)
    (hsp16 : sp.toNat % 16 = 0)
    (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : SLoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = 0#64)
    (hx4 : rb.x4 = sp + 0x2730#64)
    (hx8 : rb.x8 = (sp + 0x2110#64) + 16#64)
    (hx26 : rb.x26 = sp + 0x2110#64)
    (hcont : ∀ (rbOut : MachineRegs) (sHat16 : Fin 3 → Poly16)
        (s23Out zOut : Fin 32 → BitVec 128) (last7508 : BitVec 64),
      rbOut.sp = sp →
      rbOut.x29 = sp + 0x7550#64 →
      rbOut.x22 = pl.atomAddr zetaAtom.id →
      Vec3Represents 1664 sHat16 ((sampleVecCbd2 3 sigma 0).map polyNtt) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x4dc8#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
         cbd2CstSlots sp ∗
         ptsTo (sp + 0x2730#64) .full (shake256List 128 (sigma ++ [0#8])) ∗
         ptsTo (sp + 0x27b0#64) .full (shake256List 128 (sigma ++ [1#8])) ∗
         ptsTo (sp + 0x2830#64) .full (shake256List 128 (sigma ++ [2#8])) ∗
         vecSlotsFrom sp .full s23Out 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 last7508) ∗
         ptsTo (sp + 0x4410#64) .full (poly32Bytes zOut) ∗
         polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x37f8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
       cbd2CstSlots sp ∗
       ptsTo (sp + 0x2730#64) .full (shake256List 128 (sigma ++ [0#8])) ∗
       ptsTo (sp + 0x27b0#64) .full (shake256List 128 (sigma ++ [1#8])) ∗
       ptsTo (sp + 0x2830#64) .full (shake256List 128 (sigma ++ [2#8])) ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x2110#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x2310#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x2510#64) .full (poly32Bytes out2) ∗ Frame) post := by
  refine step_nttS_loop_prf rb
    (shake256List_length 128 (sigma ++ [0#8]))
    (shake256List_length 128 (sigma ++ [1#8]))
    (shake256List_length 128 (sigma ++ [2#8]))
    hsp16 hsp_hi hz_bnd hinv hx1 hx4 hx8 hx26
    fun rbOut s23Out zOut last7508 hsp h29 h22 hB0 hR0 hB1 hR1 hB2 hR2 => ?_
  obtain ⟨hS0, hS1, hS2⟩ := sampleVecCbd2_sHat_getD hsig
  refine hcont rbOut _ s23Out zOut last7508 hsp h29 h22 ?_
  intro ⟨i, hi⟩
  match i with
  | 0 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 3 sigma 0).map polyNtt).getD 0 zeroPoly)
         rw [mkVec3Poly16_val_0, hS0]; exact ⟨hB0, hR0⟩
  | 1 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 3 sigma 0).map polyNtt).getD 1 zeroPoly)
         rw [mkVec3Poly16_val_1, hS1]; exact ⟨hB1, hR1⟩
  | 2 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 3 sigma 0).map polyNtt).getD 2 zeroPoly)
         rw [mkVec3Poly16_val_2, hS2]; exact ⟨hB2, hR2⟩
  | n + 3 => omega

end LoopIrreducible

theorem ctx_code_zeta (pl : LinkPlacement) :
    FromSeedLoadedCtx pl ⊢
      FromSeedLoadedCtx pl ∗ CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl := by
  conv => lhs; rw [AtomSep.pers_dup (FromSeedLoadedCtx pl)]
  refine AtomSep.sepConj_mono (Entails.refl _) ?_
  conv => lhs; rw [AtomSep.pers_dup (FromSeedLoadedCtx pl)]
  exact AtomSep.sepConj_mono (ctx_genKp pl) (ctx_zeta pl)

theorem drop_code_zeta (pl : LinkPlacement) :
    (FromSeedLoadedCtx pl ∗ CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl) ⊢
      FromSeedLoadedCtx pl :=
  AtomSep.sepConj_elim_left _ _

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttS
