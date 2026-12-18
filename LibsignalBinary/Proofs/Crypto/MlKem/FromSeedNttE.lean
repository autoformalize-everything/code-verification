/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hE
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42B
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttS
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttESetup
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# 3-Iteration `eHat` Loop & `TrackBContract` Closure (`FromSeedNttE`)

Composes `FromSeedNttESetup.step_nttE_setup`, `FromSeedCbdE.step_cbd2E`,
`FromSeedNtt8hE.step_ntt8hE`, and `FromSeedNtt42B.step_ntt42BE` across the 3 `eHat` loop iterations
(`+0x500c .. +0x65d0`), and chains `sHat` (`+0x349c .. +0x4dc8`) with `eHat` (`+0x4dc8 .. +0x65d0`)
and full stack-frame reclamation to prove `step_trackB : TrackBContract` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttE

open Arm64 (leBytes64 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp SimdRegs StackBelow
  ptsTo ptsToUninit regsOwn subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom zetaAtom FromSeedLoadedCtx
  vecSlotsFrom vecSlotsFrom_eq_ptsTo vecs128BytesFrom_length cbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len poly32Bytes reaches_with_scratch512 reaches_restore_scratch512
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (vecBinomAfter8)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  polyVec3Sep Vec3Represents TrackBContract
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  genSlots16 reaches_with_genSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  cbdCstNtt cbdCstA cbdCstB cbdCst8b0 cbdCstC cbd2CstSlots_split cbd2CstSlots_eq_ntt_dec
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (cbd2CstSlotsDec cbd2CstSlotsDec_to_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  sampleVecCbd2_eHat_getD binomNtt_cbd2_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbd (step_cbd2E)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (ELoopInv)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (poly32Bytes_nttBinom_cbd2)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hE (step_ntt8hE)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42B (step_ntt42BE)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup (
  sp_uninit_split rw_sep_at forget_ptsTo_at step_nttS_setup
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttS (
  sp_poly_align_bnd mkVec3Poly16 mkVec3Poly16_val_0 mkVec3Poly16_val_1 mkVec3Poly16_val_2
  polyVec3Sep_mkVec3 step_nttS_loop ctx_code_zeta
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttESetup (step_nttE_setup)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. `eHat` Loop Sub-Atom & Branch Helpers (`+0x65cc: b.ne #-5568`) -/

private def eLoopBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x500c 0x15c4

private def eLoopSubAtom : CodeAtom := subAtom 716 eLoopBytes
#derive_code_word_tree eLoopSubAtom

private theorem eLoop_sub (pl : LinkPlacement) :
    CodeAtomLoaded generateKeypairAtom pl ⊢
      CodeAtomLoaded eLoopSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x500c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x15c4) (by decide +kernel) (by decide) (by decide) (by decide)
    (by rw [generateKeypairAtom_len]; omega) (by decide +kernel)

private theorem eLoop_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hBody : Reaches onExit
      ((shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x500c#64)).atomAddr eLoopSubAtom.id + 0x15c0#64)
      (CodeAtomLoaded eLoopSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x500c#64)) ∗
       regsOwn rb ∗ (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65cc#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  have hSub := eLoop_sub pl
  have hDup : (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) ⊢
      CodeAtomLoaded eLoopSubAtom (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x500c#64)) ∗
      regsOwn rb ∗ (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded generateKeypairAtom pl)]
    exact Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _))
      (by sep_perm)
  rw [show pl.atomAddr generateKeypairAtom.id + 0x65cc#64 =
      (shiftPl pl (pl.atomAddr generateKeypairAtom.id + 0x500c#64)).atomAddr eLoopSubAtom.id + 0x15c0#64 by
        dsimp only [shiftPl]; rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre hDup hBody

private theorem drop_loop_sub (subP mainP zP rP restP : SepProp) :
    (subP ∗ rP ∗ (mainP ∗ zP ∗ restP)) ⊢ mainP ∗ zP ∗ rP ∗ restP :=
  Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm)

private theorem step_nttE_branch_taken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {idx1 : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState idx1 3#64) (_hne : (idx1 != 3#64) = true)
    (hNext : Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65cc#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine eLoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]; rw [BitVec.add_zero]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem step_nttE_branch_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState 3#64 3#64)
    (hNext : Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65d0#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65cc#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine eLoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr generateKeypairAtom.id + 0x500c#64) + 0x15c4#64 =
      pl.atomAddr generateKeypairAtom.id + 0x65d0#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

/-! ## 2. Single `eHat` Iteration (`+0x500c -> +0x65cc`) & 3-Iteration Loop (`+0x500c -> +0x65d0`) -/

section LoopIrreducible
attribute [local irreducible] neonPolyNttBinomial16 neonCbd2Poly16 polyNtt samplePolyCbd2
  sampleVecCbd2 zeroPoly shake256List poly32Bytes PolyVec128 vecBinomAfter8 vecSlotsFrom
  cbd2CstSlots cbdCstNtt cbdCstA cbdCstB cbdCst8b0 cbdCstC CodeAtomLoaded RODataAtomLoaded

private theorem step_nttE_one_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr outPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit out0 : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : ELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = prfPtr)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hout_shift : (sp + 0x4410#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ (rb' : MachineRegs) (s23' zAfter : Fin 32 → BitVec 128),
      let eHatI := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
      ELoopInv sp (pl.atomAddr zetaAtom.id) rb' →
      rb'.x1 = prfPtr + 128#64 →
      rb'.x8 = (outPtr + 512#64) + 16#64 →
      rb'.x17 = rb.x17 + 1#64 →
      rb'.pstate = subPState (rb.x17 + 1#64) 3#64 →
      PolyBounded16 1664 eHatI →
      PolyRepresents eHatI (polyNtt (samplePolyCbd2 bs)) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65cc#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rb' ∗
         cbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         vecSlotsFrom sp .full s23' 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes zAfter) ∗
         ptsTo outPtr .full (poly32Bytes (PolyVec128 eHatI)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       cbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes zInit) ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_cbd2E rb (dq := dq) hbs hsp16 hinv.hsp hinv.hx29 hinv.hx20 hx1
      (s23 := s23) (zInit := zInit) (old7508 := old7508)
      (Frame := RODataAtomLoaded zetaAtom pl ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)
      fun simd1 s23_1 => ?_)
  let rb1 : MachineRegs :=
    { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x2830#64,
              x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simd1 }
  have hinv1 : ELoopInv sp (pl.atomAddr zetaAtom.id) rb1 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  rw [cbd2CstSlots_split sp]
  refine Reaches.mono_pre (by sep_perm)
    (step_ntt8hE rb1 hsp16 hinv1 hout_shift
      (v := PolyVec128 (neonCbd2Poly16 bs)) (s23 := s23_1) (out0 := out0)
      (Frame := RODataAtomLoaded zetaAtom pl ∗
        (cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp) ∗
        ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun s23_2 fp2 simd2 hv6 hv17 => ?_)
  let rb2 : MachineRegs :=
    { rb1 with x17 := outPtr, x18 := 0#64, x9 := rb1.x8, fpsr := fp2, simd := simd2 }
  have hinv2 : ELoopInv sp (pl.atomAddr zetaAtom.id) rb2 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine Reaches.mono_pre (by sep_perm)
    (step_ntt42BE rb2 hsp16 hout16 hz_bnd hout_bnd hinv2 rfl rfl hx8 hx8 hv6 hv17
      (u := vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 bs)))
      (Frame := (cbdCstA sp ∗ cbdCstB sp ∗ cbdCst8b0 sp ∗ cbdCstC sp) ∗
        ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x2730#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
        vecSlotsFrom sp .full s23_2 0x600 0 23 ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun x2End x18End fp3 simd3 => ?_)
  rw [poly32Bytes_nttBinom_cbd2 bs]
  obtain ⟨hbnd, hrep⟩ := binomNtt_cbd2_spec hbs
  let rb3 : MachineRegs :=
    { rb2 with x1 := rb2.x1 + 128#64, x2 := x2End, x8 := rb2.x8 + 512#64,
               x9 := 0x80#64, x17 := rb2.x0, x18 := x18End,
               pstate := subPState rb2.x0 3#64, fpsr := fp3, simd := simd3 }
  have hinv3 : ELoopInv sp (pl.atomAddr zetaAtom.id) rb3 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  have hx1_3 : rb3.x1 = prfPtr + 128#64 := by dsimp only [rb3, rb2, rb1]; rw [hx1]
  have hx8_3 : rb3.x8 = (outPtr + 512#64) + 16#64 := by
    dsimp only [rb3, rb2, rb1]; rw [hx8, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hc := hcont rb3 s23_2 (PolyVec128 (neonCbd2Poly16 bs))
    hinv3 hx1_3 hx8_3 rfl rfl hbnd hrep
  rw [cbd2CstSlots_split sp] at hc
  refine Reaches.mono_pre ?_ hc
  dsimp only [rb3]
  sep_perm

private theorem step_nttE_loop_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf3 prf4 prf5 : List (BitVec 8)}
    {s23 zInit out0 out1 out2 : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hp3 : prf3.length = 128) (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hsp16 : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : ELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = sp + 0x6cf0#64) (hx17 : rb.x17 = 0#64) (hx8 : rb.x8 = (sp + 0x4410#64) + 16#64)
    (hcont : ∀ (rbOut : MachineRegs) (s23Out zOut : Fin 32 → BitVec 128) (last7508 : BitVec 64),
      let p3 := neonPolyNttBinomial16 (neonCbd2Poly16 prf3)
      let p4 := neonPolyNttBinomial16 (neonCbd2Poly16 prf4)
      let p5 := neonPolyNttBinomial16 (neonCbd2Poly16 prf5)
      rbOut.sp = sp → rbOut.x29 = sp + 0x7550#64 →
      PolyBounded16 1664 p3 → PolyRepresents p3 (polyNtt (samplePolyCbd2 prf3)) →
      PolyBounded16 1664 p4 → PolyRepresents p4 (polyNtt (samplePolyCbd2 prf4)) →
      PolyBounded16 1664 p5 → PolyRepresents p5 (polyNtt (samplePolyCbd2 prf5)) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65d0#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         cbd2CstSlots sp ∗
         ptsTo (sp + 0x6cf0#64) .full prf3 ∗
         ptsTo (sp + 0x6d70#64) .full prf4 ∗
         ptsTo (sp + 0x6df0#64) .full prf5 ∗
         vecSlotsFrom sp .full s23Out 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 last7508) ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes zOut) ∗
         polyVec3Sep (sp + 0x4410#64) .full (mkVec3Poly16 p3 p4 p5) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       cbd2CstSlots sp ∗
       ptsTo (sp + 0x6cf0#64) .full prf3 ∗
       ptsTo (sp + 0x6d70#64) .full prf4 ∗
       ptsTo (sp + 0x6df0#64) .full prf5 ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x4610#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x4810#64) .full (poly32Bytes out2) ∗ Frame) post := by
  have ⟨ha0, hb0⟩ := sp_poly_align_bnd (off := 0x4410) hsp16 hsp_hi
  have ⟨ha1, hb1⟩ := sp_poly_align_bnd (off := 0x4610) hsp16 hsp_hi
  have ⟨ha2, hb2⟩ := sp_poly_align_bnd (off := 0x4810) hsp16 hsp_hi
  refine Reaches.mono_pre (by sep_perm)
    (step_nttE_one_iter rb (dq := .full) hp3 hsp16 ha0 hz_bnd hb0 hinv hx1 hx8
      (by rw [hx17]; change (sp + 0x4410#64) + 0#64 = _; exact BitVec.add_zero _)
      (s23 := s23) (zInit := zInit) (out0 := out0) (old7508 := old7508)
      (Frame := ptsTo (sp + 0x6d70#64) .full prf4 ∗ ptsTo (sp + 0x6df0#64) .full prf5 ∗
        ptsTo (sp + 0x4610#64) .full (poly32Bytes out1) ∗
        ptsTo (sp + 0x4810#64) .full (poly32Bytes out2) ∗ Frame)
      fun rb_1 s23_1 z_1 hinv_1 hx1_1 hx8_1 hx17_1 hpst_1 hB0 hR0 => ?_)
  have hx17_1' : rb_1.x17 = 1#64 := by rw [hx17_1, hx17]; rfl
  have hpst_1' : rb_1.pstate = subPState 1#64 3#64 := by rw [hpst_1, hx17]; rfl
  have hx1_1' : rb_1.x1 = sp + 0x6d70#64 := by rw [hx1_1, BitVec.add_assoc]; congr 1
  have hx8_1' : rb_1.x8 = (sp + 0x4610#64) + 16#64 := by
    rw [hx8_1, show (sp + 0x4410#64) + 512#64 = sp + 0x4610#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_nttE_branch_taken hpst_1' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_nttE_one_iter rb_1 (dq := .full) hp4 hsp16 ha1 hz_bnd hb1 hinv_1 hx1_1' hx8_1'
      (by rw [hx17_1']; change (sp + 0x4410#64) + 0x200#64 = sp + 0x4610#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_1) (zInit := z_1) (out0 := out1) (old7508 := rb.x8)
      (Frame := ptsTo (sp + 0x6cf0#64) .full prf3 ∗ ptsTo (sp + 0x6df0#64) .full prf5 ∗
        ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf3)))) ∗
        ptsTo (sp + 0x4810#64) .full (poly32Bytes out2) ∗ Frame)
      fun rb_2 s23_2 z_2 hinv_2 hx1_2 hx8_2 hx17_2 hpst_2 hB1 hR1 => ?_)
  have hx17_2' : rb_2.x17 = 2#64 := by rw [hx17_2, hx17_1']; rfl
  have hpst_2' : rb_2.pstate = subPState 2#64 3#64 := by rw [hpst_2, hx17_1']; rfl
  have hx1_2' : rb_2.x1 = sp + 0x6df0#64 := by rw [hx1_2, BitVec.add_assoc]; congr 1
  have hx8_2' : rb_2.x8 = (sp + 0x4810#64) + 16#64 := by
    rw [hx8_2, show (sp + 0x4610#64) + 512#64 = sp + 0x4810#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_nttE_branch_taken hpst_2' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_nttE_one_iter rb_2 (dq := .full) hp5 hsp16 ha2 hz_bnd hb2 hinv_2 hx1_2' hx8_2'
      (by rw [hx17_2']; change (sp + 0x4410#64) + 0x400#64 = sp + 0x4810#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_2) (zInit := z_2) (out0 := out2) (old7508 := rb_1.x8)
      (Frame := ptsTo (sp + 0x6cf0#64) .full prf3 ∗ ptsTo (sp + 0x6d70#64) .full prf4 ∗
        ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf3)))) ∗
        ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf4)))) ∗ Frame)
      fun rb_3 s23_3 z_3 hinv_3 _ _ _ hpst_3 hB2 hR2 => ?_)
  have hpst_3' : rb_3.pstate = subPState 3#64 3#64 := by rw [hpst_3, hx17_2']; rfl
  refine step_nttE_branch_exit hpst_3' ?_
  refine Reaches.mono_pre ?_
    (hcont rb_3 s23_3 z_3 rb_2.x8 hinv_3.hsp hinv_3.hx29 hB0 hR0 hB1 hR1 hB2 hR2)
  rw [polyVec3Sep_mkVec3,
      show (sp + 0x4410#64) + 0x0200#64 = sp + 0x4610#64 by rw [BitVec.add_assoc]; congr 1,
      show (sp + 0x4410#64) + 0x0400#64 = sp + 0x4810#64 by rw [BitVec.add_assoc]; congr 1]
  sep_perm

private theorem step_nttE_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {sigma : List (BitVec 8)}
    {s23 zInit out0 out1 out2 : Fin 32 → BitVec 128} {old7508 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32)
    (hsp16 : sp.toNat % 16 = 0)
    (hsp_hi : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : ELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = sp + 0x6cf0#64)
    (hx17 : rb.x17 = 0#64)
    (hx8 : rb.x8 = (sp + 0x4410#64) + 16#64)
    (hcont : ∀ (rbOut : MachineRegs) (eHat16 : Fin 3 → Poly16)
        (s23Out zOut : Fin 32 → BitVec 128) (last7508 : BitVec 64),
      rbOut.sp = sp →
      rbOut.x29 = sp + 0x7550#64 →
      Vec3Represents 1664 eHat16 ((sampleVecCbd2 3 sigma 3).map polyNtt) →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x65d0#64)
        (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         cbd2CstSlots sp ∗
         ptsTo (sp + 0x6cf0#64) .full (shake256List 128 (sigma ++ [3#8])) ∗
         ptsTo (sp + 0x6d70#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
         ptsTo (sp + 0x6df0#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
         vecSlotsFrom sp .full s23Out 0x600 0 23 ∗
         ptsTo (sp + 0x7508#64) .full (leBytes64 last7508) ∗
         ptsTo (sp + 0x2730#64) .full (poly32Bytes zOut) ∗
         polyVec3Sep (sp + 0x4410#64) .full eHat16 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x500c#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       cbd2CstSlots sp ∗
       ptsTo (sp + 0x6cf0#64) .full (shake256List 128 (sigma ++ [3#8])) ∗
       ptsTo (sp + 0x6d70#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
       ptsTo (sp + 0x6df0#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
       vecSlotsFrom sp .full s23 0x600 0 23 ∗
       ptsTo (sp + 0x7508#64) .full (leBytes64 old7508) ∗
       ptsTo (sp + 0x2730#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x4610#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x4810#64) .full (poly32Bytes out2) ∗ Frame) post := by
  refine step_nttE_loop_prf rb
    (shake256List_length 128 (sigma ++ [3#8]))
    (shake256List_length 128 (sigma ++ [4#8]))
    (shake256List_length 128 (sigma ++ [5#8]))
    hsp16 hsp_hi hz_bnd hinv hx1 hx17 hx8
    fun rbOut s23Out zOut last7508 hsp h29 hB0 hR0 hB1 hR1 hB2 hR2 => ?_
  obtain ⟨hE0, hE1, hE2⟩ := sampleVecCbd2_eHat_getD hsig
  refine hcont rbOut _ s23Out zOut last7508 hsp h29 ?_
  intro ⟨i, hi⟩
  match i with
  | 0 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 3 sigma 3).map polyNtt).getD 0 zeroPoly)
         rw [mkVec3Poly16_val_0, hE0]; exact ⟨hB0, hR0⟩
  | 1 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 3 sigma 3).map polyNtt).getD 1 zeroPoly)
         rw [mkVec3Poly16_val_1, hE1]; exact ⟨hB1, hR1⟩
  | 2 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 3 sigma 3).map polyNtt).getD 2 zeroPoly)
         rw [mkVec3Poly16_val_2, hE2]; exact ⟨hB2, hR2⟩
  | n + 3 => omega

end LoopIrreducible

/-! ## 3. Stack Materialization/Reclamation Helpers & `step_trackB : TrackBContract` -/

private theorem genSlots16_23_eq_vecSlotsFrom (sp : BitVec 64) (f : Nat → BitVec 128) :
    genSlots16 sp 0x0600 f 23 =
      vecSlotsFrom sp .full (fun i => f i.val) 0x0600 0 23 := by
  simp only [genSlots16, vecSlotsFrom, Nat.reduceAdd, AtomSep.sepConj_emp]

private theorem with_scratch512_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (scratchPtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit scratchPtr 512 ∗ R)
    (hcont : ∀ z : Fin 32 → BitVec 128,
      Reaches onExit pc (ptsTo scratchPtr .full (poly32Bytes z) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (reaches_with_scratch512 hcont)

private theorem restore_scratch512_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (scratchPtr : BitVec 64) {z : Fin 32 → BitVec 128} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsTo scratchPtr .full (poly32Bytes z) ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit scratchPtr 512 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (reaches_restore_scratch512 hcont)

private theorem with_s23_at {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit (sp + 0x0600#64) 0x0170 ∗ R)
    (h : ∀ s23 : Fin 32 → BitVec 128,
      Reaches onExit pc (vecSlotsFrom sp .full s23 0x0600 0 23 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  change Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 0x0600) (16 * 23) ∗ R) post
  refine reaches_with_genSlots16 0x0600 23 (by decide) fun f => ?_
  rw [genSlots16_23_eq_vecSlotsFrom sp f]
  exact h (fun i => f i.val)

private theorem restore_s23_at {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {s23 : Fin 32 → BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ vecSlotsFrom sp .full s23 0x0600 0 23 ∗ R)
    (h : Reaches onExit pc (ptsToUninit (sp + 0x0600#64) 0x0170 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  rw [vecSlotsFrom_eq_ptsTo sp .full s23 0x0600 0 23 (by decide)]
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 (0x0600 + 16 * 0)) ?_
  rw [vecs128BytesFrom_length]
  exact h

private theorem with_cell8_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit addr 8 ∗ R)
    (h : ∀ w : BitVec 64, Reaches onExit pc (ptsTo addr .full (leBytes64 w) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  refine Reaches.materialize_uninit addr 8 fun bs hbs => ?_
  have hbs64 : bs = leBytes64 (word64OfBytesLE bs 0) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  rw [hbs64]
  exact h (word64OfBytesLE bs 0)

private theorem forget_cbd2CstSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      ((ptsToUninit (sp + 0x05e0#64) 0x0020 ∗ ptsToUninit (sp + 0x0770#64) 0x0160) ∗ R) post)
    (hp : P ⊢ cbd2CstSlots sp ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  rw [cbd2CstSlots_eq_ntt_dec sp]
  refine Reaches.bupd_left
    ((by sep_perm : (cbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x770) ∗ R ⊢
        cbd2CstSlotsDec sp 0x770 ∗ (cbdCstNtt sp ∗ R)).trans
      ((AtomSep.sepConj_mono_left _ (cbd2CstSlotsDec_to_uninit sp 0x770)).trans
        (AtomSep.bupd_frame_r _ _))) ?_
  unfold cbdCstNtt
  refine forget_ptsTo_at (addr := sp + 0x5e0#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x5f0#64) ?_
  simp only [AtomSep.length_leBytes128]
  refine rw_sep_at (sp_uninit_split sp 0x05e0 16 16).symm ?_
  exact Reaches.mono_pre (by sep_perm) hcont

private theorem with_code_zeta {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R) post)
    (hp : P ⊢ FromSeedLoadedCtx pl ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  have hcz : FromSeedLoadedCtx pl ⊢
      CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded zetaAtom pl :=
    Entails.trans (ctx_code_zeta pl) (AtomSep.sepConj_elim_right _ _)
  exact Reaches.mono_pre
    (hp.trans (Entails.trans (AtomSep.sepConj_mono_left R hcz) (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)))
    hcont

section TrackBProof
attribute [local irreducible] FromSeedLoadedCtx shake256List cbd2CstSlots polyVec3Sep
  poly32Bytes PolyVec128 vecSlotsFrom

/-- Track B (`+0x349c .. +0x65d0`): `SHAKE-256` + `cbd2` + forward binomial NTT for `sHat` and `eHat`. -/
theorem step_trackB : TrackBContract := by
  intro onExit pl hpl hk sp remCap sigma rb1 R post hsig hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x26 hcont
  -- 1. Split entry `ptsToUninit` blocks at `+0x349c`
  have hu_00b0 : ptsToUninit (sp + 0x00b0#64) 0x0820 =
      (ptsToUninit (sp + 0x00b0#64) 0x0530 ∗ ptsToUninit (sp + 0x05e0#64) 0x0020 ∗
       ptsToUninit (sp + 0x0600#64) 0x0170 ∗ ptsToUninit (sp + 0x0770#64) 0x0160) := by
    rw [sp_uninit_split sp 0x00b0 0x0530 0x02f0, sp_uninit_split sp 0x05e0 0x0020 0x02d0,
        sp_uninit_split sp 0x0600 0x0170 0x0160]
  have hu_20d0 : ptsToUninit (sp + 0x20d0#64) 0x5240 =
      (ptsToUninit (sp + 0x20d0#64) 0x0040 ∗
       ptsToUninit (sp + 0x2110#64) 512 ∗ ptsToUninit (sp + 0x2310#64) 512 ∗ ptsToUninit (sp + 0x2510#64) 512 ∗
       ptsToUninit (sp + 0x2710#64) 0x0020 ∗ ptsToUninit (sp + 0x2730#64) 0x0180 ∗
       ptsToUninit (sp + 0x28b0#64) 0x0080 ∗ ptsToUninit (sp + 0x2930#64) 0x1ae0 ∗
       ptsToUninit (sp + 0x4410#64) 0x0080 ∗ ptsToUninit (sp + 0x4490#64) 0x0180 ∗
       ptsToUninit (sp + 0x4610#64) 0x0400 ∗ ptsToUninit (sp + 0x4a10#64) 0x22e0 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗ ptsToUninit (sp + 0x6d70#64) 0x0100 ∗
       ptsToUninit (sp + 0x6e70#64) 0x0320 ∗ ptsToUninit (sp + 0x7190#64) 0x0080 ∗
       ptsToUninit (sp + 0x7210#64) 0x0100) := by
    rw [sp_uninit_split sp 0x20d0 0x0040 0x5200, sp_uninit_split sp 0x2110 512 0x5000,
        sp_uninit_split sp 0x2310 512 0x4e00, sp_uninit_split sp 0x2510 512 0x4c00,
        sp_uninit_split sp 0x2710 0x0020 0x4be0, sp_uninit_split sp 0x2730 0x0180 0x4a60,
        sp_uninit_split sp 0x28b0 0x0080 0x49e0, sp_uninit_split sp 0x2930 0x1ae0 0x2f00,
        sp_uninit_split sp 0x4410 0x0080 0x2e80, sp_uninit_split sp 0x4490 0x0180 0x2d00,
        sp_uninit_split sp 0x4610 0x0400 0x2900, sp_uninit_split sp 0x4a10 0x22e0 0x0620,
        sp_uninit_split sp 0x6cf0 0x0080 0x05a0, sp_uninit_split sp 0x6d70 0x0100 0x04a0,
        sp_uninit_split sp 0x6e70 0x0320 0x0180, sp_uninit_split sp 0x7190 0x0080 0x0100]
  have hu_7330 : ptsToUninit (sp + 0x7330#64) 0x01e0 =
      (ptsToUninit (sp + 0x7330#64) 0x0020 ∗ ptsToUninit (sp + 0x7350#64) 0x0020 ∗
       ptsToUninit (sp + 0x7370#64) 0x0070 ∗ ptsToUninit (sp + 0x73e0#64) 0x0100 ∗
       ptsToUninit (sp + 0x74e0#64) 0x0028 ∗ ptsToUninit (sp + 0x7508#64) 8) := by
    rw [sp_uninit_split sp 0x7330 0x0020 0x01c0, sp_uninit_split sp 0x7350 0x0020 0x01a0,
        sp_uninit_split sp 0x7370 0x0070 0x0130, sp_uninit_split sp 0x73e0 0x0100 0x0030,
        sp_uninit_split sp 0x74e0 0x0028 8]
  rw [hu_00b0, hu_20d0, hu_7330]
  -- 2. Run `sHat` setup (`+0x349c -> +0x37f8`)
  refine Reaches.mono_pre (by sep_perm)
    (step_nttS_setup hpl hk rb1 hsp16 hsp_bnd hrem hrb_sp hrb_x26 hrb_fp hsig
      (R := ptsToUninit (sp + 0x0040#64) 0x0068 ∗
        ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
        ptsToUninit (sp + 0x00b0#64) 0x0530 ∗ ptsToUninit (sp + 0x0600#64) 0x0170 ∗
        ptsToUninit (sp + 0x20d0#64) 0x0040 ∗
        ptsToUninit (sp + 0x2110#64) 512 ∗ ptsToUninit (sp + 0x2310#64) 512 ∗ ptsToUninit (sp + 0x2510#64) 512 ∗
        ptsToUninit (sp + 0x2710#64) 0x0020 ∗ ptsToUninit (sp + 0x28b0#64) 0x0080 ∗
        ptsToUninit (sp + 0x2930#64) 0x1ae0 ∗ ptsToUninit (sp + 0x4490#64) 0x0180 ∗
        ptsToUninit (sp + 0x4610#64) 0x0400 ∗ ptsToUninit (sp + 0x4a10#64) 0x22e0 ∗
        ptsToUninit (sp + 0x6d70#64) 0x0100 ∗ ptsToUninit (sp + 0x6e70#64) 0x0320 ∗
        ptsToUninit (sp + 0x7210#64) 0x0100 ∗ ptsToUninit (sp + 0x7350#64) 0x0020 ∗
        ptsToUninit (sp + 0x7370#64) 0x0070 ∗ ptsToUninit (sp + 0x74e0#64) 0x0028 ∗
        ptsToUninit (sp + 0x7508#64) 8 ∗ R)
      fun rbS hinvS hx1S hx4S hx8S hx26S => ?_)
  -- 3. Materialize `s23`, `sp + 0x7508`, `sp + 0x4410`, and `sHat` output slots `0x2110..0x2710`
  refine rw_sep_at (sp_uninit_split sp 0x4410 0x0080 0x0180).symm ?_
  refine with_scratch512_at (sp + 0x4410#64) (by sep_cancel; exact Entails.refl _) fun zInitS => ?_
  refine with_scratch512_at (sp + 0x2110#64) (by sep_cancel; exact Entails.refl _) fun outS0 => ?_
  refine with_scratch512_at (sp + 0x2310#64) (by sep_cancel; exact Entails.refl _) fun outS1 => ?_
  refine with_scratch512_at (sp + 0x2510#64) (by sep_cancel; exact Entails.refl _) fun outS2 => ?_
  refine with_s23_at (sp := sp) (by sep_cancel; exact Entails.refl _) fun s23_0 => ?_
  refine with_cell8_at (sp + 0x7508#64) (by sep_cancel; exact Entails.refl _) fun old7508 => ?_
  -- 4. Run 3-iteration `sHat` loop (`+0x37f8 -> +0x4dc8`)
  refine with_code_zeta (pl := pl) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_nttS_loop rbS hsig hsp16 hsp_bnd hpl.zeta_bound hinvS hx1S hx4S hx8S hx26S
      (s23 := s23_0) (zInit := zInitS) (out0 := outS0) (out1 := outS1) (out2 := outS2) (old7508 := old7508)
      (Frame := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x0040#64) 0x0068 ∗ ptsToUninit (sp + 0x00b0#64) 0x0530 ∗
        ptsToUninit (sp + 0x20d0#64) 0x0040 ∗ ptsToUninit (sp + 0x2710#64) 0x0020 ∗
        ptsToUninit (sp + 0x28b0#64) 0x0080 ∗ ptsToUninit (sp + 0x2930#64) 0x1ae0 ∗
        ptsToUninit (sp + 0x4610#64) 0x0400 ∗ ptsToUninit (sp + 0x4a10#64) 0x22e0 ∗
        ptsToUninit (sp + 0x6cf0#64) 0x0080 ∗ ptsToUninit (sp + 0x6d70#64) 0x0100 ∗
        ptsToUninit (sp + 0x6e70#64) 0x0320 ∗ ptsToUninit (sp + 0x7190#64) 0x0080 ∗
        ptsToUninit (sp + 0x7210#64) 0x0100 ∗
        ptsTo (sp + 0x7310#64) .full sigma ∗ ptsTo (sp + 0x7330#64) .full sigma ∗
        ptsToUninit (sp + 0x7350#64) 0x0020 ∗ ptsToUninit (sp + 0x7370#64) 0x0070 ∗
        ptsToUninit (sp + 0x73e0#64) 0x0100 ∗ ptsToUninit (sp + 0x74e0#64) 0x0028 ∗ R)
      fun rbMid sHat16 s23_1 zOutS last7508S hspM hfpM hx22M hRepS => ?_)
  refine Reaches.mono_pre
    (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _)) ?_
  -- 5. Reclaim `sHat` scratch (`prf0..2`, `sp + 0x4410..0x4a10`) for `eHat` setup (`+0x4dc8 -> +0x500c`)
  refine restore_scratch512_at (sp + 0x4410#64) (by sep_cancel; exact Entails.refl _) ?_
  refine forget_ptsTo_at (addr := sp + 0x2730#64) (bs := shake256List 128 (sigma ++ [0#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x27b0#64) (bs := shake256List 128 (sigma ++ [1#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x2830#64) (bs := shake256List 128 (sigma ++ [2#8])) ?_
  rw [shake256List_length, shake256List_length, shake256List_length]
  refine rw_sep_at (sp_uninit_split sp 0x4410 512 0x0400).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x6cf0 0x0080 0x0100).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x7370 0x0070 0x0100).symm ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_nttE_setup hpl hk rbMid hsp16 hsp_bnd hrem hspM hx22M hfpM hsig
      (R := cbd2CstSlots sp ∗ vecSlotsFrom sp .full s23_1 0x600 0 23 ∗
        ptsTo (sp + 0x7508#64) .full (leBytes64 last7508S) ∗
        polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsToUninit (sp + 0x0040#64) 0x0068 ∗
        ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
        ptsToUninit (sp + 0x00b0#64) 0x0530 ∗ ptsToUninit (sp + 0x20d0#64) 0x0040 ∗
        ptsToUninit (sp + 0x2710#64) 0x0020 ∗ ptsToUninit (sp + 0x27b0#64) 128 ∗
        ptsToUninit (sp + 0x2830#64) 128 ∗ ptsToUninit (sp + 0x28b0#64) 0x0080 ∗
        ptsToUninit (sp + 0x2930#64) 0x1ae0 ∗ ptsToUninit (sp + 0x4a10#64) 0x22e0 ∗
        ptsToUninit (sp + 0x6e70#64) 0x0320 ∗ ptsToUninit (sp + 0x7210#64) 0x0100 ∗
        ptsTo (sp + 0x7310#64) .full sigma ∗ ptsToUninit (sp + 0x7350#64) 0x0020 ∗
        ptsToUninit (sp + 0x74e0#64) 0x0028 ∗ R)
      fun rbE hinvE hx1E hx17E hx8E => ?_)
  -- 6. Materialize `sp + 0x2730..0x2930` (`512` B) and run 3-iteration `eHat` loop (`+0x500c -> +0x65d0`)
  refine rw_sep_at (sp_uninit_split sp 0x2830 128 0x0080).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x27b0 128 256).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x2730 0x0080 384).symm ?_
  refine with_scratch512_at (sp + 0x2730#64) (by sep_cancel; exact Entails.refl _) fun zInitE => ?_
  refine with_code_zeta (pl := pl) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_nttE_loop rbE hsig hsp16 hsp_bnd hpl.zeta_bound hinvE hx1E hx17E hx8E
      (s23 := s23_1) (zInit := zInitE)
      (out0 := fun _ => 0#128) (out1 := fun _ => 0#128) (out2 := fun _ => 0#128)
      (old7508 := last7508S)
      (Frame := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
        polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsToUninit (sp + 0x0040#64) 0x0068 ∗
        ptsTo (sp + 0x00a8#64) .full (leBytes64 (sp + 0x2110#64)) ∗
        ptsToUninit (sp + 0x00b0#64) 0x0530 ∗ ptsToUninit (sp + 0x20d0#64) 0x0040 ∗
        ptsToUninit (sp + 0x2710#64) 0x0020 ∗ ptsToUninit (sp + 0x2930#64) 0x1ae0 ∗
        ptsToUninit (sp + 0x4a10#64) 0x22e0 ∗ ptsToUninit (sp + 0x6e70#64) 0x0320 ∗
        ptsToUninit (sp + 0x7190#64) 0x0080 ∗ ptsToUninit (sp + 0x7210#64) 0x0100 ∗
        ptsTo (sp + 0x7310#64) .full sigma ∗ ptsTo (sp + 0x7330#64) .full sigma ∗
        ptsToUninit (sp + 0x7350#64) 0x0020 ∗ ptsToUninit (sp + 0x7370#64) 0x0170 ∗
        ptsToUninit (sp + 0x74e0#64) 0x0028 ∗ R)
      fun rb2 eHat16 s23_2 zOutE last7508E hsp2 hfp2 hRepE => ?_)
  refine Reaches.mono_pre
    (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _)) ?_
  -- 7. Reclaim all scratch regions into `TrackBContract` postcondition blocks
  refine restore_scratch512_at (sp + 0x2730#64) (by sep_cancel; exact Entails.refl _) ?_
  refine restore_s23_at (sp := sp) (by sep_cancel; exact Entails.refl _) ?_
  refine forget_cbd2CstSlots (sp := sp) ?_
  refine forget_ptsTo_at (addr := sp + 0x00a8#64) (bs := leBytes64 (sp + 0x2110#64)) ?_
  refine forget_ptsTo_at (addr := sp + 0x7508#64) (bs := leBytes64 last7508E) ?_
  refine forget_ptsTo_at (addr := sp + 0x6cf0#64) (bs := shake256List 128 (sigma ++ [3#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x6d70#64) (bs := shake256List 128 (sigma ++ [4#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x6df0#64) (bs := shake256List 128 (sigma ++ [5#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x7310#64) (bs := sigma) ?_
  refine forget_ptsTo_at (addr := sp + 0x7330#64) (bs := sigma) ?_
  rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64,
      shake256List_length, shake256List_length, shake256List_length, hsig]
  -- Merge `[0x0040 .. 0x08d0)` (`0x0890`), `[0x2710 .. 0x4410)` (`0x1d00`), `[0x4a10 .. 0x7510)` (`0x2b00`)
  have hm_0040 :
      (ptsToUninit (sp + 0x0040#64) 0x0068 ∗ ptsToUninit (sp + 0x00a8#64) 8 ∗
       ptsToUninit (sp + 0x00b0#64) 0x0530 ∗ ptsToUninit (sp + 0x05e0#64) 0x0020 ∗
       ptsToUninit (sp + 0x0600#64) 0x0170 ∗ ptsToUninit (sp + 0x0770#64) 0x0160) =
      ptsToUninit (sp + 0x0040#64) 0x0890 := by
    rw [sp_uninit_split sp 0x0040 0x0068 0x0828, sp_uninit_split sp 0x00a8 8 0x0820,
        sp_uninit_split sp 0x00b0 0x0530 0x02f0, sp_uninit_split sp 0x05e0 0x0020 0x02d0,
        sp_uninit_split sp 0x0600 0x0170 0x0160]
  have hm_2710 :
      (ptsToUninit (sp + 0x2710#64) 0x0020 ∗ ptsToUninit (sp + 0x2730#64) 512 ∗
       ptsToUninit (sp + 0x2930#64) 0x1ae0) =
      ptsToUninit (sp + 0x2710#64) 0x1d00 := by
    rw [sp_uninit_split sp 0x2710 0x0020 0x1ce0, sp_uninit_split sp 0x2730 512 0x1ae0]
  have hm_4a10 :
      (ptsToUninit (sp + 0x4a10#64) 0x22e0 ∗ ptsToUninit (sp + 0x6cf0#64) 128 ∗
       ptsToUninit (sp + 0x6d70#64) 128 ∗ ptsToUninit (sp + 0x6df0#64) 128 ∗
       ptsToUninit (sp + 0x6e70#64) 0x0320 ∗ ptsToUninit (sp + 0x7190#64) 0x0080 ∗
       ptsToUninit (sp + 0x7210#64) 0x0100 ∗ ptsToUninit (sp + 0x7310#64) 32 ∗
       ptsToUninit (sp + 0x7330#64) 32 ∗ ptsToUninit (sp + 0x7350#64) 0x0020 ∗
       ptsToUninit (sp + 0x7370#64) 0x0170 ∗ ptsToUninit (sp + 0x74e0#64) 0x0028 ∗
       ptsToUninit (sp + 0x7508#64) 8) =
      ptsToUninit (sp + 0x4a10#64) 0x2b00 := by
    rw [sp_uninit_split sp 0x4a10 0x22e0 0x0820, sp_uninit_split sp 0x6cf0 128 0x07a0,
        sp_uninit_split sp 0x6d70 128 0x0720, sp_uninit_split sp 0x6df0 128 0x06a0,
        sp_uninit_split sp 0x6e70 0x0320 0x0380, sp_uninit_split sp 0x7190 0x0080 0x0300,
        sp_uninit_split sp 0x7210 0x0100 0x0200, sp_uninit_split sp 0x7310 32 0x01e0,
        sp_uninit_split sp 0x7330 32 0x01c0, sp_uninit_split sp 0x7350 0x0020 0x01a0,
        sp_uninit_split sp 0x7370 0x0170 0x0030, sp_uninit_split sp 0x74e0 0x0028 8]
  refine rw_sep_at hm_0040 ?_
  refine rw_sep_at hm_2710 ?_
  refine rw_sep_at hm_4a10 ?_
  refine Reaches.mono_pre ?_ (hcont rb2 sHat16 eHat16 hsp2 hfp2 hRepS hRepE)
  sep_perm

end TrackBProof

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttE
