/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
import ProofLib.Process.FastElfRelocCore
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0

/-!
# Kyber-1024 Encaps `SampleNTT` Per-Row Shift & `4 × 3` `memcpy` Dispatch (`KyberSampleEncapsa`)

Proves `enc_row_copy_ok` (`kyberEncapsNeonAtom` `+0x3780 -> +0x07cc`), shifting the four `512`-byte
sampled polynomials in `sp + 0x0a30..0x12b0`, executing the four `memcpy` bounce triples into
`sp + 0x3250 + 0x800 * i + 0x200 * j` (`j = 0..3`), restoring scratch buffers to `ptsToUninit`,
and discharging `PolyBounded16 3328` and `PolyRepresents` via `sampleMatrixPoly_of_clamped256`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa

open Arm64 (word32OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement relocSiteAt CodeAtomLoaded)
open CryptoGames.MLKEM (bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap slotWordsFrom slot34WordsAt poly32WordsAt
  unfold_slot544_to_words34 fold_words32_to_take512
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memcpy_uninit step_sample_memcpy_overwrite
  RowClampedInv enter_seg_block exit_seg_block exit_seg_block_back
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (sampleMatrixPoly_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  KyberSampleEncapsPlacement EncapsSampleCtx encRowConsts
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a (
  EncPostSqueezeRegsLocal cnts4_60c0_eq slots4_0a30_eq
)

/-! ## 1. Output Polynomial Bundle & Shared Shift/Copy Combinators -/

/-- Functional and range guarantees for the `(i, j)` sampled matrix polynomial (`512` B). -/
@[expose] def EncSamplePolyOk (rho : List (BitVec 8)) (i j : Nat) (pBs : List (BitVec 8)) : Prop :=
  let matPoly := ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly
  pBs.length = 512 ∧
  bytesToPoly16 pBs = matPoly.map (BitVec.ofNat 16 ·) ∧
  PolyBounded16 3328 (bytesToPoly16 pBs) ∧
  PolyRepresents (bytesToPoly16 pBs) matPoly

theorem reaches_materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {addr : BitVec 64} {len : Nat}
    {post : BitVec 64 → SepProp}
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsTo addr .full bs ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsToUninit addr len ∗ rAfter))) post := by
  rw [AtomSep.Reaches.iff_execAt]
  have hperm1 :
      ((ctx ∗ (regsAtom ∗ (ptsToUninit addr len ∗ rAfter))) ∗
        (∀ₛ pc', post pc' -∗ AtomSep.ExecAt onExit pc')) =
      (ptsToUninit addr len ∗
        ((ctx ∗ (regsAtom ∗ rAfter)) ∗ (∀ₛ pc', post pc' -∗ AtomSep.ExecAt onExit pc'))) := by
    apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hperm1]
  refine AtomSep.ExecAt.materialize_uninit addr len fun bs hbs => ?_
  exact AtomSep.Entails.trans (by sep_perm) (AtomSep.Reaches.iff_execAt.mp (h bs hbs))

theorem split_hdr128_0_4_at (sp : BitVec 64) (off off8 : Nat) (h8 : off + 8 = off8 := by decide) :
    ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0x00000000000000040000000000000000#128) =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
        ptsTo (sp + BitVec.ofNat 64 off8) .full (leBytes64 4#64)) := by
  subst h8
  rw [show leBytes128 0x00000000000000040000000000000000#128 = leBytes64 0#64 ++ leBytes64 4#64 by decide,
      AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
      AtomSep.length_leBytes64, AtomSep.atomAddr_add_off_add sp off 8]

theorem merge_8_512 {sp : BitVec 64} (off off8 : Nat) (hoff8 : off + 8 = off8)
    {hdr p : List (BitVec 8)} (hhdr : hdr.length = 8) (hp : p.length = 512) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full hdr ∗ ptsTo (sp + BitVec.ofNat 64 off8) .full p) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (hdr ++ p) := by
  subst hoff8
  rw [AtomSep.ptsTo_append (by rw [hhdr, hp]; decide), hhdr, AtomSep.atomAddr_add_off_add sp off 8]

theorem rowPtr_eq_at {sp : BitVec 64} (base : Nat) {i : Nat} (hi : i < 4) :
    (sp + BitVec.ofNat 64 base) + (BitVec.ofNat 64 i <<< 11) =
      sp + BitVec.ofNat 64 (base + 0x800 * i) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · rw [BitVec.add_assoc, show (0#64 <<< 11 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]; rfl
  · rw [BitVec.add_assoc, show (1#64 <<< 11 : BitVec 64) = 2048#64 from rfl, ← BitVec.ofNat_add]
  · rw [BitVec.add_assoc, show (2#64 <<< 11 : BitVec 64) = 4096#64 from rfl, ← BitVec.ofNat_add]
  · rw [BitVec.add_assoc, show (3#64 <<< 11 : BitVec 64) = 6144#64 from rfl, ← BitVec.ofNat_add]

theorem uninit_split2 (sp : BitVec 64) (off offA lenA lenB lenT : Nat)
    (h1 : off + lenA = offA := by decide) (h2 : lenA + lenB = lenT := by decide)
    (hb : lenA + lenB ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 off) lenT =
      (ptsToUninit (sp + BitVec.ofNat 64 off) lenA ∗ ptsToUninit (sp + BitVec.ofNat 64 offA) lenB) := by
  subst h1 h2; rw [AtomSep.ptsToUninit_add hb, AtomSep.atomAddr_add_off_add sp off lenA]

theorem uninit_merge_4x8 (sp : BitVec 64) (o0 o1 o2 o3 : Nat)
    (h1 : o0 + 8 = o1 := by decide) (h2 : o1 + 8 = o2 := by decide)
    (h3 : o2 + 8 = o3 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 8 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o1) 8 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o2) 8 ∗ ptsToUninit (sp + BitVec.ofNat 64 o3) 8))) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 32 := by
  subst h1 h2 h3; symm
  rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem uninit_merge_104 (sp : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 : Nat)
    (h1 : o0 + 8 = o1 := by decide) (h2 : o1 + 16 = o2 := by decide)
    (h3 : o2 + 16 = o3 := by decide) (h4 : o3 + 16 = o4 := by decide)
    (h5 : o4 + 16 = o5 := by decide) (h6 : o5 + 16 = o6 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 8 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o1) 16 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o2) 16 ∗
        (ptsToUninit (sp + BitVec.ofNat 64 o3) 16 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o4) 16 ∗
          (ptsToUninit (sp + BitVec.ofNat 64 o5) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 o6) 16)))))) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 104 := by
  subst h1 h2 h3 h4 h5 h6; symm
  rw [show (104 : Nat) = 8 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem uninit_merge_2176 (sp : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 : Nat)
    (h1 : o0 + 16 = o1 := by decide) (h2 : o1 + 512 = o2 := by decide)
    (h3 : o2 + 512 = o3 := by decide) (h4 : o3 + 512 = o4 := by decide)
    (h5 : o4 + 512 = o5 := by decide) (h6 : o5 + 8 = o6 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 16 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o1) 512 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o2) 512 ∗
        (ptsToUninit (sp + BitVec.ofNat 64 o3) 512 ∗ (ptsToUninit (sp + BitVec.ofNat 64 o4) 512 ∗
          (ptsToUninit (sp + BitVec.ofNat 64 o5) 8 ∗ ptsToUninit (sp + BitVec.ofNat 64 o6) 104)))))) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 2176 := by
  subst h1 h2 h3 h4 h5 h6; symm
  rw [show (2176 : Nat) = 16 + (512 + (512 + (512 + (512 + (8 + 104))))) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem uninit_merge_2016 (sp : BitVec 64) (o0 o1 o2 : Nat)
    (h1 : o0 + 8 = o1 := by decide) (h2 : o1 + 512 = o2 := by decide) :
    (ptsToUninit (sp + BitVec.ofNat 64 o0) 8 ∗
      (ptsToUninit (sp + BitVec.ofNat 64 o1) 512 ∗ ptsToUninit (sp + BitVec.ofNat 64 o2) 1496)) =
      ptsToUninit (sp + BitVec.ofNat 64 o0) 2016 := by
  subst h1 h2; symm
  rw [show (2016 : Nat) = 8 + (512 + 1496) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]

theorem step_col_bounce_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {atom : CodeAtom} {ctx R : SepProp} [SepPersistent ctx]
    {sp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hmemcpy : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.memcpyAtom pl)
    (hsym : pl.symAddr "memcpy" = pl.atomAddr VerifiedLibraries.MuslRust.memcpyAtom.id) (halign : Nat.max atom.align 4 % 4 = 0)
    (bufA bufA8 bufB bufB8 : Nat)
    (hA8 : bufA + 8 = bufA8) (hB8 : bufB + 8 = bufB8)
    (hABnd : bufA + 520 ≤ 0x8000) (hBBnd : bufB + 520 ≤ 0x8000)
    {Keep : MachineRegs → Prop} (hKeepSp : ∀ rb, Keep rb → rb.sp = sp)
    (hKeepCS : ∀ rb rb', Keep rb → CalleeSavedPreserved rb rb' → Keep rb')
    {hdr8 pBs : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp : pBs.length = 512)
    (off1 off2 off3 srcOff dstOff : Nat) (hsrcOff : srcOff + 512 ≤ 0x8000) (hdstOff : dstOff + 512 ≤ 0x800)
    (hven1 : pl.veneerAt atom.id off1 = none)
    (hrel1 : relocSiteAt atom.relocs off1 = some ⟨off1, .call26, .sym "memcpy" false, 0⟩)
    (hw1 : (word32OfBytesLE atom.bytes off1) &&& 0xfc000000#32 = 0x94000000#32)
    (hven2 : pl.veneerAt atom.id off2 = none)
    (hrel2 : relocSiteAt atom.relocs off2 = some ⟨off2, .call26, .sym "memcpy" false, 0⟩)
    (hw2 : (word32OfBytesLE atom.bytes off2) &&& 0xfc000000#32 = 0x94000000#32)
    (hven3 : pl.veneerAt atom.id off3 = none)
    (hrel3 : relocSiteAt atom.relocs off3 = some ⟨off3, .call26, .sym "memcpy" false, 0⟩)
    (hw3 : (word32OfBytesLE atom.bytes off3) &&& 0xfc000000#32 = 0x94000000#32)
    (hmid_step : ∀ (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp), Keep rb1 →
      (∀ rb2 : MachineRegs, Keep rb2 →
        rb2.x0 = sp + BitVec.ofNat 64 bufB → rb2.x1 = sp + BitVec.ofNat 64 bufA → rb2.x2.toNat = 520 →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off2) (ctx ∗ (regsOwn rb2 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off1 + 4)) (ctx ∗ (regsOwn rb1 ∗ rT)) pst)
    (hfin_step : ∀ (rb3 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp), Keep rb3 →
      (∀ rb4 : MachineRegs, Keep rb4 →
        rb4.x0 = rowPtr + BitVec.ofNat 64 dstOff → rb4.x1 = sp + BitVec.ofNat 64 bufB8 → rb4.x2.toNat = 512 →
        Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off3) (ctx ∗ (regsOwn rb4 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off2 + 4)) (ctx ∗ (regsOwn rb3 ∗ rT)) pst)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hkeep : Keep rb)
    (hx0 : rb.x0 = sp + BitVec.ofNat 64 bufA8) (hx1 : rb.x1 = sp + BitVec.ofNat 64 srcOff) (hx2 : rb.x2.toNat = 512)
    (hcont : ∀ rb' : MachineRegs, Keep rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off3 + 4))
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗
           ptsToUninit (sp + BitVec.ofNat 64 bufB) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off1)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufB) 520 ∗
         ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R))) post := by
  have h520 : (hdr8 ++ pBs).length = 520 := by rw [List.length_append, hhdr, hp]
  have hd_bnd : (rowPtr + BitVec.ofNat 64 dstOff).toNat + 512 ≤ 2 ^ 64 := by
    by_cases h0 : dstOff = 0
    · subst h0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine step_sample_memcpy_uninit hcode hmemcpy hsym hven1 hrel1 hw1 halign
    (by rw [hKeepSp rb hkeep]; exact hsp16) hx0 hx1 hx2 hp
    (sp_off_no_wrap hspBnd (by omega)) (sp_off_no_wrap hspBnd hsrcOff) fun rb1 hcs1 _ => ?_
  refine hmid_step rb1 _ post (hKeepCS rb rb1 hkeep hcs1) fun rb2 hk2 hx0_2 hx1_2 hx2_2 => ?_
  refine AtomSep.Reaches.mono_pre
    (by rw [← merge_8_512 bufA bufA8 hA8 hhdr hp]; sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb2 ∗
        (ptsToUninit (sp + BitVec.ofNat 64 bufB) 520 ∗
          ptsTo (sp + BitVec.ofNat 64 bufA) .full (hdr8 ++ pBs) ∗
          ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
          ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R))) ?_
  refine step_sample_memcpy_uninit hcode hmemcpy hsym hven2 hrel2 hw2 halign
    (by rw [hKeepSp rb2 hk2]; exact hsp16) hx0_2 hx1_2 hx2_2 h520
    (sp_off_no_wrap hspBnd hBBnd) (sp_off_no_wrap hspBnd hABnd) fun rb3 hcs3 _ => ?_
  refine hfin_step rb3 _ post (hKeepCS rb2 rb3 hk2 hcs3) fun rb4 hk4 hx0_4 hx1_4 hx2_4 => ?_
  rw [← merge_8_512 bufB bufB8 hB8 hhdr hp, ← merge_8_512 bufA bufA8 hA8 hhdr hp]
  refine AtomSep.Reaches.mono_pre (by sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb4 ∗ (ptsTo (sp + BitVec.ofNat 64 bufA8) .full pBs ∗
        (ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsTo (sp + BitVec.ofNat 64 bufB) .full hdr8 ∗
         ptsTo (sp + BitVec.ofNat 64 bufB8) .full pBs ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗ R)))) ?_
  refine bupd_uninit_at_tail hp rfl ?_
  refine AtomSep.Reaches.mono_pre (by sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb4 ∗
        (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 bufB8) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufB) .full hdr8 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗ R))) ?_
  refine step_sample_memcpy_overwrite hcode hmemcpy hsym hven3 hrel3 hw3 halign
    (by rw [hKeepSp rb4 hk4]; exact hsp16) hx0_4 hx1_4 hx2_4
    List.length_replicate hp hd_bnd (sp_off_no_wrap hspBnd (by omega)) fun rb5 hcs5 _ => ?_
  have hk5 := hKeepCS rb4 rb5 hk4 hcs5
  refine AtomSep.Reaches.mono_pre
    (by rw [← merge_8_512 bufB bufB8 hB8 hhdr hp]; sep_perm :
      _ ⊢ ctx ∗ (regsOwn rb5 ∗ (ptsTo (sp + BitVec.ofNat 64 bufB) .full (hdr8 ++ pBs) ∗
        (ptsTo (rowPtr + BitVec.ofNat 64 dstOff) .full pBs ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + BitVec.ofNat 64 bufA) .full hdr8 ∗ ptsToUninit (sp + BitVec.ofNat 64 bufA8) 512 ∗ R)))) ?_
  refine bupd_uninit_at_tail h520 rfl ?_
  exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb5 hk5)

/-! ## 2. Encaps Sub-Atoms & NEON Slot-Shift Phase (`+0x3780 -> +0x3b9c`) -/

private def encShiftColRegionBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x3780 0x598

set_option maxRecDepth 200000 in
private theorem encShiftColRegionBytes_eq :
    encShiftColRegionBytes = (kyberEncapsNeonAtom.bytes.drop 0x3780).take 0x598 := by
  rw [← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]
  exact FastElfCore.fastBytesEq_sound rfl

private theorem encShiftCol_subBytes_eq {bs : List (BitVec 8)} (off rel len : Nat)
    (hoff : off = 0x3780 + rel := by rfl)
    (hbnd : rel + len ≤ 0x598 := by decide)
    (h : FastElfCore.fastBytesEq bs
      (FastElfCore.fastTake len (FastElfCore.fastDropBytes rel encShiftColRegionBytes)) = true := by rfl) :
    bs = (kyberEncapsNeonAtom.bytes.drop off).take len := by
  subst hoff
  have hbs : bs = (encShiftColRegionBytes.drop rel).take len := by
    rw [← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]
    exact FastElfCore.fastBytesEq_sound h
  rw [hbs, encShiftColRegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem encShiftCol_bl_word_ok (off rel : Nat)
    (hoff : off = 0x3780 + rel := by rfl)
    (hbnd : rel + 4 ≤ 0x598 := by decide)
    (h : word32OfBytesLE (FastElfCore.fastDropBytes rel encShiftColRegionBytes) 0 &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE kyberEncapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  subst hoff
  rw [← AtomSep.ObjLink.word32OfBytesLE_drop_take kyberEncapsNeonAtom.bytes hbnd,
      ← encShiftColRegionBytes_eq, AtomSep.ObjLink.word32OfBytesLE_eq_drop_zero,
      ← FastElfCore.fastDropBytes_eq_drop]
  exact h

private theorem encShiftCol_bytes_len {bs : List (BitVec 8)} (len : Nat)
    (h : FastElfCore.fastLenBytes bs = len := by rfl) : bs.length = len := by
  rw [← FastElfCore.fastLenBytes_eq_length]; exact h

private meta partial def buildBalSep (xs : Array Lean.Expr) (lo hi : Nat) : Lean.Expr :=
  if hi ≤ lo then Lean.mkConst ``AtomSep.emp
  else if lo + 1 == hi then xs[lo]!
  else
    let mid := lo + (hi - lo) / 2
    Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj) (buildBalSep xs lo mid) (buildBalSep xs mid hi)

private meta partial def extractNatLit? (e : Lean.Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let .lit (.natVal n) := e then some n
  else if e.isAppOfArity ``OfNat.ofNat 3 then extractNatLit? (e.getArg! 1)
  else if e.isAppOfArity ``BitVec.ofNat 2 then extractNatLit? (e.getArg! 1)
  else if e.isAppOfArity ``Nat.succ 1 then (extractNatLit? (e.getArg! 0)).map (· + 1)
  else if e.isConstOf ``Nat.zero then some 0
  else none

private meta def extractSpAddOff? (spExpr addr : Lean.Expr) : Option Nat :=
  let a := addr.cleanupAnnotations
  if a == spExpr then some 0
  else if a.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := (a.getArg! 4).cleanupAnnotations
    if lhs == spExpr then extractNatLit? (a.getArg! 5) else none
  else none

private meta def mkRawBv64 (n : Nat) : Lean.Expr :=
  Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkRawNatLit 64) (Lean.mkRawNatLit n)

/-- Pack all `ptsTo (sp + off) .full (leBytes128 v)` / `ptsToU128` / `ptsToUninit (sp + off) 16`
    slots into a balanced `∗`-tree `M` of canonical `ptsToU128` leaves for `sym_inv_fast`. -/
local elab "enc_bal_mem" : tactic =>
  open Lean Meta Elab Tactic in do
  let g0 ← getMainGoal
  let g1 ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
  let gNext ← g1.withContext <| AtomSep.SepTacImpl.withSepRecDepth do
    let tgt := (← instantiateMVars (← g1.getType)).cleanupAnnotations
    let onExit := tgt.getArg! 0; let pc := tgt.getArg! 1
    let P := tgt.getArg! 2; let post := tgt.getArg! 3
    let pC := P.cleanupAnnotations
    let cExpr := pC.getArg! 0; let bExpr := pC.getArg! 1
    let flat ← AtomSep.flattenSepConj bExpr
    let mut regsExpr? : Option Expr := none
    let mut spExpr? : Option Expr := none
    for a in flat.atoms do
      let ac := a.cleanupAnnotations
      if regsExpr?.isNone && ac.isAppOfArity ``regsOwn 1 then
        regsExpr? := some a
        let rbC := (ac.getArg! 0).cleanupAnnotations
        if rbC.isAppOfArity ``MachineRegs.mk 35 then spExpr? := some (rbC.getArg! 31)
    let some regsExpr := regsExpr? | throwError "enc_bal_mem: regsOwn not found"
    let some spExpr := spExpr? | throwError "enc_bal_mem: MachineRegs.mk not unpacked"
    let mut origLeaves : Array Expr := #[]
    let mut canonLeaves : Array Expr := #[]
    let mut frameAtoms : Array Expr := #[]
    let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let addInst ← synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
    let nat16 ← mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit 16, none]
    for a in flat.atoms do
      if a == regsExpr then continue
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``AtomSep.ptsToU128 3 &&
         (ac.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origLeaves := origLeaves.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          canonLeaves := canonLeaves.push (mkApp3 (mkConst ``AtomSep.ptsToU128) addrC (mkConst ``AtomSep.Dfrac.full) (ac.getArg! 2))
          continue
      if ac.isAppOfArity ``AtomSep.ptsTo 3 &&
         (ac.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full &&
         (ac.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origLeaves := origLeaves.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          let val128 := (ac.getArg! 2).cleanupAnnotations.getArg! 0
          canonLeaves := canonLeaves.push (mkApp3 (mkConst ``AtomSep.ptsToU128) addrC (mkConst ``AtomSep.Dfrac.full) val128)
          continue
      if ac.isAppOfArity ``AtomSep.ptsToUninit 2 && extractNatLit? (ac.getArg! 1) == some 16 then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origLeaves := origLeaves.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          canonLeaves := canonLeaves.push (mkApp2 (mkConst ``AtomSep.ptsToUninit) addrC nat16)
          continue
      frameAtoms := frameAtoms.push a
    let mOrig := buildBalSep origLeaves 0 origLeaves.size
    let mCanon := buildBalSep canonLeaves 0 canonLeaves.size
    let (rFrame, _) := AtomSep.unflattenSepBig frameAtoms
    let bOrig := mkApp2 (mkConst ``AtomSep.sepConj) regsExpr (mkApp2 (mkConst ``AtomSep.sepConj) mOrig rFrame)
    let bCanon := mkApp2 (mkConst ``AtomSep.sepConj) regsExpr (mkApp2 (mkConst ``AtomSep.sepConj) mCanon rFrame)
    let some hPerm ← AtomSep.SepTacImpl.proveSepPermEq bExpr bOrig
      | throwError "enc_bal_mem: failed entry perm"
    let hCanon ← mkExpectedTypeHint (← mkEqRefl bCanon) (← mkEq bOrig bCanon)
    let hEq ← mkEqTrans hPerm hCanon
    let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) cExpr bCanon
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pc nextPre post) (← g1.getTag)
    g1.assign (mkAppN (mkConst ``LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0.reaches_eq_body_after_code)
      #[onExit, pc, cExpr, bExpr, bCanon, post, hEq, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

private theorem enter_seg_block_bal {onExit : ProcessOutcome → Prop} {atom sub : CodeAtom}
    {pl : LinkPlacement} {ctx M R : SepProp} [SepPersistent ctx] {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (startOff : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsub : CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)))
    (hcont : Reaches onExit
      ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)).atomAddr sub.id + 0#64)
      (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)) ∗
        (regsOwn rb ∗ (M ∗ (R ∗ ctx)))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)
      (ctx ∗ (regsOwn rb ∗ (M ∗ R))) post := by
  refine enter_seg_block startOff hcode hsub ?_
  rw [AtomSep.sepConj_assoc M R ctx]
  exact hcont

private theorem exit_seg_block_bal {onExit : ProcessOutcome → Prop} {atom sub : CodeAtom}
    {pl : LinkPlacement} {ctx M R : SepProp} {rb : MachineRegs}
    {post : BitVec 64 → SepProp}
    (startOff lenOff : Nat)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + lenOff))
      (ctx ∗ (regsOwn rb ∗ (M ∗ R))) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)).atomAddr sub.id +
        BitVec.ofNat 64 lenOff)
      (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)) ∗
        (regsOwn rb ∗ (M ∗ (R ∗ ctx)))) post := by
  rw [← AtomSep.sepConj_assoc M R ctx]
  exact exit_seg_block startOff lenOff hcont

private def PopU128 (a : BitVec 64) (v : BitVec 128) (M M' : SepProp) : Prop :=
  M = AtomSep.ptsToU128 a .full v ∗ M'

private theorem popU128_left_leaf (a : BitVec 64) (v : BitVec 128) (R : SepProp) :
    PopU128 a v (AtomSep.ptsToU128 a .full v ∗ R) R := rfl

private theorem popU128_right_leaf (a : BitVec 64) (v : BitVec 128) (L : SepProp) :
    PopU128 a v (L ∗ AtomSep.ptsToU128 a .full v) L := AtomSep.sepConj_comm L _

private theorem popU128_left {a : BitVec 64} {v : BitVec 128} {L L' R : SepProp}
    (h : PopU128 a v L L') : PopU128 a v (L ∗ R) (L' ∗ R) := by
  unfold PopU128 at *; rw [h, AtomSep.sepConj_assoc]

private theorem popU128_right {a : BitVec 64} {v : BitVec 128} {L R R' : SepProp}
    (h : PopU128 a v R R') : PopU128 a v (L ∗ R) (L ∗ R') := by
  unfold PopU128 at *; rw [h, AtomSep.sepConj_left_comm]

private theorem reaches_pop_u128 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C regsAtom M M' R : SepProp} {a : BitVec 64} {v : BitVec 128} {post : BitVec 64 → SepProp}
    (hpop : PopU128 a v M M')
    (h : Reaches onExit pc (C ∗ (regsAtom ∗ (M' ∗ (ptsTo a .full (leBytes128 v) ∗ R)))) post) :
    Reaches onExit pc (C ∗ (regsAtom ∗ (M ∗ R))) post := by
  have heq : (M ∗ R) = (M' ∗ (ptsTo a .full (leBytes128 v) ∗ R)) := by
    rw [hpop, AtomSep.sepConj_assoc, AtomSep.sepConj_left_comm]; rfl
  rw [heq]; exact h

open Lean Meta Elab Tactic in
private meta partial def findPopU128? (spExpr : Expr) (targetOff : Nat) (M : Expr) :
    Option (Expr × Expr × Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0
    let r := mC.getArg! 1
    let lC := l.cleanupAnnotations
    if lC.isAppOfArity ``AtomSep.ptsToU128 3 then
      if extractSpAddOff? spExpr (lC.getArg! 0) == some targetOff then
        let a := lC.getArg! 0
        let v := lC.getArg! 2
        return (a, v, r, mkApp3 (mkConst ``popU128_left_leaf) a v r)
    let rC := r.cleanupAnnotations
    if rC.isAppOfArity ``AtomSep.ptsToU128 3 then
      if extractSpAddOff? spExpr (rC.getArg! 0) == some targetOff then
        let a := rC.getArg! 0
        let v := rC.getArg! 2
        return (a, v, l, mkApp3 (mkConst ``popU128_right_leaf) a v l)
    if let some (a, v, l', hL) := findPopU128? spExpr targetOff l then
      let m' := mkApp2 (mkConst ``AtomSep.sepConj) l' r
      return (a, v, m', mkApp6 (mkConst ``popU128_left) a v l l' r hL)
    if let some (a, v, r', hR) := findPopU128? spExpr targetOff r then
      let m' := mkApp2 (mkConst ``AtomSep.sepConj) l r'
      return (a, v, m', mkApp6 (mkConst ``popU128_right) a v l r r' hR)
  none

open Lean Meta Elab Tactic in
local elab "pop_u128_bal " spStx:term:max ppSpace offStx:num : tactic => do
  let g0 ← getMainGoal
  let gNext ← g0.withContext do
    let spExpr ← Lean.Elab.Term.elabTerm spStx none
    let targetOff := offStx.getNat
    let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do throwError "pop_u128_bal: expected Reaches"
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let cExpr := P.getArg! 0
    let bExpr := P.getArg! 1
    let regsAtom := bExpr.getArg! 0
    let body := bExpr.getArg! 1
    let mExpr := body.getArg! 0
    let rExpr := body.getArg! 1
    let some (a, v, m', hPop) := findPopU128? spExpr targetOff mExpr
      | throwError "pop_u128_bal: offset {targetOff} not found in balanced tree"
    let leBytes := mkApp (mkConst ``Arm64.leBytes128) v
    let pAtom := mkApp3 (mkConst ``AtomSep.ptsTo) a (mkConst ``AtomSep.Dfrac.full) leBytes
    let rNew := mkApp2 (mkConst ``AtomSep.sepConj) pAtom rExpr
    let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) cExpr
      (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom
        (mkApp2 (mkConst ``AtomSep.sepConj) m' rNew))
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit pc nextPre post) (← g0.getTag)
    g0.assign (mkAppN (mkConst ``reaches_pop_u128)
      #[onExit, pc, cExpr, regsAtom, mExpr, m', rExpr, a, v, post, hPop, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

private def PopProp (X M M' : SepProp) : Prop :=
  M = X ∗ M'

private theorem popProp_left_leaf (X R : SepProp) : PopProp X (X ∗ R) R := rfl

private theorem popProp_right_leaf (X L : SepProp) : PopProp X (L ∗ X) L :=
  AtomSep.sepConj_comm L X

private theorem popProp_left {X L L' R : SepProp} (h : PopProp X L L') :
    PopProp X (L ∗ R) (L' ∗ R) := by
  unfold PopProp at *; rw [h, AtomSep.sepConj_assoc]

private theorem popProp_right {X L R R' : SepProp} (h : PopProp X R R') :
    PopProp X (L ∗ R) (L ∗ R') := by
  unfold PopProp at *; rw [h, AtomSep.sepConj_left_comm]

private theorem reaches_unhide_pop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C regsAtom X M B B' : SepProp} {post : BitVec 64 → SepProp}
    (hpop : PopProp X B B') (heq : X = M)
    (h : Reaches onExit pc (C ∗ (regsAtom ∗ (M ∗ B'))) post) :
    Reaches onExit pc (C ∗ (regsAtom ∗ B)) post := by
  rw [hpop, heq]; exact h

open Lean Meta Elab Tactic in
private meta partial def findPopProp? (target : Expr) (B : Expr) : Option (Expr × Expr) := do
  let bC := B.cleanupAnnotations
  if bC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := bC.getArg! 0
    let r := bC.getArg! 1
    if l.cleanupAnnotations == target then
      return (r, mkApp2 (mkConst ``popProp_left_leaf) target r)
    if r.cleanupAnnotations == target then
      return (l, mkApp2 (mkConst ``popProp_right_leaf) target l)
    if let some (l', hL) := findPopProp? target l then
      let b' := mkApp2 (mkConst ``AtomSep.sepConj) l' r
      return (b', mkApp5 (mkConst ``popProp_left) target l l' r hL)
    if let some (r', hR) := findPopProp? target r then
      let b' := mkApp2 (mkConst ``AtomSep.sepConj) l r'
      return (b', mkApp5 (mkConst ``popProp_right) target l r r' hR)
  none

open Lean Meta Elab Tactic in
local elab "unhide_bal_mem " mVarId:ident ppSpace hEqId:ident : tactic => do
  let g0 ← getMainGoal
  let gNext ← g0.withContext do
    let lctx ← getLCtx
    let some dM := lctx.findFromUserName? mVarId.getId
      | throwError "unhide_bal_mem: unknown `{mVarId}`"
    let some dH := lctx.findFromUserName? hEqId.getId
      | throwError "unhide_bal_mem: unknown `{hEqId}`"
    let hTy := (← instantiateMVars dH.type).cleanupAnnotations
    unless hTy.isAppOfArity ``Eq 3 do throwError "unhide_bal_mem: expected Eq"
    let mOrig := hTy.getArg! 2
    let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do throwError "unhide_bal_mem: expected Reaches"
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let cExpr := P.getArg! 0
    let bExpr := P.getArg! 1
    let regsAtom := bExpr.getArg! 0
    let body := bExpr.getArg! 1
    let some (b', hPop) := findPopProp? dM.toExpr body
      | throwError "unhide_bal_mem: `{mVarId}` not found in body"
    let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) cExpr
      (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom
        (mkApp2 (mkConst ``AtomSep.sepConj) mOrig b'))
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit pc nextPre post) (← g0.getTag)
    g0.assign (mkAppN (mkConst ``reaches_unhide_pop)
      #[onExit, pc, cExpr, regsAtom, dM.toExpr, mOrig, body, b', post, hPop, dH.toExpr, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

private theorem reaches_pop_ctx_for_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C regsAtom ctx M R_all R_rest : SepProp} {post : BitVec 64 → SepProp}
    (hpop : PopProp ctx R_all R_rest)
    (h : Reaches onExit pc (C ∗ (regsAtom ∗ ((M ∗ R_rest) ∗ ctx))) post) :
    Reaches onExit pc (C ∗ (regsAtom ∗ (M ∗ R_all))) post := by
  have heq : (M ∗ R_all) = ((M ∗ R_rest) ∗ ctx) := by
    rw [hpop, AtomSep.sepConj_left_comm, AtomSep.sepConj_comm ctx]
  rw [heq]; exact h

open Lean Meta Elab Tactic in
local elab "pop_ctx_for_exit " ctxId:ident : tactic => do
  let g0 ← getMainGoal
  let gNext ← g0.withContext do
    let lctx ← getLCtx
    let some dCtx := lctx.findFromUserName? ctxId.getId
      | throwError "pop_ctx_for_exit: unknown `{ctxId}`"
    let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``Reaches 4 do throwError "pop_ctx_for_exit: expected Reaches"
    let onExit := goalTy.getArg! 0
    let pc := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let post := goalTy.getArg! 3
    let cExpr := P.getArg! 0
    let bExpr := P.getArg! 1
    let regsAtom := bExpr.getArg! 0
    let body := bExpr.getArg! 1
    let mExpr := body.getArg! 0
    let rAll := body.getArg! 1
    let some (rRest, hPop) := findPopProp? dCtx.toExpr rAll
      | throwError "pop_ctx_for_exit: `{ctxId}` not found in R_all"
    let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) cExpr
      (mkApp2 (mkConst ``AtomSep.sepConj) regsAtom
        (mkApp2 (mkConst ``AtomSep.sepConj)
          (mkApp2 (mkConst ``AtomSep.sepConj) mExpr rRest) dCtx.toExpr))
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp4 (mkConst ``Reaches) onExit pc nextPre post) (← g0.getTag)
    g0.assign (mkAppN (mkConst ``reaches_pop_ctx_for_exit)
      #[onExit, pc, cExpr, regsAtom, dCtx.toExpr, mExpr, rAll, rRest, post, hPop, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

private theorem reaches_hide_bal_mem {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C regsAtom M R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ M_var : SepProp, M_var = M → Reaches onExit pc (C ∗ (regsAtom ∗ (R ∗ M_var))) post) :
    Reaches onExit pc (C ∗ (regsAtom ∗ (M ∗ R))) post := by
  rw [AtomSep.sepConj_comm M R]
  exact h M rfl

private theorem enc_shift_repack_tree {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom P Q : SepProp} {post : BitVec 64 → SepProp}
    (heq : P = Q)
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ Q)) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ P)) post := by
  rw [heq]; exact h

private theorem reaches_bupd_in_R {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom M A B R : SepProp} {post : BitVec 64 → SepProp}
    (hupd : A ⊢ |==> B)
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (M ∗ (B ∗ R)))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (M ∗ (A ∗ R)))) post := by
  have h0 : (A ∗ R) ⊢ |==> (B ∗ R) :=
    AtomSep.Entails.trans (AtomSep.sepConj_mono hupd (AtomSep.bupd_intro R)) (AtomSep.bupd_sepConj _ _)
  have h1 : (M ∗ (A ∗ R)) ⊢ |==> (M ∗ (B ∗ R)) :=
    AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro M) h0) (AtomSep.bupd_sepConj _ _)
  have h2 : (regsAtom ∗ (M ∗ (A ∗ R))) ⊢ |==> (regsAtom ∗ (M ∗ (B ∗ R))) :=
    AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro regsAtom) h1) (AtomSep.bupd_sepConj _ _)
  have h3 : (ctx ∗ (regsAtom ∗ (M ∗ (A ∗ R)))) ⊢ |==> (ctx ∗ (regsAtom ∗ (M ∗ (B ∗ R)))) :=
    AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro ctx) h2) (AtomSep.bupd_sepConj _ _)
  exact AtomSep.Reaches.bupd_left h3 h

private theorem reaches_bupd_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom A B R : SepProp} {post : BitVec 64 → SepProp}
    (hupd : A ⊢ |==> B)
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (B ∗ R))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (A ∗ R))) post := by
  have h1 : (A ∗ R) ⊢ |==> (B ∗ R) :=
    AtomSep.Entails.trans (AtomSep.sepConj_mono hupd (AtomSep.bupd_intro R)) (AtomSep.bupd_sepConj _ _)
  have h2 : (regsAtom ∗ (A ∗ R)) ⊢ |==> (regsAtom ∗ (B ∗ R)) :=
    AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro regsAtom) h1) (AtomSep.bupd_sepConj _ _)
  have h3 : (ctx ∗ (regsAtom ∗ (A ∗ R))) ⊢ |==> (ctx ∗ (regsAtom ∗ (B ∗ R))) :=
    AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.bupd_intro ctx) h2) (AtomSep.bupd_sepConj _ _)
  exact AtomSep.Reaches.bupd_left h3 h

private theorem bupd_u128_in_R {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom M R : SepProp} {a : BitVec 64} {v : BitVec 128} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (M ∗ (ptsToUninit a 16 ∗ R)))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (M ∗ (ptsTo a .full (leBytes128 v) ∗ R)))) post :=
  reaches_bupd_in_R
    (AtomSep.spatial_ptsTo_bupd_uninit_0 (AtomSep.Entails.refl _) (AtomSep.length_leBytes128 v) rfl) h

private theorem bupd_6xu128_to_uninit96 (sp : BitVec 64) (v0 v1 v2 v3 v4 v5 : BitVec 128) :
    (AtomSep.ptsToU128 (sp + 0x1250#64) .full v0 ∗
     AtomSep.ptsToU128 (sp + 0x1260#64) .full v1 ∗
     AtomSep.ptsToU128 (sp + 0x1270#64) .full v2 ∗
     AtomSep.ptsToU128 (sp + 0x1280#64) .full v3 ∗
     AtomSep.ptsToU128 (sp + 0x1290#64) .full v4 ∗
     AtomSep.ptsToU128 (sp + 0x12a0#64) .full v5) ⊢
    |==> (ptsToUninit (sp + 0x1250#64) 16 ∗ ptsToUninit (sp + 0x1260#64) 16 ∗
          ptsToUninit (sp + 0x1270#64) 16 ∗ ptsToUninit (sp + 0x1280#64) 16 ∗
          ptsToUninit (sp + 0x1290#64) 16 ∗ ptsToUninit (sp + 0x12a0#64) 16) := by
  have h1 : ∀ a v, AtomSep.ptsToU128 a .full v ⊢ |==> ptsToUninit a 16 := fun a v =>
    AtomSep.spatial_ptsTo_bupd_uninit_0 (AtomSep.Entails.refl _) (AtomSep.length_leBytes128 v) rfl
  have step : ∀ {A B C : SepProp}, (B ⊢ |==> C) → (|==> A ∗ B) ⊢ |==> (A ∗ C) := fun h =>
    AtomSep.Entails.trans (AtomSep.sepConj_mono_right _ h) (AtomSep.bupd_sepConj _ _)
  refine AtomSep.Entails.trans (AtomSep.sepConj_mono (h1 _ v0) (AtomSep.sepConj_mono (h1 _ v1)
    (AtomSep.sepConj_mono (h1 _ v2) (AtomSep.sepConj_mono (h1 _ v3)
      (AtomSep.sepConj_mono (h1 _ v4) (h1 _ v5)))))) ?_
  exact step (step (step (step (AtomSep.bupd_sepConj _ _))))

local elab "flat_slice_atom_bytes% " srcStx:term:max ppSpace startStx:term:max ppSpace lenStx:term:max : term => do
  let startExpr ← Lean.Elab.Term.elabTerm startStx (some (Lean.mkConst ``Nat))
  let lenExpr ← Lean.Elab.Term.elabTerm lenStx (some (Lean.mkConst ``Nat))
  let srcExpr ← Lean.Elab.Term.elabTerm srcStx none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let start ← AtomSep.ObjLink.SliceAtomBytesImpl.evalGroundNat "startByte" (← Lean.instantiateMVars startExpr)
  let len ← AtomSep.ObjLink.SliceAtomBytesImpl.evalGroundNat "byteLen" (← Lean.instantiateMVars lenExpr)
  let bytesExpr ← AtomSep.ObjLink.SliceAtomBytesImpl.resolveSliceSourceBytes (← Lean.instantiateMVars srcExpr)
  let sliceBa ← AtomSep.ObjLink.SliceAtomBytesImpl.extractByteSlice bytesExpr start len
  let bv8 := Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkRawNatLit 8)
  let mut res := Lean.mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) bv8
  for i in [:sliceBa.size] do
    let b := sliceBa.get! (sliceBa.size - 1 - i)
    let bExpr := Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkRawNatLit 8) (Lean.mkRawNatLit b.toNat)
    res := Lean.mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) bv8 bExpr res
  return res

local macro "def_enc_sub" nm:ident id:num off:num len:num : command => do
  let lenNm := Lean.mkIdent (nm.getId.appendAfter "_len")
  let nrNm := Lean.mkIdent (nm.getId.appendAfter "_norel")
  let alNm := Lean.mkIdent (nm.getId.appendAfter "_align")
  let subNm := Lean.mkIdent (nm.getId.appendAfter "_sub")
  let relStx := Lean.Syntax.mkNumLit (toString (off.getNat - 0x3780))
  `(@[expose] def $nm : CodeAtom := subAtom $id (flat_slice_atom_bytes% kyberEncapsNeonAtom $off $len)
    set_option maxRecDepth 200000 in
    theorem $lenNm : ($nm).bytes.length = $len := encShiftCol_bytes_len $len
    theorem $nrNm : ($nm).relocs = [] := rfl
    theorem $alNm : Nat.max ($nm).align 4 % 4 = 0 := rfl
    set_option maxRecDepth 200000 in
    theorem $subNm (pl : LinkPlacement) :
        CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
          CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 $off)) := by
      rw [show $nm = subAtom $id ($nm).bytes from rfl]
      exact codeAtomLoaded_subslice_noRelocs (start := $off) (len := $len)
        kyberEncapsNeonAtom_bytes_len (encShiftCol_subBytes_eq $off $relStx $len)
        (by decide) (by decide) rfl (by decide) rfl)

def_enc_sub encShift1Atom 1140 0x3780 0x1ec
def_enc_sub encShift2Atom 1141 0x396c 0x228
def_enc_sub encShift3Atom 1155 0x3b94 0x08
def_enc_sub encCol0PreAtom 1142 0x3b9c 0x2c
def_enc_sub encCol0MidAtom 1143 0x3bcc 0x14
def_enc_sub encCol0FinAtom 1144 0x3be4 0x14
def_enc_sub encCol1BrAtom 1145 0x3bfc 0x28
def_enc_sub encCol1MidAtom 1146 0x3c28 0x14
def_enc_sub encCol1FinAtom 1147 0x3c40 0x14
def_enc_sub encCol2BrAtom 1148 0x3c58 0x30
def_enc_sub encCol2MidAtom 1149 0x3c8c 0x14
def_enc_sub encCol2FinAtom 1150 0x3ca4 0x14
def_enc_sub encCol3BrAtom 1151 0x3cbc 0x20
def_enc_sub encCol3MidAtom 1152 0x3ce0 0x14
def_enc_sub encCol3FinAtom 1153 0x3cf8 0x14
def_enc_sub encCol3JmpAtom 1154 0x3d10 0x08

private theorem kyberEncapsNeonAtom_align : Nat.max kyberEncapsNeonAtom.align 4 % 4 = 0 := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem enc_shift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x20 = BitVec.ofNat 64 i → rb'.x21 = pl.atomAddr keccakRcAtom.id →
      rb'.x24 = sp + 0x69c8#64 → rb'.x25 = 0#64 → rb'.x26 = sp + 0x60c0#64 →
      rb'.x27 = 544#64 → rb'.x28 = 4#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b9c#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           ptsTo (sp + 0x0a40#64) .full ((packHalfwordsLE h0).take 512) ∗
           ptsTo (sp + 0x0c40#64) .full ((packHalfwordsLE h1).take 512) ∗
           ptsTo (sp + 0x0e40#64) .full ((packHalfwordsLE h2).take 512) ∗
           ptsTo (sp + 0x1040#64) .full ((packHalfwordsLE h3).take 512) ∗
           ptsToUninit (sp + 0x0a30#64) 16 ∗ ptsToUninit (sp + 0x1240#64) 8 ∗
           ptsToUninit (sp + 0x1248#64) 104 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗ R))) post := by
  have hb0 : (packHalfwordsLE h0).length = 544 := by rw [packHalfwordsLE_length, hh0]
  have hb1 : (packHalfwordsLE h1).length = 544 := by rw [packHalfwordsLE_length, hh1]
  have hb2 : (packHalfwordsLE h2).length = 544 := by rw [packHalfwordsLE_length, hh2]
  have hb3 : (packHalfwordsLE h3).length = 544 := by rw [packHalfwordsLE_length, hh3]
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, _, _, hx24, _, hx26, hx27, hx29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx24 hx26 hx27 hx29; cases hsp.symm
  rw [slots4_0a30_eq sp h0 h1 h2 h3,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0a30) hb0,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0c50) hb1,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0e70) hb2,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x1090) hb3]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  unfold encRowConsts
  enc_bal_mem
  refine enter_seg_block_bal 0x3780 hctx.code (encShift1Atom_sub pl) ?_
  sym_inv_fast encShift1Atom encShift1Atom_len encShift1Atom_norel encShift1Atom_align hsp16 to 0x1ec
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  refine exit_seg_block_bal (ctx := ctx) 0x3780 0x1ec ?_
  rw [hrbS1]
  pop_u128_bal sp 0x0a30
  rw [split_hdr128_0_4_at sp 0x0a30 0x0a38]
  refine enter_seg_block_bal 0x396c hctx.code (encShift2Atom_sub pl) ?_
  sym_inv_fast encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x0c
  refine reaches_hide_bal_mem fun M_s2a hMs2a => ?_
  sym_sample_seg encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x10
  unhide_bal_mem M_s2a hMs2a; clear hMs2a M_s2a
  sym_inv_fast encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x18
  refine reaches_hide_bal_mem fun M_s2b hMs2b => ?_
  sym_sample_seg encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x1c
  unhide_bal_mem M_s2b hMs2b; clear hMs2b M_s2b
  sym_inv_fast encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x24
  refine reaches_hide_bal_mem fun M_s2c hMs2c => ?_
  sym_sample_seg encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x28
  unhide_bal_mem M_s2c hMs2c; clear hMs2c M_s2c
  sym_inv_fast encShift2Atom encShift2Atom_len encShift2Atom_norel encShift2Atom_align hsp16 to 0x228
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  pop_ctx_for_exit ctx
  refine exit_seg_block 0x396c 0x228 ?_
  pop_u128_bal sp 0x1240
  refine bupd_u128_in_R ?_
  rw [uninit_split2 sp 0x1240 0x1248 8 8 16]
  rw [hrbS2]
  refine enter_seg_block_bal 0x3b94 hctx.code (encShift3Atom_sub pl) ?_
  refine reaches_hide_bal_mem fun M_s3 hMs3 => ?_
  sym_sample_seg encShift3Atom encShift3Atom_len encShift3Atom_norel encShift3Atom_align hsp16 to 0x04
  sym_branch hbr
  unhide_bal_mem M_s3 hMs3; clear hMs3 M_s3
  refine bind_regs_code fun rb' hrb' => ?_
  pop_ctx_for_exit ctx
  refine exit_seg_block 0x3b94 0x08 ?_
  refine enc_shift_repack_tree
    (Q := (AtomSep.ptsToU128 (sp + 0x1250#64) .full (AsmCore.word128OfBytesLE (packHalfwordsLE h3) 448) ∗
           AtomSep.ptsToU128 (sp + 0x1260#64) .full (AsmCore.word128OfBytesLE (packHalfwordsLE h3) 464) ∗
           AtomSep.ptsToU128 (sp + 0x1270#64) .full (AsmCore.word128OfBytesLE (packHalfwordsLE h3) 480) ∗
           AtomSep.ptsToU128 (sp + 0x1280#64) .full (AsmCore.word128OfBytesLE (packHalfwordsLE h3) 496) ∗
           AtomSep.ptsToU128 (sp + 0x1290#64) .full (AsmCore.word128OfBytesLE (packHalfwordsLE h3) 512) ∗
           AtomSep.ptsToU128 (sp + 0x12a0#64) .full (AsmCore.word128OfBytesLE (packHalfwordsLE h3) 528)) ∗
          poly32WordsAt sp 0x0a40 (packHalfwordsLE h0) ∗
          poly32WordsAt sp 0x0c40 (packHalfwordsLE h1) ∗
          poly32WordsAt sp 0x0e40 (packHalfwordsLE h2) ∗
          poly32WordsAt sp 0x1040 (packHalfwordsLE h3) ∗
          ptsTo (sp + 0x0a30#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x0a38#64) .full (leBytes64 4#64) ∗
          ptsTo (sp + 0x1240#64) .full (leBytes64 0#64) ∗
          ptsToUninit (sp + 0x1248#64) 8 ∗
          encRowConsts sp dqE8 rho ∗ R)
    (by dsimp only [encRowConsts, poly32WordsAt, slotWordsFrom, AtomSep.ptsToU128, Nat.reduceAdd]; sep_perm) ?_
  refine reaches_bupd_head (bupd_6xu128_to_uninit96 sp _ _ _ _ _ _) ?_
  rw [fold_words32_to_take512 (by omega), fold_words32_to_take512 (by omega),
      fold_words32_to_take512 (by omega), fold_words32_to_take512 (by omega)]
  uninit_sp8 sp [0x0a30, 0x0a38, 0x1240]
  have h16 : (ptsToUninit (sp + 0x0a30#64) 8 ∗ ptsToUninit (sp + 0x0a38#64) 8) = ptsToUninit (sp + 0x0a30#64) 16 :=
    (uninit_split2 sp 0x0a30 0x0a38 8 8 16).symm
  have h104 := uninit_merge_104 sp 0x1248 0x1250 0x1260 0x1270 0x1280 0x1290 0x12a0
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx1) (by rw [hrb']; exact hx19)
      (by rw [hrb']; exact hx20) (by rw [hrb']; exact hx21) (by rw [hrb']; exact hx24)
      (by rw [hrb']) (by rw [hrb']; exact hx26) (by rw [hrb']; exact hx27)
      (by rw [hrb']) (by rw [hrb']; exact hx29))
  rw [← h16, ← h104]; sep_perm

/-! ## 3. Encaps `4 × 3` `memcpy` Column Dispatch (`+0x3b9c -> +0x07cc`) -/

@[expose] def EncColKeepRegs (pl : LinkPlacement) (sp fp rowPtr : BitVec 64) (i j : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = sp + 0x0a30#64 ∧ rb.x20 = rowPtr ∧
  rb.x21 = pl.atomAddr keccakRcAtom.id ∧ rb.x22 = BitVec.ofNat 64 (i + 1) ∧
  rb.x23 = BitVec.ofNat 64 j ∧ rb.x24 = sp + 0x69c8#64 ∧
  rb.x25 = 0#64 ∧ rb.x26 = sp + 0x60c0#64 ∧ rb.x27 = 544#64 ∧
  rb.x28 = 4#64 ∧ rb.x29 = fp

private theorem colKeep_of_cs {pl : LinkPlacement} {sp fp rowPtr : BitVec 64} {i j : Nat}
    {rb rb' : MachineRegs} (h : EncColKeepRegs pl sp fp rowPtr i j rb)
    (hcs : CalleeSavedPreserved rb rb') : EncColKeepRegs pl sp fp rowPtr i j rb' := by
  rcases h with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
    hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23,
    hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26,
    hcs.x27_eq.trans h27, hcs.x28_eq.trans h28, hcs.x29_eq.trans h29⟩

local macro "prove_mid5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb1 _ _ hk1 hc => by
    rcases hk1 with ⟨hs1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv1⟩; cases sv1; dsimp only at *; cases hs1.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb2 hrb2 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb2 (by rw [hrb2]; exact ⟨rfl, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; rfl))

local macro "prove_fin5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb3 _ _ hk3 hc => by
    rcases hk3 with ⟨hs3, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv3⟩; cases sv3; dsimp only at *; cases hs3.symm; cases h20.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb4 hrb4 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb4 (by rw [hrb4]; exact ⟨rfl, h19, rfl, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb4]; try (dsimp only; rw [BitVec.add_zero])) (by rw [hrb4]) (by rw [hrb4]; rfl))

local macro "step_enc_bounce" hpl:ident hctx:ident hsp16:ident hspBnd:ident hrowBnd:ident
    hhdr:ident hp:ident o1:num o2:num o3:num srcOff:num dstOff:num
    v1:term:max v2:term:max v3:term:max
    mOff:num mAtom:ident mLen:ident mNr:ident mAl:ident mSub:ident
    fOff:num fAtom:ident fLen:ident fNr:ident fAl:ident fSub:ident
    pl:ident hk0:ident hrb0:term:max hcont:term:max : term => do
  let r1 := Lean.Syntax.mkNumLit (toString (o1.getNat - 0x3780))
  let r2 := Lean.Syntax.mkNumLit (toString (o2.getNat - 0x3780))
  let r3 := Lean.Syntax.mkNumLit (toString (o3.getNat - 0x3780))
  `(step_col_bounce_gen $hsp16 $hspBnd $hrowBnd ($hctx).code ($hctx).memcpy ($hpl).sym_memcpy
      kyberEncapsNeonAtom_align 0x70e0 0x70e8 0x68c0 0x68c8 rfl rfl (by decide) (by decide)
      (fun _ h => h.1) (fun _ _ => colKeep_of_cs) $hhdr $hp $o1 $o2 $o3 $srcOff $dstOff
      (by decide) (by decide) $v1 (by decide +kernel) (encShiftCol_bl_word_ok $o1 $r1)
      $v2 (by decide +kernel) (encShiftCol_bl_word_ok $o2 $r2)
      $v3 (by decide +kernel) (encShiftCol_bl_word_ok $o3 $r3)
      (prove_mid5 $mOff $mAtom $mLen $mNr $mAl $mSub $pl $hctx $hsp16)
      (prove_fin5 $fOff $fAtom $fLen $fNr $fAl $fSub $pl $hctx $hsp16)
      $hk0 (by rw [$hrb0:term]) (by rw [$hrb0:term]) (by rw [$hrb0:term]; rfl) $hcont)

set_option maxHeartbeats 400000 in
private theorem enc_col0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} (hi : i < 4) (hrowPtr : rowPtr = sp + BitVec.ofNat 64 (0x3250 + 0x800 * i))
    {hdr8 p0 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp0 : p0.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 (i + 1))
    (hx19 : rb.x19 = sp + 0x0a30#64) (hx20 : rb.x20 = BitVec.ofNat 64 i)
    (hx21 : rb.x21 = pl.atomAddr keccakRcAtom.id) (hx24 : rb.x24 = sp + 0x69c8#64)
    (hx25 : rb.x25 = 0#64) (hx26 : rb.x26 = sp + 0x60c0#64)
    (hx27 : rb.x27 = 544#64) (hx28 : rb.x28 = 4#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 1 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bfc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0#64) .full p0 ∗ ptsTo (sp + 0x0a40#64) .full p0 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3b9c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x0a40#64) .full p0 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx24 hx25 hx26 hx27 hx28 hx29
  cases hsp.symm; subst hx1 hx19 hx20 hx25 hx28
  refine enter_seg_block 0x3b9c hctx.code (encCol0PreAtom_sub pl) ?_
  sym_sample_seg encCol0PreAtom encCol0PreAtom_len encCol0PreAtom_norel encCol0PreAtom_align hsp16 to 0x2c
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3b9c 0x2c
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 1 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, by dsimp only; rw [hrowPtr]; exact rowPtr_eq_at 0x3250 hi, hx21, rfl, rfl, hx24, rfl, hx26, hx27, rfl, hx29⟩
  exact step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp0 0x3bc8 0x3be0 0x3bf8 0x0a40 0
    hpl.ven_3bc8 hpl.ven_3be0 hpl.ven_3bf8
    0x3bcc encCol0MidAtom encCol0MidAtom_len encCol0MidAtom_norel encCol0MidAtom_align encCol0MidAtom_sub
    0x3be4 encCol0FinAtom encCol0FinAtom_len encCol0FinAtom_norel encCol0FinAtom_align encCol0FinAtom_sub
    pl hk0 hrb0 hcont

set_option maxHeartbeats 400000 in
private theorem enc_col1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p1 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp1 : p1.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 1 rb)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 2 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c58#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x200#64) .full p1 ∗ ptsTo (sp + 0x0c40#64) .full p1 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3bfc#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x0c40#64) .full p1 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x200#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3bfc hctx.code (encCol1BrAtom_sub pl) ?_
  sym_sample_seg encCol1BrAtom encCol1BrAtom_len encCol1BrAtom_norel encCol1BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol1BrAtom encCol1BrAtom_len encCol1BrAtom_norel encCol1BrAtom_align hsp16 to 0x28
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3bfc 0x28
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 2 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  exact step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp1 0x3c24 0x3c3c 0x3c54 0x0c40 0x200
    hpl.ven_3c24 hpl.ven_3c3c hpl.ven_3c54
    0x3c28 encCol1MidAtom encCol1MidAtom_len encCol1MidAtom_norel encCol1MidAtom_align encCol1MidAtom_sub
    0x3c40 encCol1FinAtom encCol1FinAtom_len encCol1FinAtom_norel encCol1FinAtom_align encCol1FinAtom_sub
    pl hk0 hrb0 hcont

set_option maxHeartbeats 400000 in
private theorem enc_col2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p2 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp2 : p2.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 2 rb)
    (hcont : ∀ rb' : MachineRegs, EncColKeepRegs pl sp fp rowPtr i 3 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cbc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x400#64) .full p2 ∗ ptsTo (sp + 0x0e40#64) .full p2 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ ptsToUninit (sp + 0x1240#64) 8 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3c58#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x1240#64) 8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
         ptsTo (sp + 0x0e40#64) .full p2 ∗ ptsTo (sp + 0x70e0#64) .full hdr8 ∗
         ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x400#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3c58 hctx.code (encCol2BrAtom_sub pl) ?_
  sym_sample_seg encCol2BrAtom encCol2BrAtom_len encCol2BrAtom_norel encCol2BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol2BrAtom encCol2BrAtom_len encCol2BrAtom_norel encCol2BrAtom_align hsp16 to 0x30
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3c58 0x30; flat_sp; uninit_sp8 sp [0x1240]
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  exact AtomSep.Reaches.mono_pre (by sep_perm)
    (step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp2 0x3c88 0x3ca0 0x3cb8 0x0e40 0x400
      hpl.ven_3c88 hpl.ven_3ca0 hpl.ven_3cb8
      0x3c8c encCol2MidAtom encCol2MidAtom_len encCol2MidAtom_norel encCol2MidAtom_align encCol2MidAtom_sub
      0x3ca4 encCol2FinAtom encCol2FinAtom_len encCol2FinAtom_norel encCol2FinAtom_align encCol2FinAtom_sub
      pl hk0 hrb0 hcont)

set_option maxHeartbeats 400000 in
private theorem enc_col3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p3 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp3 : p3.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : EncColKeepRegs pl sp fp rowPtr i 3 rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x600#64) .full p3 ∗ ptsTo (sp + 0x1040#64) .full p3 ∗
           ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x70e8#64) 512 ∗
           ptsToUninit (sp + 0x68c0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3cbc#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x70e8#64) 512 ∗ ptsTo (sp + 0x1040#64) .full p3 ∗
         ptsTo (sp + 0x70e0#64) .full hdr8 ∗ ptsToUninit (sp + 0x68c0#64) 520 ∗
         ptsTo (rowPtr + 0x600#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h20.symm; subst h19 h22 h23 h25 h28
  refine enter_seg_block 0x3cbc hctx.code (encCol3BrAtom_sub pl) ?_
  sym_sample_seg encCol3BrAtom encCol3BrAtom_len encCol3BrAtom_norel encCol3BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg encCol3BrAtom encCol3BrAtom_len encCol3BrAtom_norel encCol3BrAtom_align hsp16 to 0x20
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x3cbc 0x20
  have hk0 : EncColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, rfl, h21, rfl, rfl, h24, rfl, h26, h27, rfl, h29⟩
  refine step_enc_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp3 0x3cdc 0x3cf4 0x3d0c 0x1040 0x600
    hpl.ven_3cdc hpl.ven_3cf4 hpl.ven_3d0c
    0x3ce0 encCol3MidAtom encCol3MidAtom_len encCol3MidAtom_norel encCol3MidAtom_align encCol3MidAtom_sub
    0x3cf8 encCol3FinAtom encCol3FinAtom_len encCol3FinAtom_norel encCol3FinAtom_align encCol3FinAtom_sub
    pl hk0 hrb0 (fun rb5 hk5 => ?_)
  rcases hk5 with ⟨hs5, h19_5, _, h21_5, h22_5, _, h24_5, _, h26_5, h27_5, _, h29_5⟩
  rcases rb5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv5⟩; cases sv5; dsimp only at *; cases hs5.symm; subst h22_5
  refine enter_seg_block 0x3d10 hctx.code (encCol3JmpAtom_sub pl) ?_
  sym_sample_seg encCol3JmpAtom encCol3JmpAtom_len encCol3JmpAtom_norel encCol3JmpAtom_align hsp16 to 0x04
  sym_step
  refine bind_regs_code fun rbJ hrbJ => ?_
  exit_seg_back 0x3d10 0x3544
  exact hcont rbJ (by rw [hrbJ]) (by rw [hrbJ]) (by rw [hrbJ]; exact h19_5)
    (by rw [hrbJ]; exact h21_5) (by rw [hrbJ]; exact h24_5) (by rw [hrbJ]; exact h26_5)
    (by rw [hrbJ]; exact h27_5) (by rw [hrbJ]; exact h29_5)

/-! ## 4. Full Per-Row Shift + Copy + Scratch-Restore Stepper (`+0x3780 -> +0x07cc`) -/

set_option maxHeartbeats 400000 in
theorem enc_row_copy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleEncapsPlacement pl) (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {i extra : Nat} (hi : i < 4) {h0 h1 h2 h3 : List (BitVec 16)}
    (hinv : RowClampedInv rho i extra 256 256 256 256 h0 h1 h2 h3)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = sp + 0x0a30#64 →
      rb'.x21 = pl.atomAddr keccakRcAtom.id → rb'.x24 = sp + 0x69c8#64 →
      rb'.x26 = sp + 0x60c0#64 → rb'.x27 = 544#64 → rb'.x29 = fp →
      EncSamplePolyOk rho i 0 p0 → EncSamplePolyOk rho i 1 p1 →
      EncSamplePolyOk rho i 2 p2 → EncSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x07cc#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowConsts sp dqE8 rho ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full p0 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full p1 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full p2 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full p3 ∗
           ptsToUninit (sp + 0x60c0#64) 32 ∗ ptsToUninit (sp + 0x0a30#64) 2176 ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
      (ctx ∗ (regsOwn rb ∗
        (encRowConsts sp dqE8 rho ∗ cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
         slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x68c0#64) 672 ∗
         ptsToUninit (sp + 0x70e0#64) 2016 ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3450 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3650 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3850 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  have hok0 := sampleMatrixPoly_of_clamped256 hrho hi (j := 0) (by decide) hinv.1
  have hok1 := sampleMatrixPoly_of_clamped256 hrho hi (j := 1) (by decide) hinv.2.1
  have hok2 := sampleMatrixPoly_of_clamped256 hrho hi (j := 2) (by decide) hinv.2.2.1
  have hok3 := sampleMatrixPoly_of_clamped256 hrho hi (j := 3) (by decide) hinv.2.2.2
  rw [← AtomSep.sepConj_assoc (cnts4 (sp + 0x60c0#64) 256 256 256 256) (slots4 (sp + 0x0a30#64) h0 h1 h2 h3),
      AtomSep.sepConj_comm (cnts4 (sp + 0x60c0#64) 256 256 256 256) (slots4 (sp + 0x0a30#64) h0 h1 h2 h3),
      AtomSep.sepConj_assoc]
  refine enc_shift_ok hctx hsp16 hinv.1.1.1 hinv.2.1.1.1 hinv.2.2.1.1.1 hinv.2.2.2.1.1 hps
    fun rbS hspS hx1S hx19S hx20S hx21S hx24S hx25S hx26S hx27S hx28S hx29S => ?_
  rw [cnts4_60c0_eq sp 256 256 256 256]; flat_sp
  uninit_sp8 sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]
  pull_sp_group sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]; rw [uninit_merge_4x8 sp 0x60c0 0x60c8 0x60d0 0x60d8]
  let rowPtr := sp + BitVec.ofNat 64 (0x3250 + 0x800 * i)
  have hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64 := by
    dsimp only [rowPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hr0 : sp + BitVec.ofNat 64 (0x3250 + 0x800 * i) = rowPtr + 0#64 := (BitVec.add_zero _).symm
  have hr1 : sp + BitVec.ofNat 64 (0x3450 + 0x800 * i) = rowPtr + 0x200#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr2 : sp + BitVec.ofNat 64 (0x3650 + 0x800 * i) = rowPtr + 0x400#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr3 : sp + BitVec.ofNat 64 (0x3850 + 0x800 * i) = rowPtr + 0x600#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have h68c0 := uninit_split2 sp 0x68c0 0x6ac8 520 152 672
  have h70e0 := (uninit_merge_2016 sp 0x70e0 0x70e8 0x72e8).symm
  rw [hr0, hr1, hr2, hr3, h68c0, h70e0]; flat_sp; pull_sp sp [0x70e0]
  refine reaches_materialize_uninit fun hdr8 hhdr8 => ?_
  pull_sp rowPtr [0]; pull_sp sp [0x70e8, 0x0a40, 0x70e0, 0x68c0]
  refine enc_col0_ok hpl hctx hsp16 hspBnd hrowBnd hi rfl hhdr8 hok0.1
    hspS hx1S hx19S hx20S hx21S hx24S hx25S hx26S hx27S hx28S hx29S fun rbC0 hkC0 => ?_
  pull_sp rowPtr [0x200]; pull_sp sp [0x70e8, 0x0c40, 0x70e0, 0x68c0]
  refine enc_col1_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok1.1 hkC0 fun rbC1 hkC1 => ?_
  pull_sp rowPtr [0x400]; pull_sp sp [0x1240, 0x70e8, 0x0e40, 0x70e0, 0x68c0]
  refine enc_col2_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok2.1 hkC1 fun rbC2 hkC2 => ?_
  pull_sp rowPtr [0x600]; pull_sp sp [0x70e8, 0x1040, 0x70e0, 0x68c0]
  refine enc_col3_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok3.1 hkC2
    fun rbOut hspOut hx1Out hx19Out hx21Out hx24Out hx26Out hx27Out hx29Out => ?_
  flat_sp
  pull_sp sp [0x0a40]; refine bupd_uninit_at_tail hok0.1 rfl ?_
  pull_sp sp [0x0c40]; refine bupd_uninit_at_tail hok1.1 rfl ?_
  pull_sp sp [0x0e40]; refine bupd_uninit_at_tail hok2.1 rfl ?_
  pull_sp sp [0x1040]; refine bupd_uninit_at_tail hok3.1 rfl ?_
  pull_sp sp [0x70e0]; refine bupd_uninit_at_tail hhdr8 rfl ?_
  pull_sp_group sp [0x0a30, 0x0a40, 0x0c40, 0x0e40, 0x1040, 0x1240, 0x1248]
  rw [uninit_merge_2176 sp 0x0a30 0x0a40 0x0c40 0x0e40 0x1040 0x1240 0x1248]
  pull_sp_group sp [0x68c0, 0x6ac8]; rw [← h68c0]
  pull_sp_group sp [0x70e0, 0x70e8, 0x72e8]; rw [← h70e0]
  rw [← hr0, ← hr1, ← hr2, ← hr3]
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rbOut _ _ _ _ hspOut hx1Out hx19Out hx21Out hx24Out hx26Out hx27Out hx29Out
      hok0 hok1 hok2 hok3)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa
