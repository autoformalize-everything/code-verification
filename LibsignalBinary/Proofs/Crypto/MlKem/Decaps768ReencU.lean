/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUDot
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# FO Re-encryption `u'` Block `[0x9a8c .. 0xb814]` (`Decaps768ReencU`)

Proves `step_reencU` (`+0x9a8c -> +0xb814` on `decapsulateNeonAtom`), computing
`ct1' = compressAndEncode 10 u0 ++ compressAndEncode 10 u1 ++ compressAndEncode 10 u2`
(`960` B at `sp + 0x46f0`) where `u_i = InvNTT(A_hat^T[i] · r_hat) + e1[i]`, and copying
`r_hat[0..2]` (`1536` B) to `sp + 0x2ed0 .. 0x34d0` for `ReencV` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencU

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs Reaches StackBelow
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom RelocSite LinkPlacement CodeAtomLoaded relocSiteAt)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyAdd polyInvNtt vecDotNtt compressAndEncode
  neonPolyNttMul16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents polyAdd16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase (add_off_bv64)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom
  Decaps768Placement Decaps768LoadedCtx
  poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (
  subRelId subAtomRel shiftPlSub shiftPlSub_resolve_atom codeAtomLoaded_subslice
  with_decaps_subAtom with_decaps_subAtomRel
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (stage1Mask16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure (
  zeroPoly16 polyVec128_zeroPoly16 vecDot3_polyAdd16_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (
  step_decaps_memset_uninit step_decaps_memcpy_uninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUDot (step_reencU_dot_row)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37 (invNttNormOut16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt (step_reencU_invntt_row)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase (
  ser10PolyLocal ser10PolyLocal_length ser10PolyLocal_eq_compressAndEncode
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer (
  decaps_sp_off_bnd decapsUninitSizes decaps_uninit_eq_sizes compCstSlots reaches_frame bind_regs_any
  three_poly_split forget_ptsTo_len step_ser10_outer_iter
)

/-! ## 1. Hoisted Call Relocations, Instruction Words, & Sub-Atom Slices -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def winA : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9a8c 0x006c

private theorem winA_eq : winA = (decapsulateNeonAtom.bytes.drop 0x9a8c).take 0x006c :=
  fast_slice_eq rfl rfl

private theorem winA_len : winA.length = 0x006c := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private def winB : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb584 0x0290

private theorem winB_eq : winB = (decapsulateNeonAtom.bytes.drop 0xb584).take 0x0290 :=
  fast_slice_eq rfl rfl

private theorem winB_len : winB.length = 0x0290 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem win_slice_eq {win sub : List (BitVec 8)} {base wlen start len : Nat}
    (hwin : win = (decapsulateNeonAtom.bytes.drop base).take wlen)
    (hge : base ≤ start := by decide)
    (hbnd : start - base + len ≤ wlen := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - base) win)).isSome = true := by rfl) :
    sub = (decapsulateNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := win) (start := start - base) (len := len) hlen hm
  rw [hwin, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show base + (start - base) = start by omega] at hsub
  exact hsub

private theorem win_call26_word {win : List (BitVec 8)} {base wlen off : Nat}
    (hwin : win = (decapsulateNeonAtom.bytes.drop base).take wlen)
    (hwlen : win.length = wlen)
    (hge : base ≤ off := by decide)
    (hbnd : off - base + 4 ≤ wlen := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - base) win) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := win_slice_eq hwin (sub := (win.drop (off - base)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, hwlen]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((win.drop (off - base)).take 4) ((win.drop (off - base)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw decapsulateNeonAtom.bytes off, ← htake, ← hw win (off - base),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem hrel_9a8c : relocSiteAt decapsulateNeonAtom.relocs 0x9a8c =
    some { offset := 0x9a8c, kind := .call26, target := .sym "memset" false, addend := 0 } := by decide
private theorem hw_9a8c : word32OfBytesLE decapsulateNeonAtom.bytes 0x9a8c &&& 0xfc000000#32 = 0x94000000#32 :=
  win_call26_word winA_eq winA_len

private theorem hrel_b5a8 : relocSiteAt decapsulateNeonAtom.relocs 0xb5a8 =
    some { offset := 0xb5a8, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide
private theorem hw_b5a8 : word32OfBytesLE decapsulateNeonAtom.bytes 0xb5a8 &&& 0xfc000000#32 = 0x94000000#32 :=
  win_call26_word winB_eq winB_len

private theorem hrel_b810 : relocSiteAt decapsulateNeonAtom.relocs 0xb810 =
    some { offset := 0xb810, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide
private theorem hw_b810 : word32OfBytesLE decapsulateNeonAtom.bytes 0xb810 &&& 0xfc000000#32 = 0x94000000#32 :=
  win_call26_word winB_eq winB_len

private def seg9a90Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9a90 0x0068
private def seg9a90Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9a90 0x0068
private def seg9a90Atom : CodeAtom := subAtomRel 651 seg9a90Bytes seg9a90Relocs
private theorem seg9a90_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded seg9a90Atom (shiftPlSub pl (subRelId 651) decapsulateNeonAtom.id 0x9a90) :=
  codeAtomLoaded_subslice (idx := 651) (start := 0x9a90) (len := 0x0068)
    (win_slice_eq winA_eq) rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega)
    (by decide) (by decide) (by decide) (by decide)

private def segB584Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb584 0x0024
private theorem segB584_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 652 segB584Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb584)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0024) (win_slice_eq winB_eq) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB5acBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb5ac 0x0058
private theorem segB5ac_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 653 segB5acBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb5ac)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0058) (win_slice_eq winB_eq) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB7f4Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb7f4 0x001c
private theorem segB7f4_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 661 segB7f4Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7f4)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x001c) (win_slice_eq winB_eq) (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private theorem cst3f0_eq : libcrux_ml_kem_cst16_off3f0Atom.bytes = leBytes128 stage1Mask16 := by decide
private theorem poly16ToBytes_zeroPoly16 : poly16ToBytes zeroPoly16 = List.replicate 512 0#8 := by
  have h16 : leBytes128 0#128 = List.replicate 16 0#8 := rfl
  simp only [poly16ToBytes, Decaps768Defs.vec32ToBytes, polyVec128_zeroPoly16, h16,
    List.map_const', List.length_finRange, List.flatten_replicate_replicate]

private theorem replicate_1536_zero_eq_three_zero (sp : BitVec 64) :
    ptsTo (sp + 0x5800#64) .full (List.replicate 0x600 0#8) =
      (ptsTo (sp + 0x5800#64) .full (poly16ToBytes zeroPoly16) ∗
       ptsTo (sp + 0x5a00#64) .full (poly16ToBytes zeroPoly16) ∗
       ptsTo (sp + 0x5c00#64) .full (poly16ToBytes zeroPoly16)) := by
  have hrep : List.replicate 0x600 (0#8 : BitVec 8) =
      poly16ToBytes zeroPoly16 ++ poly16ToBytes zeroPoly16 ++ poly16ToBytes zeroPoly16 := by
    rw [poly16ToBytes_zeroPoly16, ← List.replicate_add, ← List.replicate_add]
  rw [hrep, three_poly_split]
  simp only [BitVec.add_assoc]; rfl

/-! ## 2. Full FO Re-encryption `u'` Contract (`+0x9a8c -> +0xb814`) -/

section TopIrred
attribute [local irreducible] Decaps768LoadedCtx leBytes128 poly16ToBytes zeroPoly16
  neonPolyNttMul16 polyAdd16 invNttNormOut16 compressAndEncode compCstSlots

set_option maxHeartbeats 1200000 in
/-- Full FO re-encryption `u'` subsystem contract (`+0x9a8c -> +0xb814` on `decapsulateNeonAtom`). -/
theorem step_reencU {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64} {cap : Nat}
    {dq90 dqA0 dqMat : Dfrac}
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 r0 r1 r2 e1_0 e1_1 e1_2 : Poly16)
    (fa00 fa01 fa02 fa10 fa11 fa12 fa20 fa21 fa22 fr0 fr1 fr2 fe1_0 fe1_1 fe1_2 : Poly)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hrsp : rb0.sp = sp) (hx0 : rb0.x0 = sp + 0x5800#64) (hx1 : rb0.x1 = 0#64) (hx2 : rb0.x2 = 0x600#64)
    (hx19 : rb0.x19 = 0x600#64) (hx20 : rb0.x20 = sp + 0x5800#64) (hx22 : rb0.x22 = pl.atomAddr zetasAtom.id)
    (ha00 : PolyBounded16 4095 a00) (ha01 : PolyBounded16 4095 a01) (ha02 : PolyBounded16 4095 a02)
    (ha10 : PolyBounded16 4095 a10) (ha11 : PolyBounded16 4095 a11) (ha12 : PolyBounded16 4095 a12)
    (ha20 : PolyBounded16 4095 a20) (ha21 : PolyBounded16 4095 a21) (ha22 : PolyBounded16 4095 a22)
    (hr0 : PolyBounded16 4095 r0) (hr1 : PolyBounded16 4095 r1) (hr2 : PolyBounded16 4095 r2)
    (hra00 : PolyRepresents a00 fa00) (hra01 : PolyRepresents a01 fa01) (hra02 : PolyRepresents a02 fa02)
    (hra10 : PolyRepresents a10 fa10) (hra11 : PolyRepresents a11 fa11) (hra12 : PolyRepresents a12 fa12)
    (hra20 : PolyRepresents a20 fa20) (hra21 : PolyRepresents a21 fa21) (hra22 : PolyRepresents a22 fa22)
    (hrr0 : PolyRepresents r0 fr0) (hrr1 : PolyRepresents r1 fr1) (hrr2 : PolyRepresents r2 fr2)
    (he0_b : PolyBounded16 2 e1_0) (he0_r : PolyRepresents e1_0 fe1_0)
    (he1_b : PolyBounded16 2 e1_1) (he1_r : PolyRepresents e1_1 fe1_1)
    (he2_b : PolyBounded16 2 e1_2) (he2_r : PolyRepresents e1_2 fe1_2)
    (hNext : ∀ rbOut : MachineRegs,
      let fu0 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa00, fa01, fa02] #[fr0, fr1, fr2])) fe1_0
      let fu1 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa10, fa11, fa12] #[fr0, fr1, fr2])) fe1_1
      let fu2 := polyAdd (polyInvNtt (vecDotNtt 3 #[fa20, fa21, fa22] #[fr0, fr1, fr2])) fe1_2
      let ct1' := compressAndEncode 10 fu0 ++ compressAndEncode 10 fu1 ++ compressAndEncode 10 fu2
      ct1'.length = 960 →
      rbOut.sp = sp → rbOut.x19 = sp + 0x2ed0#64 → rbOut.x29 = rb0.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb814#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp cap ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsToUninit (sp + 0x7c0#64) 0x190 ∗
          ptsTo (sp + 0x1cb0#64) dqMat
            (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
             poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
             poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22) ∗
          ptsTo (sp + 0x2ed0#64) .full (poly16ToBytes r0) ∗
          ptsTo (sp + 0x30d0#64) .full (poly16ToBytes r1) ∗
          ptsTo (sp + 0x32d0#64) .full (poly16ToBytes r2) ∗
          ptsToUninit (sp + 0x34d0#64) 0x18 ∗
          ptsTo (sp + 0x46f0#64) .full ct1' ∗
          ptsToUninit (sp + 0x4b60#64) 0x600 ∗
          ptsToUninit (sp + 0x5160#64) 0x600 ∗
          ptsToUninit (sp + 0x5800#64) 0x600 ∗
          ptsToUninit (sp + 0x6000#64) 0x490 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9a8c#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow sp cap ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
        ptsToUninit (sp + 0x7c0#64) 0x190 ∗
        ptsTo (sp + 0x1cb0#64) dqMat
          (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
           poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
           poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22) ∗
        ptsToUninit (sp + 0x2ed0#64) 0x618 ∗
        ptsToUninit (sp + 0x46f0#64) 0x3c0 ∗
        ptsTo (sp + 0x4b60#64) .full (poly16ToBytes r0) ∗
        ptsTo (sp + 0x4d60#64) .full (poly16ToBytes r1) ∗
        ptsTo (sp + 0x4f60#64) .full (poly16ToBytes r2) ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes e1_0) ∗
        ptsTo (sp + 0x5360#64) .full (poly16ToBytes e1_1) ∗
        ptsTo (sp + 0x5560#64) .full (poly16ToBytes e1_2) ∗
        ptsToUninit (sp + 0x5800#64) 0x600 ∗
        ptsToUninit (sp + 0x6000#64) 0x490 ∗ R) post := by
  obtain ⟨hd0_b, hd0_r⟩ := vecDot3_polyAdd16_spec ha00 ha01 ha02 hr0 hr1 hr2 hra00 hra01 hra02 hrr0 hrr1 hrr2
  obtain ⟨hd1_b, hd1_r⟩ := vecDot3_polyAdd16_spec ha10 ha11 ha12 hr0 hr1 hr2 hra10 hra11 hra12 hrr0 hrr1 hrr2
  obtain ⟨hd2_b, hd2_r⟩ := vecDot3_polyAdd16_spec ha20 ha21 ha22 hr0 hr1 hr2 hra20 hra21 hra22 hrr0 hrr1 hrr2
  -- Split `a00..a22` (`9 × 512` B at `sp + 0x1cb0`):
  have haMat_split :
      ptsTo (sp + 0x1cb0#64) dqMat
        (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
         poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
         poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22) =
      (ptsTo (sp + 0x1cb0#64) dqMat (poly16ToBytes a00) ∗ ptsTo (sp + 0x1eb0#64) dqMat (poly16ToBytes a01) ∗
       ptsTo (sp + 0x20b0#64) dqMat (poly16ToBytes a02) ∗ ptsTo (sp + 0x22b0#64) dqMat (poly16ToBytes a10) ∗
       ptsTo (sp + 0x24b0#64) dqMat (poly16ToBytes a11) ∗ ptsTo (sp + 0x26b0#64) dqMat (poly16ToBytes a12) ∗
       ptsTo (sp + 0x28b0#64) dqMat (poly16ToBytes a20) ∗ ptsTo (sp + 0x2ab0#64) dqMat (poly16ToBytes a21) ∗
       ptsTo (sp + 0x2cb0#64) dqMat (poly16ToBytes a22)) := by
    have hassoc :
        poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
        poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
        poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22 =
        (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02) ++
        ((poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12) ++
         (poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22)) := by simp only [List.append_assoc]
    have hr0_len : (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02).length = 1536 := by simp [poly16ToBytes_length]
    have hr1_len : (poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12).length = 1536 := by simp [poly16ToBytes_length]
    have hr2_len : (poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22).length = 1536 := by simp [poly16ToBytes_length]
    rw [hassoc,
        AtomSep.ptsTo_append (by rw [hr0_len, List.length_append, hr1_len, hr2_len]; decide),
        hr0_len,
        AtomSep.ptsTo_append (addr := sp + 0x1cb0#64 + BitVec.ofNat 64 1536) (by rw [hr1_len, hr2_len]; decide),
        hr1_len,
        three_poly_split, three_poly_split, three_poly_split]
    simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl
  -- 1. `+0x9a8c`: `memset(sp + 0x5800, 0, 0x600)`:
  refine reaches_frame
    (step_decaps_memset_uninit hpl (off := 0x9a8c) (nextOff := 0x9a90) (rb := rb0) (cap := cap)
      (by decide) hrel_9a8c rfl rfl rfl hw_9a8c rfl
      (by rw [hrsp]; exact hsp) (by rw [hx0, hx2]; exact decaps_sp_off_bnd hsp_hi)
      fun rb1 hcs1 _ => ?_)
    (by rw [hrsp, hx0, hx2]; sep_cancel; exact Entails.rfl)
  rw [hrsp, hx0, hx1, hx2]
  have hrep0 : List.replicate (0x600#64 : BitVec 64).toNat ((0#64 : BitVec 64).truncate 8) = List.replicate 0x600 0#8 := rfl
  rw [hrep0, replicate_1536_zero_eq_three_zero sp, haMat_split,
      decaps_uninit_eq_sizes sp 0x2ed0 0x618 [512, 1048] rfl]
  dsimp only [decapsUninitSizes, Nat.reduceAdd]
  -- 2. `+0x9a90 .. +0x9af8`: Setup registers & load `stage1Mask16` (`q22`):
  rw [cst3f0_eq]
  refine with_decaps_subAtomRel (idx := 651) (start := 0x9a90) (len := 0x0068) (endOff := 0x9af8)
    seg9a90_sub (subCtx := Decaps768LoadedCtx pl) Entails.rfl rfl fun exitSetup => ?_
  have hsp1 : rb1.sp = sp := hcs1.sp_eq.trans hrsp
  have hx19_1 : rb1.x19 = 0x600#64 := hcs1.x19_eq.trans hx19
  have hx20_1 : rb1.x20 = sp + 0x5800#64 := hcs1.x20_eq.trans hx20
  have hx22_1 : rb1.x22 = pl.atomAddr zetasAtom.id := hcs1.x22_eq.trans hx22
  have hx29_1 : rb1.x29 = rb0.x29 := hcs1.x29_eq
  cases rb1; dsimp only at hsp1 hx19_1 hx20_1 hx22_1 hx29_1
  have hsp1' := hsp1.symm; subst hsp1' hx19_1 hx20_1 hx22_1
  decaps_fast_steps to 0x0068
  refine exitSetup _ _ (by sep_cancel; exact Entails.rfl) ?_
  rw [← cst3f0_eq]
  refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rb2 hrb2 => ?_
  -- 3. Row `i = 0` (`step_reencU_dot_row` + `step_reencU_invntt_row`):
  have hx1_2 : rb2.x1 = pl.atomAddr zetasAtom.id + 134#64 := by
    subst hrb2
    exact shiftPlSub_resolve_atom pl (subRelId 651) decapsulateNeonAtom.id zetasAtom.id 0x9a90 134 (by decide)
  have hx8_2 : rb2.x8 = sp + 0x5810#64 := by
    subst hrb2; simp +zetaDelta only [show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl, BitVec.add_assoc]; rfl
  have hx10_2 : rb2.x10 = sp + 0x5170#64 := by
    subst hrb2; change (((sp + 0x5000#64) + 352#64) + 16#64) = _; simp only [BitVec.add_assoc]; rfl
  have hx14_2 : rb2.x14 = sp + 0x4b60#64 := by
    subst hrb2; change ((sp + 0x4000#64) + 2912#64) = _; rw [BitVec.add_assoc]; rfl
  have hx17_2 : rb2.x17 = sp + 0x2ed0#64 := by
    subst hrb2; change ((sp + 0x2000#64) + 3792#64) = _; rw [BitVec.add_assoc]; rfl
  have hx28_2 : rb2.x28 = sp + 0x1cb0#64 := by
    subst hrb2; change (((sp + 0x1000#64) + 1712#64) + 1536#64) = _; simp only [BitVec.add_assoc]; rfl
  refine reaches_frame
    (step_reencU_dot_row rb2 (sp := sp) (uAddr := sp + 0x5800#64) (aRowAddr := sp + 0x1cb0#64) (i := 0)
      (dqA0 := dqMat) (dqA1 := dqMat) (dqA2 := dqMat) (dqR0 := .full) (dqR1 := .full) (dqR2 := .full)
      a00 a01 a02 r0 r1 r2 (by decide) (by subst hrb2; rfl) hsp (by simp) hx1_2 (by subst hrb2; rfl)
      hx14_2 (by subst hrb2; rfl) (by subst hrb2; rfl) hx17_2 (by subst hrb2; rfl) hx28_2 (by subst hrb2; rfl)
      fun rbD0 d0_sp d0_1 d0_8 d0_10 d0_11 d0_12 d0_14 d0_15 d0_16 d0_17 d0_18 d0_19 d0_20 d0_21 d0_22 d0_23 d0_24 d0_25 d0_26 d0_28 d0_29 d0_v0 d0_v11 d0_v16 d0_v18 d0_v22 d0_v23 => ?_)
    (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl)
  refine reaches_frame
    (step_reencU_invntt_row (i := 0) (uAddr := sp + 0x5800#64) (eAddr := sp + 0x5160#64) (aRowAddr := sp + 0x1cb0#64)
      (dq90 := dq90) (dqA0 := dqA0) (dqE := .full) (rb := rbD0) (aRow := #[fa00, fa01, fa02]) (rHat := #[fr0, fr1, fr2])
      (by decide) d0_sp hsp (by simp) (by simp)
      (d0_8.trans hx8_2) (d0_10.trans hx10_2) (d0_12.trans (by subst hrb2; rfl))
      (d0_18.trans (by subst hrb2; rfl)) (d0_19.trans (by subst hrb2; rfl))
      d0_20 (d0_21.trans (by subst hrb2; rfl)) (d0_22.trans (by subst hrb2; rfl))
      (d0_23.trans (by subst hrb2; rfl)) (d0_24.trans (by subst hrb2; rfl)) (d0_25.trans (by subst hrb2; rfl))
      d0_26 d0_28 (d0_v11.trans (by subst hrb2; rfl)) d0_v16 d0_v18 (d0_v22.trans (by subst hrb2; rfl)) (d0_v23.trans (by subst hrb2; rfl))
      hd0_b hd0_r he0_b he0_r
      fun rbI0 hu0_b hu0_r i0_sp i0_1 i0_8 i0_10 i0_11 i0_12 i0_14 i0_15 i0_16 i0_17 i0_18 i0_19 i0_20 i0_21 i0_22 i0_23 i0_24 i0_25 i0_28 i0_29 i0_v0 i0_v11 i0_v22 i0_v23 => ?_)
    (by sep_cancel; exact Entails.rfl)
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  -- 4. Row `i = 1` (`step_reencU_dot_row` + `step_reencU_invntt_row`):
  have hx28_I0 : rbI0.x28 = sp + 0x22b0#64 := by rw [i0_28, BitVec.add_assoc]; rfl
  refine reaches_frame
    (step_reencU_dot_row rbI0 (sp := sp) (uAddr := sp + 0x5a00#64) (aRowAddr := sp + 0x22b0#64) (i := 1)
      (dqA0 := dqMat) (dqA1 := dqMat) (dqA2 := dqMat) (dqR0 := .full) (dqR1 := .full) (dqR2 := .full)
      a10 a11 a12 r0 r1 r2 (by decide) i0_sp hsp rfl (i0_1.trans d0_1) (i0_11.trans d0_11)
      (i0_14.trans d0_14) (i0_15.trans d0_15) (i0_16.trans d0_16) (i0_17.trans d0_17) i0_20 hx28_I0 (i0_v0.trans d0_v0)
      fun rbD1 d1_sp d1_1 d1_8 d1_10 d1_11 d1_12 d1_14 d1_15 d1_16 d1_17 d1_18 d1_19 d1_20 d1_21 d1_22 d1_23 d1_24 d1_25 d1_26 d1_28 d1_29 d1_v0 d1_v11 d1_v16 d1_v18 d1_v22 d1_v23 => ?_)
    (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl)
  refine reaches_frame
    (step_reencU_invntt_row (i := 1) (uAddr := sp + 0x5a00#64) (eAddr := sp + 0x5360#64) (aRowAddr := sp + 0x22b0#64)
      (dq90 := dq90) (dqA0 := dqA0) (dqE := .full) (rb := rbD1) (aRow := #[fa10, fa11, fa12]) (rHat := #[fr0, fr1, fr2])
      (by decide) d1_sp hsp rfl rfl (d1_8.trans i0_8) (d1_10.trans i0_10) (d1_12.trans i0_12)
      (d1_18.trans i0_18) (d1_19.trans i0_19) d1_20 (d1_21.trans i0_21) (d1_22.trans i0_22)
      (d1_23.trans i0_23) (d1_24.trans i0_24) (d1_25.trans i0_25)
      d1_26 d1_28 (d1_v11.trans i0_v11) d1_v16 d1_v18 (d1_v22.trans i0_v22) (d1_v23.trans i0_v23)
      hd1_b hd1_r he1_b he1_r
      fun rbI1 hu1_b hu1_r i1_sp i1_1 i1_8 i1_10 i1_11 i1_12 i1_14 i1_15 i1_16 i1_17 i1_18 i1_19 i1_20 i1_21 i1_22 i1_23 i1_24 i1_25 i1_28 i1_29 i1_v0 i1_v11 i1_v22 i1_v23 => ?_)
    (by sep_cancel; exact Entails.rfl)
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  -- 5. Row `i = 2` (`step_reencU_dot_row` + `step_reencU_invntt_row` -> `+0xb584`):
  have hx28_I1 : rbI1.x28 = sp + 0x28b0#64 := by rw [i1_28, BitVec.add_assoc]; rfl
  refine reaches_frame
    (step_reencU_dot_row rbI1 (sp := sp) (uAddr := sp + 0x5c00#64) (aRowAddr := sp + 0x28b0#64) (i := 2)
      (dqA0 := dqMat) (dqA1 := dqMat) (dqA2 := dqMat) (dqR0 := .full) (dqR1 := .full) (dqR2 := .full)
      a20 a21 a22 r0 r1 r2 (by decide) i1_sp hsp rfl (i1_1.trans d1_1) (i1_11.trans d1_11)
      (i1_14.trans d1_14) (i1_15.trans d1_15) (i1_16.trans d1_16) (i1_17.trans d1_17) i1_20 hx28_I1 (i1_v0.trans d1_v0)
      fun rbD2 d2_sp d2_1 d2_8 d2_10 d2_11 d2_12 d2_14 d2_15 d2_16 d2_17 d2_18 d2_19 d2_20 d2_21 d2_22 d2_23 d2_24 d2_25 d2_26 d2_28 d2_29 d2_v0 d2_v11 d2_v16 d2_v18 d2_v22 d2_v23 => ?_)
    (by simp only [BitVec.add_assoc]; sep_cancel; exact Entails.rfl)
  refine reaches_frame
    (step_reencU_invntt_row (i := 2) (uAddr := sp + 0x5c00#64) (eAddr := sp + 0x5560#64) (aRowAddr := sp + 0x28b0#64)
      (dq90 := dq90) (dqA0 := dqA0) (dqE := .full) (rb := rbD2) (aRow := #[fa20, fa21, fa22]) (rHat := #[fr0, fr1, fr2])
      (by decide) d2_sp hsp rfl rfl (d2_8.trans i1_8) (d2_10.trans i1_10) (d2_12.trans i1_12)
      (d2_18.trans i1_18) (d2_19.trans i1_19) d2_20 (d2_21.trans i1_21) (d2_22.trans i1_22)
      (d2_23.trans i1_23) (d2_24.trans i1_24) (d2_25.trans i1_25)
      d2_26 d2_28 (d2_v11.trans i1_v11) d2_v16 d2_v18 (d2_v22.trans i1_v22) (d2_v23.trans i1_v23)
      hd2_b hd2_r he2_b he2_r
      fun rbI2 hu2_b hu2_r i2_sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i2_29 _ _ _ _ => ?_)
    (by sep_cancel; exact Entails.rfl)
  simp only [↓reduceIte]
  let u0 := invNttNormOut16 (polyAdd16 (polyAdd16 (neonPolyNttMul16 a00 r0) (neonPolyNttMul16 a01 r1)) (neonPolyNttMul16 a02 r2)) e1_0
  let u1 := invNttNormOut16 (polyAdd16 (polyAdd16 (neonPolyNttMul16 a10 r0) (neonPolyNttMul16 a11 r1)) (neonPolyNttMul16 a12 r2)) e1_1
  let u2 := invNttNormOut16 (polyAdd16 (polyAdd16 (neonPolyNttMul16 a20 r0) (neonPolyNttMul16 a21 r1)) (neonPolyNttMul16 a22 r2)) e1_2
  have hx29_I2 : rbI2.x29 = rb0.x29 :=
    i2_29.trans (d2_29.trans (i1_29.trans (d1_29.trans (i0_29.trans (d0_29.trans (by subst hrb2; exact hx29_1))))))
  -- 6. `+0xb584 .. +0xb5ac`: `memcpy(sp + 0x2ee0, sp + 0x5800, 0x600)`:
  have hm_u : (ptsTo (sp + 0x5800#64) .full (poly16ToBytes u0) ∗
      ptsTo (sp + 0x5a00#64) .full (poly16ToBytes u1) ∗
      ptsTo (sp + 0x5c00#64) .full (poly16ToBytes u2)) =
      ptsTo (sp + 0x5800#64) .full (poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2) := by
    rw [three_poly_split]; simp only [BitVec.add_assoc]; rfl
  have hm2ed0_pre : (ptsToUninit (sp + 0x2ed0#64) 512 ∗ ptsToUninit (sp + 0x30d0#64) 1048) =
      (ptsToUninit (sp + 0x2ed0#64) 8 ∗ ptsToUninit (sp + 0x2ed8#64) 8 ∗
       ptsToUninit (sp + 0x2ee0#64) 0x600 ∗ ptsToUninit (sp + 0x34e0#64) 8) := by
    have h1 := decaps_uninit_eq_sizes sp 0x2ed0 0x618 [512, 1048] rfl
    have h2 := decaps_uninit_eq_sizes sp 0x2ed0 0x618 [8, 8, 0x600, 8] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h1 h2
    exact h1.symm.trans h2
  refine with_decaps_subAtom (idx := 652) (start := 0xb584) (len := 0x0024) (endOff := 0xb5a8)
    segB584_sub rfl fun _ exitB584 => ?_
  cases rbI2; dsimp only at i2_sp hx29_I2
  have i2_sp' := i2_sp.symm; subst i2_sp'
  decaps_fast_steps to 0x0024
  refine exitB584 _ _ (by sep_cancel; exact Entails.rfl) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rbC0 hrbC0 => ?_
  have hx0_C0 : rbC0.x0 = sp + 0x2ee0#64 := by subst hrbC0; change (((sp + 0x2000#64) + 3792#64) + 16#64) = _; simp only [BitVec.add_assoc]; rfl
  have hx1_C0 : rbC0.x1 = sp + 0x5800#64 := by subst hrbC0; change (sp + 0x5000#64) + 2048#64 = _; rw [BitVec.add_assoc]; rfl
  have hx2_C0 : rbC0.x2 = 0x600#64 := by subst hrbC0; rfl
  have hspC0 : rbC0.sp = sp := by subst hrbC0; rfl
  refine reaches_frame
    (step_decaps_memcpy_uninit hpl .full (poly16ToBytes u0 ++ poly16ToBytes u1 ++ poly16ToBytes u2)
      (off := 0xb5a8) (nextOff := 0xb5ac) (rb := rbC0) (cap := cap)
      (by decide) hrel_b5a8 rfl rfl rfl hw_b5a8 rfl
      (by rw [hspC0]; exact hsp) (by rw [hx2_C0]; simp [poly16ToBytes_length])
      (by rw [hx0_C0, hx2_C0]; exact decaps_sp_off_bnd hsp_hi) (by rw [hx1_C0, hx2_C0]; exact decaps_sp_off_bnd hsp_hi)
      fun rbC1 hcsC1 _ => ?_)
    (by rw [hspC0, hx0_C0, hx1_C0, hx2_C0]; sep_rw [hm_u]; sep_rw [hm2ed0_pre]; sep_cancel; exact Entails.rfl)
  rw [hspC0, hx0_C0, hx1_C0, three_poly_split (sp + 0x2ee0#64) .full u0 u1 u2, ← hm_u]
  simp only [BitVec.add_assoc, show (0x2ee0#64 : BitVec 64) + 0x200#64 = 0x30e0#64 from rfl,
    show (0x2ee0#64 : BitVec 64) + 0x400#64 = 0x32e0#64 from rfl]
  -- Prepare `[sp + 0x5800 .. 0x5e00)` as `take 8` + `512` uninit + `1016` uninit:
  have htake8 (u : Poly16) : ((poly16ToBytes u).take 8).length = 8 := by
    rw [List.length_take, poly16ToBytes_length]; decide
  have hu0_sp8 : ptsTo (sp + 0x5800#64) .full (poly16ToBytes u0) =
      (ptsTo (sp + 0x5800#64) .full ((poly16ToBytes u0).take 8) ∗
       ptsTo (sp + 0x5808#64) .full ((poly16ToBytes u0).drop 8)) := by
    conv_lhs => rw [← List.take_append_drop 8 (poly16ToBytes u0)]
    have ht8 := htake8 u0
    have hd8 : ((poly16ToBytes u0).drop 8).length = 504 := by rw [List.length_drop, poly16ToBytes_length]
    rw [AtomSep.ptsTo_append (by rw [ht8, hd8]; decide), ht8, add_off_bv64 sp 0x5800 8 0x5808 rfl]
  rw [hu0_sp8]
  refine forget_ptsTo_len (addr := sp + 0x5808#64) (bs := (poly16ToBytes u0).drop 8) (n := 504)
    (by rw [List.length_drop, poly16ToBytes_length]) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x5a00#64) (bs := poly16ToBytes u1) (n := 512)
    (poly16ToBytes_length u1) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x5c00#64) (bs := poly16ToBytes u2) (n := 512)
    (poly16ToBytes_length u2) (by sep_cancel; exact Entails.rfl) ?_
  have hm5808_all : (ptsToUninit (sp + 0x5808#64) 504 ∗ ptsToUninit (sp + 0x5a00#64) 512 ∗ ptsToUninit (sp + 0x5c00#64) 512) =
      (ptsToUninit (sp + 0x5808#64) 512 ∗ ptsToUninit (sp + 0x5a08#64) 0x3f8) := by
    have h1 := decaps_uninit_eq_sizes sp 0x5808 1528 [504, 512, 512] rfl
    have h2 := decaps_uninit_eq_sizes sp 0x5808 1528 [512, 0x3f8] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h1 h2
    exact h1.symm.trans h2
  -- 7. `+0xb5ac .. +0xb604`: store compression constants & pointers:
  rw [decaps_uninit_eq_sizes sp 0x7c0 0x190 [0x150, 16, 16, 16, 16] rfl,
      decaps_uninit_eq_sizes sp 0x46f0 0x3c0 [320, 320, 320] rfl,
      decaps_uninit_eq_sizes sp 0x6000 0x490 [520, 8, 320, 320] rfl]
  dsimp only [decapsUninitSizes, Nat.reduceAdd]
  refine with_decaps_subAtom (idx := 653) (start := 0xb5ac) (len := 0x0058) (endOff := 0xb604)
    segB5ac_sub rfl fun _ exitB5ac => ?_
  have hspC1 : rbC1.sp = sp := hcsC1.sp_eq.trans hspC0
  have hx19_C1 : rbC1.x19 = sp + 0x5800#64 := hcsC1.x19_eq.trans (by subst hrbC0; change (sp + 0x5000#64) + 2048#64 = _; rw [BitVec.add_assoc]; rfl)
  have hx20_C1 : rbC1.x20 = sp + 0x2ee0#64 := hcsC1.x20_eq.trans
    (by subst hrbC0; simp +zetaDelta only [show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl, BitVec.add_assoc]; rfl)
  have hx29_C1 : rbC1.x29 = rb0.x29 := hcsC1.x29_eq.trans (by subst hrbC0; exact hx29_I2)
  cases rbC1; dsimp only at hspC1 hx19_C1 hx20_C1 hx29_C1
  have hspC1' := hspC1.symm; subst hspC1' hx19_C1 hx20_C1
  decaps_fast_steps to 0x0058
  refine exitB5ac _ _ (by sep_cancel; exact Entails.rfl) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rbS0 hrbS0 => ?_
  -- 8. Three outer `compress_10 + serialize_10` iterations (`i = 0, 1, 2`):
  have hcomp_init :
      (ptsTo (sp + 0x910#64) .full (leBytes128 (Ntt768SimdBase.dup4x32 10321340#32)) ∗
       ptsTo (sp + 0x920#64) .full (leBytes128 (Ntt768SimdBase.dup4x32 1664#32)) ∗
       ptsTo (sp + 0x930#64) .full (leBytes128 (Ntt768SimdBase.dup4x32 0x03fffc00#32)) ∗
       ptsTo (sp + 0x940#64) .full (leBytes128 (HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16))) =
      compCstSlots sp := by
    unfold compCstSlots; rfl
  refine reaches_frame
    (step_ser10_outer_iter hpl (i := 0) (hdr8 := (poly16ToBytes u0).take 8) (u_i := u0) (rb := rbS0) (Or.inl rfl) hsp hsp_hi
      (htake8 u0) (by subst hrbS0; rfl) (by subst hrbS0; rfl) (by subst hrbS0; rfl)
      (by subst hrbS0; rfl) (by subst hrbS0; rfl)
      (by subst hrbS0; change (sp + 0x6000#64) + 848#64 = _; rw [BitVec.add_assoc]; rfl)
      (by subst hrbS0; change (sp + 0x4000#64) + 1776#64 = _; rw [BitVec.add_assoc]; rfl)
      fun rbS1 s1_sp s1_19 s1_20 s1_22 s1_23 s1_24 s1_25 s1_29 => ?_)
    (by sep_rw [hcomp_init]; sep_rw [hm5808_all]; subst hrbS0; sep_cancel; exact Entails.rfl)
  simp only [Nat.zero_lt_succ, ↓reduceIte]
  refine reaches_frame
    (step_ser10_outer_iter hpl (i := 1) (hdr8 := (poly16ToBytes u0).take 8) (u_i := u1) (rb := rbS1) (Or.inr (Or.inl rfl)) hsp hsp_hi
      (htake8 u0) s1_sp s1_19 s1_20 s1_22 s1_23 s1_24 s1_25
      fun rbS2 s2_sp s2_19 s2_20 s2_22 s2_23 s2_24 s2_25 s2_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  simp only [show (1 : Nat) < 2 by decide, ↓reduceIte]
  refine reaches_frame
    (step_ser10_outer_iter hpl (i := 2) (hdr8 := (poly16ToBytes u1).take 8) (u_i := u2) (rb := rbS2) (Or.inr (Or.inr rfl)) hsp hsp_hi
      (htake8 u1) s2_sp s2_19 s2_20 s2_22 s2_23 s2_24 s2_25
      fun rbS3 s3_sp _ _ _ _ _ _ s3_29 => ?_)
    (by sep_cancel; exact Entails.rfl)
  simp only [Nat.lt_irrefl, ↓reduceIte]
  -- 9. `+0xb7f4 .. +0xb814`: `memcpy(sp + 0x2ed0, sp + 0x4b60, 0x600)` & reclaim all temporaries:
  rw [← hcomp_init]
  refine forget_ptsTo_len (addr := sp + 0x910#64) (n := 16) (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x920#64) (n := 16) (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x930#64) (n := 16) (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x940#64) (n := 16) (AtomSep.length_leBytes128 _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x2ed8#64) (n := 8) (AtomSep.Pure.leBytes64_length _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x2ee0#64) (n := 512) (poly16ToBytes_length u0) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x30e0#64) (n := 512) (poly16ToBytes_length u1) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x32e0#64) (n := 512) (poly16ToBytes_length u2) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x34e0#64) (n := 8) (AtomSep.Pure.leBytes64_length _) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x5160#64) (n := 512) (poly16ToBytes_length e1_0) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x5360#64) (n := 512) (poly16ToBytes_length e1_1) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x5560#64) (n := 512) (poly16ToBytes_length e1_2) (by sep_cancel; exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x5800#64) (bs := (poly16ToBytes u2).take 8) (n := 8) (htake8 u2) (by sep_cancel; exact Entails.rfl) ?_
  have hm2ed0_post : (ptsToUninit (sp + 0x2ed0#64) 8 ∗ ptsToUninit (sp + 0x2ed8#64) 8 ∗
      ptsToUninit (sp + 0x2ee0#64) 512 ∗ ptsToUninit (sp + 0x30e0#64) 512 ∗
      ptsToUninit (sp + 0x32e0#64) 512 ∗ ptsToUninit (sp + 0x34e0#64) 8) =
      (ptsToUninit (sp + 0x2ed0#64) 0x600 ∗ ptsToUninit (sp + 0x34d0#64) 0x18) := by
    have h1 := decaps_uninit_eq_sizes sp 0x2ed0 0x618 [8, 8, 512, 512, 512, 8] rfl
    have h2 := decaps_uninit_eq_sizes sp 0x2ed0 0x618 [0x600, 0x18] rfl
    dsimp only [decapsUninitSizes, Nat.reduceAdd] at h1 h2
    exact h1.symm.trans h2
  have hm_r : (ptsTo (sp + 0x4b60#64) .full (poly16ToBytes r0) ∗
      ptsTo (sp + 0x4d60#64) .full (poly16ToBytes r1) ∗
      ptsTo (sp + 0x4f60#64) .full (poly16ToBytes r2)) =
      ptsTo (sp + 0x4b60#64) .full (poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2) := by
    rw [three_poly_split]; simp only [BitVec.add_assoc]; rfl
  refine with_decaps_subAtom (idx := 661) (start := 0xb7f4) (len := 0x001c) (endOff := 0xb810)
    segB7f4_sub rfl fun _ exitB7f4 => ?_
  have hx29_S3 : rbS3.x29 = rb0.x29 :=
    s3_29.trans (s2_29.trans (s1_29.trans (by subst hrbS0; exact hx29_C1)))
  cases rbS3; dsimp only at s3_sp hx29_S3
  have s3_sp' := s3_sp.symm; subst s3_sp'
  decaps_fast_steps to 0x001c
  refine exitB7f4 _ _ (by sep_cancel; exact Entails.rfl) ?_
  refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rbF0 hrbF0 => ?_
  have hx0_F0 : rbF0.x0 = sp + 0x2ed0#64 := by subst hrbF0; change (sp + 0x2000#64) + 3792#64 = _; rw [BitVec.add_assoc]; rfl
  have hx1_F0 : rbF0.x1 = sp + 0x4b60#64 := by subst hrbF0; change (sp + 0x4000#64) + 2912#64 = _; rw [BitVec.add_assoc]; rfl
  have hx2_F0 : rbF0.x2 = 0x600#64 := by subst hrbF0; rfl
  have hspF0 : rbF0.sp = sp := by subst hrbF0; rfl
  refine reaches_frame
    (step_decaps_memcpy_uninit hpl .full (poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2)
      (off := 0xb810) (nextOff := 0xb814) (rb := rbF0) (cap := cap)
      (by decide) hrel_b810 rfl rfl rfl hw_b810 rfl
      (by rw [hspF0]; exact hsp) (by rw [hx2_F0]; simp [poly16ToBytes_length])
      (by rw [hx0_F0, hx2_F0]; exact decaps_sp_off_bnd hsp_hi) (by rw [hx1_F0, hx2_F0]; exact decaps_sp_off_bnd hsp_hi)
      fun rbOut hcsOut _ => ?_)
    (by rw [hspF0, hx0_F0, hx1_F0, hx2_F0]; sep_rw [hm2ed0_post]; sep_rw [hm_r]; sep_cancel; exact Entails.rfl)
  rw [hspF0, hx0_F0, hx1_F0]
  refine forget_ptsTo_len (addr := sp + 0x4b60#64) (bs := poly16ToBytes r0 ++ poly16ToBytes r1 ++ poly16ToBytes r2)
    (n := 0x600) (by simp [poly16ToBytes_length]) (by sep_cancel; exact Entails.rfl) ?_
  rw [three_poly_split (sp + 0x2ed0#64) .full r0 r1 r2]
  simp only [BitVec.add_assoc, show (0x2ed0#64 : BitVec 64) + 0x200#64 = 0x30d0#64 from rfl,
    show (0x2ed0#64 : BitVec 64) + 0x400#64 = 0x32d0#64 from rfl]
  have hs0_eq := ser10PolyLocal_eq_compressAndEncode (by decide) hu0_b hu0_r
  have hs1_eq := ser10PolyLocal_eq_compressAndEncode (by decide) hu1_b hu1_r
  have hs2_eq := ser10PolyLocal_eq_compressAndEncode (by decide) hu2_b hu2_r
  have hct1_len : (compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa00, fa01, fa02] #[fr0, fr1, fr2])) fe1_0) ++
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa10, fa11, fa12] #[fr0, fr1, fr2])) fe1_1) ++
      compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa20, fa21, fa22] #[fr0, fr1, fr2])) fe1_2)).length = 960 := by
    rw [List.length_append, List.length_append, ← hs0_eq, ← hs1_eq, ← hs2_eq,
        ser10PolyLocal_length, ser10PolyLocal_length, ser10PolyLocal_length]
  have hct1_merge :
      (ptsTo (sp + 0x46f0#64) .full (ser10PolyLocal u0) ∗
       ptsTo (sp + 0x4830#64) .full (ser10PolyLocal u1) ∗
       ptsTo (sp + 0x4970#64) .full (ser10PolyLocal u2)) =
      ptsTo (sp + 0x46f0#64) .full
        (compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa00, fa01, fa02] #[fr0, fr1, fr2])) fe1_0) ++
         compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa10, fa11, fa12] #[fr0, fr1, fr2])) fe1_1) ++
         compressAndEncode 10 (polyAdd (polyInvNtt (vecDotNtt 3 #[fa20, fa21, fa22] #[fr0, fr1, fr2])) fe1_2)) := by
    rw [← hs0_eq, ← hs1_eq, ← hs2_eq]; symm
    have l0 := ser10PolyLocal_length u0; have l1 := ser10PolyLocal_length u1; have l2 := ser10PolyLocal_length u2
    rw [List.append_assoc,
        AtomSep.ptsTo_append (by rw [l0, List.length_append, l1, l2]; decide),
        AtomSep.ptsTo_append (by rw [l1, l2]; decide), l0, l1]
    simp only [BitVec.add_assoc]; rfl
  have hm7c0 : (ptsToUninit (sp + 0x7c0#64) 0x150 ∗ ptsToUninit (sp + 0x910#64) 16 ∗
      ptsToUninit (sp + 0x920#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16) =
      ptsToUninit (sp + 0x7c0#64) 0x190 := by
    rw [decaps_uninit_eq_sizes sp 0x7c0 0x190 [0x150, 16, 16, 16, 16] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hm5160 : (ptsToUninit (sp + 0x5160#64) 512 ∗ ptsToUninit (sp + 0x5360#64) 512 ∗ ptsToUninit (sp + 0x5560#64) 512) =
      ptsToUninit (sp + 0x5160#64) 0x600 := by
    rw [decaps_uninit_eq_sizes sp 0x5160 0x600 [512, 512, 512] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hm5800_fin : (ptsToUninit (sp + 0x5800#64) 8 ∗ ptsToUninit (sp + 0x5808#64) 512 ∗ ptsToUninit (sp + 0x5a08#64) 0x3f8) =
      ptsToUninit (sp + 0x5800#64) 0x600 := by
    rw [decaps_uninit_eq_sizes sp 0x5800 0x600 [8, 512, 0x3f8] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  have hm6000_fin : (ptsToUninit (sp + 0x6000#64) 520 ∗ ptsToUninit (sp + 0x6208#64) 8 ∗
      ptsToUninit (sp + 0x6210#64) 320 ∗ ptsToUninit (sp + 0x6350#64) 320) =
      ptsToUninit (sp + 0x6000#64) 0x490 := by
    rw [decaps_uninit_eq_sizes sp 0x6000 0x490 [520, 8, 320, 320] rfl]
    dsimp only [decapsUninitSizes, Nat.reduceAdd]
  refine Reaches.mono_pre ?_
    (hNext rbOut hct1_len (hcsOut.sp_eq.trans hspF0)
      (hcsOut.x19_eq.trans (by subst hrbF0; change (sp + 0x2000#64) + 3792#64 = _; rw [BitVec.add_assoc]; rfl))
      (hcsOut.x29_eq.trans (by subst hrbF0; exact hx29_S3)))
  rw [haMat_split]; sep_rw [hct1_merge]; sep_rw [hm7c0]; sep_rw [hm5160]; sep_rw [hm5800_fin]; sep_rw [hm6000_fin]
  sep_cancel

end TopIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencU
