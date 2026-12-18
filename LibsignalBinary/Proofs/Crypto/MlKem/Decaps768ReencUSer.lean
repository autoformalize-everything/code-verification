/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# FO Re-encryption `u'` Outer `compress_10 + serialize_10` Loop (`Decaps768ReencUSer`)

Proves `step_ser10_outer_iter` (`+0xb604 -> +0xb604/+0xb7f4` on `decapsulateNeonAtom`),
compressing and serializing one polynomial `u_i` (`320` B at `sp + 0x46f0 + 320 * i`)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs Reaches StackBelow
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded relocSiteAt)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (uninitSlots16 ptsToUninit_eq_uninitSlots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase (add_off_bv64)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len
  Decaps768Placement Decaps768LoadedCtx reaches_forget_ptsTo
  poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (with_decaps_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (step_decaps_memcpy_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSerBase (
  ser10PolyLocal ser10PolyLocal_length step_reencU_ser10_poly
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

private def uSerWin : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb604 0x01f0

private theorem uSerWin_eq :
    uSerWin = (decapsulateNeonAtom.bytes.drop 0xb604).take 0x01f0 :=
  fast_slice_eq rfl rfl

private theorem uSer_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0xb604 ≤ start := by decide)
    (hbnd : start - 0xb604 + len ≤ 0x01f0 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0xb604) uSerWin)).isSome = true := by rfl) :
    sub = (decapsulateNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := uSerWin) (start := start - 0xb604) (len := len) hlen hm
  rw [uSerWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0xb604 + (start - 0xb604) = start by omega] at hsub
  exact hsub

private theorem uSer_call26_word {off : Nat}
    (hge : 0xb604 ≤ off := by decide)
    (hbnd : off - 0xb604 + 4 ≤ 0x01f0 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0xb604) uSerWin) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE decapsulateNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := uSer_slice_eq (sub := (uSerWin.drop (off - 0xb604)).take 4) (start := off) (len := 4)
    hge hbnd (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop]; have : uSerWin.length = 0x01f0 := rfl; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hlen4 : ((uSerWin.drop (off - 0xb604)).take 4).length = 4 := by
        rw [List.length_take, List.length_drop]; have : uSerWin.length = 0x01f0 := rfl; omega
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix ((uSerWin.drop (off - 0xb604)).take 4) ((uSerWin.drop (off - 0xb604)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw decapsulateNeonAtom.bytes off, ← htake, ← hw uSerWin (off - 0xb604),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem hrel_b618 : relocSiteAt decapsulateNeonAtom.relocs 0xb618 =
    some { offset := 0xb618, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide
private theorem hw_b618 : word32OfBytesLE decapsulateNeonAtom.bytes 0xb618 &&& 0xfc000000#32 = 0x94000000#32 :=
  uSer_call26_word

private theorem hrel_b62c : relocSiteAt decapsulateNeonAtom.relocs 0xb62c =
    some { offset := 0xb62c, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide
private theorem hw_b62c : word32OfBytesLE decapsulateNeonAtom.bytes 0xb62c &&& 0xfc000000#32 = 0x94000000#32 :=
  uSer_call26_word

private theorem hrel_b640 : relocSiteAt decapsulateNeonAtom.relocs 0xb640 =
    some { offset := 0xb640, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide
private theorem hw_b640 : word32OfBytesLE decapsulateNeonAtom.bytes 0xb640 &&& 0xfc000000#32 = 0x94000000#32 :=
  uSer_call26_word

private theorem hrel_b7d4 : relocSiteAt decapsulateNeonAtom.relocs 0xb7d4 =
    some { offset := 0xb7d4, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide
private theorem hw_b7d4 : word32OfBytesLE decapsulateNeonAtom.bytes 0xb7d4 &&& 0xfc000000#32 = 0x94000000#32 :=
  uSer_call26_word

private theorem hrel_b7e8 : relocSiteAt decapsulateNeonAtom.relocs 0xb7e8 =
    some { offset := 0xb7e8, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide
private theorem hw_b7e8 : word32OfBytesLE decapsulateNeonAtom.bytes 0xb7e8 &&& 0xfc000000#32 = 0x94000000#32 :=
  uSer_call26_word

private def segB604Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb604 0x0014
private theorem segB604_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 654 segB604Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb604)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0014) uSer_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB61cBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb61c 0x0010
private theorem segB61c_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 655 segB61cBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb61c)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0010) uSer_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB630Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb630 0x0010
private theorem segB630_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 656 segB630Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb630)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0010) uSer_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB644Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb644 0x007c
private theorem segB644_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 657 segB644Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb644)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x007c) uSer_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB7c0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb7c0 0x0014
private theorem segB7c0_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 658 segB7c0Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7c0)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0014) uSer_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB7d8Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb7d8 0x0010
private theorem segB7d8_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 659 segB7d8Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7d8)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0010) uSer_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private def segB7ecBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb7ec 0x0008
private theorem segB7ec_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded (subAtom 660 segB7ecBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7ec)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0008) uSer_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide)

private theorem segB7ec_ctx {pl : LinkPlacement} :
    Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded (subAtom 660 segB7ecBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7ec)) := by
  exact Entails.trans (by dsimp only [Decaps768LoadedCtx]; sep_cancel) segB7ec_sub

/-! ## 2. Stack Splitting, Compression Constants, & Outer `compress_10` Iteration (`+0xb604..+0xb7f4`) -/

/-- Stack-frame address overflow guard for `0x6560`-byte `decapsulate_compressed_key` frame. -/
theorem decaps_sp_off_bnd {sp : BitVec 64} {off sz : Nat}
    (hsp : sp.toNat + 0x6560 ≤ 2 ^ 64) (hle : off + sz ≤ 0x6560 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos sz with rfl | hpos
  · have := (sp + BitVec.ofNat 64 off).isLt; omega
  · have hoff : off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add_of_lt (by simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]
    omega

@[expose] def decapsUninitSizes (sp : BitVec 64) : Nat → List Nat → SepProp
  | _, [] => AtomSep.emp
  | off, [n] => ptsToUninit (sp + BitVec.ofNat 64 off) n
  | off, n :: ns => ptsToUninit (sp + BitVec.ofNat 64 off) n ∗ decapsUninitSizes sp (off + n) ns

theorem decaps_ptsToUninit_eq_sizes (sp : BitVec 64) (off : Nat) :
    ∀ (ns : List Nat), off + ns.sum ≤ 0x6560 →
      ptsToUninit (sp + BitVec.ofNat 64 off) ns.sum = decapsUninitSizes sp off ns := by
  intro ns
  induction ns generalizing off with
  | nil => intro _; simp [decapsUninitSizes]
  | cons n rest ih =>
    intro hbnd
    cases rest with
    | nil => simp [decapsUninitSizes]
    | cons m tl =>
      have hsum : (n :: m :: tl).sum = n + (m :: tl).sum := by simp
      dsimp only [decapsUninitSizes]
      rw [hsum, AtomSep.ptsToUninit_add (by omega), add_off_bv64 sp off n (off + n) rfl,
        ih (off + n) (by omega)]

theorem decaps_uninit_eq_sizes (sp : BitVec 64) (off tot : Nat) (ns : List Nat)
    (hsum : ns.sum = tot := by decide) (hbnd : off + tot ≤ 0x6560 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 off) tot = decapsUninitSizes sp off ns := by
  rw [← hsum]; exact decaps_ptsToUninit_eq_sizes sp off ns (by omega)

/-- Compression constant spill slots at `[sp + 0x910 .. sp + 0x950)`. -/
@[expose] def compCstSlots (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x910#64) .full (leBytes128 (dup4x32 10321340#32)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dup4x32 1664#32)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dup4x32 0x03fffc00#32)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (dup8x16 3329#16))

theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc P' post) (hframe : P ⊢ P') :
    Reaches onExit pc P post :=
  Reaches.mono_pre hframe hstep

theorem bind_regs_any {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ Decaps768LoadedCtx pl ∗ regsOwn rb ∗ R)
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hpull (h rb rfl)

theorem three_poly_split (base : BitVec 64) (dq : Dfrac) (p0 p1 p2 : Poly16) :
    ptsTo base dq (poly16ToBytes p0 ++ poly16ToBytes p1 ++ poly16ToBytes p2) =
      (ptsTo base dq (poly16ToBytes p0) ∗
       ptsTo (base + 0x200#64) dq (poly16ToBytes p1) ∗
       ptsTo (base + 0x400#64) dq (poly16ToBytes p2)) := by
  have l0 := poly16ToBytes_length p0
  have l1 := poly16ToBytes_length p1
  have l2 := poly16ToBytes_length p2
  rw [List.append_assoc,
      AtomSep.ptsTo_append (by rw [l0, List.length_append, l1, l2]; decide),
      AtomSep.ptsTo_append (by rw [l1, l2]; decide), l0, l1]
  simp only [BitVec.add_assoc]; rfl

section SerOuterIrred
attribute [local irreducible] Decaps768LoadedCtx leBytes128 poly16ToBytes

theorem forget_ptsTo_len {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hlen : bs.length = n) (hpull : P ⊢ ptsTo addr .full bs ∗ Decaps768LoadedCtx pl ∗ Q)
    (hcont : Reaches onExit pc (Decaps768LoadedCtx pl ∗ ptsToUninit addr n ∗ Q) post) :
    Reaches onExit pc P post := by
  refine reaches_forget_ptsTo (addr := addr) (bs := bs) hpull ?_
  rw [hlen]; exact Reaches.mono_pre (by sep_perm) hcont

set_option maxHeartbeats 800000 in
/-- One iteration (`i ∈ {0, 1, 2}`) of the `ReencU` outer `compress_10 + serialize_10` loop
    (`+0xb604 -> +0xb604` for `i < 2`, `+0xb604 -> +0xb7f4` for `i = 2`). -/
theorem step_ser10_outer_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {sp : BitVec 64} {cap i : Nat}
    {hdr8 : List (BitVec 8)} {u_i : Poly16} {rb : MachineRegs}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hi : i = 0 ∨ i = 1 ∨ i = 2)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hhdr8 : hdr8.length = 8)
    (hrb_sp : rb.sp = sp)
    (hx19 : rb.x19 = sp + 0x5800#64) (hx20 : rb.x20 = sp + 0x2ee0#64)
    (hx22 : rb.x22 = BitVec.ofNat 64 i)
    (hx23 : rb.x23 = sp + 0x6000#64) (hx24 : rb.x24 = sp + 0x6350#64)
    (hx25 : rb.x25 = sp + 0x46f0#64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp →
      rb'.x19 = sp + 0x5800#64 → rb'.x20 = sp + 0x2ee0#64 →
      rb'.x22 = BitVec.ofNat 64 (i + 1) →
      rb'.x23 = sp + 0x6000#64 → rb'.x24 = sp + 0x6350#64 →
      rb'.x25 = sp + 0x46f0#64 → rb'.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 (if i < 2 then 0xb604 else 0xb7f4))
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ compCstSlots sp ∗
          ptsTo (sp + 0x5800#64) .full ((poly16ToBytes u_i).take 8) ∗
          ptsToUninit (sp + 0x5808#64) 512 ∗
          ptsTo (sp + BitVec.ofNat 64 (0x2ee0 + 512 * i)) .full (poly16ToBytes u_i) ∗
          ptsTo (sp + BitVec.ofNat 64 (0x46f0 + 320 * i)) .full (ser10PolyLocal u_i) ∗
          ptsToUninit (sp + 0x6000#64) 520 ∗ ptsToUninit (sp + 0x6210#64) 320 ∗
          ptsToUninit (sp + 0x6350#64) 320 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb604#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ compCstSlots sp ∗
        ptsTo (sp + 0x5800#64) .full hdr8 ∗ ptsToUninit (sp + 0x5808#64) 512 ∗
        ptsTo (sp + BitVec.ofNat 64 (0x2ee0 + 512 * i)) .full (poly16ToBytes u_i) ∗
        ptsToUninit (sp + BitVec.ofNat 64 (0x46f0 + 320 * i)) 320 ∗
        ptsToUninit (sp + 0x6000#64) 520 ∗ ptsToUninit (sp + 0x6210#64) 320 ∗
        ptsToUninit (sp + 0x6350#64) 320 ∗ R) post := by
  have hu_len := poly16ToBytes_length u_i
  have hser_len := ser10PolyLocal_length u_i
  -- 1. `+0xb604 .. +0xb618` + `memcpy(sp + 0x5808, sp + 0x2ee0 + 512*i, 512)`:
  refine with_decaps_subAtom (idx := 654) (start := 0xb604) (len := 0x0014) (endOff := 0xb618)
    segB604_sub rfl fun _ exit1 => ?_
  cases rb; dsimp only at hrb_sp hx19 hx20 hx22 hx23 hx24 hx25
  have hrb_sp' := hrb_sp.symm; subst hrb_sp' hx19 hx20 hx22 hx23 hx24 hx25
  decaps_fast_steps to 0x0014
  refine exit1 _ _ (by sep_cancel; try exact Entails.rfl) ?_
  refine bind_regs_any (by sep_cancel; try exact Entails.rfl) fun rb1 hrb1 => ?_
  have hx1_1 : rb1.x1 = sp + BitVec.ofNat 64 (0x2ee0 + 512 * i) := by
    subst hrb1; change (sp + 0x2ee0#64) + (BitVec.ofNat 64 i <<< 9) = _
    rcases hi with rfl | rfl | rfl
    · exact BitVec.add_zero _
    · rw [BitVec.add_assoc]; rfl
    · rw [BitVec.add_assoc]; rfl
  have hx0_1 : rb1.x0 = sp + 0x5808#64 := by subst hrb1; change (sp + 0x5800#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
  have hx2_1 : rb1.x2 = 512#64 := by subst hrb1; rfl
  have hsp1 : rb1.sp = sp := by subst hrb1; rfl
  refine reaches_frame
    (step_decaps_memcpy_uninit hpl .full (poly16ToBytes u_i) (off := 0xb618) (nextOff := 0xb61c)
      (rb := rb1) (cap := cap) (by decide) hrel_b618 rfl rfl rfl hw_b618 rfl
      (by rw [hsp1]; exact hsp_align) (by rw [hx2_1]; exact hu_len)
      (by rw [hx0_1, hx2_1]; exact decaps_sp_off_bnd hsp_bnd)
      (by rw [hx1_1, hx2_1]; rcases hi with rfl | rfl | rfl <;> exact decaps_sp_off_bnd hsp_bnd)
      fun rb2 hcs2 _ => ?_)
    (by rw [hsp1, hx0_1, hx1_1, hx2_1]; sep_cancel; try exact Entails.rfl)
  rw [hsp1, hx0_1, hx1_1]
  have hm5800 : (ptsTo (sp + 0x5800#64) .full hdr8 ∗ ptsTo (sp + 0x5808#64) .full (poly16ToBytes u_i)) =
      ptsTo (sp + 0x5800#64) .full (hdr8 ++ poly16ToBytes u_i) := by
    symm; rw [AtomSep.ptsTo_append (by rw [hhdr8, hu_len]; decide), hhdr8, add_off_bv64 sp 0x5800 8 0x5808 rfl]
  -- 2. `+0xb61c .. +0xb62c` + `memcpy(sp + 0x6000, sp + 0x5800, 520)`:
  refine with_decaps_subAtom (idx := 655) (start := 0xb61c) (len := 0x0010) (endOff := 0xb62c)
    segB61c_sub rfl fun _ exit2 => ?_
  have hsp2 : rb2.sp = sp := hcs2.sp_eq.trans hsp1
  cases rb2; dsimp only at hsp2; have hsp2' := hsp2.symm; subst hsp2'
  decaps_fast_steps to 0x0010
  refine exit2 _ _ (by sep_cancel; try exact Entails.rfl) ?_
  refine bind_regs_any (by sep_cancel; try exact Entails.rfl) fun rb3 hrb3 => ?_
  have hx0_3 : rb3.x0 = sp + 0x6000#64 := by subst hrb3; rfl
  have hx1_3 : rb3.x1 = sp + 0x5800#64 := by subst hrb3; change (sp + 0x5000#64) + 0x800#64 = _; rw [BitVec.add_assoc]; rfl
  have hx2_3 : rb3.x2 = 520#64 := by subst hrb3; rfl
  have hsp3 : rb3.sp = sp := by subst hrb3; rfl
  refine reaches_frame
    (step_decaps_memcpy_uninit hpl .full (hdr8 ++ poly16ToBytes u_i) (off := 0xb62c) (nextOff := 0xb630)
      (rb := rb3) (cap := cap) (by decide) hrel_b62c rfl rfl rfl hw_b62c rfl
      (by rw [hsp3]; exact hsp_align) (by rw [hx2_3, List.length_append, hhdr8, hu_len]; rfl)
      (by rw [hx0_3, hx2_3]; exact decaps_sp_off_bnd hsp_bnd) (by rw [hx1_3, hx2_3]; exact decaps_sp_off_bnd hsp_bnd)
      fun rb4 hcs4 _ => ?_)
    (by rw [hsp3, hx0_3, hx1_3, hx2_3, ← hm5800]; sep_cancel; try exact Entails.rfl)
  rw [hsp3, hx0_3, hx1_3]
  refine forget_ptsTo_len (addr := sp + 0x5800#64) (bs := hdr8 ++ poly16ToBytes u_i) (n := 520)
    (by rw [List.length_append, hhdr8, hu_len]) (by sep_cancel; try exact Entails.rfl) ?_
  have hm5800_u : ptsToUninit (sp + 0x5800#64) 520 =
      (ptsToUninit (sp + 0x5800#64) 512 ∗ ptsToUninit (sp + 0x5a00#64) 8) := by
    rw [show (520 : Nat) = 512 + 8 from rfl, AtomSep.ptsToUninit_add (by decide), add_off_bv64 sp 0x5800 512 0x5a00 rfl]
  rw [hm5800_u,
      AtomSep.ptsTo_append (addr := sp + 0x6000#64) (by rw [hhdr8, hu_len]; decide),
      hhdr8, add_off_bv64 sp 0x6000 8 0x6008 rfl]
  -- 3. `+0xb630 .. +0xb640` + `memcpy(sp + 0x5800, sp + 0x6008, 512)`:
  refine with_decaps_subAtom (idx := 656) (start := 0xb630) (len := 0x0010) (endOff := 0xb640)
    segB630_sub rfl fun _ exit3 => ?_
  have hsp4 : rb4.sp = sp := hcs4.sp_eq.trans hsp3
  have hx23_4 : rb4.x23 = sp + 0x6000#64 := hcs4.x23_eq.trans (by subst hrb3; exact hcs2.x23_eq.trans (by subst hrb1; rfl))
  cases rb4; dsimp only at hsp4 hx23_4; have hsp4' := hsp4.symm; subst hsp4' hx23_4
  decaps_fast_steps to 0x0010
  refine exit3 _ _ (by sep_cancel; try exact Entails.rfl) ?_
  refine bind_regs_any (by sep_cancel; try exact Entails.rfl) fun rb5 hrb5 => ?_
  have hx0_5 : rb5.x0 = sp + 0x5800#64 := by subst hrb5; change (sp + 0x5000#64) + 0x800#64 = _; rw [BitVec.add_assoc]; rfl
  have hx1_5 : rb5.x1 = sp + 0x6008#64 := by subst hrb5; change (sp + 0x6000#64) + 8#64 = _; rw [BitVec.add_assoc]; rfl
  have hx2_5 : rb5.x2 = 512#64 := by subst hrb5; rfl
  have hsp5 : rb5.sp = sp := by subst hrb5; rfl
  refine reaches_frame
    (step_decaps_memcpy_uninit hpl .full (poly16ToBytes u_i) (off := 0xb640) (nextOff := 0xb644)
      (rb := rb5) (cap := cap) (by decide) hrel_b640 rfl rfl rfl hw_b640 rfl
      (by rw [hsp5]; exact hsp_align) (by rw [hx2_5]; exact hu_len)
      (by rw [hx0_5, hx2_5]; exact decaps_sp_off_bnd hsp_bnd) (by rw [hx1_5, hx2_5]; exact decaps_sp_off_bnd hsp_bnd)
      fun rb6 hcs6 _ => ?_)
    (by rw [hsp5, hx0_5, hx1_5, hx2_5]; sep_cancel; try exact Entails.rfl)
  rw [hsp5, hx0_5, hx1_5]
  refine forget_ptsTo_len (addr := sp + 0x6000#64) (bs := hdr8) (n := 8) hhdr8 (by sep_cancel; try exact Entails.rfl) ?_
  refine forget_ptsTo_len (addr := sp + 0x6008#64) (bs := poly16ToBytes u_i) (n := 512) hu_len (by sep_cancel; try exact Entails.rfl) ?_
  have hm6000 : (ptsToUninit (sp + 0x6000#64) 8 ∗ ptsToUninit (sp + 0x6008#64) 512) = ptsToUninit (sp + 0x6000#64) 520 := by
    symm; rw [show (520 : Nat) = 8 + 512 from rfl, AtomSep.ptsToUninit_add (by decide), add_off_bv64 sp 0x6000 8 0x6008 rfl]
  -- 4. `+0xb644 .. +0xb6c0` (load constants, zero `[sp + 0x6350 .. 0x6490)`):
  rw [ptsToUninit_eq_uninitSlots16 sp 0x6350 20 (by decide)]
  dsimp only [compCstSlots, uninitSlots16, Nat.reduceAdd]
  simp only [AtomSep.sepConj_emp]
  refine with_decaps_subAtom (idx := 657) (start := 0xb644) (len := 0x007c) (endOff := 0xb6c0)
    segB644_sub rfl fun _ exit4 => ?_
  have hsp6 : rb6.sp = sp := hcs6.sp_eq.trans hsp5
  have hx19_6 : rb6.x19 = sp + 0x5800#64 :=
    hcs6.x19_eq.trans (by subst hrb5; exact hcs4.x19_eq.trans (by subst hrb3; exact hcs2.x19_eq.trans (by subst hrb1; rfl)))
  have hx20_6 : rb6.x20 = sp + 0x2ee0#64 :=
    hcs6.x20_eq.trans (by subst hrb5; exact hcs4.x20_eq.trans (by subst hrb3; exact hcs2.x20_eq.trans (by subst hrb1; rfl)))
  have hx22_6 : rb6.x22 = BitVec.ofNat 64 (i + 1) := by
    have h := hcs6.x22_eq.trans (by subst hrb5; exact hcs4.x22_eq.trans (by subst hrb3; exact hcs2.x22_eq))
    rw [h]; subst hrb1; rcases hi with rfl | rfl | rfl <;> rfl
  have hx23_6 : rb6.x23 = sp + 0x6000#64 := hcs6.x23_eq.trans (by subst hrb5; rfl)
  have hx24_6 : rb6.x24 = sp + 0x6350#64 :=
    hcs6.x24_eq.trans (by subst hrb5; exact hcs4.x24_eq.trans (by subst hrb3; exact hcs2.x24_eq.trans (by subst hrb1; rfl)))
  have hx25_6 : rb6.x25 = sp + 0x46f0#64 :=
    hcs6.x25_eq.trans (by subst hrb5; exact hcs4.x25_eq.trans (by subst hrb3; exact hcs2.x25_eq.trans (by subst hrb1; rfl)))
  have hx26_6 : rb6.x26 = BitVec.ofNat 64 i :=
    hcs6.x26_eq.trans (by subst hrb5; exact hcs4.x26_eq.trans (by subst hrb3; exact hcs2.x26_eq.trans (by subst hrb1; rfl)))
  have hx29_6 : rb6.x29 = _ :=
    hcs6.x29_eq.trans (by subst hrb5; exact hcs4.x29_eq.trans (by subst hrb3; exact hcs2.x29_eq.trans (by subst hrb1; rfl)))
  cases rb6; dsimp only at hsp6 hx19_6 hx20_6 hx22_6 hx23_6 hx24_6 hx25_6 hx26_6 hx29_6
  have hsp6' := hsp6.symm; have hx29_6' := hx29_6.symm
  subst hsp6' hx19_6 hx20_6 hx22_6 hx23_6 hx24_6 hx25_6 hx26_6 hx29_6'
  decaps_fast_steps to 0x000c
  sym_branch hbr3
  · rcases hi with rfl | rfl | rfl <;> nomatch hbr3
  · decaps_fast_steps to 0x007c
    refine exit4 _ _ (by sep_cancel; try exact Entails.rfl) ?_
    refine bind_regs_any (by sep_cancel; try exact Entails.rfl) fun rb7 hrb7 => ?_
    have hz_reclaim :
        (ptsTo (sp + 0x6350#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x6360#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x6370#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x6380#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x6390#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x63a0#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x63b0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x63c0#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x63d0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x63e0#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x63f0#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x6400#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x6410#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x6420#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x6430#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x6440#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x6450#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x6460#64) .full (leBytes128 0#128) ∗
         ptsTo (sp + 0x6470#64) .full (leBytes128 0#128) ∗ ptsTo (sp + 0x6480#64) .full (leBytes128 0#128))
        ⊢ AtomSep.bupd (ptsToUninit (sp + 0x6350#64) 320) := by
      rw [ptsToUninit_eq_uninitSlots16 sp 0x6350 20 (by decide)]
      dsimp only [uninitSlots16, Nat.reduceAdd]; simp only [AtomSep.sepConj_emp]
      have hl16 : (leBytes128 0#128).length = 16 := AtomSep.length_leBytes128 _
      rw [← hl16]
      repeat (refine Entails.trans (AtomSep.sepConj_mono (AtomSep.ptsTo_uninit_of_full _ _) ?_) (AtomSep.bupd_sepConj _ _); try exact AtomSep.ptsTo_uninit_of_full _ _)
    refine Reaches.bupd_left (Entails.trans (by sep_cancel; exact Entails.rfl)
      (Entails.trans (AtomSep.sepConj_mono hz_reclaim Entails.rfl) (AtomSep.bupd_frame_r _ _))) ?_
    -- 5. `+0xb6c0 .. +0xb7c0` (`step_reencU_ser10_poly`):
    refine reaches_frame
      (step_reencU_ser10_poly (u := u_i) rb7 (inPtr := sp + 0x5800#64) (outBase := sp + 0x6350#64)
        (by subst hrb7; rfl) (by subst hrb7; rfl) (by subst hrb7; rfl)
        (by subst hrb7; rfl) (by subst hrb7; rfl) (by subst hrb7; rfl) (by subst hrb7; rfl)
        fun rb8 hsp8 ⟨hx19_8, hx20_8, hx21_8, hx22_8, hx23_8, hx24_8, hx25_8, _, hx29_8⟩ => ?_)
      (by sep_cancel; try exact Entails.rfl)
    have hsp8' : rb8.sp = sp := hsp8.trans (by subst hrb7; rfl)
    have hx19_8' : rb8.x19 = sp + 0x5800#64 := hx19_8.trans (by subst hrb7; rfl)
    have hx20_8' : rb8.x20 = sp + 0x2ee0#64 := hx20_8.trans (by subst hrb7; rfl)
    have hx21_8' : rb8.x21 = (BitVec.ofNat 64 i + (BitVec.ofNat 64 i <<< 2)) <<< 6 := hx21_8.trans (by subst hrb7; rfl)
    have hx22_8' : rb8.x22 = BitVec.ofNat 64 (i + 1) := hx22_8.trans (by subst hrb7; rfl)
    have hx23_8' : rb8.x23 = sp + 0x6000#64 := hx23_8.trans (by subst hrb7; rfl)
    have hx24_8' : rb8.x24 = sp + 0x6350#64 := hx24_8
    have hx25_8' : rb8.x25 = sp + 0x46f0#64 := hx25_8.trans (by subst hrb7; rfl)
    have hx29_8' : rb8.x29 = _ := hx29_8.trans (by subst hrb7; rfl)
    -- Split `ptsTo (sp + 0x5800) .full (poly16ToBytes u_i)` into `take 8` + `drop 8` (`504` B), forget `drop 8`:
    have hu_split8 : ptsTo (sp + 0x5800#64) .full (poly16ToBytes u_i) =
        (ptsTo (sp + 0x5800#64) .full ((poly16ToBytes u_i).take 8) ∗
         ptsTo (sp + 0x5808#64) .full ((poly16ToBytes u_i).drop 8)) := by
      conv_lhs => rw [← List.take_append_drop 8 (poly16ToBytes u_i)]
      have ht8 : ((poly16ToBytes u_i).take 8).length = 8 := by simp [hu_len]
      have hd8 : ((poly16ToBytes u_i).drop 8).length = 504 := by simp [hu_len]
      rw [AtomSep.ptsTo_append (by rw [ht8, hd8]; decide), ht8, add_off_bv64 sp 0x5800 8 0x5808 rfl]
    rw [hu_split8]
    refine forget_ptsTo_len (addr := sp + 0x5808#64) (bs := (poly16ToBytes u_i).drop 8) (n := 504)
      (by simp [hu_len]) (by sep_cancel; try exact Entails.rfl) ?_
    have hm5808 : (ptsToUninit (sp + 0x5808#64) 504 ∗ ptsToUninit (sp + 0x5a00#64) 8) = ptsToUninit (sp + 0x5808#64) 512 := by
      symm; rw [show (512 : Nat) = 504 + 8 from rfl, AtomSep.ptsToUninit_add (by decide), add_off_bv64 sp 0x5808 504 0x5a00 rfl]
    -- 6. `+0xb7c0 .. +0xb7d4` + `memcpy(sp + 0x6210, sp + 0x6350, 320)`:
    refine with_decaps_subAtom (idx := 658) (start := 0xb7c0) (len := 0x0014) (endOff := 0xb7d4)
      segB7c0_sub rfl fun _ exit5 => ?_
    cases rb8; dsimp only at hsp8' hx19_8' hx20_8' hx21_8' hx22_8' hx23_8' hx24_8' hx25_8' hx29_8'
    have hsp8'' := hsp8'.symm; have hx29_8'' := hx29_8'.symm
    subst hsp8'' hx19_8' hx20_8' hx21_8' hx22_8' hx23_8' hx24_8' hx25_8' hx29_8''
    decaps_fast_steps to 0x0014
    refine exit5 _ _ (by sep_cancel; try exact Entails.rfl) ?_
    refine bind_regs_any (by sep_cancel; try exact Entails.rfl) fun rb9 hrb9 => ?_
    have hx0_9 : rb9.x0 = sp + 0x6210#64 := by subst hrb9; change (sp + 0x6000#64) + 528#64 = _; rw [BitVec.add_assoc]; rfl
    have hx1_9 : rb9.x1 = sp + 0x6350#64 := by subst hrb9; change (sp + 0x6000#64) + 848#64 = _; rw [BitVec.add_assoc]; rfl
    have hx2_9 : rb9.x2 = 320#64 := by subst hrb9; rfl
    have hsp9 : rb9.sp = sp := by subst hrb9; rfl
    refine reaches_frame
      (step_decaps_memcpy_uninit hpl .full (ser10PolyLocal u_i) (off := 0xb7d4) (nextOff := 0xb7d8)
        (rb := rb9) (cap := cap) (by decide) hrel_b7d4 rfl rfl rfl hw_b7d4 rfl
        (by rw [hsp9]; exact hsp_align) (by rw [hx2_9]; exact hser_len)
        (by rw [hx0_9, hx2_9]; exact decaps_sp_off_bnd hsp_bnd) (by rw [hx1_9, hx2_9]; exact decaps_sp_off_bnd hsp_bnd)
        fun rb10 hcs10 _ => ?_)
      (by rw [hsp9, hx0_9, hx1_9, hx2_9]; sep_cancel; try exact Entails.rfl)
    rw [hsp9, hx0_9, hx1_9]
    -- 7. `+0xb7d8 .. +0xb7e8` + `memcpy(sp + 0x46f0 + 320*i, sp + 0x6210, 320)`:
    refine with_decaps_subAtom (idx := 659) (start := 0xb7d8) (len := 0x0010) (endOff := 0xb7e8)
      segB7d8_sub rfl fun _ exit6 => ?_
    have hsp10 : rb10.sp = sp := hcs10.sp_eq.trans hsp9
    have hx21_10 : rb10.x21 = (BitVec.ofNat 64 i + (BitVec.ofNat 64 i <<< 2)) <<< 6 := hcs10.x21_eq.trans (by subst hrb9; rfl)
    have hx25_10 : rb10.x25 = sp + 0x46f0#64 := hcs10.x25_eq.trans (by subst hrb9; rfl)
    cases rb10; dsimp only at hsp10 hx21_10 hx25_10
    have hsp10' := hsp10.symm; subst hsp10' hx21_10 hx25_10
    decaps_fast_steps to 0x0010
    refine exit6 _ _ (by sep_cancel; try exact Entails.rfl) ?_
    refine bind_regs_any (by sep_cancel; try exact Entails.rfl) fun rb11 hrb11 => ?_
    have hx0_11 : rb11.x0 = sp + BitVec.ofNat 64 (0x46f0 + 320 * i) := by
      subst hrb11; change (sp + 0x46f0#64) + ((BitVec.ofNat 64 i + (BitVec.ofNat 64 i <<< 2)) <<< 6) = _
      rcases hi with rfl | rfl | rfl
      · exact BitVec.add_zero _
      · rw [BitVec.add_assoc]; rfl
      · rw [BitVec.add_assoc]; rfl
    have hx1_11 : rb11.x1 = sp + 0x6210#64 := by subst hrb11; change (sp + 0x6000#64) + 528#64 = _; rw [BitVec.add_assoc]; rfl
    have hx2_11 : rb11.x2 = 320#64 := by subst hrb11; rfl
    have hsp11 : rb11.sp = sp := by subst hrb11; rfl
    refine reaches_frame
      (step_decaps_memcpy_uninit hpl .full (ser10PolyLocal u_i) (off := 0xb7e8) (nextOff := 0xb7ec)
        (rb := rb11) (cap := cap) (by decide) hrel_b7e8 rfl rfl rfl hw_b7e8 rfl
        (by rw [hsp11]; exact hsp_align) (by rw [hx2_11]; exact hser_len)
        (by rw [hx0_11, hx2_11]; rcases hi with rfl | rfl | rfl <;> exact decaps_sp_off_bnd hsp_bnd)
        (by rw [hx1_11, hx2_11]; exact decaps_sp_off_bnd hsp_bnd)
        fun rb12 hcs12 _ => ?_)
      (by rw [hsp11, hx0_11, hx1_11, hx2_11]; sep_cancel; try exact Entails.rfl)
    rw [hsp11, hx0_11, hx1_11]
    refine forget_ptsTo_len (addr := sp + 0x6210#64) (bs := ser10PolyLocal u_i) (n := 320) hser_len (by sep_cancel; try exact Entails.rfl) ?_
    refine forget_ptsTo_len (addr := sp + 0x6350#64) (bs := ser10PolyLocal u_i) (n := 320) hser_len (by sep_cancel; try exact Entails.rfl) ?_
    -- 8. `+0xb7ec .. +0xb7f4` (`cmp x22, #3; b.ne +0xb604`):
    have hsp12 : rb12.sp = sp := hcs12.sp_eq.trans hsp11
    have hx19_12 : rb12.x19 = sp + 0x5800#64 := hcs12.x19_eq.trans (by subst hrb11; exact hcs10.x19_eq.trans (by subst hrb9; rfl))
    have hx20_12 : rb12.x20 = sp + 0x2ee0#64 := hcs12.x20_eq.trans (by subst hrb11; exact hcs10.x20_eq.trans (by subst hrb9; rfl))
    have hx22_12 : rb12.x22 = BitVec.ofNat 64 (i + 1) := hcs12.x22_eq.trans (by subst hrb11; exact hcs10.x22_eq.trans (by subst hrb9; rfl))
    have hx23_12 : rb12.x23 = sp + 0x6000#64 := hcs12.x23_eq.trans (by subst hrb11; exact hcs10.x23_eq.trans (by subst hrb9; rfl))
    have hx24_12 : rb12.x24 = sp + 0x6350#64 := hcs12.x24_eq.trans (by subst hrb11; exact hcs10.x24_eq.trans (by subst hrb9; rfl))
    have hx25_12 : rb12.x25 = sp + 0x46f0#64 := hcs12.x25_eq.trans (by subst hrb11; rfl)
    have hx29_12 : rb12.x29 = _ := hcs12.x29_eq.trans (by subst hrb11; exact hcs10.x29_eq.trans (by subst hrb9; rfl))
    refine Decaps768Defs.reaches_with_subCtx segB7ec_ctx ?_
    cases rb12; dsimp only at hsp12 hx19_12 hx20_12 hx22_12 hx23_12 hx24_12 hx25_12 hx29_12
    have hsp12' := hsp12.symm; have hx29_12' := hx29_12.symm
    subst hsp12' hx19_12 hx20_12 hx22_12 hx23_12 hx24_12 hx25_12 hx29_12'
    set pl7 := shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7ec)
    have hpc7 : pl7.atomAddr (subAtom 660 segB7ecBytes).id =
        pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7ec := rfl
    rw [show pl.atomAddr decapsulateNeonAtom.id + 0xb7ec#64 =
        pl7.atomAddr (subAtom 660 segB7ecBytes).id + 0#64 by rw [hpc7, BitVec.add_zero]]
    clear_value pl7
    decaps_fast_steps to 0x0004
    sym_branch hbrEnd
    · have hi_lt2 : i < 2 := by
        rcases hi with rfl | rfl | rfl
        · decide
        · decide
        · nomatch hbrEnd
      simp only [hi_lt2, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show pl7.atomAddr (subAtom 660 segB7ecBytes).id - 488#64 =
        pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb604 by
          rw [hpc7, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
      refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rbOut hrbOut => ?_
      refine Reaches.mono_pre ?_
        (hcont rbOut (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
          (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl))
      dsimp only [compCstSlots]; sep_rw [hm6000]; sep_rw [hm5808]; sep_cancel
    · have hi_eq2 : i = 2 := by
        rcases hi with rfl | rfl | rfl
        · nomatch hbrEnd
        · nomatch hbrEnd
        · rfl
      subst hi_eq2; simp only [Nat.lt_irrefl, ↓reduceIte] at hcont
      refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
      rw [show pl7.atomAddr (subAtom 660 segB7ecBytes).id + 8#64 =
        pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xb7f4 by
          rw [hpc7, BitVec.add_assoc]; rfl]
      refine bind_regs_any (by sep_cancel; exact Entails.rfl) fun rbOut hrbOut => ?_
      refine Reaches.mono_pre ?_
        (hcont rbOut (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
          (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl))
      dsimp only [compCstSlots]; sep_rw [hm6000]; sep_rw [hm5808]; sep_cancel

end SerOuterIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUSer
