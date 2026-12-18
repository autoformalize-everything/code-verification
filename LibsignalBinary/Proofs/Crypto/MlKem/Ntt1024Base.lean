/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public meta import ProofLib

/-!
# Kyber-1024 Sub-Atom Slicing, Stack Slots, & Base AdvSIMD Bridges (`Ntt1024Base`)

Provides `O(1)` relocation-free sub-atom slicing (`subAtom`, `shiftPl`, `slice_atom_bytes%`,
`codeAtomLoaded_subslice_noRelocs`), `step_seg_pure`, stack-slot array framing helpers, and
arithmetic/bitwise/64-bit `AtomSep.evalPureInstr?` bridges into `Poly.SimdOps` and `SimdEval`
for Round-3 Kyber-1024 (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails Reaches regsOwn MachineRegs SimdRegs ptsTo ptsToUninit emp)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 lane64 pack16x8 pack8x16 pack4x32 pack2x64 dup8x16
  lane16_pack8x16 lane32_pack4x32 lane64_pack2x64 ext_lane16 ext_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSqdmulh4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdSqdmulh8h lane32_simdSqdmulh4s
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  simdAdd2d
  getLsbD_0xffff_128 getLsbD_0xffffffff_128
  zipSimdLanes_add_2d
  evalSimdThreeSamePure?_mul_8h evalSimdThreeSamePure?_mla_8h
  evalSimdThreeSamePure?_bit_16b
)

/-! ## 1. Kyber-1024 Atom Aliases & Cached Byte Lengths -/

abbrev kyberEncapsAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11encapsulateAtom
abbrev kyberEncapsNeonAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
abbrev kyberDecapsAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem9mlkem10245kyber11decapsulateAtom
abbrev kyberDecapsNeonAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
#derive_code_word_tree kyberDecapsNeonAtom
abbrev zetaAtom :=
  lanon_20fd3809e27370e8d94213001821c248_0Atom
theorem kyberEncapsNeonAtom_bytes_len : kyberEncapsNeonAtom.bytes.length = 44356 := by decide +kernel
theorem kyberDecapsNeonAtom_bytes_len : kyberDecapsNeonAtom.bytes.length = 59184 := by decide +kernel

/-! ## 2. Relocation-Free Sub-Atom Slicing & Single-Step Pure Combinator -/

@[expose] def subAtom (idx : Nat) (bs : List (BitVec 8)) : AtomSep.ObjLink.CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := idx }, align := 4, bytes := bs, relocs := [] }

@[expose] def shiftPl (pl : LinkPlacement) (base : BitVec 64) : LinkPlacement :=
  { pl with atomAddr := fun _ => base }

private theorem getD_take_of_lt {α : Type} (xs : List α) (len k : Nat) (d : α) (hk : k < len) :
    (xs.take len).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private theorem word32_slice_eq (block : List (BitVec 8)) (off len sub : Nat)
    (hbnd : sub + 4 ≤ len) :
    word32OfBytesLE ((block.drop off).take len) sub = word32OfBytesLE block (off + sub) := by
  unfold word32OfBytesLE
  rw [getD_take_of_lt _ len (sub + 3) 0#8 (by omega),
      getD_take_of_lt _ len (sub + 2) 0#8 (by omega),
      getD_take_of_lt _ len (sub + 1) 0#8 (by omega),
      getD_take_of_lt _ len sub 0#8 (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem realizesWords_empty_relocs (idx : Nat) (bs : List (BitVec 8))
    (pl : LinkPlacement) (base : BitVec 64) (k : Nat) :
    ∀ (off : Nat) (restA restS : List (BitVec 8)),
      (∀ j < k, word32OfBytesLE restS (4 * j) = word32OfBytesLE restA (4 * j)) →
      AtomSep.ObjLink.codeAtomRealizesWords (subAtom idx bs) pl base k off restA restS = true := by
  match k with
  | 0 => intros; rfl
  | 1 =>
    intro off restA restS h
    have h0 : word32OfBytesLE restS 0 = word32OfBytesLE restA 0 := h 0 (by omega)
    unfold AtomSep.ObjLink.codeAtomRealizesWords
    simp [subAtom, AtomSep.ObjLink.relocSiteAt, h0]
  | k' + 2 =>
    intro off restA restS h
    have h0 : word32OfBytesLE restS 0 = word32OfBytesLE restA 0 := h 0 (by omega)
    have hrec := realizesWords_empty_relocs idx bs pl base (k' + 1) (off + 4)
      (restA.drop 4) (restS.drop 4) fun j hj => by
        rw [AtomSep.ObjLink.word32OfBytesLE_drop, AtomSep.ObjLink.word32OfBytesLE_drop]
        have hj1 := h (j + 1) (by omega)
        simpa [Nat.mul_add, Nat.add_comm 4] using hj1
    unfold AtomSep.ObjLink.codeAtomRealizesWords
    have hrel_empty : (subAtom idx bs).relocs = [] := rfl
    simp [AtomSep.ObjLink.relaxableAdrpAddAt, AtomSep.ObjLink.relaxableGotPairAt,
      AtomSep.ObjLink.relaxableTlsIePairAt, AtomSep.ObjLink.relocSiteAt, hrel_empty, h0, hrec]
termination_by k

private theorem relocSiteAt_none_outside {relocs : List AtomSep.ObjLink.RelocSite}
    {start len off : Nat}
    (hall : relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true)
    (hlo : start ≤ off) (hhi : off < start + len) :
    AtomSep.ObjLink.relocSiteAt relocs off = none := by
  unfold AtomSep.ObjLink.relocSiteAt
  rw [List.find?_eq_none]
  intro r hr
  rw [List.all_eq_true] at hall
  have hout : r.offset < start ∨ start + len ≤ r.offset := of_decide_eq_true (hall r hr)
  simp only [beq_iff_eq]
  omega

theorem codeAtomLoaded_subslice_noRelocs {atom : AtomSep.ObjLink.CodeAtom}
    {pl : LinkPlacement} {idx totalLen : Nat} {bs : List (BitVec 8)} {start len : Nat}
    (halen : atom.bytes.length = totalLen)
    (hbs : bs = (atom.bytes.drop start).take len)
    (hlen4 : len % 4 = 0 := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hbnd : start + len ≤ totalLen := by decide)
    (hrel : atom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    CodeAtomLoaded atom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) := by
  have hbnd' : start + len ≤ atom.bytes.length := halen ▸ hbnd
  unfold CodeAtomLoaded
  apply AtomSep.sepExists_elim
  intro slice
  apply AtomSep.pure_sepConj_elim_left
  intro hreal
  have hb := AtomSep.ObjLink.codeAtomRealizesSlice_bounds hreal
  have hbs_len : bs.length = len := by
    rw [hbs, List.length_take, List.length_drop]; omega
  let subSlice := (slice.drop start).take len
  have hsub_len : subSlice.length = len := by
    dsimp [subSlice]; rw [List.length_take, List.length_drop]; omega
  apply AtomSep.Entails.trans
    (AtomSep.ObjLink.codeAt_subslice (off := start) (len := len) (by omega) (by omega))
  refine AtomSep.Entails.trans ?_
    (AtomSep.sepExists_intro
      (Φ := fun s => AtomSep.pure (AtomSep.ObjLink.codeAtomRealizesSlice (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)) s = true) ∗
        AtomSep.codeAt ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id) s) subSlice)
  refine AtomSep.pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold AtomSep.ObjLink.codeAtomRealizesSlice
  have hbase_al : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat % 4 = 0 :=
    AtomSep.ObjLink.atomOffset_align4 hb.2.2.1 hstart4 halign
  have hwords :
      AtomSep.ObjLink.codeAtomRealizesWords (subAtom idx bs)
        (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start))
        (pl.atomAddr atom.id + BitVec.ofNat 64 start) (len / 4) 0 bs subSlice = true := by
    apply realizesWords_empty_relocs
    intro j hj
    have hj4 : 4 * j + 4 ≤ len := by omega
    have h1 : word32OfBytesLE subSlice (4 * j) = word32OfBytesLE slice (start + 4 * j) :=
      word32_slice_eq slice start len (4 * j) hj4
    have h2 : word32OfBytesLE bs (4 * j) = word32OfBytesLE atom.bytes (start + 4 * j) := by
      rw [hbs]; exact word32_slice_eq atom.bytes start len (4 * j) hj4
    have hnone := relocSiteAt_none_outside hrel (off := start + 4 * j) (by omega) (by omega)
    have h3 := AtomSep.ObjLink.codeAtomRealizesSlice_noReloc hreal (by omega) (by omega) hnone
    rw [h1, h2, h3]
  have hb48 : (pl.atomAddr atom.id + BitVec.ofNat 64 start).toNat + len ≤ 2 ^ 48 := by
    rw [BitVec.toNat_add_of_lt]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := hb.2.2.2.1; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := hb.2.2.2.1; omega
  have haddr : (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id = pl.atomAddr atom.id + BitVec.ofNat 64 start := rfl
  have hal_sub : (subAtom idx bs).align.max 4 = 4 := rfl
  have hbytes_sub : (subAtom idx bs).bytes = bs := rfl
  have hrel_sub : (subAtom idx bs).relocs = [] := rfl
  rw [haddr, hal_sub, hbytes_sub, hrel_sub, hbs_len, hsub_len]
  simp only [hlen4, hbase_al, hb48, hwords, List.all_nil, beq_self_eq_true, decide_true, Bool.true_and]

theorem step_seg_pure {onExit : ProcessOutcome → Prop} {R : SepProp}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {inst : Instr} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len)
    (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0)
    (hoff_bnd : off + 4 ≤ len)
    (hoff4 : off + 4 = off4)
    (hw : word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some inst)
    (heval : AtomSep.evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb'))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ R) post := by
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by
    rw [hnorel]; rfl
  have hdec' : Arm64.decode (word32OfBytesLE atom.bytes off) = some inst := by
    rw [hw]; exact hdec
  refine AtomSep.ObjLink.step_atom_pure_noReloc (Entails.refl _) hoff_al
    (by omega) hrel_none hal_atom hdec' heval ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]
  exact hcont

/-! ## 3. Stack-Slot & Byte-Slice Framing Helpers -/

@[expose] def uninitSlots (base : BitVec 64) (startOff stride : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsToUninit (base + BitVec.ofNat 64 startOff) stride ∗
      uninitSlots base (startOff + stride) stride n

theorem ptsToUninit_eq_uninitSlots (base : BitVec 64) (startOff stride n : Nat)
    (hbnd : startOff + stride * n ≤ 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 startOff) (stride * n) =
      uninitSlots base startOff stride n := by
  induction n generalizing startOff with
  | zero => simp [uninitSlots]
  | succ k ih =>
    have hmul : stride * (k + 1) = stride + stride * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul] at hbnd ⊢
    rw [AtomSep.ptsToUninit_add (by omega)]
    have hadd : (base + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 stride =
        base + BitVec.ofNat 64 (startOff + stride) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ih (startOff + stride) (by omega)]
    rfl

@[expose] def sliceSlots (base : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (startOff stride : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq (AtomSep.Pure.readSlice bs startOff stride) ∗
      sliceSlots base dq bs (startOff + stride) stride n

theorem sliceSlots_eq_ptsTo (base : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (startOff stride n : Nat)
    (hlen : startOff + stride * n ≤ bs.length) (hbnd64 : bs.length ≤ 2 ^ 64) :
    sliceSlots base dq bs startOff stride n =
      ptsTo (base + BitVec.ofNat 64 startOff) dq (AtomSep.Pure.readSlice bs startOff (stride * n)) := by
  induction n generalizing startOff with
  | zero => simp [sliceSlots, AtomSep.Pure.readSlice]
  | succ k ih =>
    have hmul : stride * (k + 1) = stride + stride * k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [hmul] at hlen
    dsimp only [sliceSlots]
    rw [ih (startOff + stride) (by omega)]
    have hlen1 : (AtomSep.Pure.readSlice bs startOff stride).length = stride :=
      AtomSep.Pure.readSlice_length (by omega)
    have hlen2 : (AtomSep.Pure.readSlice bs (startOff + stride) (stride * k)).length = stride * k :=
      AtomSep.Pure.readSlice_length (by omega)
    have hadd : base + BitVec.ofNat 64 (startOff + stride) =
        (base + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 (AtomSep.Pure.readSlice bs startOff stride).length := by
      rw [hlen1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, ← AtomSep.ptsTo_append (by rw [hlen1, hlen2]; omega)]
    congr 1
    dsimp only [AtomSep.Pure.readSlice]
    rw [hmul]
    have h1 : ((bs.drop startOff).take (stride + stride * k)).take stride =
        (bs.drop startOff).take stride := by
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : ((bs.drop startOff).take (stride + stride * k)).drop stride =
        (bs.drop (startOff + stride)).take (stride * k) := by
      rw [List.drop_take, List.drop_drop, Nat.add_sub_cancel_left]
    calc (bs.drop startOff).take stride ++ (bs.drop (startOff + stride)).take (stride * k)
        = ((bs.drop startOff).take (stride + stride * k)).take stride ++
            ((bs.drop startOff).take (stride + stride * k)).drop stride := by rw [h1, h2]
      _ = (bs.drop startOff).take (stride + stride * k) := List.take_append_drop _ _

/-! ## 4. Extended `4S` / `2D` / `16B` AdvSIMD Primitives & `@[simp]` Lane Lemmas -/

@[expose] def simdAdd4s (vn vm : BitVec 128) : BitVec 128 :=
  pack4x32 fun i => lane32 vn i + lane32 vm i
@[expose] def simdShl4s (vn : BitVec 128) (shift : Nat) : BitVec 128 :=
  pack4x32 fun i => lane32 vn i <<< shift
@[expose] def simdUshr4s (vn : BitVec 128) (shift : Nat) : BitVec 128 :=
  pack4x32 fun i => lane32 vn i >>> shift
@[expose] def simdRev64_4s (vn : BitVec 128) : BitVec 128 :=
  pack4x32 fun i => lane32 vn ⟨(i.val / 2) * 2 + (1 - i.val % 2), by omega⟩
@[expose] def simdUzp1_4s (vn vm : BitVec 128) : BitVec 128 :=
  pack4x32 fun i =>
    if _ : i.val < 2 then lane32 vn ⟨2 * i.val, by omega⟩
    else lane32 vm ⟨2 * (i.val - 2), by omega⟩
@[expose] def simdZip1_2d (vn vm : BitVec 128) : BitVec 128 :=
  pack2x64 fun i => if i.val = 0 then lane64 vn 0 else lane64 vm 0
@[expose] def simdZip2_2d (vn vm : BitVec 128) : BitVec 128 :=
  pack2x64 fun i => if i.val = 0 then lane64 vn 1 else lane64 vm 1
@[expose] def dup4x32 (x : BitVec 32) : BitVec 128 :=
  pack4x32 fun _ => x
@[expose] def dup2x64 (x : BitVec 64) : BitVec 128 :=
  pack2x64 fun _ => x
@[expose] def simdIns8 (vd : BitVec 128) (dstIdx : Nat) (val8 : BitVec 8) : BitVec 128 :=
  pack16x8 fun i => if i.val = dstIdx then val8 else lane8 vd i
@[expose] def simdIns16 (vd : BitVec 128) (dstIdx : Nat) (val16 : BitVec 16) : BitVec 128 :=
  pack8x16 fun i => if i.val = dstIdx then val16 else lane16 vd i
@[expose] def simdIns32 (vd : BitVec 128) (dstIdx : Nat) (val32 : BitVec 32) : BitVec 128 :=
  pack4x32 fun i => if i.val = dstIdx then val32 else lane32 vd i
@[expose] def simdIns64 (vd : BitVec 128) (dstIdx : Nat) (val64 : BitVec 64) : BitVec 128 :=
  pack2x64 fun i => if i.val = dstIdx then val64 else lane64 vd i
@[expose] def simdTbl2_16b (t0 t1 idxV : BitVec 128) : BitVec 128 :=
  pack16x8 fun i =>
    let k := (lane8 idxV i).toNat
    if hk1 : k < 16 then lane8 t0 ⟨k, hk1⟩
    else if hk2 : k - 16 < 16 then lane8 t1 ⟨k - 16, hk2⟩
    else 0#8
@[expose] def simdAddhn4h (vn vm : BitVec 128) : BitVec 128 :=
  pack8x16 fun i =>
    if h : i.val < 4 then ((lane32 vn ⟨i.val, h⟩ + lane32 vm ⟨i.val, h⟩) >>> 16).truncate 16
    else 0#16
@[expose] def simdAddhn2_8h (vd vn vm : BitVec 128) : BitVec 128 :=
  pack8x16 fun i =>
    if _ : i.val < 4 then lane16 vd i
    else ((lane32 vn ⟨i.val - 4, by omega⟩ + lane32 vm ⟨i.val - 4, by omega⟩) >>> 16).truncate 16
@[expose] def simdUmlal4s (q : Bool) (vd vn vm : BitVec 128) : BitVec 128 :=
  pack4x32 fun i =>
    let idx : Fin 8 := if q then ⟨4 + i.val, by omega⟩ else ⟨i.val, by omega⟩
    lane32 vd i + (lane16 vn idx).zeroExtend 32 * (lane16 vm idx).zeroExtend 32
@[expose] def simdBsl16b (vd vn vm : BitVec 128) : BitVec 128 :=
  ((vn ^^^ vm) &&& vd) ^^^ vm
@[expose] def simdBit16b (vd vn vm : BitVec 128) : BitVec 128 :=
  vd ^^^ ((vd ^^^ vn) &&& vm)
@[expose] def simdFneg2d (vn : BitVec 128) : BitVec 128 :=
  pack2x64 fun i => lane64 vn i ^^^ (1#64 <<< 63)

@[simp] theorem lane32_simdAdd4s (vn vm : BitVec 128) (i : Fin 4) :
    lane32 (simdAdd4s vn vm) i = lane32 vn i + lane32 vm i := by simp [simdAdd4s]
@[simp] theorem lane32_simdShl4s (vn : BitVec 128) (shift : Nat) (i : Fin 4) :
    lane32 (simdShl4s vn shift) i = lane32 vn i <<< shift := by simp [simdShl4s]
@[simp] theorem lane32_simdUshr4s (vn : BitVec 128) (shift : Nat) (i : Fin 4) :
    lane32 (simdUshr4s vn shift) i = lane32 vn i >>> shift := by simp [simdUshr4s]
@[simp] theorem lane32_simdRev64_4s (vn : BitVec 128) (i : Fin 4) :
    lane32 (simdRev64_4s vn) i = lane32 vn ⟨(i.val / 2) * 2 + (1 - i.val % 2), by omega⟩ := by
  simp [simdRev64_4s]
@[simp] theorem lane32_simdUzp1_4s (vn vm : BitVec 128) (i : Fin 4) :
    lane32 (simdUzp1_4s vn vm) i =
      if _ : i.val < 2 then lane32 vn ⟨2 * i.val, by omega⟩
      else lane32 vm ⟨2 * (i.val - 2), by omega⟩ := by simp [simdUzp1_4s]
@[simp] theorem lane64_simdZip1_2d (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (simdZip1_2d vn vm) i = if i.val = 0 then lane64 vn 0 else lane64 vm 0 := by
  simp [simdZip1_2d]
@[simp] theorem lane64_simdZip2_2d (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (simdZip2_2d vn vm) i = if i.val = 0 then lane64 vn 1 else lane64 vm 1 := by
  simp [simdZip2_2d]
@[simp] theorem lane32_dup4x32 (x : BitVec 32) (i : Fin 4) :
    lane32 (dup4x32 x) i = x := by simp [dup4x32]
@[simp] theorem lane64_dup2x64 (x : BitVec 64) (i : Fin 2) :
    lane64 (dup2x64 x) i = x := by simp [dup2x64]
@[simp] theorem lane16_simdIns16 (vd : BitVec 128) (dstIdx : Nat) (val16 : BitVec 16) (i : Fin 8) :
    lane16 (simdIns16 vd dstIdx val16) i = if i.val = dstIdx then val16 else lane16 vd i := by
  simp [simdIns16]
@[simp] theorem lane32_simdIns32 (vd : BitVec 128) (dstIdx : Nat) (val32 : BitVec 32) (i : Fin 4) :
    lane32 (simdIns32 vd dstIdx val32) i = if i.val = dstIdx then val32 else lane32 vd i := by
  simp [simdIns32]
@[simp] theorem lane64_simdIns64 (vd : BitVec 128) (dstIdx : Nat) (val64 : BitVec 64) (i : Fin 2) :
    lane64 (simdIns64 vd dstIdx val64) i = if i.val = dstIdx then val64 else lane64 vd i := by
  simp [simdIns64]
@[simp] theorem lane16_simdAddhn4h (vn vm : BitVec 128) (i : Fin 8) :
    lane16 (simdAddhn4h vn vm) i =
      if h : i.val < 4 then ((lane32 vn ⟨i.val, h⟩ + lane32 vm ⟨i.val, h⟩) >>> 16).truncate 16
      else 0#16 := by simp [simdAddhn4h]
@[simp] theorem lane16_simdAddhn2_8h (vd vn vm : BitVec 128) (i : Fin 8) :
    lane16 (simdAddhn2_8h vd vn vm) i =
      if _ : i.val < 4 then lane16 vd i
      else ((lane32 vn ⟨i.val - 4, by omega⟩ + lane32 vm ⟨i.val - 4, by omega⟩) >>> 16).truncate 16 := by
  simp [simdAddhn2_8h]
@[simp] theorem lane32_simdUmlal4s (q : Bool) (vd vn vm : BitVec 128) (i : Fin 4) :
    lane32 (simdUmlal4s q vd vn vm) i =
      let idx : Fin 8 := if q then ⟨4 + i.val, by omega⟩ else ⟨i.val, by omega⟩
      lane32 vd i + (lane16 vn idx).zeroExtend 32 * (lane16 vm idx).zeroExtend 32 := by
  simp [simdUmlal4s]
@[simp] theorem lane64_simdFneg2d (vn : BitVec 128) (i : Fin 2) :
    lane64 (simdFneg2d vn) i = lane64 vn i ^^^ (1#64 <<< 63) := by simp [simdFneg2d]

def sqdmulhSatFlags (size : BitVec 2) (vn vm : BitVec 128) : BitVec 32 :=
  (evalSimdThreeSameExtSatFlags true false size 22#5 vn vm).getD 0#32

/-! ## 5. Universal Lane-Fold Bridges -/

theorem pure_lane8_eq (v : BitVec 128) (i : Fin 16) :
    AtomSep.Pure.lane8 v i.val = lane8 v i := by
  rw [AtomSep.Pure.lane8_eq_extractLsb', lane8, Nat.mul_comm]
theorem pure_lane16_eq (v : BitVec 128) (i : Fin 8) :
    AtomSep.Pure.lane16 v i.val = lane16 v i := by
  rw [AtomSep.Pure.lane16_eq_extractLsb', lane16, Nat.mul_comm]
theorem pure_lane32_eq (v : BitVec 128) (i : Fin 4) :
    AtomSep.Pure.lane32 v i.val = lane32 v i := by
  rw [AtomSep.Pure.lane32_eq_extractLsb', lane32, Nat.mul_comm]
theorem pure_lane64_eq (v : BitVec 128) (i : Fin 2) :
    AtomSep.Pure.lane64 v i.val = lane64 v i := by
  rw [AtomSep.Pure.lane64_eq_extractLsb', lane64, Nat.mul_comm]
theorem mask16_getLsbD (k : Nat) : (0xffff#128).getLsbD k = decide (k < 16) :=
  getLsbD_0xffff_128 k
theorem mask32_getLsbD (k : Nat) : (0xffffffff#128).getLsbD k = decide (k < 32) :=
  getLsbD_0xffffffff_128 k

private theorem lane16_orr_shift (acc x : BitVec 128) (j : Nat) (i : Fin 8) :
    lane16 (acc ||| ((x &&& 0xffff#128) <<< (j * 16))) i =
      if i.val = j then lane16 acc i ||| x.setWidth 16 else lane16 acc i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane16, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 16 * i.val + k < 128 by omega,
    BitVec.getLsbD_and, mask16_getLsbD]
  by_cases hij : i.val = j
  · subst hij
    simp only [↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', hk, decide_true,
      Bool.true_and, BitVec.getLsbD_setWidth]
    have hge : ¬ (16 * i.val + k < i.val * 16) := by omega
    have hsub : 16 * i.val + k - i.val * 16 = k := by omega
    simp [hge, hsub, hk]
  · simp only [hij, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    by_cases hlt : i.val < j
    · simp [show 16 * i.val + k < j * 16 by omega]
    · simp [show ¬ (16 * i.val + k < j * 16) by omega,
            show ¬ (16 * i.val + k - j * 16 < 16) by omega]

private theorem lane32_orr_shift (acc x : BitVec 128) (j : Nat) (i : Fin 4) :
    lane32 (acc ||| ((x &&& 0xffffffff#128) <<< (j * 32))) i =
      if i.val = j then lane32 acc i ||| x.setWidth 32 else lane32 acc i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [lane32, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 32 * i.val + k < 128 by omega,
    BitVec.getLsbD_and, mask32_getLsbD]
  by_cases hij : i.val = j
  · subst hij
    simp only [↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', hk, decide_true,
      Bool.true_and, BitVec.getLsbD_setWidth]
    have hge : ¬ (32 * i.val + k < i.val * 32) := by omega
    have hsub : 32 * i.val + k - i.val * 32 = k := by omega
    simp [hge, hsub, hk]
  · simp only [hij, ↓reduceIte, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
    by_cases hlt : i.val < j
    · simp [show 32 * i.val + k < j * 32 by omega]
    · simp [show ¬ (32 * i.val + k < j * 32) by omega,
            show ¬ (32 * i.val + k - j * 32 < 32) by omega]

theorem lane16_foldl8 (g : Nat → BitVec 128) (i : Fin 8) :
    lane16 ((List.range 8).foldl
      (fun acc j => acc ||| (((g j) &&& 0xffff#128) <<< (j * 16))) 0#128) i =
      (g i.val).setWidth 16 := by
  have hgen : ∀ n : Nat,
      lane16 ((List.range n).foldl
        (fun acc j => acc ||| (((g j) &&& 0xffff#128) <<< (j * 16))) 0#128) i =
        if i.val < n then (g i.val).setWidth 16 else 0#16 := by
    intro n; induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane16, hk]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          lane16_orr_shift, ih]
      by_cases him : i.val = m
      · subst him
        simp only [↓reduceIte, Nat.not_lt.mpr (Nat.le_refl _), Nat.lt_succ_self, BitVec.zero_or]
      · by_cases hlt : i.val < m
        · simp [him, hlt, show i.val < m + 1 by omega]
        · simp [him, hlt, show ¬ (i.val < m + 1) by omega]
  simpa [i.isLt] using hgen 8

theorem lane32_foldl4 (g : Nat → BitVec 128) (i : Fin 4) :
    lane32 ((List.range 4).foldl
      (fun acc j => acc ||| (((g j) &&& 0xffffffff#128) <<< (j * 32))) 0#128) i =
      (g i.val).setWidth 32 := by
  have hgen : ∀ n : Nat,
      lane32 ((List.range n).foldl
        (fun acc j => acc ||| (((g j) &&& 0xffffffff#128) <<< (j * 32))) 0#128) i =
        if i.val < n then (g i.val).setWidth 32 else 0#32 := by
    intro n; induction n with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [lane32, hk]
    | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          lane32_orr_shift, ih]
      by_cases him : i.val = m
      · subst him
        simp only [↓reduceIte, Nat.not_lt.mpr (Nat.le_refl _), Nat.lt_succ_self, BitVec.zero_or]
      · by_cases hlt : i.val < m
        · simp [him, hlt, show i.val < m + 1 by omega]
        · simp [him, hlt, show ¬ (i.val < m + 1) by omega]
  simpa [i.isLt] using hgen 4

theorem shr_and16_eq_zext (v : BitVec 128) (i : Fin 8) :
    ((v >>> (i.val * 16)) &&& 0xffff#128) = (lane16 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask16_getLsbD,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    lane16, BitVec.getLsbD_extractLsb']
  by_cases h16 : k < 16 <;> simp [h16, Nat.mul_comm]

theorem shr_and32_eq_zext (v : BitVec 128) (i : Fin 4) :
    ((v >>> (i.val * 32)) &&& 0xffffffff#128) = (lane32 v i).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask32_getLsbD,
    BitVec.zeroExtend, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    lane32, BitVec.getLsbD_extractLsb']
  by_cases h32 : k < 32 <;> simp [h32, Nat.mul_comm]

theorem lane16_zipSimdLanes (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) (i : Fin 8) :
    lane16 (zipSimdLanes true 16 vn vm f) i =
      (f ((lane16 vn i).zeroExtend 128) ((lane16 vm i).zeroExtend 128)).setWidth 16 := by
  have hfold : zipSimdLanes true 16 vn vm f =
      (List.range 8).foldl (fun acc j =>
        acc ||| (((f ((vn >>> (j * 16)) &&& 0xffff#128)
                     ((vm >>> (j * 16)) &&& 0xffff#128)) &&& 0xffff#128) <<< (j * 16))) 0#128 := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, lane16_foldl8, shr_and16_eq_zext, shr_and16_eq_zext]

theorem lane16_mapSimdLanes (vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) (i : Fin 8) :
    lane16 (mapSimdLanes true 16 vn f) i = (f ((lane16 vn i).zeroExtend 128)).setWidth 16 := by
  have hfold : mapSimdLanes true 16 vn f =
      (List.range 8).foldl (fun acc j =>
        acc ||| (((f ((vn >>> (j * 16)) &&& 0xffff#128)) &&& 0xffff#128) <<< (j * 16))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, lane16_foldl8, shr_and16_eq_zext]

theorem lane32_zipSimdLanes (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) (i : Fin 4) :
    lane32 (zipSimdLanes true 32 vn vm f) i =
      (f ((lane32 vn i).zeroExtend 128) ((lane32 vm i).zeroExtend 128)).setWidth 32 := by
  have hfold : zipSimdLanes true 32 vn vm f =
      (List.range 4).foldl (fun acc j =>
        acc ||| (((f ((vn >>> (j * 32)) &&& 0xffffffff#128)
                     ((vm >>> (j * 32)) &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< (j * 32))) 0#128 := by
    dsimp only [zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, lane32_foldl4, shr_and32_eq_zext, shr_and32_eq_zext]

theorem lane32_mapSimdLanes (vn : BitVec 128)
    (f : BitVec 128 → BitVec 128) (i : Fin 4) :
    lane32 (mapSimdLanes true 32 vn f) i = (f ((lane32 vn i).zeroExtend 128)).setWidth 32 := by
  have hfold : mapSimdLanes true 32 vn f =
      (List.range 4).foldl (fun acc j =>
        acc ||| (((f ((vn >>> (j * 32)) &&& 0xffffffff#128)) &&& 0xffffffff#128) <<< (j * 32))) 0#128 := by
    dsimp only [mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hfold, lane32_foldl4, shr_and32_eq_zext]

theorem simdLaneSInt16_zext (x : BitVec 16) :
    simdLaneSInt 16 (x.zeroExtend 128) = x.toInt := by
  dsimp only [simdLaneSInt, simdLaneUInt]
  have hand : (x.zeroExtend 128 &&& ((1#128 <<< 16) - 1#128)) = x.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask16_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk16 : k < 16
    · simp [hk16]
    · simp [hk16, BitVec.getLsbD_of_ge x k (by omega)]
  have hbit : (x.zeroExtend 128).getLsbD 15 = x.msb := by
    simp [BitVec.msb_eq_getLsbD_last, BitVec.zeroExtend]
  rw [hand, hbit, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  simp only [BitVec.toInt_eq_msb_cond]
  cases x.msb <;> simp

theorem simdLaneUInt16_zext (x : BitVec 16) :
    simdLaneUInt 16 (x.zeroExtend 128) = (x.toNat : Int) := by
  dsimp only [simdLaneUInt]
  have hand : (x.zeroExtend 128 &&& ((1#128 <<< 16) - 1#128)) = x.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 16) - 1#128) = 0xffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask16_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk16 : k < 16
    · simp [hk16]
    · simp [hk16, BitVec.getLsbD_of_ge x k (by omega)]
  rw [hand, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]; rfl

theorem simdLaneUInt32_zext (x : BitVec 32) :
    simdLaneUInt 32 (x.zeroExtend 128) = (x.toNat : Int) := by
  dsimp only [simdLaneUInt]
  have hand : (x.zeroExtend 128 &&& ((1#128 <<< 32) - 1#128)) = x.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [show ((1#128 <<< 32) - 1#128) = 0xffffffff#128 from rfl]
    simp only [BitVec.getLsbD_and, mask32_getLsbD, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      hk, decide_true, Bool.true_and]
    by_cases hk32 : k < 32
    · simp [hk32]
    · simp [hk32, BitVec.getLsbD_of_ge x k (by omega)]
  rw [hand, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]; rfl

/-! ## 6. Core Arithmetic, Bitwise, and `2D` `AtomSep.evalPureInstr?` Bridges -/

private theorem setWidth16_add_zext (a b : BitVec 16) :
    (a.zeroExtend 128 + b.zeroExtend 128).setWidth 16 = a + b := by
  apply BitVec.eq_of_toNat_eq; have := a.isLt; have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega
private theorem setWidth16_sub_zext (a b : BitVec 16) :
    (a.zeroExtend 128 - b.zeroExtend 128).setWidth 16 = a - b := by
  apply BitVec.eq_of_toNat_eq; have := a.isLt; have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.zeroExtend]; omega
private theorem setWidth32_add_zext (a b : BitVec 32) :
    (a.zeroExtend 128 + b.zeroExtend 128).setWidth 32 = a + b := by
  apply BitVec.eq_of_toNat_eq; have := a.isLt; have := b.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.zeroExtend]; omega
theorem evalPure_simdAdd8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdAdd8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]; congr 2; congr 1; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_zipSimdLanes, setWidth16_add_zext, lane16_simdAdd8h]
theorem evalPure_simdSub8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdSub8h (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]; congr 2; congr 1; apply ext_lane16; intro i
  rw [show (8 <<< (1#2 : BitVec 2).toNat) = 16 from rfl, lane16_zipSimdLanes, setWidth16_sub_zext, lane16_simdSub8h]
theorem evalPure_simdAdd4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rm 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdAdd4s (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]; congr 2; congr 1; apply ext_lane32; intro i
  rw [show (8 <<< (2#2 : BitVec 2).toNat) = 32 from rfl, lane32_zipSimdLanes, setWidth32_add_zext, lane32_simdAdd4s]
theorem evalPure_simdAdd2d (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 3#2 rm 16#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdAdd2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]; congr 2; congr 1
  exact zipSimdLanes_add_2d (rb.readVReg128 rn) (rb.readVReg128 rm)

theorem evalPure_simdMul8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 19#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdMul8h (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  evalSimdThreeSamePure?_mul_8h pc rm rn rd rb

theorem evalPure_simdMla8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 18#5 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdMla8h (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  evalSimdThreeSamePure?_mla_8h pc rm rn rd rb

private theorem setWidth_ofInt {w v : Nat}
    (hdvd : ((2 ^ v : Nat) : Int) ∣ ((2 ^ w : Nat) : Int))
    (hne : ((2 ^ w : Nat) : Int) ≠ 0) (x : Int) :
    (BitVec.ofInt w x).setWidth v = BitVec.ofInt v x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hmod := Int.emod_emod_of_dvd x hdvd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg x hne)
  rw [← hmod, hn]; rfl

private theorem pure_sqdmulh16_eq (a b : BitVec 16) :
    AtomSep.Pure.sqdmulh16 a b = CryptoGames.MLKEM.sqdmulh16 a b := by
  by_cases hmin : a = 0x8000#16 ∧ b = 0x8000#16
  · rcases hmin with ⟨rfl, rfl⟩; decide
  · have hcond : (a == 0x8000#16 && b == 0x8000#16) = false := by
      cases ha8 : (a == 0x8000#16) <;> cases hb8 : (b == 0x8000#16) <;> simp_all
    have ha1 := BitVec.le_toInt a; have ha2 := @BitVec.toInt_lt 16 a
    have hb1 := BitVec.le_toInt b; have hb2 := @BitVec.toInt_lt 16 b
    have hnot : ¬ (a.toInt = -32768 ∧ b.toInt = -32768) := fun ⟨ha, hb⟩ =>
      hmin ⟨BitVec.eq_of_toInt_eq ha, BitVec.eq_of_toInt_eq hb⟩
    have hprod : -1073709056 ≤ a.toInt * b.toInt ∧ a.toInt * b.toInt ≤ 1073709056 := by
      by_cases ham : a.toInt = -32768
      · rw [ham]; constructor <;> omega
      · have hag : -32767 ≤ a.toInt := by omega
        constructor <;> by_cases hb0 : 0 ≤ b.toInt
        · have := Int.mul_le_mul_of_nonneg_right hag hb0; omega
        · have := Int.mul_le_mul_of_nonpos_right (by omega : a.toInt ≤ 32767) (by omega : b.toInt ≤ 0); omega
        · have := Int.mul_le_mul_of_nonneg_right (by omega : a.toInt ≤ 32767) hb0; omega
        · have := Int.mul_le_mul_of_nonpos_right hag (by omega : b.toInt ≤ 0); omega
    have hlhs := AtomSep.Pure.sqdmulh16_toInt_of_not_min hnot
    rw [← BitVec.ofInt_toInt (x := AtomSep.Pure.sqdmulh16 a b), hlhs]
    unfold CryptoGames.MLKEM.sqdmulh16; rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (a.signExtend 32 * b.signExtend 32).toInt = a.toInt * b.toInt := by
      rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
          BitVec.toInt_signExtend_of_le (by decide), Int.bmod_eq_of_le] <;> omega
    have hshl : ((a.signExtend 32 * b.signExtend 32) <<< 1).toInt = 2 * (a.toInt * b.toInt) := by
      have hm2 : ((a.signExtend 32 * b.signExtend 32) <<< 1) =
          (a.signExtend 32 * b.signExtend 32) * 2#32 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
      rw [hm2, BitVec.toInt_mul, hmul]
      change ((a.toInt * b.toInt) * 2).bmod 4294967296 = 2 * (a.toInt * b.toInt)
      rw [Int.bmod_eq_of_le] <;> omega
    let z := (a.signExtend 32 * b.signExtend 32) <<< 1
    change _ = (BitVec.ofInt 32 (z.toInt >>> 16)).setWidth 16
    rw [setWidth_ofInt (by decide) (by decide)]
    congr 1; rw [hshl, Int.shiftRight_eq_div_pow, ← Int.mul_assoc]; rfl

private theorem pure_sqdmulh32_eq (a b : BitVec 32) :
    AtomSep.Pure.sqdmulh32 a b = CryptoGames.MLKEM.sqdmulh32 a b := by
  by_cases hmin : a = 0x80000000#32 ∧ b = 0x80000000#32
  · rcases hmin with ⟨rfl, rfl⟩; decide
  · have hcond : (a == 0x80000000#32 && b == 0x80000000#32) = false := by
      cases ha8 : (a == 0x80000000#32) <;> cases hb8 : (b == 0x80000000#32) <;> simp_all
    have ha1 := BitVec.le_toInt a; have ha2 := @BitVec.toInt_lt 32 a
    have hb1 := BitVec.le_toInt b; have hb2 := @BitVec.toInt_lt 32 b
    have hnot : ¬ (a.toInt = -2147483648 ∧ b.toInt = -2147483648) := fun ⟨ha, hb⟩ =>
      hmin ⟨BitVec.eq_of_toInt_eq ha, BitVec.eq_of_toInt_eq hb⟩
    have hprod : -(4611686016279904256 : Int) ≤ a.toInt * b.toInt ∧
        a.toInt * b.toInt ≤ 4611686016279904256 := by
      by_cases ham : a.toInt = -2147483648
      · rw [ham]; constructor <;> omega
      · have hag : -2147483647 ≤ a.toInt := by omega
        constructor <;> by_cases hb0 : 0 ≤ b.toInt
        · have := Int.mul_le_mul_of_nonneg_right hag hb0; omega
        · have := Int.mul_le_mul_of_nonpos_right (by omega : a.toInt ≤ 2147483647) (by omega : b.toInt ≤ 0); omega
        · have := Int.mul_le_mul_of_nonneg_right (by omega : a.toInt ≤ 2147483647) hb0; omega
        · have := Int.mul_le_mul_of_nonpos_right hag (by omega : b.toInt ≤ 0); omega
    have hlhs := AtomSep.Pure.sqdmulh32_toInt_of_not_min hnot
    rw [← BitVec.ofInt_toInt (x := AtomSep.Pure.sqdmulh32 a b), hlhs]
    unfold CryptoGames.MLKEM.sqdmulh32; rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hmul : (a.signExtend 64 * b.signExtend 64).toInt = a.toInt * b.toInt := by
      rw [BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
          BitVec.toInt_signExtend_of_le (by decide), Int.bmod_eq_of_le] <;> omega
    have hshl : ((a.signExtend 64 * b.signExtend 64) <<< 1).toInt = 2 * (a.toInt * b.toInt) := by
      have hm2 : ((a.signExtend 64 * b.signExtend 64) <<< 1) =
          (a.signExtend 64 * b.signExtend 64) * 2#64 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
      rw [hm2, BitVec.toInt_mul, hmul]
      change ((a.toInt * b.toInt) * 2).bmod 18446744073709551616 = 2 * (a.toInt * b.toInt)
      rw [Int.bmod_eq_of_le] <;> omega
    let z := (a.signExtend 64 * b.signExtend 64) <<< 1
    change _ = (BitVec.ofInt 64 (z.toInt >>> 32)).setWidth 32
    rw [setWidth_ofInt (by decide) (by decide)]
    congr 1; rw [hshl, Int.shiftRight_eq_div_pow, ← Int.mul_assoc]; rfl

theorem evalPure_simdSqdmulh8h (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 22#5 rn rd) rb =
      some (pc + 4#64,
        (rb.writeVReg128 rd (simdSqdmulh8h (rb.readVReg128 rn) (rb.readVReg128 rm))).orFpsr
          (sqdmulhSatFlags 1#2 (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  have heq : AtomSep.Pure.simdSqdmulh16 (rb.readVReg128 rn) (rb.readVReg128 rm) =
      simdSqdmulh8h (rb.readVReg128 rn) (rb.readVReg128 rm) := by
    apply ext_lane16; intro i
    rw [← pure_lane16_eq, AtomSep.Pure.lane16_simdSqdmulh16 _ _ i.isLt,
        pure_lane16_eq, pure_lane16_eq, lane16_simdSqdmulh8h]
    exact pure_sqdmulh16_eq _ _
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [AtomSep.evalSimdThreeSameExt_sqdmulh_8h, heq]
  have hsat : evalSimdThreeSameExtSatFlags true false 1#2 22#5
      (rb.readVReg128 rn) (rb.readVReg128 rm) =
      some (sqdmulhSatFlags 1#2 (rb.readVReg128 rn) (rb.readVReg128 rm)) := rfl
  rw [hsat]; rfl

theorem evalPure_simdSqdmulh4s (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rm 22#5 rn rd) rb =
      some (pc + 4#64,
        (rb.writeVReg128 rd (simdSqdmulh4s (rb.readVReg128 rn) (rb.readVReg128 rm))).orFpsr
          (sqdmulhSatFlags 2#2 (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  have heq : AtomSep.Pure.simdSqdmulh32 (rb.readVReg128 rn) (rb.readVReg128 rm) =
      simdSqdmulh4s (rb.readVReg128 rn) (rb.readVReg128 rm) := by
    apply ext_lane32; intro i
    rw [← pure_lane32_eq, AtomSep.Pure.lane32_simdSqdmulh32 _ _ i.isLt,
        pure_lane32_eq, pure_lane32_eq, lane32_simdSqdmulh4s]
    exact pure_sqdmulh32_eq _ _
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [AtomSep.evalSimdThreeSameExt_sqdmulh_4s, heq]
  have hsat : evalSimdThreeSameExtSatFlags true false 2#2 22#5
      (rb.readVReg128 rn) (rb.readVReg128 rm) =
      some (sqdmulhSatFlags 2#2 (rb.readVReg128 rn) (rb.readVReg128 rm)) := rfl
  rw [hsat]; rfl

theorem evalPure_simdAnd16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 0#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn &&& rb.readVReg128 rm)) := rfl

theorem evalPure_simdBic16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 1#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn &&& ~~~(rb.readVReg128 rm))) := rfl

theorem evalPure_simdMov16b (pc : BitVec 64) (rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rn 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn)) := by
  change some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn ||| rb.readVReg128 rn)) = _
  rw [BitVec.or_self]

theorem evalPure_simdOrr16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn ||| rb.readVReg128 rm)) := rfl

theorem evalPure_simdEor16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 0#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn ^^^ rb.readVReg128 rm)) := rfl

theorem evalPure_simdBsl16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 1#2 rm 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (simdBsl16b (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) := rfl

theorem evalPure_simdBit16b (pc : BitVec 64) (rm rn rd : VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true true 2#2 rm 3#5 rn rd) rb =
      some (pc + 4#64,
        rb.writeVReg128 rd (simdBit16b (rb.readVReg128 rd) (rb.readVReg128 rn) (rb.readVReg128 rm))) :=
  evalSimdThreeSamePure?_bit_16b pc rm rn rd rb

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
