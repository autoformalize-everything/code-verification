/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Simd
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Step

/-!
# Prologue & Phase `P0` (`+0x0000 .. +0x04b8`) for `mlkem768::incremental::encapsulate2` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue`)

Verifies the callee-save prologue (`+0x0000..+0x0024`), `6,000`-B stack-clash probe
(`+0x0024..+0x0034`), `.rodata` load (`+0x0034..+0x0048`), and `2,080`-B `es` stack copy +
zero-initialization (`+0x0048..+0x04b8`), plus shared slot combinators (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_length leBytes128_word128OfBytesLE)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  emp ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add ptsToUninit_zero
  regsOwn StackBelow sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left pers_dup)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  dataAtomRealizesSlice_bounds roDataAtomLoaded_noRelocs)
open LibsignalBinary.Generated.Crypto (
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom
  cst16_off3b70Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  cst3b70Vec pairSlots pairSlots_congr pairSlots_to_ptsToUninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (probe_encapsulate2)

/-! ## 1. Sub-Atom Slices (`P0`) & Shared Slot Combinators -/

abbrev encaps2Atom : AtomSep.ObjLink.CodeAtom :=
  rNvNtNtCsfhQiQHXAZCx_14libcrux_ml_kem8mlkem76811incremental12encapsulate2Atom
#derive_code_word_tree encaps2Atom

set_option maxRecDepth 65536 in
theorem encaps2_bytes_len : encaps2Atom.bytes.length = 11036 := rfl

@[expose] def segP0a  : AtomSep.ObjLink.CodeAtom := subAtom 0 (slice_sub_atom% encaps2Atom 0x0048 0x00f0)
@[expose] def segP0b1 : AtomSep.ObjLink.CodeAtom := subAtom 1 (slice_sub_atom% encaps2Atom 0x0138 0x0128)
@[expose] def segP0b2 : AtomSep.ObjLink.CodeAtom := subAtom 2 (slice_sub_atom% encaps2Atom 0x0260 0x0138)
@[expose] def segP0c  : AtomSep.ObjLink.CodeAtom := subAtom 3 (slice_sub_atom% encaps2Atom 0x0398 0x0120)

set_option maxRecDepth 4096 in
private theorem segP0a_len : segP0a.bytes.length = 0x00f0 := rfl
private theorem segP0a_norel : segP0a.relocs = [] := rfl
private theorem segP0a_al : Nat.max segP0a.align 4 % 4 = 0 := rfl

set_option maxRecDepth 4096 in
private theorem segP0b1_len : segP0b1.bytes.length = 0x0128 := rfl
private theorem segP0b1_norel : segP0b1.relocs = [] := rfl
private theorem segP0b1_al : Nat.max segP0b1.align 4 % 4 = 0 := rfl

set_option maxRecDepth 4096 in
private theorem segP0b2_len : segP0b2.bytes.length = 0x0138 := rfl
private theorem segP0b2_norel : segP0b2.relocs = [] := rfl
private theorem segP0b2_al : Nat.max segP0b2.align 4 % 4 = 0 := rfl

set_option maxRecDepth 4096 in
private theorem segP0c_len : segP0c.bytes.length = 0x0120 := rfl
private theorem segP0c_norel : segP0c.relocs = [] := rfl
private theorem segP0c_al : Nat.max segP0c.align 4 % 4 = 0 := rfl

theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post :=
  h r rfl

theorem drop_pers {A B : SepProp} [SepPersistent A] : A ∗ B ⊢ B := by
  sep_cancel

theorem stackBelow_sp_bound (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  refine pure_sepConj_elim_left fun hcap => ?_
  exact pure_sepConj_intro_left hcap (pure_sepConj_intro_left hcap Entails.rfl)

theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp)))

theorem with_roData_ptsTo {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64}
    (atom : ObjDataAtom) {post : BitVec 64 → SepProp}
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : (pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 →
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48 →
      Reaches onExit pc (ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P) post) :
    Reaches onExit pc P post := by
  have hdup : P ⊢ RODataAtomLoaded atom pl ∗ P :=
    Entails.trans hhas_ctx (sepConj_mono_left P hro)
  refine Reaches.mono_pre hdup ?_
  have hb := roDataAtomLoaded_ptsTo_bounds (atom := atom) (pl := pl) hnorel hlen
  refine Reaches.mono_pre (sepConj_mono_left P hb) ?_
  refine Reaches.mono_pre
    (P' := ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
      (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      (ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ P))
    (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  exact Reaches.pure_left fun ⟨hal, hbnd⟩ => hk hal hbnd

@[expose] def uninitSlots32 : Nat → BitVec 64 → SepProp
  | 0, _ => emp
  | n + 1, base => ptsToUninit base 32 ∗ uninitSlots32 n (base + 32#64)

@[expose] def pairSlots32 : Nat → BitVec 64 → (Nat → BitVec 128 × BitVec 128) → SepProp
  | 0, _, _ => emp
  | n + 1, base, f =>
    ptsTo base .full (leBytes128 (f 0).1 ++ leBytes128 (f 0).2) ∗
    pairSlots32 n (base + 32#64) (fun i => f (i + 1))

theorem ptsToUninit_eq_uninitSlots32 :
    ∀ (n : Nat) (base : BitVec 64), 32 * n ≤ 2 ^ 64 →
      ptsToUninit base (32 * n) = uninitSlots32 n base
  | 0, base, _ => by simp [uninitSlots32]
  | n + 1, base, hbnd => by
    have hmul : 32 * (n + 1) = 32 + 32 * n := by omega
    rw [hmul, ptsToUninit_add (m := 32) (n := 32 * n) (by omega),
        show BitVec.ofNat 64 32 = 32#64 from rfl,
        ptsToUninit_eq_uninitSlots32 n (base + 32#64) (by omega)]
    rfl

theorem pairSlots32_eq_pairSlots :
    ∀ (n : Nat) (base : BitVec 64) (f : Nat → BitVec 128 × BitVec 128),
      pairSlots32 n base f = pairSlots n base f
  | 0, _, _ => rfl
  | n + 1, base, f => by
    dsimp only [pairSlots32, pairSlots]
    rw [ptsTo_append (by simp), leBytes128_length, show BitVec.ofNat 64 16 = 16#64 from rfl,
        pairSlots32_eq_pairSlots n (base + 32#64) (fun i => f (i + 1)), sepConj_assoc]

theorem pairSlots32_congr (n : Nat) (base : BitVec 64)
    {f g : Nat → BitVec 128 × BitVec 128} (hfg : ∀ i < n, f i = g i) :
    pairSlots32 n base f = pairSlots32 n base g := by
  rw [pairSlots32_eq_pairSlots, pairSlots32_eq_pairSlots, pairSlots_congr n base hfg]

theorem pairSlots32_to_ptsToUninit (n : Nat) (base : BitVec 64)
    (f : Nat → BitVec 128 × BitVec 128) (hva : base.toNat + 32 * n ≤ 2 ^ 64) :
    pairSlots32 n base f ⊢ AtomSep.bupd (ptsToUninit base (32 * n)) := by
  rw [pairSlots32_eq_pairSlots]
  exact pairSlots_to_ptsToUninit n base f hva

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
    rw [ptsToUninit_add (by omega),
        show (base + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 stride =
          base + BitVec.ofNat 64 (startOff + stride) by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ih (startOff + stride) (by omega)]
    rfl

@[expose] def sliceSlots (base : BitVec 64) (bs : List (BitVec 8)) (esOff startOff stride : Nat) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (AtomSep.Pure.readSlice bs esOff stride) ∗
      sliceSlots base bs (esOff + stride) (startOff + stride) stride n

theorem sliceSlots_eq_ptsTo (base : BitVec 64) (bs : List (BitVec 8))
    (esOff startOff stride n : Nat)
    (hlen : esOff + stride * n ≤ bs.length) (hbnd64 : bs.length ≤ 2 ^ 64) :
    sliceSlots base bs esOff startOff stride n =
      ptsTo (base + BitVec.ofNat 64 startOff) .full (AtomSep.Pure.readSlice bs esOff (stride * n)) := by
  induction n generalizing esOff startOff with
  | zero => simp [sliceSlots, AtomSep.Pure.readSlice]
  | succ k ih =>
    have hmul : stride * (k + 1) = stride + stride * k := by rw [Nat.mul_succ, Nat.add_comm]
    have hadd : (base + BitVec.ofNat 64 startOff) + BitVec.ofNat 64 stride =
        base + BitVec.ofNat 64 (startOff + stride) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only [sliceSlots]
    rw [ih (esOff + stride) (startOff + stride) (by omega)]
    have hsl : AtomSep.Pure.readSlice bs esOff (stride * (k + 1)) =
        AtomSep.Pure.readSlice bs esOff stride ++ AtomSep.Pure.readSlice bs (esOff + stride) (stride * k) := by
      unfold AtomSep.Pure.readSlice
      rw [hmul, ← List.take_append_drop stride ((bs.drop esOff).take (stride + stride * k)),
          List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
          Nat.add_sub_cancel_left]
    have hlen1 : (AtomSep.Pure.readSlice bs esOff stride).length = stride :=
      AtomSep.Pure.readSlice_length (by omega)
    have hlen2 : (AtomSep.Pure.readSlice bs (esOff + stride) (stride * k)).length = stride * k :=
      AtomSep.Pure.readSlice_length (by omega)
    rw [hsl, ptsTo_append (by omega), hlen1, hadd]

@[expose] def zeroSlots16 (base : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 0#128) ∗
      zeroSlots16 base (startOff + 16) n

theorem zeroSlots16_eq_ptsTo (base : BitVec 64) (startOff n : Nat)
    (hbnd : 16 * n ≤ 2 ^ 64 := by decide) :
    zeroSlots16 base startOff n =
      ptsTo (base + BitVec.ofNat 64 startOff) .full (List.replicate (16 * n) 0#8) := by
  induction n generalizing startOff with
  | zero => simp [zeroSlots16]
  | succ k ih =>
    have hadd : (base + BitVec.ofNat 64 startOff) + 16#64 =
        base + BitVec.ofNat 64 (startOff + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    dsimp only [zeroSlots16]
    rw [ih (startOff + 16) (by omega), show leBytes128 0#128 = List.replicate 16 0#8 by decide,
        show 16 * (k + 1) = 16 + 16 * k by omega, List.replicate_add, ptsTo_append (by simp; omega),
        List.length_replicate, show BitVec.ofNat 64 16 = 16#64 from rfl, hadd]

private theorem leBytes128_readSlice16 {bs : List (BitVec 8)} (hlen : bs.length = 2080)
    {off : Nat} (hoff : off + 16 ≤ 2080) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      AtomSep.Pure.readSlice bs off 16 := by
  have hr : (AtomSep.Pure.readSlice bs off 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  exact List.take_of_length_le (by omega)

private theorem leBytes128_readSlice32_lo {bs : List (BitVec 8)} (hlen : bs.length = 2080)
    {off : Nat} (hoff : off + 32 ≤ 2080) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 0) =
      AtomSep.Pure.readSlice bs off 16 := by
  have hr : (AtomSep.Pure.readSlice bs off 32).length = 32 := AtomSep.Pure.readSlice_length (by omega)
  rw [leBytes128_word128OfBytesLE (by omega), List.drop_zero]
  unfold AtomSep.Pure.readSlice
  rw [List.take_take, Nat.min_eq_left (by decide)]

private theorem leBytes128_readSlice32_hi {bs : List (BitVec 8)} (hlen : bs.length = 2080)
    {off : Nat} (hoff : off + 32 ≤ 2080) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 16) =
      AtomSep.Pure.readSlice bs (off + 16) 16 := by
  have hr : (AtomSep.Pure.readSlice bs off 32).length = 32 := AtomSep.Pure.readSlice_length (by omega)
  rw [leBytes128_word128OfBytesLE (by omega)]
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_self]

private theorem leBytes128_pair_readSlice32 {bs : List (BitVec 8)} (hlen : bs.length = 2080)
    {off : Nat} (hoff : off + 32 ≤ 2080) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 16) =
      AtomSep.Pure.readSlice bs off 32 := by
  have hr : (AtomSep.Pure.readSlice bs off 32).length = 32 := AtomSep.Pure.readSlice_length (by omega)
  rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
      List.drop_zero,
      show ((AtomSep.Pure.readSlice bs off 32).drop 16).take 16 =
        (AtomSep.Pure.readSlice bs off 32).drop 16 by
        apply List.take_of_length_le; rw [List.length_drop, hr],
      List.take_append_drop]

/-! ## 2. Callee-Save Frame & `P0` Segments (`+0x0000 .. +0x04b8`) -/

@[expose] def calleeSaveFrame (spCS : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo spCS .full (leBytes64 (rb0.simd.v15.truncate 64) ++ leBytes64 (rb0.simd.v14.truncate 64)) ∗
  ptsTo (spCS + 0x10#64) .full (leBytes64 (rb0.simd.v13.truncate 64) ++ leBytes64 (rb0.simd.v12.truncate 64)) ∗
  ptsTo (spCS + 0x20#64) .full (leBytes64 (rb0.simd.v11.truncate 64) ++ leBytes64 (rb0.simd.v10.truncate 64)) ∗
  ptsTo (spCS + 0x30#64) .full (leBytes64 (rb0.simd.v9.truncate 64) ++ leBytes64 (rb0.simd.v8.truncate 64)) ∗
  ptsTo (spCS + 0x40#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spCS + 0x50#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x23) ∗
  ptsTo (spCS + 0x60#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spCS + 0x70#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem step_p0a {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEs : Dfrac} {es : List (BitVec 8)}
    {rb : MachineRegs} {sp esPtr ekPtr sretPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hesLen : es.length = 2080)
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx0 : rb.x0 = esPtr) (hx1 : rb.x1 = ekPtr) (hx19 : rb.x19 = sretPtr)
    (hv0 : rb.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice es 0x800 16) 0)
    (hv1 : rb.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice es 0x810 16) 0)
    (hv3 : rb.simd.v3 = cst3b70Vec)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x0 = esPtr → rb1.x1 = ekPtr →
      rb1.x8 = 0#64 → rb1.x9 = sp + 0x1570#64 →
      rb1.x19 = sretPtr → rb1.x20 = ekPtr + 0x180#64 →
      rb1.x21 = sp + 0xf70#64 → rb1.x22 = ekPtr + 0x180#64 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v3 = cst3b70Vec →
      Reaches onExit (pl.atomAddr segP0a.id + 0x00f0#64)
        (CodeAtomLoaded segP0a pl ∗ regsOwn rb1 ∗
          ptsTo esPtr dqEs es ∗
          ptsTo (sp + 0x1570#64) .full (AtomSep.Pure.readSlice es 0x800 16) ∗
          ptsTo (sp + 0x1580#64) .full (AtomSep.Pure.readSlice es 0x810 16) ∗
          sliceSlots sp es 0 0xd0 32 26 ∗ R) post) :
    Reaches onExit (pl.atomAddr segP0a.id + 0#64)
      (CodeAtomLoaded segP0a pl ∗ regsOwn rb ∗
        ptsTo esPtr dqEs es ∗
        ptsToUninit (sp + 0x1570#64) 16 ∗ ptsToUninit (sp + 0x1580#64) 16 ∗
        uninitSlots sp 0xd0 32 26 ∗ R) post := by
  subst hsp hx0 hx1 hx19
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_encaps2_seg segP0a segP0a_len segP0a_norel segP0a_al to 0x00f0
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; exact hv3))
  simp +zetaDelta only [hv0, hv1, sliceSlots, Nat.zero_add, Nat.reduceAdd, Nat.reduceLeDiff,
    AtomSep.sepConj_emp, leBytes128_readSlice16 hesLen, leBytes128_pair_readSlice32 hesLen]
  sep_frame

private theorem step_p0b1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEs : Dfrac} {es : List (BitVec 8)}
    {rb : MachineRegs} {sp esPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hesLen : es.length = 2080)
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx0 : rb.x0 = esPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x0 = esPtr → rb1.x1 = rb.x1 →
      rb1.x8 = rb.x8 → rb1.x9 = rb.x9 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice es 0x5d0 16) 0 →
      rb1.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice es 0x5b0 16) 0 →
      rb1.simd.v3 = rb.simd.v3 →
      Reaches onExit (pl.atomAddr segP0b1.id + 0x0128#64)
        (CodeAtomLoaded segP0b1 pl ∗ regsOwn rb1 ∗
          ptsTo esPtr dqEs es ∗
          sliceSlots sp es 0x340 0x410 16 39 ∗ R) post) :
    Reaches onExit (pl.atomAddr segP0b1.id + 0#64)
      (CodeAtomLoaded segP0b1 pl ∗ regsOwn rb ∗
        ptsTo esPtr dqEs es ∗
        uninitSlots sp 0x410 16 39 ∗ R) post := by
  subst hsp hx0
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_encaps2_seg segP0b1 segP0b1_len segP0b1_norel segP0b1_al to 0x0128
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  simp +zetaDelta only [sliceSlots, Nat.reduceAdd, Nat.reduceLeDiff,
    AtomSep.sepConj_emp, leBytes128_readSlice16 hesLen,
    leBytes128_readSlice32_lo hesLen, leBytes128_readSlice32_hi hesLen]
  sep_frame

private theorem step_p0b2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqEs : Dfrac} {es : List (BitVec 8)}
    {rb : MachineRegs} {sp esPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hesLen : es.length = 2080)
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx0 : rb.x0 = esPtr)
    (hv1 : rb.simd.v1 = word128OfBytesLE (AtomSep.Pure.readSlice es 0x5d0 16) 0)
    (hv2 : rb.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice es 0x5b0 16) 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x1 = rb.x1 → rb1.x8 = rb.x8 → rb1.x9 = rb.x9 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v0 = 0#128 → rb1.simd.v1 = dup4x32 0xfffc0000#32 → rb1.simd.v3 = rb.simd.v3 →
      Reaches onExit (pl.atomAddr segP0b2.id + 0x0138#64)
        (CodeAtomLoaded segP0b2 pl ∗ regsOwn rb1 ∗
          ptsTo esPtr dqEs es ∗
          ptsTo (sp + 0x1570#64) .full (AtomSep.Pure.readSlice es 0x800 16) ∗
          ptsTo (sp + 0x1580#64) .full (AtomSep.Pure.readSlice es 0x810 16) ∗
          sliceSlots sp es 0x5b0 0x680 16 39 ∗ R) post) :
    Reaches onExit (pl.atomAddr segP0b2.id + 0#64)
      (CodeAtomLoaded segP0b2 pl ∗ regsOwn rb ∗
        ptsTo esPtr dqEs es ∗
        ptsTo (sp + 0x1570#64) .full (AtomSep.Pure.readSlice es 0x800 16) ∗
        ptsTo (sp + 0x1580#64) .full (AtomSep.Pure.readSlice es 0x810 16) ∗
        uninitSlots sp 0x680 16 39 ∗ R) post := by
  subst hsp hx0
  have hl1 : (AtomSep.Pure.readSlice es 0x800 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
  have hl2 : (AtomSep.Pure.readSlice es 0x810 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_encaps2_seg segP0b2 segP0b2_len segP0b2_norel segP0b2_al to 0x0138
  apply bind_regs2; intro rb1 hrb1
  have hr_id1 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice es 0x800 16) 0 16 =
      AtomSep.Pure.readSlice es 0x800 16 := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_zero, List.take_take, Nat.min_self]
  have hr_id2 : AtomSep.Pure.readSlice (AtomSep.Pure.readSlice es 0x810 16) 0 16 =
      AtomSep.Pure.readSlice es 0x810 16 := by
    unfold AtomSep.Pure.readSlice; rw [List.drop_zero, List.take_take, Nat.min_self]
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  simp +zetaDelta only [hv1, hv2, sliceSlots, Nat.reduceAdd, Nat.reduceLeDiff,
    AtomSep.sepConj_emp, leBytes128_readSlice16 hesLen]
  try rw [hr_id1]
  try rw [hr_id2]
  sep_frame

private theorem step_p0c {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hv0 : rb.simd.v0 = 0#128)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x1 = rb.x1 → rb1.x8 = rb.x8 → rb1.x9 = rb.x9 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 ∧ rb1.x27 = rb.x27 →
      rb1.simd.v1 = rb.simd.v1 → rb1.simd.v3 = rb.simd.v3 →
      Reaches onExit (pl.atomAddr segP0c.id + 0x0120#64)
        (CodeAtomLoaded segP0c pl ∗ regsOwn rb1 ∗
          zeroSlots16 sp 0x8f0 8 ∗
          zeroSlots16 sp 0x1370 32 ∗
          zeroSlots16 sp 0x1570 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segP0c.id + 0#64)
      (CodeAtomLoaded segP0c pl ∗ regsOwn rb ∗
        uninitSlots sp 0x8f0 16 8 ∗
        uninitSlots sp 0x1370 16 32 ∗
        uninitSlots sp 0x1570 16 32 ∗ R) post := by
  subst hsp
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_encaps2_seg segP0c segP0c_len segP0c_norel segP0c_al to 0x0120
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact ⟨rfl, rfl, rfl, rfl⟩)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  simp +zetaDelta only [hv0, zeroSlots16, Nat.reduceAdd, AtomSep.sepConj_emp]
  sep_frame

set_option maxRecDepth 65536 in
private theorem subslice_p0a (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP0a (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0048#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0048) (len := 0x00f0) rfl
    (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
private theorem subslice_p0b1 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP0b1 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0138#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0138) (len := 0x0128) rfl
    (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
private theorem subslice_p0b2 (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP0b2 (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0260#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0260) (len := 0x0138) rfl
    (hbnd := by rw [encaps2_bytes_len]; decide)

set_option maxRecDepth 65536 in
private theorem subslice_p0c (pl : LinkPlacement) :
    CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded segP0c (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0398#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0398) (len := 0x0120) rfl
    (hbnd := by rw [encaps2_bytes_len]; decide)

theorem with_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {seg : AtomSep.ObjLink.CodeAtom}
    {start : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hsub : CodeAtomLoaded encaps2Atom pl ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr encaps2Atom.id + BitVec.ofNat 64 start)))
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hstep : Reaches onExit
      ((shiftPl pl (pl.atomAddr encaps2Atom.id + BitVec.ofNat 64 start)).atomAddr seg.id + 0#64)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr encaps2Atom.id + BitVec.ofNat 64 start)) ∗ P)
      post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + BitVec.ofNat 64 start) P post := by
  have hdup : P ⊢
      CodeAtomLoaded seg (shiftPl pl (pl.atomAddr encaps2Atom.id + BitVec.ofNat 64 start)) ∗ P :=
    Entails.trans hhas_ctx (sepConj_mono_left P (Entails.trans hcode hsub))
  have hpc : (shiftPl pl (pl.atomAddr encaps2Atom.id + BitVec.ofNat 64 start)).atomAddr seg.id + 0#64 =
      pl.atomAddr encaps2Atom.id + BitVec.ofNat 64 start := by
    dsimp [shiftPl]; exact BitVec.add_zero _
  rw [← hpc]
  exact Reaches.mono_pre hdup hstep

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_prologue_p0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs : Dfrac} {es : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64
      let sp := (spCS - 4096#64) - 0x770#64
      sp.toNat + 6128 ≤ 2 ^ 64 →
      sp.toNat % 16 = 0 →
      rb.sp = sp → rb.x1 = ekPtr → rb.x8 = 0#64 → rb.x9 = sp + 0x1570#64 →
      rb.x19 = sretPtr → rb.x20 = ekPtr + 0x180#64 →
      rb.x21 = sp + 0xf70#64 → rb.x22 = ekPtr + 0x180#64 →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      rb.simd.v1 = dup4x32 0xfffc0000#32 → rb.simd.v3 = cst3b70Vec →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x04b8#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗
          calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗
          ptsToUninit sp 0xd0 ∗
          ptsTo (sp + 0xd0#64) .full es ∗
          ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsToUninit (sp + 0x970#64) 512 ∗
          ptsToUninit (sp + 0xb70#64) 512 ∗
          ptsToUninit (sp + 0xd70#64) 512 ∗
          ptsToUninit (sp + 0xf70#64) 512 ∗
          ptsToUninit (sp + 0x1170#64) 512 ∗
          ptsToUninit (sp + 0x1370#64) 512 ∗
          ptsToUninit (sp + 0x1570#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ ptsTo esPtr dqEs es ∗ R) post := by
  subst hx8 hx0 hx1
  refine Reaches.mono_pre
    (P' := ⌜cap ≤ rb0.sp.toNat⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ ptsTo rb0.x0 dqEs es ∗ R))
    (by
      refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
        (sepConj_mono_left _ (stackBelow_sp_bound rb0.sp cap)))) ?_
      sep_perm) ?_
  refine Reaches.pure_left fun hsp0_ge => ?_
  have hsp0_lt := rb0.sp.isLt
  refine with_roData_ptsTo cst16_off3b70Atom hro_3b70 (hk := fun _hal_3b70 _hbnd_3b70 => ?_)
  let spCS := rb0.sp - 128#64
  have hspCS_nat : spCS.toNat = rb0.sp.toNat - 128 := by
    dsimp only [spCS]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hspCS_al : spCS.toNat % 16 = 0 := by omega
  sym_stack_alloc 128
  have hcs_split : ptsToUninit (rb0.sp - 128#64) 128 = uninitSlots (rb0.sp - 128#64) 0 16 8 := by
    conv_lhs =>
      rw [show (128 : Nat) = 16 * 8 from rfl, ← BitVec.add_zero (rb0.sp - 128#64),
          show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
    exact ptsToUninit_eq_uninitSlots (rb0.sp - 128#64) 0 16 8 (by decide)
  sep_rw [hcs_split]
  dsimp only [uninitSlots]
  simp only [Nat.zero_add, Nat.reduceAdd, BitVec.add_zero, AtomSep.sepConj_emp]
  sym_steps 9
  apply bind_regs2; intro rbCS hrbCS
  have hrbCS_sp : rbCS.sp = spCS := by subst hrbCS; rfl
  have hrbCS_al : rbCS.sp.toNat % 16 = 0 := by rw [hrbCS_sp]; exact hspCS_al
  let sp := (spCS - 4096#64) - 0x770#64
  have hsp1_nat : (spCS - 4096#64).toNat = spCS.toNat - 4096 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsp_nat : sp.toNat = spCS.toNat - 6000 := by
    dsimp only [sp]; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, hsp1_nat]; omega
  have hsp_al : sp.toNat % 16 = 0 := by omega
  have hsp_va : sp.toNat + 6128 ≤ 2 ^ 64 := by omega
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rbCS ∗ StackBelow rbCS.sp (cap - 128) ∗
      (calleeSaveFrame spCS rb0 ∗
       ptsTo (pl.atomAddr cst16_off3b70Atom.id) .discarded cst16_off3b70Atom.bytes ∗
       ptsTo rb0.x0 dqEs es ∗ R))
    (by rw [hrbCS_sp]; dsimp only [calleeSaveFrame, spCS]; sep_perm) ?_
  refine probe_encapsulate2 hcode hrbCS_al (by omega : 6000 ≤ cap - 128) ?_
  rw [hrbCS_sp]
  have hcap_eq : cap - 128 - 6000 = cap - 6128 := by omega
  have hprobe_merge :
      (ptsToUninit sp 0x770 ∗ ptsToUninit (spCS - 4096#64) 4096) = ptsToUninit sp 6000 := by
    have hadd_sp : sp + BitVec.ofNat 64 0x770 = spCS - 4096#64 := by
      dsimp only [sp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, hsp1_nat]; omega
    rw [show (6000 : Nat) = 0x770 + 4096 from rfl, ptsToUninit_add (by decide), hadd_sp]
  change Reaches onExit _
    (ctx ∗ regsOwn _ ∗ StackBelow sp (cap - 128 - 6000) ∗
      ptsToUninit sp 0x770 ∗ (ptsToUninit (spCS - 4096#64) 4096 ∗ _)) post
  rw [hcap_eq]
  subst hrbCS
  have hcst70_len : cst16_off3b70Atom.bytes.length = 16 := rfl
  have h3b70_bytes : word128OfBytesLE cst16_off3b70Atom.bytes 0 = cst3b70Vec := by decide
  sym_steps 5
  apply bind_regs2; intro rb048 hrb048
  refine Reaches.mono_pre
    (Entails.trans
      (Q := ptsTo (pl.atomAddr cst16_off3b70Atom.id) .discarded cst16_off3b70Atom.bytes ∗
        (ctx ∗ regsOwn rb048 ∗ StackBelow sp (cap - 6128) ∗
         ptsToUninit sp 0x770 ∗ ptsToUninit (spCS - 4096#64) 4096 ∗
         calleeSaveFrame spCS rb0 ∗ ptsTo rb0.x0 dqEs es ∗ R))
      (by sep_perm) drop_pers) ?_
  -- Now at +0x0048! Split `ptsToUninit sp 6000` into all stack regions.
  have h6000_split :
      (ptsToUninit sp 0x770 ∗ ptsToUninit (spCS - 4096#64) 4096) =
      (ptsToUninit sp 0xd0 ∗
       uninitSlots sp 0xd0 32 26 ∗
       uninitSlots sp 0x410 16 39 ∗
       uninitSlots sp 0x680 16 39 ∗
       uninitSlots sp 0x8f0 16 8 ∗
       ptsToUninit (sp + 0x970#64) 512 ∗
       ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsToUninit (sp + 0xf70#64) 512 ∗
       ptsToUninit (sp + 0x1170#64) 512 ∗
       uninitSlots sp 0x1370 16 32 ∗
       ptsToUninit (sp + 0x1570#64) 16 ∗
       ptsToUninit (sp + 0x1580#64) 16 ∗
       uninitSlots sp 0x1590 16 30) := by
    rw [hprobe_merge]
    rw [show (6000 : Nat) = 0xd0 + (832 + (624 + (624 + (128 + (512 + (512 + (512 + (512 + (512 + (512 + (16 + (16 + 480)))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    rw [show (832 : Nat) = 32 * 26 from rfl, ptsToUninit_eq_uninitSlots sp 0xd0 32 26 (by decide),
        show (624 : Nat) = 16 * 39 from rfl, ptsToUninit_eq_uninitSlots sp 0x410 16 39 (by decide),
        ptsToUninit_eq_uninitSlots sp 0x680 16 39 (by decide),
        show (128 : Nat) = 16 * 8 from rfl, ptsToUninit_eq_uninitSlots sp 0x8f0 16 8 (by decide),
        show (512 : Nat) = 16 * 32 from rfl, ptsToUninit_eq_uninitSlots sp 0x1370 16 32 (by decide),
        show (480 : Nat) = 16 * 30 from rfl, ptsToUninit_eq_uninitSlots sp 0x1590 16 30 (by decide)]
  sep_rw [h6000_split]
  -- Step segP0a (+0x0048 .. +0x0138)
  refine with_subAtom hcode (subslice_p0a pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p0a (dqEs := dqEs) (rb := rb048) (esPtr := rb0.x0) (ekPtr := rb0.x1) (sretPtr := rb0.x8) hesLen
      (by subst hrb048; rfl) hsp_al (by subst hrb048; rfl) (by subst hrb048; rfl) (by subst hrb048; rfl)
      (by subst hrb048; rfl) (by subst hrb048; rfl) (by subst hrb048; exact h3b70_bytes)
      fun rb1 hsp1 hx0_1 hx1_1 hx8_1 hx9_1 hx19_1 hx20_1 hx21_1 hx22_1 hx24_1 hv3_1 => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x48#64)).atomAddr segP0a.id + 0xf0#64 =
      pl.atomAddr encaps2Atom.id + 0x0138#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  -- Step segP0b1 (+0x0138 .. +0x0260)
  refine with_subAtom hcode (subslice_p0b1 pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p0b1 (dqEs := dqEs) (rb := rb1) hesLen hsp1 hsp_al hx0_1
      fun rb2 hsp2 hx0_2 hx1_2 hx8_2 hx9_2 hx19_2 hx20_2 hx21_2 hx22_2 hx24_2 hv1_2 hv2_2 hv3_2 => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x138#64)).atomAddr segP0b1.id + 0x128#64 =
      pl.atomAddr encaps2Atom.id + 0x0260#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  -- Step segP0b2 (+0x0260 .. +0x0398)
  refine with_subAtom hcode (subslice_p0b2 pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p0b2 (dqEs := dqEs) (rb := rb2) hesLen hsp2 hsp_al hx0_2 hv1_2 hv2_2
      fun rb3 hsp3 hx1_3 hx8_3 hx9_3 hx19_3 hx20_3 hx21_3 hx22_3 hx24_3 hv0_3 hv1_3 hv3_3 => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x260#64)).atomAddr segP0b2.id + 0x138#64 =
      pl.atomAddr encaps2Atom.id + 0x0398#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  -- Demote sp+0x1570 and sp+0x1580 back to ptsToUninit so sp+0x1570..0x1770 is `uninitSlots sp 0x1570 16 32`
  have hbupd_1570 :
      (ptsTo (sp + 0x1570#64) .full (AtomSep.Pure.readSlice es 0x800 16) ∗
       ptsTo (sp + 0x1580#64) .full (AtomSep.Pure.readSlice es 0x810 16) ∗
       uninitSlots sp 0x1590 16 30) ⊢
      AtomSep.bupd (uninitSlots sp 0x1570 16 32) := by
    have hl1 : (AtomSep.Pure.readSlice es 0x800 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
    have hl2 : (AtomSep.Pure.readSlice es 0x810 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
    dsimp only [uninitSlots, Nat.reduceAdd]
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
      (sepConj_mono_left _ (ptsTo_uninit_of_full _ _))) ?_
    rw [hl1, hl2]
    exact Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_r _ _)) (AtomSep.bupd_sepConj _ _)
  refine AtomSep.Reaches.bupd_left (Q :=
    uninitSlots sp 0x1570 16 32 ∗
      (ctx ∗ regsOwn rb3 ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo rb0.x0 dqEs es ∗
       ptsToUninit sp 0xd0 ∗
       sliceSlots sp es 0 0xd0 32 26 ∗
       sliceSlots sp es 0x340 0x410 16 39 ∗
       sliceSlots sp es 0x5b0 0x680 16 39 ∗
       uninitSlots sp 0x8f0 16 8 ∗
       ptsToUninit (sp + 0x970#64) 512 ∗
       ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗
       ptsToUninit (sp + 0xf70#64) 512 ∗
       ptsToUninit (sp + 0x1170#64) 512 ∗
       uninitSlots sp 0x1370 16 32 ∗ R)) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hbupd_1570) (AtomSep.bupd_frame_r _ _))
    sep_perm
  -- Step segP0c (+0x0398 .. +0x04b8)
  refine with_subAtom hcode (subslice_p0c pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p0c (rb := rb3) hsp3 hsp_al hv0_3 fun rb4 hsp4 hx1_4 hx8_4 hx9_4 hx19_4 hx20_4 hx21_4 hx22_4 hx24_4 hv1_4 hv3_4 => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x398#64)).atomAddr segP0c.id + 0x120#64 =
      pl.atomAddr encaps2Atom.id + 0x04b8#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_pers ?_
  -- Fold `es` slices into `ptsTo (sp + 0xd0#64) .full es` and zeroSlots into `ptsTo` / `ptsToUninit`
  have hes_fold :
      (sliceSlots sp es 0 0xd0 32 26 ∗
       sliceSlots sp es 0x340 0x410 16 39 ∗
       sliceSlots sp es 0x5b0 0x680 16 39) =
      ptsTo (sp + 0xd0#64) .full es := by
    rw [sliceSlots_eq_ptsTo sp es 0 0xd0 32 26 (by omega) (by omega),
        sliceSlots_eq_ptsTo sp es 0x340 0x410 16 39 (by omega) (by omega),
        sliceSlots_eq_ptsTo sp es 0x5b0 0x680 16 39 (by omega) (by omega)]
    have hl_a : (AtomSep.Pure.readSlice es 0 832).length = 832 := AtomSep.Pure.readSlice_length (by omega)
    have hl_b : (AtomSep.Pure.readSlice es 832 624).length = 624 := AtomSep.Pure.readSlice_length (by omega)
    have hl_c : (AtomSep.Pure.readSlice es 1456 624).length = 624 := AtomSep.Pure.readSlice_length (by omega)
    have heq_es : es = AtomSep.Pure.readSlice es 0 832 ++
        (AtomSep.Pure.readSlice es 832 624 ++ AtomSep.Pure.readSlice es 1456 624) := by
      unfold AtomSep.Pure.readSlice
      rw [List.drop_zero,
          show (es.drop 1456).take 624 = es.drop 1456 by apply List.take_of_length_le; simp [hesLen],
          show (es.drop 832).take 624 ++ es.drop 1456 = es.drop 832 by
            have := List.take_append_drop 624 (es.drop 832)
            rw [List.drop_drop] at this; exact this,
          List.take_append_drop]
    conv_rhs => rw [heq_es]
    rw [ptsTo_append (by rw [hl_a, List.length_append, hl_b, hl_c]; decide),
        hl_a, show (sp + 0xd0#64) + BitVec.ofNat 64 832 = sp + 0x410#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_append (by rw [hl_b, hl_c]; decide),
        hl_b, show (sp + 0x410#64) + BitVec.ofNat 64 624 = sp + 0x680#64 by rw [BitVec.add_assoc]; rfl]
  have hz8f0 : zeroSlots16 sp 0x8f0 8 = ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) :=
    zeroSlots16_eq_ptsTo sp 0x8f0 8
  have hz1370 : zeroSlots16 sp 0x1370 32 = ptsTo (sp + 0x1370#64) .full (List.replicate 512 0#8) :=
    zeroSlots16_eq_ptsTo sp 0x1370 32
  have hz1570 : zeroSlots16 sp 0x1570 32 = ptsTo (sp + 0x1570#64) .full (List.replicate 512 0#8) :=
    zeroSlots16_eq_ptsTo sp 0x1570 32
  sep_rw [hes_fold]
  sep_rw [hz8f0]
  sep_rw [hz1370]
  sep_rw [hz1570]
  -- Demote sp+0x1370 and sp+0x1570 to ptsToUninit 512
  have hbupd_1370_1570 :
      (ptsTo (sp + 0x1370#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x1570#64) .full (List.replicate 512 0#8)) ⊢
      AtomSep.bupd (ptsToUninit (sp + 0x1370#64) 512 ∗ ptsToUninit (sp + 0x1570#64) 512) := by
    refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _) (ptsTo_uninit_of_full _ _)) ?_
    simp only [List.length_replicate]
    exact AtomSep.bupd_sepConj _ _
  refine AtomSep.Reaches.bupd_left (Q :=
    (ptsToUninit (sp + 0x1370#64) 512 ∗ ptsToUninit (sp + 0x1570#64) 512) ∗
      (ctx ∗ regsOwn rb4 ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo rb0.x0 dqEs es ∗
       ptsToUninit sp 0xd0 ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsToUninit (sp + 0x970#64) 512 ∗ ptsToUninit (sp + 0xb70#64) 512 ∗
       ptsToUninit (sp + 0xd70#64) 512 ∗ ptsToUninit (sp + 0xf70#64) 512 ∗
       ptsToUninit (sp + 0x1170#64) 512 ∗ R)) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hbupd_1370_1570) (AtomSep.bupd_frame_r _ _))
    sep_perm
  refine Reaches.mono_pre ?_
    (hcont rb4 hsp_va hsp_al
      hsp4
      (hx1_4.trans (hx1_3.trans (hx1_2.trans hx1_1)))
      (hx8_4.trans (hx8_3.trans (hx8_2.trans hx8_1)))
      (hx9_4.trans (hx9_3.trans (hx9_2.trans hx9_1)))
      (hx19_4.trans (hx19_3.trans (hx19_2.trans hx19_1)))
      (hx20_4.trans (hx20_3.trans (hx20_2.trans hx20_1)))
      (hx21_4.trans (hx21_3.trans (hx21_2.trans hx21_1)))
      (hx22_4.trans (hx22_3.trans (hx22_2.trans hx22_1)))
      ⟨hx24_4.1.trans (hx24_3.1.trans (hx24_2.1.trans (hx24_1.1.trans (by subst hrb048; rfl)))),
       hx24_4.2.1.trans (hx24_3.2.1.trans (hx24_2.2.1.trans (hx24_1.2.1.trans (by subst hrb048; rfl)))),
       hx24_4.2.2.1.trans (hx24_3.2.2.1.trans (hx24_2.2.2.1.trans (hx24_1.2.2.1.trans (by subst hrb048; rfl)))),
       hx24_4.2.2.2.trans (hx24_3.2.2.2.trans (hx24_2.2.2.2.trans (hx24_1.2.2.2.trans (by subst hrb048; rfl))))⟩
      (hv1_4.trans hv1_3)
      (hv3_4.trans (hv3_3.trans (hv3_2.trans hv3_1))))
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue
