/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# NEON `SIMD128Vector` Polynomial & `EncapsState::to_bytes` Contracts (`LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon`)

Covers the NEON `SIMD128Vector` serialization and polynomial arithmetic layer of `libcrux_ml_kem`
in `GeneratedLean.CryptoAtoms` (`LibsignalBinary`):

1. `EncapsState<3, SIMD128Vector>::to_bytes`:
   - `encapsState_to_bytes_short_atom_ok` (`0-sorry` proof of the `< 2080`-byte error branch
     returning `w0 = 1`),
   - `encapsState_to_bytes_atom_ok` & `encapsState_to_bytes_sym_ok` (`2080`-byte identity copy
     returning `w0 = 0xff`),
   - pure bridge to `Layer0.EncapsStateToBytes.encapsStateBytes`.
2. Pure FIPS 203 NEON polynomial bridges (`EsWellFormed`, `mlkem768Encaps2Fips`,
   `esWellFormed_of_encaps1`, and `mlkem768Incremental.encaps2` equivalence).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiSpec AbiCallOk SepProp Reaches regsOwn StackBelow ptsTo ptsToUninit emp
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly mlkem768Encaps2List mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Layer0.EncapsStateToBytes (
  encapsStateBytes encapsStateBytes_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemEncaps2Fips (
  EsWellFormed mlkem768Encaps2Fips esWellFormed_of_encaps1
  mlkem768Encaps2List_eq_fips_of_esWellFormed
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  mlkem768Incremental_encaps2_toList
)

/-! ## 1. `EncapsState<3, SIMD128Vector>::to_bytes` (`808` B = `202` Straight-Line Instructions) -/

private #derive_code_word_tree rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom

/-- Symbol name of `EncapsState<3, SIMD128Vector>::to_bytes`. -/
@[expose] def encapsStateToBytesSym : String :=
  "_RNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBb_"

/-- Loaded persistent context for `EncapsState<3, SIMD128Vector>::to_bytes` (`0` relocations). -/
@[expose] def EncapsStateToBytesCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded
    rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom
    pl

instance instSepPersistentEncapsStateToBytesCtx (pl : LinkPlacement) :
    AtomSep.SepPersistent (EncapsStateToBytesCtx pl) := by
  unfold EncapsStateToBytesCtx; infer_instance

/-- Short-output (`output.len < 2080`) AAPCS64 contract for `EncapsState<3, SIMD128Vector>::to_bytes`:
    returns `w0 = 1` (`Err(InvalidInputLength)`) without touching memory. -/
@[expose] def encapsStateToBytesShortSpec : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x2.toNat < 2080⌝
  post := fun _ rb' => ⌜rb'.x0 = 1#64⌝

#derive_abi_frames encapsStateToBytesShortSpec

/-- `0-sorry` verification of the `< 2080`-byte error path of `EncapsState<3, SIMD128Vector>::to_bytes`. -/
theorem encapsState_to_bytes_short_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id)
      (EncapsStateToBytesCtx pl)
      encapsStateToBytesShortSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [encapsStateToBytesShortSpec, EncapsStateToBytesCtx]
  have hpure :
      (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 0 ∗
        ⌜rb.x2.toNat < 2080⌝) =
      (⌜rb.x2.toNat < 2080⌝ ∗
        (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp 0 ∗
          emp)) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun hx2 => ?_
  sym_steps
  sym_branch hbr
  · exfalso; simp [BitVec.le_def] at hbr; omega
  · sym_steps
    sym_ret

/-- Valid-output (`2080 ≤ output.len`) AAPCS64 contract for `EncapsState<3, SIMD128Vector>::to_bytes`:
    copies all `2080` bytes from `x0` to `x1` via `32 × ldp/stp q` + `66 × ldr/str q` and returns `w0 = 0xff`. -/
@[expose] def encapsStateToBytesSpec (dq : Dfrac) (esBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜esBytes.length = 2080 ∧ 2080 ≤ rb.x2.toNat⌝ ∗
    ptsTo rb.x0 dq esBytes ∗
    ptsToUninit rb.x1 2080
  post := fun rb rb' =>
    ⌜rb'.x0 = 0xff#64⌝ ∗
    ptsTo rb.x0 dq esBytes ∗
    ptsTo rb.x1 .full esBytes

#derive_abi_frames encapsStateToBytesSpec

private theorem leBytes128_readSlice16 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      AtomSep.Pure.readSlice bs off 16 := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by rw [AtomSep.Pure.readSlice_length h])]
  simp only [List.drop_zero]
  exact List.take_of_length_le (by rw [AtomSep.Pure.readSlice_length h])

private theorem leBytes128_pair_readSlice32 {bs : List (BitVec 8)} {off : Nat}
    (h : off + 32 ≤ bs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 16) =
      AtomSep.Pure.readSlice bs off 32 := by
  have hlen32 : (AtomSep.Pure.readSlice bs off 32).length = 32 := AtomSep.Pure.readSlice_length h
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero,
      show ((AtomSep.Pure.readSlice bs off 32).drop 16).take 16 =
        (AtomSep.Pure.readSlice bs off 32).drop 16 by
        apply List.take_of_length_le; rw [List.length_drop, hlen32],
      List.take_append_drop]

private def uninitSlots (base : BitVec 64) (startOff stride : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsToUninit (base + BitVec.ofNat 64 startOff) stride ∗
      uninitSlots base (startOff + stride) stride n

private theorem ptsToUninit_eq_uninitSlots (base : BitVec 64) (startOff stride n : Nat)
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

private def sliceSlots (base : BitVec 64) (bs : List (BitVec 8)) (startOff stride : Nat) :
    Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (AtomSep.Pure.readSlice bs startOff stride) ∗
      sliceSlots base bs (startOff + stride) stride n

private theorem sliceSlots_eq_ptsTo (base : BitVec 64) (bs : List (BitVec 8))
    (startOff stride n : Nat)
    (hlen : startOff + stride * n ≤ bs.length) (hbnd64 : bs.length ≤ 2 ^ 64) :
    sliceSlots base bs startOff stride n =
      ptsTo (base + BitVec.ofNat 64 startOff) .full (AtomSep.Pure.readSlice bs startOff (stride * n)) := by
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

private theorem leBytes128_readSlice16_2080 {bs : List (BitVec 8)} (hbs : bs.length = 2080)
    {off : Nat} (h : off + 16 ≤ 2080) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      AtomSep.Pure.readSlice bs off 16 :=
  leBytes128_readSlice16 (by omega)

private theorem leBytes128_pair_readSlice32_2080 {bs : List (BitVec 8)} (hbs : bs.length = 2080)
    {off : Nat} (h : off + 32 ≤ 2080) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 0) ++
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice bs off 32) 16) =
      AtomSep.Pure.readSlice bs off 32 :=
  leBytes128_pair_readSlice32 (by omega)

private theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : AtomSep.MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : AtomSep.MachineRegs, rb' = r → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post :=
  h r rfl

private theorem step_to_bytes_seg0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {esBytes : List (BitVec 8)}
    {rb : AtomSep.MachineRegs} {x0Orig x1Orig x30Orig : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hesLen : esBytes.length = 2080)
    (hx0 : rb.x0 = x0Orig) (hx1 : rb.x1 = x1Orig) (hx30 : rb.x30 = x30Orig)
    (hcont : ∀ rb1 : AtomSep.MachineRegs,
      AtomSep.CalleeSavedPreserved rb rb1 →
      rb1.x0 = x0Orig → rb1.x1 = x1Orig → rb1.x30 = x30Orig →
      Reaches onExit
        (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id + 0x108#64)
        (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
          regsOwn rb1 ∗
          ptsTo x0Orig dq esBytes ∗
          sliceSlots x1Orig esBytes 0 32 31 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id + 0x10#64)
      (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb ∗
        ptsTo x0Orig dq esBytes ∗
        uninitSlots x1Orig 0 32 31 ∗ R) post := by
  subst hx0 hx1 hx30
  simp only [uninitSlots, Nat.zero_add, Nat.reduceAdd, BitVec.add_zero, AtomSep.sepConj_emp]
  sym_chunk_steps (chunk := 32) to 0x108
  apply bind_regs2; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hcont rb1 (by subst hrb1; constructor <;> rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  simp +zetaDelta only [sliceSlots, Nat.zero_add, Nat.reduceAdd, Nat.reduceLeDiff,
    BitVec.add_zero, AtomSep.sepConj_emp, leBytes128_pair_readSlice32_2080 hesLen]
  sep_frame

private theorem step_to_bytes_seg1 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {esBytes : List (BitVec 8)}
    {rb : AtomSep.MachineRegs} {x0Orig x1Orig x30Orig : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hesLen : esBytes.length = 2080)
    (hx0 : rb.x0 = x0Orig) (hx1 : rb.x1 = x1Orig) (hx30 : rb.x30 = x30Orig)
    (hcont : ∀ rb2 : AtomSep.MachineRegs,
      AtomSep.CalleeSavedPreserved rb rb2 →
      rb2.x0 = x0Orig → rb2.x1 = x1Orig → rb2.x30 = x30Orig →
      rb2.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice esBytes 1552 16) 0 →
      rb2.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice esBytes 1488 16) 0 →
      Reaches onExit
        (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id + 0x218#64)
        (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
          regsOwn rb2 ∗
          ptsTo x0Orig dq esBytes ∗
          ptsTo (x1Orig + 992#64) .full (AtomSep.Pure.readSlice esBytes 992 32) ∗
          sliceSlots x1Orig esBytes 1024 16 29 ∗
          sliceSlots x1Orig esBytes 1504 16 3 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id + 0x108#64)
      (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb ∗
        ptsTo x0Orig dq esBytes ∗
        ptsToUninit (x1Orig + 992#64) 32 ∗
        uninitSlots x1Orig 1024 16 29 ∗
        uninitSlots x1Orig 1504 16 3 ∗ R) post := by
  subst hx0 hx1 hx30
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_chunk_steps (chunk := 32) to 0x218
  apply bind_regs2; intro rb2 hrb2
  refine Reaches.mono_pre ?_
    (hcont rb2 (by subst hrb2; constructor <;> rfl)
      (by subst hrb2; rfl) (by subst hrb2; rfl) (by subst hrb2; rfl)
      (by subst hrb2; rfl) (by subst hrb2; rfl))
  simp +zetaDelta only [sliceSlots, Nat.reduceAdd, Nat.reduceLeDiff, AtomSep.sepConj_emp,
    leBytes128_pair_readSlice32_2080 hesLen,
    leBytes128_readSlice16_2080 hesLen]
  sep_frame

private theorem step_to_bytes_seg2 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {esBytes : List (BitVec 8)}
    {rb : AtomSep.MachineRegs} {x0Orig x1Orig x30Orig : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hesLen : esBytes.length = 2080)
    (hx0 : rb.x0 = x0Orig) (hx1 : rb.x1 = x1Orig) (hx30 : rb.x30 = x30Orig)
    (hv0 : rb.simd.v0 = word128OfBytesLE (AtomSep.Pure.readSlice esBytes 1552 16) 0)
    (hv2 : rb.simd.v2 = word128OfBytesLE (AtomSep.Pure.readSlice esBytes 1488 16) 0)
    (hcont : ∀ rb3 : AtomSep.MachineRegs,
      AtomSep.CalleeSavedPreserved rb rb3 →
      rb3.x0 = 0xff#64 → rb3.x30 = x30Orig →
      Reaches onExit
        (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id + 0x324#64)
        (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
          regsOwn rb3 ∗
          ptsTo x0Orig dq esBytes ∗
          ptsTo (x1Orig + 1488#64) .full (AtomSep.Pure.readSlice esBytes 1488 16) ∗
          sliceSlots x1Orig esBytes 1552 16 33 ∗ R) post) :
    Reaches onExit
      (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id + 0x218#64)
      (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb ∗
        ptsTo x0Orig dq esBytes ∗
        ptsToUninit (x1Orig + 1488#64) 16 ∗
        uninitSlots x1Orig 1552 16 33 ∗ R) post := by
  subst hx0 hx1 hx30
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_chunk_steps (chunk := 32) to 0x324
  apply bind_regs2; intro rb3 hrb3
  refine Reaches.mono_pre ?_
    (hcont rb3 (by subst hrb3; constructor <;> rfl)
      (by subst hrb3; rfl) (by subst hrb3; rfl))
  simp +zetaDelta only [hv0, hv2, sliceSlots, Nat.reduceAdd, Nat.reduceLeDiff,
    AtomSep.sepConj_emp, leBytes128_readSlice16_2080 hesLen]
  sep_frame

theorem encapsState_to_bytes_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (esBytes : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id)
      (EncapsStateToBytesCtx pl)
      (encapsStateToBytesSpec dq esBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [encapsStateToBytesSpec, EncapsStateToBytesCtx]
  have hpure :
      (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 0 ∗
        (⌜esBytes.length = 2080 ∧ 2080 ≤ rb.x2.toNat⌝ ∗
          ptsTo rb.x0 dq esBytes ∗
          ptsToUninit rb.x1 2080)) =
      (⌜esBytes.length = 2080 ∧ 2080 ≤ rb.x2.toNat⌝ ∗
        (ptsToUninit rb.x1 2080 ∗
          (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
            regsOwn rb ∗
            StackBelow rb.sp 0 ∗
            ptsTo rb.x0 dq esBytes))) := by sep_perm
  rw [hpure]
  refine Reaches.pure_left fun ⟨hesLen, hx2⟩ => ?_
  clear hpure
  refine AtomSep.Reaches_ptsToUninit_va_bound (by omega) fun hx1_va => ?_
  have hsplit_uninit :
      ptsToUninit rb.x1 2080 =
        (uninitSlots rb.x1 0 32 31 ∗
         ptsToUninit (rb.x1 + 992#64) 32 ∗
         uninitSlots rb.x1 1024 16 29 ∗
         ptsToUninit (rb.x1 + 1488#64) 16 ∗
         uninitSlots rb.x1 1504 16 3 ∗
         uninitSlots rb.x1 1552 16 33) := by
    have hu1 : ptsToUninit rb.x1 2080 =
        (ptsToUninit (rb.x1 + BitVec.ofNat 64 0) (32 * 31) ∗
         ptsToUninit (rb.x1 + 992#64) 32 ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 1024) (16 * 29) ∗
         ptsToUninit (rb.x1 + 1488#64) 16 ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 1504) (16 * 3) ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 1552) (16 * 33)) := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
      simp only [BitVec.add_zero]
      rw [show (2080 : Nat) = 992 + 1088 from rfl, AtomSep.ptsToUninit_add (by omega),
          show (1088 : Nat) = 32 + 1056 from rfl, AtomSep.ptsToUninit_add (by omega),
          show (1056 : Nat) = 464 + 592 from rfl, AtomSep.ptsToUninit_add (by omega),
          show (592 : Nat) = 16 + 576 from rfl, AtomSep.ptsToUninit_add (by omega),
          show (576 : Nat) = 48 + 528 from rfl, AtomSep.ptsToUninit_add (by omega)]
      simp only [BitVec.add_assoc]
      rfl
    rw [hu1,
        ptsToUninit_eq_uninitSlots rb.x1 0 32 31 (by omega),
        ptsToUninit_eq_uninitSlots rb.x1 1024 16 29 (by omega),
        ptsToUninit_eq_uninitSlots rb.x1 1504 16 3 (by omega),
        ptsToUninit_eq_uninitSlots rb.x1 1552 16 33 (by omega)]
  rw [hsplit_uninit]
  clear hsplit_uninit
  sym_steps
  sym_branch hbr
  · apply bind_regs2; intro rb0 hrb0
    have hcs0 : AtomSep.CalleeSavedPreserved rb rb0 := by subst hrb0; constructor <;> rfl
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb0 ∗ ptsTo rb.x0 dq esBytes ∗ uninitSlots rb.x1 0 32 31 ∗
        (ptsToUninit (rb.x1 + 992#64) 32 ∗ uninitSlots rb.x1 1024 16 29 ∗
         ptsToUninit (rb.x1 + 1488#64) 16 ∗ uninitSlots rb.x1 1504 16 3 ∗
         uninitSlots rb.x1 1552 16 33 ∗ StackBelow rb.sp 0))
      (by sep_frame) ?_
    refine step_to_bytes_seg0 (dq := dq) (x0Orig := rb.x0) (x1Orig := rb.x1) (x30Orig := rb.x30)
      hesLen (by subst hrb0; rfl) (by subst hrb0; rfl) (by subst hrb0; rfl)
      fun rb1 hcs1 hx0_1 hx1_1 hx30_1 => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb1 ∗ ptsTo rb.x0 dq esBytes ∗ ptsToUninit (rb.x1 + 992#64) 32 ∗
        uninitSlots rb.x1 1024 16 29 ∗ uninitSlots rb.x1 1504 16 3 ∗
        (sliceSlots rb.x1 esBytes 0 32 31 ∗ ptsToUninit (rb.x1 + 1488#64) 16 ∗
         uninitSlots rb.x1 1552 16 33 ∗ StackBelow rb.sp 0))
      (by sep_frame) ?_
    refine step_to_bytes_seg1 (dq := dq) hesLen hx0_1 hx1_1 hx30_1 fun rb2 hcs2 hx0_2 hx1_2 hx30_2 hv0_2 hv2_2 => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
        regsOwn rb2 ∗ ptsTo rb.x0 dq esBytes ∗ ptsToUninit (rb.x1 + 1488#64) 16 ∗
        uninitSlots rb.x1 1552 16 33 ∗
        (sliceSlots rb.x1 esBytes 0 32 31 ∗
         ptsTo (rb.x1 + 992#64) .full (AtomSep.Pure.readSlice esBytes 992 32) ∗
         sliceSlots rb.x1 esBytes 1024 16 29 ∗
         sliceSlots rb.x1 esBytes 1504 16 3 ∗ StackBelow rb.sp 0))
      (by sep_frame) ?_
    refine step_to_bytes_seg2 (dq := dq) hesLen hx0_2 hx1_2 hx30_2 hv0_2 hv2_2 fun rb3 hcs3 hx0_3 hx30_3 => ?_
    have hmerge_full :
        ptsTo rb.x1 .full esBytes =
          (sliceSlots rb.x1 esBytes 0 32 31 ∗
           ptsTo (rb.x1 + 992#64) .full (AtomSep.Pure.readSlice esBytes 992 32) ∗
           sliceSlots rb.x1 esBytes 1024 16 29 ∗
           ptsTo (rb.x1 + 1488#64) .full (AtomSep.Pure.readSlice esBytes 1488 16) ∗
           sliceSlots rb.x1 esBytes 1504 16 3 ∗
           sliceSlots rb.x1 esBytes 1552 16 33) := by
      rw [sliceSlots_eq_ptsTo rb.x1 esBytes 0 32 31 (by omega) (by omega),
          sliceSlots_eq_ptsTo rb.x1 esBytes 1024 16 29 (by omega) (by omega),
          sliceSlots_eq_ptsTo rb.x1 esBytes 1504 16 3 (by omega) (by omega),
          sliceSlots_eq_ptsTo rb.x1 esBytes 1552 16 33 (by omega) (by omega)]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
      simp only [BitVec.add_zero]
      have h0 : (AtomSep.Pure.readSlice esBytes 0 992).length = 992 := AtomSep.Pure.readSlice_length (by omega)
      have h1 : (AtomSep.Pure.readSlice esBytes 992 32).length = 32 := AtomSep.Pure.readSlice_length (by omega)
      have h2 : (AtomSep.Pure.readSlice esBytes 1024 464).length = 464 := AtomSep.Pure.readSlice_length (by omega)
      have h3 : (AtomSep.Pure.readSlice esBytes 1488 16).length = 16 := AtomSep.Pure.readSlice_length (by omega)
      have h4 : (AtomSep.Pure.readSlice esBytes 1504 48).length = 48 := AtomSep.Pure.readSlice_length (by omega)
      have h5 : (AtomSep.Pure.readSlice esBytes 1552 528).length = 528 := AtomSep.Pure.readSlice_length (by omega)
      have hm5 :
          (ptsTo (rb.x1 + 1504#64) .full (AtomSep.Pure.readSlice esBytes 1504 48) ∗
           ptsTo (rb.x1 + 1552#64) .full (AtomSep.Pure.readSlice esBytes 1552 528)) =
          ptsTo (rb.x1 + 1504#64) .full (esBytes.drop 1504) := by
        rw [show rb.x1 + 1552#64 = (rb.x1 + 1504#64) + BitVec.ofNat 64 (AtomSep.Pure.readSlice esBytes 1504 48).length by
              rw [h4, BitVec.add_assoc]; rfl,
            ← AtomSep.ptsTo_append (by rw [h4, h5]; omega)]
        congr 1; dsimp only [AtomSep.Pure.readSlice]
        rw [show (esBytes.drop 1552).take 528 = esBytes.drop 1552 by
              apply List.take_of_length_le; rw [List.length_drop]; omega,
            show esBytes.drop 1552 = (esBytes.drop 1504).drop 48 by rw [List.drop_drop],
            List.take_append_drop]
      have hm4 :
          (ptsTo (rb.x1 + 1488#64) .full (AtomSep.Pure.readSlice esBytes 1488 16) ∗
           ptsTo (rb.x1 + 1504#64) .full (esBytes.drop 1504)) =
          ptsTo (rb.x1 + 1488#64) .full (esBytes.drop 1488) := by
        rw [show rb.x1 + 1504#64 = (rb.x1 + 1488#64) + BitVec.ofNat 64 (AtomSep.Pure.readSlice esBytes 1488 16).length by
              rw [h3, BitVec.add_assoc]; rfl,
            ← AtomSep.ptsTo_append (by rw [h3, List.length_drop]; omega)]
        congr 1; dsimp only [AtomSep.Pure.readSlice]
        rw [show esBytes.drop 1504 = (esBytes.drop 1488).drop 16 by rw [List.drop_drop],
            List.take_append_drop]
      have hm3 :
          (ptsTo (rb.x1 + 1024#64) .full (AtomSep.Pure.readSlice esBytes 1024 464) ∗
           ptsTo (rb.x1 + 1488#64) .full (esBytes.drop 1488)) =
          ptsTo (rb.x1 + 1024#64) .full (esBytes.drop 1024) := by
        rw [show rb.x1 + 1488#64 = (rb.x1 + 1024#64) + BitVec.ofNat 64 (AtomSep.Pure.readSlice esBytes 1024 464).length by
              rw [h2, BitVec.add_assoc]; rfl,
            ← AtomSep.ptsTo_append (by rw [h2, List.length_drop]; omega)]
        congr 1; dsimp only [AtomSep.Pure.readSlice]
        rw [show esBytes.drop 1488 = (esBytes.drop 1024).drop 464 by rw [List.drop_drop],
            List.take_append_drop]
      have hm2 :
          (ptsTo (rb.x1 + 992#64) .full (AtomSep.Pure.readSlice esBytes 992 32) ∗
           ptsTo (rb.x1 + 1024#64) .full (esBytes.drop 1024)) =
          ptsTo (rb.x1 + 992#64) .full (esBytes.drop 992) := by
        rw [show rb.x1 + 1024#64 = (rb.x1 + 992#64) + BitVec.ofNat 64 (AtomSep.Pure.readSlice esBytes 992 32).length by
              rw [h1, BitVec.add_assoc]; rfl,
            ← AtomSep.ptsTo_append (by rw [h1, List.length_drop]; omega)]
        congr 1; dsimp only [AtomSep.Pure.readSlice]
        rw [show esBytes.drop 1024 = (esBytes.drop 992).drop 32 by rw [List.drop_drop],
            List.take_append_drop]
      have hm1 :
          (ptsTo rb.x1 .full (AtomSep.Pure.readSlice esBytes 0 992) ∗
           ptsTo (rb.x1 + 992#64) .full (esBytes.drop 992)) =
          ptsTo rb.x1 .full esBytes := by
        rw [show rb.x1 + 992#64 = rb.x1 + BitVec.ofNat 64 (AtomSep.Pure.readSlice esBytes 0 992).length by
              rw [h0],
            ← AtomSep.ptsTo_append (by rw [h0, List.length_drop]; omega)]
        congr 1; dsimp only [AtomSep.Pure.readSlice]
        rw [List.drop_zero, List.take_append_drop]
      rw [hm5, hm4, hm3, hm2, hm1]
    have hperm_out :
        (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
          regsOwn rb3 ∗ ptsTo rb.x0 dq esBytes ∗
          ptsTo (rb.x1 + 1488#64) .full (AtomSep.Pure.readSlice esBytes 1488 16) ∗
          sliceSlots rb.x1 esBytes 1552 16 33 ∗
          (sliceSlots rb.x1 esBytes 0 32 31 ∗
           ptsTo (rb.x1 + 992#64) .full (AtomSep.Pure.readSlice esBytes 992 32) ∗
           sliceSlots rb.x1 esBytes 1024 16 29 ∗
           sliceSlots rb.x1 esBytes 1504 16 3 ∗ StackBelow rb.sp 0)) =
        (CodeAtomLoaded rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom pl ∗
          regsOwn rb3 ∗ ptsTo rb.x0 dq esBytes ∗ StackBelow rb.sp 0 ∗
          (sliceSlots rb.x1 esBytes 0 32 31 ∗
           ptsTo (rb.x1 + 992#64) .full (AtomSep.Pure.readSlice esBytes 992 32) ∗
           sliceSlots rb.x1 esBytes 1024 16 29 ∗
           ptsTo (rb.x1 + 1488#64) .full (AtomSep.Pure.readSlice esBytes 1488 16) ∗
           sliceSlots rb.x1 esBytes 1504 16 3 ∗
           sliceSlots rb.x1 esBytes 1552 16 33)) := by sep_perm
    rw [hperm_out, ← hmerge_full]
    clear hperm_out hmerge_full
    have hcs_all : AtomSep.CalleeSavedPreserved rb rb3 :=
      AtomSep.CalleeSavedPreserved.trans hcs0
        (AtomSep.CalleeSavedPreserved.trans hcs1 (AtomSep.CalleeSavedPreserved.trans hcs2 hcs3))
    have hrb3_eta :
        ({ rb3 with x0 := 255#64, simd := { rb3.simd with v0 := rb3.simd.v0 } } : AtomSep.MachineRegs) = rb3 := by
      cases rb3 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s =>
      cases s; dsimp only at hx0_3 ⊢; subst hx0_3; rfl
    sym_step
    refine AtomSep.Reaches.ret hx30_3 hcs_all ?_
    simp only [← hcs_all.sp_eq, hx0_3, hrb3_eta, AtomSep.pure_true, AtomSep.emp_sepConj]
    sep_frame
  · exfalso; simp [BitVec.le_def] at hbr; omega

theorem encapsState_to_bytes_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [AtomSep.SepPersistent ctx]
    (hctx : ctx ⊢ EncapsStateToBytesCtx pl)
    (hsym : pl.symAddr encapsStateToBytesSym =
      pl.atomAddr rNvMs5_NtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental5typesINtB5_11EncapsStateKj3_NtNtNtNtBb_6vector4neon11vector_type13SIMD128VectorE8to_bytesBbAtom.id := by decide)
    (dq : Dfrac) (esBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr encapsStateToBytesSym) ctx
      (encapsStateToBytesSpec dq esBytes) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hctx (encapsState_to_bytes_atom_ok onExit pl dq esBytes)

/-! ## 2. Pure Bridges to `Layer0.EncapsStateToBytes` & Textbook FIPS 203 `mlkem768Encaps2Fips` -/

/-- `encapsStateBytes rHat e2 m` always has length `2080` when `m.length = 32`, discharging the
    length precondition of `encapsStateToBytesSpec`. -/
theorem encapsStateBytes_valid_len (rHat : Array Poly) (e2 : Poly) {m : List (BitVec 8)}
    (hm : m.length = 32) :
    (encapsStateBytes rHat e2 m).length = 2080 :=
  encapsStateBytes_length rHat e2 hm

/-- Under `EsWellFormed es.toList`, `mlkem768Incremental.encaps2 es ek` equals the pure textbook
    FIPS 203 `mlkem768Encaps2Fips es.toList ek.toList` byte-for-byte. -/
theorem mlkem768Incremental_encaps2_eq_fips
    (es : List.Vector (BitVec 8) 2080) (ek : List.Vector (BitVec 8) 1152)
    (hwf : EsWellFormed es.toList) :
    (mlkem768Incremental.encaps2 es ek).toList = mlkem768Encaps2Fips es.toList ek.toList := by
  rw [mlkem768Incremental_encaps2_toList]
  exact mlkem768Encaps2List_eq_fips_of_esWellFormed hwf ek.toList

/-- Every `es` produced by `mlkem768Incremental.encaps1` satisfies `EsWellFormed` and therefore
    agrees with textbook FIPS 203 `mlkem768Encaps2Fips`. -/
theorem mlkem768Incremental_encaps2_eq_fips_of_encaps1
    {hdr : List (BitVec 8)} {rand : List.Vector (BitVec 8) 32}
    {ct1 : List.Vector (BitVec 8) 960} {es : List.Vector (BitVec 8) 2080}
    {ss : List.Vector (BitVec 8) 32}
    (h1 : mlkem768Incremental.encaps1 hdr rand = some (ct1, es, ss))
    (ek : List.Vector (BitVec 8) 1152) :
    (mlkem768Incremental.encaps2 es ek).toList = mlkem768Encaps2Fips es.toList ek.toList :=
  mlkem768Incremental_encaps2_eq_fips es ek (esWellFormed_of_encaps1 h1)

end LibsignalBinary.Proofs.Crypto.MlKem.PolyNeon
