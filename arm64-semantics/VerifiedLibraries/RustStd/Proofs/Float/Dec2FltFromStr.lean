/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltModel
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltRne
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltBase
public import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltLemire
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.Pure.Float.Dec2FltTables
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltDecimal
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltParse
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrV4
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrV4Ops
import VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStrWpV4
import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `<f64 as core::str::traits::FromStr>::from_str` (`VerifiedLibraries.RustStd.Proofs.Float.Dec2FltFromStr`)

Verifies `<f64 as core::str::traits::FromStr>::from_str` (`f64FromStrAtom` / `f64FromStrSym`)
on validated decimal float literals `lit : DecFloatLit` via ProofLib V4 (`Dec2FltFromStrV4`,
`Dec2FltFromStrWpV4`), composing `parse_number_sym_ok`, `compute_float_atom_ok`,
`parse_decimal_seq_sym_ok`, `decimal_seq_{right_shift,left_shift,round}_sym_ok`,
`pureFloatParseModel_decFloatLit`, and `decToF64_roundsTiesToEven` (IEEE 754-2008 §4.3.1
round-to-nearest-even).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.Pure.Float.Dec2Flt

/-! ## 1. Contract, Link-Placement Bundle, & Preserved Surface -/

abbrev f64FromStrStackNeed : Nat := 1728

/-- Combined link-placement hypotheses for `<f64 as FromStr>::from_str`. -/
structure F64FromStrPlacement (pl : LinkPlacement) : Prop extends
    Dec2FltLemirePlacement pl, Dec2FltDecimalPlacement pl

/-- Persistent code, GOT, and `.rodata` context for `<f64 as FromStr>::from_str`. -/
@[expose] def F64FromStrLoadedCtx (pl : LinkPlacement) : SepProp :=
  Dec2FltLemireLoadedCtx pl ∗ Dec2FltDecimalLoadedCtx pl

instance instSepPersistentF64FromStrLoadedCtx (pl : LinkPlacement) :
    SepPersistent (F64FromStrLoadedCtx pl) := by
  unfold F64FromStrLoadedCtx
  infer_instance

/-- ABI contract for `<f64 as core::str::traits::FromStr>::from_str` (`dec2flt`) on validated
    decimal float literals `lit : DecFloatLit` (`1728` B stack = `880` B own +
    `848` B `parse_decimal_seq`). -/
@[expose] def f64FromStrSpec
    (outPtr strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit) : AbiSpec where
  stackNeed := f64FromStrStackNeed
  pre := fun rb =>
    let sBs := lit.bytes
    ⌜rb.x8 = outPtr ∧
      rb.x0 = strPtr ∧
      rb.x1 = BitVec.ofNat 64 sBs.length ∧
      lit.Valid ∧
      outPtr ≠ 0#64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 16 ≤ 2 ^ 64 ∧
      strPtr ≠ 0#64 ∧
      strPtr.toNat + sBs.length ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 16 ∗
    ptsTo strPtr dq sBs
  post := fun _ _ =>
    let bits := decToF64 lit.isNeg lit.sig lit.decExp
    ptsTo outPtr .full [0#8] ∗
    ptsToUninit (outPtr + 1#64) 7 ∗
    ptsToU64 (outPtr + 8#64) .full bits ∗
    ptsTo strPtr dq lit.bytes

#derive_abi_frames f64FromStrSpec

@[expose] def FfsSavedSpills (rb0 : MachineRegs) : SepProp :=
  ptsToU64 ((rb0.sp - 880#64) + 784#64) .full rb0.x29 ∗
  ptsToU64 ((rb0.sp - 880#64) + 792#64) .full rb0.x30 ∗
  ptsToU64 ((rb0.sp - 880#64) + 800#64) .full rb0.x28 ∗
  ptsToU64 ((rb0.sp - 880#64) + 808#64) .full rb0.x27 ∗
  ptsToU64 ((rb0.sp - 880#64) + 816#64) .full rb0.x26 ∗
  ptsToU64 ((rb0.sp - 880#64) + 824#64) .full rb0.x25 ∗
  ptsToU64 ((rb0.sp - 880#64) + 832#64) .full rb0.x24 ∗
  ptsToU64 ((rb0.sp - 880#64) + 840#64) .full rb0.x23 ∗
  ptsToU64 ((rb0.sp - 880#64) + 848#64) .full rb0.x22 ∗
  ptsToU64 ((rb0.sp - 880#64) + 856#64) .full rb0.x21 ∗
  ptsToU64 ((rb0.sp - 880#64) + 864#64) .full rb0.x20 ∗
  ptsToU64 ((rb0.sp - 880#64) + 872#64) .full rb0.x19

@[expose] def FfsSimdSaved (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

@[expose, reducible] def ffsExitPost (rb0 : MachineRegs)
    (outPtr strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit) : BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb',
      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp f64FromStrStackNeed ∗
      (ptsTo outPtr .full [0#8] ∗
       ptsToUninit (outPtr + 1#64) 7 ∗
       ptsToU64 (outPtr + 8#64) .full (decToF64 lit.isNeg lit.sig lit.decExp) ∗
       ptsTo strPtr dq lit.bytes)

/-! ## 2. Private `.rodata` Table Certificates -/

private theorem pow10F64_346Atom_eq :
    pow10F64_346Atom = lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_346Atom := rfl

private theorem intPow10_0Atom_eq :
    intPow10_0Atom = lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_0Atom := rfl

private theorem oneE22Atom_eq :
    oneE22Atom = cst8_off0Atom := rfl

private theorem shiftTable32Atom_eq :
    shiftTable32Atom = lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_32Atom := rfl

private theorem pow10F64_slice {k : Nat} (hk : k < 23) :
    ((pow10F64_346Atom.bytes.take 184).drop (8 * k)).take 8 = Arm64.leBytes64 (pow10F64 k) := by
  rw [pow10F64_346Atom_eq]
  have hall : (List.range 23).all (fun j =>
      ((lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_346Atom.bytes.take 184).drop (8 * j)).take 8 ==
        Arm64.leBytes64 (pow10F64 j)) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hk))

private theorem intPow10_slice {k : Nat} (hk : k < 16) :
    ((intPow10_0Atom.bytes.take 128).drop (8 * k)).take 8 = Arm64.leBytes64 (intPow10 k) := by
  rw [intPow10_0Atom_eq]
  have hall : (List.range 16).all (fun j =>
      ((lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_0Atom.bytes.take 128).drop (8 * j)).take 8 ==
        Arm64.leBytes64 (intPow10 j)) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hk))

private theorem oneE22_bytes_eq :
    oneE22Atom.bytes = Arm64.leBytes64 oneE22 := by
  rw [oneE22Atom_eq]; decide +kernel

private theorem shiftTable_getD {k : Nat} (hk : k < 19) :
    (shiftTable32Atom.bytes.take 19).getD k 0#8 = shiftTable k := by
  rw [shiftTable32Atom_eq]
  have hall : (List.range 19).all (fun j =>
      (lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_32Atom.bytes.take 19).getD j 0#8 == shiftTable j) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hk))

private theorem pow10F64_meta :
    pow10F64_346Atom.relocs = [] ∧ pow10F64_346Atom.bytes.length = pow10F64_346Atom.size ∧
      184 ≤ pow10F64_346Atom.bytes.length ∧ pow10F64_346Atom.bytes.length ≤ 2 ^ 64 := by
  rw [pow10F64_346Atom_eq]; decide +kernel

private theorem intPow10_meta :
    intPow10_0Atom.relocs = [] ∧ intPow10_0Atom.bytes.length = intPow10_0Atom.size ∧
      128 ≤ intPow10_0Atom.bytes.length ∧ intPow10_0Atom.bytes.length ≤ 2 ^ 64 := by
  rw [intPow10_0Atom_eq]; decide +kernel

private theorem oneE22_meta :
    oneE22Atom.relocs = [] ∧ oneE22Atom.bytes.length = 8 ∧ oneE22Atom.size = 8 := by
  rw [oneE22Atom_eq]; decide

private theorem shiftTable_meta :
    shiftTable32Atom.relocs = [] ∧ shiftTable32Atom.bytes.length = shiftTable32Atom.size ∧
      19 ≤ shiftTable32Atom.bytes.length ∧ shiftTable32Atom.bytes.length ≤ 2 ^ 64 := by
  rw [shiftTable32Atom_eq]; decide +kernel

private theorem roDataAtom_ptsTo_take_and_va (atom : ObjDataAtom) (pl : LinkPlacement) (n : Nat)
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size)
    (hle : n ≤ atom.bytes.length) (hsz : atom.bytes.length ≤ 2 ^ 64) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + n ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded (atom.bytes.take n) := by
  have hdup : RODataAtomLoaded atom pl ⊢ RODataAtomLoaded atom pl ∗ RODataAtomLoaded atom pl := by
    sep_perm
  refine Entails.trans hdup (sepConj_mono ?_ ?_)
  · refine Entails.trans (roDataAtomLoaded_bounds atom pl) (pure_elim fun ⟨_, h48⟩ => ?_)
    have h48_64 : (2 ^ 48 : Nat) ≤ 2 ^ 64 := by decide
    exact pure_intro (by omega)
  · refine Entails.trans (roDataAtomLoaded_noRelocs hnorel hlen) ?_
    have hsplit : atom.bytes = atom.bytes.take n ++ atom.bytes.drop n :=
      (List.take_append_drop n atom.bytes).symm
    conv => lhs; rw [hsplit]
    rw [ptsTo_append (by rw [← List.length_append, ← hsplit]; exact hsz)]
    exact sepConj_elim_left _ _

private theorem roDataAtom_ptsTo_and_va (atom : ObjDataAtom) (pl : LinkPlacement)
    (hnorel : atom.relocs = []) (hlen : atom.bytes.length = atom.size) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have hdup : RODataAtomLoaded atom pl ⊢ RODataAtomLoaded atom pl ∗ RODataAtomLoaded atom pl := by
    sep_perm
  refine Entails.trans hdup (sepConj_mono ?_ (roDataAtomLoaded_noRelocs hnorel hlen))
  refine Entails.trans (roDataAtomLoaded_bounds atom pl) (pure_elim fun ⟨_, h48⟩ => ?_)
  exact pure_intro (Nat.le_trans h48 (by decide))

private theorem readCallConvArgs_ccSret2 (rb : MachineRegs) :
    readCallConvArgs ccSret2 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x8] := rfl

/-! ## 3. Whole-Function V4 Contract & IEEE 754 RNE Wrapper -/

/-- `f64FromStrAtom` satisfies `f64FromStrSpec`. -/
theorem f64_from_str_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hpl : F64FromStrPlacement pl)
    (outPtr strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit) :
    AbiCallOk onExit
      (pl.atomAddr f64FromStrAtom.id)
      (F64FromStrLoadedCtx pl)
      (f64FromStrSpec outPtr strPtr dq lit) := by
  let ctx : SepProp := F64FromStrLoadedCtx pl
  let roCtx : SepProp :=
    RODataAtomLoaded pow10F64_346Atom pl ∗
    RODataAtomLoaded intPow10_0Atom pl ∗
    RODataAtomLoaded oneE22Atom pl ∗
    RODataAtomLoaded shiftTable32Atom pl
  haveI : SepPersistent roCtx := by dsimp only [roCtx]; infer_instance
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun s =>
        if s = 10 then pl.atomAddr pow10F64_346Atom.id
        else if s = 11 then pl.atomAddr intPow10_0Atom.id
        else if s = 12 then pl.atomAddr oneE22Atom.id
        else pl.atomAddr shiftTable32Atom.id
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccId_sret 2 ∧
          ∃ ab0, spec = parseNumberV4Spec ab0 (strPtr + BitVec.ofNat 64 lit.sign.bytes.length) dq lit.unsignedBytes) ∨
        (sym = 1 ∧ cc = ccId_gpr 2 2 ∧ spec = computeFloatV4Spec) ∨
        (sym = 2 ∧ cc = ccId_sret 2 ∧
          ∃ ab0 num, spec = parseDecimalSeqFromOptNumV4Spec ab0 (strPtr + BitVec.ofNat 64 lit.sign.bytes.length) dq lit.unsignedBytes (some num)) ∨
        (sym = 3 ∧ cc = ccId_gpr 2 0 ∧ ∃ ab0 ds sh, spec = decRightShiftV4Spec ab0 ds sh) ∨
        (sym = 4 ∧ cc = ccId_gpr 2 0 ∧ ∃ ab0 ds sh, spec = decLeftShiftV4Spec ab0 ds sh) ∨
        (sym = 5 ∧ cc = ccId_gpr 1 1 ∧ ∃ ab0 ds, spec = decRoundV4Spec ab0 ds)
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_sret 2
      pre := fun args =>
        ⌜args = [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 lit.bytes.length), .int .w64 outPtr] ∧
          lit.Valid⌝ ∗
        (roCtx ∗ ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes)
      post := fun _ rets =>
        ⌜rets = []⌝ ∗
        ptsTo outPtr .full [0#8] ∗
        ptsToUninit (outPtr + 1#64) 7 ∗
        ptsToU64 (outPtr + 8#64) .full (decToF64 lit.isNeg lit.sig lit.decExp) ∗
        ptsTo strPtr dq lit.bytes }
  have hLower :
      Arm64AbiLowerSoundTermNoTpidrMod16 onExit (pl.atomAddr f64FromStrAtom.id) ctx envCtx
        ccSret2 f64FromStrStackNeed .sysv (fun _ => 0) f64FromStr_l2 := by
    refine f64FromStr_lower_l2 onExit pl ctx envCtx hpl.toDec2FltLemirePlacement
      (by dsimp only [ctx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
      ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl
    · intro spec hc
      rcases hc with ⟨_, _, ab0, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try exact nomatch h
      exact parseNumber_fnSpecAt_of_abiCallOk ab0 _ dq lit.unsignedBytes
        (parse_number_sym_ok hpl.toDec2FltLemirePlacement
          (by dsimp only [ctx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
          ab0 _ dq lit.unsignedBytes)
    · intro spec hc
      rcases hc with ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try exact nomatch h
      exact computeFloat_fnSpecAt_of_abiCallOk
        (AbiCallOk.mono_ctx
          (by dsimp only [ctx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
          (compute_float_atom_ok onExit pl hpl.toDec2FltLemirePlacement))
    · intro spec hc
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ab0, num, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try exact nomatch h
      exact parseDecimalSeqFromOptNum_fnSpecAt_of_abiCallOk ab0 _ dq lit.unsignedBytes (some num)
        (parse_decimal_seq_sym_ok hpl.toDec2FltDecimalPlacement
          (by dsimp only [ctx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
          ab0 _ dq lit.unsignedBytes)
    · intro spec hc
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ab0, ds, sh, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> try exact nomatch h
      exact decRightShift_fnSpecAt_of_abiCallOk ab0 ds sh
        (decimal_seq_right_shift_sym_ok hpl.toDec2FltDecimalPlacement
          (by dsimp only [ctx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
          ab0 ds sh)
    · intro spec hc
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ab0, ds, sh, rfl⟩ | ⟨h, _⟩ <;> try exact nomatch h
      exact decLeftShift_fnSpecAt_of_abiCallOk ab0 ds sh
        (decimal_seq_left_shift_sym_ok hpl.toDec2FltDecimalPlacement
          (by dsimp only [ctx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
          ab0 ds sh)
    · intro spec hc
      rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ab0, ds, rfl⟩ <;> try exact nomatch h
      exact decRound_fnSpecAt_of_abiCallOk ab0 ds
        (decimal_seq_round_sym_ok hpl.toDec2FltDecimalPlacement
          (by dsimp only [ctx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
          ab0 .full ds)
  have hWithRo :
      AbiCallOk onExit (pl.atomAddr f64FromStrAtom.id) ctx
        (AbiSpec.withPersCtx roCtx (f64FromStrSpec outPtr strPtr dq lit)) := by
    refine abiCallOk_of_regionLiftTerm_abiSpec_noTpidrWith (U := SepProp) (stSpec := shallowStateOfSep)
      (rv := { entry := f64FromStr_l2.entry, bodyBlocks := [], exits := [] })
      (pre := fun ab args w =>
        args = [.int .w64 strPtr, .int .w64 (BitVec.ofNat 64 lit.bytes.length), .int .w64 outPtr] ∧
        lit.Valid ∧
        (pl.atomAddr pow10F64_346Atom.id).toNat + 184 ≤ 2 ^ 64 ∧
        (pl.atomAddr intPow10_0Atom.id).toNat + 128 ≤ 2 ^ 64 ∧
        w = ⟨memStateEmpty,
          allocaRes f64FromStr_l2.allocas ab ∗
          ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes ∗
          ptsTo (pl.atomAddr pow10F64_346Atom.id) .discarded (pow10F64_346Atom.bytes.take 184) ∗
          ptsTo (pl.atomAddr intPow10_0Atom.id) .discarded (intPow10_0Atom.bytes.take 128) ∗
          ptsTo (pl.atomAddr oneE22Atom.id) .discarded oneE22Atom.bytes ∗
          ptsTo (pl.atomAddr shiftTable32Atom.id) .discarded (shiftTable32Atom.bytes.take 19)⟩)
      (exitPost := fun _ _ _ => False) (v4Spec := v4Spec)
      (Nat.le_refl f64FromStrStackNeed) ?_ ?_ hLower ?_ ?_ rfl (fun _ _ _ _ h => h)
    · intro rb
      dsimp only [AbiSpec.withPersCtx, f64FromStrSpec, v4Spec]
      rw [readCallConvArgs_ccSret2]
      refine Entails.trans (by sep_perm :
          roCtx ∗ (⌜rb.x8 = outPtr ∧ rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 lit.bytes.length ∧
            lit.Valid ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 16 ≤ 2 ^ 64 ∧
            strPtr ≠ 0#64 ∧ strPtr.toNat + lit.bytes.length ≤ 2 ^ 64⌝ ∗
            ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes) ⊢
          ⌜rb.x8 = outPtr ∧ rb.x0 = strPtr ∧ rb.x1 = BitVec.ofNat 64 lit.bytes.length ∧
            lit.Valid ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 16 ≤ 2 ^ 64 ∧
            strPtr ≠ 0#64 ∧ strPtr.toNat + lit.bytes.length ≤ 2 ^ 64⌝ ∗
            (roCtx ∗ ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes)) ?_
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hV, _⟩ => ?_
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono (pure_intro ⟨by rw [hx0, hx1, hx8], hV⟩) (Entails.refl _))
    · intro _ _
      dsimp only [AbiSpec.withPersCtx, f64FromStrSpec, v4Spec]
      exact sepConj_elim_right _ _
    · intro args ab _
      dsimp only [v4Spec, roCtx]
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun ⟨hargs, hV⟩ => ?_
      have ⟨hR1, hEq1, hGe1, hSz1⟩ := pow10F64_meta
      have ⟨hR2, hEq2, hGe2, hSz2⟩ := intPow10_meta
      have ⟨hR3, hL3, hS3⟩ := oneE22_meta
      have ⟨hR4, hEq4, hGe4, hSz4⟩ := shiftTable_meta
      have hRo1 := roDataAtom_ptsTo_take_and_va pow10F64_346Atom pl 184 hR1 hEq1 hGe1 hSz1
      have hRo2 := roDataAtom_ptsTo_take_and_va intPow10_0Atom pl 128 hR2 hEq2 hGe2 hSz2
      have hRo3 := roDataAtom_ptsTo_and_va oneE22Atom pl hR3 (by omega)
      have hRo4 := roDataAtom_ptsTo_take_and_va shiftTable32Atom pl 19 hR4 hEq4 hGe4 hSz4
      refine Entails.trans (sepConj_mono_left _
        (sepConj_mono_left _ (sepConj_mono hRo1 (sepConj_mono hRo2 (sepConj_mono hRo3 hRo4))))) ?_
      refine Entails.trans (by sep_perm :
          _ ⊢ ⌜(pl.atomAddr pow10F64_346Atom.id).toNat + 184 ≤ 2 ^ 64⌝ ∗
            ⌜(pl.atomAddr intPow10_0Atom.id).toNat + 128 ≤ 2 ^ 64⌝ ∗
            ⌜(pl.atomAddr oneE22Atom.id).toNat + oneE22Atom.size ≤ 2 ^ 64⌝ ∗
            ⌜(pl.atomAddr shiftTable32Atom.id).toNat + 19 ≤ 2 ^ 64⌝ ∗
            (allocaRes f64FromStr_l2.allocas ab ∗
             ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes ∗
             ptsTo (pl.atomAddr pow10F64_346Atom.id) .discarded (pow10F64_346Atom.bytes.take 184) ∗
             ptsTo (pl.atomAddr intPow10_0Atom.id) .discarded (intPow10_0Atom.bytes.take 128) ∗
             ptsTo (pl.atomAddr oneE22Atom.id) .discarded oneE22Atom.bytes ∗
             ptsTo (pl.atomAddr shiftTable32Atom.id) .discarded (shiftTable32Atom.bytes.take 19))) ?_
      refine pure_sepConj_elim_left fun hVa1 => ?_
      refine pure_sepConj_elim_left fun hVa2 => ?_
      refine pure_sepConj_elim_left fun _ => ?_
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans ?_
        (sepExists_intro _ ⟨memStateEmpty,
          allocaRes f64FromStr_l2.allocas ab ∗
          ptsToUninit outPtr 16 ∗ ptsTo strPtr dq lit.bytes ∗
          ptsTo (pl.atomAddr pow10F64_346Atom.id) .discarded (pow10F64_346Atom.bytes.take 184) ∗
          ptsTo (pl.atomAddr intPow10_0Atom.id) .discarded (intPow10_0Atom.bytes.take 128) ∗
          ptsTo (pl.atomAddr oneE22Atom.id) .discarded oneE22Atom.bytes ∗
          ptsTo (pl.atomAddr shiftTable32Atom.id) .discarded (shiftTable32Atom.bytes.take 19)⟩)
      refine pure_sepConj_intro_left ⟨hargs, hV, hVa1, hVa2, rfl⟩ ?_
      rw [shallow_interpWorld_sep, memStateEmpty_interp, emp_sepConj]
      exact Entails.refl _
    · intro args ab w0 hMod ⟨hargs, hV, hVa1, hVa2, hw0⟩
      subst hargs hw0
      dsimp only [v4Spec]
      refine regionLiftTerm_of_wpFnTerm_sep ?_
      have ⟨_, _, hGe1, _⟩ := pow10F64_meta
      have ⟨_, _, hGe2, _⟩ := intPow10_meta
      have ⟨_, _, hGe4, _⟩ := shiftTable_meta
      rw [oneE22_bytes_eq]
      have hwp := f64FromStr_wp_ok envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
        outPtr strPtr
        (pl.atomAddr pow10F64_346Atom.id) (pl.atomAddr intPow10_0Atom.id)
        (pl.atomAddr oneE22Atom.id) (pl.atomAddr shiftTable32Atom.id)
        dq lit (pow10F64_346Atom.bytes.take 184) (intPow10_0Atom.bytes.take 128) (shiftTable32Atom.bytes.take 19)
        hV (hMod 0)
        (Or.inl ⟨rfl, rfl, ab 0, rfl⟩)
        (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
        (fun num => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0, num, rfl⟩)))
        (fun ds sh => Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0, ds, sh, rfl⟩))))
        (fun ds sh => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0, ds, sh, rfl⟩)))))
        (fun ds => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0, ds, rfl⟩)))))
        rfl rfl rfl rfl
        (List.length_take_of_le hGe1) hVa1 (fun k hk => pow10F64_slice hk)
        (List.length_take_of_le hGe2) hVa2 (fun k hk => intPow10_slice hk)
        (List.length_take_of_le hGe4) (fun k hk => shiftTable_getD hk)
      refine Entails.trans hwp
        (wpFnTerm_mono arm64V4Arch .erased envCtx { tlsBase := 0#64 } f64FromStr_l2 ab
          (fun rets => bupd_mono (by sep_perm))
          (fun _ => pure_elim fun h => h.elim)
          (fun _ _ h => h) _)
  exact AbiCallOk.mono_ctx
    (by dsimp only [ctx, roCtx, F64FromStrLoadedCtx, Dec2FltLemireLoadedCtx, Dec2FltDecimalLoadedCtx]; sep_perm)
    (AbiCallOk.absorb_pers_ctx hWithRo)

/-- Symbol-level `@[fn_spec]` contract for `<f64 as core::str::traits::FromStr>::from_str`. -/
@[fn_spec "_RNvXs2_NtNtCs2kXltWtc1W_4core3num11float_parsedNtNtNtB9_3str6traits7FromStr8from_str"]
theorem f64_from_str_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : F64FromStrPlacement pl)
    (hctx : ctx ⊢ F64FromStrLoadedCtx pl)
    (outPtr strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit) :
    AbiCallOk onExit
      (pl.symAddr f64FromStrSym)
      ctx (f64FromStrSpec outPtr strPtr dq lit) := by
  rw [hpl.sym_float_from_str]
  exact AbiCallOk.mono_ctx hctx (f64_from_str_atom_ok onExit pl hpl outPtr strPtr dq lit)

/-- Declarative IEEE 754-2008 §4.3.1 round-to-nearest-even contract for
    `<f64 as core::str::traits::FromStr>::from_str`: writes `Ok(bits)` to `outPtr`
    where `F64RoundsTiesToEven lit.isNeg lit.sig lit.decExp bits`. -/
@[expose] def f64FromStrRneSpec
    (outPtr strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit) : AbiSpec where
  stackNeed := f64FromStrStackNeed
  pre := (f64FromStrSpec outPtr strPtr dq lit).pre
  post := fun _ _ =>
    ∃ₛ bits : BitVec 64,
      ⌜F64RoundsTiesToEven lit.isNeg lit.sig lit.decExp bits⌝ ∗
      ptsTo outPtr .full [0#8] ∗
      ptsToUninit (outPtr + 1#64) 7 ∗
      ptsToU64 (outPtr + 8#64) .full bits ∗
      ptsTo strPtr dq lit.bytes

#derive_abi_frames f64FromStrRneSpec

/-- Symbol-level IEEE 754-2008 §4.3.1 round-to-nearest-even contract for
    `<f64 as core::str::traits::FromStr>::from_str`, composing `f64_from_str_sym_ok`
    with `decToF64_roundsTiesToEven`. -/
theorem f64_from_str_rne_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : F64FromStrPlacement pl)
    (hctx : ctx ⊢ F64FromStrLoadedCtx pl)
    (outPtr strPtr : BitVec 64) (dq : Dfrac) (lit : DecFloatLit) :
    AbiCallOk onExit
      (pl.symAddr f64FromStrSym)
      ctx (f64FromStrRneSpec outPtr strPtr dq lit) := by
  refine AbiCallOk.conseq (spec := f64FromStrSpec outPtr strPtr dq lit)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (f64_from_str_sym_ok hpl hctx outPtr strPtr dq lit)
  dsimp only [f64FromStrSpec, f64FromStrRneSpec]
  refine Entails.trans ?_ (sepExists_intro _ (decToF64 lit.isNeg lit.sig lit.decExp))
  exact pure_sepConj_intro_left (decToF64_roundsTiesToEven lit.isNeg lit.sig lit.decExp)
    Entails.rfl

end VerifiedLibraries.RustStd
end
