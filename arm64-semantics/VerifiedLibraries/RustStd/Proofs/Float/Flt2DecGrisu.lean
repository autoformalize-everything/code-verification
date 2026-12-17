/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecGrisu
import VerifiedLibraries.RustStd.Generated.RustStdAtoms
meta import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4Pure
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisuV4Wp
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics

/-!
# Grisu3 Shortest-Decimal Formatter Proof (`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisu`)

ProofLib V4 proof of Rust 1.98.1
`core::num::imp::flt2dec::strategy::grisu::format_shortest_opt` against the pure mirror
`VerifiedLibraries.RustStd.Pure.Float.grisuShortest`, registering
`@[fn_spec "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_opt"]`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

public section

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib
open VerifiedLibraries.RustStd.Pure.Float

/-! ## 1. Reified Atoms, Layouts, & Specification -/

@[expose] def grisuFormatShortestAtom : CodeAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_optAtom"

@[expose] def grisuCachedPow10Atom : ObjDataAtom :=
  reify_gen_atom% "VerifiedLibraries.RustStd.rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu12CACHED_POW10Atom"

abbrev grisuFormatShortestSym : String :=
  "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_opt"

abbrev grisuCachedPow10Sym : String :=
  "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu12CACHED_POW10"

/-- 27-byte `core::num::imp::flt2dec::decoder::Decoded` wire image:
    `+0x00: mant (u64)`, `+0x08: minus (u64)`, `+0x10: plus (u64)`,
    `+0x18: exp (i16)`, `+0x1a: inclusive (u8)`. -/
@[expose] def fltDecodedBytes (d : Decoded) : List (BitVec 8) :=
  Arm64.leBytes64 (BitVec.ofNat 64 d.mant) ++
  Arm64.leBytes64 (BitVec.ofNat 64 d.minus) ++
  Arm64.leBytes64 (BitVec.ofNat 64 d.plus) ++
  Arm64.leBytes16 (BitVec.ofInt 16 d.exp) ++
  [if d.inclusive then 1#8 else 0#8]

@[simp] theorem fltDecodedBytes_length (d : Decoded) : (fltDecodedBytes d).length = 27 := rfl

/-- Spatial ownership of a `flt2dec::decoder::Decoded` struct at `ptr`. -/
@[expose] def FltDecodedOwn (ptr : BitVec 64) (dq : Dfrac) (d : Decoded) : SepProp :=
  ⌜ptr.toNat + 27 ≤ 2 ^ 64⌝ ∗
  ptsTo ptr dq (fltDecodedBytes d)

/-- Postcondition ownership of the 24-byte `sret` `Option<(&[u8], i16)>` slot and
    `bufLen`-byte digit scratch buffer written by `grisu::format_shortest_opt`. -/
@[expose] def GrisuOptOutOwn (sretPtr bufPtr : BitVec 64) (bufLen : Nat)
    (sretInit : List (BitVec 8)) : Option (List Nat × Int) → SepProp
  | none =>
    ptsTo sretPtr .full (Arm64.leBytes64 0#64 ++ sretInit.drop 8) ∗
    ptsToUninit bufPtr bufLen
  | some (ds, exp) =>
    ⌜ds.length ≤ bufLen ∧ -32768 ≤ exp ∧ exp < 32768⌝ ∗
    ptsTo sretPtr .full
      (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 ds.length) ++
       Arm64.leBytes16 (BitVec.ofInt 16 exp) ++ sretInit.drop 18) ∗
    ptsTo bufPtr .full (digitsToAscii ds) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 ds.length) (bufLen - ds.length)

/-- Loaded code, `.rodata`, and GOT context required by `grisu::format_shortest_opt`. -/
@[expose] def GrisuLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded grisuFormatShortestAtom pl ∗
  RODataAtomLoaded grisuCachedPow10Atom pl ∗
  GotSlotFrozen pl (.sym grisuCachedPow10Sym false) ∗
  ⌜pl.symAddr grisuCachedPow10Sym = pl.atomAddr grisuCachedPow10Atom.id⌝

instance instSepPersistentGrisuLoadedCtx (pl : LinkPlacement) :
    SepPersistent (GrisuLoadedCtx pl) := by
  unfold GrisuLoadedCtx; infer_instance

/-- AAPCS64 (`x8` `sret`) contract for `grisu::format_shortest_opt(sret, decPtr, bufPtr, bufLen)`. -/
@[expose] def grisuFormatShortestSpec (sretPtr decPtr bufPtr : BitVec 64)
    (ddq : Dfrac) (d : Decoded) (bufLen : Nat) (sretInit : List (BitVec 8)) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = decPtr ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 bufLen ∧
      DecodedValid d ∧
      17 ≤ bufLen ∧ bufLen < 2 ^ 64 ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧
      sretInit.length = 24 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo sretPtr .full sretInit ∗
    FltDecodedOwn decPtr ddq d ∗
    ptsToUninit bufPtr bufLen
  post := fun _ _ =>
    FltDecodedOwn decPtr ddq d ∗
    GrisuOptOutOwn sretPtr bufPtr bufLen sretInit (grisuShortest d)

#derive_abi_frames grisuFormatShortestSpec

end

/-! ## 2. ProofLib V4 Wiring -/

private theorem grisuCachedPow10_bytes_eq :
    grisuCachedPow10Atom.bytes = FloatV4.grisuCachedPow10Bytes := by
  decide +kernel

private theorem grisuCachedPow10_relocs_eq :
    grisuCachedPow10Atom.relocs = [] := rfl

private theorem grisuCachedPow10_bytes_len :
    grisuCachedPow10Atom.bytes.length = grisuCachedPow10Atom.size := by
  decide +kernel

private theorem bytesLE8_eq_leBytes64 (v : BitVec 64) :
    Arm64.Obj.bytesLE 8 v = Arm64.leBytes64 v := by
  simp only [Arm64.Obj.bytesLE, Arm64.leBytes64]
  rfl

public section

open Arm64.Process AtomSep AtomSep.ObjLink ProofLib
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.FloatV4

/-- Verified `AbiCallOk` contract for `grisu::format_shortest_opt` at its atom address. -/
public theorem grisu_format_shortest_atom_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (sretPtr decPtr bufPtr : BitVec 64)
    (ddq : Dfrac) (d : Decoded) (bufLen : Nat) (sretInit : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr grisuFormatShortestAtom.id) (GrisuLoadedCtx pl)
      (grisuFormatShortestSpec sretPtr decPtr bufPtr ddq d bufLen sretInit) := by
  let baseSpec := grisuFormatShortestSpec sretPtr decPtr bufPtr ddq d bufLen sretInit
  let roPts : SepProp :=
    GotSlotFrozen pl (.sym grisuCachedPow10Sym false) ∗
    RODataAtomLoaded grisuCachedPow10Atom pl ∗
    ⌜pl.symAddr grisuCachedPow10Sym = pl.atomAddr grisuCachedPow10Atom.id⌝
  let augSpec : AbiSpec := {
    stackNeed := baseSpec.stackNeed
    pre := fun rb => baseSpec.pre rb ∗ roPts
    post := baseSpec.post
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => pl.gotSlot (.sym grisuCachedPow10Sym false)
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
  }
  have hCode : GrisuLoadedCtx pl ⊢
      CodeAtomLoaded rNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_optAtom pl := by
    unfold GrisuLoadedCtx
    exact sepConj_elim_left _ _
  have hGotRefs : ∀ (desc : Arm64GotPairDesc), desc ∈ grisu_gotRefs →
      envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend = pl.gotSlot desc.target ∧
      (GrisuLoadedCtx pl ⊢ GotSlotFrozen pl desc.target) := by
    intro desc hmem
    simp only [grisu_gotRefs, List.mem_singleton] at hmem
    subst hmem
    refine ⟨?_, ?_⟩
    · change pl.gotSlot (.sym grisuCachedPow10Sym false) + 0#64 = pl.gotSlot (.sym grisuCachedPow10Sym false)
      exact BitVec.add_zero _
    · unfold GrisuLoadedCtx
      exact Entails.trans (by sep_perm :
          _ ⊢ GotSlotFrozen pl (.sym grisuCachedPow10Sym false) ∗
              (CodeAtomLoaded grisuFormatShortestAtom pl ∗ RODataAtomLoaded grisuCachedPow10Atom pl ∗
               ⌜pl.symAddr grisuCachedPow10Sym = pl.atomAddr grisuCachedPow10Atom.id⌝))
        (sepConj_elim_left _ _)
  have hLower := grisu_lower_l2 onExit pl (GrisuLoadedCtx pl) envCtx hCode hGotRefs
  let v4Spec : V4CallSpec SepProp := {
    cc := 53
    pre := fun args =>
      ⌜args = [.int .w64 decPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 sretPtr] ∧
        DecodedValid d ∧
        17 ≤ bufLen ∧ bufLen < 2 ^ 64 ∧
        sretInit.length = 24⌝ ∗
      ptsTo sretPtr .full sretInit ∗
      grisuDecodedOwn decPtr ddq d ∗
      ptsToUninit bufPtr bufLen ∗
      roPts
    post := fun _ rets =>
      ⌜rets = []⌝ ∗
      grisuDecodedOwn decPtr ddq d ∗
      grisuOptOutOwn sretPtr bufPtr bufLen sretInit (grisuShortest d)
  }
  have haug_ok : AbiCallOk onExit (pl.atomAddr grisuFormatShortestAtom.id) (GrisuLoadedCtx pl) augSpec := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq (v4Spec := v4Spec) (Nat.le_refl 112) ?_ ?_ hLower ?_
    · intro rb
      dsimp only [augSpec, baseSpec, grisuFormatShortestSpec, v4Spec]
      have hdec_eq : FltDecodedOwn decPtr ddq d = grisuDecodedOwn decPtr ddq d := rfl
      rw [hdec_eq]
      refine Entails.trans (by sep_perm :
          (⌜_⌝ ∗ ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗ ptsToUninit bufPtr bufLen) ∗ roPts ⊢
          ⌜rb.x8 = sretPtr ∧ rb.x0 = decPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 bufLen ∧
            DecodedValid d ∧ 17 ≤ bufLen ∧ bufLen < 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
            bufPtr.toNat + bufLen ≤ 2 ^ 64 ∧ sretInit.length = 24 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
          (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗ ptsToUninit bufPtr bufLen ∗ roPts)) ?_
      refine pure_sepConj_elim_left fun ⟨hx8, hx0, hx1, hx2, hv, h17, h64, _, _, h24, _⟩ => ?_
      refine pure_sepConj_intro_left ?_ Entails.rfl
      refine ⟨?_, hv, h17, h64, h24⟩
      change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x8] = _
      rw [hx0, hx1, hx2, hx8]
    · intro _ _
      dsimp only [augSpec, baseSpec, grisuFormatShortestSpec, v4Spec]
      exact pure_sepConj_elim_left fun _ => Entails.rfl
    · intro args ab
      dsimp only [v4Spec]
      refine Entails.trans (by sep_perm :
          (⌜_⌝ ∗ ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗ ptsToUninit bufPtr bufLen ∗ roPts) ∗
            allocaRes grisu_l2.allocas ab ⊢
          ⌜args = [.int .w64 decPtr, .int .w64 bufPtr, .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 sretPtr] ∧
            DecodedValid d ∧ 17 ≤ bufLen ∧ bufLen < 2 ^ 64 ∧ sretInit.length = 24⌝ ∗
          (ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗ ptsToUninit bufPtr bufLen ∗
            roPts ∗ allocaRes grisu_l2.allocas ab)) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, hv, h17, h64, h24⟩ => ?_
      subst hargs
      have hro : roPts ⊢
          ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 (pl.atomAddr grisuCachedPow10Atom.id)) ∗
          ptsTo (pl.atomAddr grisuCachedPow10Atom.id) .discarded grisuCachedPow10Bytes := by
        dsimp only [roPts]
        refine Entails.trans (by sep_perm :
            GotSlotFrozen pl (.sym grisuCachedPow10Sym false) ∗ RODataAtomLoaded grisuCachedPow10Atom pl ∗
              ⌜pl.symAddr grisuCachedPow10Sym = pl.atomAddr grisuCachedPow10Atom.id⌝ ⊢
            ⌜pl.symAddr grisuCachedPow10Sym = pl.atomAddr grisuCachedPow10Atom.id⌝ ∗
              (GotSlotFrozen pl (.sym grisuCachedPow10Sym false) ∗ RODataAtomLoaded grisuCachedPow10Atom pl)) ?_
        refine pure_sepConj_elim_left fun hsym_eq => ?_
        refine sepConj_mono ?_ ?_
        · unfold GotSlotFrozen
          change ptsTo (pl.gotSlot (.sym grisuCachedPow10Sym false)) .discarded
            (Arm64.Obj.bytesLE 8 (pl.symAddr grisuCachedPow10Sym)) ⊢ _
          rw [bytesLE8_eq_leBytes64, hsym_eq]
          exact Entails.rfl
        · have hro_pts := roDataAtomLoaded_noRelocs (atom := grisuCachedPow10Atom) (pl := pl)
            grisuCachedPow10_relocs_eq grisuCachedPow10_bytes_len
          rw [grisuCachedPow10_bytes_eq] at hro_pts
          exact hro_pts
      refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (sepConj_mono Entails.rfl (sepConj_mono hro Entails.rfl)))) ?_
      refine Entails.trans (by sep_perm :
          ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗ ptsToUninit bufPtr bufLen ∗
            (ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 (pl.atomAddr grisuCachedPow10Atom.id)) ∗
             ptsTo (pl.atomAddr grisuCachedPow10Atom.id) .discarded grisuCachedPow10Bytes) ∗
            allocaRes grisu_l2.allocas ab ⊢
          ptsTo sretPtr .full sretInit ∗ grisuDecodedOwn decPtr ddq d ∗ ptsToUninit bufPtr bufLen ∗
            ptsTo (envCtx.symAddr 0) .discarded (Arm64.leBytes64 (pl.atomAddr grisuCachedPow10Atom.id)) ∗
            ptsTo (pl.atomAddr grisuCachedPow10Atom.id) .discarded grisuCachedPow10Bytes ∗
            allocaRes grisu_l2.allocas ab) ?_
      exact grisu_v4_wp envCtx { tlsBase := 0#64 } ab onExit sretPtr decPtr bufPtr ddq d bufLen sretInit
        hv h24 h17 h64
  -- Strip persistent `roPts` from `augSpec` back to `baseSpec`
  have hctx_roPts : GrisuLoadedCtx pl ⊢ roPts := by
    unfold GrisuLoadedCtx; dsimp only [roPts]
    exact Entails.trans (by sep_perm :
        _ ⊢ (GotSlotFrozen pl (.sym grisuCachedPow10Sym false) ∗ RODataAtomLoaded grisuCachedPow10Atom pl ∗
              ⌜pl.symAddr grisuCachedPow10Sym = pl.atomAddr grisuCachedPow10Atom.id⌝) ∗
            CodeAtomLoaded grisuFormatShortestAtom pl)
      (sepConj_elim_left _ _)
  intro rb s hsp hneed
  have hcall := haug_ok rb s hsp hneed
  refine Reaches.mono_pre ?_ hcall
  dsimp only [augSpec]
  refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup (GrisuLoadedCtx pl))) Entails.rfl) ?_
  refine Entails.trans (by sep_perm :
      (GrisuLoadedCtx pl ∗ GrisuLoadedCtx pl) ∗ regsOwn rb ∗ StackBelow rb.sp s ∗ baseSpec.pre rb ⊢
      GrisuLoadedCtx pl ∗ (GrisuLoadedCtx pl ∗ (regsOwn rb ∗ StackBelow rb.sp s ∗ baseSpec.pre rb))) ?_
  exact sepConj_mono Entails.rfl (Entails.trans (sepConj_mono hctx_roPts Entails.rfl) (by sep_perm))

/-- Verified `AbiCallOk` contract for `grisu::format_shortest_opt` at its linked symbol address. -/
@[fn_spec "_RNvNtNtNtNtNtCs2kXltWtc1W_4core3num3imp7flt2dec8strategy5grisu19format_shortest_opt"]
public theorem grisu_format_shortest_sym_ok {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (sretPtr decPtr bufPtr : BitVec 64)
    (ddq : Dfrac) (d : Decoded) (bufLen : Nat) (sretInit : List (BitVec 8))
    (hsym : pl.symAddr grisuFormatShortestSym = pl.atomAddr grisuFormatShortestAtom.id) :
    AbiCallOk onExit (pl.symAddr grisuFormatShortestSym) (GrisuLoadedCtx pl)
      (grisuFormatShortestSpec sretPtr decPtr bufPtr ddq d bufLen sretInit) := by
  rw [hsym]
  exact grisu_format_shortest_atom_ok pl sretPtr decPtr bufPtr ddq d bufLen sretInit

end

end VerifiedLibraries.RustStd
