/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecGrisu
public import VerifiedLibraries.RustStd.Proofs.Pure.Float.Flt2DecDisplay
public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecFormatParts

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecV4Common
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecFloatToDecShortestV4
import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecPartsV4Wp

/-!
# Rust `flt2dec` Shortest-Decimal Dispatch & `<f64 as Display>::fmt`
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecParts`)

Re-exports `Flt2DecFormatParts` (`digits_to_dec_str`, `Formatter::write_formatted_parts`,
`Formatter::pad_formatted_parts`) and proves placement-parametric `AbiCallOk` contracts for:
1. `core::fmt::float::float_to_decimal_common_shortest::<f64>` (`Flt2DecFloatToDecShortestV4` + `Flt2DecPartsV4Wp`)
2. `<f64 as core::fmt::Display>::fmt`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure.Float
open VerifiedLibraries.RustStd.FloatV4

private theorem unpaddedFmtOwn_eq_split (fmtPtr bufPtr vtPtr : BitVec 64) :
    UnpaddedFmtOwn fmtPtr bufPtr vtPtr =
      (⌜fmtPtr ≠ 0#64 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
       ptsTo fmtPtr .full (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 vtPtr) ∗
       ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes64 0x60000020#64)) := by
  unfold UnpaddedFmtOwn formatterBytes
  have htail : Arm64.leBytes32 0x60000020#32 ++ (Arm64.leBytes16 0#16 ++ Arm64.leBytes16 0#16) =
      Arm64.leBytes64 0x60000020#64 := by decide
  rw [htail, ← List.append_assoc]
  have happ := AtomSep.ptsTo_append (addr := fmtPtr) (dq := .full)
    (bs1 := Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 vtPtr)
    (bs2 := Arm64.leBytes64 0x60000020#64) (by simp)
  have h16 : fmtPtr + BitVec.ofNat 64 (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 vtPtr).length =
      fmtPtr + 16#64 := by
    simp [Arm64.leBytes64]
  rw [h16] at happ
  rw [happ]

private theorem fltMinusAtom_bytes :
    fltMinusAtom.bytes = [0x2D#8] ∧ fltMinusAtom.relocs = [] ∧ fltMinusAtom.size = 1 := by
  decide +kernel

private theorem fltNanAtom_bytes :
    fltNanAtom.bytes = [0x4E#8, 0x61#8, 0x4E#8] ∧ fltNanAtom.relocs = [] ∧ fltNanAtom.size = 3 := by
  decide +kernel

private theorem fltInfAtom_bytes :
    fltInfAtom.bytes = [0x69#8, 0x6E#8, 0x66#8] ∧ fltInfAtom.relocs = [] ∧ fltInfAtom.size = 3 := by
  decide +kernel

private theorem fltZeroAtom_bytes :
    fltZeroAtom.bytes = [0x30#8] ∧ fltZeroAtom.relocs = [] ∧ fltZeroAtom.size = 1 := by
  decide +kernel

private theorem fltRo_pts_bnd {atom : ObjDataAtom} {bs : List (BitVec 8)} (pl : LinkPlacement)
    (hbytes : atom.bytes = bs ∧ atom.relocs = [] ∧ atom.size = bs.length) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded bs := by
  have hbnd0 := AtomSep.roDataAtomLoaded_bounds atom pl
  have hbnd : RODataAtomLoaded atom pl ⊢ ⌜(pl.atomAddr atom.id).toNat + bs.length ≤ 2 ^ 64⌝ :=
    Entails.trans hbnd0 (pure_elim fun ⟨_, h⟩ => pure_intro (by rw [hbytes.2.2] at h; omega))
  have hpts : RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes :=
    AtomSep.roDataAtomLoaded_noRelocs hbytes.2.1 (by rw [hbytes.1, hbytes.2.2])
  rw [hbytes.1] at hpts
  rw [pers_dup (RODataAtomLoaded atom pl)]
  exact sepConj_mono hbnd hpts

private theorem wfp_dup_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Ctx P R : SepProp} [SepPersistent Ctx] {post : BitVec 64 → SepProp}
    (h : Ctx ⊢ P) (hreach : Reaches onExit pc (Ctx ∗ P ∗ R) post) :
    Reaches onExit pc (Ctx ∗ R) post := by
  refine Reaches.mono_pre ?_ hreach
  conv => lhs; rw [pers_dup Ctx]
  refine Entails.trans (sepConj_mono (sepConj_mono Entails.rfl h) Entails.rfl) ?_
  sep_perm

private theorem abiCallOk_pure_ctx {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {Ctx : SepProp} [SepPersistent Ctx] {spec : AbiSpec} {φ : Prop}
    (hpure : Ctx ⊢ ⌜φ⌝) (h : φ → AbiCallOk onExit entry Ctx spec) :
    AbiCallOk onExit entry Ctx spec := by
  intro rb s hsp hneed
  refine Reaches.mono_pre ?_ (Reaches.pure_left fun hφ => h hφ rb s hsp hneed)
  rw [pers_dup Ctx]
  refine Entails.trans (sepConj_mono (sepConj_mono hpure Entails.rfl) Entails.rfl) ?_
  sep_perm

/-! ### Callee `AbiSpec` Adapters for `float_to_decimal_common_shortest::<f64>` -/

private def grisuUninitAbiSpec (sretPtr decPtr bufPtr : BitVec 64) (d : Decoded) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜rb.x0 = decPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = 17#64 ∧ rb.x8 = sretPtr ∧
      DecodedValid d ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat + 17 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗
    FltDecodedOwn decPtr .full d ∗
    ptsToUninit bufPtr 17
  post := fun _ _ =>
    FltDecodedOwn decPtr .full d ∗
    (∃ₛ sretInit : List (BitVec 8), ⌜sretInit.length = 24⌝ ∗
      GrisuOptOutOwn sretPtr bufPtr 17 sretInit (grisuShortest d))

private theorem grisuUninitAbiSpec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hgrisu : Ctx ⊢ GrisuLoadedCtx pl)
    (hsym : pl.symAddr grisuFormatShortestSym = pl.atomAddr grisuFormatShortestAtom.id)
    (sretPtr decPtr bufPtr : BitVec 64) (d : Decoded) :
    AbiCallOk onExit (pl.symAddr grisuFormatShortestSym) Ctx
      (grisuUninitAbiSpec sretPtr decPtr bufPtr d) := by
  intro rb cap hsp hcap
  dsimp only [grisuUninitAbiSpec]
  refine Reaches.mono_pre (by sep_perm :
    Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜rb.x0 = decPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = 17#64 ∧ rb.x8 = sretPtr ∧
        DecodedValid d ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + 17 ≤ 2 ^ 64 ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
       ptsToUninit sretPtr 24 ∗ FltDecodedOwn decPtr .full d ∗ ptsToUninit bufPtr 17) ⊢
    ⌜rb.x0 = decPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = 17#64 ∧ rb.x8 = sretPtr ∧
      DecodedValid d ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + 17 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ptsToUninit sretPtr 24 ∗ (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
       FltDecodedOwn decPtr .full d ∗ ptsToUninit bufPtr 17))) ?_
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hx2, hx8, hvalid, hbuf_nn, hbuf_bnd, hsret_bnd⟩
  apply Reaches.materialize_uninit sretPtr 24
  intro sretInit hsret_len
  have hcall := AbiCallOk.mono_ctx hgrisu
    (grisu_format_shortest_sym_ok (onExit := onExit) pl sretPtr decPtr bufPtr .full d 17 sretInit hsym)
    rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [grisuFormatShortestSpec]
    have hp : rb.x8 = sretPtr ∧ rb.x0 = decPtr ∧ rb.x1 = bufPtr ∧ rb.x2 = BitVec.ofNat 64 17 ∧
        DecodedValid d ∧ 17 ≤ 17 ∧ 17 < 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat + 17 ≤ 2 ^ 64 ∧ sretInit.length = 24 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 :=
      ⟨hx8, hx0, hx1, hx2, hvalid, Nat.le_refl 17, by decide, hbuf_nn, hbuf_bnd, hsret_len, hsret_bnd⟩
    refine Entails.trans (by sep_perm :
      ptsTo sretPtr .full sretInit ∗ (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        FltDecodedOwn decPtr .full d ∗ ptsToUninit bufPtr 17) ⊢
      emp ∗ (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (FltDecodedOwn decPtr .full d ∗ ptsToUninit bufPtr 17 ∗ ptsTo sretPtr .full sretInit))) ?_
    refine Entails.trans (sepConj_mono (pure_intro hp) Entails.rfl) (by sep_perm)
  · intro pc'
    refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    dsimp only [grisuFormatShortestSpec]
    refine Entails.trans (by sep_perm :
      ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (FltDecodedOwn decPtr .full d ∗ GrisuOptOutOwn sretPtr bufPtr 17 sretInit (grisuShortest d)) ⊢
      (⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        FltDecodedOwn decPtr .full d) ∗
      (emp ∗ GrisuOptOutOwn sretPtr bufPtr 17 sretInit (grisuShortest d))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl
      (Entails.trans (sepConj_mono (pure_intro hsret_len) Entails.rfl)
        (sepExists_intro (Φ := fun s : List (BitVec 8) => ⌜s.length = 24⌝ ∗ GrisuOptOutOwn sretPtr bufPtr 17 s (grisuShortest d)) sretInit))) ?_
    sep_perm

private def digitsToDecStrReclaimAbiSpec (pl : LinkPlacement) (digitsPtr partsPtr : BitVec 64)
    (gBs : List (BitVec 8)) (ds : List Nat) (exp : Int) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = digitsPtr ∧ rb.x1 = BitVec.ofNat 64 ds.length ∧
      rb.x2 = (BitVec.ofInt 16 exp).zeroExtend 64 ∧ rb.x3 = 0#64 ∧
      rb.x4 = partsPtr ∧ rb.x5 = 4#64 ∧
      gBs.length = 24 ∧
      ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
      -1000 ≤ exp ∧ exp ≤ 1000 ∧
      digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧
      partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
    ptsTo digitsPtr .full (digitsToAscii ds) ∗
    ptsTo partsPtr .full gBs ∗
    ptsToUninit (partsPtr + 24#64) 72
  post := fun _ rb' =>
    let parts := digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) digitsPtr ds exp
    ⌜rb'.x0 = partsPtr ∧ rb'.x1 = BitVec.ofNat 64 parts.length⌝ ∗
    FmtPartsOwn partsPtr parts ∗
    ptsToUninit (partsPtr + BitVec.ofNat 64 (24 * parts.length)) (96 - 24 * parts.length)

private theorem digitsToDecStrReclaimAbiSpec_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (hdig : Ctx ⊢ CodeAtomLoaded digitsToDecStrAtom pl ∗ RODataAtomLoaded fltDotAtom pl ∗ RODataAtomLoaded fltZeroDotAtom pl)
    (hsym : pl.symAddr digitsToDecStrSym = pl.atomAddr digitsToDecStrAtom.id)
    (digitsPtr partsPtr : BitVec 64) (gBs : List (BitVec 8)) (ds : List Nat) (exp : Int) :
    AbiCallOk onExit (pl.symAddr digitsToDecStrSym) Ctx
      (digitsToDecStrReclaimAbiSpec pl digitsPtr partsPtr gBs ds exp) := by
  intro rb cap hsp hcap
  dsimp only [digitsToDecStrReclaimAbiSpec]
  refine Reaches.mono_pre (by sep_perm :
    Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜rb.x0 = digitsPtr ∧ rb.x1 = BitVec.ofNat 64 ds.length ∧
        rb.x2 = (BitVec.ofInt 16 exp).zeroExtend 64 ∧ rb.x3 = 0#64 ∧
        rb.x4 = partsPtr ∧ rb.x5 = 4#64 ∧ gBs.length = 24 ∧
        ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
        -1000 ≤ exp ∧ exp ≤ 1000 ∧ digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧
        partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
       ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsTo partsPtr .full gBs ∗
       ptsToUninit (partsPtr + 24#64) 72) ⊢
    ⌜rb.x0 = digitsPtr ∧ rb.x1 = BitVec.ofNat 64 ds.length ∧
      rb.x2 = (BitVec.ofInt 16 exp).zeroExtend 64 ∧ rb.x3 = 0#64 ∧
      rb.x4 = partsPtr ∧ rb.x5 = 4#64 ∧ gBs.length = 24 ∧
      ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧ ds.length ≤ 17 ∧
      -1000 ≤ exp ∧ exp ≤ 1000 ∧ digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧
      partsPtr.toNat + 96 ≤ 2 ^ 64⌝ ∗
      (ptsTo partsPtr .full gBs ∗
       (ptsToUninit (partsPtr + 24#64) 72 ∗ Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo digitsPtr .full (digitsToAscii ds)))) ?_
  apply Reaches.pure_left
  rintro ⟨hx0, hx1, hx2, hx3, hx4, hx5, hgBs, hne, hh1, hh10, hlen, helo, hehi, hdig_bnd, hparts_bnd⟩
  have hrec : ptsTo partsPtr .full gBs ⊢ |==> ptsToUninit partsPtr 24 := by
    rw [← hgBs]; exact AtomSep.ptsTo_uninit_of_full partsPtr gBs
  refine Reaches.bupd_in_pre_left Entails.rfl hrec ?_
  have hjoin : ptsToUninit partsPtr 24 ∗ ptsToUninit (partsPtr + 24#64) 72 ⊢ ptsToUninit partsPtr 96 :=
    Entails.of_eq (AtomSep.ptsToUninit_add (addr := partsPtr) (m := 24) (n := 72) (by decide)).symm
  have hcall := AbiCallOk.mono_ctx hdig
    (digits_to_dec_str_sym_ok (onExit := onExit) pl hsym digitsPtr partsPtr ds exp)
    rb cap hsp hcap
  refine Reaches.mono_pre ?_ hcall
  dsimp only [digitsToDecStrSpec]
  have hp : rb.x0 = digitsPtr ∧ rb.x1 = BitVec.ofNat 64 ds.length ∧
      rb.x2 = (BitVec.ofInt 16 exp).zeroExtend 64 ∧ rb.x3 = 0#64 ∧
      rb.x4 = partsPtr ∧ rb.x5 = 4#64 ∧ ds ≠ [] ∧ 1 ≤ ds.head! ∧ ds.head! < 10 ∧
      ds.length ≤ 17 ∧ -1000 ≤ exp ∧ exp ≤ 1000 ∧
      digitsPtr.toNat + ds.length ≤ 2 ^ 64 ∧ partsPtr.toNat + 96 ≤ 2 ^ 64 :=
    ⟨hx0, hx1, hx2, hx3, hx4, hx5, hne, hh1, hh10, hlen, helo, hehi, hdig_bnd, hparts_bnd⟩
  refine Entails.trans (by sep_perm :
    ptsToUninit partsPtr 24 ∗ (ptsToUninit (partsPtr + 24#64) 72 ∗ Ctx ∗ regsOwn rb ∗
      StackBelow rb.sp cap ∗ ptsTo digitsPtr .full (digitsToAscii ds)) ⊢
    emp ∗ ((ptsToUninit partsPtr 24 ∗ ptsToUninit (partsPtr + 24#64) 72) ∗
      (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsTo digitsPtr .full (digitsToAscii ds)))) ?_
  refine Entails.trans (sepConj_mono (pure_intro hp) (sepConj_mono hjoin Entails.rfl)) (by sep_perm)

/-! ### `float_to_decimal_common_shortest::<f64>` (ProofLib V4) -/

/-- Verified `AbiCallOk` contract for `core::fmt::float::float_to_decimal_common_shortest::<f64>`
    (`sign_plus = false`, `frac_digits = 0`, `UnpaddedFmtOwn`), parameterized over
    `dragon::format_shortest`. -/
public theorem float_to_decimal_common_shortest_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx) (dragonStackNeed : Nat)
    (hctx : Ctx ⊢ FloatFmtPartsLoadedCtx pl)
    (hdragon : ∀ {dbits : BitVec 64} {dsign : Bool} {d : Decoded},
      decodeF64 dbits = (dsign, .finite d) →
      ∀ (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (bufLen : Nat),
        AbiCallOk onExit (pl.symAddr flt2decDragonSym) Ctx
          (flt2decDragonSpec dragonStackNeed sretPtr decPtr bufPtr ddq d bufLen))
    (fmtPtr bufPtr : BitVec 64) (bits : BitVec 64) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr floatToDecShortestAtom.id) Ctx
      (floatToDecShortestSpec w dragonStackNeed fmtPtr bufPtr bits curBs) := by
  have hgrisu_ctx : Ctx ⊢ GrisuLoadedCtx pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hcode_dig : Ctx ⊢ CodeAtomLoaded digitsToDecStrAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hcode_wfp : Ctx ⊢ CodeAtomLoaded fmtWritePartsAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hcode_pad : Ctx ⊢ CodeAtomLoaded fmtPadPartsAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hcode_f2d : Ctx ⊢ CodeAtomLoaded floatToDecShortestAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_minus : Ctx ⊢ RODataAtomLoaded fltMinusAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_nan : Ctx ⊢ RODataAtomLoaded fltNanAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_inf : Ctx ⊢ RODataAtomLoaded fltInfAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_zero : Ctx ⊢ RODataAtomLoaded fltZeroAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_zdot : Ctx ⊢ RODataAtomLoaded fltZeroDotAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_z64 : Ctx ⊢ RODataAtomLoaded fltZero64Atom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_dot : Ctx ⊢ RODataAtomLoaded fltDotAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hpure_ctx : Ctx ⊢
      ⌜pl.symAddr grisuFormatShortestSym = pl.atomAddr grisuFormatShortestAtom.id ∧
       pl.symAddr digitsToDecStrSym = pl.atomAddr digitsToDecStrAtom.id ∧
       pl.symAddr f64DisplayFmtSym = pl.atomAddr f64DisplayFmtAtom.id ∧
       (∀ off ∈ [0x1a4, 0x200, 0x218, 0x268], pl.veneerAt floatToDecShortestAtom.id off = none) ∧
       pl.veneerAt fmtPadPartsAtom.id 0x6c = none ∧
       pl.veneerAt f64DisplayFmtAtom.id 0x1c = none⌝ :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hro_minus_pb : Ctx ⊢ ⌜(pl.atomAddr fltMinusAtom.id).toNat + 1 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr fltMinusAtom.id) .discarded [0x2D#8] :=
    Entails.trans hro_minus (fltRo_pts_bnd pl fltMinusAtom_bytes)
  have hro_nan_pb : Ctx ⊢ ⌜(pl.atomAddr fltNanAtom.id).toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8] :=
    Entails.trans hro_nan (fltRo_pts_bnd pl fltNanAtom_bytes)
  have hro_inf_pb : Ctx ⊢ ⌜(pl.atomAddr fltInfAtom.id).toNat + 3 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8] :=
    Entails.trans hro_inf (fltRo_pts_bnd pl fltInfAtom_bytes)
  have hro_zero_pb : Ctx ⊢ ⌜(pl.atomAddr fltZeroAtom.id).toNat + 1 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8] :=
    Entails.trans hro_zero (fltRo_pts_bnd pl fltZeroAtom_bytes)
  refine abiCallOk_pure_ctx hpure_ctx fun ⟨hgrisu_sym, hdig_sym, _, hven_f2d, hven_pad, _⟩ => ?_
  refine abiCallOk_pure_ctx (Entails.trans hro_minus_pb (sepConj_elim_left _ _)) fun hminus_bnd => ?_
  refine abiCallOk_pure_ctx (Entails.trans hro_nan_pb (sepConj_elim_left _ _)) fun hnan_bnd => ?_
  refine abiCallOk_pure_ctx (Entails.trans hro_inf_pb (sepConj_elim_left _ _)) fun hinf_bnd => ?_
  refine abiCallOk_pure_ctx (Entails.trans hro_zero_pb (sepConj_elim_left _ _)) fun hzero_bnd => ?_
  have hpts_minus : Ctx ⊢ ptsTo (pl.atomAddr fltMinusAtom.id) .discarded [0x2D#8] :=
    Entails.trans hro_minus_pb (sepConj_elim_right _ _)
  have hpts_nan : Ctx ⊢ ptsTo (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8] :=
    Entails.trans hro_nan_pb (sepConj_elim_right _ _)
  have hpts_inf : Ctx ⊢ ptsTo (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8] :=
    Entails.trans hro_inf_pb (sepConj_elim_right _ _)
  have hpts_zero : Ctx ⊢ ptsTo (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8] :=
    Entails.trans hro_zero_pb (sepConj_elim_right _ _)
  let roPts : SepProp :=
    ptsTo (pl.atomAddr fltMinusAtom.id) .discarded [0x2D#8] ∗
    ptsTo (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8] ∗
    ptsTo (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8] ∗
    ptsTo (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]
  have hctx_roPts : Ctx ⊢ roPts := by
    unfold roPts
    rw [pers_dup Ctx]; refine sepConj_mono hpts_minus ?_
    rw [pers_dup Ctx]; refine sepConj_mono hpts_nan ?_
    rw [pers_dup Ctx]; exact sepConj_mono hpts_inf hpts_zero
  -- Build augmented `AbiSpec` carrying the persistent `.rodata` points-tos into `wpFnTerm`
  let baseSpec := floatToDecShortestSpec w dragonStackNeed fmtPtr bufPtr bits curBs
  let augSpec : AbiSpec := {
    stackNeed := baseSpec.stackNeed
    pre := fun rb => baseSpec.pre rb ∗ roPts
    post := baseSpec.post
  }
  have haug_ok : AbiCallOk onExit (pl.atomAddr floatToDecShortestAtom.id) Ctx augSpec := by
    let envCtx : Arm64EnvCtx :=
      { symAddr := fun sym =>
          match sym with
          | 4 => pl.atomAddr fltMinusAtom.id
          | 5 => pl.atomAddr fltPlusAtom.id
          | 6 => pl.atomAddr fltNanAtom.id
          | 7 => pl.atomAddr fltInfAtom.id
          | 8 => pl.atomAddr fltZeroAtom.id
          | 9 => pl.atomAddr fltZeroDotAtom.id
          | _ => 0#64
        calls := fun sym ccId spec =>
          (sym = 0 ∧ ccId = 53 ∧ ∃ sretPtr decPtr bufPtr' d,
            spec = grisuUninitV4Spec sretPtr decPtr bufPtr' d) ∨
          (sym = 1 ∧ ccId = 53 ∧ ∃ sretPtr decPtr bufPtr' d,
            spec = dragonShortestV4Spec sretPtr decPtr bufPtr' d) ∨
          (sym = 2 ∧ ccId = 32 ∧ ∃ digitsPtr partsPtr gBs ds exp,
            spec = digitsToDecStrReclaimV4Spec pl digitsPtr partsPtr gBs ds exp) ∨
          (sym = 3 ∧ ccId = 11 ∧ ∃ fPtr signPtr sdq signBs partsPtr parts,
            spec = padFormattedPartsV4Spec w fmtPtr bufPtr fPtr signPtr sdq signBs partsPtr parts curBs)
        callsInd := fun _ _ _ => False }
    have hatom_eq : floatToDecShortest_liveAtom = floatToDecShortestAtom := by decide +kernel
    have hCodeLive : Ctx ⊢ CodeAtomLoaded floatToDecShortest_liveAtom pl := by
      rw [hatom_eq]; exact hcode_f2d
    have hVenLive : Ctx ⊢ AtomVeneersLoaded floatToDecShortest_liveAtom pl := by
      refine Entails.trans (Entails.trans (by sep_perm : Ctx ⊢ emp ∗ Ctx) (sepConj_elim_left _ _)) ?_
      refine atomVeneersLoaded_of_relocs ?_
      intro r hr hkind
      have hrels : floatToDecShortest_liveAtom.relocs.all
          (fun r => (r.kind != .call26 && r.kind != .jump26) ||
            (r.offset == 0x1a4 || r.offset == 0x200 || r.offset == 0x218 || r.offset == 0x268)) = true := by
        decide +kernel
      have hall := List.all_eq_true.mp hrels r hr
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hall
      rw [hatom_eq]
      rcases hall with ⟨h1, h2⟩ | hoffs
      · rcases hkind with h | h
        · exact absurd h h1
        · exact absurd h h2
      · rcases hoffs with ((h | h) | h) | h
        · rw [h]; exact hven_f2d 0x1a4 (by simp)
        · rw [h]; exact hven_f2d 0x200 (by simp)
        · rw [h]; exact hven_f2d 0x218 (by simp)
        · rw [h]; exact hven_f2d 0x268 (by simp)
    let mcs : Nat := max 112 (max dragonStackNeed (writeFormattedPartsStackNeed w.stackNeed))
    let calleeStack : Arm64AtomCalleeDesc → Nat := fun d =>
      match d.sym with
      | 0 => 112
      | 1 => dragonStackNeed
      | 2 => 16
      | _ => writeFormattedPartsStackNeed w.stackNeed
    have hStackLe : ∀ d ∈ floatToDecShortest_callees, calleeStack d ≤ mcs := by
      intro d hd
      simp only [floatToDecShortest_callees, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      · exact Nat.le_trans (by decide : 16 ≤ 112) (Nat.le_max_left _ _)
      · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
        desc ∈ floatToDecShortest_callees →
        rustStdCallConvTable.lookup desc.ccId = some calleeCc →
        callConvToCallSig? calleeCc (calleeStack desc) desc.flavor = some sig →
        envCtx.calls desc.sym desc.ccId spec →
        pl.isUndefWeakTarget desc.target = false ∧
        (Ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
          (V4CallSpec.toCallSpec sig spec)) := by
      intro desc calleeCc sig spec hmem hcc hsig hcall
      simp only [floatToDecShortest_callees, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · -- sym 0: grisu::format_shortest_opt
        rcases hcall with ⟨_, _, sretPtr, decPtr, bufPtr', d, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · refine ⟨rfl, ?_⟩
          have hccEq : calleeCc = ccSret3 := by
            have : rustStdCallConvTable.lookup 53 = some ccSret3 := rfl
            rw [this] at hcc; exact Option.some.inj hcc.symm
          subst hccEq
          change Ctx ⊢ FnSpecAt onExit (pl.symAddr grisuFormatShortestSym + 0#64)
            (V4CallSpec.toCallSpec sig (grisuUninitV4Spec sretPtr decPtr bufPtr' d))
          rw [BitVec.add_zero]
          refine fnSpecAt_of_abiCallOk_v4 (cc := ccSret3) (stackNeed := 112) (flavor := .sysv)
            hsig (Nat.le_refl 112) ?_ ?_
            (grisuUninitAbiSpec_ok hgrisu_ctx hgrisu_sym sretPtr decPtr bufPtr' d)
          · intro rb
            dsimp only [grisuUninitV4Spec, grisuUninitAbiSpec]
            refine pure_sepConj_elim_left fun ⟨hargs, hvalid, hnn, hbb, hsb⟩ => ?_
            change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x8] = _ at hargs
            injection hargs with h0 r1; injection r1 with h1 r2; injection r2 with h2 r3; injection r3 with h8 _
            injection h0 with _ hx0; injection h1 with _ hx1; injection h2 with _ hx2; injection h8 with _ hx8
            refine Entails.trans (by sep_perm :
              ptsToUninit sretPtr 24 ∗ FltDecodedOwn decPtr .full d ∗ ptsToUninit bufPtr' 17 ⊢
              emp ∗ (ptsToUninit sretPtr 24 ∗ FltDecodedOwn decPtr .full d ∗ ptsToUninit bufPtr' 17)) ?_
            exact sepConj_mono (pure_intro ⟨hx0, hx1, hx2, hx8, hvalid, hnn, hbb, hsb⟩) Entails.rfl
          · intro rb rb'
            dsimp only [grisuUninitV4Spec, grisuUninitAbiSpec]
            have hret : readCallConvRets ccSret3 rb' = [] := rfl
            refine Entails.trans (by sep_perm :
              FltDecodedOwn decPtr .full d ∗ (∃ₛ sretInit : List (BitVec 8), ⌜sretInit.length = 24⌝ ∗ GrisuOptOutOwn sretPtr bufPtr' 17 sretInit (grisuShortest d)) ⊢
              emp ∗ (FltDecodedOwn decPtr .full d ∗ (∃ₛ sretInit : List (BitVec 8), ⌜sretInit.length = 24⌝ ∗ GrisuOptOutOwn sretPtr bufPtr' 17 sretInit (grisuShortest d)))) ?_
            exact sepConj_mono (pure_intro hret) Entails.rfl
        · cases h
        · cases h
        · cases h
      · -- sym 1: dragon::format_shortest
        rcases hcall with ⟨h, _⟩ | ⟨_, _, sretPtr, decPtr, bufPtr', d, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · cases h
        · refine ⟨rfl, ?_⟩
          have hccEq : calleeCc = ccSret3 := by
            have : rustStdCallConvTable.lookup 53 = some ccSret3 := rfl
            rw [this] at hcc; exact Option.some.inj hcc.symm
          subst hccEq
          change Ctx ⊢ FnSpecAt onExit (pl.symAddr flt2decDragonSym + 0#64)
            (V4CallSpec.toCallSpec sig (dragonShortestV4Spec sretPtr decPtr bufPtr' d))
          rw [BitVec.add_zero]
          -- Extract existential `∃ dbits dsign, decodeF64 dbits = (dsign, .finite d)` via pure ABI adapter
          let dragSpec : AbiSpec := {
            stackNeed := dragonStackNeed
            pre := fun rb =>
              ⌜rb.x8 = sretPtr ∧ rb.x0 = decPtr ∧ rb.x1 = bufPtr' ∧ rb.x2 = 17#64 ∧
                (∃ dbits dsign, decodeF64 dbits = (dsign, .finite d)) ∧
                sretPtr.toNat + 18 ≤ 2 ^ 64 ∧ bufPtr'.toNat + 17 ≤ 2 ^ 64⌝ ∗
              FltDecodedOwn decPtr .full d ∗ ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr' 17
            post := (flt2decDragonSpec dragonStackNeed sretPtr decPtr bufPtr' .full d 17).post
          }
          have hdragOk : AbiCallOk onExit (pl.symAddr flt2decDragonSym) Ctx dragSpec := by
            intro rb cap hsp hcap
            dsimp only [dragSpec]
            refine Reaches.mono_pre (by sep_perm :
              Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                (⌜rb.x8 = sretPtr ∧ rb.x0 = decPtr ∧ rb.x1 = bufPtr' ∧ rb.x2 = 17#64 ∧
                  (∃ dbits dsign, decodeF64 dbits = (dsign, .finite d)) ∧
                  sretPtr.toNat + 18 ≤ 2 ^ 64 ∧ bufPtr'.toNat + 17 ≤ 2 ^ 64⌝ ∗
                 FltDecodedOwn decPtr .full d ∗ ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr' 17) ⊢
              ⌜rb.x8 = sretPtr ∧ rb.x0 = decPtr ∧ rb.x1 = bufPtr' ∧ rb.x2 = 17#64 ∧
                (∃ dbits dsign, decodeF64 dbits = (dsign, .finite d)) ∧
                sretPtr.toNat + 18 ≤ 2 ^ 64 ∧ bufPtr'.toNat + 17 ≤ 2 ^ 64⌝ ∗
                (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                 FltDecodedOwn decPtr .full d ∗ ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr' 17)) ?_
            apply Reaches.pure_left
            rintro ⟨hx8, hx0, hx1, hx2, ⟨dbits, dsign, hdec'⟩, hsb, hbb⟩
            have hcall' := hdragon hdec' sretPtr decPtr bufPtr' .full 17 rb cap hsp hcap
            refine Reaches.mono_pre ?_ hcall'
            dsimp only [flt2decDragonSpec]
            have hp : rb.x8 = sretPtr ∧ rb.x0 = decPtr ∧ rb.x1 = bufPtr' ∧ rb.x2 = BitVec.ofNat 64 17 ∧
                sretPtr.toNat + 18 ≤ 2 ^ 64 ∧ bufPtr'.toNat + 17 ≤ 2 ^ 64 ∧ 17 ≤ 17 ∧ 17 < 2 ^ 64 :=
              ⟨hx8, hx0, hx1, hx2, hsb, hbb, Nat.le_refl 17, by decide⟩
            refine Entails.trans (by sep_perm :
              Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                FltDecodedOwn decPtr .full d ∗ ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr' 17 ⊢
              emp ∗ (Ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
                (FltDecodedOwn decPtr .full d ∗ ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr' 17))) ?_
            refine Entails.trans (sepConj_mono (pure_intro hp) Entails.rfl) (by sep_perm)
          refine fnSpecAt_of_abiCallOk_v4 (cc := ccSret3) (stackNeed := dragonStackNeed) (flavor := .sysv)
            hsig (Nat.le_refl dragonStackNeed) ?_ ?_ hdragOk
          · intro rb
            dsimp only [dragonShortestV4Spec, dragSpec]
            refine pure_sepConj_elim_left fun ⟨hargs, hex, hsb, hbb⟩ => ?_
            change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x8] = _ at hargs
            injection hargs with h0 r1; injection r1 with h1 r2; injection r2 with h2 r3; injection r3 with h8 _
            injection h0 with _ hx0; injection h1 with _ hx1; injection h2 with _ hx2; injection h8 with _ hx8
            refine Entails.trans (by sep_perm :
              FltDecodedOwn decPtr .full d ∗ ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr' 17 ⊢
              emp ∗ (FltDecodedOwn decPtr .full d ∗ ptsToUninit sretPtr 18 ∗ ptsToUninit bufPtr' 17)) ?_
            exact sepConj_mono (pure_intro ⟨hx8, hx0, hx1, hx2, hex, hsb, hbb⟩) Entails.rfl
          · intro rb rb'
            dsimp only [dragonShortestV4Spec, dragSpec, flt2decDragonSpec]
            have hret : readCallConvRets ccSret3 rb' = [] := rfl
            exact pure_sepConj_intro_left hret Entails.rfl
        · cases h
        · cases h
      · -- sym 2: digits_to_dec_str
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, digitsPtr, partsPtr, gBs, ds, exp, rfl⟩ | ⟨h, _⟩
        · cases h
        · cases h
        · refine ⟨rfl, ?_⟩
          have hccEq : calleeCc = cc6_2 := by
            have : rustStdCallConvTable.lookup 32 = some cc6_2 := rfl
            rw [this] at hcc; exact Option.some.inj hcc.symm
          subst hccEq
          change Ctx ⊢ FnSpecAt onExit (pl.symAddr digitsToDecStrSym + 0#64)
            (V4CallSpec.toCallSpec sig (digitsToDecStrReclaimV4Spec pl digitsPtr partsPtr gBs ds exp))
          rw [BitVec.add_zero]
          have hsub : Ctx ⊢ CodeAtomLoaded digitsToDecStrAtom pl ∗ RODataAtomLoaded fltDotAtom pl ∗ RODataAtomLoaded fltZeroDotAtom pl := by
            rw [pers_dup Ctx]; refine sepConj_mono hcode_dig ?_
            rw [pers_dup Ctx]; exact sepConj_mono hro_dot hro_zdot
          refine fnSpecAt_of_abiCallOk_v4 (cc := cc6_2) (stackNeed := 16) (flavor := .sysv)
            hsig (Nat.le_refl 16) ?_ ?_
            (digitsToDecStrReclaimAbiSpec_ok hsub hdig_sym digitsPtr partsPtr gBs ds exp)
          · intro rb
            dsimp only [digitsToDecStrReclaimV4Spec, digitsToDecStrReclaimAbiSpec]
            refine pure_sepConj_elim_left fun ⟨hargs, hgBs, hne, hh1, hh10, hlen, helo, hehi, hdb, hpb⟩ => ?_
            change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2,
              Val.int .w64 rb.x3, Val.int .w64 rb.x4, Val.int .w64 rb.x5] = _ at hargs
            injection hargs with h0 r1; injection r1 with h1 r2; injection r2 with h2 r3
            injection r3 with h3 r4; injection r4 with h4 r5; injection r5 with h5 _
            injection h0 with _ hx0; injection h1 with _ hx1; injection h2 with _ hx2
            injection h3 with _ hx3; injection h4 with _ hx4; injection h5 with _ hx5
            refine Entails.trans (by sep_perm :
              ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsTo partsPtr .full gBs ∗ ptsToUninit (partsPtr + 24#64) 72 ⊢
              emp ∗ (ptsTo digitsPtr .full (digitsToAscii ds) ∗ ptsTo partsPtr .full gBs ∗ ptsToUninit (partsPtr + 24#64) 72)) ?_
            exact sepConj_mono (pure_intro ⟨hx0, hx1, hx2, hx3, hx4, hx5, hgBs, hne, hh1, hh10, hlen, helo, hehi, hdb, hpb⟩) Entails.rfl
          · intro rb rb'
            dsimp only [digitsToDecStrReclaimV4Spec, digitsToDecStrReclaimAbiSpec]
            refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
            have hret : readCallConvRets cc6_2 rb' =
                [.int .w64 partsPtr, .int .w64 (BitVec.ofNat 64 (digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) digitsPtr ds exp).length)] := by
              change [Val.int .w64 rb'.x0, Val.int .w64 rb'.x1] = _
              rw [hr0, hr1]
            exact pure_sepConj_intro_left hret Entails.rfl
        · cases h
      · -- sym 3: pad_formatted_parts
        rcases hcall with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, fPtr, signPtr, sdq, signBs, partsPtr, parts, rfl⟩
        · cases h
        · cases h
        · cases h
        · refine ⟨rfl, ?_⟩
          have hccEq : calleeCc = cc2_1 := by
            have : rustStdCallConvTable.lookup 11 = some cc2_1 := rfl
            rw [this] at hcc; exact Option.some.inj hcc.symm
          subst hccEq
          have hpad_id : ({ unit := "core", idx := 21 } : AtomId) = fmtPadPartsAtom.id := by decide +kernel
          change Ctx ⊢ FnSpecAt onExit (pl.atomAddr { unit := "core", idx := 21 } + 0#64 + 0#64)
            (V4CallSpec.toCallSpec sig (padFormattedPartsV4Spec w fmtPtr bufPtr fPtr signPtr sdq signBs partsPtr parts curBs))
          rw [BitVec.add_zero, BitVec.add_zero, hpad_id]
          refine fnSpecAt_of_abiCallOk_v4 (cc := cc2_1)
            (stackNeed := writeFormattedPartsStackNeed w.stackNeed) (flavor := .sysv)
            hsig (Nat.le_refl _) ?_ ?_
            (pad_formatted_parts_atom_ok w hcode_pad hcode_wfp hro_z64 hven_pad
              fmtPtr bufPtr fPtr signPtr sdq signBs partsPtr parts curBs)
          · intro rb
            dsimp only [padFormattedPartsV4Spec, padFormattedPartsSpec]
            refine pure_sepConj_elim_left fun ⟨hargs, hlim⟩ => ?_
            change [Val.int .w64 rb.x0, Val.int .w64 rb.x1] = _ at hargs
            injection hargs with h0 r1; injection r1 with h1 _
            injection h0 with _ hx0; injection h1 with _ hx1
            refine Entails.trans (by sep_perm :
              UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ FormattedOwn fPtr signPtr sdq signBs partsPtr parts ∗ w.state bufPtr curBs ⊢
              emp ∗ (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs ∗ FormattedOwn fPtr signPtr sdq signBs partsPtr parts)) ?_
            exact sepConj_mono (pure_intro ⟨hx0, hx1, hlim⟩) Entails.rfl
          · intro rb rb'
            dsimp only [padFormattedPartsV4Spec, padFormattedPartsSpec]
            refine pure_sepConj_elim_left fun hr0 => ?_
            have hret : readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] := rfl
            refine Entails.trans ?_ (sepExists_intro (Φ := fun r0 : BitVec 64 =>
              ⌜readCallConvRets cc2_1 rb' = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
              UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
              FormattedOwn fPtr signPtr sdq signBs partsPtr parts ∗
              w.state bufPtr (curBs ++ signBs ++ fmtPartsBytes parts)) rb'.x0)
            refine pure_sepConj_intro_left ⟨hret, hr0⟩ ?_
            sep_perm
    have hDataRefs : ∀ desc ∈ floatToDecShortest_dataRefs,
        envCtx.symAddr desc.sym + BitVec.ofInt 64 desc.symAddend =
          pl.resolveTarget desc.target desc.addend := by
      intro desc hd
      simp only [floatToDecShortest_dataRefs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [envCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
         rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero, BitVec.add_zero]) <;>
        first
        | exact congrArg pl.atomAddr (by decide +kernel : fltMinusAtom.id = { unit := "core", idx := 80 })
        | exact congrArg pl.atomAddr (by decide +kernel : fltPlusAtom.id = { unit := "core", idx := 81 })
        | exact congrArg pl.atomAddr (by decide +kernel : fltNanAtom.id = { unit := "core", idx := 82 })
        | exact congrArg pl.atomAddr (by decide +kernel : fltInfAtom.id = { unit := "core", idx := 83 })
        | exact congrArg pl.atomAddr (by decide +kernel : fltZeroAtom.id = { unit := "core", idx := 84 })
        | exact congrArg pl.atomAddr (by decide +kernel : fltZeroDotAtom.id = { unit := "core", idx := 85 })
    have hLower := floatToDecShortest_lower_l2_noTpidrWith onExit pl Ctx envCtx mcs calleeStack
      hCodeLive hVenLive hStackLe hCalls hDataRefs
    rw [hatom_eq] at hLower
    let v4Spec : V4CallSpec SepProp :=
      { cc := ccId_f64_gpr3v1_1
        pre := fun args =>
          ∃ₛ v0 : BitVec 128,
            ⌜args = [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 0#64, .v128 v0] ∧
              v0.truncate 64 = bits ∧
              curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
            UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
            w.state bufPtr curBs ∗
            roPts
        post := fun _ rets =>
          ∃ₛ r0 : BitVec 64,
            ⌜rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ ∗
            UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗
            w.state bufPtr (curBs ++ pureF64Display bits) }
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq (v4Spec := v4Spec)
      (Nat.le_refl _) ?_ ?_ hLower ?_
    · intro rb
      dsimp only [augSpec, baseSpec, floatToDecShortestSpec, v4Spec]
      refine Entails.trans (by sep_perm :
        (⌜rb.x0 = fmtPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64 ∧ rb.simd.v0.truncate 64 = bits ∧
          curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
         UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs) ∗ roPts ⊢
        ⌜rb.x0 = fmtPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64 ∧ rb.simd.v0.truncate 64 = bits ∧
          curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
        (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs ∗ roPts)) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hv0, hlim⟩ => ?_
      have hargs : readCallConvArgs ccF64_gpr3v1_1 rb =
          [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 0#64, .v128 rb.simd.v0] := by
        change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.v128 rb.simd.v0] = _
        rw [hx0, hx1, hx2]
      refine Entails.trans ?_ (sepExists_intro (Φ := fun v0 : BitVec 128 =>
        ⌜readCallConvArgs ccF64_gpr3v1_1 rb = [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 0#64, .v128 v0] ∧
          v0.truncate 64 = bits ∧ curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
        UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs ∗ roPts) rb.simd.v0)
      exact pure_sepConj_intro_left ⟨hargs, hv0, hlim⟩ Entails.rfl
    · intro rb rb'
      dsimp only [augSpec, baseSpec, floatToDecShortestSpec, v4Spec]
      refine sepExists_elim fun r0 => ?_
      refine pure_sepConj_elim_left fun ⟨hret, hr0⟩ => ?_
      change [Val.int .w64 rb'.x0] = [Val.int .w64 r0] at hret
      injection hret with h0; injection h0 with _ hrx0
      rw [hrx0]
      refine Entails.trans (by sep_perm :
        UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ pureF64Display bits) ⊢
        emp ∗ (UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr (curBs ++ pureF64Display bits))) ?_
      exact sepConj_mono (pure_intro hr0) Entails.rfl
    · intro args ab _
      dsimp only [v4Spec]
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun v0 => ?_
      refine Entails.trans (by sep_perm :
        (⌜args = [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 0#64, .v128 v0] ∧
          v0.truncate 64 = bits ∧ curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
         UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs ∗ roPts) ∗
        allocaRes floatToDecShortest_l2.allocas ab ⊢
        ⌜args = [.int .w64 fmtPtr, .int .w64 0#64, .int .w64 0#64, .v128 v0] ∧
          v0.truncate 64 = bits ∧ curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
        (allocaRes floatToDecShortest_l2.allocas ab ∗ roPts ∗
         UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs)) ?_
      refine pure_sepConj_elim_left fun ⟨hargs, hv0, hlim⟩ => ?_
      subst hargs
      unfold wpFnTerm
      dsimp only [roPts]
      refine wpBlockTerm_conseq (by sep_perm)
        (floatToDecShortest_v4_wp w envCtx { tlsBase := 0#64 } ab fmtPtr bufPtr bits v0 curBs hv0
          rfl rfl rfl rfl hminus_bnd hnan_bnd hinf_bnd hzero_bnd hlim
          (fun d _ => Or.inl ⟨rfl, rfl, ab 0 + 32#64, ab 0 + 160#64, ab 0 + 15#64, d, rfl⟩)
          (fun d _ => Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 128#64, ab 0 + 160#64, ab 0 + 15#64, d, rfl⟩))
          (fun d gBs ds exp' _ _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 15#64, ab 0 + 32#64, gBs, ds, exp', rfl⟩)))
          (fun d ds exp' _ _ => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 128#64,
            if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64, .discarded,
            if bits.msb then [0x2D#8] else [], ab 0 + 32#64,
            digitsToDecStrParts (pl.atomAddr fltDotAtom.id) (pl.atomAddr fltZeroDotAtom.id) (ab 0 + 15#64) ds exp', rfl⟩)))
          (fun _ => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 128#64, 1#64, .discarded, [], ab 0 + 32#64,
            [.copy (pl.atomAddr fltNanAtom.id) .discarded [0x4E#8, 0x61#8, 0x4E#8]], rfl⟩)))
          (fun _ => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 128#64,
            if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64, .discarded,
            if bits.msb then [0x2D#8] else [], ab 0 + 32#64,
            [.copy (pl.atomAddr fltInfAtom.id) .discarded [0x69#8, 0x6E#8, 0x66#8]], rfl⟩)))
          (fun _ => Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 128#64,
            if bits.msb then pl.atomAddr fltMinusAtom.id else 1#64, .discarded,
            if bits.msb then [0x2D#8] else [], ab 0 + 32#64,
            [.copy (pl.atomAddr fltZeroAtom.id) .discarded [0x30#8]], rfl⟩))))
  -- Strip persistent `roPts` from `augSpec` back to `baseSpec`
  intro rb s hsp hneed
  have hcall := haug_ok rb s hsp hneed
  refine Reaches.mono_pre ?_ hcall
  dsimp only [augSpec]
  refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup Ctx)) Entails.rfl) ?_
  refine Entails.trans (by sep_perm : (Ctx ∗ Ctx) ∗ regsOwn rb ∗ StackBelow rb.sp s ∗ baseSpec.pre rb ⊢
      Ctx ∗ (Ctx ∗ (regsOwn rb ∗ StackBelow rb.sp s ∗ baseSpec.pre rb))) ?_
  exact sepConj_mono Entails.rfl (Entails.trans (sepConj_mono hctx_roPts Entails.rfl) (by sep_perm))

/-- Symbol-addressed `@[fn_spec]` contract for `core::fmt::float::float_to_decimal_common_shortest::<f64>`. -/
@[fn_spec "_RINvNtNtCs2kXltWtc1W_4core3fmt5float32float_to_decimal_common_shortestdEB6_"]
public theorem float_to_decimal_common_shortest_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx) (dragonStackNeed : Nat)
    (hsym : pl.symAddr floatToDecShortestSym = pl.atomAddr floatToDecShortestAtom.id)
    (hctx : Ctx ⊢ FloatFmtPartsLoadedCtx pl)
    (hdragon : ∀ {dbits : BitVec 64} {dsign : Bool} {d : Decoded},
      decodeF64 dbits = (dsign, .finite d) →
      ∀ (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (bufLen : Nat),
        AbiCallOk onExit (pl.symAddr flt2decDragonSym) Ctx
          (flt2decDragonSpec dragonStackNeed sretPtr decPtr bufPtr ddq d bufLen))
    (fmtPtr bufPtr : BitVec 64) (bits : BitVec 64) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr floatToDecShortestSym) Ctx
      (floatToDecShortestSpec w dragonStackNeed fmtPtr bufPtr bits curBs) := by
  rw [hsym]
  exact float_to_decimal_common_shortest_atom_ok w dragonStackNeed hctx hdragon fmtPtr bufPtr bits curBs

/-! ### `<f64 as core::fmt::Display>::fmt` -/

/-- Verified `AbiCallOk` contract for `<f64 as core::fmt::Display>::fmt` on `UnpaddedFmtOwn`. -/
public theorem f64_display_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx) (dragonStackNeed : Nat)
    (hctx : Ctx ⊢ FloatFmtPartsLoadedCtx pl)
    (hdragon : ∀ {dbits : BitVec 64} {dsign : Bool} {d : Decoded},
      decodeF64 dbits = (dsign, .finite d) →
      ∀ (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (bufLen : Nat),
        AbiCallOk onExit (pl.symAddr flt2decDragonSym) Ctx
          (flt2decDragonSpec dragonStackNeed sretPtr decPtr bufPtr ddq d bufLen))
    (valPtr fmtPtr bufPtr : BitVec 64) (dq : Dfrac) (bits : BitVec 64) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr f64DisplayFmtAtom.id) Ctx
      (f64DisplayFmtSpec w dragonStackNeed valPtr fmtPtr bufPtr dq bits curBs) := by
  have hcode_disp : Ctx ⊢ CodeAtomLoaded f64DisplayFmtAtom pl :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  have hpure_ctx : Ctx ⊢
      ⌜pl.symAddr grisuFormatShortestSym = pl.atomAddr grisuFormatShortestAtom.id ∧
       pl.symAddr digitsToDecStrSym = pl.atomAddr digitsToDecStrAtom.id ∧
       pl.symAddr f64DisplayFmtSym = pl.atomAddr f64DisplayFmtAtom.id ∧
       (∀ off ∈ [0x1a4, 0x200, 0x218, 0x268], pl.veneerAt floatToDecShortestAtom.id off = none) ∧
       pl.veneerAt fmtPadPartsAtom.id 0x6c = none ∧
       pl.veneerAt f64DisplayFmtAtom.id 0x1c = none⌝ :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  refine abiCallOk_pure_ctx hpure_ctx fun ⟨_, _, _, _, _, hven_disp⟩ => ?_
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [f64DisplayFmtSpec]
  rw [unpaddedFmtOwn_eq_split]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜rb0.x0 = valPtr ∧ rb0.x1 = fmtPtr ∧ valPtr.toNat + 8 ≤ 2 ^ 64 ∧ curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hx0, hx1, hval_bnd, hlim⟩
  refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜fmtPtr ≠ 0#64 ∧ fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply Reaches.pure_left; intro ⟨hfmt_nn, hfmt_al, hfmt_bnd⟩
  -- Split [fmtPtr+16..+24) (`leBytes64 0x60000020#64`) into 4-byte flags + 4-byte tail
  have hflags_eq : ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes64 0x60000020#64) =
      (ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes32 0x60000020#32) ∗
       ptsTo (fmtPtr + 20#64) .full [0x00#8, 0x00#8, 0x00#8, 0x00#8]) := by
    have heq : Arm64.leBytes64 0x60000020#64 =
        Arm64.leBytes32 0x60000020#32 ++ [0x00#8, 0x00#8, 0x00#8, 0x00#8] := by decide
    rw [heq]
    have h1 := AtomSep.ptsTo_append (addr := fmtPtr + 16#64) (dq := .full)
      (bs1 := Arm64.leBytes32 0x60000020#32) (bs2 := [0x00#8, 0x00#8, 0x00#8, 0x00#8]) (by decide)
    have ha : fmtPtr + 16#64 + BitVec.ofNat 64 (Arm64.leBytes32 0x60000020#32).length = fmtPtr + 20#64 := by
      rw [show (Arm64.leBytes32 0x60000020#32).length = 4 by decide, BitVec.add_assoc]; rfl
    rw [ha] at h1; exact h1
  refine Reaches.mono_pre (by sep_perm : _ ⊢ Ctx ∗ _) ?_
  apply wfp_dup_ctx hcode_disp
  refine Reaches.mono_pre (Entails.trans (by sep_perm) (sepConj_mono (Entails.of_eq hflags_eq) Entails.rfl)) ?_
  sym_steps to 0x1c
  sym_jump
  sym_bind_regs rbNext
  have hfmt_repack :
      ptsTo fmtPtr .full (Arm64.leBytes64 bufPtr ++ Arm64.leBytes64 w.vtablePtr) ∗
      ptsTo (fmtPtr + 16#64) .full (Arm64.leBytes32 0x60000020#32) ∗
      ptsTo (fmtPtr + 20#64) .full [0x00#8, 0x00#8, 0x00#8, 0x00#8] ⊢
      UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr := by
    rw [unpaddedFmtOwn_eq_split]
    exact pure_sepConj_intro_left ⟨hfmt_nn, hfmt_al, hfmt_bnd⟩
      (sepConj_mono Entails.rfl (Entails.of_eq hflags_eq.symm))
  have hf2d := float_to_decimal_common_shortest_atom_ok w dragonStackNeed hctx hdragon
    fmtPtr bufPtr bits curBs
  have hcall := hf2d rbNext (floatToDecShortestStackNeed w.stackNeed dragonStackNeed) hsp0 (Nat.le_refl _)
  refine Reaches.conseq ?_ ?_ (Reaches.frame (ptsTo valPtr dq (Arm64.leBytes64 bits)) hcall)
  · dsimp only [floatToDecShortestSpec]
    have hx0_eq : rbNext.x0 = fmtPtr := hx1
    have hx1_eq : rbNext.x1 = 0#64 := rfl
    have hx2_eq : rbNext.x2 = 0#64 := rfl
    have hv0_eq : rbNext.simd.v0.truncate 64 = bits := by
      dsimp only [rbNext]
      bv_solve
    have hpre_p :
        UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs ⊢
        ⌜rbNext.x0 = fmtPtr ∧ rbNext.x1 = 0#64 ∧ rbNext.x2 = 0#64 ∧
          rbNext.simd.v0.truncate 64 = bits ∧ curBs.length + (pureF64Display bits).length ≤ w.limit⌝ ∗
        UnpaddedFmtOwn fmtPtr bufPtr w.vtablePtr ∗ w.state bufPtr curBs :=
      pure_sepConj_intro_left ⟨hx0_eq, hx1_eq, hx2_eq, hv0_eq, hlim⟩ Entails.rfl
    sep_apply hfmt_repack
    sep_apply hpre_p
    sep_frame
  · intro pc'
    dsimp only [floatToDecShortestSpec]
    rw [sepConj_assoc]
    refine sepConj_mono Entails.rfl ?_
    rw [sepConj_comm _ (ptsTo valPtr dq (Arm64.leBytes64 bits)), sepExists_sepConj_right]
    refine sepExists_mono fun rb' => ?_
    rw [sepConj_left_comm]
    refine pure_sepConj_elim_left fun hcs' =>
      pure_sepConj_intro_left ⟨hcs'.x19_eq, hcs'.x20_eq, hcs'.x21_eq, hcs'.x22_eq, hcs'.x23_eq,
        hcs'.x24_eq, hcs'.x25_eq, hcs'.x26_eq, hcs'.x27_eq, hcs'.x28_eq, hcs'.x29_eq,
        hcs'.sp_eq, hcs'.d8_eq, hcs'.d9_eq, hcs'.d10_eq, hcs'.d11_eq,
        hcs'.d12_eq, hcs'.d13_eq, hcs'.d14_eq, hcs'.d15_eq⟩ (by rw [unpaddedFmtOwn_eq_split]; sep_perm)

/-- Symbol-addressed `@[fn_spec]` contract for `<f64 as core::fmt::Display>::fmt`. -/
@[fn_spec "_RNvXs7_NtNtCs2kXltWtc1W_4core3fmt5floatdNtB7_7Display3fmt"]
public theorem f64_display_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {Ctx : SepProp} [SepPersistent Ctx]
    (w : FmtBufWriter onExit Ctx) (dragonStackNeed : Nat)
    (hctx : Ctx ⊢ FloatFmtPartsLoadedCtx pl)
    (hdragon : ∀ {dbits : BitVec 64} {dsign : Bool} {d : Decoded},
      decodeF64 dbits = (dsign, .finite d) →
      ∀ (sretPtr decPtr bufPtr : BitVec 64) (ddq : Dfrac) (bufLen : Nat),
        AbiCallOk onExit (pl.symAddr flt2decDragonSym) Ctx
          (flt2decDragonSpec dragonStackNeed sretPtr decPtr bufPtr ddq d bufLen))
    (valPtr fmtPtr bufPtr : BitVec 64) (dq : Dfrac) (bits : BitVec 64) (curBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr f64DisplayFmtSym) Ctx
      (f64DisplayFmtSpec w dragonStackNeed valPtr fmtPtr bufPtr dq bits curBs) := by
  have hpure_ctx : Ctx ⊢
      ⌜pl.symAddr grisuFormatShortestSym = pl.atomAddr grisuFormatShortestAtom.id ∧
       pl.symAddr digitsToDecStrSym = pl.atomAddr digitsToDecStrAtom.id ∧
       pl.symAddr f64DisplayFmtSym = pl.atomAddr f64DisplayFmtAtom.id ∧
       (∀ off ∈ [0x1a4, 0x200, 0x218, 0x268], pl.veneerAt floatToDecShortestAtom.id off = none) ∧
       pl.veneerAt fmtPadPartsAtom.id 0x6c = none ∧
       pl.veneerAt f64DisplayFmtAtom.id 0x1c = none⌝ :=
    Entails.trans hctx (Entails.trans (by unfold FloatFmtPartsLoadedCtx; sep_perm) (sepConj_elim_left _ _))
  refine abiCallOk_pure_ctx hpure_ctx fun ⟨_, _, hsym, _, _, _⟩ => ?_
  rw [hsym]
  exact f64_display_fmt_atom_ok w dragonStackNeed hctx hdragon valPtr fmtPtr bufPtr dq bits curBs

end VerifiedLibraries.RustStd
