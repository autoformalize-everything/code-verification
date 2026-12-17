/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

/-!
# Verification of `EdwardsPoint::is_torsion_free` (`EdwardsMulTorsion`)

Proves `0-sorry` `AbiCallOk` contract `edwards_is_torsion_free_atom_ok` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU128 sepExists
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edZero edOrderL edSmul)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (fe51One fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid fe51EdZero fe51EdZero_valid edwardsCtEqSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddProjNielsSpec projLookupSelectSpec projLookupFromSpec
  edwardsMulScalarSpec edwardsIsTorsionFreeSpec
  projDoubleSym edAddProjNielsSym projLookupFromSym edwardsMulScalarSym edwardsCtEqSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  fe51Bytes_ptsToU128_eq ptsTo_ed51_fe51EdZero with_roData_ptsTo
  lanon_0Atom_bytes_eq cst32Atom_props csp_simd_iff reaches_bind_regs
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulScalar (
  mulScalarCallOffsets edwards_mul_scalar_atom_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom
  rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  cst32Atom
)

/-- Call-site byte offsets in `EdwardsPoint::is_torsion_free`. -/
@[expose] def isTorsionFreeCallOffsets : List Nat := [0x20, 0x64]

private abbrev tfAtom :=
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom

private abbrev oneAtom := lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  dsimp only [ptsToU128]; rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]

private theorem ptsToUninit_352_prologue_split (b : BitVec 64) :
    ptsToUninit b 352 =
      (ptsToUninit b 160 ∗ ptsToUninit (b + 160#64) 32 ∗ ptsToUninit (b + 192#64) 8 ∗
       ptsToUninit (b + 200#64) 16 ∗ ptsToUninit (b + 216#64) 16 ∗ ptsToUninit (b + 232#64) 8 ∗
       ptsToUninit (b + 240#64) 32 ∗ ptsToUninit (b + 272#64) 8 ∗ ptsToUninit (b + 280#64) 16 ∗
       ptsToUninit (b + 296#64) 16 ∗ ptsToUninit (b + 312#64) 8 ∗
       ptsToUninit (b + 320#64) 16 ∗ ptsToUninit (b + 336#64) 16) := by
  have u := @AtomSep.ptsToUninit_add b
  rw [u (by decide : 336 + 16 ≤ _), u (by decide : 320 + 16 ≤ _), u (by decide : 312 + 8 ≤ _),
      u (by decide : 296 + 16 ≤ _), u (by decide : 280 + 16 ≤ _), u (by decide : 272 + 8 ≤ _),
      u (by decide : 240 + 32 ≤ _), u (by decide : 232 + 8 ≤ _), u (by decide : 216 + 16 ≤ _),
      u (by decide : 200 + 16 ≤ _), u (by decide : 192 + 8 ≤ _), u (by decide : 160 + 32 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

private theorem ptsToUninit_352_frame (b : BitVec 64) :
    ptsToUninit b 352 =
      (ptsToUninit b 160 ∗ ptsToUninit (b + 160#64) 160 ∗
       ptsToUninit (b + 320#64) 16 ∗ ptsToUninit (b + 336#64) 16) := by
  have u := @AtomSep.ptsToUninit_add b
  rw [u (by decide : 336 + 16 ≤ _), u (by decide : 320 + 16 ≤ _), u (by decide : 160 + 160 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

private theorem tf_post_mul_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (pt mulOut : Ed51Point) (Q : EdPoint)
    (rb0 rb1 : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded tfAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded oneAtom pl)
    (hct_eq_site : ∀ ptrA ptrB dA dB ptA ptB Q' R',
      AbiCallOk onExit (pl.callTarget tfAtom.id 0x64 (.sym edwardsCtEqSym false))
        ctx (edwardsCtEqSpec ptrA ptrB dA dB ptA ptB Q' R'))
    (hsp_bound : 352 ≤ rb0.sp.toNat) (hsp_al : rb0.sp.toNat % 16 = 0)
    (hmulOut : Ed51Valid mulOut Q)
    (hsp1 : rb1.sp = rb0.sp - 352#64) (hx19_1 : rb1.x19 = rb0.sp - 352#64 + 160#64)
    (hcs1 : CalleeSavedPreserved { rb0 with x19 := rb1.x19, x28 := rb1.x28, x29 := rb1.x29, sp := rb1.sp } rb1) :
    Reaches onExit (pl.atomAddr tfAtom.id + 0x24#64)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 352#64) 4496 ∗
       ptsTo (rb0.sp - 352#64) .full (ed51Bytes mulOut) ∗
       ptsToUninit (rb0.sp - 352#64 + 160#64) 32 ∗ ptsToUninit (rb0.sp - 352#64 + 192#64) 8 ∗
       ptsToUninit (rb0.sp - 352#64 + 200#64) 16 ∗ ptsToUninit (rb0.sp - 352#64 + 216#64) 16 ∗
       ptsToUninit (rb0.sp - 352#64 + 232#64) 8 ∗ ptsToUninit (rb0.sp - 352#64 + 240#64) 32 ∗
       ptsToUninit (rb0.sp - 352#64 + 272#64) 8 ∗ ptsToUninit (rb0.sp - 352#64 + 280#64) 16 ∗
       ptsToUninit (rb0.sp - 352#64 + 296#64) 16 ∗ ptsToUninit (rb0.sp - 352#64 + 312#64) 8 ∗
       ptsTo (rb0.sp - 352#64 + 320#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 352#64 + 336#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x19) ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 4848 ∗
        ⌜rb'.x0 = if Q == edZero then 1#64 else 0#64⌝ ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  have hsub_sp : (rb0.sp - 352#64).toNat = rb0.sp.toNat - 352 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 352 ≤ rb0.sp.toNat; omega)
  have hb_sp0 : (rb0.sp - 352#64).toNat + 160 ≤ 2 ^ 64 := by have := rb0.sp.isLt; rw [hsub_sp]; omega
  have hb_sp160 : (rb0.sp - 352#64 + 160#64).toNat + 160 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt; rw [BitVec.toNat_add, hsub_sp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hsp_sub_al : (rb0.sp - 352#64).toNat % 16 = 0 := by rw [hsub_sp]; omega
  refine with_roData_ptsTo oneAtom hro_one rfl (by decide) fun _ _ => ?_
  conv =>
    arg 3
    rw [lanon_0Atom_bytes_eq, fe51Bytes_ptsToU128_eq (pl.atomAddr oneAtom.id) .discarded fe51One]
  have hrb1_eq : rb1 = { rb1 with sp := rb0.sp - 352#64, x19 := rb0.sp - 352#64 + 160#64 } := by
    cases rb1; dsimp only at hsp1 hx19_1; subst hsp1 hx19_1; rfl
  rw [hrb1_eq]
  sym_block
  rw [ptsTo_pair128_eq (rb0.sp - 352#64 + 160#64) .full, ptsTo_pair128_eq (rb0.sp - 352#64 + 240#64) .full]
  simp only [BitVec.add_assoc]
  have hjoin_zero := ptsTo_ed51_fe51EdZero (rb0.sp - 352#64 + 160#64) .full
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin_zero
  sep_rw [hjoin_zero, (fe51Bytes_ptsToU128_eq (pl.atomAddr oneAtom.id) .discarded fe51One).symm]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗ StackBelow (rb0.sp - 352#64) 4496 ∗
      ptsTo (rb0.sp - 352#64) .full (ed51Bytes mulOut) ∗
      ptsTo (rb0.sp - 352#64 + 160#64) .full (ed51Bytes fe51EdZero) ∗
      ptsTo (rb0.sp - 352#64 + 320#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
      ptsTo (rb0.sp - 352#64 + 336#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x19) ∗
      ptsTo selfPtr dqSelf (ed51Bytes pt))
    (AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_cancel)) ?_
  apply reaches_bind_regs; intro rb2 hrb2
  have hsp2 : rb2.sp = rb0.sp - 352#64 := by rw [hrb2]
  have hx0_2 : rb2.x0 = rb2.sp := by rw [hsp2, hrb2]
  have hx1_2 : rb2.x1 = rb2.sp + 160#64 := by rw [hsp2, hrb2]
  have hsp2_al : rb2.sp.toNat % 16 = 0 := by rw [hsp2]; exact hsp_sub_al
  rw [← hsp2] at hb_sp0 hb_sp160 ⊢
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb2 ∗ StackBelow rb2.sp 4496 ∗
      (edwardsCtEqSpec rb2.sp (rb2.sp + 160#64) .full .full mulOut fe51EdZero Q edZero).pre rb2 ∗
      (ptsTo (rb2.sp + 320#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
       ptsTo (rb2.sp + 336#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x19) ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt)))
    (by
      dsimp only [edwardsCtEqSpec]
      refine AtomSep.Entails.trans ?_ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _
          (AtomSep.pure_sepConj_intro_left ⟨hx0_2, hx1_2, hmulOut, fe51EdZero_valid, hb_sp0, hb_sp160⟩
            AtomSep.Entails.rfl)))))
      sep_cancel) ?_
  have hpc68 : pl.atomAddr tfAtom.id + BitVec.ofNat 64 0x64 + 4#64 = pl.atomAddr tfAtom.id + 0x68#64 := by
    rw [BitVec.add_assoc]; exact congrArg _ rfl
  have hrel64 : AtomSep.ObjLink.relocSiteAt tfAtom.relocs 0x64 =
      some { offset := 0x64, kind := .call26, target := .sym edwardsCtEqSym false, addend := 0 } := by decide
  refine AtomSep.ObjLink.step_atom_call26_frameX30 ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    hcode hrel64 rfl rfl rfl (by decide) (by decide)
    hsp2_al (by dsimp only [edwardsCtEqSpec]; decide)
    (hct_eq_site rb2.sp (rb2.sp + 160#64) .full .full mulOut fe51EdZero Q edZero)
    (fun rb68 hcs68 => ?_)
  dsimp only [edwardsCtEqSpec]; rw [hpc68, hsp2]
  have hrb68_sp : rb68 = { rb68 with sp := rb0.sp - 352#64 } := by
    have hs : rb68.sp = rb0.sp - 352#64 := hcs68.12.trans hsp2
    cases rb68; dsimp only at hs; subst hs; rfl
  rw [hrb68_sp]
  sym_open_inv as ⟨hx0_ret⟩
  sym_block
  apply reaches_bind_regs; intro rbExit hrbExit
  have hcs_exit : CalleeSavedPreserved rb0 rbExit := by
    rw [hrbExit]; clear hrbExit; rw [hrb2] at hcs68; clear hrb2
    simp only [csp_simd_iff] at hcs1 hcs68 ⊢
    rcases hcs1 with ⟨_, h20, h21, h22, h23, h24, h25, h26, h27, _, _, _, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
    rcases hcs68 with ⟨_, g20, g21, g22, g23, g24, g25, g26, g27, _, _, _, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15⟩
    exact ⟨trivial, g20.trans h20, g21.trans h21, g22.trans h22, g23.trans h23,
      g24.trans h24, g25.trans h25, g26.trans h26, g27.trans h27, trivial, trivial, trivial,
      gv8.trans hv8, gv9.trans hv9, gv10.trans hv10, gv11.trans hv11,
      gv12.trans hv12, gv13.trans hv13, gv14.trans hv14, gv15.trans hv15⟩
  have hx0_exit : rbExit.x0 = if Q == edZero then 1#64 else 0#64 := by
    rw [hrbExit]; dsimp only; rw [hx0_ret]
    cases hbeq : (Q == edZero)
    · simp only [decide_eq_false (beq_eq_false_iff_ne.mp hbeq)]; decide
    · simp only [decide_eq_true (beq_iff_eq.mp hbeq)]; decide
  refine Reaches.bupd_left
    (Q := StackBelow (rb0.sp - 352#64) 4496 ∗ ptsToUninit (rb0.sp - 352#64) 352 ∗
          ctx ∗ regsOwn rbExit ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (by rw [ptsToUninit_352_frame (rb0.sp - 352#64)]
        sep_frame <;> simp [EdwardsDefs.length_ed51Bytes, Arm64.leBytes64])
    (AtomSep.Reaches.free_stack_frame_uninit_eq hsp_bound (by rfl : 4496 + 352 = 4848) ?_)
  rw [hrbExit] at hcs_exit hx0_exit ⊢
  sym_ret

/-- `AbiCallOk` contract for `EdwardsPoint::is_torsion_free`. -/
theorem edwards_is_torsion_free_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom pl)
    (hcode_mul : ctx ⊢ CodeAtomLoaded rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hro_cst32 : ctx ⊢ RODataAtomLoaded cst32Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hven : ∀ off ∈ isTorsionFreeCallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id off = none := by
      decide)
    (hven_mul : ∀ off ∈ mulScalarCallOffsets,
      pl.veneerAt rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by
      decide)
    (hsym_mul :
      pl.symAddr edwardsMulScalarSym =
        pl.atomAddr rNvXsq_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtB5_12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id := by
      decide)
    (hct_eq : ∀ ptrA ptrB dA dB ptA ptB Q R,
      AbiCallOk onExit (pl.symAddr edwardsCtEqSym) ctx (edwardsCtEqSpec ptrA ptrB dA dB ptA ptB Q R))
    (hproj_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projLookupFromSym) ctx (projLookupFromSpec dst src dIn p Q))
    (hproj_sel : ∀ dst tPtr dTab tab Q d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointE6selectB7Atom.id)
        ctx (projLookupSelectSpec dst tPtr dTab tab Q d))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint15is_torsion_freeAtom.id)
      ctx (edwardsIsTorsionFreeSpec selfPtr dqSelf pt P) := by
  have hmul_scalar_site : ∀ dst ptPtr scPtr dPt dSc p Q bs,
      AbiCallOk onExit (pl.callTarget tfAtom.id 0x20 (.sym edwardsMulScalarSym false))
        ctx (edwardsMulScalarSpec dst ptPtr scPtr dPt dSc p Q bs) := fun dst ptPtr scPtr dPt dSc p Q bs => by
    simpa [LinkPlacement.callTarget, hven 0x20 (by decide), LinkPlacement.targetBase, hsym_mul] using
      edwards_mul_scalar_atom_ok dst ptPtr scPtr dPt dSc p Q bs
        hcode_mul hcode_radix16 hro_one hven_mul hproj_from hproj_sel hadd_proj hdouble hmul
  dsimp only [edwardsMulScalarSym] at hmul_scalar_site
  have hct_eq_site : ∀ ptrA ptrB dA dB ptA ptB Q R,
      AbiCallOk onExit (pl.callTarget tfAtom.id 0x64 (.sym edwardsCtEqSym false))
        ctx (edwardsCtEqSpec ptrA ptrB dA dB ptA ptB Q R) := fun ptrA ptrB dA dB ptA ptB Q R => by
    simpa [LinkPlacement.callTarget, hven 0x64 (by decide), LinkPlacement.targetBase] using
      hct_eq ptrA ptrB dA dB ptA ptB Q R
  obtain ⟨hcst_len, hcst_eval, hcst_lt⟩ := cst32Atom_props
  apply AbiCallOk.of_exact_stack; intro rb hsp_al
  dsimp only [edwardsIsTorsionFreeSpec]; sym_open_inv as ⟨hx0, hpt_val, hself_bnd⟩
  refine with_roData_ptsTo cst32Atom hro_cst32 rfl (by decide) fun _ hcst_bnd => ?_
  sym_stack_alloc 352
  rw [ptsToUninit_352_prologue_split (rb.sp - 352#64)]
  sym_block
  have hsub_sp : (rb.sp - 352#64).toNat = rb.sp.toNat - 352 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 352 ≤ rb.sp.toNat; omega)
  have hb_sp0 : (rb.sp - 352#64).toNat + 160 ≤ 2 ^ 64 := by have := rb.sp.isLt; rw [hsub_sp]; omega
  have hcst_bnd64 : (pl.atomAddr cst32Atom.id).toNat + 32 ≤ 2 ^ 64 := by dsimp only [cst32Atom] at hcst_bnd ⊢; omega
  have hctx_cst : (ctx ∗ ptsTo (pl.atomAddr cst32Atom.id) .discarded cst32Atom.bytes) ⊢ ctx :=
    AtomSep.sepConj_elim_left _ _
  have hcode_cst := AtomSep.Entails.trans hctx_cst hcode
  sym_call (AbiCallOk.mono_ctx hctx_cst
    (hmul_scalar_site (rb.sp - 352#64) selfPtr (pl.atomAddr cst32Atom.id) dqSelf .discarded pt P cst32Atom.bytes))
  clear hcode_cst hctx_cst
  sym_open_inv as ⟨mulOut, hmulOut_raw⟩
  refine Reaches.mono_pre (AtomSep.sepConj_mono_right ctx (AtomSep.sepConj_elim_right _ _)) ?_
  have hmulOut : Ed51Valid mulOut (edSmul edOrderL P) := by rwa [hcst_eval] at hmulOut_raw
  apply reaches_bind_regs; intro rb1 hrb1
  have hcs1 : CalleeSavedPreserved { rb with x19 := rb1.x19, x28 := rb1.x28, x29 := rb1.x29, sp := rb1.sp } rb1 := by
    rw [hrb1]; clear hrb1; simp only [csp_simd_iff] at *
    simp only [*, and_self]
  refine Reaches.mono_pre ?_
    (tf_post_mul_ok selfPtr dqSelf pt mulOut (edSmul edOrderL P) rb rb1 hcode hro_one hct_eq_site
      hsp_bound hsp_al hmulOut (by rw [hrb1]) (by rw [hrb1]) hcs1)
  sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulTorsion
