/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit

/-!
# Kyber-1024 Decaps General Forward NTT Top-Level Proof (`Ntt1024FwdGen`)

Proves the `len = 4`, `len = 2`, and unrolled Barrett phases and composes the full general NEON
forward NTT kernel `kyber_decaps_fwd_gen_ok` (`neon::kyber_decapsulate` `+0x0720..+0x1824`)
connected to `neonPolyNtt16_spec` (`PolyBounded16 1664` and `PolyRepresents · (polyNtt f)`),
and re-exports `kyber_decaps_fwd_gen_setup_ok` (`+0x04bc..+0x05f0`) for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo subPState
  sepConj_assoc sepConj_comm sepConj_left_comm bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly polyNtt bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 PolyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNtt16 neonPolyNtt16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom zetaAtom kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length bytesToPoly16_poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
  vecStage4 vecStage2 vecBarrett vecPolyNttGen vecPolyNttGen_eq simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (zetaTreeNttBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  reaches_enter_named_subAtom_zetaNtt reaches_exit_named_subAtom_zeta
  ptsTo_poly32_slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  trunc16_bv64_ofNat layer4_pair_step layer2_pair_step zetaNttSlots ptsTo_zetaTreeNtt_slots
  finish_poly32_out_via finish_stage32_out
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0 (
  DecGenZetaSlots DecGenStackConsts DecFwdGenSetupPost DecFwdGenPost
  kyber_decaps_fwd_gen_setup_ok dec_fwd_gen_layers8_ok
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen0 (
  DecGenZetaSlots DecGenStackConsts DecFwdGenSetupPost DecFwdGenPost
  kyber_decaps_fwd_gen_setup_ok
)

/-! ## 1. Sub-Atoms `3203..3205` -/

@[expose] def decFwdGenLayer4Atom : AtomSep.ObjLink.CodeAtom :=
  subAtom 3203 (slice_atom_bytes% kyberDecapsNeonAtom 0x14c4 0x60)
theorem decFwdGenLayer4Atom_len : decFwdGenLayer4Atom.bytes.length = 0x60 := by decide +kernel
theorem decFwdGenLayer4Atom_norel : decFwdGenLayer4Atom.relocs = [] := rfl
theorem decFwdGenLayer4Atom_align : Nat.max decFwdGenLayer4Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdGenLayer2Atom : AtomSep.ObjLink.CodeAtom :=
  subAtom 3204 (slice_atom_bytes% kyberDecapsNeonAtom 0x1524 0x64)
theorem decFwdGenLayer2Atom_len : decFwdGenLayer2Atom.bytes.length = 0x64 := by decide +kernel
theorem decFwdGenLayer2Atom_norel : decFwdGenLayer2Atom.relocs = [] := rfl
theorem decFwdGenLayer2Atom_align : Nat.max decFwdGenLayer2Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdGenBarrettAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 3205 (slice_atom_bytes% kyberDecapsNeonAtom 0x1588 0x29c)
theorem decFwdGenBarrettAtom_len : decFwdGenBarrettAtom.bytes.length = 0x29c := by decide +kernel
theorem decFwdGenBarrettAtom_norel : decFwdGenBarrettAtom.relocs = [] := rfl
theorem decFwdGenBarrettAtom_align : Nat.max decFwdGenBarrettAtom.align 4 % 4 = 0 := rfl

private def decBarrettC0 : AtomSep.ObjLink.CodeAtom := subAtom 32050 (slice_atom_bytes% kyberDecapsNeonAtom 0x1588 0x48)
private theorem decBarrettC0_len : decBarrettC0.bytes.length = 0x48 := by decide +kernel
private theorem decBarrettC0_norel : decBarrettC0.relocs = [] := rfl
private theorem decBarrettC0_align : Nat.max decBarrettC0.align 4 % 4 = 0 := rfl

private def decBarrettC1 : AtomSep.ObjLink.CodeAtom := subAtom 32051 (slice_atom_bytes% kyberDecapsNeonAtom 0x15d0 0x74)
private theorem decBarrettC1_len : decBarrettC1.bytes.length = 0x74 := by decide +kernel
private theorem decBarrettC1_norel : decBarrettC1.relocs = [] := rfl
private theorem decBarrettC1_align : Nat.max decBarrettC1.align 4 % 4 = 0 := rfl

private def decBarrettC2 : AtomSep.ObjLink.CodeAtom := subAtom 32052 (slice_atom_bytes% kyberDecapsNeonAtom 0x1644 0x74)
private theorem decBarrettC2_len : decBarrettC2.bytes.length = 0x74 := by decide +kernel
private theorem decBarrettC2_norel : decBarrettC2.relocs = [] := rfl
private theorem decBarrettC2_align : Nat.max decBarrettC2.align 4 % 4 = 0 := rfl

private def decBarrettC3 : AtomSep.ObjLink.CodeAtom := subAtom 32053 (slice_atom_bytes% kyberDecapsNeonAtom 0x16b8 0x74)
private theorem decBarrettC3_len : decBarrettC3.bytes.length = 0x74 := by decide +kernel
private theorem decBarrettC3_norel : decBarrettC3.relocs = [] := rfl
private theorem decBarrettC3_align : Nat.max decBarrettC3.align 4 % 4 = 0 := rfl

private def decBarrettC4 : AtomSep.ObjLink.CodeAtom := subAtom 32054 (slice_atom_bytes% kyberDecapsNeonAtom 0x172c 0x74)
private theorem decBarrettC4_len : decBarrettC4.bytes.length = 0x74 := by decide +kernel
private theorem decBarrettC4_norel : decBarrettC4.relocs = [] := rfl
private theorem decBarrettC4_align : Nat.max decBarrettC4.align 4 % 4 = 0 := rfl

private def decBarrettC5 : AtomSep.ObjLink.CodeAtom := subAtom 32055 (slice_atom_bytes% kyberDecapsNeonAtom 0x17a0 0x84)
private theorem decBarrettC5_len : decBarrettC5.bytes.length = 0x84 := by decide +kernel
private theorem decBarrettC5_norel : decBarrettC5.relocs = [] := rfl
private theorem decBarrettC5_align : Nat.max decBarrettC5.align 4 % 4 = 0 := rfl

local macro "step_barrett_sub" sub:ident subLen:ident subNoRel:ident subAl:ident
    startOff:num lenOff:num endOff:num : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom $sub rfl (start := $startOff) (len := $lenOff)
      decFwdGenBarrettAtom_len (by decide +kernel) fun plC hlinkC => ?_
    sym_ntt_seg $sub $subLen $subNoRel $subAl to $lenOff
    refine reaches_exit_named_subAtom $sub rfl hlinkC (endOff := $endOff) (by decide) ?_ (by sep_perm)))

/-! ## 2. `len = 4`, `len = 2`, Barrett & `kyber_decaps_fwd_gen_ok` (`+0x0720..+0x1824`) -/

private theorem simdZip1_2d_eq_simdIns64 (a b : BitVec 128) :
    Ntt1024Base.simdZip1_2d a b =
      Ntt1024Base.simdIns64 a 1 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) :=
  rfl

private theorem layer4_pair_step_trunc {b : Nat} {zLit128 : BitVec 128}
    (hb : b < 16)
    (hz : (Arm64.word32OfBytesLE zetaAtom.bytes (64 + 4 * b)).zeroExtend 128 = zLit128)
    (f : Fin 32 → BitVec 128) :
    let vLo := f ⟨2 * b, by omega⟩
    let vHi := f ⟨2 * b + 1, by omega⟩
    let a := Ntt1024Base.simdZip1_2d vLo vHi
    let bVec := Ntt1024Base.simdZip2_2d vLo vHi
    let zVec := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b zLit128
      0x03020302030203020100010001000100#128
    let t := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h bVec zVec) 1)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h bVec
              (dup8x16 (BitVec.truncate 16 0xf301#64))) zVec)
          (dup8x16 0x0d01#16)) 1)
    let a' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
    let b' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
    (Ntt1024Base.simdZip1_2d a' b', Ntt1024Base.simdZip2_2d a' b') =
      (vecStage4 f ⟨2 * b, by omega⟩, vecStage4 f ⟨2 * b + 1, by omega⟩) := by
  dsimp only
  rw [simdZip1_2d_eq_simdIns64]
  exact layer4_pair_step hb hz f

private theorem dec_fwd_gen_layer4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uPtr : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx8 : rb.x8 = 0#64) (hx9 : rb.x9 = uPtr + 0x10#64)
    (hx11 : rb.x11 = pl.atomAddr zetaAtom.id) (hx25 : rb.x25 = 0xf301#64)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv10 : rb.simd.v10 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdGenPost rb rb.x22 rb.x24 rb' →
      rb'.x11 = pl.atomAddr zetaAtom.id →
      rb'.simd.v0 = dup8x16 0xf301#16 →
      rb'.simd.v10 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1524#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo uPtr .full (poly32Bytes (vecStage4 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x14c4#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo uPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom_zetaNtt decFwdGenLayer4Atom rfl (start := 0x14c4)
    (len := 0x60) kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded decFwdGenLayer4Atom pl' ∗ regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       (ptsTo uPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded decFwdGenLayer4Atom pl' ∗ regsOwn rb ∗
       ptsTo uPtr .full (poly32Bytes g) ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hx8 hx9 hx11 hx25 hv6 hv10 ⊢
  subst hx8; subst hx9; subst hx11; subst hx25; subst hv6; subst hv10
  rw [ptsTo_poly32_slots uPtr, ptsTo_zetaTreeNtt_slots]
  dsimp only [zetaNttSlots]
  iterate 15 (
    sym_ntt_seg decFwdGenLayer4Atom decFwdGenLayer4Atom_len decFwdGenLayer4Atom_norel
      decFwdGenLayer4Atom_align to 0x0
  )
  sym_ntt_seg decFwdGenLayer4Atom decFwdGenLayer4Atom_len decFwdGenLayer4Atom_norel
    decFwdGenLayer4Atom_align to 0x60
  refine finish_stage32_out (vecStage4 g)
    (layer4_pair_step_trunc (b := 0) (by decide) ?_ g) (layer4_pair_step_trunc (b := 1) (by decide) ?_ g)
    (layer4_pair_step_trunc (b := 2) (by decide) ?_ g) (layer4_pair_step_trunc (b := 3) (by decide) ?_ g)
    (layer4_pair_step_trunc (b := 4) (by decide) ?_ g) (layer4_pair_step_trunc (b := 5) (by decide) ?_ g)
    (layer4_pair_step_trunc (b := 6) (by decide) ?_ g) (layer4_pair_step_trunc (b := 7) (by decide) ?_ g)
    (layer4_pair_step_trunc (b := 8) (by decide) ?_ g) (layer4_pair_step_trunc (b := 9) (by decide) ?_ g)
    (layer4_pair_step_trunc (b := 10) (by decide) ?_ g) (layer4_pair_step_trunc (b := 11) (by decide) ?_ g)
    (layer4_pair_step_trunc (b := 12) (by decide) ?_ g) (layer4_pair_step_trunc (b := 13) (by decide) ?_ g)
    (layer4_pair_step_trunc (b := 14) (by decide) ?_ g) (layer4_pair_step_trunc (b := 15) (by decide) ?_ g) ?_
  any_goals decide +kernel
  refine reaches_exit_named_subAtom_zeta decFwdGenLayer4Atom rfl hlink zetaTreeNttBytes
    (endOff := 0x1524) (by decide) (P' := ptsTo uPtr .full (poly32Bytes (vecStage4 g)) ∗ R)
    (hcont _ ?_ rfl rfl rfl) ?_
  · unfold DecFwdGenPost; dsimp -zeta only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm

private theorem dec_fwd_gen_layer2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uPtr : BitVec 64} {dC : Dfrac} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx11 : rb.x11 = pl.atomAddr zetaAtom.id) (hx24 : rb.x24 = uPtr + 0x10#64)
    (hv0 : rb.simd.v0 = dup8x16 0xf301#16) (hv10 : rb.simd.v10 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdGenPost rb rb.x22 rb.x24 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1588#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo uPtr .full (poly32Bytes (vecStage2 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1524#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo uPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom_zetaNtt decFwdGenLayer2Atom rfl (start := 0x1524)
    (len := 0x64) kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  have hsp_al : ((rb.sp &&& 0b1111#64) == 0#64) = true :=
    (bv64_aligned16_iff_mod16 rb.sp).mpr hsp
  rw [show (CodeAtomLoaded decFwdGenLayer2Atom pl' ∗ regsOwn rb ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       (ptsTo (rb.sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo uPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded decFwdGenLayer2Atom pl' ∗ regsOwn rb ∗
       ptsTo uPtr .full (poly32Bytes g) ∗
       ptsTo (rb.sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (pl.atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hsp hsp_al hx11 hx24 hv0 hv10 ⊢
  subst hx11; subst hx24; subst hv0; subst hv10
  rw [ptsTo_poly32_slots uPtr, ptsTo_zetaTreeNtt_slots]
  dsimp only [zetaNttSlots]
  sym_ntt_seg decFwdGenLayer2Atom decFwdGenLayer2Atom_len decFwdGenLayer2Atom_norel
    decFwdGenLayer2Atom_align to 0x0c
  iterate 15 (
    sym_ntt_seg decFwdGenLayer2Atom decFwdGenLayer2Atom_len decFwdGenLayer2Atom_norel
      decFwdGenLayer2Atom_align to 0x0c
  )
  sym_ntt_seg decFwdGenLayer2Atom decFwdGenLayer2Atom_len decFwdGenLayer2Atom_norel
    decFwdGenLayer2Atom_align to 0x64
  pull_poly32_out decFwdGenLayer2Atom uPtr
  refine finish_stage32_out (vecStage2 g)
    (layer2_pair_step (b := 0) (by decide) ?_ g) (layer2_pair_step (b := 1) (by decide) ?_ g)
    (layer2_pair_step (b := 2) (by decide) ?_ g) (layer2_pair_step (b := 3) (by decide) ?_ g)
    (layer2_pair_step (b := 4) (by decide) ?_ g) (layer2_pair_step (b := 5) (by decide) ?_ g)
    (layer2_pair_step (b := 6) (by decide) ?_ g) (layer2_pair_step (b := 7) (by decide) ?_ g)
    (layer2_pair_step (b := 8) (by decide) ?_ g) (layer2_pair_step (b := 9) (by decide) ?_ g)
    (layer2_pair_step (b := 10) (by decide) ?_ g) (layer2_pair_step (b := 11) (by decide) ?_ g)
    (layer2_pair_step (b := 12) (by decide) ?_ g) (layer2_pair_step (b := 13) (by decide) ?_ g)
    (layer2_pair_step (b := 14) (by decide) ?_ g) (layer2_pair_step (b := 15) (by decide) ?_ g) ?_
  any_goals decide +kernel
  refine reaches_exit_named_subAtom_zeta decFwdGenLayer2Atom rfl hlink zetaTreeNttBytes
    (endOff := 0x1588) (by decide)
    (P' := ptsTo (sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
           ptsTo uPtr .full (poly32Bytes (vecStage2 g)) ∗ R)
    (hcont _ ?_) ?_
  · unfold DecFwdGenPost; dsimp -zeta only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm

private theorem dec_fwd_gen_barrett_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uPtr iNext : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx22 : rb.x22 = uPtr) (hx24 : rb.x24 = uPtr + 0x10#64) (hx28 : rb.x28 = iNext)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdGenPost rb iNext (uPtr + 0x210#64) rb' →
      rb'.pstate = subPState iNext 4#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo uPtr .full (poly32Bytes (vecBarrett g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1588#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo uPtr .full (poly32Bytes g) ∗ R) post := by
  refine reaches_enter_named_subAtom decFwdGenBarrettAtom rfl (start := 0x1588) (len := 0x29c)
    kyberDecapsNeonAtom_bytes_len (by decide +kernel) fun pl' hlink => ?_
  rw [show (CodeAtomLoaded decFwdGenBarrettAtom pl' ∗ regsOwn rb ∗
       CodeAtomLoaded kyberDecapsNeonAtom pl ∗ (ptsTo uPtr .full (poly32Bytes g) ∗ R)) =
      (CodeAtomLoaded decFwdGenBarrettAtom pl' ∗ regsOwn rb ∗
       ptsTo uPtr .full (poly32Bytes g) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) by sep_perm]
  cases rb; rename_i sp pstate fpsr simd; cases simd
  dsimp only at hx22 hx24 hx28 ⊢
  cases hx22.symm; cases hx24; cases hx28.symm
  rw [ptsTo_poly32_slots uPtr]
  step_barrett_sub decBarrettC0 decBarrettC0_len decBarrettC0_norel decBarrettC0_align 0x0 0x48 0x48
  generalize hpst : Arm64.PState.mk _ _ _ _ = pst
  step_barrett_sub decBarrettC1 decBarrettC1_len decBarrettC1_norel decBarrettC1_align 0x48 0x74 0xbc
  step_barrett_sub decBarrettC2 decBarrettC2_len decBarrettC2_norel decBarrettC2_align 0xbc 0x74 0x130
  step_barrett_sub decBarrettC3 decBarrettC3_len decBarrettC3_norel decBarrettC3_align 0x130 0x74 0x1a4
  step_barrett_sub decBarrettC4 decBarrettC4_len decBarrettC4_norel decBarrettC4_align 0x1a4 0x74 0x218
  step_barrett_sub decBarrettC5 decBarrettC5_len decBarrettC5_norel decBarrettC5_align 0x218 0x84 0x29c
  subst hpst
  refine finish_poly32_out_via (vecBarrett g) (vecBarrett g) rfl
    (by dsimp only [vecBarrett]
        simp +zetaDelta only [trunc16_bv64_ofNat, Nat.reduceMod, simdBarrett_mla_eq]) ?_
  have hperm_gb : ∀ (reg : SepProp),
      (CodeAtomLoaded decFwdGenBarrettAtom pl' ∗ reg ∗
       ptsTo uPtr .full (poly32Bytes (vecBarrett g)) ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ R)) =
      (CodeAtomLoaded decFwdGenBarrettAtom pl' ∗ reg ∗
       (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        ptsTo uPtr .full (poly32Bytes (vecBarrett g)) ∗ R)) := by
    intro reg; sep_perm
  rw [hperm_gb]
  refine reaches_exit_named_subAtom decFwdGenBarrettAtom rfl hlink (endOff := 0x1824) (by decide)
    (hcont _ ?_ rfl) rfl
  unfold DecFwdGenPost; dsimp -zeta only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Full general NEON `ntt_at_layer_7..1 + barrett` body in `neon::kyber_decapsulate`
    (`+0x0720..+0x1824`) connected to `neonPolyNtt16_spec`. -/
theorem kyber_decaps_fwd_gen_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {uPtr iNext : BitVec 64} {dC : Dfrac}
    {inBs : List (BitVec 8)} {f : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx22 : rb.x22 = uPtr) (hx24 : rb.x24 = uPtr + 0x10#64)
    (hx25 : rb.x25 = 0xf301#64) (hx28 : rb.x28 = iNext)
    (hin_len : inBs.length = 512) (hf_sz : f.size = 256)
    (hin_b : PolyBounded16 3328 (bytesToPoly16 inBs))
    (hin_r : PolyRepresents (bytesToPoly16 inBs) f)
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DecFwdGenPost rb iNext (uPtr + 0x210#64) rb' →
      rb'.pstate = subPState iNext 4#64 →
      outBs.length = 512 →
      bytesToPoly16 outBs = neonPolyNtt16 (bytesToPoly16 inBs) →
      (polyNtt f).size = 256 →
      PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt f) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x1824#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         DecGenStackConsts rb'.sp dC ∗
         ptsTo uPtr .full outBs ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x0720#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       DecGenStackConsts rb.sp dC ∗
       ptsTo uPtr .full inBs ∗ R) post := by
  let p := bytesToPoly16 inBs
  have hin_eq := (poly32Bytes_polyVec128_bytesToPoly16 hin_len).symm
  rw [hin_eq, show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗ DecGenStackConsts rb.sp dC ∗
       ptsTo uPtr .full (poly32Bytes (PolyVec128 p)) ∗ R) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       DecGenStackConsts rb.sp dC ∗
       ptsTo uPtr .full (poly32Bytes (PolyVec128 p)) ∗
       (RODataAtomLoaded zetaAtom pl ∗ R)) by sep_perm]
  refine dec_fwd_gen_layers8_ok hsp hx22 hx24 fun rb1 h1 hx8_1 hx9_1 hx11_1 hv6_1 hv10_1 => ?_
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let g1 := Ntt1024FwdBase.vecGenAfter8 (PolyVec128 p)
  let g2 := vecStage4 g1
  let g3 := vecStage2 g2
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb1 ∗
       DecGenStackConsts rb1.sp dC ∗ ptsTo uPtr .full (poly32Bytes g1) ∗
       (RODataAtomLoaded zetaAtom pl ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb1 ∗
       ptsTo uPtr .full (poly32Bytes g1) ∗
       (DecGenStackConsts rb1.sp dC ∗ R)) by sep_perm]
  refine dec_fwd_gen_layer4_ok hx8_1 hx9_1 hx11_1
    (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx25)
    hv6_1 hv10_1 fun rb2 h2 hx11_2 hv0_2 hv10_2 => ?_
  have h12 := h1.trans h2
  have hsp2 : rb2.sp = rb1.sp := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp2]
  dsimp only [DecGenStackConsts]
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb2 ∗
       ptsTo uPtr .full (poly32Bytes g2) ∗
       ((ptsTo (rb2.sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (rb2.sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
         DecGenZetaSlots rb2.sp dC) ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb2 ∗
       ptsTo (rb2.sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo uPtr .full (poly32Bytes g2) ∗
       (ptsTo (rb2.sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
        DecGenZetaSlots rb2.sp dC ∗ R)) by sep_perm]
  refine dec_fwd_gen_layer2_ok ((hsp2.trans hsp1) ▸ hsp) hx11_2
    (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    hv0_2 hv10_2 fun rb3 h3 => ?_
  have h13 := h12.trans h3
  have hsp3 : rb3.sp = rb2.sp := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp3]
  have hfold_cst :
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb3 ∗
       ptsTo (rb3.sp + 0x180#64) dC (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo uPtr .full (poly32Bytes g3) ∗
       (ptsTo (rb3.sp + 0x190#64) dC (leBytes128 0x03020302030203020100010001000100#128) ∗
        DecGenZetaSlots rb3.sp dC ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb3 ∗
       ptsTo uPtr .full (poly32Bytes g3) ∗
       (RODataAtomLoaded zetaAtom pl ∗ DecGenStackConsts rb3.sp dC ∗ R)) := by
    dsimp only [DecGenStackConsts]; sep_perm
  rw [hfold_cst]
  refine dec_fwd_gen_barrett_ok
    (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
      (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
        h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
    (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx28) fun rb4 h4 hpst4 => ?_
  have h14 := h13.trans h4
  have hsp4 : rb4.sp = rb3.sp := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp4]
  let outBs := poly32Bytes (vecPolyNttGen (PolyVec128 p))
  change Reaches onExit _
    (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb4 ∗ ptsTo uPtr .full outBs ∗ _) post
  rw [show (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb4 ∗ ptsTo uPtr .full outBs ∗
       (RODataAtomLoaded zetaAtom pl ∗ DecGenStackConsts rb4.sp dC ∗ R)) =
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
       DecGenStackConsts rb4.sp dC ∗ ptsTo uPtr .full outBs ∗ R) by sep_perm]
  have hp_sz : p.size = 256 := by simp [p, bytesToPoly16]
  have hout_eq : bytesToPoly16 outBs = neonPolyNtt16 p := by
    dsimp [outBs]; rw [bytesToPoly16_poly32Bytes, vecPolyNttGen_eq hp_sz]
  rcases neonPolyNtt16_spec hin_b hin_r hf_sz with ⟨hntt_sz, hbnd, hrep⟩
  exact hpost rb4 outBs h14 hpst4 (poly32Bytes_length _) hout_eq hntt_sz
    (hout_eq.symm ▸ hbnd) (hout_eq.symm ▸ hrep)

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdGen
