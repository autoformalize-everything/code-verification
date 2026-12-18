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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdExit
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine

/-!
# Kyber-1024 Binomial Forward NTT Top-Level Proofs (`Ntt1024FwdBinom`)

Proves the `len = 4`, `len = 2`, and unrolled Barrett phases and composes the full binomial NEON
forward NTT kernels:
- `kyber_encaps_fwd_binom_ok` (`neon::kyber_encapsulate` `+0x4748..+0x5714`)
- `kyber_decaps_fwd_binom_ok` (`neon::kyber_decapsulate` `+0x8088..+0x9070`)
connected to `neonPolyNttBinomial16_spec` (`PolyBounded16 1664` and `PolyRepresents · (polyNtt f)`)
for `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsToUninit subPState
  bv64_aligned16_iff_mod16
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly polyNtt bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16 neonPolyNttBinomial16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberDecapsNeonAtom zetaAtom
  kyberEncapsNeonAtom_bytes_len kyberDecapsNeonAtom_bytes_len subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length bytesToPoly16_poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
  vecStage4 vecStage2 vecBarrett vecPolyNttBinom vecPolyNttBinom_eq simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (zetaTreeNttBytes reaches_with_scratch512)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  reaches_enter_named_subAtom reaches_exit_named_subAtom
  reaches_enter_named_subAtom_zetaNtt reaches_exit_named_subAtom_zeta
  ptsTo_poly32_slots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdCommon (
  trunc16_bv64_ofNat layer4_pair_step layer2_pair_step zetaNttSlots ptsTo_zetaTreeNtt_slots
  finish_poly32_out_via finish_stage32_out
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 (
  EncBinomConsts EncFwdBinomPost enc_fwd_binom_layers8_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 (
  DecBinomConsts DecFwdBinomPost dec_fwd_binom_layers8_ok
)

export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom0 (EncBinomConsts EncFwdBinomPost)
export LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom1 (DecBinomConsts DecFwdBinomPost)

/-! ## 1. Sub-Atoms `3102..3107` & Shared Proof Macros -/

@[expose] def encFwdBinomLayer4Atom : AtomSep.ObjLink.CodeAtom := subAtom 3102 (slice_atom_bytes% kyberEncapsNeonAtom 0x53b4 0x60)
theorem encFwdBinomLayer4Atom_len : encFwdBinomLayer4Atom.bytes.length = 0x60 := by decide +kernel
theorem encFwdBinomLayer4Atom_norel : encFwdBinomLayer4Atom.relocs = [] := rfl
theorem encFwdBinomLayer4Atom_align : Nat.max encFwdBinomLayer4Atom.align 4 % 4 = 0 := rfl

@[expose] def encFwdBinomLayer2Atom : AtomSep.ObjLink.CodeAtom := subAtom 3103 (slice_atom_bytes% kyberEncapsNeonAtom 0x5414 0x64)
theorem encFwdBinomLayer2Atom_len : encFwdBinomLayer2Atom.bytes.length = 0x64 := by decide +kernel
theorem encFwdBinomLayer2Atom_norel : encFwdBinomLayer2Atom.relocs = [] := rfl
theorem encFwdBinomLayer2Atom_align : Nat.max encFwdBinomLayer2Atom.align 4 % 4 = 0 := rfl

@[expose] def encFwdBinomBarrettAtom : AtomSep.ObjLink.CodeAtom := subAtom 3104 (slice_atom_bytes% kyberEncapsNeonAtom 0x5478 0x29c)
theorem encFwdBinomBarrettAtom_len : encFwdBinomBarrettAtom.bytes.length = 0x29c := by decide +kernel
theorem encFwdBinomBarrettAtom_norel : encFwdBinomBarrettAtom.relocs = [] := rfl
theorem encFwdBinomBarrettAtom_align : Nat.max encFwdBinomBarrettAtom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomLayer4Atom : AtomSep.ObjLink.CodeAtom := subAtom 3105 (slice_atom_bytes% kyberDecapsNeonAtom 0x8d10 0x60)
theorem decFwdBinomLayer4Atom_len : decFwdBinomLayer4Atom.bytes.length = 0x60 := by decide +kernel
theorem decFwdBinomLayer4Atom_norel : decFwdBinomLayer4Atom.relocs = [] := rfl
theorem decFwdBinomLayer4Atom_align : Nat.max decFwdBinomLayer4Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomLayer2Atom : AtomSep.ObjLink.CodeAtom := subAtom 3106 (slice_atom_bytes% kyberDecapsNeonAtom 0x8d70 0x64)
theorem decFwdBinomLayer2Atom_len : decFwdBinomLayer2Atom.bytes.length = 0x64 := by decide +kernel
theorem decFwdBinomLayer2Atom_norel : decFwdBinomLayer2Atom.relocs = [] := rfl
theorem decFwdBinomLayer2Atom_align : Nat.max decFwdBinomLayer2Atom.align 4 % 4 = 0 := rfl

@[expose] def decFwdBinomBarrettAtom : AtomSep.ObjLink.CodeAtom := subAtom 3107 (slice_atom_bytes% kyberDecapsNeonAtom 0x8dd4 0x29c)
theorem decFwdBinomBarrettAtom_len : decFwdBinomBarrettAtom.bytes.length = 0x29c := by decide +kernel
theorem decFwdBinomBarrettAtom_norel : decFwdBinomBarrettAtom.relocs = [] := rfl
theorem decFwdBinomBarrettAtom_align : Nat.max decFwdBinomBarrettAtom.align 4 % 4 = 0 := rfl

local macro "def_barrett_chunks" parentAtom:ident pfx:ident baseId:num
    o0:num o1:num o2:num o3:num o4:num o5:num o6:num : command => `(
  private def $(Lean.mkIdent (pfx.getId.appendAfter "C0")) : AtomSep.ObjLink.CodeAtom :=
    subAtom ($baseId + 0) (slice_atom_bytes% $parentAtom $o0 0x24)
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C0_len")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C0"))).bytes.length = 0x24 := by decide +kernel
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C0_norel")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C0"))).relocs = [] := rfl
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C0_align")) :
      Nat.max ($(Lean.mkIdent (pfx.getId.appendAfter "C0"))).align 4 % 4 = 0 := rfl

  private def $(Lean.mkIdent (pfx.getId.appendAfter "C1")) : AtomSep.ObjLink.CodeAtom :=
    subAtom ($baseId + 1) (slice_atom_bytes% $parentAtom $o1 0x68)
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C1_len")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C1"))).bytes.length = 0x68 := by decide +kernel
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C1_norel")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C1"))).relocs = [] := rfl
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C1_align")) :
      Nat.max ($(Lean.mkIdent (pfx.getId.appendAfter "C1"))).align 4 % 4 = 0 := rfl

  private def $(Lean.mkIdent (pfx.getId.appendAfter "C2")) : AtomSep.ObjLink.CodeAtom :=
    subAtom ($baseId + 2) (slice_atom_bytes% $parentAtom $o2 0x68)
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C2_len")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C2"))).bytes.length = 0x68 := by decide +kernel
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C2_norel")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C2"))).relocs = [] := rfl
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C2_align")) :
      Nat.max ($(Lean.mkIdent (pfx.getId.appendAfter "C2"))).align 4 % 4 = 0 := rfl

  private def $(Lean.mkIdent (pfx.getId.appendAfter "C3")) : AtomSep.ObjLink.CodeAtom :=
    subAtom ($baseId + 3) (slice_atom_bytes% $parentAtom $o3 0x68)
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C3_len")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C3"))).bytes.length = 0x68 := by decide +kernel
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C3_norel")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C3"))).relocs = [] := rfl
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C3_align")) :
      Nat.max ($(Lean.mkIdent (pfx.getId.appendAfter "C3"))).align 4 % 4 = 0 := rfl

  private def $(Lean.mkIdent (pfx.getId.appendAfter "C4")) : AtomSep.ObjLink.CodeAtom :=
    subAtom ($baseId + 4) (slice_atom_bytes% $parentAtom $o4 0x68)
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C4_len")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C4"))).bytes.length = 0x68 := by decide +kernel
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C4_norel")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C4"))).relocs = [] := rfl
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C4_align")) :
      Nat.max ($(Lean.mkIdent (pfx.getId.appendAfter "C4"))).align 4 % 4 = 0 := rfl

  private def $(Lean.mkIdent (pfx.getId.appendAfter "C5")) : AtomSep.ObjLink.CodeAtom :=
    subAtom ($baseId + 5) (slice_atom_bytes% $parentAtom $o5 0x6c)
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C5_len")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C5"))).bytes.length = 0x6c := by decide +kernel
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C5_norel")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C5"))).relocs = [] := rfl
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C5_align")) :
      Nat.max ($(Lean.mkIdent (pfx.getId.appendAfter "C5"))).align 4 % 4 = 0 := rfl

  private def $(Lean.mkIdent (pfx.getId.appendAfter "C6")) : AtomSep.ObjLink.CodeAtom :=
    subAtom ($baseId + 6) (slice_atom_bytes% $parentAtom $o6 0x6c)
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C6_len")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C6"))).bytes.length = 0x6c := by decide +kernel
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C6_norel")) :
      ($(Lean.mkIdent (pfx.getId.appendAfter "C6"))).relocs = [] := rfl
  private theorem $(Lean.mkIdent (pfx.getId.appendAfter "C6_align")) :
      Nat.max ($(Lean.mkIdent (pfx.getId.appendAfter "C6"))).align 4 % 4 = 0 := rfl)

def_barrett_chunks kyberEncapsNeonAtom encBinBar 31040 0x5478 0x549c 0x5504 0x556c 0x55d4 0x563c 0x56a8
def_barrett_chunks kyberDecapsNeonAtom decBinBar 31070 0x8dd4 0x8df8 0x8e60 0x8ec8 0x8f30 0x8f98 0x9004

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

local macro "finish_stage32_pairs" stageFn:ident pairFn:ident g:ident : tactic =>
  `(tactic| (
    refine finish_stage32_out ($stageFn $g)
      ($pairFn (b := 0) (by decide) ?_ $g) ($pairFn (b := 1) (by decide) ?_ $g)
      ($pairFn (b := 2) (by decide) ?_ $g) ($pairFn (b := 3) (by decide) ?_ $g)
      ($pairFn (b := 4) (by decide) ?_ $g) ($pairFn (b := 5) (by decide) ?_ $g)
      ($pairFn (b := 6) (by decide) ?_ $g) ($pairFn (b := 7) (by decide) ?_ $g)
      ($pairFn (b := 8) (by decide) ?_ $g) ($pairFn (b := 9) (by decide) ?_ $g)
      ($pairFn (b := 10) (by decide) ?_ $g) ($pairFn (b := 11) (by decide) ?_ $g)
      ($pairFn (b := 12) (by decide) ?_ $g) ($pairFn (b := 13) (by decide) ?_ $g)
      ($pairFn (b := 14) (by decide) ?_ $g) ($pairFn (b := 15) (by decide) ?_ $g) ?_
    any_goals decide +kernel))

local macro "prove_binom_layer4" parentAtom:ident parentLen:ident sub:ident subLen:ident subNoRel:ident subAl:ident
    startOff:num endOff:num PostTy:ident pl:ident outPtr:ident g:ident rb:ident R:ident
    hx0:ident hx9:ident hx15:ident hzeta:ident hvMask:ident hvQ:ident hcont:ident : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom_zetaNtt $sub rfl (start := $startOff)
      (len := 0x60) $parentLen (by decide +kernel) fun pl' hlink => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded $sub pl' ∗ regsOwn $rb ∗ ptsTo $outPtr .full (poly32Bytes $g) ∗
        ptsTo (($pl).atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
        (CodeAtomLoaded $parentAtom $pl ∗ RODataAtomLoaded zetaAtom $pl ∗ $R))
      (by sep_perm) ?_
    rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    cases simd
    dsimp only at $hx0 $hx9 $hx15 $hzeta $hvMask $hvQ ⊢
    subst $hx0 $hx9 $hx15 $hzeta $hvMask $hvQ
    rw [ptsTo_poly32_slots $outPtr, ptsTo_zetaTreeNtt_slots]; dsimp only [zetaNttSlots]
    iterate 15 (sym_ntt_seg $sub $subLen $subNoRel $subAl to 0x0)
    sym_ntt_seg $sub $subLen $subNoRel $subAl to 0x60
    finish_stage32_pairs vecStage4 layer4_pair_step_trunc $g
    refine reaches_exit_named_subAtom_zeta $sub rfl hlink zetaTreeNttBytes
      (endOff := $endOff) (by decide) (P' := ptsTo $outPtr .full (poly32Bytes (vecStage4 $g)) ∗ $R)
      ($hcont _ (by unfold $PostTy; dsimp -zeta only; mlkem_regs_refl) rfl rfl)
      (by rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm)))

local macro "prove_binom_layer2" parentAtom:ident parentLen:ident sub:ident subLen:ident subNoRel:ident subAl:ident
    startOff:num endOff:num c0Off:term:max PostTy:ident pl:ident outPtr:ident dC0:ident g:ident rb:ident R:ident
    hsp:ident hx8:ident hzeta:ident hvM:ident hvQ:ident hcont:ident : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom_zetaNtt $sub rfl (start := $startOff)
      (len := 0x64) $parentLen (by decide +kernel) fun pl' hlink => ?_
    have hsp_al : ((($rb).sp &&& 0b1111#64) == 0#64) = true := (bv64_aligned16_iff_mod16 ($rb).sp).mpr $hsp
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded $sub pl' ∗ regsOwn $rb ∗ ptsTo $outPtr .full (poly32Bytes $g) ∗
        ptsTo (($rb).sp + $c0Off) $dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (($pl).atomAddr zetaAtom.id) .discarded zetaTreeNttBytes ∗
        (CodeAtomLoaded $parentAtom $pl ∗ RODataAtomLoaded zetaAtom $pl ∗ $R))
      (by sep_perm) ?_
    rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sp, pstate, fpsr, simd⟩
    cases simd
    dsimp only at $hsp hsp_al $hx8 $hzeta $hvM $hvQ ⊢
    subst $hx8 $hzeta $hvM $hvQ
    rw [ptsTo_poly32_slots $outPtr, ptsTo_zetaTreeNtt_slots]; dsimp only [zetaNttSlots]
    iterate 16 (sym_ntt_seg $sub $subLen $subNoRel $subAl to 0x0c)
    sym_ntt_seg $sub $subLen $subNoRel $subAl to 0x64
    pull_poly32_out $sub $outPtr
    finish_stage32_pairs vecStage2 layer2_pair_step $g
    refine reaches_exit_named_subAtom_zeta $sub rfl hlink zetaTreeNttBytes
      (endOff := $endOff) (by decide)
      (P' := ptsTo (sp + $c0Off) $dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
             ptsTo $outPtr .full (poly32Bytes (vecStage2 $g)) ∗ $R)
      ($hcont _ (by unfold $PostTy; dsimp -zeta only; mlkem_regs_refl))
      (by rw [ptsTo_zetaTreeNtt_slots]; unfold zetaNttSlots; sep_perm)))

local macro "step_barrett_sub" parentLen:ident sub:ident subLen:ident subNoRel:ident subAl:ident
    startOff:num lenOff:num endOff:num : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom $sub rfl (start := $startOff) (len := $lenOff)
      $parentLen (by decide +kernel) fun plC hlinkC => ?_
    sym_ntt_seg $sub $subLen $subNoRel $subAl to $lenOff
    refine reaches_exit_named_subAtom $sub rfl hlinkC (endOff := $endOff) (by decide) ?_ (by sep_perm)))

local macro "prove_binom_barrett" parentAtom:ident parentLen:ident sub:ident subLen:ident
    cPfx:ident startOff:num endOff:num PostTy:ident pl:ident outPtr:ident g:ident rb:ident R:ident
    hx1:ident hx8:ident hx16:ident hx17:ident hx18:ident hcont:ident : tactic =>
  `(tactic| (
    refine reaches_enter_named_subAtom $sub rfl (start := $startOff) (len := 0x29c)
      $parentLen (by decide +kernel) fun pl' hlink => ?_
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded $sub pl' ∗ regsOwn $rb ∗ ptsTo $outPtr .full (poly32Bytes $g) ∗
        (CodeAtomLoaded $parentAtom $pl ∗ $R))
      (by sep_perm) ?_
    rcases ($rb) with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, simd⟩
    cases simd
    dsimp only at $hx1 $hx8 $hx16 $hx17 $hx18 ⊢
    cases ($hx1).symm; cases ($hx8); cases ($hx16); cases ($hx17).symm; cases ($hx18).symm
    rw [ptsTo_poly32_slots $outPtr]
    step_barrett_sub $subLen $(Lean.mkIdent (cPfx.getId.appendAfter "C0")) $(Lean.mkIdent (cPfx.getId.appendAfter "C0_len")) $(Lean.mkIdent (cPfx.getId.appendAfter "C0_norel")) $(Lean.mkIdent (cPfx.getId.appendAfter "C0_align")) 0x0 0x24 0x24
    generalize hpst : Arm64.PState.mk _ _ _ _ = pst
    step_barrett_sub $subLen $(Lean.mkIdent (cPfx.getId.appendAfter "C1")) $(Lean.mkIdent (cPfx.getId.appendAfter "C1_len")) $(Lean.mkIdent (cPfx.getId.appendAfter "C1_norel")) $(Lean.mkIdent (cPfx.getId.appendAfter "C1_align")) 0x24 0x68 0x8c
    step_barrett_sub $subLen $(Lean.mkIdent (cPfx.getId.appendAfter "C2")) $(Lean.mkIdent (cPfx.getId.appendAfter "C2_len")) $(Lean.mkIdent (cPfx.getId.appendAfter "C2_norel")) $(Lean.mkIdent (cPfx.getId.appendAfter "C2_align")) 0x8c 0x68 0xf4
    step_barrett_sub $subLen $(Lean.mkIdent (cPfx.getId.appendAfter "C3")) $(Lean.mkIdent (cPfx.getId.appendAfter "C3_len")) $(Lean.mkIdent (cPfx.getId.appendAfter "C3_norel")) $(Lean.mkIdent (cPfx.getId.appendAfter "C3_align")) 0xf4 0x68 0x15c
    step_barrett_sub $subLen $(Lean.mkIdent (cPfx.getId.appendAfter "C4")) $(Lean.mkIdent (cPfx.getId.appendAfter "C4_len")) $(Lean.mkIdent (cPfx.getId.appendAfter "C4_norel")) $(Lean.mkIdent (cPfx.getId.appendAfter "C4_align")) 0x15c 0x68 0x1c4
    step_barrett_sub $subLen $(Lean.mkIdent (cPfx.getId.appendAfter "C5")) $(Lean.mkIdent (cPfx.getId.appendAfter "C5_len")) $(Lean.mkIdent (cPfx.getId.appendAfter "C5_norel")) $(Lean.mkIdent (cPfx.getId.appendAfter "C5_align")) 0x1c4 0x6c 0x230
    step_barrett_sub $subLen $(Lean.mkIdent (cPfx.getId.appendAfter "C6")) $(Lean.mkIdent (cPfx.getId.appendAfter "C6_len")) $(Lean.mkIdent (cPfx.getId.appendAfter "C6_norel")) $(Lean.mkIdent (cPfx.getId.appendAfter "C6_align")) 0x230 0x6c 0x29c
    subst hpst
    refine finish_poly32_out_via (vecBarrett $g) (vecBarrett $g) rfl
      (by dsimp only [vecBarrett]
          simp +zetaDelta only [trunc16_bv64_ofNat, Nat.reduceMod, simdBarrett_mla_eq]) ?_
    have hperm_b1 : ∀ (reg : SepProp),
        (CodeAtomLoaded $sub pl' ∗ reg ∗
         ptsTo $outPtr .full (poly32Bytes (vecBarrett $g)) ∗
         (CodeAtomLoaded $parentAtom $pl ∗ $R)) =
        (CodeAtomLoaded $sub pl' ∗ reg ∗
         (CodeAtomLoaded $parentAtom $pl ∗
          ptsTo $outPtr .full (poly32Bytes (vecBarrett $g)) ∗ $R)) := by
      intro reg; sep_perm
    rw [hperm_b1]
    exact reaches_exit_named_subAtom $sub rfl hlink (endOff := $endOff) (by decide)
      ($hcont _ (by unfold $PostTy; dsimp only; mlkem_regs_refl) rfl) rfl))

/-! ## 2. `enc` `len = 4`, `len = 2`, Barrett & `kyber_encaps_fwd_binom_ok` (`+0x4748..+0x5714`) -/

private theorem enc_fwd_binom_layer4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = 0#64) (hx9 : rb.x9 = outPtr + 0x10#64)
    (hx15 : rb.x15 = 0xf301#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv15 : rb.simd.v15 = 0x03020302030203020100010001000100#128)
    (hv19 : rb.simd.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      rb'.simd.v2 = dup8x16 0xf301#16 → rb'.simd.v19 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5414#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x53b4#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer4 kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    encFwdBinomLayer4Atom encFwdBinomLayer4Atom_len encFwdBinomLayer4Atom_norel encFwdBinomLayer4Atom_align
    0x53b4 0x5414 EncFwdBinomPost pl outPtr g rb R hx0 hx9 hx15 hx20 hv15 hv19 hcont

private theorem enc_fwd_binom_layer2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC0 : Dfrac} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = outPtr + 0x10#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hv2 : rb.simd.v2 = dup8x16 0xf301#16) (hv19 : rb.simd.v19 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5478#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5414#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer2 kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    encFwdBinomLayer2Atom encFwdBinomLayer2Atom_len encFwdBinomLayer2Atom_norel encFwdBinomLayer2Atom_align
    0x5414 0x5478 0x6a0#64 EncFwdBinomPost pl outPtr dC0 g rb R hsp hx8 hx20 hv2 hv19 hcont

private theorem enc_fwd_binom_barrett_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64)
    (hx16 : rb.x16 = 0x4ebf#64) (hx17 : rb.x17 = outPtr) (hx18 : rb.x18 = iNext)
    (hcont : ∀ rb' : MachineRegs,
      EncFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5478#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_barrett kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
    encFwdBinomBarrettAtom encFwdBinomBarrettAtom_len encBinBar
    0x5478 0x5714 EncFwdBinomPost pl outPtr g rb R hx1 hx8 hx16 hx17 hx18 hcont

/-- Full NEON `ntt_binomially_sampled_ring_element` body in `neon::kyber_encapsulate`
    (`+0x4748..+0x5714`) connected to `neonPolyNttBinomial16_spec`. -/
theorem kyber_encaps_fwd_binom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {dC0 dC1 dIn : Dfrac}
    {inBs : List (BitVec 8)} {f : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcst : EncBinomConsts rb)
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64) (hx18 : rb.x18 = iNext)
    (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hout : (rb.sp + 0x60c0#64) + (rb.x17 <<< 9) = outPtr)
    (hin_len : inBs.length = 512) (hf_sz : f.size = 256)
    (hin_b : PolyBounded16 3 (bytesToPoly16 inBs))
    (hin_r : PolyRepresents (bytesToPoly16 inBs) f)
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      EncFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 → outBs.length = 512 →
      bytesToPoly16 outBs = neonPolyNttBinomial16 (bytesToPoly16 inBs) →
      (polyNtt f).size = 256 → PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt f) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5714#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (rb'.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x3250#64) dIn inBs ∗ ptsTo outPtr .full outBs ∗
         ptsToUninit (rb'.sp + 0x750#64) 256 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4748#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x6a0#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x6b0#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x3250#64) dIn inBs ∗ ptsToUninit outPtr 512 ∗
       ptsToUninit (rb.sp + 0x750#64) 256 ∗ R) post := by
  let p := bytesToPoly16 inBs
  have hin_eq := (poly32Bytes_polyVec128_bytesToPoly16 hin_len).symm
  rw [hin_eq]
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _) (reaches_with_scratch512 (scratchPtr := outPtr) fun outInit => ?_)
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_layers8_ok hsp hcst hx8 hout fun rb1 h1 hx0_1 hx9_1 hv15_1 hv19_1 => ?_)
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx15_0 : rb.x15 = 0xf301#64 := hcst.2.2.2.2.2.2.2.2.2.2.1
  have hx16_0 : rb.x16 = 0x4ebf#64 := hcst.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp1]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_layer4_ok hx0_1 hx9_1 (h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx15_0)
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20) hv15_1 hv19_1 fun rb2 h2 hv2_2 hv19_2 => ?_)
  have h12 := h1.trans h2
  have hsp2 : rb2.sp = rb1.sp := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp2]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_layer2_ok ((hsp2.trans hsp1) ▸ hsp) (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)
      (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx20) hv2_2 hv19_2 fun rb3 h3 => ?_)
  have h13 := h12.trans h3
  have hsp3 : rb3.sp = rb2.sp := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp3]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (enc_fwd_binom_barrett_ok (h3.1.trans (h2.1.trans (h1.1.trans hx1)))
      (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_0)
      (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18) fun rb4 h4 hpst4 => ?_)
  have h14 := h13.trans h4
  have hsp4 : rb4.sp = rb3.sp := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp4, ← hin_eq]
  let outBs := poly32Bytes (vecPolyNttBinom (PolyVec128 p))
  have hp_sz : p.size = 256 := by simp [p, bytesToPoly16]
  have hout_eq : bytesToPoly16 outBs = neonPolyNttBinomial16 p := by
    dsimp [outBs]; rw [bytesToPoly16_poly32Bytes, vecPolyNttBinom_eq hp_sz]
  rcases neonPolyNttBinomial16_spec hin_b hin_r hf_sz with ⟨hntt_sz, hbnd, hrep⟩
  exact Reaches.mono_pre (by dsimp only [outBs, vecPolyNttBinom]; sep_cancel)
    (hpost rb4 outBs h14 hpst4 (poly32Bytes_length _) hout_eq hntt_sz (hout_eq.symm ▸ hbnd) (hout_eq.symm ▸ hrep))

/-! ## 3. `dec` `len = 4`, `len = 2`, Barrett & `kyber_decaps_fwd_binom_ok` (`+0x8088..+0x9070`) -/

private theorem dec_fwd_binom_layer4_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = 0#64) (hx9 : rb.x9 = outPtr + 0x10#64)
    (hx15 : rb.x15 = 0xf301#64) (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128)
    (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      rb'.simd.v0 = dup8x16 0xf301#16 → rb'.simd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d70#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecStage4 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d10#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer4 kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    decFwdBinomLayer4Atom decFwdBinomLayer4Atom_len decFwdBinomLayer4Atom_norel decFwdBinomLayer4Atom_align
    0x8d10 0x8d70 DecFwdBinomPost pl outPtr g rb R hx0 hx9 hx15 hx23 hv6 hv17 hcont

private theorem dec_fwd_binom_layer2_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {outPtr : BitVec 64} {dC0 : Dfrac} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0)
    (hx8 : rb.x8 = outPtr + 0x10#64) (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hv0 : rb.simd.v0 = dup8x16 0xf301#16) (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb rb.x1 rb.x8 rb.x17 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8dd4#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo outPtr .full (poly32Bytes (vecStage2 g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8d70#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_layer2 kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    decFwdBinomLayer2Atom decFwdBinomLayer2Atom_len decFwdBinomLayer2Atom_norel decFwdBinomLayer2Atom_align
    0x8d70 0x8dd4 0x180#64 DecFwdBinomPost pl outPtr dC0 g rb R hsp hx8 hx23 hv0 hv17 hcont

private theorem dec_fwd_binom_barrett_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {g : Fin 32 → BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64)
    (hx16 : rb.x16 = 0x4ebf#64) (hx17 : rb.x17 = outPtr) (hx18 : rb.x18 = iNext)
    (hcont : ∀ rb' : MachineRegs,
      DecFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb' ∗
         ptsTo outPtr .full (poly32Bytes (vecBarrett g)) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8dd4#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ regsOwn rb ∗
       ptsTo outPtr .full (poly32Bytes g) ∗ R) post := by
  prove_binom_barrett kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
    decFwdBinomBarrettAtom decFwdBinomBarrettAtom_len decBinBar
    0x8dd4 0x9070 DecFwdBinomPost pl outPtr g rb R hx1 hx8 hx16 hx17 hx18 hcont

/-- Full NEON `ntt_binomially_sampled_ring_element` body in `neon::kyber_decapsulate`
    (`+0x8088..+0x9070`) connected to `neonPolyNttBinomial16_spec`. -/
theorem kyber_decaps_fwd_binom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {x1Init outPtr iNext : BitVec 64} {dC0 dC1 dIn : Dfrac}
    {inBs : List (BitVec 8)} {f : Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp.toNat % 16 = 0) (hcst : DecBinomConsts rb)
    (hx1 : rb.x1 = x1Init) (hx8 : rb.x8 = outPtr + 0x10#64) (hx18 : rb.x18 = iNext)
    (hx23 : rb.x23 = pl.atomAddr zetaAtom.id)
    (hout : (rb.sp + 0x6750#64) + (rb.x17 <<< 9) = outPtr)
    (hin_len : inBs.length = 512) (hf_sz : f.size = 256)
    (hin_b : PolyBounded16 3 (bytesToPoly16 inBs))
    (hin_r : PolyRepresents (bytesToPoly16 inBs) f)
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DecFwdBinomPost rb (x1Init + 0x80#64) (outPtr + 0x210#64) iNext rb' →
      rb'.pstate = subPState iNext 4#64 → outBs.length = 512 →
      bytesToPoly16 outBs = neonPolyNttBinomial16 (bytesToPoly16 inBs) →
      (polyNtt f).size = 256 → PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt f) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo (rb'.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
         ptsTo (rb'.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
         ptsTo (rb'.sp + 0x38e0#64) dIn inBs ∗ ptsTo outPtr .full outBs ∗
         ptsToUninit (rb'.sp + 0x780#64) 288 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8088#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo (rb.sp + 0x180#64) dC0 (leBytes128 0x07060706030203020504050401000100#128) ∗
       ptsTo (rb.sp + 0x190#64) dC1 (leBytes128 0x03020302030203020100010001000100#128) ∗
       ptsTo (rb.sp + 0x38e0#64) dIn inBs ∗ ptsToUninit outPtr 512 ∗
       ptsToUninit (rb.sp + 0x780#64) 288 ∗ R) post := by
  let p := bytesToPoly16 inBs
  have hin_eq := (poly32Bytes_polyVec128_bytesToPoly16 hin_len).symm
  rw [hin_eq]
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.refl _) (reaches_with_scratch512 (scratchPtr := outPtr) fun outInit => ?_)
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_layers8_ok hsp hcst hx8 hout fun rb1 h1 hx0_1 hx9_1 hv6_1 hv17_1 => ?_)
  have hsp1 : rb1.sp = rb.sp := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hx15_0 : rb.x15 = 0xf301#64 := hcst.2.2.2.2.2.2.2.2.2.2.1
  have hx16_0 : rb.x16 = 0x4ebf#64 := hcst.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hsp1]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_layer4_ok hx0_1 hx9_1 (h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx15_0)
      (h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23) hv6_1 hv17_1 fun rb2 h2 hv0_2 hv17_2 => ?_)
  have h12 := h1.trans h2
  have hsp2 : rb2.sp = rb1.sp := h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp2]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_layer2_ok ((hsp2.trans hsp1) ▸ hsp) (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1)
      (h12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23) hv0_2 hv17_2 fun rb3 h3 => ?_)
  have h13 := h12.trans h3
  have hsp3 : rb3.sp = rb2.sp := h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp3]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (dec_fwd_binom_barrett_ok (h3.1.trans (h2.1.trans (h1.1.trans hx1)))
      (h3.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx16_0)
      (h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
      (h13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx18) fun rb4 h4 hpst4 => ?_)
  have h14 := h13.trans h4
  have hsp4 : rb4.sp = rb3.sp := h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← hsp4, ← hin_eq]
  let outBs := poly32Bytes (vecPolyNttBinom (PolyVec128 p))
  have hp_sz : p.size = 256 := by simp [p, bytesToPoly16]
  have hout_eq : bytesToPoly16 outBs = neonPolyNttBinomial16 p := by
    dsimp [outBs]; rw [bytesToPoly16_poly32Bytes, vecPolyNttBinom_eq hp_sz]
  rcases neonPolyNttBinomial16_spec hin_b hin_r hf_sz with ⟨hntt_sz, hbnd, hrep⟩
  exact Reaches.mono_pre (by dsimp only [outBs, vecPolyNttBinom]; sep_cancel)
    (hpost rb4 outBs h14 hpst4 (poly32Bytes_length _) hout_eq hntt_sz (hout_eq.symm ▸ hbnd) (hout_eq.symm ▸ hrep))

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom
