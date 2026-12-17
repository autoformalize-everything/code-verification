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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

/-!
# Verification of `mul_base_clamped` & `Scalar * BasepointTable` (`EdwardsMulBaseWrappers`)

Proves `0-sorry` `AbiCallOk` contracts (`LibsignalBinary`) for:
1. `EdwardsPoint::mul_base_clamped` (`edwards_mul_base_clamped_atom_ok`)
2. `<&Scalar as Mul<&EdwardsBasepointTable>>::mul` (`edwards_scalar_mul_basepoint_table_atom_ok`)
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseWrappers

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiCallOk Reaches ptsTo)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint clampScalarBytes)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Proj51Point AffineNiels51 edwardsMulBaseClampedSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edAddAffineNielsSpec affineLookupSelectSpec
  edwardsBasepointTableMulBaseSpec edwardsScalarMulBasepointTableSpec
  basepointRadix16TableBytes BasepointRadix16Table32
  projDoubleSym edAddAffineNielsSym edwardsMulByPow2Sym
  edwardsBasepointTableMulBaseSym ed25519BasepointTableInnerSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  bv8_forall_256 clampScalarBytes_props reaches_bind_regs
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2 (mulByPow2CallOffsets)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBase (
  mulBaseCallOffsets edwards_basepoint_table_mul_base_atom_ok
)
open LibsignalBinary.Generated.Crypto (
  rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom
  rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
  rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom
  rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom
  rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
)

private theorem ptsTo_32_ends (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq [bs.getD 0 0#8] ∗
       ptsTo (ptr + 1#64) dq ((bs.drop 1).take 30) ∗
       ptsTo (ptr + 31#64) dq [bs.getD 31 0#8]) := by
  have hdecomp : bs = [bs.getD 0 0#8] ++ (((bs.drop 1).take 30) ++ [bs.getD 31 0#8]) := by
    rcases EdwardsMulMath.list_len32_expand hlen with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
       b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, rfl⟩
    rfl
  have hm_len : ((bs.drop 1).take 30).length = 30 := by simp [hlen]
  conv => lhs; rw [hdecomp]
  rw [AtomSep.ptsTo_append (by simp [hlen]), AtomSep.ptsTo_append (by simp [hlen]), hm_len]
  simp only [List.length_singleton, BitVec.add_assoc]; rfl

private theorem ptsTo_clampScalarBytes_ends (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen : bs.length = 32) :
    ptsTo ptr dq (clampScalarBytes bs) =
      (ptsTo ptr dq [bs.getD 0 0#8 &&& 0xf8#8] ∗
       ptsTo (ptr + 1#64) dq ((bs.drop 1).take 30) ∗
       ptsTo (ptr + 31#64) dq [((bs.getD 31 0#8) &&& 0x7f#8) ||| 0x40#8]) := by
  unfold clampScalarBytes
  have hm_len : ((bs.drop 1).take 30).length = 30 := by simp [hlen]
  rw [List.append_assoc, AtomSep.ptsTo_append (by simp [hlen]),
      AtomSep.ptsTo_append (by simp [hlen]), hm_len]
  simp only [List.length_singleton, BitVec.add_assoc]; rfl

private theorem clamp_b0_eq : ∀ (x : BitVec 8),
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 x &&& 1065151889656#64))) = x &&& 0xf8#8 :=
  bv8_forall_256 _ (by decide)

private theorem clamp_b31_eq : ∀ (x : BitVec 8),
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) |||
       BitVec.zeroExtend 64 x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1)))) =
      ((x &&& 0x7f#8) ||| 0x40#8) :=
  bv8_forall_256 _ (by decide)

/-- `AbiCallOk` contract for `EdwardsPoint::mul_base_clamped`. -/
theorem edwards_mul_base_clamped_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom pl)
    (hcode_mul_base : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven_clamped :
      pl.veneerAt rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id 0x28 = none := by
      decide)
    (hven_mul_base : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_bp :
      pl.symAddr ed25519BasepointTableInnerSym =
        pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id := by
      decide)
    (hsym_mul_base :
      pl.symAddr edwardsBasepointTableMulBaseSym =
        pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
      ctx (edwardsMulBaseClampedSpec outPtr scalarPtr bs) := by
  have hmul_base_site : ∀ sBytes,
      AbiCallOk onExit
        (pl.callTarget rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id
          0x28 (.sym "_RNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_base" false))
        ctx
        (edwardsBasepointTableMulBaseSpec
          (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
          outPtr scalarPtr .full sBytes) := fun sBytes => by
    simpa [LinkPlacement.callTarget, hven_clamped, LinkPlacement.targetBase,
           show pl.symAddr "_RNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_base" =
             pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
             by simpa [edwardsBasepointTableMulBaseSym] using hsym_mul_base] using
      edwards_basepoint_table_mul_base_atom_ok outPtr scalarPtr .full sBytes
        hcode_mul_base hcode_radix16 hcode_pow2 hro_bp hro_one hBpTab
        hven_mul_base hven_pow2 hsym_pow2 haff_sel hadd_aff hdouble hmul
  have hs_bp :
      pl.symAddr "_RNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDEN" =
        pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id := by
    simpa [ed25519BasepointTableInnerSym] using hsym_bp
  apply AbiCallOk.of_exact_stack; intro rb _hsp_al
  dsimp only [edwardsMulBaseClampedSpec]
  sym_open_inv as ⟨hx8, hx0, hlen, hout_bnd, hscalar_bnd⟩
  obtain ⟨hcl_len, hcl_eq, hcl_lt⟩ := clampScalarBytes_props hlen
  have hrb : rb = { rb with x8 := outPtr, x0 := scalarPtr } := by
    cases rb; dsimp only at hx8 hx0; subst hx8 hx0; rfl
  rw [hrb]; clear hrb
  conv => arg 3; rw [ptsTo_32_ends scalarPtr .full bs hlen]
  sym_block to 0x28
  rw [hs_bp, hcl_eq]
  apply reaches_bind_regs; intro rbMid hmid
  refine Reaches.conseq
    (P' := ctx ∗ AtomSep.regsOwn rbMid ∗ AtomSep.StackBelow rb.sp 1696 ∗
           AtomSep.ptsToUninit outPtr 160 ∗ ptsTo scalarPtr .full (clampScalarBytes bs))
    ?_ (fun _ => AtomSep.Entails.rfl) ?_
  · rw [ptsTo_clampScalarBytes_ends scalarPtr .full bs hlen,
        congrArg (fun y => ptsTo scalarPtr .full [y]) (clamp_b0_eq (bs.getD 0 0#8)),
        congrArg (fun y => ptsTo (scalarPtr + 31#64) .full [y]) (clamp_b31_eq (bs.getD 31 0#8))]
    sep_perm
  · rw [hmid]; clear hmid
    sym_call (hmul_base_site (clampScalarBytes bs))

/-- `AbiCallOk` contract for `<&Scalar as Mul<&EdwardsBasepointTable>>::mul`. -/
theorem edwards_scalar_mul_basepoint_table_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr scalarPtr : BitVec 64) (dqScalar : Dfrac) (sBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom pl)
    (hcode_mul_base : ctx ⊢ CodeAtomLoaded rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom pl)
    (hcode_radix16 : ctx ⊢ CodeAtomLoaded rNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB5_6Scalar11as_radix_16Atom pl)
    (hcode_pow2 : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hro_bp : ctx ⊢ RODataAtomLoaded rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hBpTab : ∃ tabs,
      basepointRadix16TableBytes tabs =
        rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.bytes ∧
      BasepointRadix16Table32 tabs)
    (hven_shim :
      pl.veneerAt rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id 0x0c = none := by
      decide)
    (hven_mul_base : ∀ off ∈ mulBaseCallOffsets,
      pl.veneerAt rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id off = none := by
      decide)
    (hven_pow2 : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hsym_mul_base :
      pl.symAddr edwardsBasepointTableMulBaseSym =
        pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id := by
      decide)
    (hsym_pow2 :
      pl.symAddr edwardsMulByPow2Sym =
        pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id := by
      decide)
    (haff_sel : ∀ dst tPtr dTab ns P d,
      AbiCallOk onExit
        (pl.atomAddr rNvMs6_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models16AffineNielsPointE6selectB7Atom.id)
        ctx (affineLookupSelectSpec dst tPtr dTab ns P d))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n P Q,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n P Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id)
      ctx
      (edwardsScalarMulBasepointTableSpec
        (pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id)
        outPtr scalarPtr dqScalar sBytes) := by
  let tableAddr := pl.atomAddr rNvNtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u649constants40ED25519_BASEPOINT_TABLE_INNER_DOC_HIDDENAtom.id
  have hmul_base_site :
      AbiCallOk onExit
        (pl.callTarget rNvXsX_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsRNtNtB7_6scalar6ScalarINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtB5_21EdwardsBasepointTableE3mulAtom.id
          0x0c (.sym "_RNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_base" false))
        ctx (edwardsBasepointTableMulBaseSpec tableAddr outPtr scalarPtr dqScalar sBytes) := by
    simpa [LinkPlacement.callTarget, hven_shim, LinkPlacement.targetBase,
           show pl.symAddr "_RNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_base" =
             pl.atomAddr rNvXsV_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_21EdwardsBasepointTableNtNtB7_6traits14BasepointTable8mul_baseAtom.id
             by simpa [edwardsBasepointTableMulBaseSym] using hsym_mul_base] using
      edwards_basepoint_table_mul_base_atom_ok outPtr scalarPtr dqScalar sBytes
        hcode_mul_base hcode_radix16 hcode_pow2 hro_bp hro_one hBpTab
        hven_mul_base hven_pow2 hsym_pow2 haff_sel hadd_aff hdouble hmul
  apply AbiCallOk.of_exact_stack; intro rb _hsp_al
  dsimp only [edwardsScalarMulBasepointTableSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hs_len, hs_lt, hout_bnd, hscalar_bnd⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := scalarPtr, x1 := tableAddr } := by
    cases rb; dsimp only at hx8 hx0 hx1; subst hx8 hx0 hx1; rfl
  rw [hrb]; clear hrb
  sym_block to 0x0c
  sym_call hmul_base_site

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulBaseWrappers
