/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder
import LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards

/-!
# Verification of `x25519-dalek` Entrypoints, Zeroization, & `MontgomeryContracts` (`MontgomeryX25519`)

Proves `0-sorry` `AbiCallOk` contracts for:
- `<MontgomeryPoint as Zeroize>::zeroize` (`montgomery_zeroize_atom_ok`)
- `<EphemeralSecret as Drop>::drop` / `<StaticSecret as Drop>::drop`
  (`x25519_ephemeral_secret_drop_atom_ok`)
- `<PublicKey as Zeroize>::zeroize` / `<SharedSecret as Drop>::drop`
  (`x25519_public_key_zeroize_atom_ok`)
- `StaticSecret::diffie_hellman` (`x25519_diffie_hellman_atom_ok`)
- `<PublicKey as From<&EphemeralSecret>>::from` / `<PublicKey as From<&StaticSecret>>::from`
  (`x25519_public_key_from_secret_atom_ok`)

and bundles all 10 `curve25519_dalek::montgomery` + `x25519_dalek` `AbiCallOk` contracts into
`MontgomeryContracts` (`montgomery_contracts_holds`) for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Reaches Entails
  ptsTo ptsToUninit ptsToU128
  sepConj_mono_right sepExists_mono bupd_frame_l bupd_sepExists ptsTo_uninit_of_full
  step_atom_tail_jump26
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded RelocSite relocSiteAt)
open VerifiedLibraries.Common (EdPoint edBasepoint edSmul clampScalarBytes clampScalar)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 fe51MulSym fe51Pow2kSym fe51ToBytesSym Field51Placement Field51LoadedCtx
  subtleCtEq32Spec fe51ToBytesSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.SubtleCtEq (
  ptsToBytes32 ptsTo_bytes32_eq list_len32_expand fe51_to_bytes_atom_ok subtle_ct_eq_32_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes length_ed51Bytes decompressSpec
  edwardsToMontgomerySpec edwardsToMontgomerySpec_frameX16 edwardsToMontgomerySpec_frameX30
  edwardsMulBaseClampedSpec edwardsMulBaseClampedSpec_frameX16 edwardsMulBaseClampedSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  MontProj51 fe51MulSpec fe51Pow2kSpec fe51Pow22501Spec
  montgomeryZeroizeSym montProjectiveAsAffineSym montDiffAddAndDoubleSym
  montgomeryMulSym montgomeryMulClampedSym montgomeryToEdwardsSym
  x25519DiffieHellmanSym x25519SharedSecretDropSym x25519StaticSecretDropSym
  x25519PublicKeyFromStaticSym edwardsDecompressSym edwardsMulBaseClampedSym edwardsToMontgomerySym
  publicKeyFromSecretCallOffsets MontgomeryPlacement MontgomeryLoadedCtx
  instSepPersistentMontgomeryLoadedCtx zeroize32Spec x25519Drop32CallSpec
  montProjectiveAsAffineSpec montDiffAddAndDoubleSpec montgomeryMulSpec
  montgomeryMulClampedSpec montgomeryMulClampedSpec_frameX16 montgomeryMulClampedSpec_frameX30
  montgomeryToEdwardsSpec x25519DhCallSpec x25519PublicKeyFromSecretSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryStep (
  mont_projective_as_affine_atom_ok mont_diff_add_and_double_atom_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryLadder (
  montgomery_mul_atom_ok montgomery_mul_clamped_atom_ok
  ptsTo_32_split_u128 leBytes128_pair_of_len32 clampScalarBytes_len32
)
open LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryToEdwards (montgomery_to_edwards_atom_ok)
open LibsignalBinary.Generated.Crypto (
  rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
  rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom
  rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom
  rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom
  rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom
  rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom
  cst16_off880Atom
)

export LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs (
  MontgomeryPlacement MontgomeryLoadedCtx instSepPersistentMontgomeryLoadedCtx
)

attribute [local simp]
  montgomeryMulClampedSpec_frameX16 montgomeryMulClampedSpec_frameX30
  edwardsMulBaseClampedSpec_frameX16 edwardsMulBaseClampedSpec_frameX30
  edwardsToMontgomerySpec_frameX16 edwardsToMontgomerySpec_frameX30

/-! ## 1. Internal Atom Aliases, Stack Bound, & `Drop` Weakening Helpers -/

private abbrev mzAtom :=
  rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
private abbrev affAtom :=
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
private abbrev dadAtom :=
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
private abbrev mulAtom :=
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
private abbrev mcAtom :=
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
private abbrev teAtom :=
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
private abbrev dhAtom :=
  rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom
private abbrev pkzAtom :=
  rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
private abbrev pkfAtom :=
  rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom
private abbrev epdAtom :=
  rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom
private abbrev bbAtom := rINvCs7kxhSvIOAtE_6subtle9black_boxhECsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev ctAtom :=
  rNvXs8_Cs7kxhSvIOAtE_6subtleShNtB5_14ConstantTimeEq5ct_eqCsk1SDsd9Puwl_16curve25519_dalekAtom
private abbrev tbAtom :=
  rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement518to_bytesAtom

private theorem sp_sub_slot_bnd {sp : BitVec 64} {frame off sz : Nat}
    (hsp : frame ≤ sp.toNat) (hle : off + sz ≤ frame := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
  rw [BitVec.toNat_add, hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

/-- Weaken an exact 32-byte zeroization contract (`zeroize32Spec`) to `x25519Drop32CallSpec`. -/
theorem drop32_of_zeroize32 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hok : AbiCallOk onExit entry ctx (zeroize32Spec ptr bs)) :
    AbiCallOk onExit entry ctx (x25519Drop32CallSpec stackNeed ptr bs) := by
  intro rb cap hsp _hle
  apply Reaches.bupd_post
  refine Reaches.mono_post ?_ (hok rb cap hsp (Nat.zero_le cap))
  intro pc'
  dsimp only [zeroize32Spec, x25519Drop32CallSpec]
  have h1 : ptsTo ptr .full (List.replicate 32 0#8) ⊢ |==> ptsToUninit ptr 32 := by
    simpa using ptsTo_uninit_of_full ptr (List.replicate 32 0#8)
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_sepExists _))
  refine sepExists_mono fun rb' => ?_
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  refine sepConj_mono_right _ (Entails.trans ?_ (bupd_frame_l _ _))
  exact sepConj_mono_right _ h1

/-! ## 2. 32-Byte Volatile Zeroization & `Drop::drop` Contracts -/

local macro "prove_zeroize32" ptrId:ident : tactic =>
  `(tactic| (
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [zeroize32Spec]
    sym_open_inv as ⟨hx0, hlen, hbnd⟩
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
      b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, hbs⟩ :=
      list_len32_expand hlen
    subst hbs
    rw [ptsTo_bytes32_eq]; dsimp only [ptsToBytes32]
    have hrb : rb = { rb with x0 := $ptrId } := by cases rb; dsimp only at hx0; subst hx0; rfl
    rw [hrb]; sym_block
    have hzero : List.replicate 32 0#8 =
        [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
         0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := rfl
    rw [hzero, ptsTo_bytes32_eq]; dsimp only [ptsToBytes32]; sym_ret))

/-- `<MontgomeryPoint as Zeroize>::zeroize` writes 32 zero bytes to `[ptr, ptr + 32)`. -/
theorem montgomery_zeroize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      (CodeAtomLoaded
        rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl)
      (zeroize32Spec ptr bs) := by
  prove_zeroize32 ptr

/-- `<EphemeralSecret as Drop>::drop` / `<StaticSecret as Drop>::drop` writes 32 zero bytes
    to `[ptr, ptr + 32)`. -/
theorem x25519_ephemeral_secret_drop_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom.id)
      (CodeAtomLoaded
        rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom pl)
      (zeroize32Spec ptr bs) := by
  prove_zeroize32 ptr

/-- `<PublicKey as Zeroize>::zeroize` / `<SharedSecret as Drop>::drop` tail-jumps (`b`) to
    `<MontgomeryPoint as Zeroize>::zeroize`. -/
theorem x25519_public_key_zeroize_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode_pk :
      ctx ⊢ CodeAtomLoaded
        rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl)
    (hcode_mont :
      ctx ⊢ CodeAtomLoaded
        rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl)
    (hven :
      pl.veneerAt
        rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id
        0x0 = none)
    (hsym :
      pl.symAddr montgomeryZeroizeSym =
        pl.atomAddr
          rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
    (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      ctx (zeroize32Spec ptr bs) := by
  let r : RelocSite := { offset := 0, kind := .jump26, target := .sym montgomeryZeroizeSym false, addend := 0 }
  have hcall : AbiCallOk onExit (pl.callTarget pkzAtom.id 0 r.target) ctx (zeroize32Spec ptr bs) := by
    unfold LinkPlacement.callTarget LinkPlacement.targetBase; rw [hven]; dsimp only [r]; rw [hsym]
    exact AbiCallOk.mono_ctx hcode_mont (montgomery_zeroize_atom_ok onExit pl ptr bs)
  intro rb cap hsp hcap
  have hstep := step_atom_tail_jump26 (off := 0) (r := r)
    hcode_pk (rfl : relocSiteAt pkzAtom.relocs 0 = some r) (hkind := rfl) (hadd := rfl) (hndef := rfl)
    (hw0 := by decide) (halign_atom := by decide) hsp hcap hcall
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hstep

/-! ## 3. `StaticSecret::diffie_hellman` & `PublicKey::from` -/

/-- `StaticSecret::diffie_hellman(sret_x8, sk_x0, pk_x1)` copies `pk` and `sk` onto its 80-byte
    stack frame and calls `MontgomeryPoint::mul_clamped`, leaving `[skPtr]` and `[pkPtr]` intact. -/
theorem x25519_diffie_hellman_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom pl)
    (hven :
      pl.veneerAt
        rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id
        0x24 = none)
    (hsym_mul_clamped :
      pl.symAddr montgomeryMulClampedSym =
        pl.atomAddr
          rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
    (hmul_clamped : ∀ outPtr uPtr scPtr dqU uBytes scBytes,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
        ctx (montgomeryMulClampedSpec outPtr uPtr scPtr dqU uBytes scBytes))
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id)
      ctx (x25519DhCallSpec 1808 skPtr pkPtr sretPtr dqSk dqPk sk pk) := by
  have hcall_mc (outPtr uPtr scPtr : BitVec 64) (dqU : Dfrac) (uBytes scBytes : List (BitVec 8)) :
      AbiCallOk onExit (pl.symAddr montgomeryMulClampedSym) ctx
        (montgomeryMulClampedSpec outPtr uPtr scPtr dqU uBytes scBytes) :=
    hsym_mul_clamped.symm ▸ hmul_clamped outPtr uPtr scPtr dqU uBytes scBytes
  dsimp only [montgomeryMulClampedSym] at hcall_mc
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [x25519DhCallSpec]
  sym_open_inv as ⟨hx0, hx1, hx8, hsk_len, hpk_len, hsk_bnd, hpk_bnd, hsret_bnd⟩
  have hrb : rb = { rb with x0 := skPtr, x1 := pkPtr, x8 := sretPtr } := by
    cases rb; dsimp only at hx0 hx1 hx8; subst hx0 hx1 hx8; rfl
  rw [hrb]
  sym_stack_alloc 80; dsimp only at hsp_bound
  stack_frame split (rb.sp - 80#64) [32, 32, 16]
  rw [ptsTo_32_split_u128 skPtr dqSk hsk_len, ptsTo_32_split_u128 pkPtr dqPk hpk_len]
  sym_block
  rw [leBytes128_pair_of_len32 hpk_len, leBytes128_pair_of_len32 hsk_len]
  have hbnd0 : (rb.sp - 80#64).toNat + 32 ≤ 2 ^ 64 := by
    simpa using sp_sub_slot_bnd (frame := 80) (off := 0) (sz := 32) hsp_bound
  have hbnd32 : (rb.sp - 80#64 + 32#64).toNat + 32 ≤ 2 ^ 64 :=
    sp_sub_slot_bnd (frame := 80) (off := 32) (sz := 32) hsp_bound
  sym_call (hcall_mc sretPtr (rb.sp - 80#64) (rb.sp - 80#64 + 32#64) .full pk sk)
  sym_open_inv
  sep_rw [ptsTo_uninit_of_full (rb.sp - 80#64) pk,
          ptsTo_uninit_of_full (rb.sp - 80#64 + 32#64) (clampScalarBytes sk)]
  rw [hpk_len, clampScalarBytes_len32 hsk_len]
  sym_block; stack_frame join (rb.sp - 80#64); sym_stack_free; sym_ret

/-- `<PublicKey as From<&EphemeralSecret>>::from` / `<PublicKey as From<&StaticSecret>>::from`
    copies `sk` onto its 224-byte stack frame, calls `EdwardsPoint::mul_base_clamped`, and
    converts the resulting `EdwardsPoint` to Montgomery $u$-bytes via `EdwardsPoint::to_montgomery`. -/
theorem x25519_public_key_from_secret_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom pl)
    (hven : ∀ off ∈ publicKeyFromSecretCallOffsets,
      pl.veneerAt
        rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id
        off = none)
    (hsym_mul_base :
      pl.symAddr edwardsMulBaseClampedSym =
        pl.atomAddr
          rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
    (hsym_to_mont :
      pl.symAddr edwardsToMontgomerySym =
        pl.atomAddr
          rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
    (hmul_base : ∀ outPtr scPtr bs,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
        ctx (edwardsMulBaseClampedSpec outPtr scPtr bs))
    (hto_mont : ∀ outPtr selfPtr dqSelf pt P,
      AbiCallOk onExit
        (pl.atomAddr
          rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
        ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P))
    (sretPtr skPtr : BitVec 64) (dqSk : Dfrac) (sk : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id)
      ctx (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk) := by
  have hven24 : pl.veneerAt pkfAtom.id 0x24 = none := hven 0x24 (by decide)
  have hven30 : pl.veneerAt pkfAtom.id 0x30 = none := hven 0x30 (by decide)
  have hcall_mb (outPtr scPtr : BitVec 64) (bs : List (BitVec 8)) :
      AbiCallOk onExit (pl.symAddr edwardsMulBaseClampedSym) ctx
        (edwardsMulBaseClampedSpec outPtr scPtr bs) :=
    hsym_mul_base.symm ▸ hmul_base outPtr scPtr bs
  have hcall_tm (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) :
      AbiCallOk onExit (pl.symAddr edwardsToMontgomerySym) ctx
        (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P) :=
    hsym_to_mont.symm ▸ hto_mont outPtr selfPtr dqSelf pt P
  dsimp only [edwardsMulBaseClampedSym] at hcall_mb
  dsimp only [edwardsToMontgomerySym] at hcall_tm
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [x25519PublicKeyFromSecretSpec]
  sym_open_inv as ⟨hx8, hx0, hsk_len, hsret_bnd, hsk_bnd⟩
  have hrb : rb = { rb with x0 := skPtr, x8 := sretPtr } := by
    cases rb; dsimp only at hx8 hx0; subst hx8 hx0; rfl
  rw [hrb]
  sym_stack_alloc 224; dsimp only at hsp_bound
  stack_frame split (rb.sp - 224#64) [160, 32, 16, 8, 8]
  rw [ptsTo_32_split_u128 skPtr dqSk hsk_len]
  sym_block
  rw [leBytes128_pair_of_len32 hsk_len]
  have hsp160 : rb.sp - 224#64 + 192#64 - 32#64 = rb.sp - 224#64 + 160#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp160]
  have hbnd0 : (rb.sp - 224#64).toNat + 160 ≤ 2 ^ 64 := by
    simpa using sp_sub_slot_bnd (frame := 224) (off := 0) (sz := 160) hsp_bound
  have hbnd160 : (rb.sp - 224#64 + 160#64).toNat + 32 ≤ 2 ^ 64 :=
    sp_sub_slot_bnd (frame := 224) (off := 160) (sz := 32) hsp_bound
  sym_call (hcall_mb (rb.sp - 224#64) (rb.sp - 224#64 + 160#64) sk)
  sym_open_inv as ⟨pt, hpt_valid⟩
  sym_block
  sym_call (hcall_tm sretPtr (rb.sp - 224#64) .full pt (edSmul (clampScalar sk) edBasepoint))
  sym_open_inv
  sep_rw [ptsTo_uninit_of_full (rb.sp - 224#64) (ed51Bytes pt),
          ptsTo_uninit_of_full (rb.sp - 224#64 + 160#64) (clampScalarBytes sk)]
  rw [length_ed51Bytes pt, clampScalarBytes_len32 hsk_len]
  sym_block; stack_frame join (rb.sp - 224#64); sym_stack_free; sym_ret

/-! ## 4. Assembled `MontgomeryContracts` Bundle (`montgomery_contracts_holds`) -/

/-- Complete `AbiCallOk` contract bundle covering all 10 `curve25519_dalek::montgomery` and
    `x25519_dalek` `CodeAtom`s in `GeneratedLean.CryptoAtoms`, plus exported-symbol entrypoints
    (`pl.symAddr`) for `Curve25519/Top.lean` and `ProtocolExtCrypto`. -/
structure MontgomeryContracts (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) : Prop where
  montgomery_zeroize_ok : ∀ ptr bs,
    AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      ctx (zeroize32Spec ptr bs)
  x25519_public_key_zeroize_ok : ∀ ptr bs,
    AbiCallOk onExit
      (pl.atomAddr rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id)
      ctx (zeroize32Spec ptr bs)
  x25519_ephemeral_secret_drop_ok : ∀ ptr bs,
    AbiCallOk onExit
      (pl.atomAddr rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom.id)
      ctx (zeroize32Spec ptr bs)
  mont_projective_as_affine_ok : ∀ outPtr selfPtr dqSelf pt,
    AbiCallOk onExit
      (pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id)
      ctx (montProjectiveAsAffineSpec outPtr selfPtr dqSelf pt)
  mont_diff_add_and_double_ok : ∀ pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1,
    AbiCallOk onExit
      (pl.atomAddr rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id)
      ctx (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1)
  montgomery_mul_ok : ∀ outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes,
    AbiCallOk onExit
      (pl.atomAddr rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id)
      ctx (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes)
  montgomery_mul_clamped_ok : ∀ outPtr uPtr scalarPtr dqU uBytes scalarBytes,
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id)
      ctx (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes)
  montgomery_to_edwards_ok : ∀ outPtr uPtr dqU uBytes sign,
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id)
      ctx (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign)
  x25519_diffie_hellman_ok : ∀ skPtr pkPtr sretPtr dqSk dqPk sk pk,
    AbiCallOk onExit
      (pl.atomAddr rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id)
      ctx (x25519DhCallSpec 1808 skPtr pkPtr sretPtr dqSk dqPk sk pk)
  x25519_public_key_from_secret_ok : ∀ sretPtr skPtr dqSk sk,
    AbiCallOk onExit
      (pl.atomAddr rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id)
      ctx (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk)
  sym_montgomery_mul_ok : ∀ outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes,
    AbiCallOk onExit (pl.symAddr montgomeryMulSym) ctx
      (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes)
  sym_montgomery_mul_clamped_ok : ∀ outPtr uPtr scalarPtr dqU uBytes scalarBytes,
    AbiCallOk onExit (pl.symAddr montgomeryMulClampedSym) ctx
      (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes)
  sym_montgomery_to_edwards_ok : ∀ outPtr uPtr dqU uBytes sign,
    AbiCallOk onExit (pl.symAddr montgomeryToEdwardsSym) ctx
      (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign)
  sym_x25519_dh_ok : ∀ skPtr pkPtr sretPtr dqSk dqPk sk pk,
    AbiCallOk onExit (pl.symAddr x25519DiffieHellmanSym) ctx
      (x25519DhCallSpec 4096 skPtr pkPtr sretPtr dqSk dqPk sk pk)
  sym_x25519_shared_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519SharedSecretDropSym) ctx
      (x25519Drop32CallSpec 512 ptr bs)
  sym_x25519_static_drop_ok : ∀ ptr bs,
    AbiCallOk onExit (pl.symAddr x25519StaticSecretDropSym) ctx
      (x25519Drop32CallSpec 512 ptr bs)
  sym_x25519_pk_from_static_ok : ∀ sretPtr skPtr dqSk sk,
    AbiCallOk onExit (pl.symAddr x25519PublicKeyFromStaticSym) ctx
      (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk)

/-- Discharges `MontgomeryContracts onExit pl ctx` (`0-sorry`) from `MontgomeryPlacement`,
    `Field51Placement`, loaded persistent contexts, and upstream `FieldElement51` / `EdwardsPoint`
    `AbiCallOk` contracts ([LibsignalBinary](../../../../README.md)). -/
theorem montgomery_contracts_holds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : MontgomeryPlacement pl)
    (hpl_f51 : Field51Placement pl)
    (hctx_mont : ctx ⊢ MontgomeryLoadedCtx pl)
    (hctx_f51 : ctx ⊢ Field51LoadedCtx pl)
    (hctx_nth :
      ctx ⊢ CodeAtomLoaded
        rNvXs_NtNtNtCs2kXltWtc1W_4core4iter8adapters3revINtB4_3RevINtNtB6_3map3MapINtNtNtBa_3ops5range5RangejENCNvMsm_NtCsk1SDsd9Puwl_16curve25519_dalek6scalarNtB1K_6Scalar7bits_le0EENtNtNtB8_6traits8iterator8Iterator3nthB1MAtom pl)
    (hmul_f51 : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.atomAddr rNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mulAtom.id)
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k_f51 : ∀ dst src dIn fe k,
      AbiCallOk onExit
        (pl.atomAddr rNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2kAtom.id)
        ctx (fe51Pow2kSpec dst src dIn fe k))
    (hpow22501_f51 : ∀ dst src dIn fe,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek5fieldNtNtNtNtNtB7_7backend6serial3u645field14FieldElement518pow22501Atom.id)
        ctx (fe51Pow22501Spec dst src dIn fe))
    (hdecomp_ed : ∀ dst src dIn yBs,
      AbiCallOk onExit
        (pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id)
        ctx (decompressSpec dst src dIn yBs))
    (hmul_base_ed : ∀ outPtr scPtr bs,
      AbiCallOk onExit
        (pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id)
        ctx (edwardsMulBaseClampedSpec outPtr scPtr bs))
    (hto_mont_ed : ∀ outPtr selfPtr dqSelf pt P,
      AbiCallOk onExit
        (pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id)
        ctx (edwardsToMontgomerySpec outPtr selfPtr dqSelf pt P)) :
    MontgomeryContracts onExit pl ctx := by
  have fromM {P : SepProp} (h : MontgomeryLoadedCtx pl ⊢ P := by unfold MontgomeryLoadedCtx; sep_cancel) : ctx ⊢ P :=
    Entails.trans hctx_mont h
  have fromF {P : SepProp} (h : Field51LoadedCtx pl ⊢ P := by unfold Field51LoadedCtx; sep_cancel) : ctx ⊢ P :=
    Entails.trans hctx_f51 h
  let hmul_sym dst pA pB dA dB a b := hpl_f51.sym_mul.symm ▸ hmul_f51 dst pA pB dA dB a b
  let hpow2k_sym dst src dIn fe k := hpl_f51.sym_pow2k.symm ▸ hpow2k_f51 dst src dIn fe k
  let htb_sym dst src dIn fe :=
    hpl_f51.sym_to_bytes.symm ▸ AbiCallOk.mono_ctx (fromF (P := CodeAtomLoaded tbAtom pl)) (fe51_to_bytes_atom_ok onExit pl dst src dIn fe)
  let hct_ok pA pB dA dB bsA bsB :=
    AbiCallOk.mono_ctx (fromF (P := CodeAtomLoaded ctAtom pl ∗ CodeAtomLoaded bbAtom pl))
      (subtle_ct_eq_32_atom_ok onExit pl pA pB dA dB bsA bsB hpl_f51.ven_ct_eq hpl_f51.sym_black_box)
  let haff_ok outPtr selfPtr dqSelf pt :=
    mont_projective_as_affine_atom_ok outPtr selfPtr dqSelf pt (fromM (P := CodeAtomLoaded affAtom pl))
      hpl.ven_as_affine hmul_sym hpow2k_sym hpow22501_f51
  let hdad_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1 :=
    mont_diff_add_and_double_atom_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1
      (fromM (P := CodeAtomLoaded dadAtom pl)) (fromM (P := RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl))
      hpl.ven_diff_add_double hmul_sym hpow2k_sym
  let hmmul_ok outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes :=
    montgomery_mul_atom_ok outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes
      (fromM (P := CodeAtomLoaded mulAtom pl)) (fromF (P := CodeAtomLoaded bbAtom pl)) hctx_nth
      (fromM (P := RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl))
      (fromM (P := RODataAtomLoaded cst16_off880Atom pl)) hpl.ven_mont_mul hpl_f51.sym_black_box
      (fun pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1 => hpl.sym_diff_add_double.symm ▸ hdad_ok pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1)
      (fun dst self dSelf pt => hpl.sym_as_affine.symm ▸ haff_ok dst self dSelf pt)
  let hmmul_sym dst uP scP dU dSc uBs scBs := hpl.sym_mont_mul.symm ▸ hmmul_ok dst uP scP dU dSc uBs scBs
  let hmc_ok outPtr uPtr scalarPtr dqU uBytes scalarBytes :=
    montgomery_mul_clamped_atom_ok outPtr uPtr scalarPtr dqU uBytes scalarBytes
      (fromM (P := CodeAtomLoaded mcAtom pl)) hpl.ven_mont_mul_clamped hmmul_sym
  let hmte_ok outPtr uPtr dqU uBytes sign :=
    montgomery_to_edwards_atom_ok outPtr uPtr dqU uBytes sign
      (fromM (P := CodeAtomLoaded teAtom pl)) (fromM (P := RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl))
      hpl.ven_mont_to_edwards htb_sym hct_ok hpow22501_f51 hpow2k_sym hmul_sym
      (fun dst src dIn yBs => hpl.sym_ed_decompress.symm ▸ hdecomp_ed dst src dIn yBs)
  let hpkz_ok ptr bs :=
    x25519_public_key_zeroize_atom_ok onExit pl ctx (fromM (P := CodeAtomLoaded pkzAtom pl))
      (fromM (P := CodeAtomLoaded mzAtom pl)) hpl.ven_x25519_pk_zeroize hpl.sym_mont_zeroize ptr bs
  let hepd_ok ptr bs := AbiCallOk.mono_ctx (fromM (P := CodeAtomLoaded epdAtom pl)) (x25519_ephemeral_secret_drop_atom_ok onExit pl ptr bs)
  let hdh_ok skPtr pkPtr sretPtr dqSk dqPk sk pk :=
    x25519_diffie_hellman_atom_ok onExit pl ctx (fromM (P := CodeAtomLoaded dhAtom pl)) hpl.ven_x25519_dh
      hpl.sym_mont_mul_clamped hmc_ok skPtr pkPtr sretPtr dqSk dqPk sk pk
  let hpkf_ok sretPtr skPtr dqSk sk :=
    x25519_public_key_from_secret_atom_ok onExit pl ctx (fromM (P := CodeAtomLoaded pkfAtom pl)) hpl.ven_x25519_pk_from_secret
      hpl.sym_ed_mul_base_clamped hpl.sym_ed_to_montgomery hmul_base_ed hto_mont_ed sretPtr skPtr dqSk sk
  exact {
    montgomery_zeroize_ok := fun ptr bs =>
      AbiCallOk.mono_ctx (fromM (P := CodeAtomLoaded mzAtom pl)) (montgomery_zeroize_atom_ok onExit pl ptr bs)
    x25519_public_key_zeroize_ok := hpkz_ok
    x25519_ephemeral_secret_drop_ok := hepd_ok
    mont_projective_as_affine_ok := haff_ok
    mont_diff_add_and_double_ok := hdad_ok
    montgomery_mul_ok := hmmul_ok
    montgomery_mul_clamped_ok := hmc_ok
    montgomery_to_edwards_ok := hmte_ok
    x25519_diffie_hellman_ok := hdh_ok
    x25519_public_key_from_secret_ok := hpkf_ok
    sym_montgomery_mul_ok := hmmul_sym
    sym_montgomery_mul_clamped_ok := fun dst uP scP dU uBs scBs =>
      hpl.sym_mont_mul_clamped.symm ▸ hmc_ok dst uP scP dU uBs scBs
    sym_montgomery_to_edwards_ok := fun dst uP dU uBs sign =>
      hpl.sym_mont_to_edwards.symm ▸ hmte_ok dst uP dU uBs sign
    sym_x25519_dh_ok := fun skPtr pkPtr sretPtr dqSk dqPk sk pk =>
      hpl.sym_x25519_dh.symm ▸ fun rb cap hsp hle =>
        hdh_ok skPtr pkPtr sretPtr dqSk dqPk sk pk rb cap hsp (Nat.le_trans (by decide : 1808 ≤ 4096) hle)
    sym_x25519_shared_drop_ok := fun ptr bs =>
      hpl.sym_x25519_shared_drop.symm ▸ drop32_of_zeroize32 512 ptr bs (hpkz_ok ptr bs)
    sym_x25519_static_drop_ok := fun ptr bs =>
      hpl.sym_x25519_static_drop.symm ▸ drop32_of_zeroize32 512 ptr bs (hepd_ok ptr bs)
    sym_x25519_pk_from_static_ok := fun sretPtr skPtr dqSk sk =>
      hpl.sym_x25519_pk_from_static.symm ▸ hpkf_ok sretPtr skPtr dqSk sk
  }

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryX25519
