/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs
import ProofLib.ABI.FrameAuto

/-!
# Montgomery Kummer-Line & `x25519-dalek` Layouts, Placement, & `AbiSpec`s (`MontgomeryDefs`)

Defines the 80-byte radix-51 projective Kummer-line point layout (`MontProj51`), `.rodata` constant
extraction helpers, static placement invariants (`MontgomeryPlacement`), persistent loaded context
(`MontgomeryLoadedCtx`), and `AbiSpec` contracts for all 10 `curve25519-dalek::montgomery` and
`x25519-dalek` `CodeAtom`s in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs

open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec Entails
  ptsTo ptsToUninit ptsToU64 emp sepConj sepExists
  sepConj_mono sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  pers_dup
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_noRelocs dataAtomRealizesSlice dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv
  EdPoint edBasepoint edSmul recoverXEven
  clampScalarBytes clampScalar leBytesToNat natToLeBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes length_fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51ToFp Fe51Tight Fe51Wide fe51One fe51One_tight fe51ToFp_one
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (edToMontU optEd51PtsTo)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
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

/-! ## 1. Re-exported `Field51Base` Exponent Helpers & `AbiSpec` Contracts -/

export LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (fe51MulSpec fe51Pow22501Spec)

/-- Iterate `fpSq` `k` times (`x^(2^k) mod p25519`). -/
@[expose] def iterFpSq : Nat → Nat → Nat
  | 0, x => x % p25519
  | k + 1, x => iterFpSq k (fpSq x)

private theorem iterFpSq_eq_base : ∀ k x, iterFpSq k x = Field51Base.iterFpSq k x
  | 0, _ => rfl
  | k + 1, x => iterFpSq_eq_base k (fpSq x)

theorem iterFpSq_eq_pow_mod (k x : Nat) : iterFpSq k x = x ^ (2 ^ k) % p25519 := by
  rw [iterFpSq_eq_base, Field51Base.iterFpSq_eq_pow_mod]

theorem iterFpSq_fpPow {x e k : Nat} (hk : e * 2 ^ k < 2 ^ 256) :
    iterFpSq k (fpPow x e) = fpPow x (e * 2 ^ k) := by
  rw [iterFpSq_eq_base, Field51Base.iterFpSq_fpPow hk]

theorem fpInv_of_pow22501 (x : Nat) :
    fpMul (iterFpSq 5 (fpPow x (2 ^ 250 - 1))) (fpPow x 11) = fpInv x := by
  rw [iterFpSq_eq_base, Field51Base.fpInv_of_pow22501]

/-- AAPCS64 `sret` contract for `FieldElement51::pow2k(self, k)`. -/
@[expose] def fe51Pow2kSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = inPtr ∧ rb.x1.truncate 32 = BitVec.ofNat 32 k ∧
      0 < k ∧ k < 2 ^ 32 ∧ Fe51Wide fe ∧
      outPtr.toNat + 40 ≤ 2 ^ 64 ∧ inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗ ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

#derive_abi_frames fe51Pow2kSpec

/-! ## 2. Pure RFC 7748 Kummer-Line Operations & `MontProj51` Layout (`80`B `(U, W)`) -/

/-- Montgomery curve constant $a_{24} = (486662 - 2) / 4 = 121665$ (`CryptoGames.RFC7748.a24`). -/
abbrev a24 : Nat := 121665

/-- Decode a 32-byte little-endian Montgomery $u$-coordinate (`CryptoGames.RFC7748.decodeU255`). -/
@[expose] def decodeU255 (bs : List (BitVec 8)) : Nat := leBytesToNat (bs.take 32) % (2 ^ 255)

/-- Combined differential-addition and point-doubling step on `(U, W)` pairs. -/
@[expose] def montDiffAddAndDoublePure (u1 : Nat) (P Q : Nat × Nat) : (Nat × Nat) × (Nat × Nat) :=
  let A := fpAdd P.1 P.2; let AA := fpSq A
  let B := fpSub P.1 P.2; let BB := fpSq B
  let E := fpSub AA BB; let C := fpAdd Q.1 Q.2; let D := fpSub Q.1 Q.2
  let DA := fpMul D A; let CB := fpMul C B
  ((fpMul AA BB, fpMul E (fpAdd AA (fpMul a24 E))),
   (fpSq (fpAdd DA CB), fpMul u1 (fpSq (fpSub DA CB))))

/-- 255-bit big-endian Montgomery ladder loop (`CryptoGames.RFC7748.montLadderLoop`). -/
@[expose] def montLadderLoopPure : Nat → Nat → Nat → (Nat × Nat) → (Nat × Nat) → (Nat × Nat)
  | 0, _, _, x0, _ => x0
  | fuel + 1, k, u1, x0, x1 =>
    let bit := (k / (2 ^ fuel)) % 2
    let (p0, p1) := if bit == 1 then (x1, x0) else (x0, x1)
    let (q0, q1) := montDiffAddAndDoublePure u1 p0 p1
    let (x0', x1') := if bit == 1 then (q1, q0) else (q0, q1)
    montLadderLoopPure fuel k u1 x0' x1'

/-- Pure integer-to-field RFC 7748 Montgomery ladder (`CryptoGames.RFC7748.x25519Ladder`). -/
@[expose] def x25519LadderPure (k u : Nat) : Nat :=
  let u1 := u % p25519
  let res := montLadderLoopPure 255 k u1 (1, 0) (u1, 1)
  fpMul res.1 (fpInv res.2)

/-- RFC 7748 §5 `X25519(k, u)` (`CryptoGames.RFC7748.x25519`). -/
@[expose] def x25519Pure (scalar uBytes : List (BitVec 8)) : List (BitVec 8) :=
  natToLeBytes 32 (x25519LadderPure (clampScalar scalar) (decodeU255 uBytes))

/-- Birational lift from Montgomery $u$-bytes + sign bit to `Option EdPoint`. -/
@[expose] def montToEdwardsPure (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    match recoverXEven y with
    | none => none
    | some xEven =>
      let x := if sign % 2 == 1 then fpNeg xEven else xEven
      some ⟨x, y⟩

/-- Concrete 80-byte `montgomery::ProjectivePoint` layout: `(U : Fe51, W : Fe51)`. -/
structure MontProj51 where
  u : Fe51
  w : Fe51
  deriving DecidableEq, Repr

@[expose] def montProj51Bytes (pt : MontProj51) : List (BitVec 8) :=
  fe51Bytes pt.u ++ fe51Bytes pt.w

@[simp] theorem length_montProj51Bytes (pt : MontProj51) : (montProj51Bytes pt).length = 80 := by
  simp [montProj51Bytes, length_fe51Bytes]

@[expose] def MontProj51Tight (pt : MontProj51) : Prop := Fe51Tight pt.u ∧ Fe51Tight pt.w
@[expose] def MontProj51Wide (pt : MontProj51) : Prop := Fe51Wide pt.u ∧ Fe51Wide pt.w

theorem MontProj51Tight.toWide {pt : MontProj51} (h : MontProj51Tight pt) : MontProj51Wide pt :=
  ⟨h.1.toWide, h.2.toWide⟩

@[expose] def montProj51ToPure (pt : MontProj51) : Nat × Nat := (fe51ToFp pt.u, fe51ToFp pt.w)
@[expose] def MontProj51Valid (pt : MontProj51) (P : Nat × Nat) : Prop :=
  MontProj51Tight pt ∧ montProj51ToPure pt = P

theorem ptsTo_montProj51Bytes_split (p : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo p dq (montProj51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.u) ∗ ptsTo (p + 40#64) dq (fe51Bytes pt.w)) := by
  dsimp only [montProj51Bytes]; rw [AtomSep.ptsTo_append (by simp)]; simp only [length_fe51Bytes]

/-- Constant `-1 mod p25519` stored in `lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom`. -/
@[expose] def fe51MinusOne : Fe51 := ⟨0x0007_ffff_ffff_ffec#64, mask51, mask51, mask51, mask51⟩

theorem fe51MinusOne_tight : Fe51Tight fe51MinusOne := by unfold Fe51Tight fe51MinusOne mask51; decide
theorem fe51ToFp_minusOne : fe51ToFp fe51MinusOne = p25519 - 1 := by
  unfold fe51ToFp fe51MinusOne Field51Base.fe51Val mask51 p25519; decide +kernel

/-- Constant `(A + 2) / 4 = 121666 = a24 + 1` stored in `lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom`. -/
@[expose] def fe51A24Plus1 : Fe51 := ⟨0x1db42#64, 0#64, 0#64, 0#64, 0#64⟩

theorem fe51A24Plus1_tight : Fe51Tight fe51A24Plus1 := by unfold Fe51Tight fe51A24Plus1; decide
theorem fe51ToFp_a24Plus1 : fe51ToFp fe51A24Plus1 = 121666 := by
  unfold fe51ToFp fe51A24Plus1 Field51Base.fe51Val p25519; decide +kernel

/-- Extract persistent `ptsTo`, alignment, and 48-bit address bounds from a relocation-free
`RODataAtomLoaded`. -/
theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded; apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).2 (Entails.rfl (P := emp)))

private theorem roData_fe51_const {atom : ObjDataAtom} {fe : Fe51} (pl : LinkPlacement)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide)
    (hal : Nat.max atom.align 1 = 8 := by rfl) (hsz : atom.size = 40 := by rfl)
    (hb : atom.bytes = fe51Bytes fe := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % 8 = 0 ∧ (pl.atomAddr atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded (fe51Bytes fe) := by
  rw [← hb, ← hal, ← hsz]; exact roDataAtomLoaded_ptsTo_bounds (hnorel := hnorel) (hlen := hlen)

theorem roData_fe51MinusOne (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id) .discarded
        (fe51Bytes fe51MinusOne) := roData_fe51_const pl

theorem roData_fe51A24Plus1 (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id) .discarded
        (fe51Bytes fe51A24Plus1) := roData_fe51_const pl

/-! ## 3. Exported Symbol Names, Placement Invariants, and Loaded Context -/

@[expose] def montgomeryZeroizeSym : String :=
  "_RNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroize"
@[expose] def montProjectiveAsAffineSym : String :=
  "_RNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affine"
@[expose] def montDiffAddAndDoubleSym : String :=
  "_RNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_double"
@[expose] def montgomeryMulSym : String :=
  "_RNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mul"
@[expose] def montgomeryMulClampedSym : String :=
  "_RNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clamped"
@[expose] def montgomeryToEdwardsSym : String :=
  "_RNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwards"
@[expose] def x25519DiffieHellmanSym : String :=
  "_RNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellman"
@[expose] def x25519SharedSecretDropSym : String :=
  "_RNvXse_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12SharedSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop"
@[expose] def x25519StaticSecretDropSym : String :=
  "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop"
@[expose] def x25519PublicKeyFromStaticSym : String :=
  "_RNvXs8_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_12StaticSecretE4from"
@[expose] def edwardsDecompressSym : String :=
  "_RNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompress"
@[expose] def edwardsMulBaseClampedSym : String :=
  "_RNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clamped"
@[expose] def edwardsToMontgomerySym : String :=
  "_RNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomery"

@[expose] def asAffineCallOffsets : List Nat := [0x28, 0x5c, 0x6c, 0x7c]
@[expose] def diffAddAndDoubleCallOffsets : List Nat :=
  [0x16c, 0x17c, 0x200, 0x210, 0x2b8, 0x2c8, 0x2dc, 0x2ec, 0x328, 0x338]
@[expose] def montgomeryMulCallOffsets : List Nat := [0x100, 0x204, 0x224, 0x244, 0x29c]
@[expose] def montgomeryToEdwardsCallOffsets : List Nat :=
  [0x198, 0x1a4, 0x230, 0x268, 0x278, 0x288, 0x408]
@[expose] def publicKeyFromSecretCallOffsets : List Nat := [0x24, 0x30]

/-- Static symbol-to-atom and veneer-absence placement conditions for Montgomery & `x25519-dalek`. -/
structure MontgomeryPlacement (pl : LinkPlacement) : Prop where
  sym_mont_zeroize : pl.symAddr montgomeryZeroizeSym =
    pl.atomAddr rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id := by decide
  sym_as_affine : pl.symAddr montProjectiveAsAffineSym =
    pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id := by decide
  sym_diff_add_double : pl.symAddr montDiffAddAndDoubleSym =
    pl.atomAddr rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id := by decide
  sym_mont_mul : pl.symAddr montgomeryMulSym =
    pl.atomAddr rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id := by decide
  sym_mont_mul_clamped : pl.symAddr montgomeryMulClampedSym =
    pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id := by decide
  sym_mont_to_edwards : pl.symAddr montgomeryToEdwardsSym =
    pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id := by decide
  sym_x25519_dh : pl.symAddr x25519DiffieHellmanSym =
    pl.atomAddr rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id := by decide
  sym_x25519_shared_drop : pl.symAddr x25519SharedSecretDropSym =
    pl.atomAddr rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id := by decide
  sym_x25519_static_drop : pl.symAddr x25519StaticSecretDropSym =
    pl.atomAddr rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom.id := by decide
  sym_x25519_pk_from_static : pl.symAddr x25519PublicKeyFromStaticSym =
    pl.atomAddr rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id := by decide
  sym_ed_decompress : pl.symAddr edwardsDecompressSym =
    pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id := by decide
  sym_ed_mul_base_clamped : pl.symAddr edwardsMulBaseClampedSym =
    pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id := by decide
  sym_ed_to_montgomery : pl.symAddr edwardsToMontgomerySym =
    pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id := by decide
  ven_as_affine : ∀ off ∈ asAffineCallOffsets,
    pl.veneerAt rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id off = none := by decide
  ven_diff_add_double : ∀ off ∈ diffAddAndDoubleCallOffsets,
    pl.veneerAt rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id off = none := by decide
  ven_mont_mul : ∀ off ∈ montgomeryMulCallOffsets,
    pl.veneerAt rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by decide
  ven_mont_mul_clamped :
    pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id 0x34 = none := by decide
  ven_mont_to_edwards : ∀ off ∈ montgomeryToEdwardsCallOffsets,
    pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id off = none := by decide
  ven_x25519_dh :
    pl.veneerAt rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id 0x24 = none := by decide
  ven_x25519_pk_zeroize :
    pl.veneerAt rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id 0x0 = none := by decide
  ven_x25519_pk_from_secret : ∀ off ∈ publicKeyFromSecretCallOffsets,
    pl.veneerAt rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id off = none := by decide

/-- Persistent loaded `.text` (10 `CodeAtom`s) and `.rodata` (4 `ObjDataAtom`s) context for
    `curve25519-dalek::montgomery` and `x25519-dalek`. -/
@[expose] def MontgomeryLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl ∗
  CodeAtomLoaded rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom pl ∗
  CodeAtomLoaded rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom pl ∗
  CodeAtomLoaded rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl ∗
  CodeAtomLoaded rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom pl ∗
  CodeAtomLoaded rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl ∗
  CodeAtomLoaded rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl ∗
  RODataAtomLoaded cst16_off880Atom pl

instance instSepPersistentMontgomeryLoadedCtx (pl : LinkPlacement) :
    SepPersistent (MontgomeryLoadedCtx pl) := by unfold MontgomeryLoadedCtx; infer_instance

/-! ## 4. Montgomery & `x25519-dalek` `AbiSpec` Contracts -/

@[expose] def zeroize32Spec (ptr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = ptr ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs
  post := fun _ _ => ptsTo ptr .full (List.replicate 32 0#8)

@[expose] def x25519Drop32CallSpec (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x0 = ptr ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs
  post := fun _ _ => ptsToUninit ptr 32

#derive_abi_frames x25519Drop32CallSpec

@[expose] def montProjectiveAsAffineSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : MontProj51) : AbiSpec where
  stackNeed := 1312
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = selfPtr ∧ MontProj51Wide pt ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧ selfPtr.toNat + 80 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗ ptsTo selfPtr dqSelf (montProj51Bytes pt)
  post := fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)))) ∗
    ptsTo selfPtr dqSelf (montProj51Bytes pt)

#derive_abi_frames montProjectiveAsAffineSpec

@[expose] def montDiffAddAndDoubleSpec (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51) : AbiSpec where
  stackNeed := 1056
  pre := fun rb =>
    ⌜rb.x0 = pPtr ∧ rb.x1 = qPtr ∧ rb.x2 = u1Ptr ∧
      MontProj51Valid ptP P ∧ MontProj51Valid ptQ Q ∧ Fe51Wide u1 ∧
      pPtr.toNat + 80 ≤ 2 ^ 64 ∧ qPtr.toNat + 80 ≤ 2 ^ 64 ∧ u1Ptr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsTo pPtr .full (montProj51Bytes ptP) ∗ ptsTo qPtr .full (montProj51Bytes ptQ) ∗
    ptsTo u1Ptr dqU1 (fe51Bytes u1)
  post := fun _ _ =>
    let res := montDiffAddAndDoublePure (fe51ToFp u1) P Q
    (sepExists fun ptP' : MontProj51 => sepExists fun ptQ' : MontProj51 =>
      ⌜MontProj51Valid ptP' res.1 ∧ MontProj51Valid ptQ' res.2⌝ ∗
      ptsTo pPtr .full (montProj51Bytes ptP') ∗ ptsTo qPtr .full (montProj51Bytes ptQ')) ∗
    ptsTo u1Ptr dqU1 (fe51Bytes u1)

#derive_abi_frames montDiffAddAndDoubleSpec

@[expose] def montgomeryMulSpec (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 1680
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = uPtr ∧ rb.x1 = scalarPtr ∧
      uBytes.length = 32 ∧ scalarBytes.length = 32 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes
  post := fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (x25519LadderPure (leBytesToNat scalarBytes) (decodeU255 uBytes))) ∗
    ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr dqSc scalarBytes

#derive_abi_frames montgomeryMulSpec

@[expose] def montgomeryMulClampedSpec (outPtr uPtr scalarPtr : BitVec 64) (dqU : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 1728
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = uPtr ∧ rb.x1 = scalarPtr ∧
      uBytes.length = 32 ∧ scalarBytes.length = 32 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64 ∧ scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗ ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr .full scalarBytes
  post := fun _ _ =>
    ptsTo outPtr .full (x25519Pure scalarBytes uBytes) ∗
    ptsTo uPtr dqU uBytes ∗ ptsTo scalarPtr .full (clampScalarBytes scalarBytes)

#derive_abi_frames montgomeryMulClampedSpec

@[expose] def montgomeryToEdwardsSpec (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8) : AbiSpec where
  stackNeed := 2640
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧ rb.x0 = uPtr ∧ rb.x1.truncate 8 = sign ∧ uBytes.length = 32 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 168 ≤ 2 ^ 64 ∧ uPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 168 ∗ ptsTo uPtr dqU uBytes
  post := fun _ _ =>
    optEd51PtsTo outPtr (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗ ptsTo uPtr dqU uBytes

@[expose] def x25519DhCallSpec (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = skPtr ∧ rb.x1 = pkPtr ∧ rb.x8 = sretPtr ∧ sk.length = 32 ∧ pk.length = 32 ∧
      skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsTo sretPtr .full (x25519Pure sk pk)

#derive_abi_frames x25519DhCallSpec

@[expose] def x25519PublicKeyFromSecretSpec (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : List (BitVec 8)) : AbiSpec where
  stackNeed := 1920
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = skPtr ∧ sk.length = 32 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64 ∧ skPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32 ∗ ptsTo skPtr dqSk sk
  post := fun _ _ =>
    ptsTo sretPtr .full (natToLeBytes 32 (edToMontU (edSmul (clampScalar sk) edBasepoint))) ∗
    ptsTo skPtr dqSk sk

#derive_abi_frames x25519PublicKeyFromSecretSpec

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
