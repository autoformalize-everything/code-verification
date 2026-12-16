/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Game
public import ToCslib.MeasureTheory.MeasurableSpace.Instances
public import LibsignalBinary.UntrustedSpecs.E2E.Pqxdh
import LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# Concrete Well-Formed PQXDH Primitives

Concrete toy `Primitives` instances (`idealRoundtripPrimitives` and `cwfPrimitives`) witnessing
`WellFormedPrimitives` and the KEM public-key collision bound without importing test modules.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace SpecTests.SignalPqxdh

open _root_.SignalPqxdh
open LibsignalBinary.UntrustedSpecs.E2E.Pqxdh (aes256CbcHmac_roundtrip clampScalar25519_length sha512Ref_length xorBytes_length)

@[simp] theorem fitBytes_length (n : Nat) (bs : Bytes) : (fitBytes n bs).length = n := by
  simp [fitBytes]
  omega

theorem fitBytes_of_length_eq {n : Nat} {bs : Bytes} (h : bs.length = n) : fitBytes n bs = bs := by
  subst h
  simp [fitBytes]

@[expose] def clamp32 (bs : Bytes) : Bytes := (fitBytes 32 bs).map (fun b => b &&& 0x7F)
@[expose] def isCanonical32 (pk : Bytes) : Bool := pk.length == 32 && scalarIsInRange pk
@[expose] def reduceCanon32 (bs : Bytes) : Bytes := if isCanonical32 bs then bs else clamp32 bs

@[expose] def toyEdOfBytes (bs : Bytes) : VerifiedLibraries.Common.EdPoint :=
  ⟨VerifiedLibraries.Common.leBytesToNat ((fitBytes 32 bs).map UInt8.toBitVec), 0⟩

@[expose] def bytesOfToyEd (pt : VerifiedLibraries.Common.EdPoint) : Bytes :=
  (VerifiedLibraries.Common.natToLeBytes 32 pt.x).map UInt8.ofBitVec

@[simp] theorem bytesOfToyEd_length (pt : VerifiedLibraries.Common.EdPoint) :
    (bytesOfToyEd pt).length = 32 := by
  simp [bytesOfToyEd, VerifiedLibraries.Common.natToLeBytes]

@[simp] theorem bytesOfToyEd_toyEdOfBytes (bs : Bytes) :
    bytesOfToyEd (toyEdOfBytes bs) = fitBytes 32 bs := by
  dsimp only [bytesOfToyEd, toyEdOfBytes]
  have hnat := LibsignalBinary.UntrustedSpecs.Crypto.EdwardsPoint.natToLeBytes_leBytesToNat
    ((fitBytes 32 bs).map UInt8.toBitVec)
  rw [show ((fitBytes 32 bs).map UInt8.toBitVec).length = 32 by simp [fitBytes_length]] at hnat
  rw [hnat, List.map_map]
  change (fitBytes 32 bs).map (fun b => UInt8.ofBitVec b.toBitVec) = fitBytes 32 bs
  simp

theorem xorBytes_comm (a b : Bytes) : xorBytes a b = xorBytes b a := by
  unfold xorBytes
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b with | nil => rfl | cons y ys => simp [List.zipWith, UInt8.xor_comm, ih ys]

@[expose] def testPrimitivesBase : Primitives where
  x25519 := fun sk pk => xorBytes (clamp32 sk) (clamp32 pk)
  x25519Base := clamp32
  isCanonical := isCanonical32
  sigPkGen := clamp32
  sigSign := fun sk msg _rand => clamp32 (xorBytes (clamp32 msg) (clamp32 sk)) ++ List.replicate 32 0
  sigVerify := fun _ _ _ => false
  sha512 := fun m => clamp32 (m.drop 64) ++ List.replicate 32 0
  scalarMul := fun a b => xorBytes (clamp32 a) (clamp32 b)
  scalarAdd := fun a b => xorBytes (clamp32 a) (clamp32 b)
  scalarFromBytesModOrder := clamp32
  scalarFromWide := fun b => clamp32 (b.take 32)
  montToEd := fun u s => if s == 0 && isCanonical32 u then some (toyEdOfBytes u) else none
  isTorsionFree := fun pt => isCanonical32 (bytesOfToyEd pt)
  edNeg := fun pt => toyEdOfBytes (clamp32 (bytesOfToyEd pt))
  doubleScalarMulBasepoint := fun h a _s =>
    toyEdOfBytes (clamp32 (xorBytes (clamp32 h) (clamp32 (bytesOfToyEd a))))
  compress := fun pt => clamp32 (bytesOfToyEd pt)
  kemKeyGen := fun seed => (fitBytes 1568 (seed.take 32), fitBytes 3168 seed)
  kemEncaps := fun pk coins =>
    some (fitBytes 32 (pk.take 4 ++ coins.take 4),
          fitBytes kyberCtLen ([0xC0, 0x01] ++ fitBytes 4 pk ++ fitBytes 4 coins))
  kemDecaps := fun sk ct =>
    if ct.length == kyberCtLen && ct.take 2 == [0xC0, 0x01] then
      some (fitBytes 32 (fitBytes 4 sk ++ (ct.drop 6).take 4))
    else none
  hkdfDerive96 := fun secrets =>
    let body := secrets.drop 32
    { rootKey := [0x10] ++ body, chainKey := [0x20] ++ body, pqrKey := [0x30] ++ body }
  rootCreateChain := fun rk0 dh => ([0x41] ++ rk0 ++ dh, [0x42] ++ rk0 ++ dh)
  chainKdfSeed := fun ck => ck ++ [0x01]
  chainKdfNext := fun ck => ck ++ [0x02]
  spqrInitSend := fun pqrKey coins => some (pqrKey ++ coins, some (pqrKey ++ [0x51]), [0x52] ++ coins)
  spqrInitRecv := fun pqrKey pqMsg =>
    if pqMsg.take 1 == [0x52] then some (pqrKey ++ pqMsg.drop 1, some (pqrKey ++ [0x51])) else none
  deriveMsgKeys := fun seed salt? =>
    let s := salt?.getD []
    { cipherKey := [0x61] ++ seed ++ s, macKey := [0x62] ++ seed ++ s, iv := [0x63] ++ s }
  aeadEnc := fun mk ad pt => mk.cipherKey ++ ad ++ [0xEE] ++ pt
  aeadDec := fun mk ad ct =>
    let pfx := mk.cipherKey ++ ad ++ [0xEE]
    if ct.take pfx.length == pfx then some (ct.drop pfx.length) else none
  sha256Compress := fun st blk => fitBytes 32 (xorBytes (fitBytes 32 st) (fitBytes 32 blk))
  sha512Compress := fun st blk => fitBytes 64 (xorBytes (fitBytes 64 st) (fitBytes 64 blk))
  aesEncBlock := fun k blk => xorBytes (fitBytes 16 k) (fitBytes 16 blk)
  aesDecBlock := fun k blk => xorBytes (fitBytes 16 k) (fitBytes 16 blk)
  pow8 := reduceCanon32
  isValidDhTriple := fun x y z =>
    reduceCanon32 z == reduceCanon32 (xorBytes (clamp32 x) (clamp32 y))

/-- Clamps a byte to bits 3–4 with bit 3 set (`(b &&& 0x18) ||| 0x08`), invariant under RFC 7748
scalar clamping, non-zero, and canonical (`< 237`). -/
@[expose] def clampIdealByte (b : UInt8) : UInt8 := (b &&& 0x18) ||| 0x08
@[expose] def clampIdeal32 (bs : Bytes) : Bytes := (fitBytes 32 bs).map clampIdealByte
@[expose] def idealCanon (pk : Bytes) : Bool := pk.length == 32 && clampIdeal32 pk == pk
@[expose] def reduceCanonIdeal32 (bs : Bytes) : Bytes := if isCanonical32 bs then bs else clampIdeal32 bs
@[expose] def idealX25519 (sk pk : Bytes) : Bytes := clampIdeal32 (xorBytes (clampIdeal32 sk) (clampIdeal32 pk))

theorem uint8_and_xor (a b m : UInt8) : (a ^^^ b) &&& m = (a &&& m) ^^^ (b &&& m) := by
  apply UInt8.toBitVec_inj.1
  show (a.toBitVec ^^^ b.toBitVec) &&& m.toBitVec = (a.toBitVec &&& m.toBitVec) ^^^ (b.toBitVec &&& m.toBitVec)
  ext j _
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases a.toBitVec[j] <;> cases b.toBitVec[j] <;> cases m.toBitVec[j] <;> rfl

theorem clampIdealByte_idem (b : UInt8) : clampIdealByte (clampIdealByte b) = clampIdealByte b := by
  revert b
  decide

theorem clampIdealByte_xor_zero_left (b : UInt8) :
    clampIdealByte (clampIdealByte 0 ^^^ clampIdealByte b) = clampIdealByte b := by
  revert b
  decide

theorem clampIdealByte_mask (x : UInt8) : clampIdealByte x &&& 0x10 = x &&& 0x10 := by
  revert x
  decide

theorem clampIdealByte_eq_iff (x y : UInt8) :
    clampIdealByte x = clampIdealByte y ↔ x &&& 0x10 = y &&& 0x10 := by
  refine ⟨fun h => by rw [← clampIdealByte_mask x, ← clampIdealByte_mask y, h], fun h => ?_⟩
  have h1 : ∀ a : UInt8, clampIdealByte a = (a &&& 0x10) ||| 0x08 := by decide
  rw [h1 x, h1 y, h]

theorem clampIdealByte_xor_assoc (a b c : UInt8) :
    clampIdealByte (clampIdealByte a ^^^ clampIdealByte (clampIdealByte b ^^^ clampIdealByte c)) =
      clampIdealByte (clampIdealByte (clampIdealByte a ^^^ clampIdealByte b) ^^^ clampIdealByte c) := by
  simp only [clampIdealByte_eq_iff, uint8_and_xor, clampIdealByte_mask, UInt8.xor_assoc]

theorem clampIdealByte_xor_inj (a x y : UInt8)
    (h : clampIdealByte (clampIdealByte a ^^^ clampIdealByte x) =
      clampIdealByte (clampIdealByte a ^^^ clampIdealByte y)) :
    clampIdealByte x = clampIdealByte y := by
  simp only [clampIdealByte_eq_iff, uint8_and_xor, clampIdealByte_mask, UInt8.xor_right_inj] at h ⊢
  exact h

theorem clampIdealByte_and_7f (b : UInt8) : clampIdealByte b &&& 0x7F = clampIdealByte b := by
  revert b
  decide
theorem clampIdealByte_and_80 (b : UInt8) : clampIdealByte b &&& 0x80 = 0 := by
  revert b
  decide
theorem clampIdealByte_and_60 (b : UInt8) : clampIdealByte b &&& 0x60 = 0 := by
  revert b
  decide

theorem clampIdeal32_length (bs : Bytes) : (clampIdeal32 bs).length = 32 := by simp [clampIdeal32]

theorem map_clampIdealByte_idem (bs : Bytes) :
    (bs.map clampIdealByte).map clampIdealByte = bs.map clampIdealByte := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => clampIdealByte_idem b

theorem clampIdeal32_idem (bs : Bytes) : clampIdeal32 (clampIdeal32 bs) = clampIdeal32 bs := by
  unfold clampIdeal32; rw [fitBytes_of_length_eq (by simp)]; exact map_clampIdealByte_idem _

theorem idealCanon_clampIdeal32 (bs : Bytes) : idealCanon (clampIdeal32 bs) = true := by
  simp [idealCanon, clampIdeal32_length, clampIdeal32_idem]

theorem idealCanon_spec {pk : Bytes} (h : idealCanon pk = true) :
    pk.length = 32 ∧ clampIdeal32 pk = pk := by simpa [idealCanon] using h

private theorem getD_31_clampIdeal32 (bs : Bytes) :
    (clampIdeal32 bs).getD 31 0 = clampIdealByte ((fitBytes 32 bs)[31]'(by simp)) := by
  unfold clampIdeal32
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp)]; rfl

theorem getD_31_clampIdeal32_and_80 (bs : Bytes) : ((clampIdeal32 bs).getD 31 0 &&& 0x80) = 0 := by
  rw [getD_31_clampIdeal32]
  exact clampIdealByte_and_80 _

theorem getD_31_clampIdeal32_and_60 (bs : Bytes) : ((clampIdeal32 bs).getD 31 0 &&& 0x60) = 0 := by
  rw [getD_31_clampIdeal32]
  exact clampIdealByte_and_60 _

@[expose] def idealLeafPrimitives : Primitives :=
  { testPrimitivesBase with
    x25519 := idealX25519
    x25519Base := clampIdeal32
    isCanonical := idealCanon
    sigPkGen := clampIdeal32
    sigSign := fun sk msg _rand =>
      let r := clampIdeal32 (xorBytes (clampIdeal32 msg) (clampIdeal32 sk))
      r ++ r
    scalarMul := fun a b => xorBytes (clampIdeal32 a) (clampIdeal32 b)
    scalarAdd := fun a b => xorBytes (clampIdeal32 a) (clampIdeal32 b)
    scalarFromBytesModOrder := clampIdeal32
    scalarFromWide := fun b => clampIdeal32 (b.take 32)
    montToEd := fun u s => if s == 0 && idealCanon u then some (toyEdOfBytes u) else none
    isTorsionFree := fun pt => idealCanon (bytesOfToyEd pt)
    edNeg := fun pt => toyEdOfBytes (clampIdeal32 (bytesOfToyEd pt))
    doubleScalarMulBasepoint := fun _h _a s => toyEdOfBytes (clampIdeal32 s)
    compress := fun pt => clampIdeal32 (bytesOfToyEd pt)
    kemKeyGen := fun seed => (fitBytes 1568 (seed.take 32), fitBytes 3168 seed)
    kemEncaps := fun _pk coins => let ss := fitBytes 32 coins; some (ss, ss ++ List.replicate 1536 0)
    kemDecaps := fun _sk ct => some (fitBytes 32 (ct.take 32))
    spqrInitSend := fun pqrKey coins => some (pqrKey, some (fitBytes 32 pqrKey), coins)
    spqrInitRecv := fun pqrKey _pqMsg => some (pqrKey, some (fitBytes 32 pqrKey))
    sha256Compress := fun st blk => fitBytes 32 (xorBytes (fitBytes 32 st) (fitBytes 32 blk))
    sha512Compress := fun st blk => fitBytes 64 (xorBytes (fitBytes 64 st) (fitBytes 64 blk))
    aesEncBlock := fun k blk => xorBytes (fitBytes 16 k) (fitBytes 16 blk)
    aesDecBlock := fun k blk => xorBytes (fitBytes 16 k) (fitBytes 16 blk)
    pow8 := clampIdeal32
    isValidDhTriple := fun x y z => clampIdeal32 z == idealX25519 x y }

/-- Ideal roundtrip primitives with composite KDF, AEAD, SHA-512, and XEdDSA fields tied to their
`Model` reference constructions over `idealLeafPrimitives`. -/
@[expose] def idealRoundtripPrimitives : Primitives :=
  let P1 : Primitives := { idealLeafPrimitives with
    sha512          := sha512Ref idealLeafPrimitives
    hkdfDerive96    := hkdfDerive96Ref idealLeafPrimitives
    rootCreateChain := rootCreateChainRef idealLeafPrimitives
    chainKdfSeed    := chainKdfSeedRef idealLeafPrimitives
    chainKdfNext    := chainKdfNextRef idealLeafPrimitives
    deriveMsgKeys   := deriveMsgKeysRef idealLeafPrimitives
    aeadEnc         := aes256CbcHmacEncRef idealLeafPrimitives
    aeadDec         := aes256CbcHmacDecRef idealLeafPrimitives }
  { P1 with sigVerify := xeddsaVerifyRef P1 }

theorem clampIdeal32_clamped31 (bs : Bytes) :
    clampIdeal32 ((clampIdeal32 bs).take 31 ++ [(clampIdeal32 bs).getD 31 0 &&& 0x7F]) =
      clampIdeal32 bs := by
  have h7f : (clampIdeal32 bs).getD 31 0 &&& 0x7F = (clampIdeal32 bs).getD 31 0 := by
    rw [getD_31_clampIdeal32]
    exact clampIdealByte_and_7f _
  have hclLen := clampIdeal32_length bs
  have hdrop31 : (clampIdeal32 bs).drop 31 = [(clampIdeal32 bs).getD 31 0] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
  rw [h7f, ← hdrop31, List.take_append_drop, clampIdeal32_idem]

private theorem xorBytes_cancel_left (a b : Bytes) (h : a.length = b.length) :
    xorBytes a (xorBytes a b) = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have hx : x ^^^ (x ^^^ y) = y := by
        rw [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      dsimp only [xorBytes]
      rw [List.zipWith_cons_cons, List.zipWith_cons_cons, hx]
      exact congrArg (y :: ·) (ih ys h)

theorem idealAesBlock_corr (k blk : Bytes) (_hk : k.length = 32) (hb : blk.length = 16) :
    idealRoundtripPrimitives.aesDecBlock k (idealRoundtripPrimitives.aesEncBlock k blk) = blk := by
  dsimp only [idealRoundtripPrimitives, idealLeafPrimitives]
  have h16k := fitBytes_length 16 k
  rw [fitBytes_of_length_eq hb,
    fitBytes_of_length_eq (bs := xorBytes (fitBytes 16 k) blk) (by rw [xorBytes_length, h16k, hb, Nat.min_self])]
  exact xorBytes_cancel_left (fitBytes 16 k) blk (by omega)

@[expose] def cwfMask (i : Nat) : UInt8 := if i = 0 then 0xF8 else if i = 31 then 0x3F else 0xFF
@[expose] def cwfFix (i : Nat) : UInt8 := if i = 0 then 0x01 else 0x00
@[expose] def cwfByte (i : Nat) (b : UInt8) : UInt8 := (b &&& cwfMask i) ||| cwfFix i

/-- Projects a byte string to 32 canonical bytes preserving RFC 7748 clamped bits (size-32 fibres
over uniform 32-byte inputs). -/
@[expose] def cwfC (bs : Bytes) : Bytes :=
  List.ofFn (fun i : Fin 32 => cwfByte i.val ((fitBytes 32 bs).getD i.val 0))

theorem cwfByte_cases (i : Nat) :
    (cwfMask i = 0xF8 ∧ cwfFix i = 0x01) ∨ (cwfMask i = 0x3F ∧ cwfFix i = 0) ∨
      (cwfMask i = 0xFF ∧ cwfFix i = 0) := by
  unfold cwfMask cwfFix; by_cases h0 : i = 0 <;> by_cases h31 : i = 31 <;> simp_all

theorem cwfByte_idem (i : Nat) (b : UInt8) : cwfByte i (cwfByte i b) = cwfByte i b := by
  unfold cwfByte; rcases cwfByte_cases i with ⟨hm, hf⟩ | ⟨hm, hf⟩ | ⟨hm, hf⟩ <;> rw [hm,
      hf] <;> revert b <;> decide

theorem cwfByte_mask (i : Nat) (b : UInt8) : cwfByte i b &&& cwfMask i = b &&& cwfMask i := by
  unfold cwfByte; rcases cwfByte_cases i with ⟨hm, hf⟩ | ⟨hm, hf⟩ | ⟨hm, hf⟩ <;> rw [hm,
      hf] <;> revert b <;> decide

theorem cwfByte_eq_iff (i : Nat) (a b : UInt8) :
    cwfByte i a = cwfByte i b ↔ a &&& cwfMask i = b &&& cwfMask i :=
  ⟨fun h => by rw [← cwfByte_mask i a, ← cwfByte_mask i b, h], fun h => by unfold cwfByte; rw [h]⟩

theorem cwfByte_xor_inj (i : Nat) (x p q : UInt8) (h : cwfByte i (x ^^^ p) = cwfByte i (x ^^^ q)) :
    cwfByte i p = cwfByte i q := by
  rw [cwfByte_eq_iff, uint8_and_xor, uint8_and_xor, UInt8.xor_right_inj] at h
  exact (cwfByte_eq_iff i p q).2 h

theorem cwfC_length (bs : Bytes) : (cwfC bs).length = 32 := by simp [cwfC]

theorem cwfC_getD (bs : Bytes) (i : Nat) (hi : i < 32) :
    (cwfC bs).getD i 0 = cwfByte i ((fitBytes 32 bs).getD i 0) := by
  simp only [cwfC, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

theorem bytes32_ext {a b : Bytes} (ha : a.length = 32) (hb : b.length = 32)
    (h : ∀ i, i < 32 → a.getD i 0 = b.getD i 0) : a = b := by
  refine List.ext_getElem (by omega) fun i h1 h2 => ?_
  simpa [List.getD_eq_getElem?_getD, h1, h2] using h i (by omega)

theorem cwfC_idem (bs : Bytes) : cwfC (cwfC bs) = cwfC bs :=
  bytes32_ext (cwfC_length _) (cwfC_length _) fun i hi => by
    rw [cwfC_getD _ i hi, fitBytes_of_length_eq (cwfC_length _), cwfC_getD _ i hi, cwfByte_idem]

theorem cwfC_ne_zero (bs : Bytes) : cwfC bs ≠ List.replicate 32 0 := by
  intro h
  have h0 := congrArg (fun xs : Bytes => xs.getD 0 0) h
  rw [cwfC_getD _ 0 (by omega)] at h0
  change cwfByte 0 _ = (0 : UInt8) at h0
  revert h0
  generalize (fitBytes 32 bs).getD 0 0 = b
  revert b
  unfold cwfByte cwfMask cwfFix
  decide

def cwfClampByte (i : Nat) (b : UInt8) : UInt8 :=
  if i = 0 then b &&& 0xF8 else if i = 31 then (b &&& 0x7F) ||| 0x40 else b

theorem clampScalar25519_getD (sk : Bytes) (i : Nat) (hi : i < 32) :
    (clampScalar25519 sk).getD i 0 = cwfClampByte i ((fitBytes 32 sk).getD i 0) := by
  have hs := fitBytes_length 32 sk
  change (clampScalar25519 sk).getD i 0 = _
  simp only [clampScalar25519, show fitBytesRef 32 sk = fitBytes 32 sk from rfl]
  generalize fitBytes 32 sk = s at hs ⊢
  interval_cases i <;> simp [cwfClampByte, List.getD_eq_getElem?_getD, hs]

theorem cwfByte_clampByte (i : Nat) (b : UInt8) : cwfByte i (cwfClampByte i b) = cwfByte i b := by
  unfold cwfByte cwfClampByte cwfMask cwfFix
  by_cases h0 : i = 0
  · simp only [h0, ↓reduceIte]
    revert b
    decide
  · by_cases h31 : i = 31
    · simp only [h31, ↓reduceIte]
      revert b
      decide
    · simp only [h0, h31, ↓reduceIte]

theorem cwfC_clamp (sk : Bytes) : cwfC (clampScalar25519 sk) = cwfC sk :=
  bytes32_ext (cwfC_length _) (cwfC_length _) fun i hi => by
    rw [cwfC_getD _ i hi, cwfC_getD _ i hi, fitBytes_of_length_eq (clampScalar25519_length sk),
      clampScalar25519_getD sk i hi, cwfByte_clampByte]

@[expose] def cwfX25519 (sk pk : Bytes) : Bytes := cwfC (xorBytes (cwfC sk) (cwfC pk))
@[expose] def cwfCanon (pk : Bytes) : Bool := pk.length == 32 && cwfC pk == pk

theorem cwfX25519_comm (a b : Bytes) : cwfX25519 a b = cwfX25519 b a := by
  unfold cwfX25519
  rw [xorBytes_comm]
theorem cwfX25519_idem_left (a pk : Bytes) : cwfX25519 (cwfC a) pk = cwfX25519 a pk := by
  unfold cwfX25519
  rw [cwfC_idem]
theorem cwfX25519_idem_right (a pk : Bytes) : cwfX25519 a (cwfC pk) = cwfX25519 a pk := by
  unfold cwfX25519
  rw [cwfC_idem]
theorem cwfCanon_cwfC (bs : Bytes) : cwfCanon (cwfC bs) = true := by simp [cwfCanon, cwfC_length, cwfC_idem]
theorem cwfCanon_spec {pk : Bytes} (h : cwfCanon pk = true) : pk.length = 32 ∧ cwfC pk = pk :=
    by simpa [cwfCanon] using h

theorem xorBytes_getD (a b : Bytes) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (xorBytes a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := by
  simp [xorBytes, List.getD_eq_getElem?_getD, ha, hb]

private theorem cwfX25519_getD (a b : Bytes) (i : Nat) (hi : i < 32) :
    (cwfX25519 a b).getD i 0 = cwfByte i ((cwfC a).getD i 0 ^^^ (cwfC b).getD i 0) := by
  unfold cwfX25519
  rw [cwfC_getD _ i hi, fitBytes_of_length_eq (by simp [cwfC_length]),
    xorBytes_getD _ _ i (by rw [cwfC_length]; exact hi) (by rw [cwfC_length]; exact hi)]

theorem cwfX25519_inj (a pk1 pk2 : Bytes) (h : cwfX25519 a pk1 = cwfX25519 a pk2) :
    cwfC pk1 = cwfC pk2 :=
  bytes32_ext (cwfC_length _) (cwfC_length _) fun i hi => by
    have hi' := congrArg (fun xs : Bytes => xs.getD i 0) h
    rw [cwfX25519_getD _ _ i hi, cwfX25519_getD _ _ i hi] at hi'
    have h1 := cwfByte_xor_inj i _ _ _ hi'
    rw [cwfC_getD pk1 i hi, cwfC_getD pk2 i hi, cwfByte_idem, cwfByte_idem] at h1
    rwa [cwfC_getD pk1 i hi, cwfC_getD pk2 i hi]

@[expose] def cwfZero : Bytes := List.replicate 32 0
@[expose] def cwfGood (p : Bytes) : Bool := p.length == 32 && p != cwfZero
@[expose] def cwfP8 (p : Bytes) : Bytes := if cwfGood p then cwfC p else cwfZero
@[expose] def cwfX (sk pk : Bytes) : Bytes := if cwfGood pk then cwfX25519 sk pk else cwfZero
@[expose] def cwfDh (x y : Bytes) : Bytes := if cwfGood x && cwfGood y then cwfX25519 x y else cwfZero

theorem cwfGood_cwfC (bs : Bytes) : cwfGood (cwfC bs) = true := by
  simpa [cwfGood, cwfC_length, cwfZero] using cwfC_ne_zero bs

theorem cwfGood_len {p : Bytes} (h : cwfGood p = true) : p.length = 32 := by
  simp only [cwfGood, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

theorem cwfP8_cwfC (bs : Bytes) : cwfP8 (cwfC bs) = cwfC bs := by simp [cwfP8, cwfGood_cwfC, cwfC_idem]
theorem cwfP8_bad {p : Bytes} (h : cwfGood p = false) : cwfP8 p = cwfZero := by simp [cwfP8, h]
theorem cwfP8_good {p : Bytes} (h : cwfGood p = true) : cwfP8 p = cwfC p := by simp [cwfP8, h]
theorem cwfGood_zero : cwfGood cwfZero = false := by simp [cwfGood]

theorem cwfP8_idem (p : Bytes) : cwfP8 (cwfP8 p) = cwfP8 p := by
  cases h : cwfGood p
  · rw [cwfP8_bad h, cwfP8_bad cwfGood_zero]
  · rw [cwfP8_good h, cwfP8_cwfC]

theorem cwfP8_length (p : Bytes) : (cwfP8 p).length = 32 := by
  unfold cwfP8; split <;> simp [cwfC_length, cwfZero]

theorem cwfGood_of_P8_eq {p q : Bytes} (h : cwfP8 p = cwfP8 q) : cwfGood p = cwfGood q := by
  cases hp : cwfGood p <;> cases hq : cwfGood q <;> try rfl
  · rw [cwfP8_bad hp, cwfP8_good hq] at h
    exact absurd h.symm (cwfC_ne_zero _)
  · rw [cwfP8_good hp, cwfP8_bad hq] at h
    exact absurd h (cwfC_ne_zero _)

theorem cwfX_ne_zero_of_good {sk pk : Bytes} (h : cwfGood pk = true) : cwfX sk pk ≠ cwfZero := by
  simp only [cwfX, h, ite_true, cwfX25519]
  exact cwfC_ne_zero _

theorem cwfX_cwfC (sk bs : Bytes) : cwfX sk (cwfC bs) = cwfX25519 sk bs := by
  simp [cwfX, cwfGood_cwfC, cwfX25519_idem_right]

theorem cwfX_pow8_congr (a pk1 pk2 : Bytes) (h : cwfP8 pk1 = cwfP8 pk2) : cwfX a pk1 = cwfX a pk2 := by
  have hg := cwfGood_of_P8_eq h
  unfold cwfX
  cases hp : cwfGood pk1
  · rw [← hg, hp]
    rfl
  · simp only [← hg, hp, ↓reduceIte]
    rw [cwfP8_good hp, cwfP8_good (hg ▸ hp)] at h
    rw [← cwfX25519_idem_right a pk1, h, cwfX25519_idem_right]

theorem cwfX_inj (a pk1 pk2 : Bytes) (h : cwfX a pk1 = cwfX a pk2) : cwfP8 pk1 = cwfP8 pk2 := by
  cases h1 : cwfGood pk1 <;> cases h2 : cwfGood pk2
  · rw [cwfP8_bad h1, cwfP8_bad h2]
  · exact absurd (h.symm.trans (by simp [cwfX, h1])) (cwfX_ne_zero_of_good h2)
  · exact absurd (h.trans (by simp [cwfX, h2])) (cwfX_ne_zero_of_good h1)
  · rw [cwfP8_good h1, cwfP8_good h2]
    simp only [cwfX, h1, h2, ite_true] at h
    exact cwfX25519_inj a pk1 pk2 h

theorem cwfX_length (sk pk : Bytes) : (cwfX sk pk).length = 32 := by
  unfold cwfX cwfX25519; split <;> simp [cwfC_length, cwfZero]

theorem cwfX_zero_iff (sk pk : Bytes) : cwfX sk pk = List.replicate 32 0 ↔ cwfGood pk = false := by
  cases h : cwfGood pk
  · simp [cwfX, h, cwfZero]
  · simpa [cwfZero] using cwfX_ne_zero_of_good (sk := sk) h

theorem cwfDh_cwfC_left (a pk : Bytes) : cwfDh (cwfC a) pk = cwfX a pk := by
  unfold cwfDh cwfX; cases cwfGood pk <;> simp [cwfGood_cwfC, cwfX25519_idem_left]

theorem cwfDh_comm (x y : Bytes) : cwfDh x y = cwfDh y x := by
  unfold cwfDh
  rw [Bool.and_comm, cwfX25519_comm]

@[expose] def cwfLeafPrimitives : Primitives :=
  { idealLeafPrimitives with
    x25519 := cwfX
    x25519Base := cwfC
    isCanonical := cwfCanon
    sigPkGen := cwfC
    montToEd := fun u s => if s == 0 && cwfCanon u then some (toyEdOfBytes u) else none
    isTorsionFree := fun pt => cwfCanon (bytesOfToyEd pt)
    kemEncaps := fun pk coins =>
      if pk.length == kyberPkLen then let ss := fitBytes 32 coins; some (ss, ss ++ List.replicate 1536 0) else none
    kemDecaps := fun _sk ct =>
      if ct.length == kyberCtLen then some (fitBytes 32 (ct.take 32)) else none
    pow8 := cwfP8
    isValidDhTriple := fun x y z => cwfGood x && cwfGood y && cwfP8 z == cwfP8 (cwfDh x y) }

/-- Concrete `CryptoWellFormedPrimitives` witness over `cwfLeafPrimitives`. -/
@[expose] def cwfPrimitives : Primitives :=
  let P1 : Primitives := { cwfLeafPrimitives with
    sha512          := sha512Ref cwfLeafPrimitives
    hkdfDerive96    := hkdfDerive96Ref cwfLeafPrimitives
    rootCreateChain := rootCreateChainRef cwfLeafPrimitives
    chainKdfSeed    := chainKdfSeedRef cwfLeafPrimitives
    chainKdfNext    := chainKdfNextRef cwfLeafPrimitives
    deriveMsgKeys   := deriveMsgKeysRef cwfLeafPrimitives
    aeadEnc         := aes256CbcHmacEncRef cwfLeafPrimitives
    aeadDec         := aes256CbcHmacDecRef cwfLeafPrimitives }
  { P1 with sigVerify := xeddsaVerifyRef P1 }

theorem cwfC_and_80 (bs : Bytes) : ((cwfC bs).getD 31 0 &&& 0x80) = 0 := by
  rw [cwfC_getD _ 31 (by omega)]
  generalize (fitBytes 32 bs).getD 31 0 = b
  revert b
  unfold cwfByte cwfMask cwfFix
  decide

theorem cwfC_scalarIsInRange (bs : Bytes) : scalarIsInRange (cwfC bs) = true := by
  have h31 : (cwfC bs).getD 31 0 &&& 0x7F ≠ 0x7F := by
    rw [cwfC_getD _ 31 (by omega)]
    generalize (fitBytes 32 bs).getD 31 0 = b
    revert b
    unfold cwfByte cwfMask cwfFix
    decide
  unfold scalarIsInRange
  rw [cwfC_and_80, beq_eq_false_iff_ne.2 h31]
  simp

theorem cwfPrimitives_isCanonical_eq_isCanonicalRef (pk : Bytes) :
    cwfPrimitives.isCanonical pk = isCanonicalRef cwfPrimitives pk := by
  dsimp only [cwfPrimitives, cwfLeafPrimitives, isCanonicalRef]
  by_cases hc : cwfCanon pk = true
  · obtain ⟨hlen, hfix⟩ := cwfCanon_spec hc
    simp only [hc, hlen, show pk.getD 31 0 &&& 0x80 = 0 by rw [← hfix]; exact cwfC_and_80 pk,
      show scalarIsInRange pk = true by rw [← hfix]; exact cwfC_scalarIsInRange pk,
      show bytesOfToyEd (toyEdOfBytes pk) = pk by rw [bytesOfToyEd_toyEdOfBytes, fitBytes_of_length_eq hlen],
      beq_self_eq_true, Bool.and_self, ↓reduceIte]
  · simp [Bool.eq_false_iff.mpr hc]

theorem cwfPrimitives_sig_corr (sk msg r : Bytes) :
    cwfPrimitives.sigVerify (cwfPrimitives.sigPkGen sk) msg (cwfPrimitives.sigSign sk msg r) = true := by
  dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives, xeddsaVerifyRef]
  set capR := clampIdeal32 (xorBytes (clampIdeal32 msg) (clampIdeal32 sk))
  have hcapR_len : capR.length = 32 := clampIdeal32_length _
  have hget63 : (capR ++ capR).getD 63 0 = capR.getD 31 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD, hcapR_len]
  have hcond1 : ((cwfC sk).length == 32 && (capR ++ capR).length == 64 &&
      ((capR ++ capR).getD 63 0 &&& 0x60 == 0)) = true := by
    rw [cwfC_length, List.length_append, hcapR_len, hget63, getD_31_clampIdeal32_and_60]
    decide
  have hcond2 : (((capR ++ capR).getD 63 0 &&& 0x80) >>> 7 == 0 && cwfCanon (cwfC sk)) = true := by
    rw [hget63, getD_31_clampIdeal32_and_80, cwfCanon_cwfC]
    decide
  have hcapR_clamped : clampIdeal32 (capR.take 31 ++ [capR.getD 31 0 &&& 0x7F]) = capR :=
    clampIdeal32_clamped31 _
  have hcapR_idem : clampIdeal32 capR = capR := clampIdeal32_idem _
  rw [hcond1, hcond2]
  simp only [↓reduceIte, List.take_left' hcapR_len, List.drop_left' hcapR_len,
    bytesOfToyEd_toyEdOfBytes, hcapR_clamped, fitBytes_of_length_eq hcapR_len, hcapR_idem, beq_self_eq_true]

theorem cwfPrimitives_onCurveKey_iff (pk : Bytes) :
    onCurveKey cwfPrimitives pk ↔ cwfGood pk = true := by
  show (cwfCanon pk = true ∨ ∃ e, e.length = 32 ∧ cwfP8 pk = cwfP8 (cwfC e)) ↔ cwfGood pk = true
  refine ⟨fun h => h.elim (fun hc => by rw [← (cwfCanon_spec hc).2]; exact cwfGood_cwfC pk)
      (fun ⟨e, _, hpow⟩ => by rw [cwfGood_of_P8_eq hpow]; exact cwfGood_cwfC e),
    fun hg => Or.inr ⟨cwfC pk, cwfC_length pk, by rw [cwfP8_good hg, cwfP8_cwfC, cwfC_idem]⟩⟩

theorem cwfPrimitives_onPrimeSubgroupKey_iff (pk : Bytes) :
    onPrimeSubgroupKey cwfPrimitives pk ↔ cwfGood pk = true := by
  unfold onPrimeSubgroupKey
  rw [cwfPrimitives_onCurveKey_iff]
  refine ⟨fun h => h.elim id fun ⟨_, hcan⟩ => ?_, Or.inl⟩
  cases h : cwfGood pk
  · change cwfCanon (cwfP8 pk) = true at hcan
    rw [cwfP8_bad h] at hcan
    exact absurd (cwfCanon_spec hcan).2 (cwfC_ne_zero _)
  · rfl

private theorem cwfByte_xor_zero_left (i : Nat) (b : UInt8) :
    cwfByte i (cwfByte i 0 ^^^ cwfByte i b) = cwfByte i b := by
  rw [cwfByte_eq_iff, uint8_and_xor, cwfByte_mask, cwfByte_mask]
  have h0 : (0 : UInt8) &&& cwfMask i = 0 := by
    rcases cwfByte_cases i with ⟨hm, _⟩ | ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] <;> decide
  rw [h0]
  exact (by decide : ∀ x : UInt8, (0 : UInt8) ^^^ x = x) _

private theorem cwfByte_xor_assoc (i : Nat) (a b c : UInt8) :
    cwfByte i (cwfByte i a ^^^ cwfByte i (cwfByte i b ^^^ cwfByte i c)) =
      cwfByte i (cwfByte i (cwfByte i a ^^^ cwfByte i b) ^^^ cwfByte i c) := by
  simp only [cwfByte_eq_iff, uint8_and_xor, cwfByte_mask, UInt8.xor_assoc]

private theorem cwfX25519_zero_left (x : Bytes) : cwfX25519 (List.replicate 32 0) x = cwfC x :=
  bytes32_ext (cwfC_length _) (cwfC_length _) fun i hi => by
    rw [cwfX25519_getD _ _ i hi, cwfC_getD _ i hi, cwfC_getD _ i hi, fitBytes_of_length_eq (by simp)]
    rw [show (List.replicate 32 (0 : UInt8)).getD i 0 = 0 by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left_iff.2 (fun h => absurd hi h)]
      rfl]
    exact cwfByte_xor_zero_left i _

private theorem cwfX25519_assoc (a b c : Bytes) :
    cwfX25519 a (cwfX25519 b c) = cwfX25519 (cwfX25519 a b) c :=
  bytes32_ext (cwfC_length _) (cwfC_length _) fun i hi => by
    rw [cwfX25519_getD _ _ i hi, cwfX25519_getD _ _ i hi, show cwfC (cwfX25519 b c) =
        cwfX25519 b c from cwfC_idem _,
      show cwfC (cwfX25519 a b) = cwfX25519 a b from cwfC_idem _, cwfX25519_getD _ _ i hi, cwfX25519_getD _ _ i hi,
      cwfC_getD a i hi, cwfC_getD b i hi, cwfC_getD c i hi]
    exact cwfByte_xor_assoc i _ _ _

theorem cwfPrimitives_isValidDhTriple_ref (X Y Z : Bytes) :
    cwfPrimitives.isValidDhTriple X Y Z = true ↔ isValidDhTripleRef cwfPrimitives X Y Z := by
  unfold isValidDhTripleRef dhTripleBranch
  rw [cwfPrimitives_onPrimeSubgroupKey_iff, cwfPrimitives_onPrimeSubgroupKey_iff]
  show (cwfGood X && cwfGood Y && cwfP8 Z == cwfP8 (cwfDh X Y)) = true ↔
    cwfGood X = true ∧ cwfGood Y = true ∧
      (((∃ a, X = cwfC a ∧ cwfP8 Z = cwfP8 (cwfX a Y)) ∨
        (∃ a b, a.length = 32 ∧ b.length = 32 ∧ cwfX a X = cwfC b ∧ cwfX a (cwfP8 Z) = cwfX b Y)) ∨
       ((∃ b, Y = cwfC b ∧ cwfP8 Z = cwfP8 (cwfX b X)) ∨
        (∃ a b, a.length = 32 ∧ b.length = 32 ∧ cwfX a Y = cwfC b ∧ cwfX a (cwfP8 Z) = cwfX b X)))
  simp only [Bool.and_eq_true, beq_iff_eq]
  have hBr (U V : Bytes) (hgU : cwfGood U = true) (hgV : cwfGood V = true) :
      ((∃ a, U = cwfC a ∧ cwfP8 Z = cwfP8 (cwfX a V)) ∨
        (∃ a b, a.length = 32 ∧ b.length = 32 ∧ cwfX a U = cwfC b ∧ cwfX a (cwfP8 Z) = cwfX b V)) →
      cwfP8 Z = cwfP8 (cwfDh U V) := by
    rintro (⟨a, rfl, hZ⟩ | ⟨a, b, _, _, h1, h2⟩)
    · rwa [cwfDh_cwfC_left]
    · have h1' : cwfX25519 a U = cwfC b := by simpa [cwfX, hgU] using h1
      have hdh_eq : cwfX b V = cwfX a (cwfDh U V) := by
        simp only [cwfX, hgV, cwfDh, hgU, Bool.and_self, ↓reduceIte,
            show cwfGood (cwfX25519 U V) = true from cwfGood_cwfC _]
        rw [← cwfX25519_idem_left b V, ← h1', ← cwfX25519_assoc]
      rw [hdh_eq] at h2
      simpa [cwfP8_idem] using cwfX_inj a (cwfP8 Z) (cwfDh U V) h2
  refine ⟨fun ⟨⟨hgX, hgY⟩, hZ⟩ =>
      ⟨hgX, hgY, Or.inl (Or.inr ⟨List.replicate 32 0, cwfC X, by simp, cwfC_length X, ?_, ?_⟩)⟩,
    fun ⟨hgX, hgY, h⟩ =>
        ⟨⟨hgX, hgY⟩, h.elim (hBr X Y hgX hgY) (fun hR => by rw [cwfDh_comm]; exact hBr Y X hgY hgX hR)⟩⟩
  · simp only [cwfX, hgX, ↓reduceIte, cwfX25519_zero_left, cwfC_idem]
  · have hgDh : cwfGood (cwfDh X Y) = true := by simp [cwfDh, hgX, hgY, cwfGood_cwfC, cwfX25519]
    rw [hZ, cwfP8_good hgDh]
    simp only [cwfX, cwfGood_cwfC, hgY, ↓reduceIte, cwfX25519_zero_left, cwfC_idem, cwfDh, hgX, Bool.and_self,
      cwfX25519_idem_left]
    exact cwfC_idem _

theorem cwfPrimitives_wellFormed : WellFormedPrimitives cwfPrimitives where
  isValidDhTriple_eq_ref := cwfPrimitives_isValidDhTriple_ref
  x25519_comm := fun a b => by show cwfX a (cwfC b) = cwfX b (cwfC a); rw [cwfX_cwfC, cwfX_cwfC, cwfX25519_comm]
  canon_base := cwfCanon_cwfC
  canon_x25519 := fun a pk _ h => by
    change cwfCanon pk = true at h
    show cwfCanon (cwfX a pk) = true
    rw [← (cwfCanon_spec h).2, cwfX_cwfC]
    exact cwfCanon_cwfC _
  sigPkGen_eq_x25519Base := rfl
  pow8_idemp := cwfP8_idem
  pow8_x25519_comm := fun a b => by
    show cwfP8 (cwfX a (cwfC b)) = cwfP8 (cwfX b (cwfC a))
    rw [cwfX_cwfC, cwfX_cwfC, cwfX25519_comm]
  ddh_consistent := fun a b z => by
    show (cwfGood (cwfC a) && cwfGood (cwfC b) && cwfP8 z == cwfP8 (cwfDh (cwfC a) (cwfC b))) = true ↔
      cwfP8 z = cwfP8 (cwfX a (cwfC b))
    simp only [cwfGood_cwfC, cwfDh_cwfC_left, Bool.true_and, beq_iff_eq]
  ddh_consistent_left := fun a pk z hon => by
    have hg := (cwfPrimitives_onCurveKey_iff pk).mp hon
    show (cwfGood (cwfC a) && cwfGood pk && cwfP8 z == cwfP8 (cwfDh (cwfC a) pk)) = true ↔ cwfP8 z =
        cwfP8 (cwfX a pk)
    simp only [cwfGood_cwfC, hg, cwfDh_cwfC_left, Bool.true_and, beq_iff_eq]
  x25519_congr_of_base_eq := fun a1 a2 pk _ _ _ h => by
    change cwfC a1 = cwfC a2 at h
    show cwfX a1 pk = cwfX a2 pk
    unfold cwfX cwfX25519
    rw [h]
  ddh_symm := fun pk1 pk2 z => by
    show (cwfGood pk1 && cwfGood pk2 && cwfP8 z == cwfP8 (cwfDh pk1 pk2)) =
      (cwfGood pk2 && cwfGood pk1 && cwfP8 z == cwfP8 (cwfDh pk2 pk1))
    rw [Bool.and_comm (cwfGood pk1) (cwfGood pk2), cwfDh_comm]
  x25519_pow8_congr := fun a pk1 pk2 _ _ h => cwfX_pow8_congr a pk1 pk2 h
  canon_pow8_inj := fun pk1 pk2 h1 h2 hpow => by
    change cwfCanon pk1 = true at h1
    change cwfCanon pk2 = true at h2
    change cwfP8 pk1 = cwfP8 pk2 at hpow
    rw [← (cwfCanon_spec h1).2, cwfP8_cwfC, ← (cwfCanon_spec h2).2, cwfP8_cwfC] at hpow
    rwa [← (cwfCanon_spec h1).2, ← (cwfCanon_spec h2).2]
  x25519_len := cwfX_length
  x25519Base_len := cwfC_length
  pow8_len := cwfP8_length
  sha512_len := sha512Ref_length cwfLeafPrimitives
  scalarMul_len := fun _ _ => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives]
    rw [xorBytes_length, clampIdeal32_length, clampIdeal32_length]
    rfl
  scalarAdd_len := fun _ _ => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives]
    rw [xorBytes_length, clampIdeal32_length, clampIdeal32_length]
    rfl
  scalarFromBytesModOrder_len := clampIdeal32_length
  scalarFromWide_len := fun b => clampIdeal32_length (b.take 32)
  compress_len := fun pt => clampIdeal32_length (bytesOfToyEd pt)
  sigVerify_eq_xeddsaVerifyRef := fun _ _ _ => rfl
  isCanonical_eq_isCanonicalRef := cwfPrimitives_isCanonical_eq_isCanonicalRef
  kemKeyGen_valid := fun seed => ⟨fitBytes_length 1568 (seed.take 32), fitBytes_length 3168 seed⟩
  kemEncaps_len := fun _ r _ _ hEnc => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives] at hEnc
    split at hEnc
    · rcases Option.some.inj hEnc with ⟨rfl, rfl⟩
      exact ⟨fitBytes_length 32 r, by rw [List.length_append, fitBytes_length, List.length_replicate]⟩
    · contradiction
  kemDecaps_len := fun _ ct _ hDec => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives] at hDec
    split at hDec
    · cases Option.some.inj hDec
      exact fitBytes_length 32 (ct.take 32)
    · contradiction
  spqrInitSend_some := fun _ _ => rfl
  aead_corr := fun mk ad pt =>
    aes256CbcHmac_roundtrip cwfPrimitives
      (fun _ _ => by dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives]; rw [xorBytes_length, fitBytes_length, fitBytes_length]; rfl)
      idealAesBlock_corr mk ad pt
  kem_corr := fun seed r _ _ hEnc => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives] at hEnc ⊢
    rw [show ((fitBytes 1568 (seed.take 32)).length == kyberPkLen) = true by simp [kyberPkLen]] at hEnc
    simp only [↓reduceIte] at hEnc
    rcases Option.some.inj hEnc with ⟨rfl, rfl⟩
    have hct : ((fitBytes 32 r ++ List.replicate 1536 0).length == kyberCtLen) = true := by
      rw [List.length_append, fitBytes_length, List.length_replicate]
      rfl
    simp only [hct, ↓reduceIte, List.take_left' (fitBytes_length 32 r),
        fitBytes_of_length_eq (fitBytes_length 32 r)]
  sig_corr := cwfPrimitives_sig_corr
  spqr_corr := fun pqrKey _ _ _ _ hSend => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives] at hSend ⊢
    rcases Option.some.inj hSend with ⟨rfl, rfl, rfl⟩
    exact ⟨pqrKey, rfl⟩
  spqrInitRecv_salt_len := fun _ _ _ _ hRecv => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives] at hRecv
    rcases Option.some.inj hRecv with ⟨rfl, rfl⟩
    simp
  sha256Compress_len := fun _ _ => fitBytes_length 32 _
  sha512Compress_len := fun _ _ => fitBytes_length 64 _
  aesEncBlock_len := fun _ _ => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives]
    rw [xorBytes_length, fitBytes_length, fitBytes_length]
    rfl
  aesDecBlock_len := fun _ _ => by
    dsimp only [cwfPrimitives, cwfLeafPrimitives, idealLeafPrimitives]
    rw [xorBytes_length, fitBytes_length, fitBytes_length]
    rfl
  aesBlock_corr := idealAesBlock_corr
  sha512_eq_ref := fun _ => rfl
  hkdfDerive96_eq_ref := fun _ => rfl
  rootCreateChain_eq_ref := fun _ _ => rfl
  chainKdfSeed_eq_ref := fun _ => rfl
  chainKdfNext_eq_ref := fun _ => rfl
  deriveMsgKeys_eq_ref := fun _ _ => rfl
  aeadEnc_eq_ref := fun _ _ _ => rfl
  aeadDec_eq_ref := fun _ _ _ => rfl
  x25519_clamp :=
      fun sk pk => by show cwfX (clampScalar25519 sk) pk = cwfX sk pk; unfold cwfX cwfX25519; rw [cwfC_clamp]
  x25519Base_clamp := cwfC_clamp
  x25519_base_ne_zero := fun _ _ _ _ => cwfX_ne_zero_of_good (cwfGood_cwfC _)
  x25519_zero_iff := fun a1 a2 pk _ _ _ => by
    show cwfX a1 pk = List.replicate 32 0 ↔ cwfX a2 pk = List.replicate 32 0
    rw [cwfX_zero_iff, cwfX_zero_iff]
  kemDecaps_isSome := fun _ _ _ hct => by dsimp only [cwfPrimitives, cwfLeafPrimitives]; simp [hct, kyberCtLen]
  kemEncaps_isSome := fun _ _ hpk _ => by dsimp only [cwfPrimitives, cwfLeafPrimitives]; simp [hpk, kyberPkLen]

theorem word256ToBytes_length (w : BitVec 256) : (word256ToBytes w).length = 32 := by simp [word256ToBytes]

theorem word256ToBytes_getD (w : BitVec 256) (i : Nat) (hi : i < 32) :
    (word256ToBytes w).getD i 0 = UInt8.ofNat ((w.toNat >>> (8 * i)) % 256) := by
  simp only [word256ToBytes, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

theorem word_byte_testBit (n i k : Nat) (hk : k < 8) :
    (UInt8.ofNat ((n >>> (8 * i)) % 256)).toNat.testBit k = n.testBit (8 * i + k) := by
  rw [show (UInt8.ofNat ((n >>> (8 * i)) % 256)).toNat = (n >>> (8 * i)) % 2 ^ 8 by simp,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [hk]

theorem cwfMask_testBit (j : Nat) (h1 : 3 ≤ j) (h2 : j < 254) :
    (cwfMask (j / 8)).toNat.testBit (j % 8) = true :=
  (by decide : ∀ j : Fin 254, 3 ≤ j.val → (cwfMask (j.val / 8)).toNat.testBit (j.val % 8) = true) ⟨j, h2⟩ h1

theorem cwfC_word_testBit (w w' : BitVec 256)
    (h : cwfC (word256ToBytes w) = cwfC (word256ToBytes w')) (j : Nat) (h1 : 3 ≤ j) (h2 : j < 254) :
    w.toNat.testBit j = w'.toNat.testBit j := by
  have hi : j / 8 < 32 := by omega
  have hb := congrArg (fun l => l.getD (j / 8) 0) h
  simp only [cwfC_getD _ _ hi, fitBytes_of_length_eq (word256ToBytes_length _), word256ToBytes_getD _ _ hi] at hb
  have hb2 := congrArg (fun x : UInt8 => x.toNat.testBit (j % 8)) ((cwfByte_eq_iff _ _ _).1 hb)
  simpa only [UInt8.toNat_and, Nat.testBit_and, cwfMask_testBit j h1 h2, Bool.and_true,
    word_byte_testBit _ _ _ (Nat.mod_lt _ (by decide : 8 > 0)), Nat.div_add_mod j 8] using hb2

theorem cwfC_word_eq (w w' : BitVec 256)
    (h : cwfC (word256ToBytes w) = cwfC (word256ToBytes w'))
    (hlo : w.toNat % 8 = w'.toNat % 8) (hhi : w.toNat / 2 ^ 254 = w'.toNat / 2 ^ 254) : w = w' := by
  refine BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj1 : j < 3
  · simpa only [show (8 : Nat) = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, hj1, decide_true, Bool.true_and] using
      congrArg (fun n => n.testBit j) hlo
  by_cases hj2 : j < 254
  · exact cwfC_word_testBit w w' h j (by omega) hj2
  by_cases hj3 : j < 256
  · simpa only [Nat.testBit_div_two_pow, show j - 254 + 254 = j by omega] using
      congrArg (fun n => n.testBit (j - 254)) hhi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le w'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem uniform256_probEvent_le (p : BitVec 256 → Prop) [DecidablePred p] (k : Nat)
    (hk : (Finset.univ.filter p).card ≤ k) :
    (𝒟[$ᵗ BitVec 256] {w | p w}).toReal ≤ (k : ℝ) / 2 ^ 256 := by
  rw [← prEvent_eq_evalDist_of_discrete, SampleableType.prEvent_uniformSample,
    show (Fintype.card (BitVec 256) : ENNReal) = 2 ^ 256 by simp only [Fintype.card_bitVec]; norm_num,
    ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  gcongr

theorem uniform256_map_bool_le (f : BitVec 256 → Bool) (k : Nat)
    (hk : (Finset.univ.filter (fun w => f w = true)).card ≤ k) :
    (𝒟[f <$> ($ᵗ BitVec 256)] {true}).toReal ≤ (k : ℝ) / 2 ^ 256 := by
  rw [evalDist_map_apply_of_discrete _ _ (measurableSet_singleton true)]
  exact uniform256_probEvent_le (fun w => f w = true) k hk

theorem word256ToBytes_inj (w w' : BitVec 256) (h : word256ToBytes w = word256ToBytes w') : w = w' := by
  refine BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < 256
  · have hb := congrArg (fun l => (l.getD (j / 8) 0).toNat.testBit (j % 8)) h
    simpa only [word256ToBytes_getD _ _ (by omega : j / 8 < 32),
      word_byte_testBit _ _ _ (Nat.mod_lt _ (by decide : 8 > 0)), Nat.div_add_mod j 8] using hb
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le w'.isLt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem cwfPrimitives_kemKeyGen_fst (seed : Bytes) :
    (cwfPrimitives.kemKeyGen seed).1 = fitBytes 1568 (seed.take 32) := rfl

theorem fitBytes_kem_take32 (x y : Bytes) (hx : x.length = 32) :
    (fitBytes 1568 ((x ++ y).take 32)).take 32 = x := by
  rw [List.take_left' hx, fitBytes, List.take_append_of_le_length (by simp; omega), List.take_take,
    show min 32 1568 = 32 from rfl, List.take_of_length_le (by omega)]

theorem cwfPrimitives_kem_coll_bound (targetPk : Bytes) :
    (𝒟[do let (pk, _) ← sampleKemKeyGen cwfPrimitives; pure (pk == targetPk)] {true}).toReal
      ≤ 1 / (2 : ℝ) ^ 255 := by
  simp only [sampleKemKeyGen, sampleRandom64, sampleBytes32, bind_assoc, pure_bind, bind_map_left]
  have hle :
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w => do
          let x_1 ← word256ToBytes <$> ($ᵗ BitVec 256)
          pure ((cwfPrimitives.kemKeyGen (word256ToBytes w ++ x_1)).1 == targetPk)] {true} ≤
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun w =>
          (pure (decide (word256ToBytes w = targetPk.take 32)) : ProbComp Bool)] {true} := by
    refine evalDist_bind_apply_mono_of_discrete _ _ _ (measurableSet_singleton true) fun w => ?_
    by_cases hw : word256ToBytes w = targetPk.take 32
    · exact (evalDist_apply_le_one _ _).trans (by simp [hw])
    · have hf : ∀ y, ((cwfPrimitives.kemKeyGen (word256ToBytes w ++ y)).1 == targetPk) = false := fun y => by
        rw [cwfPrimitives_kemKeyGen_fst, beq_eq_false_iff_ne]
        exact fun heq => hw (by rw [← heq, fitBytes_kem_take32 _ y (word256ToBytes_length w)])
      simp [hf]
  refine (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (evalDist_apply_le_one _ _)) hle).trans ?_
  rw [bind_pure_comp, evalDist_map_apply_of_discrete _ _ (measurableSet_singleton true),
    show (fun w => decide (word256ToBytes w = targetPk.take 32)) ⁻¹' {true} =
      {w | word256ToBytes w = targetPk.take 32} by ext w; simp]
  refine (uniform256_probEvent_le (fun w => word256ToBytes w = targetPk.take 32) 1 ?_).trans (by norm_num)
  refine Finset.card_le_one.mpr fun a ha b hb => word256ToBytes_inj a b ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact ha.trans hb.symm

end SpecTests.SignalPqxdh
