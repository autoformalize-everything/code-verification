/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Specifications.Assumptions.KemCorrect
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Computational.Proofs.ReductionDsl.Spec.SortCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim  -- proof-setup: allow-public-import

/-!
# Word-length bounds on the PQXDH primitive answers (`PqPrimAnsBound`)
-/

public section

set_option autoImplicit false

open MainSecurity (BitCodec wordsFor wordBits)
open ReductionDsl (Ty SigCodec PB PTag pqAtomicSig pqPrimIface pqSigAndDdhIface)
open SignalPqxdh (Primitives Bytes primSpec)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primVal)

namespace Computational.Proofs.WordRAM.Form1.PqPrimAnsBound

theorem bytes_encode_length : ∀ l : List UInt8,
    (@BitCodec.encode _ (MainSecurity.instBitCodecList (α := UInt8)) l).length = 9 * l.length + 1
  | [] => by simp [BitCodec.encode, MainSecurity.instBitCodecList.encodeList]
  | _ :: l => by
    have ih := bytes_encode_length l
    simp only [BitCodec.encode, MainSecurity.instBitCodecList.encodeList,
      List.length_cons, List.length_append, List.length_ofFn] at ih ⊢; omega

theorem wordCodec_length {w : Nat} (hw : 0 < w) (t : Ty pqAtomicSig) (v : t.denote) :
    (@BitCodec.encode _ (t.wordCodec w) v).length = (t.wordEnc w v).length * w := by
  change ((t.wordEnc (max w 1) v).flatMap (wordBits (max w 1))).length = _
  rw [Nat.max_eq_left hw, List.length_flatMap]
  simp [Computational.Proofs.WordRAM.DslWordCodecProofs.wordBits_length]

theorem pb_bits_le {w : Nat} (hw : 0 < w) (k : ℕ+) (l : (PB (ℓ := 0) (Pt := Empty) k).denote)
    (B : Nat) (hl : List.length (α := UInt8) l ≤ B) :
    ((PB (ℓ := 0) (Pt := Empty) k).wordEnc w l).length * w ≤ 2 * w + 9 * B := by
  have h : ((SigCodec.codec (S := pqAtomicSig) (.pbytes k)).encode l).length =
      9 * List.length (α := UInt8) l + 1 := bytes_encode_length l
  have hlen : ((PB (ℓ := 0) (Pt := Empty) k).wordEnc w l).length =
      1 + wordsFor w (9 * List.length (α := UInt8) l + 1) := by
    simp only [Ty.wordEnc, List.length_cons,
      Computational.Proofs.WordRAM.DslWordCodecProofs.packBits_length hw, h]; omega
  have hwf : wordsFor w (9 * List.length (α := UInt8) l + 1) * w + 1 ≤
      (9 * List.length (α := UInt8) l + 1) + w := by
    unfold wordsFor; split_ifs; · omega
    have := Nat.div_mul_le_self ((9 * List.length (α := UInt8) l + 1) + w - 1) w; omega
  rw [hlen, Nat.add_mul, Nat.one_mul]; omega

@[expose] def CodShort : (g : PTag) → (PTag.cod (ℓ := 0) (Pt := Empty) g).denote → Prop
  | .x25519, v | .x25519Base, v | .pow8, v | .sigPkGen, v => List.length (α := UInt8) v ≤ 32
  | .isCanonical, _ | .sigVerify _, _ => True
  | .sigSign _, v => List.length (α := UInt8) v ≤ 64
  | .kemKeyGen, v => List.length (α := UInt8) v.1 ≤ 1568 ∧ List.length (α := UInt8) v.2 ≤ 3168
  | .kemEncaps, v => ∀ p : Bytes × Bytes, v = some p → p.1.length ≤ 32 ∧ p.2.length ≤ 1568
  | .kemDecaps, v => ∀ s : Bytes, v = some s → s.length ≤ 32
  | .hkdfDerive96 _, v =>
      List.length (α := UInt8) v.1 ≤ 32 ∧ List.length (α := UInt8) v.2.1 ≤ 32 ∧
        List.length (α := UInt8) v.2.2 ≤ 32

@[expose] def primCap (w : Nat) : PTag → Nat
  | .x25519 | .x25519Base | .pow8 | .sigPkGen => 2 * w + 288
  | .isCanonical | .sigVerify _ => w
  | .sigSign _ => 2 * w + 576
  | .kemKeyGen => 4 * w + 42624
  | .kemEncaps => 5 * w + 14400
  | .kemDecaps => 3 * w + 288
  | .hkdfDerive96 _ => 6 * w + 864

private theorem encode_le_primCap {w : Nat} (hw : 0 < w) (g : PTag)
    (v : (PTag.cod (ℓ := 0) (Pt := Empty) g).denote) (hv : CodShort g v) :
    (@BitCodec.encode _ ((pqPrimIface.cod g).wordCodec w) v).length ≤ primCap w g := by
  rw [wordCodec_length hw]
  cases g with
  | x25519 | x25519Base | pow8 | sigPkGen => exact pb_bits_le hw 32 v 32 hv
  | isCanonical | sigVerify _ => simp [Ty.wordEnc, primCap]
  | sigSign _ => exact pb_bits_le hw 64 v 64 hv
  | kemKeyGen =>
    have h1 := pb_bits_le hw 1568 v.1 1568 hv.1; have h2 := pb_bits_le hw 3168 v.2 3168 hv.2
    simp only [Ty.wordEnc, List.length_append, primCap] at h1 h2 ⊢; rw [Nat.add_mul]; omega
  | kemEncaps =>
    rcases v with _ | ⟨a, b⟩
    · simp [Ty.wordEnc, primCap]; omega
    · obtain ⟨ha, hb⟩ := hv (a, b) rfl
      have h1 := pb_bits_le hw 32 a 32 ha; have h2 := pb_bits_le hw 1568 b 1568 hb
      simp only [Ty.wordEnc, List.length_append, List.length_cons, primCap] at h1 h2 ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | kemDecaps =>
    rcases v with _ | s
    · simp [Ty.wordEnc, primCap]; omega
    · have h1 := pb_bits_le hw 32 s 32 (hv s rfl)
      simp only [Ty.wordEnc, List.length_cons, primCap] at h1 ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
  | hkdfDerive96 _ =>
    have h1 := pb_bits_le hw 32 v.1 32 hv.1
    have h2 := pb_bits_le hw 32 v.2.1 32 hv.2.1
    have h3 := pb_bits_le hw 32 v.2.2 32 hv.2.2
    simp only [Ty.wordEnc, List.length_append, primCap] at h1 h2 h3 ⊢
    rw [Nat.add_mul, Nat.add_mul]; omega

theorem sigSign_length {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (sk msg r : Bytes) : (P.sigSign sk msg r).length = 64 := by
  have hv := hP.sig_corr sk msg r
  rw [hP.sigVerify_eq_xeddsaVerifyRef] at hv; unfold SignalPqxdh.xeddsaVerifyRef at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv; split_ifs at hv with hif; exact hif.1.2

theorem codShort_primVal {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    (g : PTag) (x : (PTag.dom (ℓ := 0) (Pt := Empty) g).denote) :
    CodShort g (PTag.dec (ℓ := 0) (Pt := Empty) g x
      (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) g x))) := by
  cases g with
  | x25519 => exact (hP.x25519_len x.1 x.2).le
  | x25519Base => exact (hP.x25519Base_len x).le
  | pow8 => exact (hP.pow8_len x).le
  | sigPkGen =>
    show (P.sigPkGen x).length ≤ 32; rw [hP.sigPkGen_eq_x25519Base]; exact (hP.x25519Base_len x).le
  | isCanonical | sigVerify _ => trivial
  | sigSign _ => exact (sigSign_length hP x.1 x.2.1 x.2.2).le
  | kemKeyGen => exact ⟨(hP.kemKeyGen_valid x).1.le, (hP.kemKeyGen_valid x).2.le⟩
  | kemEncaps => intro p hp; exact ⟨(hP.kemEncaps_len x.1 x.2 p.1 p.2 hp).1.le, (hP.kemEncaps_len x.1 x.2 p.1 p.2 hp).2.le⟩
  | kemDecaps => intro s hs; exact (hP.kemDecaps_len x.1 x.2 s hs).le
  | hkdfDerive96 _ =>
    show (P.hkdfDerive96 x).rootKey.length ≤ 32 ∧ (P.hkdfDerive96 x).chainKey.length ≤ 32 ∧
      (P.hkdfDerive96 x).pqrKey.length ≤ 32
    rw [hP.hkdfDerive96_eq_ref]
    simp [SignalPqxdh.hkdfDerive96Ref, SignalPqxdh.hkdfExpand96Ref,
      SignalPqxdh.hmacSha256Ref, SignalPqxdh.sha256Ref, SignalPqxdh.fitBytesRef_length]

theorem primVal_encode_le {P : Primitives} (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P)
    {w : Nat} (hw : 0 < w) (g : PTag) (x : (pqPrimIface.dom g).denote) :
    (@BitCodec.encode _ ((pqPrimIface.cod g).wordCodec w)
      (pqPrimIface.dec g x (primVal P (PTag.enc (ℓ := 0) (Pt := Empty) g x)))).length ≤
        primCap w g :=
  encode_le_primCap hw g _ (codShort_primVal hP g x)

theorem codShort_default (g : PTag) (x : (PTag.dom (ℓ := 0) (Pt := Empty) g).denote) :
    CodShort g (PTag.dec (ℓ := 0) (Pt := Empty) g x
      (default : primSpec.Range (PTag.enc (ℓ := 0) (Pt := Empty) g x))) := by
  cases g <;> (try obtain ⟨_, _⟩ := x) <;> (try obtain ⟨_, _, _⟩ := x) <;>
    first | trivial | exact Nat.zero_le _ | exact ⟨Nat.zero_le _, Nat.zero_le _⟩
          | exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ | (intro _ h; cases h)

theorem default_encode_le {w : Nat} (hw : 0 < w) (g : PTag) (x : (pqPrimIface.dom g).denote) :
    (@BitCodec.encode _ ((pqPrimIface.cod g).wordCodec w)
      (pqPrimIface.dec g x
        (default : primSpec.Range (PTag.enc (ℓ := 0) (Pt := Empty) g x)))).length ≤
        primCap w g :=
  encode_le_primCap hw g _ (codShort_default g x)

theorem primCap_le {w nAns : Nat} (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (g : PTag) :
    primCap w g ≤ nAns := by
  cases g <;> simp only [primCap] <;> omega

theorem sig_encode_le {w : Nat} (hw : 0 < w) (m : ℕ+)
    (v : (pqSigAndDdhIface.cod (.inr (.inl m))).denote) (hv : List.length (α := UInt8) v ≤ 64) :
    (@BitCodec.encode _ ((pqSigAndDdhIface.cod (.inr (.inl m))).wordCodec w) v).length ≤
      2 * w + 576 := by
  rw [wordCodec_length hw]; exact pb_bits_le hw 64 v 64 hv

theorem ddh_encode_le {w : Nat} (hw : 0 < w)
    (v : (pqSigAndDdhIface.cod (.inr (.inr ()))).denote) :
    (@BitCodec.encode _ ((pqSigAndDdhIface.cod (.inr (.inr ()))).wordCodec w) v).length ≤ w := by
  rw [wordCodec_length hw]; simp [Ty.wordEnc]

end Computational.Proofs.WordRAM.Form1.PqPrimAnsBound
