/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Pqxdh.Security.Auth.Headline  -- proof-setup: allow-public-import statements use `AuthPTag`, `pqAuthPrimIface`, `pqPrfMkIface`, `pqPrfHmacIface`, `pqAuthSigAndDdhIface`
public import Computational.Proofs.WordRAM.Form1.PqPrimAnsBg  -- proof-setup: allow-public-import statements use `fsWordAg`, `primCap`, `primVal`
public import Computational.Proofs.WordRAM.Form1.QueryCapTransferS  -- proof-setup: allow-public-import statements use `capChalS`, `AnswersInSInv`

/-!
# Auth primitive and challenger answers inside per-tag caps (`PqAuthAnsBg`, lane L3/ADV)

Untrusted, proofs only. Discharges `hd`, `himpl`, cache invariants, and guarded `AnswersInSInv`
for `pqAuthPrimIface`, `pqPrfMkIface`, `pqPrfHmacIface`, and `pqAuthSigAndDdhIface` under
`0 < w`, `12·w ≤ nAns`, `2^16 ≤ nAns`.
-/

public section

set_option autoImplicit false

open OracleSpec OracleComp
open MainSecurity (BitCodec)
open ReductionDsl (Ty PB PTag)
open SignalPqxdh (Primitives Bytes MessageKeys PrimQuery primSpec primImpl PrimBaseSpec
  primBaseImpl sigAndDdhSpec prfMsgKeysSpec prfHmacSpec CryptoWellFormedPrimitivesδ
  hmacSha256Ref sha256Ref fitBytesRef fitBytesRef_length xorBytes pkcs7Pad16 pkcs7Unpad16
  toBlocks16 fromBlocks16 cbcEncBlocks cbcEncBlocksWith cbcDecBlocks cbcDecBlocksWith
  aes256CbcEncRef aes256CbcDecRef aes256CbcHmacEncRef aes256CbcHmacDecRef
  sampleBytes32 sampleMessageKeys80 word256ToBytes word128ToBytes)
open SignalPqxdh.Costed (FirstMsgPTag AuthPTag msgKeysT msgKeysV pqAuthPrimIface
  pqPrfMkIface pqPrfHmacIface pqAuthSigAndDdhIface sigAndDdhOracle)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim (primVal
  primImpl_eq_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Form1.PqTagCap (fsWordAg)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBound (wordCodec_length pb_bits_le
  primCap primCap_le primVal_encode_le default_encode_le ddh_encode_le sigSign_length)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferS (capChalS answersInSInv_capChalS)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (gdhReal sigReal mkReal intReal)

namespace Computational.Proofs.WordRAM.Form1.PqAuthAnsBg

/-! ## 1. Per-tag caps & bit-length helpers -/

/-- Per-tag answer caps for `AuthPTag`: `w` bits on `bool` codomains and `nAns` elsewhere. -/
@[expose] def authBg (w nAns : Nat) : AuthPTag → Nat
  | .inl .isCanonical | .inl (.sigVerify _) => w
  | _ => nAns

/-- Per-tag caps for challenger interfaces `AuthPTag ⊕ T` with `pbytes`-based codomains. -/
@[expose] def authChalBg {T : Type} (w nAns : Nat) : AuthPTag ⊕ T → Nat
  | .inl t => authBg w nAns t
  | .inr _ => nAns

/-- Per-tag caps for `pqAuthSigAndDdhIface`: `authBg` on primitives, `nAns` on signing, `w` on DDH. -/
@[expose] def authSigDdhBg (w nAns : Nat) : AuthPTag ⊕ (ℕ+ ⊕ Unit) → Nat
  | .inl t => authBg w nAns t
  | .inr (.inl _) => nAns
  | .inr (.inr ()) => w

section Helpers

variable {w : Nat}

private theorem pb_encode_bits_le (hw : 0 < w) (k : ℕ+) (l : Bytes) (B : Nat) (hl : l.length ≤ B) :
    (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) k).wordCodec w) l).length ≤ 2 * w + 9 * B := by
  rw [wordCodec_length hw (PB (ℓ := 0) (Pt := Empty) k) l]; exact pb_bits_le hw k l B hl

private theorem prod_pb32_encode_bits_le (hw : 0 < w) (p : Bytes × Bytes)
    (h1 : p.1.length ≤ 32) (h2 : p.2.length ≤ 32) :
    (@BitCodec.encode _ ((Ty.prod (PB (ℓ := 0) (Pt := Empty) 32)
      (PB (ℓ := 0) (Pt := Empty) 32)).wordCodec w) p).length ≤ 4 * w + 576 := by
  rw [wordCodec_length hw (Ty.prod (PB (ℓ := 0) (Pt := Empty) 32) (PB (ℓ := 0) (Pt := Empty) 32)) p]
  have hb1 := pb_bits_le hw 32 p.1 32 h1; have hb2 := pb_bits_le hw 32 p.2 32 h2
  simp only [Ty.wordEnc, List.length_append, Nat.add_mul] at hb1 hb2 ⊢; omega

private theorem msgKeysT_bits_le (hw : 0 < w) (v : msgKeysT.denote)
    (h1 : List.length (α := UInt8) v.1 ≤ 32) (h2 : List.length (α := UInt8) v.2.1 ≤ 32)
    (h3 : List.length (α := UInt8) v.2.2 ≤ 16) :
    (@BitCodec.encode _ (msgKeysT.wordCodec w) v).length ≤ 6 * w + 720 := by
  rw [wordCodec_length hw]; obtain ⟨a, b, c⟩ := v
  have ha := pb_bits_le hw 32 a 32 h1; have hb := pb_bits_le hw 32 b 32 h2
  have hc := pb_bits_le hw 16 c 16 h3
  simp only [Ty.wordEnc, List.length_append, Nat.add_mul] at ha hb hc ⊢; omega

private theorem opt_pb_bits_le (hw : 0 < w) (k : ℕ+) (v : (Ty.opt (PB (ℓ := 0) (Pt := Empty) k)).denote)
    (B : Nat) (hv : ∀ s : Bytes, v = some s → s.length ≤ B) :
    (@BitCodec.encode _ ((Ty.opt (PB (ℓ := 0) (Pt := Empty) k)).wordCodec w) v).length ≤
      3 * w + 9 * B := by
  rw [wordCodec_length hw]; rcases v with _ | s
  · simp [Ty.wordEnc]; omega
  · have hs := pb_bits_le hw k s B (hv s rfl)
    simp only [Ty.wordEnc, List.length_cons, Nat.add_mul, Nat.one_mul] at hs ⊢; omega

private theorem spqrSend_bits_le (hw : 0 < w) (p c : ℕ+)
    (v : (FirstMsgPTag.cod (.spqrInitSend p c)).denote) (B₁ B₂ : Nat)
    (hv : ∀ stA : Bytes, ∀ salt? : Option Bytes, ∀ pqMsg : Bytes,
      v = some (stA, salt?, pqMsg) →
      stA.length ≤ B₁ ∧ (∀ s, salt? = some s → s.length ≤ 32) ∧ pqMsg.length ≤ B₂) :
    (@BitCodec.encode _ ((FirstMsgPTag.cod (.spqrInitSend p c)).wordCodec w) v).length ≤
      8 * w + 9 * (B₁ + B₂) + 288 := by
  rw [wordCodec_length hw]; rcases v with _ | ⟨stA, salt?, pqMsg⟩
  · simp [Ty.wordEnc]; omega
  · obtain ⟨hA, hS, hM⟩ := hv stA salt? pqMsg rfl
    have h1 := pb_bits_le hw p stA B₁ hA
    have h2 := opt_pb_bits_le hw 32 salt? 32 hS; rw [wordCodec_length hw] at h2
    have h3 := pb_bits_le hw c pqMsg B₂ hM
    simp only [Ty.wordEnc, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul] at h1 h2 h3 ⊢
    omega

private theorem spqrRecv_bits_le (hw : 0 < w) (p c : ℕ+)
    (v : (FirstMsgPTag.cod (.spqrInitRecv p c)).denote) (B₁ : Nat)
    (hv : ∀ stB : Bytes, ∀ salt? : Option Bytes,
      v = some (stB, salt?) → stB.length ≤ B₁ ∧ (∀ s, salt? = some s → s.length ≤ 32)) :
    (@BitCodec.encode _ ((FirstMsgPTag.cod (.spqrInitRecv p c)).wordCodec w) v).length ≤
      6 * w + 9 * B₁ + 288 := by
  rw [wordCodec_length hw]; rcases v with _ | ⟨stB, salt?⟩
  · simp [Ty.wordEnc]; omega
  · obtain ⟨hB, hS⟩ := hv stB salt? rfl
    have h1 := pb_bits_le hw p stB B₁ hB
    have h2 := opt_pb_bits_le hw 32 salt? 32 hS; rw [wordCodec_length hw] at h2
    simp only [Ty.wordEnc, List.length_cons, List.length_append, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢
    omega

end Helpers

/-! ## 2. Unconditional `hd` (default answers) on all four `Auth` interfaces -/

/-- The `capQ₀` default answer table `fun _ => default` on `T`. -/
@[expose] def capDefault {ι : Type} (T : OracleSpec ι) [∀ i, Inhabited (T.Range i)] :
    (i : ι) → T.Range i := fun _ => default

section Defaults

variable {w nAns : Nat}

private theorem primCap_le_authBg (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (t : PTag) :
    primCap w t ≤ authBg w nAns (.inl t) := by
  cases t <;> first | exact le_rfl | exact primCap_le h12 h16 _

/-- Unconditional `hd` on `pqAuthPrimIface` (`authBg`). -/
theorem authBg_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqAuthPrimIface.Tag) (x : (pqAuthPrimIface.dom g).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) g x
      (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))) := by
  rcases g with t | t
  · exact (default_encode_le hw t x).trans (primCap_le_authBg h12 h16 t)
  · change (@BitCodec.encode _ (t.cod.wordCodec w) (t.dec x (default : primSpec.Range (t.enc x)))).length ≤ nAns
    cases t with
    | rootCreateChain =>
      obtain ⟨_, _⟩ := x
      exact (prod_pb32_encode_bits_le hw ([], []) (Nat.zero_le 32) (Nat.zero_le 32)).trans (by omega)
    | chainKdfSeed | chainKdfNext =>
      exact (pb_encode_bits_le hw 32 [] 32 (Nat.zero_le 32)).trans (by omega)
    | spqrInitSend p c =>
      obtain ⟨_, _⟩ := x
      exact (spqrSend_bits_le hw p c none 0 0 (fun _ _ _ h => by cases h)).trans (by omega)
    | spqrInitRecv p c =>
      obtain ⟨_, _⟩ := x
      exact (spqrRecv_bits_le hw p c none 0 (fun _ _ h => by cases h)).trans (by omega)
    | deriveMsgKeys s =>
      obtain ⟨_, _⟩ := x
      exact (msgKeysT_bits_le hw (msgKeysV default)
        (Nat.zero_le 32) (Nat.zero_le 32) (Nat.zero_le 16)).trans (by omega)
    | aeadEnc _ _ c =>
      obtain ⟨_, _, _⟩ := x
      exact (pb_encode_bits_le hw c [] 0 le_rfl).trans (by omega)
    | aeadDec _ _ m =>
      obtain ⟨_, _, _⟩ := x
      exact (opt_pb_bits_le hw m none 0 (fun _ h => by cases h)).trans (by omega)

/-- Unconditional `hd` on `pqPrfMkIface` (`authChalBg`). -/
theorem authChalBg_mk_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqPrfMkIface.Tag) (x : (pqPrfMkIface.dom g).denote) :
    fsWordAg w pqPrfMkIface (authChalBg w nAns) g x
      (pqPrfMkIface.dec g x (capDefault (PrimBaseSpec + prfMsgKeysSpec) (pqPrfMkIface.enc g x))) := by
  rcases g with t | _
  · exact authBg_default hw h12 h16 t x
  · change (@BitCodec.encode _ (msgKeysT.wordCodec w) (msgKeysV default)).length ≤ nAns
    exact (msgKeysT_bits_le hw (msgKeysV default)
      (Nat.zero_le 32) (Nat.zero_le 32) (Nat.zero_le 16)).trans (by omega)

/-- Unconditional `hd` on `pqPrfHmacIface` (`authChalBg`). -/
theorem authChalBg_hm_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqPrfHmacIface.Tag) (x : (pqPrfHmacIface.dom g).denote) :
    fsWordAg w pqPrfHmacIface (authChalBg w nAns) g x
      (pqPrfHmacIface.dec g x (capDefault (PrimBaseSpec + prfHmacSpec) (pqPrfHmacIface.enc g x))) := by
  rcases g with t | _
  · exact authBg_default hw h12 h16 t x
  · change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w) ([] : Bytes)).length ≤ nAns
    exact (pb_encode_bits_le hw 32 [] 32 (Nat.zero_le 32)).trans (by omega)

/-- Unconditional `hd` on `pqAuthSigAndDdhIface` (`authSigDdhBg`). -/
theorem authSigDdhBg_default (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (g : pqAuthSigAndDdhIface.Tag) (x : (pqAuthSigAndDdhIface.dom g).denote) :
    fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) g x
      (pqAuthSigAndDdhIface.dec g x
        (capDefault (PrimBaseSpec + sigAndDdhSpec) (pqAuthSigAndDdhIface.enc g x))) := by
  rcases g with t | (_ | ⟨⟩)
  · exact authBg_default hw h12 h16 t x
  · change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 64).wordCodec w) ([] : Bytes)).length ≤ nAns
    exact (pb_encode_bits_le hw 64 [] 64 (Nat.zero_le 64)).trans (by omega)
  · exact ddh_encode_le hw false

end Defaults

/-! ## 3. Byte-length laws of `FirstMsgPTag` under `CryptoWellFormedPrimitivesδ P` -/

private theorem hmacSha256Ref_length (P : Primitives) (key msg : Bytes) :
    (hmacSha256Ref P key msg).length = 32 := by
  simp [hmacSha256Ref, sha256Ref, fitBytesRef_length]

private theorem deriveMsgKeys_lengths {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mkSeed : Bytes) (salt? : Option Bytes) :
    (P.deriveMsgKeys mkSeed salt?).cipherKey.length = 32 ∧
    (P.deriveMsgKeys mkSeed salt?).macKey.length = 32 ∧
    (P.deriveMsgKeys mkSeed salt?).iv.length ≤ 16 := by
  rw [hP.deriveMsgKeys_eq_ref]
  exact ⟨hmacSha256Ref_length .., hmacSha256Ref_length .., List.length_take_le 16 _⟩

private theorem toBlocks16_length_mul_le (bs : Bytes) : 16 * (toBlocks16 bs).length ≤ bs.length := by
  unfold toBlocks16; split_ifs with h
  · have ih := toBlocks16_length_mul_le (bs.drop 16)
    simp only [List.length_cons, List.length_drop] at ih ⊢; omega
  · simp
termination_by bs.length
decreasing_by simp_wf; omega

private theorem fromBlocks16_length_le_16 :
    ∀ (blks : List Bytes), (∀ b ∈ blks, b.length ≤ 16) → (fromBlocks16 blks).length ≤ 16 * blks.length
  | [], _ => by simp [fromBlocks16]
  | b :: rest, h => by
    have hb := h b (List.mem_cons_self ..)
    have ih := fromBlocks16_length_le_16 rest (fun x hx => h x (List.mem_cons_of_mem b hx))
    change (b ++ fromBlocks16 rest).length ≤ 16 * (rest.length + 1)
    rw [List.length_append]; omega

private theorem cbcEncBlocksWith_props (aesEnc : Bytes → Bytes → Bytes) (key : Bytes) :
    ∀ (blks : List Bytes) (iv : Bytes),
      (cbcEncBlocksWith aesEnc key iv blks).length = blks.length ∧
      (∀ c ∈ cbcEncBlocksWith aesEnc key iv blks, c.length ≤ 16)
  | [], _ => by simp [cbcEncBlocksWith]
  | blk :: rest, iv => by
    simp only [cbcEncBlocksWith, List.length_cons]
    obtain ⟨ih1, ih2⟩ := cbcEncBlocksWith_props aesEnc key rest _
    exact ⟨congrArg (· + 1) ih1, fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact (fitBytesRef_length 16 _).le
      · exact ih2 c hrest⟩

private theorem cbcDecBlocksWith_props (aesDec : Bytes → Bytes → Bytes) (key : Bytes) :
    ∀ (blks : List Bytes) (iv : Bytes),
      (cbcDecBlocksWith aesDec key iv blks).length = blks.length ∧
      (∀ c ∈ cbcDecBlocksWith aesDec key iv blks, c.length ≤ 16)
  | [], _ => by simp [cbcDecBlocksWith]
  | ctBlk :: rest, iv => by
    simp only [cbcDecBlocksWith, List.length_cons]
    obtain ⟨ih1, ih2⟩ := cbcDecBlocksWith_props aesDec key rest (fitBytesRef 16 ctBlk)
    exact ⟨congrArg (· + 1) ih1, fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hrest
      · simp only [xorBytes, List.length_zipWith, fitBytesRef_length]; omega
      · exact ih2 c hrest⟩

private theorem pkcs7Unpad16_length_le {padded pt : Bytes}
    (h : pkcs7Unpad16 padded = some pt) : pt.length ≤ padded.length := by
  unfold pkcs7Unpad16 at h
  rcases hrev : padded.reverse with _ | ⟨padByte, revRest⟩ <;> rw [hrev] at h
  · cases h
  · dsimp only at h; split_ifs at h; cases h
    have hlen : padded.reverse.length = padded.length := List.length_reverse
    rw [hrev, List.length_cons] at hlen
    simp only [List.length_reverse, List.length_drop]; omega

/-- Exact byte-length bound on `P.aeadEnc` from `CryptoWellFormedPrimitivesδ P`. -/
theorem aeadEnc_length_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mk : MessageKeys) (ad pt : Bytes) :
    (P.aeadEnc mk ad pt).length ≤ pt.length + 24 := by
  rw [hP.aeadEnc_eq_ref]; unfold aes256CbcHmacEncRef aes256CbcEncRef cbcEncBlocks; dsimp only
  rw [List.length_append]
  set blks := cbcEncBlocksWith P.aesEncBlock mk.cipherKey mk.iv (toBlocks16 (pkcs7Pad16 pt))
  have hmac_le := List.length_take_le 8 (hmacSha256Ref P mk.macKey (SignalPqxdh.aeadMacInput ad (fromBlocks16 blks)))
  obtain ⟨hlen, hmem⟩ := cbcEncBlocksWith_props P.aesEncBlock mk.cipherKey (toBlocks16 (pkcs7Pad16 pt)) mk.iv
  have hblks : blks.length = (toBlocks16 (pkcs7Pad16 pt)).length := hlen
  have hfb := fromBlocks16_length_le_16 blks hmem
  have htb := toBlocks16_length_mul_le (pkcs7Pad16 pt)
  have hpad : (pkcs7Pad16 pt).length ≤ pt.length + 16 := by
    simp only [pkcs7Pad16, List.length_append, List.length_replicate]; omega
  omega

/-- Exact byte-length bound on `P.aeadDec` from `CryptoWellFormedPrimitivesδ P`. -/
theorem aeadDec_length_le {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (mk : MessageKeys) (ad ct pt : Bytes) (h : P.aeadDec mk ad ct = some pt) :
    pt.length ≤ ct.length := by
  rw [hP.aeadDec_eq_ref] at h; unfold aes256CbcHmacDecRef aes256CbcDecRef cbcDecBlocks at h
  dsimp only at h; split_ifs at h
  have hunpad := pkcs7Unpad16_length_le h
  obtain ⟨hlen, hmem⟩ := cbcDecBlocksWith_props P.aesDecBlock mk.cipherKey
    (toBlocks16 (ct.take (ct.length - 8))) mk.iv
  have hfb := fromBlocks16_length_le_16 _ hmem
  have htb := toBlocks16_length_mul_le (ct.take (ct.length - 8))
  have htake : (ct.take (ct.length - 8)).length ≤ ct.length :=
    (List.length_take_le (ct.length - 8) ct).trans (Nat.sub_le _ _)
  omega

/-! ## 4. Unconditional & guarded `himpl` on `AuthPTag` -/

section AuthPrimHimpl

variable {w nAns : Nat}

/-- Unconditional `himpl` on the 11 handshake tags `.inl t` of `pqAuthPrimIface`. -/
theorem authBg_primVal_inl {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (t : PTag)
    (x : (pqAuthPrimIface.dom (.inl t)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inl t) x
      (pqAuthPrimIface.dec (.inl t) x (primVal P (AuthPTag.enc (.inl t) x))) :=
  (primVal_encode_le hP hw t x).trans (primCap_le_authBg h12 h16 t)

/-- Unconditional `himpl` on `.inr .rootCreateChain`. -/
theorem authBg_rootCreateChain {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (x : (pqAuthPrimIface.dom (.inr .rootCreateChain)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr .rootCreateChain) x
      (pqAuthPrimIface.dec (.inr .rootCreateChain) x
        (primVal P (AuthPTag.enc (.inr .rootCreateChain) x))) := by
  obtain ⟨rk, dh⟩ := x
  have hlen : (P.rootCreateChain rk dh).1.length = 32 ∧ (P.rootCreateChain rk dh).2.length = 32 := by
    rw [hP.rootCreateChain_eq_ref]; simp [SignalPqxdh.rootCreateChainRef, hmacSha256Ref_length]
  change (@BitCodec.encode _ ((Ty.prod (PB (ℓ := 0) (Pt := Empty) 32)
    (PB (ℓ := 0) (Pt := Empty) 32)).wordCodec w) (P.rootCreateChain rk dh)).length ≤ nAns
  exact (prod_pb32_encode_bits_le hw _ hlen.1.le hlen.2.le).trans (by omega)

/-- Unconditional `himpl` on `.inr .chainKdfSeed`. -/
theorem authBg_chainKdfSeed {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (x : (pqAuthPrimIface.dom (.inr .chainKdfSeed)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr .chainKdfSeed) x
      (pqAuthPrimIface.dec (.inr .chainKdfSeed) x
        (primVal P (AuthPTag.enc (.inr .chainKdfSeed) x))) := by
  change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w) (P.chainKdfSeed x)).length ≤ nAns
  exact (pb_encode_bits_le hw 32 _ 32
    (by rw [hP.chainKdfSeed_eq_ref]; exact (hmacSha256Ref_length P x [0x01]).le)).trans (by omega)

/-- Unconditional `himpl` on `.inr .chainKdfNext`. -/
theorem authBg_chainKdfNext {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (x : (pqAuthPrimIface.dom (.inr .chainKdfNext)).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr .chainKdfNext) x
      (pqAuthPrimIface.dec (.inr .chainKdfNext) x
        (primVal P (AuthPTag.enc (.inr .chainKdfNext) x))) := by
  change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w) (P.chainKdfNext x)).length ≤ nAns
  exact (pb_encode_bits_le hw 32 _ 32
    (by rw [hP.chainKdfNext_eq_ref]; exact (hmacSha256Ref_length P x [0x02]).le)).trans (by omega)

/-- Unconditional `himpl` on `.inr (.deriveMsgKeys s)`. -/
theorem authBg_deriveMsgKeys {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns) (s : ℕ+)
    (x : (pqAuthPrimIface.dom (.inr (.deriveMsgKeys s))).denote) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.deriveMsgKeys s)) x
      (pqAuthPrimIface.dec (.inr (.deriveMsgKeys s)) x
        (primVal P (AuthPTag.enc (.inr (.deriveMsgKeys s)) x))) := by
  obtain ⟨mkSeed, salt?⟩ := x; obtain ⟨h1, h2, h3⟩ := deriveMsgKeys_lengths hP mkSeed salt?
  change (@BitCodec.encode _ (msgKeysT.wordCodec w) (msgKeysV (P.deriveMsgKeys mkSeed salt?))).length ≤ nAns
  exact (msgKeysT_bits_le hw (msgKeysV (P.deriveMsgKeys mkSeed salt?)) h1.le h2.le h3).trans (by omega)

/-- Component-bounded `himpl` on `.inr (.spqrInitSend p c)`. -/
theorem authBg_spqrInitSend_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (p c : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.spqrInitSend p c))).denote)
    (B₁ B₂ : Nat) (hB : 8 * w + 9 * (B₁ + B₂) + 288 ≤ nAns)
    (hout : ∀ stA salt? pqMsg, P.spqrInitSend x.1 x.2 = some (stA, salt?, pqMsg) →
      stA.length ≤ B₁ ∧ pqMsg.length ≤ B₂) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.spqrInitSend p c)) x
      (pqAuthPrimIface.dec (.inr (.spqrInitSend p c)) x
        (primVal P (AuthPTag.enc (.inr (.spqrInitSend p c)) x))) := by
  obtain ⟨k, r⟩ := x
  refine (spqrSend_bits_le hw p c (P.spqrInitSend k r) B₁ B₂ fun stA salt? pqMsg heq => ?_).trans hB
  obtain ⟨hA, hM⟩ := hout stA salt? pqMsg heq
  refine ⟨hA, fun s hs => ?_, hM⟩
  subst hs; obtain ⟨stB, hB'⟩ := hP.spqr_corr k r stA (some s) pqMsg heq
  exact hP.spqrInitRecv_salt_len k pqMsg stB s hB'

/-- Component-bounded `himpl` on `.inr (.spqrInitRecv p c)`. -/
theorem authBg_spqrInitRecv_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (p c : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.spqrInitRecv p c))).denote)
    (B₁ : Nat) (hB : 6 * w + 9 * B₁ + 288 ≤ nAns)
    (hout : ∀ stB salt?, P.spqrInitRecv x.1 x.2 = some (stB, salt?) → stB.length ≤ B₁) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.spqrInitRecv p c)) x
      (pqAuthPrimIface.dec (.inr (.spqrInitRecv p c)) x
        (primVal P (AuthPTag.enc (.inr (.spqrInitRecv p c)) x))) := by
  obtain ⟨k, m⟩ := x
  exact (spqrRecv_bits_le hw p c (P.spqrInitRecv k m) B₁ fun stB salt? heq =>
    ⟨hout stB salt? heq, fun s hs => by subst hs; exact hP.spqrInitRecv_salt_len k m stB s heq⟩).trans hB

/-- Plaintext-bounded `himpl` on `.inr (.aeadEnc a m c)`. -/
theorem authBg_aeadEnc_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (a m c : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.aeadEnc a m c))).denote)
    (B_pt : Nat) (hpt : List.length (α := UInt8) x.2.2 ≤ B_pt)
    (hB : 2 * w + 9 * (B_pt + 24) ≤ nAns) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.aeadEnc a m c)) x
      (pqAuthPrimIface.dec (.inr (.aeadEnc a m c)) x
        (primVal P (AuthPTag.enc (.inr (.aeadEnc a m c)) x))) := by
  obtain ⟨k, ad, pt⟩ := x
  exact (pb_encode_bits_le hw c _ (B_pt + 24)
    ((aeadEnc_length_le hP _ ad pt).trans (Nat.add_le_add_right hpt 24))).trans hB

/-- Ciphertext-bounded `himpl` on `.inr (.aeadDec a c m)`. -/
theorem authBg_aeadDec_of {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hw : 0 < w) (a c m : ℕ+) (x : (pqAuthPrimIface.dom (.inr (.aeadDec a c m))).denote)
    (B_ct : Nat) (hct : List.length (α := UInt8) x.2.2 ≤ B_ct)
    (hB : 3 * w + 9 * B_ct ≤ nAns) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) (.inr (.aeadDec a c m)) x
      (pqAuthPrimIface.dec (.inr (.aeadDec a c m)) x
        (primVal P (AuthPTag.enc (.inr (.aeadDec a c m)) x))) := by
  obtain ⟨k, ad, ct⟩ := x
  exact (opt_pb_bits_le hw m _ B_ct fun pt hdec =>
    (aeadDec_length_le hP _ ad ct pt hdec).trans hct).trans hB

/-- Satisfiable SPQR output-byte bound on well-sized inputs. -/
@[expose] def SpqrOutBounded (P : Primitives) (B : Nat) : Prop :=
  (∀ k r stA salt? pqMsg, k.length ≤ 32 → r.length ≤ 32 →
    P.spqrInitSend k r = some (stA, salt?, pqMsg) → stA.length ≤ B ∧ pqMsg.length ≤ B) ∧
  (∀ k m stB salt?, k.length ≤ 32 → m.length ≤ B →
    P.spqrInitRecv k m = some (stB, salt?) → stB.length ≤ B)

/-- Satisfiability witness: echoing SPQR primitives satisfy `SpqrOutBounded P 32`. -/
theorem spqrOutBounded_of_echo (P : Primitives) (f : Bytes → Option Bytes)
    (hSend : ∀ k r, P.spqrInitSend k r = some (k, f k, r))
    (hRecv : ∀ k m, P.spqrInitRecv k m = some (k, f k)) :
    SpqrOutBounded P 32 := by
  refine ⟨fun k r stA salt? pqMsg hk hr hs => ?_, fun k m stB salt? hk _ hr => ?_⟩
  · rw [hSend] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, -, rfl⟩ := hs; exact ⟨hk, hr⟩
  · rw [hRecv] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, -⟩ := hr; exact hk

/-- Input byte-length preconditions for the 4 variable-output `FirstMsgPTag`s. -/
@[expose] def AuthDomShort (B_spqr B_pt B_ct : Nat) :
    (g : AuthPTag) → (AuthPTag.dom g).denote → Prop
  | .inr (.spqrInitSend _ _), (k, r) => k.length ≤ 32 ∧ r.length ≤ 32
  | .inr (.spqrInitRecv _ _), (k, m) => k.length ≤ 32 ∧ m.length ≤ B_spqr
  | .inr (.aeadEnc _ _ _), (_, _, pt) => pt.length ≤ B_pt
  | .inr (.aeadDec _ _ _), (_, _, ct) => ct.length ≤ B_ct
  | _, _ => True

/-- Whole-interface `himpl` on `pqAuthPrimIface` across all 19 `AuthPTag`s on `AuthDomShort`. -/
theorem authBg_primVal_of_domShort {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {B_spqr B_pt B_ct : Nat} (hSpqr : SpqrOutBounded P B_spqr)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (hx : AuthDomShort B_spqr B_pt B_ct g x) :
    fsWordAg w pqAuthPrimIface (authBg w nAns) g x
      (pqAuthPrimIface.dec g x (primVal P (AuthPTag.enc g x))) := by
  rcases g with t | t
  · exact authBg_primVal_inl hP hw h12 h16 t x
  · cases t with
    | rootCreateChain => exact authBg_rootCreateChain hP hw h12 h16 x
    | chainKdfSeed => exact authBg_chainKdfSeed hP hw h12 h16 x
    | chainKdfNext => exact authBg_chainKdfNext hP hw h12 h16 x
    | deriveMsgKeys s => exact authBg_deriveMsgKeys hP hw h12 h16 s x
    | spqrInitSend p c =>
      exact authBg_spqrInitSend_of hP hw p c x B_spqr B_spqr hB_spqr
        (fun stA salt? pqMsg hs => hSpqr.1 x.1 x.2 stA salt? pqMsg hx.1 hx.2 hs)
    | spqrInitRecv p c =>
      exact authBg_spqrInitRecv_of hP hw p c x B_spqr (by omega)
        (fun stB salt? hr => hSpqr.2 x.1 x.2 stB salt? hx.1 hx.2 hr)
    | aeadEnc a m c => exact authBg_aeadEnc_of hP hw a m c x B_pt hx hB_pt
    | aeadDec a c m => exact authBg_aeadDec_of hP hw a c m x B_ct hx hB_ct

end AuthPrimHimpl

/-! ## 5. Unconditional challenger `himpl` & cache invariants (`mkReal`, `intReal`, `sigReal`, `gdhReal`) -/

section Challengers

variable {w nAns : Nat}

private theorem run_liftM_bind {σ α β : Type} (m : ProbComp α)
    (k : α → StateT σ ProbComp β) (s : σ) :
    ((liftM m : StateT σ ProbComp α) >>= k).run s = m >>= fun a => (k a).run s := by
  change (StateT.lift m >>= k).run s = _
  rw [StateT.run_bind, StateT.run_lift, bind_assoc]; simp only [pure_bind]

private theorem sampleBytes32_length {v : Bytes} (hv : v ∈ support sampleBytes32) : v.length = 32 := by
  unfold sampleBytes32 at hv; rw [support_map] at hv
  obtain ⟨_, -, rfl⟩ := hv; simp [word256ToBytes]

private theorem sampleMessageKeys80_lengths {v : MessageKeys} (hv : v ∈ support sampleMessageKeys80) :
    v.cipherKey.length = 32 ∧ v.macKey.length = 32 ∧ v.iv.length = 16 := by
  unfold sampleMessageKeys80 at hv
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hv
  obtain ⟨ck, hck, mk, hmk, iv, hiv, rfl⟩ := hv
  rw [support_map] at hiv; obtain ⟨_, -, rfl⟩ := hiv
  exact ⟨sampleBytes32_length hck, sampleBytes32_length hmk, by simp [word128ToBytes]⟩

private def cachePrfStep {K V : Type} (pred : K × V → Bool) (samp : ProbComp V) (key : K) :
    StateT (List (K × V)) ProbComp V := do
  let cache ← get
  match cache.find? pred with
  | some (_, out) => return out
  | none =>
    let out ← liftM samp
    set ((key, out) :: cache)
    return out

/-- Unified support characterization for lazy-sampled PRF cache lookups in `mkReal`/`intReal`. -/
private theorem cachePrf_support {K V : Type} (s : List (K × V)) (p : V × List (K × V))
    (pred : K × V → Bool) (samp : ProbComp V) (key : K) (Q : V → Prop)
    (hs : ∀ e ∈ s, Q e.2) (hSamp : ∀ v ∈ support samp, Q v)
    (hp : p ∈ support ((cachePrfStep pred samp key).run s)) :
    Q p.1 ∧ ∀ e ∈ p.2, Q e.2 := by
  unfold cachePrfStep at hp
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
  rcases hf : s.find? pred with _ | ⟨k0, out⟩ <;> rw [hf] at hp
  · rw [run_liftM_bind, mem_support_bind_iff] at hp; obtain ⟨out, hout, hp'⟩ := hp
    rw [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hp'; subst hp'
    refine ⟨hSamp out hout, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hmem
    · exact hSamp out hout
    · exact hs e hmem
  · rw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact ⟨hs (k0, out) (List.mem_of_find?_eq_some hf), hs⟩

private theorem lift_primBase_preserves {σ : Type} {P : Primitives} {Q : σ → Prop}
    (i : ℕ ⊕ PrimQuery) (s : σ) (hs : Q s)
    (p : PrimBaseSpec.Range i × σ) (hp : p ∈ support ((StateT.lift (primBaseImpl P i)).run s)) :
    Q p.2 := by
  rw [StateT.run_lift, mem_support_bind_iff] at hp; obtain ⟨_, -, hp'⟩ := hp
  rw [support_pure, Set.mem_singleton_iff] at hp'; subst hp'; exact hs

/-- Cache invariant for `AdvTransfer.mkReal`: every cached `MessageKeys` has nominal lengths. -/
@[expose] def MkCacheShort (cache : List (List.Vector UInt8 32 × MessageKeys)) : Prop :=
  ∀ e ∈ cache, e.2.cipherKey.length ≤ 32 ∧ e.2.macKey.length ≤ 32 ∧ e.2.iv.length ≤ 16

theorem mkCacheShort_nil : MkCacheShort [] := by simp [MkCacheShort]

private theorem mkReal_run_false (P : Primitives) (mkSeed : Bytes) (salt : List.Vector UInt8 32)
    (s : List (List.Vector UInt8 32 × MessageKeys)) :
    (mkReal P false mkSeed (.inr (.derive salt))).run s =
      (cachePrfStep (fun (s0, _) => s0 == salt) sampleMessageKeys80 salt).run s := by
  change ((do let cache ← get; match cache.find? (fun (s0, _) => s0 == salt) with
    | some (_, out) => return out
    | none => let out ← liftM sampleMessageKeys80; set ((salt, out) :: cache); return out
    : StateT _ ProbComp MessageKeys).run s) = _
  dsimp only [cachePrfStep]
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  cases s.find? (fun (s0, _) => s0 == salt) <;> rfl

/-- `mkReal` preserves `MkCacheShort` on every query (`hinv` of `answersInSInv_capChalS`). -/
theorem mkReal_preserves_short (P : Primitives) (b : Bool) (mkSeed : Bytes)
    (i : (ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfMsgKeysQuery)
    (s : List (List.Vector UInt8 32 × MessageKeys)) (hs : MkCacheShort s)
    (p : (PrimBaseSpec + prfMsgKeysSpec).Range i × List (List.Vector UInt8 32 × MessageKeys))
    (hp : p ∈ support ((mkReal P b mkSeed i).run s)) :
    MkCacheShort p.2 := by
  rcases i with i0 | qprf
  · exact lift_primBase_preserves i0 s hs p hp
  · cases qprf with | derive salt =>
    cases b
    · rw [mkReal_run_false] at hp
      exact (cachePrf_support s p (fun (s0, _) => s0 == salt) sampleMessageKeys80 salt
        (fun v => v.cipherKey.length ≤ 32 ∧ v.macKey.length ≤ 32 ∧ v.iv.length ≤ 16) hs
        (fun v hv => by obtain ⟨h1, h2, h3⟩ := sampleMessageKeys80_lengths hv; exact ⟨h1.le, h2.le, h3.le⟩)
        hp).2
    · rw [show (mkReal P true mkSeed (.inr (.derive salt))).run s =
        pure (P.deriveMsgKeys mkSeed (some salt.toList), s) from rfl,
        support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hs

/-- Unconditional `himpl` on the challenger tag `.inr sTag` of `pqPrfMkIface` (`mkReal`). -/
theorem authChalBg_mkReal_inr {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (b : Bool) (mkSeed : Bytes) (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (sTag : ℕ+) (x : (pqPrfMkIface.dom (.inr sTag)).denote)
    (s : List (List.Vector UInt8 32 × MessageKeys)) (hs : MkCacheShort s)
    (p : (PrimBaseSpec + prfMsgKeysSpec).Range (pqPrfMkIface.enc (.inr sTag) x) ×
      List (List.Vector UInt8 32 × MessageKeys))
    (hp : p ∈ support ((mkReal P b mkSeed (pqPrfMkIface.enc (.inr sTag) x)).run s)) :
    fsWordAg w pqPrfMkIface (authChalBg w nAns) (.inr sTag) x
      (pqPrfMkIface.dec (.inr sTag) x p.1) := by
  let salt := SignalPqxdh.effectiveHkdfSaltBytes x
  change (@BitCodec.encode _ (msgKeysT.wordCodec w) (msgKeysV p.1)).length ≤ nAns
  cases b
  · change p ∈ support ((mkReal P false mkSeed (.inr (.derive salt))).run s) at hp
    rw [mkReal_run_false] at hp
    obtain ⟨h1, h2, h3⟩ := (cachePrf_support s p (fun (s0, _) => s0 == salt) sampleMessageKeys80 salt
      (fun v => v.cipherKey.length ≤ 32 ∧ v.macKey.length ≤ 32 ∧ v.iv.length ≤ 16) hs
      (fun v hv => by obtain ⟨a, b, c⟩ := sampleMessageKeys80_lengths hv; exact ⟨a.le, b.le, c.le⟩)
      hp).1
    exact (msgKeysT_bits_le hw (msgKeysV p.1) h1 h2 h3).trans (by omega)
  · rw [show (mkReal P true mkSeed (pqPrfMkIface.enc (.inr sTag) x)).run s =
      pure (P.deriveMsgKeys mkSeed (some salt.toList), s) from rfl,
      support_pure, Set.mem_singleton_iff] at hp; subst hp
    obtain ⟨h1, h2, h3⟩ := deriveMsgKeys_lengths hP mkSeed (some salt.toList)
    exact (msgKeysT_bits_le hw (msgKeysV _) h1.le h2.le h3).trans (by omega)

/-- Cache invariant for `AdvTransfer.intReal`: every cached tag has at most `32` bytes. -/
@[expose] def IntCacheShort (cache : List (Bytes × Bytes)) : Prop := ∀ e ∈ cache, e.2.length ≤ 32

theorem intCacheShort_nil : IntCacheShort [] := by simp [IntCacheShort]

private theorem intReal_run_false (P : Primitives) (k msg : Bytes) (s : List (Bytes × Bytes)) :
    (intReal P false k (.inr (.eval msg))).run s =
      (cachePrfStep (fun (m0, _) => m0 == msg) sampleBytes32 msg).run s := by
  change ((do let cache ← get; match cache.find? (fun (m0, _) => m0 == msg) with
    | some (_, out) => return out
    | none => let out ← liftM sampleBytes32; set ((msg, out) :: cache); return out
    : StateT _ ProbComp Bytes).run s) = _
  dsimp only [cachePrfStep]
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, StateT.run_get, pure_bind]
  cases s.find? (fun (m0, _) => m0 == msg) <;> rfl

/-- `intReal` preserves `IntCacheShort` on every query (`hinv` of `answersInSInv_capChalS`). -/
theorem intReal_preserves_short (P : Primitives) (b : Bool) (k : Bytes)
    (i : (ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfHmacQuery)
    (s : List (Bytes × Bytes)) (hs : IntCacheShort s)
    (p : (PrimBaseSpec + prfHmacSpec).Range i × List (Bytes × Bytes))
    (hp : p ∈ support ((intReal P b k i).run s)) :
    IntCacheShort p.2 := by
  rcases i with i0 | qprf
  · exact lift_primBase_preserves i0 s hs p hp
  · cases qprf with | eval msg =>
    cases b
    · rw [intReal_run_false] at hp
      exact (cachePrf_support s p (fun (m0, _) => m0 == msg) sampleBytes32 msg
        (fun v => v.length ≤ 32) hs (fun v hv => (sampleBytes32_length hv).le) hp).2
    · rw [show (intReal P true k (.inr (.eval msg))).run s =
        pure (hmacSha256Ref P k msg, s) from rfl,
        support_pure, Set.mem_singleton_iff] at hp; subst hp; exact hs

/-- Unconditional `himpl` on the challenger tag `.inr mTag` of `pqPrfHmacIface` (`intReal`). -/
theorem authChalBg_intReal_inr (P : Primitives) (b : Bool) (k : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (mTag : ℕ+) (x : (pqPrfHmacIface.dom (.inr mTag)).denote)
    (s : List (Bytes × Bytes)) (hs : IntCacheShort s)
    (p : (PrimBaseSpec + prfHmacSpec).Range (pqPrfHmacIface.enc (.inr mTag) x) ×
      List (Bytes × Bytes))
    (hp : p ∈ support ((intReal P b k (pqPrfHmacIface.enc (.inr mTag) x)).run s)) :
    fsWordAg w pqPrfHmacIface (authChalBg w nAns) (.inr mTag) x
      (pqPrfHmacIface.dec (.inr mTag) x p.1) := by
  let msg : Bytes := x
  change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 32).wordCodec w) (p.1 : Bytes)).length ≤ nAns
  cases b
  · change p ∈ support ((intReal P false k (.inr (.eval msg))).run s) at hp
    rw [intReal_run_false] at hp
    have hlen := (cachePrf_support s p (fun (m0, _) => m0 == msg) sampleBytes32 msg
      (fun v => v.length ≤ 32) hs (fun v hv => (sampleBytes32_length hv).le) hp).1
    exact (pb_encode_bits_le hw 32 p.1 32 hlen).trans (by omega)
  · rw [show (intReal P true k (pqPrfHmacIface.enc (.inr mTag) x)).run s =
      pure (hmacSha256Ref P k msg, s) from rfl,
      support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact (pb_encode_bits_le hw 32 _ 32 (hmacSha256Ref_length P k msg).le).trans (by omega)

/-- Unconditional `himpl` on the challenger tags `.inr c` of `pqAuthSigAndDdhIface` (`gdhReal`). -/
theorem authSigDdhBg_gdhReal_inr {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (c : sigAndDdhOracle.Tag) (x : (pqAuthSigAndDdhIface.dom (.inr c)).denote)
    (u : (PrimBaseSpec + sigAndDdhSpec).Range (pqAuthSigAndDdhIface.enc (.inr c) x))
    (hu : u ∈ support (gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc (.inr c) x))) :
    fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) (.inr c) x
      (pqAuthSigAndDdhIface.dec (.inr c) x u) := by
  rcases c with m | ⟨⟩
  · let msg : Bytes := x; let u' : Bytes := u
    have hu' : u' ∈ support (SignalPqxdh.sampleRandom64 >>= fun r => pure (P.sigSign sc msg r)) := hu
    rw [mem_support_bind_iff] at hu'; obtain ⟨r, -, hr⟩ := hu'
    rw [support_pure, Set.mem_singleton_iff] at hr
    change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 64).wordCodec w) u').length ≤ nAns
    rw [hr]; exact (pb_encode_bits_le hw 64 _ 64 (sigSign_length hP sc msg r).le).trans (by omega)
  · exact ddh_encode_le hw (u : Bool)

/-- Unconditional stateful `himpl` on the challenger tags `.inr c` of `pqAuthSigAndDdhIface` (`sigReal`). -/
theorem authSigDdhBg_sigReal_inr {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (c : sigAndDdhOracle.Tag) (x : (pqAuthSigAndDdhIface.dom (.inr c)).denote) (s : List Bytes)
    (p : (PrimBaseSpec + sigAndDdhSpec).Range (pqAuthSigAndDdhIface.enc (.inr c) x) × List Bytes)
    (hp : p ∈ support ((sigReal P isValidDhTriple sk (pqAuthSigAndDdhIface.enc (.inr c) x)).run s)) :
    fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) (.inr c) x
      (pqAuthSigAndDdhIface.dec (.inr c) x p.1) := by
  rcases c with m | ⟨⟩
  · let msg : Bytes := x; let p' : Bytes × List Bytes := p
    have hp' : p' ∈ support ((do
        let r ← liftM SignalPqxdh.sampleRandom64; let sig := P.sigSign sk msg r
        modify (msg :: ·); return sig : StateT (List Bytes) ProbComp Bytes).run s) := hp
    rw [run_liftM_bind, mem_support_bind_iff] at hp'; obtain ⟨r, -, hr⟩ := hp'
    rw [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hr
    change (@BitCodec.encode _ ((PB (ℓ := 0) (Pt := Empty) 64).wordCodec w) p'.1).length ≤ nAns
    rw [hr]; exact (pb_encode_bits_le hw 64 _ 64 (sigSign_length hP sk msg r).le).trans (by omega)
  · exact ddh_encode_le hw (p.1 : Bool)

end Challengers

/-! ## 6. Guarded whole-interface `AnswersInSInv` corollaries (`capChalS`) -/

section GuardedAnswersIn

variable {w nAns B_spqr B_pt B_ct : Nat}

/-- Domain-guarded `AnsPred` on `pqAuthPrimIface`. -/
@[expose] def authPrimAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqAuthPrimIface :=
  fun g x y => AuthDomShort B_spqr B_pt B_ct g x → fsWordAg w pqAuthPrimIface (authBg w nAns) g x y

/-- Domain-guarded `AnsPred` on `pqPrfMkIface`. -/
@[expose] def authMkAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqPrfMkIface :=
  fun g x y =>
    (match g, x with | .inl t, x' => AuthDomShort B_spqr B_pt B_ct t x' | .inr _, _ => True) →
      fsWordAg w pqPrfMkIface (authChalBg w nAns) g x y

/-- Domain-guarded `AnsPred` on `pqPrfHmacIface`. -/
@[expose] def authHmAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqPrfHmacIface :=
  fun g x y =>
    (match g, x with | .inl t, x' => AuthDomShort B_spqr B_pt B_ct t x' | .inr _, _ => True) →
      fsWordAg w pqPrfHmacIface (authChalBg w nAns) g x y

/-- Domain-guarded `AnsPred` on `pqAuthSigAndDdhIface`. -/
@[expose] def authSigDdhAnsPred (w nAns B_spqr B_pt B_ct : Nat) : AnsPred pqAuthSigAndDdhIface :=
  fun g x y =>
    (match g, x with | .inl t, x' => AuthDomShort B_spqr B_pt B_ct t x' | .inr _, _ => True) →
      fsWordAg w pqAuthSigAndDdhIface (authSigDdhBg w nAns) g x y

private theorem lift_primImpl_eq_pure {σ : Type} (P : Primitives) (t : AuthPTag)
    (x : (pqAuthPrimIface.dom t).denote) (s : σ) :
    (StateT.lift (primImpl P (AuthPTag.enc t x))).run s =
      pure (primVal P (AuthPTag.enc t x), s) := by
  rw [primImpl_eq_pure, StateT.run_lift, pure_bind]

theorem answersInSInv_mkReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (b : Bool) (mkSeed : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → ((ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfMsgKeysQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfMsgKeysSpec)) (mkReal P b mkSeed) ∘ₛ
      wireBridge pqPrfMkIface) (authMkAnsPred w nAns B_spqr B_pt B_ct)
      (fun bs => MkCacheShort bs.2) := by
  refine answersInSInv_capChalS ps _ (mkReal P b mkSeed) _ MkCacheShort
    (mkReal_preserves_short P b mkSeed) (fun g x _ => authChalBg_mk_default hw h12 h16 g x)
    fun g x s hs p hp hx => ?_
  rcases g with t | sTag
  · rw [show (mkReal P b mkSeed (pqPrfMkIface.enc (.inl t) x)).run s = _ from
      lift_primImpl_eq_pure P t x s, support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct t x hx
  · exact authChalBg_mkReal_inr hP b mkSeed hw h12 h16 sTag x s hs p hp

theorem answersInSInv_intReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (b : Bool) (key : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → ((ℕ ⊕ PrimQuery) ⊕ SignalPqxdh.PrfHmacQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec)) (intReal P b key) ∘ₛ
      wireBridge pqPrfHmacIface) (authHmAnsPred w nAns B_spqr B_pt B_ct)
      (fun bs => IntCacheShort bs.2) := by
  refine answersInSInv_capChalS ps _ (intReal P b key) _ IntCacheShort
    (intReal_preserves_short P b key) (fun g x _ => authChalBg_hm_default hw h12 h16 g x)
    fun g x s hs p hp hx => ?_
  rcases g with t | mTag
  · rw [show (intReal P b key (pqPrfHmacIface.enc (.inl t) x)).run s = _ from
      lift_primImpl_eq_pure P t x s, support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct t x hx
  · exact authChalBg_intReal_inr P b key hw h12 h16 mTag x s hs p hp

theorem answersInSInv_authSigReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P B_spqr) (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sk : Bytes)
    (hw : 0 < w) (h12 : 12 * w ≤ nAns) (h16 : 2 ^ 16 ≤ nAns)
    (hB_spqr : 8 * w + 9 * (B_spqr + B_spqr) + 288 ≤ nAns)
    (hB_pt : 2 * w + 9 * (B_pt + 24) ≤ nAns) (hB_ct : 3 * w + 9 * B_ct ≤ nAns)
    (ps : Fin k → ((ℕ ⊕ PrimQuery) ⊕ (SignalPqxdh.SigQuery ⊕ SignalPqxdh.DdhQuery)) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P isValidDhTriple sk) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (authSigDdhAnsPred w nAns B_spqr B_pt B_ct) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (sigReal P isValidDhTriple sk) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun g x _ => authSigDdhBg_default hw h12 h16 g x)
    fun g x s _ p hp hx => ?_
  rcases g with t | c
  · rw [show (sigReal P isValidDhTriple sk (pqAuthSigAndDdhIface.enc (.inl t) x)).run s = _ from
      lift_primImpl_eq_pure P t x s, support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact authBg_primVal_of_domShort hP hSpqr hw h12 h16 hB_spqr hB_pt hB_ct t x hx
  · exact authSigDdhBg_sigReal_inr hP isValidDhTriple sk hw h12 h16 c x s p hp

end GuardedAnswersIn

end Computational.Proofs.WordRAM.Form1.PqAuthAnsBg
