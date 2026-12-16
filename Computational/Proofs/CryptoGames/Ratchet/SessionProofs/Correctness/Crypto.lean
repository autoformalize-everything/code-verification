/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSMInstance
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
import ProofLib.Solvers

/-!
# Cryptographic and wire-format lemmas for session correctness

**Checked by Lean.**

X25519 scalar clamping, AES-256-CBC round-trip, and `SignalMessage` MAC and wire round-trip lemmas
used in `libsignal_corr`.
-/

public section

open OracleComp OracleSpec ENNReal CryptoGames.CKA CryptoGames.Ratchet CryptoGames.LibsignalSession
open CryptoGames.Ratchet.LibsignalInst CryptoGames.SM CryptoGames.SM.Construction

namespace CryptoGames.LibsignalSM.Proofs.Correctness

theorem vector_get_set (v : List.Vector (BitVec 8) 32) (k : Fin 32) (a : BitVec 8) (i : Fin 32) :
    (v.set k a).get i = if k.val = i.val then a else v.get i := by
  rcases v with ⟨l, hl⟩
  change (l.set k.val a)[i.val]'(by simp [hl]) = if k.val = i.val then a else l[i.val]'(by simp [hl])
  exact List.getElem_set _

theorem clampScalar_get (b : List.Vector (BitVec 8) 32) (i : Fin 32) :
    (clampScalar b).get i =
      if i = 0 then b.get 0 &&& 248#8
      else if i = 31 then (b.get 31 &&& 127#8) ||| 64#8
      else b.get i := by
  unfold clampScalar; rw [vector_get_set, vector_get_set]
  by_cases h0 : i = 0
  · subst h0; rfl
  · by_cases h31 : i = 31
    · subst h31; rfl
    · have h0' : (0 : ℕ) ≠ i.val := fun h => h0 (Fin.ext h.symm)
      have h31' : (31 : ℕ) ≠ i.val := fun h => h31 (Fin.ext h.symm)
      simp only [h0, h31, ↓reduceIte]
      change (if 31 = i.val then _ else if 0 = i.val then _ else b.get i) = b.get i
      simp [h0', h31']

theorem clampScalar_idem (b : List.Vector (BitVec 8) 32) :
    clampScalar (clampScalar b) = clampScalar b := by
  apply List.Vector.ext; intro i
  rw [clampScalar_get, clampScalar_get, clampScalar_get, clampScalar_get]
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte]; ext j hj : 1; simp only [BitVec.getElem_and]
    generalize (b.get 0)[j] = bit; revert bit j hj; decide
  · by_cases h31 : i = 31
    · subst h31; simp only [show ¬ ((31 : Fin 32) = 0) by decide, ↓reduceIte]
      ext j hj : 1; simp only [BitVec.getElem_or, BitVec.getElem_and]
      generalize (b.get 31)[j] = bit; revert bit j hj; decide
    · simp [h0, h31]

theorem keyVec_get (x : BitVec 256) (i : Fin 32) :
    (Ratchet.keyToBytesVec32 x).get i = x.extractLsb' (8 * i.val) 8 := by
  simp only [Ratchet.keyToBytesVec32, HMAC.keyToBytes32, List.Vector.get, List.get_ofFn]; rfl

theorem clampScalar_keyVec (x : BitVec 256) :
    clampScalar (Ratchet.keyToBytesVec32 x) = Ratchet.keyToBytesVec32 (clamp256 x) := by
  apply List.Vector.ext; intro i; rw [clampScalar_get]; simp only [keyVec_get]; ext j hj : 1
  by_cases h0 : i = 0
  · subst h0; change ((x.extractLsb' 0 8 &&& 248#8)[j]) = ((clamp256 x).extractLsb' 0 8)[j]
    simp only [clamp256, BitVec.getElem_and, BitVec.getElem_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_and, Nat.zero_add]
    generalize x.getLsbD j = bit; revert bit j hj; decide
  · by_cases h31 : i = 31
    · subst h31; change ((x.extractLsb' 248 8 &&& 127#8 ||| 64#8)[j]) = ((clamp256 x).extractLsb' 248 8)[j]
      simp only [clamp256, BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_and]
      generalize x.getLsbD (248 + j) = bit; revert bit j hj; decide
    · simp only [h0, h31, ↓reduceIte, clamp256, BitVec.getElem_extractLsb', BitVec.getLsbD_or,
        BitVec.getLsbD_and]
      generalize x.getLsbD (8 * i.val + j) = bit; revert bit j hj i h0 h31; decide

theorem vec32_toList (v : List.Vector (BitVec 8) 32) : LibsignalInst.vec32 v.toList = v := by
  apply List.Vector.eq; rcases v with ⟨l, hl⟩; simp [LibsignalInst.vec32, List.Vector.toList, hl]

theorem vec32_of_length_32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    (LibsignalInst.vec32 bs).toList = bs := by simp [LibsignalInst.vec32, List.Vector.toList, h]

section LibX25519

set_option linter.unusedSectionVars false

variable {Pt : Type} [Zero Pt] [DecidableEq Pt] {C : Crypto} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey}

private theorem vec32_keyToBytes32_eq (x : BitVec 256) :
    LibsignalInst.vec32 (HMAC.keyToBytes32 x) = Ratchet.keyToBytesVec32 x := by
  apply List.Vector.eq; simp [LibsignalInst.vec32, Ratchet.keyToBytesVec32, HMAC.keyToBytes32]

private theorem encT_toList (hX : X25519RealizesDh C Dh encPt encT) (Q : Pt) :
    (encT Q).bytes.toList = encPt Q := by rw [hX.2 Q, vec32_of_length_32 (hX.1.enc_length Q)]

theorem encT_injective (hX : X25519RealizesDh C Dh encPt encT) : Function.Injective encT :=
  fun P Q h => hX.1.enc_injective (by rw [← encT_toList hX P, ← encT_toList hX Q, h])

theorem KeyPair_generate_publicKey (hX : X25519RealizesDh C Dh encPt encT) (x : BitVec 256) :
    (KeyPair.generate C x).publicKey = encT (Dh.dh x Dh.base) := by
  dsimp only [KeyPair.generate]; rw [clampScalar_keyVec]
  cases h : encT (Dh.dh x Dh.base) with | mk b =>
  congr 1; apply List.Vector.eq
  have hpk := hX.1.pubKey_hook (clamp256 x)
  rw [vec32_keyToBytes32_eq, hX.1.dh_clamp] at hpk
  have henc := encT_toList hX (Dh.dh x Dh.base); rw [h] at henc; rw [hpk, ← henc]

theorem KeyPair_generate_privateKey (C : Crypto) (x : BitVec 256) :
    (KeyPair.generate C x).privateKey = ⟨Ratchet.keyToBytesVec32 (clamp256 x)⟩ := by
  dsimp only [KeyPair.generate]; rw [clampScalar_keyVec]

theorem dh_base_ne_zero (hX : X25519RealizesDh C Dh encPt encT) (x : BitVec 256) :
    Dh.dh x Dh.base ≠ 0 := hX.1.dh_ne_zero x Dh.base hX.1.base_ne_zero

theorem rootCreateChain_encT (hX : X25519RealizesDh C Dh encPt encT)
    {Q : Pt} (hQ : Q ≠ 0) (rk : BitVec 256) (x : BitVec 256) :
    rootCreateChain C rk (encT Q) ⟨Ratchet.keyToBytesVec32 (clamp256 x)⟩ =
      Except.ok (let p := Ratchet.rootKdf C.F rk (encPt (Dh.dh x Q)); (p.1, ⟨p.2, 0⟩)) := by
  have hhook := hX.1.hook (clamp256 x) Q
  rw [vec32_keyToBytes32_eq, (hX.2 Q).symm, hX.1.dh_clamp x Q] at hhook
  have hne0 : encPt (Dh.dh x Q) ≠ List.replicate 32 0#8 := fun heq =>
    hX.1.dh_ne_zero x Q hQ (hX.1.enc_injective (heq.trans hX.1.enc_zero.symm))
  dsimp only [rootCreateChain, Ratchet.createChain]
  rw [← clampScalar_keyVec, clampScalar_idem, clampScalar_keyVec, hhook]
  simp only [hne0, ↓reduceIte]

end LibX25519

theorem aesCbcDecrypt_aesCbcEncrypt {E D : CBC.AesKey → CBC.Block → CBC.Block}
    (hD : ∀ k x, D k (E k x) = x) (key : CBC.AesKey) (iv : CBC.Block) (ptext : List (BitVec 8)) :
    aesCbcDecrypt D key iv (aesCbcEncrypt E key iv ptext) = some ptext :=
  LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.cbcDecRaw_correct hD key iv ⟨ptext, rfl⟩

theorem sha256With_length (F : HMAC.ShaState → List (BitVec 8) → HMAC.ShaState)
    (m : List (BitVec 8)) : (HMAC.sha256With F m).length = 32 := by
  dsimp only [HMAC.sha256With]
  rcases (HMAC.chunks64 (HMAC.sha256Pad m)).foldl F HMAC.sha256IV with ⟨l, hl⟩
  have hflat : ∀ xs : List (BitVec 32), (xs.flatMap (HMAC.toBEBytes 4)).length = 4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, ih, HMAC.toBEBytes,
        List.length_ofFn, List.length_cons]; bound_solve
  change (l.flatMap (HMAC.toBEBytes 4)).length = 32; rw [hflat, hl]

theorem computeMac_length (F : ShaCompress) (sId rId : IdentityKey) (macKey : BitVec 256)
    (msg : List (BitVec 8)) : (computeMac F sId rId macKey msg).length = macLength := by
  dsimp only [computeMac, HMAC.hmacSha256Trunc8, HMAC.hmacWith, macLength]
  rw [List.length_take, sha256With_length]; rfl

theorem tryFrom_new {codec : SignalMessageProtoCodec} (F : ShaCompress) (v : BitVec 8)
    (macKey : BitVec 256) (addrs : Option (List (BitVec 8))) (rk : PublicKey)
    (cnt prevCnt : BitVec 32) (ctext : List (BitVec 8)) (sId rId : IdentityKey) (pq : List (BitVec 8))
    (hrt : (signalWireCodec codec).parse
      ((signalWireCodec codec).encode ⟨v, rk, cnt, prevCnt, pq, addrs⟩ ctext) =
        some (⟨v, rk, cnt, prevCnt, pq, addrs⟩, ctext)) :
    SignalMessage.tryFrom codec
        (SignalMessage.new F codec v macKey addrs rk cnt prevCnt ctext sId rId pq).serialized =
      Except.ok (SignalMessage.new F codec v macKey addrs rk cnt prevCnt ctext sId rId pq) := by
  set ser := (signalWireCodec codec).encode ⟨v, rk, cnt, prevCnt, pq, addrs⟩ ctext
  set mac := computeMac F sId rId macKey ser
  have htake : ∀ m : List (BitVec 8), m.length = macLength →
      (ser ++ m).take ((ser ++ m).length - macLength) = ser := fun m hm => by
    rw [List.length_append, hm, Nat.add_sub_cancel, List.take_append_of_le_length le_rfl,
      List.take_length]
  have hrep : (List.replicate macLength (0 : BitVec 8)).length = macLength := List.length_replicate
  have hcm := computeMac_length F sId rId macKey ser
  have hswap : SignalMessage.tryFrom codec (ser ++ mac) =
      (SignalMessage.tryFrom codec (ser ++ List.replicate macLength 0)).map
        (fun m => { m with serialized := ser ++ mac }) := by
    have hhead : (ser ++ mac).headD 0 = (ser ++ List.replicate macLength 0).headD 0 := rfl
    unfold SignalMessage.tryFrom
    rw [htake mac hcm, htake _ hrep, show (ser ++ mac).length = (ser ++ List.replicate macLength 0).length
      by rw [List.length_append, List.length_append, hcm, hrep], hhead]
    dsimp only [bind, Except.bind]; repeat' (split <;> try rfl)
  change SignalMessage.tryFrom codec (ser ++ mac) = _; rw [hswap]
  have hparse : (match SignalMessage.tryFrom codec (ser ++ List.replicate macLength 0) with
      | .ok m => some (m.header, m.ciphertext) | .error _ => none) =
      some (⟨v, rk, cnt, prevCnt, pq, addrs⟩, ctext) := hrt
  cases htf : SignalMessage.tryFrom codec (ser ++ List.replicate macLength 0) with
  | error _ => rw [htf] at hparse; cases hparse
  | ok m =>
    rw [htf] at hparse
    rcases m with ⟨mv, mrk, mcnt, mprev, mct, mpq, maddrs, mser⟩
    simp only [SignalMessage.header, Option.some.injEq, Prod.mk.injEq, SignalHeader.mk.injEq] at hparse
    rcases hparse with ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩; rfl

theorem verifyMacWithAddresses_new (F : ShaCompress) (codec : SignalMessageProtoCodec) (v : BitVec 8)
    (macKey : BitVec 256) (addrs expected : Option (List (BitVec 8))) (rk : PublicKey)
    (cnt prevCnt : BitVec 32) (ctext : List (BitVec 8)) (sId rId : IdentityKey) (pq : List (BitVec 8))
    (haddrs : LibsignalAead.addressCheckPasses addrs expected = true) :
    (SignalMessage.new F codec v macKey addrs rk cnt prevCnt ctext sId rId pq).verifyMacWithAddresses
      F expected sId rId macKey = true := by
  dsimp only [SignalMessage.verifyMacWithAddresses, SignalMessage.verifyMac, SignalMessage.new]
  set ser := serializeContent codec v rk cnt prevCnt ctext pq addrs
  have hmac := computeMac_length F sId rId macKey ser
  rw [List.length_append, hmac, Nat.add_sub_cancel, List.take_append_of_le_length le_rfl,
    List.take_length, List.drop_append_of_le_length le_rfl, List.drop_length, List.nil_append,
    beq_self_eq_true, Bool.true_and]
  exact haddrs

end CryptoGames.LibsignalSM.Proofs.Correctness
