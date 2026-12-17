/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.E2E.PqxdhDefs
public import LibsignalBinary.Specifications.SignalPqxdh.Model
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhInputs
import LibsignalBinary.Proofs.SpecLemmas.SignalPqxdh.ModelProofDefs
import LibsignalBinary.Proofs.SpecLemmas.SignalPqxdh.Model
import LibsignalBinary.Proofs.SpecLemmas.LibsignalE2E.PqxdhModelLink
import LibsignalBinary.Proofs.E2E.PqxdhSpecTestsPure

/-!
# Untrusted Spec Theorems for PQXDH and End-to-End Model Linking

**Checked by Lean.** Machine-free theorems for `SignalPqxdh` handshake round-trip and primitive
helpers, `PqxdhModelLink.modelPrims` definitional unfoldings, and `PqxdhSpecTests.toU8_ofU8`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.E2E.Pqxdh

open SignalPqxdh
open CryptoVerification.E2E (UnreachedPqxdhPrimitives PEParams modelPrims toU8 ofU8)

/-! ## `SignalPqxdh` Handshake and Well-Formedness Lemmas -/

theorem clampScalar25519_length (sk : Bytes) :
    (clampScalar25519 sk).length = 32 :=
  SignalPqxdh.clampScalar25519_length sk

/-- Derived non-zero DH law for arbitrary scalar byte slices `a, b : Bytes`. -/
theorem WellFormedPrimitives.x25519_base_ne_zero_any (P : Primitives)
    (hWF : WellFormedPrimitives P) (a b : Bytes) :
    P.x25519 a (P.x25519Base b) ≠ List.replicate 32 0 :=
  SignalPqxdh.WellFormedPrimitives.x25519_base_ne_zero_any P hWF a b

/-- Handshake and first-message functional correctness (5-step key schedule). -/
theorem pqxdh_handshake_roundtrip
    (P : Primitives)
    (hX25519     : ∀ a b, P.x25519 a (P.x25519Base b) = P.x25519 b (P.x25519Base a))
    (hCanon      : ∀ e, P.isCanonical (P.x25519Base e) = true)
    (hBaseLen    : ∀ e, (P.x25519Base e).length = 32)
    (hBaseNeZero : ∀ a b, P.x25519 a (P.x25519Base b) ≠ List.replicate 32 0)
    (hAead       : ∀ mk ad pt, P.aeadDec mk ad (P.aeadEnc mk ad pt) = some pt)
    (initInp : InitiateInput) (accKeysInp : AcceptKeysInput)
    (hTrustA : initInp.trustedPeer = true)
    (hTrustB : accKeysInp.trustedPeer = true)
    (hReplay : accKeysInp.replayOk = true)
    (hSigSpk : P.sigVerify initInp.bundle.ikB (encodeEC initInp.bundle.spkB) initInp.bundle.spkSig = true)
    (hSigKem : P.sigVerify initInp.bundle.ikB (encodeKEM initInp.bundle.pqspkB) initInp.bundle.pqspkSig = true)
    (hIkA    : initInp.ikAPk = P.x25519Base initInp.ikASk)
    (hIkB    : initInp.bundle.ikB = P.x25519Base accKeysInp.ikBSk ∧ accKeysInp.ikBPk = initInp.bundle.ikB)
    (hSpkB   : initInp.bundle.spkB = P.x25519Base accKeysInp.spkBSk ∧ accKeysInp.spkBPk = initInp.bundle.spkB)
    (hOpkB   : initInp.bundle.opkB?.map Prod.snd = accKeysInp.opkBSk?.map P.x25519Base ∧
               initInp.bundle.opkB?.isSome = accKeysInp.opkBSk?.isSome)
    (ss kemCt : Bytes)
    (hEncaps : P.kemEncaps initInp.bundle.pqspkB initInp.kemCoins = some (ss, kemCt))
    (hDecaps : P.kemDecaps accKeysInp.pqspkBSk kemCt = some ss)
    (hCtLen  : kemCt.length = kyberCtLen)
    (hSpqr   : ∀ pqrKey stA salt? pqMsg,
                 P.spqrInitSend pqrKey initInp.spqrCoins = some (stA, salt?, pqMsg) →
                 ∃ stB, P.spqrInitRecv pqrKey pqMsg = some (stB, salt?))
    (hSpqrOk : (P.spqrInitSend (P.hkdfDerive96 (buildSecrets
                 (P.x25519 initInp.ikASk initInp.bundle.spkB)
                 (P.x25519 initInp.ekASk initInp.bundle.ikB)
                 (P.x25519 initInp.ekASk initInp.bundle.spkB)
                 (initInp.bundle.opkB?.map (fun (_, opkPk) => P.x25519 initInp.ekASk opkPk))
                 ss)).pqrKey initInp.spqrCoins).isSome = true) :
    ∃ drKey hdr rk1 ck1_1 msg,
      Model.initiateKeys P initInp.toInitiateKeysInput = some (drKey, hdr) ∧
      Model.acceptKeys P { accKeysInp with hdr := hdr } = some drKey ∧
      Model.initiate P initInp = some (drKey, rk1, ck1_1, msg) ∧
      Model.accept P { keysInp := { accKeysInp with hdr := hdr }, msg := msg } =
        some (drKey, rk1, ck1_1, initInp.plaintext) :=
  SignalPqxdh.pqxdh_handshake_roundtrip P hX25519 hCanon hBaseLen hBaseNeZero hAead
    initInp accKeysInp hTrustA hTrustB hReplay hSigSpk hSigKem hIkA hIkB hSpkB hOpkB
    ss kemCt hEncaps hDecaps hCtLen hSpqr hSpqrOk

/-- Well-formed primitives satisfy `PqxdhCorrect`. -/
theorem wellFormed_pqxdhCorrect (P : Primitives) (hWF : WellFormedPrimitives P) :
    PqxdhCorrect P :=
  SignalPqxdh.wellFormed_pqxdhCorrect P hWF

/-! ## `SignalPqxdh` Primitive Reference Lemmas -/

/-- Disjointness of serialized EC and KEM public keys. -/
theorem encodeEC_ne_encodeKEM (pkDh pkKem : Bytes) :
    encodeEC pkDh ≠ encodeKEM pkKem :=
  SignalPqxdh.encodeEC_ne_encodeKEM pkDh pkKem

theorem fitBytesRef_of_length_eq {n : Nat} {bs : Bytes} (h : bs.length = n) :
    fitBytesRef n bs = bs :=
  SignalPqxdh.fitBytesRef_of_length_eq h

theorem sha512Ref_length (P : Primitives) (msg : Bytes) :
    (sha512Ref P msg).length = 64 :=
  SignalPqxdh.sha512Ref_length P msg

@[simp]
theorem xorBytes_length (a b : Bytes) :
    (xorBytes a b).length = min a.length b.length :=
  SignalPqxdh.xorBytes_length a b

theorem hmacSha256Ref_length (P : Primitives) (key msg : Bytes) :
    (hmacSha256Ref P key msg).length = 32 :=
  SignalPqxdh.hmacSha256Ref_length P key msg

theorem aes256CbcHmac_roundtrip (P : Primitives)
    (hEncLen : ∀ k b, (P.aesEncBlock k b).length = 16)
    (hCorr : ∀ k b, k.length = 32 → b.length = 16 → P.aesDecBlock k (P.aesEncBlock k b) = b)
    (mk : MessageKeys) (ad pt : Bytes) :
    aes256CbcHmacDecRef P mk ad (aes256CbcHmacEncRef P mk ad pt) = some pt :=
  SignalPqxdh.aes256CbcHmac_roundtrip P hEncLen hCorr mk ad pt

/-! ## `PqxdhModelLink.modelPrims` Definitional Unfoldings -/

theorem modelPrims_sha512_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams) (m : List UInt8) :
    (modelPrims X W).sha512 m = sha512Ref (modelPrims X W) m :=
  CryptoVerification.E2E.modelPrims_sha512_eq_ref X W m

theorem modelPrims_sigVerify_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (pk m sig : List UInt8) :
    (modelPrims X W).sigVerify pk m sig = xeddsaVerifyRef (modelPrims X W) pk m sig :=
  CryptoVerification.E2E.modelPrims_sigVerify_eq_ref X W pk m sig

theorem modelPrims_isCanonical_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (pk : List UInt8) :
    (modelPrims X W).isCanonical pk = isCanonicalRef (modelPrims X W) pk :=
  CryptoVerification.E2E.modelPrims_isCanonical_eq_ref X W pk

theorem modelPrims_hkdfDerive96_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (s : List UInt8) :
    (modelPrims X W).hkdfDerive96 s = hkdfDerive96Ref (modelPrims X W) s :=
  CryptoVerification.E2E.modelPrims_hkdfDerive96_eq_ref X W s

theorem modelPrims_rootCreateChain_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (rk dh : List UInt8) :
    (modelPrims X W).rootCreateChain rk dh = rootCreateChainRef (modelPrims X W) rk dh :=
  CryptoVerification.E2E.modelPrims_rootCreateChain_eq_ref X W rk dh

theorem modelPrims_chainKdfSeed_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (ck : List UInt8) :
    (modelPrims X W).chainKdfSeed ck = chainKdfSeedRef (modelPrims X W) ck :=
  CryptoVerification.E2E.modelPrims_chainKdfSeed_eq_ref X W ck

theorem modelPrims_chainKdfNext_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (ck : List UInt8) :
    (modelPrims X W).chainKdfNext ck = chainKdfNextRef (modelPrims X W) ck :=
  CryptoVerification.E2E.modelPrims_chainKdfNext_eq_ref X W ck

theorem modelPrims_deriveMsgKeys_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (s : List UInt8) (salt? : Option (List UInt8)) :
    (modelPrims X W).deriveMsgKeys s salt? = deriveMsgKeysRef (modelPrims X W) s salt? :=
  CryptoVerification.E2E.modelPrims_deriveMsgKeys_eq_ref X W s salt?

theorem modelPrims_aeadEnc_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (mk : MessageKeys) (ad pt : List UInt8) :
    (modelPrims X W).aeadEnc mk ad pt = aes256CbcHmacEncRef (modelPrims X W) mk ad pt :=
  CryptoVerification.E2E.modelPrims_aeadEnc_eq_ref X W mk ad pt

theorem modelPrims_aeadDec_eq_ref (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (mk : MessageKeys) (ad ct : List UInt8) :
    (modelPrims X W).aeadDec mk ad ct = aes256CbcHmacDecRef (modelPrims X W) mk ad ct :=
  CryptoVerification.E2E.modelPrims_aeadDec_eq_ref X W mk ad ct

/-! ## `PqxdhSpecTests` Byte-Bridge Round-Trip -/

theorem toU8_ofU8 (bs : List UInt8) : toU8 (ofU8 bs) = bs :=
  CryptoVerification.E2E.PqxdhSpecTests.toU8_ofU8 bs

end LibsignalBinary.UntrustedSpecs.E2E.Pqxdh
