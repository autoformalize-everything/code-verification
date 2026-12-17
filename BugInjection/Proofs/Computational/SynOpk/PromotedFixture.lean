/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt
public import BugInjection.Proofs.Computational.SynOpk.MdpCommon
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip

/-!
# Shared Post-`init` Initiator Fixture for Promoted-Session Witnesses (`SynOpk.PromotedFixture`)

Constructs a concrete valid post-`init` initiator `PqParty` (`stA1`, `party = .A`, `peerId = some idB`,
`session = some (xA, gA)`) with exposed session parameters (`pA`, `ck0`, `pqr0`, `ephA`, `idA_key`,
`idB_key`, `spkPubB`), proving:
- `stA1_in_domain : PqxdhPartyInSpecDomain realPEParams stA1`,
- `stA1_reachable : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B) meA xA gA`,
- `stA1_pqSessionMatches_of_baseKey`: any `PreKeyMessageFields` with `baseKey = xA.pending.baseKey.bytes`
  satisfies `PqSessionMatches xA gA m`.

Shared by `SynOpk.Bug07Witness` and `SynOpk.Bug06Witness` (zero `Symbolic` imports, zero `SampleNTT`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynOpk.PromotedFixture

open Arm64.Process (bytesOfString)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey KeyPair PublicKey SessionState currentVersion initializeInitiatorSession
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PreKeyBundleFields PreKeyMessageFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey honestBundle initiateInput
  initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras keyPairOf kyberKey
  modelPrims ofU8 pqxdhSpqrSession realUnreachedPrims rootCreateChain_honest toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  PqParty PqSessionMatches PqxdhPartyInSpecDomain fileCapBytes partyAddress realPEParams
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ReachablePqxdhSessionFor reachablePqxdhSessionFor_partyAddress_iff
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (reachPqFor_encodeRecord_le_1209331_of_eq)

theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := CryptoGames.HKDF.bytesToKey32 (clampScalar a).toList
  let kB := CryptoGames.HKDF.bytesToKey32 b.toList
  have hkb_rt : ∀ bs : List (BitVec 8), bs.length = 32 →
      keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs :=
    fun _ hbs => LibsignalBinary.Proofs.Cli.MainBridge5.keyToBytes32_bytesToKey32 hbs
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (hkb_rt v.toList v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ :
      PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a)
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i hi1 hi2; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [hkb_rt (clampScalar a).toList (clampScalar a).2]; exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32
        (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

private theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

@[expose] def meA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

@[expose] def meB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

@[expose] def klrPub : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0#8

@[expose] def klrSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

@[expose] def spkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

@[expose] def kB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := spkPriv, kpkId := 1#32,
    kpkPub := klrPub, kpkSec := klrSec, opk := none }

@[expose] def tInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8

noncomputable def primX : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

@[expose] noncomputable def spkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec meB.idPriv
    (djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

@[expose] noncomputable def klrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec meB.idPriv
    (kyberKey klrPub) (List.Vector.replicate 64 0#8)

@[expose] noncomputable def bundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C meB kB spkSig klrSig

@[expose] noncomputable def idAKey : IdentityKey :=
  ⟨(keyPairOf realPEParams.C meA.idPriv).publicKey⟩

@[expose] noncomputable def idBKey : IdentityKey :=
  ⟨⟨bundleB.idPub⟩⟩

@[expose] noncomputable def spkPubB : PublicKey :=
  ⟨bundleB.spkPub⟩

private theorem initiateKeys_some_of_ok (P : SignalPqxdh.Primitives)
    (inp : SignalPqxdh.InitiateKeysInput)
    (htrust : inp.trustedPeer = true)
    (hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
      inp.bundle.spkSig = true)
    (hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
      inp.bundle.pqspkSig = true)
    (hopk : inp.bundle.opkB? = none)
    {ct ss : List UInt8}
    (henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins = some (ct, ss))
    (hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true)
    (hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true)
    (hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true) :
    ∃ dk hdr, SignalPqxdh.Model.initiateKeys P inp = some (dk, hdr) := by
  unfold SignalPqxdh.Model.initiateKeys
  simp only [bind, Option.bind, guard, Pure.pure, htrust, hsig1, hsig2, hopk, henc,
    hdh1, hdh2, hdh3, Option.map, SignalPqxdh.dhOptNonZero, ↓reduceIte]
  exact ⟨_, _, rfl⟩

private theorem initiateState_eq_of_parts (X : UnreachedPqxdhPrimitives) (me : LocalIdentity)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    {dk hdr} {s : SessionState Bytes}
    (hIK : SignalPqxdh.Model.initiateKeys (modelPrims X realPEParams)
      (initiateInput realPEParams me b t) = some (dk, hdr))
    (hSess : initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams)
      ⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
      (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
      (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
      (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))
      (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) = .ok s) :
    initiateState X realPEParams .A me b t =
      some (initiatorRecordExtras me b ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
        ⟨.A, s.setUnacknowledgedPreKeyMessage, 0, [0]⟩) := by
  unfold initiateState; rw [hIK]; dsimp only; rw [hSess]

private theorem initiateState_kyber_some (X : UnreachedPqxdhPrimitives) (me : LocalIdentity)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    (x : RecordExtras) (g : GhostState Bytes)
    (hinit : initiateState X realPEParams .A me b t = some (x, g)) :
    ∃ ct : List.Vector (BitVec 8) 1568,
      x.kyber = some { preKeyId := b.kpkId, ciphertext := kyberKey ct } := by
  unfold initiateState at hinit
  cases h1 : SignalPqxdh.Model.initiateKeys (modelPrims X realPEParams)
      (initiateInput realPEParams me b t) with
  | none => simp [h1] at hinit
  | some dkHdr =>
    rcases dkHdr with ⟨dk, hdr⟩
    simp only [h1] at hinit
    cases h2 : initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) with
    | error _ => simp [h2] at hinit
    | ok st =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hinit
      refine ⟨u8Vec 1568 hdr.kemCt, ?_⟩
      rw [← hinit.1]; rfl

private theorem initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState primX realPEParams .A meA bundleB tInit = some (xA, gA) ∧
      xA.aliceBaseKey = djbKey xA.pending.baseKey.bytes ∧
      gA.party = .A ∧
      gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion idAKey idBKey pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          spkPubB ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  have hCanon : ∀ a, (modelPrims primX realPEParams).isCanonical
      (vecU8 (realPEParams.C.pubKey (clampScalar a))) = true := fun a => by
    have h1 := realX25519_canon_base primX (vecU8 a) (by simp [vecU8])
    have h2 : (modelPrims primX realPEParams).x25519Base (vecU8 a) =
        vecU8 (realPEParams.C.pubKey (clampScalar a)) := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [h2] at h1; exact h1
  have hsigs : bundleB.signaturesVerify primX realPEParams = true := by
    have hik_pk : vecU8 (keyPairOf realPEParams.C meB.idPriv).publicKey.bytes =
        primX.sigPkGen (vecU8 meB.idPriv) := by
      dsimp only [primX]
      change vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar meB.idPriv)) =
        vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef
          (clampScalar (u8Vec 32 (vecU8 meB.idPriv))))
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    unfold PreKeyBundleFields.signaturesVerify
    rw [Bool.and_eq_true]
    dsimp only [bundleB, honestBundle, kB, spkSig, klrSig, initiateInput, primX]
    rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
    have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C spkPriv).publicKey.bytes) =
        toU8 (djbKey (keyPairOf realPEParams.C spkPriv).publicKey.bytes) := rfl
    have hkem : SignalPqxdh.encodeKEM (vecU8 klrPub) = toU8 (kyberKey klrPub) := rfl
    rw [hec, hkem]
    exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩
  have hIK_ex : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims primX realPEParams)
      (initiateInput realPEParams meA bundleB tInit) = some (dk, hdr) := by
    set P := modelPrims primX realPEParams
    set inp := initiateInput realPEParams meA bundleB tInit
    have hsigs' := (Bool.and_eq_true _ _).mp hsigs
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
        inp.bundle.spkSig = true := hsigs'.1
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
        inp.bundle.pqspkSig = true := hsigs'.2
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (realPEParams.Q.encaps klrPub (initiateKemCoins tInit)).2,
              vecU8 (realPEParams.Q.encaps klrPub (initiateKemCoins tInit)).1) := by
      dsimp only [P, inp, initiateInput, bundleB, honestBundle, kB, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]
      simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
        beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) !=
          List.replicate 32 0) = true := by
      intro a b
      apply bne_iff_ne.mpr
      intro h0
      have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
          vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
            (realPEParams.C.pubKey (clampScalar b))) := by
        dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
        rw [CryptoVerification.E2E.u8Vec_vecU8]
      rw [h1] at h0
      have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
        have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) = List.replicate 32 0 := by
          decide
        rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
      have hv := congrArg (u8Vec 32) h0
      rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
      exact realCrypto_x25519_ne_zero (u8Vec 32 a) b hv
    have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ikASk spkPriv
    have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
      hnz inp.ekASk meB.idPriv
    have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ekASk spkPriv
    exact initiateKeys_some_of_ok P inp rfl hsig1 hsig2 rfl henc hdh1 hdh2 hdh3
  obtain ⟨dk, hdr, hIK⟩ := hIK_ex
  set rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := CryptoGames.HKDF.bytesToKey32 ((tInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate realPEParams.C coinsA
  set pA := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (realPEParams.C.pubKey (clampScalar spkPriv))).toList
  set sA0 := (((SessionState.new currentVersion idAKey idBKey pA.1
    ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
    spkPubB ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras meA bundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  refine ⟨xA, gA, pA, ck0, pqr0, ephA, ?_, rfl, rfl, rfl, rfl⟩
  have hInitSess :
      initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams) idAKey idBKey
        spkPubB rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion idAKey idBKey pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        spkPubB ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
    dsimp only [initializeInitiatorSession, KeyPair.generate, bundleB, honestBundle,
      kB, keyPairOf, pA, idAKey, idBKey, spkPubB]
    rw [rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
      (CryptoGames.Ratchet.keyToBytesVec32 coinsA) spkPriv]
    rfl
  exact initiateState_eq_of_parts primX meA bundleB tInit hIK hInitSess

noncomputable def xA : RecordExtras :=
  Classical.choose initiateState_some

noncomputable def gA : GhostState Bytes :=
  Classical.choose (Classical.choose_spec initiateState_some)

theorem init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState primX realPEParams .A meA bundleB tInit = some (xA, gA) ∧
      xA.aliceBaseKey = djbKey xA.pending.baseKey.bytes ∧
      gA.party = .A ∧
      gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion idAKey idBKey pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          spkPubB ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec initiateState_some)

/-- Concrete post-`init` initiator `PqParty` (`party = .A`, `peerId = some idBKey`,
`session = some (xA, gA)`). -/
@[expose] noncomputable def stA1 : PqParty :=
  { party := .A
    me := meA
    peerId := some idBKey
    session := some (xA, gA)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

theorem stA1_reachable_raw :
    CryptoVerification.E2E.ReachablePqxdhSession realPEParams meA xA gA := by
  obtain ⟨_, _, _, _, hinit, _, _, _, _⟩ := init_spec
  exact .initiate primX .A meA bundleB tInit xA gA hinit

theorem stA1_reachable :
    ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B) meA xA gA :=
  (reachablePqxdhSessionFor_partyAddress_iff).mpr stA1_reachable_raw

/-- `stA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem stA1_in_domain : PqxdhPartyInSpecDomain realPEParams stA1 := by
  obtain ⟨_, _, _, _, _, _, hparty, _, _⟩ := init_spec
  have hR := stA1_reachable_raw
  have hrec_le :
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => xA) gA).length ≤ 1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq stA1_reachable rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [stA1, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨gA, hR, rfl, rfl⟩, hparty, by omega⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.encodeDir, stA1, List.map_nil,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    have hcap : fileCapBytes = 2097152 := rfl
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · dsimp only
      have htb : CryptoVerification.SignalSession.textBytes (partyAddress .A).text =
          bytesOfString (partyAddress .A).text :=
        LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
      have hlen : (bytesOfString (partyAddress .A).text).length ≤ 8184 := by
        rw [bytesOfString, List.length_map, String.length_toList]
        have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)).2
        omega
      rw [hcap, htb]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]
      have hl : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C meA.idPriv).publicKey.bytes,
           meA.idPriv.toList⟩).length < 256 := by
        have hlen1 : (djbKey (keyPairOf realPEParams.C meA.idPriv).publicKey.bytes).length = 33 := by
          simp [djbKey, List.Vector.toList_length]
        have hlen2 : meA.idPriv.toList.length = 32 := List.Vector.toList_length _
        have hne1 : djbKey (keyPairOf realPEParams.C meA.idPriv).publicKey.bytes ≠ [] := by
          intro h0; simp [h0] at hlen1
        have hne2 : meA.idPriv.toList ≠ [] := by
          intro h0; simp [h0] at hlen2
        dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
          CryptoVerification.RecordCodecs.encodeProto3BytesField]
        simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
          List.length_append, hlen1, hlen2]
        decide
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
    · dsimp only; rw [hcap]
      have hl : idBKey.serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

/-- Any `PreKeyMessageFields` whose `baseKey` equals `xA.pending.baseKey.bytes` matches
`stA1`'s active session via `PqSessionMatches`. -/
theorem stA1_pqSessionMatches_of_baseKey (m : PreKeyMessageFields)
    (hb : m.baseKey = xA.pending.baseKey.bytes) :
    ∀ x g, stA1.session = some (x, g) → PqSessionMatches x g m := by
  intro x g hEq
  simp only [stA1, Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, _, habk, _, _, hsess⟩ := init_spec
  refine ⟨by rw [habk, hb], ?_⟩
  rw [hsess]; rfl

/-- Flips bit 0 of byte 0 of a 32-byte vector, producing a provably distinct 32-byte vector
for untrusted-identity witnesses (`Synthetic/Bug06`). -/
@[expose] def flipByte0 (v : List.Vector (BitVec 8) 32) : List.Vector (BitVec 8) 32 :=
  match v with
  | ⟨b :: bs, hl⟩ => ⟨(b ^^^ 1#8) :: bs, by simpa using hl⟩
  | ⟨[], hl⟩ => absurd hl (by decide)

theorem flipByte0_ne (v : List.Vector (BitVec 8) 32) : flipByte0 v ≠ v := by
  rcases v with ⟨l, hl⟩
  cases l with
  | nil => cases hl
  | cons b bs =>
    intro hEq
    have hList := congrArg List.Vector.toList hEq
    simp only [flipByte0, List.Vector.toList] at hList
    have hb : b ^^^ 1#8 = b := (List.cons.inj hList).1
    have hne : ∀ x : BitVec 8, x ^^^ 1#8 ≠ x := by decide
    exact hne b hb

theorem stA1_promotedCloneShape :
    BugInjection.Proofs.Computational.SynOpk.MdpCommon.PromotedCloneShape
      (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession
        (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf xA gA)) := by
  obtain ⟨pA, ck0, pqr0, ephA, hinit, habk, _, _, hsess⟩ := init_spec
  have hkyb := initiateState_kyber_some primX meA bundleB tInit xA gA hinit
  obtain ⟨ct, hct⟩ := hkyb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession
      (LibsignalBinary.Proofs.Cli.Spec.pqSessionOf xA gA)).localIdentityPublic ≠ []
    dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess]
    change idAKey.serialize ≠ []
    intro h0; have := congrArg List.length h0; simp [IdentityKey.serialize, PublicKey.serialize] at this
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess]
    change idBKey.serialize ≠ []
    intro h0; have := congrArg List.length h0; simp [IdentityKey.serialize, PublicKey.serialize] at this
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess]
    change keyToBytes32 pA.1 ≠ []
    intro h0; have := congrArg List.length h0; simp [keyToBytes32] at this
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [habk]; intro h0; cases h0
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess]
    exact BugInjection.Proofs.Computational.SynOpk.SpqrRecvGt.spqrV1Init_ne_nil
      realPEParams.C.F realPEParams.Q.K .a2b pqr0
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess]; exact ⟨_, rfl⟩
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess]; exact ⟨_, rfl⟩
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess]
    refine ⟨_, rfl, ?_⟩
    intro h0; cases h0
  · dsimp only [LibsignalBinary.Proofs.Protocol.DefsLayout.ProtoSessionData.ofSession,
      LibsignalBinary.Proofs.Cli.Spec.pqSessionOf]
    rw [hsess, hct]
    refine ⟨_, rfl, ?_⟩
    intro h0; cases h0

end BugInjection.Proofs.Computational.SynOpk.PromotedFixture
