/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.E2E.ComposedBinaryLinkV1
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.Entry.CliPqDirRoundtrip
import LibsignalBinary.UntrustedSpecs.E2E.Pqxdh
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs

/-!
# Shared Image-Free `init` Refutation Carrier & Witnesses for `Natural/Bug06` & `Natural/Bug34`

Provides:
1. `binaryRefinementRefuted_of_init_ne`: single-call `init` refutation carrier lifting any
   divergence of `cliRun elf (pqInitInputs realPEParams st b t)` from `pqxdhExpectedOutcome`
   to `BugInjection.Computational.BinaryRefinementRefuted`.
2. `natStA0` and `nat_stA0_in_domain`: empty pre-`init` initiator `PqParty` in spec domain.
3. `natKlrPub_kyber_term`: 3-block `Kyber1024EncapsTerminates natKlrPub.toList` certificate
   (`rfl_kernel` on all 16 `(i, j)` entries with `rho = 0^32`, zero `Symbolic` imports).
4. **`Natural/Bug06` pure witness** (`nat06BadBundle`, `nat06Tape`): valid SPK signature,
   non-canonical Kyber signature `0x60^64` rejected immediately by `xeddsaVerifyRef` (`rfl`),
   so clean `pqInitModel` rejects (`exit 1`) while any mutant `exit 0` refutes refinement.
5. **`Natural/Bug34` pure witness** (`natBundleB`, `nat34Tape`): valid SPK and Kyber
   signatures, distinct clamped X25519 keys `0^32` (ephemeral base key) vs `0x08 ‖ 0^31`
   (sending ratchet key) separated algebraically via Curve25519 Edwards coordinates, proving
   that writing `alice_base_key := srk.publicKey.serialize` produces a distinct serialized
   session record at `sessions/<bob>` from clean `pqInitModel`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.SharedInitCarrier

open Arm64.Process (ElfImage bytesOfString)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519PubFromSecretRef x25519Pubkey)
open CryptoGames.MLKEM (
  Kyber1024EncapsTerminates Shake128MatrixTerminates Shake128SeedTerminates
  parseRej12Candidates shake128FirstBlocks
)
open CryptoGames.LibsignalSession (
  IdentityKey KeyPair PublicKey SessionState currentVersion
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PreKeyBundleFields RecordExtras UnreachedPqxdhPrimitives
  bytesField djbKey encStateUnderExtras encodeRecordUnderExtras honestBundle
  initiateInput initiateKemCoins initiateState initiateTapeLen initiatorRecordExtras
  keyPairOf kyberKey lenField modelPrims msgField ofU8 pqxdhSpqrSession toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  Inputs Outcome PqParty PqxdhPartyInSpecDomain cliRun encodeDir fileCapBytes
  filesOf partyAddress pqInitInputs pqInitModel pqxdhExpectedOutcome
  realPEParams sessionFile
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  arrayGetDFast_eq keccakAbsorbFast keccakAbsorbFast_eq
  keccakSqueezeBlocksFast keccakSqueezeBlocksFast_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs (
  parseRej12CandidatesFast
)
open LibsignalBinary.Proofs.Common.RflKernel
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natKB natKlrPub natMeA natMeB natSpkPriv natTInit realCrypto_x25519_ne_zero
  vecU8_realXeddsaSignVec
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

/-- Concrete `UnreachedPqxdhPrimitives` (defined locally for `Bug06`/`Bug34` witnesses). -/
noncomputable def natXInit : UnreachedPqxdhPrimitives :=
  CryptoVerification.E2E.realUnreachedPrims
    (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

/-- Valid XEdDSA signature by Bob over `natSpkPriv`'s public key. -/
noncomputable def natSpkSigInit : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec natMeB.idPriv
    (djbKey (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

/-- Valid XEdDSA signature by Bob over `natKlrPub`. -/
noncomputable def natKlrSigInit : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec natMeB.idPriv
    (kyberKey natKlrPub) (List.Vector.replicate 64 0#8)

/-- Honest responder pre-key bundle for Bob (`Bug34`). -/
@[expose] noncomputable def natBundleBInit : PreKeyBundleFields :=
  honestBundle realPEParams.C natMeB natKB natSpkSigInit natKlrSigInit

/-! ## 1. Single-Call `init` Refutation Carrier & Pre-`init` Party `natStA0` -/

/-- Any single `init` execution whose outcome differs from `pqxdhExpectedOutcome` at `natX`
unconditionally refutes `CliPqxdhBinaryCorrect` (`BinaryRefinementRefuted`). -/
theorem binaryRefinementRefuted_of_init_ne {elfBytes : List (BitVec 8)} {elf : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok elf)
    (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st) (hsess : st.session = none)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen)
    {oBug : Outcome}
    (hrun : cliRun elf (pqInitInputs realPEParams st b t) = some oBug)
    (hne : oBug ≠ pqxdhExpectedOutcome realPEParams (pqInitInputs realPEParams st b t)
      (pqInitModel natXInit realPEParams st b t)) :
    BugInjection.Computational.BinaryRefinementRefuted elfBytes := by
  intro ⟨elf', hparse', hCorr⟩
  have helf : elf' = elf := Except.ok.inj (hparse'.symm.trans hparse)
  subst helf
  have h1 := ((hCorr natXInit).1 st hdom).1 b t hsess
  rcases h1 with ⟨o', hrun', heq⟩ | ⟨hnone, _⟩
  · have hEqO : oBug = o' := Option.some.inj (hrun.symm.trans hrun')
    exact hne (hEqO.trans heq)
  · rw [hrun] at hnone; cases hnone

/-- Clean pre-`init` initiator party (`session = none`, `peerId = none`). -/
@[expose] def natStA0 : PqParty :=
  { party := .A
    me := natMeA
    peerId := none
    session := none
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- `natStA0` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat_stA0_in_domain : PqxdhPartyInSpecDomain realPEParams natStA0 := by
  refine ⟨(fun _ _ h => by cases h), ?_, List.nodup_nil, List.nodup_nil,
    List.nodup_nil, List.nodup_nil⟩
  intro f hf
  simp only [encodeDir, natStA0, List.map_nil, List.flatten_nil, List.append_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hf
  have hcap : fileCapBytes = 2097152 := rfl
  rcases hf with rfl | rfl | rfl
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
        ⟨djbKey (keyPairOf realPEParams.C natMeA.idPriv).publicKey.bytes,
         natMeA.idPriv.toList⟩).length < 256 := by
      have hlen1 :
          (djbKey (keyPairOf realPEParams.C natMeA.idPriv).publicKey.bytes).length = 33 := by
        simp [djbKey, List.Vector.toList_length]
      have hlen2 : natMeA.idPriv.toList.length = 32 := List.Vector.toList_length _
      have hne1 : djbKey (keyPairOf realPEParams.C natMeA.idPriv).publicKey.bytes ≠ [] := by
        intro h0; simp [h0] at hlen1
      have hne2 : natMeA.idPriv.toList ≠ [] := by
        intro h0; simp [h0] at hlen2
      dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
        CryptoVerification.RecordCodecs.encodeProto3BytesField]
      simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
        List.length_append, hlen1, hlen2]
      decide
    exact ⟨by omega, fun _ => by omega⟩
  · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩

/-! ## 2. 3-Block `Kyber1024EncapsTerminates` Certificate for `natKlrPub` -/

private def check3BlocksTerm (seed34 : List (BitVec 8)) : Bool :=
  let s0 := keccakAbsorbFast 21 0x1f#8 seed34
  let bs := keccakSqueezeBlocksFast 21 3 s0
  decide (256 ≤ (parseRej12CandidatesFast bs).length)

private def zeroRho32 : List (BitVec 8) := List.replicate 32 0#8

private theorem natKlr_mat_3blk_ok :
    (List.range 4).all (fun i =>
      (List.range 4).all (fun j =>
        check3BlocksTerm (zeroRho32 ++ [BitVec.ofNat 8 i, BitVec.ofNat 8 j]))) = true := by
  rfl_kernel

private theorem parseRej12CandidatesFast_eq (bs : List (BitVec 8)) :
    parseRej12CandidatesFast bs = parseRej12Candidates bs := by
  unfold parseRej12Candidates
  have hsz : bs.toArray.size = bs.length := rfl
  have hg (i : Nat) : bs.toArray.getD i 0#8 = bs.getD i 0#8 :=
    (arrayGetDFast_eq bs.toArray i 0#8).symm
  simp only [hsz, hg]
  suffices ∀ n (xs : List (BitVec 8)), xs.length = n →
      parseRej12CandidatesFast xs =
        ((List.range (xs.length / 3)).map fun t =>
          let b0 := (xs.getD (3 * t) 0#8).toNat
          let b1 := (xs.getD (3 * t + 1) 0#8).toNat
          let b2 := (xs.getD (3 * t + 2) 0#8).toNat
          let d1 := b0 + 256 * (b1 % 16)
          let d2 := (b1 / 16) + 16 * b2
          (if d1 < CryptoGames.MLKEM.mlkemQ then [d1] else []) ++
            (if d2 < CryptoGames.MLKEM.mlkemQ then [d2] else [])).flatten from
    this bs.length bs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro xs hlen
    rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · simp [parseRej12CandidatesFast]
    · have hdiv : (b0 :: b1 :: b2 :: rest).length / 3 = rest.length / 3 + 1 := by
        simp; omega
      simp only [parseRej12CandidatesFast, hdiv, List.range_succ_eq_map, List.map_cons,
        List.flatten_cons, List.map_map, List.append_assoc]
      congr 2
      rw [ih rest.length (by simp at hlen; omega) rest rfl]
      congr 1

private theorem check3BlocksTerm_sound {seed34 : List (BitVec 8)}
    (h : check3BlocksTerm seed34 = true) :
    Shake128SeedTerminates seed34 := by
  unfold check3BlocksTerm at h
  rw [decide_eq_true_eq, parseRej12CandidatesFast_eq] at h
  have hsq : keccakSqueezeBlocksFast 21 3 (keccakAbsorbFast 21 0x1f#8 seed34) =
      shake128FirstBlocks seed34 3 := by
    unfold shake128FirstBlocks
    rw [← keccakAbsorbFast_eq, ← keccakSqueezeBlocksFast_eq 21 3]
  rw [hsq] at h
  exact ⟨0, h⟩

/-- Certifies `Kyber1024EncapsTerminates natKlrPub.toList` in 3 SHAKE-128 blocks per entry. -/
theorem natKlrPub_kyber_term : Kyber1024EncapsTerminates natKlrPub.toList := by
  have hrho : (natKlrPub.toList.drop 1536).take 32 = zeroRho32 := by decide
  have htake : zeroRho32.take 32 = zeroRho32 := by decide
  unfold Kyber1024EncapsTerminates Shake128MatrixTerminates
  rw [hrho, htake]
  intro i j hi hj
  have hrow := List.all_eq_true.mp natKlr_mat_3blk_ok i (List.mem_range.mpr hi)
  have hent := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  exact check3BlocksTerm_sound hent

/-! ## 3. `Natural/Bug06` Pure Witness (Invalid Kyber Pre-Key Signature) -/

/-- Non-canonical 64-byte Kyber signature with high-range bits `0x60` set in byte `63`. -/
@[expose] def nat06BadKpkSig : List.Vector (BitVec 8) 64 :=
  List.Vector.replicate 64 0x60#8

/-- Pre-key bundle with a valid SPK signature and an invalid Kyber pre-key signature. -/
@[expose] noncomputable def nat06BadBundle : PreKeyBundleFields :=
  honestBundle realPEParams.C natMeB natKB natSpkSigInit nat06BadKpkSig

/-- Concrete `init` input for `Natural/Bug06`. -/
@[expose] noncomputable def nat06InitInp : Inputs :=
  pqInitInputs realPEParams natStA0 nat06BadBundle natTInit

/-- `nat06BadBundle`'s SPK signature verifies under `natXInit`/`realPEParams`. -/
theorem nat06_spkSig_verifies :
    (modelPrims natXInit realPEParams).sigVerify (vecU8 nat06BadBundle.idPub)
      (SignalPqxdh.encodeEC (vecU8 nat06BadBundle.spkPub))
      (vecU8 nat06BadBundle.spkSig) = true := by
  have hik_pk : vecU8 (keyPairOf realPEParams.C natMeB.idPriv).publicKey.bytes =
      natXInit.sigPkGen (vecU8 natMeB.idPriv) := by
    change vecU8 (x25519PubFromSecretRef (clampScalar natMeB.idPriv)) =
      vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 natMeB.idPriv))))
    rw [CryptoVerification.E2E.u8Vec_vecU8]
  dsimp only [nat06BadBundle, honestBundle, natKB, natSpkSigInit]
  rw [vecU8_realXeddsaSignVec, hik_pk]
  have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes) =
      toU8 (djbKey (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes) := rfl
  rw [hec]
  exact Computational.Proofs.LibsignalCli.ConcreteX25519Prims.realXeddsaSign_correct _ _ _ _

/-- `natBundleBInit`'s Kyber pre-key signature verifies under `natXInit`/`realPEParams`. -/
theorem natBundleBInit_kpkSig_verifies :
    (modelPrims natXInit realPEParams).sigVerify (vecU8 natBundleBInit.idPub)
      (SignalPqxdh.encodeKEM (vecU8 natBundleBInit.kpkPub))
      (vecU8 natBundleBInit.kpkSig) = true := by
  have hik_pk : vecU8 (keyPairOf realPEParams.C natMeB.idPriv).publicKey.bytes =
      natXInit.sigPkGen (vecU8 natMeB.idPriv) := by
    change vecU8 (x25519PubFromSecretRef (clampScalar natMeB.idPriv)) =
      vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 natMeB.idPriv))))
    rw [CryptoVerification.E2E.u8Vec_vecU8]
  dsimp only [natBundleBInit, honestBundle, natKB, natKlrSigInit]
  rw [vecU8_realXeddsaSignVec, hik_pk]
  have hkem : SignalPqxdh.encodeKEM (vecU8 natKlrPub) = toU8 (kyberKey natKlrPub) := rfl
  rw [hkem]
  exact Computational.Proofs.LibsignalCli.ConcreteX25519Prims.realXeddsaSign_correct _ _ _ _

/-- `rootCreateChain` succeeds on any honest X25519 key pair under `realPEParams.C`. -/
theorem nat_rootCreateChain_honest (rk : BitVec 256) (ourRaw theirRaw : List.Vector (BitVec 8) 32) :
    CryptoGames.LibsignalSession.rootCreateChain realPEParams.C rk
      (keyPairOf realPEParams.C theirRaw).publicKey
      (keyPairOf realPEParams.C ourRaw).privateKey =
    .ok (let p := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk
           (realPEParams.C.X (clampScalar ourRaw) (realPEParams.C.pubKey (clampScalar theirRaw))).toList
         (p.1, ⟨p.2, 0#32⟩)) :=
  CryptoVerification.E2E.rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero
    rk ourRaw theirRaw

/-- `nat06BadBundle`'s Kyber signature is rejected immediately by `xeddsaVerifyRef` (`sig[63] & 0x60 ≠ 0`). -/
theorem nat06_kpkSig_rejects :
    (modelPrims natXInit realPEParams).sigVerify (vecU8 nat06BadBundle.idPub)
      (SignalPqxdh.encodeKEM (vecU8 nat06BadBundle.kpkPub))
      (vecU8 nat06BadBundle.kpkSig) = false := by
  rw [LibsignalBinary.UntrustedSpecs.E2E.Pqxdh.modelPrims_sigVerify_eq_ref]
  unfold SignalPqxdh.xeddsaVerifyRef
  have hbit : (((vecU8 nat06BadKpkSig).getD 63 0 &&& 0x60) == 0) = false := by decide
  simp only [nat06BadBundle, honestBundle, hbit, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem pqInitModel_reject_of_kpkSig_false
    {X : UnreachedPqxdhPrimitives} {W : CryptoVerification.E2E.PEParams}
    {st : PqParty} {b : PreKeyBundleFields} {t : List.Vector (BitVec 8) initiateTapeLen}
    (hpeer : st.peerId = none)
    (hspk : (modelPrims X W).sigVerify (vecU8 b.idPub)
      (SignalPqxdh.encodeEC (vecU8 b.spkPub)) (vecU8 b.spkSig) = true)
    (hkpk : (modelPrims X W).sigVerify (vecU8 b.idPub)
      (SignalPqxdh.encodeKEM (vecU8 b.kpkPub)) (vecU8 b.kpkSig) = false) :
    pqInitModel X W st b t = some none := by
  have hkeys : SignalPqxdh.Model.initiateKeys (modelPrims X W)
      (initiateInput W st.me b t) = none := by
    unfold SignalPqxdh.Model.initiateKeys
    dsimp only [initiateInput]
    simp only [bind, Option.bind, guard, Pure.pure, hspk, hkpk,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  unfold pqInitModel PqParty.trusts
  rw [hpeer]
  dsimp only [initiateState]
  rw [hkeys]
  rfl

/-- Clean `pqInitModel` rejects `nat06BadBundle` (returns `some none`, i.e., `exit 1`). -/
theorem nat06_init_model_rejects :
    pqInitModel natXInit realPEParams natStA0 nat06BadBundle natTInit = some none :=
  pqInitModel_reject_of_kpkSig_false rfl nat06_spkSig_verifies nat06_kpkSig_rejects

/-- Any exit-`0` execution on `nat06InitInp` strictly disagrees with `pqxdhExpectedOutcome`. -/
theorem nat06_expected_ne_exit0 (fs : String → Option (List (BitVec 8))) :
    Outcome.exited 0 [] fs ≠
      pqxdhExpectedOutcome realPEParams nat06InitInp
        (pqInitModel natXInit realPEParams natStA0 nat06BadBundle natTInit) := by
  rw [nat06_init_model_rejects]
  intro h
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at h
  cases h

/-! ## 4. `Natural/Bug34` Pure Witness (`ek.publicKey ≠ srk.publicKey` in `alice_base_key`) -/

/-- Ephemeral base-key seed `0^32` (clamped scalar `2^254`). -/
@[expose] def nat34EkRaw : List.Vector (BitVec 8) 32 :=
  List.Vector.replicate 32 0#8

/-- Sending ratchet key seed `0x08 ‖ 0^31` (clamped scalar `2^254 + 8`). -/
@[expose] def nat34SrkRaw : List.Vector (BitVec 8) 32 :=
  ⟨8#8 :: List.replicate 31 0#8, by decide⟩

/-- 192-byte `init` tape with `ek = 0^32`, `kemCoins = 0^128`, `srk = 0x08 ‖ 0^31`. -/
@[expose] def nat34Tape : List.Vector (BitVec 8) initiateTapeLen :=
  ⟨List.replicate 160 0#8 ++ (8#8 :: List.replicate 31 0#8), by decide⟩

/-- Concrete `init` input for `Natural/Bug34`. -/
@[expose] noncomputable def nat34InitInp : Inputs :=
  pqInitInputs realPEParams natStA0 natBundleBInit nat34Tape

/-- Fold a residue `r < edOrderL` into `[0, (edOrderL - 1) / 2]` so opposite Edwards points
share one canonical representative. -/
@[expose] def foldHalf (r : Nat) : Nat :=
  if 2 * r ≤ VerifiedLibraries.Common.edOrderL then r
  else VerifiedLibraries.Common.edOrderL - r

/-- Pure Curve25519 subgroup injectivity: equal X25519 public keys derived from clamped 32-byte
raw secrets `a1, a2` imply equal folded scalar residues `foldHalf (clampScalar aᵢ % edOrderL)`. -/
theorem foldHalf_eq_of_pubKey_eq {a1 a2 : List.Vector (BitVec 8) 32}
    (heq : realPEParams.C.pubKey (clampScalar a1) = realPEParams.C.pubKey (clampScalar a2)) :
    foldHalf (VerifiedLibraries.Common.clampScalar a1.toList % VerifiedLibraries.Common.edOrderL) =
      foldHalf (VerifiedLibraries.Common.clampScalar a2.toList % VerifiedLibraries.Common.edOrderL) := by
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards in
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational in
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec in
  open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder in
  have hbytes : x25519Pubkey a1.toList = x25519Pubkey a2.toList := by
    have h1 := LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_clampScalar_eq a1
    have h2 := LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref.x25519PubFromSecretRef_clampScalar_eq a2
    have hv : (x25519PubFromSecretRef a1).toList = (x25519PubFromSecretRef a2).toList := by
      rw [← h1, ← h2]; exact congrArg List.Vector.toList heq
    unfold x25519PubFromSecretRef at hv; exact hv
  have hP := edOnCurve_edBasepoint
  have hordB : edNatSmul VerifiedLibraries.Common.edOrderL VerifiedLibraries.Common.edBasepoint =
      VerifiedLibraries.Common.edZero := edNatSmul_edOrderL_edBasepoint
  have hu_eq :
      edToMontU (edNatSmul (VerifiedLibraries.Common.clampScalar a1.toList)
        VerifiedLibraries.Common.edBasepoint) =
      edToMontU (edNatSmul (VerifiedLibraries.Common.clampScalar a2.toList)
        VerifiedLibraries.Common.edBasepoint) := by
    rw [x25519Pubkey_eq_edNatSmul, x25519Pubkey_eq_edNatSmul] at hbytes
    have hp_lt : VerifiedLibraries.Common.p25519 < 256 ^ 32 := by
      unfold VerifiedLibraries.Common.p25519; decide +kernel
    have hinj := congrArg VerifiedLibraries.Common.leBytesToNat hbytes
    rwa [leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans (edToMontU_lt _) hp_lt),
         leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans (edToMontU_lt _) hp_lt)] at hinj
  have hfold : ∀ {n : Nat}, n < VerifiedLibraries.Common.edOrderL →
      edToMontU (edNatSmul n VerifiedLibraries.Common.edBasepoint) =
        edToMontU (edNatSmul (foldHalf n) VerifiedLibraries.Common.edBasepoint) := fun {n} hlt => by
    unfold foldHalf; split
    · rfl
    · have hm_on := edOnCurve_edNatSmul (VerifiedLibraries.Common.edOrderL - n) hP
      have hsum : VerifiedLibraries.Common.edAdd (edNatSmul n VerifiedLibraries.Common.edBasepoint)
          (edNatSmul (VerifiedLibraries.Common.edOrderL - n) VerifiedLibraries.Common.edBasepoint) =
          VerifiedLibraries.Common.edZero := by
        rw [← edNatSmul_add n _ hP, Nat.add_sub_of_le (Nat.le_of_lt hlt), hordB]
      have h1 := congrArg (fun Q => VerifiedLibraries.Common.edAdd Q
        (VerifiedLibraries.Common.edNeg (edNatSmul (VerifiedLibraries.Common.edOrderL - n)
          VerifiedLibraries.Common.edBasepoint))) hsum
      rw [edAdd_assoc (edOnCurve_edNatSmul n hP) hm_on (edOnCurve_edNeg hm_on),
          edAdd_edNeg_self hm_on, edAdd_edZero (edOnCurve_edNatSmul n hP),
          edZero_edAdd (edOnCurve_edNeg hm_on)] at h1
      rw [h1, edToMontU_edNeg]
  have hhalf_eq : 2 * ((VerifiedLibraries.Common.edOrderL - 1) / 2) =
      VerifiedLibraries.Common.edOrderL - 1 := by
    unfold VerifiedLibraries.Common.edOrderL; decide +kernel
  have hle : ∀ {r : Nat}, r < VerifiedLibraries.Common.edOrderL →
      foldHalf r ≤ (VerifiedLibraries.Common.edOrderL - 1) / 2 := fun {r} hr => by
    unfold foldHalf; split <;> omega
  have hr1 := Nat.mod_lt (VerifiedLibraries.Common.clampScalar a1.toList) edOrderL_pos
  have hr2 := Nat.mod_lt (VerifiedLibraries.Common.clampScalar a2.toList) edOrderL_pos
  have hf1_le := hle hr1; have hf2_le := hle hr2
  have hL256 := edOrderL_lt_two_pow_256
  rw [← edNatSmul_mod_edOrderL_edBasepoint (VerifiedLibraries.Common.clampScalar a1.toList),
      ← edNatSmul_mod_edOrderL_edBasepoint (VerifiedLibraries.Common.clampScalar a2.toList),
      hfold hr1, hfold hr2,
      ← edSmul_eq_edNatSmul (by omega : foldHalf _ < 2 ^ 256) hP,
      ← edSmul_eq_edNatSmul (by omega : foldHalf _ < 2 ^ 256) hP] at hu_eq
  exact (edToMontU_edSmul_edBasepoint_eq_iff hf1_le hf2_le).mp hu_eq

private theorem nat34_foldHalf_ne :
    foldHalf (VerifiedLibraries.Common.clampScalar nat34EkRaw.toList % VerifiedLibraries.Common.edOrderL) ≠
      foldHalf (VerifiedLibraries.Common.clampScalar nat34SrkRaw.toList % VerifiedLibraries.Common.edOrderL) := by
  decide

/-- The ephemeral base key (`0^32`) and sending ratchet key (`0x08 ‖ 0^31`) derive distinct
serialized X25519 public keys (pure Curve25519 subgroup algebra, zero scalar-mul evaluation). -/
theorem nat34_ek_ne_srk :
    (keyPairOf realPEParams.C nat34EkRaw).publicKey.serialize ≠
      (keyPairOf realPEParams.C nat34SrkRaw).publicKey.serialize := fun hser =>
  nat34_foldHalf_ne (foldHalf_eq_of_pubKey_eq (List.Vector.eq _ _ (List.cons.inj hser).2))

/-- Two `SessionRecordStructure` encodings that share every field except non-empty equal-length
`aliceBaseKey` bytes are unequal whenever those `aliceBaseKey` bytes differ. -/
theorem encodeRecordUnderExtras_aliceBaseKey_ne {x : RecordExtras} {g : CryptoGames.LibsignalSession.GhostState Bytes}
    {k1 k2 : Bytes} (hl : k1.length = k2.length) (hne1 : k1 ≠ []) (hne2 : k2 ≠ [])
    (hdiff : k1 ≠ k2) :
    encodeRecordUnderExtras (fun _ => { x with aliceBaseKey := k1 }) g ≠
      encodeRecordUnderExtras (fun _ => { x with aliceBaseKey := k2 }) g := by
  intro heq
  have hbf_len : (bytesField 13 k1).length = (bytesField 13 k2).length := by
    simp [bytesField, lenField, hne1, hne2, hl]
  have hbody_len :
      (encStateUnderExtras { x with aliceBaseKey := k1 } g.session).length =
      (encStateUnderExtras { x with aliceBaseKey := k2 } g.session).length := by
    unfold encStateUnderExtras
    simp only [List.length_append, hbf_len]
  simp only [encodeRecordUnderExtras, msgField, lenField] at heq
  rw [hbody_len] at heq
  have hbody :
      encStateUnderExtras { x with aliceBaseKey := k1 } g.session =
      encStateUnderExtras { x with aliceBaseKey := k2 } g.session :=
    List.append_cancel_left heq
  unfold encStateUnderExtras at hbody
  simp only [List.append_assoc] at hbody
  have h11 : bytesField 13 k1 = bytesField 13 k2 := by
    have h1 := List.append_cancel_left hbody
    have h2 := List.append_cancel_left h1
    have h3 := List.append_cancel_left h2
    have h4 := List.append_cancel_left h3
    have h5 := List.append_cancel_left h4
    have h6 := List.append_cancel_left h5
    have h7 := List.append_cancel_left h6
    have h8 := List.append_cancel_left h7
    have h9 := List.append_cancel_left h8
    have h10 := List.append_cancel_left h9
    exact List.append_cancel_right h10
  simp only [bytesField, lenField, hne1, hne2, ↓reduceIte, hl] at h11
  exact hdiff (List.append_cancel_left h11)

private theorem initiateState_some_aliceBaseKey_abstract
    (X : UnreachedPqxdhPrimitives) (W : CryptoVerification.E2E.PEParams)
    (meA meB : LocalIdentity) (kb : CryptoVerification.E2E.ResponderPreKeySecrets)
    (spkSig klrSig : List.Vector (BitVec 8) 64)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (ekRaw : List.Vector (BitVec 8) 32)
    (hXnz : ∀ a b, W.C.X (clampScalar a) (W.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8)
    (hopk : kb.opk = none)
    (htake : tInit.toList.take 32 = ekRaw.toList)
    (hspk : (modelPrims X W).sigVerify
      (vecU8 (honestBundle W.C meB kb spkSig klrSig).idPub)
      (SignalPqxdh.encodeEC (vecU8 (honestBundle W.C meB kb spkSig klrSig).spkPub))
      (vecU8 (honestBundle W.C meB kb spkSig klrSig).spkSig) = true)
    (hkpk : (modelPrims X W).sigVerify
      (vecU8 (honestBundle W.C meB kb spkSig klrSig).idPub)
      (SignalPqxdh.encodeKEM (vecU8 (honestBundle W.C meB kb spkSig klrSig).kpkPub))
      (vecU8 (honestBundle W.C meB kb spkSig klrSig).kpkSig) = true) :
    let bundleB := honestBundle W.C meB kb spkSig klrSig
    ∃ (x : RecordExtras) (g : CryptoGames.LibsignalSession.GhostState Bytes),
      initiateState X W .A meA bundleB tInit = some (x, g) ∧
      x.aliceBaseKey = (keyPairOf W.C ekRaw).publicKey.serialize := by
  intro bundleB
  have hIK_ex : ∃ dk hdr,
      SignalPqxdh.Model.initiateKeys (modelPrims X W)
        (initiateInput W meA bundleB tInit) = some (dk, hdr) ∧
      u8Vec 32 hdr.ekAPk = (keyPairOf W.C ekRaw).publicKey.bytes := by
    set P := modelPrims X W
    set inp := initiateInput W meA bundleB tInit
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (W.Q.encaps kb.kpkPub (initiateKemCoins tInit)).2,
              vecU8 (W.Q.encaps kb.kpkPub (initiateKemCoins tInit)).1) := by
      dsimp only [P, inp, initiateInput, bundleB, honestBundle, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]
      simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
        beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (W.C.pubKey (clampScalar b))) !=
          List.replicate 32 0) = true := by
      intro a b
      apply bne_iff_ne.mpr
      intro h0
      have h1 : P.x25519 a (vecU8 (W.C.pubKey (clampScalar b))) =
          vecU8 (W.C.X (clampScalar (u8Vec 32 a))
            (W.C.pubKey (clampScalar b))) := by
        dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
        rw [CryptoVerification.E2E.u8Vec_vecU8]
      rw [h1] at h0
      have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
        have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) =
            List.replicate 32 0 := by decide
        rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
      have hv := congrArg (u8Vec 32) h0
      rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
      exact hXnz (u8Vec 32 a) b hv
    have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ikASk kb.spkPriv
    have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
      hnz inp.ekASk meB.idPriv
    have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ekASk kb.spkPriv
    have hopkB : inp.bundle.opkB? = none := by
      simp [inp, initiateInput, bundleB, honestBundle, hopk]
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
        inp.bundle.spkSig = true := hspk
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
        inp.bundle.pqspkSig = true := hkpk
    unfold SignalPqxdh.Model.initiateKeys
    simp only [bind, Option.bind, guard, Pure.pure, hsig1, hsig2, henc, hdh1, hdh2, hdh3,
      ↓reduceIte, show inp.trustedPeer = true from rfl, hopkB, Option.map_none,
      SignalPqxdh.dhOptNonZero]
    refine ⟨_, _, rfl, ?_⟩
    dsimp only [P, inp, initiateInput, modelPrims, CryptoVerification.E2E.blockLevelPrims,
      keyPairOf]
    rw [CryptoVerification.E2E.u8Vec_vecU8]
    have htake32 : u8Vec 32 (toU8 (tInit.toList.take 32)) = ekRaw := by
      rw [htake]
      exact CryptoVerification.E2E.u8Vec_vecU8 ekRaw
    rw [htake32]
  obtain ⟨dk, hdr, hIK, hek⟩ := hIK_ex
  set rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := CryptoGames.HKDF.bytesToKey32 ((tInit.toList.drop 160).take 32)
  set idA_key : IdentityKey := ⟨(keyPairOf W.C meA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bundleB.idPub⟩⟩
  have hInitSess :
      ∃ st, CryptoGames.LibsignalSession.initializeInitiatorSession W.C
        (pqxdhSpqrSession W) idA_key idB_key ⟨bundleB.spkPub⟩
        rk0 ck0 pqr0 coinsA = .ok st := by
    dsimp only [CryptoGames.LibsignalSession.initializeInitiatorSession, KeyPair.generate,
      bundleB, honestBundle, keyPairOf]
    rw [CryptoVerification.E2E.rootCreateChain_honest W.C
      hXnz rk0 (CryptoGames.Ratchet.keyToBytesVec32 coinsA) kb.spkPriv]
    exact ⟨_, rfl⟩
  obtain ⟨st, hst⟩ := hInitSess
  refine ⟨initiatorRecordExtras meA bundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
    ⟨.A, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩, ?_, ?_⟩
  · unfold initiateState; rw [hIK]; dsimp only; rw [hst]
  · dsimp only [initiatorRecordExtras]; rw [hek]

/-- Clean `initiateState` succeeds on `(natBundleBInit, nat34Tape)` with `x.aliceBaseKey` equal to the
ephemeral base key `nat34EkRaw`'s serialized public key. -/
theorem nat34_initiateState_some :
    ∃ (x : RecordExtras) (g : CryptoGames.LibsignalSession.GhostState Bytes),
      initiateState natXInit realPEParams .A natMeA natBundleBInit nat34Tape = some (x, g) ∧
      x.aliceBaseKey = (keyPairOf realPEParams.C nat34EkRaw).publicKey.serialize := by
  have hspk : (modelPrims natXInit realPEParams).sigVerify
      (vecU8 natBundleBInit.idPub)
      (SignalPqxdh.encodeEC (vecU8 natBundleBInit.spkPub))
      (vecU8 natBundleBInit.spkSig) = true := by
    have hik_pk : vecU8 (keyPairOf realPEParams.C natMeB.idPriv).publicKey.bytes =
        natXInit.sigPkGen (vecU8 natMeB.idPriv) := by
      change vecU8 (x25519PubFromSecretRef (clampScalar natMeB.idPriv)) =
        vecU8 (x25519PubFromSecretRef (clampScalar (u8Vec 32 (vecU8 natMeB.idPriv))))
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    dsimp only [natBundleBInit, honestBundle, natKB, natSpkSigInit]
    rw [vecU8_realXeddsaSignVec, hik_pk]
    have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes) =
        toU8 (djbKey (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes) := rfl
    rw [hec]
    exact Computational.Proofs.LibsignalCli.ConcreteX25519Prims.realXeddsaSign_correct _ _ _ _
  exact initiateState_some_aliceBaseKey_abstract natXInit realPEParams natMeA natMeB natKB
    natSpkSigInit natKlrSigInit nat34Tape nat34EkRaw realCrypto_x25519_ne_zero rfl
    (by decide) hspk natBundleBInit_kpkSig_verifies

private theorem pqInitModel_eq_some_of_initiateState
    {X : UnreachedPqxdhPrimitives} {W : CryptoVerification.E2E.PEParams}
    {st : PqParty} {p : CryptoGames.Party} {me : LocalIdentity}
    {b : PreKeyBundleFields} {t : List.Vector (BitVec 8) initiateTapeLen}
    {x : RecordExtras} {g : CryptoGames.LibsignalSession.GhostState Bytes}
    (hpeer : st.peerId = none) (hp : st.party = p) (hme : st.me = me)
    (hinit : initiateState X W p me b t = some (x, g)) :
    pqInitModel X W st b t =
      some (some ({ st with peerId := some ⟨⟨b.idPub⟩⟩, session := some (x, g) }, [])) := by
  unfold pqInitModel PqParty.trusts
  rw [hpeer, hp, hme]
  dsimp only
  rw [hinit]
  rfl

/-- If `fsBug` stores the Bug34 session record (identical to clean `(x, g)` except
`aliceBaseKey := srk.publicKey.serialize`) at `sessionFile (partyAddress .B)`, then
`Outcome.exited 0 [] fsBug` strictly disagrees with clean `pqxdhExpectedOutcome`. -/
theorem nat34_expected_ne_bug34 {x : RecordExtras}
    {g : CryptoGames.LibsignalSession.GhostState Bytes}
    (hinit : initiateState natXInit realPEParams .A natMeA natBundleBInit nat34Tape = some (x, g))
    (hx : x.aliceBaseKey = (keyPairOf realPEParams.C nat34EkRaw).publicKey.serialize)
    {fsBug : String → Option (List (BitVec 8))}
    (hfs : fsBug (sessionFile (partyAddress .B)) =
      some (encodeRecordUnderExtras
        (fun _ => { x with aliceBaseKey := (keyPairOf realPEParams.C nat34SrkRaw).publicKey.serialize })
        g)) :
    Outcome.exited 0 [] fsBug ≠
      pqxdhExpectedOutcome realPEParams nat34InitInp
        (pqInitModel natXInit realPEParams natStA0 natBundleBInit nat34Tape) := by
  intro heq
  have hmod : pqInitModel natXInit realPEParams natStA0 natBundleBInit nat34Tape =
      some (some ({ natStA0 with peerId := some ⟨⟨natBundleBInit.idPub⟩⟩, session := some (x, g) }, [])) :=
    pqInitModel_eq_some_of_initiateState rfl rfl rfl hinit
  rw [hmod] at heq
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at heq
  injection heq with _ _ hfs_eq
  have hpt := congrFun hfs_eq (sessionFile (partyAddress .B))
  rw [hfs] at hpt
  have hclean_at :
      (filesOf (nat34InitInp.files ++
        encodeDir realPEParams
          { natStA0 with peerId := some ⟨⟨natBundleBInit.idPub⟩⟩, session := some (x, g) }))
        (sessionFile (partyAddress .B)) =
      some (encodeRecordUnderExtras (fun _ => x) g) :=
    CryptoVerification.SignalSession.filesOf_append_encodeDir_sessionFile_eq
      realPEParams nat34InitInp.files
      { natStA0 with peerId := some ⟨⟨natBundleBInit.idPub⟩⟩, session := some (x, g) } x g rfl
  rw [hclean_at] at hpt
  have hrec_eq :
      encodeRecordUnderExtras
        (fun _ => { x with aliceBaseKey := (keyPairOf realPEParams.C nat34SrkRaw).publicKey.serialize }) g =
      encodeRecordUnderExtras (fun _ => x) g :=
    Option.some.inj hpt
  have hx_eq : { x with aliceBaseKey := (keyPairOf realPEParams.C nat34EkRaw).publicKey.serialize } = x := by
    cases x; dsimp only at hx; subst hx; rfl
  rw [← hx_eq] at hrec_eq
  have hl : (keyPairOf realPEParams.C nat34SrkRaw).publicKey.serialize.length =
      (keyPairOf realPEParams.C nat34EkRaw).publicKey.serialize.length := by
    simp [PublicKey.serialize]
  have hne1 : (keyPairOf realPEParams.C nat34SrkRaw).publicKey.serialize ≠ [] := by
    simp [PublicKey.serialize]
  have hne2 : (keyPairOf realPEParams.C nat34EkRaw).publicKey.serialize ≠ [] := by
    simp [PublicKey.serialize]
  exact encodeRecordUnderExtras_aliceBaseKey_ne hl hne1 hne2 nat34_ek_ne_srk.symm hrec_eq

end BugInjection.Proofs.Computational.NatTail.SharedInitCarrier
