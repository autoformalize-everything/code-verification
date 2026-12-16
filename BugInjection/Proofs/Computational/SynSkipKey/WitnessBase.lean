/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.SynSkipKey.RecvRefute
public import LibsignalBinary.Proofs.Cli.MainBridge8 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkBudgets -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPureLaws -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.SignalWireRoundTrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.OrderPrimality
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec
import LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist
import LibsignalBinary.Proofs.Protocol.Pqxdh1a
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState

/-!
# Shared Image-Free Witness Base for `Synthetic/Bug08` and `Synthetic/Bug15` (`SynSkipKey.WitnessBase`)

Provides the common pure model ingredients shared by both skipped-key computational witnesses:
1. Concrete post-`init` initiator `PqParty` (`baseSt0`, `baseXA`, `baseGA`, `base_init_spec`),
   re-proving domain membership for any reachable descendant (`pqxdhPartyInSpecDomain_of_reach`).
2. Concrete X25519 helpers: `realCrypto_x25519_ne_zero` and `pubKey_ne_of_clamped_mod_ne` (for
   pairwise-distinct ratchet public keys without reducing X25519).
3. `Ordering::Greater` SPQR header `spqrMsgGreater := [2#8, 1#8, 0#8]`, the chained fixed-point
   state `spqrState1 pqr0` obtained from `spqr::recv` on `init .a2b pqr0`, its `TopStateTight`
   and `decodeState` certificates, and idempotence (`spqrRecv_state1_greater`).
4. Whisper `SignalMessage` constructor `mkWhisperMsg` with `tryFrom`, `verifyMacWithAddresses`,
   AES-CBC roundtrip, and a single-step `whisper_tryDecrypt_ok` + `reach_of_whisper_step` helper.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.SynSkipKey.WitnessBase

open Arm64.Process (bytesOfString)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT x25519Pubkey)
open CryptoGames.LibsignalSession (
  ChainKey Crypto GhostState IdentityKey KeyPair MessageKeyGenerator MessageType
  Mut PublicKey RatchetState SessionState SignalMessage TripleRatchet
  aesCbcDecrypt aesCbcEncrypt currentVersion initializeInitiatorSession
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator Chain ChainEpoch ChainEpochDirection ChainParamsPB Direction
  PqRatchetStatePB VersionNegotiationPB initInner msgPreamble pbToPqRatchetState
  recv spqrDeps spqrHkdfWith spqrV1 spqrV1Init spqrV1Init_eq toSpqrModel
)
open CryptoVerification.SpqrV1Sync.Codec (decodeState_spqrDeps_encodeState)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields RecordExtras
  ReachablePqxdhSession ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey
  encodeRecordUnderExtras honestBundle initiateInput initiateKemCoins
  initiateState initiateTapeLen keyPairOf kyberKey modelPrims ofU8
  pqxdhSessionParams pqxdhSpqrSession realUnreachedPrims rootCreateChain_honest
  toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  PqParty PqxdhPartyInSpecDomain fileCapBytes partyAddress realCrypto
  realPEParams realPqxdhPrims
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey aesCbcDecrypt_aesCbcEncrypt dh_base_ne_zero
  encT_injective tryFrom_new verifyMacWithAddresses_new
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realXeddsaSign_correct
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (
  aes256Dec_aes256Enc
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight (
  TopStateTight topStateTight_init topStateTight_length_le topStateTight_recv
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ReachablePqxdhSessionFor reachablePqxdhSessionFor_partyAddress_iff
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPqFor_encodeRecord_le_1209331_of_eq
)
open LibsignalBinary.Proofs.Cli.MainBridge5 (
  mut_exec_bind mut_exec_liftE mut_exec_onRatchet
)
open VerifiedLibraries.Common (
  EdPoint edAdd edBasepoint edNeg edOnCurve edOrderL edZero
  fpNeg leBytesToNat natToLeBytes p25519
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.MontgomeryLadder (
  x25519Pubkey_eq_edNatSmul
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Field (
  fpNeg_mod_two_of_ne_zero
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Edwards (
  edAdd_assoc edAdd_comm edAdd_edNeg_self edAdd_edZero edNatSmul edNatSmul_add
  edNatSmul_edOrderL_edBasepoint edNatSmul_edZero edNatSmul_mod_edOrderL_edBasepoint
  edNatSmul_mul edNatSmul_mul_edOrderL_edBasepoint edNatSmul_one edOnCurve_edBasepoint
  edOnCurve_edNatSmul edOnCurve_edNeg edOnCurve_x_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.PointCodec (
  leBytesToNat_natToLeBytes_of_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Birational (
  edNatSmul_edBasepoint_eq_edZero_iff edToMontU edToMontU_edNeg edToMontU_lt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.Shared51.Math.Twist (
  edNatSmul_gcd_eq_zero edNatSmul_two_eq_zero_iff edOnCurve_eq_of_edToMontU_eq
)
open LibsignalBinary.Proofs.HookDischarge.CryptoX25519.X25519Ref (
  clampScalar_ratchet_clampScalar x25519PubFromSecretRef_toList
)

/-! ## 1. X25519 Non-Zero & Distinct Public-Key Helpers -/

/-- X25519 DH between any clamped secret and any clamped-secret public key is non-zero. -/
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
      · intro i _ _; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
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

private theorem p25519_lt_256_32 : p25519 < 256 ^ 32 := by
  unfold p25519; decide +kernel

private theorem gcd_two_edOrderL_eq_one : Nat.gcd 2 edOrderL = 1 := by
  unfold edOrderL; decide +kernel

private theorem edOnCurve_x_ne_zero_of_ordL {P : EdPoint}
    (hP : edOnCurve P = true) (hne : P ≠ edZero) (hord : edNatSmul edOrderL P = edZero) :
    P.x ≠ 0 := by
  intro hx0
  have hP2 : edNatSmul 2 P = edZero := (edNatSmul_two_eq_zero_iff hP).mpr hx0
  have h1 := edNatSmul_gcd_eq_zero hP hP2 hord
  rw [gcd_two_edOrderL_eq_one, edNatSmul_one hP] at h1
  exact hne h1

private theorem edOnCurve_eq_or_neg_of_montU {P Q : EdPoint}
    (hP : edOnCurve P = true) (hQ : edOnCurve Q = true)
    (hPx : P.x ≠ 0) (hQx : Q.x ≠ 0) (hu : edToMontU P = edToMontU Q) :
    P = Q ∨ P = edNeg Q := by
  by_cases hpar : P.x % 2 = Q.x % 2
  · exact Or.inl (edOnCurve_eq_of_edToMontU_eq hP hQ hPx hQx hu hpar)
  · right
    have hQ_lt : Q.x < p25519 := edOnCurve_x_lt hQ
    have hQ_mod_ne : Q.x % p25519 ≠ 0 := by rw [Nat.mod_eq_of_lt hQ_lt]; omega
    have hNegQx : (edNeg Q).x ≠ 0 := by
      dsimp only [edNeg]; unfold fpNeg
      rw [Nat.mod_eq_of_lt hQ_lt, Nat.mod_eq_of_lt (by omega)]; omega
    have hNegPar : P.x % 2 = (edNeg Q).x % 2 := by
      dsimp only [edNeg]
      rw [fpNeg_mod_two_of_ne_zero hQ_mod_ne, Nat.mod_eq_of_lt hQ_lt]
      rcases Nat.mod_two_eq_zero_or_one P.x with _ | _ <;>
        rcases Nat.mod_two_eq_zero_or_one Q.x with _ | _ <;> omega
    exact edOnCurve_eq_of_edToMontU_eq hP (edOnCurve_edNeg hQ) hPx hNegQx
      (hu.trans (edToMontU_edNeg Q).symm) hNegPar

private theorem edOrderL_pos : 0 < edOrderL := by
  unfold edOrderL; decide +kernel

private theorem vcommon_clampScalar_eq_ratchet (k : List.Vector (BitVec 8) 32) :
    VerifiedLibraries.Common.clampScalar (clampScalar k).toList =
      leBytesToNat (clampScalar k).toList := by
  rw [clampScalar_ratchet_clampScalar]
  unfold VerifiedLibraries.Common.clampScalar
  rw [List.take_of_length_le (Nat.le_of_eq (List.Vector.toList_length k))]
  rcases k with ⟨bs, hbs⟩
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at hbs; done)
  rfl

private theorem keyPairOf_realCrypto_pubKey_toList (a : List.Vector (BitVec 8) 32) :
    (keyPairOf realCrypto a).publicKey.bytes.toList = x25519Pubkey (clampScalar a).toList := by
  unfold keyPairOf realCrypto
  exact x25519PubFromSecretRef_toList (clampScalar a)

private theorem edNatSmul_edBasepoint_montU_ne {sa sb : Nat}
    (ha0 : sa ≠ 0) (hb0 : sb ≠ 0) (hsa_lt : sa < edOrderL) (hsb_lt : sb < edOrderL)
    (hne : sa ≠ sb) (hsum : (sa + sb) % edOrderL ≠ 0) :
    edToMontU (edNatSmul sa edBasepoint) ≠ edToMontU (edNatSmul sb edBasepoint) := by
  intro hu
  have hPa_on := edOnCurve_edNatSmul sa edOnCurve_edBasepoint
  have hPb_on := edOnCurve_edNatSmul sb edOnCurve_edBasepoint
  have hord (m : Nat) : edNatSmul edOrderL (edNatSmul m edBasepoint) = edZero := by
    rw [← edNatSmul_mul edOrderL m edOnCurve_edBasepoint]
    exact edNatSmul_mul_edOrderL_edBasepoint m
  have hne0 {m : Nat} (hm0 : m ≠ 0) (hmL : m < edOrderL) : edNatSmul m edBasepoint ≠ edZero := by
    intro h0
    have hdvd := (edNatSmul_edBasepoint_eq_edZero_iff m).mp h0
    exact hm0 (Nat.eq_zero_of_dvd_of_lt hdvd hmL)
  rcases edOnCurve_eq_or_neg_of_montU hPa_on hPb_on
      (edOnCurve_x_ne_zero_of_ordL hPa_on (hne0 ha0 hsa_lt) (hord sa))
      (edOnCurve_x_ne_zero_of_ordL hPb_on (hne0 hb0 hsb_lt) (hord sb)) hu with hpos | hneg
  · by_cases hle : sb ≤ sa
    · have hadd : edAdd (edNatSmul (sa - sb) edBasepoint) (edNatSmul sb edBasepoint) =
          edNatSmul sb edBasepoint := by
        rw [← edNatSmul_add (sa - sb) sb edOnCurve_edBasepoint, Nat.sub_add_cancel hle, hpos]
      have hs := congrArg (fun X => edAdd X (edNeg (edNatSmul sb edBasepoint))) hadd
      rw [edAdd_assoc (edOnCurve_edNatSmul _ edOnCurve_edBasepoint) hPb_on (edOnCurve_edNeg hPb_on),
          edAdd_edNeg_self hPb_on, edAdd_edZero (edOnCurve_edNatSmul _ edOnCurve_edBasepoint)] at hs
      have hdvd := (edNatSmul_edBasepoint_eq_edZero_iff (sa - sb)).mp hs
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega
    · have hadd : edAdd (edNatSmul (sb - sa) edBasepoint) (edNatSmul sa edBasepoint) =
          edNatSmul sa edBasepoint := by
        rw [← edNatSmul_add (sb - sa) sa edOnCurve_edBasepoint,
            Nat.sub_add_cancel (Nat.le_of_not_ge hle), hpos]
      have hs := congrArg (fun X => edAdd X (edNeg (edNatSmul sa edBasepoint))) hadd
      rw [edAdd_assoc (edOnCurve_edNatSmul _ edOnCurve_edBasepoint) hPa_on (edOnCurve_edNeg hPa_on),
          edAdd_edNeg_self hPa_on, edAdd_edZero (edOnCurve_edNatSmul _ edOnCurve_edBasepoint)] at hs
      have hdvd := (edNatSmul_edBasepoint_eq_edZero_iff (sb - sa)).mp hs
      have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega
  · have hadd0 : edNatSmul (sa + sb) edBasepoint = edZero := by
      rw [edNatSmul_add sa sb edOnCurve_edBasepoint, hneg,
          edAdd_comm (edNeg (edNatSmul sb edBasepoint)) (edNatSmul sb edBasepoint),
          edAdd_edNeg_self hPb_on]
    have hdvd := (edNatSmul_edBasepoint_eq_edZero_iff (sa + sb)).mp hadd0
    exact hsum (Nat.mod_eq_zero_of_dvd hdvd)

/-- Two clamped scalars whose residues mod `edOrderL` are non-zero, unequal, and non-negatives
produce distinct X25519 public keys under `keyPairOf realCrypto`. -/
theorem pubKey_ne_of_clamped_mod_ne {a b : List.Vector (BitVec 8) 32}
    (ha0 : leBytesToNat (clampScalar a).toList % edOrderL ≠ 0)
    (hb0 : leBytesToNat (clampScalar b).toList % edOrderL ≠ 0)
    (hne : leBytesToNat (clampScalar a).toList % edOrderL ≠
      leBytesToNat (clampScalar b).toList % edOrderL)
    (hsum : (leBytesToNat (clampScalar a).toList % edOrderL +
      leBytesToNat (clampScalar b).toList % edOrderL) % edOrderL ≠ 0) :
    (keyPairOf realCrypto a).publicKey ≠ (keyPairOf realCrypto b).publicKey := by
  intro heq
  have hpub : x25519Pubkey (clampScalar a).toList = x25519Pubkey (clampScalar b).toList := by
    have hv := congrArg (fun pk : PublicKey => pk.bytes.toList) heq
    rwa [keyPairOf_realCrypto_pubKey_toList, keyPairOf_realCrypto_pubKey_toList] at hv
  rw [x25519Pubkey_eq_edNatSmul, x25519Pubkey_eq_edNatSmul] at hpub
  have hu : edToMontU (edNatSmul (VerifiedLibraries.Common.clampScalar (clampScalar a).toList) edBasepoint) =
      edToMontU (edNatSmul (VerifiedLibraries.Common.clampScalar (clampScalar b).toList) edBasepoint) := by
    have hl := congrArg leBytesToNat hpub
    rwa [leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans (edToMontU_lt _) p25519_lt_256_32),
         leBytesToNat_natToLeBytes_of_lt (Nat.lt_trans (edToMontU_lt _) p25519_lt_256_32)] at hl
  rw [vcommon_clampScalar_eq_ratchet, vcommon_clampScalar_eq_ratchet] at hu
  rw [← edNatSmul_mod_edOrderL_edBasepoint (leBytesToNat (clampScalar a).toList),
      ← edNatSmul_mod_edOrderL_edBasepoint (leBytesToNat (clampScalar b).toList)] at hu
  exact edNatSmul_edBasepoint_montU_ne ha0 hb0 (Nat.mod_lt _ edOrderL_pos)
    (Nat.mod_lt _ edOrderL_pos) hne hsum hu

/-! ## 2. Concrete Post-`init` Initiator Base State (`baseXA`, `baseGA`, `baseSt0`) -/

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 := fun a b => by
    change ((VerifiedLibraries.Common.natToLeBytes 32 _).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.natToLeBytes]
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

/-- Initiator local identity (`sk = clamp(1^32)`, `regId = 1`). -/
@[expose] def baseMeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

/-- Responder local identity (`sk = clamp(2^32)`, `regId = 2`). -/
@[expose] def baseMeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

/-- Responder signed prekey secret (`clamp(3^32)`). -/
@[expose] def baseSpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

private def baseKlrPub : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0#8

private def baseKlrSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

private def baseKB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := baseSpkPriv, kpkId := 1#32,
    kpkPub := baseKlrPub, kpkSec := baseKlrSec, opk := none }

@[expose] def baseTInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8

noncomputable def baseX : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

private noncomputable def baseSpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec baseMeB.idPriv
    (djbKey (keyPairOf realPEParams.C baseSpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

private noncomputable def baseKlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec baseMeB.idPriv
    (kyberKey baseKlrPub) (List.Vector.replicate 64 0#8)

/-- Honest responder prekey bundle for `baseMeB`. -/
noncomputable def baseBundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C baseMeB baseKB baseSpkSig baseKlrSig

/-- Initiator identity key. -/
noncomputable def baseIdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C baseMeA.idPriv).publicKey⟩

/-- Responder identity key. -/
noncomputable def baseIdB : IdentityKey :=
  ⟨⟨baseBundleB.idPub⟩⟩

/-- Responder signed prekey public key (`(keyPairOf realCrypto baseSpkPriv).publicKey`). -/
noncomputable def baseSpkPub : PublicKey :=
  ⟨baseBundleB.spkPub⟩

theorem baseSpkPub_eq : baseSpkPub = (keyPairOf realCrypto baseSpkPriv).publicKey := by
  unfold baseSpkPub baseBundleB honestBundle baseKB; rfl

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
      some (CryptoVerification.E2E.initiatorRecordExtras me b ⟨u8Vec 32 hdr.ekAPk⟩
          (u8Vec 1568 hdr.kemCt),
        ⟨.A, s.setUnacknowledgedPreKeyMessage, 0, [0]⟩) := by
  unfold initiateState; rw [hIK]; dsimp only; rw [hSess]

private theorem base_initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState baseX realPEParams .A baseMeA baseBundleB baseTInit = some (xA, gA) ∧
      gA.party = .A ∧ gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion baseIdA baseIdB pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          baseSpkPub ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  have hCanon : ∀ a, (modelPrims baseX realPEParams).isCanonical
      (vecU8 (realPEParams.C.pubKey (clampScalar a))) = true := fun a => by
    have h1 := realX25519_canon_base baseX (vecU8 a) (by simp [vecU8])
    have h2 : (modelPrims baseX realPEParams).x25519Base (vecU8 a) =
        vecU8 (realPEParams.C.pubKey (clampScalar a)) := by
      dsimp only [modelPrims, CryptoVerification.E2E.blockLevelPrims]
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    rw [h2] at h1; exact h1
  have hsigs : baseBundleB.signaturesVerify baseX realPEParams = true := by
    have hik_pk : vecU8 (keyPairOf realPEParams.C baseMeB.idPriv).publicKey.bytes =
        baseX.sigPkGen (vecU8 baseMeB.idPriv) := by
      unfold baseX
      change vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar baseMeB.idPriv)) =
        vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef
          (clampScalar (u8Vec 32 (vecU8 baseMeB.idPriv))))
      rw [CryptoVerification.E2E.u8Vec_vecU8]
    unfold PreKeyBundleFields.signaturesVerify
    rw [Bool.and_eq_true]
    dsimp only [baseBundleB, honestBundle, baseKB, baseSpkSig, baseKlrSig, initiateInput]
    rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
    have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C baseSpkPriv).publicKey.bytes) =
        toU8 (djbKey (keyPairOf realPEParams.C baseSpkPriv).publicKey.bytes) := rfl
    have hkem : SignalPqxdh.encodeKEM (vecU8 baseKlrPub) = toU8 (kyberKey baseKlrPub) := rfl
    rw [hec, hkem]
    unfold baseX
    exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩
  have hIK_ex : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims baseX realPEParams)
      (initiateInput realPEParams baseMeA baseBundleB baseTInit) = some (dk, hdr) := by
    set P := modelPrims baseX realPEParams
    set inp := initiateInput realPEParams baseMeA baseBundleB baseTInit
    have hsigs' := (Bool.and_eq_true _ _).mp hsigs
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
        inp.bundle.spkSig = true := hsigs'.1
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
        inp.bundle.pqspkSig = true := hsigs'.2
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (realPEParams.Q.encaps baseKlrPub (initiateKemCoins baseTInit)).2,
              vecU8 (realPEParams.Q.encaps baseKlrPub (initiateKemCoins baseTInit)).1) := by
      dsimp only [P, inp, initiateInput, baseBundleB, honestBundle, baseKB, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]
      simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
        beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) !=
          List.replicate 32 0) = true := by
      intro a b; apply bne_iff_ne.mpr; intro h0
      have h1 : P.x25519 a (vecU8 (realPEParams.C.pubKey (clampScalar b))) =
          vecU8 (realPEParams.C.X (clampScalar (u8Vec 32 a))
            (realPEParams.C.pubKey (clampScalar b))) := by
        dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
        rw [CryptoVerification.E2E.u8Vec_vecU8]
      rw [h1] at h0
      have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
        rw [show List.replicate 32 (0 : UInt8) = vecU8 (List.Vector.replicate 32 0#8) from rfl,
            CryptoVerification.E2E.u8Vec_vecU8]
      have h2 := congrArg (u8Vec 32) h0
      rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at h2
      exact realCrypto_x25519_ne_zero (u8Vec 32 a) b h2
    have hcanon1 : P.isCanonical inp.bundle.ikB = true := hCanon baseMeB.idPriv
    have hcanon2 : P.isCanonical inp.bundle.spkB = true := hCanon baseSpkPriv
    have hnz1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ikASk baseSpkPriv
    have hnz2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
      hnz inp.ekASk baseMeB.idPriv
    have hnz3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ekASk baseSpkPriv
    exact initiateKeys_some_of_ok P inp rfl hsig1 hsig2 rfl henc hnz1 hnz2 hnz3
  obtain ⟨dk, hdr, hIK⟩ := hIK_ex
  let rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  let ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  let pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  let coinsA := CryptoGames.HKDF.bytesToKey32 ((baseTInit.toList.drop 160).take 32)
  let ephA := KeyPair.generate realPEParams.C coinsA
  let pA := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk0
    (realPEParams.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (realPEParams.C.pubKey (clampScalar baseSpkPriv))).toList
  refine ⟨CryptoVerification.E2E.initiatorRecordExtras baseMeA baseBundleB ⟨u8Vec 32 hdr.ekAPk⟩
      (u8Vec 1568 hdr.kemCt),
    ⟨.A, (((SessionState.new currentVersion baseIdA baseIdB pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      baseSpkPub ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage,
      0, [0]⟩,
    pA, ck0, pqr0, ephA, ?_, rfl, rfl, rfl⟩
  have hInitSess :
      initializeInitiatorSession realPEParams.C (pqxdhSpqrSession realPEParams) baseIdA baseIdB
        baseSpkPub rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion baseIdA baseIdB pA.1
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
        baseSpkPub ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
    dsimp only [initializeInitiatorSession, KeyPair.generate, baseSpkPub, baseBundleB,
      honestBundle, baseKB, keyPairOf, pA]
    rw [rootCreateChain_honest realPEParams.C realCrypto_x25519_ne_zero rk0
      (CryptoGames.Ratchet.keyToBytesVec32 coinsA) baseSpkPriv]
    rfl
  exact initiateState_eq_of_parts baseX baseMeA baseBundleB baseTInit hIK hInitSess

/-- Concrete `RecordExtras` for the post-`init` initiator session. -/
noncomputable def baseXA : RecordExtras :=
  Classical.choose base_initiateState_some

/-- Concrete `GhostState` for the post-`init` initiator session. -/
noncomputable def baseGA : GhostState Bytes :=
  Classical.choose (Classical.choose_spec base_initiateState_some)

/-- Unpacked specification of `baseXA` and `baseGA`. -/
theorem base_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState baseX realPEParams .A baseMeA baseBundleB baseTInit = some (baseXA, baseGA) ∧
      baseGA.party = .A ∧ baseGA.epoch = 0 ∧
      baseGA.session =
        (((SessionState.new currentVersion baseIdA baseIdB pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          baseSpkPub ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec base_initiateState_some)

/-- Reachability of `baseGA` under `ReachablePqxdhSession`. -/
theorem base_reach0 : ReachablePqxdhSession realPEParams baseMeA baseXA baseGA := by
  obtain ⟨_, _, _, _, hinit, _, _, _⟩ := base_init_spec
  exact .initiate baseX .A baseMeA baseBundleB baseTInit baseXA baseGA hinit

/-- Construct a `PqParty` for `.A` carrying any reachable session `g` under `baseXA`. -/
@[expose] noncomputable def mkBaseParty (g : GhostState Bytes) : PqParty :=
  { party := .A
    me := baseMeA
    peerId := some baseIdB
    session := some (baseXA, g)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- Any reachable `GhostState` `g` with `g.party = .A` yields a domain-valid `PqParty`. -/
theorem pqxdhPartyInSpecDomain_of_reach {g : GhostState Bytes}
    (hR : ReachablePqxdhSession realPEParams baseMeA baseXA g) (hparty : g.party = .A) :
    PqxdhPartyInSpecDomain realPEParams (mkBaseParty g) := by
  have hRfor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA g :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR
  have hrec_le : (encodeRecordUnderExtras (fun _ => baseXA) g).length ≤ 1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hRfor rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g' hEq
    simp only [mkBaseParty, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨g, hR, rfl, rfl⟩, hparty, by omega⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.encodeDir, mkBaseParty, List.map_nil,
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
      rw [hcap, htb]; exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]
      have hl : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C baseMeA.idPriv).publicKey.bytes,
           baseMeA.idPriv.toList⟩).length < 256 := by
        have hlen1 : (djbKey (keyPairOf realPEParams.C baseMeA.idPriv).publicKey.bytes).length = 33 := by
          simp [djbKey, List.Vector.toList_length]
        have hlen2 : baseMeA.idPriv.toList.length = 32 := List.Vector.toList_length _
        have hne1 : djbKey (keyPairOf realPEParams.C baseMeA.idPriv).publicKey.bytes ≠ [] := by
          intro h0; simp [h0] at hlen1
        have hne2 : baseMeA.idPriv.toList ≠ [] := by
          intro h0; simp [h0] at hlen2
        dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
          CryptoVerification.RecordCodecs.encodeProto3BytesField]
        simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
          List.length_append, hlen1, hlen2]
        decide
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
    · dsimp only; rw [hcap]
      have hl : baseIdB.serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

/-! ## 3. `Ordering::Greater` SPQR Header & Chained Fixed-Point State `spqrState1` -/

/-- Minimal 3-byte `Ordering::Greater` SPQR header (`version = 2`, `epoch = 1`, `index = 0`). -/
@[expose] def spqrMsgGreater : Bytes := [2#8, 1#8, 0#8]

theorem msgPreamble_spqrMsgGreater :
    msgPreamble spqrMsgGreater =
      .ok { version := 2#8, epoch := 1#64, index := 0#32, remaining := [] } := rfl

/-- Initial `.a2b` `PqRatchetStatePB V1State` produced by `spqrV1Init`. -/
@[expose] def spqrPb0 (pqr0 : BitVec 256) :
    CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB CryptoVerification.LibsignalSpqrV1.V1State :=
  let ak := keyToBytes32 pqr0
  let auth0 := Authenticator.new realCrypto.F ak 1#64
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := auth0.rootKey, macKey := auth0.macKey } } }) }
    versionNegotiation := some {
      authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

/-- Initial `.a2b` `Chain` created by `Chain.new` on `spqrPb0`'s `versionNegotiation`. -/
@[expose] def spqrCh0 (pqr0 : BitVec 256) : Chain :=
  let salt := List.replicate 32 0#8
  let genr8r := spqrHkdfWith realCrypto.F salt (keyToBytes32 pqr0)
    CryptoVerification.LibsignalSpqrV1.chainStartInfo 96
  { dir := .a2b
    currentEpoch := 0#64
    sendEpoch := 0#64
    links := [{ send := Chain.cedForDirection genr8r .a2b, recv := Chain.cedForDirection genr8r .b2a }]
    nextRoot := genr8r.take 32
    params := { maxJump := 0#32, maxOooKeys := 0#32 } }

/-- Chained `.a2b` `PqRatchetStatePB V1State` after receiving `spqrMsgGreater`. -/
@[expose] def spqrPb1 (pqr0 : BitVec 256) :
    CryptoVerification.LibsignalSpqrV1.PqRatchetStatePB CryptoVerification.LibsignalSpqrV1.V1State :=
  { spqrPb0 pqr0 with chain := some (spqrCh0 pqr0).intoPb }

/-- Initial serialized SPQR state (`spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0`). -/
@[expose] noncomputable def spqrState0 (pqr0 : BitVec 256) : Bytes :=
  spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0

theorem pqxdhSpqrSession_init_eq (pqr0 : BitVec 256) :
    (pqxdhSpqrSession realPEParams).init .a2b pqr0 = spqrState0 pqr0 := rfl

/-- Chained fixed-point serialized SPQR state (`encodeState (spqrPb1 pqr0)`). -/
@[expose] noncomputable def spqrState1 (pqr0 : BitVec 256) : Bytes :=
  (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (spqrPb1 pqr0)

theorem spqrState0_eq_encode (pqr0 : BitVec 256) :
    spqrState0 pqr0 = (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (spqrPb0 pqr0) := by
  obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b pqr0
  change spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 = _
  rw [hinit]
  dsimp only [CryptoVerification.LibsignalSpqrV1.initialState,
    CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
    CryptoVerification.LibsignalSpqrV1.libsignalChainParams,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
    Direction.ofSpqrDirection, Bind.bind, Except.bind] at hok
  have hInnerA : initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v1 .a2b
      (keyToBytes32 pqr0) =
      .ok (spqrPb0 pqr0).inner := rfl
  rw [hInnerA] at hok
  exact (Except.ok.inj hok).symm

theorem spqrDecodeState_state0 (pqr0 : BitVec 256) :
    CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrState0 pqr0) = .ok (spqrPb0 pqr0) := by
  have hlen : (spqrState0 pqr0).length < 2 ^ 64 := by
    have ht := topStateTight_length_le _ _ (topStateTight_init realCrypto.F realPqxdhPrims.K .a2b pqr0)
    change (spqrState0 pqr0).length ≤ 286196 at ht; omega
  rw [spqrState0_eq_encode] at hlen ⊢
  exact decodeState_spqrDeps_encodeState realCrypto.F realPqxdhPrims.K (spqrPb0 pqr0) hlen

private theorem spqrHkdf_len96 (salt ikm info : Bytes) :
    (spqrHkdfWith realCrypto.F salt ikm info 96).length = 96 :=
  LibsignalBinary.Proofs.Protocol.Pqxdh1a.hkdfExpand_96_length realCrypto.F _ info

theorem spqrCh0_fromPb_intoPb (pqr0 : BitVec 256) :
    Chain.fromPb (spqrCh0 pqr0).intoPb = .ok (spqrCh0 pqr0) := by
  have h96 := spqrHkdf_len96 (List.replicate 32 0#8) (keyToBytes32 pqr0)
    CryptoVerification.LibsignalSpqrV1.chainStartInfo
  have hsend32 : ((List.drop 32 (spqrHkdfWith realCrypto.F (List.replicate 32 0#8)
      (keyToBytes32 pqr0) CryptoVerification.LibsignalSpqrV1.chainStartInfo 96)).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, h96]; decide
  have hrecv32 : ((List.drop 64 (spqrHkdfWith realCrypto.F (List.replicate 32 0#8)
      (keyToBytes32 pqr0) CryptoVerification.LibsignalSpqrV1.chainStartInfo 96)).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, h96]; decide
  unfold Chain.fromPb Chain.intoPb spqrCh0 Chain.linksFromPb
    ChainEpochDirection.fromPb ChainEpochDirection.intoPb Chain.cedForDirection
    ChainEpochDirection.new
  dsimp only [Direction.toI32, Direction.fromI32?, Direction.switch, List.map,
    Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp only [hsend32, hrecv32, bne_self_eq_false, Bool.and_false, ↓reduceIte]
  rfl

theorem spqrCh0_recvKey_zero (pqr0 : BitVec 256) :
    (spqrCh0 pqr0).recvKey (spqrHkdfWith realCrypto.F) 0#64 0#32 = .ok (spqrCh0 pqr0, []) := rfl

theorem spqrRecv_state0_greater (pqr0 : BitVec 256) :
    recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      (spqrState0 pqr0) spqrMsgGreater =
      .ok { key := some [], state := spqrState1 pqr0 } := by
  unfold recv
  rw [msgPreamble_spqrMsgGreater, spqrDecodeState_state0]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
    CryptoVerification.LibsignalSpqrV1.stateVersion,
    CryptoVerification.LibsignalSpqrV1.Version.toU8,
    CryptoVerification.LibsignalSpqrV1.chainFrom,
    CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation,
    Chain.new, Direction.fromI32?, spqrPb0, spqrPb1, spqrState1, spqrCh0,
    Bind.bind, Except.bind]
  rfl

theorem spqrModel_recv_of_ok {st st' : Bytes}
    (h : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      st spqrMsgGreater = .ok { key := some [], state := st' }) :
    (pqxdhSpqrSession realPEParams).recv st spqrMsgGreater = .ok (st', none) ∧
    (pqxdhSpqrSession realPEParams).recvPanics st spqrMsgGreater = false := by
  change (toSpqrModel (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)).recv
      st spqrMsgGreater = .ok (st', none) ∧
    CryptoVerification.LibsignalSpqrV1.recvPanicsB (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrHkdfWith realCrypto.F) st spqrMsgGreater = false
  unfold toSpqrModel CryptoVerification.LibsignalSpqrV1.recvPanicsB
  dsimp only
  rw [h]; exact ⟨rfl, rfl⟩

theorem spqrTopStateTight_state1 (pqr0 : BitVec 256) :
    TopStateTight realCrypto.F realPqxdhPrims.K (spqrState1 pqr0) := by
  have h0 : TopStateTight realCrypto.F realPqxdhPrims.K (spqrState0 pqr0) :=
    topStateTight_init realCrypto.F realPqxdhPrims.K .a2b pqr0
  have hrecv : (spqrV1 realCrypto.F realPqxdhPrims.K).recv (spqrState0 pqr0) spqrMsgGreater =
      .ok (spqrState1 pqr0, none) := by
    unfold spqrV1 CryptoVerification.LibsignalSpqrV1.spqrV1Assembled toSpqrModel
    dsimp only
    rw [spqrRecv_state0_greater pqr0]; rfl
  exact topStateTight_recv realCrypto.F realPqxdhPrims.K h0 hrecv

theorem spqrDecodeState_state1 (pqr0 : BitVec 256) :
    CryptoVerification.LibsignalSpqrV1.decodeState (spqrDeps realCrypto.F realPqxdhPrims.K)
      (spqrState1 pqr0) = .ok (spqrPb1 pqr0) := by
  have hlen : (spqrState1 pqr0).length < 2 ^ 64 := by
    have ht := topStateTight_length_le _ _ (spqrTopStateTight_state1 pqr0)
    omega
  exact decodeState_spqrDeps_encodeState realCrypto.F realPqxdhPrims.K (spqrPb1 pqr0) hlen

theorem spqrRecv_state1_greater (pqr0 : BitVec 256) :
    recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      (spqrState1 pqr0) spqrMsgGreater =
      .ok { key := some [], state := spqrState1 pqr0 } := by
  unfold recv
  rw [msgPreamble_spqrMsgGreater, spqrDecodeState_state1]
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError,
    CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofChainResult,
    CryptoVerification.LibsignalSpqrV1.stateVersion,
    CryptoVerification.LibsignalSpqrV1.Version.toU8,
    CryptoVerification.LibsignalSpqrV1.chainFrom,
    spqrPb1, spqrPb0, spqrState1, Bind.bind, Except.bind]
  rw [spqrCh0_fromPb_intoPb]; dsimp only
  rw [spqrCh0_recvKey_zero]
  rfl

/-! ## 4. Whisper `SignalMessage` Builder & Single-Step `tryDecryptFromRecord` Helper -/

/-- Construct a valid whisper `SignalMessage` carrying `spqrMsgGreater` (`salt = none`,
`addrs = none`) encrypted under `mkg`. -/
@[expose] noncomputable def mkWhisperMsg (srk : PublicKey) (ctr prevCtr : BitVec 32)
    (mkg : MessageKeyGenerator) (ptext : Bytes) (sIk rIk : IdentityKey) : SignalMessage :=
  let mks := mkg.generateKeys realCrypto.F none
  let ct := aesCbcEncrypt realCrypto.E mks.cipherKey mks.iv ptext
  SignalMessage.new realCrypto.F protoSignalCodec currentVersion mks.macKey none
    srk ctr prevCtr ct sIk rIk spqrMsgGreater

theorem mkWhisperMsg_tryFrom (srk : PublicKey) (ctr prevCtr : BitVec 32)
    (mkg : MessageKeyGenerator) (ptext : Bytes) (sIk rIk : IdentityKey)
    (hpt : ptext.length ≤ 1024) :
    SignalMessage.tryFrom protoSignalCodec (mkWhisperMsg srk ctr prevCtr mkg ptext sIk rIk).serialized =
      .ok (mkWhisperMsg srk ctr prevCtr mkg ptext sIk rIk) := by
  unfold mkWhisperMsg; dsimp only
  set mks := mkg.generateKeys realCrypto.F none
  set ct := aesCbcEncrypt realCrypto.E mks.cipherKey mks.iv ptext
  have hct_len : ct.length < CryptoGames.LibsignalSession.rustLenBound := by
    have hflat : ∀ l : List CryptoGames.CBC.Block,
        (l.flatMap CryptoGames.CBC.blockToBytesLE).length = 16 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons _ tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih,
          show (CryptoGames.CBC.blockToBytesLE _).length = 16 by simp [CryptoGames.CBC.blockToBytesLE]]
        omega
    have hle : ct.length ≤ ptext.length + 16 := by
      dsimp only [ct]; unfold aesCbcEncrypt
      rw [hflat, List.Vector.toList_length]; unfold CryptoGames.CBC.nBlocks; omega
    unfold CryptoGames.LibsignalSession.rustLenBound; omega
  have hrt := CryptoVerification.LibsignalSession.signalRoundTripShort_proto
    ⟨currentVersion, srk, ctr, prevCtr, spqrMsgGreater, none⟩ ct
    ⟨rfl, by dsimp only; unfold spqrMsgGreater CryptoGames.LibsignalSession.rustLenBound; decide,
     nofun, hct_len⟩
  exact tryFrom_new realCrypto.F currentVersion mks.macKey none srk ctr prevCtr ct sIk rIk
    spqrMsgGreater hrt

theorem mkWhisperMsg_verifyMac (srk : PublicKey) (ctr prevCtr : BitVec 32)
    (mkg : MessageKeyGenerator) (ptext : Bytes) (sIk rIk : IdentityKey)
    (expected : Option Bytes) :
    (mkWhisperMsg srk ctr prevCtr mkg ptext sIk rIk).verifyMacWithAddresses
      realCrypto.F expected sIk rIk (mkg.generateKeys realCrypto.F none).macKey = true :=
  verifyMacWithAddresses_new realCrypto.F protoSignalCodec currentVersion _ none expected srk ctr
    prevCtr _ sIk rIk spqrMsgGreater rfl

theorem mkWhisperMsg_cbcDec (srk : PublicKey) (ctr prevCtr : BitVec 32)
    (mkg : MessageKeyGenerator) (ptext : Bytes) (sIk rIk : IdentityKey) :
    aesCbcDecrypt realCrypto.D (mkg.generateKeys realCrypto.F none).cipherKey
      (mkg.generateKeys realCrypto.F none).iv
      (mkWhisperMsg srk ctr prevCtr mkg ptext sIk rIk).ciphertext = some ptext :=
  aesCbcDecrypt_aesCbcEncrypt aes256Dec_aes256Enc _ _ ptext

/-- Generic clean whisper-`recv` step evaluator on `SessionState.tryDecryptFromRecord` when
`spqr::recv` returns `(st', none)` with no panic and `ensureReceiverChain`/`consumeMessageKey`
produce `(ck, rs1)` and `(mkg, rs2)`. -/
theorem whisper_tryDecrypt_ok
    {s : SessionState Bytes} {remIk : IdentityKey} {srk : PublicKey}
    {ctr prevCtr : BitVec 32} {rc : BitVec 256}
    {ck : ChainKey} {rs1 rs2 : RatchetState} {mkg : MessageKeyGenerator}
    {st' ptext : Bytes} {expected : Option Bytes}
    (hver : s.sessionVersion = currentVersion.zeroExtend 32)
    (hrem : s.remoteIdentity = some remIk)
    (hspqr : recv (spqrDeps realCrypto.F realPqxdhPrims.K) (spqrHkdfWith realCrypto.F)
      s.pqRatchetState spqrMsgGreater = .ok { key := some [], state := st' })
    (hens : Mut.exec (RatchetState.ensureReceiverChain realCrypto srk rc)
      ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩ = (.ok ck, rs1))
    (hcmk : Mut.exec (RatchetState.consumeMessageKey realCrypto.F srk ck ctr .whisper) rs1 =
      (.ok mkg, rs2)) :
    let sm := mkWhisperMsg srk ctr prevCtr mkg ptext remIk s.localIdentity
    SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
        expected sm .whisper rc s =
      (.ok ptext, { s with
        rootKey := rs2.rootKey
        senderChain := rs2.senderChain
        receiverChains := rs2.receiverChains
        previousCounter := rs2.previousCounter
        pendingPreKey := false
        pqRatchetState := st' }) := by
  intro sm
  have hsm_ver : sm.messageVersion = currentVersion := rfl
  have hsm_srk : sm.senderRatchetKey = srk := rfl
  have hsm_ctr : sm.counter = ctr := rfl
  have hsm_pq : sm.pqRatchet = spqrMsgGreater := rfl
  have hver_eq : s.version.toNat = sm.messageVersion.toNat := by
    unfold SessionState.version; rw [hver, hsm_ver]; decide
  unfold SessionState.tryDecryptFromRecord
  simp only [hver_eq, ne_eq, not_true_eq_false, ↓reduceIte]
  unfold SessionState.tryDecryptWithState
  have htr0 : Mut.exec TripleRatchet.fromSessionState s =
      (.ok ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩,
        s.pqRatchetState, s.localIdentity, remIk⟩,
       { s with receiverChains := [], pqRatchetState := [] }) := by
    rcases s with ⟨_, _, _ | _, _, _, _, _, _, _⟩
    · cases hrem
    · injection hrem with h; subst h; rfl
  rw [mut_exec_bind, htr0]; dsimp only
  obtain ⟨hspqr_r, hspqr_p⟩ := spqrModel_recv_of_ok hspqr
  have hdec : Mut.exec (TripleRatchet.decrypt realCrypto (pqxdhSpqrSession realPEParams)
      expected sm .whisper rc)
      ⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter, 25000⟩,
       s.pqRatchetState, s.localIdentity, remIk⟩ =
      (.ok ptext, ⟨rs2, st', s.localIdentity, remIk⟩) := by
    unfold TripleRatchet.decrypt
    rw [mut_exec_bind, mut_exec_onRatchet, hsm_srk, hens]; dsimp only
    rw [mut_exec_bind, mut_exec_onRatchet, hsm_ctr, hcmk]; dsimp only
    rw [mut_exec_bind]
    have hg : Mut.exec (get : Mut (TripleRatchet Bytes) _)
        ⟨rs2, s.pqRatchetState, s.localIdentity, remIk⟩ =
        (.ok ⟨rs2, s.pqRatchetState, s.localIdentity, remIk⟩,
         ⟨rs2, s.pqRatchetState, s.localIdentity, remIk⟩) := rfl
    rw [hg]; dsimp only
    rw [hsm_pq, hspqr_p]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hspqr_r]; dsimp only
    rw [mut_exec_bind]
    have hp : Mut.exec (pure (st', (none : CryptoGames.HKDF.Salt)) : Mut (TripleRatchet Bytes) _)
        ⟨rs2, s.pqRatchetState, s.localIdentity, remIk⟩ =
        (.ok (st', none), ⟨rs2, s.pqRatchetState, s.localIdentity, remIk⟩) := rfl
    rw [hp]; dsimp only
    rw [mkWhisperMsg_verifyMac]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [mkWhisperMsg_cbcDec]; dsimp only
    rfl
  rw [mut_exec_bind, mut_exec_liftE, hdec]; dsimp only
  rfl

/-- Advances a `ReachablePqxdhSession` across one clean whisper `recv` step. -/
theorem reach_of_whisper_step {g : GhostState Bytes} {sm : SignalMessage}
    {rc : BitVec 256} {pt : Bytes} {s' : SessionState Bytes}
    (hR : ReachablePqxdhSession realPEParams baseMeA baseXA g)
    (hparty : g.party = .A)
    (htf : SignalMessage.tryFrom protoSignalCodec sm.serialized = .ok sm)
    (htd : SessionState.tryDecryptFromRecord realCrypto (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).expectedAddrs .A) sm .whisper rc g.session = (.ok pt, s')) :
    ∃ g' : GhostState Bytes,
      ReachablePqxdhSession realPEParams baseMeA baseXA g' ∧
      g'.party = .A ∧ g'.session = s' := by
  have hRfor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      baseMeA baseXA g :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR
  have hlen : (encodeRecordUnderExtras (fun _ => baseXA) g).length < 2 ^ 31 := by
    have := reachPqFor_encodeRecord_le_1209331_of_eq hRfor rfl; omega
  have hrec : (pqxdhSessionParams realPEParams).receive g sm.serialized rc =
      some ({ g with
        session := s'
        epoch := match g.session.receiverChains.findIdx? (·.senderRatchetKey == sm.senderRatchetKey) with
          | some _ => g.epoch
          | none => g.epoch + 1
        chainEpochs :=
          let epochs := match g.session.receiverChains.findIdx? (·.senderRatchetKey == sm.senderRatchetKey) with
            | some _ => g.chainEpochs
            | none => g.chainEpochs ++ [g.epoch + 1]
          epochs.drop (epochs.length - s'.receiverChains.length) },
        (match g.session.receiverChains.findIdx? (·.senderRatchetKey == sm.senderRatchetKey) with
          | some i => g.chainEpochs.getD i 0
          | none => g.epoch + 1),
        sm.counter.toNat + 1, pt) := by
    unfold CryptoGames.LibsignalSession.Params.receive
    rw [show (pqxdhSessionParams realPEParams).codec = protoSignalCodec from rfl, htf]
    dsimp only
    rw [hparty,
        show (pqxdhSessionParams realPEParams).C = realCrypto from rfl,
        show (pqxdhSessionParams realPEParams).spqr = pqxdhSpqrSession realPEParams from rfl,
        htd]
    cases g.session.receiverChains.findIdx? (fun x => x.senderRatchetKey == sm.senderRatchetKey) <;> rfl
  exact ⟨_, .recv hR hlen hrec, hparty, rfl⟩

/-! ## 5. Committing Arbitrary Session Record Bytes & Separating Resulting `fsView`s -/

/-- For a `.recv` call on `mkBaseParty g0` (party `.A`), committing `baseIdB` and arbitrary
session bytes `serBs` (`≤ FS_SAFE_MAX_FILESIZE`) is `CommitStoresValid`, and its post-commit
`fsView` evaluates to `some serBs` at `sessionFile (partyAddress .B)`. -/
theorem commit_peer_session_bytes_fsView
    (g0 : GhostState Bytes) (stdin : Bytes) (rc : BitVec 256) (serBs : Bytes)
    (hlen : serBs.length ≤ Arm64.FS_SAFE_MAX_FILESIZE) :
    let st := mkBaseParty g0
    let inp := CryptoVerification.SignalSession.pqRecvInputs realPEParams st stdin rc
    let pi := CryptoVerification.SignalSession.cliProcessInputs inp
    let rName := bytesOfString (partyAddress .B).name
    let rDev := BitVec.ofNat 8 (partyAddress .B).device
    let stStores : LibsignalBinary.Proofs.Cli.ExtDepsTypes.StoresState :=
      { identityOwn := [], signed := [], kyberOneTime := [], kyberLastResort := [],
        oneTime := [], pubDir := [],
        identityPeers := [(rName, baseIdB.publicKey.serialize)],
        sessions := [(LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev, serBs)] }
    LibsignalBinary.Proofs.Cli.MainExecDefs.CommitStoresValid (Arm64.Process.initFsState pi).entries stStores ∧
    CryptoVerification.SignalSession.fsView
      { Arm64.Process.initFsState pi with
        entries := LibsignalBinary.Proofs.Cli.MainExecDefs.commitStoresEntries
          (Arm64.Process.initFsState pi).entries stStores }
      (CryptoVerification.SignalSession.sessionFile (partyAddress .B)) = some serBs := by
  intro st inp pi rName rDev stStores
  have hpair := LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress
  have hinp_eq : inp = LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
      (partyAddress .A) (partyAddress .B) st (.recv (partyAddress .B)) [] (keyToBytes32 rc) stdin := by
    dsimp only [inp]; rw [← LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress]; rfl
  have hflat : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles pi.files := by
    change LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles inp.files
    rw [hinp_eq]
    exact LibsignalBinary.Proofs.Cli.MainBridge2.flatTwoTierFiles_pqInputsFor
      realPEParams hpair st (.recv (partyAddress .B)) (by intro _ h; cases h) _ _
  have hdirs : pi.dirs = CryptoVerification.SignalSession.partyDirs ++ [] := by
    change inp.dirs = _; rw [hinp_eq]; simp [LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor]
  have hid_len : baseIdB.publicKey.serialize.length ≤ Arm64.FS_SAFE_MAX_FILESIZE := by
    have : baseIdB.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
    unfold Arm64.FS_SAFE_MAX_FILESIZE; omega
  have hvalB := LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .B
  have hvk_peer : LibsignalBinary.Proofs.Cli.MainBridge1.ValidStoreKey rName :=
    LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliName hvalB
  have hvk_sess : LibsignalBinary.Proofs.Cli.MainBridge1.ValidStoreKey
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev) :=
    LibsignalBinary.Proofs.Cli.MainBridge2.validStoreKey_validCliAddr hvalB
  have htot : LibsignalBinary.Proofs.Cli.MainExecDefs.totalStoresEntries stStores ≤ 6 := by
    simp only [LibsignalBinary.Proofs.Cli.MainExecDefs.totalStoresEntries, stStores,
      List.length_nil, List.length_cons]
    decide
  have hbnd : LibsignalBinary.Proofs.Cli.MainBridge1.StoresCommitBounded stStores := by
    refine ⟨rfl, rfl, rfl, htot, ?_, nofun, nofun, nofun, ?_⟩
    · intro kv hkv; simp only [stStores, List.mem_singleton] at hkv; subst hkv; exact ⟨hvk_peer, hid_len⟩
    · intro kv hkv; simp only [stStores, List.mem_singleton] at hkv; subst hkv; exact ⟨hvk_sess, hlen⟩
  obtain ⟨hcv, hflat_st, hfv⟩ := LibsignalBinary.Proofs.Cli.MainBridge1.commitStoresValid_and_fsView
    hdirs nofun hflat hbnd
  refine ⟨hcv, ?_⟩
  rw [hfv, LibsignalBinary.Proofs.Cli.MainBridge1.filesOf_eq_of_flat
    (LibsignalBinary.Proofs.Cli.MainBridge1.flatTwoTierFiles_append hflat hflat_st)]
  set p := CryptoVerification.SignalSession.sessionFile (partyAddress .B)
  have hnorm_p : Arm64.normalizePath p = ["sessions", (partyAddress .B).text] :=
    (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDir_paths .B 0#32).2.2.2.2.2.1
  have hnot_std : ¬ (Arm64.normalizePath p ∈
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath) := by
    rw [hnorm_p, show CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath =
      [["<stdin>"], ["<stdout>"], ["<stderr>"]] by decide]
    simp
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB (Arm64.normalizePath p) = true := by
    rw [hnorm_p]; decide
  simp only [hnot_std, ↓reduceIte, hfq]
  rw [LibsignalBinary.Proofs.Cli.MainBridge1.revLookup_append]
  have hpath_eq : AtomSep.cStringOfBytes (LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
      LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes
      (LibsignalBinary.Proofs.Cli.ExtDepsTypes.addressTextBytes rName rDev)) = p := by
    rw [show LibsignalBinary.Proofs.Cli.StoresDefs.dirEffectivePath
          LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes _ =
        LibsignalBinary.Proofs.Cli.ParseDefs.pathBytes
          LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes _ from rfl,
        LibsignalBinary.Proofs.Cli.MainBridge1.cStringOfBytes_pathBytes,
        show AtomSep.cStringOfBytes LibsignalBinary.Proofs.Cli.StoresDefs.sessionsDirBytes =
          "sessions" by decide,
        LibsignalBinary.Proofs.Cli.MainBridge2.addressTextBytes_validCliAddress hvalB,
        LibsignalBinary.Proofs.Cli.AddressParamDefs.cStringOfBytes_validCliAddress hvalB]
    unfold p CryptoVerification.SignalSession.sessionFile
    rw [show ("sessions/" : String) = "sessions" ++ "/" by decide]
  have hrev_st : LibsignalBinary.Proofs.Cli.MainBridge1.revLookup
      (LibsignalBinary.Proofs.Cli.MainBridge1.storesChangesToFiles stStores)
      (Arm64.normalizePath p) = some serBs := by
    unfold LibsignalBinary.Proofs.Cli.MainBridge1.storesChangesToFiles
      LibsignalBinary.Proofs.Cli.MainBridge1.dirChangesToFiles
    simp only [stStores, List.map_nil, List.map_cons, List.nil_append, List.append_nil, hpath_eq]
    rw [LibsignalBinary.Proofs.Cli.MainBridge1.revLookup_append]
    simp [LibsignalBinary.Proofs.Cli.MainBridge1.revLookup]
  rw [hrev_st]; rfl

/-- Evaluating `filesOf (inp.files ++ encodeDir realPEParams (mkBaseParty gClean))` at
`sessionFile (partyAddress .B)` yields `some (encodeRecordUnderExtras (fun _ => baseXA) gClean)`. -/
theorem filesOf_mkBaseParty_session (g0 gClean : GhostState Bytes) (stdin : Bytes) (rc : BitVec 256) :
    let inp := CryptoVerification.SignalSession.pqRecvInputs realPEParams (mkBaseParty g0) stdin rc
    CryptoVerification.SignalSession.filesOf
        (inp.files ++ CryptoVerification.SignalSession.encodeDir realPEParams (mkBaseParty gClean))
        (CryptoVerification.SignalSession.sessionFile (partyAddress .B)) =
      some (encodeRecordUnderExtras (fun _ => baseXA) gClean) := by
  intro inp
  have hpair := LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress
  have hinp_eq : inp = LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor realPEParams
      (partyAddress .A) (partyAddress .B) (mkBaseParty g0) (.recv (partyAddress .B)) []
      (keyToBytes32 rc) stdin := by
    dsimp only [inp]; rw [← LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress]; rfl
  have hflat1 : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles inp.files := by
    rw [hinp_eq]
    exact LibsignalBinary.Proofs.Cli.MainBridge2.flatTwoTierFiles_pqInputsFor
      realPEParams hpair (mkBaseParty g0) (.recv (partyAddress .B)) (by intro _ h; cases h) _ _
  have hflat2 : LibsignalBinary.Proofs.Cli.MainBridge1.FlatTwoTierFiles
      (CryptoVerification.SignalSession.encodeDir realPEParams (mkBaseParty gClean)) := by
    rw [← LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor_partyAddress]
    exact LibsignalBinary.Proofs.Cli.MainBridge2.flatTwoTierFiles_encodeDirFor
      realPEParams hpair (mkBaseParty gClean)
  rw [LibsignalBinary.Proofs.Cli.MainBridge1.filesOf_eq_of_flat
    (LibsignalBinary.Proofs.Cli.MainBridge1.flatTwoTierFiles_append hflat1 hflat2)]
  set p := CryptoVerification.SignalSession.sessionFile (partyAddress .B)
  have hnorm_p : Arm64.normalizePath p = ["sessions", (partyAddress .B).text] :=
    (LibsignalBinary.Proofs.Cli.MainBridge2.normalizePath_encodeDir_paths .B 0#32).2.2.2.2.2.1
  have hnot_std : ¬ (Arm64.normalizePath p ∈
      CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath) := by
    rw [hnorm_p, show CryptoVerification.SignalSession.stdioPaths.map Arm64.normalizePath =
      [["<stdin>"], ["<stdout>"], ["<stderr>"]] by decide]
    simp
  have hfq : LibsignalBinary.Proofs.Cli.MainBridge1.isFileQueryPathB (Arm64.normalizePath p) = true := by
    rw [hnorm_p]; decide
  simp only [hnot_std, ↓reduceIte, hfq]
  rw [LibsignalBinary.Proofs.Cli.MainBridge1.revLookup_append]
  have hrev2 : LibsignalBinary.Proofs.Cli.MainBridge1.revLookup
      (CryptoVerification.SignalSession.encodeDir realPEParams (mkBaseParty gClean))
      (Arm64.normalizePath p) = some (encodeRecordUnderExtras (fun _ => baseXA) gClean) := by
    unfold CryptoVerification.SignalSession.encodeDir
    simp only [mkBaseParty, List.map_nil, List.flatten_nil, List.append_nil,
      List.cons_append, List.nil_append, LibsignalBinary.Proofs.Cli.MainBridge1.revLookup,
      Party.other, p, ↓reduceIte]
  rw [hrev2]; rfl

/-! ## 6. Shared `Mut.exec` & `cliRun` Projection Helpers -/

theorem mut_exec_pure {S α : Type} (a : α) (s : S) :
    Mut.exec (pure a : Mut S α) s = (.ok a, s) := rfl

theorem mut_exec_get {S : Type} (s : S) :
    Mut.exec (get : Mut S S) s = (.ok s, s) := rfl

theorem mut_exec_set {S : Type} (s' s : S) :
    Mut.exec (set s' : Mut S Unit) s = (.ok (), s') := rfl

theorem mut_exec_throw {S α : Type} (e : CryptoGames.LibsignalSession.SignalProtocolError) (s : S) :
    Mut.exec (throw e : Mut S α) s = (.error e, s) := rfl

theorem stdin_cap_eq :
    LibsignalBinary.Proofs.Cli.IoDefs.STDIN_CAP = CryptoVerification.SignalSession.stdinCapBytes := rfl

theorem cliRun_recv_2 (hops : LibsignalBinary.Proofs.Cli.HrmSpecs.CliHrmModelOps)
    (entries : Arm64.FsPath → Option Arm64.FsEntry)
    (rName lName : List (BitVec 8)) (rDev lDev : BitVec 8) (body tape : List (BitVec 8))
    (hres : LibsignalBinary.Proofs.Cli.MainRunDefs.resolveOwnAddress? entries [] = some (lName, lDev)) :
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDom hops entries (.recv rName rDev) {} (2#8 :: body) tape =
      (LibsignalBinary.Proofs.Cli.StoresDefs.DirValidRead entries [] []
          LibsignalBinary.Proofs.Cli.MainRunDefs.addressFileBytes ∧
        ∀ sm, SignalMessage.tryFrom protoSignalCodec body = .ok sm →
          hops.decSignalDom entries sm rName rDev lName lDev [] [] [] tape) ∧
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval hops entries (.recv rName rDev) {} (2#8 :: body) tape =
      (match SignalMessage.tryFrom protoSignalCodec body with
       | .error _ => .err
       | .ok sm => match hops.decSignalEval entries sm rName rDev lName lDev [] [] [] tape with
         | .panic => .panic | .err => .err
         | .ok (pt, c1, c2, c3) => .ok ({ identityOwn := c1, identityPeers := c2, sessions := c3 }, pt)) := by
  unfold LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunDom
    LibsignalBinary.Proofs.Cli.MainRunDefs.cliRunEval
  rw [hres]; exact ⟨rfl, rfl⟩

end BugInjection.Proofs.Computational.SynSkipKey.WitnessBase
