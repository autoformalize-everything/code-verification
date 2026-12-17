/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealHelpers -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberDec
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc
import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Real7003X25519

/-!
# Kernel-Checked Real-Primitive X25519, Kyber-1024, & HKDF/AES Evaluations (`SignalMsgCanonicalMacCli`)

Pre-evaluates concrete X25519, Kyber-1024 (`defaultKyberFuel`), and SHA-256/HMAC/HKDF/AES-256-CBC
facts for seed 7003 via `decide +kernel` over flat `leBytesFast` literals, isolating each heavy
elliptic-curve / lattice reduction in its own theorem to keep per-module kernel arena RSS well
within the 16 GiB budget.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH.Refinement (preKeyBundleByteLength)
open DY.Libsignal.Composed.Refinement (
  bundlePreKeyIds clamp ecKey kyberKey leBytes ofByteArray slice
)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (setup)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  forceListBV8_eq leBytesFast leBytesFast_length withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (
  x25519DhFast_eq_ref x25519PubFast_eq_ref
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (
  compDhByIdx compPubOfIdx compSecretIdx
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003X25519 (
  compCanonicalPointIdxOfU7003 compDhCertPair7003 compPubOfIdx7003_length
  x25519DhFast7003 x25519DhFast7003_eq_ref x25519PubFast7003 x25519PubFast7003_eq_ref
)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (
  aesCbcDecryptFast aesCbcEncryptFast clamp_length_of_32 hkdfBlock1Fast hkdfBlock2Fast
  hkdfBlock3Fast hkdfExtractFast hmacSha256Fast x25519DhBytesFast x25519PubBytesFast
)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (
  defaultKyberFuel kyber1024DecapsBounded kyber1024EncapsBounded
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  addr1Bytes bun0Bytes ck0Bytes cksA0Bytes cksA1Bytes cksB0Bytes cksB1Bytes coins0Bytes coins1Bytes
  coins2Bytes coins3M2Bytes coins4M2Bytes ct1M2Bytes ct3M2Bytes dhsA0Bytes ek0Bytes encKey1Bytes
  encKey3Bytes ent0Bytes iv1Bytes iv3Bytes kyberCt0Bytes kyberSs0Bytes mac1M2Bytes mac3M2Bytes
  macKey1Bytes macKey3Bytes pqrBytes pt1M2Bytes pt3M2Bytes rk0Bytes rk1Bytes rk2Bytes salt1Bytes
  salt3Bytes seedA0Bytes seedB0Bytes wire1M2Bytes wire3M2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberDec (
  kyber7003_decaps_eval
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberEnc (
  kyber7003_encaps_eval
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalKyberLits (
  kyber7003Ct0 kyber7003E0 kyber7003Pk kyber7003Sk kyber7003Ss0
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Fast `leBytes` → `leBytesFast` Bridge & Flat Byte Constants -/

theorem leBytes_eq_leBytesFast : ∀ (n w : Nat), leBytes n w = leBytesFast n w
  | 0, _ => rfl
  | n + 1, w => by
    unfold leBytes leBytesFast
    rw [withForcedNat_eq, withForcedNat_eq]
    change BitVec.ofNat 8 w :: leBytes n (w / 256) = BitVec.ofNat 8 (w % 256) :: leBytesFast n (w / 256)
    rw [← leBytes_eq_leBytesFast n (w / 256)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_mod_of_dvd]

theorem natBytes_eq_leBytesFast (n w : Nat) :
    Symbolic.BugInjection.natBytes n w = leBytesFast n w :=
  leBytes_eq_leBytesFast n w

@[expose] def infoPqxdhBytes : HwBytes :=
  leBytesFast 46 0x343230312d524542594b2d534c4154535952435f3635322d4148535f3931353532585f7478655472657073696857
@[expose] def infoRatchetBytes : HwBytes :=
  leBytesFast 14 0x7465686374615272657073696857
@[expose] def infoMessageKeysBytes : HwBytes :=
  leBytesFast 18 0x7379654b6567617373654d72657073696857

@[expose] def prkPqxdhBytes : HwBytes :=
  leBytesFast 32 0xf6815a103604e22898f052e184c243d134fff34377e1b8ccb39568de93293468
@[expose] def prkA1Bytes : HwBytes :=
  leBytesFast 32 0xd00a2bc973eedcf4dfa238426e7c2a6330a5913955455a459c1cb73604b54932
@[expose] def prkMsg1Bytes : HwBytes :=
  leBytesFast 32 0x8bc6ec195606af85a8475161cdd993c269e26d7774d53c960158518a13c9cf53
@[expose] def ivBlock1Bytes : HwBytes :=
  leBytesFast 32 0xb619121ef7a2db8e33011113d6fe381bddd85e8a03dfc0ed9bf161bf977fe90b
@[expose] def prkB1Bytes : HwBytes :=
  leBytesFast 32 0x16297df8efb5cb63359361a7ed236cf26ce9898d74a7b2ec269cd7859e35c585
@[expose] def prkMsg3Bytes : HwBytes :=
  leBytesFast 32 0xfc856e226aaaac15dd792d9b0d3862ff94ca7eb493e8d87da0a0655ca320311f
@[expose] def ivBlock3Bytes : HwBytes :=
  leBytesFast 32 0xe1dca467fa64a4df62976748e1f3ad053c47d809ee2dd6c7df0f65cd9f87a88e

@[expose] def dh20Bytes : HwBytes := leBytesFast 32 0x2b2ee952b457ae4e334fbaff503af1a961eb061297b2428857ab7eb83a96fd83
@[expose] def dh13Bytes : HwBytes := leBytesFast 32 0x6f482c6a646e03aa9bc130ec1c50745eb2a2ffe4cf415a334c4eb423fe70b91e
@[expose] def dh23Bytes : HwBytes := leBytesFast 32 0x567ef9e1c7aa642cebb08b16bbe10702a0bdbb4441c0fd9a571d6669929d0df8
@[expose] def dh24Bytes : HwBytes := leBytesFast 32 0x6ff6b3267fd8cbed7c2ec48bafaa1d686720e95ab8ac3bfd845dc77ecb16c166
@[expose] def dh45Bytes : HwBytes := leBytesFast 32 0x39167e3eabeb8958692957a1c4358df08ad692609d9f604d792a0cac42dd6dbd
@[expose] def dh55Bytes : HwBytes := leBytesFast 32 0x217136148578bf30587ca4e275a3a3763fdcbfb9657cd3c01079650fb4473101

@[expose] def prkBBBytes : HwBytes := leBytesFast 32 0x015cd72bbcf95b58b3174823dcb3a1c990338621bc99ff92b995d31d8f3e8b63
@[expose] def cksBB0Bytes : HwBytes := leBytesFast 32 0xaaee7303a43c17f3ec4907667677460bbac161f79f9aab47d7ebca994825eb2c
@[expose] def seedBB0Bytes : HwBytes := leBytesFast 32 0x4bc5ede782a25c59c183f370da887b066462e632ca411de8621a9f745893725b

local macro "fast_decide" : tactic =>
  `(tactic| (
    dsimp -failIfUnchanged only [
      setup, compPubOfIdx,
      addr1Bytes, bun0Bytes, ck0Bytes, cksA0Bytes, cksA1Bytes, cksB0Bytes, cksB1Bytes,
      coins0Bytes, coins1Bytes, coins2Bytes, coins3M2Bytes, coins4M2Bytes, ct1M2Bytes, ct3M2Bytes,
      dhsA0Bytes, ek0Bytes, encKey1Bytes, encKey3Bytes, ent0Bytes, iv1Bytes, iv3Bytes,
      kyberCt0Bytes, kyberSs0Bytes, mac1M2Bytes, mac3M2Bytes, macKey1Bytes, macKey3Bytes,
      pqrBytes, pt1M2Bytes, pt3M2Bytes, rk0Bytes, rk1Bytes, rk2Bytes,
      salt1Bytes, salt3Bytes, seedA0Bytes, seedB0Bytes, wire1M2Bytes, wire3M2Bytes
    ]
    simp -failIfUnchanged only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
    exact of_decide_eq_true (by rfl_kernel)))

/-! ## 2. Bundle, Coin Slices, & X25519 Public/DH Evaluations -/

theorem ofByteArray_info_labels :
    ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 = infoPqxdhBytes ∧
    ofByteArray "WhisperRatchet".toUTF8 = infoRatchetBytes ∧
    ofByteArray "WhisperMessageKeys".toUTF8 = infoMessageKeysBytes := by
  simp only [String.toUTF8_eq_toByteArray]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem bun0_props :
    bun0Bytes.length = preKeyBundleByteLength ∧
    bun0Bytes[4]? = some 0#8 ∧
    bundlePreKeyIds bun0Bytes = (none, 7#32, 9#32) ∧
    slice bun0Bytes 46 33 = ecKey (compPubOfIdx 2) ∧
    slice bun0Bytes 79 64 = setup.spkSig ∧
    slice bun0Bytes 147 1569 = kyberKey setup.kyberPk ∧
    slice bun0Bytes 1716 64 = setup.kyberPkSig ∧
    slice bun0Bytes 1780 33 = ecKey (compPubOfIdx 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> fast_decide

theorem coins_slice_props :
    coins0Bytes.length = 192 ∧
    coins0Bytes.take 32 = ek0Bytes ∧
    (List.ofFn fun j : Fin 32 => coins0Bytes.getD (32 + 4 * j.1) 0) = ent0Bytes ∧
    (coins0Bytes.drop 160).take 32 = dhsA0Bytes ∧
    coins1Bytes.length = 64 ∧
    coins2Bytes.length = 32 ∧
    coins3M2Bytes.length = 64 ∧
    coins4M2Bytes.length = 32 ∧
    ek0Bytes.length = 32 ∧
    ent0Bytes.length = 32 ∧
    dhsA0Bytes.length = 32 ∧
    setup.aliceId.length = 32 ∧
    setup.bobId.length = 32 ∧
    setup.spk.length = 32 := by
  dsimp only [setup, coins0Bytes, coins1Bytes, coins2Bytes, coins3M2Bytes, coins4M2Bytes,
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003.coins3M1Bytes,
    ek0Bytes, ent0Bytes, dhsA0Bytes]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast, List.length_append,
    leBytesFast_length]
  refine ⟨trivial, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩ <;>
    exact of_decide_eq_true (by rfl_kernel)

private theorem clamp_clamp {s : HwBytes} (hs : s.length = 32) : clamp (clamp s) = clamp s := by
  unfold clamp; simp only [hs, ↓reduceIte, List.length_mapIdx]
  apply List.ext_getElem (by simp)
  intro i h1 h2; simp only [List.getElem_mapIdx, DY.Libsignal.Composed.Refinement.clampByte]
  have hi : i < s.length := by simpa using h2
  generalize s[i]'hi = b
  split
  · revert b; decide
  · split
    · revert b; decide
    · rfl

private theorem x25519Pub_clamp {s : HwBytes} (hs : s.length = 32) :
    x25519PubBytesFast (clamp s) = x25519PubBytesFast s := by
  unfold x25519PubBytesFast; rw [clamp_clamp hs]

private theorem x25519Dh_clamp {s p : HwBytes} (hs : s.length = 32) :
    x25519DhBytesFast (clamp s) p = x25519DhBytesFast s p := by
  unfold x25519DhBytesFast; rw [clamp_clamp hs]

private theorem x25519PubFast7003_of_some {v : List.Vector (BitVec 8) 32} {i : Fin 6}
    (h : compSecretIdx v.toList = some i) :
    (x25519PubFast7003 v).toList = compPubOfIdx i := by
  unfold x25519PubFast7003
  rw [h]
  rfl

private theorem x25519DhFast7003_of_some {vs vp : List.Vector (BitVec 8) 32} {i j : Fin 6}
    (hs : compSecretIdx vs.toList = some i)
    (hp : compCanonicalPointIdxOfU7003 (CryptoGames.RFC7748.decodeU255 vp.toList) = some j)
    (hpair : compDhCertPair7003 i j = true) :
    (x25519DhFast7003 vs vp).toList = compDhByIdx i j := by
  unfold x25519DhFast7003
  rw [hs, hp]
  dsimp only
  rw [hpair]
  rfl

private theorem x25519Pub7003_of_idx {s : HwBytes} {i : Fin 6}
    (hs : s.length = 32) (hi : compSecretIdx (clamp s) = some i) :
    x25519PubBytesFast s = compPubOfIdx i := by
  unfold x25519PubBytesFast; simp only [forceListBV8_eq, id_eq]
  rw [x25519PubFast_eq_ref, ← x25519PubFast7003_eq_ref]
  have hv : (DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32 (clamp s)).toList = clamp s := by
    simp [DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32, clamp_length_of_32 hs]
  exact x25519PubFast7003_of_some (hv.symm ▸ hi)

private theorem x25519Dh7003_of_idx {s : HwBytes} {i j : Fin 6}
    (hs : s.length = 32) (hi : compSecretIdx (clamp s) = some i)
    (hj : compCanonicalPointIdxOfU7003 (CryptoGames.RFC7748.decodeU255 (compPubOfIdx j)) = some j)
    (hpair : compDhCertPair7003 i j = true) :
    x25519DhBytesFast s (compPubOfIdx j) = compDhByIdx i j := by
  unfold x25519DhBytesFast; simp only [forceListBV8_eq, id_eq]
  rw [x25519DhFast_eq_ref, ← x25519DhFast7003_eq_ref]
  have hvs : (DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32 (clamp s)).toList = clamp s := by
    simp [DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32, clamp_length_of_32 hs]
  have hvp : (DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32 (compPubOfIdx j)).toList =
      compPubOfIdx j := by
    simp [DY.Libsignal.Composed.Refinement.Cli.ElfGuard.vec32, compPubOfIdx7003_length j]
  exact x25519DhFast7003_of_some (hvs.symm ▸ hi) (hvp.symm ▸ hj) hpair

private theorem sec_idx_0 : compSecretIdx (clamp setup.aliceId) = some 0 := by fast_decide
private theorem sec_idx_1 : compSecretIdx (clamp setup.bobId) = some 1 := by fast_decide
private theorem sec_idx_2 : compSecretIdx (clamp setup.spk) = some 2 := by fast_decide
private theorem sec_idx_3 : compSecretIdx (clamp ek0Bytes) = some 3 := by fast_decide
private theorem sec_idx_4 : compSecretIdx (clamp dhsA0Bytes) = some 4 := by fast_decide
private theorem sec_idx_5 : compSecretIdx (clamp coins2Bytes) = some 5 := by fast_decide

private theorem pub_u_idx (j : Fin 6) :
    compCanonicalPointIdxOfU7003 (CryptoGames.RFC7748.decodeU255 (compPubOfIdx j)) = some j := by
  revert j; decide +kernel

private theorem compDh_eq_bytes :
    compDhByIdx 2 0 = dh20Bytes ∧ compDhByIdx 0 2 = dh20Bytes ∧
    compDhByIdx 1 3 = dh13Bytes ∧ compDhByIdx 3 1 = dh13Bytes ∧
    compDhByIdx 2 3 = dh23Bytes ∧ compDhByIdx 3 2 = dh23Bytes ∧
    compDhByIdx 2 4 = dh24Bytes ∧ compDhByIdx 4 2 = dh24Bytes ∧
    compDhByIdx 4 5 = dh45Bytes ∧ compDhByIdx 5 4 = dh45Bytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold compDhByIdx; fast_decide)

theorem x25519_pub_facts :
    x25519PubBytesFast setup.aliceId = compPubOfIdx 0 ∧
    x25519PubBytesFast setup.bobId = compPubOfIdx 1 ∧
    x25519PubBytesFast setup.spk = compPubOfIdx 2 ∧
    x25519PubBytesFast ek0Bytes = compPubOfIdx 3 ∧
    x25519PubBytesFast dhsA0Bytes = compPubOfIdx 4 ∧
    x25519PubBytesFast coins2Bytes = compPubOfIdx 5 ∧
    x25519PubBytesFast (clamp setup.aliceId) = compPubOfIdx 0 ∧
    x25519PubBytesFast (clamp setup.bobId) = compPubOfIdx 1 ∧
    x25519PubBytesFast (clamp setup.spk) = compPubOfIdx 2 ∧
    x25519PubBytesFast (clamp ek0Bytes) = compPubOfIdx 3 ∧
    x25519PubBytesFast (clamp dhsA0Bytes) = compPubOfIdx 4 ∧
    x25519PubBytesFast (clamp coins2Bytes) = compPubOfIdx 5 := by
  have hl := coins_slice_props
  have h0 := x25519Pub7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.1 sec_idx_0
  have h1 := x25519Pub7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.2.1 sec_idx_1
  have h2 := x25519Pub7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.2.2 sec_idx_2
  have h3 := x25519Pub7003_of_idx hl.2.2.2.2.2.2.2.2.1 sec_idx_3
  have h4 := x25519Pub7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.1 sec_idx_4
  have h5 := x25519Pub7003_of_idx hl.2.2.2.2.2.1 sec_idx_5
  exact ⟨h0, h1, h2, h3, h4, h5,
    (x25519Pub_clamp hl.2.2.2.2.2.2.2.2.2.2.2.1).trans h0,
    (x25519Pub_clamp hl.2.2.2.2.2.2.2.2.2.2.2.2.1).trans h1,
    (x25519Pub_clamp hl.2.2.2.2.2.2.2.2.2.2.2.2.2).trans h2,
    (x25519Pub_clamp hl.2.2.2.2.2.2.2.2.1).trans h3,
    (x25519Pub_clamp hl.2.2.2.2.2.2.2.2.2.2.1).trans h4,
    (x25519Pub_clamp hl.2.2.2.2.2.1).trans h5⟩

private theorem dh_55_a : x25519DhBytesFast coins2Bytes (compPubOfIdx 5) = dh55Bytes := by fast_decide
private theorem dh_nz :
    dh45Bytes ≠ List.replicate 32 0#8 ∧
    dh24Bytes ≠ List.replicate 32 0#8 ∧
    dh55Bytes ≠ List.replicate 32 0#8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem x25519_dh_comm_facts :
    x25519DhBytesFast setup.spk (compPubOfIdx 0) = dh20Bytes ∧
    x25519DhBytesFast setup.aliceId (compPubOfIdx 2) = dh20Bytes ∧
    x25519DhBytesFast (clamp setup.aliceId) (compPubOfIdx 2) = dh20Bytes ∧
    x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 0) = dh20Bytes ∧
    x25519DhBytesFast setup.bobId (compPubOfIdx 3) = dh13Bytes ∧
    x25519DhBytesFast ek0Bytes (compPubOfIdx 1) = dh13Bytes ∧
    x25519DhBytesFast (clamp ek0Bytes) (compPubOfIdx 1) = dh13Bytes ∧
    x25519DhBytesFast (clamp setup.bobId) (compPubOfIdx 3) = dh13Bytes ∧
    x25519DhBytesFast setup.spk (compPubOfIdx 3) = dh23Bytes ∧
    x25519DhBytesFast ek0Bytes (compPubOfIdx 2) = dh23Bytes ∧
    x25519DhBytesFast (clamp ek0Bytes) (compPubOfIdx 2) = dh23Bytes ∧
    x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 3) = dh23Bytes ∧
    x25519DhBytesFast setup.spk (compPubOfIdx 4) = dh24Bytes ∧
    x25519DhBytesFast dhsA0Bytes (compPubOfIdx 2) = dh24Bytes ∧
    x25519DhBytesFast (clamp dhsA0Bytes) (compPubOfIdx 2) = dh24Bytes ∧
    x25519DhBytesFast (clamp setup.spk) (compPubOfIdx 4) = dh24Bytes ∧
    x25519DhBytesFast dhsA0Bytes (compPubOfIdx 5) = dh45Bytes ∧
    x25519DhBytesFast coins2Bytes (compPubOfIdx 4) = dh45Bytes ∧
    x25519DhBytesFast (clamp coins2Bytes) (compPubOfIdx 4) = dh45Bytes ∧
    x25519DhBytesFast (clamp dhsA0Bytes) (compPubOfIdx 5) = dh45Bytes ∧
    x25519DhBytesFast coins2Bytes (compPubOfIdx 5) = dh55Bytes ∧
    x25519DhBytesFast (clamp coins2Bytes) (compPubOfIdx 5) = dh55Bytes ∧
    dh45Bytes ≠ List.replicate 32 0#8 ∧
    dh24Bytes ≠ List.replicate 32 0#8 ∧
    dh55Bytes ≠ List.replicate 32 0#8 := by
  have hl := coins_slice_props
  have hd := compDh_eq_bytes
  have h20a := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.2.2 sec_idx_2 (pub_u_idx 0) rfl).trans hd.1
  have h20b := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.1 sec_idx_0 (pub_u_idx 2) rfl).trans hd.2.1
  have h13a := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.2.1 sec_idx_1 (pub_u_idx 3) rfl).trans hd.2.2.1
  have h13b := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.1 sec_idx_3 (pub_u_idx 1) rfl).trans hd.2.2.2.1
  have h23a := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.2.2 sec_idx_2 (pub_u_idx 3) rfl).trans hd.2.2.2.2.1
  have h23b := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.1 sec_idx_3 (pub_u_idx 2) rfl).trans hd.2.2.2.2.2.1
  have h24a := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.2.2.2 sec_idx_2 (pub_u_idx 4) rfl).trans hd.2.2.2.2.2.2.1
  have h24b := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.1 sec_idx_4 (pub_u_idx 2) rfl).trans hd.2.2.2.2.2.2.2.1
  have h45a := (x25519Dh7003_of_idx hl.2.2.2.2.2.2.2.2.2.2.1 sec_idx_4 (pub_u_idx 5) rfl).trans hd.2.2.2.2.2.2.2.2.1
  have h45b := (x25519Dh7003_of_idx hl.2.2.2.2.2.1 sec_idx_5 (pub_u_idx 4) rfl).trans hd.2.2.2.2.2.2.2.2.2
  exact ⟨h20a, h20b, (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.2.2.2.1).trans h20b,
    (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.2.2.2.2.2).trans h20a,
    h13a, h13b, (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.1).trans h13b,
    (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.2.2.2.2.1).trans h13a,
    h23a, h23b, (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.1).trans h23b,
    (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.2.2.2.2.2).trans h23a,
    h24a, h24b, (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.2.2.1).trans h24b,
    (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.2.2.2.2.2).trans h24a,
    h45a, h45b, (x25519Dh_clamp hl.2.2.2.2.2.1).trans h45b,
    (x25519Dh_clamp hl.2.2.2.2.2.2.2.2.2.2.1).trans h45a,
    dh_55_a, (x25519Dh_clamp hl.2.2.2.2.2.1).trans dh_55_a, dh_nz.1, dh_nz.2.1, dh_nz.2.2⟩

/-! ## 3. Kyber-1024 Roundtrip (`defaultKyberFuel`) -/

theorem kyber_lengths_7003 :
    setup.kyberPk.length = 1568 ∧
    (setup.kyberSec.drop 1).length = 3168 ∧
    ent0Bytes.length = 32 ∧
    kyberCt0Bytes.length = 1568 ∧
    kyberSs0Bytes.length = 32 := by
  dsimp only [setup, ent0Bytes, kyberCt0Bytes, kyberSs0Bytes]
  simp -failIfUnchanged only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast,
    List.length_drop, leBytesFast_length]
  decide

theorem kyber_encaps_7003 :
    kyber1024EncapsBounded defaultKyberFuel setup.kyberPk ent0Bytes =
      some (kyberCt0Bytes, kyberSs0Bytes) := by
  have hpk : setup.kyberPk = kyber7003Pk := by
    dsimp only [setup, kyber7003Pk]; rw [natBytes_eq_leBytesFast]; rfl
  have he0 : ent0Bytes = kyber7003E0 := by
    dsimp only [ent0Bytes, kyber7003E0]; rw [leBytes_eq_leBytesFast]; rfl
  have hct : kyberCt0Bytes = kyber7003Ct0 := rfl
  have hss : kyberSs0Bytes = kyber7003Ss0 := by
    dsimp only [kyberSs0Bytes, kyber7003Ss0]; rw [leBytes_eq_leBytesFast]; rfl
  rw [hpk, he0, hct, hss]
  exact kyber7003_encaps_eval

theorem kyber_decaps_7003 :
    kyber1024DecapsBounded defaultKyberFuel (setup.kyberSec.drop 1) kyberCt0Bytes =
      some kyberSs0Bytes := by
  have hsk : setup.kyberSec.drop 1 = kyber7003Sk := by
    dsimp only [setup, kyber7003Sk]; rw [natBytes_eq_leBytesFast]; rfl
  have hct : kyberCt0Bytes = kyber7003Ct0 := rfl
  have hss : kyberSs0Bytes = kyber7003Ss0 := by
    dsimp only [kyberSs0Bytes, kyber7003Ss0]; rw [leBytes_eq_leBytesFast]; rfl
  rw [hsk, hct, hss]
  exact kyber7003_decaps_eval

/-! ## 4. Real SHA-256 / HMAC / HKDF & AES-256-CBC Evaluations -/

theorem pqxdh_kdf_facts_real :
    hkdfExtractFast (List.replicate 32 0#8)
      (List.replicate 32 0xff#8 ++ dh20Bytes ++ dh13Bytes ++ dh23Bytes ++ kyberSs0Bytes) =
      prkPqxdhBytes ∧
    hkdfBlock1Fast prkPqxdhBytes infoPqxdhBytes = rk0Bytes ∧
    hkdfBlock2Fast prkPqxdhBytes infoPqxdhBytes = ck0Bytes ∧
    hkdfBlock3Fast prkPqxdhBytes infoPqxdhBytes = pqrBytes := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fast_decide

private theorem ra_enc1 : aesCbcEncryptFast encKey1Bytes iv1Bytes pt1M2Bytes = ct1M2Bytes := by
  fast_decide

private theorem ra_dec1 : aesCbcDecryptFast encKey1Bytes iv1Bytes ct1M2Bytes = some pt1M2Bytes := by
  fast_decide

private theorem ra_mac1 :
    (hmacSha256Fast macKey1Bytes
      (ecKey (compPubOfIdx 0) ++ (ecKey (compPubOfIdx 1) ++ wire1M2Bytes))).take 8 = mac1M2Bytes := by
  fast_decide

theorem ratchet_a_facts_real :
    hmacSha256Fast rk0Bytes dh24Bytes = prkA1Bytes ∧
    hkdfBlock1Fast prkA1Bytes infoRatchetBytes = rk1Bytes ∧
    hkdfBlock2Fast prkA1Bytes infoRatchetBytes = cksA0Bytes ∧
    hmacSha256Fast cksA0Bytes [0x01#8] = seedA0Bytes ∧
    hmacSha256Fast cksA0Bytes [0x02#8] = cksA1Bytes ∧
    hmacSha256Fast salt1Bytes seedA0Bytes = prkMsg1Bytes ∧
    hkdfBlock1Fast prkMsg1Bytes infoMessageKeysBytes = encKey1Bytes ∧
    hkdfBlock2Fast prkMsg1Bytes infoMessageKeysBytes = macKey1Bytes ∧
    hkdfBlock3Fast prkMsg1Bytes infoMessageKeysBytes = ivBlock1Bytes ∧
    ivBlock1Bytes.take 16 = iv1Bytes ∧
    aesCbcEncryptFast encKey1Bytes iv1Bytes pt1M2Bytes = ct1M2Bytes ∧
    aesCbcDecryptFast encKey1Bytes iv1Bytes ct1M2Bytes = some pt1M2Bytes ∧
    (hmacSha256Fast macKey1Bytes
      (ecKey (compPubOfIdx 0) ++ (ecKey (compPubOfIdx 1) ++ wire1M2Bytes))).take 8 = mac1M2Bytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ra_enc1, ra_dec1, ra_mac1⟩ <;> fast_decide

private theorem rb_enc3 : aesCbcEncryptFast encKey3Bytes iv3Bytes pt3M2Bytes = ct3M2Bytes := by
  fast_decide

private theorem rb_dec3 : aesCbcDecryptFast encKey3Bytes iv3Bytes ct3M2Bytes = some pt3M2Bytes := by
  fast_decide

private theorem rb_mac3 :
    (hmacSha256Fast macKey3Bytes
      (ecKey (compPubOfIdx 1) ++ (ecKey (compPubOfIdx 0) ++ wire3M2Bytes))).take 8 = mac3M2Bytes := by
  fast_decide

theorem ratchet_b_facts_real :
    hmacSha256Fast rk1Bytes dh45Bytes = prkB1Bytes ∧
    hkdfBlock1Fast prkB1Bytes infoRatchetBytes = rk2Bytes ∧
    hkdfBlock2Fast prkB1Bytes infoRatchetBytes = cksB0Bytes ∧
    hmacSha256Fast cksB0Bytes [0x01#8] = seedB0Bytes ∧
    hmacSha256Fast cksB0Bytes [0x02#8] = cksB1Bytes ∧
    hmacSha256Fast salt3Bytes seedB0Bytes = prkMsg3Bytes ∧
    hkdfBlock1Fast prkMsg3Bytes infoMessageKeysBytes = encKey3Bytes ∧
    hkdfBlock2Fast prkMsg3Bytes infoMessageKeysBytes = macKey3Bytes ∧
    hkdfBlock3Fast prkMsg3Bytes infoMessageKeysBytes = ivBlock3Bytes ∧
    ivBlock3Bytes.take 16 = iv3Bytes ∧
    aesCbcEncryptFast encKey3Bytes iv3Bytes pt3M2Bytes = ct3M2Bytes ∧
    aesCbcDecryptFast encKey3Bytes iv3Bytes ct3M2Bytes = some pt3M2Bytes ∧
    (hmacSha256Fast macKey3Bytes
      (ecKey (compPubOfIdx 1) ++ (ecKey (compPubOfIdx 0) ++ wire3M2Bytes))).take 8 = mac3M2Bytes := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rb_enc3, rb_dec3, rb_mac3⟩ <;> fast_decide

theorem ratchet_bb_facts_real :
    hmacSha256Fast rk2Bytes dh55Bytes = prkBBBytes ∧
    hkdfBlock2Fast prkBBBytes infoRatchetBytes = cksBB0Bytes ∧
    hmacSha256Fast cksBB0Bytes [0x01#8] = seedBB0Bytes := by
  refine ⟨?_, ?_, ?_⟩ <;> fast_decide

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval
