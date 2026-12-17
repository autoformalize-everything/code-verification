/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
public import BugInjection.Proofs.Computational.NatTail.Bug35Witness
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip
import BugInjection.Proofs.Computational.NatTail.SharedInitCarrier
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase
import LibsignalBinary.Proofs.SpqrV1Sync.Codec.PbState
import LibsignalBinary.Proofs.Cli.AddressParamDefs
import LibsignalBinary.Proofs.Cli.MainBridge3
import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Image-Free Computational Witness for `Natural/Bug21` (`NatTail.Bug21Witness`)

Constructs a domain-valid `PqParty` state `nat21StA5` obtained by applying 4 valid
DH-ratchet `ReachablePqxdhSession.recv` steps (`nat21Ek 1 .. nat21Ek 4`) to Alice's
post-`init` state `natStA1`, yielding 5 distinct receiver chains `[ek0, ek1, ek2, ek3, ek4]`
(`length = MAX_RECEIVER_CHAINS = 5`).

Feeding a 6th valid whisper message `nat21Msg6` carrying a fresh peer ratchet key
`nat21Ek 5 ∉ {ek0, ek1, ek2, ek3, ek4}` and `counter = 0#32`:
- Under clean libsignal (`pqRecvWhisperModel`), `dh_ratchet_step` evicts `ek0` (`remove(0)`),
  retains `ek5`, and decrypts `nat21Msg6` cleanly (`Outcome.exited 0 ... ≠ Outcome.aborted`).
- Under `Natural/Bug21` (`double_ratchet.rs:308`: `self.receiver_chains.pop()`), `dh_ratchet_step`
  evicts the newly pushed `ek5` instead of `ek0`, so the immediately following
  `consume_message_key` panics in `set_receiver_chain_key` (`double_ratchet.rs:366:14`),
  exiting with `SIGABRT` and stderr in `cliAbortStderrBanners` (`Outcome.aborted`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Bug21Witness

open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (
  ChainKey GhostState IdentityKey KeyPair MessageType Mut PrivateKey ProtoSignalMessage
  PublicKey RatchetState ReceiverChain SenderChain SessionState SignalMessage TripleRatchet
  aesCbcDecrypt aesCbcEncrypt computeMac currentVersion macLength
)
open CryptoGames.Ratchet (clampScalar)
open CryptoVerification.E2E (
  Bytes ReachablePqxdhSession UnreachedPqxdhPrimitives keyPairOf pqxdhSessionParams
  pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  Inputs Outcome PqParty PqxdhPartyInSpecDomain cliRun encodeDir pqRecvInputs
  pqRecvWhisperModel pqxdhExpectedOutcome realCrypto realPEParams stdinCapBytes
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (
  aes256Dec_aes256Enc
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  reachablePqxdhSessionFor_partyAddress_iff
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPqFor_encodeRecord_le_1209331_of_eq
)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  initPbA natBundleB natGA natMeA natSpkPriv natStA1 natXA nat_init_spec
  nat_spqrDecodeState_initA nat_stA1_in_domain realCrypto_x25519_ne_zero
)
open CryptoVerification.LibsignalSession (
  publicKey_deserialize_serialize publicKey_serialize_length
)
open BugInjection.Proofs.Computational.NatTail.Bug35Witness (
  nat35Plaintext nat35PqMsg
)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  computeMac_length_8 encodeBytesField_length_le encodeUint32Field_length_le
  mut_exec_bind mut_exec_fromSessionState mut_exec_get mut_exec_liftE
  mut_exec_modify mut_exec_onRatchet mut_exec_pure mut_exec_set
  pqParty_in_domain_of_reachable
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec
  CryptoGames.Ratchet.rootKdf CryptoGames.Ratchet.chainHmac
  CryptoGames.HMAC.hmacWith CryptoGames.HMAC.sha256With
  CryptoGames.LibsignalSession.MessageKeyGenerator.generateKeys
  CryptoGames.LibsignalSession.aesCbcEncrypt CryptoGames.LibsignalSession.computeMac
  CryptoGames.LibsignalSession.KeyPair.generate
  CryptoVerification.LibsignalSpqrV1.spqrHkdfWith

/-! ## 1. Aborted-Whisper Refutation Carrier -/

/-- If `cliRun elf` produces `some .aborted` on a domain-valid whisper `recv` input within
`stdinCapBytes` whose expected clean outcome is not `.aborted`, `BinaryRefinementRefuted bytes`
holds unconditionally. -/
theorem binaryRefinementRefuted_of_recv_whisper_aborted {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (_hcLen : c.length < 2 ^ 32)
    (hcCap : (wireWhisper :: c).length ≤ stdinCapBytes) (rc : BitVec 256)
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some .aborted)
    (hNe : Outcome.aborted ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes :=
  BugInjection.Proofs.Computational.Tier1b.WitnessCommon.binaryRefinementRefuted_of_recv_whisper_ne
    hParse st hDom c hcCap rc hRun hNe

/-! ## 2. Six Pairwise-Distinct Valid X25519 Ratchet Keys (`ek0 .. ek5`) -/

/-- Concrete 32-byte raw secret seed for peer DH-ratchet key `k` (`k ∈ {1..5}`). -/
@[expose] def nat21Sk (k : Nat) : List.Vector (BitVec 8) 32 :=
  List.Vector.replicate 32 (BitVec.ofNat 8 (0x50 + k))

/-- Concrete peer DH-ratchet public key `k` (`k ∈ {1..5}`). -/
@[expose] noncomputable def nat21Ek (k : Nat) : PublicKey :=
  ⟨realPEParams.C.pubKey (clampScalar (nat21Sk k))⟩

private theorem nat21Ek_ne_of_fold {a1 a2 : List.Vector (BitVec 8) 32}
    (hne : SharedInitCarrier.foldHalf (VerifiedLibraries.Common.clampScalar a1.toList %
        VerifiedLibraries.Common.edOrderL) ≠
      SharedInitCarrier.foldHalf (VerifiedLibraries.Common.clampScalar a2.toList %
        VerifiedLibraries.Common.edOrderL)) :
    (⟨realPEParams.C.pubKey (clampScalar a1)⟩ : PublicKey) ≠
      ⟨realPEParams.C.pubKey (clampScalar a2)⟩ := fun h =>
  hne (SharedInitCarrier.foldHalf_eq_of_pubKey_eq (congrArg PublicKey.bytes h))

private def nat21FoldNeB (i j : Nat) : Bool :=
  SharedInitCarrier.foldHalf (VerifiedLibraries.Common.clampScalar (nat21Sk i).toList %
    VerifiedLibraries.Common.edOrderL) !=
  SharedInitCarrier.foldHalf (VerifiedLibraries.Common.clampScalar (nat21Sk j).toList %
    VerifiedLibraries.Common.edOrderL)

private theorem nat21FoldNeB_all :
    (nat21FoldNeB 1 2 && nat21FoldNeB 1 3 && nat21FoldNeB 1 4 && nat21FoldNeB 1 5 && nat21FoldNeB 1 6 &&
     nat21FoldNeB 2 3 && nat21FoldNeB 2 4 && nat21FoldNeB 2 5 && nat21FoldNeB 2 6 &&
     nat21FoldNeB 3 4 && nat21FoldNeB 3 5 && nat21FoldNeB 3 6 &&
     nat21FoldNeB 4 5 && nat21FoldNeB 4 6 &&
     nat21FoldNeB 5 6) = true := by rfl_kernel

theorem nat21Ek_ne {i j : Nat} (hi1 : 1 ≤ i) (hij : i < j) (hj6 : j ≤ 6) :
    nat21Ek i ≠ nat21Ek j := by
  have hall := nat21FoldNeB_all
  simp only [Bool.and_eq_true] at hall
  have hneB : nat21FoldNeB i j = true := by
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> (
      have : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> first | omega | tauto)
  exact nat21Ek_ne_of_fold (bne_iff_ne.mp hneB)

private theorem nat21Ek_ne_of_ne {i j : Nat} (hi : 1 ≤ i ∧ i ≤ 6) (hj : 1 ≤ j ∧ j ≤ 6)
    (hne : i ≠ j) : nat21Ek i ≠ nat21Ek j :=
  match Nat.lt_or_gt_of_ne hne with
  | .inl hlt => nat21Ek_ne hi.1 hlt hj.2
  | .inr hgt => (nat21Ek_ne hj.1 hgt hi.2).symm

/-- Five concrete indices `k1 < k2 < k3 < k4 < k5 ∈ {1..6}` whose public keys are pairwise
distinct and all distinct from `⟨natBundleB.spkPub⟩`. -/
theorem nat21_pick5_indices :
    ∃ k1 k2 k3 k4 k5 : Nat,
      1 ≤ k1 ∧ k1 < k2 ∧ k2 < k3 ∧ k3 < k4 ∧ k4 < k5 ∧ k5 ≤ 6 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k1 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k2 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k3 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k4 ∧
      (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek k5 := by
  let spk : PublicKey := ⟨natBundleB.spkPub⟩
  have hskip (m : Nat) (hm : 1 ≤ m ∧ m ≤ 6) (heq : spk = nat21Ek m)
      (a b c d e : Nat) (hord : 1 ≤ a ∧ a < b ∧ b < c ∧ c < d ∧ d < e ∧ e ≤ 6)
      (hne : a ≠ m ∧ b ≠ m ∧ c ≠ m ∧ d ≠ m ∧ e ≠ m) :
      ∃ k1 k2 k3 k4 k5 : Nat,
        1 ≤ k1 ∧ k1 < k2 ∧ k2 < k3 ∧ k3 < k4 ∧ k4 < k5 ∧ k5 ≤ 6 ∧
        spk ≠ nat21Ek k1 ∧ spk ≠ nat21Ek k2 ∧ spk ≠ nat21Ek k3 ∧ spk ≠ nat21Ek k4 ∧ spk ≠ nat21Ek k5 :=
    ⟨a, b, c, d, e, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2.1, hord.2.2.2.2.2,
      heq ▸ nat21Ek_ne_of_ne hm ⟨by omega, by omega⟩ hne.1.symm,
      heq ▸ nat21Ek_ne_of_ne hm ⟨by omega, by omega⟩ hne.2.1.symm,
      heq ▸ nat21Ek_ne_of_ne hm ⟨by omega, by omega⟩ hne.2.2.1.symm,
      heq ▸ nat21Ek_ne_of_ne hm ⟨by omega, by omega⟩ hne.2.2.2.1.symm,
      heq ▸ nat21Ek_ne_of_ne hm ⟨by omega, by omega⟩ hne.2.2.2.2.symm⟩
  by_cases h1 : spk = nat21Ek 1
  · exact hskip 1 (by omega) h1 2 3 4 5 6 (by omega) (by omega)
  · by_cases h2 : spk = nat21Ek 2
    · exact hskip 2 (by omega) h2 1 3 4 5 6 (by omega) (by omega)
    · by_cases h3 : spk = nat21Ek 3
      · exact hskip 3 (by omega) h3 1 2 4 5 6 (by omega) (by omega)
      · by_cases h4 : spk = nat21Ek 4
        · exact hskip 4 (by omega) h4 1 2 3 5 6 (by omega) (by omega)
        · by_cases h5 : spk = nat21Ek 5
          · exact hskip 5 (by omega) h5 1 2 3 4 6 (by omega) (by omega)
          · exact ⟨1, 2, 3, 4, 5, by omega, by omega, by omega, by omega, by omega, by omega,
              h1, h2, h3, h4, h5⟩

@[expose] noncomputable def nat21Idx1 : Nat := Classical.choose nat21_pick5_indices
@[expose] noncomputable def nat21Idx2 : Nat := Classical.choose (Classical.choose_spec nat21_pick5_indices)
@[expose] noncomputable def nat21Idx3 : Nat := Classical.choose (Classical.choose_spec (Classical.choose_spec nat21_pick5_indices))
@[expose] noncomputable def nat21Idx4 : Nat := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec nat21_pick5_indices)))
@[expose] noncomputable def nat21Idx5 : Nat := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec nat21_pick5_indices))))

theorem nat21Idx_spec :
    1 ≤ nat21Idx1 ∧ nat21Idx1 < nat21Idx2 ∧ nat21Idx2 < nat21Idx3 ∧
    nat21Idx3 < nat21Idx4 ∧ nat21Idx4 < nat21Idx5 ∧ nat21Idx5 ≤ 6 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx1 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx2 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx3 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx4 ∧
    (⟨natBundleB.spkPub⟩ : PublicKey) ≠ nat21Ek nat21Idx5 :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec nat21_pick5_indices))))

/-! ## 3. SPQR `nat35PqMsg` Fixed-Point Post-Receive State -/

private theorem nat21_spqr_step1_and_fixed_aux
    (F : CryptoGames.LibsignalSession.ShaCompress)
    (K : CryptoVerification.LibsignalSpqrV1.MlKem)
    (ak rk mk stBytes : Bytes)
    (hrk : rk.length = 32) (hmk : mk.length = 32)
    (hne : stBytes.isEmpty = false)
    (hdec : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState stBytes =
      .ok (CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState (initPbA ak rk mk))) :
    ∃ st1 : Bytes,
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recvPanics stBytes nat35PqMsg = false ∧
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recv stBytes nat35PqMsg = .ok (st1, none) ∧
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recvPanics st1 nat35PqMsg = false ∧
      (CryptoVerification.LibsignalSpqrV1.spqrV1Session F K).recv st1 nat35PqMsg = .ok (st1, none) := by
  open CryptoVerification.LibsignalSpqrV1 in
  have hdec' : Proto.decodeState stBytes = .ok (pbToPqRatchetState (initPbA ak rk mk)) := by
    dsimp only [Proto.spqrDecodeState] at hdec
    rw [hne] at hdec; simp only [Bool.false_eq_true, ↓reduceIte] at hdec
    dsimp only [Proto.decodeState]
    cases hd : PqRatchetState.decode stBytes with
    | ok st => rw [hd] at hdec; exact congrArg Except.ok (Except.ok.inj hdec)
    | error e => rw [hd] at hdec; cases hdec
  have hds0 : decodeState (spqrDeps F K) stBytes = .ok (initPbA ak rk mk) := by
    unfold decodeState; rw [hne]
    simp only [Bool.false_eq_true, ↓reduceIte, spqrDeps, hdec', pqRatchetStateToPb,
      pbToPqRatchetState, initPbA, Option.map]
  have hpre : msgPreamble nat35PqMsg =
      .ok { version := 1#8, epoch := 1#64, index := 0#32, remaining := [0#8] } := rfl
  let st0Inner : Chunked.SendEk.KeysUnsampled (spqrAuthApi F) :=
    { uc := { epoch := 1#64, auth := Authenticator.fromPb { rootKey := rk, macKey := mk } } }
  let genr8r : CryptoVerification.LibsignalSpqrV1.Bytes :=
    spqrHkdfWith F (List.replicate 32 0#8) ak chainStartInfo 96
  have hgen96 : genr8r.length = 96 := by
    dsimp only [genr8r]; unfold spqrHkdfWith; exact length_hkdfExpand F _ _ 96
  let ch0 : Chain :=
    { dir := .a2b
      currentEpoch := 0#64
      sendEpoch := 0#64
      links := [{ send := Chain.cedForDirection genr8r .a2b
                  recv := Chain.cedForDirection genr8r .b2a }]
      nextRoot := genr8r.take 32
      params := { maxJump := 0#32, maxOooKeys := 0#32 } }
  let pb1 : PqRatchetStatePB V1State :=
    { inner := some (States.into_pb (P := spqrPolyApi) (Au := spqrAuthApi F) (.keysUnsampled st0Inner))
      versionNegotiation := none
      chain := some ch0.intoPb }
  let st1 : CryptoVerification.E2E.Bytes := (spqrDeps F K).encodeState pb1
  have hch_new : Chain.new (spqrHkdfWith F) ak .a2b { maxJump := 0#32, maxOooKeys := 0#32 } =
      .ok ch0 := rfl
  have hrecv0 : recv (spqrDeps F K) (spqrHkdfWith F) stBytes nat35PqMsg =
      .ok { state := st1, key := none } := by
    unfold recv; rw [hpre]
    dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]; rw [hds0]
    simp only [SpqrApiResult.ofChainResult, stateVersion, initPbA, Version.toU8, spqrDeps,
      Message.deserialize, MessageType.tryFromU8, States.from_pb,
      Unchunked.SendEk.KeysUnsampled.from_pb, Chunked.SendEk.KeysUnsampled.from_pb,
      States.recv, chainFrom, chainFromVersionNegotiation, Direction.fromI32?, hch_new,
      Chain.recvKey, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Functor.map, Except.map,
      show (1#8 : BitVec 8) < (1#32 : BitVec 32).truncate 8 ↔ False by decide,
      show ¬ ((1#8 : BitVec 8) > 1#8) by decide,
      show ((1#8 : BitVec 8) != 1#8) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ((1#8 : BitVec 8) == 1#8) = true from rfl,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl,
      show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
      show ((0#32 : BitVec 32) == 0#32) = true from rfl,
      show ((0#8 : BitVec 8) == 0#8) = true from rfl,
      Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte, List.isEmpty_nil]
    rfl
  have hst1_lt : st1.length < 2 ^ 64 := by
    have hle := CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_le_rawPqState
      (pbToPqRatchetState pb1)
    have hraw : CryptoVerification.SpqrV1.Top.StateSize.rawPqState (pbToPqRatchetState pb1) ≤ 1024 := by
      simp only [pb1, pbToPqRatchetState, States.into_pb,
        Chunked.SendEk.KeysUnsampled.into_pb, Unchunked.SendEk.KeysUnsampled.into_pb,
        st0Inner, spqrAuthApi, Authenticator.intoPb, ch0, Chain.intoPb,
        ChainEpochDirection.intoPb, Chain.cedForDirection, ChainEpochDirection.new, KeyHistory.new,
        CryptoVerification.SpqrV1.Top.StateSize.rawPqState,
        CryptoVerification.SpqrV1.Top.StateSize.optRaw,
        CryptoVerification.SpqrV1.Top.StateSize.rawChain,
        CryptoVerification.SpqrV1.Top.StateSize.rawChainEpoch,
        CryptoVerification.SpqrV1.Top.StateSize.rawEpochDir,
        CryptoVerification.SpqrV1.Top.StateSize.rawPqInner,
        CryptoVerification.SpqrV1.Top.StateSize.rawV1State,
        CryptoVerification.SpqrV1.Top.StateSize.rawInnerState,
        CryptoVerification.SpqrV1.Top.StateSize.rawChKeysUnsampled,
        CryptoVerification.SpqrV1.Top.StateSize.rawUcKeysUnsampled,
        CryptoVerification.SpqrV1.Top.StateSize.rawAuth,
        Authenticator.fromPb,
        Option.map_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_nil, List.length_take, List.length_drop, hgen96, hrk, hmk]
      omega
    dsimp only [st1, spqrDeps]
    omega
  have hds1 : decodeState (spqrDeps F K) st1 = .ok pb1 :=
    CryptoVerification.SpqrV1Sync.Codec.decodeState_spqrDeps_encodeState F K pb1 hst1_lt
  have hch_rt : Chain.fromPb ch0.intoPb = .ok ch0 := by
    have hsnd : (Chain.cedForDirection genr8r .a2b).next.length = 32 := by
      simp [Chain.cedForDirection, ChainEpochDirection.new, hgen96]
    have hrcv : (Chain.cedForDirection genr8r .b2a).next.length = 32 := by
      simp [Chain.cedForDirection, ChainEpochDirection.new, hgen96]
    simp only [ch0, Chain.intoPb, Chain.fromPb, Direction.toI32, Direction.fromI32?,
      List.map_cons, List.map_nil, Chain.linksFromPb, ChainEpochDirection.intoPb,
      ChainEpochDirection.fromPb, hsnd, hrcv,
      show ((32 : Nat) != 32) = false from rfl, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hrecv1 : recv (spqrDeps F K) (spqrHkdfWith F) st1 nat35PqMsg =
      .ok { state := st1, key := none } := by
    unfold recv; rw [hpre]
    dsimp only [SpqrApiResult.ofError, Bind.bind, Except.bind]; rw [hds1]
    simp only [SpqrApiResult.ofChainResult, stateVersion, pb1, Version.toU8, spqrDeps,
      Message.deserialize, MessageType.tryFromU8, States.from_pb, States.into_pb,
      Chunked.SendEk.KeysUnsampled.from_pb, Chunked.SendEk.KeysUnsampled.into_pb,
      Unchunked.SendEk.KeysUnsampled.from_pb, Unchunked.SendEk.KeysUnsampled.into_pb,
      States.recv, chainFrom, hch_rt, Chain.recvKey,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Functor.map, Except.map,
      show (1#8 : BitVec 8) < 1#8 ↔ False by decide,
      show ((1#8 : BitVec 8) != 1#8) = false from rfl,
      show ((1#8 : BitVec 8) == 0#8) = false from rfl,
      show ((1#8 : BitVec 8) == 1#8) = true from rfl,
      show ((1#64 : BitVec 64) == 0#64) = false from rfl,
      show ((1#64 : BitVec 64) - 1#64 == 0#64) = true from rfl,
      show ((0#32 : BitVec 32) == 0#32) = true from rfl,
      show ((0#8 : BitVec 8) == 0#8) = true from rfl,
      Bool.false_and, Bool.false_eq_true, Bool.and_self, ↓reduceIte, List.isEmpty_nil]
    rfl
  refine ⟨st1, ?_, ?_, ?_, ?_⟩ <;> (
    dsimp only [spqrV1Session, CryptoVerification.LibsignalTripleRatchet.SpqrModel.spqrWith]
    rw [spqrV1_eq]; dsimp only [toSpqrModel, recvPanicsSaltB, recvPanicsB, recvKeyToSalt?,
      messageKeyToSalt?]
    (first | rw [hrecv0] | rw [hrecv1]); try simp)

/-- Step-1 SPQR receive on `init .a2b pqr0` produces a fixed-point state `st1` that accepts
`nat35PqMsg` arbitrarily many times without panicking and returns `(st1, none)`. -/
theorem nat21_spqr_step1_and_fixed (pqr0 : BitVec 256) :
    ∃ st1 : Bytes,
      (pqxdhSpqrSession realPEParams).recvPanics
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = .ok (st1, none) ∧
      (pqxdhSpqrSession realPEParams).recvPanics st1 nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv st1 nat35PqMsg = .ok (st1, none) := by
  have hdec := nat_spqrDecodeState_initA pqr0
  have hauth_lens :
      (CryptoVerification.LibsignalSpqrV1.Authenticator.new realCrypto.F
        (CryptoGames.HMAC.keyToBytes32 pqr0) 1#64).rootKey.length = 32 ∧
      (CryptoVerification.LibsignalSpqrV1.Authenticator.new realCrypto.F
        (CryptoGames.HMAC.keyToBytes32 pqr0) 1#64).macKey.length = 32 := by
    dsimp only [CryptoVerification.LibsignalSpqrV1.Authenticator.new,
      CryptoVerification.LibsignalSpqrV1.Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
    exact ⟨by rw [List.length_take, CryptoVerification.LibsignalSpqrV1.length_hkdfExpand]; decide,
      by rw [List.length_drop, CryptoVerification.LibsignalSpqrV1.length_hkdfExpand]⟩
  dsimp only [pqxdhSpqrSession] at hdec ⊢
  generalize (CryptoVerification.LibsignalSpqrV1.spqrV1Session realPEParams.C.F
    realPEParams.Q.K).init .a2b pqr0 = stBytes at hdec ⊢
  have hne : stBytes.isEmpty = false := by
    cases stBytes with
    | nil =>
      have hnil : CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState [] = .ok default := rfl
      rw [hnil] at hdec
      have hvn := congrArg (fun r => match r with
        | .ok s => s.versionNegotiation.isSome | .error _ => false) hdec
      dsimp only [CryptoVerification.LibsignalSpqrV1.pbToPqRatchetState, initPbA] at hvn
      cases hvn
    | cons _ _ => rfl
  exact nat21_spqr_step1_and_fixed_aux realPEParams.C.F realPEParams.Q.K _ _ _ stBytes
    hauth_lens.1 hauth_lens.2 hne hdec

/-! ## 4. Generic 1-Step DH-Ratchet Whisper Message & Receive Lemma -/

@[expose] noncomputable def nat21IdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩

@[expose] noncomputable def nat21IdB : IdentityKey :=
  ⟨⟨natBundleB.idPub⟩⟩

@[expose] noncomputable def nat21MkWhisper (rk : CryptoGames.Ratchet.RootKey)
    (ourPriv : PrivateKey) (k : Nat) :
    List (BitVec 8) × SignalMessage × CryptoGames.Ratchet.RootKey × ChainKey :=
  let ek := nat21Ek k
  let pair1 := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk
    (realPEParams.C.X (clampScalar ourPriv.bytes) ek.bytes).toList
  let rk1 := pair1.1
  let ck0 : ChainKey := ⟨pair1.2, 0#32⟩
  let mk := (ck0.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none
  let ct := aesCbcEncrypt realPEParams.C.E mk.cipherKey mk.iv nat35Plaintext
  let proto : ProtoSignalMessage :=
    { ratchetKey := some ek.serialize
      counter := some 0#32
      previousCounter := some 0#32
      ciphertext := some ct
      pqRatchet := some nat35PqMsg
      addresses := none }
  let content := 0x44#8 :: CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto
  let mac := computeMac realPEParams.C.F nat21IdB nat21IdA mk.macKey content
  let msgBytes := content ++ mac
  let sm : SignalMessage :=
    { messageVersion := currentVersion
      senderRatchetKey := ek
      counter := 0#32
      previousCounter := 0#32
      ciphertext := ct
      pqRatchet := nat35PqMsg
      addresses := none
      serialized := msgBytes }
  (msgBytes, sm, rk1, ck0)

private theorem nat21_mac_len (key : BitVec 256) (content : List (BitVec 8)) :
    (computeMac realPEParams.C.F nat21IdB nat21IdA key content).length = 8 :=
  computeMac_length_8 _ _ _ _ _

private theorem nat21MkWhisper_props (rk : CryptoGames.Ratchet.RootKey)
    (ourPriv : PrivateKey) (k : Nat) :
    let (msgBytes, sm, _, _) := nat21MkWhisper rk ourPriv k
    9 ≤ msgBytes.length ∧ msgBytes.length ≤ 300 ∧
    SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec msgBytes =
      .ok sm := by
  dsimp only [nat21MkWhisper]
  set ek := nat21Ek k
  set pair := CryptoGames.Ratchet.rootKdf realPEParams.C.F rk
    (realPEParams.C.X (clampScalar ourPriv.bytes) ek.bytes).toList
  set ck0 : ChainKey := ⟨pair.2, 0#32⟩
  set mk := (ck0.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none
  set ct := aesCbcEncrypt realPEParams.C.E mk.cipherKey mk.iv nat35Plaintext
  set proto : ProtoSignalMessage :=
    { ratchetKey := some ek.serialize, counter := some 0#32, previousCounter := some 0#32,
      ciphertext := some ct, pqRatchet := some nat35PqMsg, addresses := none }
  set content := 0x44#8 :: CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto
  set mac := computeMac realPEParams.C.F nat21IdB nat21IdA mk.macKey content
  have hct_len : ct.length = 16 := by
    dsimp only [ct]; rw [CryptoVerification.E2E.aesCbcEncrypt_length]; decide
  have hmac_len : mac.length = 8 := nat21_mac_len mk.macKey content
  have hge9 : 9 ≤ (content ++ mac).length := by
    simp only [content, List.length_append, List.length_cons, hmac_len]; omega
  have hle300 : (content ++ mac).length ≤ 300 := by
    have hp_le : (CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto).length ≤ 256 := by
      dsimp only [CryptoVerification.LibsignalProtoCodec.protoSignalCodec,
        CryptoVerification.LibsignalProtoCodec.encode, proto]
      have := encodeBytesField_length_le 1 ek.serialize
      have := encodeUint32Field_length_le 2 0#32
      have := encodeUint32Field_length_le 3 0#32
      have := encodeBytesField_length_le 4 ct
      have := encodeBytesField_length_le 5 nat35PqMsg
      have : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 6 none).length = 0 := rfl
      have := publicKey_serialize_length ek
      have : nat35PqMsg.length = 4 := rfl
      simp only [List.length_append]; omega
    simp only [content, List.length_append, List.length_cons, hmac_len]; omega
  refine ⟨hge9, hle300, ?_⟩
  have hlen : ¬ (content ++ mac).length < macLength + 1 := by dsimp only [macLength]; omega
  have hhead : (content ++ mac).headD 0 >>> 4 = currentVersion := by
    have h0 : (content ++ mac).headD 0 = 0x44#8 := by simp [content]
    rw [h0]; decide
  have hdec : CryptoVerification.LibsignalProtoCodec.protoSignalCodec.decode
      (((content ++ mac).take ((content ++ mac).length - macLength)).drop 1) = some proto := by
    have htake : (((content ++ mac).take ((content ++ mac).length - macLength)).drop 1) =
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec.encode proto := by
      dsimp only [content, macLength]
      rw [List.length_append, hmac_len, Nat.add_sub_cancel, List.take_left]; rfl
    rw [htake]
    refine CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip proto ?_
    intro v hv
    rcases hv with hv | hv | hv | hv
    · simp only [proto, Option.some.injEq] at hv; subst hv; rw [publicKey_serialize_length]; decide
    · simp only [proto, Option.some.injEq] at hv; subst hv; rw [hct_len]; decide
    · simp only [proto, Option.some.injEq] at hv; subst hv; decide
    · simp only [proto] at hv; cases hv
  have h34 : ¬ currentVersion < CryptoGames.LibsignalSession.preKyberVersion := by decide
  have h44 : ¬ currentVersion < currentVersion := by decide
  unfold SignalMessage.tryFrom
  simp only [hlen, hhead, h34, h44, hdec, proto, publicKey_deserialize_serialize,
    ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure, Option.getD_some]

private def Nat21SessInv (s : SessionState Bytes) (sc : SenderChain) (pqr : Bytes) : Prop :=
  s.version = currentVersion.zeroExtend 32 ∧ s.localIdentity = nat21IdA ∧
  s.remoteIdentity = some nat21IdB ∧ s.senderChain = some sc ∧ s.pqRatchetState = pqr

private def Nat21GhostInv (g : GhostState Bytes) (sc : SenderChain) (pqr : Bytes) : Prop :=
  ReachablePqxdhSession realPEParams natMeA natXA g ∧ g.party = .A ∧
  Nat21SessInv g.session sc pqr

private theorem nat21_dh_step_core (C : CryptoGames.LibsignalSession.Crypto)
    (spqr : CryptoGames.LibsignalSession.Spqr Bytes Bytes) (addrs : Option Bytes)
    (s : SessionState Bytes) (sc : SenderChain)
    (ek : PublicKey) (sm : SignalMessage) (rk1 : BitVec 256) (ck0 : ChainKey)
    (rk2 ckS0 : BitVec 256) (pqr' : Bytes)
    (hinv : Nat21SessInv s sc s.pqRatchetState)
    (hmiss : ∀ rc ∈ s.receiverChains, rc.senderRatchetKey ≠ ek)
    (hsm_ver : sm.messageVersion = currentVersion) (hsm_ek : sm.senderRatchetKey = ek)
    (hsm_ctr : sm.counter = 0#32) (hsm_pqr : sm.pqRatchet = nat35PqMsg) (hck0_idx : ck0.index = 0#32)
    (hcc1 : CryptoGames.LibsignalSession.rootCreateChain C s.rootKey ek
        sc.ratchetKey.privateKey = .ok (rk1, ck0))
    (hcc2 : CryptoGames.LibsignalSession.rootCreateChain C rk1 ek
        (KeyPair.generate C 0#256).privateKey = .ok (rk2, ⟨ckS0, 0#32⟩))
    (hpan : spqr.recvPanics s.pqRatchetState nat35PqMsg = false)
    (hspqr : spqr.recv s.pqRatchetState nat35PqMsg = .ok (pqr', none))
    (hmac : sm.verifyMacWithAddresses C.F addrs nat21IdB nat21IdA
        ((ck0.messageKeys C.F).generateKeys C.F none).macKey = true)
    (hdec_ct : aesCbcDecrypt C.D
        ((ck0.messageKeys C.F).generateKeys C.F none).cipherKey
        ((ck0.messageKeys C.F).generateKeys C.F none).iv
        sm.ciphertext = some nat35Plaintext) :
    ∃ (s' : SessionState Bytes) (ck1Key : BitVec 256) (sc' : SenderChain),
      SessionState.tryDecryptFromRecord C spqr addrs sm .whisper 0#256 s = (.ok nat35Plaintext, s') ∧
      Nat21SessInv s' sc' pqr' ∧
      s'.receiverChains =
        let appended := s.receiverChains ++
          [{ senderRatchetKey := ek, chainKey := some { key := ck1Key, index := 1#32 }, messageKeys := [] }]
        appended.drop (appended.length - CryptoGames.LibsignalSession.maxReceiverChains) := by
  obtain ⟨hver, hloc, hrem, hsc, _⟩ := hinv
  let newKp : KeyPair := KeyPair.generate C 0#256
  have hfind_none : s.receiverChains.findIdx? (fun c => c.senderRatchetKey == ek) = none :=
    List.findIdx?_eq_none_iff.mpr fun rc hmem => beq_false_of_ne (hmiss rc hmem)
  let app0 := s.receiverChains ++ [{ senderRatchetKey := ek, chainKey := some ck0, messageKeys := [] }]
  let trimmed0 := app0.drop (app0.length - CryptoGames.LibsignalSession.maxReceiverChains)
  have htrim_len : 0 < trimmed0.length := by
    simp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains,
      List.length_drop, List.length_append, List.length_singleton]; omega
  have hlast_idx : app0.length - 5 + (trimmed0.length - 1) = s.receiverChains.length := by
    simp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains,
      List.length_drop, List.length_append, List.length_singleton]; omega
  have htrim_last : trimmed0[trimmed0.length - 1]? =
      some { senderRatchetKey := ek, chainKey := some ck0, messageKeys := [] } := by
    rw [List.getElem?_eq_getElem (by omega : trimmed0.length - 1 < trimmed0.length)]
    simp only [trimmed0, CryptoGames.LibsignalSession.maxReceiverChains, List.getElem_drop,
      Option.some.injEq]
    have hidx : app0.length - 5 + (trimmed0.length - 1) = s.receiverChains.length := hlast_idx
    simp only [trimmed0, app0, List.length_drop, List.length_append, List.length_singleton,
      CryptoGames.LibsignalSession.maxReceiverChains] at hidx ⊢
    rw [List.getElem_append_right (by omega)]; simp
  have hfind_last : trimmed0.findIdx? (fun c => c.senderRatchetKey == ek) =
      some (trimmed0.length - 1) := by
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨by omega, ?_, fun j hj => ?_⟩
    · have h := List.getElem?_eq_some_iff.mp htrim_last; rw [h.2]; simp
    · have hj_lt : j < trimmed0.length := by omega
      have hidx_orig : app0.length - 5 + j < s.receiverChains.length := by
        simp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains,
          List.length_drop, List.length_append, List.length_singleton] at hj ⊢; omega
      have hmem : trimmed0[j]'hj_lt ∈ s.receiverChains := by
        simp only [trimmed0, CryptoGames.LibsignalSession.maxReceiverChains, List.getElem_drop, app0]
        rw [List.getElem_append_left hidx_orig]; exact List.getElem_mem hidx_orig
      rw [beq_false_of_ne (hmiss _ hmem)]; decide
  let ck1Key := CryptoGames.HKDF.bytesToKey32
    (CryptoGames.Ratchet.chainHmac C.F ck0.key CryptoGames.Ratchet.chainKeySeed)
  let newRc1 : ReceiverChain :=
    { senderRatchetKey := ek, chainKey := some { key := ck1Key, index := 1#32 }, messageKeys := [] }
  have hset_last : trimmed0.set (trimmed0.length - 1) newRc1 =
      (s.receiverChains ++ [newRc1]).drop
        ((s.receiverChains ++ [newRc1]).length - CryptoGames.LibsignalSession.maxReceiverChains) := by
    apply List.ext_getElem
    · simp only [trimmed0, app0, List.length_set, List.length_drop, List.length_append, List.length_singleton]
    · intro i hi1 hi2
      rw [List.getElem_set]
      by_cases hlast : i = trimmed0.length - 1
      · subst hlast; simp only [↓reduceIte, List.getElem_drop,
          CryptoGames.LibsignalSession.maxReceiverChains, List.length_append, List.length_singleton]
        have hge : s.receiverChains.length ≤ s.receiverChains.length + 1 - 5 + (trimmed0.length - 1) := by
          have := hlast_idx; simp only [app0, List.length_append, List.length_singleton] at this; omega
        rw [List.getElem_append_right hge]; simp
      · rw [ite_eq_right (fun h => hlast h.symm)]
        have hlt_orig : (s.receiverChains.length + 1) - 5 + i < s.receiverChains.length := by
          simp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains,
            List.length_set, List.length_drop, List.length_append, List.length_singleton] at hi1 hlast; omega
        simp only [trimmed0, app0, CryptoGames.LibsignalSession.maxReceiverChains,
          List.getElem_drop, List.length_append, List.length_singleton]
        rw [List.getElem_append_left hlt_orig, List.getElem_append_left hlt_orig]
  have hva : s.version.toNat = sm.messageVersion.toNat := by
    rw [hver, hsm_ver]; decide
  let rs0 : RatchetState :=
    ⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
      CryptoGames.LibsignalSession.maxForwardJumps⟩
  let rs1 : RatchetState :=
    { rs0 with
      rootKey := rk2, senderChain := some ⟨newKp, ⟨ckS0, 0#32⟩⟩, receiverChains := trimmed0,
      previousCounter := if sc.chainKey.index = 0 then 0 else sc.chainKey.index - 1 }
  have hstep_ens : Mut.exec (RatchetState.ensureReceiverChain C ek 0#256) rs0 = (.ok ck0, rs1) := by
    unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey
      RatchetState.findReceiverChainIndex RatchetState.dhRatchetStep
      RatchetState.takeRootKey RatchetState.evictReceiverChains
    simp only [rs0, mut_exec_bind, mut_exec_get, mut_exec_liftE, mut_exec_modify, mut_exec_pure,
      show ∀ (f : RatchetState → BitVec 256 × RatchetState) (st : RatchetState),
        Mut.exec (modifyGet f) st = (.ok (f st).1, (f st).2) from fun _ _ => rfl,
      hfind_none, hsc, hcc1, hcc2]; rfl
  let rcs2 : List ReceiverChain :=
    (s.receiverChains ++ [newRc1]).drop
      ((s.receiverChains ++ [newRc1]).length - CryptoGames.LibsignalSession.maxReceiverChains)
  let rs2 : RatchetState := { rs1 with receiverChains := rcs2 }
  have hstep_cmk : Mut.exec (RatchetState.consumeMessageKey C.F ek ck0 0#32 .whisper) rs1 =
      (.ok (ck0.messageKeys C.F), rs2) := by
    unfold RatchetState.consumeMessageKey RatchetState.advanceChain
      RatchetState.setReceiverChainKey RatchetState.findReceiverChainIndex ChainKey.nextChainKey
    simp only [rs1, rs0, hck0_idx,
      show ¬ ((0#32 : BitVec 32) < 0#32) by decide,
      show ¬ ((0#32 : BitVec 32) = BitVec.allOnes 32) by decide,
      show (0#32 - 0#32 : BitVec 32).toNat = 0 from rfl,
      show (0#32 : BitVec 32) + 1 = 1#32 from rfl, Nat.not_lt_zero, ↓reduceIte,
      mut_exec_bind, mut_exec_get, mut_exec_liftE, mut_exec_set, mut_exec_pure,
      hfind_last, htrim_last]
    dsimp only [rs2, rcs2]; rw [← hset_last]
  let tr0 : TripleRatchet Bytes :=
    { ratchet := rs0, pqrState := s.pqRatchetState,
      localIdentityKey := nat21IdA, remoteIdentityKey := nat21IdB }
  have hstep_tr : Mut.exec (TripleRatchet.decrypt C spqr addrs sm .whisper 0#256) tr0 =
      (.ok nat35Plaintext, { tr0 with ratchet := rs2, pqrState := pqr' }) := by
    unfold TripleRatchet.decrypt
    simp only [tr0, mut_exec_bind, mut_exec_onRatchet, mut_exec_get, mut_exec_modify, mut_exec_pure,
      hsm_ek, hstep_ens, hsm_ctr, hstep_cmk, hsm_pqr, hpan, hspqr, hmac, hdec_ct,
      Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  let s_mid : SessionState Bytes := { s with receiverChains := [], pqRatchetState := default }
  let s_after : SessionState Bytes :=
    (TripleRatchet.applyToSessionState { tr0 with ratchet := rs2, pqrState := pqr' } s_mid).clearUnacknowledgedPreKeyMessage
  have htry_rec : SessionState.tryDecryptFromRecord C spqr addrs sm .whisper 0#256 s =
      (.ok nat35Plaintext, s_after) := by
    unfold SessionState.tryDecryptFromRecord SessionState.tryDecryptWithState
    rw [hva]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rw [mut_exec_bind, mut_exec_fromSessionState, hrem]; dsimp only
    rw [show (⟨⟨s.rootKey, s.senderChain, s.receiverChains, s.previousCounter,
        CryptoGames.LibsignalSession.maxForwardJumps⟩, s.pqRatchetState,
        s.localIdentity, nat21IdB⟩ : TripleRatchet Bytes) = tr0 by dsimp only [tr0, rs0]; rw [hloc],
      hstep_tr, ← hrem]; rfl
  exact ⟨s_after, ck1Key, ⟨newKp, ⟨ckS0, 0#32⟩⟩, htry_rec, ⟨hver, hloc, hrem, rfl, rfl⟩, rfl⟩

private theorem nat21_verifyMac_mk (ek : PublicKey) (ct content : List (BitVec 8))
    (macKey : BitVec 256) :
    let mac := computeMac realPEParams.C.F nat21IdB nat21IdA macKey content
    let sm : SignalMessage :=
      { messageVersion := currentVersion, senderRatchetKey := ek, counter := 0#32,
        previousCounter := 0#32, ciphertext := ct, pqRatchet := nat35PqMsg,
        addresses := none, serialized := content ++ mac }
    sm.verifyMacWithAddresses realPEParams.C.F
      ((pqxdhSessionParams realPEParams).expectedAddrs .A) nat21IdB nat21IdA macKey = true := by
  dsimp only; unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
  have hmac_len := nat21_mac_len macKey content
  have hsplit : (content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).take
        ((content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).length - macLength) = content ∧
      (content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).drop
        ((content ++ computeMac realPEParams.C.F nat21IdB nat21IdA macKey content).length - macLength) =
      computeMac realPEParams.C.F nat21IdB nat21IdA macKey content := by
    dsimp only [macLength]; rw [List.length_append, hmac_len, Nat.add_sub_cancel]
    exact ⟨List.take_left, List.drop_left⟩
  rw [show CryptoGames.LibsignalAead.addressCheckPasses none
    ((pqxdhSessionParams realPEParams).expectedAddrs .A) = true from rfl,
    hsplit.1, hsplit.2, beq_self_eq_true]; rfl

private theorem nat21_rootCreateChain_of_ne (C : CryptoGames.LibsignalSession.Crypto)
    (rk : CryptoGames.Ratchet.RootKey) (ek : PublicKey) (sk : PrivateKey)
    (hne : (C.X (clampScalar sk.bytes) ek.bytes).toList ≠ List.replicate 32 0#8) :
    CryptoGames.LibsignalSession.rootCreateChain C rk ek sk =
      .ok ((CryptoGames.Ratchet.rootKdf C.F rk (C.X (clampScalar sk.bytes) ek.bytes).toList).1,
           ⟨(CryptoGames.Ratchet.rootKdf C.F rk (C.X (clampScalar sk.bytes) ek.bytes).toList).2, 0#32⟩) := by
  unfold CryptoGames.LibsignalSession.rootCreateChain CryptoGames.Ratchet.createChain
  rw [ite_eq_right (fun h => absurd h hne)]
  cases CryptoGames.Ratchet.rootKdf C.F rk (C.X (clampScalar sk.bytes) ek.bytes).toList; rfl

/-- Single-step DH-ratchet receive on any Alice session `s` whose receiver chains do not
contain `nat21Ek k`. Appends `nat21Ek k` (trimming oldest if `length + 1 > 5`) and succeeds
with plaintext `nat35Plaintext`. -/
private theorem nat21_dh_step_ok (s : SessionState Bytes) (sc : SenderChain) (pqr' : Bytes) (k : Nat)
    (hinv : Nat21SessInv s sc s.pqRatchetState)
    (hmiss : ∀ rc ∈ s.receiverChains, rc.senderRatchetKey ≠ nat21Ek k)
    (hpan : (pqxdhSpqrSession realPEParams).recvPanics s.pqRatchetState nat35PqMsg = false)
    (hspqr : (pqxdhSpqrSession realPEParams).recv s.pqRatchetState nat35PqMsg = .ok (pqr', none)) :
    let (_msgBytes, sm, _, _) := nat21MkWhisper s.rootKey sc.ratchetKey.privateKey k
    ∃ (s' : SessionState Bytes) (ck1Key : BitVec 256) (sc' : SenderChain),
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs .A) sm .whisper 0#256 s = (.ok nat35Plaintext, s') ∧
      Nat21SessInv s' sc' pqr' ∧
      s'.receiverChains =
        let appended := s.receiverChains ++
          [{ senderRatchetKey := nat21Ek k, chainKey := some { key := ck1Key, index := 1#32 }, messageKeys := [] }]
        appended.drop (appended.length - CryptoGames.LibsignalSession.maxReceiverChains) := by
  dsimp only [nat21MkWhisper]
  let ek := nat21Ek k
  let pair1 := CryptoGames.Ratchet.rootKdf realPEParams.C.F s.rootKey
    (realPEParams.C.X (clampScalar sc.ratchetKey.privateKey.bytes) ek.bytes).toList
  let ck0 : ChainKey := ⟨pair1.2, 0#32⟩
  let mk := (ck0.messageKeys realPEParams.C.F).generateKeys realPEParams.C.F none
  let newKp : KeyPair := KeyPair.generate realPEParams.C 0#256
  let pair2 := CryptoGames.Ratchet.rootKdf realPEParams.C.F pair1.1
    (realPEParams.C.X (clampScalar newKp.privateKey.bytes) ek.bytes).toList
  have hcc (rk : CryptoGames.Ratchet.RootKey) (sk : PrivateKey) :
      CryptoGames.LibsignalSession.rootCreateChain realPEParams.C rk ek sk =
        .ok ((CryptoGames.Ratchet.rootKdf realPEParams.C.F rk
          (realPEParams.C.X (clampScalar sk.bytes) ek.bytes).toList).1,
             ⟨(CryptoGames.Ratchet.rootKdf realPEParams.C.F rk
          (realPEParams.C.X (clampScalar sk.bytes) ek.bytes).toList).2, 0#32⟩) :=
    nat21_rootCreateChain_of_ne realPEParams.C rk ek sk fun h0 =>
      realCrypto_x25519_ne_zero sk.bytes (nat21Sk k) (List.Vector.eq _ _ h0)
  exact nat21_dh_step_core realPEParams.C (pqxdhSpqrSession realPEParams)
    ((pqxdhSessionParams realPEParams).expectedAddrs .A)
    s sc ek _ pair1.1 ck0 pair2.1 pair2.2 pqr' hinv hmiss rfl rfl rfl rfl rfl
    (hcc s.rootKey sc.ratchetKey.privateKey) (hcc pair1.1 newKp.privateKey) hpan hspqr
    (nat21_verifyMac_mk ek _ _ mk.macKey)
    (CryptoVerification.E2E.aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc mk.cipherKey mk.iv nat35Plaintext)

/-! ## 5. Four-Step Reachable Alice State (`nat21GA5` / `nat21StA5`, 5 Receiver Chains) -/

private theorem nat21_step_ghost (g : GhostState Bytes) (sc : SenderChain) (pqr' : Bytes) (k : Nat)
    (hinv : Nat21GhostInv g sc g.session.pqRatchetState)
    (hmiss : ∀ rc ∈ g.session.receiverChains, rc.senderRatchetKey ≠ nat21Ek k)
    (hpan : (pqxdhSpqrSession realPEParams).recvPanics g.session.pqRatchetState nat35PqMsg = false)
    (hspqr : (pqxdhSpqrSession realPEParams).recv g.session.pqRatchetState nat35PqMsg = .ok (pqr', none)) :
    ∃ (g' : GhostState Bytes) (ck1Key : BitVec 256) (sc' : SenderChain),
      Nat21GhostInv g' sc' pqr' ∧
      g'.session.receiverChains =
        let appended := g.session.receiverChains ++
          [{ senderRatchetKey := nat21Ek k, chainKey := some { key := ck1Key, index := 1#32 }, messageKeys := [] }]
        appended.drop (appended.length - CryptoGames.LibsignalSession.maxReceiverChains) := by
  obtain ⟨hreach, hparty, hs_inv⟩ := hinv
  let tup := nat21MkWhisper g.session.rootKey sc.ratchetKey.privateKey k
  obtain ⟨_, _, htf⟩ := nat21MkWhisper_props g.session.rootKey sc.ratchetKey.privateKey k
  obtain ⟨s', ck1Key, sc', htry, hs_inv', hrc'⟩ :=
    nat21_dh_step_ok g.session sc pqr' k hs_inv hmiss hpan hspqr
  have hrec : ∃ g' r, (pqxdhSessionParams realPEParams).receive g tup.1 0#256 = some (g', r) ∧
      g'.party = g.party ∧ g'.session = s' := by
    unfold CryptoGames.LibsignalSession.Params.receive
    dsimp only [tup, nat21MkWhisper] at htf ⊢
    rw [show (pqxdhSessionParams realPEParams).codec =
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec from rfl, htf]; dsimp only
    rw [show (pqxdhSessionParams realPEParams).C = realPEParams.C from rfl,
        show (pqxdhSessionParams realPEParams).spqr = pqxdhSpqrSession realPEParams from rfl,
        hparty, htry]
    exact ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨g', _, hrec_eq, hgp, hgs⟩ := hrec
  have hle_enc := reachPqFor_encodeRecord_le_1209331_of_eq
    (reachablePqxdhSessionFor_partyAddress_iff.mpr hreach) rfl
  exact ⟨g', ck1Key, sc',
    ⟨ReachablePqxdhSession.recv hreach (by omega) hrec_eq, hgp.trans hparty, hgs ▸ hs_inv'⟩,
    hgs ▸ hrc'⟩

theorem nat21_build_5chains :
    ∃ (g5 : GhostState Bytes) (ck0 ck1 ck2 ck3 ck4 : BitVec 256) (sc5 : SenderChain)
      (pqr1 : Bytes),
      ReachablePqxdhSession realPEParams natMeA natXA g5 ∧
      g5.party = .A ∧
      g5.session.version = currentVersion.zeroExtend 32 ∧
      g5.session.localIdentity = nat21IdA ∧
      g5.session.remoteIdentity = some nat21IdB ∧
      g5.session.senderChain = some sc5 ∧
      g5.session.pqRatchetState = pqr1 ∧
      (pqxdhSpqrSession realPEParams).recvPanics pqr1 nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv pqr1 nat35PqMsg = .ok (pqr1, none) ∧
      g5.session.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩, chainKey := some ⟨ck0, 0#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx1, chainKey := some ⟨ck1, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx2, chainKey := some ⟨ck2, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx3, chainKey := some ⟨ck3, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx4, chainKey := some ⟨ck4, 1#32⟩, messageKeys := [] }] := by
  obtain ⟨hi1, h12, h23, h34, h45, hi5, hspk1, hspk2, hspk3, hspk4, _⟩ := nat21Idx_spec
  obtain ⟨pA, ck0, pqr0, ephA, hinit, hparty0, _, hsess0⟩ := nat_init_spec
  obtain ⟨pqr1, hpan0, hspqr0, hpan1, hspqr1⟩ := nat21_spqr_step1_and_fixed pqr0
  have hinv0 : Nat21GhostInv natGA ⟨ephA, ⟨pA.2, 0#32⟩⟩
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) :=
    ⟨ReachablePqxdhSession.initiate _ .A natMeA natBundleB _ natXA natGA hinit, hparty0,
      by rw [hsess0]; rfl, by rw [hsess0]; rfl, by rw [hsess0]; rfl,
      by rw [hsess0]; rfl, by rw [hsess0]; rfl⟩
  have hrcs0 : natGA.session.receiverChains =
      [{ senderRatchetKey := ⟨natBundleB.spkPub⟩, chainKey := some ⟨ck0, 0#32⟩, messageKeys := [] }] := by
    rw [hsess0]
    simp [SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
      SessionState.setUnacknowledgedPreKeyMessage, show ¬ (CryptoGames.LibsignalSession.maxReceiverChains = 0) by decide]
  have hpush (g : GhostState Bytes) (sc : SenderChain) (pqr : Bytes) (rcs : List ReceiverChain) (k : Nat)
      (hinv : Nat21GhostInv g sc pqr) (hrcs : g.session.receiverChains = rcs) (hlen : rcs.length < 5)
      (hmiss : ∀ rc ∈ rcs, rc.senderRatchetKey ≠ nat21Ek k)
      (hpan : (pqxdhSpqrSession realPEParams).recvPanics pqr nat35PqMsg = false)
      (hspqr : (pqxdhSpqrSession realPEParams).recv pqr nat35PqMsg = .ok (pqr1, none)) :
      ∃ (g' : GhostState Bytes) (ck : BitVec 256) (sc' : SenderChain),
        Nat21GhostInv g' sc' pqr1 ∧
        g'.session.receiverChains =
          rcs ++ [{ senderRatchetKey := nat21Ek k, chainKey := some ⟨ck, 1#32⟩, messageKeys := [] }] := by
    have hpq : g.session.pqRatchetState = pqr := hinv.2.2.2.2.2.2
    obtain ⟨g', ck, sc', hinv', hrcs'⟩ :=
      nat21_step_ghost g sc pqr1 k (hpq ▸ hinv) (hrcs ▸ hmiss) (hpq ▸ hpan) (hpq ▸ hspqr)
    rw [hrcs] at hrcs'
    have hsub : (rcs ++ ([⟨nat21Ek k, some ⟨ck, 1#32⟩, []⟩] : List ReceiverChain)).length -
        CryptoGames.LibsignalSession.maxReceiverChains = 0 := by
      simp only [List.length_append, List.length_singleton, CryptoGames.LibsignalSession.maxReceiverChains]; omega
    dsimp only at hrcs'
    rw [hsub, List.drop_zero] at hrcs'; exact ⟨g', ck, sc', hinv', hrcs'⟩
  obtain ⟨g1, ck1, sc1, hinv1, hrcs1⟩ :=
    hpush natGA _ _ _ nat21Idx1 hinv0 hrcs0 (by simp)
      (by intro rc h; simp only [List.mem_singleton] at h; subst h; exact hspk1) hpan0 hspqr0
  obtain ⟨g2, ck2, sc2, hinv2, hrcs2⟩ :=
    hpush g1 sc1 _ _ nat21Idx2 hinv1 hrcs1 (by simp)
      (by intro rc h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with rfl | rfl; exact hspk2; exact nat21Ek_ne (by omega) (by omega) (by omega))
      hpan1 hspqr1
  obtain ⟨g3, ck3, sc3, hinv3, hrcs3⟩ :=
    hpush g2 sc2 _ _ nat21Idx3 hinv2 hrcs2 (by simp)
      (by intro rc h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with (rfl | rfl) | rfl
          · exact hspk3
          · exact nat21Ek_ne (by omega) (by omega) (by omega)
          · exact nat21Ek_ne (by omega) (by omega) (by omega))
      hpan1 hspqr1
  obtain ⟨g4, ck4, sc4, ⟨hr4, hp4, hv4, hl4, hrm4, hsc4, hpq4⟩, hrcs4⟩ :=
    hpush g3 sc3 _ _ nat21Idx4 hinv3 hrcs3 (by simp)
      (by intro rc h; simp only [List.mem_append, List.mem_singleton] at h
          rcases h with ((rfl | rfl) | rfl) | rfl
          · exact hspk4
          · exact nat21Ek_ne (by omega) (by omega) (by omega)
          · exact nat21Ek_ne (by omega) (by omega) (by omega)
          · exact nat21Ek_ne (by omega) (by omega) (by omega))
      hpan1 hspqr1
  exact ⟨g4, ck0, ck1, ck2, ck3, ck4, sc4, pqr1, hr4, hp4, hv4, hl4, hrm4, hsc4, hpq4, hpan1, hspqr1,
    by simpa using hrcs4⟩

/-- Reachable Alice ghost state with 5 distinct receiver chains `[ek0, ek1, ek2, ek3, ek4]`. -/
@[expose] noncomputable def nat21GA5 : GhostState Bytes :=
  Classical.choose nat21_build_5chains

/-- Sender chain of `nat21GA5`. -/
@[expose] noncomputable def nat21Sc5 : SenderChain :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec nat21_build_5chains))))))

theorem nat21GA5_spec :
    ∃ (ck0 ck1 ck2 ck3 ck4 : BitVec 256) (pqr1 : Bytes),
      ReachablePqxdhSession realPEParams natMeA natXA nat21GA5 ∧
      nat21GA5.party = .A ∧
      nat21GA5.session.version = currentVersion.zeroExtend 32 ∧
      nat21GA5.session.localIdentity = nat21IdA ∧
      nat21GA5.session.remoteIdentity = some nat21IdB ∧
      nat21GA5.session.senderChain = some nat21Sc5 ∧
      nat21GA5.session.pqRatchetState = pqr1 ∧
      (pqxdhSpqrSession realPEParams).recvPanics pqr1 nat35PqMsg = false ∧
      (pqxdhSpqrSession realPEParams).recv pqr1 nat35PqMsg = .ok (pqr1, none) ∧
      nat21GA5.session.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩, chainKey := some ⟨ck0, 0#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx1, chainKey := some ⟨ck1, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx2, chainKey := some ⟨ck2, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx3, chainKey := some ⟨ck3, 1#32⟩, messageKeys := [] },
         { senderRatchetKey := nat21Ek nat21Idx4, chainKey := some ⟨ck4, 1#32⟩, messageKeys := [] }] := by
  have h1 := Classical.choose_spec nat21_build_5chains
  have h2 := Classical.choose_spec h1
  have h3 := Classical.choose_spec h2
  have h4 := Classical.choose_spec h3
  have h5 := Classical.choose_spec h4
  have h6 := Classical.choose_spec h5
  have h7 := Classical.choose_spec h6
  obtain ⟨pqr1, rest⟩ := h7
  exact ⟨Classical.choose h1, Classical.choose h2, Classical.choose h3,
    Classical.choose h4, Classical.choose h5, pqr1, rest⟩

theorem nat21_reach : ReachablePqxdhSession realPEParams natMeA natXA nat21GA5 := by
  obtain ⟨_, _, _, _, _, _, hr, _⟩ := nat21GA5_spec
  exact hr

/-- Alice's reachable 5-chain `PqParty` state for `Natural/Bug21`. -/
@[expose] noncomputable def nat21StA5 : PqParty :=
  { natStA1 with session := some (natXA, nat21GA5) }

/-- `nat21StA5` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat21_stA5_in_domain : PqxdhPartyInSpecDomain realPEParams nat21StA5 := by
  obtain ⟨_, _, _, _, _, _, _, hparty, _⟩ := nat21GA5_spec
  exact pqParty_in_domain_of_reachable .A natMeA ⟨⟨natBundleB.idPub⟩⟩ natXA nat21GA5
    nat21_reach hparty

/-! ## 6. Sixth Whisper Message (`nat21Msg6`, `nat21Ek 5`) & Clean-Model Separation -/

/-- Concrete 6th whisper `SignalMessage` wire bytes (fresh `nat21Ek nat21Idx5`, `counter = 0#32`). -/
@[expose] noncomputable def nat21Msg6 : List (BitVec 8) :=
  (nat21MkWhisper nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5).1

/-- Parsed `SignalMessage` corresponding to `nat21Msg6`. -/
@[expose] noncomputable def nat21InnerSm6 : SignalMessage :=
  (nat21MkWhisper nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5).2.1

/-- Concrete `recv` CLI input for `Natural/Bug21` (`2 || nat21Msg6`, coins `0`). -/
@[expose] noncomputable def nat21RecvInp : Inputs :=
  pqRecvInputs realPEParams nat21StA5 (wireWhisper :: nat21Msg6) 0#256

theorem nat21Msg6_len : 9 ≤ nat21Msg6.length ∧ nat21Msg6.length ≤ 300 := by
  have h := nat21MkWhisper_props nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5
  exact ⟨h.1, h.2.1⟩

theorem nat21Msg6_lt_pow32 : nat21Msg6.length < 2 ^ 32 := by
  have := nat21Msg6_len.2; omega

theorem nat21Msg6_le_stdinCap : (wireWhisper :: nat21Msg6).length ≤ stdinCapBytes := by
  have := nat21Msg6_len.2
  have hcap : stdinCapBytes = 1048576 := rfl
  simp only [List.length_cons]; omega

theorem nat21Msg6_tryFrom_ok :
    SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec nat21Msg6 =
      .ok nat21InnerSm6 :=
  (nat21MkWhisper_props nat21GA5.session.rootKey nat21Sc5.ratchetKey.privateKey nat21Idx5).2.2

theorem nat21_ek5_not_in_chains :
    ∀ rc ∈ nat21GA5.session.receiverChains, rc.senderRatchetKey ≠ nat21InnerSm6.senderRatchetKey := by
  obtain ⟨hi1, h12, h23, h34, h45, hi5, _, _, _, _, hspk5⟩ := nat21Idx_spec
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrcs⟩ := nat21GA5_spec
  rw [hrcs]
  intro rc hmem
  change rc.senderRatchetKey ≠ nat21Ek nat21Idx5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact hspk5
  · exact nat21Ek_ne (by omega) (by omega) (by omega)
  · exact nat21Ek_ne (by omega) (by omega) (by omega)
  · exact nat21Ek_ne (by omega) (by omega) (by omega)
  · exact nat21Ek_ne (by omega) (by omega) (by omega)

/-- Under clean libsignal, `pqRecvWhisperModel realPEParams nat21StA5 nat21Msg6 0#256` does not
abort (`pqxdhExpectedOutcome ... ≠ Outcome.aborted`). -/
theorem nat21_expected_ne_aborted :
    Outcome.aborted ≠ pqxdhExpectedOutcome realPEParams nat21RecvInp
      (pqRecvWhisperModel realPEParams nat21StA5 nat21Msg6 0#256) := by
  obtain ⟨_, _, _, _, _, pqr1, _, hparty, hver, hloc, hrem, hsc, hpq, hpan, hspqr, _⟩ :=
    nat21GA5_spec
  obtain ⟨s6, _, _, htry, _, _⟩ :=
    nat21_dh_step_ok nat21GA5.session nat21Sc5 pqr1 nat21Idx5 ⟨hver, hloc, hrem, hsc, rfl⟩
      nat21_ek5_not_in_chains (by rw [hpq]; exact hpan) (by rw [hpq]; exact hspqr)
  have hmod : ∃ oOpt, pqRecvWhisperModel realPEParams nat21StA5 nat21Msg6 0#256 = some oOpt := by
    unfold pqRecvWhisperModel
    dsimp only [nat21StA5]
    rw [nat21Msg6_tryFrom_ok]
    unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel
    dsimp only [nat21InnerSm6, nat21MkWhisper] at htry ⊢
    rw [hparty, htry]
    dsimp only
    cases s6.remoteIdentity with
    | none => exact ⟨none, rfl⟩
    | some k =>
      dsimp only
      let p5 : PqParty :=
        { party := natStA1.party, me := natStA1.me, peerId := natStA1.peerId,
          session := some (natXA, nat21GA5), signed := natStA1.signed, oneTime := natStA1.oneTime,
          kyberOneTime := natStA1.kyberOneTime, kyberLastResort := natStA1.kyberLastResort }
      cases p5.trusts k <;> exact ⟨_, rfl⟩
  obtain ⟨oOpt, ho⟩ := hmod
  rw [ho]
  cases oOpt with
  | none => intro h; cases h
  | some p => intro h; cases h

end BugInjection.Proofs.Computational.NatTail.Bug21Witness
