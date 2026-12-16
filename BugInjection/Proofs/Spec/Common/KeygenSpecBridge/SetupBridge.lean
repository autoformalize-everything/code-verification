/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire -- proof-setup: allow-public-import
public import Symbolic.Specifications.Refinement.ElfBinding
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import DyLeanLemmas.DY.Trace.Basic

/-!
# Setup, Primitive, Trace-Prefix, and Event Compatibility Bridge for `KeygenSpecBridge`

Connects key-preserving `KeygenSetup` + concrete `keygen` directories `(rawDirA, rawDirB)` to a
legacy `PQXDHSpqrSetup` `w`:
1. Zero-`SampleNTT` Kyber-1024 secret-key verification (`kyber1024SkFromPkFast` +
   `kyber1024KeyPair_snd_eq_of_pk`) deriving `(kyber1024KeyPair seed).2 = w.kyberSec.drop 1` from
   `KeygenPublicMatches` alone (`< 0.1s` in `decide +kernel`);
2. Zero-evaluation extraction of `realKemPk` and `realXeddsaSignSym` from `PartyPublicMatches` on
   concrete `rawDirB`;
3. `patchInterpForKeygen` and `bridgeSem` satisfying `ExternContractsHoldCli`, `RealPrimsMatch`,
   `RealSpqrMatch`, and `CliSetupMatchesRealPinned`;
4. Exact decomposition of `setupTraceN ks` (`nA = 0`, `nB ∈ {0, 1}`) as `setupTrace r0` (`L₀ = 22`
   or `26`) followed by `Δ = 12` or `18` extra setup entries;
5. Computable `PreKeySignalMessage` ID re-encoding (`preKeyWireReencodeIds`) and lockstep event
   compatibility (`EventsCompatKgLegacy`) between `evsKg : List CliEventKg` and
   `evs0 : List CliEvent`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address Cmd le32 realCrypto realPqxdhPrims)
open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant Trace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHEvent PQXDHState)
open DY.Libsignal.PQXDH.Refinement
  (PreKeyFields PreKeyProto decodePreKey kyberDecapsSymbol parsePreKeyWire preKeyWire
   wirePrekeyTag)
open DY.Libsignal.Refinement (ExternCryptoLawsHold x25519PublicKeySymbol)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds Ghost OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF
   X25519PubCanonical bundlePreKeyIds clamp ecKey gamma gamma' kyberDecapsBytes kyberKey
   newIndices newRandoms pubBytes randTerm secretBytes setupPublic setupRandomsAt setupTrace)
open DY.Libsignal.Composed.Refinement.Cli
  (DirectorySnapshot ExternContractsHoldCli RealPrimsMatch RealSpqrMatch aliceUuid bobUuid
   realCliHooks realSpqrChainKey realSpqrInit realSpqrRecvKey realSpqrRecvState
   realSpqrSendKey realSpqrSendMsg realSpqrSendState)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg CliEventKg ExternContractsHoldKeygen KeygenPublicMatches KeygenSetup
   KeygenSetupWF PartyPublicMatches RealPrimsMatchKg bundlePreKeyIdsKg genPrekeyPairs
   keygenCoinsLen keygenIkSec keygenLrKyberNonce keygenLrKyberSeed keygenOpkSec keygenOtKyberNonce
   keygenOtKyberSeed keygenRegId keygenSpkNonce keygenSpkSec realKemDecap realKemPk
   realOpaqueSem realSpqrChainKeyKg realSpqrInitKg realSpqrRecvKeyKg realSpqrRecvStateKg
   realSpqrSendKeyKg realSpqrSendMsgKg realSpqrSendStateKg realXeddsaSignSym runWrappedKg
   setupActN setupRandomsAtN setupTraceN)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned cliSetupMatchesRealPinned_of_plausible compRecordsReal)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (forceListBV8 forceListBV8_eq sha3_256Fast sha3_256Fast_eq sha3_512Fast sha3_512Fast_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberDefs
  (byteEncodeFast byteEncodeFast_eq polyNttFast polyNttFast_eq sampleVecCbd2Fast
   sampleVecCbd2Fast_eq toByteVec_toList_of_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
  (PreKeyLengthsFit decodePreKey_encode length_le_preKeyWire)
open Symbolic.Swarm.CREF.TR
  (EvE NetE RndE Runs StE at?_append_eq at?_append_eq_of_proj at?_append_of_lt
   newIndices_nil_append runs_genOneTimePrekey runs_genPQPrekey runs_genSignedPrekey
   runs_registerIdentity_a runs_registerIdentity_b setupTr1 setupTr2 setupTr2_at?_9 setupTr3
   setupTr4 setupTr5)

/-! ## 1. Zero-`SampleNTT` Kyber-1024 Secret-Key Verification -/

/-- Computes the 3168-byte Round-3 Kyber-1024 secret key from `(seed64, pk)` without calling
`SampleNTT` (using only `SHA3-512`, 4× `CBD_2`, 4× `NTT`, 4× `ByteEncode_12`, and `SHA3-256`). -/
@[expose] def kyber1024SkFromPkFast (seed64 pk : HwBytes) : HwBytes :=
  let d := seed64.take 32
  let z := (seed64.drop 32).take 32
  forceListBV8 (sha3_512Fast d) fun g =>
  let sigma := (g.drop 32).take 32
  let sHat := (sampleVecCbd2Fast 4 sigma 0).map polyNttFast
  let skPke :=
    ((List.range 4).map fun i => byteEncodeFast 12 (sHat.getD i CryptoGames.MLKEM.zeroPoly)).flatten
  forceListBV8 (sha3_256Fast pk) fun hPk =>
  skPke ++ pk ++ hPk ++ z

private theorem byteEncode12_length (f : CryptoGames.MLKEM.Poly) :
    (CryptoGames.MLKEM.byteEncode 12 f).length = 384 := by
  simp [CryptoGames.MLKEM.byteEncode, CryptoGames.MLKEM.bitsToBytes]

private theorem flatten_range4_byteEncode12_length (v : Array CryptoGames.MLKEM.Poly) :
    (((List.range 4).map fun i =>
      CryptoGames.MLKEM.byteEncode 12 (v.getD i CryptoGames.MLKEM.zeroPoly)).flatten).length =
    1536 := by
  have hr : List.range 4 = [0, 1, 2, 3] := rfl
  rw [hr]
  simp [byteEncode12_length]

private theorem sha3_512List_length (bs : HwBytes) :
    (CryptoGames.SHA3.sha3_512List bs).length = 64 := by
  simp [CryptoGames.SHA3.sha3_512List, CryptoGames.SHA3.keccakSponge]

private theorem sha3_256List_length (bs : HwBytes) :
    (CryptoGames.SHA3.sha3_256List bs).length = 32 := by
  simp [CryptoGames.SHA3.sha3_256List, CryptoGames.SHA3.keccakSponge]

/-- Given `hpk : (kyber1024KeyPair seed64).1 = pk` (obtained directly from `PartyPublicMatches`
with zero kernel Kyber evaluation), `(kyber1024KeyPair seed64).2` equals `kyber1024SkFromPkFast`
with zero `SampleNTT` evaluation. -/
theorem kyber1024KeyPair_snd_eq_of_pk {seed64 pk : HwBytes}
    (hseed : seed64.length = 64)
    (hpk : (CryptoGames.MLKEM.kyber1024KeyPair seed64).1 = pk) :
    (CryptoGames.MLKEM.kyber1024KeyPair seed64).2 = kyber1024SkFromPkFast seed64 pk := by
  unfold CryptoGames.MLKEM.kyber1024KeyPair at hpk ⊢
  rw [toByteVec_toList_of_length hseed] at hpk ⊢
  unfold CryptoGames.MLKEM.kyber1024KeyPairWith at hpk ⊢
  dsimp only at hpk ⊢
  have hrho : ((CryptoGames.SHA3.sha3_512List (seed64.take 32)).take 32).length = 32 := by
    simp only [List.length_take, sha3_512List_length]; decide
  have hpk0_len : (((List.range 4).map fun i => CryptoGames.MLKEM.byteEncode 12
      ((Array.ofFn (n := 4) fun ⟨j, _⟩ => CryptoGames.MLKEM.polyAdd
        (CryptoGames.MLKEM.vecDotNtt 4 ((CryptoGames.MLKEM.sampleMatrixWith CryptoGames.MLKEM.sampleNtt 4
          ((CryptoGames.SHA3.sha3_512List (seed64.take 32)).take 32) true).getD j #[])
          ((CryptoGames.MLKEM.sampleVecCbd2 4 (((CryptoGames.SHA3.sha3_512List (seed64.take 32)).drop 32).take 32) 0).map
            CryptoGames.MLKEM.polyNtt))
        (((CryptoGames.MLKEM.sampleVecCbd2 4 (((CryptoGames.SHA3.sha3_512List (seed64.take 32)).drop 32).take 32) 4).map
          CryptoGames.MLKEM.polyNtt).getD j CryptoGames.MLKEM.zeroPoly)).getD i
          CryptoGames.MLKEM.zeroPoly)).flatten ++
      (CryptoGames.SHA3.sha3_512List (seed64.take 32)).take 32).length = 1568 := by
    simp only [List.length_append, flatten_range4_byteEncode12_length, hrho]
  rw [toByteVec_toList_of_length hpk0_len] at hpk
  have hz : ((seed64.drop 32).take 32).length = 32 := by
    simp only [List.length_take, List.length_drop, hseed]; decide
  rw [toByteVec_toList_of_length (by
    simp only [List.length_append, flatten_range4_byteEncode12_length, hpk0_len,
      sha3_256List_length, hz]), hpk]
  unfold kyber1024SkFromPkFast
  simp only [forceListBV8_eq, sha3_512Fast_eq, sha3_256Fast_eq, sampleVecCbd2Fast_eq,
    show polyNttFast = CryptoGames.MLKEM.polyNtt from funext polyNttFast_eq,
    show byteEncodeFast 12 = CryptoGames.MLKEM.byteEncode 12 from funext (byteEncodeFast_eq 12)]

/-! ## 2. Key-Preserving Setup Compatibility & Public-Directory Extraction -/

/-- Decidable check verifying that `ks` and concrete `keygen` directories `(rawDirA, rawDirB)` are
key-preserving compatible with legacy `PQXDHSpqrSetup` `w` (`nA = 0`, `nB = 0 | 1`). -/
@[expose] def KeygenCompatLegacy (ks : KeygenSetup) (w : PQXDHSpqrSetup)
    (rawDirA rawDirB : DirectorySnapshot) : Prop :=
  ks.alice = "alice" ∧
  ks.bob = "bob" ∧
  ks.aliceAddr = ⟨aliceUuid, 1⟩ ∧
  ks.bobAddr = ⟨bobUuid, 1⟩ ∧
  ks.nA = 0 ∧
  ks.nB = (if w.withOpk then 1 else 0) ∧
  ks.coinsA.length = keygenCoinsLen ks.nA ∧
  ks.coinsB.length = keygenCoinsLen ks.nB ∧
  keygenIkSec ks.coinsA = w.aliceId ∧
  keygenRegId ks.coinsA = w.regIdA ∧
  keygenIkSec ks.coinsB = w.bobId ∧
  keygenRegId ks.coinsB = w.regIdB ∧
  keygenSpkSec ks.coinsB = w.spk ∧
  (w.withOpk = true → keygenOpkSec ks.coinsB 0 = w.opk) ∧
  w.Plausible ∧
  (∃ bSpkB, rawDirB "public/signed-pre-keys/1" = some bSpkB ∧ bSpkB.drop 37 = w.spkSig) ∧
  (∃ bKpkB, rawDirB "public/last-resort-kyber-pre-keys/1" = some bKpkB ∧
    (bKpkB.drop 5).take 1568 = w.kyberPk ∧ bKpkB.drop 1573 = w.kyberPkSig) ∧
  kyber1024SkFromPkFast (keygenLrKyberSeed ks.coinsB) w.kyberPk = w.kyberSec.drop 1 ∧
  (w.withOpk = true →
    ∃ bOtB, rawDirB "public/one-time-kyber-pre-keys/2" = some bOtB ∧
      (bOtB.drop 5).take 1568 ≠ w.kyberPk) ∧
  keygenLrKyberSeed ks.coinsA ≠ fillFresh 16 64 ∧
  keygenSpkNonce ks.coinsA ≠ fillFresh 11 64 ∧
  keygenSpkNonce ks.coinsA ≠ fillFresh 17 64 ∧
  keygenLrKyberNonce ks.coinsA ≠ fillFresh 11 64 ∧
  keygenLrKyberNonce ks.coinsA ≠ fillFresh 17 64 ∧
  (w.withOpk = true →
    keygenOtKyberSeed ks.coinsB 0 ≠ fillFresh 16 64 ∧
    keygenOtKyberNonce ks.coinsB 0 ≠ fillFresh 11 64 ∧
    keygenOtKyberNonce ks.coinsB 0 ≠ fillFresh 17 64) ∧
  (rawDirA "public/identity-key").isSome = true

/-- Decidable boolean equality on `Address` (avoids introducing a global `BEq` instance). -/
@[expose] def addrEq (a b : Address) : Bool :=
  (a.name == b.name) && (a.device == b.device)

theorem addrEq_eq_true_iff {a b : Address} : addrEq a b = true ↔ a = b := by
  cases a; cases b
  simp [addrEq]

/-- Decidable boolean equality on `Cmd` (avoids introducing a global `BEq` instance). -/
@[expose] def cmdEq : Cmd → Cmd → Bool
  | .keygen a1 n1, .keygen a2 n2 => addrEq a1 a2 && (n1 == n2)
  | .init a1 b1, .init a2 b2 => addrEq a1 a2 && (b1 == b2)
  | .send a1, .send a2 => addrEq a1 a2
  | .recv a1, .recv a2 => addrEq a1 a2
  | _, _ => false

theorem cmdEq_eq_true_iff {c1 c2 : Cmd} : cmdEq c1 c2 = true ↔ c1 = c2 := by
  cases c1 <;> cases c2 <;> simp [cmdEq, addrEq_eq_true_iff]

/-- Decidable boolean equality on `EnvEvent` (avoids introducing a global `BEq` instance). -/
@[expose] def envEventEq : EnvEvent → EnvEvent → Bool
  | .leak p1 s1, .leak p2 s2 => (p1 == p2) && (s1 == s2)
  | .breakDH, .breakDH => true
  | .breakKEM, .breakKEM => true
  | .invertDH pk1 sk1, .invertDH pk2 sk2 => (pk1 == pk2) && (sk1 == sk2)
  | .invertKEM pk1 sk1, .invertKEM pk2 sk2 => (pk1 == pk2) && (sk1 == sk2)
  | .registerCorrupt p1 k1, .registerCorrupt p2 k2 => (p1 == p2) && (k1 == k2)
  | _, _ => false

theorem envEventEq_eq_true_iff {e1 e2 : EnvEvent} : envEventEq e1 e2 = true ↔ e1 = e2 := by
  cases e1 <;> cases e2 <;> simp [envEventEq]

/-- Computable boolean version of `KeygenCompatLegacy` for one-shot `decide +kernel` certificates. -/
@[expose] def checkKeygenCompatLegacy (ks : KeygenSetup) (w : PQXDHSpqrSetup)
    (rawDirA rawDirB : DirectorySnapshot) : Bool :=
  (ks.alice == "alice") &&
  (ks.bob == "bob") &&
  addrEq ks.aliceAddr ⟨aliceUuid, 1⟩ &&
  addrEq ks.bobAddr ⟨bobUuid, 1⟩ &&
  (ks.nA == 0) &&
  (ks.nB == (if w.withOpk then 1 else 0)) &&
  (ks.coinsA.length == keygenCoinsLen ks.nA) &&
  (ks.coinsB.length == keygenCoinsLen ks.nB) &&
  (keygenIkSec ks.coinsA == w.aliceId) &&
  (keygenRegId ks.coinsA == w.regIdA) &&
  (keygenIkSec ks.coinsB == w.bobId) &&
  (keygenRegId ks.coinsB == w.regIdB) &&
  (keygenSpkSec ks.coinsB == w.spk) &&
  (!w.withOpk || (keygenOpkSec ks.coinsB 0 == w.opk)) &&
  decide w.Plausible &&
  (match rawDirB "public/signed-pre-keys/1" with
   | some bSpkB => bSpkB.drop 37 == w.spkSig
   | none => false) &&
  (match rawDirB "public/last-resort-kyber-pre-keys/1" with
   | some bKpkB => ((bKpkB.drop 5).take 1568 == w.kyberPk) && (bKpkB.drop 1573 == w.kyberPkSig)
   | none => false) &&
  (kyber1024SkFromPkFast (keygenLrKyberSeed ks.coinsB) w.kyberPk == w.kyberSec.drop 1) &&
  (!w.withOpk ||
    match rawDirB "public/one-time-kyber-pre-keys/2" with
    | some bOtB => (bOtB.drop 5).take 1568 != w.kyberPk
    | none => false) &&
  (keygenLrKyberSeed ks.coinsA != fillFresh 16 64) &&
  (keygenSpkNonce ks.coinsA != fillFresh 11 64) &&
  (keygenSpkNonce ks.coinsA != fillFresh 17 64) &&
  (keygenLrKyberNonce ks.coinsA != fillFresh 11 64) &&
  (keygenLrKyberNonce ks.coinsA != fillFresh 17 64) &&
  (!w.withOpk ||
    ((keygenOtKyberSeed ks.coinsB 0 != fillFresh 16 64) &&
     (keygenOtKyberNonce ks.coinsB 0 != fillFresh 11 64) &&
     (keygenOtKyberNonce ks.coinsB 0 != fillFresh 17 64))) &&
  (rawDirA "public/identity-key").isSome

theorem keygenCompatLegacy_of_check {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    (h : checkKeygenCompatLegacy ks w rawDirA rawDirB = true) :
    KeygenCompatLegacy ks w rawDirA rawDirB := by
  unfold checkKeygenCompatLegacy at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    bne_iff_ne, decide_eq_true_eq, addrEq_eq_true_iff] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
      h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩, h26⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    fun hw => h14.resolve_left (by simp [hw]), h15,
    by cases hd : rawDirB "public/signed-pre-keys/1" <;> rw [hd] at h16 <;> simp_all,
    by cases hd : rawDirB "public/last-resort-kyber-pre-keys/1" <;> rw [hd] at h17 <;> simp_all,
    h18, fun hw => by
      have hm := h19.resolve_left (by simp [hw])
      cases hd : rawDirB "public/one-time-kyber-pre-keys/2" <;> rw [hd] at hm <;> simp_all,
    h20, h21, h22, h23, h24, fun hw => by
      have hr := h25.resolve_left (by simp [hw]); exact ⟨hr.1.1, hr.1.2, hr.2⟩, h26⟩

/-! ### Extraction of `realKemPk`, `realXeddsaSignSym`, and `kyber1024KeyPair.2` -/

theorem realKemPk_length (seed : HwBytes) : (realKemPk seed).length = 1568 := by
  dsimp only [realKemPk, CryptoGames.MLKEM.kyber1024KeyPair]
  exact List.Vector.toList_length _

theorem kyber1024KeyPair_snd_length (seed : HwBytes) :
    (CryptoGames.MLKEM.kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [CryptoGames.MLKEM.kyber1024KeyPair]
  exact List.Vector.toList_length _

theorem le32_length (x : BitVec 32) : (le32 x).length = 4 := rfl

private theorem drop_append_exact {α : Type} (a b : List α) {n : Nat} (hn : a.length = n) :
    (a ++ b).drop n = b := by
  rw [← hn, List.drop_left]

private theorem take_drop_kyber_pub (id : BitVec 32) (pk sig : HwBytes)
    (hpk : pk.length = 1568) :
    ((le32 id ++ kyberKey pk ++ sig).drop 5).take 1568 = pk ∧
    (le32 id ++ kyberKey pk ++ sig).drop 1573 = sig := by
  have h5 : (le32 id ++ [0x08#8]).length = 5 := by simp [le32_length]
  have h1573 : (le32 id ++ kyberKey pk).length = 1573 := by
    simp [le32_length, kyberKey, hpk]
  have hassoc : le32 id ++ kyberKey pk ++ sig = (le32 id ++ [0x08#8]) ++ (pk ++ sig) := by
    simp [kyberKey, List.append_assoc]
  constructor
  · rw [hassoc, drop_append_exact _ _ h5, List.take_left' hpk]
  · exact drop_append_exact _ _ h1573

/-- Extracted concrete cryptographic identities from `KeygenPublicMatches` + `KeygenCompatLegacy`
with zero kernel Kyber or XEdDSA evaluation. -/
structure ExtractedBobPub (interp : ExternInterpretation) (ks : KeygenSetup)
    (w : PQXDHSpqrSetup) : Prop where
  hkemPk : realKemPk (keygenLrKyberSeed ks.coinsB) = w.kyberPk
  hspkSig : realXeddsaSignSym w.bobId (keygenSpkNonce ks.coinsB)
      (ecKey (pubBytes interp w.spk)) = w.spkSig
  hkpkSig : realXeddsaSignSym w.bobId (keygenLrKyberNonce ks.coinsB)
      (kyberKey w.kyberPk) = w.kyberPkSig
  hkyberSk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2 =
      w.kyberSec.drop 1
  hotNe : w.withOpk = true → realKemPk (keygenOtKyberSeed ks.coinsB 0) ≠ w.kyberPk

theorem extractBobPub_of_partyPublicMatches
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hPubB : PartyPublicMatches interp (realOpaqueSem interp) ks.coinsB ks.nB rawDirB) :
    ExtractedBobPub interp ks w := by
  obtain ⟨_, _, _, _, _, hnB, _, _, _, _, hbobId, _, hspk, _, _,
    ⟨bSpkB, hbSpkB, hbSpkB_sig⟩, ⟨bKpkB, hbKpkB, hbKpkB_pk, hbKpkB_sig⟩,
    hSkFast, hOtCompat, _⟩ := hcompat
  obtain ⟨_, _, hpubSpk, hpubKpk, hpubOt⟩ := hPubB
  have hpubLen : (pubBytes interp (keygenSpkSec ks.coinsB)).length = 32 :=
    hc.1.x25519_public_key_length _
  have h37 : (le32 1#32 ++ ecKey (pubBytes interp (keygenSpkSec ks.coinsB))).length = 37 := by
    simp [le32_length, ecKey, hpubLen]
  have hspkSig : realXeddsaSignSym w.bobId (keygenSpkNonce ks.coinsB)
      (ecKey (pubBytes interp w.spk)) = w.spkSig := by
    have hdrop := congrArg (List.drop 37) (Option.some.inj (hpubSpk.symm.trans hbSpkB))
    rwa [drop_append_exact _ _ h37, hbSpkB_sig, hbobId, hspk] at hdrop
  have hkpk_eq : le32 1#32 ++ kyberKey (realKemPk (keygenLrKyberSeed ks.coinsB)) ++
      realXeddsaSignSym (keygenIkSec ks.coinsB) (keygenLrKyberNonce ks.coinsB)
        (kyberKey (realKemPk (keygenLrKyberSeed ks.coinsB))) = bKpkB :=
    Option.some.inj (hpubKpk.symm.trans hbKpkB)
  obtain ⟨hpk_drop, hsig_drop⟩ := take_drop_kyber_pub 1#32
    (realKemPk (keygenLrKyberSeed ks.coinsB))
    (realXeddsaSignSym (keygenIkSec ks.coinsB) (keygenLrKyberNonce ks.coinsB)
      (kyberKey (realKemPk (keygenLrKyberSeed ks.coinsB)))) (realKemPk_length _)
  have hkemPk : realKemPk (keygenLrKyberSeed ks.coinsB) = w.kyberPk := by
    rw [← hpk_drop, hkpk_eq, hbKpkB_pk]
  refine ⟨hkemPk, hspkSig, by rw [← hkemPk, ← hbobId, ← hsig_drop, hkpk_eq, hbKpkB_sig],
    (kyber1024KeyPair_snd_eq_of_pk (by simp [keygenLrKyberSeed,
      DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes]) hkemPk).trans hSkFast, fun hw => ?_⟩
  obtain ⟨_, hotEq⟩ := hpubOt 0 (by simp [hnB, hw])
  obtain ⟨bOtB, hbOtB, hbOtB_ne⟩ := hOtCompat hw
  have hstr : ("public/one-time-kyber-pre-keys/" ++ toString (0 + 2)) =
      "public/one-time-kyber-pre-keys/2" := by
    rw [Nat.toString_eq_ofList_toDigits, Nat.toDigits_of_lt_base (by decide),
      ← Nat.two_eq_digitChar.mpr rfl]; decide
  rw [hstr] at hotEq
  have heq : le32 (BitVec.ofNat 32 2) ++ kyberKey (realKemPk (keygenOtKyberSeed ks.coinsB 0)) ++
      realXeddsaSignSym (keygenIkSec ks.coinsB) (keygenOtKyberNonce ks.coinsB 0)
        (kyberKey (realKemPk (keygenOtKyberSeed ks.coinsB 0))) = bOtB :=
    Option.some.inj (hotEq.symm.trans hbOtB)
  obtain ⟨hot_pk, _⟩ := take_drop_kyber_pub (BitVec.ofNat 32 2)
    (realKemPk (keygenOtKyberSeed ks.coinsB 0)) _ (realKemPk_length _)
  rw [← hot_pk, heq]
  exact hbOtB_ne

/-! ## 3. Bridge Interpretation `patchInterpForKeygen` & Semantics `bridgeSem` -/

/-- Patches `interp` on `kyberDecapsSymbol` ONLY when `sk = w.kyberSec.drop 1` and
`ct.length ≠ 1568`, so `kyberDecapsBytes` agrees with `realKemDecap (keygenLrKyberSeed ks.coinsB)`
for ALL `ct` (while keeping `ExternContractsHoldCli`, `RealPrimsMatch`, and `gamma'` 100%
unchanged). -/
@[expose] noncomputable def patchInterpForKeygen (interp : ExternInterpretation)
    (w : PQXDHSpqrSetup) (seedB : HwBytes) : ExternInterpretation :=
  fun sym args =>
    if sym = kyberDecapsSymbol then
      match args with
      | [sk, ct] =>
        if sk = w.kyberSec.drop 1 ∧ ct.length ≠ 1568 then
          some (realKemDecap seedB ct)
        else interp sym args
      | _ => interp sym args
    else interp sym args

theorem patchInterpForKeygen_of_ne {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    {seedB : HwBytes} {sym : String} (hne : sym ≠ kyberDecapsSymbol) (args : List HwBytes) :
    patchInterpForKeygen interp w seedB sym args = interp sym args := by
  unfold patchInterpForKeygen
  simp [hne]

private theorem patch_nonDecaps_eq {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    {seedB : HwBytes} :
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.Refinement.x25519AgreementSymbol args =
        interp DY.Libsignal.Refinement.x25519AgreementSymbol args) ∧
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.Refinement.x25519PublicKeySymbol args =
        interp DY.Libsignal.Refinement.x25519PublicKeySymbol args) ∧
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.Refinement.x25519TorsionSymbol args =
        interp DY.Libsignal.Refinement.x25519TorsionSymbol args) ∧
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.Refinement.aesCbcEncryptSymbol args =
        interp DY.Libsignal.Refinement.aesCbcEncryptSymbol args) ∧
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.Refinement.aesCbcDecryptSymbol args =
        interp DY.Libsignal.Refinement.aesCbcDecryptSymbol args) ∧
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol args =
        interp DY.Libsignal.PQXDH.Refinement.libcruxHmacSymbol args) ∧
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.Refinement.sha256CompressSymbol args =
        interp DY.Libsignal.Refinement.sha256CompressSymbol args) ∧
    (∀ args, patchInterpForKeygen interp w seedB DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol args =
        interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol args) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fun _ => patchInterpForKeygen_of_ne (by decide) _

theorem patchInterpForKeygen_externContracts {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    {seedB : HwBytes} (hc : ExternContractsHoldKeygen interp) :
    ExternContractsHoldCli (patchInterpForKeygen interp w seedB) := by
  obtain ⟨hag, hpk, htor, henc, hdec, hhmac, _, _⟩ :=
    @patch_nonDecaps_eq interp w seedB
  have htor_eq : ∀ pt t,
      DY.Libsignal.Refinement.torsionShift (patchInterpForKeygen interp w seedB) pt t =
      DY.Libsignal.Refinement.torsionShift interp pt t := fun pt t => by
    simp only [DY.Libsignal.Refinement.torsionShift, htor]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun s => by simpa only [hpk] using hc.2.1 s,
    fun s t k hk h1 h2 => by simp only [htor_eq, hpk] at h1 h2; exact hc.2.2 s t k hk h1 h2⟩
  · intro a b; simpa only [hag, hpk] using hc.1.x25519_agreement_commutes a b
  · intro s p; simpa only [hag] using hc.1.x25519_agreement_length s p
  · intro s; simpa only [hpk] using hc.1.x25519_public_key_length s
  · intro s p p' hp hp' hu; simpa only [hag] using hc.1.x25519_agreement_reads_u_coordinate s p p' hp hp' hu
  · intro s p t; simpa only [htor_eq, hag] using hc.1.x25519_agreement_torsion_invariant s p t
  · intro s p hs hp; simpa only [hag] using hc.1.x25519_agreement_zero_iff_low_order s p hs hp
  · intro s hs; simpa only [hpk] using hc.1.x25519_public_key_not_low_order s hs
  · intro pt k iv; simpa only [henc, hdec] using hc.1.aes_cbc_decrypt_inverts_encrypt pt k iv
  · intro c k iv p hk hiv hd; simp only [henc, hdec] at hd ⊢; exact hc.1.aes_cbc_encrypt_of_decrypt c k iv p hk hiv hd
  · intro k d tag h; simp only [hhmac] at h; exact hc.1.hmac_tag_length k d tag h

theorem patchInterpForKeygen_realPrimsMatch {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    {seedB : HwBytes} (hreal : RealPrimsMatchKg interp) :
    RealPrimsMatch (patchInterpForKeygen interp w seedB) := by
  obtain ⟨hag, hpk, _, henc, hdec, _, hsha, hkenc⟩ :=
    @patch_nonDecaps_eq interp w seedB
  refine ⟨funext fun st => funext fun blk => by
      have h1 := congrFun₂ hreal.1 st blk
      unfold DY.Libsignal.Refinement.sha256CompressFunction at h1 ⊢
      rw [hsha]; exact h1,
    fun p k iv hk hiv => by rw [henc]; exact hreal.2.1 p k iv hk hiv,
    fun c k iv hk hiv => by rw [hdec]; exact hreal.2.2.1 c k iv hk hiv,
    fun a b => by rw [hag]; exact hreal.2.2.2.1 a b,
    fun a => by rw [hpk]; exact hreal.2.2.2.2.1 a,
    fun pk rand => by rw [hkenc]; exact hreal.2.2.2.2.2.1 pk rand,
    fun sk ct => by
      simp only [patchInterpForKeygen, ↓reduceIte, ct.toList_length, ne_eq,
        not_true_eq_false, and_false]
      exact hreal.2.2.2.2.2.2 sk ct⟩

theorem patchInterpForKeygen_pubBytes {interp : ExternInterpretation} {w : PQXDHSpqrSetup}
    {seedB : HwBytes} (sk : HwBytes) :
    pubBytes (patchInterpForKeygen interp w seedB) sk = pubBytes interp sk := by
  unfold pubBytes
  rw [patchInterpForKeygen_of_ne (sym := x25519PublicKeySymbol) (by decide)]

/-- `gamma'` never calls `kyberDecapsSymbol`, so `patchInterpForKeygen` preserves `gamma'`
identically on every term `t`. -/
theorem gamma'_patchInterpForKeygen (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (seedB : HwBytes) (S : OpaqueSymbolSemantics) (g : Ghost) (t : DY.Bytes) :
    gamma' (patchInterpForKeygen interp w seedB) S g t = gamma' interp S g t := by
  have hall : DY.Libsignal.Composed.Refinement.allFuns (patchInterpForKeygen interp w seedB) S g =
      DY.Libsignal.Composed.Refinement.allFuns interp S g := by
    funext id; fin_cases id <;> rfl
  unfold gamma' DY.Libsignal.Composed.Refinement.concretizeAll; rw [hall]

/-- Legacy `OpaqueSymbolSemantics` agreeing with `realOpaqueSem interp` on all SPQR fields and
remapping `fillFresh 11/16/17 64` to Bob's actual `keygen` nonces/Kyber seed. -/
@[expose] noncomputable def bridgeSem (interp : ExternInterpretation) (ks : KeygenSetup) :
    OpaqueSymbolSemantics where
  init := realSpqrInit
  chainKey := realSpqrChainKey
  sendState := realSpqrSendState
  sendKey := realSpqrSendKey
  sendMsg := realSpqrSendMsg
  recvState := realSpqrRecvState
  recvKey := realSpqrRecvKey
  kemPk := fun x => realKemPk (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x)
  kemDecap := fun x ct =>
    realKemDecap (if x = fillFresh 16 64 then keygenLrKyberSeed ks.coinsB else x) ct
  vk := pubBytes interp
  sign := fun sk nonce msg =>
    realXeddsaSignSym sk
      (if nonce = fillFresh 11 64 then keygenSpkNonce ks.coinsB
       else if nonce = fillFresh 17 64 then keygenLrKyberNonce ks.coinsB
       else nonce) msg

theorem realSpqrMatch_bridgeSem (interp : ExternInterpretation) (ks : KeygenSetup) :
    RealSpqrMatch (bridgeSem interp ks) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem spqrDirOfParamsKg_eq (p : HwBytes) :
    DY.Libsignal.Composed.Refinement.Keygen.spqrDirOfParamsKg? p =
      DY.Libsignal.Composed.Refinement.Cli.spqrDirOfParams? p := rfl

private theorem spqrIdxOfBytesKg_eq (b : HwBytes) :
    DY.Libsignal.Composed.Refinement.Keygen.spqrIdxOfBytesKg? b =
      DY.Libsignal.Composed.Refinement.Cli.spqrIdxOfBytes? b := rfl

theorem realSpqrInitKg_eq : realSpqrInitKg = realSpqrInit := by
  funext k p; unfold realSpqrInitKg realSpqrInit; rw [spqrDirOfParamsKg_eq]
  rfl

theorem realSpqrChainKeyKg_eq : realSpqrChainKeyKg = realSpqrChainKey := by
  funext k p i; unfold realSpqrChainKeyKg realSpqrChainKey
  rw [spqrDirOfParamsKg_eq, spqrIdxOfBytesKg_eq]
  rfl

theorem realSpqrSendStateKg_eq : realSpqrSendStateKg = realSpqrSendState := rfl
theorem realSpqrSendKeyKg_eq : realSpqrSendKeyKg = realSpqrSendKey := rfl
theorem realSpqrSendMsgKg_eq : realSpqrSendMsgKg = realSpqrSendMsg := rfl
theorem realSpqrRecvStateKg_eq : realSpqrRecvStateKg = realSpqrRecvState := rfl
theorem realSpqrRecvKeyKg_eq : realSpqrRecvKeyKg = realSpqrRecvKey := rfl

theorem bridgeSem_spqr_eq_realOpaqueSem (interp : ExternInterpretation) (ks : KeygenSetup) :
    (bridgeSem interp ks).init = (realOpaqueSem interp).init ∧
    (bridgeSem interp ks).chainKey = (realOpaqueSem interp).chainKey ∧
    (bridgeSem interp ks).sendState = (realOpaqueSem interp).sendState ∧
    (bridgeSem interp ks).sendKey = (realOpaqueSem interp).sendKey ∧
    (bridgeSem interp ks).sendMsg = (realOpaqueSem interp).sendMsg ∧
    (bridgeSem interp ks).recvState = (realOpaqueSem interp).recvState ∧
    (bridgeSem interp ks).recvKey = (realOpaqueSem interp).recvKey ∧
    (bridgeSem interp ks).vk = (realOpaqueSem interp).vk :=
  ⟨realSpqrInitKg_eq.symm, realSpqrChainKeyKg_eq.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `bridgeSem.kemDecap (fillFresh 16 64) ct` equals `(kyberDecapsBytes interp' r0 ct).getD []`
for EVERY `ct : HwBytes` (both `ct.length = 1568` and `ct.length ≠ 1568`). -/
theorem bridgeSem_kemDecap_eq_kyberDecapsBytes
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    (hreal : RealPrimsMatchKg interp)
    (hSk : (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2 =
      w.kyberSec.drop 1)
    (ct : HwBytes) :
    (bridgeSem interp ks).kemDecap (fillFresh 16 64) ct =
      (kyberDecapsBytes (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        ct).getD [] := by
  dsimp only [bridgeSem, kyberDecapsBytes, compRecordsReal]
  simp only [patchInterpForKeygen, ↓reduceIte]
  by_cases hlen : ct.length = 1568
  · simp only [hlen, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    have hskLen : (w.kyberSec.drop 1).length = 3168 := hSk ▸ kyber1024KeyPair_snd_length _
    have hdec := hreal.2.2.2.2.2.2 ⟨w.kyberSec.drop 1, hskLen⟩ ⟨ct, hlen⟩
    dsimp only [DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg] at hdec
    change interp kyberDecapsSymbol [w.kyberSec.drop 1, ct] = _ at hdec
    rw [hdec, Option.getD_some, realKemDecap]
    simp only [hlen, ↓reduceIte]
    rw [show CryptoGames.MLKEM.toByteVec 3168
          (CryptoGames.MLKEM.kyber1024KeyPair (keygenLrKyberSeed ks.coinsB)).2 =
          ⟨w.kyberSec.drop 1, hskLen⟩ from
        Subtype.ext ((toByteVec_toList_of_length (kyber1024KeyPair_snd_length _)).trans hSk),
      show CryptoGames.MLKEM.toByteVec 1568 ct = ⟨ct, hlen⟩ from
        Subtype.ext (toByteVec_toList_of_length hlen)]
  · simp only [hlen, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Option.getD_some]

/-- `compRecordsReal interp' w` satisfies `CliSetupMatchesRealPinned w (interp', realCliHooks)`. -/
theorem cliSetupMatchesRealPinned_of_keygen
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB) :
    let interp' := patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)
    CliSetupMatchesRealPinned w (interp', realCliHooks) (compRecordsReal interp' w) :=
  cliSetupMatchesRealPinned_of_plausible w hcompat.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (patchInterpForKeygen_externContracts hc) (patchInterpForKeygen_realPrimsMatch hreal)

/-! ## 4. Exact `setupTraceN` vs `setupTrace r0` Prefix Decomposition (`nA = 0, nB ∈ {0, 1}`) -/

@[expose] def baseLen (withOpk : Bool) : Nat := if withOpk then 26 else 22

@[expose] def extraDelta (withOpk : Bool) : Nat := if withOpk then 18 else 12

/-- Explicit `genSignedPrekey p` suffix appended onto `tr` (6 entries). -/
@[expose] def appendGenSpk (tr : ExecTrace) (p : Participant) (ikSk : DY.Bytes) : ExecTrace :=
  let spk := randTerm tr.length 32
  let nonce := randTerm (tr.length + 1) 64
  ((((((tr.append (RndE 32)).append (RndE 64)).append
    (EvE (.SignedPrekeyPublished p (DY.DiffieHellman.dhPk spk)))).append
    (StE p { kind := .signedPrekey, sk := spk })).append
    (NetE (DY.DiffieHellman.dhPk spk))).append
    (NetE (DY.Signature.sign ikSk nonce (DY.Libsignal.PQXDH.encodeEC (DY.DiffieHellman.dhPk spk)))))

/-- Explicit `genPQPrekey p` suffix appended onto `tr` (6 entries). -/
@[expose] def appendGenPq (tr : ExecTrace) (p : Participant) (ikSk : DY.Bytes) : ExecTrace :=
  let pqsk := randTerm tr.length 64
  let nonce := randTerm (tr.length + 1) 64
  ((((((tr.append (RndE 64)).append (RndE 64)).append
    (EvE (.PQPrekeyPublished p (DY.PQKem.kemPk pqsk)))).append
    (StE p { kind := .pqPrekey, sk := pqsk })).append
    (NetE (DY.PQKem.kemPk pqsk))).append
    (NetE (DY.Signature.sign ikSk nonce (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk pqsk)))))

private theorem at?_append_of_some {E1 E2 : Type} [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} (e1 : E1) {i : Nat} {e2 : E2}
    (h : (tr.at? i : Option E2) = some e2) :
    ((tr.append e1).at? i : Option E2) = some e2 := by
  have hi : i < tr.length := by
    by_contra hge; simp [Trace.at?, hge] at h
  rw [at?_append_of_lt tr e1 hi]; exact h

private theorem appendGenSpk_length (tr : ExecTrace) (p : Participant) (ikSk : DY.Bytes) :
    (appendGenSpk tr p ikSk).length = tr.length + 6 := by
  simp [appendGenSpk, DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem appendGenPq_length (tr : ExecTrace) (p : Participant) (ikSk : DY.Bytes) :
    (appendGenPq tr p ikSk).length = tr.length + 6 := by
  simp [appendGenPq, DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem appendGenSpk_at?_lt {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (p : Participant) (ikSk : DY.Bytes) {i : Nat} (hi : i < tr.length) :
    ((appendGenSpk tr p ikSk).at? i : Option E) = (tr.at? i : Option E) := by
  unfold appendGenSpk; dsimp only
  iterate 5 rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
  exact at?_append_of_lt _ _ hi

theorem appendGenPq_at?_lt {E : Type} [ExecTraceTypes.Has E]
    (tr : ExecTrace) (p : Participant) (ikSk : DY.Bytes) {i : Nat} (hi : i < tr.length) :
    ((appendGenPq tr p ikSk).at? i : Option E) = (tr.at? i : Option E) := by
  unfold appendGenPq; dsimp only
  iterate 5 rw [at?_append_of_lt _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)]
  exact at?_append_of_lt _ _ hi

local macro "prove_runs_gen6" tr:ident hst:ident n:num : tactic => `(tactic| (
  have hlen1 : (($tr).append (RndE $n)).length = ($tr).length + 1 := by
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  refine Runs.bind (Runs.getKey $hst) (Runs.bind (Runs.genRand _ _) (Runs.bind (Runs.genRand _ _) ?_))
  rw [hlen1]
  refine Runs.bind (Runs.logEvent _ _) (Runs.bind (Runs.storeLocalState _ _ _)
    (Runs.bind (Runs.sendMessage _ _) (Runs.bind (Runs.sendMessage _ _) ?_)))
  convert Runs.pure _ _ using 2
  simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2]))

private theorem runs_genSignedPrekey_at {tr : ExecTrace} {p : Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    Runs (DY.Libsignal.PQXDH.genSignedPrekey p hId) tr (tr.length + 3) (appendGenSpk tr p sk) := by
  unfold DY.Libsignal.PQXDH.genSignedPrekey appendGenSpk; prove_runs_gen6 tr hst 32

private theorem runs_genPQPrekey_at {tr : ExecTrace} {p : Participant} {hId : Nat}
    {sk : DY.Bytes} (hst : tr.at? hId = some (StE p { kind := .identity, sk })) :
    Runs (DY.Libsignal.PQXDH.genPQPrekey p hId) tr (tr.length + 3) (appendGenPq tr p sk) := by
  unfold DY.Libsignal.PQXDH.genPQPrekey appendGenPq; prove_runs_gen6 tr hst 64

/-- Explicit `setupTraceN` trace for `nA = 0, nB = if withOpk then 1 else 0` built directly on top
of `setupTrace r0`. -/
@[expose] def setupTraceNExplicit (a b : Participant) (withOpk : Bool) : ExecTrace :=
  if withOpk then
    appendGenPq (appendGenSpk (appendGenPq (setupTr5 a b) b (randTerm 5 32)) a (randTerm 0 32))
      a (randTerm 0 32)
  else
    appendGenPq (appendGenSpk (setupTr4 a b) a (randTerm 0 32)) a (randTerm 0 32)

private theorem setupTr4_at?_4 (a b : Participant) :
    (setupTr4 a b).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) := by
  unfold setupTr4 setupTr3 setupTr2 setupTr1
  iterate 17 apply at?_append_of_some
  exact at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])

private theorem setupTr4_at?_9 (a b : Participant) :
    (setupTr4 a b).at? 9 = some (StE b { kind := .identity, sk := randTerm 5 32 }) := by
  unfold setupTr4 setupTr3
  iterate 12 apply at?_append_of_some
  exact setupTr2_at?_9 a b

private theorem setupTr5_at?_4 (a b : Participant) :
    (setupTr5 a b).at? 4 = some (StE a { kind := .identity, sk := randTerm 0 32 }) := by
  unfold setupTr5
  iterate 4 apply at?_append_of_some
  exact setupTr4_at?_4 a b

private theorem setupTr5_at?_9 (a b : Participant) :
    (setupTr5 a b).at? 9 = some (StE b { kind := .identity, sk := randTerm 5 32 }) := by
  unfold setupTr5
  iterate 4 apply at?_append_of_some
  exact setupTr4_at?_9 a b

theorem setupTr4_length (a b : Participant) : (setupTr4 a b).length = 22 := by
  simp [setupTr4, setupTr3, setupTr2, setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_1,
    DY.Trace.length_eq_2]

theorem setupTr5_length (a b : Participant) : (setupTr5 a b).length = 26 := by
  simp [setupTr5, setupTr4_length, DY.Trace.append_eq_1, DY.Trace.length_eq_2]

theorem setupTrace_eq_explicit (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    setupTrace r = if r.withOpk then setupTr5 r.alice r.bob else setupTr4 r.alice r.bob :=
  Symbolic.Swarm.CREF.TR.setupTrace_eq r hNe

theorem setupTrace_length_eq (r : ProtocolSetup) (hNe : r.alice ≠ r.bob) :
    (setupTrace r).length = baseLen r.withOpk := by
  rw [setupTrace_eq_explicit r hNe]
  cases r.withOpk <;> simp [baseLen, setupTr4_length, setupTr5_length]

theorem setupTraceN_eq_explicit (ks : KeygenSetup) {withOpk : Bool}
    (hNe : ks.alice ≠ ks.bob) (hnA : ks.nA = 0) (hnB : ks.nB = if withOpk then 1 else 0) :
    setupTraceN ks = setupTraceNExplicit ks.alice ks.bob withOpk := by
  unfold setupTraceN setupActN; rw [hnA, hnB]
  have hTail : ∀ (tr : ExecTrace), 4 < tr.length →
      tr.at? 4 = some (StE ks.alice { kind := .identity, sk := randTerm 0 32 }) →
      Runs (do
        let _ ← DY.Libsignal.PQXDH.genSignedPrekey ks.alice 4
        let _ ← DY.Libsignal.PQXDH.genPQPrekey ks.alice 4
        genPrekeyPairs ks.alice 4 0) tr ()
        (appendGenPq (appendGenSpk tr ks.alice (randTerm 0 32)) ks.alice (randTerm 0 32)) :=
    fun tr hlen h4 =>
      Runs.bind (runs_genSignedPrekey_at h4) (Runs.bind (runs_genPQPrekey_at (by
        rw [appendGenSpk_at?_lt _ _ _ hlen]; exact h4)) (Runs.pure () _))
  have hRun : Runs (do
      let hA ← DY.Libsignal.PQXDH.registerIdentity ks.alice
      let hB ← DY.Libsignal.PQXDH.registerIdentity ks.bob
      let _ ← DY.Libsignal.PQXDH.genSignedPrekey ks.bob hB
      let _ ← DY.Libsignal.PQXDH.genPQPrekey ks.bob hB
      genPrekeyPairs ks.bob hB (if withOpk then 1 else 0)
      let _ ← DY.Libsignal.PQXDH.genSignedPrekey ks.alice hA
      let _ ← DY.Libsignal.PQXDH.genPQPrekey ks.alice hA
      genPrekeyPairs ks.alice hA 0) Trace.nil () (setupTraceNExplicit ks.alice ks.bob withOpk) := by
    refine Runs.bind (runs_registerIdentity_a ks.alice)
      (Runs.bind (runs_registerIdentity_b hNe)
        (Runs.bind (runs_genSignedPrekey ks.alice ks.bob)
          (Runs.bind (runs_genPQPrekey ks.alice ks.bob) ?_)))
    cases withOpk
    · simp only [Bool.false_eq_true, ↓reduceIte, setupTraceNExplicit]
      exact Runs.bind (Runs.pure () _)
        (hTail _ (by rw [setupTr4_length]; omega) (setupTr4_at?_4 ks.alice ks.bob))
    · simp only [↓reduceIte, setupTraceNExplicit]
      refine Runs.bind (a := ()) ?_
        (hTail _ (by rw [appendGenPq_length, setupTr5_length]; omega) (by
          rw [appendGenPq_at?_lt _ _ _ (by rw [setupTr5_length]; omega)]
          exact setupTr5_at?_4 ks.alice ks.bob))
      unfold genPrekeyPairs
      exact Runs.bind (Runs.pure () _) (Runs.bind (runs_genOneTimePrekey ks.alice ks.bob)
        (Runs.bind (runs_genPQPrekey_at (setupTr5_at?_9 ks.alice ks.bob)) (Runs.pure () _)))
  exact hRun.2

theorem setupTraceN_length_eq (ks : KeygenSetup) {withOpk : Bool}
    (hNe : ks.alice ≠ ks.bob) (hnA : ks.nA = 0) (hnB : ks.nB = if withOpk then 1 else 0) :
    (setupTraceN ks).length = baseLen withOpk + extraDelta withOpk := by
  rw [setupTraceN_eq_explicit ks hNe hnA hnB]
  cases withOpk <;>
    simp [setupTraceNExplicit, baseLen, extraDelta, appendGenPq_length, appendGenSpk_length,
      setupTr4_length, setupTr5_length]

theorem setupTraceN_at?_lt {E : Type} [ExecTraceTypes.Has E]
    (ks : KeygenSetup) (r : ProtocolSetup)
    (hA : ks.alice = r.alice) (hB : ks.bob = r.bob) (hNe : r.alice ≠ r.bob)
    (hnA : ks.nA = 0) (hnB : ks.nB = if r.withOpk then 1 else 0)
    {i : Nat} (hi : i < baseLen r.withOpk) :
    ((setupTraceN ks).at? i : Option E) = ((setupTrace r).at? i : Option E) := by
  have hNe' : ks.alice ≠ ks.bob := by rwa [hA, hB]
  rw [setupTraceN_eq_explicit ks hNe' hnA hnB, setupTrace_eq_explicit r hNe, hA, hB]
  cases hw : r.withOpk
  · simp only [hw, baseLen, setupTraceNExplicit, Bool.false_eq_true, ↓reduceIte] at hi ⊢
    rw [appendGenPq_at?_lt _ _ _ (by rw [appendGenSpk_length, setupTr4_length]; omega),
        appendGenSpk_at?_lt _ _ _ (by rw [setupTr4_length]; omega)]
  · simp only [hw, baseLen, setupTraceNExplicit, ↓reduceIte] at hi ⊢
    rw [appendGenPq_at?_lt _ _ _
          (by rw [appendGenSpk_length, appendGenPq_length, setupTr5_length]; omega),
        appendGenSpk_at?_lt _ _ _ (by rw [appendGenPq_length, setupTr5_length]; omega),
        appendGenPq_at?_lt _ _ _ (by rw [setupTr5_length]; omega)]

/-- Exact `(timestamp, size)` list of all `Random` entries in `setupTraceN ks` for `nA = 0`,
`nB ∈ {0, 1}`. -/
theorem setupRandomsAtN_eq (ks : KeygenSetup) {withOpk : Bool}
    (hNe : ks.alice ≠ ks.bob) (hnA : ks.nA = 0) (hnB : ks.nB = if withOpk then 1 else 0) :
    setupRandomsAtN ks =
      if withOpk then
        [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64), (22, 32),
         (26, 64), (27, 64), (32, 32), (33, 64), (38, 64), (39, 64)]
      else
        [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64),
         (22, 32), (23, 64), (28, 64), (29, 64)] := by
  let rnds (tr : ExecTrace) : List (Nat × Nat) :=
    (newIndices Trace.nil tr).filterMap fun i =>
      (tr.at? i : Option DY.Random.ExecEntryT).map fun e' => (i, e'.length)
  have hApp : ∀ {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      rnds (tr.append e) = rnds tr ++
        ((DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
            Option DY.Random.ExecEntryT).map fun e' => (tr.length, e'.length)).toList := by
    intro E _ tr e
    simp only [rnds, newIndices_nil_append, List.filterMap_append, List.filterMap_cons,
      List.filterMap_nil, at?_append_eq_of_proj tr e rfl _ rfl]
    congr 1
    · apply List.filterMap_congr; intro i hi
      rw [at?_append_of_lt tr e (by simp [newIndices, DY.Trace.length_eq_1] at hi; omega)]
  have h6 : ∀ (tr : ExecTrace) (n1 n2 : Nat) ev p st m1 m2,
      rnds ((((((tr.append (RndE n1)).append (RndE n2)).append (EvE ev)).append
        (StE p st)).append (NetE m1)).append (NetE m2)) =
      rnds tr ++ [(tr.length, n1), (tr.length + 1, n2)] := fun tr n1 n2 _ _ _ _ _ => by
    iterate 6 rw [hApp]
    simp [DY.Trace.append_eq_1, DY.Trace.length_eq_2, RndE, EvE, StE, NetE]
    rfl
  let r : ProtocolSetup :=
    { alice := ks.alice, bob := ks.bob, withOpk, regIdA := 0, regIdB := 0,
      spkId := 0, kpkId := 0, opkId := 0, kyberSecB := [], fresh := fun _ _ => [],
      opaqueBytes := fun _ => [] }
  have hBase : rnds (if withOpk then setupTr5 ks.alice ks.bob else setupTr4 ks.alice ks.bob) =
      [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] ++
        if withOpk then [(22, 32)] else [] := by
    have h1 := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe
    unfold setupRandomsAt at h1; rw [setupTrace_eq_explicit r hNe] at h1; exact h1
  change rnds (setupTraceN ks) = _
  rw [setupTraceN_eq_explicit ks hNe hnA hnB]
  cases withOpk <;>
    simp only [Bool.false_eq_true, ↓reduceIte, setupTraceNExplicit, appendGenPq, appendGenSpk,
      h6, List.append_nil] at hBase ⊢ <;>
    simp [hBase, DY.Trace.append_eq_1, DY.Trace.length_eq_2, setupTr4_length, setupTr5_length]

/-! ## 5. `PreKeySignalMessage` ID Re-Encoding and Lockstep Event Compatibility -/

/-- Decodes `outKg` as a `preKeyWire` and checks that re-encoding it with outer pre-key IDs
`(preId0, spkId0, kpkId0)` yields `out0` verbatim (preserving `regId, ik, ek, ct, msg` without
requiring the inner `SignalMessage` to parse!). -/
@[expose] def preKeyWireReencodeIds (preId0 : Option (BitVec 32)) (spkId0 kpkId0 : BitVec 32)
    (outKg out0 : HwBytes) : Bool :=
  match decodePreKey (outKg.drop 2) with
  | some d =>
    match d.registrationId, d.identityKey, d.baseKey, d.kyberCiphertext, d.message with
    | some regId, some ik, some (0x05#8 :: ek), some (0x08#8 :: ct), some msg =>
      decide (outKg.length < 2 ^ 63) &&
      (out0 == preKeyWire preId0 spkId0 kpkId0 regId ik ek ct msg)
    | _, _, _, _, _ => false
  | none => false

theorem preKeyWireReencodeIds_sound
    {preId1 preId2 : Option (BitVec 32)} {spkId1 spkId2 kpkId1 kpkId2 regId : BitVec 32}
    {ik ek ct msg out1 out2 : HwBytes}
    (h1 : out1 = preKeyWire preId1 spkId1 kpkId1 regId ik ek ct msg)
    (hchk : preKeyWireReencodeIds preId2 spkId2 kpkId2 out1 out2 = true) :
    out2 = preKeyWire preId2 spkId2 kpkId2 regId ik ek ct msg := by
  unfold preKeyWireReencodeIds at hchk
  rcases hdec : decodePreKey (out1.drop 2) with _ | d
  · rw [hdec] at hchk; cases hchk
  · rw [hdec] at hchk; dsimp only at hchk
    have hlen : out1.length < 2 ^ 63 := by
      split at hchk
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk; exact hchk.1
      · cases hchk
    have ⟨hik_le, hek_le, hct_le, hmsg_le⟩ :=
      length_le_preKeyWire preId1 spkId1 kpkId1 regId ik ek ct msg
    rw [← h1] at hik_le hek_le hct_le hmsg_le
    let p : PreKeyProto :=
      { registrationId := some regId, preKeyId := preId1, signedPreKeyId := some spkId1,
        kyberPreKeyId := some kpkId1, kyberCiphertext := some (0x08#8 :: ct),
        baseKey := some (0x05#8 :: ek), identityKey := some ik, message := some msg }
    have hfit : PreKeyLengthsFit p := fun v hv => by
      simp only [p, Option.some.injEq] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> ((try rw [List.length_cons]); omega)
    have hdec_p : decodePreKey (out1.drop 2) = some p := by rw [h1]; exact decodePreKey_encode p hfit
    rw [hdec_p] at hdec; injection hdec with hd; subst hd
    simp only [p, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk; exact hchk.2

/-- Exact per-run-event compatibility between a `keygen` run event `evKg` (`spkId = 1, kpkId = 1,
opkId = 1`) and its legacy counterpart `ev0` (`spkId = w.spkId, kpkId = w.kpkId, opkId = w.opkId`)
under active bundle IDs `(idsKg, ids0)`. -/
@[expose] def checkRunEventCompat (w : PQXDHSpqrSetup)
    (idsKg : Option BundlePreKeyIdsKg) (ids0 : Option BundlePreKeyIds)
    (evKg ev0 : RunEvent) : Bool :=
  (evKg.party == ev0.party) &&
  cmdEq evKg.cmd ev0.cmd &&
  (evKg.coins == ev0.coins) &&
  match evKg.cmd with
  | .keygen _ _ => false
  | .init _ _ =>
    (evKg.exit == ev0.exit) &&
    (evKg.input.length == ev0.input.length) &&
    (DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub evKg.input ==
      DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub ev0.input) &&
    (DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig evKg.input ==
      DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig ev0.input) &&
    (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input ==
      DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub ev0.input) &&
    (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig evKg.input ==
      DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig ev0.input) &&
    (DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte evKg.input ==
      DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte ev0.input) &&
    (DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub evKg.input ==
      DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub ev0.input) &&
    (DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub evKg.input == kyberKey w.kyberPk)
  | .send _ =>
    (evKg.input == ev0.input) &&
    match evKg.exit, ev0.exit with
    | some (0, outKg), some (0, out0) =>
      if outKg.head? == some wirePrekeyTag then
        (out0.head? == some wirePrekeyTag) &&
        match idsKg, ids0 with
        | some (preKg, spkKg, kpkKg), some (pre0, spk0, kpk0) =>
          preKeyWireReencodeIds pre0 spk0 kpk0 outKg out0 &&
          preKeyWireReencodeIds preKg spkKg kpkKg out0 outKg
        | _, _ => false
      else
        outKg == out0
    | e1, e2 => e1 == e2
  | .recv _ =>
    (evKg.exit == ev0.exit) &&
    (runWrappedKg evKg == DY.Libsignal.Composed.Refinement.runWrapped ev0) &&
    if evKg.input == ev0.input then
      match parsePreKeyWire evKg.input with
      | none => true
      | some p =>
        -- Same wire bytes: either non-v4/rejected (never enters `bobStart`), or IDs already match
        (evKg.exit.map Prod.fst != some 0) || (p.version != 4) ||
        ((evKg.party == "bob") &&
         (p.signedPreKeyId == 1#32) && (p.signedPreKeyId == w.spkId) &&
         (p.kyberPreKeyId == some 1#32) && (p.kyberPreKeyId == some w.kpkId) &&
         (p.preKeyId == none || (w.withOpk && p.preKeyId == some 1#32 && p.preKeyId == some w.opkId)))
    else
      match parsePreKeyWire evKg.input, parsePreKeyWire ev0.input with
      | some pKg, some p0 =>
        (evKg.party == "bob") &&
        (pKg.baseKey == p0.baseKey) &&
        (pKg.kyberCiphertext == p0.kyberCiphertext) &&
        (pKg.message == p0.message) &&
        (pKg.version == p0.version) &&
        (pKg.identityKey == p0.identityKey) &&
        (pKg.inner == p0.inner) &&
        (pKg.signedPreKeyId == 1#32) && (p0.signedPreKeyId == w.spkId) &&
        (pKg.kyberPreKeyId == some 1#32) && (p0.kyberPreKeyId == some w.kpkId) &&
        ((pKg.preKeyId == none && p0.preKeyId == none) ||
         (w.withOpk && pKg.preKeyId == some 1#32 && p0.preKeyId == some w.opkId))
      | _, _ => false

/-- All setup secret byte strings (clamped/unclamped X25519 keys + Kyber secret keys) that must
never appear in `.env (.leak p k)` of a pre-key-leak-free witness trace. -/
@[expose] def setupLeakForbiddenBytes (ks : KeygenSetup) (w : PQXDHSpqrSetup) : List HwBytes :=
  [keygenIkSec ks.coinsA, keygenIkSec ks.coinsB, keygenSpkSec ks.coinsB,
   keygenSpkSec ks.coinsA, w.kyberSec] ++
  (if w.withOpk then [keygenOpkSec ks.coinsB 0] else [])

/-- Checks that an environment event `e` is break/invert-free and does not leak any setup key
(only active `TRState` session keys may be leaked; `k.length != 3169` also rules out every
`compromisePQSPK` step without evaluating extra Kyber secret keys). -/
@[expose] def checkEnvEventClean (ks : KeygenSetup) (w : PQXDHSpqrSetup) : EnvEvent → Bool
  | .leak _ k =>
    (k.length != 3169) &&
    (setupLeakForbiddenBytes ks w).all fun s => (k != s) && (k != clamp s)
  | .breakDH => false
  | .breakKEM => false
  | .invertDH _ _ => false
  | .invertKEM _ _ => false
  | .registerCorrupt _ _ => false

/-- Lockstep computable compatibility check between `evsKg : List CliEventKg` and
`evs0 : List CliEvent` (stripping `.clear` events and checking run/env alignment). -/
@[expose] def checkEventsCompatAt (ks : KeygenSetup) (w : PQXDHSpqrSetup)
    (idsKg : Option BundlePreKeyIdsKg) (ids0 : Option BundlePreKeyIds) :
    List CliEventKg → List CliEvent → Bool
  | [], [] => true
  | .clear _ :: restKg, evs0 =>
    checkEventsCompatAt ks w idsKg ids0 restKg evs0
  | .env eKg :: restKg, .env e0 :: rest0 =>
    envEventEq eKg e0 && checkEnvEventClean ks w eKg &&
    checkEventsCompatAt ks w idsKg ids0 restKg rest0
  | .run evKg :: restKg, .run ev0 :: rest0 =>
    checkRunEventCompat w idsKg ids0 evKg ev0 &&
    let idsKg' :=
      match evKg.exit, evKg.cmd with
      | some (0, _), .init _ _ => some (bundlePreKeyIdsKg evKg.input)
      | _, _ => idsKg
    let ids0' :=
      match ev0.exit, ev0.cmd with
      | some (0, _), .init _ _ => some (bundlePreKeyIds ev0.input)
      | _, _ => ids0
    checkEventsCompatAt ks w idsKg' ids0' restKg rest0
  | _, _ => false

/-- Top-level lockstep event compatibility check starting from empty active bundle IDs. -/
@[expose] def checkEventsCompat (ks : KeygenSetup) (w : PQXDHSpqrSetup)
    (evsKg : List CliEventKg) (evs0 : List CliEvent) : Bool :=
  checkEventsCompatAt ks w none none evsKg evs0

/-- Lockstep prefix extraction: if `evsKg = evs₁Kg ++ tailKg` and `checkEventsCompatAt` holds on
`(evsKg, evs0)`, then `evs0` splits as `evs₁0 ++ tail0` with `checkEventsCompatAt` holding on both
prefix and suffix. -/
theorem checkEventsCompatAt_split (ks : KeygenSetup) (w : PQXDHSpqrSetup) :
    ∀ (evs₁Kg tailKg : List CliEventKg) (evs0 : List CliEvent)
      (idsKg : Option BundlePreKeyIdsKg) (ids0 : Option BundlePreKeyIds),
      checkEventsCompatAt ks w idsKg ids0 (evs₁Kg ++ tailKg) evs0 = true →
      ∃ (evs₁0 tail0 : List CliEvent) (idsKg' : Option BundlePreKeyIdsKg)
        (ids0' : Option BundlePreKeyIds),
        evs0 = evs₁0 ++ tail0 ∧
        checkEventsCompatAt ks w idsKg ids0 evs₁Kg evs₁0 = true ∧
        checkEventsCompatAt ks w idsKg' ids0' tailKg tail0 = true
  | [], tailKg, evs0, idsKg, ids0, h => ⟨[], evs0, idsKg, ids0, rfl, rfl, h⟩
  | .clear _ :: restKg, tailKg, evs0, idsKg, ids0, h =>
    checkEventsCompatAt_split ks w restKg tailKg evs0 idsKg ids0 h
  | .env eKg :: restKg, tailKg, .env e0 :: rest0, idsKg, ids0, h => by
    simp only [List.cons_append, checkEventsCompatAt, Bool.and_eq_true] at h
    obtain ⟨evs₁0, tail0, idsKg', ids0', heq, hpre, htail⟩ :=
      checkEventsCompatAt_split ks w restKg tailKg rest0 idsKg ids0 h.2
    exact ⟨.env e0 :: evs₁0, tail0, idsKg', ids0', congrArg _ heq,
      by simp [checkEventsCompatAt, h.1, hpre], htail⟩
  | .run evKg :: restKg, tailKg, .run ev0 :: rest0, idsKg, ids0, h => by
    simp only [List.cons_append, checkEventsCompatAt, Bool.and_eq_true] at h
    obtain ⟨evs₁0, tail0, idsKg', ids0', heq, hpre, htail⟩ :=
      checkEventsCompatAt_split ks w restKg tailKg rest0 _ _ h.2
    exact ⟨.run ev0 :: evs₁0, tail0, idsKg', ids0', congrArg _ heq,
      by simp [checkEventsCompatAt, h.1, hpre], htail⟩
  | .env _ :: _, _, [], _, _, h | .env _ :: _, _, .run _ :: _, _, _, h
  | .run _ :: _, _, [], _, _, h | .run _ :: _, _, .env _ :: _, _, _, h => by
    simp [checkEventsCompatAt] at h

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
