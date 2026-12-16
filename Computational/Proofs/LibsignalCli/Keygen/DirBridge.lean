/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Game.StatementPqKeygen
public import Computational.Specifications.LibsignalCli.KeygenBudgets
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
-- proof-setup: allow-public-import (BhG, kemFailCoreTracker in CliHaltedPointwiseCoupledKeygen)
public import Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh
-- proof-setup: allow-public-import (bhE2EExpWithKiSessionTracked in CliHaltedPointwiseCoupledKeygen)
public import Computational.Proofs.LibsignalCli.MainHaltedPrefixCore
-- proof-setup: allow-public-import (cliDslBA_hop1Keygen in exported theorem statement)
public import Computational.Proofs.LibsignalCli.Keygen.Hop1FixA
-- proof-setup: allow-public-import (re-export CliSpecDirReadEquivTotal from DirBridgeBase)
public import Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopA3
import Computational.Proofs.LibsignalCli.Keygen.DirBridgeHopB
import Computational.Proofs.LibsignalCli.CliKemFailCoupling
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.HeadlinePqCliClosed
import Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.LibsignalCli.Oom.Faithful
import Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.EvalDist.Measure

/-!
# Directory-Opaque `keygen` CLI Game to `BhG` Pointwise Coupling

Bridges the total patched directory-opaque game `cliPqxdhExpFlaggedWithKeygen` (running `keygen`,
verbatim `public/ → bundle/` copy, and `FsReadEquiv` `init`/`send`/`recv`) to
`bhE2EExpWithKiSessionTracked (kemFailCoreTracker ...) true ... (cliDslBA_hop1Keygen ...)` by
composing:
1. `TapeCoupling`: `452 + 352 * n` Fubini pushforward and RFC 7748 clamping invariance;
2. `KeygenPatchRun`: total `CliSpecPqxdh`, `CliSpecPqxdhKeygen`, and `CliSpecDirReadEquivTotal`;
3. `Hop1FixA`: 1-based ↔ 0-based `UInt32` bijection and uniform `randRegId` / field-5
   `PreKeySignalMessage` rewrite;
4. `CliPqRetainedDirEq` / `CliKemFailCoupling` session simulation, combining `DirBridgeHopA3`
   and `DirBridgeHopB`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.LibsignalCli.Keygen.DirBridge

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (
  CryptoWellFormedPrimitivesδ KemDeltaCorrect QueryBudget Setup pqxdhKeyIndImpl1KeyReal
)
open _root_.SignalPqxdh.Security (kemDecapsFailureTermActive)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.RFC7748 (X25519Pt x25519DecT x25519Dh x25519EncPt x25519EncT)
open _root_.CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.LibsignalSpqrV1 (coinBytes)
open CryptoVerification.E2E (
  CliGameAdversary CliGameAdversaryPerInstanceBounded CliHonestSendCoins CliPqxdhAdvantage
  CliPqxdhWithKeygenAdvantage L_bh MathPqxdhOracles PEParams PEParamsWithKeygen SetupMatchesKeygen
  bhE2EExpWithKi cliGameAdversaryReassoc cliPqAdapterBoundActiveProp_holds
  cliPqxdhExpFlaggedWithKeygen copyPublicBundle keygenDirLookup modelPrimsWithKeygen
)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.E2E.RAM (BhG)
open CryptoVerification.SignalSession (
  CliRun CliSpecPqxdh CliSpecPqxdhKeygen encodeKeygenOut encodeKeygenOutFor encodePublicDir
  keygenTapeLen pqKeygenModel publicIdentityKeyFile publicLastResortKyberPreKeyFile
  publicOneTimePreKeyFile publicRegistrationIdFile publicSignedPreKeyFile realPEParams
  realPEParamsWithKeygen
)
open Computational.Proofs.LibsignalCli.CliKemFailCoupling (
  cliE2EExpWithKiCoinLogged_fst cliPqxdhExpFlagged_sendTapes_eq_projCoinLogged
)
open Computational.Proofs.LibsignalCli.CliKemFailCouplingDefs (
  cliE2EExpWithKiCoinLogged cliPqExpProjCoinLogged sendTapesOfInputs
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519DecT_x25519EncT x25519Dh_commutes x25519Dh_zero x25519EncT_ne_dummyKey
  x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.HonestCoinsMultiSessionBound (
  boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta
)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (kemFailCoreTracker)
open Computational.Proofs.LibsignalCli.MainHaltedPrefixCore (bhE2EExpWithKiSessionTracked)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses (
  encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
)
open Computational.Proofs.LibsignalCli.Oom.Faithful (cli_pq_exp_b_faithful_proof)
open Computational.Proofs.LibsignalCli.Oom.KeygenPatchRun (cliPqxdhExpFlaggedWithKeygen_faithful)
open Computational.Proofs.LibsignalCli.Keygen.Hop1FixA (
  cliDslBA_hop1Keygen cliDslBA_hop1Keygen_perInstanceQueryBounds
  targetHonestSendCoins_cliDslBA_hop1Keygen
)
open Computational.Proofs.LibsignalCli.Keygen.DirBridgeBase (
  wkgAdv wkgAdv_perInstanceBounded
)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)

/-! ## 1. Total `FsReadEquiv` specification and honest-send-coin advantage coupling seam -/

/-- Total `FsReadEquiv` preservation satisfied by `patchRunWithKeygen`, scoped to the exact
5-clause domain of `CliSpecPqxdh` (definitionally matching `KeygenPatchRun.CliPqxdhSpecInputs`). -/
abbrev CliSpecDirReadEquivTotal (run₀ : CliRun) (W : PEParams) : Prop :=
  DirBridgeBase.CliSpecDirReadEquivTotal run₀ W

/-- Honest-send-coin advantage coupling between `cliPqExpWithKeygen` under any total patched
runner `run₀` and `bhE2EExpWithKiSessionTracked` over target `BhG S ℓ` adversary `B_A`. -/
@[expose] def CliHaltedPointwiseCoupledKeygen (S : Setup) (ℓ : ℕ)
    (M : MathPqxdhOracles) (W : PEParamsWithKeygen) (qep : ℕ)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (B_A : OracleComp (unifSpec + BhG S ℓ) Bool) : Prop :=
  let X := W.toUnreachedPrims M
  let P := modelPrimsWithKeygen M W
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  ∀ (run₀ : CliRun),
    CliSpecPqxdh run₀ X W.base →
    CliSpecPqxdhKeygen run₀ W.base →
    CliSpecDirReadEquivTotal run₀ W.base →
    ∀ (δ_kem : ℝ≥0∞), KemDeltaCorrect P δ_kem →
    ∀ (δ_spqr : ℝ≥0∞), W.base.Q.K.CorrectWith δ_spqr →
      CliPqxdhWithKeygenAdvantage S run₀ M W ℓ qep x25519DecT x25519EncT A ≤
        𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker W.base.C.F W.base.Q.K)
          true S P (pqxdhKeyIndImpl1KeyReal S P) W.base.C W.base.Q.K qep
          x25519DecT x25519EncT B_A].boolBias +
        2 * kemDecapsFailureTermActive S b.q_on δ_kem +
        2 * (qDR : ℝ≥0∞) * δ_spqr

/-! ## 2. Directory-equivalence and coupling theorems -/

private theorem keygenDirLookup_isSome_of_mem {dir : List (String × List (BitVec 8))}
    {p : String} {bs : List (BitVec 8)} (h : (p, bs) ∈ dir) :
    (keygenDirLookup dir p).isSome = true := by
  unfold keygenDirLookup
  rw [Option.isSome_map, List.find?_isSome]
  exact ⟨(p, bs), List.mem_reverse.mpr h, beq_self_eq_true p⟩

/-- Verbatim `copyPublicBundle` on a `pqKeygenModel` output succeeds for `opkId? = none` and for
every `1 ≤ id ≤ n`. -/
theorem copyPublicBundle_pqKeygenModel_isSome (P : Party) (n : Nat) (hn : n ≤ 100)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) (opkId? : Option UInt32)
    (hopk : ∀ id, opkId? = some id → 1 ≤ id.toNat ∧ id.toNat ≤ n) :
    let (st, pub) := pqKeygenModel realPEParams realXeddsaSignVec P n t
    (copyPublicBundle (encodeKeygenOut realPEParams st pub t.toList) opkId?).isSome = true := by
  let _ := hn
  dsimp only
  set dir := encodeKeygenOut realPEParams (pqKeygenModel realPEParams realXeddsaSignVec P n t).1
    (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 t.toList
  have hPubSub : ∀ e, e ∈ encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 →
      e ∈ dir := by
    intro e he
    simp only [dir, encodeKeygenOut, encodeKeygenOutFor, List.mem_append]
    exact Or.inr he
  have hIk : (keygenDirLookup dir publicIdentityKeyFile).isSome = true :=
    keygenDirLookup_isSome_of_mem (bs := (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.identityKey)
      (hPubSub _ (by simp [encodePublicDir]))
  have hReg : (keygenDirLookup dir publicRegistrationIdFile).isSome = true :=
    keygenDirLookup_isSome_of_mem
      (bs := CryptoVerification.SignalSession.le32 (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.regId)
      (hPubSub _ (by simp [encodePublicDir]))
  have hSpk : (keygenDirLookup dir (publicSignedPreKeyFile 1#32)).isSome = true := by
    have h1 : (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.signedPreKey.1 = 1#32 := rfl
    refine keygenDirLookup_isSome_of_mem
      (bs := CryptoVerification.SignalSession.le32 1#32 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.signedPreKey.2.1 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.signedPreKey.2.2)
      (hPubSub _ ?_)
    simp [encodePublicDir, h1]
  have hKpk : (keygenDirLookup dir (publicLastResortKyberPreKeyFile 1#32)).isSome = true := by
    have h1 : (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.lastResort.1 = 1#32 := rfl
    refine keygenDirLookup_isSome_of_mem
      (bs := CryptoVerification.SignalSession.le32 1#32 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.lastResort.2.1 ++
        (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.lastResort.2.2)
      (hPubSub _ ?_)
    simp [encodePublicDir, h1]
  obtain ⟨ik, hik⟩ := Option.isSome_iff_exists.mp hIk
  obtain ⟨reg, hreg⟩ := Option.isSome_iff_exists.mp hReg
  obtain ⟨spk, hspk⟩ := Option.isSome_iff_exists.mp hSpk
  obtain ⟨kpk, hkpk⟩ := Option.isSome_iff_exists.mp hKpk
  unfold copyPublicBundle
  rw [hik, hreg, hspk, hkpk]
  cases opkId? with
  | none => rfl
  | some id =>
      obtain ⟨h1, hle⟩ := hopk id rfl
      have hmemOpk : ∃ bs, (publicOneTimePreKeyFile id.toBitVec, bs) ∈
          encodePublicDir (pqKeygenModel realPEParams realXeddsaSignVec P n t).2 := by
        have hkMem : id.toNat - 1 ∈ List.range n := List.mem_range.mpr (by omega)
        have hbv : BitVec.ofNat 32 (id.toNat - 1 + 1) = id.toBitVec := by
          rw [Nat.sub_add_cancel h1]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
          exact Nat.mod_eq_of_lt (by omega)
        have h1mem : ∃ pk, (id.toBitVec, pk) ∈
            (pqKeygenModel realPEParams realXeddsaSignVec P n t).2.oneTime := by
          unfold pqKeygenModel
          dsimp only
          rw [List.map_map]
          have hmem := List.mem_map_of_mem
            (f := (fun (x : BitVec 32 × List.Vector (BitVec 8) 32 × List (BitVec 8) ×
                BitVec 32 × CryptoVerification.SignalSession.PqKyberKey) => (x.1, x.2.2.1)) ∘
              (fun k =>
                let sliceVec (off len : Nat) : List.Vector (BitVec 8) len :=
                  CryptoGames.MLKEM.toByteVec len ((t.toList.drop off).take len)
                let idPriv := CryptoGames.Ratchet.clampScalar (sliceVec 0 32)
                let off := 452 + 352 * k
                let opkId := BitVec.ofNat 32 (k + 1)
                let opkPriv := CryptoGames.Ratchet.clampScalar (sliceVec off 32)
                let opkPub := CryptoVerification.E2E.djbKey
                  (CryptoVerification.E2E.keyPairOf realPEParams.C opkPriv).publicKey.bytes
                let kotId := BitVec.ofNat 32 (k + 2)
                let (kotPkRaw, kotSkRaw) :=
                  CryptoGames.MLKEM.kyber1024KeyPair
                    (CryptoVerification.SignalSession.stride4Bytes64 t.toList (off + 32)).toList
                let kotPub := CryptoGames.MLKEM.toByteVec 1568 kotPkRaw
                let kotSec := CryptoGames.MLKEM.toByteVec 3168 kotSkRaw
                let kotSig := realXeddsaSignVec idPriv (CryptoVerification.E2E.kyberKey kotPub)
                  (sliceVec (off + 288) 64)
                (opkId, opkPriv, opkPub, kotId,
                  (⟨kotPub, kotSec, kotSig, 0#64⟩ : CryptoVerification.SignalSession.PqKyberKey))))
            hkMem
          dsimp only [Function.comp_apply] at hmem
          rw [hbv] at hmem
          exact ⟨_, hmem⟩
        rcases h1mem with ⟨pk, hpk⟩
        refine ⟨CryptoVerification.SignalSession.le32 id.toBitVec ++ pk, ?_⟩
        unfold encodePublicDir
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨(id.toBitVec, pk), hpk, rfl⟩))
      obtain ⟨bs, hbs⟩ := hmemOpk
      have hOpk := keygenDirLookup_isSome_of_mem (hPubSub _ hbs)
      obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hOpk
      simp [hf]

/-! ## 3. Top-level Hops A & B and outer coupling assembly -/

/-- Hop A: directory-opaque `cliPqxdhExpFlaggedWithKeygen` under `A` has the exact same
`(Bool, 64-byte send tapes)` distribution as `cliPqExpProjCoinLogged` under `wkgAdv S ℓ qStart A`. -/
private theorem hopA_keygen_to_projCoinLogged (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (run₀ : CliRun)
    (hSpec : CliSpecPqxdh run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles) realPEParams)
    (hKg : CliSpecPqxdhKeygen run₀ realPEParams)
    (hDir : CliSpecDirReadEquivTotal run₀ realPEParams)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    (Prod.map id sendTapesOfInputs <$>
        cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A) =ᵈ
      (Prod.map id (List.map coinBytes) <$>
        cliPqExpProjCoinLogged S run₀ (realPEParamsWithKeygen.toUnreachedPrims realMathOracles)
          realPEParams ℓ qep x25519DecT x25519EncT (wkgAdv S ℓ qStart A)) :=
  DirBridgeHopA3.hopA_keygen_to_projCoinLogged S ℓ hSetup hP qep hℓ b qStart qs
    run₀ hSpec hKg hDir A hA

/-- Hop B: running `L_bh` on `wkgAdv S ℓ qStart A` inside `cliE2EExpWithKiCoinLogged` has the exact
same distribution as running `cliDslBA_hop1Keygen S ℓ b qStart A`. -/
private theorem hopB_Lbh_wkg_eq_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs) :
    let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
    (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        ((L_bh (S := S) (ℓ := ℓ) (PQC := BitVec 512) x25519DecT x25519EncT).eval
          (fun _ => cliGameAdversaryReassoc (wkgAdv S ℓ qStart A)) ())) =ᵈ
      (cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
        realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
        (cliDslBA_hop1Keygen S ℓ b qStart A)) :=
  DirBridgeHopB.hopB_Lbh_wkg_eq_hop1Keygen S ℓ hSetup hP qep hℓ b qStart qs A hA

/-- Main coupling theorem: `cliDslBA_hop1Keygen S ℓ b qStart A` satisfies
`CliHaltedPointwiseCoupledKeygen` for every `SetupMatchesKeygen S` and honest-send-coin bounded
adversary `A`. -/
theorem cliHaltedPointwiseCoupledKeygen_cliDslBA_hop1Keygen (S : Setup) (ℓ : ℕ)
    (hSetup : SetupMatchesKeygen S)
    (hP : CryptoWellFormedPrimitivesδ
      (modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen))
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512))
    (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hCoins : CliHonestSendCoins A) :
    CliHaltedPointwiseCoupledKeygen S ℓ realMathOracles realPEParamsWithKeygen qep b qStart qs A
      (cliDslBA_hop1Keygen S ℓ b qStart A) := by
  intro run₀ hSpec hKg hDir δ_kem hKemBin δ_spqr hSpqrKem
  let X := realPEParamsWithKeygen.toUnreachedPrims realMathOracles
  let P := modelPrimsWithKeygen realMathOracles realPEParamsWithKeygen
  let A_wkg := wkgAdv S ℓ qStart A
  let B_A := cliDslBA_hop1Keygen S ℓ b qStart A
  have hA_wkg : CliGameAdversaryPerInstanceBounded A_wkg b qStart qs :=
    wkgAdv_perInstanceBounded hA
  have hB_qb := cliDslBA_hop1Keygen_perInstanceQueryBounds S ℓ A b qStart qs hA
  have hB_hc := targetHonestSendCoins_cliDslBA_hop1Keygen S ℓ b qStart A hCoins
  have hK_tot :=
    encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      (K := realPEParams.Q.K) rfl
  have hD : ∀ k x, realPEParams.C.D k (realPEParams.C.E k x) = x :=
    aes256Dec_aes256Enc
  have hInjEncT : Function.Injective x25519EncT := fun x y hxy =>
    Option.some.inj ((x25519DecT_x25519EncT x).symm.trans (hxy ▸ x25519DecT_x25519EncT y))
  have hHopA := hopA_keygen_to_projCoinLogged S ℓ hSetup hP qep hℓ b qStart qs
    run₀ hSpec hKg hDir A hA
  have hFlagEq :
      Prod.map id sendTapesOfInputs <$>
          CryptoVerification.E2E.cliPqxdhExpFlagged S run₀ X realPEParams ℓ qep
            x25519DecT x25519EncT A_wkg =
        Prod.map id (List.map coinBytes) <$>
          cliPqExpProjCoinLogged S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg :=
    cliPqxdhExpFlagged_sendTapes_eq_projCoinLogged S run₀ X realPEParams ℓ qep
      x25519DecT x25519EncT A_wkg hSpec hℓ
  have hAdvEq :
      CliPqxdhWithKeygenAdvantage S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
          x25519DecT x25519EncT A =
        CliPqxdhAdvantage S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg := by
    unfold CliPqxdhWithKeygenAdvantage CliPqxdhAdvantage
    rw [← cliPqxdhExpFlaggedWithKeygen_faithful S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
      x25519DecT x25519EncT A,
      ← cli_pq_exp_b_faithful_proof S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg]
    have hFst :
        (Prod.fst <$>
          cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
            x25519DecT x25519EncT A) =ᵈ
          (Prod.fst <$>
            CryptoVerification.E2E.cliPqxdhExpFlagged S run₀ X realPEParams ℓ qep
              x25519DecT x25519EncT A_wkg) := by
      have h1 :
          (Prod.fst <$> (Prod.map id sendTapesOfInputs <$>
            cliPqxdhExpFlaggedWithKeygen S run₀ realMathOracles realPEParamsWithKeygen ℓ qep
              x25519DecT x25519EncT A)) =ᵈ
            (Prod.fst <$> (Prod.map id (List.map coinBytes) <$>
              cliPqExpProjCoinLogged S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg)) :=
        hHopA.map Prod.fst
      rw [← hFlagEq] at h1
      simpa [Functor.map_map, Function.comp_def, Prod.map] using h1
    exact congrArg MeasureTheory.Measure.boolBias hFst.evalDist_eq
  have hAdap :=
    cliPqAdapterBoundActiveProp_holds (Pt := X25519Pt) S ℓ run₀ X realPEParams hSpec hK_tot hP
      δ_kem hKemBin x25519Dh x25519EncPt x25519EncT x25519DecT qep hℓ
      x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT hInjEncT
      x25519EncT_ne_dummyKey x25519Dh_zero hD b qStart qs hq32 A_wkg hA_wkg
  change CliPqxdhAdvantage S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg ≤
      𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
          x25519DecT x25519EncT
          ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())].boolBias +
        2 * kemDecapsFailureTermActive S b.q_on δ_kem at hAdap
  have hHopB := hopB_Lbh_wkg_eq_hop1Keygen S ℓ hSetup hP qep hℓ b qStart qs A hA
  have hModelEq :
      𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
          x25519DecT x25519EncT
          ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())].boolBias =
        𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
            x25519DecT x25519EncT B_A].boolBias := by
    have hFst :
        (Prod.fst <$> cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT
            ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())) =ᵈ
          (Prod.fst <$> cliE2EExpWithKiCoinLogged true S P (pqxdhKeyIndImpl1KeyReal S P)
            realPEParams.C realPEParams.Q.K ℓ qep x25519DecT x25519EncT B_A) :=
      hHopB.map Prod.fst
    rw [cliE2EExpWithKiCoinLogged_fst, cliE2EExpWithKiCoinLogged_fst] at hFst
    exact congrArg MeasureTheory.Measure.boolBias hFst.evalDist_eq
  have hSpqrStep :=
    boolBias_bhE2EExpWithKi_le_sessionTracked_add_two_mul_qDR_mul_delta true S P
      (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K hK_tot.1 hSpqrKem qep
      x25519DecT x25519EncT B_A hB_qb.2.2.2.2.2.2.2.1 hB_hc
  rw [← mul_assoc] at hSpqrStep
  have hbase : realPEParamsWithKeygen.base = realPEParams := rfl
  simp only [hbase]
  rw [hAdvEq]
  calc CliPqxdhAdvantage S run₀ X realPEParams ℓ qep x25519DecT x25519EncT A_wkg
      ≤ 𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
            x25519DecT x25519EncT
            ((L_bh x25519DecT x25519EncT).eval (fun _ => cliGameAdversaryReassoc A_wkg) ())].boolBias +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem := hAdap
    _ = 𝒟[bhE2EExpWithKi true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K ℓ qep
            x25519DecT x25519EncT B_A].boolBias +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem := by rw [hModelEq]
    _ ≤ (𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
            true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT B_A].boolBias +
          2 * ((∑ k ∈ Finset.range qStart, qs k : ℕ) : ℝ≥0∞) * δ_spqr) +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem := add_le_add hSpqrStep le_rfl
    _ = 𝒟[bhE2EExpWithKiSessionTracked (kemFailCoreTracker realPEParams.C.F realPEParams.Q.K)
            true S P (pqxdhKeyIndImpl1KeyReal S P) realPEParams.C realPEParams.Q.K qep
            x25519DecT x25519EncT B_A].boolBias +
          2 * kemDecapsFailureTermActive S b.q_on δ_kem +
          2 * ((∑ k ∈ Finset.range qStart, qs k : ℕ) : ℝ≥0∞) * δ_spqr := by ac_rfl

end Computational.Proofs.LibsignalCli.Keygen.DirBridge
