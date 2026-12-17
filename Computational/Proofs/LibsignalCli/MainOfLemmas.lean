/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.Session.StatementSession
public import Computational.Proofs.LegacySpec.Composition.StatementModel
public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf
public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElfAnyKem
public import Computational.Proofs.LibsignalCli.StatementPqSecure -- proof-setup: allow-public-import
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import Computational.Proofs.SpecLemmas.Pqxdh.Security.HeadlineDelta
import Computational.Proofs.LibsignalCli.Oom.PatchRun
import Computational.Proofs.LibsignalCli.Oom.Transfer
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256
import VCVio.EvalDist.Monad.Basic

/-!
# KEM-Generic CLI Security from Lemmas 1–4 and Halted-Game Composition

**Checked by Lean.** Combines PQXDH key-indistinguishability (`L1`), session and model security
(`L2`, `L3`) with the halted-game composition interface `CliHaltedBoundProp`, and whole-process CLI
functional correctness up to `SampleNTT` seed divergence (`L4`, DEV-CLI22) to derive
`CliPqxdhBinaryCorrectAndSecureAnyKem bytes` (`main_of_lemmas`). No proof of `L1`–`L4` lies
in this file's transitive import closure.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.LibsignalCli.MainOfLemmas

open scoped ENNReal BigOperators
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey ShaCompress)
open CryptoGames.Ratchet.LibsignalInst (X25519RealizesDh dummyKey)
open CryptoVerification.E2E (CliAdapterCostBounded CliGameAdversary
  CliGameAdversaryPerInstanceBounded CliKemFailProb CliPqxdhAdvantage CliPqxdhExcusedAbort
  CliPqxdhFlagProb CliToModelAdapterProg CompositionCostedReductionFamily
  CompositionCostedReductionFamilyBounded DhKerUniform LibsignalCliPqSecure
  MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds ModelSecure PEParams SessionCostedReductionFamily
  SessionCostedReductionFamilyBounded SessionSecure UnreachedPqxdhPrimitives
  bhPrefixFullBoundMixV1With cliCoinsTape? cliGameAdversaryReassoc cliPqxdhExpFlagged
  keyIndReductionBudget modelPrims stageOneAsProbComp withExcusedAbortTerm)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.SignalSession (CliPqxdhBinaryCorrect
  CliReachesSampleNttStuck CliRun CliSpecPqxdh CliSpecPqxdhOrExcusedAbort cliRun realPEParams)
open Computational.Proofs.LibsignalCli.Oom.PatchRun (cliSpecPq_patchRun patchRun patchRun_eq_of_not)
open Computational.Proofs.LibsignalCli.Oom.Transfer (cliPqAdvantage_le_add_kemFail
  cliPqAdvantage_le_add_kemFail_and_badProb)

/-! ## Halted-game CLI composition interface -/

/-- Costed-reduction boundedness predicate for `(L_cli, D, reds)` in `CliHaltedBoundProp`. -/
abbrev CliHaltedRedsBounded {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (L_cli : ∀ (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
        CliToModelAdapterProg S ℓ decT encT)
    (D : SessionCostedReductionFamily Pt ℓ)
    (reds : ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
        CompositionCostedReductionFamily S ℓ P C K qep decT encT) : Prop :=
  SessionCostedReductionFamilyBounded ℓ D ∧
  ((∀ (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
      (b : SignalPqxdh.QueryBudget) (qStart qDR : ℕ),
      CliAdapterCostBounded decT encT b qStart qDR (L_cli decT encT)) ∧
   (∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
      (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
      CompositionCostedReductionFamilyBounded P C K qep decT encT (reds P C K qep decT encT)))

/-- Witness-explicit body of `CliHaltedBoundProp` at `(L_cli, D, reds)`. -/
abbrev CliHaltedBoundAt {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (L_cli : ∀ (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
        CliToModelAdapterProg S ℓ decT encT)
    (D : SessionCostedReductionFamily Pt ℓ)
    (reds : ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
        CompositionCostedReductionFamily S ℓ P C K qep decT encT) : Prop :=
    CliHaltedRedsBounded S ℓ L_cli D reds ∧
    ∀ (run : CliRun) (X : UnreachedPqxdhPrimitives) (Wp : PEParams)
      (_hCli : CliSpecPqxdh run X Wp)
      (_hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds Wp.Q.K)
      (_hP : SignalPqxdh.CryptoWellFormedPrimitivesδ (modelPrims X Wp))
      (δ_kem : ℝ≥0∞) (_hKemBin : SignalPqxdh.KemDeltaCorrect (modelPrims X Wp) δ_kem)
      (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → CryptoVerification.E2E.Bytes) (encT : Pt → PublicKey)
      (decT : PublicKey → Option Pt) (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (_hDh : Dh.Commutes) (_hX : X25519RealizesDh Wp.C Dh encPt encT)
      (_hdec : ∀ T, decT (encT T) = some T)
      (_hdum : ∀ T, encT T ≠ dummyKey) (_hz : ∀ x, Dh.dh x 0 = 0)
      (_hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x) (_hkerAll : DhKerUniform Dh)
      (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) (δ : ℝ≥0∞)
      (_hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
      (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs),
      let P := modelPrims X Wp
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      let qInst := Finset.sup (Finset.range qStart) qs
      let qTot := b.q_total + qStart + qDR
      let B_A := (L_cli decT encT).eval (fun _ => cliGameAdversaryReassoc A) ()
      let Re := reds P Wp.C Wp.Q.K qep decT encT b qStart qDR qInst
      let b_ki := keyIndReductionBudget S qStart b
      let advK : SignalPqxdh.KeyIndAdversary S := ⟨Re.kindRed.eval (fun _ => B_A) ()⟩
      let prefixSum :=
        ∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
          bhPrefixFullBoundMixV1With S P ℓ D Wp.C Wp.Q.K
            Dh encPt encT decT qep qTot (qs k) δ k flip Re B_A
      SignalPqxdh.QueryBounded advK b_ki ∧
      (∀ k < qStart,
        ∀ o ∈ support (stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false)),
        ∀ flip,
        CryptoGames.SM.MakesAtMostQueries ((Re.prefixRed k).eval2 o.2 flip qTot false) (qs k)) ∧
      ∃ (exp_H : ProbComp Bool) (δ_extra : ℝ≥0∞),
        (∀ v : Bool,
          Pr{let z ← cliPqxdhExpFlagged S run X Wp ℓ qep decT encT A}[
            z.1 = v ∧ ¬ (Wp.Q.K.KemFailBad (z.2.filterMap cliCoinsTape?) = true)] ≤
              𝒟[exp_H] {v} + δ_extra) ∧
        𝒟[exp_H].boolBias + 2 * δ_extra ≤
          2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advK + prefixSum +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem

/-- Halted-game CLI composition interface packaging costed reductions `(L_cli, D, reds)` that bound
`cliPqxdhExpFlagged` away from `KemFailBad` via a halted experiment. -/
@[expose] def CliHaltedBoundProp {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) : Prop :=
  ∃ (L_cli : ∀ (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
        CliToModelAdapterProg S ℓ decT encT)
    (D : SessionCostedReductionFamily Pt ℓ)
    (reds : ∀ (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
        (decT : PublicKey → Option Pt) (encT : Pt → PublicKey),
        CompositionCostedReductionFamily S ℓ P C K qep decT encT),
    CliHaltedBoundAt S ℓ L_cli D reds

/-! ## Assembling `LibsignalCliPqSecure` -/

/-- Derives `LibsignalCliPqSecure S ℓ` from `PqxdhCorrectAndSecureδ` and `CliHaltedBoundProp`. -/
theorem libsignalCliPqSecure_of_halted
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (hL1 : SignalPqxdh.Security.PqxdhCorrectAndSecureδ)
    (hHalt : CliHaltedBoundProp (Pt := Pt) S ℓ) :
    LibsignalCliPqSecure (Pt := Pt) S ℓ := by
  rcases hL1.keyInd S with ⟨RK, hCostRK, hSimRK, hKiBound⟩
  rcases hHalt with ⟨L_cli, D, reds, ⟨hSlotD, hBounds⟩, hMainH⟩
  refine ⟨L_cli, RK, D, reds, hCostRK, hSimRK, hSlotD, hBounds, ?_⟩
  intro run X W hCli hK_tot hD hP δ_kem hKemBin Dh encPt encT decT qep hℓ hDh hX hdec
    hdum hz hkerAll b qStart qs hq32 δ hδ A hA P qDR qInst qTot B_A Re b_ki advK
  obtain ⟨hK, hQueries, ⟨exp_H, δ_extra, hPtwise, hBiasH⟩⟩ :=
    hMainH run X W hCli hK_tot hP δ_kem hKemBin Dh encPt encT decT qep hℓ hDh hX hdec
      hdum hz hD hkerAll b qStart qs hq32 δ hδ A hA
  refine ⟨hK, hQueries, ?_⟩
  intro prefixSum
  have hTrans :=
    cliPqAdvantage_le_add_kemFail S run X W ℓ qep decT encT A exp_H δ_extra hPtwise
  have hClause1 :
      CliPqxdhAdvantage S run X W ℓ qep decT encT A ≤
        2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advK + prefixSum +
          SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
          2 * CliKemFailProb S run X W ℓ qep decT encT A :=
    hTrans.trans (add_le_add hBiasH le_rfl)
  refine ⟨hClause1, fun ε_ro hRo => hClause1.trans ?_⟩
  have hGapLe :
      SignalPqxdh.KeyInd1KeyRealAdvantage S P advK ≤
        (let R := RK.eval
         let Ab : SignalPqxdh.BoundedAdv (SignalPqxdh.KeyIndAdversary S) b_ki := ⟨advK, hK⟩
         SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ S b_ki.q_on δ_kem
           (SignalPqxdh.GapSigEufCma P P.isValidDhTriple (R.sig _ Ab))
           (SignalPqxdh.KemShCr P (R.shcr _ Ab))
           (SignalPqxdh.GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdh _ Ab)) + ε_ro) :=
    le_trans hRo (add_le_add (hKiBound P hP δ_kem hKemBin b_ki ⟨advK, hK⟩) le_rfl)
  dsimp only [withExcusedAbortTerm]
  gcongr

/-! ## Binary security assembly -/

private abbrev CliPqxdhElfSecureLocal {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (S : SignalPqxdh.Setup) (ℓ : ℕ) (elf : ElfImage) : Prop :=
  CryptoVerification.E2E.CliPqxdhSecurityForAbstract (Pt := Pt) S ℓ fun Bound =>
    ∀ (X : UnreachedPqxdhPrimitives),
      Bound (cliRun elf) X realPEParams
        (some (CliReachesSampleNttStuck elf))

abbrev CliPqxdhBinaryCorrectAndSecureAnyKem (bytes : List (BitVec 8)) : Prop :=
  CryptoVerification.LibsignalCli.CliPqxdhBinaryCorrectAndSecureAnyKem bytes

private theorem libsignalCliPqElfSecure_of_halted
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {elf : ElfImage}
    (S : SignalPqxdh.Setup) (ℓ : ℕ)
    (hL1 : SignalPqxdh.Security.PqxdhCorrectAndSecureδ)
    (hHalt : CliHaltedBoundProp (Pt := Pt) S ℓ)
    (hSpec : ∀ (X : UnreachedPqxdhPrimitives),
      CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams) :
    CliPqxdhElfSecureLocal (Pt := Pt) S ℓ elf := by
  rcases hL1.keyInd S with ⟨RK, hCostRK, hSimRK, hKiBound⟩
  rcases hHalt with ⟨L_cli, D, reds, ⟨hSlotD, hBounds⟩, hMainH⟩
  refine ⟨L_cli, RK, D, reds, hCostRK, hSimRK, hSlotD, hBounds, ?_⟩
  intro X hP δ_kem hKemBin Dh encPt encT decT qep hℓ hDh hX hdec
    hdum hz hkerAll b qStart qs hq32 δ hδ A hA P qDR qInst qTot B_A Re b_ki advK
  let run := cliRun elf
  let Wp : PEParams := realPEParams
  let exc := CliReachesSampleNttStuck elf
  let run₀ := patchRun exc run X Wp
  have hCli₀ : CliSpecPqxdh run₀ X Wp := cliSpecPq_patchRun (hSpec X)
  have hK_tot : MlKemEncaps1SucceedsOn64ByteHeaderAndSeeds Wp.Q.K :=
    Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses.encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental
      rfl
  have hD : ∀ k x, Wp.C.D k (Wp.C.E k x) = x :=
    LibsignalBinary.UntrustedSpecs.Crypto.Aes256.aes256Dec_aes256Enc
  obtain ⟨hK, hQueries, ⟨exp_H, δ_extra, hPtwise, hBiasH⟩⟩ :=
    hMainH run₀ X Wp hCli₀ hK_tot hP δ_kem hKemBin Dh encPt encT decT qep hℓ hDh hX hdec
      hdum hz hD hkerAll b qStart qs hq32 δ hδ A hA
  refine ⟨hK, hQueries, ?_⟩
  intro prefixSum
  have hTrans :=
    cliPqAdvantage_le_add_kemFail_and_badProb S (run := run) (run₀ := run₀) X Wp ℓ qep
      decT encT A exp_H δ_extra
      (bad := CliPqxdhExcusedAbort exc run Wp)
      (fun i hi => (patchRun_eq_of_not (run := run) (X := X) hi).symm)
      hPtwise
  have hClause1 :
      CliPqxdhAdvantage S run X Wp ℓ qep decT encT A ≤
        withExcusedAbortTerm S run X Wp ℓ qep decT encT A (some exc)
          (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advK + prefixSum +
            SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
            2 * CliKemFailProb S run X Wp ℓ qep decT encT A) :=
    hTrans.trans (add_le_add (add_le_add hBiasH le_rfl) le_rfl)
  refine ⟨hClause1, fun ε_ro hRo => hClause1.trans ?_⟩
  have hGapLe :
      SignalPqxdh.KeyInd1KeyRealAdvantage S P advK ≤
        (let R := RK.eval
         let Ab : SignalPqxdh.BoundedAdv (SignalPqxdh.KeyIndAdversary S) b_ki := ⟨advK, hK⟩
         SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ S b_ki.q_on δ_kem
           (SignalPqxdh.GapSigEufCma P P.isValidDhTriple (R.sig _ Ab))
           (SignalPqxdh.KemShCr P (R.shcr _ Ab))
           (SignalPqxdh.GapDhWithSign P P.isValidDhTriple P.pow8 (R.gdh _ Ab)) + ε_ro) :=
    le_trans hRo (add_le_add (hKiBound P hP δ_kem hKemBin b_ki ⟨advK, hK⟩) le_rfl)
  dsimp only [withExcusedAbortTerm]
  gcongr

/-- Derives `CliPqxdhBinaryCorrectAndSecureAnyKem bytes` from Lemmas 1–4 and `CliHaltedBoundProp`. -/
theorem main_of_lemmas {bytes : List (BitVec 8)}
    (hL1 : SignalPqxdh.Security.PqxdhCorrectAndSecureδ)
    (_hL2 : ∀ {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (ℓ : ℕ),
      SessionSecure (Pt := Pt) ℓ)
    (_hL3 : ∀ {Pt : Type} (S : SignalPqxdh.Setup) (ℓ : ℕ),
      ModelSecure (Pt := Pt) S ℓ)
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hHalt : ∀ {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
      (S : SignalPqxdh.Setup) (ℓ : ℕ), CliHaltedBoundProp (Pt := Pt) S ℓ) :
    CliPqxdhBinaryCorrectAndSecureAnyKem bytes := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, ?_⟩
  intro S ℓ
  exact Computational.Proofs.LibsignalCli.ConcreteX25519Prims.cliPqxdhElfSecureAnyKem_of_abstract
    S ℓ elf
    (libsignalCliPqElfSecure_of_halted (Pt := CryptoGames.RFC7748.X25519Pt) S ℓ hL1 (hHalt S ℓ)
      (fun X => (hElfBin X).1))

end Computational.Proofs.LibsignalCli.MainOfLemmas
