/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Cli.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Link -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.Assembly -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.ClassesInst -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.MainHaltedDefs -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
import Computational.Proofs.Kyber1024Delta.HeadlineProof
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.MainHaltedAdapterBound
import Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
import LibsignalBinary.UntrustedSpecs.Crypto.Aes256

/-!
# Decomposition and closure of the word-RAM CLI link obligations (`LinkDecomp`)
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal MeasureTheory
open OracleComp OracleSpec
open Arm64.Process (ElfImage)
open MainSecurity (BitCodec Fits OracleRAMTransducer RAMWordWindow RAMWidthOK)
open MainSecurity.RAMBound (AllGameQueriesFit ramWireMax)
open CryptoGames.CKA (DHFun)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey)
open CryptoGames.MLKEM (kyber1024KemKeyGen)
open CryptoGames.Ratchet.LibsignalInst (lWire)
open CryptoGames.SM (MakesAtMostQueries)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KemDeltaCorrect KeyInd1KeyRealAdvantage
  Primitives QueryBounded QueryBudget Setup SetupFits32 WellFormedPrimitivesδ kyberPkLen
  sampleKemKeyGen)
open _root_.SignalPqxdh.Security.RAM (PqxdhKeyIndRAMδ pqxdhRAMTime)
open CryptoVerification.LibsignalCli (CliPqxdhBinaryCorrectAndSecureAnyKemRAM
  CliPqxdhBinaryCorrectAndSecureRAM)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.SignalSession (realPEParams CliSpecPqxdhOrExcusedAbort
  CliReachesSampleNttStuck cliRun CliPqxdhBinaryCorrect)
open CryptoVerification.E2E (Bytes SessAdv CliGameAdversary CliGameAdversaryPerInstanceBounded
  cliGameAdversaryReassoc stageOneAsProbComp UnreachedPqxdhPrimitives keyIndReductionBudget
  modelPrims realUnreachedPrims v1SessionRedsHaltedClamped bhAdapterCostBudget bhE2ECostBudget
  boolBias_gameRTrackHalted_session_le configRefuseEarlyBobCorr paramsIdsWithSpqr
  sessionSchemeFixedSpk withExcusedAbortTerm CliPqxdhAdvantage CliKemFailProb)
open CryptoVerification.E2E.RAM (BhG kindWireN kindAdv prefixStage1 prefixStage2 adapterRun
  cliPrims cliSessPrims CliRAMReds KeyIndRAMReds CliRAMRedsOK CliRAMWidthOK CliRAMConclusion
  CliAdapterRAMOK KeyIndRAMRedsOK SessionRAMFamily SessionRAMRedsOK ModelRAMFamily ModelRAMRedsOK
  adapterRAMTime adapterRAMTimeByKind modelRAMTime modelRAMTimeByKind sessionRAMTimeMax
  cliWireMin sessionMapsCaps_of_toMaps)

namespace Computational.Proofs.WordRAM.Form1.Cli.LinkDecomp

open Computational.Proofs.WordRAM.Form1.Cli.Assembly (KeyIndRAMBody cliAdvK cliBA cliPrefixTerm
  cliStage1 cliStage2 withExcusedAbortTerm_mono)
open Computational.Proofs.WordRAM.Form1.Cli.ClampOutBh (cliDslRawClause1_elf_of_BA)
open Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit (allGameQueriesFit_kindAdv)
open Computational.Proofs.WordRAM.Form1.Cli.Link (cliDslBA cliDslRe cliDslAdvK)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps sessionAdvantageBound_eq_G)
open Computational.Proofs.WordRAM.Session.MapsCongr (Classes SessAgreeW SessCongrW SessPres WFits
  sessionAdvantageBoundG_congrW wireGameFit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (KeyIndRAMHyps)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AssemblyKind (pqxdhKeyIndRAMδ_of_kindHyps)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs
  (pqxdhKeyInd1KeyKindCostedSims)
open Computational.Proofs.Kyber1024Delta.HeadlineProof (kyber1024_kem_delta_correct_proof)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims
  (cryptoWellFormedPrimitivesδ_realUnreachedPrims)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (x25519DecT_x25519EncT
  x25519Dh_commutes x25519RealizesDh_realCrypto x25519EncT_ne_dummyKey x25519Dh_zero
  x25519Dh_kerUniform x25519Dh_base_fiber_prob_le)
open Computational.Proofs.LibsignalCli.MainHaltedDefs (TargetAdvPerInstanceBounded)
open Computational.Proofs.LibsignalCli.MainHaltedAdapterBound (cliHaltedAdapterCoupling_tblAtomic)
open Computational.Proofs.LibsignalCli.MlKemHeadlineWitnesses
  (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental)
open Computational.Proofs.SpecLemmas.Session.KemFailTrackBridge (gameRTrackHalted
  sampledSessionPqrOf)
open LibsignalBinary.UntrustedSpecs.Crypto.Aes256 (aes256Dec_aes256Enc)

local notation "PrefGameW" ℓ:max qep:max o:max adv:max =>
  Prod.fst <$> gameRTrackHalted sampledSessionPqrOf
    (Crypto.F realPEParams.C) realPEParams.Q.K
    (sessionSchemeFixedSpk (paramsIdsWithSpqr realPEParams.C
      (spqrV1SessionUniformCoins (Crypto.F realPEParams.C) realPEParams.Q.K)
      o.1.1 o.1.2.1) ℓ o.1.2.2)
    3 qep (configRefuseEarlyBobCorr x25519DecT x25519EncT) adv

local notation "v1SessReds" ℓ:max idA:max idB:max qep:max q:max =>
  v1SessionRedsHaltedClamped (Pt := X25519Pt) ℓ realPEParams.C realPEParams.Q.K
    idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep q

local notation "qDRSum" qS:max qs:max => ∑ k ∈ Finset.range qS, qs k

@[expose] def CliRAMLinkAtW (S : Setup) (ℓ w n : ℕ) (R : CliRAMReds)
    (X : UnreachedPqxdhPrimitives) (qep : ℕ) (b : QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : Prop :=
  let P := modelPrims X realPEParams; let qTot := b.q_total + qStart + qDRSum qStart qs
  let Re := cliDslRe S ℓ X qep b qStart qs; let B_A := cliDslBA S ℓ A
  QueryBounded (cliAdvK S ℓ w n R P qep b qStart qs A) (keyIndReductionBudget S qStart b) ∧
  KeyInd1KeyRealAdvantage S P (cliDslAdvK S ℓ X qep b qStart qs A) ≤
    KeyInd1KeyRealAdvantage S P (cliAdvK S ℓ w n R P qep b qStart qs A) ∧
  (∀ k < qStart, ∀ flip : Bool,
    𝒟[stageOneAsProbComp ((Re.prefixRed k).eval1 (fun _ => B_A) () qTot false) >>=
      fun o => PrefGameW ℓ qep o ((Re.prefixRed k).eval2 o.2 flip qTot false)].boolBias ≤
      cliPrefixTerm S ℓ w R P qep b qStart qs A k flip) ∧
  ∀ k < qStart,
    ∀ o ∈ support (stageOneAsProbComp (cliStage1 S ℓ w R P qep b qStart qs A k)),
    ∀ flip, MakesAtMostQueries (cliStage2 S ℓ w R P qep b qStart qs k o.2 flip) (qs k)

private theorem cliRAMConclusion_elf_of_linkAtW (S : Setup) (ℓ w n : ℕ)
    (R : CliRAMReds) (elf : ElfImage) (X : UnreachedPqxdhPrimitives)
    (hSpec : CliSpecPqxdhOrExcusedAbort (CliReachesSampleNttStuck elf) (cliRun elf) X realPEParams)
    (hP : CryptoWellFormedPrimitivesδ (modelPrims X realPEParams))
    (δ_kem : ℝ≥0∞) (hKemBin : KemDeltaCorrect (modelPrims X realPEParams) δ_kem)
    (qep : ℕ) (hℓ : ℓ < 10 ^ 6) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
    (A : CliGameAdversary S ℓ (BitVec 512)) (hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
    (hLink : CliRAMLinkAtW S ℓ w n R X qep b qStart qs A)
    (hKI : KeyIndRAMBody S (keyIndReductionBudget S qStart b) w n (R.keyInd (keyIndReductionBudget S qStart b))) :
    CliRAMConclusion S ℓ w n R (cliRun elf) X (modelPrims X realPEParams)
      (some (CliReachesSampleNttStuck elf)) δ_kem qep b qStart qs A := by
  obtain ⟨hQB_ram, hKiLe, hPref, hQs⟩ := hLink
  have hB_qb := (cliHaltedAdapterCoupling_tblAtomic (Pt := X25519Pt) S ℓ).2.1 x25519DecT x25519EncT A b qStart qs hA
  obtain ⟨_, _, hClause1⟩ := cliDslRawClause1_elf_of_BA S ℓ elf X hSpec hP δ_kem hKemBin qep hℓ
    b qStart qs hq32 A hA (cliDslBA S ℓ A) hB_qb rfl
  let P := modelPrims X realPEParams
  have hFit : AllGameQueriesFit n (cliAdvK S ℓ w n R P qep b qStart qs A).run := allGameQueriesFit_kindAdv n _ _ _ _ _ _
  obtain ⟨hSig, hShcr, hGdh, hBound⟩ := hKI ⟨_, hQB_ram⟩ hFit
  have hC1 : CliPqxdhAdvantage S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      withExcusedAbortTerm S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A
        (some (CliReachesSampleNttStuck elf))
        (2 * KeyInd1KeyRealAdvantage S P (cliAdvK S ℓ w n R P qep b qStart qs A) +
          (∑ k ∈ Finset.range qStart, ⨆ flip : Bool, cliPrefixTerm S ℓ w R P qep b qStart qs A k flip) +
          SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
          2 * CliKemFailProb S (cliRun elf) X realPEParams ℓ qep x25519DecT x25519EncT A) := by
    refine hClause1.trans (withExcusedAbortTerm_mono _ _ _ _ _ _ _ _ _ _ ?_)
    refine add_le_add (add_le_add (add_le_add (by gcongr; exact hKiLe) ?_) le_rfl) le_rfl
    gcongr with k hk flip; exact hPref k (Finset.mem_range.mp hk) flip
  refine ⟨hQB_ram, hFit, hSig, hShcr, hGdh, hQs, hC1, fun ε_ro hRo => hC1.trans ?_⟩
  refine withExcusedAbortTerm_mono _ _ _ _ _ _ _ _ _ _
    (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  gcongr; exact le_trans hRo (add_le_add (hBound P hP δ_kem hKemBin) le_rfl)

private noncomputable def keyIndRedsOfPqxdh (S : Setup) (w n : ℕ)
    (hw : RAMWordWindow w) (hn₁ : cliWireMin ≤ n) (hn₂ : n ≤ ramWireMax)
    (hfits : SetupFits32 S) (hL1 : PqxdhKeyIndRAMδ S) (b : QueryBudget) : KeyIndRAMReds :=
  open Classical in
  if hW : RAMWidthOK w (2 * pqxdhRAMTime S b n) n then
    let ex := hL1 b w n hw hn₁ hn₂ hfits hW; let ex2 := Classical.choose_spec ex
    ⟨Classical.choose ex, Classical.choose ex2, Classical.choose (Classical.choose_spec ex2)⟩
  else ⟨⟨0, [], [], [], 0, 0, 0, []⟩, ⟨0, [], [], [], 0, 0, 0, []⟩,
        ⟨0, [], [], [], [], [], [], 0, 0, 0, 0, 0, 0, [], []⟩⟩

private theorem keyIndRedsOfPqxdh_ok_and_body (S : Setup) (w n : ℕ)
    (hw : RAMWordWindow w) (hn₁ : cliWireMin ≤ n) (hn₂ : n ≤ ramWireMax)
    (hfits : SetupFits32 S) (hL1 : PqxdhKeyIndRAMδ S) (b : QueryBudget)
    (hW : RAMWidthOK w (2 * pqxdhRAMTime S b n) n) :
    KeyIndRAMRedsOK S b w n (keyIndRedsOfPqxdh S w n hw hn₁ hn₂ hfits hL1 b) ∧
      KeyIndRAMBody S b w n (keyIndRedsOfPqxdh S w n hw hn₁ hn₂ hfits hL1 b) := by
  unfold keyIndRedsOfPqxdh; simp only [hW, ↓reduceDIte]
  obtain ⟨hSigOK, hGdhOK, hShcrOK, hBody⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hL1 b w n hw hn₁ hn₂ hfits hW)))
  exact ⟨⟨hSigOK, hGdhOK, hShcrOK⟩, hBody⟩

@[expose, reducible] def ShortAnsAt {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (ansBudget : spec.Domain → ℕ) (q : spec.Domain) (a : spec.Range q) : Prop :=
  (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
    (BitCodec.encode q).length + ansBudget q

@[expose] def bhTargetAnsBudget (S : Setup) (ℓ : ℕ) : (BhG S ℓ).Domain → ℕ
  | .inl _ => 2 ^ 17
  | .inr _ => 18 * ℓ + 2 ^ 28

@[expose] def specAnsPred {ι : Type} (spec : OracleSpec ι)
    (P : (q : spec.Domain) → spec.Range q → Prop) : OracleSpec ι :=
  fun q => { a : spec.Range q // P q a }

@[expose] def restrictAnsPred {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) :
    QueryImpl (unifSpec + spec) (OracleComp (unifSpec + specAnsPred spec P))
  | .inl u => query (spec := unifSpec + specAnsPred spec P) (.inl u)
  | .inr q => Subtype.val <$> (query (spec := unifSpec + specAnsPred spec P) (.inr q))

@[expose] def eqOnAnsPred {ι : Type} {spec : OracleSpec ι}
    (P : (q : spec.Domain) → spec.Range q → Prop) {α : Type}
    (oa₁ oa₂ : OracleComp (unifSpec + spec) α) : Prop :=
  simulateQ (restrictAnsPred (spec := spec) P) oa₁ = simulateQ (restrictAnsPred (spec := spec) P) oa₂

@[expose] def BhAnsWordWF (w : ℕ) (S : Setup) (ℓ : ℕ) :
    (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop
  | .inl (.inl _), _ => True
  | .inl (.inr _), r => ∀ (idx : ℕ), r = some idx → Fits w idx
  | .inr ⟨_, .inl (.inl (.inl _))⟩, _ => True
  | .inr ⟨_, .inl (.inl (.inr _))⟩, r | .inr ⟨_, .inl (.inr _)⟩, r =>
      ∀ (res : CryptoGames.SM.RecvResult (CryptoGames.CBC.Plain ℓ)), r = some res →
        match res with
        | .rejected => True
        | .accepted t i _ => t < 2 ^ 32 ∧ i < 2 ^ 33
  | .inr ⟨_, .inr _⟩, r =>
      ∀ (g : GhostState Bytes), r = some g →
        g.epoch < 2 ^ 32 ∧ g.chainEpochs.length < 2 ^ 32 ∧ ∀ e ∈ g.chainEpochs, e < 2 ^ 32

@[expose] def BhAnsWF (w : ℕ) (S : Setup) (ℓ : ℕ) :
    (q : (BhG S ℓ).Domain) → (BhG S ℓ).Range q → Prop :=
  fun q a => ShortAnsAt (BhG S ℓ) (bhTargetAnsBudget S ℓ) q a ∧ BhAnsWordWF w S ℓ q a

structure CliAdapterLink (S : Setup) (ℓ w n : ℕ)
    (L : QueryBudget → ℕ → ℕ → OracleRAMTransducer) : Prop where
  ok : ∀ (b : QueryBudget) (qStart qDR : ℕ),
    RAMWidthOK w (2 * (adapterRAMTime S ℓ b qStart qDR n + adapterRAMTimeByKind S ℓ b qStart qDR n))
      n → CliAdapterRAMOK S ℓ w n b qStart qDR (L b qStart qDR)
  sim : RAMWordWindow w → cliWireMin ≤ n → ℓ < 10 ^ 6 → SetupFits32 S →
    ∀ (P : Primitives), WellFormedPrimitivesδ P →
    ∀ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ),
      (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
      let qDR := ∑ k ∈ Finset.range qStart, qs k
      RAMWidthOK w
        (2 * (adapterRAMTime S ℓ b qStart qDR n + adapterRAMTimeByKind S ℓ b qStart qDR n)) n →
      ∀ (A : CliGameAdversary S ℓ (BitVec 512)),
        CliGameAdversaryPerInstanceBounded A b qStart qs →
        AllGameQueriesFit n (cliGameAdversaryReassoc A) →
        let B_A := adapterRun S ℓ (cliPrims ℓ P) w (b.q_total + qStart + qDR)
          (bhAdapterCostBudget S b qStart qDR ℓ) (L b qStart qDR)
          (fun _ => cliGameAdversaryReassoc A)
        TargetAdvPerInstanceBounded B_A b qStart qs ∧
          AllGameQueriesFit (n + 16) B_A ∧ eqOnAnsPred (BhAnsWF w S ℓ) B_A (cliDslBA S ℓ A)

local notation "SessT" D:max idA:max idB:max qep:max q:max =>
  D realPEParams.C realPEParams.Q.K idA idB x25519Dh x25519EncPt x25519EncT x25519DecT 0 qep q

structure CliSessionLink (S : Setup) (ℓ w n : ℕ)
    (WF : ℕ → ℕ → WFits X25519Pt ℓ) (D : SessionRAMFamily X25519Pt)
    (Kc : ℕ → ℕ → Classes X25519Pt ℓ) : Prop where
  ok : ∀ C K idA idB Dh encPt encT decT lam qep q, RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
    SessionRAMRedsOK X25519Pt ℓ w n qep q (D C K idA idB Dh encPt encT decT lam qep q)
  wire : ℓ < 10 ^ 6 → ∀ qep q t y, wireGameFit (lWire realPEParams.C protoSignalCodec ℓ) t y → (WF qep q).wire t y
  congr : ℓ < 10 ^ 6 → ∀ idA idB qep q, RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
    SessCongrW (WF qep q) (Kc qep q) qep q ((SessT D idA idB qep q).toMaps (Pt := X25519Pt) (ℓ := ℓ) (cliSessPrims ℓ) w q qep)
  agree : ℓ < 10 ^ 6 → ∀ idA idB qep q, RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n →
    SessAgreeW (WF qep q) (Kc qep q) qep q
      ((SessT D idA idB qep q).toMaps (Pt := X25519Pt) (ℓ := ℓ) (cliSessPrims ℓ) w q qep) (dslMaps q (v1SessReds ℓ idA idB qep q))
  pres : ∀ idA idB qep q, SessPres (Kc qep q) qep q (dslMaps q (v1SessReds ℓ idA idB qep q))
  refuse : ∀ qep q Y, (Kc qep q).sess Y → (Kc qep q).sess (CryptoVerification.E2E.RefuseB0.refuseCorrB0 Y)
  adv : ∀ qep q (Y : SessAdv ℓ), MakesAtMostQueries Y q → AllGameQueriesFit (n + 16) Y → (Kc qep q).sess Y

structure CliModelLink (S : Setup) (ℓ w n : ℕ) (M : Primitives → ℕ → ModelRAMFamily) : Prop where
  ok : ∀ P qep b qStart qs,
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
    ModelRAMRedsOK S ℓ X25519Pt qep w n b qStart qs (M P qep b qStart (qDRSum qStart qs) (Finset.sup (Finset.range qStart) qs))
  sim : RAMWordWindow w → cliWireMin ≤ n → SetupFits32 S →
    ∀ X qep, ℓ < 10 ^ 6 → let P := modelPrims X realPEParams
    WellFormedPrimitivesδ P → ∀ b qStart qs, (∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32) →
    RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n →
    ∀ (A : CliGameAdversary S ℓ (BitVec 512)), CliGameAdversaryPerInstanceBounded A b qStart qs →
    AllGameQueriesFit n (cliGameAdversaryReassoc A) → ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
    TargetAdvPerInstanceBounded B_A b qStart qs → AllGameQueriesFit (n + 16) B_A →
    eqOnAnsPred (BhAnsWF w S ℓ) B_A (cliDslBA S ℓ A) →
    let qDR := qDRSum qStart qs; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR; let c := bhE2ECostBudget S b qStart qDR qInst qep ℓ
    let MP := cliPrims ℓ P; let Re := M P qep b qStart qDR qInst
    QueryBounded (kindAdv MP w qTot c (kindWireN S ℓ X25519Pt n) Re.kindRed B_A) (keyIndReductionBudget S qStart b) ∧
      KeyInd1KeyRealAdvantage S P (kindAdv MP w qTot c (kindWireN S ℓ X25519Pt n) Re.kindRed B_A) =
        KeyInd1KeyRealAdvantage S P (cliDslAdvK S ℓ X qep b qStart qs A) ∧
      ∀ k < qStart,
        (∀ flip : Bool,
          𝒟[stageOneAsProbComp (prefixStage1 MP w qTot c (Re.prefixRed k) B_A) >>=
            fun o => PrefGameW ℓ qep o (prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip)].boolBias =
          𝒟[stageOneAsProbComp (((cliDslRe S ℓ X qep b qStart qs).prefixRed k).eval1 (fun _ => cliDslBA S ℓ A) () qTot false) >>=
            fun o => PrefGameW ℓ qep o (((cliDslRe S ℓ X qep b qStart qs).prefixRed k).eval2 o.2 flip qTot false)].boolBias) ∧
        ∀ o ∈ support (stageOneAsProbComp (prefixStage1 MP w qTot c (Re.prefixRed k) B_A)), ∀ flip,
          MakesAtMostQueries (prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip) (qs k) ∧
            AllGameQueriesFit (n + 16) (prefixStage2 MP w qTot c (Re.prefixRed k) o.2 flip)

@[expose] def CliRAMLinkW (S : Setup) (ℓ w n : ℕ) (R : CliRAMReds) : Prop :=
  (∀ (kemKeyGen : List UInt8 → List UInt8 × List UInt8) (qep : ℕ) (_hℓ : ℓ < 10 ^ 6)
      (_hKemValid : ∀ seed, (kemKeyGen seed).1.length = kyberPkLen ∧ (kemKeyGen seed).2.length = 3168)
      (_hKemColl : ∀ targetPk,
        𝒟[do let (pk, _) ← sampleKemKeyGen (modelPrims (realUnreachedPrims kemKeyGen) realPEParams)
             pure (pk == targetPk)] {true} ≤ 1 / (2 : ℝ≥0∞) ^ 255)
      (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
      (_hq32 : ∀ k < qStart, 2 * (qs k + 1) + 25002 < 2 ^ 32)
      (_hW : CliRAMWidthOK S ℓ qep w n b qStart qs) (A : CliGameAdversary S ℓ (BitVec 512))
      (_hA : CliGameAdversaryPerInstanceBounded A b qStart qs)
      (_hfit : AllGameQueriesFit n (cliGameAdversaryReassoc A)),
      CliRAMLinkAtW S ℓ w n R (realUnreachedPrims kemKeyGen) qep b qStart qs A) ∧
  ∀ b : QueryBudget, RAMWidthOK w (2 * pqxdhRAMTime S b n) n → KeyIndRAMBody S b w n (R.keyInd b)

private theorem cliRAMReds_of_components (S : Setup) (ℓ w n : ℕ)
    (hw : RAMWordWindow w) (hn₁ : cliWireMin ≤ n) (hn₂ : n ≤ ramWireMax)
    (hfits : SetupFits32 S) (hL1 : PqxdhKeyIndRAMδ S)
    {L : QueryBudget → ℕ → ℕ → OracleRAMTransducer} (hAdap : CliAdapterLink S ℓ w n L)
    {WF : ℕ → ℕ → WFits X25519Pt ℓ} {D : SessionRAMFamily X25519Pt}
    {Kc : ℕ → ℕ → Classes X25519Pt ℓ} (hSess : CliSessionLink S ℓ w n WF D Kc)
    {M : Primitives → ℕ → ModelRAMFamily} (hMod : CliModelLink S ℓ w n M) :
    ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R := by
  let R : CliRAMReds := ⟨L, keyIndRedsOfPqxdh S w n hw hn₁ hn₂ hfits hL1, D, M⟩
  refine ⟨R, ⟨hAdap.ok,
      fun b hW => (keyIndRedsOfPqxdh_ok_and_body S w n hw hn₁ hn₂ hfits hL1 b hW).1,
      fun C K idA idB Dh encPt encT decT lam qep q hW =>
        ⟨hSess.ok C K idA idB Dh encPt encT decT lam qep q hW, sessionMapsCaps_of_toMaps _ _ _ _ _⟩,
      hMod.ok⟩,
    ⟨?_, fun b hW => (keyIndRedsOfPqxdh_ok_and_body S w n hw hn₁ hn₂ hfits hL1 b hW).2⟩⟩
  intro kemKeyGen qep hℓ hKemValid hKemColl b qStart qs hq32 hW A hA hfit
  let X := realUnreachedPrims kemKeyGen; let P := modelPrims X realPEParams
  have hPwf := (cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid
    hKemColl).toWellFormedPrimitivesδ
  obtain ⟨hAdapTgt, hAdapFit, hAdapEq⟩ := hAdap.sim hw hn₁ hℓ hfits P hPwf b qStart qs hq32 hW.1 A
    hA hfit
  obtain ⟨hQB, hKind, hPref⟩ := hMod.sim hw hn₁ hfits X qep hℓ hPwf b qStart qs hq32 hW.2.1 A hA
    hfit (cliBA S ℓ w R P b qStart qs A) hAdapTgt hAdapFit hAdapEq
  refine ⟨hQB, le_of_eq hKind.symm, fun k hk flip => ?_, fun k hk o ho flip => ((hPref k hk).2 o ho flip).1⟩
  let oa_ram := stageOneAsProbComp (cliStage1 S ℓ w R P qep b qStart qs A k)
  rw [← (hPref k hk).1 flip]
  have hSessLe := boolBias_gameRTrackHalted_session_le (Pt := X25519Pt) ℓ realPEParams.C
    realPEParams.Q.K x25519Dh x25519EncPt x25519EncT x25519DecT
    (encaps1SucceedsOn64ByteHeaderAndSeeds_of_eq_mlkem768Incremental (K := realPEParams.Q.K) rfl).1
    aes256Dec_aes256Enc hℓ x25519Dh_commutes x25519RealizesDh_realCrypto x25519DecT_x25519EncT
    x25519EncT_ne_dummyKey x25519Dh_zero x25519Dh_kerUniform qep (qs k) (hq32 k hk) x25519Delta
    x25519Dh_base_fiber_prob_le oa_ram (fun o => o.1.1) (fun o => o.1.2.1) (fun o => o.1.2.2)
    (fun o => cliStage2 S ℓ w R P qep b qStart qs k o.2 flip)
    (fun o ho => ((hPref k hk).2 o ho flip).1)
  rw [sessionAdvantageBound_eq_G] at hSessLe
  refine hSessLe.trans (le_of_eq (sessionAdvantageBoundG_congrW realPEParams.C x25519Dh
    x25519EncPt (hSess.wire hℓ qep (qs k)) x25519Delta oa_ram (fun o => o.1.2.2)
    (fun o => (R.session realPEParams.C realPEParams.Q.K o.1.1 o.1.2.1 x25519Dh x25519EncPt
      x25519EncT x25519DecT 0 qep (qs k)).toMaps (Pt := X25519Pt) (ℓ := ℓ)
      (cliSessPrims ℓ) w (qs k) qep)
    (fun o => dslMaps (qs k) (v1SessReds ℓ o.1.1 o.1.2.1 qep (qs k)))
    (fun o => cliStage2 S ℓ w R P qep b qStart qs k o.2 flip)
    (fun o _ => hSess.congr hℓ o.1.1 o.1.2.1 qep (qs k) (hW.2.2.1 k hk))
    (fun o _ => hSess.agree hℓ o.1.1 o.1.2.1 qep (qs k) (hW.2.2.1 k hk))
    (fun o _ => hSess.pres o.1.1 o.1.2.1 qep (qs k))
    (hSess.refuse qep (qs k))
    (fun o ho => hSess.adv qep (qs k) _ ((hPref k hk).2 o ho flip).1
      ((hPref k hk).2 o ho flip).2)).symm)

theorem cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_linkW {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hR : ∀ (S : Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n → n ≤ ramWireMax →
      SetupFits32 S → ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R) :
    CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes := by
  rcases hL4 with ⟨elf, hParse, hElfBin⟩
  refine ⟨elf, hParse, hElfBin, fun S ℓ w n hw hn₁ hn₂ hfits => ?_⟩
  obtain ⟨R, hOK, hLink, hKI⟩ := hR S ℓ w n hw hn₁ hn₂ hfits
  refine ⟨R, hOK, ?_⟩
  intro kemKeyGen X P hKemValid hKemColl δ_kem hKemBin qep hℓ b qStart qs hq32 hW A hA hfit
  exact cliRAMConclusion_elf_of_linkAtW S ℓ w n R elf X (hElfBin X).1
    (cryptoWellFormedPrimitivesδ_realUnreachedPrims kemKeyGen hKemValid hKemColl)
    δ_kem hKemBin qep hℓ b qStart qs hq32 A hA
    (hLink kemKeyGen qep hℓ hKemValid hKemColl b qStart qs hq32 hW A hA hfit) (hKI _ hW.2.2.2)

section Kyber1024
attribute [local irreducible] kyber1024KemKeyGen

theorem cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM {bytes : List (BitVec 8)}
    (h : CliPqxdhBinaryCorrectAndSecureAnyKemRAM bytes) : CliPqxdhBinaryCorrectAndSecureRAM bytes := by
  have ⟨hKemValid, hKemDelta⟩ := kyber1024_kem_delta_correct_proof
  rcases h with ⟨elf, hParse, hCorr, hSec⟩
  refine ⟨elf, hParse, hCorr, fun S ℓ w n hw hn₁ hn₂ hfits => ?_⟩
  obtain ⟨R, hOK, hRuns⟩ := hSec S ℓ w n hw hn₁ hn₂ hfits
  exact ⟨R, hOK, fun hKemColl ε hGap =>
    hRuns kyber1024KemKeyGen hKemValid hKemColl (ε + 1 / 2 ^ 112) (hKemDelta ε hGap)⟩

theorem cliPqxdhBinaryCorrectAndSecureRAM_of_linkW {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hR : ∀ (S : Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n → n ≤ ramWireMax →
      SetupFits32 S → ∃ R : CliRAMReds, CliRAMRedsOK S ℓ w n R ∧ CliRAMLinkW S ℓ w n R) :
    CliPqxdhBinaryCorrectAndSecureRAM bytes :=
  cliPqxdhBinaryCorrectAndSecureRAM_of_anyKemRAM
    (cliPqxdhBinaryCorrectAndSecureAnyKemRAM_of_linkW hL4 hR)

theorem cliPqxdhBinaryCorrectAndSecureRAM_of_kindHyps_and_components {bytes : List (BitVec 8)}
    (hL4 : CliPqxdhBinaryCorrect bytes)
    (hKI : ∀ S : Setup, KeyIndRAMHyps S (pqxdhKeyInd1KeyKindCostedSims S).eval)
    (hComp : ∀ (S : Setup) (ℓ w n : ℕ), RAMWordWindow w → cliWireMin ≤ n → n ≤ ramWireMax →
      SetupFits32 S → (∃ L, CliAdapterLink S ℓ w n L) ∧
        (∃ WF D Kc, CliSessionLink S ℓ w n WF D Kc) ∧ (∃ M, CliModelLink S ℓ w n M)) :
    CliPqxdhBinaryCorrectAndSecureRAM bytes :=
  cliPqxdhBinaryCorrectAndSecureRAM_of_linkW hL4 fun S ℓ w n hw hn₁ hn₂ hfits =>
    let ⟨⟨_, hAdap⟩, ⟨_, _, _, hSess⟩, ⟨_, hMod⟩⟩ := hComp S ℓ w n hw hn₁ hn₂ hfits
    cliRAMReds_of_components S ℓ w n hw hn₁ hn₂ hfits (pqxdhKeyIndRAMδ_of_kindHyps S (hKI S)) hAdap hSess hMod

end Kyber1024
end Computational.Proofs.WordRAM.Form1.Cli.LinkDecomp
