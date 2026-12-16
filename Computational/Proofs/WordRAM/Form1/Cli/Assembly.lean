/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
import Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit
public import Computational.Proofs.WordRAM.Form1.CompositionMapsCaps -- proof-setup: allow-public-import

/-!
# Conditional assembly of the word-RAM CLI conclusion (SC6)
-/

public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open OracleComp OracleSpec

namespace Computational.Proofs.WordRAM.Form1.Cli.Assembly

open MainSecurity (RAMTransducerMid)
open MainSecurity.RAMBound (AllGameQueriesFit)
open CryptoGames.RFC7748 (X25519Pt x25519DecT x25519EncT x25519Dh x25519EncPt x25519Delta)
open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.SignalSession (realPEParams CliRun Inputs)
open CryptoVerification.E2E (CliGameAdversary cliGameAdversaryReassoc sessionAdvantageBoundG
  stageOneAsProbComp UnreachedPqxdhPrimitives PEParams withExcusedAbortTerm CliPqxdhAdvantage
  CliKemFailProb keyIndReductionBudget bhAdapterCostBudget bhE2ECostBudget)
open CryptoVerification.E2E.RAM (CliRAMReds BhG adapterRun cliPrims cliSessPrims kindWireN
  kindAdv prefixStage1 prefixStage2 KeyIndRAMReds CliRAMConclusion)

@[expose] noncomputable def cliBA (S : SignalPqxdh.Setup) (ℓ w : ℕ) (R : CliRAMReds)
    (P : SignalPqxdh.Primitives) (b : SignalPqxdh.QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (A : CliGameAdversary S ℓ (BitVec 512)) : OracleComp (unifSpec + BhG S ℓ) Bool :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  adapterRun S ℓ (cliPrims ℓ P) w (b.q_total + qStart + qDR)
    (bhAdapterCostBudget S b qStart qDR ℓ) (R.adapter b qStart qDR)
    (fun _ => cliGameAdversaryReassoc A)

@[expose] def cliC (S : SignalPqxdh.Setup) (ℓ qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) : ℕ :=
  bhE2ECostBudget S b qStart (∑ k ∈ Finset.range qStart, qs k)
    (Finset.sup (Finset.range qStart) qs) qep ℓ

@[expose] noncomputable def cliAdvK (S : SignalPqxdh.Setup) (ℓ w n : ℕ) (R : CliRAMReds)
    (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) : SignalPqxdh.KeyIndAdversary S :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  kindAdv (cliPrims ℓ P) w (b.q_total + qStart + qDR) (cliC S ℓ qep b qStart qs)
    (kindWireN S ℓ X25519Pt n) (R.model P qep b qStart qDR qInst).kindRed
    (cliBA S ℓ w R P b qStart qs A)

@[expose] noncomputable def cliStage1 (S : SignalPqxdh.Setup) (ℓ w : ℕ) (R : CliRAMReds)
    (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) (k : ℕ) :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  prefixStage1 (cliPrims ℓ P) w (b.q_total + qStart + qDR) (cliC S ℓ qep b qStart qs)
    ((R.model P qep b qStart qDR qInst).prefixRed k) (cliBA S ℓ w R P b qStart qs A)

@[expose] noncomputable def cliStage2 (S : SignalPqxdh.Setup) (ℓ w : ℕ) (R : CliRAMReds)
    (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (k : ℕ)
    (mid : RAMTransducerMid (BhG S ℓ) Bool
      ((R.model P qep b qStart (∑ k ∈ Finset.range qStart, qs k)
        (Finset.sup (Finset.range qStart) qs)).prefixRed k).r) (flip : Bool) :=
  let qDR := ∑ k ∈ Finset.range qStart, qs k
  let qInst := Finset.sup (Finset.range qStart) qs
  prefixStage2 (cliPrims ℓ P) w (b.q_total + qStart + qDR) (cliC S ℓ qep b qStart qs)
    ((R.model P qep b qStart qDR qInst).prefixRed k) mid flip

@[expose] noncomputable def cliPrefixTerm (S : SignalPqxdh.Setup) (ℓ w : ℕ) (R : CliRAMReds)
    (P : SignalPqxdh.Primitives) (qep : ℕ) (b : SignalPqxdh.QueryBudget) (qStart : ℕ)
    (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512)) (k : ℕ) (flip : Bool) : ℝ≥0∞ :=
  sessionAdvantageBoundG realPEParams.C x25519Dh x25519EncPt qep (qs k) x25519Delta
    (stageOneAsProbComp (cliStage1 S ℓ w R P qep b qStart qs A k)) (fun o => o.1.2.2)
    (fun o => (R.session realPEParams.C realPEParams.Q.K o.1.1 o.1.2.1 x25519Dh x25519EncPt
      x25519EncT x25519DecT 0 qep (qs k)).toMaps (Pt := X25519Pt) (ℓ := ℓ)
        (cliSessPrims ℓ) w (qs k) qep)
    (fun o => cliStage2 S ℓ w R P qep b qStart qs k o.2 flip)

@[expose] def KeyIndRAMBody (S : SignalPqxdh.Setup) (b : SignalPqxdh.QueryBudget) (w n : ℕ)
    (RK : KeyIndRAMReds) : Prop :=
  ∀ (A : SignalPqxdh.BoundedAdv (SignalPqxdh.KeyIndAdversary S) b), AllGameQueriesFit n A.1.run →
    let sig := SignalPqxdh.Security.RAM.sigAdvOf w RK.sig (SignalPqxdh.Security.RAM.keyIndGame S)
      A.1.run b.q_total (2 * min S.N_spk_tot S.N_recv) (SignalPqxdh.gdhQueryBudget S b)
      (SignalPqxdh.gdhPrimQueryBudget S b)
    let shcr := SignalPqxdh.Security.RAM.shcrAdvOf w RK.shcr
      (SignalPqxdh.Security.RAM.keyIndGame S) A.1.run b.q_total (SignalPqxdh.primQueryBudget S b)
    let gdh := SignalPqxdh.Security.RAM.gdhAdvOf w RK.gdh (SignalPqxdh.Security.RAM.keyIndGame S)
      A.1.run b.q_total (SignalPqxdh.gdhQueryBudget S b) (2 * min S.N_spk_tot S.N_recv)
      (SignalPqxdh.gdhPrimQueryBudget S b)
    sig.Bounded ∧ shcr.Bounded ∧ gdh.Bounded ∧
    ∀ (P : SignalPqxdh.Primitives), SignalPqxdh.CryptoWellFormedPrimitivesδ P →
    ∀ (δ : ℝ≥0∞), SignalPqxdh.KemDeltaCorrect P δ →
      SignalPqxdh.KeyInd1KeyRoAdvantage S P A.1 ≤
        SignalPqxdh.Security.pqxdhKeyIndAdvantageBoundActiveδ S b.q_on δ
          (SignalPqxdh.GapSigEufCma P P.isValidDhTriple sig)
          (SignalPqxdh.KemShCr P shcr)
          (SignalPqxdh.GapDhWithSign P P.isValidDhTriple P.pow8 gdh)

theorem withExcusedAbortTerm_mono {Pt : Type} (S : SignalPqxdh.Setup) (run : CliRun)
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (ℓ qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (A : CliGameAdversary S ℓ (BitVec 512)) (exc? : Option (Inputs → Prop)) {a b : ℝ≥0∞}
    (h : a ≤ b) :
    withExcusedAbortTerm S run X W ℓ qep decT encT A exc? a ≤
      withExcusedAbortTerm S run X W ℓ qep decT encT A exc? b := by
  cases exc? with | none => exact h | some _ => exact add_le_add h le_rfl

theorem cliRAMConclusion_of_link (S : SignalPqxdh.Setup) (ℓ w n : ℕ)
    (R : CliRAMReds) (run : CliRun) (X : UnreachedPqxdhPrimitives) (P : SignalPqxdh.Primitives)
    (exc? : Option (Inputs → Prop)) (δ_kem : ℝ≥0∞) (qep : ℕ) (b : SignalPqxdh.QueryBudget)
    (qStart : ℕ) (qs : ℕ → ℕ) (A : CliGameAdversary S ℓ (BitVec 512))
    (advD : SignalPqxdh.KeyIndAdversary S) (prefD : ℕ → Bool → ℝ≥0∞)
    (hRun : (cliAdvK S ℓ w n R P qep b qStart qs A).run = advD.run)
    (hQB : SignalPqxdh.QueryBounded advD (keyIndReductionBudget S qStart b))
    (hClause1 : CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
        (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P advD +
          (∑ k ∈ Finset.range qStart, ⨆ flip : Bool, prefD k flip) +
          SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
          2 * CliKemFailProb S run X realPEParams ℓ qep x25519DecT x25519EncT A))
    (hPref : ∀ k < qStart, ∀ flip : Bool,
      prefD k flip ≤ cliPrefixTerm S ℓ w R P qep b qStart qs A k flip)
    (hQs : ∀ k < qStart,
      ∀ o ∈ support (stageOneAsProbComp (cliStage1 S ℓ w R P qep b qStart qs A k)),
      ∀ flip, CryptoGames.SM.MakesAtMostQueries (cliStage2 S ℓ w R P qep b qStart qs k o.2 flip)
        (qs k))
    (hKI : KeyIndRAMBody S (keyIndReductionBudget S qStart b) w n
      (R.keyInd (keyIndReductionBudget S qStart b)))
    (hP : SignalPqxdh.CryptoWellFormedPrimitivesδ P) (hKem : SignalPqxdh.KemDeltaCorrect P δ_kem) :
    CliRAMConclusion S ℓ w n R run X P exc? δ_kem qep b qStart qs A := by
  have hEq : cliAdvK S ℓ w n R P qep b qStart qs A = advD := by
    cases advD; exact congrArg SignalPqxdh.KeyIndAdversary.mk hRun
  have hFit : AllGameQueriesFit n (cliAdvK S ℓ w n R P qep b qStart qs A).run :=
    Computational.Proofs.WordRAM.Form1.Cli.KindAdvFit.allGameQueriesFit_kindAdv n _ _ _ _ _ _
  subst hEq; obtain ⟨hSig, hShcr, hGdh, hBound⟩ := hKI ⟨_, hQB⟩ hFit
  have hC1 : CliPqxdhAdvantage S run X realPEParams ℓ qep x25519DecT x25519EncT A ≤
      withExcusedAbortTerm S run X realPEParams ℓ qep x25519DecT x25519EncT A exc?
        (2 * SignalPqxdh.KeyInd1KeyRealAdvantage S P (cliAdvK S ℓ w n R P qep b qStart qs A) +
          (∑ k ∈ Finset.range qStart, ⨆ flip : Bool,
            cliPrefixTerm S ℓ w R P qep b qStart qs A k flip) +
          SignalPqxdh.Security.kemDecapsFailureTerm S δ_kem +
          2 * CliKemFailProb S run X realPEParams ℓ qep x25519DecT x25519EncT A) := by
    refine hClause1.trans (withExcusedAbortTerm_mono _ _ _ _ _ _ _ _ _ _ ?_)
    gcongr with k hk flip; exact hPref k (Finset.mem_range.mp hk) flip
  refine ⟨hQB, hFit, hSig, hShcr, hGdh, hQs, hC1, fun ε_ro hRo => hC1.trans ?_⟩
  refine withExcusedAbortTerm_mono _ _ _ _ _ _ _ _ _ _
    (add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl)
  gcongr; exact le_trans hRo (add_le_add (hBound P hP δ_kem hKem) le_rfl)

end Computational.Proofs.WordRAM.Form1.Cli.Assembly
