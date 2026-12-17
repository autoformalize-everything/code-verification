/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt appears in public theorem deqOnAnsAt_prefixAdvAvg_of_joint
public import Computational.Proofs.WordRAM.Link.BankedChainLinkers -- proof-setup: allow-public-import ShortAnsNonemptyAt, bankSz, simPrimAdv appear in public theorem signatures
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink
import Computational.Proofs.WordRAM.Session.MapsCongr
import Mathlib.Tactic.Linarith

/-!
# Short-Answer Nonemptiness, Polymorphic Slot Geometry, & Joint Coupling (`HaltedPrefixPrologueSub`)

Untrusted, proofs only (`Computational/Proofs/`, zero `Form1/Cli/` imports, `std3` axioms only).
Provides `shortAnsNonemptyAt_mprim`, `mprim_shortAnsNonempty`, `shortAnsNonemptyAt_mprim_leaf`,
`prefixChainSlot_ext`, `simMPrimAdv_eq_simPrimAdv`, and `deqOnAnsAt_prefixAdvAvg_of_joint`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow ShortAnsAt ansBudgetSum
  restrictAnsAt specAnsAt wordsFor)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ primImpl)
open _root_.SignalPqxdh.Security.Abstract (SpqrOutBounded)
open _root_.SessionPrim (sessPrimImpl)
open CryptoVerification.E2E (prefixAdvAvg)
open CryptoVerification.E2E.Abstract (MPrimGA ModelPrimBundle mprimAnsBudget sessionAnsSlack
  sessionGameAnsBound sessionIOBound sessionStepTimeMax sessionTimeH simMPrimAdv)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (mprim_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.ReSampDist (sim_coin)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (deqOnAnsAt)
open Computational.Proofs.WordRAM.Form1.Composition.BankedPrefixLink (sessionStepTimeMax_ge_nIO)
open Computational.Proofs.WordRAM.Link.BankedChainExec (bankSz)
open Computational.Proofs.WordRAM.Link.BankedChainLinkers (shortAnsNonemptyAt_of_answersFitAt
  shortAnsNonemptyAt_sum)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (ShortAnsNonemptyAt wordsFor_le_self
  wordsFor_mono)
open Computational.Proofs.WordRAM.Link.TransducerCompose (simPrimAdv)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)

/-- `ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ)` for `closeCoin1` / `closeCoin2`. -/
theorem shortAnsNonemptyAt_mprim {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) :=
  shortAnsNonemptyAt_of_answersFitAt
    (primImpl MP.P + sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt
      MP.sP.encT MP.sP.decT MP.sP.lam)
    (mprim_shortAnsAt ℓ Pt hPt MP hP hSpqr)

/-- Every `MPrimGA ℓ Pt` query has a `ShortAnsAt (mprimAnsBudget ℓ)` witness under `hPt ≤ 512`,
`CryptoWellFormedPrimitivesδ MP.P`, and `SpqrOutBounded MP.P`. -/
theorem mprim_shortAnsNonempty {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P) :
    ∀ pq : (MPrimGA ℓ Pt).Domain,
      Nonempty { a : (MPrimGA ℓ Pt).Range pq //
        ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) pq a } :=
  fun pq =>
    let ⟨a, ha⟩ := shortAnsNonemptyAt_mprim hPt MP hP hSpqr pq
    ⟨⟨a, ha⟩⟩

/-- `ShortAnsNonemptyAt (MPrimGA ℓ Pt + W_leaf)` for `closeAdvSub`. -/
theorem shortAnsNonemptyAt_mprim_leaf {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] {ℓ : ℕ}
    {ιW : Type} {W_leaf : OracleSpec ιW}
    [BitCodec W_leaf.Domain] [BitCodec (Σ q : W_leaf.Domain, W_leaf.Range q)]
    {bChal : W_leaf.Domain → ℕ}
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512)
    (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P)
    (hSpqr : SpqrOutBounded MP.P)
    (hLeaf : ShortAnsNonemptyAt W_leaf bChal) :
    ShortAnsNonemptyAt (MPrimGA ℓ Pt + W_leaf) (ansBudgetSum (mprimAnsBudget ℓ) bChal) :=
  shortAnsNonemptyAt_sum (shortAnsNonemptyAt_mprim hPt MP hP hSpqr) hLeaf

/-- Polymorphic Bank-`14` slot and address bounds derived from
`RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n)` for ANY `slotWords`
dominating `wordsFor w (2 * sessionIOBound ℓ qep n + 4096)`. -/
theorem prefixChainSlot_ext {w slotWords ℓ qep qInst T_ki n : ℕ}
    (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (16 * sessionTimeH ℓ qep qInst T_ki n) (sessionIOBound ℓ qep n))
    (hSlotLo : wordsFor w (2 * sessionIOBound ℓ qep n + 4096) ≤ slotWords) :
    let nAns := sessionGameAnsBound ℓ qep n
    let nIO := sessionIOBound ℓ qep n
    sessionTimeH ℓ qep qInst T_ki n < bankSz w ∧
    wordsFor w (nIO + nAns + 2) ≤ slotWords ∧
    wordsFor w 768 ≤ slotWords ∧
    wordsFor w 512 ≤ 2 * slotWords ∧
    1 + wordsFor w 512 ≤ 4 * bankSz w ∧
    Fits w (nIO + nAns + 2) := by
  intro nAns nIO
  obtain ⟨hw64, _⟩ := hWin
  have hTwoW : 2 ^ w = 16 * bankSz w := by
    unfold bankSz; rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← Nat.pow_add]; congr 1; omega
  have hAddrLt : (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) < 2 ^ w := by
    unfold RAMWidthOK at hW
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) hW)
  have hTH_lt_bank : sessionTimeH ℓ qep qInst T_ki n < bankSz w := by
    have : 16 * sessionTimeH ℓ qep qInst T_ki n ≤
        (16 * sessionTimeH ℓ qep qInst T_ki n + nIO + 1) * (w + 1) := by nlinarith
    omega
  have hStepGe := sessionStepTimeMax_ge_nIO ℓ qep qInst n
  have hTH_ge : 24576 * (nIO + 1) ≤ sessionTimeH ℓ qep qInst T_ki n := by
    unfold sessionTimeH; dsimp only
    have h8 : 24576 * (nIO + 1) ≤ 8 * sessionStepTimeMax ℓ qep qInst n := by
      dsimp only [nIO] at hStepGe ⊢; omega
    exact le_trans h8 (le_trans (Nat.le_add_left _ T_ki)
      (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hnIO_ge : 2 ^ 28 ≤ nIO := by
    dsimp only [nIO]; unfold sessionIOBound sessionGameAnsBound sessionAnsSlack; omega
  have hnAns_le : nAns ≤ nIO := by dsimp only [nAns, nIO]; unfold sessionIOBound; omega
  have hSlot768 : wordsFor w 768 ≤ slotWords :=
    le_trans (wordsFor_mono w (by omega : 768 ≤ 2 * nIO + 4096)) hSlotLo
  have := wordsFor_mono w (by decide : 512 ≤ 768)
  have := wordsFor_le_self w 512
  exact ⟨hTH_lt_bank,
    le_trans (wordsFor_mono w (by omega : nIO + nAns + 2 ≤ 2 * nIO + 4096)) hSlotLo,
    hSlot768, by omega, by omega, by unfold Fits; omega⟩

theorem simMPrimAdv_eq_simPrimAdv {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (ℓ : ℕ) (MP : ModelPrimBundle ℓ Pt) {ιW : Type} (W : OracleSpec ιW) :
    simMPrimAdv ℓ Pt MP W =
      simPrimAdv (fun q : (MPrimGA ℓ Pt).Domain =>
        match q with
        | .inl p => primImpl MP.P p
        | .inr p =>
            sessPrimImpl ℓ Pt MP.sP.C MP.sP.K MP.sP.Dh MP.sP.encPt MP.sP.encT MP.sP.decT
              MP.sP.lam p) W := by
  funext q; rcases q with u | ((p | p) | t) <;> rfl

private theorem simulateQ_restrictAnsAt_liftM {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansB : W.Domain → ℕ) {α : Type} (oa : ProbComp α) :
    simulateQ (restrictAnsAt (spec := W) ansB) (liftM oa : OracleComp (unifSpec + W) α) =
      (liftM oa : OracleComp (unifSpec + specAnsAt W ansB) α) := by
  rw [← liftComp_eq_liftM, ← liftComp_eq_liftM]
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
      simp only [liftComp_bind, liftComp_query, simulateQ_bind]
      change ((OracleSpec.query (spec := unifSpec + specAnsAt W ansB) (.inl n) :
          OracleComp (unifSpec + specAnsAt W ansB) (Fin (n + 1))) >>= _) = _
      exact bind_congr fun u => ih u

private theorem simulateQ_advCoin_eq_liftM_local {ι : Type} (W : OracleSpec ι) {α : Type}
    (oa : ProbComp α) :
    simulateQ (advCoin W) oa = (liftM oa : OracleComp (unifSpec + W) α) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, advCoin]
      exact bind_congr fun u => ih u

/-- Joint `ProbComp` coupling transfer for `deqOnAnsAt` across `prefixAdvAvg`. -/
theorem deqOnAnsAt_prefixAdvAvg_of_joint {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansB : W.Domain → ℕ} {α β γ : Type}
    {oa₁ : ProbComp α} {oa₂ : ProbComp β} (J : ProbComp (α × β))
    (hJ₁ : Prod.fst <$> J =ᵈ oa₁) (hJ₂ : Prod.snd <$> J =ᵈ oa₂)
    (D₁ : α → OracleComp (unifSpec + W) γ) (D₂ : β → OracleComp (unifSpec + W) γ)
    (hD : ∀ p ∈ support J, deqOnAnsAt (spec := W) ansB (D₁ p.1) (D₂ p.2)) :
    deqOnAnsAt (spec := W) ansB (prefixAdvAvg oa₁ D₁) (prefixAdvAvg oa₂ D₂) := by
  intro σ impl hc st
  unfold prefixAdvAvg
  let W' := specAnsAt W ansB
  simp only [simulateQ_bind, simulateQ_restrictAnsAt_liftM]
  rw [← simulateQ_advCoin_eq_liftM_local W' oa₁, ← simulateQ_advCoin_eq_liftM_local W' oa₂]
  simp only [StateT.run_bind]
  refine ((EvalDistEq.bind (sim_coin hc oa₁ st) fun _ => EvalDistEq.refl _).trans ?_).trans
    (EvalDistEq.bind (sim_coin hc oa₂ st) fun _ => EvalDistEq.refl _).symm
  simp only [bind_map_left]
  have hL : (oa₁ >>= fun o₁ => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₁ o₁))).run st) =ᵈ
      (J >>= fun p => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₁ p.1))).run st) := by
    simpa only [bind_map_left, Function.comp_def] using
      EvalDistEq.bind hJ₁.symm fun o₁ =>
        EvalDistEq.refl ((simulateQ impl (simulateQ (restrictAnsAt ansB) (D₁ o₁))).run st)
  have hR : (J >>= fun p => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₂ p.2))).run st) =ᵈ
      (oa₂ >>= fun o₂ => (simulateQ impl (simulateQ (restrictAnsAt ansB) (D₂ o₂))).run st) := by
    simpa only [bind_map_left, Function.comp_def] using
      EvalDistEq.bind hJ₂ fun o₂ =>
        EvalDistEq.refl ((simulateQ impl (simulateQ (restrictAnsAt ansB) (D₂ o₂))).run st)
  refine hL.trans (EvalDistEq.trans ?_ hR)
  let : MeasurableSpace (γ × σ) := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr
    (OracleComp.evalDist_bind_congr_of_support J _ _ fun p hp =>
      (hD p hp σ impl hc st).evalDist_eq)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPrologueSub
