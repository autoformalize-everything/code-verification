/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.Fig8ExcessCosts -- proof-setup: allow-public-import
import Computational.Proofs.GameHop.ReductionDsl.CostUB
public import Computational.Proofs.ReductionDsl.Fig8SourceCosts -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size

public section

set_option autoImplicit false

open OracleComp OracleSpec CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst
  LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction SM.Engine
  CKA AEADScheme MACScheme WireAEAD FSAEAD ReductionDsl
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open Computational.Proofs.GameHop.ReductionDsl.CostUB
open Computational.Proofs.ReductionDsl.PureAuxMacroLift
open Computational.Proofs.ReductionDsl.Fig8SourceCosts
open Computational.Proofs.ReductionDsl.Fig8ExcessCosts

namespace Computational.Proofs.ReductionDsl.Fig8WeightedParts

theorem compCostW_le_of_parts {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {opC : O.Op → ℕ} {sC : I.smp.Samp → ℕ} {qC : I.Tag → ℕ}
    {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t} {a b m : ℕ}
    (hC : c.cost ≤ a) (hE : compExcessUB opC sC qC c ≤ b) (hm : a + b ≤ m) :
    compCostW opC sC qC c ≤ m :=
  (compCostW_le_cost_add_excessUB opC sC qC c).trans ((Nat.add_le_add hC hE).trans hm)

@[expose] def fig8AtomicStepBound (q qep : ℕ) : ℕ :=
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  100000 * L + L * (3 * ReductionDsl.bits qep + 60) + 120 * B +
    200 * ReductionDsl.bits qep + 25000000

private lemma fig8Atomic_poly_le_ratchetCostBudget (q qep : ℕ) :
    (q + 1) * fig8AtomicStepBound q qep ≤ ratchetCostBudget q qep := by
  unfold ratchetCostBudget fig8AtomicStepBound; dsimp only
  set M := maxForwardJumps + ReductionDsl.bits qep; set L := q + 1
  have : maxForwardJumps = 25000 := rfl
  have := ReductionDsl.one_le_bits qep
  have : 25001 ≤ L * M := le_trans (by omega)
    (Nat.mul_le_mul (by omega : 1 ≤ L) (by omega : 25001 ≤ M))
  have : (q + 1) * (maxForwardJumps + 1) ≤ L * M := Nat.mul_le_mul_left L (by omega)
  have : 100000 * L ≤ 4 * (L * M) := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left L (by omega : 100000 ≤ 4 * M)).trans_eq (by ring)
  have : L * (3 * ReductionDsl.bits qep + 60) ≤ 4 * (L * M) :=
    (Nat.mul_le_mul_left L (by omega : 3 * ReductionDsl.bits qep + 60 ≤ 4 * M)).trans_eq (by ring)
  have : ReductionDsl.bits qep ≤ L * M :=
    le_trans (by omega) (Nat.le_mul_of_pos_left M (by omega))
  have hsum : 100000 * L + L * (3 * ReductionDsl.bits qep + 60) +
      120 * ((q + 1) * (maxForwardJumps + 1)) +
      200 * ReductionDsl.bits qep + 25000000 ≤ 2 ^ 12 * (L * M) := by omega
  exact (Nat.mul_le_mul_left L hsum).trans_eq (by ring)

lemma bits_le_add_one (n : ℕ) : ReductionDsl.bits n ≤ n + 1 :=
  ReductionDsl.bits_le_succ n

lemma add_mul_le_ratchetCostBudget_atomic {q qep a b : ℕ}
    (ha : a ≤ fig8AtomicStepBound q qep) (hb : b ≤ fig8AtomicStepBound q qep) :
    a + q * b ≤ ratchetCostBudget q qep := by
  have := Nat.mul_le_mul_left q hb
  have : (q + 1) * fig8AtomicStepBound q qep =
      q * fig8AtomicStepBound q qep + fig8AtomicStepBound q qep := by ring
  exact (by omega : a + q * b ≤ (q + 1) * fig8AtomicStepBound q qep).trans
    (fig8Atomic_poly_le_ratchetCostBudget q qep)

private lemma linear_le_fig8AtomicStepBound {q qep k a b : ℕ}
    (hk : k ≤ 200) (ha : a ≤ 100000) (hb : b ≤ 25000000) :
    k * ReductionDsl.bits qep + a * (q + 1) + b ≤ fig8AtomicStepBound q qep := by
  unfold fig8AtomicStepBound; dsimp only
  have := Nat.mul_le_mul_right (ReductionDsl.bits qep) hk
  have := Nat.mul_le_mul_right (q + 1) ha
  omega

lemma compiled_totalCost_le_ratchetCostBudget
    {q qep initW handleW finishW ovhI uC ovhH ovhF : ℕ}
    (hIF : initW + finishW + 100000 ≤ fig8AtomicStepBound q qep)
    (hH : handleW + 200000 ≤ fig8AtomicStepBound q qep)
    (hovhIF : ovhI + ovhF ≤ 100000) (huC : uC ≤ 200000) (hovhH : ovhH ≤ 200000) :
    (initW + ovhI) + q * max uC (handleW + ovhH) + (finishW + ovhF) ≤
      ratchetCostBudget q qep := by
  have h200k : 200000 ≤ fig8AtomicStepBound q qep :=
    (linear_le_fig8AtomicStepBound (k := 0) (a := 0) (b := 200000)
      (by decide) (by decide) (by decide)).trans_eq' (by simp)
  have hmax : max uC (handleW + ovhH) ≤ fig8AtomicStepBound q qep :=
    max_le (huC.trans h200k) (by omega)
  have h1 : (initW + ovhI) + (finishW + ovhF) ≤ fig8AtomicStepBound q qep := by omega
  have h2 : (initW + ovhI) + q * max uC (handleW + ovhH) + (finishW + ovhF) =
      ((initW + ovhI) + (finishW + ovhF)) + q * max uC (handleW + ovhH) := by omega
  rw [h2]; exact add_mul_le_ratchetCostBudget_atomic h1 hmax

private lemma init_finish_le_step {q qep k1 k2 a1 a2 b1 b2 x y : ℕ}
    (hx : x ≤ k1 * ReductionDsl.bits qep + a1 * (q + 1) + b1)
    (hy : y ≤ k2 * ReductionDsl.bits qep + a2 * (q + 1) + b2)
    (hk : k1 + k2 ≤ 200) (ha : a1 + a2 ≤ 100000) (hb : b1 + b2 + 100000 ≤ 25000000) :
    x + y + 100000 ≤ fig8AtomicStepBound q qep :=
  ((Nat.add_le_add (Nat.add_le_add hx hy) le_rfl).trans_eq (by ring)).trans
    (linear_le_fig8AtomicStepBound hk ha hb)

private lemma samp_bind_ret_pair_unit_cost_le {S' : Sig} {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {O' : Ops S'} {I' : Iface S' TSpec} {Γ' : List (Ty S')} {s : I'.smp.Samp}
    {u : Expr O' Γ' (I'.smp.sDom s)} {σ : Ty S'}
    (hs : I'.smp.sCost s = 1) (hu : u.cost = 1)
    {c : Comp O' I' ((I'.smp.sTy s) :: Γ') σ} {K M : ℕ}
    (hc : c.cost ≤ K) (hK : K + 9 ≤ M) :
    (Comp.bind (Comp.sample s u) (Comp.bind c (Comp.ret (.pair .unit .v0)))).cost ≤ M := by
  simp only [Comp.cost, Expr.cost, v0_cost, hs, hu]; omega

private lemma samp_bind_ret_pair_unit_excess_le {S' : Sig} {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {O' : Ops S'} {I' : Iface S' TSpec} (opC : O'.Op → ℕ) (sampC : I'.smp.Samp → ℕ)
    (qC : I'.Tag → ℕ) {Γ' : List (Ty S')} {s : I'.smp.Samp}
    {u : Expr O' Γ' (I'.smp.sDom s)} {σ : Ty S'} (hu : exprExcessUB opC u = 0)
    {c : Comp O' I' ((I'.smp.sTy s) :: Γ') σ} {K M : ℕ}
    (hc : compExcessUB opC sampC qC c ≤ K) (hK : sampC s + K ≤ M) :
    compExcessUB opC sampC qC
      (Comp.bind (Comp.sample s u) (Comp.bind c (Comp.ret (.pair .unit .v0)))) ≤ M := by
  simp only [compExcessUB_bind, compExcessUB_sample, compExcessUB_ret,
    exprExcessUB_pair, exprExcessUB_unit, exprExcessUB_v0, hu]; omega

section EngineWeightedBounds

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}
  {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "S_cka" => CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "vpT'" a:arg b:arg c:arg d:arg =>
  @SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d

lemma implEC_compCostW_le_fig8AtomicStepBound {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (q qep : ℕ)
    (mo : SM.Construction.Mode)
    (htStar : mo.tStar < qep + 2)
    (htL : mo.tL.getD 0 ≤ mo.tStar)
    (hhkC : HooksCostBounded hk
      (let L := q + 1
       let B := (q + 1) * (maxForwardJumps + 1)
       320 * L + 10 * ReductionDsl.bits qep + B + 2500))
    (hhkE : HooksExcessBounded ((q + 1) * (maxForwardJumps + 1)) ckaSampC qC hk
      (300 * (q + 1) + 250000) 2000000
      (500 * (q + 1) + 40 * ((q + 1) * (maxForwardJumps + 1)) +
        6 * ReductionDsl.bits ((q + 1) * (maxForwardJumps + 1)) + 5700000)) :
    compCostW (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
      (SM.Engine.implEC
        (Γ' := [SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT,
          CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E])
        hk (q + 1) (2 + 1) qep maxForwardJumps
        (SM.Engine.modeCfgEC OO_cka mo) mo.policy .v0 .v1) + 200000 ≤
      fig8AtomicStepBound q qep := by
  rw [show (2 : ℕ) + 1 = 3 from rfl]
  have ht1 := bits_le_bits_qep_add (x := mo.tStar) (qep := qep) (by omega)
  have ht2 := bits_le_bits_qep_add (x := mo.tL.getD 0) (qep := qep) (by omega)
  have hmfj : maxForwardJumps = 25000 := rfl
  have hLmul : (q + 1) * (ReductionDsl.bits (mo.tL.getD 0) + 2 * ReductionDsl.bits mo.tStar + 40) ≤
      (q + 1) * (3 * ReductionDsl.bits qep + 60) := Nat.mul_le_mul_left (q + 1) (by omega)
  have hC := implEC_cost_le hk _ (q + 1) qep maxForwardJumps mo hhkC
    (Γ' := [SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT,
      CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1
  have hE := implEC_excessUB_le hk (300 * (q + 1) + 250000) 2000000
    (500 * (q + 1) + 40 * ((q + 1) * (maxForwardJumps + 1)) +
      6 * ReductionDsl.bits ((q + 1) * (maxForwardJumps + 1)) + 5700000)
    (q + 1) qep maxForwardJumps mo hhkE
    (Γ' := [SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT,
      CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E]) .v0 .v1
  have hW := compCostW_le_cost_add_excessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) ckaSampC qC
    (SM.Engine.implEC
      (Γ' := [SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT,
        CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E])
      hk (q + 1) 3 qep maxForwardJumps (SM.Engine.modeCfgEC OO_cka mo) mo.policy .v0 .v1)
  have hbB := bits_le_add_one ((q + 1) * (maxForwardJumps + 1))
  simp only [v0_cost, v1_cost, exprExcessUB_v0, exprExcessUB_v1] at hC hE
  unfold fig8AtomicStepBound; dsimp only at hC ⊢
  omega

private lemma privOut_finish_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {vpT hsT : Ty S_cka} (q qep t : ℕ) (tL : Option ℕ)
    (bitC : ∀ {Γ''}, Comp OO_cka I' Γ'' .bool)
    (hBitC : (bitC (Γ'' := [SM.Engine.esTy vpT hsT, .bool])).cost ≤ 3)
    (hBitE : compExcessUB (ckaOpC ((q + 1) * (maxForwardJumps + 1))) sC qC
      (bitC (Γ'' := [SM.Engine.esTy vpT hsT, .bool])) ≤ 200)
    (ht : t < qep + 2) (htL : tL.getD 0 ≤ t) :
    let L := q + 1; let B := (q + 1) * (maxForwardJumps + 1)
    let mo : SM.Construction.Mode := ⟨false, tL, t⟩
    compCostW (ckaOpC B) sC qC
      (SM.Engine.privOutC (O' := OO_cka) (I' := I') L (2 + 1) mo.policy bitC
        (Γ' := [SM.Engine.esTy vpT hsT, .bool]) (SM.Engine.cGsB (SM.Engine.esG .v0)) .v1 .v0) ≤
      5 * ReductionDsl.bits qep + 100 * (q + 1) + 1000 := by
  intro L B mo; rw [show (2 : ℕ) + 1 = 3 from rfl]
  have := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have := bits_le_bits_qep_add (x := tL.getD 0) (qep := qep) (by omega)
  have hfC0 := privOutC_cost_le (O' := OO_cka) (I' := I') (vpT := vpT) (hsT := hsT) L mo.policy bitC
    (Γ' := [SM.Engine.esTy vpT hsT, .bool]) (SM.Engine.cGsB (SM.Engine.esG .v0)) .v1 .v0
  have hfE0 := privOutC_excessUB_le (O' := OO_cka) (I' := I') (ckaOpC B) sC qC
    (vpT := vpT) (hsT := hsT) L mo.policy bitC
    (Γ' := [SM.Engine.esTy vpT hsT, .bool]) (SM.Engine.cGsB (SM.Engine.esG .v0)) .v1 .v0
  exact compCostW_le_of_parts (a := 2 * (ReductionDsl.bits (tL.getD 0) + 3) +
      2 * ReductionDsl.bits t + 50 * L + 260) (b := 250)
    (hfC0.trans (by simp only [cGsB_cost, esG_cost, v0_cost, v1_cost]; dsimp only [mo, SM.Construction.Mode.policy]; omega))
    (hfE0.trans (by simp only [SM.Engine.cGsB, SM.Engine.esG, exprExcessUB_fst, exprExcessUB_snd,
      exprExcessUB_v0, exprExcessUB_v1]; dsimp only [B]; omega))
    (by omega)

lemma redCKAPrivProg_parts_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) t) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := SM.Construction.redCKAPrivProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
      (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps tL t
    compCostW (ckaOpC B) ckaSampC ckaQueryC P.init +
        compCostW (ckaOpC B) ckaSampC ckaQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC ckaQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P; obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  let mo : SM.Construction.Mode := ⟨false, tL, t⟩
  let II := CKA.ckaIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
  have := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  refine ⟨init_finish_le_step (k1 := 0) (a1 := 0) (b1 := 2500) ?_
      (privOut_finish_le q qep t tL (fun {Γ''} => @Comp.sample _ _ _ OO_cka II Γ'' CKA.CKASamp.bit .unit)
        (by simp only [Comp.cost, Expr.cost, II]; decide)
        (by simp only [compExcessUB_sample, exprExcessUB_unit, ckaSampC]; decide) ht htL1)
      (by decide) (by decide) (by decide),
    implEC_compCostW_le_fig8AtomicStepBound _ q qep mo ht htL1
      ((hooksCKAC_costBounded (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B mo).mono (by dsimp only [mo, SM.Construction.Mode.tH]; omega))
      ((hooksCKAC_excessBounded (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B B mo).mono (by omega) (by decide) (by dsimp only [B]; omega))⟩
  dsimp only [P, SM.Construction.redCKAPrivProg]
  have hiC0 := initCKAEStateC_cost_le (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) mo (Expr.v0 : Expr OO_cka [.bool, .unit] _)
  have hiE0 := initCKAEStateC_excessUB_le (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) B mo (Expr.v0 : Expr OO_cka [.bool, .unit] _)
  exact compCostW_le_of_parts (a := 530) (b := 1710)
    (samp_bind_ret_pair_unit_cost_le rfl rfl hiC0 (by simp only [v0_cost]; decide))
    (samp_bind_ret_pair_unit_excess_le _ _ _ rfl hiE0 (by simp only [exprExcessUB_v0, ckaSampC]; decide))
    (by simp)

lemma redPRNGPrivProg_parts_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) t) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := SM.Construction.redPRNGPrivProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
      (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps tL t
    compCostW (ckaOpC B) ckaSampC prngQueryC P.init +
        compCostW (ckaOpC B) ckaSampC prngQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC prngQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P; obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  let mo : SM.Construction.Mode := ⟨false, tL, t⟩
  let II := PRFPRNG.prngIface KC Γ CCoins T I KR RSt K SS RS M E sampKR sampKC sampCCoins sampI sampK
  have := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  refine ⟨init_finish_le_step (k1 := 5) (a1 := 0) (b1 := 5000) ?_
      (privOut_finish_le q qep t tL (fun {Γ''} => @Comp.sample _ _ _ OO_cka II Γ'' CKA.CKASamp.bit .unit)
        (by simp only [Comp.cost, Expr.cost, II]; decide)
        (by simp only [compExcessUB_sample, exprExcessUB_unit, ckaSampC]; decide) ht htL1)
      (by decide) (by decide) (by decide),
    implEC_compCostW_le_fig8AtomicStepBound _ q qep mo ht htL1
      ((hooksPRNGC_costBounded (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B mo).mono (by dsimp only [mo, SM.Construction.Mode.tH]; omega))
      ((hooksPRNGC_excessBounded (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B B mo).mono (by omega) (by decide) (by dsimp only [B]; omega))⟩
  dsimp only [P, SM.Construction.redPRNGPrivProg]
  have hiC0 := initPRNGEStateC_cost_le (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) mo (Expr.v0 : Expr OO_cka [.bool, .unit] _)
  have hiE0 := initPRNGEStateC_excessUB_le (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) B mo (Expr.v0 : Expr OO_cka [.bool, .unit] _)
  exact compCostW_le_of_parts
    (a := 2 * ReductionDsl.bits t + 3 * ReductionDsl.bits (healEpoch tL) + 930) (b := 3300)
    (samp_bind_ret_pair_unit_cost_le rfl rfl hiC0 (by simp only [v0_cost]; dsimp only [mo, SM.Construction.Mode.tH]; omega))
    (samp_bind_ret_pair_unit_excess_le _ _ _ rfl hiE0 (by simp only [exprExcessUB_v0, ckaSampC]; decide))
    (by omega)

lemma redFSPrivCoinProg_parts_le (q qep t : ℕ) (tL : Option ℕ)
    (ht : t < qep + 2) (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) t) :
    let L := q + 1
    let B := (q + 1) * (maxForwardJumps + 1)
    let P := SM.Construction.redFSPrivCoinProg (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
      (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L B 1 qep maxForwardJumps tL t
    compCostW (ckaOpC B) ckaSampC fsQueryC P.init +
        compCostW (ckaOpC B) ckaSampC fsQueryC P.finish + 100000 ≤ fig8AtomicStepBound q qep ∧
      compCostW (ckaOpC B) ckaSampC fsQueryC P.handle + 200000 ≤ fig8AtomicStepBound q qep := by
  intro L B P; obtain ⟨htL1, htL2⟩ := targetsL_bounds htL
  let mo : SM.Construction.Mode := ⟨false, tL, t⟩
  have := bits_le_bits_qep_add (x := t) (qep := qep) (by omega)
  have := bits_le_bits_qep_add (x := healEpoch tL) (qep := qep) (by omega)
  refine ⟨init_finish_le_step (k1 := 4) (a1 := 500) (b1 := 8000) (k2 := 0) (a2 := 0) (b2 := 300) ?_
      (compCostW_le_of_parts (a := 10) (b := 210)
        (by simp only [P, SM.Construction.redFSPrivCoinProg, Comp.cost, Expr.cost]; decide)
        (by simp only [P, SM.Construction.redFSPrivCoinProg, compExcessUB_sample, exprExcessUB_unit, ckaSampC]; decide)
        (by omega))
      (by decide) (by decide) (by decide),
    implEC_compCostW_le_fig8AtomicStepBound _ q qep mo ht htL1
      ((hooksFSC_costBounded_linear (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B mo 0).mono (by dsimp only [mo, SM.Construction.Mode.tH]; omega))
      (hooksFSC_excessBounded (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B L B mo 0)⟩
  dsimp only [P, SM.Construction.redFSPrivCoinProg]
  have hiC0 := initFSEStateC_cost_le (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) L mo 0 ((.bool false) : Expr OO_cka [.unit] _)
  have hiE0 := initFSEStateC_excessUB_le (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK) B L mo 0 ((.bool false) : Expr OO_cka [.unit] _)
  exact compCostW_le_of_parts
    (a := 200 * L + 12 * 1 + 2 * ReductionDsl.bits t + 2 * ReductionDsl.bits (healEpoch tL) + 2030)
    (b := 200 * L + 5100)
    (by simp only [Comp.cost, Expr.cost, v0_cost] at hiC0 ⊢; dsimp only [mo, SM.Construction.Mode.tH] at hiC0; omega)
    (by simp only [compExcessUB_bind, compExcessUB_ret, exprExcessUB_pair, exprExcessUB_unit,
          exprExcessUB_v0, exprExcessUB_bool] at hiE0 ⊢; dsimp only [mo] at hiE0; omega)
    (by omega)

end EngineWeightedBounds

end Computational.Proofs.ReductionDsl.Fig8WeightedParts
