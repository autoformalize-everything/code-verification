/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeSigEval -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game

/-!
# Cost and Query Bounds for `sigReductionAuthDslAdv` and `sigReductionAuthDslAdv2`

Establishes step-cost, AST-size, and primitive/signing query-budget bounds (`SigEufCmaAdv.Bounded`)
for the `ReductionDsl` `SigEufCma` reductions `sigReductionAuthProg` and `sigReductionAuthProg2`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open OracleSpec OracleComp

theorem sigReductionAuthProg_primQueries_le_budget (S : Setup) (b : QueryBudget) (K : Nat) :
    (sigReductionAuthProg S K).totalQueries sigPrimW sigWS b.q_total ≤ primQueryBudget S b := by
  have h := sigReductionAuthProg_totalQueries_prim_le S K b.q_total
  unfold primQueryBudget
  nlinarith

abbrev sigReductionAuthDslProg2 (S : Setup) (b : QueryBudget) :=
  sigReductionAuthProg2 S b.q_total

theorem sigHandleDsl_cost_le_tight (S : Setup) (K : Nat) :
    (sigHandleDsl S K).cost ≤ 365415 + 16915 * K + 3296 * min K S.N_dh := by
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  simp only [sigHandleDsl, sigStepC, extractC_costUB, wrapC_costUB, initPrinB_costUB, corruptB_costUB,
    genSpkB_costUB, genOpkB_costUB, registerB_costUB, roB_costUB, roRootB_costUB, sendB_costUB,
    recvB_true_costUB, recvB_false_costUB, bindV, letV, caseOptV, caseSumV, eFind, eAny, eMap,
    natEq, nat2Eq, stSecb, stHasWon, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN,
    stKyb, stSOE, stSNE, stROE, stRNE, stRo, stRoot, stAdv, stMk, stUpd, peSecIKA0, peIkAPk,
    peSecIKAsign, peIkSignPk, peMk, peUpd, sbMk, buMk, aNone, aInitPrin, aBundle,
    Comp.costUB_liftChal, Comp.costUB_letC, costUB_encEC, costUB_encKEM, costUB_litBytes,
    costUB_u32OfNat, costUB_sampleBytes32, costUB_sampleRandom64C, costUB_queryPrim,
    costUB_queryPrimC, costUB_queryChal_sigFrag, Ty.wd, PNat.val_ofNat, List.length_nil,
    bits_0, bits_1, v, Comp.costUB, Expr.costUB]; omega

theorem sigInit2Dsl_cost_le (S : Setup) (K : Nat) :
    (sigInit2Dsl S K).cost ≤ 60 + Nat.log 2 S.N_dh + K := by
  unfold sigInit2Dsl
  split_ifs with h0
  · simp only [emptyAuthStE, stMk, Comp.cost, Expr.cost, bits_0]
    omega
  · have hLogId : Nat.log 2 S.N_id ≤ Nat.log 2 S.N_dh := Nat.log_mono_right (by unfold Setup.N_dh; omega)
    have hLogMin : Nat.log 2 (min K S.N_spk_tot) ≤ K :=
      le_trans (Nat.log_mono_right (Nat.min_le_left K S.N_spk_tot)) (Nat.log_le_self 2 K)
    simp only [emptyAuthStE, stMk, bindV, cost_sampleIndexC, cost_sampleBoolC, cost_v, Comp.cost, Expr.cost, bits]
    omega

theorem sigFinish2Dsl_cost_le (S : Setup) : (sigFinish2Dsl S).cost ≤ 1650 := by
  unfold sigFinish2Dsl
  split_ifs
  · simp only [cost_litBytes, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil]
    omega
  · simp only [eCaseOpt, cost_litBytes, cost_v, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil]
    omega

/-- Step-cost bound for `sigReductionAuthDslProg2` with 2x headroom for atomic lifting. -/
theorem sigReductionAuthDslProg2_two_mul_totalCost_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    2 * (sigReductionAuthDslProg2 S b).totalCost b.q_total + 4000 * b.q_total ≤
      _root_.SignalPqxdh.Security.stepCostBudget S b := by
  dsimp only [sigReductionAuthDslProg2, CostedReduction.totalCost, sigReductionAuthProg2, authCodec]
  simp only [pqChalIface_uCost]
  have hI := sigInit2Dsl_cost_le S b.q_total
  have hH := sigHandleDsl_cost_le_tight S b.q_total
  have hF := sigFinish2Dsl_cost_le S
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le _ _)
  generalize b.q_total = q at hI hH ⊢
  set M_dh := min q S.N_dh
  set M_sess := min q S.N_sess_tot
  set L_dh := Nat.log 2 S.N_dh
  set L_sess := Nat.log 2 S.N_sess_tot
  have hMul := Nat.mul_le_mul_left q (show max 1 ((sigHandleDsl S q).cost + 32) ≤
    365447 + 16915 * q + 3296 * M_dh by omega)
  cases q with
  | zero => omega
  | succ m =>
    nlinarith [Nat.zero_le (m * M_dh), Nat.zero_le (m * M_sess), Nat.zero_le (M_dh ^ 2),
      Nat.zero_le (M_dh * M_sess), Nat.zero_le (m * L_dh), Nat.zero_le (m * L_sess)]

private theorem ah2_bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

section Ah2SizeHelpers

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] eufCmaSignOracle

private theorem ah2_pqxdhOps_opSize (o : pqxdhOps.Op) : pqxdhOps.opSize o = 0 := by cases o <;> rfl
private theorem ah2_pqxdhOps_opSize_inl (o : pqBytesOps.Op) : pqxdhOps.opSize (.inl o) = 0 := rfl
private theorem ah2_pqxdhOps_opSize_inr (o : pqU32Ops.Op) : pqxdhOps.opSize (.inr o) = 0 := rfl
private theorem ah2_liftChal_size {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) : (Comp.liftChal (C := C) c).size = c.size := by
  induction c <;> simp_all [Comp.liftChal, Comp.size, pqChalIface, pqPrimIface]

local macro "ah2_size_simp" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (config := { maxSteps := 2000000 }) only [
    v, bindV, letV, Comp.letC, caseOptV, caseSumV, findMV, anyMV, mapMV, foldMV,
    eLet, eCaseOpt, eCaseSum, eFind, eAny, eMap,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd,
    Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded,
    Expr.litBytes, Expr.bytesAppend, Expr.bytesCons, Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop,
    Expr.bytesLen, Expr.bytesBeq, Expr.bytesVarint, Expr.u32OfNat, Expr.u32Beq,
    Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.foldBoundedM, Comp.sampleBool, Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleIndex, Comp.queryPrim, Comp.sampleBoolC, Comp.sampleBytes32C, Comp.sampleRandom64C,
    Comp.sampleDrKey96C, Comp.sampleIndexC, Comp.queryPrimC, Comp.queryChal,
    encEC, encKEM, ah2_liftChal_size, Comp.size, Expr.size,
    ah2_pqxdhOps_opSize, ah2_pqxdhOps_opSize_inl, ah2_pqxdhOps_opSize_inr,
    bits_0, bits_1, ↓reduceIte, Bool.false_eq_true, $extra,*]
  try dsimp only [pqxdhOps, Ops.sum, pqBytesOps, pqU32Ops, Sum.elim]))

set_option linter.unusedSimpArgs false in
private theorem ah2_firstMsgADE_size {Γ : List (Ty pqSig)}
    (ikA ikB eph : Expr pqxdhOps Γ (B 32)) (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).size = ikA.size + ikB.size + eph.size + 3 * pq.size + 36 := by
  ah2_size_simp [firstMsgADE, pbBytesField]
  omega

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- Syntactic AST size bound for `sigReductionAuthProg2`, independent of `S`. -/
theorem sigReductionAuthProg2_size_le (S : Setup) (K : Nat) :
    (sigReductionAuthProg2 S K).size ≤ 85 * bits K + 12000 := by
  have hI : (sigInit2Dsl S K).size ≤ bits K + 60 := by
    have hb := ah2_bits_mono (Nat.min_le_left K S.N_spk_tot)
    unfold sigInit2Dsl
    split_ifs <;> (ah2_size_simp [emptyAuthStE, stMk]; omega)
  have hF : (sigFinish2Dsl S).size ≤ 30 := by
    unfold sigFinish2Dsl
    split_ifs <;> (ah2_size_simp []; omega)
  have hH : (sigHandleDsl S K).size ≤ 80 * bits K + 11900 := by
    have hb1 := ah2_bits_mono (Nat.min_le_left K S.N_dh)
    have hb2 : bits (K.min S.N_dh) ≤ bits K := hb1
    have hb_consts : bits 32 = 6 ∧ bits 64 = 7 ∧ bits 96 = 7 ∧ bits 128 = 8 ∧ bits 160 = 8 ∧ bits 192 = 8 := by decide
    ah2_size_simp [
      sigHandleDsl, sigStepC, extractC, wrapC,
      initPrinB, corruptB, genSpkB, genOpkB, registerB, sendC, sendB, recvTailC, recvB, roB, roRootB,
      findHonestC, isAdvRegC, isGameSpkC, isGameOpkC, koskBundleOkC, koskSenderOkC,
      resolveSigPkC, honestPeerC, hkdfOrRoC, rootRoC,
      stSecb, stHasWon, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN, stKyb,
      stSOE, stSNE, stROE, stRNE, stRo, stRoot, stAdv, stMk, stUpd,
      seSid, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon,
      seEkASk, seEphASk, seFresh, seChal, seMk, pmHdr, pmEphAPk, pmPqMsg, pmAeadCt, pmMk, pmUpd,
      peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
      sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk,
      oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd,
      buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk, buUpd,
      hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk, hdUpd,
      aNone, aInitPrin, aPk, aCorr, aBundle, aSendFresh, aSendUnfresh, aRecvHonest, aRecvUnfresh,
      aDrKey, aRootKdf, rs, ah2_firstMsgADE_size, bytes2Eq, emptyAuthStE,
      isSomeE, getDBytes, optFst, optSnd, dhOptNZ, guardE, kyberCheckE,
      natEq, nat2Eq, nat3Eq, optBytesEq, optU32Eq, sidEq, kyberEq, nonZero32, buildSecretsE, eLet2]
    omega
  change (sigInit2Dsl S K).size + (sigHandleDsl S K).size + (sigFinish2Dsl S).size ≤ _
  omega

end Ah2SizeHelpers

theorem sigReductionAuthDslProg2_size_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (sigReductionAuthDslProg2 S b).size ≤
      12000 + 85 * bits (_root_.SignalPqxdh.Security.stepCostBudget S b) := by
  have hP := sigReductionAuthProg2_size_le S b.q_total
  have hq : bits b.q_total ≤ bits (_root_.SignalPqxdh.Security.stepCostBudget S b) :=
    ah2_bits_mono (le_trans (by have : b.q_total ≤ (b.q_total + 1) * (b.q_total + 1) := by nlinarith
                                have := Nat.le_mul_of_pos_left ((b.q_total + 1) * (b.q_total + 1)) (show 0 <
                                  2 ^ 16 by decide)
                                rw [← Nat.mul_assoc] at this; omega)
      (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _))
  dsimp only [sigReductionAuthDslProg2] at hP ⊢
  omega

theorem sigReductionAuthProg2_primQueries_le_budget (S : Setup) (b : QueryBudget) (K : Nat) :
    (sigReductionAuthProg2 S K).totalQueries sigPrimW sigWS b.q_total ≤ primQueryBudget S b := by
  have hI : (sigInit2Dsl S K).queries sigPrimW sigWS = 0 := by
    unfold sigInit2Dsl
    split_ifs <;> simp [bindV, Comp.sampleIndexC, Comp.sampleBoolC, sigWS, Comp.queries]
  have hF : (sigFinish2Dsl S).queries sigPrimW sigWS = 0 := by
    unfold sigFinish2Dsl
    split_ifs <;> simp [Comp.queries]
  have h : (sigReductionAuthProg2 S K).totalQueries sigPrimW sigWS b.q_total =
      (sigReductionAuthProg S K).totalQueries sigPrimW sigWS b.q_total := by
    simp [CostedReduction.totalQueries, sigReductionAuthProg2, sigReductionAuthProg,
      hI, hF, sigInitDsl_queries_prim, sigFinishDsl_queries_prim]
  rw [h]
  exact sigReductionAuthProg_primQueries_le_budget S b K

theorem sigReductionAuthDslProg2_totalPrimQueries_le (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    (sigReductionAuthDslProg2 S b).totalQueries sigPrimW sigWS b.q_total ≤
      (sigReductionAuthDslAdv2 S b A).q_prim :=
  sigReductionAuthProg2_primQueries_le_budget S b b.q_total

theorem sigReductionAuthProg2_primBounded (S : Setup) (K q : Nat)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool)
    (hA : ∀ u, (A u).IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := authSpec S)) q) (pk : Bytes) :
    ((sigReductionAuthProg2 S K).eval A pk).IsQueryBoundP
      (fun q => SignalPqxdh.isPrimQuery q = true)
      ((sigReductionAuthProg2 S K).totalQueries sigPrimW sigWS q) :=
  CostedReduction.queryBound_eval (sigReductionAuthProg2 S K)
    (fun q => SignalPqxdh.isPrimQuery q = true) sigPrimW sigWS
    (fun g _ hg => by cases g with | inl _ => exact le_rfl | inr _ => cases hg)
    (fun n => (isQueryBoundP_query_iff (spec := PrimBaseSpec + eufCmaSignOracle.spec)
      (fun q => SignalPqxdh.isPrimQuery q = true) (Sum.inl (Sum.inl n)) 0).2 fun h => by cases h)
    A q hA pk

theorem sigInit2_potOK_pub (S : Setup) (K : Nat) (pk : (B 32).denote) :
    PotOK isSigChalQ (fun p : (Ty.prod .unit sigStTy).denote => sigPot p.2)
      ((sigInit2Dsl S K).eval (.cons pk .nil)) (2 * S.N_spk_tot) := by
  unfold sigInit2Dsl
  split_ifs with h0
  · exact potC_ret _ _ (by simp [sigPot, Expr.eval])
  · unfold bindV
    refine potC_bind sigChalW sigWS hwSigChal hUSigChal _ _ _ (r := 2 * S.N_spk_tot)
      (fun _ => potC_bind sigChalW sigWS hwSigChal hUSigChal _ _ _ (r := 2 * S.N_spk_tot)
        (fun _ => potC_ret _ _ (by simp only [sigPot, Expr.eval]; have := Nat.min_le_right K S.N_spk_tot; omega))
        (by simp [Comp.sampleBoolC, Comp.queries, sigWS]))
      (by simp [Comp.sampleIndexC, Comp.queries, sigWS])

theorem sigReductionAuthProg2_chalBounded_pub (S : Setup) (K : Nat)
    (A : Unit → OracleComp (unifSpec + authSpec S) Bool) (pk : Bytes) :
    ((sigReductionAuthProg2 S K).eval A pk).IsQueryBoundP isSigChalQ (2 * S.N_spk_tot) := by
  unfold CostedReduction.eval CostedReduction.impl
  exact PotOK.toQueryBound (B := fun _ => 0)
    (PotOK.bindPot (sigInit2_potOK_pub S K pk) fun as =>
      PotOK.bindPot (B₁ := fun x : Bool × sigStTy.denote => sigPot x.2)
        (potOK_simulateQ_handlerImpl sigPot hUSigChal (sigReductionAuthProg2 S K).handle
          (fun q s => sigHandle_potOK S K s q) (A as.1) as.2)
        fun _ => by
          dsimp only [sigReductionAuthProg2, sigFinish2Dsl]
          split_ifs <;> exact potC_ret _ _ (Nat.zero_le _))
    (fun _ => rfl)

theorem sigReductionAuthDslAdv2_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : (sigReductionAuthDslAdv2 S b A).Bounded := by
  have hA : ∀ u : Unit, A.1.run.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := authSpec S)) b.q_total :=
    fun _ => by
      convert SignalPqxdh.QueryBounded.auth_total A.2 using 1
      funext q
      cases q <;> simp [_root_.ReductionDsl.isGameQuery, SignalPqxdh.isGameQuery]
  exact ⟨sigReductionAuthProg2_chalBounded_pub S b.q_total (fun _ => A.1.run),
    fun pk => (sigReductionAuthProg2_primBounded S b.q_total b.q_total (fun _ => A.1.run) hA pk).mono
      (sigReductionAuthDslProg2_totalPrimQueries_le S b A)⟩

end SignalPqxdh.Security.ReductionDsl.AuthHs
