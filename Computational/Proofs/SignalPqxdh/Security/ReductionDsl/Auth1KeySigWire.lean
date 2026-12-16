/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigStepBounds -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeyGapDhBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigSessionSplit
import Computational.Proofs.SignalPqxdh.Security.Auth1KeySigSigBound
import Computational.Proofs.ReductionDsl.GRedBoundedOfBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
import Computational.Proofs.ReductionDsl.Size
public import Computational.Proofs.SignalPqxdh.Security.ReductionsAuth1KeySig -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigTotals

/-!
# One-Key `Auth` `GapSigEufCma` `ReductionDsl` Adversary Wiring

**Checked by Lean.** Defines `sigAuth1KeyDslAdv` from `sigAuth1KeyDslProg` and proves that it
equals the shallow reduction `sigReductionAuth1Key` with identical `GapSigEufCma` advantage and
`Bounded` compliance. Also establishes static step-cost, query-count, program-size, and output
block-size bounds for `sigAuth1KeyDslProg`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open Proofs.SignalPqxdh.Security
open OracleSpec OracleComp

/-- The context-generic `a1gStepC` bounds consumed by the sig program bounds. -/
structure A1gStepBounds (S : Setup) (K : Nat) : Prop where
  cost : A1gStepCostUB S K (365000 + 30000 * K + 10000 * S.N_dh)
  sig  : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight 2
  ddh  : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (5 * K)
  prim : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (174 + S.N_dh * 30)

/-- The `ReductionDsl` one-key `Auth` `GapSigEufCma` adversary (definitionally `(R.eval).sig b A`
    whenever `R.sig b = sigAuth1KeyDslProg S b`). -/
@[expose] def sigAuth1KeyDslAdv (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : GapSigEufCmaAdv where
  run pk := (sigAuth1KeyDslProg S b).eval (fun _ => A.1.run) pk
  q_sig := 2 * min S.N_spk_tot S.N_recv
  q_ddh := authGdhQueryBudget S b
  q_prim := gdhPrimQueryBudget S b

/-- The DSL adversary equals the shallow `sigReductionAuth1Key`. -/
theorem sigAuth1KeyDslAdv_eq (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) :
    sigAuth1KeyDslAdv S b A = sigReductionAuth1Key S b A := by
  unfold sigAuth1KeyDslAdv sigReductionAuth1Key
  congr 1
  funext pk
  exact sigAuth1KeyProg_eval_eq S b A pk

theorem GapSigEufCma_sigAuth1KeyDslAdv (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    GapSigEufCma P isValidDhTriple (sigAuth1KeyDslAdv S b A) =
      GapSigEufCma P isValidDhTriple (sigReductionAuth1Key S b A) := by
  rw [sigAuth1KeyDslAdv_eq]

theorem sigAuth1Key_sig_le (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (S : Setup) (b : QueryBudget) (A : BoundedAdv (AuthAdversary S) b) :
    GapSigEufCma P isValidDhTriple (sigReductionAuth1Key S b A) ≤
      GapSigEufCma P isValidDhTriple (sigAuth1KeyDslAdv S b A) :=
  (GapSigEufCma_sigAuth1KeyDslAdv P isValidDhTriple S b A).ge

theorem sigAuth1KeyDslProg_totalDdhQueries_le_of (S : Setup) (b : QueryBudget)
    (hG : A1gStepBounds S b.q_total) :
    (sigAuth1KeyDslProg S b).totalQueries
      SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤
        5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  sigAuth1KeyProg_totalDdhQueries_le_of S b hG.ddh

private theorem isQueryBoundP_sigReductionAuth1Key_ddh (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hG : A1gStepBounds S b.q_total) (pk : Bytes) :
    ((sigAuth1KeyDslProg S b).eval (fun _ => A.1.run) pk).IsQueryBoundP
      (fun q => isDdhChalQuery q = true) (authGdhQueryBudget S b) := by
  let B_quad := (4 * min b.q_ro b.q_total + min b.q_roRoot b.q_total) *
      min (min b.q_on b.q_total) S.N_sess_tot +
    3 * min (min b.q_on b.q_total) S.N_sess_tot * (min (min b.q_on b.q_total) S.N_sess_tot - 1)
  by_cases hLe : 5 * b.q_total ^ 2 ≤ B_quad
  · refine (sigAuth1KeyProg_ddhBounded S b.q_total b.q_total (fun _ => A.1.run)
        (authAdv_gameBound S b A) pk).mono
      (le_trans (sigAuth1KeyDslProg_totalDdhQueries_le_of S b hG) ?_)
    unfold authGdhQueryBudget
    dsimp only [B_quad] at hLe ⊢
    rw [Nat.min_eq_left hLe]
  · rw [sigAuth1KeyProg_eval_eq S b A pk]
    refine (isQueryBoundP_sigReductionAuth1Key_ddh_shallow S b A pk).mono ?_
    unfold authGdhQueryBudget
    dsimp only [B_quad] at hLe ⊢
    rw [Nat.min_eq_right (Nat.le_of_not_le hLe)]
    omega

theorem sigAuth1KeyDslAdv_bounded_of (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) (hG : A1gStepBounds S b.q_total) :
    (sigAuth1KeyDslAdv S b A).Bounded :=
  ⟨fun pk => by dsimp only [sigAuth1KeyDslAdv]; rw [sigAuth1KeyProg_eval_eq S b A pk]
                exact isQueryBoundP_sigReductionAuth1Key_sig S b A pk,
   isQueryBoundP_sigReductionAuth1Key_ddh S b A hG,
   sigAuth1KeyProg_primBounded_gdhPrimQueryBudget S b.q_total b A⟩

theorem a1gStepBounds (S : Setup) (K : Nat) : A1gStepBounds S K where
  cost := fun st q => a1gStepC_costUB_le S K st q
  sig  := fun st q => a1gStepC_queries_sig_le S K st q
  ddh  := fun st q => a1gStepC_queries_ddh_le S K st q
  prim := fun st q => a1gStepC_queries_prim_le S K st q

/-- `sigAuth1KeyDslAdv` satisfies its declared `GapSigEufCmaAdv` query budgets. -/
theorem sigAuth1KeyDslAdv_bounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (AuthAdversary S) b) : (sigAuth1KeyDslAdv S b A).Bounded :=
  sigAuth1KeyDslAdv_bounded_of S b A (a1gStepBounds S b.q_total)

section Auth1KeySigSizeAndWhen

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle

private theorem a1s_pqxdhOps_opSize (o : pqxdhOps.Op) : pqxdhOps.opSize o = 0 := by cases o <;> rfl
private theorem a1s_pqxdhOps_opSize_inl (o : pqBytesOps.Op) : pqxdhOps.opSize (.inl o) = 0 := rfl
private theorem a1s_pqxdhOps_opSize_inr (o : pqU32Ops.Op) : pqxdhOps.opSize (.inr o) = 0 := rfl
private theorem a1s_liftBase_size {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) : (KeyInd.liftBase (C := C) c).size = c.size := by
  induction c <;> simp_all [KeyInd.liftBase, Comp.size, pqChalIface, pqPrimIface]
private theorem a1s_liftChal_size {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) : (Comp.liftChal (C := C) c).size = c.size := by
  induction c <;> simp_all [Comp.liftChal, Comp.size, pqChalIface, pqPrimIface]

local macro "a1s_size_simp" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp (config := { maxSteps := 4000000 }) only [
    v, bindV, letV, Comp.letC, caseOptV, caseSumV, findMV, anyMV, mapMV, foldMV,
    eLet, eCaseOpt, eCaseSum, eFind, eAny, eMap,
    Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd,
    Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded,
    Expr.litBytes, Expr.bytesAppend, Expr.bytesCons, Expr.bytesWiden, Expr.bytesTakeK, Expr.bytesDrop,
    Expr.bytesLen, Expr.bytesBeq, Expr.bytesVarint, Expr.u32OfNat, Expr.u32Beq,
    Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.foldBoundedM, Comp.sampleBool, Comp.sampleBytes32, Comp.sampleRandom64, Comp.sampleDrKey96,
    Comp.sampleIndex, Comp.queryPrim, Comp.sampleBoolC, Comp.sampleBytes32C, Comp.sampleRandom64C,
    Comp.sampleDrKey96C, Comp.sampleIndexC, Comp.queryPrimC, Comp.queryChal, Comp.queryDdh,
    encEC, encKEM, a1s_liftBase_size, a1s_liftChal_size, KeyInd1KeyGapDh.liftGdhComp_size,
    KeyInd1KeyGapDh.sigChalQ_dsl, Comp.size, Expr.size,
    a1s_pqxdhOps_opSize, a1s_pqxdhOps_opSize_inl, a1s_pqxdhOps_opSize_inr,
    bits_0, bits_1, ↓reduceIte, Bool.false_eq_true, $extra,*]
  try dsimp only [pqxdhOps, Ops.sum, pqBytesOps, pqU32Ops, Sum.elim] at *))

set_option linter.unusedSimpArgs false in
private theorem a1s_firstMsgADE_size {Γ : List (Ty pqSig)}
    (ikA ikB eph : Expr pqxdhOps Γ (B 32)) (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).size = ikA.size + ikB.size + eph.size + 3 * pq.size + 36 := by
  a1s_size_simp [firstMsgADE, pbBytesField]
  omega

private theorem a1s_hb_consts :
    bits 32 = 6 ∧ bits 64 = 7 ∧ bits 96 = 7 ∧ bits 128 = 8 ∧ bits 160 = 8 ∧ bits 192 = 8 ∧ bits 1568 = 11 := by
  decide

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
private theorem a1s_fgStep2C_size_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ a1gParams2Ty) (sim : Var Γ₂ fgSimTy) (q : Var Γ₃ authQueryTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgStep2C (Δ := Δ) S K pa sim q).size ≤ 105 * bits K + 45 * bits (min K S.N_dh) + 18500 := by
  a1s_size_simp [
    fgStep2C, fgInitPrin2C, fgGenSpk2C, fgSend2C, fgRecvC, fgRecvB, fgRoC, fgRoRootC, fgRegisterC,
    onBaseF, sendGuardE, isAdvPowsC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    mkSecretPosC, mkPairPosC, twoSideC, twoSideOptC, ddhEqC, ddhEqOptC, entryMatchesC,
    patchC, rootPatchC, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsMk, fsUpd,
    pa2U, pa2V, pa2Role, pa2TS, pa2Dh1, feP1, feP2, feP3, feP4, feSs, feDk,
    pkP1, pkP2, pkP3, pkP4, pkSs, reRk, rePos, reRk1, reCk, q4, bytesEmpty, slice32, zero32,
    emptySimE, initPrinB, corruptB, genSpkB, genOpkB, registerB, sendC, sendB, recvTailC, recvB,
    roB, roRootB, findHonestC, isAdvRegC, isGameSpkC, isGameOpkC, koskBundleOkC, koskSenderOkC,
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
    aDrKey, aRootKdf, rs, a1s_firstMsgADE_size, bytes2Eq, emptyAuthStE,
    isSomeE, getDBytes, optFst, optSnd, dhOptNZ, guardE, kyberCheckE,
    natEq, nat2Eq, nat3Eq, optBytesEq, optU32Eq, sidEq, kyberEq, nonZero32, buildSecretsE, eLet2]
  have hb_consts := a1s_hb_consts
  omega

set_option linter.unusedSimpArgs false in
private theorem a1s_a1gStep2C_size_le (S : Setup) (K : Nat) {Γs Γq Δ : List (Ty pqSig)}
    [Ext Γs Δ] [Ext Γq Δ] (st : Var Γs a1g2StTy) (q : Var Γq authQueryTy) :
    (a1gStep2C S K (Δ := Δ) st q).size ≤ 115 * bits K + 45 * bits (min K S.N_dh) + 20000 := by
  have hFg := a1s_fgStep2C_size_le S K (Γ₁ := a1gParams2Ty :: Δ) (Γ₂ := fgSimTy :: a1gParams2Ty :: Δ)
    (Γ₃ := Γq) (Δ := .unit :: (.sum RSB .unit) :: .nat :: fgSimTy :: a1gParams2Ty :: Δ) .vz .vz q
  a1s_size_simp [a1gStep2C, a1gPre2C, a1gInitPrin2C, a1gGenSpk2C,
    fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsMk, fsUpd, pa2U, pa2V, pa2Role, pa2TS, pa2Dh1,
    stSecb, stHasWon, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN, stKyb,
    stSOE, stSNE, stROE, stRNE, stRo, stRoot, stAdv, stMk, stUpd,
    peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
    sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk,
    buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
    aNone, aInitPrin, aBundle, natEq, nat2Eq]
  omega

set_option linter.unusedSimpArgs false in
private theorem a1sPreC_size_le_clamped (S : Setup) (K : Nat) {Γs Γq Δ : List (Ty pqSig)}
    [Ext Γs Δ] [Ext Γq Δ] (s : Var Γs a1sStTy) (q : Var Γq authQueryTy) :
    (a1sPreC S K (Δ := Δ) s q).size ≤ 8 * bits K + 4 * bits (min K S.N_dh) + 900 := by
  a1s_size_simp [a1sPreC, a1sSendCheckC, a1sTp, a1sTpk, a1sBase, a1sG, a1sMk, fsBase,
    AuthHs.extractB5C, AuthHs.bundleLenOkE, AuthHs.extractC, honestPeerC, findHonestC,
    stPrin, stSpks, peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk,
    buIkB, buSpkB, buSpkSig, buPqspkB, buPqspkSig, natEq, isSomeE, aNone]
  have hb_consts := a1s_hb_consts
  have hEq : bits (K.min S.N_dh) = bits (min K S.N_dh) := rfl
  omega

set_option linter.unusedSimpArgs false in
private theorem sigAuth1KeyProg_size_le_clamped (S : Setup) (K : Nat) :
    (sigAuth1KeyProg S K).size ≤
      123 * bits K + 49 * bits (min K S.N_dh) + bits (min K (min S.N_spk_tot S.N_recv)) + 21400 := by
  have hP := a1sPreC_size_le_clamped S K (Γs := [a1sStTy, authQueryTy]) (Γq := [a1sStTy, authQueryTy])
    (Δ := [a1sStTy, authQueryTy]) .vz (.vs .vz)
  have hG := a1s_a1gStep2C_size_le S K (Γs := a1g2StTy :: .unit :: (.sum a1sRS .unit) :: [a1sStTy, authQueryTy])
    (Γq := [a1sStTy, authQueryTy]) (Δ := a1g2StTy :: .unit :: (.sum a1sRS .unit) :: [a1sStTy,
      authQueryTy]) Var.vz (.vs .vz)
  have hH : (a1sHandle2Dsl S K).size ≤ 123 * bits K + 49 * bits (min K S.N_dh) + 21100 := by
    a1s_size_simp [a1sHandle2Dsl, a1sStep2C, a1sDelegate2C, a1sCaseAPa2, a1sG, a1sMk, a1sTp, a1sTpk, a1sFg, isSomeE,
      aNone]
    omega
  have hI : (a1sInit2Dsl S K).size ≤ bits (min K (min S.N_spk_tot S.N_recv)) + 200 := by
    a1s_size_simp [a1sInit2Dsl, a1sDummyPa, a1sMk, emptySimE, emptyAuthStE, fsMk, stMk]
    omega
  have hF : a1sFinishDsl.size ≤ 100 := by
    a1s_size_simp [a1sFinishDsl, a1sFg]
    omega
  change (a1sInit2Dsl S K).size + (a1sHandle2Dsl S K).size + a1sFinishDsl.size ≤ _
  omega

/-- Program-size bound for `sigAuth1KeyProg` independent of `S`. -/
theorem sigAuth1KeyProg_size_le_v2 (S : Setup) (K : Nat) :
    (sigAuth1KeyProg S K).size ≤ 173 * bits K + 21400 := by
  have h := sigAuth1KeyProg_size_le_clamped S K
  have hd : bits (min K S.N_dh) ≤ bits K := bits_mono (Nat.min_le_left _ _)
  have hb : bits (min K (min S.N_spk_tot S.N_recv)) ≤ bits K := bits_mono (Nat.min_le_left _ _)
  omega

theorem sigAuth1KeyDslProg_size_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    (sigAuth1KeyDslProg S b).size ≤
      21400 + 195 * bits (_root_.SignalPqxdh.Security.stepCostBudget S b) := by
  unfold sigAuth1KeyDslProg
  have hP := sigAuth1KeyProg_size_le_v2 S b.q_total
  have hq : bits b.q_total ≤ bits (_root_.SignalPqxdh.Security.stepCostBudget S b) :=
    bits_mono (le_trans (by
      have := Nat.le_mul_of_pos_right (2 ^ 16 * (b.q_total + 1)) (show 0 < b.q_total + 1 by omega)
      omega)
      (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
        _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _ _))
  omega

end Auth1KeySigSizeAndWhen

end SignalPqxdh.Security.ReductionDsl.AuthHs
