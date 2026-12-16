/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigTotals
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs
public import Computational.Proofs.SignalPqxdh.CostedTablesCompat -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySig -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.Auth1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh

/-!
# Step-Level Bounds for the One-Key `Auth` Sig Program

**Checked by Lean.** Composes the dispatch-layer bounds of `Auth1KeySigBounds` with context-generic
bounds on `a1gStepC` into total cost and query bounds for `sigAuth1KeyProg`.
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

section
set_option allowUnsafeReducibility true
attribute [implicit_reducible] sigAndDdhOracle gapDhDdhOracle
end

/-- Context-generic cost bound on `a1gStepC`. -/
@[expose] def A1gStepCostUB (S : Setup) (K c : Nat) : Prop :=
  ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ a1gStTy)
    (q : Var Γ₂ authQueryTy), (a1gStepC S K (Δ := Δ) st q).costUB ≤ c

/-- Context-generic query bound on `a1gStepC` for weight `w`. -/
@[expose] def A1gStepQueries (S : Setup) (K : Nat) (w : pqSigAndDdhIface.Tag → ℕ) (c : Nat) : Prop :=
  ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ a1gStTy)
    (q : Var Γ₂ authQueryTy),
    (a1gStepC S K (Δ := Δ) st q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c

variable (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}

theorem a1sDelegateC_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegateC S K (Δ := Δ) s q).costUB ≤ c + 1000 := by
  simp only [a1sDelegateC, bindV, letV, Comp.letC, a1sG, a1sMk, a1sTp, a1sTpk, a1sFg, v, Comp.costUB, Expr.costUB]
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

theorem a1sDelegateC_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c : Nat} (hG : A1gStepQueries S K w c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegateC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  simp only [a1sDelegateC, bindV, letV, Comp.letC, Comp.queries]
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

theorem a1sStepC_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStepC S K (Δ := Δ) s q).costUB ≤ c + 27000 + 412 * S.N_dh + 8000 * K := by
  have := a1sPreC_costUB_le S K (Δ := Δ) s q
  have := a1sDelegateC_costUB_le S K hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStepC, bindV, caseSumV, isSomeE, a1sFg, aNone, v, Comp.costUB, Expr.costUB]
  omega

theorem a1sStepC_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c p : Nat} (hG : A1gStepQueries S K w c)
    (hPre : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy),
      (a1sPreC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStepC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p + c := by
  have := hPre (Δ := Δ) s q
  have := a1sDelegateC_queries_le S K w hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStepC, bindV, caseSumV, Comp.queries]
  omega

/-! ## Bridges from `a1gStep2C` to `a1gStepC` -/

section Step2Bridges

@[simp] private theorem liftGdhComp_costUB_local :
    ∀ {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqGapDhIface Γ t),
      (KeyInd1KeyGapDh.liftGdhComp c).costUB = c.costUB := by
  intro Γ t c
  induction c with
  | query q _ => rcases q with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [KeyInd1KeyGapDh.liftGdhComp, Comp.costUB]

@[simp] private theorem sigChalQ_dsl_costUB_local (m : ℕ+) {Γ : List (Ty pqSig)} (msg : Expr pqxdhOps Γ (B m)) :
    (KeyInd1KeyGapDh.sigChalQ_dsl m msg).costUB = msg.costUB + (1 + m.val + 0 + 64) := rfl

@[simp] private theorem liftGdhComp_queries_any {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqGapDhIface Γ t) (w : pqSigAndDdhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (KeyInd1KeyGapDh.liftGdhComp c).queries w ws =
      c.queries
    (fun g : pqGapDhIface.Tag => match g with
    | Sum.inl p => w (Sum.inl p)
    | Sum.inr () => w (Sum.inr (Sum.inr ()))) ws := by
  induction c <;> simp_all [KeyInd1KeyGapDh.liftGdhComp, Comp.queries]
  rename_i g _
  rcases g with p | ⟨⟩ <;> rfl

@[simp] private theorem liftChal_queries_any {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) (w : (pqChalIface C).Tag → ℕ) (ws : PSamp → ℕ) :
    (Comp.liftChal (C := C) c).queries w ws = c.queries (fun p => w (.inl p)) ws := by
  induction c <;> simp_all [Comp.liftChal, Comp.queries, pqChalIface, pqPrimIface]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
set_option linter.unusedSimpArgs false in
private theorem a1gStep2C_queries_eq_a1gStepC {Γs₁ Γq₁ Δ₁ Γs₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γs₁ Δ₁] [Ext Γq₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γq₂ Δ₂]
    (st2 : Var Γs₂ a1g2StTy) (q2 : Var Γq₂ authQueryTy) (st1 : Var Γs₁ a1gStTy) (q1 : Var Γq₁ authQueryTy)
    (w : pqSigAndDdhIface.Tag → ℕ) (ws : PSamp → ℕ) :
    (a1gStep2C S K (Δ := Δ₂) st2 q2).queries w ws = (a1gStepC S K (Δ := Δ₁) st1 q1).queries w ws := by
  simp only [a1gStep2C, a1gStepC, a1gPre2C, a1gPreC, a1gInitPrin2C, a1gInitPrinC, a1gGenSpk2C, a1gGenSpkC,
    Comp.letC, Comp.iteC, liftGdhComp_queries_any, liftChal_queries_any,
    fgStep2C, fgStepC, fgInitPrin2C, fgInitPrinC, fgGenSpk2C, fgGenSpkC, fgSend2C, fgSendC,
    fgRecvC, fgRecvB, fgRoC, fgRoRootC, fgRegisterC, onBaseF, corruptB, genOpkB,
    findHonestC, isGameSpkC, isGameOpkC, resolveSigPkC,
    mkSecretPosC, mkPairPosC, twoSideC, twoSideOptC, ddhEqC, ddhEqOptC, entryMatchesC, patchC,
    rootPatchC, isAdvPowsC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    KeyInd1KeyGapDh.sigChalQ_dsl, Comp.queryDdh, Comp.queryChal,
    findMV, anyMV, mapMV, foldMV, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
    Comp.foldBoundedM, Comp.caseOptC, Comp.caseSumC, Comp.sampleBytes32, Comp.sampleRandom64,
    Comp.sampleDrKey96, Comp.sampleBool, Comp.sampleIndex, Comp.queryPrim, Comp.sampleBytes32C,
    Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.sampleBoolC, Comp.sampleIndexC, Comp.queryPrimC,
    bindV, letV, caseOptV, caseSumV, Comp.queries, ite_true, ite_false, Bool.false_eq_true]

local macro "a1s_gstep_cost_simp" : tactic => `(tactic|
  simp only [
    liftGdhComp_costUB_local, sigChalQ_dsl_costUB_local,
    findHonestC_costUB, isGameSpkC_costUB, isGameOpkC_costUB, resolveSigPkC_costUB,
    firstMsgADE_costUB, sidEq_costUB, optU32Eq_costUB, kyberCheckE_costUB,
    fgInitPrinC, fgGenSpkC, fgSendC, fgInitPrin2C, fgGenSpk2C, fgSend2C,
    a1gInitPrinC, a1gGenSpkC, a1gInitPrin2C, a1gGenSpk2C,
    fgRecvC, fgRecvB, fgRoC, fgRoRootC, fgRegisterC, onBaseF, corruptB, genOpkB, sendGuardE,
    mkSecretPosC, mkPairPosC, twoSideC, twoSideOptC, ddhEqC, ddhEqOptC, entryMatchesC, patchC,
    rootPatchC, isAdvPowsC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
    bindV, letV, caseOptV, caseSumV, findMV, eCaseOpt, eCaseSum, eFind, eAny, eMap,
    natEq, nat2Eq, nat3Eq, isSomeE, optFst, optSnd, bytesEmpty, slice32, q4,
    stSecb, stHasWon, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN, stKyb,
    stSOE, stSNE, stROE, stRNE, stRo, stRoot, stAdv, stMk, stUpd, seMk,
    pmHdr, pmEphAPk, pmPqMsg, pmAeadCt, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted,
    peMk, peUpd, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, sbMk, oeOpkSk, oeOpkPk, oeConsumed,
    oeMk, oeUpd, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
    hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk,
    fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsMk, fsUpd,
    paU, paV, paDh1, paTI, paTS, pa2U, pa2V, pa2Role, pa2TS, pa2Dh1,
    feP1, feP2, feP3, feP4, feSs, feDk, pkP1, pkP2, pkP3, pkP4, pkSs, reRk, rePos, reRk1, reCk,
    aNone, aInitPrin, aPk, aCorr, aBundle, aSendFresh, aSendUnfresh, aRecvHonest, aRecvUnfresh,
    aDrKey, aRootKdf, rs, Comp.costUB_liftChal, Comp.letC, Comp.iteC,
    costUB_encEC, costUB_encKEM, costUB_bytesTakeK, costUB_bytesDrop, costUB_bytesLen,
    costUB_bytesBeq, costUB_litBytes, costUB_u32OfNat, costUB_u32Beq, costUB_sampleBytes32,
    costUB_sampleBytes32C, costUB_sampleRandom64C, costUB_sampleDrKey96C, costUB_queryPrim,
    costUB_queryPrimC, costUB_queryDdh, Ty.wd, v, Comp.costUB, Expr.costUB,
    PNat.val_ofNat, F_X25519_length, List.length_nil,
    bits_0, bits_1, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
    ite_true, ite_false, Bool.false_eq_true])

private theorem max_add_le {a₁ a₂ b₁ b₂ c₁ c₂ d : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂ + d) (hc : c₁ ≤ c₂ + d) :
    a₁ + max b₁ c₁ ≤ a₂ + max b₂ c₂ + d := by omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 100000 in
set_option linter.unusedSimpArgs false in
private theorem fgStep2C_costUB_le {Γp₁ Γs₁ Γq₁ Δ₁ Γp₂ Γs₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γq₁ Δ₁] [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γq₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (q2 : Var Γq₂ authQueryTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (q1 : Var Γq₁ authQueryTy) :
    (fgStep2C S K (Δ := Δ₂) pa2 sim2 q2).costUB ≤ (fgStepC S K (Δ := Δ₁) pa1 sim1 q1).costUB + 150 := by
  simp only [fgStep2C, fgStepC, caseSumV, aNone, v, Comp.costUB, Expr.costUB]
  repeat' apply max_add_le le_rfl
  all_goals (try a1s_gstep_cost_simp; try generalize min K S.N_dh = md; try omega)

set_option linter.unusedSimpArgs false in
private theorem a1gPre2C_costUB_le {Γp₁ Γs₁ Γb₁ Γq₁ Δ₁ Γp₂ Γs₂ Γb₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γp₁ Δ₁] [Ext Γs₁ Δ₁] [Ext Γb₁ Δ₁] [Ext Γq₁ Δ₁]
    [Ext Γp₂ Δ₂] [Ext Γs₂ Δ₂] [Ext Γb₂ Δ₂] [Ext Γq₂ Δ₂]
    (pa2 : Var Γp₂ a1gParams2Ty) (sim2 : Var Γs₂ fgSimTy) (sigB2 : Var Γb₂ .nat) (q2 : Var Γq₂ authQueryTy)
    (pa1 : Var Γp₁ paramsTy) (sim1 : Var Γs₁ fgSimTy) (sigB1 : Var Γb₁ .nat) (q1 : Var Γq₁ authQueryTy) :
    (a1gPre2C K (Δ := Δ₂) pa2 sim2 sigB2 q2).costUB ≤ (a1gPreC S K (Δ := Δ₁) pa1 sim1 sigB1 q1).costUB + 70 := by
  simp only [a1gPre2C, a1gPreC, caseSumV, bindV, Comp.iteC, liftGdhComp_costUB_local, eCaseSum,
    pa2Role, paDh1, paTI, natEq, v, Comp.costUB, Expr.costUB]
  repeat' apply max_add_le le_rfl
  all_goals (try a1s_gstep_cost_simp; try omega)

private theorem a1gStep2C_costUB_le_a1gStepC_add {Γs₁ Γq₁ Δ₁ Γs₂ Γq₂ Δ₂ : List (Ty pqSig)}
    [Ext Γs₁ Δ₁] [Ext Γq₁ Δ₁] [Ext Γs₂ Δ₂] [Ext Γq₂ Δ₂]
    (st2 : Var Γs₂ a1g2StTy) (q2 : Var Γq₂ authQueryTy) (st1 : Var Γs₁ a1gStTy) (q1 : Var Γq₁ authQueryTy) :
    (a1gStep2C S K (Δ := Δ₂) st2 q2).costUB ≤ (a1gStepC S K (Δ := Δ₁) st1 q1).costUB + 300 := by
  simp only [a1gStep2C, a1gStepC, letV, Comp.letC, bindV, caseSumV, Comp.iteC,
    liftGdhComp_costUB_local, eCaseSum, eCaseOpt, eFind,
    stPrin, fsBase, peCorrupted, pa2Role, paDh1, paTI, natEq, aNone, v, Comp.costUB, Expr.costUB]
  let Δp₂ := .nat :: fgSimTy :: a1gParams2Ty :: Δ₂
  let Δp₁ := .nat :: fgSimTy :: paramsTy :: Δ₁
  have := a1gPre2C_costUB_le S K (Δ₂ := Δp₂) (Δ₁ := Δp₁)
    (Var.vz : Var (a1gParams2Ty :: Δ₂) a1gParams2Ty) (Var.vz : Var (fgSimTy :: a1gParams2Ty :: Δ₂) fgSimTy)
    (Var.vz : Var Δp₂ .nat) q2
    (Var.vz : Var (paramsTy :: Δ₁) paramsTy) (Var.vz : Var (fgSimTy :: paramsTy :: Δ₁) fgSimTy)
    (Var.vz : Var Δp₁ .nat) q1
  have := fgStep2C_costUB_le S K (Δ₂ := .unit :: (.sum RSB .unit) :: Δp₂) (Δ₁ := .unit :: (.sum RSB .unit) :: Δp₁)
    (Var.vz : Var (a1gParams2Ty :: Δ₂) a1gParams2Ty) (Var.vz : Var (fgSimTy :: a1gParams2Ty :: Δ₂) fgSimTy) q2
    (Var.vz : Var (paramsTy :: Δ₁) paramsTy) (Var.vz : Var (fgSimTy :: paramsTy :: Δ₁) fgSimTy) q1
  omega

end Step2Bridges

private theorem a1sDelegate2C_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegate2C S K (Δ := Δ) s q).costUB ≤ c + 1000 := by
  simp only [a1sDelegate2C, a1sCaseAPa2, bindV, letV, Comp.letC, a1sG, a1sMk, a1sTp, a1sTpk, a1sFg, v, Comp.costUB,
    Expr.costUB]
  have := a1gStep2C_costUB_le_a1gStepC_add S K (Γs₂ := a1g2StTy :: Δ) (Γq₂ := Γ₂) (Δ₂ := a1g2StTy :: Δ)
    (Γs₁ := a1gStTy :: Δ) (Γq₁ := Γ₂) (Δ₁ := a1gStTy :: Δ) Var.vz q Var.vz q
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

private theorem a1sDelegate2C_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c : Nat} (hG : A1gStepQueries S K w c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sDelegate2C S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  simp only [a1sDelegate2C, bindV, letV, Comp.letC, Comp.queries]
  rw [a1gStep2C_queries_eq_a1gStepC S K (Γs₂ := a1g2StTy :: Δ) (Γq₂ := Γ₂) (Δ₂ := a1g2StTy :: Δ)
    (Γs₁ := a1gStTy :: Δ) (Γq₁ := Γ₂) (Δ₁ := a1gStTy :: Δ) Var.vz q Var.vz q]
  have := hG (Γ₁ := a1gStTy :: Δ) (Γ₂ := Γ₂) (Δ := a1gStTy :: Δ) Var.vz q
  omega

private theorem a1sStep2C_costUB_le {c : Nat} (hG : A1gStepCostUB S K c)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStep2C S K (Δ := Δ) s q).costUB ≤ c + 27000 + 412 * S.N_dh + 8000 * K := by
  have := a1sPreC_costUB_le S K (Δ := Δ) s q
  have := a1sDelegate2C_costUB_le S K hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStep2C, bindV, caseSumV, isSomeE, a1sFg, aNone, v, Comp.costUB, Expr.costUB]
  omega

private theorem a1sStep2C_queries_le (w : pqSigAndDdhIface.Tag → ℕ) {c p : Nat} (hG : A1gStepQueries S K w c)
    (hPre : ∀ {Γ₁ Γ₂ Δ : List (Ty pqSig)} [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy),
      (a1sPreC S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (s : Var Γ₁ a1sStTy) (q : Var Γ₂ authQueryTy) :
    (a1sStep2C S K (Δ := Δ) s q).queries w SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ p + c := by
  have := hPre (Δ := Δ) s q
  have := a1sDelegate2C_queries_le S K w hG (Δ := .unit :: (.sum a1sRS .unit) :: Δ) s q
  simp only [a1sStep2C, bindV, caseSumV, Comp.queries]
  omega

/-! ## Handler and total bounds -/

theorem a1s_handle_cost_le {c : Nat} (hG : A1gStepCostUB S K c) :
    (sigAuth1KeyProg S K).handle.cost ≤ c + 27000 + 412 * S.N_dh + 8000 * K :=
  Nat.le_trans (Comp.cost_le_costUB _) (a1sStep2C_costUB_le S K hG (Δ := [a1sStTy, authQueryTy]) _ _)

theorem a1s_handle_sig_le {c : Nat}
    (hG : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight c) :
    (sigAuth1KeyProg S K).handle.queries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  have := a1sStep2C_queries_le S K SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight (p := 0) hG
    (fun s q => (a1sPreC_sigQueries S K s q).le) (Δ := [a1sStTy, authQueryTy])
    (.vz : Var [a1sStTy, authQueryTy] a1sStTy) (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)
  rw [Nat.zero_add] at this
  exact this

theorem a1s_handle_ddh_le {c : Nat}
    (hG : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight c) :
    (sigAuth1KeyProg S K).handle.queries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ c := by
  have := a1sStep2C_queries_le S K SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (p := 0) hG
    (fun s q => (a1sPreC_ddhQueries S K s q).le) (Δ := [a1sStTy, authQueryTy])
    (.vz : Var [a1sStTy, authQueryTy] a1sStTy) (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)
  rw [Nat.zero_add] at this
  exact this

theorem a1s_handle_prim_le {c : Nat}
    (hG : A1gStepQueries S K SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight c) :
    (sigAuth1KeyProg S K).handle.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight ≤ 2 * S.N_dh + 2 + c :=
  a1sStep2C_queries_le S K SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (p := 2 * S.N_dh + 2) hG
    (fun s q => a1sPreC_primQueries_le S K s q) (Δ := [a1sStTy, authQueryTy])
    (.vz : Var [a1sStTy, authQueryTy] a1sStTy) (.vs .vz : Var [a1sStTy, authQueryTy] authQueryTy)

theorem sigAuth1KeyProg_totalCost_le_of (b : QueryBudget)
    (hG : A1gStepCostUB S b.q_total (365000 + 30000 * b.q_total + 10000 * S.N_dh)) :
    (sigAuth1KeyProg S b.q_total).totalCost b.q_total ≤ SignalPqxdh.LegacyCosted.stepCostBudget S b := by
  have hH := a1s_handle_cost_le S b.q_total hG
  have hF := a1s_finish_cost_le S b.q_total
  have hI := a1s_init_cost_le S b.q_total
  change (sigAuth1KeyProg S b.q_total).init.cost +
      b.q_total * max 1 ((sigAuth1KeyProg S b.q_total).handle.cost + 32) +
      (sigAuth1KeyProg S b.q_total).finish.cost ≤ SignalPqxdh.LegacyCosted.stepCostBudget S b
  rw [show max 1 ((sigAuth1KeyProg S b.q_total).handle.cost + 32) =
    (sigAuth1KeyProg S b.q_total).handle.cost + 32 by omega]
  refine le_trans ?_ (SignalPqxdh.LegacyCosted.legacy_le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  have := Nat.mul_le_mul_left b.q_total (show (sigAuth1KeyProg S b.q_total).handle.cost + 32 ≤
    392032 + 38000 * b.q_total + 10412 * S.N_dh by omega)
  nlinarith [Nat.zero_le (b.q_total * S.N_dh), Nat.zero_le (b.q_total * S.N_sess_tot),
    Nat.zero_le (S.N_dh * S.N_sess_tot)]

theorem sigAuth1KeyProg_totalSigQueries_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight 2) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤ 2 * b.q_total := by
  dsimp only [CostedReduction.totalQueries]
  have hI : (sigAuth1KeyProg S b.q_total).init.queries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_init_queries S b.q_total _
  have hF : (sigAuth1KeyProg S b.q_total).finish.queries SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_finish_queries S b.q_total _
  have := Nat.mul_le_mul_left b.q_total (a1s_handle_sig_le S b.q_total hG)
  omega

theorem sigAuth1KeyProg_totalDdhQueries_syn_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (5 * b.q_total)) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤
        5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  dsimp only [CostedReduction.totalQueries]
  have hI : (sigAuth1KeyProg S b.q_total).init.queries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_init_queries S b.q_total _
  have hF : (sigAuth1KeyProg S b.q_total).finish.queries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_finish_queries S b.q_total _
  have := Nat.mul_le_mul_left b.q_total (a1s_handle_ddh_le S b.q_total hG)
  have : b.q_total * (5 * b.q_total) = 5 * b.q_total ^ 2 := by ring
  omega

theorem sigAuth1KeyProg_totalDdhQueries_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight (5 * b.q_total)) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤
        5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot :=
  sigAuth1KeyProg_totalDdhQueries_syn_le_of S b hG

theorem sigAuth1KeyProg_totalPrimQueries_le_of (b : QueryBudget)
    (hG : A1gStepQueries S b.q_total SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight (174 + S.N_dh * 30)) :
    (sigAuth1KeyProg S b.q_total).totalQueries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
      SignalPqxdh.LegacyCosted.samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b := by
  dsimp only [CostedReduction.totalQueries]
  have hI : (sigAuth1KeyProg S b.q_total).init.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_init_queries S b.q_total _
  have hF : (sigAuth1KeyProg S b.q_total).finish.queries SignalPqxdh.LegacyCosted.chalIfacePrimQueryWeight
    SignalPqxdh.LegacyCosted.samplerZeroQueryWeight = 0 := a1s_finish_queries S b.q_total _
  unfold primQueryBudget
  have := Nat.mul_le_mul_left b.q_total (a1s_handle_prim_le S b.q_total hG)
  nlinarith

end SignalPqxdh.Security.ReductionDsl.AuthHs
