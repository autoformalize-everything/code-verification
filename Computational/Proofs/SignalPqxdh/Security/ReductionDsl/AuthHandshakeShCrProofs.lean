/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCr -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs -- proof-setup: allow-public-import

/-!
# Cost and Query Bounds for `shcrReductionAuthProg`

Syntactic step-cost and primitive-query bounds for the two-stage `KemShCr` reduction
`shcrReductionAuthProg`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl

theorem bits_le_succ (n : Nat) : bits n ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have := bits_le_self hpos
    omega

theorem nRecvEff_le_N_dh (S : Setup) : nRecvEff S ≤ S.N_dh := by
  unfold nRecvEff Setup.N_dh Setup.N_spk_tot
  split_ifs with h0
  · omega
  · have := Nat.mul_le_mul_right S.N_recv (show 1 ≤ S.N_id by omega)
    omega

local macro "shcr_costUB" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [bindV, letV, caseOptV, caseSumV, eFind, eAny, eCaseOpt, Comp.costUB_letC,
    natEq, nat2Eq, isSomeE, getDBytes, optFst, optSnd,
    stSecb, stHasWon, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN, stKyb,
    stSOE, stSNE, stROE, stRNE, stRo, stRoot, stAdv, stMk, stUpd,
    scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, scMk, scUpd,
    seMk, peSecIKA0, peIkAPk, peSecIKAsign, peCorrupted, sbSpkPk, sbPqspkSk, sbPqspkPk, sbMk,
    buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
    pmHdr, hdMk, hdKemCt, pdSid, pdBu, pdM0, pdM1, pdUI, aNone, aBundle, aSendFresh, aSendUnfresh,
    costUB_bytesLen, costUB_bytesBeq, costUB_litBytes, costUB_encEC, costUB_encKEM, costUB_u32OfNat,
    costUB_sampleBytes32, costUB_sampleRandom64, costUB_queryPrim,
    authMaxMsgLen_val, authMaxWireLen_val, bits_1, bits_4096, Ty.wd, PNat.val_ofNat, List.length_nil,
    Bool.false_eq_true, ite_true, ite_false, costUB_v, Comp.costUB, Expr.costUB, $extra,*]
  try omega))

section CostUBs
set_option linter.unusedSimpArgs false

@[simp] theorem preCheckC_costUB (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (preCheckC (Δ := Δ) S K opk st x).costUB =
      (if opk then 8934 else 8935) + 321 * K + 824 * min K S.N_dh := by
  cases opk <;> shcr_costUB [preCheckC, koskBundleOkC_costUB, findHonestC_costUB, sidEq_costUB]

@[simp] theorem checkSigsC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkSigsC (Δ := Δ) S K st bu).costUB = 3459 + 206 * min K S.N_dh := by
  shcr_costUB [checkSigsC, resolveSigPkC_costUB]

@[simp] theorem finishC_costUB (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishC (Δ := Δ) K st d ks sc).costUB = 74448 + 3772 * K := by
  shcr_costUB [finishC, hkdfOrRoC_true_costUB, rootRoC_costUB, firstMsgADE_costUB, buildSecretsE_costUB]

@[simp] theorem shcrFinC_costUB {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (sid : Expr pqxdhOps Δ sessionIdTy)
    (pqspkPk : Expr pqxdhOps Δ (B 1568)) (sc : Var Γ₂ (.prod (B 32) (B 1568)))
    (out : Var Γ₃ FinTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrFinC s sid pqspkPk sc out).costUB = sid.costUB + pqspkPk.costUB + 158 := by
  shcr_costUB [shcrFinC]

@[simp] theorem onBase_costUB {Γ₁ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RS) :
    (onBase s br).costUB = (br .vz).costUB + 70 := by
  shcr_costUB [onBase]

theorem shcrGenSpkB_costUB_le_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrGenSpkB (Δ := Δ) S K s x).costUB ≤ 25000 + 100 * K := by
  shcr_costUB [shcrGenSpkB, onBase_costUB, genSpkB_costUB]

@[simp] theorem shcrSendC_costUB (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendC (Δ := Δ) S K opk s x).costUB = 90483 + 4093 * K + 1030 * min K S.N_dh := by
  cases opk <;> shcr_costUB [shcrSendC, sendGuardE, preCheckC_costUB, checkSigsC_costUB, finishC_costUB,
    shcrFinC_costUB]

theorem shcrAcceptB_true_costUB_le_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K true s x).costUB ≤ 81000 + 900 * K + 412 * min K S.N_dh := by
  shcr_costUB [shcrAcceptB, onBase_costUB, recvB_true_costUB]

theorem shcrAcceptB_false_costUB_le_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K false s x).costUB ≤ 81000 + 900 * K + 412 * min K S.N_dh := by
  shcr_costUB [shcrAcceptB, onBase_costUB, recvB_false_costUB]

@[simp] theorem tryPauseC_costUB (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (tryPauseC (Δ := Δ) S K opk s x).costUB = 12449 + 321 * K + 1030 * min K S.N_dh := by
  cases opk <;> shcr_costUB [tryPauseC, sendGuardE, preCheckC_costUB, checkSigsC_costUB]

end CostUBs

private theorem caseSumV_costUB_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ Δ : List (Ty pqSig)} {a b c : Ty pqSig} (q : Var Γ (.sum a b)) [Ext Γ Δ]
    (l : Var (a :: Δ) a → Comp pqxdhOps I (a :: Δ) c)
    (r : Var (b :: Δ) b → Comp pqxdhOps I (b :: Δ) c)
    {M N : Nat} (hl : (l .vz).costUB ≤ M) (hr : (r .vz).costUB ≤ N) :
    (caseSumV (v q) l r).costUB ≤ M + N + 2 := by
  simp only [caseSumV, costUB_v, Comp.costUB]
  omega

theorem shcrPostC_costUB_le_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (q : Var Γ₂ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPostC (Δ := Δ) S K s q).costUB ≤ 382000 + 18000 * K + 3000 * min K S.N_dh := by
  unfold shcrPostC
  refine le_trans
    (caseSumV_costUB_le _ _ _ (by simp only [onBase_costUB, initPrinB_costUB]; exact le_rfl) <|
     caseSumV_costUB_le _ _ _ (by simp only [onBase_costUB, corruptB_costUB]; exact le_rfl) <|
     caseSumV_costUB_le _ _ _ (shcrGenSpkB_costUB_le_tight S K _ _) <|
     caseSumV_costUB_le _ _ _ (by simp only [onBase_costUB, genOpkB_costUB]; exact le_rfl) <|
     caseSumV_costUB_le _ _ _ (by simp only [shcrSendC_costUB]; exact le_rfl) <|
     caseSumV_costUB_le _ _ _ (by simp only [shcrSendC_costUB]; exact le_rfl) <|
     caseSumV_costUB_le _ _ _ (shcrAcceptB_true_costUB_le_tight S K _ _) <|
     caseSumV_costUB_le _ _ _ (shcrAcceptB_false_costUB_le_tight S K _ _) <|
     caseSumV_costUB_le _ _ _ (by simp only [onBase_costUB, roB_costUB]; exact le_rfl) <|
     caseSumV_costUB_le _ _ _ (by simp only [onBase_costUB, roRootB_costUB]; exact le_rfl) <|
     caseSumV_costUB_le _ _ _ (by simp only [aNone, costUB_v, Comp.costUB, Expr.costUB]; exact le_rfl) <|
     by simp only [onBase_costUB, registerB_costUB]; exact le_rfl) (by omega)

theorem pauseCheckC_costUB_le_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (q : Var Γ₂ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (pauseCheckC (Δ := Δ) S K s q).costUB ≤ 26000 + 700 * K + 2100 * min K S.N_dh := by
  simp only [pauseCheckC, tryPauseC_costUB, caseSumV, costUB_v, Comp.costUB, Expr.costUB]
  omega

theorem shcr_handlePre_cost_le_tight (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).handlePre.cost ≤ 424000 + 22000 * K + 6000 * min K S.N_dh := by
  dsimp only [shcrReductionAuthProg, authCodec]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  have h1 := pauseCheckC_costUB_le_tight (Δ := [shcrStTy, authQueryTy]) S K (.vz : Var [shcrStTy,
    authQueryTy] shcrStTy) (.vz : Var [authQueryTy] authQueryTy)
  have h2 := shcrPostC_costUB_le_tight (Δ := .opt pauseTy :: [shcrStTy, authQueryTy]) S K (.vz : Var [shcrStTy,
    authQueryTy] shcrStTy) (.vz : Var [authQueryTy] authQueryTy)
  simp only [shcrPreC, bindV, caseOptV, buPqspkB, pdBu, costUB_v, Comp.costUB, Expr.costUB]
  omega

theorem shcr_handlePost_cost_le_tight (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).handlePost.cost ≤ 387000 + 20000 * K + 4500 * min K S.N_dh := by
  dsimp only [shcrReductionAuthProg, authCodec]
  exact Nat.le_trans (Comp.cost_le_costUB _)
    (Nat.le_trans (shcrPostC_costUB_le_tight S K (.vz : Var [shcrStTy,
      authQueryTy] shcrStTy) (.vz : Var [authQueryTy] authQueryTy)) (by omega))

theorem shcr_resume_cost_le (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).resume.cost ≤ 80000 + 4500 * K := by
  dsimp only [shcrReductionAuthProg, authCodec]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  simp only [shcrResumeC, finishC_costUB, shcrFinC_costUB, bindV, letV, Comp.costUB_letC,
    buPqspkB, pdSid, pdBu, scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scMk, scUpd,
    costUB_sampleBytes32, costUB_v, Comp.costUB, Expr.costUB]; omega

theorem shcr_finish_cost_le (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).finish.cost ≤ 100 + 12000 * Q := by
  dsimp only [shcrReductionAuthProg, authCodec]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  simp only [optBytesEq_costUB, shcrExtractC, bindV, findMV, eCaseOpt,
    scTSk, scTPk, scRR, scChosen, rrCt, costUB_bytesBeq, costUB_queryPrim,
    Ty.wd, costUB_v, Comp.costUB, Expr.costUB, PNat.val_ofNat]; omega

private theorem shcr_init_log_bound (S : Setup) (nSend : Nat) (hSendLe : nSend ≤ S.N_sess_tot)
    (hSpk : S.N_spk_tot ≠ 0) :
    Nat.log 2 S.N_id ≤ Nat.log 2 S.N_dh ∧ Nat.log 2 S.N_recv ≤ Nat.log 2 S.N_dh ∧
      Nat.log 2 nSend ≤ Nat.log 2 S.N_sess_tot := by
  have hid : 0 < S.N_id := Nat.pos_of_ne_zero fun h => hSpk (by simp [Setup.N_spk_tot, h])
  have hrecv : 0 < S.N_recv := Nat.pos_of_ne_zero fun h => hSpk (by simp [Setup.N_spk_tot, h])
  exact ⟨Nat.log_mono_right
    (by have := Nat.le_mul_of_pos_right S.N_id hrecv; unfold Setup.N_dh Setup.N_spk_tot; omega),
    Nat.log_mono_right (by have := Nat.le_mul_of_pos_left S.N_recv hid; unfold Setup.N_dh Setup.N_spk_tot; omega),
    Nat.log_mono_right hSendLe⟩

theorem shcr_init_cost_le_tight (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).init.cost ≤
      200 + 4 * Nat.log 2 S.N_dh + 4 * Nat.log 2 S.N_sess_tot := by
  dsimp only [shcrReductionAuthProg, authCodec]
  split_ifs with h0
  · refine Nat.le_trans (Comp.cost_le_costUB _) ?_
    simp only [emptyAuthStE, stMk, scMk, bindV, costUB_sampleBool, costUB_v, Comp.costUB, Expr.costUB, bits_0]
    omega
  · refine Nat.le_trans (Comp.cost_le_costUB _) ?_
    have ⟨hl1, hl2, hl3⟩ := shcr_init_log_bound S S.N_send_tot (by unfold Setup.N_sess_tot; omega)
      (fun h => h0 (by simp [h]))
    have hl0 : Nat.log 2 0 = 0 := rfl
    simp only [emptyAuthStE, stMk, scMk, bindV, costUB_sampleIndex, costUB_sampleBool, costUB_v, Comp.costUB,
      Expr.costUB, bits]
    omega

/-- Clamped one-key init (`shcrInit1KeyC`): same tight bound as `shcr_init_cost_le_tight`,
since `min M S.N_send_tot ≤ S.N_send_tot`. -/
theorem shcrInit1KeyC_cost_le_tight (S : Setup) (M : Nat) :
    (shcrInit1KeyC S M).cost ≤
      200 + 4 * Nat.log 2 S.N_dh + 4 * Nat.log 2 S.N_sess_tot := by
  dsimp only [shcrInit1KeyC]
  split_ifs with h0
  · refine Nat.le_trans (Comp.cost_le_costUB _) ?_
    simp only [emptyAuthStE, stMk, scMk, bindV, costUB_sampleBool, costUB_v, Comp.costUB, Expr.costUB, bits_0]
    omega
  · refine Nat.le_trans (Comp.cost_le_costUB _) ?_
    have ⟨hl1, hl2, hl3⟩ := shcr_init_log_bound S (min M S.N_send_tot)
      (by have := min_le_right M S.N_send_tot; unfold Setup.N_sess_tot; omega) (fun h => h0 (by simp [h]))
    have hl0 : Nat.log 2 0 = 0 := rfl
    simp only [emptyAuthStE, stMk, scMk, bindV, costUB_sampleIndex, costUB_sampleBool, costUB_v, Comp.costUB,
      Expr.costUB, bits]
    omega

theorem shcrInit1KeyC_queries_primW (S : Setup) (M : Nat) :
    (shcrInit1KeyC S M).queries primW primWS = 0 := by
  dsimp only [shcrInit1KeyC]
  split_ifs <;> simp [bindV, Comp.sampleIndex, Comp.sampleBool, primWS, Comp.queries]

theorem shcr_chDone_cost_le (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).chDone.cost ≤ 20 := by
  dsimp only [shcrReductionAuthProg, authCodec]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  simp only [Comp.costUB, Expr.costUB]
  omega

@[simp] theorem preCheckC_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (preCheckC (Δ := Δ) S K opk st x).queries primW primWS = 3 + 8 * min K S.N_dh := by
  simp only [preCheckC, koskBundleOkC_queries, findHonestC_queries, bindV, letV, caseOptV, Comp.queries_letC,
    Comp.queries]
  omega

@[simp] theorem checkSigsC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkSigsC (Δ := Δ) S K st bu).queries primW primWS = 2 + 2 * min K S.N_dh := by
  simp only [checkSigsC, resolveSigPkC_queries, bindV, Comp.queryPrim, primW, Comp.queries]
  omega

@[simp] theorem finishC_queries (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (d : Var Γ₂ pauseTy)
    (ks : Var Γ₃ (.prod (B 32) (.prod (B 32) (B 32))))
    (sc : Var Γ₄ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishC (Δ := Δ) K st d ks sc).queries primW primWS = 12 := by
  simp only [finishC, hkdfOrRoC_true_queries, rootRoC_queries, bindV, letV, caseOptV, Comp.queries_letC,
    Comp.queryPrim, primW, Comp.queries]
  omega

@[simp] theorem shcrFinC_queries {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (sid : Expr pqxdhOps Δ sessionIdTy)
    (pqspkPk : Expr pqxdhOps Δ (B 1568)) (sc : Var Γ₂ (.prod (B 32) (B 1568)))
    (out : Var Γ₃ FinTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrFinC s sid pqspkPk sc out).queries primW primWS = 0 := by
  simp [shcrFinC, letV, caseOptV, Comp.queries]

@[simp] theorem onBase_queries {Γ₁ Δ : List (Ty pqSig)} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RS) :
    (onBase s br).queries primW primWS = (br .vz).queries primW primWS := by
  simp [onBase, bindV, letV, Comp.queries]

@[simp] theorem shcrGenSpkB_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrGenSpkB (Δ := Δ) S K s x).queries primW primWS = 4 := by
  simp [shcrGenSpkB, bindV, caseOptV, Comp.sampleBytes32, Comp.sampleRandom64, Comp.queryPrim, primW, primWS,
    Comp.queries]

@[simp] theorem shcrSendC_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrSendC (Δ := Δ) S K opk s x).queries primW primWS = 18 + 10 * min K S.N_dh := by
  simp only [shcrSendC, preCheckC_queries, checkSigsC_queries, finishC_queries, shcrFinC_queries,
    bindV, letV, caseOptV, Comp.queries_letC, Comp.sampleBytes32, Comp.queryPrim, primW, primWS, Comp.queries]; omega

@[simp] theorem shcrAcceptB_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K true s x).queries primW primWS = 15 + 4 * min K S.N_dh := by
  simp only [shcrAcceptB, onBase_queries, recvB_true_queries, bindV, letV, caseOptV, Comp.queries_letC,
    Comp.queryPrim, primW, Comp.queries]
  omega

@[simp] theorem shcrAcceptB_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K false s x).queries primW primWS = 14 + 4 * min K S.N_dh := by
  simp only [shcrAcceptB, onBase_queries, recvB_false_queries, bindV, letV, caseOptV, Comp.queries_letC,
    Comp.queryPrim, primW, Comp.queries]
  omega

@[simp] theorem tryPauseC_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (s : Var Γ₁ shcrStTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (tryPauseC (Δ := Δ) S K opk s x).queries primW primWS = 5 + 10 * min K S.N_dh := by
  simp only [tryPauseC, preCheckC_queries, checkSigsC_queries, bindV, letV, caseOptV, Comp.queries_letC, Comp.queries]
  omega

theorem shcr_handlePre_queries_le (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).handlePre.queries primW primWS ≤ 91 + 48 * S.N_dh := by
  dsimp only [shcrReductionAuthProg, authCodec]
  simp only [shcrPreC, pauseCheckC, shcrPostC, tryPauseC_queries, shcrGenSpkB_queries, shcrSendC_queries,
    shcrAcceptB_true_queries, shcrAcceptB_false_queries, onBase_queries, initPrinB_queries,
    corruptB_queries, genOpkB_queries, registerB_queries, roB_queries, roRootB_queries,
    bindV, caseOptV, caseSumV, Comp.queries]
  have := Nat.min_le_right K S.N_dh
  omega

theorem shcr_handlePost_queries_le (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).handlePost.queries primW primWS ≤ 81 + 28 * S.N_dh := by
  dsimp only [shcrReductionAuthProg, authCodec]
  simp only [shcrPostC, shcrGenSpkB_queries, shcrSendC_queries, shcrAcceptB_true_queries,
    shcrAcceptB_false_queries, onBase_queries, initPrinB_queries, corruptB_queries,
    genOpkB_queries, registerB_queries, roB_queries, roRootB_queries, caseSumV, Comp.queries]
  have := Nat.min_le_right K S.N_dh
  omega

theorem shcr_resume_queries (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).resume.queries primW primWS = 12 := by
  dsimp only [shcrReductionAuthProg, authCodec]
  simp only [shcrResumeC, finishC_queries, shcrFinC_queries, bindV, letV, Comp.queries_letC,
    Comp.sampleBytes32, primWS, Comp.queries]

theorem shcr_finish_queries (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).finish.queries primW primWS = Q := by
  simp [shcrReductionAuthProg, authCodec, shcrExtractC, bindV, findMV, Comp.queryPrim, primW, Comp.queries]

theorem shcr_init_queries (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).init.queries primW primWS = 0 := by
  dsimp only [shcrReductionAuthProg, authCodec]
  split_ifs <;> simp [bindV, Comp.sampleIndex, Comp.sampleBool, primWS, Comp.queries]

theorem shcr_chDone_queries (S : Setup) (Q K : Nat) :
    (shcrReductionAuthProg S Q K).chDone.queries primW primWS = 0 := by
  simp [shcrReductionAuthProg, authCodec, Comp.queries]

theorem shcrReductionAuthProg_totalQueries_le (S : Setup) (b : QueryBudget) :
    (shcrReductionAuthProg S b.q_total b.q_total).totalQueries primW primWS b.q_total ≤
      primQueryBudget S b := by
  dsimp only [TwoStageCostedReduction.totalQueries]
  have hPre := shcr_handlePre_queries_le S b.q_total b.q_total
  have hPost := shcr_handlePost_queries_le S b.q_total b.q_total
  rw [shcr_init_queries, shcr_chDone_queries, shcr_resume_queries, shcr_finish_queries]
  generalize (shcrReductionAuthProg S b.q_total b.q_total).handlePre.queries primW primWS = qPre at hPre ⊢
  generalize (shcrReductionAuthProg S b.q_total b.q_total).handlePost.queries primW primWS = qPost at hPost ⊢
  unfold primQueryBudget
  generalize b.q_total = q at *
  have hqqH := Nat.mul_le_mul_left q (max_le hPre (by omega : qPost ≤ 91 + 48 * S.N_dh))
  have hMid : max 0 12 = 12 := rfl
  rw [hMid]
  nlinarith

end SignalPqxdh.Security.ReductionDsl.AuthHs
