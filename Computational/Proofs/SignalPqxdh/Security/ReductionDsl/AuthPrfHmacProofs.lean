/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacDsl -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs -- proof-setup: allow-public-import

/-!
# Cost and Query Bounds for `prfHmacRedProg`

Proves syntactic `.cost`, primitive-query, and challenge-query bounds for `prfHmacRedProg` against
`stepCostBudget` and `primQueryBudget`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthPrfHmac

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security
open SignalPqxdh.Security.ReductionDsl SignalPqxdh.Security.ReductionDsl.AuthPrf
open SignalPqxdh.Security.ReductionDsl.AuthAead
open OracleSpec OracleComp

local macro "hm_max" : tactic => `(tactic| (
  repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  try omega))

section
attribute [local simp] Expr.cost Comp.cost

@[simp] theorem bits_8 : bits 8 = 4 := by decide
@[simp] theorem bits_24 : bits 24 = 5 := by decide
@[simp] theorem bits_firstMsgHdrLen : bits firstMsgHdrLen = 7 := by decide
@[simp] theorem bits_8184 : bits 8184 = 13 := by decide

@[simp] theorem cost_bytesTake {Γ : List PT} (w : ℕ+) (n : Expr pqxdhOps Γ .nat) (x : Expr pqxdhOps Γ (B w)) :
    (bytesTake w n x).cost = n.cost + x.cost + w.val + 2 := by
  simp [bytesTake, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_bytesDrop {Γ : List PT} (w : ℕ+) (n : Expr pqxdhOps Γ .nat) (x : Expr pqxdhOps Γ (B w)) :
    (bytesDrop w n x).cost = n.cost + x.cost + w.val + 2 := by
  simp [bytesDrop, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_widenB_ct {Γ : List PT} (x : Expr pqxdhOps Γ (B 8184)) :
    @Expr.cost pqSig pqxdhOps Γ (B authMaxWireLen) (widenB 8184 8 x) = x.cost + 8192 := by
  dsimp only [widenB, Expr.cost]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.val_ofNat]
@[simp] theorem cost_queryHmacEval {Γ : List PT} (x : Expr pqxdhOps Γ (B 24839)) :
    (queryHmacEval x).cost = x.cost + 24872 := rfl
@[simp] theorem cost_natLe {Γ : List PT} (a b : Expr pqxdhOps Γ .nat) :
    (natLe a b).cost = a.cost + b.cost + 2 := by
  simp [natLe]
  omega
@[simp] theorem etmBodyE_cost {Γ : List PT} (ct : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (etmBodyE ct).cost = 2 * ct.cost + 8470 := by
  simp only [etmBodyE, cost_bytesTake, cost_bytesLen, Expr.cost, bits_8, bits_8192, authMaxWireLen_val]
  omega
@[simp] theorem etmBodyE_widenB_cost {Γ : List PT} (x : Expr pqxdhOps Γ (B 8184)) :
    (etmBodyE (widenB 8184 8 x)).cost = 2 * x.cost + 24854 := by
  dsimp only [etmBodyE, bytesTake, bytesLen, widenB, Expr.cost]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.val_ofNat, bits_8, bits_8192, authMaxWireLen_val]
  omega
@[simp] theorem etmBody24E_cost {Γ : List PT} (ct : Expr pqxdhOps Γ (B 8184)) :
    (etmBody24E ct).cost = 2 * ct.cost + 8461 := by
  simp only [etmBody24E, cost_bytesTake, cost_bytesLen, Expr.cost, PNat.val_ofNat, bits_8, bits_8184]
  omega
@[simp] theorem etmTagE_cost {Γ : List PT} (ct : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (etmTagE ct).cost = 2 * ct.cost + 16694 := by
  simp only [etmTagE, cost_takeKB, cost_bytesDrop, cost_bytesLen, Expr.cost, PNat.val_ofNat, bits_8, bits_8192,
    authMaxWireLen_val]
  omega
@[simp] theorem macInputE_cost {Γ : List PT} (ad : Expr pqxdhOps Γ (B 8318))
    (ct : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (macInputE ad ct).cost = 2 * ad.cost + 2 * ct.cost + 74703 := by
  dsimp only [macInputE, catB, bytesTake, bytesDrop, bytesCons, bytesVarint, bytesLen, Expr.cost]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.val_ofNat, bits_8192, bits_firstMsgHdrLen,
    authMaxWireLen_val]
  omega

@[expose] def initSlotCost (S : Setup) : Nat :=
  max (5 + bits (if S.N_id = 0 then 0 else S.N_send_opk))
    (2 + max (6 + bits S.N_send_opk_tot + bits (if S.N_id = 0 then 0 else S.N_send_no_opk))
      (bits S.N_send_tot))

@[simp] theorem initSlotE_cost (S : Setup) {Γ : List PT} (sid : Expr pqxdhOps Γ sessionIdTy) :
    (initSlotE S sid).cost = sid.cost + initSlotCost S + 1 := by
  simp only [initSlotE, initSlotCost, eCaseSum, v, Expr.cost]
  omega

theorem initSlotCost_le (S : Setup) : initSlotCost S ≤ 10 + S.N_sess_tot := by
  unfold initSlotCost Setup.N_sess_tot Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
  by_cases h : S.N_id = 0
  · simp [h, bits_0]
  · have h1 : S.N_send_opk ≤ S.N_id * S.N_send_opk := by
      simpa using Nat.mul_le_mul_right S.N_send_opk (show 1 ≤ S.N_id by omega)
    have h2 : S.N_send_no_opk ≤ S.N_id * S.N_send_no_opk := by
      simpa using Nat.mul_le_mul_right S.N_send_no_opk (show 1 ≤ S.N_id by omega)
    have := AuthAead.bits_le_succ S.N_send_opk
    have := AuthAead.bits_le_succ (S.N_id * S.N_send_opk)
    have := AuthAead.bits_le_succ S.N_send_no_opk
    have := AuthAead.bits_le_succ (S.N_id * S.N_send_opk + S.N_id * S.N_send_no_opk)
    simp only [h, ite_false]
    omega

theorem bits_le_log_succ (n : Nat) : bits n ≤ Nat.log 2 n + 1 := le_rfl

@[simp] theorem pendFilterE_cost (K : Nat) {Γ₁ Γ : List PT}
    (a : Var Γ₁ (.prod muPendTy (.prod .nat (B 24839)))) [Ext Γ₁ Γ] :
    (pendFilterE K (Γ := Γ) a).cost = 4 + K * 49697 := by
  simp only [pendFilterE, natEq, cost_bytesBeq, v, Expr.cost, PNat.val_ofNat]
  hm_max
@[simp] theorem pendHitE_cost (K : Nat) {Γ₁ Γ : List PT}
    (a : Var Γ₁ (.prod muPendTy (.prod .nat (.prod (B 24839) (B 32))))) [Ext Γ₁ Γ] :
    (pendHitE K (Γ := Γ) a).cost = 3 + K * 49805 := by
  simp only [pendHitE, eAny, natEq, cost_bytesBeq, cost_bytesTake, v, Expr.cost, PNat.val_ofNat, bits_8]
  omega
@[simp] theorem dedupE_cost (K : Nat) {Γ₁ Γ : List PT}
    (xs : Var Γ₁ (.list (.prod .nat (B 24839)))) [Ext Γ₁ Γ] :
    (dedupE K (Γ := Γ) xs).cost = 3 + K * 7 + K ^ 2 * 49690 := by
  simp only [dedupE, natEq, cost_bytesBeq, v, Expr.cost, PNat.val_ofNat]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
  ring
@[simp] theorem hmContX0E_cost {Γ : List PT} (c : Expr pqxdhOps Γ hmSendContTy) :
    (hmContX0E c).cost = 6 * c.cost + 124463 := by
  simp only [hmContX0E, macInputE_cost, etmBodyE_widenB_cost, Expr.cost]
  omega
@[simp] private theorem muKeyIdEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ muKeyIdTy) :
    (muKeyIdEq a b).cost = a.cost + b.cost + 55 := by
  simp only [muKeyIdEq, eLet2, eLet, eCaseSum, sidEq_cost, natEq, v, Expr.cost]
  omega
@[simp] private theorem initKeyIdE_cost (S : Setup) {Γ : List PT} (sid : Expr pqxdhOps Γ sessionIdTy) :
    (initKeyIdE S sid).cost = sid.cost + 7 := by
  simp only [initKeyIdE, eCaseSum, v, Expr.cost, bits_0]
  omega
@[simp] private theorem hmKeyIdC_cost (K : Nat) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod muKeyIdTy muStTy)) :
    (hmKeyIdC K a).cost = a.cost + 127 + K * 59 := by
  simp only [hmKeyIdC, letV, caseOptV, bindV, eFind, muKeyIdEq_cost, muKeys, muChal, muPend, muBad, muMk,
    cost_letC, cost_samplePrim, PSamp.cost, PSamp.ty, Ty.wd, v, Comp.cost, Expr.cost, PNat.val_ofNat]; hm_max
@[simp] theorem hmKeyC_cost (K : Nat) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod .nat muStTy)) :
    (hmKeyC K a).cost = a.cost + 135 + K * 59 := by
  simp only [hmKeyC, letV, hmKeyIdC_cost, cost_letC, v, Expr.cost]
  omega
@[simp] theorem encPostC_cost (K : Nat) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod encContTy (B 32))) :
    (encPostC K a).cost = a.cost + 141209 + K * 99502 := by
  simp only [encPostC, letV, macInputE_cost, etmBodyE_widenB_cost, etmBody24E_cost, pendFilterE_cost,
    pendHitE_cost, muKeys, muChal, muPend, muBad, muMk, cost_letC, cost_catB, cost_takeKB, cost_boolOr,
    v, Comp.cost, Expr.cost, PNat.val_ofNat]; omega
@[simp] private theorem hmEncPreIdC_cost (K : Nat) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreIdC K a).cost = a.cost + 37296 + K * 118 := by
  simp only [hmEncPreIdC, letV, caseOptV, bindV, eFind, muKeyIdEq_cost, natEq, natLt, hmKeyIdC_cost,
    muKeys, muChal, muPend, muBad, muMk, cost_letC, cost_samplePrim, cost_queryPrim, cost_widenB_ct,
    PSamp.cost, PSamp.ty, Ty.wd, v, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val]; hm_max
@[simp] theorem hmEncPreC_cost (K : Nat) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxMsgLen) muStTy))))) :
    (hmEncPreC K a).cost = a.cost + 37309 + K * 118 := by
  simp only [hmEncPreC, letV, hmEncPreIdC_cost, cost_letC, v, Expr.cost]
  omega
@[simp] private theorem hmForgeIdC_cost (K : Nat) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod muKeyIdTy (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))) :
    (hmForgeIdC K a).cost = a.cost + 291310 + K * 177 := by
  simp only [hmForgeIdC, letV, bindV, eCaseOpt, eFind, muKeyIdEq_cost, cost_natLe, isSomeE, hmKeyIdC_cost,
    macInputE_cost, etmBodyE_cost, etmTagE_cost, muKeys, muChal, muPend, muBad, muMk, cost_letC,
    cost_queryPrim, cost_bytesBeq, cost_bytesLen, cost_boolOr, Ty.wd, v, Comp.cost, Expr.cost,
    PNat.val_ofNat, bits_24, bits_8192, authMaxWireLen_val]; hm_max
@[simp] theorem hmForgeC_cost (K : Nat) {Δ : List PT}
    (a : Expr pqxdhOps Δ (.prod .nat (.prod .nat (.prod (B 8318) (.prod (B authMaxWireLen) muStTy))))) :
    (hmForgeC K a).cost = a.cost + 291323 + K * 177 := by
  simp only [hmForgeC, letV, hmForgeIdC_cost, cost_letC, v, Expr.cost]
  omega

@[simp] theorem finishIntC_cost {Δ : List PT} (a : Expr pqxdhOps Δ intFinArgsTy) :
    (finishIntC a).cost = a.cost + 8834 := by
  simp only [finishIntC, letV, isSomeE, optFst, optSnd, eCaseOpt, ahsfHybrid, ahsfRecvCount,
    ahsfMkSaltCache, ahsfSlots, ahsfMkSlots, ahsfUpd, ahsBase, ahsInitKemRecs, ahsRecvKemRecs,
    ahsIdealSessions, ahsMk, ahsUpd, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
    asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys, stMk, stUpd,
    ipUEntry, ipPeer, ipFim, ipFresh, ipIdeal, ipMsgPlain, ipT3, ipKeys6, ipDrKey, ipRks4, ipSalt,
    ipPqMsg, ipAd, ipProv, ipRoC, ipRootC, hdMk, pmMk, seMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
    peIkAPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB, cost_letC, cost_bytesBeq,
    v, Comp.cost, Expr.cost, authMaxMsgLen_val]; hm_max

@[simp] theorem hmPostC_cost (K : Nat) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) :
    (hmPostC K a).cost = a.cost + 158393 + K * 99502 := by
  simp only [hmPostC, letV, bindV, getDBytes, eCaseOpt, encPostC_cost, finishIntC_cost, defaultMsgKeysE,
    defaultMsgKeys_cipherKey_length, defaultMsgKeys_macKey_length, defaultMsgKeys_iv_length,
    cost_letC, cost_litB, v, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil, authMaxWireLen_val]; hm_max

theorem hm_init_cost (S : Setup) (K : Nat) :
    (prfHmacRedProg S K).init.cost = 75 + bits (S.N_send_tot + S.N_recv_tot) := by
  simp only [prfHmacRedProg, hmInitC, bindV, emptyAuthHybridStFixedE, emptyAuthHybridStE, emptyAuthStE,
    emptyAuthSlotStE, emptyMuE, ahsfMk, ahsfMkSlots, assMk, ahsMk, stMk, muMk, cost_sampleChal,
    PSamp.cost, PSamp.ty, Ty.wd, v, Comp.cost, Expr.cost, bits_0]; omega

theorem hmInitCK_cost (S : Setup) (K : Nat) :
    (hmInitCK S K).cost = 75 + bits (min K S.N_send_tot + min K S.N_recv_tot) := by
  simp only [hmInitCK, bindV, emptyAuthHybridStFixedE, emptyAuthHybridStE, emptyAuthStE, emptyAuthSlotStE,
    emptyMuE, ahsfMk, ahsfMkSlots, assMk, ahsMk, stMk, muMk, cost_sampleChal, PSamp.cost, PSamp.ty,
    Ty.wd, v, Comp.cost, Expr.cost, bits_0]; omega

theorem hmInitCK_cost_le (S : Setup) (K : Nat) : (hmInitCK S K).cost ≤ 75 + bits S.N_sess_tot := by
  rw [hmInitCK_cost]
  unfold bits Setup.N_sess_tot
  have := Nat.log_mono_right (b := 2)
    (Nat.add_le_add (Nat.min_le_right K S.N_send_tot) (Nat.min_le_right K S.N_recv_tot))
  omega

theorem hm_finish_cost (S : Setup) (K : Nat) :
    (prfHmacRedProg S K).finish.cost = 35 + K * 24912 + K ^ 2 * 99495 := by
  simp only [prfHmacRedProg, hmFinishC, letV, bindV, mapMV, eMap, eAny, dedupE_cost, pendHitE_cost,
    natLt, muPend, muBad, cost_letC, cost_sampleChal, cost_queryHmacEval, cost_boolOr,
    PSamp.cost, PSamp.ty, Ty.wd, v, Comp.cost, Expr.cost, PNat.val_ofNat]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
  ring

local macro "hm_sub_cost" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [bindV, letV, caseOptV, caseSumV, findMV, eFind, eAny, eMap, eCaseOpt, natEq, nat2Eq, nat3Eq,
    isSomeE, ahsfHybrid, ahsfRecvCount, ahsfMk, ahsfMkSlots, ahsBase, ahsInitKemRecs, ahsRecvKemRecs,
    ahsIdealSessions, ahsMk, ahsUpd, asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
    asSessions, asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asRoCache, asRootRoCache,
    asAdvKeys, stMk, stUpd, peSecIKA0, peIkAPk, peIkSignPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
    oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd, pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
    hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt, pkmHdr, pkmEphAPk, pkmPqRatchetMsg, pkmAeadCt,
    iasDrKey, iasRk1, iasMkSeed, iasCk1_1, iasEphAPk, iasSid, iasSpqrSalt?, iasAdE, iasAeadCtE, iasMsgPlainE,
    cost_letC, cost_samplePrim, cost_queryPrim, cost_bytesLen, cost_bytesBeq, cost_boolOr, cost_litB,
    cost_encEC, cost_encKEM, cost_u32OfNat, cost_u32Beq, cost_widenMsgW, PSamp.cost, PSamp.ty, Ty.wd,
    v, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil, bits_0, bits_1, bits_32, bits_4096,
    authMaxMsgLen_val, authMaxWireLen_val, ite_true, ite_false, Bool.false_eq_true, $extra,*]
  hm_max))

section SubCosts
set_option linter.unusedSimpArgs false

private theorem hmSendC_cost_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmSendC S K opk jt fhst mst x : Comp pqxdhOps pqPrimIface Δ hmPreTy).cost ≤
      106700 + K * 4218 + min K S.N_dh * 1540 := by
  have hPrep : (intSendPrepC S K opk (Δ := Δ) fhst x).cost ≤ 52000 + K * 4100 + min K S.N_dh * 1540 := by
    cases opk <;> hm_sub_cost [intSendPrepC, koskBundleOkC_cost, spkHonIdealFromPeerC_cost,
      checkBundleProvenanceExactC_cost, hkdfRoC_cost, rootRoC_cost, firstMsgADE_cost,
      buildSecretsE_cost, sidEq_cost, findHonestC, getDBytes, optSnd]
  have hTail : (hmSendTailC S K opk (Δ := intPrepTy :: .opt intPrepTy :: Δ) jt fhst mst x
      (.zero : Var (intPrepTy :: .opt intPrepTy :: Δ) intPrepTy)).cost ≤ 54600 + K * 118 := by
    cases opk <;> hm_sub_cost [hmSendTailC, sendSidE, hmEncPreIdC_cost, finishIntC_cost, initKeyIdE_cost,
      getDBytes, defaultMsgKeysE, defaultMsgKeys_cipherKey_length, defaultMsgKeys_macKey_length,
      defaultMsgKeys_iv_length, ipAd, ipMsgPlain, ipIdeal, ipRks4, ipSalt, ipT3, ipFim]
  unfold hmSendC
  cases opk <;> hm_sub_cost [sendGuardE, aNone]

private theorem hmSchedC_cost_le (S : Setup) (K : Nat) {Δ : List PT} (a : Expr pqxdhOps Δ schedArgsTy) :
    (hmSchedC S K a).cost ≤ a.cost + 360300 + K * 1500 + min K S.N_dh * 210 + min K S.N_sess_tot * 7350 := by
  have hP : ∀ {Δ' : List PT} (e : Expr pqxdhOps Δ' schedPrepArgsTy),
      (hmSchedPrepC S K e).cost ≤ e.cost + 9200 + K * 600 + min K S.N_dh * 210 + min K S.N_sess_tot * 7350 := fun e =>
        by
    hm_sub_cost [hmSchedPrepC, matchIdealAuthHandshakeC_cost, hkdfRoC_cost, rootRoC_cost, findHonestC, iasCk1_0E]
  have hF : ∀ {Δ' : List PT} (e : Expr pqxdhOps Δ' schedFinArgsTy),
      (hmSchedFinC S K e).cost ≤ e.cost + 351000 + K * 900 := fun e => by
    hm_sub_cost [hmSchedFinC, forgeRetIdC, hmForgeIdC_cost, initKeyIdE_cost, firstMsgADE_cost, sidEq_cost,
      sameSaltKeyE_cost, defaultMsgKeysE, defaultMsgKeys_cipherKey_length, defaultMsgKeys_macKey_length,
        defaultMsgKeys_iv_length]
  unfold hmSchedC
  refine le_trans (letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
    letV_cost_le _ _ <| letV_cost_le _ _ <| bindV_cost_le _ _ (hP _) <|
    caseOptV_cost_le _ _ _ (by simp only [v, Comp.cost, Expr.cost]; exact le_rfl) (hF _))
    (by simp only [v, Expr.cost]; omega)

private theorem hmRecvC_cost_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmRecvC S K opk jt fhst mst x : Comp pqxdhOps pqPrimIface Δ hmPreTy).cost ≤
      368400 + K * 2000 + min K S.N_dh * 630 + min K S.N_sess_tot * 7350 := by
  have hP : (hmRecvPrepC S K opk (Δ := Δ) fhst x).cost ≤ 7000 + K * 300 + min K S.N_dh * 420 := by
    cases opk <;> hm_sub_cost [hmRecvPrepC, koskSenderOkC_cost, optU32Eq_cost, kyberCheckE_cost, buildSecretsE_cost,
      findHonestC, rkrMk]
  have hT : (hmRecvTailC S K opk (Δ := hmRecvDataTy :: .opt hmRecvDataTy :: Δ) jt fhst mst x
      (.zero : Var (hmRecvDataTy :: .opt hmRecvDataTy :: Δ) hmRecvDataTy)).cost ≤
      361200 + K * 1650 + min K S.N_dh * 210 + min K S.N_sess_tot * 7350 := by
    unfold hmRecvTailC
    refine le_trans (letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
      letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
      bindV_cost_le (N := 500 + K * 40) _ _ (hmSchedC_cost_le S K _) ?_)
      (by simp only [ahsfRecvCount, ahsfMkSaltCache, v, Expr.cost]; omega)
    cases opk <;> hm_sub_cost [finErasedE, emptyAuthSlotStE, assMk, aNone, aRecvHonest, aRecvUnfresh]
  unfold hmRecvC
  refine le_trans (bindV_cost_le _ _ hP <| caseOptV_cost_le _ _ _
    (by simp only [aNone, ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, v, Comp.cost, Expr.cost, bits_1]; exact le_rfl)
    (bindV_cost_le _ _ hT (by simp only [v, Comp.cost, Expr.cost]; exact le_rfl)))
    (by simp only [v, Expr.cost]; omega)

end SubCosts

private theorem hmOther_cost_le {Γ₁ Δ : List PT} (mst : Var Γ₁ muStTy) [Ext Γ₁ Δ]
    (m : Comp pqxdhOps pqPrimIface Δ RSF) {M : Nat} (hm : m.cost ≤ M) :
    (hmOther mst m).cost ≤ M + 10 := by
  simp only [hmOther, bindV, v, Comp.cost, Expr.cost]
  omega

private theorem hm_handle_cost_clamped_le (S : Setup) (K : Nat) :
    (prfHmacRedProg S K).handle.cost ≤
      676400 + K * 103720 + min K S.N_dh * 1550 + min K S.N_sess_tot * 7350 := by
  have hPre : (hmPreC S K).cost ≤ 368550 + K * 4218 + min K S.N_dh * 1550 + min K S.N_sess_tot * 7350 := by
    unfold hmPreC hmDispatchC
    refine le_trans (letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <| letV_cost_le _ _ <|
      caseSumV_cost_le _ _ _ (hmOther_cost_le _ _ (initPrinFixedB_cost_le K _ _)) <|
      caseSumV_cost_le _ _ _ (hmOther_cost_le _ _ (corruptFixedB_cost_le K _ _)) <|
      caseSumV_cost_le _ _ _ (hmOther_cost_le _ _ (genSpkFixedB_cost_le K _ _)) <|
      caseSumV_cost_le _ _ _ (hmOther_cost_le _ _ (genOpkFixedB_cost_le K _ _)) <|
      caseSumV_cost_le _ _ _ (hmSendC_cost_le S K true _ _ _ _) <|
      caseSumV_cost_le _ _ _ (hmSendC_cost_le S K false _ _ _ _) <|
      caseSumV_cost_le _ _ _ (hmRecvC_cost_le S K true _ _ _ _) <|
      caseSumV_cost_le _ _ _ (hmRecvC_cost_le S K false _ _ _ _) <|
      caseSumV_cost_le _ _ _ (hmOther_cost_le _ _ (roFixedB_cost_le K _ _)) <|
      caseSumV_cost_le _ _ _ (hmOther_cost_le _ _ (roRootFixedB_cost_le K _ _)) <|
      caseSumV_cost_le _ _ _ (by simp only [aNone, v, Comp.cost, Expr.cost]; exact le_rfl) <|
      hmOther_cost_le _ _ (registerFixedB_cost_le _ _)) (by simp only [v, Expr.cost]; omega)
  dsimp only [prfHmacRedProg, authCodec]
  unfold hmHandleC
  simp only [bindV, letV, caseSumV, caseOptV, hmContX0E_cost, hmPostC_cost, cost_liftPrimComp,
    cost_queryHmacEval, cost_letC, v, Comp.cost, Expr.cost]; hm_max

theorem hm_init_queries_prim (S : Setup) (K : Nat) : (prfHmacRedProg S K).init.queries chalPrimW chalWS = 0 := by
  simp [prfHmacRedProg, hmInitC, bindV, sampleChal, chalWS, Comp.queries]
theorem hmInitCK_queries_prim (S : Setup) (K : Nat) : (hmInitCK S K).queries chalPrimW chalWS = 0 := by
  simp [hmInitCK, bindV, sampleChal, chalWS, Comp.queries]
theorem hm_finish_queries_prim (S : Setup) (K : Nat) : (prfHmacRedProg S K).finish.queries chalPrimW chalWS = 0 := by
  simp [prfHmacRedProg, hmFinishC, letV, bindV, mapMV, sampleChal, queryHmacEval, queries_letC, chalPrimW, chalWS,
    Comp.queries]

@[simp] private theorem hmPostC_queries (K : Nat) {Δ : List PT} (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) :
    (hmPostC K a).queries primW primWS = 0 := by
  simp [hmPostC, encPostC, finishIntC, bindV, letV, queries_letC, Comp.queries]

@[simp] private theorem hmSendC_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmSendC S K opk jt fhst mst x : Comp pqxdhOps pqPrimIface Δ hmPreTy).queries primW primWS =
      18 + min K S.N_dh * 14 := by
  cases opk <;> (simp only [hmSendC, intSendPrepC, hmSendTailC, hmEncPreIdC, hmKeyIdC, finishIntC,
    koskBundleOkC_queries, spkHonIdealFromPeerC_queries, checkBundleProvenanceExactC_queries,
    hkdfRoC, rootRoC, findHonestC, bindV, letV, caseOptV, caseSumV, findMV, queries_letC, samplePrim,
    queryPrim, primW, primWS, Comp.queries, ite_true, ite_false, Bool.false_eq_true]; hm_max)

@[simp] private theorem hmRecvC_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (jt : Var Γ₁ .nat) (fhst : Var Γ₂ authHybridStateFixedTy) (mst : Var Γ₃ muStTy)
    (x : Var Γ₄ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (hmRecvC S K opk jt fhst mst x : Comp pqxdhOps pqPrimIface Δ hmPreTy).queries primW primWS =
      16 + min K S.N_dh * 6 + min K S.N_sess_tot * 10 := by
  cases opk <;> (simp only [hmRecvC, hmRecvPrepC, hmRecvTailC, hmSchedC, hmSchedPrepC, hmSchedFinC,
    forgeRetIdC, hmForgeIdC, hmKeyIdC, koskSenderOkC_queries, matchIdealAuthHandshakeC_queries,
    hkdfRoC, rootRoC, findHonestC, bindV, letV, caseOptV, caseSumV, findMV, queries_letC, samplePrim,
    queryPrim, primW, primWS, Comp.queries, ite_true, ite_false, Bool.false_eq_true]; hm_max)

theorem hm_handle_queries_prim (S : Setup) (K : Nat) :
    (prfHmacRedProg S K).handle.queries chalPrimW chalWS =
      max (18 + min K S.N_dh * 14) (16 + min K S.N_dh * 6 + min K S.N_sess_tot * 10) := by
  simp only [prfHmacRedProg, authCodec, hmHandleC, hmPreC, hmDispatchC, hmOther, hmPostC_queries,
    hmSendC_queries, hmRecvC_queries, initPrinFixedB_queries, corruptFixedB_queries,
    genSpkFixedB_queries, genOpkFixedB_queries, roFixedB_queries, roRootFixedB_queries,
    registerFixedB_queries, bindV, letV, caseSumV, caseOptV, queries_letC,
    queries_liftPrimComp_prim, queryHmacEval, chalPrimW, Comp.queries]; hm_max

theorem hm_handle_queries_prim_le (S : Setup) (K : Nat) :
    (prfHmacRedProg S K).handle.queries chalPrimW chalWS ≤ 18 + S.N_dh * 14 + S.N_sess_tot * 10 := by
  rw [hm_handle_queries_prim]
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  omega

end

/-- Twice-`totalCost` bound for `prfHmacRedProg` against `SignalPqxdh.Security.stepCostBudget`. -/
theorem prfHmacRedProg_totalCost_two_mul_security_le (S : Setup) (b : QueryBudget) :
    2 * (prfHmacRedProg S b.q_total).totalCost b.q_total ≤
      _root_.SignalPqxdh.Security.stepCostBudget S b := by
  refine le_trans ?_ (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
    _root_.SignalPqxdh.Security.stepCostLead_floor_le S b)
  unfold CostedReduction.totalCost
  change 2 * ((prfHmacRedProg S b.q_total).init.cost + b.q_total *
    max 1 ((prfHmacRedProg S b.q_total).handle.cost + 32) +
    (prfHmacRedProg S b.q_total).finish.cost) ≤ _
  rw [hm_init_cost, hm_finish_cost]
  have hH := hm_handle_cost_clamped_le S b.q_total
  have hbSess : bits (S.N_send_tot + S.N_recv_tot) ≤ Nat.log 2 S.N_sess_tot + 1 := le_rfl
  set q := b.q_total
  set M_dh := min q S.N_dh
  set M_sess := min q S.N_sess_tot
  have hMul := Nat.mul_le_mul_left q (show max 1 ((prfHmacRedProg S q).handle.cost + 32) ≤
    676432 + q * 103720 + M_dh * 1550 + M_sess * 7350 by omega)
  have hQ : 406656 * q ≤ 91586 * q ^ 2 + 497794 := by
    rcases Nat.lt_or_ge q 3 with h | h
    · interval_cases q <;> norm_num
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      rw [ht]
      nlinarith [Nat.zero_le (t * t)]
  nlinarith [hQ, Nat.zero_le (q * M_dh), Nat.zero_le (q * M_sess), Nat.zero_le (q * Nat.log 2 S.N_dh),
    Nat.zero_le (q * Nat.log 2 S.N_sess_tot), Nat.zero_le (M_dh ^ 2), Nat.zero_le (M_dh * M_sess)]

theorem prfHmacRedProg_totalQueries_prim_poly_le (S : Setup) (K q : Nat) :
    (prfHmacRedProg S K).totalQueries chalPrimW chalWS q ≤ q * (18 + S.N_dh * 14 + S.N_sess_tot * 10) := by
  simp only [CostedReduction.totalQueries, hm_init_queries_prim, hm_finish_queries_prim]
  have := Nat.mul_le_mul_left q (hm_handle_queries_prim_le S K)
  omega

/-- Primitive-query bound for `prfHmacRedProg` against `primQueryBudget`. -/
theorem prfHmacRedProg_totalQueries_prim_le (S : Setup) (b : QueryBudget) :
    (prfHmacRedProg S b.q_total).totalQueries chalPrimW chalWS b.q_total ≤ primQueryBudget S b :=
  (prfHmacRedProg_totalQueries_prim_poly_le S b.q_total b.q_total).trans (by unfold primQueryBudget; nlinarith)

end SignalPqxdh.Security.ReductionDsl.AuthPrfHmac
