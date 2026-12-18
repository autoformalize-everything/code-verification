/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoistCost -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShadowWrapHCost -- proof-setup: allow-public-import

/-!
# Cost, Size, `.random64`, and Query Bounds for `AuthM5KBaseH`

Provides modular step-cost, syntax-tree size, literal-size, `.random64`-coin, and primitive-query
bounds for all five hoisted Audit M5 building blocks in `AuthM5KBaseH`:
`prepareAuthM5SendHC`, `finishAuthM5SendNoPHC`, `finishNonIdealSendHC`, `finishUnifSendHC`, and
`prepareAuthM5RecvHC`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost

open _root_.SignalPqxdh (Setup authMaxMsgLen authMaxWireLen)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps pqPrimIface PSamp B)
open _root_.ReductionDsl (Ty Var Expr Comp Iface bits)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (
  exprLitSize compLitSize pqOpLitSize sampR64W r64W)
open _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf (
  PT Ext v bindV letV caseOptV findMV anyMV
  eLet eCaseOpt eFind eAny litB bytesLen bytesBeq u32OfNat u32Beq
  boolOr natEq nat2Eq nat3Eq bytes2Eq optU32Eq sidEq kyberEq kyberCheckE
  isSomeE optFst optSnd encEC encKEM firstMsgADE buildSecretsE takeKB catB
  samplePrim queryPrim primW primWS
  msgKeysTy idealShadowTy sendQTy recvQTy
  peSecIKA0 peIkAPk peIkSignPk peCorrupted
  sbSpkSk sbSpkPk sbPqspkSk sbPqspkPk
  oeOpkSk oeOpkPk oeConsumed
  pkbIkB pkbSpkId pkbSpkB pkbSpkSig pkbOpkB? pkbPqspkId pkbPqspkB pkbPqspkSig
  hdrIkAPk hdrEkAPk hdrSpkId hdrOpkId? hdrPqspkId hdrKemCt
  pkmHdr pkmEphAPk pkmPqRatchetMsg
  rkrMk iasMk iasIkAPk iasEkAPk iasPeerPqspkPk iasKemCt iasEphAPk
  asSecb asHasWonAuth asPrincipals asSpkBundles asOpkEntries asUsedSendSessions
  asUsedRecvOPK asUsedRecvNoOPK asUsedKyberTriples asRoCache asRootRoCache asAdvKeys
  ahsBase ahsInitKemRecs ahsRecvKemRecs ahsIdealSessions ahsMk ahsUpd
  aNone
  findHonestC findHonestHC isAdvRegC isGameSpkHC isGameOpkHC koskBundleOkHC koskSenderOkC
  resolveSigPkHC checkBundleProvenanceExactHC checkBundleSpkHonIdealHC matchIdealHC
  hkdfRoC rootRoC
  bits_0 bits_32 authMaxMsgLen_val authMaxWireLen_val
  cost_boolOr cost_bytesLen cost_bytesBeq cost_u32OfNat cost_u32Beq
  cost_encEC cost_encKEM cost_samplePrim cost_queryPrim cost_letC
  firstMsgADE_cost buildSecretsE_cost sidEq_cost kyberCheckE_cost
  koskSenderOkC_cost hkdfRoC_cost rootRoC_cost
  findHonestHC_cost koskBundleOkHC_cost resolveSigPkHC_cost
  checkBundleProvenanceExactHC_cost checkBundleSpkHonIdealHC_cost matchIdealHC_cost
  findHonestHC_queries koskBundleOkHC_queries checkBundleProvenanceExactHC_queries
  checkBundleSpkHonIdealHC_queries matchIdealHC_queries
  queries_letC koskSenderOkC_queries)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (
  authM5StateTy m5Hyb m5Base preparedM5SendTy
  pmsSid pmsUEntry pmsFlags pmsIsIdeal pmsBundle pmsKeys7
  pmsEkAPk pmsKemCt pmsEphAPk pmsSpqrCoins pmsDrKey pmsRkCk pmsRk1 pmsCk1_0 pmsMsgPlain
  m5PersistPreparedSendE finishAuthM5SendNoPE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseCost (
  m5PersistPreparedSendE_cost finishAuthM5SendNoPE_cost
  m5PersistPreparedSendE_size_le finishAuthM5SendNoPE_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseH (
  prepareAuthM5SendHC finishAuthM5SendNoPHC finishNonIdealSendHC finishUnifSendHC
  prepareAuthM5RecvHC)

private theorem bool_ite_eq_cond {α : Type} (b : Bool) (x y : α) :
    (if b = true then x else y) = cond b x y := by
  cases b <;> rfl

private theorem v_cost {Γ Δ : List PT} {t : PT} [Ext Γ Δ] (x : Var Γ t) :
    (v (Δ := Δ) x).cost = 1 := rfl

private theorem samplePrim_r64_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries (fun _ => 0) (sampR64W rfl) = r64W s := rfl

private theorem queryPrim_r64_eq {Γ : List PT} (t : _root_.SignalPqxdh.LegacyCosted.PTag)
    (e : Expr pqxdhOps Γ t.dom) :
    (queryPrim t e).queries (fun _ => 0) (sampR64W rfl) = 0 := rfl

private theorem samplePrim_prim_eq {Γ : List PT} (s : PSamp) :
    (samplePrim (Γ := Γ) s).queries primW primWS = 0 := rfl

private theorem queryPrim_prim_eq {Γ : List PT} (t : _root_.SignalPqxdh.LegacyCosted.PTag)
    (e : Expr pqxdhOps Γ t.dom) :
    (queryPrim t e).queries primW primWS = 1 := rfl

private theorem resolveSigPkHC_queries (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkHC S K st ik).queries primW primWS = 1 + min K S.N_dh := by
  simp only [resolveSigPkHC, letV, bindV, queries_letC, findHonestHC_queries, Comp.queries]
  omega

private theorem findHonestC_queries_h (S : Setup) (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestC S K st ik).queries primW primWS = min K S.N_dh * 2 := by
  simp only [findHonestC, letV, findMV, bindV, queries_letC, queryPrim_prim_eq, Comp.queries]

private theorem hkdfRoC_queries_h (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).queries primW primWS = 0 := by
  simp [hkdfRoC, letV, bindV, caseOptV, queries_letC, samplePrim_prim_eq, Comp.queries]

private theorem rootRoC_queries_h (K : ℕ) {Γ Δ : List PT}
    (st : Var Γ _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).queries primW primWS = 0 := by
  simp [rootRoC, letV, bindV, caseOptV, queries_letC, samplePrim_prim_eq, Comp.queries]

@[local simp] private theorem h_pqxdhOps_opSize_inl (o : _root_.SignalPqxdh.LegacyCosted.BOp) :
    pqxdhOps.opSize (@Sum.inl _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

@[local simp] private theorem h_pqxdhOps_opSize_inr (o : _root_.SignalPqxdh.LegacyCosted.UOp) :
    pqxdhOps.opSize (@Sum.inr _root_.SignalPqxdh.LegacyCosted.BOp _root_.SignalPqxdh.LegacyCosted.UOp o) = 0 := rfl

private theorem cond_ite_none_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ : PT} (b : Bool) (c : Expr pqxdhOps Γ .bool)
    (body : Comp pqxdhOps I Γ (.opt τ)) :
    ((if b then fun x => Comp.ite c (.ret .none) x else id) body).cost ≤ c.cost + body.cost + 3 := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, id_eq]; omega
  · simp only [↓reduceIte, Comp.cost, Expr.cost]; omega

private theorem cond_ite_none_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T}
    {Γ : List PT} {τ : PT} (b : Bool) (c : Expr pqxdhOps Γ .bool)
    (body : Comp pqxdhOps I Γ (.opt τ)) :
    ((if b then fun x => Comp.ite c (.ret .none) x else id) body).size ≤ c.size + body.size + 4 ∧
    compLitSize ((if b then fun x => Comp.ite c (.ret .none) x else id) body) ≤
      exprLitSize c + compLitSize body := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, id_eq]; omega
  · simp only [↓reduceIte, Comp.size, Expr.size, compLitSize, exprLitSize]; omega

/-! ## Section 1: `prepareAuthM5SendHC` -/

theorem prepareAuthM5SendHC_cost_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).cost ≤
      idealFreshAead.cost + 36000 + K_on * 3600 + min K_on S.N_dh * 1400 + K_ro * 550 := by
  simp only [prepareAuthM5SendHC, letV, cost_letC]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (cond_ite_none_cost_le checkAuth _ _) _) _) _) _) ?_
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, m5Base, m5Hyb, ahsBase,
      findHonestHC_cost, koskBundleOkHC_cost, resolveSigPkHC_cost,
      checkBundleProvenanceExactHC_cost, checkBundleSpkHonIdealHC_cost,
      hkdfRoC_cost, rootRoC_cost, buildSecretsE_cost, sidEq_cost,
      asSecb, asHasWonAuth, asPrincipals, asUsedSendSessions, asRoCache, asRootRoCache,
      peSecIKA0, peCorrupted,
      pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
      isSomeE, bindV, caseOptV, eAny, eFind, eCaseOpt, natEq,
      cost_letC, cost_samplePrim, cost_queryPrim, cost_bytesLen, cost_bytesBeq,
      cost_boolOr, cost_encEC, cost_encKEM, PSamp.cost, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
      v_cost, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bits_4096];
     simp (discharger := clear * -; omega) only [Nat.max_eq_right];
     omega)

theorem prepareAuthM5SendHC_r64_eq (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;> cases opk <;>
    simp [prepareAuthM5SendHC, findHonestHC, koskBundleOkHC, isAdvRegC, isGameSpkHC, isGameOpkHC,
      resolveSigPkHC, checkBundleProvenanceExactHC, checkBundleSpkHonIdealHC, hkdfRoC, rootRoC,
      letV, bindV, caseOptV, findMV, anyMV, queries_letC, Comp.queries,
      samplePrim_r64_eq, queryPrim_r64_eq, r64W]

theorem prepareAuthM5SendHC_prim_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).queries primW primWS ≤
      min K_on S.N_dh * 9 + 25 := by
  simp only [prepareAuthM5SendHC, bool_ite_eq_cond]
  cases checkAuth <;> cases opk <;>
    (dsimp only [cond, id];
     simp only [findHonestHC_queries, koskBundleOkHC_queries, resolveSigPkHC_queries,
      checkBundleProvenanceExactHC_queries, checkBundleSpkHonIdealHC_queries,
      hkdfRoC_queries_h, rootRoC_queries_h,
      letV, bindV, caseOptV, queries_letC, Comp.queries, samplePrim_prim_eq, queryPrim_prim_eq];
     omega)

theorem prepareAuthM5SendHC_size_le (checkAuth : Bool) (S : Setup) (K_on K_ro : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Δ : List PT} (idealFreshAead : Expr pqxdhOps Δ .bool)
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x).size ≤
      idealFreshAead.size + 1500 + 8 * bits K_on + 12 * bits (min K_on S.N_dh) + 2 * bits K_ro ∧
    compLitSize (prepareAuthM5SendHC checkAuth S K_on K_ro opk idealFreshAead mst x) ≤
      exprLitSize idealFreshAead + 100 := by
  simp only [prepareAuthM5SendHC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, compLitSize]
  constructor
  · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left (cond_ite_none_size_le checkAuth _ _).1 _) _) _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, m5Base, m5Hyb, ahsBase,
        findHonestHC, koskBundleOkHC, isAdvRegC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
        checkBundleProvenanceExactHC, checkBundleSpkHonIdealHC, hkdfRoC, rootRoC,
        buildSecretsE, sidEq, nat3Eq, nat2Eq, natEq, bytes2Eq, bytesBeq, bytesLen, boolOr,
        isSomeE, encEC, encKEM, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        catB, litB, peIkSignPk,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asUsedSendSessions,
        asRoCache, asRootRoCache, asAdvKeys,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk, oeOpkPk,
        pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
        letV, bindV, caseOptV, findMV, anyMV, eAny, eFind, eCaseOpt,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum, eLet,
        samplePrim, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, h_pqxdhOps_opSize_inl,
        v, Ext.wk];
       omega)
  · refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
      (cond_ite_none_size_le checkAuth _ _).2 _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, m5Base, m5Hyb, ahsBase,
        findHonestHC, koskBundleOkHC, isAdvRegC, isGameSpkHC, isGameOpkHC, resolveSigPkHC,
        checkBundleProvenanceExactHC, checkBundleSpkHonIdealHC, hkdfRoC, rootRoC,
        buildSecretsE, sidEq, nat3Eq, nat2Eq, natEq, bytes2Eq, bytesBeq, bytesLen, boolOr,
        isSomeE, encEC, encKEM, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        catB, litB, peIkSignPk,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asUsedSendSessions,
        asRoCache, asRootRoCache, asAdvKeys,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkPk, sbPqspkPk, oeOpkPk,
        pkbIkB, pkbSpkB, pkbSpkSig, pkbOpkB?, pkbPqspkB, pkbPqspkSig,
        letV, bindV, caseOptV, findMV, anyMV, eAny, eFind, eCaseOpt,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eCaseSum, eLet,
        samplePrim, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        compLitSize, exprLitSize, pqOpLitSize,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.F_X25519_length,
        Nat.zero_add, Nat.add_zero, v, Ext.wk];
       omega)

/-! ## Section 2: `finishAuthM5SendNoPHC`, `finishNonIdealSendHC`, `finishUnifSendHC` -/

theorem finishAuthM5SendNoPHC_cost_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).cost ≤
      p.cost + mst.cost + sh.cost + mkSeed.cost + ck1_1.cost + spqrSalt?.cost + pqMsg.cost +
      mk.cost + ad.cost + aeadCt.cost + msgPlain.cost + 12500 := by
  let ΓArgs := B authMaxMsgLen :: B authMaxWireLen :: B 8318 :: msgKeysTy :: B authMaxWireLen ::
    .opt (B 32) :: B 32 :: B 32 :: idealShadowTy :: authM5StateTy :: preparedM5SendTy ::
    (.prod preparedM5SendTy (.prod authM5StateTy (.prod idealShadowTy (.prod (B 32) (.prod (B 32)
      (.prod (.opt (B 32)) (.prod (B authMaxWireLen) (.prod msgKeysTy (.prod (B 8318)
        (.prod (B authMaxWireLen) (B authMaxMsgLen))))))))))) :: Γ
  have hNoP := finishAuthM5SendNoPE_cost (Γ := ΓArgs)
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero)))
    (.var (.succ .zero))
    (.var .zero)
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  simp only [finishAuthM5SendNoPHC, letV, bindV, caseOptV, cost_letC, cost_queryPrim,
    pmsSid, pmsUEntry, pmsFlags, pmsIsIdeal, pmsBundle, pmsKeys7, pmsEkAPk, pmsKemCt, pmsEphAPk,
    pmsDrKey, pmsRkCk, pmsRk1, pmsCk1_0,
    peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB, optSnd, eCaseOpt, iasMk,
    _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Ext.wk, Comp.cost, Expr.cost,
    PNat.val_ofNat] at hNoP ⊢
  omega

theorem finishAuthM5SendNoPHC_r64_eq {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [finishAuthM5SendNoPHC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_r64_eq]

theorem finishAuthM5SendNoPHC_prim_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).queries
      primW primWS ≤ 3 := by
  simp [finishAuthM5SendNoPHC, letV, bindV, caseOptV, queries_letC, Comp.queries, queryPrim_prim_eq]

theorem finishAuthM5SendNoPHC_size_le {Γ : List PT}
    (p : Expr pqxdhOps Γ preparedM5SendTy)
    (mkSeed ck1_1 : Expr pqxdhOps Γ (B 32))
    (spqrSalt? : Expr pqxdhOps Γ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Γ (B authMaxWireLen))
    (mk : Expr pqxdhOps Γ msgKeysTy)
    (ad : Expr pqxdhOps Γ (B 8318))
    (aeadCt : Expr pqxdhOps Γ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Γ (B authMaxMsgLen))
    (mst : Expr pqxdhOps Γ authM5StateTy)
    (sh : Expr pqxdhOps Γ idealShadowTy) :
    (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh).size ≤
      p.size + mst.size + sh.size + mkSeed.size + ck1_1.size + spqrSalt?.size + pqMsg.size +
      mk.size + ad.size + aeadCt.size + msgPlain.size + 1600 ∧
    compLitSize
      (finishAuthM5SendNoPHC p mkSeed ck1_1 spqrSalt? pqMsg mk ad aeadCt msgPlain mst sh) =
      exprLitSize p + exprLitSize mst + exprLitSize sh + exprLitSize mkSeed + exprLitSize ck1_1 +
      exprLitSize spqrSalt? + exprLitSize pqMsg + exprLitSize mk + exprLitSize ad +
      exprLitSize aeadCt + exprLitSize msgPlain := by
  let ΓArgs := B authMaxMsgLen :: B authMaxWireLen :: B 8318 :: msgKeysTy :: B authMaxWireLen ::
    .opt (B 32) :: B 32 :: B 32 :: idealShadowTy :: authM5StateTy :: preparedM5SendTy ::
    (.prod preparedM5SendTy (.prod authM5StateTy (.prod idealShadowTy (.prod (B 32) (.prod (B 32)
      (.prod (.opt (B 32)) (.prod (B authMaxWireLen) (.prod msgKeysTy (.prod (B 8318)
        (.prod (B authMaxWireLen) (B authMaxMsgLen))))))))))) :: Γ
  have hNoP := finishAuthM5SendNoPE_size_le (Γ := ΓArgs)
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var (.succ (.succ (.succ .zero))))
    (.var (.succ (.succ .zero)))
    (.var (.succ .zero))
    (.var .zero)
    (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  simp only [finishAuthM5SendNoPHC, letV, bindV, caseOptV,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    pmsSid, pmsUEntry, pmsFlags, pmsIsIdeal, pmsBundle, pmsKeys7, pmsEkAPk, pmsKemCt, pmsEphAPk,
    pmsDrKey, pmsRkCk, pmsRk1, pmsCk1_0,
    peIkAPk, pkbIkB, pkbSpkB, pkbOpkB?, pkbPqspkB, optSnd, eCaseOpt, iasMk, queryPrim,
    Comp.size, Expr.size, compLitSize, exprLitSize, v, Ext.wk] at hNoP ⊢
  omega

theorem finishNonIdealSendHC_cost_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).cost ≤ 72000 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  have hPers := m5PersistPreparedSendE_cost (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hFin := finishAuthM5SendNoPHC_cost_le
    (Γ := B authMaxWireLen :: msgKeysTy :: B 8318 :: spTy :: .opt spTy :: B 32 :: B 32 :: Δ)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  simp only [finishNonIdealSendHC, bindV, letV, caseOptV, firstMsgADE_cost, aNone,
    pmsCk1_0, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, cost_letC, cost_queryPrim, _root_.SignalPqxdh.LegacyCosted.Ty.wd,
    v, Ext.wk, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val]
    at hPers hFin ⊢
  omega

theorem finishNonIdealSendHC_r64_eq {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [finishNonIdealSendHC, finishAuthM5SendNoPHC_r64_eq, bindV, letV, caseOptV,
    queries_letC, Comp.queries, queryPrim_r64_eq]

theorem finishNonIdealSendHC_prim_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).queries primW primWS ≤ 8 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  simp only [finishNonIdealSendHC, bindV, letV, caseOptV, queries_letC, Comp.queries,
    queryPrim_prim_eq, v, Ext.wk]
  have hF' := finishAuthM5SendNoPHC_prim_le
    (Γ := B authMaxWireLen :: msgKeysTy :: B 8318 :: spTy :: .opt spTy :: B 32 :: B 32 :: Δ)
    (p := v p) (mkSeed := .var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (ck1_1 := .var (.succ (.succ (.succ (.succ (.succ .zero))))))
    (spqrSalt? := .fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (pqMsg := .snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (mk := .var (.succ .zero)) (ad := .var (.succ (.succ .zero))) (aeadCt := .var .zero)
    (msgPlain := pmsMsgPlain (v p)) (mst := v mst) (sh := v sh)
  simp only [v, Ext.wk] at hF'
  omega

theorem finishNonIdealSendHC_size_le {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishNonIdealSendHC p mst sh (Δ := Δ)).size ≤ 2300 ∧
    compLitSize (finishNonIdealSendHC p mst sh (Δ := Δ)) ≤ 50 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  have hP := m5PersistPreparedSendE_size_le (Γ := .opt spTy :: B 32 :: B 32 :: Δ) (v mst) (v p)
  have hF := finishAuthM5SendNoPHC_size_le
    (Γ := B authMaxWireLen :: msgKeysTy :: B 8318 :: spTy :: .opt spTy :: B 32 :: B 32 :: Δ)
    (v p) (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  simp only [finishNonIdealSendHC, bindV, letV, caseOptV, firstMsgADE, encEC, natEq, bits_0,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, bytesLen, catB, litB, aNone,
    pmsCk1_0, pmsDrKey, pmsSpqrCoins, pmsUEntry, pmsBundle, pmsEphAPk, pmsMsgPlain,
    peIkAPk, pkbIkB, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    h_pqxdhOps_opSize_inl, List.length_cons, List.length_nil, v, Ext.wk] at hP hF ⊢
  omega

theorem finishUnifSendHC_cost_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).cost ≤ 102000 := by
  have hB8184 : bits 8184 = 13 := by decide
  have hB8 : bits 8 = 4 := by decide
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: Γsp
  let Γt : List PT := B 32 :: B 8184 :: msgKeysTy :: Γad
  have hPers := m5PersistPreparedSendE_cost
    (Γ := .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ) (v mst) (v p)
  have hCat : (catB (Γ := Γt) 8184 8
      (Expr.op (O := pqxdhOps) (Sum.inl (.take 8184))
        (.pair (.sub (bytesLen 8184 (.var (.succ .zero))) (.nat 8)) (.var (.succ .zero))))
      (takeKB 32 8 (.var .zero))).cost ≤ 18000 := by
    simp only [catB, takeKB, bytesLen, Expr.cost, pqxdhOps, _root_.ReductionDsl.Ops.sum,
      _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Sum.elim_inl, PNat.val_ofNat, hB8184, hB8]
    omega
  have hFin1 := finishAuthM5SendNoPHC_cost_le
    (Γ := B (8184 + 8) :: Γt)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  have hFin2 := finishAuthM5SendNoPHC_cost_le
    (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  simp only [finishUnifSendHC, bindV, letV, caseOptV, firstMsgADE_cost, aNone,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB,
    cost_letC, cost_samplePrim, cost_queryPrim, PSamp.cost,
    _root_.SignalPqxdh.LegacyCosted.Ty.wd, v, Ext.wk,
    Comp.cost, Expr.cost, PNat.val_ofNat, authMaxMsgLen_val, authMaxWireLen_val]
    at hPers hFin1 hFin2 ⊢
  omega

theorem finishUnifSendHC_r64_eq {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).queries (fun _ => 0) (sampR64W rfl) = 0 := by
  simp [finishUnifSendHC, finishAuthM5SendNoPHC_r64_eq, bindV, letV, caseOptV, queries_letC,
    Comp.queries, samplePrim_r64_eq, queryPrim_r64_eq, r64W]

theorem finishUnifSendHC_prim_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).queries primW primWS ≤ 8 := by
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: Γsp
  let Γt : List PT := B 32 :: B 8184 :: msgKeysTy :: Γad
  have hFin1 := finishAuthM5SendNoPHC_prim_le
    (Γ := B (8184 + 8) :: Γt)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  have hFin2 := finishAuthM5SendNoPHC_prim_le
    (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  simp only [finishUnifSendHC, bindV, letV, caseOptV, queries_letC, Comp.queries,
    samplePrim_prim_eq, queryPrim_prim_eq, v, Ext.wk] at hFin1 hFin2 ⊢
  omega

theorem finishUnifSendHC_size_le {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (p : Var Γ₁ preparedM5SendTy) (mst : Var Γ₂ authM5StateTy)
    (nonB2 : Var Γ₃ (.list (B 32))) (sh : Var Γ₄ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (finishUnifSendHC p mst nonB2 sh (Δ := Δ)).size ≤ 4100 ∧
    compLitSize (finishUnifSendHC p mst nonB2 sh (Δ := Δ)) ≤ 60 := by
  have hB8 : bits 8 = 4 := by decide
  let spTy : PT := .prod (B 32) (.prod (.opt (B 32)) (B authMaxWireLen))
  let Γsp : List PT := spTy :: .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ
  let Γad : List PT := B 8318 :: Γsp
  have hP := m5PersistPreparedSendE_size_le
    (Γ := .opt spTy :: .prod (B 32) (B 32) :: .list (B 32) :: Δ) (v mst) (v p)
  have hF1 := finishAuthM5SendNoPHC_size_le
    (Γ := B (8184 + 8) :: B 32 :: B 8184 :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.fst (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.snd (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.var (.succ (.succ (.succ .zero)))) (.var (.succ (.succ (.succ (.succ .zero)))))
    (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  have hF2 := finishAuthM5SendNoPHC_size_le
    (Γ := B authMaxWireLen :: msgKeysTy :: Γad)
    (v p) (.fst (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.fst (.snd (.var (.succ (.succ (.succ .zero))))))
    (.snd (.snd (.var (.succ (.succ (.succ .zero))))))
    (.var (.succ .zero)) (.var (.succ (.succ .zero))) (.var .zero) (pmsMsgPlain (v p)) (v mst) (v sh)
  simp only [finishUnifSendHC, bindV, letV, caseOptV, firstMsgADE, encEC, natEq, bits_0, hB8,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, catB, takeKB, litB, bytesLen, aNone,
    pmsIsIdeal, pmsFlags, pmsDrKey, pmsCk1_0, pmsRkCk, pmsKeys7, pmsSpqrCoins, pmsUEntry,
    pmsBundle, pmsEphAPk, pmsMsgPlain, peIkAPk, pkbIkB, samplePrim, queryPrim,
    _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    h_pqxdhOps_opSize_inl, List.length_cons, List.length_nil, v, Ext.wk] at hP hF1 hF2 ⊢
  omega

/-! ## Section 3: `prepareAuthM5RecvHC` -/

theorem prepareAuthM5RecvHC_cost_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).cost ≤
      34000 + K_on * 260 + min K_on S.N_dh * 8100 := by
  simp only [prepareAuthM5RecvHC, letV, cost_letC]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (cond_ite_none_cost_le checkAuth _ _) _) _) _) _) ?_
  cases opk <;>
    (simp only [Bool.false_eq_true, ↓reduceIte, ahsBase, ahsUpd, ahsMk,
      ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
      koskSenderOkC_cost, findHonestC, matchIdealHC_cost,
      kyberCheckE_cost, buildSecretsE_cost, firstMsgADE_cost,
      _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.optU32Eq_cost,
      peSecIKA0, peIkAPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
      oeOpkSk, oeOpkPk, oeConsumed, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt,
      pkmHdr, pkmEphAPk, pkmPqRatchetMsg, iasEphAPk, rkrMk,
      asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
      asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
      letV, bindV, caseOptV, findMV, eAny, eFind, eCaseOpt, natEq, nat2Eq, nat3Eq,
      cost_letC, cost_queryPrim, cost_bytesBeq, cost_bytesLen, cost_u32OfNat, cost_u32Beq,
      cost_boolOr, _root_.SignalPqxdh.LegacyCosted.Ty.wd, v_cost, Comp.cost, Expr.cost,
      PNat.val_ofNat, bits_32];
     simp (discharger := clear * -; omega) only [Nat.max_eq_right];
     omega)

theorem prepareAuthM5RecvHC_r64_eq (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).queries
      (fun _ => 0) (sampR64W rfl) = 0 := by
  cases checkAuth <;> cases opk <;>
    simp [prepareAuthM5RecvHC, koskSenderOkC, findHonestC, isAdvRegC, matchIdealHC,
      letV, bindV, caseOptV, findMV, queries_letC, Comp.queries, queryPrim_r64_eq]

theorem prepareAuthM5RecvHC_prim_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).queries primW primWS ≤
      min K_on S.N_dh * 11 + 11 := by
  simp only [prepareAuthM5RecvHC, bool_ite_eq_cond]
  cases checkAuth <;> cases opk <;>
    (dsimp only [cond, id];
     simp only [koskSenderOkC_queries, findHonestC_queries_h,
      matchIdealHC_queries, letV, bindV, caseOptV, findMV,
      queries_letC, Comp.queries, queryPrim_prim_eq];
     omega)

theorem prepareAuthM5RecvHC_size_le (checkAuth : Bool) (S : Setup) (K_on : ℕ) (opk : Bool)
    {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (mst : Var Γ₁ authM5StateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)).size ≤
      2200 + 8 * bits K_on + 4 * bits (min K_on S.N_dh) ∧
    compLitSize (prepareAuthM5RecvHC checkAuth S K_on opk mst x sh (Δ := Δ)) ≤ 100 := by
  simp only [prepareAuthM5RecvHC, letV, _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
    Comp.size, compLitSize]
  constructor
  · refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.add_le_add_left (cond_ite_none_size_le checkAuth _ _).1 _) _) _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, ahsBase, ahsUpd, ahsMk,
        ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
        koskSenderOkC, findHonestC, isAdvRegC, matchIdealHC,
        kyberCheckE, kyberEq, buildSecretsE, firstMsgADE, encEC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, optU32Eq, catB, litB,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
        oeOpkSk, oeOpkPk, oeConsumed, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt,
        pkmHdr, pkmEphAPk, pkmPqRatchetMsg, rkrMk, isSomeE,
        iasIkAPk, iasEkAPk, iasPeerPqspkPk, iasKemCt, iasEphAPk,
        asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
        asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples, asAdvKeys,
        letV, bindV, caseOptV, findMV, eAny, eFind, eCaseOpt, eLet,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        natEq, nat2Eq, nat3Eq, u32OfNat, u32Beq, bytesBeq, bytesLen, boolOr, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        Comp.size, Expr.size, h_pqxdhOps_opSize_inl, h_pqxdhOps_opSize_inr, bits_0, bits_32,
        v, Ext.wk];
       omega)
  · refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
      (cond_ite_none_size_le checkAuth _ _).2 _) _) ?_
    cases opk <;>
      (simp only [Bool.false_eq_true, ↓reduceIte, ahsBase, ahsUpd, ahsMk,
        ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
        koskSenderOkC, findHonestC, isAdvRegC, matchIdealHC,
        kyberCheckE, kyberEq, buildSecretsE, firstMsgADE, encEC,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesCons,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.bytesVarint, optU32Eq, catB, litB,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.widenB,
        peSecIKA0, peIkAPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
        oeOpkSk, oeOpkPk, oeConsumed, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt,
        pkmHdr, pkmEphAPk, pkmPqRatchetMsg, rkrMk, isSomeE,
        iasIkAPk, iasEkAPk, iasPeerPqspkPk, iasKemCt, iasEphAPk,
        asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries,
        asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples, asAdvKeys,
        letV, bindV, caseOptV, findMV, eAny, eFind, eCaseOpt, eLet,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.eLet2,
        natEq, nat2Eq, nat3Eq, u32OfNat, u32Beq, bytesBeq, bytesLen, boolOr, queryPrim,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.Comp.letC,
        compLitSize, exprLitSize, pqOpLitSize, List.length_cons, List.length_nil,
        _root_.SignalPqxdh.Security.ReductionDsl.AuthPrf.F_X25519_length,
        Nat.zero_add, Nat.add_zero, v, Ext.wk];
       omega)

end Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBaseHCost
