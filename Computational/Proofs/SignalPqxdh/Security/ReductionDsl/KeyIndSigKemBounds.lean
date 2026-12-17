/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKem -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.Size

/-!
# Cost and Query Bounds for the `KeyInd` `SigEufCma` and `KemShCr` Programs

Syntactic step-cost, oracle-query, and AST-size bounds for `sigKeyIndProg` and `shcrKeyIndProg`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 100000

open SignalPqxdh SignalPqxdh.Security
open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh.LegacyCosted
open OracleSpec OracleComp

namespace SignalPqxdh.Security.ReductionDsl.KeyInd

/-- Polynomial step-cost budget for `KeyInd` and `Auth` reductions. -/
@[expose] def stepCostBudget (S : Setup) (b : QueryBudget) : Nat :=
  _root_.SignalPqxdh.Security.stepCostLead * (b.q_total + 1) * (b.q_total + S.N_dh + S.N_sess_tot + 1) +
    2 ^ 11 * S.N_dh ^ 2 + 2 ^ 8 * S.N_dh * S.N_sess_tot

attribute [local simp] Expr.cost Comp.cost

@[simp] theorem bits_0 : bits 0 = 1 := by decide
@[simp] theorem bits_1 : bits 1 = 1 := by decide
@[simp] theorem bits_2 : bits 2 = 2 := by decide
@[simp] theorem bits_3 : bits 3 = 2 := by decide
@[simp] theorem bits_32 : bits 32 = 6 := by decide
@[simp] theorem bits_33 : bits 33 = 6 := by decide
theorem F_X25519_length : F_X25519.length = 32 := by decide
theorem Expr.cost_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : 1 ≤ e.cost := by
  induction e <;> simp [Expr.cost, bits] <;> omega

@[simp] theorem cost_v {Γ Δ : List PT} {τ : PT} (x : Var Γ τ) [Ext Γ Δ] : (v x : Expr pqxdhOps Δ τ).cost = 1 := rfl
@[simp] theorem cost_orE {Γ : List PT} (a b : Expr pqxdhOps Γ .bool) : (orE a b).cost = a.cost + b.cost + 1 := by
  simp [orE, Nat.max_eq_right (Expr.cost_pos b)]
@[simp] theorem cost_mulRight {Γ : List PT} (a : Expr pqxdhOps Γ .nat) (k : ℕ) :
    (mulRight a k).cost = a.cost + bits k :=
  rfl
@[simp] theorem cost_litB {Γ : List PT} (w : ℕ+) (bs : Bytes) :
    (litB w bs (Γ := Γ)).cost = w.val + bs.length + 1 := by
  simp [litB, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_encEC {Γ : List PT} (pk : Expr pqxdhOps Γ (B 32)) : (encEC pk).cost = pk.cost + 33 := by
  simp [encEC, consB, pqxdhOps, Ops.sum, pqBytesOps]
@[simp] theorem cost_encKEM {Γ : List PT} (pk : Expr pqxdhOps Γ (B 1568)) : (encKEM pk).cost = pk.cost + 1569 := by
  simp [encKEM, consB, pqxdhOps, Ops.sum, pqBytesOps]
@[simp] theorem cost_widenEC {Γ : List PT} (x : Expr pqxdhOps Γ (B 33)) : (widenEC x).cost = x.cost + 1569 := by
  simp [widenEC, widenB, pqxdhOps, Ops.sum, pqBytesOps]
@[simp] theorem cost_lenB {w : ℕ+} {Γ : List PT} (x : Expr pqxdhOps Γ (B w)) :
    (lenB x).cost = x.cost + ((w.val + 31) / 32 + bits w.val + 1) := by
  simp [lenB, pqxdhOps, Ops.sum, pqBytesOps]
@[simp] theorem cost_eqB {m n : ℕ+} {Γ : List PT} (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n)) :
    (eqB a b).cost = a.cost + b.cost + m.val + n.val + 1 := by
  simp [eqB, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_u32OfNat {Γ : List PT} (n : Expr pqxdhOps Γ .nat) : (u32OfNat n).cost = n.cost + 1 := by
  simp [u32OfNat, pqxdhOps, Ops.sum, pqU32Ops]
@[simp] theorem cost_eqU32 {Γ : List PT} (a b : Expr pqxdhOps Γ U32) : (eqU32 a b).cost = a.cost + b.cost + 2 := by
  simp [eqU32, pqxdhOps, Ops.sum, pqU32Ops]
@[simp] theorem cost_sBool {Γ : List PT} : (sBool (Γ := Γ)).cost = 2 := rfl
@[simp] theorem cost_sBytes32 {Γ : List PT} : (sBytes32 (Γ := Γ)).cost = 34 := rfl
@[simp] theorem cost_sRandom64 {Γ : List PT} : (sRandom64 (Γ := Γ)).cost = 66 := rfl
@[simp] theorem cost_sDrKey96 {Γ : List PT} : (sDrKey96 (Γ := Γ)).cost = 98 := rfl
@[simp] theorem cost_sIndex (N : ℕ) {Γ : List PT} : (sIndex N (Γ := Γ)).cost = bits N + 2 := by
  simp [sIndex, Comp.cost, Expr.cost, pqPrimIface, pqSamplers, PSamp.cost]
  omega
@[simp] theorem cost_qX25519 {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (B 32))) :
    (qX25519 e).cost = e.cost + 97 :=
  rfl
@[simp] theorem cost_qX25519Base {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) : (qX25519Base e).cost = e.cost + 65 :=
  rfl
@[simp] theorem cost_qIsCanonical {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) : (qIsCanonical e).cost = e.cost + 33 :=
  rfl
@[simp] theorem cost_qPow8 {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) : (qPow8 e).cost = e.cost + 65 := rfl
@[simp] theorem cost_qSigPkGen {Γ : List PT} (e : Expr pqxdhOps Γ (B 32)) : (qSigPkGen e).cost = e.cost + 65 := rfl
@[simp] theorem cost_qSigSign (m : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64)))) :
    (qSigSign m e).cost = e.cost + (1 + (32 + (m.val + 64)) + 64) :=
  rfl
@[simp] theorem cost_qSigVerify (m : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64)))) :
    (qSigVerify m e).cost = e.cost + (1 + (32 + (m.val + 64)) + 0) :=
  rfl
@[simp] theorem cost_qKemKeyGen {Γ : List PT} (e : Expr pqxdhOps Γ (B 64)) : (qKemKeyGen e).cost = e.cost + 4801 :=
  rfl
@[simp] theorem cost_qKemEncaps {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 1568) (B 32))) :
    (qKemEncaps e).cost = e.cost + 3201 :=
  rfl
@[simp] theorem cost_qKemDecaps {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 3168) (B 1568))) :
    (qKemDecaps e).cost = e.cost + 4769 :=
  rfl
@[simp] theorem cost_qHkdfDerive96 (w : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (B w)) :
    (qHkdfDerive96 w e).cost = e.cost + (1 + w.val + 96) :=
  rfl
@[simp] theorem cost_qChalSign (m : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (B m)) :
    (qChalSign m e).cost = e.cost + (1 + m.val + 0 + 64) :=
  rfl
@[simp] theorem cost_liftBase {C : ChallengerOracle} {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftBase (C := C) c).cost = c.cost := by
  induction c <;> first | rfl | simp [liftBase, *]

section CostSimp

local macro "kc" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [$xs,*, bindV, letV, caseOptV, caseSumV, findMV, anyMV, eLet2, eLet, eCaseOpt, eCaseSum, eFind, eAny,
      eMap,
      natEq, nat2Eq, nat3Eq, isSomeE, isNoneRespE, getDBytes, optFst, optSnd, guardE, rs, rNone, rInitPrin, rPk,
        rCorr,
      rBundle, rHdr, rInitUnfresh, rAccFresh, rDrKey, rSpkSk, rDh, stUpd, stMk, stSecb, stPrin, stSpks, stOpks,
        stSess,
      stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, peMk, peUpd, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk,
        peCorrupted,
      sbMk, sbUpd, sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, oeMk, oeUpd, oeOpkSk, oeOpkPk,
        oeConsumed,
      seMk, seUpd, seSid, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon,
        seEkASk,
      seFresh, seDrReal, seDrRand, seHdr, seTested, seRevealed, reMk, reUpd, reSid, reRespIk, reSpk, reOpk, rePqspk,
        reHdr,
      reSenderHonest, reDrReal, reDrRand, reTested, reRevealed, buMk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB,
        buPqspkId,
      buPqspkB, buPqspkSig, hdMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, aiIkSk, aiSpkSk, aiOpkSk,
        aiPqSk,
      aiReplay, aiHdr, qK, qJ, qO, qHdr, qKJO, sgGame, sgTarget, sgPk, sgForgery, sgBudget, sgUpd, scBase, scTB,
        scTPk, scTSk,
      scCnt, scIR, scRR, scSIdx, scChosen, scUpd, scMk, rrCt, shcrFinE, initGuardE, initSidE, cost_v, cost_orE,
        cost_litB,
      cost_encEC, cost_encKEM, cost_widenEC, cost_lenB, cost_eqB, cost_u32OfNat, cost_eqU32, cost_sBool,
        cost_sBytes32,
      cost_sRandom64, cost_sDrKey96, cost_qX25519, cost_qX25519Base, cost_qIsCanonical, cost_qPow8, cost_qSigPkGen,
      cost_qSigSign, cost_qSigVerify, cost_qKemKeyGen, cost_qKemEncaps, cost_qKemDecaps, cost_qHkdfDerive96,
        cost_qChalSign,
      cost_liftBase, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil, List.length_replicate, bits_0, bits_1,
        bits_32,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    try simp (discharger := clear *- ; omega) only [Nat.max_eq_right, Nat.max_eq_left]
    try first | rfl | omega | (ring_nf; try omega)))

@[simp] theorem buildSecretsE_cost {Γ : List PT} (dh1 dh2 dh3 : Expr pqxdhOps Γ (B 32))
    (dh4? : Expr pqxdhOps Γ (.opt (B 32))) (ss : Expr pqxdhOps Γ (B 32)) :
    (buildSecretsE dh1 dh2 dh3 dh4? ss).cost = dh1.cost + dh2.cost + dh3.cost + dh4?.cost + ss.cost + 737 := by
  dsimp only [buildSecretsE, eLet2, eLet, eCaseOpt, widenB, catB, litB, v, Expr.cost]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.add_coe, PNat.val_ofNat, F_X25519_length]
  omega
@[simp] theorem sidEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ sidT) : (sidEq a b).cost = a.cost + b.cost + 41 := by
  kc [sidEq]
@[simp] theorem optU32Eq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ (.opt U32)) :
    (optU32Eq a b).cost = a.cost + b.cost + 16 := by
  kc [optU32Eq]
@[simp] theorem optBytesEq_cost {w : ℕ+} {Γ : List PT} (a b : Expr pqxdhOps Γ (.opt (B w))) :
    (optBytesEq a b).cost = a.cost + b.cost + 2 * w.val + 15 := by
  kc [optBytesEq]
@[simp] theorem kyberEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ (.prod .nat (.prod U32 (.prod U32 (B 32))))) :
    (kyberEq a b).cost = 4 * a.cost + 4 * b.cost + 91 := by
  kc [kyberEq]
@[simp] theorem kyberCheckE_cost {Γ : List PT} (K : Nat)
    (used : Expr pqxdhOps Γ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (entry : Expr pqxdhOps Γ (.prod .nat (.prod U32 (.prod U32 (B 32))))) :
    (kyberCheckE K used entry).cost = used.cost + entry.cost + K * 100 + 16 := by
  kc [kyberCheckE, kyberEq_cost]
@[simp] theorem nonZero32_cost {Γ : List PT} (b : Expr pqxdhOps Γ (B 32)) : (nonZero32 b).cost = b.cost + 131 := by
  kc [nonZero32]
@[simp] theorem dhOptNZ_cost {Γ : List PT} (d : Expr pqxdhOps Γ (.opt (B 32))) : (dhOptNZ d).cost = d.cost + 133 := by
  simp [dhOptNZ, eCaseOpt]
@[simp] theorem findHonestC_cost (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestC S K st ik).cost = ik.cost + (min K S.N_dh) * 206 + 6 := by kc [findHonestC]
@[simp] theorem isAdvRegC_cost (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (isAdvRegC K st pk).cost = pk.cost + K * 69 + 79 := by kc [isAdvRegC]
@[simp] theorem isGameSpkC_cost (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkC S K st pk).cost = pk.cost + (min K S.N_dh) * 206 + 7 := by kc [isGameSpkC]
@[simp] theorem isGameOpkC_cost (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkC S K st pk).cost = pk.cost + (min K S.N_dh) * 206 + 8 := by kc [isGameOpkC]
@[simp] theorem koskBundleOkC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (koskBundleOkC (Δ := Δ) S K st bu).cost = 301 + (min K S.N_dh) * 618 + K * 207 := by
  kc [koskBundleOkC, findHonestC_cost, isAdvRegC_cost, isGameSpkC_cost, isGameOpkC_cost]
@[simp] theorem koskSenderOkC_cost (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkC S K st ik).cost = ik.cost + 97 + (min K S.N_dh) * 206 + K * 69 := by
  kc [koskSenderOkC, findHonestC_cost, isAdvRegC_cost]
@[simp] theorem resolveSigPkC_cost (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkC S K st ik).cost = ik.cost + 19 + (min K S.N_dh) * 206 := by
  kc [resolveSigPkC, findHonestC_cost]
@[simp] theorem honestPeerC_cost (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (honestPeerC S K st ik).cost = ik.cost + 21 + (min K S.N_dh) * 206 := by
  kc [honestPeerC, findHonestC_cost]
@[simp] theorem checkProvC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkProvC (Δ := Δ) S K st bu).cost = 44 + (min K S.N_dh) * 636 + K * 3160 := by
  kc [checkProvC, findHonestC_cost]
@[simp] theorem partnerC_cost {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (partnerC (Δ := Δ) s r).cost = 7361 := by kc [partnerC, optBytesEq_cost]
@[simp] theorem recordRespC_cost (S : Setup) (K : Nat) {Δ : List PT}
    (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy)) :
    (recordRespC S K p).cost = p.cost + 292 + (min K S.N_dh) * 7362 := by kc [recordRespC, partnerC_cost]
@[simp] theorem hkdfOrRoC_true_cost (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfOrRoC K true st sec).cost = sec.cost + 132 + K * 389 := by kc [hkdfOrRoC]
@[simp] theorem hkdfOrRoC_false_cost (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfOrRoC K false st sec).cost = sec.cost + 307 := by kc [hkdfOrRoC]
@[simp] theorem acceptKeysC_cost {Δ : List PT} (inp : Expr pqxdhOps Δ accInpTy) :
    (acceptKeysC inp).cost = inp.cost + 6992 := by
  kc [acceptKeysC, buildSecretsE_cost, nonZero32_cost, dhOptNZ_cost]
@[simp] theorem freshE_cost {Γ : List PT} (K : Nat) (st : Expr pqxdhOps Γ keyIndStateTy)
    (sid : Expr pqxdhOps Γ sidT) :
    (freshE K st sid).cost = st.cost + sid.cost + 16 + K * 45 + max (43 + K * 45) 48 := by
  kc [freshE, sidEq_cost]
@[simp] theorem initFinishC_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (bu : Var Γ₃ bundleT) (uE : Var Γ₄ (.prod .nat principalEntryTy))
    (ekSk : Var Γ₅ (B 32)) (sc : Var Γ₆ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (initFinishC (Δ := Δ) true S K st sid bu uE ekSk sc).cost = 1937 + (min K S.N_dh) * 1048 +
    (min K S.N_sess_tot) * 7362 + K * 3549 := by
  kc [initFinishC, buildSecretsE_cost, hkdfOrRoC_true_cost, honestPeerC_cost, checkProvC_cost, partnerC_cost,
    findHonestC_cost]
@[simp] theorem initFinishC_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (bu : Var Γ₃ bundleT) (uE : Var Γ₄ (.prod .nat principalEntryTy))
    (ekSk : Var Γ₅ (B 32)) (sc : Var Γ₆ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (initFinishC (Δ := Δ) false S K st sid bu uE ekSk sc).cost = 2112 + (min K S.N_dh) * 1048 +
    (min K S.N_sess_tot) * 7362 + K * 3160 := by
  kc [initFinishC, buildSecretsE_cost, hkdfOrRoC_false_cost, honestPeerC_cost, checkProvC_cost, partnerC_cost,
    findHonestC_cost]
@[simp] theorem preCheckC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (sid : Var Γ₂ sidT) (u : Var Γ₃ .nat) (bu : Var Γ₄ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (preCheckC (Δ := Δ) S K st sid u bu).cost = 321 + (min K S.N_dh) * 618 + K * 257 := by
  kc [preCheckC, sidEq_cost, koskBundleOkC_cost]
@[simp] theorem checkSigsC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkSigsC (Δ := Δ) S K st bu).cost = 3457 + (min K S.N_dh) * 206 := by
  kc [checkSigsC, resolveSigPkC_cost]
@[simp] theorem extractC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (extractC (Δ := Δ) S K s bu).cost = 3490 + (min K S.N_dh) * 206 + K * 80 + max 1613 (1597 + K * 3159) := by
  kc [extractC, honestPeerC_cost]
@[simp] theorem initPrinB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (initPrinB (Δ := Δ) K st u).cost = 314 + K * 5 := by
  kc [initPrinB]
@[simp] theorem corruptB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (corruptB (Δ := Δ) K st u).cost = 107 + K * 37 := by
  kc [corruptB]
@[simp] theorem genSpkB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genSpkB (Δ := Δ) K st x).cost = 8798 + K * 20 := by
  kc [genSpkB]
@[simp] theorem genOpkB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genOpkB (Δ := Δ) K st x).cost = 209 + K * 25 := by
  kc [genOpkB]
@[simp] theorem initiateOpkB_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateOpkB (Δ := Δ) true S K st x).cost = 9023 + (min K S.N_dh) * 1872 +
    (min K S.N_sess_tot) * 7362 + K * 3807 := by
  kc [initiateOpkB, initiateC, sidEq_cost, koskBundleOkC_cost, resolveSigPkC_cost, initFinishC_true_cost]
@[simp] theorem initiateOpkB_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateOpkB (Δ := Δ) false S K st x).cost = 9198 + (min K S.N_dh) * 1872 +
    (min K S.N_sess_tot) * 7362 + K * 3418 := by
  kc [initiateOpkB, initiateC, sidEq_cost, koskBundleOkC_cost, resolveSigPkC_cost, initFinishC_false_cost]
@[simp] theorem initiateNoOpkB_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateNoOpkB (Δ := Δ) true S K st x).cost = 9023 + (min K S.N_dh) * 1872 +
    (min K S.N_sess_tot) * 7362 + K * 3807 := by
  kc [initiateNoOpkB, initiateC, sidEq_cost, koskBundleOkC_cost, resolveSigPkC_cost, initFinishC_true_cost]
@[simp] theorem initiateNoOpkB_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateNoOpkB (Δ := Δ) false S K st x).cost = 9198 + (min K S.N_dh) * 1872 +
    (min K S.N_sess_tot) * 7362 + K * 3418 := by
  kc [initiateNoOpkB, initiateC, sidEq_cost, koskBundleOkC_cost, resolveSigPkC_cost, initFinishC_false_cost]
@[simp] theorem acceptOpkB_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptOpkB (Δ := Δ) true S K st x).cost = 13892 + (min K S.N_dh) * 7980 + K * 764 := by
  kc [acceptOpkB, optU32Eq_cost, kyberCheckE_cost, koskSenderOkC_cost, acceptKeysC_cost, hkdfOrRoC_true_cost,
    buildSecretsE_cost, findHonestC_cost, recordRespC_cost]
@[simp] theorem acceptOpkB_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptOpkB (Δ := Δ) false S K st x).cost = 14067 + (min K S.N_dh) * 7980 + K * 375 := by
  kc [acceptOpkB, optU32Eq_cost, kyberCheckE_cost, koskSenderOkC_cost, acceptKeysC_cost, hkdfOrRoC_false_cost,
    buildSecretsE_cost, findHonestC_cost, recordRespC_cost]
@[simp] theorem acceptNoOpkB_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptNoOpkB (Δ := Δ) true S K st x).cost = 13759 + (min K S.N_dh) * 7980 + K * 640 := by
  kc [acceptNoOpkB, optU32Eq_cost, kyberCheckE_cost, koskSenderOkC_cost, acceptKeysC_cost, hkdfOrRoC_true_cost,
    buildSecretsE_cost, findHonestC_cost, recordRespC_cost]
@[simp] theorem acceptNoOpkB_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptNoOpkB (Δ := Δ) false S K st x).cost = 13934 + (min K S.N_dh) * 7980 + K * 251 := by
  kc [acceptNoOpkB, optU32Eq_cost, kyberCheckE_cost, koskSenderOkC_cost, acceptKeysC_cost, hkdfOrRoC_false_cost,
    buildSecretsE_cost, findHonestC_cost, recordRespC_cost]
@[simp] theorem testB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (testB (Δ := Δ) K st sid).cost = 28 + K * 90 + max (43 + K * 45) 48 + max (120 + K * 167) (115 + K * 197) := by
  kc [testB, freshE_cost, sidEq_cost]
@[simp] theorem revealB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (revealB (Δ := Δ) K st sid).cost = 8 + K * 45 + max (128 + K * 167) (128 + K * 197) := by
  kc [revealB, sidEq_cost]
@[simp] theorem roB_true_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sec : Var Γ₂ (B 192))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (roB (Δ := Δ) true K st sec).cost = 224 + K * 389 := by
  kc [roB, hkdfOrRoC_true_cost]
@[simp] theorem roB_false_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sec : Var Γ₂ (B 192))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (roB (Δ := Δ) false K st sec).cost = 5 := by
  kc [roB]
@[simp] theorem revealDhB_true_cost (K : Nat) {Γ₁ Δ : List PT} (st : Var Γ₁ keyIndStateTy) [Ext Γ₁ Δ] :
    (revealDhB (Δ := Δ) true K st).cost = 5 := by
  kc [revealDhB]
@[simp] theorem revealDhB_false_cost (K : Nat) {Γ₁ Δ : List PT} (st : Var Γ₁ keyIndStateTy) [Ext Γ₁ Δ] :
    (revealDhB (Δ := Δ) false K st).cost = 38 + K * 24 := by
  kc [revealDhB]
@[simp] theorem registerB_cost {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (registerB (Δ := Δ) st sk).cost = 248 := by
  kc [registerB]
@[simp] theorem revealSpkB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (revealSpkB (Δ := Δ) K st x).cost = 108 + K * 72 := by
  kc [revealSpkB]
@[simp] theorem onGame_cost {Γ₁ Δ : List PT} (s : Var Γ₁ sigStTy) [Ext Γ₁ Δ]
    (br : (g : Var (keyIndStateTy :: Δ) keyIndStateTy) → Comp pqxdhOps pqPrimIface (keyIndStateTy :: Δ) RS) :
    (onGame (Δ := Δ) s br).cost = (br .zero).cost + 32 := by
  kc [onGame]
@[simp] theorem onBase_cost {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (keyIndStateTy :: Δ) keyIndStateTy) → Comp pqxdhOps pqPrimIface (keyIndStateTy :: Δ) RS) :
    (onBase (Δ := Δ) s br).cost = (br .zero).cost + 70 := by
  kc [onBase]
@[simp] theorem sigInitPrinB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (sigInitPrinB (Δ := Δ) K s u).cost = 358 + K * 10 := by
  kc [sigInitPrinB, onGame_cost, initPrinB_cost]
@[simp] theorem sigCorruptB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (sigCorruptB (Δ := Δ) K s u).cost = 145 + K * 37 := by
  kc [sigCorruptB, onGame_cost, corruptB_cost]
@[simp] theorem sigGenSpkB_cost (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy) (x : Var Γ₂ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigGenSpkB (Δ := Δ) K s x).cost = 8837 + K * 20 := by
  kc [sigGenSpkB, onGame_cost, genSpkB_cost]
@[simp] theorem sigInitiateB_true_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigInitiateB (Δ := Δ) true S K true s x).cost = 12547 + (min K S.N_dh) * 2078 +
    (min K S.N_sess_tot) * 7362 + K * 3887 + max 1613 (1597 + K * 3159) := by
  kc [sigInitiateB, extractC_cost, initiateOpkB_true_cost]
@[simp] theorem sigInitiateB_true_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigInitiateB (Δ := Δ) true S K false s x).cost = 12547 + (min K S.N_dh) * 2078 +
    (min K S.N_sess_tot) * 7362 + K * 3887 + max 1613 (1597 + K * 3159) := by
  kc [sigInitiateB, extractC_cost, initiateNoOpkB_true_cost]
@[simp] theorem sigInitiateB_false_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigInitiateB (Δ := Δ) false S K true s x).cost = 12722 + (min K S.N_dh) * 2078 +
    (min K S.N_sess_tot) * 7362 + K * 3498 + max 1613 (1597 + K * 3159) := by
  kc [sigInitiateB, extractC_cost, initiateOpkB_false_cost]
@[simp] theorem sigInitiateB_false_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigInitiateB (Δ := Δ) false S K false s x).cost = 12722 + (min K S.N_dh) * 2078 +
    (min K S.N_sess_tot) * 7362 + K * 3498 + max 1613 (1597 + K * 3159) := by
  kc [sigInitiateB, extractC_cost, initiateNoOpkB_false_cost]
@[simp] theorem shcrGenSpkB_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrGenSpkB (Δ := Δ) S K s x).cost = 8885 + K * 20 := by
  kc [shcrGenSpkB, onBase_cost, genSpkB_cost]
@[simp] theorem shcrInitiateC_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrInitiateC (Δ := Δ) S K true s x).cost = 9132 + (min K S.N_dh) * 1872 +
    (min K S.N_sess_tot) * 7362 + K * 3806 := by
  kc [shcrInitiateC, preCheckC_cost, checkSigsC_cost, initFinishC_true_cost]
@[simp] theorem shcrInitiateC_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrInitiateC (Δ := Δ) S K false s x).cost = 9132 + (min K S.N_dh) * 1872 +
    (min K S.N_sess_tot) * 7362 + K * 3806 := by
  kc [shcrInitiateC, preCheckC_cost, checkSigsC_cost, initFinishC_true_cost]
@[simp] theorem shcrAcceptB_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K true s x).cost = 18874 + (min K S.N_dh) * 7980 + K * 788 := by
  kc [shcrAcceptB, onBase_cost, acceptOpkB_true_cost]
@[simp] theorem shcrAcceptB_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K false s x).cost = 18741 + (min K S.N_dh) * 7980 + K * 664 := by
  kc [shcrAcceptB, onBase_cost, acceptNoOpkB_true_cost]
@[simp] theorem tryPauseC_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (tryPauseC (Δ := Δ) S K true s x).cost = 3843 + (min K S.N_dh) * 824 + K * 257 := by
  kc [tryPauseC, preCheckC_cost, checkSigsC_cost]
@[simp] theorem tryPauseC_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (tryPauseC (Δ := Δ) S K false s x).cost = 3843 + (min K S.N_dh) * 824 + K * 257 := by
  kc [tryPauseC, preCheckC_cost, checkSigsC_cost]
@[simp] theorem pauseCheckC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (pauseCheckC (Δ := Δ) S K s q).cost = 3855 + (min K S.N_dh) * 824 + K * 257 := by
  kc [pauseCheckC, tryPauseC_true_cost, tryPauseC_false_cost]
@[simp] theorem shcrResumeC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT} (sc : Var Γ₁ (.prod (B 32) (B 1568)))
    (d : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeC (Δ := Δ) S K sc d s).cost = 2155 + (min K S.N_dh) * 1048 +
    (min K S.N_sess_tot) * 7362 + K * 3549 := by
  kc [shcrResumeC, initFinishC_true_cost]
@[simp] theorem shcrExtractC_cost (Q : Nat) {Γ₁ Γ₃ Δ : List PT} (sc : Var Γ₁ (.prod (B 32) (B 1568)))
    (s : Var Γ₃ shcrStTy) [Ext Γ₁ Δ] [Ext Γ₃ Δ] :
    (shcrExtractC (Δ := Δ) Q sc s).cost = 20 + Q * 11168 := by kc [shcrExtractC, optBytesEq_cost]

end CostSimp

/-! ## Handler and reduction cost bounds -/

/-- Loop bound for `KeyInd` game-state lists across at most `b.q_total` queries. -/
@[expose] def keyIndLoopBound (b : QueryBudget) : Nat := 2 * b.q_total + 1

theorem bits_le_add_one (n : Nat) : bits n ≤ n + 1 := ReductionDsl.bits_le_succ n
theorem nRecv_le_spk_tot (S : Setup) : nRecv S ≤ S.N_spk_tot := by
  unfold nRecv Setup.N_spk_tot
  split
  · exact Nat.zero_le _
  · exact Nat.le_mul_of_pos_left S.N_recv (by omega)
theorem bits_nRecv_le (S : Setup) : bits (nRecv S) ≤ S.N_dh + 1 := by
  have := bits_le_add_one (nRecv S)
  have := nRecv_le_spk_tot S
  unfold Setup.N_dh
  omega

theorem sigHandleC_cost_le (useRo : Bool) (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigHandleC (Δ := Δ) useRo S K s q).cost ≤ 14389 + (min K S.N_dh) * 7980 +
    (min K S.N_sess_tot) * 7362 + K * 7046 := by
  cases useRo <;> (
    simp only [sigHandleC, caseSumV, isSomeE, sgForgery, rNone, onGame_cost, sigInitPrinB_cost, sigCorruptB_cost,
      sigGenSpkB_cost,
      genOpkB_cost, sigInitiateB_true_true_cost, sigInitiateB_true_false_cost, sigInitiateB_false_true_cost,
        sigInitiateB_false_false_cost,
      acceptOpkB_true_cost, acceptOpkB_false_cost, acceptNoOpkB_true_cost, acceptNoOpkB_false_cost, testB_cost,
        roB_true_cost, roB_false_cost,
      revealDhB_true_cost, revealDhB_false_cost, revealB_cost, registerB_cost, revealSpkB_cost, cost_v, Comp.cost,
        Expr.cost]
    generalize min K S.N_dh = md; generalize min K S.N_sess_tot = ms; omega)

theorem sigKeyIndProg_handle_cost_le (useRo : Bool) (S : Setup) (K : Nat) :
    (sigKeyIndProg useRo S K).handle.cost ≤ 14389 + (min K S.N_dh) * 7980 + (min K S.N_sess_tot) * 7362 + K * 7046 :=
  sigHandleC_cost_le useRo S K (Γ₁ := [sigStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [sigStTy,
    keyIndQueryTy]) .zero .zero

theorem sigKeyIndProg_init_cost (useRo : Bool) (S : Setup) (K : Nat) :
    (sigKeyIndProg useRo S K).init.cost = 37 + bits S.N_id + bits (min K S.N_spk_tot) := by
  simp only [sigKeyIndProg, emptyStE, stMk, bindV, cost_liftBase, cost_sIndex, cost_sBool, cost_v, Comp.cost,
    Expr.cost]
  omega

theorem sigKeyIndProg_finish_cost (useRo : Bool) (S : Setup) (K : Nat) :
    (sigKeyIndProg useRo S K).finish.cost = if S.N_id = 0 then 1637 else 1643 := by
  dsimp only [sigKeyIndProg]
  split
  · simp only [cost_litB, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil]
  · simp only [sgForgery, eCaseOpt, cost_litB, cost_v, Comp.cost, Expr.cost, PNat.val_ofNat, List.length_nil]
    simp (discharger := clear *- ; omega) only [Nat.max_eq_left]

theorem sigKeyIndProg_finish_cost_le (useRo : Bool) (S : Setup) (K : Nat) :
    (sigKeyIndProg useRo S K).finish.cost ≤ 1643 := by
  rw [sigKeyIndProg_finish_cost]
  split <;> omega
theorem bits_eq_log2_succ (n : Nat) : bits n = Nat.log 2 n + 1 := rfl

theorem security_stepCostBudget_le (S : Setup) (b : QueryBudget) :
    _root_.SignalPqxdh.Security.stepCostBudget S b ≤ stepCostBudget S b := by
  unfold _root_.SignalPqxdh.Security.stepCostBudget stepCostBudget
  dsimp only
  have hL := _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead
  generalize _root_.SignalPqxdh.Security.stepCostLead = L at hL ⊢
  have hmd := Nat.min_le_right b.q_total S.N_dh
  have hms := Nat.min_le_right b.q_total S.N_sess_tot
  have hld := Nat.log_le_self 2 S.N_dh
  have hls := Nat.log_le_self 2 S.N_sess_tot
  have hsq : (min b.q_total S.N_dh) ^ 2 ≤ S.N_dh ^ 2 := Nat.pow_le_pow_left hmd 2
  have hpr : 2 ^ 8 * min b.q_total S.N_dh * min b.q_total S.N_sess_tot ≤ 2 ^ 8 * S.N_dh * S.N_sess_tot :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ 8) hmd) hms
  have hlin := Nat.mul_le_mul_left (b.q_total + 1) (show L * (b.q_total + 1) + 2 ^ 15 *
    (min b.q_total S.N_dh + min b.q_total S.N_sess_tot) +
      2 ^ 10 * (Nat.log 2 S.N_dh + Nat.log 2 S.N_sess_tot) ≤ L * (b.q_total + S.N_dh + S.N_sess_tot + 1) by
    have := Nat.mul_le_mul_right (S.N_dh + S.N_sess_tot) hL; nlinarith)
  nlinarith

theorem shcrPostC_cost_tight_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPostC (Δ := Δ) S K s q).cost ≤ 18910 + (min K S.N_dh) * 7980 + (min K S.N_sess_tot) * 7362 + K * 3806 := by
  simp only [shcrPostC, caseSumV, onBase_cost, initPrinB_cost, corruptB_cost, shcrGenSpkB_cost, genOpkB_cost,
    shcrInitiateC_true_cost,
    shcrInitiateC_false_cost, shcrAcceptB_true_cost, shcrAcceptB_false_cost, testB_cost, roB_true_cost,
      revealDhB_true_cost, revealB_cost,
    registerB_cost, revealSpkB_cost, cost_v, Comp.cost]; omega

theorem shcrKeyIndProg_handlePost_cost_tight_le (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).handlePost.cost ≤ 18910 + (min K S.N_dh) * 7980 + (min K S.N_sess_tot) * 7362 + K * 3806 :=
  shcrPostC_cost_tight_le S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy,
    keyIndQueryTy]) .zero .zero

theorem shcrPreC_cost_tight_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPreC (Δ := Δ) S K s q).cost ≤ 22778 + (min K S.N_dh) * 8804 + (min K S.N_sess_tot) * 7362 + K * 4063 := by
  simp only [shcrPreC, bindV, caseOptV, pauseCheckC_cost, buPqspkB, cost_v, Comp.cost, Expr.cost]
  have := shcrPostC_cost_tight_le S K (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := (.opt pauseTy) :: Δ) s q
  omega

theorem shcrKeyIndProg_handlePre_cost_tight_le (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).handlePre.cost ≤ 22778 + (min K S.N_dh) * 8804 + (min K S.N_sess_tot) * 7362 + K * 4063 :=
  shcrPreC_cost_tight_le S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy,
    keyIndQueryTy]) .zero .zero

theorem shcrKeyIndProg_resume_cost (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).resume.cost = 2155 + (min K S.N_dh) * 1048 + (min K S.N_sess_tot) * 7362 + K * 3549 :=
  shcrResumeC_cost S K (Γ₁ := [.prod (B 32) (B 1568)]) (Γ₂ := [pauseTy, .prod (B 32) (B 1568)]) (Γ₃ := [shcrStTy,
    pauseTy, .prod (B 32) (B 1568)]) (Δ := [shcrStTy, pauseTy, .prod (B 32) (B 1568)]) .zero .zero .zero

theorem shcrKeyIndProg_finish_cost (S : Setup) (Q K : Nat) : (shcrKeyIndProg S Q K).finish.cost = 20 + Q * 11168 :=
  shcrExtractC_cost Q (Γ₁ := [.prod (B 32) (B 1568)]) (Γ₃ := [shcrStTy, .bool,
    .prod (B 32) (B 1568)]) (Δ := [shcrStTy, .bool, .prod (B 32) (B 1568)]) .zero .zero

theorem shcrKeyIndProg_init_cost (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).init.cost = if S.N_spk_tot * S.N_send_tot =
    0 then 49 else 58 + bits S.N_id + bits S.N_recv + bits S.N_send_tot := by
  dsimp only [shcrKeyIndProg]
  split
  · simp only [emptyStE, stMk, scMk, bindV, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]
  · simp only [emptyStE, stMk, scMk, bindV, cost_sIndex, cost_sBool, cost_v, Comp.cost, Expr.cost, bits_0]
    omega

theorem shcrKeyIndProg_init_cost_le (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).init.cost ≤ 61 + 3 * Nat.log 2 S.N_dh := by
  rw [shcrKeyIndProg_init_cost]
  split
  · omega
  · next h =>
    have hSpkPos : 0 < S.N_spk_tot := Nat.pos_of_ne_zero fun h0 => h (by simp [h0])
    have hIdPos : 1 ≤ S.N_id := Nat.pos_of_ne_zero fun h0 => by
      unfold Setup.N_spk_tot at hSpkPos
      simp [h0] at hSpkPos
    have := Nat.le_mul_of_pos_left S.N_recv hIdPos
    have := Nat.log_mono_right (b := 2) (show S.N_id ≤ S.N_dh by unfold Setup.N_dh; omega)
    have := Nat.log_mono_right (b := 2) (show S.N_recv ≤ S.N_dh by unfold Setup.N_dh Setup.N_spk_tot at *; omega)
    have := Nat.log_mono_right (b := 2) (show S.N_send_tot ≤ S.N_dh by unfold Setup.N_dh; omega)
    simp only [bits_eq_log2_succ]
    omega

theorem shcrKeyIndProg_chDone_cost (S : Setup) (Q K : Nat) : (shcrKeyIndProg S Q K).chDone.cost = 5 := by
  simp [shcrKeyIndProg, scTPk, Comp.cost, Expr.cost]

/-! ## Primitive-query weights and bounds -/

@[expose] def primW : pqPrimIface.Tag → ℕ := fun _ => 1
@[expose] def primWS : pqPrimIface.smp.Samp → ℕ := fun _ => 0

@[expose] def sigPrimW : pqxdhEufCmaIface.Tag → ℕ
  | .inl _ => 1
  | .inr _ => 0

@[expose] def sigWS : pqxdhEufCmaIface.smp.Samp → ℕ := fun _ => 0

@[simp] theorem queries_liftBase {Γ : List PT} {τ : PT} (c : Comp pqxdhOps pqPrimIface Γ τ) :
    (liftBase c).queries sigPrimW sigWS = c.queries primW primWS := by
  induction c <;> simp [liftBase, Comp.queries, sigPrimW, primW, sigWS, primWS, *]
@[simp] theorem queries_sBool {Γ : List PT} : (sBool (Γ := Γ)).queries primW primWS = 0 := rfl
@[simp] theorem queries_sBytes32 {Γ : List PT} : (sBytes32 (Γ := Γ)).queries primW primWS = 0 := rfl
@[simp] theorem queries_sRandom64 {Γ : List PT} : (sRandom64 (Γ := Γ)).queries primW primWS = 0 := rfl
@[simp] theorem queries_sDrKey96 {Γ : List PT} : (sDrKey96 (Γ := Γ)).queries primW primWS = 0 := rfl
@[simp] theorem queries_sIndex (N : Nat) {Γ : List PT} : (sIndex (Γ := Γ) N).queries primW primWS = 0 := rfl
@[simp] theorem queries_qKemKeyGen {Γ : List PT} (e : Expr pqxdhOps Γ (B 64)) :
    (qKemKeyGen e).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qX25519Base {Γ : List PT} (sk : Expr pqxdhOps Γ (B 32)) :
    (qX25519Base sk).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qX25519 {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (B 32))) :
    (qX25519 e).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qPow8 {Γ : List PT} (pk : Expr pqxdhOps Γ (B 32)) : (qPow8 pk).queries primW primWS = 1 := rfl
@[simp] theorem queries_qIsCanonical {Γ : List PT} (pk : Expr pqxdhOps Γ (B 32)) :
    (qIsCanonical pk).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qSigPkGen {Γ : List PT} (sk : Expr pqxdhOps Γ (B 32)) :
    (qSigPkGen sk).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qSigSign (w : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B w) (B 64)))) :
    (qSigSign w e).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qSigVerify (w : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B w) (B 64)))) :
    (qSigVerify w e).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qKemEncaps {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 1568) (B 32))) :
    (qKemEncaps e).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qKemDecaps {Γ : List PT} (e : Expr pqxdhOps Γ (.prod (B 3168) (B 1568))) :
    (qKemDecaps e).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qHkdfDerive96 (w : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (B w)) :
    (qHkdfDerive96 w e).queries primW primWS = 1 :=
  rfl
@[simp] theorem queries_qChalSign (m : ℕ+) {Γ : List PT} (e : Expr pqxdhOps Γ (B m)) :
    (qChalSign m e).queries sigPrimW sigWS = 0 :=
  rfl

section QuerySimp

local macro "kq" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [$xs,*, bindV, letV, caseOptV, caseSumV, findMV, anyMV, Comp.queries]; try omega))

@[simp] theorem findHonestC_queries (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestC S K st ik).queries primW primWS = (min K S.N_dh) * 2 := by
  kq [findHonestC]
@[simp] theorem isAdvRegC_queries (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (isAdvRegC K st pk).queries primW primWS = 1 := by
  kq [isAdvRegC]
@[simp] theorem isGameSpkC_queries (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkC S K st pk).queries primW primWS = (min K S.N_dh) * 2 := by
  kq [isGameSpkC]
@[simp] theorem isGameOpkC_queries (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkC S K st pk).queries primW primWS = (min K S.N_dh) * 2 := by
  kq [isGameOpkC]
@[simp] theorem koskBundleOkC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (koskBundleOkC (Δ := Δ) S K st bu).queries primW primWS = 3 + (min K S.N_dh) * 6 := by
  kq [koskBundleOkC]
@[simp] theorem koskSenderOkC_queries (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkC S K st ik).queries primW primWS = 1 + (min K S.N_dh) * 2 := by
  kq [koskSenderOkC]
@[simp] theorem resolveSigPkC_queries (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkC S K st ik).queries primW primWS = (min K S.N_dh) * 2 := by
  kq [resolveSigPkC]
@[simp] theorem honestPeerC_queries (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (honestPeerC S K st ik).queries primW primWS = (min K S.N_dh) * 2 := by
  kq [honestPeerC]
@[simp] theorem checkProvC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkProvC (Δ := Δ) S K st bu).queries primW primWS = (min K S.N_dh) * 6 := by
  kq [checkProvC]
@[simp] theorem partnerC_queries {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (partnerC (Δ := Δ) s r).queries primW primWS = 8 :=
  rfl
@[simp] theorem recordRespC_queries (S : Setup) (K : Nat) {Δ : List PT}
    (p : Expr pqxdhOps Δ (.prod keyIndRespEntryTy keyIndStateTy)) :
    (recordRespC S K p).queries primW primWS = (min K S.N_dh) * 8 := by
  kq [recordRespC]
@[simp] theorem hkdfOrRoC_true_queries (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfOrRoC K true st sec).queries primW primWS = 0 := by
  kq [hkdfOrRoC]
@[simp] theorem hkdfOrRoC_false_queries (K : Nat) {Γ Δ : List PT} (st : Var Γ keyIndStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfOrRoC K false st sec).queries primW primWS = 1 := by
  kq [hkdfOrRoC]
@[simp] theorem acceptKeysC_queries {Δ : List PT} (inp : Expr pqxdhOps Δ accInpTy) :
    (acceptKeysC inp).queries primW primWS = 7 :=
  rfl
@[simp] theorem initFinishC_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (bu : Var Γ₃ bundleT) (uE : Var Γ₄ (.prod .nat principalEntryTy))
    (ekSk : Var Γ₅ (B 32)) (sc : Var Γ₆ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (initFinishC (Δ := Δ) true S K st sid bu uE ekSk sc).queries primW primWS = 5 + (min K S.N_dh) * 10 +
    (min K S.N_sess_tot) * 8 := by
  kq [initFinishC]
@[simp] theorem initFinishC_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) (bu : Var Γ₃ bundleT) (uE : Var Γ₄ (.prod .nat principalEntryTy))
    (ekSk : Var Γ₅ (B 32)) (sc : Var Γ₆ (.prod (B 32) (B 1568))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (initFinishC (Δ := Δ) false S K st sid bu uE ekSk sc).queries primW primWS = 6 + (min K S.N_dh) * 10 +
    (min K S.N_sess_tot) * 8 := by
  kq [initFinishC]
@[simp] theorem preCheckC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (sid : Var Γ₂ sidT) (u : Var Γ₃ .nat) (bu : Var Γ₄ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (preCheckC (Δ := Δ) S K st sid u bu).queries primW primWS = 3 + (min K S.N_dh) * 6 := by
  kq [preCheckC]
@[simp] theorem checkSigsC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (bu : Var Γ₂ bundleT) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkSigsC (Δ := Δ) S K st bu).queries primW primWS = 2 + (min K S.N_dh) * 2 := by
  kq [checkSigsC]
@[simp] theorem extractC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (extractC (Δ := Δ) S K s bu).queries sigPrimW sigWS = 2 + (min K S.N_dh) * 2 := by
  kq [extractC]
@[simp] theorem onGame_queries {Γ₁ Δ : List PT} (s : Var Γ₁ sigStTy) [Ext Γ₁ Δ]
    (br : (g : Var (keyIndStateTy :: Δ) keyIndStateTy) → Comp pqxdhOps pqPrimIface (keyIndStateTy :: Δ) RS) :
    (onGame (Δ := Δ) s br).queries sigPrimW sigWS = (br .zero).queries primW primWS := by
  kq [onGame]
@[simp] theorem onBase_queries {Γ₁ Δ : List PT} (s : Var Γ₁ shcrStTy) [Ext Γ₁ Δ]
    (br : (g : Var (keyIndStateTy :: Δ) keyIndStateTy) → Comp pqxdhOps pqPrimIface (keyIndStateTy :: Δ) RS) :
    (onBase (Δ := Δ) s br).queries primW primWS = (br .zero).queries primW primWS := by
  kq [onBase]
@[simp] theorem initPrinB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initPrinB (Δ := Δ) K st u).queries primW primWS = 2 := by
  kq [initPrinB]
@[simp] theorem corruptB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (corruptB (Δ := Δ) K st u).queries primW primWS = 0 := by
  kq [corruptB]
@[simp] theorem genSpkB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genSpkB (Δ := Δ) K st x).queries primW primWS = 4 := by
  kq [genSpkB]
@[simp] theorem genOpkB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genOpkB (Δ := Δ) K st x).queries primW primWS = 1 := by
  kq [genOpkB]
@[simp] theorem initiateOpkB_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateOpkB (Δ := Δ) true S K st x).queries primW primWS =
    11 + (min K S.N_dh) * 18 + (min K S.N_sess_tot) * 8 := by
  kq [initiateOpkB, initiateC]
@[simp] theorem initiateOpkB_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateOpkB (Δ := Δ) false S K st x).queries primW primWS =
    12 + (min K S.N_dh) * 18 + (min K S.N_sess_tot) * 8 := by
  kq [initiateOpkB, initiateC]
@[simp] theorem initiateNoOpkB_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateNoOpkB (Δ := Δ) true S K st x).queries primW primWS =
    11 + (min K S.N_dh) * 18 + (min K S.N_sess_tot) * 8 := by
  kq [initiateNoOpkB, initiateC]
@[simp] theorem initiateNoOpkB_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initiateNoOpkB (Δ := Δ) false S K st x).queries primW primWS =
    12 + (min K S.N_dh) * 18 + (min K S.N_sess_tot) * 8 := by
  kq [initiateNoOpkB, initiateC]
@[simp] theorem acceptOpkB_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptOpkB (Δ := Δ) true S K st x).queries primW primWS = 13 + (min K S.N_dh) * 14 := by
  kq [acceptOpkB]
@[simp] theorem acceptOpkB_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptOpkB (Δ := Δ) false S K st x).queries primW primWS = 14 + (min K S.N_dh) * 14 := by
  kq [acceptOpkB]
@[simp] theorem acceptNoOpkB_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptNoOpkB (Δ := Δ) true S K st x).queries primW primWS = 12 + (min K S.N_dh) * 14 := by
  kq [acceptNoOpkB]
@[simp] theorem acceptNoOpkB_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (acceptNoOpkB (Δ := Δ) false S K st x).queries primW primWS = 13 + (min K S.N_dh) * 14 := by
  kq [acceptNoOpkB]
@[simp] theorem testB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (testB (Δ := Δ) K st sid).queries primW primWS = 0 := by
  kq [testB]
@[simp] theorem revealB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sidT)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (revealB (Δ := Δ) K st sid).queries primW primWS = 0 := by
  kq [revealB]
@[simp] theorem roB_queries (useRo : Bool) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (sec : Var Γ₂ (B 192)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (roB (Δ := Δ) useRo K st sec).queries primW primWS = 0 := by
  cases useRo <;> kq [roB]
@[simp] theorem revealDhB_queries (useRo : Bool) (K : Nat) {Γ₁ Δ : List PT} (st : Var Γ₁ keyIndStateTy) [Ext Γ₁ Δ] :
    (revealDhB (Δ := Δ) useRo K st).queries primW primWS = 0 := by
  cases useRo <;> kq [revealDhB]
@[simp] theorem registerB_queries {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (registerB (Δ := Δ) st sk).queries primW primWS = 2 := by
  kq [registerB]
@[simp] theorem revealSpkB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ keyIndStateTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (revealSpkB (Δ := Δ) K st x).queries primW primWS = 0 := by
  kq [revealSpkB]
@[simp] theorem sigInitPrinB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (sigInitPrinB (Δ := Δ) K s u).queries sigPrimW sigWS = 2 := by
  kq [sigInitPrinB]
@[simp] theorem sigCorruptB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy) (u : Var Γ₂ .nat) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] :
    (sigCorruptB (Δ := Δ) K s u).queries sigPrimW sigWS = 0 := by
  kq [sigCorruptB]
@[simp] theorem sigGenSpkB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy) (x : Var Γ₂ (.prod .nat .nat))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigGenSpkB (Δ := Δ) K s x).queries sigPrimW sigWS = 4 := by
  kq [sigGenSpkB]
@[simp] theorem sigInitiateB_true_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigInitiateB (Δ := Δ) true S K opk s x).queries sigPrimW sigWS =
    13 + (min K S.N_dh) * 20 + (min K S.N_sess_tot) * 8 := by
  cases opk <;> kq [sigInitiateB]
@[simp] theorem sigInitiateB_false_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigInitiateB (Δ := Δ) false S K opk s x).queries sigPrimW sigWS =
    14 + (min K S.N_dh) * 20 + (min K S.N_sess_tot) * 8 := by
  cases opk <;> kq [sigInitiateB]
@[simp] theorem shcrGenSpkB_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrGenSpkB (Δ := Δ) S K s x).queries primW primWS = 4 := by
  kq [shcrGenSpkB]
@[simp] theorem shcrInitiateC_queries (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ initQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrInitiateC (Δ := Δ) S K opk s x).queries primW primWS = 11 + (min K S.N_dh) * 18 + (min K S.N_sess_tot) * 8 :=
    by
  kq [shcrInitiateC]
@[simp] theorem shcrAcceptB_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K true s x).queries primW primWS = 14 + (min K S.N_dh) * 14 := by
  kq [shcrAcceptB]
@[simp] theorem shcrAcceptB_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (x : Var Γ₂ accQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrAcceptB (Δ := Δ) S K false s x).queries primW primWS = 13 + (min K S.N_dh) * 14 := by
  kq [shcrAcceptB]

/- The two `useRo` branches are split to keep kernel checking within memory limits. -/
theorem sigHandleC_queries_le_false (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigHandleC (Δ := Δ) false S K s q).queries sigPrimW sigWS ≤ (min K S.N_dh) * 20 +
    (min K S.N_sess_tot) * 8 + 17 := by
  kq [sigHandleC]
theorem sigHandleC_queries_le_true (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigHandleC (Δ := Δ) true S K s q).queries sigPrimW sigWS ≤ (min K S.N_dh) * 20 +
    (min K S.N_sess_tot) * 8 + 17 := by
  kq [sigHandleC]
theorem sigHandleC_queries_le (useRo : Bool) (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ sigStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (sigHandleC (Δ := Δ) useRo S K s q).queries sigPrimW sigWS ≤ (min K S.N_dh) * 20 +
    (min K S.N_sess_tot) * 8 + 17 := by
  cases useRo
  exacts [sigHandleC_queries_le_false S K s q, sigHandleC_queries_le_true S K s q]
theorem sigKeyIndProg_handle_primQueries_le (useRo : Bool) (S : Setup) (K : Nat) :
    (sigKeyIndProg useRo S K).handle.queries sigPrimW sigWS ≤ (min K S.N_dh) * 20 + (min K S.N_sess_tot) * 8 + 17 :=
  sigHandleC_queries_le useRo S K (Γ₁ := [sigStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [sigStTy,
    keyIndQueryTy]) .zero .zero
theorem sigKeyIndProg_init_primQueries (useRo : Bool) (S : Setup) (K : Nat) :
    (sigKeyIndProg useRo S K).init.queries sigPrimW sigWS = 0 := by
  kq [sigKeyIndProg]
theorem sigKeyIndProg_finish_primQueries (useRo : Bool) (S : Setup) (K : Nat) :
    (sigKeyIndProg useRo S K).finish.queries sigPrimW sigWS = 0 :=
  rfl

theorem sigKeyIndProg_totalPrimQueries_le (useRo : Bool) (S : Setup) (b : QueryBudget) (K : Nat) :
    (sigKeyIndProg useRo S K).totalQueries sigPrimW sigWS b.q_total ≤ b.q_total *
    (S.N_dh * 20 + S.N_sess_tot * 8 + 17) := by
  simp only [CostedReduction.totalQueries, sigKeyIndProg_init_primQueries, sigKeyIndProg_finish_primQueries,
    Nat.zero_add, Nat.add_zero]
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  exact Nat.mul_le_mul_left _ (le_trans (sigKeyIndProg_handle_primQueries_le useRo S K) (by omega))

theorem shcrPostC_queries_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPostC (Δ := Δ) S K s q).queries primW primWS ≤ 18 + (min K S.N_dh) * 18 + (min K S.N_sess_tot) * 8 := by
  kq [shcrPostC]
theorem shcrKeyIndProg_handlePost_primQueries_le (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).handlePost.queries primW primWS ≤ 16 * (4 * (min K S.N_dh) + (min K S.N_sess_tot) + 4) :=
  (shcrPostC_queries_le S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy,
    keyIndQueryTy]) .zero .zero).trans (by omega)
theorem shcrPreC_queries_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy) (q : Var Γ₂ keyIndQueryTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPreC (Δ := Δ) S K s q).queries primW primWS ≤ 16 * (4 * (min K S.N_dh) + (min K S.N_sess_tot) + 4) := by
  have := shcrPostC_queries_le S K (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := (.opt pauseTy) :: Δ) s q
  kq [shcrPreC, pauseCheckC, tryPauseC]
theorem shcrKeyIndProg_handlePre_primQueries_le (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).handlePre.queries primW primWS ≤ 16 * (4 * (min K S.N_dh) + (min K S.N_sess_tot) + 4) :=
  shcrPreC_queries_le S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy,
    keyIndQueryTy]) .zero .zero
theorem shcrResumeC_queries_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT} (sc : Var Γ₁ (.prod (B 32) (B 1568)))
    (p : Var Γ₂ pauseTy) (s : Var Γ₃ shcrStTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (shcrResumeC (Δ := Δ) S K sc p s).queries primW primWS ≤ 16 *
    (4 * (min K S.N_dh) + (min K S.N_sess_tot) + 4) := by
  kq [shcrResumeC]
theorem shcrKeyIndProg_resume_primQueries_le (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).resume.queries primW primWS ≤ 16 * (4 * (min K S.N_dh) + (min K S.N_sess_tot) + 4) :=
  shcrResumeC_queries_le S K (Γ₁ := [.prod (B 32) (B 1568)]) (Γ₂ := [pauseTy,
    .prod (B 32) (B 1568)]) (Γ₃ := [shcrStTy, pauseTy, .prod (B 32) (B 1568)]) (Δ := [shcrStTy, pauseTy,
    .prod (B 32) (B 1568)]) .zero .zero .zero
theorem shcrExtractC_queries (Q : Nat) {Γ₁ Γ₃ Δ : List PT} (sc : Var Γ₁ (.prod (B 32) (B 1568))) (s : Var Γ₃ shcrStTy)
    [Ext Γ₁ Δ] [Ext Γ₃ Δ] :
    (shcrExtractC (Δ := Δ) Q sc s).queries primW primWS = Q := by kq [shcrExtractC]
theorem shcrKeyIndProg_finish_primQueries (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).finish.queries primW primWS = Q :=
  shcrExtractC_queries Q (Γ₁ := [.prod (B 32) (B 1568)]) (Γ₃ := [shcrStTy, .bool,
    .prod (B 32) (B 1568)]) (Δ := [shcrStTy, .bool, .prod (B 32) (B 1568)]) .zero .zero
theorem shcrKeyIndProg_init_primQueries (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).init.queries primW primWS = 0 := by
  dsimp only [shcrKeyIndProg]
  split <;> simp [bindV, Comp.queries]
theorem shcrKeyIndProg_chDone_primQueries (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).chDone.queries primW primWS = 0 :=
  rfl

theorem shcrKeyIndProg_totalQueries_le (S : Setup) (b : QueryBudget) (K : Nat) :
    (shcrKeyIndProg S b.q_total K).totalQueries primW primWS b.q_total ≤ primQueryBudget S b := by
  have h1 := shcrKeyIndProg_handlePre_primQueries_le S b.q_total K
  have h2 := shcrKeyIndProg_handlePost_primQueries_le S b.q_total K
  have h3 := shcrKeyIndProg_resume_primQueries_le S b.q_total K
  have hmd := Nat.min_le_right K S.N_dh
  have hms := Nat.min_le_right K S.N_sess_tot
  simp only [TwoStageCostedReduction.totalQueries, primQueryBudget, shcrKeyIndProg_finish_primQueries,
    shcrKeyIndProg_init_primQueries, shcrKeyIndProg_chDone_primQueries, Nat.zero_max]
  have hM : max ((shcrKeyIndProg S b.q_total K).handlePre.queries primW primWS)
    ((shcrKeyIndProg S b.q_total K).handlePost.queries primW primWS) ≤ 16 * (4 * S.N_dh + S.N_sess_tot + 4) :=
    max_le (by omega) (by omega)
  have := Nat.mul_le_mul_left b.q_total hM
  have : (shcrKeyIndProg S b.q_total K).resume.queries primW primWS ≤ 16 * (4 * S.N_dh + S.N_sess_tot + 4) :=
    h3.trans (by omega)
  clear h1 h2 h3 hM
  nlinarith

end QuerySimp

/-! ## Query-bound soundness and AST size bounds -/

section GRed2QueryBound
variable {Sg : Sig} {O : Ops Sg} {ι : Type} {T : OracleSpec ι} {I : Iface Sg T}

theorem TwoStageCostedReduction.eval1_queryBound {κ : Type} {G : OracleSpec κ} {C : GameCodec Sg G}
    {rIn aIn aOut ch rIn2 out : Ty Sg} (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0) (A : aIn.denote →
      OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (R.eval1 A x fuel dflt).IsQueryBoundP P (R.totalQueries w ws fuel) :=
  (_root_.ReductionDsl.TwoStageCostedReduction.eval1_queryBound R P w ws hw hU A x fuel dflt).mono
    (by
      simp only [TwoStageCostedReduction.totalQueries]
      have := Nat.mul_le_mul_left fuel (Nat.le_max_left (R.handlePre.queries w ws) (R.handlePost.queries w ws))
      omega)

theorem TwoStageCostedReduction.eval2_queryBound {κ : Type} {G : OracleSpec κ} {C : GameCodec Sg G}
    {rIn aIn aOut ch rIn2 out : Ty Sg} (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (P : ι → Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g)
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP P 0) (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote)
      (fuel : ℕ) (dflt : aOut.denote) :
    (R.eval2 m y fuel dflt).IsQueryBoundP P (R.totalQueries w ws fuel) :=
  (_root_.ReductionDsl.TwoStageCostedReduction.eval2_queryBound R P w ws hw hU m y fuel dflt).mono
    (by
      simp only [TwoStageCostedReduction.totalQueries]
      have := Nat.mul_le_mul_left fuel (Nat.le_max_right (R.handlePre.queries w ws) (R.handlePost.queries w ws))
      omega)

end GRed2QueryBound

section SizeBounds

@[local simp] private theorem size_liftBase_gen {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftBase (C := C) c).size = c.size := by
  induction c <;> simp_all [liftBase, Comp.size, pqChalIface, pqPrimIface]
@[local simp] private theorem size_liftBase {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    Comp.size (I := pqxdhEufCmaIface) (liftBase c) = c.size :=
  size_liftBase_gen c
@[local simp] private theorem size_partnerC {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) :
    (partnerC (Δ := Δ) s r).size = 211 := by
  simp only [partnerC, bindV, qPow8, getDBytes, optBytesEq, eLet2, eLet, eCaseOpt, eqB, litB, v, Comp.size, Expr.size,
    _root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps, Ops.sum, Sum.elim_inl]

local macro "shcr_sz_simp" S:ident K:ident "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp (config := { maxSteps := 500000 }) only [$xs,*, scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx,
      scChosen, scMk, scUpd, rrCt, shcrFinE,
      initGuardE, initSidE, initFinishC, preCheckC, checkSigsC, findHonestC, isAdvRegC, isGameSpkC, isGameOpkC,
        koskBundleOkC, koskSenderOkC,
      resolveSigPkC, honestPeerC, checkProvC, size_partnerC, recordRespC, hkdfOrRoC, aiIkSk, aiSpkSk, aiOpkSk, aiPqSk,
        aiReplay, aiHdr,
      acceptKeysC, qK, qJ, qO, qHdr, qKJO, stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb,
        stRo, stAdv, stMk, stUpd,
      peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd, sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk,
        sbPqspkPk, sbPqspkSig,
      sbMk, sbUpd, oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd, seSid, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk,
        sePeerPqspk, seSpkHon,
      seOpkHon, sePqspkHon, seEkASk, seFresh, seDrReal, seDrRand, seHdr, seTested, seRevealed, seMk, seUpd, reSid,
        reRespIk, reSpk, reOpk,
      rePqspk, reHdr, reSenderHonest, reDrReal, reDrRand, reTested, reRevealed, reMk, reUpd, buIkB, buSpkId, buSpkB,
        buSpkSig, buOpkB,
      buPqspkId, buPqspkB, buPqspkSig, buMk, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk, rNone,
        rInitPrin, rPk, rCorr,
      rBundle, rHdr, rInitUnfresh, rAccFresh, rDrKey, rSpkSk, isSomeE, isNoneRespE, getDBytes, optFst, optSnd,
        dhOptNZ, guardE, rs, kyberCheckE,
      freshE, orE, natEq, nat2Eq, nat3Eq, optU32Eq, optBytesEq, sidEq, kyberEq, nonZero32, buildSecretsE, eLet2,
        bindV, letV, caseOptV, caseSumV,
      findMV, anyMV, eLet, eCaseOpt, eCaseSum, eFind, eAny, eMap, v, litB, catB, consB, widenB, lenB, eqB, u32OfNat,
        eqU32, sBytes32, sRandom64,
      sDrKey96, qX25519, qX25519Base, qIsCanonical, qPow8, qSigPkGen, qSigSign, qSigVerify, qKemKeyGen, qKemEncaps,
        qKemDecaps, qHkdfDerive96,
      encEC, encKEM, Comp.size, Expr.size, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    simp only [_root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
      _root_.SignalPqxdh.LegacyCosted.pqU32Ops, Ops.sum, Sum.elim_inl, Sum.elim_inr]
    have := bits_0; have := bits_1; have := bits_32
    have := _root_.ReductionDsl.bits_mono (Nat.min_le_left $K ($S).N_dh)
    have : bits (($K).min ($S).N_dh) ≤ bits $K := _root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)
    have := _root_.ReductionDsl.bits_mono (Nat.min_le_left $K ($S).N_sess_tot)
    have : bits (($K).min ($S).N_sess_tot) ≤ bits $K := _root_.ReductionDsl.bits_mono (Nat.min_le_left _ _)
    omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem shcrPostC_size_le_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPostC (Δ := Δ) S K s q).size ≤ 100 * bits K + 12000 := by
  shcr_sz_simp S K [shcrPostC, shcrGenSpkB, shcrInitiateC, shcrAcceptB, onBase, initPrinB, corruptB, genSpkB, genOpkB,
    acceptOpkB, acceptNoOpkB, testB, revealB, roB, revealDhB, registerB, revealSpkB]

private theorem shcrPreC_size_le_tight (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (s : Var Γ₁ shcrStTy)
    (q : Var Γ₂ keyIndQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (shcrPreC (Δ := Δ) S K s q).size ≤ 130 * bits K + 14500 := by
  have := shcrPostC_size_le_tight S K (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := .opt pauseTy :: Δ) s q
  have : (pauseCheckC (Δ := Δ) S K s q).size ≤ 30 * bits K + 2000 := by shcr_sz_simp S K [pauseCheckC, tryPauseC]
  simp only [shcrPreC, bindV, caseOptV, buPqspkB, v, Comp.size, Expr.size]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem shcrKeyIndProg_size_le_tight (S : Setup) (Q K : Nat) :
    (shcrKeyIndProg S Q K).size ≤ bits Q + 265 * bits K + 29000 := by
  have hPre : (shcrKeyIndProg S Q K).handlePre.size ≤ 130 * bits K + 14500 :=
    shcrPreC_size_le_tight S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy,
    keyIndQueryTy]) .zero .zero
  have hPost : (shcrKeyIndProg S Q K).handlePost.size ≤ 100 * bits K + 12000 :=
    shcrPostC_size_le_tight S K (Γ₁ := [shcrStTy, keyIndQueryTy]) (Γ₂ := [keyIndQueryTy]) (Δ := [shcrStTy,
    keyIndQueryTy]) .zero .zero
  have hInit : (shcrKeyIndProg S Q K).init.size ≤ 100 := by
    dsimp only [shcrKeyIndProg]
    split <;> (simp only [emptyStE, stMk, scMk, bindV, v, sBool, sIndex, Comp.size, Expr.size, bits_0]; omega)
  have hRest : (shcrKeyIndProg S Q K).chDone.size + (shcrKeyIndProg S Q K).resume.size +
    (shcrKeyIndProg S Q K).finish.size ≤ bits Q + 35 * bits K + 1900 := by
    dsimp only [shcrKeyIndProg]
    shcr_sz_simp S K [shcrResumeC, shcrExtractC]
  unfold _root_.ReductionDsl.TwoStageCostedReduction.size
  omega

theorem keyIndLoopBound_le_security_stepCostBudget (S : Setup) (b : QueryBudget) :
    keyIndLoopBound b ≤ _root_.SignalPqxdh.Security.stepCostBudget S b := by
  unfold keyIndLoopBound
  refine le_trans ?_
    (_root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead _
    _)
  have := Nat.mul_le_mul_left (2 ^ 16 * (b.q_total + 1)) (show 1 ≤ b.q_total + 1 by omega)
  omega

end SizeBounds

end SignalPqxdh.Security.ReductionDsl.KeyInd
