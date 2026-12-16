/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfBase
import Computational.Proofs.ReductionDsl.Soundness
import VCVio.EvalDist.Monad.Basic

public section

set_option autoImplicit false
namespace SignalPqxdh.Security.ReductionDsl.AuthPrf

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security
open OracleSpec OracleComp

attribute [local simp] Expr.cost Comp.cost

@[simp] theorem bits_0 : bits 0 = 1 := by decide
@[simp] theorem bits_1 : bits 1 = 1 := by decide
@[simp] theorem bits_32 : bits 32 = 6 := by decide
@[simp] theorem bits_33 : bits 33 = 6 := by decide
@[simp] theorem bits_4096 : bits 4096 = 13 := by decide
@[simp] theorem bits_8192 : bits 8192 = 14 := by decide
theorem authMaxMsgLen_val : (authMaxMsgLen : Nat) = 4096 := rfl
theorem authMaxWireLen_val : (authMaxWireLen : Nat) = 8192 := rfl
theorem F_X25519_length : F_X25519.length = 32 := by decide
theorem Expr.cost_pos {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : 1 ≤ e.cost := by
  induction e <;> simp [Expr.cost, bits] <;> omega

@[simp] theorem cost_boolOr {Γ : List PT} (a b : Expr pqxdhOps Γ .bool) :
    (boolOr a b).cost = a.cost + b.cost + 1 := by
  simp [boolOr, Nat.max_eq_right (Expr.cost_pos b)]
@[simp] theorem cost_boolBeq {Γ : List PT} (a b : Expr pqxdhOps Γ .bool) :
    (boolBeq a b).cost = a.cost + b.cost + 2 := by
  simp [boolBeq]
  omega
@[simp] theorem cost_litB {Γ : List PT} (w : ℕ+) (bs : Bytes) :
    (litB (Γ := Γ) w bs).cost = w.val + bs.length + 1 := by
  simp [litB, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_catB {Γ : List PT} (m n : ℕ+) (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n)) :
    (catB m n a b).cost = a.cost + b.cost + m.val + n.val + 1 := by
  simp [catB, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_encEC {Γ : List PT} (pk : Expr pqxdhOps Γ (B 32)) : (encEC pk).cost = pk.cost + 33 := by
  simp [encEC, bytesCons, pqxdhOps, Ops.sum, pqBytesOps]
@[simp] theorem cost_encKEM {Γ : List PT} (pk : Expr pqxdhOps Γ (B 1568)) : (encKEM pk).cost = pk.cost + 1569 := by
  simp [encKEM, bytesCons, pqxdhOps, Ops.sum, pqBytesOps]
@[simp] theorem cost_takeKB {Γ : List PT} (w k : ℕ+) (x : Expr pqxdhOps Γ (B w)) :
    (takeKB w k x).cost = x.cost + w.val + k.val := by
  simp [takeKB, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_bytesLen {Γ : List PT} (w : ℕ+) (x : Expr pqxdhOps Γ (B w)) :
    (bytesLen w x).cost = x.cost + ((w.val + 31) / 32 + bits w.val + 1) := by
  simp [bytesLen, pqxdhOps, Ops.sum, pqBytesOps]
@[simp] theorem cost_bytesBeq {Γ : List PT} (w : ℕ+) (a b : Expr pqxdhOps Γ (B w)) :
    (bytesBeq w a b).cost = a.cost + b.cost + 2 * w.val + 1 := by
  simp [bytesBeq, pqxdhOps, Ops.sum, pqBytesOps]
  omega
@[simp] theorem cost_bytesBeqWM {Γ : List PT} (a : Expr pqxdhOps Γ (B authMaxWireLen))
    (b : Expr pqxdhOps Γ (B authMaxMsgLen)) :
    (bytesBeqWM a b).cost = a.cost + b.cost + (authMaxWireLen + authMaxMsgLen : Nat) + 1 := by
  simp only [bytesBeqWM, Expr.cost, pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl]
  omega
@[simp] theorem cost_u32OfNat {Γ : List PT} (n : Expr pqxdhOps Γ .nat) : (u32OfNat n).cost = n.cost + 1 := by
  simp [u32OfNat, pqxdhOps, Ops.sum, pqU32Ops]
@[simp] theorem cost_u32Beq {Γ : List PT} (a b : Expr pqxdhOps Γ U32) : (u32Beq a b).cost = a.cost + b.cost + 2 := by
  simp [u32Beq, pqxdhOps, Ops.sum, pqU32Ops]
@[simp] theorem cost_samplePrim {Γ : List PT} (s : PSamp) : (samplePrim (Γ := Γ) s).cost = 1 + s.cost := rfl
@[simp] theorem cost_sampleChal {C : ChallengerOracle} {Γ : List PT} (s : PSamp) :
    (sampleChal (C := C) (Γ := Γ) s).cost = 1 + s.cost :=
  rfl
@[simp] theorem cost_queryPrim {Γ : List PT} (g : PTag) (e : Expr pqxdhOps Γ g.dom) :
    (queryPrim g e).cost = e.cost + (1 + Ty.wd g.dom + Ty.wd g.cod) :=
  rfl
@[simp] theorem cost_queryDeriveMk {Γ : List PT} (e : Expr pqxdhOps Γ (.opt (B 32))) :
    (queryDeriveMk e).cost = e.cost + 145 :=
  rfl
@[simp] theorem cost_letC {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) b) :
    (Comp.letC e k).cost = e.cost + k.cost + 2 := by
  simp [Comp.letC]
  omega
@[simp] theorem cost_liftPrimComp {C : ChallengerOracle} {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).cost = c.cost := by
  induction c <;> simp_all [liftPrimComp] <;> rfl

/-- Cost of the `Setup`-dependent constants in `sessionSlotIndexE S`. -/
@[expose] def slotIdxCost (S : Setup) : Nat :=
  max (5 + bits (if S.N_id = 0 then 0 else S.N_send_opk))
    (8 + bits S.N_send_opk_tot + bits (if S.N_id = 0 then 0 else S.N_send_no_opk))

@[simp] theorem sessionSlotIndexE_cost (S : Setup) {Γ : List PT} (sid : Expr pqxdhOps Γ sessionIdTy) :
    (sessionSlotIndexE S sid).cost = sid.cost + slotIdxCost S + 1 := by
  have : 1 ≤ bits S.N_send_opk_tot := by simp [bits]
  have : 1 ≤ bits (if S.N_id = 0 then 0 else S.N_send_no_opk) := by simp [bits]
  simp only [sessionSlotIndexE, slotIdxCost, eCaseSum, v, Expr.cost, bits_0]
  omega
@[simp] theorem firstMsgADE_cost {Γ : List PT} (ikA ikB eph : Expr pqxdhOps Γ (B 32))
    (pq : Expr pqxdhOps Γ (B authMaxWireLen)) :
    (firstMsgADE ikA ikB eph pq).cost = ikA.cost + ikB.cost + eph.cost + 3 * pq.cost + 25864 := by
  dsimp only [firstMsgADE, encEC, natEq, catB, bytesCons, litB, bytesVarint, bytesLen, Expr.cost]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.val_ofNat, List.length_cons, List.length_nil,
    authMaxWireLen, bits_0, bits_33, bits_8192]
  omega
@[simp] theorem buildSecretsE_cost {Γ : List PT} (dh1 dh2 dh3 : Expr pqxdhOps Γ (B 32))
    (dh4? : Expr pqxdhOps Γ (.opt (B 32))) (ss : Expr pqxdhOps Γ (B 32)) :
    (buildSecretsE dh1 dh2 dh3 dh4? ss).cost = dh1.cost + dh2.cost + dh3.cost + dh4?.cost + ss.cost + 737 := by
  dsimp only [buildSecretsE, eLet2, eLet, eCaseOpt, widenB, catB, litB, v, Expr.cost]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.val_ofNat, F_X25519_length]
  omega
@[simp] theorem sidEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ sessionIdTy) :
    (sidEq a b).cost = a.cost + b.cost + 41 := by
  simp only [sidEq, eLet2, eLet, eCaseSum, nat2Eq, nat3Eq, natEq, v, Expr.cost]
  omega
@[simp] theorem optU32Eq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ (.opt U32)) :
    (optU32Eq a b).cost = a.cost + b.cost + 16 := by
  simp only [optU32Eq, eLet2, eLet, eCaseOpt, cost_u32Beq, v, Expr.cost]
  omega
@[simp] theorem saltBytesE_cost {Γ : List PT} (o : Expr pqxdhOps Γ (.opt (B 32))) :
    (saltBytesE o).cost = o.cost + 228 := by
  dsimp only [saltBytesE, eCaseOpt, takeKB, catB, litB, v, Expr.cost]
  simp only [pqxdhOps, Ops.sum, pqBytesOps, Sum.elim_inl, PNat.val_ofNat, List.length_replicate]
  omega
@[simp] theorem sameSaltKeyE_cost {Γ : List PT} (a b : Expr pqxdhOps Γ (.opt (B 32))) :
    (sameSaltKeyE a b).cost = a.cost + b.cost + 521 := by
  simp only [sameSaltKeyE, cost_bytesBeq, saltBytesE_cost, PNat.val_ofNat]
  omega
@[simp] theorem kyberEq_cost {Γ : List PT} (a b : Expr pqxdhOps Γ (.prod .nat (.prod U32 (.prod U32 (B 32))))) :
    (kyberEq a b).cost = 4 * a.cost + 4 * b.cost + 91 := by
  simp only [kyberEq, natEq, cost_u32Beq, cost_bytesBeq, Expr.cost, PNat.val_ofNat]
  omega
@[simp] theorem kyberCheckE_cost {Γ : List PT} (K : Nat)
    (used : Expr pqxdhOps Γ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (entry : Expr pqxdhOps Γ (.prod .nat (.prod U32 (.prod U32 (B 32))))) :
    (kyberCheckE K used entry).cost = used.cost + entry.cost + K * 100 + 16 := by
  simp only [kyberCheckE, eLet2, eLet, eAny, kyberEq_cost, v, Expr.cost]
  omega

local macro "apc_cost" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [bindV, letV, caseOptV, caseSumV, findMV, anyMV, consumeFirstMV, eFind, eAny, eMap, eCaseOpt, eCaseSum,
    eLet2, eLet,
    natEq, nat2Eq, nat3Eq, natLt, bytes2Eq, isSomeE, optFst, optSnd, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk,
      peCorrupted,
    peMk, peUpd, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk, sbMk, oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd, pkbIkB,
      pkbSpkId,
    pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB, buMk, hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt,
      hdMk,
    pkmHdr, pkmEphAPk, pkmPqRatchetMsg, pkmAeadCt, pmMk, seMk, iasMk, ikrMk, rkrMk, iasIkAPk, iasPeerIkPk,
      iasPeerSpkPk,
    iasPeerOpkPk?, iasEkAPk, iasPeerPqspkPk, iasKemCt, iasEphAPk, soA0, soB0, soSb, soOb, soA1, soPk1, soCt, soM,
      soMatched,
    soMarkMatched, soMk, snoA0, snoB0, snoSb, snoA1, snoPk1, snoCt, snoM, snoMatched, snoMarkMatched, snoMk, roBCorr,
      roA0,
    roB0, roSb, roOb, roA1, roPk1, roCt, roM, roMk, rnoBCorr, rnoA0, rnoB0, rnoSb, rnoA1, rnoPk1, rnoCt, rnoM, rnoMk,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions, asUsedSendSessions, asUsedRecvOPK,
    asUsedRecvNoOPK, asUsedKyberTriples, asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
      asRoCache,
    asRootRoCache, asAdvKeys, stMk, stUpd, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsMk, ahsUpd,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, ahsfMk, ahsfMkSlots, ahsfUpd, ahsfUpdSlots, assMk, assNext,
    assSendOpk, assSendNoOpk, assRecv, emptyAuthSlotStE, parHstDec, parFinishTag, parKEntry, mkcSecb, mkcIdx,
      mkcSentChal,
    mkcFhst, mkcMk, aNone, aInitPrin, aCorr, aBundle, aPk, aDrKey, aRootKdf, aSendFresh, aSendUnfresh, aRecvHonest,
      aRecvUnfresh,
    fhstSetBase, cost_letC, cost_samplePrim, cost_queryPrim, cost_bytesBeq, cost_bytesBeqWM, cost_bytesLen,
      cost_encEC,
    cost_encKEM, cost_u32OfNat, cost_u32Beq, cost_boolOr, cost_litB, PSamp.cost, PSamp.ty, Ty.wd, v, Comp.cost,
      Expr.cost,
    PNat.val_ofNat, bits_0, bits_1, bits_32, authMaxMsgLen_val, authMaxWireLen_val, List.length_nil,
      Bool.false_eq_true,
    ite_true, ite_false, $extra,*]
  try simp (discharger := clear *- ; omega) only [Nat.max_eq_right, Nat.max_eq_left]
  try omega))

section CostCore
set_option linter.unusedSimpArgs false

@[simp] theorem koskBundleOkC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (koskBundleOkC S K st bu : Comp pqxdhOps pqPrimIface Δ .bool).cost = 322 + min K S.N_dh * 618 + K * 207 := by
  apc_cost [koskBundleOkC, findHonestC, isAdvRegC, isGameSpkC, isGameOpkC]
@[simp] theorem recvFinishTagRunC_cost (S : Setup) (K : Nat) {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    (recvFinishTagRunC S K tag res?).cost = res?.cost + 350 + K * 39 + min K S.N_dh * 20010 := by
  apc_cost [recvFinishTagRunC, findHonestC, matchSentOPKC, matchSentNoOPKC]
@[simp] theorem prepareAuthHybridRecvC_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthHybridRecvC S K true hst x : Comp pqxdhOps pqPrimIface Δ (.opt preparedAuthRecvTy)).cost =
    6832 + K * 246 + min K S.N_dh * 7753 := by
  apc_cost [prepareAuthHybridRecvC, koskSenderOkC, findHonestC, isAdvRegC, matchIdealAuthHandshakeC, optU32Eq_cost,
    kyberCheckE_cost, buildSecretsE_cost]
@[simp] theorem prepareAuthHybridRecvC_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthHybridRecvC S K false hst x : Comp pqxdhOps pqPrimIface Δ (.opt preparedAuthRecvTy)).cost =
    6702 + K * 221 + min K S.N_dh * 7753 := by
  apc_cost [prepareAuthHybridRecvC, koskSenderOkC, findHonestC, isAdvRegC, matchIdealAuthHandshakeC, optU32Eq_cost,
    kyberCheckE_cost, buildSecretsE_cost]
@[simp] theorem finishAuthHybridSendC_cost (S : Setup) (K : Nat) {Γ₁ Δ : List PT} (hst : Var Γ₁ authHybridStateTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] :
    (finishAuthHybridSendC S K hst args).cost = args.cost + 8992 + min K S.N_dh * 920 + K * 3239 := by
  apc_cost [finishAuthHybridSendC, checkBundleProvenanceExactC, checkBundleSpkHonIdealC, findHonestC]
@[simp] theorem hasDuplicateBytesDsl_cost (w : ℕ+) (K : Nat) {Γ : List PT} (xs : Expr pqxdhOps Γ (.list (B w))) :
    (hasDuplicateBytesDsl w K xs).cost = xs.cost + 5 + K * 12 + K ^ 2 * (2 * w.val + 4) := by
  simp only [hasDuplicateBytesDsl, cost_boolOr, cost_bytesBeq, Expr.cost]
  ring
@[simp] theorem hasBadSigAuthDsl_cost (K : Nat) {Γ : List PT} (hst : Expr pqxdhOps Γ authHybridStateTy) :
    (hasBadSigAuthDsl K hst).cost = hst.cost + 8 + K * 33 := by
  simp only [hasBadSigAuthDsl, asSessions, ahsBase, aseFresh, aseSpkHonest, asePqspkHonest, cost_boolOr, Expr.cost]
  ring
@[simp] theorem hasKemPkCollisionAuthDsl_cost (K : Nat) {Γ : List PT} (hst : Expr pqxdhOps Γ authHybridStateTy) :
    (hasKemPkCollisionAuthDsl K hst).cost = hst.cost + 11 + K * 20 + K ^ 2 * 3140 := by
  simp only [hasKemPkCollisionAuthDsl, hasDuplicateBytesDsl_cost, asSpkBundles, ahsBase, sbPqspkPk, Expr.cost,
    PNat.val_ofNat]
  ring
@[simp] theorem hasBadKemShCrRecordsDsl_cost (K : Nat) {Γ : List PT} (hst : Expr pqxdhOps Γ authHybridStateTy) :
    (hasBadKemShCrRecordsDsl K hst).cost = hst.cost + 5 + K * 6 + K ^ 2 * 6371 := by
  simp only [hasBadKemShCrRecordsDsl, eLet, eAny, ahsInitKemRecs, ahsRecvKemRecs, rkrKemSs, ikrKemSs, rkrKemCt,
    ikrKemCt, ikrPqspkPk, rkrPqspkPk, cost_boolOr, cost_bytesBeq, v, Expr.cost, PNat.val_ofNat]
  ring
@[simp] theorem notAllChallengedCleanDsl_cost (K : Nat) {Γ : List PT} (st : Expr pqxdhOps Γ authStateTy) :
    (notAllChallengedCleanDsl K st).cost = st.cost + 9 + K * 38 := by
  simp only [notAllChallengedCleanDsl, asSessions, aseChallenged, aseFresh, asePqspkHonest, cost_boolOr, Expr.cost]
  ring

@[simp] theorem finalizeAuthFixedDsl_cost (S : Setup) (K : Nat) {Γ : List PT} :
    (finalizeAuthFixedDsl S K (Γ := Γ)).cost =
    100 + min K S.N_dh * 413 + min K S.N_dh ^ 2 * 1088 + K * 97 + K ^ 2 * 9511 := by
  have hbody : (finalizeAuthFixedBodyDsl S K (Γ := Γ)).cost =
    57 + min K S.N_dh * 48 + (4 * min K S.N_dh) ^ 2 * 68 + K * 97 + K ^ 2 * 9511 := by
    simp only [finalizeAuthFixedBodyDsl, hasDuplicateBytesDsl_cost, hasBadSigAuthDsl_cost,
      hasKemPkCollisionAuthDsl_cost, hasBadKemShCrRecordsDsl_cost, notAllChallengedCleanDsl_cost, asHasWonAuth,
      cost_boolOr, cost_boolBeq, cost_samplePrim, PSamp.cost, Ty.wd, Comp.cost, Expr.cost, PNat.val_ofNat]
    omega
  simp only [finalizeAuthFixedDsl, hbody, ahsBase, asPrincipals, asSpkBundles, asOpkEntries, asSessions, peIkAPk,
    sbSpkPk, oeOpkPk, aseEkASk, cost_letC, cost_queryPrim, Ty.wd, Comp.cost, Expr.cost, PNat.val_ofNat]
  ring

theorem prfCkInitDsl_cost (S : Setup) : (prfCkInitDsl S).cost = 71 + bits S.N_sess_tot := by
  apc_cost [prfCkInitDsl, emptyAuthHybridStFixedE, emptyAuthHybridStE, emptyAuthStE]
theorem prfCkFinishDsl_cost (S : Setup) (K : Nat) :
    (prfCkFinishDsl S K).cost = 114 + min K S.N_dh * 413 + min K S.N_dh ^ 2 * 1088 + K * 97 + K ^ 2 * 9511 := by
  simp only [prfCkFinishDsl, letV, ckSecb, ckFhst, ahsfHybrid, cost_letC, finalizeAuthFixedDsl_cost, Expr.cost]
  ring
theorem prfMsgKeysFinishDsl_cost (S : Setup) (K : Nat) :
    (prfMsgKeysFinishDsl S K).cost = 118 + min K S.N_dh * 413 + min K S.N_dh ^ 2 * 1088 + K * 97 + K ^ 2 * 9511 := by
  simp only [prfMsgKeysFinishDsl, letV, mkcSecb, mkcFhst, ahsfHybrid, cost_liftPrimComp, cost_letC,
    finalizeAuthFixedDsl_cost, v, Expr.cost]
  ring

@[simp] theorem finishAuthRecvCkC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (msg : Var Γ₁ preKeyMsgTy)
    (prep : Var Γ₂ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (rc' : Expr pqxdhOps Δ .nat)
    (p : Expr pqxdhOps Δ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthRecvCkC S K msg prep drKey rk1 spqrSalt? rc' p).cost =
    drKey.cost + rk1.cost + spqrSalt?.cost + rc'.cost + p.cost + 51320 + K * 39 + min K S.N_dh * 20010 := by
  apc_cost [finishAuthRecvCkC, firstMsgADE_cost, recvFinishTagRunC_cost]
@[simp] theorem finishAuthSendMkC_cost (S : Setup) (K : Nat) {Γ₁ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (sid : Expr pqxdhOps Δ sessionIdTy) (uE : Expr pqxdhOps Δ principalEntryTy)
    (pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy))) (isFresh : Expr pqxdhOps Δ .bool)
    (bu : Expr pqxdhOps Δ preKeyBundleTy) (m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
    (keys6 : Expr pqxdhOps Δ keys6Ty) (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32))
    (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32))) (pqMsg : Expr pqxdhOps Δ (B authMaxWireLen))
    (msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen)) (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] :
    (finishAuthSendMkC S K fhst sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1 spqrSalt? pqMsg msgPlain
      mks).cost =
      sid.cost + uE.cost + pp.cost + isFresh.cost + bu.cost + m01.cost + keys6.cost + drKey.cost + rk1.cost +
    mkSeed.cost + ck1_1.cost + spqrSalt?.cost + pqMsg.cost + msgPlain.cost + mks.cost + 55879 + min K S.N_dh * 920 +
    K * 3239 := by
  apc_cost [finishAuthSendMkC, firstMsgADE_cost, finishAuthHybridSendC_cost]
@[simp] theorem finishAuthRecvMkC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (msg : Var Γ₁ preKeyMsgTy)
    (prep : Var Γ₂ preparedAuthRecvTy) (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 ck1_1 : Expr pqxdhOps Δ (B 32))
    (rc' : Expr pqxdhOps Δ .nat) (cache' : Expr pqxdhOps Δ authMkSaltCacheTy) (mks : Expr pqxdhOps Δ msgKeysTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthRecvMkC S K msg prep drKey rk1 ck1_1 rc' cache' mks).cost =
    drKey.cost + rk1.cost + ck1_1.cost + rc'.cost + cache'.cost + mks.cost + 51172 + K * 39 + min K S.N_dh * 20010 :=
    by
  apc_cost [finishAuthRecvMkC, firstMsgADE_cost, recvFinishTagRunC_cost]
@[simp] theorem finishRecvUnmatchedMkPreC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (core : Var Γ₁ prfMkCoreTy) (msg : Var Γ₂ preKeyMsgTy) (prep : Var Γ₃ preparedAuthRecvTy)
    (drKey : Expr pqxdhOps Δ drKeyTy) (rk1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (rSlot rc' : Expr pqxdhOps Δ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (finishRecvUnmatchedMkPreC S K core msg prep drKey rk1 spqrSalt? rSlot rc').cost =
    drKey.cost + rk1.cost + spqrSalt?.cost + rSlot.cost + rc'.cost + 51501 + K * 39 + min K S.N_dh * 20010 := by
  apc_cost [finishRecvUnmatchedMkPreC, finishAuthRecvMkC_cost]
@[simp] theorem checkBundleProvenanceExactC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleProvenanceExactC S K st bu : Comp pqxdhOps pqPrimIface Δ (.prod .bool (.prod .bool .bool))).cost =
    53 + min K S.N_dh * 419 + K * 3239 := by
  apc_cost [checkBundleProvenanceExactC, findHonestC]
@[simp] theorem koskSenderOkC_cost (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkC S K st ik).cost = ik.cost + 104 + min K S.N_dh * 206 + K * 69 := by
  apc_cost [koskSenderOkC, findHonestC, isAdvRegC]
@[simp] theorem matchIdealAuthHandshakeC_cost {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT} (ikB : Var Γ₁ (B 32))
    (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32))) (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (s : Var Γ₆ idealAuthSessionTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s : Comp pqxdhOps pqPrimIface Δ .bool).cost = 7340 := by
  apc_cost [matchIdealAuthHandshakeC]
@[simp] theorem hkdfRoC_cost (K : Nat) {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ]
    (sec : Expr pqxdhOps Δ (B 192)) :
    (hkdfRoC K st sec).cost = sec.cost + 142 + K * 389 := by
  apc_cost [hkdfRoC]
@[simp] theorem rootRoC_cost (K : Nat) {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ]
    (rk dh : Expr pqxdhOps Δ (B 32)) :
    (rootRoC K st rk dh).cost = rk.cost + dh.cost + 120 + K * 142 := by
  apc_cost [rootRoC]

theorem letV_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b) {N : Nat} (hk : (k .zero).cost ≤ N) :
    (letV e k).cost ≤ e.cost + N + 2 := by
  simp only [letV, cost_letC]
  omega
theorem bindV_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {a b : PT}
    (m : Comp pqxdhOps I Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b) {M N : Nat} (hm : m.cost ≤ M)
    (hk : (k .zero).cost ≤ N) :
    (bindV m k).cost ≤ M + N + 1 := by
  simp only [bindV, Comp.cost]
  omega
theorem caseOptV_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ (.opt a)) (n : Comp pqxdhOps I Γ b) (s : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b)
    {M N : Nat} (hn : n.cost ≤ M) (hs : (s .zero).cost ≤ N) :
    (caseOptV e n s).cost ≤ e.cost + max M N + 2 := by
  simp only [caseOptV, Comp.cost]
  omega
theorem caseSumV_cost_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ Δ : List PT} {a b c : PT}
    (q : Var Γ (.sum a b)) [Ext Γ Δ] (l : Var (a :: Δ) a → Comp pqxdhOps I (a :: Δ) c)
    (r : Var (b :: Δ) b → Comp pqxdhOps I (b :: Δ) c) {M N : Nat} (hl : (l .zero).cost ≤ M)
    (hr : (r .zero).cost ≤ N) :
    (caseSumV (v q) l r).cost ≤ max M N + 2 := by
  simp only [caseSumV, v, Comp.cost, Expr.cost]
  omega

theorem initPrinFixedB_cost_le (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initPrinFixedB K fhst u : Comp pqxdhOps pqPrimIface Δ RSF).cost ≤ 500 + K * 20 := by
  apc_cost [initPrinFixedB]
theorem corruptFixedB_cost_le (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (u : Var Γ₂ .nat)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (corruptFixedB K fhst u : Comp pqxdhOps pqPrimIface Δ RSF).cost ≤ 500 + K * 50 := by
  apc_cost [corruptFixedB]
theorem genSpkFixedB_cost_le (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genSpkFixedB K fhst x : Comp pqxdhOps pqPrimIface Δ RSF).cost ≤ 9500 + K * 30 := by
  apc_cost [genSpkFixedB]
theorem genOpkFixedB_cost_le (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genOpkFixedB K fhst x : Comp pqxdhOps pqPrimIface Δ RSF).cost ≤ 500 + K * 30 := by
  apc_cost [genOpkFixedB]
theorem roFixedB_cost_le (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (sec : Var Γ₂ (B 192))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (roFixedB K fhst sec : Comp pqxdhOps pqPrimIface Δ RSF).cost ≤ 600 + K * 400 := by
  apc_cost [roFixedB, hkdfRoC_cost]
theorem roRootFixedB_cost_le (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (roRootFixedB K fhst x : Comp pqxdhOps pqPrimIface Δ RSF).cost ≤ 600 + K * 200 := by
  apc_cost [roRootFixedB, rootRoC_cost]
theorem registerFixedB_cost_le {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (sk : Var Γ₂ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (registerFixedB fhst sk : Comp pqxdhOps pqPrimIface Δ RSF).cost ≤ 500 := by
  apc_cost [registerFixedB]

end CostCore

/-! ## Static and semantic query bounds -/

@[expose] def primW : pqPrimIface.Tag → ℕ := fun _ => 1
@[expose] def primWS : pqPrimIface.smp.Samp → ℕ := fun _ => 0

@[expose] def mkPrimW : pqPrfMkIface.Tag → ℕ
  | .inl _ => 1
  | .inr _ => 0

@[expose] def mkWS : pqPrfMkIface.smp.Samp → ℕ := fun _ => 0

@[simp] theorem queries_letC {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List PT} {a b : PT} (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) b) :
    (Comp.letC e k).queries w ws = k.queries w ws := by
  simp [Comp.letC, Comp.queries]
@[simp] theorem queries_liftPrimComp_mkPrim {Γ : List PT} {t : PT} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := msgKeyPrfOracle) c).queries mkPrimW mkWS = c.queries primW primWS := by
  induction c <;> simp_all [liftPrimComp, Comp.queries] <;> rfl

local macro "apc_queries" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [bindV, letV, caseOptV, caseSumV, findMV, anyMV, consumeFirstMV, queries_letC, samplePrim, queryPrim,
    primW, primWS, Comp.queries, Bool.false_eq_true, ite_true, ite_false, $extra,*]
  (repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left])
  try omega))

section QueryCore
set_option linter.unusedSimpArgs false

@[simp] theorem initPrinFixedB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (initPrinFixedB K fhst u : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS = 2 := by
  apc_queries [initPrinFixedB]
@[simp] theorem corruptFixedB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (u : Var Γ₂ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (corruptFixedB K fhst u : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS = 0 := by
  apc_queries [corruptFixedB]
@[simp] theorem genSpkFixedB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genSpkFixedB K fhst x : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS = 4 := by
  apc_queries [genSpkFixedB]
@[simp] theorem genOpkFixedB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod .nat (.prod .nat .nat))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (genOpkFixedB K fhst x : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS = 1 := by
  apc_queries [genOpkFixedB]
@[simp] theorem roFixedB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (sec : Var Γ₂ (B 192)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (roFixedB K fhst sec : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS = 0 := by
  apc_queries [roFixedB, hkdfRoC]
@[simp] theorem roRootFixedB_queries (K : Nat) {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy)
    (x : Var Γ₂ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (roRootFixedB K fhst x : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS = 0 := by
  apc_queries [roRootFixedB, rootRoC]
@[simp] theorem registerFixedB_queries {Γ₁ Γ₂ Δ : List PT} (fhst : Var Γ₁ authHybridStateFixedTy) (sk : Var Γ₂ (B 32))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (registerFixedB fhst sk : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS = 2 := by
  apc_queries [registerFixedB]
@[simp] theorem koskBundleOkC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (st : Var Γ₁ authStateTy)
    (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (koskBundleOkC S K st bu : Comp pqxdhOps pqPrimIface Δ .bool).queries primW primWS = 3 + min K S.N_dh * 6 := by
  apc_queries [koskBundleOkC, findHonestC, isAdvRegC, isGameSpkC, isGameOpkC]
@[simp] theorem koskSenderOkC_queries (S : Setup) (K : Nat) {Γ Δ : List PT} (st : Var Γ authStateTy) [Ext Γ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkC S K st ik).queries primW primWS = 1 + min K S.N_dh * 2 := by
  apc_queries [koskSenderOkC, findHonestC, isAdvRegC]
@[simp] theorem checkBundleProvenanceExactC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleProvenanceExactC S K st bu : Comp pqxdhOps pqPrimIface Δ
    (.prod .bool (.prod .bool .bool))).queries primW primWS = min K S.N_dh * 4 := by
  apc_queries [checkBundleProvenanceExactC, findHonestC]
@[simp] theorem matchIdealAuthHandshakeC_queries {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT} (ikB : Var Γ₁ (B 32))
    (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32))) (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (s : Var Γ₆ idealAuthSessionTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (matchIdealAuthHandshakeC ikB spkB opkB? pqspkB hdr s : Comp pqxdhOps pqPrimIface Δ .bool).queries primW primWS =
    10 := by
  apc_queries [matchIdealAuthHandshakeC]
@[simp] theorem recvFinishTagRunC_queries (S : Setup) (K : Nat) {Γ₁ Δ : List PT} (tag : Var Γ₁ recvFinishTagTy)
    (res? : Expr pqxdhOps Δ recvFinishResTy) [Ext Γ₁ Δ] :
    (recvFinishTagRunC S K tag res?).queries primW primWS = min K S.N_dh * 12 := by
  apc_queries [recvFinishTagRunC, findHonestC, matchSentOPKC, matchSentNoOPKC]
@[simp] theorem finishAuthHybridSendC_queries (S : Setup) (K : Nat) {Γ₁ Δ : List PT} (hst : Var Γ₁ authHybridStateTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] :
    (finishAuthHybridSendC S K hst args).queries primW primWS = min K S.N_dh * 8 := by
  apc_queries [finishAuthHybridSendC, checkBundleProvenanceExactC_queries, checkBundleSpkHonIdealC, findHonestC]
@[simp] theorem prepareAuthHybridRecvC_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthHybridRecvC S K true hst x : Comp pqxdhOps pqPrimIface Δ
    (.opt preparedAuthRecvTy)).queries primW primWS = 11 + min K S.N_dh * 14 := by
  apc_queries [prepareAuthHybridRecvC, koskSenderOkC_queries, matchIdealAuthHandshakeC_queries, findHonestC]
@[simp] theorem prepareAuthHybridRecvC_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prepareAuthHybridRecvC S K false hst x : Comp pqxdhOps pqPrimIface Δ
    (.opt preparedAuthRecvTy)).queries primW primWS = 10 + min K S.N_dh * 14 := by
  apc_queries [prepareAuthHybridRecvC, koskSenderOkC_queries, matchIdealAuthHandshakeC_queries, findHonestC]

theorem letV_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List PT} {a b : PT} (e : Expr pqxdhOps Γ a) (k : Var (a :: Γ) a → Comp pqxdhOps I (a :: Γ) b) {N : Nat}
    (hk : (k .zero).queries w ws ≤ N) :
    (letV e k).queries w ws ≤ N := by
  simpa only [letV, queries_letC] using hk
theorem caseSumV_queries_le {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ Δ : List PT} {a b c : PT} (q : Var Γ (.sum a b)) [Ext Γ Δ] (l : Var (a :: Δ) a → Comp pqxdhOps I (a :: Δ) c)
    (r : Var (b :: Δ) b → Comp pqxdhOps I (b :: Δ) c) {M N : Nat} (hl : (l .zero).queries w ws ≤ M)
    (hr : (r .zero).queries w ws ≤ N) :
    (caseSumV (v q) l r).queries w ws ≤ max M N := by
  simp only [caseSumV, Comp.queries]
  omega

theorem prfCkFinishDsl_queries (S : Setup) (K : Nat) :
    (prfCkFinishDsl S K).queries primW primWS = min K S.N_dh * 5 := by
  apc_queries [prfCkFinishDsl, finalizeAuthFixedDsl, finalizeAuthFixedBodyDsl, allHonestEcPksAuthDslK]
private theorem authCkSendB_queries_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32))) (fhst : Var Γ₃ authHybridStateFixedTy)
    (x : Var Γ₄ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (authCkSendB S K opk idx chalP fhst x : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS ≤
    19 + S.N_dh * 26 := by
  cases opk <;> apc_queries [authCkSendB, sampAtCkC, sampCkPairC, koskBundleOkC_queries,
    finishAuthHybridSendC_queries, hkdfRoC, rootRoC, resolveSigPkC, checkBundleSpkHonIdealC, findHonestC]
private theorem authCkRecvB_queries_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    (idx : Var Γ₁ .nat) (chalP : Var Γ₂ (.prod (B 32) (B 32))) (fhst : Var Γ₃ authHybridStateFixedTy)
    (x : Var Γ₄ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (authCkRecvB S K opk idx chalP fhst x : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS ≤
    19 + S.N_dh * 26 := by
  cases opk <;> apc_queries [authCkRecvB, sampAtCkC, sampCkPairC, finishAuthRecvCkC,
    prepareAuthHybridRecvC_true_queries, prepareAuthHybridRecvC_false_queries, recvFinishTagRunC_queries, hkdfRoC,
    rootRoC]

private theorem authCkStepC_queries_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT} (idx : Var Γ₁ .nat)
    (chalP : Var Γ₂ (.prod (B 32) (B 32))) (fhst : Var Γ₃ authHybridStateFixedTy) (q : Var Γ₄ authQueryTy) [Ext Γ₁ Δ]
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] :
    (authCkStepC S K idx chalP fhst q : Comp pqxdhOps pqPrimIface Δ RSF).queries primW primWS ≤ 19 + S.N_dh * 26 := by
  unfold authCkStepC
  refine le_trans (caseSumV_queries_le _ _ _ _ _
    (Nat.le_of_eq (initPrinFixedB_queries K fhst _)) <| caseSumV_queries_le _ _ _ _ _
    (Nat.le_of_eq (corruptFixedB_queries K fhst _)) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (genSpkFixedB_queries K fhst _)) <| caseSumV_queries_le _ _ _ _ _
      (Nat.le_of_eq (genOpkFixedB_queries K fhst _)) <|
    caseSumV_queries_le _ _ _ _ _ (authCkSendB_queries_le S K true _ _ _ _) <| caseSumV_queries_le _ _ _ _ _
      (authCkSendB_queries_le S K false _ _ _ _) <|
    caseSumV_queries_le _ _ _ _ _ (authCkRecvB_queries_le S K true _ _ _ _) <| caseSumV_queries_le _ _ _ _ _
      (authCkRecvB_queries_le S K false _ _ _ _) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (roFixedB_queries K fhst _)) <| caseSumV_queries_le _ _ _ _ _
      (Nat.le_of_eq (roRootFixedB_queries K fhst _)) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by simp only [Comp.queries]; rfl)) <| Nat.le_of_eq
      (registerFixedB_queries fhst _)) (by omega)

theorem prfCkHandleDsl_queries_le (S : Setup) (K : Nat) :
    (prfCkHandleDsl S K).queries primW primWS ≤ 19 + S.N_dh * 26 := by
  unfold prfCkHandleDsl
  have h := authCkStepC_queries_le S K
    (Δ := authHybridStateFixedTy :: .prod (B 32) (B 32) :: .nat :: .bool :: prfCkStTy :: [prfCkStTy, authQueryTy])
    (.zero : Var (.nat :: .bool :: prfCkStTy :: [prfCkStTy,
      authQueryTy]) .nat) (.zero : Var (.prod (B 32) (B 32) :: .nat :: .bool :: prfCkStTy :: [prfCkStTy,
      authQueryTy]) _)
    (.zero : Var (authHybridStateFixedTy :: .prod (B 32) (B 32) :: .nat :: .bool :: prfCkStTy :: [prfCkStTy,
      authQueryTy]) _) (.succ .zero : Var [prfCkStTy, authQueryTy] authQueryTy)
  simp only [bindV, letV, queries_letC, Comp.queries]
  omega

theorem prfMsgKeysFinishDsl_queries_prim (S : Setup) (K : Nat) :
    (prfMsgKeysFinishDsl S K).queries mkPrimW mkWS = min K S.N_dh * 5 := by
  apc_queries [prfMsgKeysFinishDsl, finalizeAuthFixedDsl, finalizeAuthFixedBodyDsl, allHonestEcPksAuthDslK,
    queries_liftPrimComp_mkPrim]
@[simp] private theorem wrapMkBase_queries {Γ₁ Δ : List PT} (core : Var Γ₁ prfMkCoreTy) [Ext Γ₁ Δ]
    (m : Comp pqxdhOps pqPrimIface Δ RSF) :
    (wrapMkBase core m).queries primW primWS = m.queries primW primWS := by
  simp [wrapMkBase, bindV, Comp.queries]
private theorem authMkSendPreB_queries_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (authMkSendPreB S K opk core x : Comp pqxdhOps pqPrimIface Δ prfMkStepPreTy).queries primW primWS ≤
    20 + S.N_dh * 26 := by
  cases opk <;> apc_queries [authMkSendPreB, finishAuthSendMkC, koskBundleOkC_queries, finishAuthHybridSendC_queries,
    hkdfRoC, rootRoC, resolveSigPkC, checkBundleSpkHonIdealC, findHonestC]
private theorem authMkRecvPreB_queries_le (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List PT}
    (core : Var Γ₁ prfMkCoreTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (authMkRecvPreB S K opk core x : Comp pqxdhOps pqPrimIface Δ prfMkStepPreTy).queries primW primWS ≤
    20 + S.N_dh * 26 := by
  cases opk <;> apc_queries [authMkRecvPreB, finishAuthRecvMkC, finishRecvUnmatchedMkPreC,
    prepareAuthHybridRecvC_true_queries, prepareAuthHybridRecvC_false_queries, recvFinishTagRunC_queries, hkdfRoC,
    rootRoC]

private theorem prfMkStepPreC_queries_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (core : Var Γ₁ prfMkCoreTy)
    (q : Var Γ₂ authQueryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prfMkStepPreC S K core q : Comp pqxdhOps pqPrimIface Δ prfMkStepPreTy).queries primW primWS ≤ 20 + S.N_dh * 26 :=
    by
  unfold prfMkStepPreC
  refine letV_queries_le _ _ _ _ (le_trans (caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by
    simp only [wrapMkBase_queries, initPrinFixedB_queries]
    rfl)) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by simp only [wrapMkBase_queries, corruptFixedB_queries]; rfl)) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by simp only [wrapMkBase_queries, genSpkFixedB_queries]; rfl)) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by simp only [wrapMkBase_queries, genOpkFixedB_queries]; rfl)) <|
    caseSumV_queries_le _ _ _ _ _ (authMkSendPreB_queries_le S K true _ _) <| caseSumV_queries_le _ _ _ _ _
      (authMkSendPreB_queries_le S K false _ _) <|
    caseSumV_queries_le _ _ _ _ _ (authMkRecvPreB_queries_le S K true _ _) <| caseSumV_queries_le _ _ _ _ _
      (authMkRecvPreB_queries_le S K false _ _) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by simp only [wrapMkBase_queries, roFixedB_queries]; rfl)) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by simp only [wrapMkBase_queries, roRootFixedB_queries]; rfl)) <|
    caseSumV_queries_le _ _ _ _ _ (Nat.le_of_eq (by simp only [Comp.queries]; rfl)) <|
    Nat.le_of_eq (by simp only [wrapMkBase_queries, registerFixedB_queries]; rfl)) (by omega))

private theorem prfMkStepPostC_queries_le (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT} (cont : Var Γ₁ prfMkChalContTy)
    (mk : Var Γ₂ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (prfMkStepPostC S K cont mk : Comp pqxdhOps pqPrimIface Δ (.prod authRespTy prfMkCoreTy)).queries primW primWS ≤
    1 + S.N_dh * 12 := by
  apc_queries [prfMkStepPostC, finishAuthSendMkC, finishAuthRecvMkC, finishAuthHybridSendC_queries,
    recvFinishTagRunC_queries]

theorem prfMsgKeysHandleDsl_queries_prim_le (S : Setup) (K : Nat) :
    (prfMsgKeysHandleDsl S K).queries mkPrimW mkWS ≤ 28 + S.N_dh * 38 := by
  unfold prfMsgKeysHandleDsl
  have hPre := prfMkStepPreC_queries_le S K (Δ := prfMkCoreTy :: .nat :: prfMkStTy :: [prfMkStTy, authQueryTy])
    (.zero : Var (prfMkCoreTy :: .nat :: prfMkStTy :: [prfMkStTy,
      authQueryTy]) prfMkCoreTy) (.succ .zero : Var [prfMkStTy, authQueryTy] authQueryTy)
  have hPost := prfMkStepPostC_queries_le S K
    (Δ := msgKeysTy :: prfMkChalContTy :: .opt (B 32) ::
      (.prod (.opt (B 32)) prfMkChalContTy) :: prfMkStepPreTy :: prfMkCoreTy :: .nat :: prfMkStTy :: [prfMkStTy,
      authQueryTy])
    (.zero : Var (prfMkChalContTy :: .opt (B 32) ::
      (.prod (.opt (B 32)) prfMkChalContTy) :: prfMkStepPreTy :: prfMkCoreTy :: .nat :: prfMkStTy :: [prfMkStTy,
      authQueryTy]) prfMkChalContTy)
    (.zero : Var (msgKeysTy :: prfMkChalContTy :: .opt (B 32) ::
      (.prod (.opt (B 32)) prfMkChalContTy) :: prfMkStepPreTy :: prfMkCoreTy :: .nat :: prfMkStTy :: [prfMkStTy,
      authQueryTy]) msgKeysTy)
  simp only [bindV, letV, caseSumV, queries_liftPrimComp_mkPrim, queries_letC, queryDeriveMk, pqPrfMkIface, mkPrimW,
    Comp.queries]
  omega

end QueryCore

/-! ## Reduction-level cost and query bounds -/

theorem prfCkRedProg_totalQueries_le (S : Setup) (K q : Nat) :
    (prfCkRedProg S K).totalQueries primW primWS q ≤ q * (19 + S.N_dh * 26) + S.N_dh * 5 := by
  have hInit : (prfCkInitDslK S K).queries primW primWS = 0 := by
    simp [prfCkInitDslK, bindV, samplePrim, primWS, Comp.queries]
  simp only [CostedReduction.totalQueries, prfCkRedProg, authCodec, hInit, prfCkFinishDsl_queries]
  have := Nat.mul_le_mul_left q (prfCkHandleDsl_queries_le S K)
  have := Nat.mul_le_mul_right 5 (Nat.min_le_right K S.N_dh)
  omega

theorem prfMsgKeysRedProg_totalQueries_prim_le (S : Setup) (K q : Nat) :
    (prfMsgKeysRedProg S K).totalQueries mkPrimW mkWS q ≤ q * (28 + S.N_dh * 38) + S.N_dh * 5 := by
  have hInit : (prfMsgKeysInitDslK S K).queries mkPrimW mkWS = 0 := by
    simp [prfMsgKeysInitDslK, bindV, sampleChal, mkWS, Comp.queries]
  simp only [CostedReduction.totalQueries, prfMsgKeysRedProg, authCodec, hInit, prfMsgKeysFinishDsl_queries_prim]
  have := Nat.mul_le_mul_left q (prfMsgKeysHandleDsl_queries_prim_le S K)
  have := Nat.mul_le_mul_right 5 (Nat.min_le_right K S.N_dh)
  omega

@[simp] theorem eval_letC {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {a b : PT}
    (e : Expr pqxdhOps Γ a) (k : Comp pqxdhOps I (a :: Γ) b) (env : Env Γ) :
    (Comp.letC e k).eval env = k.eval (.cons (e.eval env) env) := by simp [Comp.letC, Comp.eval]

theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  rcases n with _ | n
  · simp [bits]
  · exact le_trans (bits_le_self (by omega)) (by omega)

theorem slotIdxCost_le (S : Setup) : slotIdxCost S ≤ 10 + S.N_sess_tot := by
  unfold slotIdxCost Setup.N_sess_tot Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
  by_cases h : S.N_id = 0
  · simp [h, bits_0]
  · have hpos : 1 ≤ S.N_id := by omega
    have : S.N_send_opk ≤ S.N_id * S.N_send_opk := by simpa using Nat.mul_le_mul_right S.N_send_opk hpos
    have : S.N_send_no_opk ≤ S.N_id * S.N_send_no_opk := by simpa using Nat.mul_le_mul_right S.N_send_no_opk hpos
    have := bits_le_succ S.N_send_opk
    have := bits_le_succ (S.N_id * S.N_send_opk)
    have := bits_le_succ S.N_send_no_opk
    simp only [h, ite_false]
    omega

@[expose] def chalPrimW {C : ChallengerOracle} : (pqChalIface C).Tag → ℕ
  | .inl _ => 1
  | .inr _ => 0

@[expose] def chalWS {C : ChallengerOracle} : (pqChalIface C).smp.Samp → ℕ := fun _ => 0

@[simp] theorem queries_liftPrimComp_prim {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    (liftPrimComp (C := C) c).queries chalPrimW chalWS = c.queries primW primWS := by
  induction c <;> simp_all [liftPrimComp, Comp.queries] <;> rfl
theorem pqPrimIface_hw :
    ∀ (g : pqPrimIface.Tag) (x : (pqPrimIface.dom g).denote), isPrimQuery₀ (pqPrimIface.enc g x) = true → 1 ≤
    primW g :=
  fun _ _ _ => le_rfl
theorem pqPrimIface_hU : ∀ n : ℕ, (pqPrimIface.fwdU n).IsQueryBoundP (fun q => isPrimQuery₀ q = true) 0 :=
  fun n => (isQueryBoundP_query_iff (spec := PrimBaseSpec) (fun q => isPrimQuery₀ q = true) (Sum.inl n) 0).2 (fun h =>
    by cases h)

theorem queryBound_eval1 {κ : Type} {G : OracleSpec κ} {C : GameCodec pqSig G} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {rIn aIn aOut ch rIn2 out : PT}
    (R : TwoStageCostedReduction pqxdhOps I G C rIn aIn aOut ch rIn2 out) (P : ι →
      Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ n,
      (I.fwdU n).IsQueryBoundP P 0) (A : aIn.denote →
      OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ) (dflt : aOut.denote) :
    (R.eval1 A x fuel dflt).IsQueryBoundP P (R.totalQueries w ws fuel) :=
  (_root_.ReductionDsl.TwoStageCostedReduction.eval1_queryBound R P w ws hw hU A x fuel dflt).mono
    (by
      simp only [TwoStageCostedReduction.totalQueries]
      have := Nat.mul_le_mul_left fuel (Nat.le_max_left (R.handlePre.queries w ws) (R.handlePost.queries w ws))
      omega)

theorem queryBound_eval2 {κ : Type} {G : OracleSpec κ} {C : GameCodec pqSig G} {ι : Type} {T : OracleSpec ι}
    {I : Iface pqSig T} {rIn aIn aOut ch rIn2 out : PT}
    (R : TwoStageCostedReduction pqxdhOps I G C rIn aIn aOut ch rIn2 out) (P : ι →
      Prop) [DecidablePred P] (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ n,
      (I.fwdU n).IsQueryBoundP P 0) (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote)
      (fuel : ℕ) (dflt : aOut.denote) :
    (R.eval2 m y fuel dflt).IsQueryBoundP P (R.totalQueries w ws fuel) :=
  (_root_.ReductionDsl.TwoStageCostedReduction.eval2_queryBound R P w ws hw hU m y fuel dflt).mono
    (by
      simp only [TwoStageCostedReduction.totalQueries]
      have := Nat.mul_le_mul_left fuel (Nat.le_max_right (R.handlePre.queries w ws) (R.handlePost.queries w ws))
      omega)

end SignalPqxdh.Security.ReductionDsl.AuthPrf

namespace SignalPqxdh.Security.ReductionDsl.AuthAead

export SignalPqxdh.Security.ReductionDsl.AuthPrf
  (bits_le_succ slotIdxCost_le primW primWS chalPrimW chalWS
   pqPrimIface_hw pqPrimIface_hU queryBound_eval1 queryBound_eval2
   checkBundleProvenanceExactC_cost koskSenderOkC_cost matchIdealAuthHandshakeC_cost
   hkdfRoC_cost rootRoC_cost)

end SignalPqxdh.Security.ReductionDsl.AuthAead
