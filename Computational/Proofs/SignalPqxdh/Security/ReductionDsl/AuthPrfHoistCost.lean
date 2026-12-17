/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHoist -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfCost -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthAeadCpaProofs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthPrfHmacProofs -- proof-setup: allow-public-import

/-!
# Cost and Primitive-Query Equations for the Hoisted `Auth` Helpers (E8 lane A2)

Closed-form `cost` and `queries primW primWS` equations for the hoisted helpers of
`AuthPrfHoist` (`findHonestHC`, `koskBundleOkHC`, `checkBundleProvenanceExactHC`, ...), the
counterparts of the `AuthPrfCost`/`AuthAeadCpaProofs`/`AuthPrfHmacProofs` equations for the
pre-existing helpers. Each per-iteration coefficient is no larger than the original one; the
constants grow by the hoisted `pow8` queries.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthPrf

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security
open OracleSpec OracleComp

local macro "hc_cost" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [bindV, letV, caseOptV, findMV, anyMV, eFind, eAny, eCaseOpt,
    natEq, nat2Eq, nat3Eq, isSomeE, optFst, optSnd,
    peSecIKA0, peIkAPk, peIkSignPk, peCorrupted, sbSpkSk, sbSpkPk, sbPqspkSk, sbPqspkPk,
    oeOpkSk, oeOpkPk, oeConsumed, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    hdrIkAPk, hdrEkAPk, hdrSpkId, hdrOpkId?, hdrPqspkId, hdrKemCt, pkmHdr, pkmEphAPk,
    iasIkAPk, iasEkAPk, iasPeerPqspkPk, iasKemCt, iasEphAPk,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
    asRoCache, asRootRoCache, ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, ahsfUpd, ahsfMkSlots,
    hdMk, pmMk, seMk, iasMk, soMk, snoMk, ikrMk, rkrMk, stMk, stUpd, ahsMk, ahsUpd,
    aSendFresh, aSendUnfresh,
    cost_letC, cost_queryPrim, cost_bytesBeq, cost_bytesLen, cost_u32OfNat, cost_u32Beq,
    cost_boolOr, cost_litB, v, Comp.cost, Expr.cost, Ty.wd, PNat.val_ofNat, bits_32,
    authMaxMsgLen_val, authMaxWireLen_val, List.length_nil, Bool.false_eq_true, ite_true, ite_false,
    $extra,*]
  try simp (discharger := clear *- ; omega) only [Nat.max_eq_right, Nat.max_eq_left]
  try omega))

local macro "hc_queries" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  simp only [bindV, letV, caseOptV, findMV, anyMV, queries_letC, queryPrim, primW, Comp.queries,
    Bool.false_eq_true, ite_true, ite_false, $extra,*]
  try simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
  try omega))

section HoistCost
set_option linter.unusedSimpArgs false

@[simp] theorem findHonestHC_cost (S : Setup) (K : Nat) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestHC S K st ik).cost = ik.cost + 71 + min K S.N_dh * 139 := by
  hc_cost [findHonestHC]

@[simp] theorem isGameSpkHC_cost (S : Setup) (K : Nat) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkHC S K st pk).cost = pk.cost + 72 + min K S.N_dh * 139 := by
  hc_cost [isGameSpkHC]

@[simp] theorem isGameOpkHC_cost (S : Setup) (K : Nat) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkHC S K st pk).cost = pk.cost + 73 + min K S.N_dh * 139 := by
  hc_cost [isGameOpkHC]

@[simp] theorem koskBundleOkHC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (koskBundleOkHC S K st bu : Comp pqxdhOps pqPrimIface Δ .bool).cost =
      514 + min K S.N_dh * 417 + K * 207 := by
  hc_cost [koskBundleOkHC, findHonestHC, isAdvRegC, isGameSpkHC, isGameOpkHC]

@[simp] theorem resolveSigPkHC_cost (S : Setup) (K : Nat) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkHC S K st ik).cost = ik.cost + 84 + min K S.N_dh * 139 := by
  hc_cost [resolveSigPkHC, findHonestHC]

@[simp] theorem checkBundleProvenanceExactHC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleProvenanceExactHC S K st bu :
      Comp pqxdhOps pqPrimIface Δ (.prod .bool (.prod .bool .bool))).cost =
      185 + min K S.N_dh * 284 + K * 3239 := by
  hc_cost [checkBundleProvenanceExactHC, findHonestHC]

@[simp] theorem checkBundleSpkHonIdealHC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleSpkHonIdealHC S K st bu : Comp pqxdhOps pqPrimIface Δ .bool).cost =
      160 + min K S.N_dh * 364 := by
  hc_cost [checkBundleSpkHonIdealHC, findHonestHC]

@[simp] theorem matchIdealHC_cost {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (s : Var Γ₆ (.prod idealAuthSessionTy p8PeerTy))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (matchIdealHC ikB spkB opkB? pqspkB hdr s :
      Comp pqxdhOps pqPrimIface Δ .bool).cost = 7139 := by
  hc_cost [matchIdealHC]

@[simp] theorem prepareAuthHybridRecvHC_true_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthHybridRecvHC S K true hst x sh :
      Comp pqxdhOps pqPrimIface Δ (.opt preparedAuthRecvTy)).cost =
      6836 + K * 246 + min K S.N_dh * 7552 := by
  hc_cost [prepareAuthHybridRecvHC, koskSenderOkC, findHonestC, isAdvRegC,
    matchIdealHC_cost, optU32Eq_cost, kyberCheckE_cost, buildSecretsE_cost]

@[simp] theorem prepareAuthHybridRecvHC_false_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthHybridRecvHC S K false hst x sh :
      Comp pqxdhOps pqPrimIface Δ (.opt preparedAuthRecvTy)).cost =
      6706 + K * 221 + min K S.N_dh * 7552 := by
  hc_cost [prepareAuthHybridRecvHC, koskSenderOkC, findHonestC, isAdvRegC,
    matchIdealHC_cost, optU32Eq_cost, kyberCheckE_cost, buildSecretsE_cost]

@[simp] theorem finishAuthHybridSendHC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthHybridSendHC S K hst sh args).cost =
      args.cost + 9550 + min K S.N_dh * 648 + K * 3239 := by
  hc_cost [finishAuthHybridSendHC, checkBundleProvenanceExactHC_cost, checkBundleSpkHonIdealHC_cost]

@[simp] theorem finishAuthSendMkHC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (sid : Expr pqxdhOps Δ sessionIdTy) (uE : Expr pqxdhOps Δ principalEntryTy)
    (pp : Expr pqxdhOps Δ (.opt (.prod .nat principalEntryTy))) (isFresh : Expr pqxdhOps Δ .bool)
    (bu : Expr pqxdhOps Δ preKeyBundleTy) (m01 : Expr pqxdhOps Δ (.prod (B authMaxMsgLen) (B authMaxMsgLen)))
    (keys6 : Expr pqxdhOps Δ keys6Ty) (drKey : Expr pqxdhOps Δ drKeyTy)
    (rk1 mkSeed ck1_1 : Expr pqxdhOps Δ (B 32)) (spqrSalt? : Expr pqxdhOps Δ (.opt (B 32)))
    (pqMsg : Expr pqxdhOps Δ (B authMaxWireLen)) (msgPlain : Expr pqxdhOps Δ (B authMaxMsgLen))
      (mks : Expr pqxdhOps Δ msgKeysTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthSendMkHC S K fhst sh sid uE pp isFresh bu m01 keys6 drKey rk1 mkSeed ck1_1
      spqrSalt? pqMsg msgPlain mks).cost =
      sid.cost + uE.cost + pp.cost + isFresh.cost + bu.cost + m01.cost + keys6.cost +
      drKey.cost + rk1.cost + mkSeed.cost + ck1_1.cost + spqrSalt?.cost + pqMsg.cost +
      msgPlain.cost + mks.cost + 56442 + min K S.N_dh * 648 + K * 3239 := by
  hc_cost [finishAuthSendMkHC, firstMsgADE_cost, finishAuthHybridSendHC_cost]

@[simp] theorem findHonestHC_queries (S : Setup) (K : Nat) {Γ Δ : List PT}
    (st : Var Γ authStateTy) [Ext Γ Δ] (ik : Expr pqxdhOps Δ (B 32)) :
    (findHonestHC S K st ik).queries primW primWS = 1 + min K S.N_dh := by
  hc_queries [findHonestHC]

@[simp] theorem koskBundleOkHC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (koskBundleOkHC S K st bu : Comp pqxdhOps pqPrimIface Δ .bool).queries primW primWS =
      6 + min K S.N_dh * 3 := by
  hc_queries [koskBundleOkHC, findHonestHC, isAdvRegC, isGameSpkHC, isGameOpkHC]

@[simp] theorem checkBundleProvenanceExactHC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleProvenanceExactHC S K st bu :
      Comp pqxdhOps pqPrimIface Δ (.prod .bool (.prod .bool .bool))).queries primW primWS =
      2 + min K S.N_dh * 2 := by
  hc_queries [checkBundleProvenanceExactHC, findHonestHC]

@[simp] theorem checkBundleSpkHonIdealHC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (st : Var Γ₁ authStateTy) (bu : Var Γ₂ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (checkBundleSpkHonIdealHC S K st bu : Comp pqxdhOps pqPrimIface Δ .bool).queries
      primW primWS = 2 + min K S.N_dh * 2 := by
  hc_queries [checkBundleSpkHonIdealHC, findHonestHC]

@[simp] theorem matchIdealHC_queries {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Δ : List PT}
    (ikB : Var Γ₁ (B 32)) (spkB : Var Γ₂ (B 32)) (opkB? : Var Γ₃ (.opt (B 32)))
    (pqspkB : Var Γ₄ (B 1568)) (hdr : Var Γ₅ handshakeHdrTy)
    (s : Var Γ₆ (.prod idealAuthSessionTy p8PeerTy))
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ] [Ext Γ₆ Δ] :
    (matchIdealHC ikB spkB opkB? pqspkB hdr s :
      Comp pqxdhOps pqPrimIface Δ .bool).queries primW primWS = 7 := by
  hc_queries [matchIdealHC]

@[simp] theorem finishAuthHybridSendHC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (sh : Var Γ₂ idealShadowTy)
    (args : Expr pqxdhOps Δ finishSendArgsTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishAuthHybridSendHC S K hst sh args).queries primW primWS = 7 + min K S.N_dh * 4 := by
  hc_queries [finishAuthHybridSendHC, checkBundleProvenanceExactHC_queries, checkBundleSpkHonIdealHC_queries]

@[simp] theorem prepareAuthHybridRecvHC_true_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthHybridRecvHC S K true hst x sh :
      Comp pqxdhOps pqPrimIface Δ (.opt preparedAuthRecvTy)).queries primW primWS =
      11 + min K S.N_dh * 11 := by
  hc_queries [prepareAuthHybridRecvHC, koskSenderOkC_queries, matchIdealHC_queries, findHonestC]

@[simp] theorem prepareAuthHybridRecvHC_false_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (hst : Var Γ₁ authHybridStateTy) (x : Var Γ₂ recvQTy) (sh : Var Γ₃ idealShadowTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (prepareAuthHybridRecvHC S K false hst x sh :
      Comp pqxdhOps pqPrimIface Δ (.opt preparedAuthRecvTy)).queries primW primWS =
      10 + min K S.N_dh * 11 := by
  hc_queries [prepareAuthHybridRecvHC, koskSenderOkC_queries, matchIdealHC_queries, findHonestC]

end HoistCost

end SignalPqxdh.Security.ReductionDsl.AuthPrf

namespace SignalPqxdh.Security.ReductionDsl.AuthAead

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl
open SignalPqxdh.Security.ReductionDsl.AuthPrf
open OracleSpec OracleComp

@[simp] theorem finishCpaHC_cost {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishCpaHC fhst sh fresh isIdeal p aeadCt).cost =
      fresh.cost + isIdeal.cost + p.cost + aeadCt.cost + 17478 := by
  simp only [finishCpaHC, letV, bindV, caseOptV, eCaseOpt, cost_letC, cost_queryPrim, hdMk, pmMk,
    seMk, ikrMk, iasMk, ahsUpd, ahsMk, stUpd, stMk, ahsfUpd, ahsfMkSlots,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots,
    ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents, asAdvKeys,
    peIkAPk, pkbSpkId, pkbOpkB?, pkbPqspkId, pkbIkB, pkbSpkB, pkbPqspkB,
    optFst, optSnd, isSomeE, aSendFresh, aSendUnfresh, defaultMsgKeysE,
    cost_bytesBeq, cost_litB, defaultMsgKeys_cipherKey_length,
    defaultMsgKeys_macKey_length, defaultMsgKeys_iv_length,
    v, Comp.cost, Expr.cost, Ty.wd, PNat.val_ofNat, authMaxMsgLen_val, List.length_nil]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_right, Nat.max_eq_left]
  omega

@[simp] theorem finishCpaHC_queries {Γ₁ Γ₂ Δ : List PT}
    (fhst : Var Γ₁ authHybridStateFixedTy) (sh : Var Γ₂ idealShadowTy)
    (fresh isIdeal : Expr pqxdhOps Δ .bool)
    (p : Expr pqxdhOps Δ cpaPayloadTy) (aeadCt : Expr pqxdhOps Δ (B authMaxWireLen)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (finishCpaHC fhst sh fresh isIdeal p aeadCt).queries primW primWS = 3 := by
  simp [finishCpaHC, letV, bindV, caseOptV, queryPrim, primW, queries_letC, Comp.queries]

@[simp] theorem spkHonIdealFromPeerHC_cost (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (st : Var Γ₁ authStateTy) (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy)))
    (bu : Var Γ₃ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (spkHonIdealFromPeerHC S K st pp bu : Comp pqxdhOps pqPrimIface Δ .bool).cost =
      86 + min K S.N_dh * 225 := by
  simp only [spkHonIdealFromPeerHC, caseOptV, letV, anyMV, bindV, natEq,
    asSpkBundles, sbSpkPk, pkbSpkB, peCorrupted, cost_letC, cost_queryPrim,
    cost_bytesBeq, cost_boolOr, v, Comp.cost, Expr.cost, Ty.wd, PNat.val_ofNat]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
  omega

@[simp] theorem spkHonIdealFromPeerHC_queries (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List PT}
    (st : Var Γ₁ authStateTy) (pp : Var Γ₂ (.opt (.prod .nat principalEntryTy)))
    (bu : Var Γ₃ preKeyBundleTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (spkHonIdealFromPeerHC S K st pp bu : Comp pqxdhOps pqPrimIface Δ .bool).queries
      primW primWS = 1 + min K S.N_dh := by
  simp only [spkHonIdealFromPeerHC, caseOptV, letV, anyMV, bindV,
    queries_letC, queryPrim, primW, Comp.queries]; omega

end SignalPqxdh.Security.ReductionDsl.AuthAead

namespace SignalPqxdh.Security.ReductionDsl.AuthPrfHmac

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security
open SignalPqxdh.Security.ReductionDsl SignalPqxdh.Security.ReductionDsl.AuthPrf
open SignalPqxdh.Security.ReductionDsl.AuthAead
open OracleSpec OracleComp

@[simp] theorem finishIntHC_cost {Γ₁ Δ : List PT} (sh : Var Γ₁ idealShadowTy) (a : Expr pqxdhOps Δ intFinArgsTy)
    [Ext Γ₁ Δ] :
    (finishIntHC sh a).cost = a.cost + 9126 := by
  simp only [finishIntHC, letV, bindV, caseOptV, isSomeE, optFst, optSnd, eCaseOpt,
    ahsfHybrid, ahsfRecvCount, ahsfMkSaltCache, ahsfSlots, ahsfMkSlots, ahsfUpd,
    ahsBase, ahsInitKemRecs, ahsRecvKemRecs, ahsIdealSessions, ahsMk, ahsUpd,
    asSecb, asHasWonAuth, asPrincipals, asSpkBundles, asOpkEntries, asSessions,
    asUsedSendSessions, asUsedRecvOPK, asUsedRecvNoOPK, asUsedKyberTriples,
    asSentOPKEvents, asSentNoOPKEvents, asRecvdOPKEvents, asRecvdNoOPKEvents,
    asAdvKeys, stMk, stUpd,
    ipUEntry, ipPeer, ipFim, ipFresh, ipIdeal, ipMsgPlain, ipT3, ipKeys6, ipDrKey,
    ipRks4, ipSalt, ipPqMsg, ipAd, ipProv, ipRoC, ipRootC,
    hdMk, pmMk, seMk, ikrMk, iasMk, aSendFresh, aSendUnfresh,
    peIkAPk, pkbIkB, pkbSpkId, pkbSpkB, pkbOpkB?, pkbPqspkId, pkbPqspkB,
    cost_letC, cost_queryPrim, cost_bytesBeq, v, Comp.cost, Expr.cost, Ty.wd, PNat.val_ofNat, authMaxMsgLen_val]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_right, Nat.max_eq_left]

@[simp] theorem finishIntHC_queries {Γ₁ Δ : List PT} (sh : Var Γ₁ idealShadowTy) (a : Expr pqxdhOps Δ intFinArgsTy)
    [Ext Γ₁ Δ] :
    (finishIntHC sh a).queries primW primWS = 3 := by
  simp [finishIntHC, letV, bindV, caseOptV, queryPrim, primW, queries_letC, Comp.queries]

@[simp] theorem hmPostHC_cost (K : Nat) {Γ₁ Δ : List PT} (sh : Var Γ₁ idealShadowTy)
    (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) [Ext Γ₁ Δ] :
    (hmPostHC K sh a).cost = a.cost + 158689 + K * 99502 := by
  simp only [hmPostHC, letV, bindV, getDBytes, eCaseOpt,
    encPostC_cost, finishIntHC_cost, defaultMsgKeysE,
    defaultMsgKeys_cipherKey_length, defaultMsgKeys_macKey_length, defaultMsgKeys_iv_length,
    cost_letC, cost_litB, v, Comp.cost, Expr.cost, PNat.val_ofNat, authMaxWireLen_val, List.length_nil]
  simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

@[simp] theorem hmPostHC_queries (K : Nat) {Γ₁ Δ : List PT} (sh : Var Γ₁ idealShadowTy)
    (a : Expr pqxdhOps Δ (.prod hmSendContTy (B 32))) [Ext Γ₁ Δ] :
    (hmPostHC K sh a).queries primW primWS = 3 := by
  simp [hmPostHC, encPostC, finishIntHC, bindV, letV, caseOptV, queryPrim, primW, queries_letC, Comp.queries]

end SignalPqxdh.Security.ReductionDsl.AuthPrfHmac
