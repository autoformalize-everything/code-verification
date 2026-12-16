/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeGapDh -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeProofs -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCrProofs
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.AuthHandshakeShCr -- proof-setup: allow-public-import

/-!
# Cost and Query Bounds for `fgAuthGapDhProg`

Syntactic step-cost, AST-size, primitive-query, and DDH challenger-query bounds for
`fgAuthGapDhProg`.
-/

public section

set_option autoImplicit false

namespace SignalPqxdh.Security.ReductionDsl.AuthHs

open _root_.ReductionDsl hiding
  B PTag U32 bundleOfV bundleT bundleV dhSecretsT drKeyOfV drKeyT drKeyV hdrOfV hdrT hdrV
  keyIndCodec keyIndQT keyIndQenc keyIndRT keyIndRdec keyIndRenc pqPrimIface pqSigAndDdhIface
  sampleIndex sidT sidV
open SignalPqxdh SignalPqxdh.LegacyCosted SignalPqxdh.Security SignalPqxdh.Security.ReductionDsl

@[simp] theorem bits_64 : bits 64 = 7 := by decide
@[simp] theorem bits_96 : bits 96 = 7 := by decide
@[simp] theorem bits_128 : bits 128 = 8 := by decide
@[simp] theorem bits_160 : bits 160 = 8 := by decide
@[simp] theorem bits_192 : bits 192 = 8 := by decide

@[expose] def gdhPrimW : pqGapDhIface.Tag → ℕ
  | .inl _ => 1
  | .inr _ => 0

@[expose] def gdhChalW : pqGapDhIface.Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

@[expose] def gdhWS : pqGapDhIface.smp.Samp → ℕ := fun _ => 0

@[simp] theorem queries_liftChal_gdhPrimW {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (c.liftChal (C := gapDhDdhOracle)).queries gdhPrimW gdhWS = c.queries primW primWS :=
  Comp.queries_liftChal gdhPrimW gdhWS c

@[simp] theorem queries_liftChal_gdhChalW {Γ : List (Ty pqSig)} {t : Ty pqSig} (c : Comp pqxdhOps pqPrimIface Γ t) :
    (c.liftChal (C := gapDhDdhOracle)).queries gdhChalW gdhWS = 0 := by
  induction c <;> simp [Comp.liftChal, Comp.queries, gdhChalW, gdhWS, *]

@[simp] theorem cost_queryDdh {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B 32) (B 32)))) :
    (Comp.queryDdh e).cost = e.cost + 97 := rfl
@[simp] theorem costUB_queryDdh {Γ : List (Ty pqSig)} (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B 32) (B 32)))) :
    (Comp.queryDdh e).costUB = e.costUB + 97 := rfl
@[simp] theorem queries_queryDdh_prim {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B 32) (B 32)))) :
    (Comp.queryDdh e).queries gdhPrimW gdhWS = 0 := rfl
@[simp] theorem queries_queryDdh_chal {Γ : List (Ty pqSig)}
    (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B 32) (B 32)))) :
    (Comp.queryDdh e).queries gdhChalW gdhWS = 1 := rfl

theorem nSendOpkEff_le_N_dh (S : Setup) : nSendOpkEff S ≤ S.N_dh := by
  unfold nSendOpkEff Setup.N_dh Setup.N_send_tot Setup.N_send_opk_tot
  split_ifs
  · omega
  have := Nat.mul_le_mul_right S.N_send_opk (show 1 ≤ S.N_id by omega)
  omega

theorem nSendNoOpkEff_le_N_dh (S : Setup) : nSendNoOpkEff S ≤ S.N_dh := by
  unfold nSendNoOpkEff Setup.N_dh Setup.N_send_tot Setup.N_send_no_opk_tot
  split_ifs
  · omega
  have := Nat.mul_le_mul_right S.N_send_no_opk (show 1 ≤ S.N_id by omega)
  omega

local macro "gdh_cub" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [
      stSecb, stHasWon, stPrin, stSpks, stOpks, stSess, stUsedS, stUsedO, stUsedN, stKyb,
      stSOE, stSNE, stROE, stRNE, stRo, stRoot, stAdv, stMk, stUpd,
      fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsMk, fsUpd,
      bindV, letV, caseOptV, caseSumV, eFind, eAny, eMap, eCaseOpt, eCaseSum,
      Comp.costUB_liftChal, Comp.costUB_letC, nat3Eq, nat2Eq, natEq, isSomeE, optFst, optSnd, q4,
      costUB_encEC, costUB_encKEM, costUB_bytesLen, costUB_bytesBeq, costUB_litBytes,
      costUB_u32OfNat, costUB_u32Beq, costUB_sampleBytes32C, costUB_sampleRandom64C,
      costUB_sampleDrKey96C, costUB_queryPrimC, costUB_queryPrim, costUB_queryDdh,
      Ty.wd, PNat.val_ofNat, List.length_nil, Bool.false_eq_true, ite_true, ite_false,
      costUB_v, Comp.costUB, Expr.costUB, $extra,*]
    try omega))

section CostUBLemmas
set_option linter.unusedSimpArgs false

@[simp] theorem mkSecretPosC_costUB {Δ : List (Ty pqSig)} (z : Expr pqxdhOps Δ (B 32)) :
    (mkSecretPosC z).costUB = z.costUB + 42 := by gdh_cub [mkSecretPosC]
@[simp] theorem mkPairPosC_costUB {Δ : List (Ty pqSig)} (pk1 pk2 : Expr pqxdhOps Δ (B 32)) :
    (mkPairPosC pk1 pk2).costUB = pk1.costUB + pk2.costUB + 150 := by gdh_cub [mkPairPosC]
@[simp] theorem twoSideC_costUB {Δ : List (Ty pqSig)} (a : Expr pqxdhOps Δ quadTy) :
    (twoSideC a).costUB = a.costUB + 662 := by
  gdh_cub [twoSideC, mkSecretPosC_costUB, mkPairPosC_costUB, bytesEmpty]
@[simp] theorem twoSideOptC_costUB {Δ : List (Ty pqSig)} (o : Expr pqxdhOps Δ (.opt quadTy)) :
    (twoSideOptC o).costUB = o.costUB + 670 := by gdh_cub [twoSideOptC, twoSideC_costUB]
@[simp] theorem ddhEqC_costUB {Δ : List (Ty pqSig)} (p1 p2 : Expr pqxdhOps Δ fgPosTy) :
    (ddhEqC p1 p2).costUB = p1.costUB + p2.costUB + 601 := by gdh_cub [ddhEqC]
@[simp] theorem ddhEqOptC_costUB {Δ : List (Ty pqSig)} (p1 p2 : Expr pqxdhOps Δ (.opt fgPosTy)) :
    (ddhEqOptC p1 p2).costUB = p1.costUB + p2.costUB + 620 := by gdh_cub [ddhEqOptC, ddhEqC_costUB]
@[simp] theorem entryMatchesC_costUB {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) (e : Var Γ₂ fgPatchEntryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (entryMatchesC (Δ := Δ) k e).costUB = 2543 := by
  gdh_cub [entryMatchesC, ddhEqC_costUB, ddhEqOptC_costUB, pkP1, pkP2, pkP3, pkP4, pkSs, feP1, feP2, feP3, feP4, feSs]
@[simp] theorem patchC_costUB (K : Nat) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (L : Expr pqxdhOps Δ (.list fgPatchEntryTy)) :
    (patchC K k L).costUB = L.costUB + 145 + 2544 * K := by
  gdh_cub [patchC, entryMatchesC_costUB, findMV, pkP1, pkP2, pkP3, pkP4, pkSs, feDk]
@[simp] theorem rootPatchC_costUB (K : Nat) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (B 32)) (pos : Expr pqxdhOps Δ fgPosTy) (L : Expr pqxdhOps Δ (.list rootEntryTy)) :
    (rootPatchC K rk pos L).costUB = rk.costUB + pos.costUB + L.costUB + 114 + 681 * K := by
  gdh_cub [rootPatchC, ddhEqC_costUB, findMV, reRk, rePos, reRk1, reCk]
@[simp] theorem isAdvPowsC_costUB (K : Nat) {Γ Δ : List (Ty pqSig)}
    (pows : Var Γ (.list (.prod (B 32) (B 32)))) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (isAdvPowsC K pows pk).costUB = pk.costUB + 69 + 69 * K := by gdh_cub [isAdvPowsC]
@[simp] theorem koskBundleOkPowsC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) (bu : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (koskBundleOkPowsC (Δ := Δ) S K st pows bu).costUB = 293 + 207 * K + 618 * min K S.N_dh := by
  gdh_cub [koskBundleOkPowsC, findHonestC_costUB, isAdvPowsC_costUB, isGameSpkC_costUB, isGameOpkC_costUB, buIkB,
    buSpkB, buOpkB]
@[simp] theorem koskSenderOkPowsC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkPowsC S K st pows ik).costUB = ik.costUB + 90 + 69 * K + 206 * min K S.N_dh := by
  gdh_cub [koskSenderOkPowsC, findHonestC_costUB, isAdvPowsC_costUB]
@[simp] theorem lookupSpkSkC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (lookupSpkSkC S K st pows pk).costUB = pk.costUB + 117 + 69 * K + 139 * min K S.N_dh := by
  gdh_cub [lookupSpkSkC, findMV, sbSpkSk, sbSpkPk]
@[simp] theorem onBaseF_costUB {Γ₁ Δ : List (Ty pqSig)} (sim : Var Γ₁ fgSimTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RS) :
    (onBaseF sim br).costUB = (br .vz).costUB + 49 := by gdh_cub [onBaseF]
@[simp] theorem fgInitPrinC_costUB (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (u : Var Γ₃ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgInitPrinC (Δ := Δ) K pa sim u).costUB = 519 + 5 * K := by
  gdh_cub [fgInitPrinC, paU, paDh1, paTI, peIkAPk, peMk, aNone, aInitPrin]
@[simp] theorem fgGenSpkC_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgGenSpkC (Δ := Δ) S K pa sim x).costUB = 9010 + 20 * K + bits (nRecvEff S) := by
  gdh_cub [fgGenSpkC, paV, paTS, peIkAPk, peSecIKAsign, buMk, sbMk, aNone, aBundle]

@[simp] theorem fgSendC_true_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgSendC (Δ := Δ) S K true pa sim x).costUB =
      91299 + 6856 * K + 1169 * min K S.N_dh + bits (nSendOpkEff S) := by
  gdh_cub [fgSendC, sendGuardE, findHonestC_costUB, koskBundleOkPowsC_costUB, resolveSigPkC_costUB,
    lookupSpkSkC_costUB, twoSideC_costUB, twoSideOptC_costUB, patchC_costUB, mkSecretPosC_costUB,
    rootPatchC_costUB, firstMsgADE_costUB, sidEq_costUB, paU, paDh1, paTI, seMk, peSecIKA0, peIkAPk,
    peCorrupted, sbSpkPk, sbPqspkPk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB,
    buPqspkSig, hdMk, aNone, aSendFresh, aSendUnfresh, authMaxMsgLen_val, authMaxWireLen_val, bits_4096]

@[simp] theorem fgSendC_false_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgSendC (Δ := Δ) S K false pa sim x).costUB =
      91300 + 6856 * K + 1169 * min K S.N_dh + bits (nSendNoOpkEff S) + bits S.N_send_opk_tot := by
  gdh_cub [fgSendC, sendGuardE, findHonestC_costUB, koskBundleOkPowsC_costUB, resolveSigPkC_costUB,
    lookupSpkSkC_costUB, twoSideC_costUB, twoSideOptC_costUB, patchC_costUB, mkSecretPosC_costUB,
    rootPatchC_costUB, firstMsgADE_costUB, sidEq_costUB, paU, paDh1, paTI, seMk, peSecIKA0, peIkAPk,
    peCorrupted, sbSpkPk, sbPqspkPk, buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB,
    buPqspkSig, hdMk, aNone, aSendFresh, aSendUnfresh, authMaxMsgLen_val, authMaxWireLen_val, bits_4096]

@[simp] theorem fgRecvC_true_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvC (Δ := Δ) S K true sim x).costUB = 76908 + 3511 * K + 412 * min K S.N_dh := by
  gdh_cub [fgRecvC, findHonestC_costUB, koskSenderOkPowsC_costUB, optU32Eq_costUB, kyberCheckE_costUB,
    twoSideC_costUB, twoSideOptC_costUB, patchC_costUB, rootPatchC_costUB, firstMsgADE_costUB,
    pmHdr, pmEphAPk, pmPqMsg, pmAeadCt, peSecIKA0, peIkAPk, sbSpkSk, sbSpkPk, sbPqspkSk,
    oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd, hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId,
    hdKemCt, aNone, aRecvHonest, aRecvUnfresh, authMaxWireLen_val, bits_32]

@[simp] theorem fgRecvC_false_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvC (Δ := Δ) S K false sim x).costUB = 76879 + 3446 * K + 412 * min K S.N_dh := by
  gdh_cub [fgRecvC, findHonestC_costUB, koskSenderOkPowsC_costUB, optU32Eq_costUB, kyberCheckE_costUB,
    twoSideC_costUB, twoSideOptC_costUB, patchC_costUB, rootPatchC_costUB, firstMsgADE_costUB,
    pmHdr, pmEphAPk, pmPqMsg, pmAeadCt, peSecIKA0, peIkAPk, sbSpkSk, sbSpkPk, sbPqspkSk,
    hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, aNone, aRecvHonest, aRecvUnfresh,
    authMaxWireLen_val, bits_32]

@[simp] theorem fgRecvB_true_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvB (Δ := Δ) S K true sim x).costUB = 77023 + 3511 * K + 412 * min K S.N_dh := by
  gdh_cub [fgRecvB, fgRecvC_true_costUB, Comp.iteC, Expr.boolNot, Expr.boolAnd, Expr.litNat,
    aNone, pmHdr, hdIkAPk, hdEkAPk, bits_32]

@[simp] theorem fgRecvB_false_costUB (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvB (Δ := Δ) S K false sim x).costUB = 76994 + 3446 * K + 412 * min K S.N_dh := by
  gdh_cub [fgRecvB, fgRecvC_false_costUB, Comp.iteC, Expr.boolNot, Expr.boolAnd, Expr.litNat,
    aNone, pmHdr, hdIkAPk, hdEkAPk, bits_32]

@[simp] theorem fgRoC_costUB (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (sec : Var Γ₂ (B 192)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRoC (Δ := Δ) K sim sec).costUB = 3621 + 2933 * K := by
  gdh_cub [fgRoC, mkSecretPosC_costUB, patchC_costUB, slice32, aDrKey, costUB_bytesTakeK,
    costUB_bytesDrop, F_X25519_length, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192]

@[simp] theorem fgRoRootC_costUB (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRoRootC (Δ := Δ) K sim x).costUB = 225 + 681 * K := by
  gdh_cub [fgRoRootC, mkSecretPosC_costUB, rootPatchC_costUB, aRootKdf]

@[simp] theorem fgRegisterC_costUB {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRegisterC (Δ := Δ) sim sk).costUB = 411 := by gdh_cub [fgRegisterC, aNone, aPk, bits_32]

private theorem bits_le_log2_N_dh_add_one {m : ℕ} {S : Setup} (h : m ≤ S.N_dh) :
    bits m ≤ Nat.log 2 S.N_dh + 1 := Nat.add_le_add_right (Nat.log_mono_right h) 1

set_option maxRecDepth 50000 in
theorem fg_handle_cost_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).handle.cost ≤ 352000 + 25000 * K + 9000 * min K S.N_dh := by
  dsimp only [fgAuthGapDhProg, authCodec]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  gdh_cub [fg2HandleDsl, fg2StepC, fg2InitPrinC, fg2GenSpkC, fg2SendC, sendGuardE,
    fgRecvB_true_costUB, fgRecvB_false_costUB, fgRoC_costUB, fgRoRootC_costUB, fgRegisterC_costUB,
    onBaseF_costUB, corruptB_costUB, genOpkB_costUB, findHonestC_costUB, koskBundleOkPowsC_costUB,
    resolveSigPkC_costUB, lookupSpkSkC_costUB, twoSideC_costUB, twoSideOptC_costUB, patchC_costUB,
    mkSecretPosC_costUB, rootPatchC_costUB, firstMsgADE_costUB, sidEq_costUB,
    fg2PaU, fg2PaV, fg2PaDh1, fg2PaTI, fg2PaSendOpk, fg2PaSendIdx, fg2PaTS,
    seMk, peSecIKA0, peIkAPk, peSecIKAsign, peCorrupted, peMk, sbSpkPk, sbPqspkPk, sbMk,
    buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
    hdMk, aNone, aInitPrin, aBundle, aSendFresh, aSendUnfresh,
    authMaxMsgLen_val, authMaxWireLen_val, bits_4096]

theorem fg_finish_cost_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).finish.cost ≤
      1000 + 1100 * K + 1000 * min K S.N_dh + 1000 * min K S.N_sess_tot +
        200 * (K * min K S.N_dh) + 200 * (min K S.N_dh * min K S.N_dh) +
        50 * (min K S.N_dh * min K S.N_sess_tot) := by
  dsimp only [fgAuthGapDhProg]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  simp only [fg2FinishDsl, fg2ExtractC, fg2FindMapC, fg2LogScanC, fg2RespCandC, fg2InitDh1CandC,
    bindV, letV, caseOptV, findMV, mapMV, foldMV, eCaseOpt, eCaseSum, eFind, eMap,
    natEq, nat2Eq, bytesEmpty, slice32, zero32, stPrin, stSpks, stSess, seSid, sePeerSpk, seEkASk,
    peIkAPk, sbSpkSk, sbSpkPk, fsBase, fsLog, fsResp, fsPows, fg2PaU, fg2PaV, fg2PaDh1,
    Comp.costUB_letC, costUB_bytesTakeK, costUB_bytesDrop, costUB_bytesBeq, costUB_litBytes,
    costUB_queryPrimC, costUB_queryDdh, Ty.wd, costUB_v, Comp.costUB, Expr.costUB,
    PNat.val_ofNat, List.length_nil, List.length_replicate, bits_32, bits_96]
  generalize min K S.N_dh = md
  generalize min K S.N_sess_tot = ms
  ring_nf
  omega

private theorem fgSampleTargetC_costUB_le (S : Setup) {Γ : List (Ty pqSig)} :
    (fgSampleTargetC S (Γ := Γ)).costUB ≤ 100 + 6 * Nat.log 2 S.N_dh := by
  have hbId : bits S.N_id ≤ Nat.log 2 S.N_dh + 1 := bits_le_log2_N_dh_add_one (by unfold Setup.N_dh; omega)
  unfold fgSampleTargetC
  dsimp only
  split_ifs with h0
  · simp only [Comp.costUB, Expr.costUB, bits_0]
    omega
  all_goals
    have hTot : 1 + S.N_send_opk + S.N_send_no_opk ≤ S.N_dh := by
      have : 1 ≤ S.N_id := by omega
      unfold Setup.N_dh Setup.N_send_tot Setup.N_send_opk_tot Setup.N_send_no_opk_tot
      nlinarith
    have := bits_le_log2_N_dh_add_one (S := S) hTot
    have := bits_le_log2_N_dh_add_one (S := S) (m := S.N_send_opk) (by omega)
    have := bits_le_log2_N_dh_add_one (S := S) (m := S.N_send_no_opk) (by omega)
    have := bits_le_log2_N_dh_add_one (S := S) (m := S.N_send_opk + S.N_send_no_opk) (by omega)
    simp only [bindV, natEq, costUB_sampleIndexC, costUB_v, Comp.costUB, Expr.costUB, bits_0, bits_1, bits_2]
    omega

private theorem fgSampleSpkC_costUB_le (S : Setup) {Γ : List (Ty pqSig)} :
    (fgSampleSpkC S (Γ := Γ)).costUB ≤ 20 + 2 * Nat.log 2 S.N_dh := by
  unfold fgSampleSpkC
  split_ifs with h0
  · simp only [Comp.costUB, Expr.costUB]
    omega
  · have hSpkPos : 0 < S.N_id * S.N_recv := by
      unfold Setup.N_spk_tot at h0
      omega
    have hIdPos : 1 ≤ S.N_id := by
      rcases Nat.eq_zero_or_pos S.N_id with hZ | hP
      · simp [hZ] at hSpkPos
      · omega
    have := bits_le_log2_N_dh_add_one (S := S) (m := S.N_id) (by unfold Setup.N_dh; omega)
    have := bits_le_log2_N_dh_add_one (S := S) (m := S.N_recv) (by
      have := Nat.mul_le_mul_right S.N_recv hIdPos; unfold Setup.N_dh Setup.N_spk_tot; omega)
    simp only [bindV, costUB_sampleIndexC, costUB_v, Comp.costUB, Expr.costUB]
    omega

theorem fg_init_cost_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).init.cost ≤ 200 + 8 * Nat.log 2 S.N_dh := by
  dsimp only [fgAuthGapDhProg]
  refine Nat.le_trans (Comp.cost_le_costUB _) ?_
  have := fgSampleTargetC_costUB_le S (Γ := [.prod (B 32) (B 32)])
  have := fgSampleSpkC_costUB_le S (Γ := [targetChoiceTy, .prod (B 32) (B 32)])
  simp only [fg2InitDsl, emptySimE, emptyAuthStE, fsMk, stMk, bindV, costUB_sampleBoolC, costUB_v, Comp.costUB,
    Expr.costUB]
  omega

end CostUBLemmas

section QueryBounds

local macro "gdh_q" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [bindV, letV, caseOptV, caseSumV, findMV, Comp.queries_letC, Comp.sampleBytes32C,
      Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.queryPrimC, Comp.queryPrim,
      gdhPrimW, gdhChalW, gdhWS, primW, Comp.queries, Bool.false_eq_true, ite_true, ite_false,
      Nat.max_self, Nat.mul_zero, Nat.add_zero, $extra,*]
    try omega))

section PrimAndChal
set_option linter.unusedSimpArgs false

@[simp] theorem mkSecretPosC_prim {Δ : List (Ty pqSig)} (z : Expr pqxdhOps Δ (B 32)) :
    (mkSecretPosC z).queries gdhPrimW gdhWS = 1 := by gdh_q [mkSecretPosC]
@[simp] theorem mkPairPosC_prim {Δ : List (Ty pqSig)} (pk1 pk2 : Expr pqxdhOps Δ (B 32)) :
    (mkPairPosC pk1 pk2).queries gdhPrimW gdhWS = 2 := by gdh_q [mkPairPosC]
@[simp] theorem twoSideC_prim {Δ : List (Ty pqSig)} (a : Expr pqxdhOps Δ quadTy) :
    (twoSideC a).queries gdhPrimW gdhWS = 2 := by gdh_q [twoSideC, mkSecretPosC_prim, mkPairPosC_prim]
@[simp] theorem twoSideOptC_prim {Δ : List (Ty pqSig)} (o : Expr pqxdhOps Δ (.opt quadTy)) :
    (twoSideOptC o).queries gdhPrimW gdhWS = 2 := by gdh_q [twoSideOptC, twoSideC_prim]
@[simp] theorem ddhEqC_prim {Δ : List (Ty pqSig)} (p1 p2 : Expr pqxdhOps Δ fgPosTy) :
    (ddhEqC p1 p2).queries gdhPrimW gdhWS = 0 := by gdh_q [ddhEqC, queries_queryDdh_prim]
@[simp] theorem ddhEqOptC_prim {Δ : List (Ty pqSig)} (p1 p2 : Expr pqxdhOps Δ (.opt fgPosTy)) :
    (ddhEqOptC p1 p2).queries gdhPrimW gdhWS = 0 := by gdh_q [ddhEqOptC, ddhEqC_prim]
@[simp] theorem entryMatchesC_prim {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) (e : Var Γ₂ fgPatchEntryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (entryMatchesC (Δ := Δ) k e).queries gdhPrimW gdhWS = 0 := by
  gdh_q [entryMatchesC, ddhEqC_prim, ddhEqOptC_prim]
@[simp] theorem patchC_prim (K : Nat) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (L : Expr pqxdhOps Δ (.list fgPatchEntryTy)) :
    (patchC K k L).queries gdhPrimW gdhWS = 0 := by gdh_q [patchC, entryMatchesC_prim]
@[simp] theorem rootPatchC_prim (K : Nat) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (B 32)) (pos : Expr pqxdhOps Δ fgPosTy) (L : Expr pqxdhOps Δ (.list rootEntryTy)) :
    (rootPatchC K rk pos L).queries gdhPrimW gdhWS = 0 := by gdh_q [rootPatchC, ddhEqC_prim]
@[simp] theorem isAdvPowsC_prim (K : Nat) {Γ Δ : List (Ty pqSig)}
    (pows : Var Γ (.list (.prod (B 32) (B 32)))) [Ext Γ Δ] (pk : Expr pqxdhOps Δ (B 32)) :
    (isAdvPowsC K pows pk).queries primW primWS = 1 := by gdh_q [isAdvPowsC]
@[simp] theorem koskBundleOkPowsC_prim (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) (bu : Var Γ₃ preKeyBundleTy)
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (koskBundleOkPowsC (Δ := Δ) S K st pows bu).queries primW primWS = 3 + 6 * min K S.N_dh := by
  gdh_q [koskBundleOkPowsC, findHonestC_queries, isAdvPowsC_prim, isGameSpkC_queries, isGameOpkC_queries]
@[simp] theorem koskSenderOkPowsC_prim (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (ik : Expr pqxdhOps Δ (B 32)) :
    (koskSenderOkPowsC S K st pows ik).queries primW primWS = 1 + 2 * min K S.N_dh := by
  gdh_q [koskSenderOkPowsC, findHonestC_queries, isAdvPowsC_prim]
@[simp] theorem lookupSpkSkC_prim (S : Setup) (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (st : Var Γ₁ authStateTy) (pows : Var Γ₂ (.list (.prod (B 32) (B 32)))) [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (pk : Expr pqxdhOps Δ (B 32)) :
    (lookupSpkSkC S K st pows pk).queries primW primWS = 1 + min K S.N_dh := by gdh_q [lookupSpkSkC]
@[simp] theorem onBaseF_prim {Γ₁ Δ : List (Ty pqSig)} (sim : Var Γ₁ fgSimTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RS) :
    (onBaseF sim br).queries gdhPrimW gdhWS = (br .vz).queries primW primWS := by
  gdh_q [onBaseF, queries_liftChal_gdhPrimW]
@[simp] theorem fgInitPrinC_prim (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (u : Var Γ₃ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgInitPrinC (Δ := Δ) K pa sim u).queries gdhPrimW gdhWS = 2 := by gdh_q [fgInitPrinC]
@[simp] theorem fgGenSpkC_prim (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgGenSpkC (Δ := Δ) S K pa sim x).queries gdhPrimW gdhWS = 4 := by gdh_q [fgGenSpkC]
@[simp] theorem fgSendC_prim (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgSendC (Δ := Δ) S K opk pa sim x).queries gdhPrimW gdhWS = 24 + 11 * min K S.N_dh := by
  gdh_q [fgSendC, findHonestC_queries, koskBundleOkPowsC_prim, resolveSigPkC_queries, lookupSpkSkC_prim,
    twoSideC_prim, twoSideOptC_prim, patchC_prim, mkSecretPosC_prim, rootPatchC_prim, queries_liftChal_gdhPrimW]
@[simp] theorem fgRecvC_prim (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvC (Δ := Δ) S K opk sim x).queries gdhPrimW gdhWS = 19 + 4 * min K S.N_dh := by
  cases opk <;> gdh_q [fgRecvC, findHonestC_queries, koskSenderOkPowsC_prim, twoSideC_prim,
    twoSideOptC_prim, patchC_prim, rootPatchC_prim, queries_liftChal_gdhPrimW]
@[simp] theorem fgRecvB_prim (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvB (Δ := Δ) S K opk sim x).queries gdhPrimW gdhWS = 19 + 4 * min K S.N_dh := by
  gdh_q [fgRecvB, fgRecvC_prim]
@[simp] theorem fgRoC_prim (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (sec : Var Γ₂ (B 192)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRoC (Δ := Δ) K sim sec).queries gdhPrimW gdhWS = 4 := by
  gdh_q [fgRoC, mkSecretPosC_prim, patchC_prim]
@[simp] theorem fgRoRootC_prim (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRoRootC (Δ := Δ) K sim x).queries gdhPrimW gdhWS = 1 := by
  gdh_q [fgRoRootC, mkSecretPosC_prim, rootPatchC_prim]
@[simp] theorem fgRegisterC_prim {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRegisterC (Δ := Δ) sim sk).queries gdhPrimW gdhWS = 2 := by gdh_q [fgRegisterC]

theorem fg_handle_prim_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).handle.queries gdhPrimW gdhWS ≤ 172 + min K S.N_dh * 30 := by
  dsimp only [fgAuthGapDhProg, authCodec]
  gdh_q [fg2HandleDsl, fg2StepC, fg2InitPrinC, fg2GenSpkC, fg2SendC, fgRecvB_prim, fgRoC_prim,
    fgRoRootC_prim, fgRegisterC_prim, onBaseF_prim, corruptB_queries, genOpkB_queries,
    twoSideC_prim, twoSideOptC_prim, patchC_prim, mkSecretPosC_prim, rootPatchC_prim,
    queries_liftChal_gdhPrimW, findHonestC_queries, koskBundleOkPowsC_prim,
    resolveSigPkC_queries, lookupSpkSkC_prim]

theorem fg_handle_prim_le (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).handle.queries gdhPrimW gdhWS ≤ 172 + S.N_dh * 30 := by
  have := fg_handle_prim_le_clamped S K
  have := Nat.min_le_right K S.N_dh
  omega

theorem fg_finish_prim_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).finish.queries gdhPrimW gdhWS ≤ min K S.N_dh * 4 + min K S.N_sess_tot * 2 := by
  dsimp only [fgAuthGapDhProg]
  simp only [queries_queryDdh_prim, fg2FinishDsl, fg2ExtractC, fg2FindMapC, fg2LogScanC, fg2RespCandC,
    fg2InitDh1CandC, bindV, letV, caseOptV, findMV, mapMV, foldMV, Comp.letC, Comp.queryPrimC, gdhPrimW, Comp.queries]
  repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

theorem fg_finish_prim_le (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).finish.queries gdhPrimW gdhWS ≤ S.N_dh * 4 + S.N_sess_tot * 2 := by
  have := fg_finish_prim_le_clamped S K
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  omega

private theorem fgSample_queries_zero (S : Setup) (w : pqGapDhIface.Tag → ℕ) {Γ : List (Ty pqSig)} :
    (fgSampleTargetC S (Γ := Γ)).queries w gdhWS = 0 ∧ (fgSampleSpkC S (Γ := Γ)).queries w gdhWS = 0 :=
  ⟨by unfold fgSampleTargetC; dsimp only; split_ifs <;> simp [bindV, Comp.sampleIndexC, gdhWS, Comp.queries],
   by unfold fgSampleSpkC; split_ifs <;> simp [bindV, Comp.sampleIndexC, gdhWS, Comp.queries]⟩

theorem fg_init_prim (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).init.queries gdhPrimW gdhWS = 0 := by
  simp [fgAuthGapDhProg, fg2InitDsl, (fgSample_queries_zero S gdhPrimW).1, (fgSample_queries_zero S gdhPrimW).2,
    bindV, Comp.sampleBoolC, gdhWS, Comp.queries]

@[simp] theorem mkSecretPosC_chal {Δ : List (Ty pqSig)} (z : Expr pqxdhOps Δ (B 32)) :
    (mkSecretPosC z).queries gdhChalW gdhWS = 0 := by gdh_q [mkSecretPosC]
@[simp] theorem mkPairPosC_chal {Δ : List (Ty pqSig)} (pk1 pk2 : Expr pqxdhOps Δ (B 32)) :
    (mkPairPosC pk1 pk2).queries gdhChalW gdhWS = 0 := by gdh_q [mkPairPosC]
@[simp] theorem twoSideC_chal {Δ : List (Ty pqSig)} (a : Expr pqxdhOps Δ quadTy) :
    (twoSideC a).queries gdhChalW gdhWS = 0 := by gdh_q [twoSideC, mkSecretPosC_chal, mkPairPosC_chal]
@[simp] theorem twoSideOptC_chal {Δ : List (Ty pqSig)} (o : Expr pqxdhOps Δ (.opt quadTy)) :
    (twoSideOptC o).queries gdhChalW gdhWS = 0 := by gdh_q [twoSideOptC, twoSideC_chal]
@[simp] theorem ddhEqC_chal {Δ : List (Ty pqSig)} (p1 p2 : Expr pqxdhOps Δ fgPosTy) :
    (ddhEqC p1 p2).queries gdhChalW gdhWS = 1 := by gdh_q [ddhEqC, queries_queryDdh_chal]
@[simp] theorem ddhEqOptC_chal {Δ : List (Ty pqSig)} (p1 p2 : Expr pqxdhOps Δ (.opt fgPosTy)) :
    (ddhEqOptC p1 p2).queries gdhChalW gdhWS = 1 := by gdh_q [ddhEqOptC, ddhEqC_chal]
@[simp] theorem entryMatchesC_chal {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) (e : Var Γ₂ fgPatchEntryTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (entryMatchesC (Δ := Δ) k e).queries gdhChalW gdhWS = 4 := by
  gdh_q [entryMatchesC, ddhEqC_chal, ddhEqOptC_chal]
@[simp] theorem patchC_chal (K : Nat) {Γ₁ Δ : List (Ty pqSig)}
    (k : Var Γ₁ patchKeyTy) [Ext Γ₁ Δ] (L : Expr pqxdhOps Δ (.list fgPatchEntryTy)) :
    (patchC K k L).queries gdhChalW gdhWS = 4 * K := by gdh_q [patchC, entryMatchesC_chal]
@[simp] theorem rootPatchC_chal (K : Nat) {Δ : List (Ty pqSig)}
    (rk : Expr pqxdhOps Δ (B 32)) (pos : Expr pqxdhOps Δ fgPosTy) (L : Expr pqxdhOps Δ (.list rootEntryTy)) :
    (rootPatchC K rk pos L).queries gdhChalW gdhWS = K := by
  simp only [rootPatchC, ddhEqC_chal, letV, bindV, caseOptV, findMV, Comp.queries_letC, Comp.sampleBytes32C, gdhWS,
    Comp.queries]
  repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega
@[simp] theorem onBaseF_chal {Γ₁ Δ : List (Ty pqSig)} (sim : Var Γ₁ fgSimTy) [Ext Γ₁ Δ]
    (br : (g : Var (authStateTy :: Δ) authStateTy) → Comp pqxdhOps pqPrimIface (authStateTy :: Δ) RS) :
    (onBaseF sim br).queries gdhChalW gdhWS = 0 := by gdh_q [onBaseF, queries_liftChal_gdhChalW]
@[simp] theorem fgInitPrinC_chal (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (u : Var Γ₃ .nat) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgInitPrinC (Δ := Δ) K pa sim u).queries gdhChalW gdhWS = 0 := by gdh_q [fgInitPrinC]
@[simp] theorem fgGenSpkC_chal (S : Setup) (K : Nat) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ (.prod .nat .nat)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgGenSpkC (Δ := Δ) S K pa sim x).queries gdhChalW gdhWS = 0 := by gdh_q [fgGenSpkC]
@[simp] theorem fgSendC_chal (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Γ₃ Δ : List (Ty pqSig)}
    (pa : Var Γ₁ paramsTy) (sim : Var Γ₂ fgSimTy) (x : Var Γ₃ sendQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] :
    (fgSendC (Δ := Δ) S K opk pa sim x).queries gdhChalW gdhWS = 5 * K := by
  gdh_q [fgSendC, twoSideC_chal, twoSideOptC_chal, patchC_chal, mkSecretPosC_chal, rootPatchC_chal,
    queries_liftChal_gdhChalW]
@[simp] theorem fgRecvC_chal (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvC (Δ := Δ) S K opk sim x).queries gdhChalW gdhWS = 5 * K := by
  cases opk <;> gdh_q [fgRecvC, twoSideC_chal, twoSideOptC_chal, patchC_chal, rootPatchC_chal,
    queries_liftChal_gdhChalW]
@[simp] theorem fgRecvB_chal (S : Setup) (K : Nat) (opk : Bool) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ recvQTy) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRecvB (Δ := Δ) S K opk sim x).queries gdhChalW gdhWS = 5 * K := by gdh_q [fgRecvB, fgRecvC_chal]
@[simp] theorem fgRoC_chal (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (sec : Var Γ₂ (B 192)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRoC (Δ := Δ) K sim sec).queries gdhChalW gdhWS = 4 * K := by
  gdh_q [fgRoC, mkSecretPosC_chal, patchC_chal]
@[simp] theorem fgRoRootC_chal (K : Nat) {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (x : Var Γ₂ (.prod (B 32) (B 32))) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRoRootC (Δ := Δ) K sim x).queries gdhChalW gdhWS = K := by
  gdh_q [fgRoRootC, mkSecretPosC_chal, rootPatchC_chal]
@[simp] theorem fgRegisterC_chal {Γ₁ Γ₂ Δ : List (Ty pqSig)}
    (sim : Var Γ₁ fgSimTy) (sk : Var Γ₂ (B 32)) [Ext Γ₁ Δ] [Ext Γ₂ Δ] :
    (fgRegisterC (Δ := Δ) sim sk).queries gdhChalW gdhWS = 0 := by gdh_q [fgRegisterC]

theorem fg_handle_chal_le (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).handle.queries gdhChalW gdhWS ≤ 5 * K := by
  dsimp only [fgAuthGapDhProg, authCodec]
  gdh_q [fg2HandleDsl, fg2StepC, fg2InitPrinC, fg2GenSpkC, fg2SendC, fgRecvB_chal, fgRoC_chal,
    fgRoRootC_chal, fgRegisterC_chal, onBaseF_chal, twoSideC_chal, twoSideOptC_chal, patchC_chal,
    mkSecretPosC_chal, rootPatchC_chal, queries_liftChal_gdhChalW]

theorem fg_finish_chal_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).finish.queries gdhChalW gdhWS ≤ K + min K S.N_dh + min K S.N_sess_tot := by
  dsimp only [fgAuthGapDhProg]
  simp only [queries_queryDdh_chal, fg2FinishDsl, fg2ExtractC, fg2FindMapC, fg2LogScanC, fg2RespCandC,
    fg2InitDh1CandC, bindV, letV, caseOptV, findMV, mapMV, foldMV, Comp.letC, Comp.queryPrimC, gdhChalW, Comp.queries]
  repeat' first
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_right]
    | simp (discharger := clear *- ; omega) only [Nat.max_eq_left]
  omega

theorem fg_finish_chal_le (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).finish.queries gdhChalW gdhWS ≤ K + S.N_dh + S.N_sess_tot := by
  have := fg_finish_chal_le_clamped S K
  have := Nat.min_le_right K S.N_dh
  have := Nat.min_le_right K S.N_sess_tot
  omega

theorem fg_init_chal (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).init.queries gdhChalW gdhWS = 0 := by
  simp [fgAuthGapDhProg, fg2InitDsl, (fgSample_queries_zero S gdhChalW).1, (fgSample_queries_zero S gdhChalW).2,
    bindV, Comp.sampleBoolC, gdhWS, Comp.queries]

end PrimAndChal

theorem fgAuthGapDhProg_totalPrimQueries_le (S : Setup) (b : QueryBudget) :
    (fgAuthGapDhProg S b.q_total).totalQueries gdhPrimW gdhWS b.q_total ≤ primQueryBudget S b := by
  dsimp only [CostedReduction.totalQueries]
  have hH := fg_handle_prim_le S b.q_total
  have hF := fg_finish_prim_le S b.q_total
  rw [fg_init_prim S b.q_total, Nat.zero_add]
  unfold primQueryBudget
  have := Nat.mul_le_mul_left b.q_total hH
  nlinarith

theorem fgAuthGapDhProg_totalChalQueries_le (S : Setup) (b : QueryBudget) :
    (fgAuthGapDhProg S b.q_total).totalQueries gdhChalW gdhWS b.q_total ≤
      5 * b.q_total ^ 2 + b.q_total + S.N_dh + S.N_sess_tot := by
  dsimp only [CostedReduction.totalQueries]
  have hH := fg_handle_chal_le S b.q_total
  have hF := fg_finish_chal_le S b.q_total
  rw [fg_init_chal S b.q_total, Nat.zero_add, pow_two]
  have : b.q_total * (fgAuthGapDhProg S b.q_total).handle.queries gdhChalW gdhWS ≤ 5 * (b.q_total * b.q_total) := by
    rw [← Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hH
  omega

end QueryBounds

private theorem gdh_liftChal_size {C : ChallengerOracle} {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps pqPrimIface Γ t) : (Comp.liftChal (C := C) c).size = c.size := by
  (induction c <;> simp_all [Comp.liftChal, Comp.size])
  rfl

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem fgAuthGapDhProg_size_le_clamped (S : Setup) (K : Nat) :
    (fgAuthGapDhProg S K).size ≤ 185 * bits K + 20000 := by
  have hT : (fgSampleTargetC S (Γ := [.prod (B 32) (B 32)])).size ≤ 100 := by
    unfold fgSampleTargetC
    dsimp only
    split_ifs <;> (simp only [bindV, natEq, v, Comp.sampleIndexC, Expr.litBool, Expr.litNat,
      Comp.iteC, Comp.size, Expr.size, bits_0, bits_1, bits_2]; omega)
  have hS : (fgSampleSpkC S (Γ := [targetChoiceTy, .prod (B 32) (B 32)])).size ≤ 30 := by
    unfold fgSampleSpkC
    split_ifs <;> (simp only [bindV, v, Comp.sampleIndexC, Expr.noneE, Expr.someE, Comp.size, Expr.size]; omega)
  have hI : (fg2InitDsl S).size ≤ 220 := by
    simp only [fg2InitDsl, emptySimE, emptyAuthStE, fsMk, stMk, Expr.litUnit, Expr.litBool,
      Expr.listNil, v, bindV, Comp.sampleBoolC, Comp.size, Expr.size]; omega
  have hb1 : bits (min K S.N_dh) ≤ bits K := Nat.add_le_add_right (Nat.log_mono_right (Nat.min_le_left _ _)) 1
  have hb2 : bits (min K S.N_sess_tot) ≤ bits K := Nat.add_le_add_right (Nat.log_mono_right (Nat.min_le_left _ _)) 1
  have hF : (fg2FinishDsl S K).size ≤ 25 * bits K + 800 := by
    simp only [fg2FinishDsl, fg2ExtractC, fg2InitDh1CandC, fg2RespCandC, fg2LogScanC, fg2FindMapC,
      fg2PaDh1, fg2PaU, fg2PaV, fsLog, fsBase, fsPows, fsResp, stSpks, stSess, stPrin, sbSpkPk,
      sbSpkSk, sePeerSpk, seSid, seEkASk, peIkAPk, slice32, bytesEmpty, zero32, natEq, nat2Eq,
      Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd, Comp.iteC, Comp.caseOptC,
      Expr.findBounded, Expr.mapBounded, Comp.findBoundedM, Comp.mapBoundedM, Comp.foldBoundedM,
      v, Comp.letC, bindV, letV, caseOptV, findMV, mapMV, foldMV, eCaseOpt, eCaseSum, eFind, eMap,
      Expr.litBytes, Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen, Expr.bytesBeq,
      Comp.queryPrimC, Comp.queryChal, Comp.queryDdh, Comp.size, Expr.size, bits_32, bits_96]
    dsimp only [pqxdhOps, Ops.sum, pqBytesOps, pqU32Ops, Sum.elim]
    omega
  have hH : (fg2HandleDsl S K).size ≤ 156 * bits K + 18600 := by
    have hStep : (fg2StepC (Δ := fgSimTy :: fg2ParamsTy :: fg2GsTy :: [authQueryTy])
        S K (.vz : Var (fg2ParamsTy :: fg2GsTy :: [authQueryTy]) fg2ParamsTy)
        (.vz : Var (fgSimTy :: fg2ParamsTy :: fg2GsTy :: [authQueryTy]) fgSimTy)
        (.vs .vz : Var [fg2GsTy, authQueryTy] authQueryTy)).size ≤ 155 * bits K + 18500 := by
      simp (config := { maxSteps := 1000000 }) only [fg2StepC, fg2InitPrinC, fg2GenSpkC, fg2SendC,
        fgRecvC, fgRecvB, fgRoC, fgRoRootC, fgRegisterC, onBaseF,
        isAdvPowsC, koskBundleOkPowsC, koskSenderOkPowsC, lookupSpkSkC,
        mkSecretPosC, mkPairPosC, twoSideC, twoSideOptC, ddhEqC, ddhEqOptC, entryMatchesC,
        patchC, rootPatchC, sendGuardE, fsBase, fsL, fsRootL, fsRaw, fsLog, fsResp, fsPows, fsMk, fsUpd,
        fg2PaU, fg2PaV, fg2PaDh1, fg2PaTI, fg2PaSendOpk, fg2PaSendIdx, fg2PaTS,
        feP1, feP2, feP3, feP4, feSs, feDk, pkP1, pkP2, pkP3, pkP4, pkSs, reRk, rePos, reRk1, reCk,
        q4, bytesEmpty, slice32, zero32, emptySimE, corruptB, genOpkB,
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
        aDrKey, aRootKdf, rs, firstMsgADE, bytes2Eq, emptyAuthStE,
        isSomeE, getDBytes, optFst, optSnd, dhOptNZ, guardE, kyberCheckE,
        natEq, nat2Eq, nat3Eq, optBytesEq, optU32Eq, sidEq, kyberEq, nonZero32, buildSecretsE, eLet2,
        Expr.litUnit, Expr.litBool, Expr.litNat, Expr.noneE, Expr.someE, Expr.boolNot, Expr.boolAnd,
        Expr.boolOr, Expr.listNil, Expr.listCons, Expr.findBounded, Expr.anyBounded, Expr.mapBounded,
        Comp.iteC, Comp.caseOptC, Comp.caseSumC, Comp.findBoundedM, Comp.anyBoundedM, Comp.mapBoundedM,
        Comp.foldBoundedM, gdh_liftChal_size, v, Comp.letC, bindV, letV,
        caseOptV, caseSumV, findMV, anyMV, mapMV, foldMV, eLet, eCaseOpt, eCaseSum, eFind, eAny, eMap,
        Expr.litBytes, Expr.bytesAppend, Expr.bytesCons, Expr.bytesWiden,
        Expr.bytesTakeK, Expr.bytesDrop, Expr.bytesLen, Expr.bytesBeq, Expr.bytesVarint,
        Expr.u32OfNat, Expr.u32Beq, Comp.sampleBool, Comp.sampleBytes32, Comp.sampleRandom64,
        Comp.sampleDrKey96, Comp.sampleIndex, Comp.queryPrim, Comp.sampleBoolC, Comp.sampleBytes32C,
        Comp.sampleRandom64C, Comp.sampleDrKey96C, Comp.sampleIndexC, Comp.queryPrimC,
        Comp.queryChal, Comp.queryDdh, encEC, encKEM, Comp.size, Expr.size,
        bits_0, bits_1, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.not_true, Bool.not_false]
      dsimp only [pqxdhOps, Ops.sum, pqBytesOps, pqU32Ops, Sum.elim]
      omega
    simp only [fg2HandleDsl, fg2PaDh1, fg2PaTI, fsBase, stPrin, peCorrupted, aNone, natEq,
      Expr.litUnit, Expr.litBool, Expr.boolAnd, Comp.iteC, Expr.findBounded,
      v, Comp.letC, bindV, letV, eCaseOpt, eFind, Comp.size, Expr.size]; omega
  change (fg2InitDsl S).size + (fg2HandleDsl S K).size + (fg2FinishDsl S K).size ≤ _
  omega

end SignalPqxdh.Security.ReductionDsl.AuthHs
