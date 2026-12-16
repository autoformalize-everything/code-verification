/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Size
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost

/-!
# Static Size Bound for the Hoisted One-Key `KemShCr` Reduction (E8 lane A2)

Proves `shcrKeyInd1KeyKindAtomicProgH_size_le`: the hoisted kind-split one-key two-stage `KemShCr`
reduction `shcrKeyInd1KeyKindAtomicProgH` fits the
`reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)` size envelope.
-/

namespace Computational.Proofs.WordRAM.Form1.KeyIndShcrHSize

public section

set_option autoImplicit false

open OracleSpec
open _root_.SignalPqxdh (Setup QueryBudget)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.ReductionDsl (Ty Expr Comp Iface pqAtomicSig pqAtomicOps pqPrimIface pqKeyIndCodec
  B PB drKeyT bits reductionSizeBudget)
open _root_.Computational.Proofs.SignalPqxdh.AtomicLift (tlPrimKeyInd tlPrimKeyInd_sizeLe embedTy
  finSidToNatExpr exprRename_size compRename_size mapExpr compLitSize exprLitSize pqOpLitSize
  mapComp_size_le)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (aop
  avlEmptyE avlHeightCap avlSearchResTy dfltB192E dfltDrKeyE)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
  (samplePbytes32C_size_eq avlSearchB192C_size_le avlInsertAtPathC_size_le)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  initQTy shcrStTy pauseTy SCS letV bindV caseOptV caseSumV findMV anyMV v
  eLet eLet2 eCaseOpt eCaseSum eFind eAny eMap
  stSecb stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stMk stUpd
  peSecIKA0 peIkAPk peSecIKAsign peIkSignPk peCorrupted peMk peUpd
  sbSpkSk sbSpkPk sbSpkSig sbPqspkSk sbPqspkPk sbPqspkSig sbRevealed sbMk sbUpd
  oeOpkSk oeOpkPk oeConsumed oeMk oeUpd
  seSid seHonestPeer sePeerIk sePeerSpk sePeerOpk sePeerPqspk seSpkHon seOpkHon sePqspkHon
  seEkASk seFresh seDrReal seDrRand seHdr seTested seRevealed seMk seUpd
  reSid reRespIk reSpk reOpk rePqspk reHdr reSenderHonest reDrReal reDrRand reTested reRevealed
  reMk reUpd
  buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig buMk
  hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt hdMk
  rNone rInitPrin rPk rCorr rBundle rHdr rInitUnfresh rAccFresh rDrKey rSpkSk rs
  scBase scTB scTPk scTSk scCnt scIR scRR scSIdx scChosen scMk scUpd
  emptyStE initGuardE initSidE shcrFinE isNoneRespE isSomeE getDBytes optFst optSnd orE
  natEq nat2Eq nat3Eq optBytesEq optU32Eq sidEq kyberEq kyberCheckE buildSecretsE guardE nonZero32
  qK qJ qO qHdr qKJO aiIkSk aiSpkSk aiOpkSk aiPqSk aiReplay aiHdr
  litB catB consB widenB lenB eqB u32OfNat eqU32 encEC encKEM
  sBool sBytes32 sRandom64 sDrKey96 sIndex
  qX25519 qX25519Base qIsCanonical qPow8 qSigPkGen qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps qHkdfDerive96
  findHonestC isAdvRegC isGameSpkC isGameOpkC koskBundleOkC koskSenderOkC resolveSigPkC
  honestPeerC checkProvC partnerC recordRespC acceptKeysC preCheckC checkSigsC tryPauseC
  shcrExtractC onBase initPrin1KeyB corruptB genSpkB genOpkB testB revealB revealDhB registerB
  revealSpkB bundleP8C findHonestHC isGameSpkHC isGameOpkHC resolveSigPkHC honestPeerHC
  checkProvHC partnerHC recordRespHC bits_0 bits_1 bits_32 bits_le_add_one)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndCoreFuels keyIndSentinel keyIndSentinel_le roAvlTy roListAtomicTy shcrKindStTy
  emptyRoAvlE roShadowQueryC shcrGetRoE shcrSetRoRespC initFinishPreRoC initFinishPostRoC
  shcrInitMidTy shcrAccMidTy coreAcceptPreRoC shcrResumePreRoC
  shcrInitPrin1KeyLeg shcrCorruptLeg shcrActiveGenSpkLeg shcrGenOpkLeg shcrTestLeg
  shcrRevDhLeg shcrRevSessLeg shcrRegKeyLeg shcrRevSpkLeg shcrChDoneLeg shcrExtractLeg
  atomicRNoneE finPairToNatE finTripleToNatE initPayToNatE accPayToNatE dispatchKeyIndQ
  runAt2 runAt3 runAt4 runAt5 runAt6 shcrRoListAtomicE shcrLiftLegArmK shcrRoArmK
  shcrKindChDoneC shcrKindFinishC)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  shcr1KeyKindBaseInit shcr1KeyKindInitC)
open _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH (
  koskBundleOkHC preCheckHC checkSigsHC tryPauseHC shcrInitiatePreRoCH initFinishPostRoCH
  shcrInitiatePostRoCH shcrResumePostRoCH koskSenderOkHC coreAcceptPreRoCH shcrAcceptPreRoCH
  shcrAcceptPostRoCH shcrInitArmPostKH shcrInitArmPreKH shcrAccArmPostKH shcrKindHandlePostCH
  shcrKindHandlePreCH shcrKindResumeCH)
open _root_.Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  shcrKeyInd1KeyKindAtomicProgH)

private theorem bits_fuels_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b
    bits (keyIndSentinel S b) ≤ bits (stepCostBudget S b) ∧
    bits f.M_on ≤ bits (stepCostBudget S b) ∧
    bits (min f.M_on S.N_dh) ≤ bits (stepCostBudget S b) ∧
    bits (min f.M_on S.N_sess_tot) ≤ bits (stepCostBudget S b) ∧
    bits (avlHeightCap f.roCap) ≤ bits (stepCostBudget S b) := by
  intro f
  have hBud : 6 * b.q_total + 4 ≤ stepCostBudget S b := by
    have h0 : 6 * b.q_total + 4 ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) := by nlinarith
    have := _root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b
    omega
  have hSent : keyIndSentinel S b ≤ stepCostBudget S b :=
    Nat.le_trans (keyIndSentinel_le S b) (by omega)
  have hMon : f.M_on ≤ b.q_total := Nat.min_le_right _ _
  have hMoff : f.M_off ≤ b.q_total := Nat.min_le_right _ _
  have hHCap : avlHeightCap f.roCap ≤ stepCostBudget S b := by
    have hCap : f.roCap ≤ 3 * b.q_total + 1 := by
      dsimp [f, keyIndCoreFuels] at hMon hMoff ⊢; omega
    have hb := bits_le_add_one f.roCap; dsimp [avlHeightCap]; omega
  exact ⟨_root_.ReductionDsl.bits_mono hSent,
    _root_.ReductionDsl.bits_mono (Nat.le_trans hMon (by omega)),
    _root_.ReductionDsl.bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega))),
    _root_.ReductionDsl.bits_mono (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans hMon (by omega))),
    _root_.ReductionDsl.bits_mono hHCap⟩

private theorem roShadowQueryC_size_le (cap : ℕ) {Γ : List (Ty pqAtomicSig)}
    (roListE : Expr pqAtomicOps Γ roListAtomicTy) (tblE : Expr pqAtomicOps Γ roAvlTy)
    (secE : Expr pqAtomicOps Γ (PB 192)) :
    (roShadowQueryC tlPrimKeyInd cap roListE tblE secE).size ≤
      1800 + 2 * bits (avlHeightCap cap) + roListE.size + tblE.size + 2 * secE.size := by
  let P0 := Ty.prod roListAtomicTy (.prod roAvlTy (.prod (PB 192) (B 192)))
  let A0 := avlSearchResTy (drKeyT (ℓ := 0) (Pt := Empty))
  have hs1 := samplePbytes32C_size_eq (I := pqPrimIface) rfl (Γ := A0 :: P0 :: Γ)
  have hs2 := samplePbytes32C_size_eq (I := pqPrimIface) rfl (Γ := PB 32 :: A0 :: P0 :: Γ)
  have hs3 := samplePbytes32C_size_eq (I := pqPrimIface) rfl (Γ := PB 32 :: PB 32 :: A0 :: P0 :: Γ)
  have hSrch := avlSearchB192C_size_le (I := pqPrimIface) cap (Γ := P0 :: Γ)
    (V := drKeyT (ℓ := 0) (Pt := Empty)) (.fst (.snd .v0)) (.snd (.snd (.snd .v0)))
  have hIns := avlInsertAtPathC_size_le (I := pqPrimIface) cap
    (Γ := drKeyT (ℓ := 0) (Pt := Empty) :: A0 :: P0 :: Γ)
    (.fst (.snd .v2)) (.snd .v1) (.snd (.snd (.snd .v2))) .v0
  simp only [roShadowQueryC,
    _root_.Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.sampleDrKey96AtomicC,
    aop, Comp.size, Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.opSize] at hSrch hIns ⊢
  omega

private theorem dispatchKeyIndQ_size_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (S : Setup) {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14} :
    (dispatchKeyIndQ (I := I) (R := R) S qE
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14).size ≤
      qE.size + a1.size + a2.size + a3.size + a4.size + a5.size + a6.size + a7.size +
        a8.size + a9.size + a10.size + a11.size + a12.size + a13.size + a14.size + 30 := by
  dsimp only [dispatchKeyIndQ]; simp only [Comp.size, compRename_size, Expr.v0, Expr.size]; omega

private theorem shcrRoListAtomicE_size_le {Γ : List (Ty pqAtomicSig)}
    (sE : Expr pqAtomicOps Γ (embedTy shcrStTy)) : (shcrRoListAtomicE sE).size ≤ sE.size + 25 := by
  simp only [shcrRoListAtomicE, shcrGetRoE, scBase, stRo, mapExpr, exprRename_size, Expr.size]
  omega

private theorem shcrLiftLegArmK_size_le (S : Setup) {A : Ty pqAtomicSig} {P : Ty pqSig}
    (payE : Expr pqAtomicOps [A, shcrKindStTy, (pqKeyIndCodec S).Q] (embedTy P))
    (leg : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface [shcrStTy, P] SCS) :
    (shcrLiftLegArmK S payE leg).size ≤ 10 * leg.size + compLitSize leg + payE.size + 20 := by
  have hM := mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe leg
  simp only [shcrLiftLegArmK, runAt2, Comp.size, exprRename_size, compRename_size,
    Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem shcrRoArmK_size_le (S : Setup) (capRo : ℕ) :
    (shcrRoArmK S capRo).size ≤ 4500 + 2 * bits (avlHeightCap capRo) := by
  have hRo := roShadowQueryC_size_le capRo (Γ := [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q])
    (shcrRoListAtomicE (.fst .v1)) (.snd .v1) .v0
  have hRL := shcrRoListAtomicE_size_le
    (Γ := [PB 192, shcrKindStTy, (pqKeyIndCodec S).Q]) (.fst .v1)
  have hSet := mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe shcrSetRoRespC
  have hSetSz : 10 * shcrSetRoRespC.size + compLitSize shcrSetRoRespC ≤ 2500 := by
    simp only [shcrSetRoRespC, scBase, scUpd, stUpd, stSecb, stPrin, stSpks, stOpks, stSess,
      stResps, stUsedO, stUsedN, stKyb, stAdv, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx,
      scChosen, scMk, stMk, rDrKey, v, Comp.size, Expr.size, compLitSize, exprLitSize]
    omega
  simp only [shcrRoArmK, runAt3, Comp.size, exprRename_size, compRename_size,
    Expr.size, Expr.v0, Expr.v1, Expr.v2] at hRo hRL ⊢
  omega

private theorem shcr1KeyKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (shcr1KeyKindInitC S b).size ≤ 1200 + 10 * bits (stepCostBudget S b) := by
  have hM := mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe (shcr1KeyKindBaseInit S b)
  have hSent := (bits_fuels_le_stepCostBudget S b).1
  have hBase : 10 * (shcr1KeyKindBaseInit S b).size + compLitSize (shcr1KeyKindBaseInit S b) ≤
      1100 + 10 * bits (keyIndSentinel S b) := by
    dsimp only [shcr1KeyKindBaseInit]
    split <;> {
      simp only [emptyStE, stMk, scMk, bindV, v, sBool, sIndex, Comp.size, Expr.size,
        compLitSize, exprLitSize, _root_.SignalPqxdh.LegacyCosted.pqxdhOps,
        _root_.SignalPqxdh.LegacyCosted.pqBytesOps, _root_.SignalPqxdh.LegacyCosted.pqU32Ops,
        _root_.ReductionDsl.Ops.sum, bits_0, Nat.add_zero]
      omega }
  have hEmp : (emptyRoAvlE
      (Γ := [embedTy (.prod .unit shcrStTy), .prod (PB 1568) (PB 3168)])).size ≤ 60 := by
    simp [emptyRoAvlE, avlEmptyE, dfltB192E, dfltDrKeyE, aop, Expr.size, bits_0,
      pqAtomicOps, _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.opSize]
  simp only [shcr1KeyKindInitC, Comp.size, Expr.size]; omega

local macro "shcr_size_simp" : tactic => `(tactic| (
  have hF_len : _root_.SignalPqxdh.F_X25519.length = 32 := rfl;
  simp (config := { maxSteps := 2000000 }) only [
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.freshE,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.rDh,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.dhOptNZ,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.rrCt,
    scBase, scTB, scTPk, scTSk, scCnt, scIR, scRR, scSIdx, scChosen, scMk, scUpd,
    stSecb, stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv,
    stMk, stUpd, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
    sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk, sbUpd,
    oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd,
    seSid, seHonestPeer, sePeerIk, sePeerSpk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon,
    sePqspkHon, seEkASk, seFresh, seDrReal, seDrRand, seHdr, seTested, seRevealed, seMk, seUpd,
    reSid, reRespIk, reSpk, reOpk, rePqspk, reHdr, reSenderHonest, reDrReal, reDrRand,
    reTested, reRevealed, reMk, reUpd,
    buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
    hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk,
    rNone, rInitPrin, rPk, rCorr, rBundle, rHdr, rInitUnfresh, rAccFresh, rDrKey, rSpkSk, rs,
    initGuardE, initSidE, shcrFinE, isNoneRespE, isSomeE, getDBytes, optFst, optSnd, orE,
    natEq, nat2Eq, nat3Eq, optBytesEq, optU32Eq, sidEq, kyberEq, kyberCheckE,
    buildSecretsE, guardE, nonZero32, qK, qJ, qO, qHdr, qKJO,
    aiIkSk, aiSpkSk, aiOpkSk, aiPqSk, aiReplay, aiHdr,
    letV, bindV, caseOptV, caseSumV, findMV, anyMV, eLet, eLet2, eCaseOpt, eCaseSum,
    eFind, eAny, eMap, v, litB, catB, consB, widenB, lenB, eqB, u32OfNat, eqU32, encEC, encKEM,
    sBool, sBytes32, sRandom64, sDrKey96, sIndex, qX25519, qX25519Base, qIsCanonical, qPow8,
    qSigPkGen, qSigSign, qSigVerify, qKemKeyGen, qKemEncaps, qKemDecaps, qHkdfDerive96,
    hF_len, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    ↓reduceIte, Bool.not_true, Bool.false_eq_true];
  simp only [Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize,
    _root_.SignalPqxdh.LegacyCosted.pqxdhOps, _root_.SignalPqxdh.LegacyCosted.pqBytesOps,
    _root_.SignalPqxdh.LegacyCosted.pqU32Ops, _root_.ReductionDsl.Ops.sum,
    Sum.elim_inl, Sum.elim_inr, _root_.SignalPqxdh.TAG_EC_DJB, _root_.SignalPqxdh.TAG_KYBER_1024,
    hF_len, bits_0, bits_1, bits_32,
    List.length_nil, List.length_cons, List.length_replicate, Nat.add_zero, Nat.zero_add]))

set_option linter.unusedSimpArgs false in
private theorem shcrNonSessionLegs_size_le (S : Setup) (K : ℕ) :
    let bK := bits K; let bD := bits (min K S.N_dh)
    10 * (shcrInitPrin1KeyLeg K).size + compLitSize (shcrInitPrin1KeyLeg K) ≤ 3500 + 30 * bK ∧
    10 * (shcrCorruptLeg K).size + compLitSize (shcrCorruptLeg K) ≤ 4000 + 40 * bK ∧
    10 * (shcrActiveGenSpkLeg S K).size + compLitSize (shcrActiveGenSpkLeg S K) ≤ 18000 + 100 * bK ∧
    10 * (shcrGenOpkLeg K).size + compLitSize (shcrGenOpkLeg K) ≤ 4500 + 40 * bK ∧
    10 * (shcrTestLeg K).size + compLitSize (shcrTestLeg K) ≤ 16000 + 100 * bK ∧
    10 * (shcrRevDhLeg K).size + compLitSize (shcrRevDhLeg K) ≤ 4000 + 30 * bK ∧
    10 * (shcrRevSessLeg K).size + compLitSize (shcrRevSessLeg K) ≤ 13000 + 90 * bK ∧
    10 * shcrRegKeyLeg.size + compLitSize shcrRegKeyLeg ≤ 4000 ∧
    10 * (shcrRevSpkLeg K).size + compLitSize (shcrRevSpkLeg K) ≤ 4500 + 40 * bK + 20 * bD := by
  intro bK bD; have hMin : K.min S.N_dh = min K S.N_dh := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    simp only [shcrInitPrin1KeyLeg, shcrCorruptLeg, shcrActiveGenSpkLeg, shcrGenOpkLeg,
      shcrTestLeg, shcrRevDhLeg, shcrRevSessLeg, shcrRegKeyLeg, shcrRevSpkLeg, onBase,
      initPrin1KeyB, corruptB, genSpkB, genOpkB, testB, revealDhB, revealB, registerB,
      revealSpkB, hMin]
    shcr_size_simp; (try dsimp only [bK, bD]); omega }

set_option linter.unusedSimpArgs false in
private theorem shcrInitStagesH_size_le (S : Setup) (K : ℕ) :
    let bK := bits K; let bD := bits (min K S.N_dh); let bS := bits (min K S.N_sess_tot)
    (∀ opk, 10 * (shcrInitiatePreRoCH S K opk).size +
      compLitSize (shcrInitiatePreRoCH S K opk) ≤ 18000 + 100 * bK + 40 * bD) ∧
    10 * (shcrInitiatePostRoCH S K).size + compLitSize (shcrInitiatePostRoCH S K) ≤
      18000 + 100 * bK + 50 * bD + 20 * bS ∧
    (∀ opk, 10 * (tryPauseHC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
      (Δ := [shcrStTy, initQTy]) .zero .zero).size +
      compLitSize (tryPauseHC S K opk (Γ₁ := [shcrStTy, initQTy]) (Γ₂ := [initQTy])
        (Δ := [shcrStTy, initQTy]) .zero .zero) ≤ 15000 + 100 * bK + 40 * bD) := by
  intro bK bD bS
  have hMin1 : K.min S.N_dh = min K S.N_dh := rfl
  have hMin2 : K.min S.N_sess_tot = min K S.N_sess_tot := rfl
  refine ⟨fun opk => ?_, ?_, fun opk => ?_⟩
  all_goals try cases opk
  all_goals {
    simp only [shcrInitiatePreRoCH, initFinishPreRoC, shcrInitiatePostRoCH,
      initFinishPostRoCH, tryPauseHC, preCheckC, checkSigsC, findHonestC, isAdvRegC, isGameSpkC,
      isGameOpkC, koskBundleOkC, resolveSigPkC, honestPeerC, checkProvC, partnerC, recordRespC,
      preCheckHC, checkSigsHC, koskBundleOkHC, bundleP8C, findHonestHC, isGameSpkHC, isGameOpkHC,
      resolveSigPkHC, honestPeerHC, checkProvHC, partnerHC, recordRespHC, hMin1, hMin2]
    shcr_size_simp; (try dsimp only [bK, bD, bS]); omega }

set_option linter.unusedSimpArgs false in
private theorem shcrAcceptStagesH_size_le (S : Setup) (K : ℕ) :
    let bK := bits K; let bD := bits (min K S.N_dh)
    (∀ opk, 10 * (shcrAcceptPreRoCH S K opk).size +
      compLitSize (shcrAcceptPreRoCH S K opk) ≤ 27000 + 110 * bK + 40 * bD) ∧
    (∀ opk, 10 * (shcrAcceptPostRoCH S K opk).size +
      compLitSize (shcrAcceptPostRoCH S K opk) ≤ 20000 + 80 * bK + 40 * bD) := by
  intro bK bD
  have hMin1 : K.min S.N_dh = min K S.N_dh := rfl
  refine ⟨fun opk => ?_, fun opk => ?_⟩
  all_goals cases opk
  all_goals {
    simp only [shcrAcceptPreRoCH, coreAcceptPreRoC, coreAcceptPreRoCH, shcrAcceptPostRoCH,
      findHonestC, isAdvRegC, isGameSpkC, isGameOpkC, koskSenderOkC, resolveSigPkC, honestPeerC,
      checkProvC, partnerC, recordRespC, koskSenderOkHC, findHonestHC, isGameSpkHC, isGameOpkHC,
      resolveSigPkHC, honestPeerHC, checkProvHC, partnerHC, recordRespHC, acceptKeysC, hMin1]
    shcr_size_simp; (try dsimp only [bK, bD]); omega }

set_option linter.unusedSimpArgs false in
private theorem shcrMiscStagesH_size_le (S : Setup) (K : ℕ) :
    let bK := bits K; let bD := bits (min K S.N_dh); let bS := bits (min K S.N_sess_tot)
    10 * shcrChDoneLeg.size + compLitSize shcrChDoneLeg ≤ 600 ∧
    10 * shcrResumePreRoC.size + compLitSize shcrResumePreRoC ≤ 6000 ∧
    10 * (shcrResumePostRoCH S K).size + compLitSize (shcrResumePostRoCH S K) ≤
      20000 + 100 * bK + 50 * bD + 20 * bS ∧
    10 * (shcrExtractLeg K).size + compLitSize (shcrExtractLeg K) ≤ 12000 + 70 * bK := by
  intro bK bD bS
  have hMin1 : K.min S.N_dh = min K S.N_dh := rfl
  have hMin2 : K.min S.N_sess_tot = min K S.N_sess_tot := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals {
    simp only [shcrChDoneLeg, shcrResumePreRoC, shcrResumePostRoCH, initFinishPreRoC,
      initFinishPostRoCH, shcrExtractLeg, shcrExtractC, preCheckC, checkSigsC, findHonestC,
      isAdvRegC, isGameSpkC, isGameOpkC, koskBundleOkC, koskSenderOkC, resolveSigPkC, honestPeerC,
      checkProvC, partnerC, recordRespC, preCheckHC, checkSigsHC, koskBundleOkHC, koskSenderOkHC,
      bundleP8C, findHonestHC, isGameSpkHC, isGameOpkHC, resolveSigPkHC, honestPeerHC, checkProvHC,
      partnerHC, recordRespHC, hMin1, hMin2]
    shcr_size_simp; (try dsimp only [bK, bD, bS]); omega }

private theorem shcrSessionArmsKH_size_le (S : Setup) (b : QueryBudget) :
    let f := keyIndCoreFuels S b; let bs := bits (stepCostBudget S b)
    (∀ N_s opk, (shcrInitArmPostKH S f.M_on f.roCap N_s opk).size ≤ 39000 + 320 * bs) ∧
    (∀ N_s opk, (shcrInitArmPreKH S f.M_on f.roCap N_s opk).size ≤ 55000 + 460 * bs) ∧
    (∀ N_o opk, (shcrAccArmPostKH S f.M_on f.roCap N_o opk).size ≤ 50000 + 280 * bs) := by
  intro f bs
  obtain ⟨_, hbK, hbD, hbS, hbA⟩ := bits_fuels_le_stepCostBudget S b
  obtain ⟨hIPre, hIPost, hTp⟩ := shcrInitStagesH_size_le S f.M_on
  obtain ⟨hAPre, hAPost⟩ := shcrAcceptStagesH_size_le S f.M_on
  have hInitBoth : ∀ N_s opk,
      (shcrInitArmPostKH S f.M_on f.roCap N_s opk).size ≤ 39000 + 320 * bs ∧
      (shcrInitArmPreKH S f.M_on f.roCap N_s opk).size ≤ 55000 + 460 * bs := by
    intro N_s opk
    have hM := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) (hTp opk)
    have hM1 := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) (hIPre opk)
    have hM2 := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) hIPost
    let Γi : List (Ty pqAtomicSig) := embedTy shcrInitMidTy :: embedTy (.sum SCS shcrInitMidTy) ::
      .prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))) ::
      shcrKindStTy :: (pqKeyIndCodec S).Q :: []
    have hRo := roShadowQueryC_size_le f.roCap (Γ := Γi)
      (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
    have hRL := shcrRoListAtomicE_size_le (Γ := Γi) (.fst .v3)
    constructor
    · simp only [shcrInitArmPostKH, initPayToNatE, aop, pqAtomicOps,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.opSize,
        runAt2, runAt4, exprRename_size, compRename_size, Comp.size, Expr.size,
        Expr.v0, Expr.v1, Expr.v3, Expr.v4] at hRo hRL ⊢
      dsimp only [f, bs, Γi] at hbK hbD hbS hbA hM1 hM2 hRo hRL ⊢; omega
    · simp only [shcrInitArmPreKH, shcrInitArmPostKH, initPayToNatE, aop, pqAtomicOps,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.opSize,
        runAt2, runAt4, exprRename_size, compRename_size, Comp.size, Expr.size,
        Expr.v0, Expr.v1, Expr.v3, Expr.v4] at hRo hRL ⊢
      dsimp only [f, bs, Γi] at hbK hbD hbS hbA hM hM1 hM2 hRo hRL ⊢; omega
  refine ⟨fun N_s opk => (hInitBoth N_s opk).1, fun N_s opk => (hInitBoth N_s opk).2,
    fun N_o opk => ?_⟩
  have hM1 := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) (hAPre opk)
  have hM2 := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) (hAPost opk)
  let Γa : List (Ty pqAtomicSig) := embedTy shcrAccMidTy :: embedTy (.opt shcrAccMidTy) ::
    .prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
      (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))) ::
    shcrKindStTy :: (pqKeyIndCodec S).Q :: []
  have hRo := roShadowQueryC_size_le f.roCap (Γ := Γa)
    (shcrRoListAtomicE (.fst .v3)) (.snd .v3) (.fst .v0)
  have hRL := shcrRoListAtomicE_size_le (Γ := Γa) (.fst .v3)
  simp only [shcrAccArmPostKH, accPayToNatE, atomicRNoneE, aop, pqAtomicOps,
    _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.opSize,
    runAt2, runAt5, exprRename_size, compRename_size, Comp.size, Expr.size,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hRo hRL ⊢
  dsimp only [f, bs, Γa] at hbK hbD hbS hbA hM1 hM2 hRo hRL ⊢; omega

/-- Static size bound for the hoisted `shcrKeyInd1KeyKindAtomicProgH`. -/
theorem shcrKeyInd1KeyKindAtomicProgH_size_le (S : Setup) (b : QueryBudget) :
    (shcrKeyInd1KeyKindAtomicProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let f := keyIndCoreFuels S b; let bs := bits (stepCostBudget S b)
  obtain ⟨_, hbK, hbD, hbS, hbA⟩ := bits_fuels_le_stepCostBudget S b
  obtain ⟨hNS1, hNS2, hNS3, hNS4, hNS5, hNS6, hNS7, hNS8, hNS9⟩ :=
    shcrNonSessionLegs_size_le S f.M_on
  obtain ⟨hIPostA, hIPreA, hAccA⟩ := shcrSessionArmsKH_size_le S b
  obtain ⟨hDoneL, hResPreL, hResPostL, hExtL⟩ := shcrMiscStagesH_size_le S f.M_on
  let a1 := shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)
  let a2 := shcrLiftLegArmK S (P := .nat) (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)
  let a3 := shcrLiftLegArmK S (P := .prod .nat .nat)
    (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)
  let a4 := shcrLiftLegArmK S (P := .prod .nat (.prod .nat .nat))
    (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)
  let a9 := shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
    (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)
  let a11 := shcrLiftLegArmK S (A := .unit) (P := .unit) .unit (shcrRevDhLeg f.M_on)
  let a12 := shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
    (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)
  let a13 := shcrLiftLegArmK S (P := _root_.SignalPqxdh.LegacyCosted.B 32) .v0 shcrRegKeyLeg
  let a14 := shcrLiftLegArmK S (P := .prod .nat .nat)
    (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on)
  have hNS_sum : a1.size + a2.size + a3.size + a4.size + a9.size + a11.size + a12.size +
      a13.size + a14.size ≤ 73000 + 500 * bs := by
    have hs : (finSidToNatExpr S (.v0 : Expr pqAtomicOps
        (_root_.ReductionDsl.sidT (ℓ := 0) (Pt := Empty) S ::
          [shcrKindStTy, (pqKeyIndCodec S).Q]) _)).size ≤ 60 := by
      simp [finSidToNatExpr, _root_.Computational.Proofs.SignalPqxdh.AtomicLift.aop, pqAtomicOps,
        _root_.ReductionDsl.atomicPureOps, _root_.ReductionDsl.AtomicPureOp.opSize,
        Expr.size, Expr.v0]
    have hp1 : (aop (.finVal S.N_id) (.v0 : Expr pqAtomicOps
        [.base (.fin S.N_id), shcrKindStTy, (pqKeyIndCodec S).Q] _)).size ≤ 10 := by
      simp [pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
        _root_.ReductionDsl.AtomicPureOp.opSize, Expr.size, Expr.v0]
    have hp2 : (finPairToNatE S.N_id S.N_recv (.v0 : Expr pqAtomicOps
        [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)),
          shcrKindStTy, (pqKeyIndCodec S).Q] _)).size ≤ 20 := by
      simp [finPairToNatE, aop, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
        _root_.ReductionDsl.AtomicPureOp.opSize, Expr.size, Expr.v0]
    have hp3 : (finTripleToNatE S.N_id S.N_recv S.N_opk (.v0 : Expr pqAtomicOps
        [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
          shcrKindStTy, (pqKeyIndCodec S).Q] _)).size ≤ 30 := by
      simp [finTripleToNatE, aop, pqAtomicOps, _root_.ReductionDsl.atomicPureOps,
        _root_.ReductionDsl.AtomicPureOp.opSize, Expr.size, Expr.v0]
    have hpu : (.unit : Expr pqAtomicOps [.unit, shcrKindStTy, (pqKeyIndCodec S).Q] .unit).size =
      1 := rfl
    have hpv : (.v0 : Expr pqAtomicOps [PB 32, shcrKindStTy, (pqKeyIndCodec S).Q] (PB 32)).size =
      1 := rfl
    have l1 := shcrLiftLegArmK_size_le S (P := .nat)
      (aop (.finVal S.N_id) .v0) (shcrInitPrin1KeyLeg f.M_on)
    have l2 := shcrLiftLegArmK_size_le S (P := .nat)
      (aop (.finVal S.N_id) .v0) (shcrCorruptLeg f.M_on)
    have l3 := shcrLiftLegArmK_size_le S (P := .prod .nat .nat)
      (finPairToNatE S.N_id S.N_recv .v0) (shcrActiveGenSpkLeg S f.M_on)
    have l4 := shcrLiftLegArmK_size_le S (P := .prod .nat (.prod .nat .nat))
      (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) (shcrGenOpkLeg f.M_on)
    have l5 := shcrLiftLegArmK_size_le S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrTestLeg f.M_on)
    have l6 := shcrLiftLegArmK_size_le S (A := .unit) (P := .unit) .unit (shcrRevDhLeg f.M_on)
    have l7 := shcrLiftLegArmK_size_le S (P := _root_.SignalPqxdh.LegacyCosted.sidT)
      (finSidToNatExpr S .v0) (shcrRevSessLeg f.M_on)
    have l8 := shcrLiftLegArmK_size_le S (P := _root_.SignalPqxdh.LegacyCosted.B 32)
      .v0 shcrRegKeyLeg
    have l9 := shcrLiftLegArmK_size_le S (P := .prod .nat .nat)
      (finPairToNatE S.N_id S.N_recv .v0) (shcrRevSpkLeg f.M_on)
    dsimp only [a1, a2, a3, a4, a9, a11, a12, a13, a14, f, bs] at *
    omega
  have hRoA := shcrRoArmK_size_le S f.roCap
  have hPostSz : (shcrKeyInd1KeyKindAtomicProgH S b).handlePost.size ≤ 257000 + 1720 * bs := by
    have hD := dispatchKeyIndQ_size_le S (Γ := [shcrKindStTy, (pqKeyIndCodec S).Q]) .v1
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4)
      (a5 := shcrInitArmPostKH S f.M_on f.roCap S.N_send_opk true)
      (a6 := shcrInitArmPostKH S f.M_on f.roCap S.N_send_no_opk false)
      (a7 := shcrAccArmPostKH S f.M_on f.roCap S.N_opk true)
      (a8 := shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false)
      (a9 := a9) (a10 := shcrRoArmK S f.roCap) (a11 := a11) (a12 := a12) (a13 := a13) (a14 := a14)
    have hi1 := hIPostA S.N_send_opk true; have hi2 := hIPostA S.N_send_no_opk false
    have ha1 := hAccA S.N_opk true; have ha2 := hAccA S.N_no_opk false
    change (shcrKindHandlePostCH true S f.M_on f.roCap).size ≤ _
    dsimp only [shcrKindHandlePostCH]; simp only [↓reduceIte, Expr.v1, Expr.size] at hD ⊢
    dsimp only [a1, a2, a3, a4, a9, a11, a12, a13, a14, f, bs] at hbA hRoA hNS_sum hD hi1 hi2 ha1 ha2 ⊢
    omega
  have hPreSz : (shcrKeyInd1KeyKindAtomicProgH S b).handlePre.size ≤ 289000 + 2000 * bs := by
    let wrapInl {A} (c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
        (.prod ((pqKeyIndCodec S).R) shcrKindStTy)) :
        Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
          (.sum (.prod ((pqKeyIndCodec S).R) shcrKindStTy)
                (.prod (PB 1568) (.prod (embedTy pauseTy) shcrKindStTy))) :=
      .bind c (.ret (.inl .v0))
    have hWrap {A} (c : Comp pqAtomicOps pqPrimIface [A, shcrKindStTy, (pqKeyIndCodec S).Q]
        (.prod ((pqKeyIndCodec S).R) shcrKindStTy)) : (wrapInl c).size = c.size + 4 := by
      simp [wrapInl, Comp.size, Expr.size, Expr.v0]
    have hD := dispatchKeyIndQ_size_le S (Γ := [shcrKindStTy, (pqKeyIndCodec S).Q]) .v1
      (a1 := wrapInl a1) (a2 := wrapInl a2) (a3 := wrapInl a3) (a4 := wrapInl a4)
      (a5 := shcrInitArmPreKH S f.M_on f.roCap S.N_send_opk true)
      (a6 := shcrInitArmPreKH S f.M_on f.roCap S.N_send_no_opk false)
      (a7 := wrapInl (shcrAccArmPostKH S f.M_on f.roCap S.N_opk true))
      (a8 := wrapInl (shcrAccArmPostKH S f.M_on f.roCap S.N_no_opk false))
      (a9 := wrapInl a9) (a10 := wrapInl (shcrRoArmK S f.roCap))
      (a11 := wrapInl a11) (a12 := wrapInl a12) (a13 := wrapInl a13) (a14 := wrapInl a14)
    have hi1 := hIPreA S.N_send_opk true; have hi2 := hIPreA S.N_send_no_opk false
    have ha1 := hAccA S.N_opk true; have ha2 := hAccA S.N_no_opk false
    change (shcrKindHandlePreCH true S f.M_on f.roCap).size ≤ _
    dsimp only [shcrKindHandlePreCH]
    simp only [hWrap, Expr.v1, Expr.size] at hD
    dsimp only [wrapInl] at hD
    simp only [↓reduceIte, Expr.v1]
    dsimp only [a1, a2, a3, a4, a9, a11, a12, a13, a14, f, bs] at hbA hRoA hNS_sum hD hi1 hi2 ha1 ha2 ⊢
    omega
  have hDoneSz : (shcrKeyInd1KeyKindAtomicProgH S b).chDone.size ≤ 700 := by
    have hM := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) hDoneL
    change shcrKindChDoneC.size ≤ 700
    simp only [shcrKindChDoneC, runAt2, Comp.size, exprRename_size, compRename_size,
      Expr.size, Expr.v0, Expr.v1]
    omega
  have hResSz : (shcrKeyInd1KeyKindAtomicProgH S b).resume.size ≤ 28500 + 180 * bs := by
    have hM1 := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) hResPreL
    have hM2 := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) hResPostL
    let Γr : List (Ty pqAtomicSig) :=
      embedTy (.prod (_root_.SignalPqxdh.LegacyCosted.B 192)
        (.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32))) ::
      [shcrKindStTy, embedTy pauseTy, .prod (PB 32) (PB 1568)]
    have hRo := roShadowQueryC_size_le f.roCap (Γ := Γr)
      (shcrRoListAtomicE (.fst .v1)) (.snd .v1) (.fst .v0)
    have hRL := shcrRoListAtomicE_size_le (Γ := Γr) (.fst .v1)
    change (shcrKindResumeCH S f.M_on f.roCap).size ≤ _
    simp only [shcrKindResumeCH, runAt3, runAt6, Comp.size, exprRename_size, compRename_size,
      Expr.size, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4] at hRo hRL ⊢
    dsimp only [f, bs, Γr] at hbK hbD hbS hbA hM1 hM2 hRo hRL ⊢; omega
  have hFinSz : (shcrKeyInd1KeyKindAtomicProgH S b).finish.size ≤ 12200 + 70 * bs := by
    have hM := Nat.le_trans (mapComp_size_le tlPrimKeyInd tlPrimKeyInd_sizeLe _) hExtL
    change (shcrKindFinishC f.M_on).size ≤ _
    simp only [shcrKindFinishC, runAt3, Comp.size, exprRename_size, compRename_size,
      Expr.size, Expr.v0, Expr.v1, Expr.v2]
    dsimp only [f, bs] at hbK hM ⊢; omega
  have hInitSz : (shcrKeyInd1KeyKindAtomicProgH S b).init.size ≤ 1200 + 10 * bs :=
    shcr1KeyKindInitC_size_le S b
  have h0 : 588600 ≤ reductionSizeBudget := by decide
  have h1 : 3980 * bs ≤ 2 ^ 12 * bs := Nat.mul_le_mul_right bs (by decide)
  change (shcrKeyInd1KeyKindAtomicProgH S b).init.size +
    (shcrKeyInd1KeyKindAtomicProgH S b).handlePre.size +
    (shcrKeyInd1KeyKindAtomicProgH S b).chDone.size +
    (shcrKeyInd1KeyKindAtomicProgH S b).resume.size +
    (shcrKeyInd1KeyKindAtomicProgH S b).handlePost.size +
    (shcrKeyInd1KeyKindAtomicProgH S b).finish.size ≤ _
  dsimp only [bs] at hInitSz hPreSz hResSz hPostSz hFinSz h1 ⊢
  omega

end

end Computational.Proofs.WordRAM.Form1.KeyIndShcrHSize
