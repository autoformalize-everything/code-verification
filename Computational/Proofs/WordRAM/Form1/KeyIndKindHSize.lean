/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.LegacySpec.Pqxdh.Security.Headline -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.AtomicLift -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhProofs
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhWire
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndGapDhProofsBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndSigKemBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyIndHoist
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKCost
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost
import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyInd1KeySigKem
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds

/-!
# Static Size Bounds for the Hoisted One-Key `KeyInd` Reductions (E8 lane A2)

Proves `sigKeyInd1KeyKindAtomicProgH_size_le` and `fgKeyInd1KeyGapDhKindAtomicProgH_size_le`:
the hoisted kind-split one-key `KeyInd` reductions fit the
`reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b)` size envelope.
-/

namespace Computational.Proofs.WordRAM.Form1.KeyIndKindHSize

public section

set_option autoImplicit false

open OracleSpec
open _root_.ReductionDsl (Expr Comp Var Ty Iface CostedReduction pqAtomicSig pqAtomicOps
  pqSigAndDdhIface pqKeyIndCodec PB drKeyT bits bits_mono reductionSizeBudget
  atomicPureOps AtomicPureOp)
open _root_.SignalPqxdh (Setup QueryBudget F_X25519
  activeIdCount activeSpkCount activeOpkCount activeSendCount activeSendOpkCount)
open _root_.SignalPqxdh.Security (stepCostBudget)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps sigAndDdhOracle gapDhDdhOracle
  pqChalIface pqPrimIface pqGapDhIface pqSamplers ChallengerOracle)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  Ext PT v letV bindV caseOptV caseSumV findMV mapMV foldMV anyMV
  isSomeE eCaseOpt eCaseSum eAny eFind eMap eLet eLet2 litB rNone liftBase gPrim
  keyIndRespTy gdhState2Ty keyIndStateTy simTy paramsTy params2Ty
  s1Prim s1Forgery s1Fg s1Pk s1Upd s1Mk s1Base s1Target s1Budget
  emptySimE emptyStE smMk smUpd stMk stUpd smBase paMk pa2Mk
  paU paV paUp paPrinFlag paPrinIdx paSpkIdx paOpkMode paOpkIdx paMode paDhFlag paEphIdx
  pa2U pa2V pa2Up pa2PrinTarget pa2DhFlag pa2EphTarget pa2SpkTarget pa2OpkMode pa2OpkTarget
  liftGdhToSigDdh wrapBase2 wrapSim2 genOpkGdh2B
  corruptB testB revealB registerGdhB revealSpkB chooseArm2C bernoulliRatioGdhC
  sBool sIndex sBytes32 sRandom64 sDrKey96
  qX25519 qX25519Base qPow8 qIsCanonical qSigSign qSigVerify
  qKemKeyGen qKemEncaps qKemDecaps qHkdfDerive96 qSigDdhSign ddhQ
  bits_0 bits_1 bits_2 bits_3 bits_32 bits_eq_log2_succ
  peMk peUpd peSecIKA0 peSecIKAsign peIkAPk peIkSignPk peCorrupted
  sbMk sbUpd sbSpkSk sbSpkPk sbSpkSig sbPqspkSk sbPqspkPk sbPqspkSig sbRevealed
  oeMk oeOpkSk oeOpkPk oeConsumed oeUpd
  buMk buIkB buSpkId buSpkB buSpkSig buOpkB buPqspkId buPqspkB buPqspkSig
  hdMk hdIkAPk hdEkAPk hdSpkId hdOpkId hdPqspkId hdKemCt
  seMk seUpd seSid seHonestPeer sePeerIk sePeerSpk sePeerOpk sePeerPqspk
  seSpkHon seOpkHon sePqspkHon seEkASk seFresh seDrReal seDrRand seHdr seTested seRevealed
  reMk reUpd reSid reRespIk reSpk reOpk rePqspk reHdr reSenderHonest
  reDrReal reDrRand reTested reRevealed
  stPrin stSpks stOpks stSess stResps stUsedO stUsedN stKyb stRo stAdv stSecb
  smFgL smRaw smLog smPows feMk feDk fePos1 fePos2 fePos3 fePos4 feSs
  rs rCorr rAccFresh rDh rInitPrin rBundle rPk rHdr rInitUnfresh rDrKey rSpkSk
  qK qJ qO qHdr qKJO freshE buildSecretsE catB consB eqU32
  isAdvPowsE isAdvRegC chooseRespRandC recordRespC hkdfOrRoC acceptKeysC ephSidMatchesE
  natEq nat2Eq nat3Eq sidEq orE mulRight optBytesEq optU32Eq kyberEq kyberCheckE nonZero32
  optFst optSnd initSidE getDBytes u32OfNat encEC encKEM widenEC widenB eqB lenB
  slice32 takeKB dropB
  koskBundleOkPowsC koskSenderOkPowsC resolveSigPkC lookupSpkSkC honestPeerC checkProvC
  isGameSpkC isGameOpkC findHonestC chooseInitRandC partnerC finishAcceptGdhC
  computePosC computeOptPosInitC mkSecretPosC mkPairPosC entryMatchesC ddhEqC ddhEqOptC
  logFindC spkPowsC findMapStepC initDh1CandC respDh1CandC lookupFromPowsE respBundleKeyE
  findHonestHC isGameSpkHC isGameOpkHC resolveSigPkHC honestPeerHC checkProvHC
  koskBundleOkPowsHC lookupSpkSkHC partnerHC recordRespHC chooseRespRandHC chooseInitRandHC
  initDh1CandHC finishAcceptGdhHC koskSenderOkPowsHC bundleP8C)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (
  bits_64 bits_96 bits_128 bits_160 bits_192)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp sigChalQ_dsl
  encEC_size encKEM_size letV_size bindV_size caseOptV_size caseSumV_size findMV_size anyMV_size
  eLet_size eCaseOpt_size eCaseSum_size eAny_size eFind_size eMap_size liftBase_size gPrim_size
  litB_size takeKB_size dropB_size lenB_size eqB_size u32OfNat_size eqU32_size
  sBytes32_size sDrKey96_size ddhQ_size qX25519_size qX25519Base_size qIsCanonical_size
  qPow8_size qSigVerify_size qKemEncaps_size qKemDecaps_size v_size)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (
  activeSigBudget fgActiveTotalIndexCount optNatMatchesE gdh1KeyActiveStateTy
  saTP saInner sig1KeyActiveInitPrinB initPrin1KeyActiveGdhB genOpkActiveGdhB)
open Computational.Proofs.SignalPqxdh.AtomicLift (
  mapExpr mapComp tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe embedTy
  compRename_size exprRename_size mapExpr_size mapComp_size_le
  compLitSize exprLitSize pqOpLitSize pqxdhOps_opSize finSidToNatExpr)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (
  avlHeightCap aop)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableCost (
  avlSearchB192C_size_le avlInsertAtPathC_size_le)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (
  keyIndSentinel keyIndSentinel_le dispatchKeyIndQ
  finPairToNatE finTripleToNatE initPayToNatE accPayToNatE atomicRNoneE runAt2 runAt3 runAt4)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (
  KeyIndKFuels keyIndKFuelsOfBudget fgShadowAtomicTy fgSessCtrTy seqFgEntryTy gdhLift1Key
  liftGdhAtomic runAt1 roParsedShadowAtomicC roRawFallbackShadowAtomicC
  roParsedPostPosShadowAtomicC roParsedPrePos160C roParsedPrePos192C fgSessScanPackC
  fgSessScanC sessScanMinPredC sampleDrKey96LiftC fgPatchShadowC emptyFgShadowE
  roNotPrefixE roLenEqE seqFgEntryDkE roHitRespSimE rawMissRespSimE parsedMissRespSimE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (
  extractMode0KCH gdhFinishKH initiateGdh2ShadowBH initiateGdhActiveShadowInnerBH
  acceptOpkGdhCoreShadowBH acceptOpkGdh2ShadowBH acceptNoOpkGdhShadowBH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (
  initParams1KeyKindC sigKindRoArm sigKindInitPrinLeg sigWrapGdh2NoFgLeg
  sigHasForgeryAtomicE sigGetFgAtomicE sigSetFgAtomicE
  gdhKindInitPrinLeg gdhKindGenOpkLeg gdhWrapDelegNoFgLeg gdh1KeyActiveKindStateTy
  liftSigDdhNoFgArm liftSigDdhSessArm gdhKindRoArm gdh1KeyKindBaseInit gdh1KeyKindInitC)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (
  sig1KeyTargetGenSpkBH genSpkGdh2BH sigKindGenSpkLegH extract1KeyActiveHC
  sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH
  genSpkGdhActiveBH genSpk1KeyActiveGdhBH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH
  gdh1KeyKindHandleCH gdh1KeyKindFinishCH fgKeyInd1KeyGapDhKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigBoundsCost (
  sigInitFinish_size_le)

set_option allowUnsafeReducibility true in
attribute [local implicit_reducible] sigAndDdhOracle gapDhDdhOracle pqChalIface pqPrimIface
  pqGapDhIface _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface pqSamplers

/-! ## 1. Shared size & literal-size lemmas -/

@[local simp] private theorem sz_liftBase {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) : (liftBase (C := C) c).size = c.size := by
  induction c <;> simp_all [liftBase, Comp.size, pqChalIface, pqPrimIface]

@[local simp] private theorem sz_s1Prim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) : (s1Prim c).size = c.size := sz_liftBase c

@[local simp] private theorem sz_gPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) : (gPrim c).size = c.size := sz_liftBase c

@[local simp] private theorem sz_liftGdhToSigDdh {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : (liftGdhToSigDdh c).size = c.size := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, Comp.size]

@[local simp] private theorem sz_liftGdhComp {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : (liftGdhComp c).size = c.size := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, Comp.size]

@[local simp] private theorem lit_liftBase {C : ChallengerOracle} {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) :
    compLitSize (liftBase (C := C) c) = compLitSize c := by
  induction c <;> simp_all [liftBase, compLitSize, pqChalIface, pqPrimIface]

@[local simp] private theorem lit_s1Prim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) : compLitSize (s1Prim c) = compLitSize c :=
  lit_liftBase c

@[local simp] private theorem lit_gPrim {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqPrimIface Γ t) : compLitSize (gPrim c) = compLitSize c :=
  lit_liftBase c

@[local simp] private theorem lit_liftGdhToSigDdh {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : compLitSize (liftGdhToSigDdh c) = compLitSize c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhToSigDdh, compLitSize]

@[local simp] private theorem lit_liftGdhComp {Γ : List PT} {t : PT}
    (c : Comp pqxdhOps pqGapDhIface Γ t) : compLitSize (liftGdhComp c) = compLitSize c := by
  induction c with
  | query g _ => rcases g with _ | ⟨⟩ <;> rfl
  | sample _ _ => rfl
  | _ => simp_all [liftGdhComp, compLitSize]

@[local simp] private theorem sz_F_X25519_length : F_X25519.length = 32 := rfl

private theorem bits_1568 : bits 1568 = 11 := by decide

section FastLitSimp
open _root_.SignalPqxdh.LegacyCosted (B U32)
variable {ι : Type} {T : OracleSpec ι} {I : Iface pqSig T} {Γ : List PT} {τ τ₁ τ₂ : PT}

private theorem bindV_lit (m : Comp pqxdhOps I Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) :
    compLitSize (bindV m k) = compLitSize m + compLitSize (k .zero) := rfl
private theorem letV_lit (e : Expr pqxdhOps Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) :
    compLitSize (letV (I := I) e k) = exprLitSize e + compLitSize (k .zero) := rfl
private theorem caseOptV_lit (o : Expr pqxdhOps Γ (.opt τ₁)) (kn : Comp pqxdhOps I Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) :
    compLitSize (caseOptV o kn ks) = exprLitSize o + compLitSize kn + compLitSize (ks .zero) := rfl
private theorem caseSumV_lit (s : Expr pqxdhOps Γ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ)
    (kr : Var (τ₂ :: Γ) τ₂ → Comp pqxdhOps I (τ₂ :: Γ) τ) :
    compLitSize (caseSumV s kl kr) = exprLitSize s + compLitSize (kl .zero) + compLitSize (kr .zero) := rfl
private theorem findMV_lit (K : Nat) (xs : Expr pqxdhOps Γ (.list τ))
    (p : Var (τ :: Γ) τ → Comp pqxdhOps I (τ :: Γ) .bool) :
    compLitSize (findMV K xs p) = exprLitSize xs + compLitSize (p .zero) := rfl
private theorem anyMV_lit (K : Nat) (xs : Expr pqxdhOps Γ (.list τ))
    (p : Var (τ :: Γ) τ → Comp pqxdhOps I (τ :: Γ) .bool) :
    compLitSize (anyMV K xs p) = exprLitSize xs + compLitSize (p .zero) := rfl
private theorem mapMV_lit (K : Nat) (xs : Expr pqxdhOps Γ (.list τ₁))
    (f : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) :
    compLitSize (mapMV K xs f) = exprLitSize xs + compLitSize (f .zero) := rfl
private theorem foldMV_lit (K : Nat) (xs : Expr pqxdhOps Γ (.list τ₁)) (init : Expr pqxdhOps Γ τ₂)
    (f : Var (τ₁ :: τ₂ :: Γ) τ₁ → Var (τ₁ :: τ₂ :: Γ) τ₂ → Comp pqxdhOps I (τ₁ :: τ₂ :: Γ) τ₂) :
    compLitSize (foldMV K xs init f) = exprLitSize xs + exprLitSize init + compLitSize (f .zero (.succ .zero)) := rfl
private theorem eLet_lit (e : Expr pqxdhOps Γ τ₁) (k : Var (τ₁ :: Γ) τ₁ → Expr pqxdhOps (τ₁ :: Γ) τ₂) :
    exprLitSize (eLet e k) = exprLitSize e + exprLitSize (k .zero) := rfl
private theorem eCaseOpt_lit (o : Expr pqxdhOps Γ (.opt τ₁)) (kn : Expr pqxdhOps Γ τ₂)
    (ks : Var (τ₁ :: Γ) τ₁ → Expr pqxdhOps (τ₁ :: Γ) τ₂) :
    exprLitSize (eCaseOpt o kn ks) = exprLitSize o + exprLitSize kn + exprLitSize (ks .zero) := rfl
private theorem eCaseSum_lit (s : Expr pqxdhOps Γ (.sum τ₁ τ₂))
    (kl : Var (τ₁ :: Γ) τ₁ → Expr pqxdhOps (τ₁ :: Γ) τ)
    (kr : Var (τ₂ :: Γ) τ₂ → Expr pqxdhOps (τ₂ :: Γ) τ) :
    exprLitSize (eCaseSum s kl kr) = exprLitSize s + exprLitSize (kl .zero) + exprLitSize (kr .zero) := rfl
private theorem eFind_lit (K : Nat) (xs : Expr pqxdhOps Γ (.list τ))
    (p : Var (τ :: Γ) τ → Expr pqxdhOps (τ :: Γ) .bool) :
    exprLitSize (eFind K xs p) = exprLitSize xs + exprLitSize (p .zero) := rfl
private theorem eAny_lit (K : Nat) (xs : Expr pqxdhOps Γ (.list τ))
    (p : Var (τ :: Γ) τ → Expr pqxdhOps (τ :: Γ) .bool) :
    exprLitSize (eAny K xs p) = exprLitSize xs + exprLitSize (p .zero) := rfl
private theorem eMap_lit (K : Nat) (xs : Expr pqxdhOps Γ (.list τ₁))
    (f : Var (τ₁ :: Γ) τ₁ → Expr pqxdhOps (τ₁ :: Γ) τ₂) :
    exprLitSize (eMap K xs f) = exprLitSize xs + exprLitSize (f .zero) := rfl
private theorem v_lit {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {t : PT} (x : Var Γ₁ t) :
    exprLitSize (v (Δ := Δ) x) = 0 := rfl
private theorem litB_lit (w : ℕ+) (bs : _root_.SignalPqxdh.Bytes) :
    exprLitSize (litB w bs (Γ := Γ)) = bs.length := Nat.zero_add _
private theorem catB_lit {m n : ℕ+} (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n)) :
    exprLitSize (catB a b) = exprLitSize a + exprLitSize b := Nat.add_zero _
private theorem consB_lit {w : ℕ+} (b : UInt8) (e : Expr pqxdhOps Γ (B w)) :
    exprLitSize (consB b e) = exprLitSize e + 1 := rfl
private theorem widenB_lit (w d : ℕ+) (e : Expr pqxdhOps Γ (B w)) :
    exprLitSize (widenB w d e) = exprLitSize e := Nat.add_zero _
private theorem takeKB_lit (w k : ℕ+) (e : Expr pqxdhOps Γ (B w)) :
    exprLitSize (takeKB w k e) = exprLitSize e := Nat.add_zero _
private theorem dropB_lit {w : ℕ+} (n : Expr pqxdhOps Γ .nat) (e : Expr pqxdhOps Γ (B w)) :
    exprLitSize (dropB n e) = exprLitSize n + exprLitSize e := Nat.add_zero _
private theorem lenB_lit {w : ℕ+} (e : Expr pqxdhOps Γ (B w)) :
    exprLitSize (lenB e) = exprLitSize e := Nat.add_zero _
private theorem eqB_lit {m n : ℕ+} (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n)) :
    exprLitSize (eqB a b) = exprLitSize a + exprLitSize b := Nat.add_zero _
private theorem u32OfNat_lit (e : Expr pqxdhOps Γ .nat) :
    exprLitSize (u32OfNat e) = exprLitSize e := Nat.add_zero _
private theorem eqU32_lit (a b : Expr pqxdhOps Γ U32) :
    exprLitSize (eqU32 a b) = exprLitSize a + exprLitSize b := Nat.add_zero _
private theorem sBool_lit : compLitSize (sBool (Γ := Γ)) = 0 := rfl
private theorem sBytes32_lit : compLitSize (sBytes32 (Γ := Γ)) = 0 := rfl
private theorem sRandom64_lit : compLitSize (sRandom64 (Γ := Γ)) = 0 := rfl
private theorem sDrKey96_lit : compLitSize (sDrKey96 (Γ := Γ)) = 0 := rfl
private theorem qX25519_lit (e : Expr pqxdhOps Γ (.prod (B 32) (B 32))) :
    compLitSize (qX25519 e) = exprLitSize e := rfl
private theorem qX25519Base_lit (e : Expr pqxdhOps Γ (B 32)) :
    compLitSize (qX25519Base e) = exprLitSize e := rfl
private theorem qIsCanonical_lit (e : Expr pqxdhOps Γ (B 32)) :
    compLitSize (qIsCanonical e) = exprLitSize e := rfl
private theorem qPow8_lit (e : Expr pqxdhOps Γ (B 32)) :
    compLitSize (qPow8 e) = exprLitSize e := rfl
private theorem qSigSign_lit (m : ℕ+) (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64)))) :
    compLitSize (qSigSign m e) = exprLitSize e := rfl
private theorem qSigVerify_lit (m : ℕ+) (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64)))) :
    compLitSize (qSigVerify m e) = exprLitSize e := rfl
private theorem qSigDdhSign_lit (m : ℕ+) (e : Expr pqxdhOps Γ (B m)) :
    compLitSize (qSigDdhSign m e) = exprLitSize e := rfl
private theorem qKemKeyGen_lit (e : Expr pqxdhOps Γ (B 64)) :
    compLitSize (qKemKeyGen e) = exprLitSize e := rfl
private theorem qKemEncaps_lit (e : Expr pqxdhOps Γ (.prod (B 1568) (B 32))) :
    compLitSize (qKemEncaps e) = exprLitSize e := rfl
private theorem qKemDecaps_lit (e : Expr pqxdhOps Γ (.prod (B 3168) (B 1568))) :
    compLitSize (qKemDecaps e) = exprLitSize e := rfl
private theorem qHkdfDerive96_lit (w : ℕ+) (e : Expr pqxdhOps Γ (B w)) :
    compLitSize (qHkdfDerive96 w e) = exprLitSize e := rfl
private theorem ddhQ_lit (x y z : Expr pqxdhOps Γ (B 32)) :
    compLitSize (ddhQ x y z) = exprLitSize x + (exprLitSize y + exprLitSize z) := rfl
private theorem encEC_lit (e : Expr pqxdhOps Γ (B 32)) :
    exprLitSize (encEC e) = exprLitSize e + 1 := rfl
private theorem encKEM_lit (e : Expr pqxdhOps Γ (B 1568)) :
    exprLitSize (encKEM e) = exprLitSize e + 1 := rfl
private theorem widenEC_lit (e : Expr pqxdhOps Γ (B 33)) :
    exprLitSize (widenEC e) = exprLitSize e := Nat.add_zero _
private theorem widenEC_size (e : Expr pqxdhOps Γ (B 33)) :
    (widenEC e).size = e.size + 1 := rfl
private theorem catB_size' {m n : ℕ+} (a : Expr pqxdhOps Γ (B m)) (b : Expr pqxdhOps Γ (B n)) :
    (catB a b).size = a.size + b.size + 2 := rfl
private theorem consB_size' {w : ℕ+} (b : UInt8) (e : Expr pqxdhOps Γ (B w)) :
    (consB b e).size = e.size + 1 := rfl
private theorem widenB_size' (w d : ℕ+) (e : Expr pqxdhOps Γ (B w)) :
    (widenB w d e).size = e.size + 1 := rfl
private theorem sBool_size' : (sBool (Γ := Γ)).size = 2 := rfl
private theorem sRandom64_size' : (sRandom64 (Γ := Γ)).size = 2 := rfl
private theorem qSigSign_size' (m : ℕ+) (e : Expr pqxdhOps Γ (.prod (B 32) (.prod (B m) (B 64)))) :
    (qSigSign m e).size = e.size + 1 := rfl
private theorem qSigDdhSign_size' (m : ℕ+) (e : Expr pqxdhOps Γ (B m)) :
    (qSigDdhSign m e).size = e.size + 1 := rfl
private theorem qKemKeyGen_size' (e : Expr pqxdhOps Γ (B 64)) :
    (qKemKeyGen e).size = e.size + 1 := rfl
private theorem qHkdfDerive96_size' (w : ℕ+) (e : Expr pqxdhOps Γ (B w)) :
    (qHkdfDerive96 w e).size = e.size + 1 := rfl
private theorem mapMV_size' (K : Nat) (xs : Expr pqxdhOps Γ (.list τ₁))
    (f : Var (τ₁ :: Γ) τ₁ → Comp pqxdhOps I (τ₁ :: Γ) τ₂) :
    (mapMV K xs f).size = xs.size + (f .zero).size + bits K + 1 := rfl
private theorem ite_size' (b : Expr pqxdhOps Γ .bool) (c₁ c₂ : Comp pqxdhOps I Γ τ) :
    (Comp.ite b c₁ c₂).size = b.size + c₁.size + c₂.size + 1 := rfl
private theorem ret_size' (e : Expr pqxdhOps Γ τ) :
    (Comp.ret (I := I) e).size = e.size + 1 := rfl
private theorem ite_lit' (b : Expr pqxdhOps Γ .bool) (c₁ c₂ : Comp pqxdhOps I Γ τ) :
    compLitSize (Comp.ite b c₁ c₂) = exprLitSize b + compLitSize c₁ + compLitSize c₂ := rfl
private theorem ret_lit' (e : Expr pqxdhOps Γ τ) :
    compLitSize (Comp.ret (I := I) e) = exprLitSize e := rfl
private theorem foldMV_size' (K : Nat) (xs : Expr pqxdhOps Γ (.list τ₁)) (init : Expr pqxdhOps Γ τ₂)
    (f : Var (τ₁ :: τ₂ :: Γ) τ₁ → Var (τ₁ :: τ₂ :: Γ) τ₂ → Comp pqxdhOps I (τ₁ :: τ₂ :: Γ) τ₂) :
    (foldMV K xs init f).size = xs.size + init.size + (f .zero (.succ .zero)).size + bits K + 1 := rfl
end FastLitSimp

private theorem dispatchKeyIndQ_size_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} (S : Setup) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (qE : Expr pqAtomicOps Γ ((pqKeyIndCodec S).Q))
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14} :
    (dispatchKeyIndQ (I := I) (R := τ) S qE
      c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14).size =
      qE.size + 25 + c1.size + c2.size + c3.size + c4.size + c5.size + c6.size + c7.size +
        c8.size + c9.size + c10.size + c11.size + c12.size + c13.size + c14.size := by
  simp only [dispatchKeyIndQ, Comp.size, compRename_size, Expr.size, Expr.v0]; omega

private theorem liftSigDdhNoFgArm_size_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [stTy, qPayTy] (.prod keyIndRespTy stTy)) :
    (liftSigDdhNoFgArm S payE arm).size ≤ (mapComp tlSigDdhKeyInd arm).size + payE.size + 20 := by
  unfold liftSigDdhNoFgArm runAt2
  simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

private theorem liftSigDdhSessArm_size_le (S : Setup) {stTy qPayTy : PT}
    {PayAtomic : Ty pqAtomicSig}
    (payE : Expr pqAtomicOps
      (PayAtomic :: [.prod (embedTy stTy) fgShadowAtomicTy, (pqKeyIndCodec S).Q])
      (embedTy qPayTy))
    (arm : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
      [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))) :
    (liftSigDdhSessArm S payE arm).size ≤ (mapComp tlSigDdhKeyInd arm).size + payE.size + 40 := by
  unfold liftSigDdhSessArm runAt2
  simp only [Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1, Expr.v2]
  omega

set_option linter.unusedSimpArgs false in
private theorem keyIndPayExprs_size_le (S : Setup) {A : Ty pqAtomicSig} (N_s N_o : ℕ) :
    (aop (.finVal S.N_id)
      (.v0 : Expr pqAtomicOps [.base (.fin S.N_id), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finPairToNatE S.N_id S.N_recv
      (.v0 : Expr pqAtomicOps
        [.prod (.base (.fin S.N_id)) (.base (.fin S.N_recv)), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finTripleToNatE S.N_id S.N_recv S.N_opk
      (.v0 : Expr pqAtomicOps
        [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv)) (.base (.fin S.N_opk))),
         A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (finSidToNatExpr S
      (.v0 : Expr pqAtomicOps (_root_.ReductionDsl.sidT S :: [A, (pqKeyIndCodec S).Q]) _)).size ≤ 60 ∧
    (initPayToNatE N_s S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin N_s))
        (_root_.ReductionDsl.bundleT (ℓ := 0) (Pt := Empty))), A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (accPayToNatE N_o S
      (.v0 : Expr pqAtomicOps [.prod (.base (.fin S.N_id)) (.prod (.base (.fin S.N_recv))
        (.prod (.base (.fin N_o)) (_root_.ReductionDsl.hdrT (ℓ := 0) (Pt := Empty)))),
        A, (pqKeyIndCodec S).Q] _)).size ≤ 60 ∧
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32)).size ≤ 60 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [finPairToNatE, finTripleToNatE, finSidToNatExpr, initPayToNatE, accPayToNatE,
      aop, Computational.Proofs.SignalPqxdh.AtomicLift.aop,
      Expr.size, Expr.v0, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]; omega)

private theorem bits_fuels_le_stepCostBudget (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    let bs := bits (stepCostBudget S b)
    bits (keyIndSentinel S b) ≤ bs ∧ bits (activeSigBudget S b) ≤ bs ∧
    bits f.kOn ≤ bs ∧ bits f.kOff ≤ bs ∧ bits f.kFg ≤ bs ∧
    bits (min f.kOn S.N_dh) ≤ bs ∧ bits (min f.kOn S.N_sess_tot) ≤ bs ∧
    bits (avlHeightCap f.kAvl) ≤ bs := by
  intro f bs
  have hCostGe : 6 * b.q_total + 4 ≤ stepCostBudget S b := by
    have h1 : 6 * b.q_total + 4 ≤ 2 ^ 16 * (b.q_total + 1) * (b.q_total + 1) := by nlinarith
    have := _root_.SignalPqxdh.Security.le_stepCostBudget_of_lead_le
      _root_.SignalPqxdh.Security.two_pow_16_le_stepCostLead S b
    omega
  have hkOn : f.kOn ≤ b.q_total := Nat.min_le_right _ _
  have hkOff : f.kOff ≤ b.q_total := Nat.min_le_right _ _
  have hkFg : f.kFg ≤ b.q_total := Nat.min_le_left _ _
  have hSig : activeSigBudget S b ≤ b.q_total := Nat.min_le_left _ _
  have hSent : keyIndSentinel S b ≤ 6 * b.q_total + 4 :=
    le_trans (keyIndSentinel_le S b) (by omega)
  have hCap : avlHeightCap f.kAvl ≤ 6 * b.q_total + 4 := by
    have hkAvl : f.kAvl ≤ 3 * b.q_total + 1 := by
      dsimp only [f, keyIndKFuelsOfBudget]
      have := Nat.min_le_right b.q_ro b.q_total; have := Nat.min_le_right b.q_on b.q_total; omega
    have hLog : bits f.kAvl ≤ f.kAvl + 1 := by
      rw [bits_eq_log2_succ]; exact Nat.succ_le_succ (Nat.log_le_self 2 f.kAvl)
    unfold avlHeightCap; omega
  exact ⟨bits_mono (hSent.trans hCostGe),
    bits_mono (hSig.trans (by omega)),
    bits_mono (hkOn.trans (by omega)),
    bits_mono (hkOff.trans (by omega)),
    bits_mono (hkFg.trans (by omega)),
    bits_mono ((Nat.min_le_left _ _).trans (hkOn.trans (by omega))),
    bits_mono ((Nat.min_le_left _ _).trans (hkOn.trans (by omega))),
    bits_mono (hCap.trans hCostGe)⟩

/-! ## 2. Shared RO-shadow size bound (`roParsedShadowAtomicC`, `sigKindRoArm`, `gdhKindRoArm`) -/

set_option linter.unusedSimpArgs false in
private theorem roParsedShadowAtomicC_size_le (f : KeyIndKFuels) :
    (roParsedShadowAtomicC gdhLift1Key f).size ≤
      8 * bits (avlHeightCap f.kAvl) + 40 * bits f.kOn + 34000 := by
  have hS1 := avlSearchB192C_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           PB 192])
    (V := drKeyT (ℓ := 0) (Pt := Empty))
    (.snd (.snd (.snd (.snd .v0)))) (aop (.pbytesToBytes 192) .v1)
  have hI1 := avlInsertAtPathC_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := drKeyT (ℓ := 0) (Pt := Empty) ::
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
            (drKeyT (ℓ := 0) (Pt := Empty)) ::
          [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           PB 192])
    (.snd (.snd (.snd (.snd .v2)))) (.snd .v1) (aop (.pbytesToBytes 192) .v3) .v0
  have hS2 := avlSearchB192C_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := [embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy,
           Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           PB 192])
    (V := .prod (drKeyT (ℓ := 0) (Pt := Empty)) .nat)
    (.fst (.snd (.snd (.snd .v1)))) (aop (.pbytesToBytes 192) .v2)
  have hI2 := avlInsertAtPathC_size_le (I := pqSigAndDdhIface) f.kAvl
    (Γ := drKeyT (ℓ := 0) (Pt := Empty) :: .opt (embedTy seqFgEntryTy) ::
          Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
            (.prod (drKeyT (ℓ := 0) (Pt := Empty)) .nat) ::
          [embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy,
           Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
           PB 192])
    (.fst (.snd (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
    (.snd .v2) (aop (.pbytesToBytes 192) (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.pair .v0 (.fst (.snd (.snd (.var (.succ (.succ (.succ (.succ .zero)))))))))
  have hPre160 : (mapComp tlSigDdhKeyInd (gdhLift1Key.liftI
      (roParsedPrePos160C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero))).size ≤ 2000 := by
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    dsimp [gdhLift1Key]; rw [sz_liftGdhComp, lit_liftGdhComp]
    simp only [roParsedPrePos160C, mkSecretPosC, slice32, letV_size, bindV_size, liftBase_size,
      gPrim_size, takeKB_size, dropB_size, qPow8_size, qIsCanonical_size, v_size,
      letV_lit, bindV_lit, lit_liftBase, lit_gPrim, takeKB_lit, dropB_lit, qPow8_lit,
      qIsCanonical_lit, v_lit, bits_32, bits_64, bits_96, bits_128, bits_160,
      Comp.size, Expr.size, compLitSize, exprLitSize, Nat.add_zero, Nat.zero_add]
    omega
  have hPre192 : (mapComp tlSigDdhKeyInd (gdhLift1Key.liftI
      (roParsedPrePos192C (Γ := [_root_.SignalPqxdh.LegacyCosted.B 192])
        (Δ := [_root_.SignalPqxdh.LegacyCosted.B 192]) .zero))).size ≤ 2500 := by
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    dsimp [gdhLift1Key]; rw [sz_liftGdhComp, lit_liftGdhComp]
    simp only [roParsedPrePos192C, mkSecretPosC, slice32, letV_size, bindV_size, liftBase_size,
      gPrim_size, takeKB_size, dropB_size, qPow8_size, qIsCanonical_size, v_size,
      letV_lit, bindV_lit, lit_liftBase, lit_gPrim, takeKB_lit, dropB_lit, qPow8_lit,
      qIsCanonical_lit, v_lit, bits_32, bits_64, bits_96, bits_128, bits_160,
      Comp.size, Expr.size, compLitSize, exprLitSize, Nat.add_zero, Nat.zero_add]
    omega
  have hScan : (mapComp tlSigDdhKeyInd (gdhLift1Key.liftI (fgSessScanPackC f.kOn))).size ≤
      20 * bits f.kOn + 6000 := by
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    dsimp [gdhLift1Key]; rw [sz_liftGdhComp, lit_liftGdhComp]
    simp only [fgSessScanPackC, fgSessScanC, sessScanMinPredC, entryMatchesC, ddhEqOptC, ddhEqC,
      fePos1, fePos2, fePos3, fePos4, feSs, feDk, orE, letV_size, bindV_size, findMV_size,
      caseOptV_size, caseSumV_size, ddhQ_size, eqB_size, v_size,
      letV_lit, bindV_lit, findMV_lit, caseOptV_lit, caseSumV_lit, ddhQ_lit, eqB_lit, v_lit,
      Comp.size, Expr.size, compLitSize, exprLitSize, Nat.add_zero, Nat.zero_add]
    omega
  have hSmp : ∀ {Γ : List (Ty pqAtomicSig)}, (sampleDrKey96LiftC gdhLift1Key (Γ := Γ)).size ≤ 30 :=
    fun {_} => by
      unfold sampleDrKey96LiftC; rw [compRename_size]
      exact le_trans (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _) (by decide)
  have hSmp1 := hSmp (Γ :=
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
      (drKeyT (ℓ := 0) (Pt := Empty)) ::
    [Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
     PB 192])
  have hSmp2 := hSmp (Γ := .opt (embedTy seqFgEntryTy) ::
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchResTy
      (.prod (drKeyT (ℓ := 0) (Pt := Empty)) .nat) ::
    [embedTy Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.roPosPackTy,
     Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.simShadowAtomicTy,
     PB 192])
  unfold roParsedShadowAtomicC roRawFallbackShadowAtomicC roParsedPostPosShadowAtomicC
  simp only [runAt1, runAt2, runAt3, runAt4, liftGdhAtomic, roNotPrefixE, roLenEqE,
    seqFgEntryDkE, roHitRespSimE, rawMissRespSimE, parsedMissRespSimE,
    smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd, feMk, feDk, rDrKey, natEq,
    compRename_size, exprRename_size, mapExpr_size,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.takeKB_size,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.lenB_size,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.eqB_size,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.litB_size,
    _root_.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.v_size,
    Comp.size, Expr.size, aop,
    pqAtomicOps, atomicPureOps, AtomicPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, bits_0, bits_1, bits_160, bits_192] at hS1 hI1 hS2 hI2 ⊢
  simp only [takeKB, lenB, eqB, litB, v, exprLitSize, pqOpLitSize,
    sz_F_X25519_length, Nat.add_zero, Nat.zero_add]
  dsimp only [gdhLift1Key] at hPre160 hPre192 hScan hSmp1 hSmp2 ⊢
  omega

set_option linter.unusedSimpArgs false in
private theorem sigKindRoArm_size_le (S : Setup) (f : KeyIndKFuels) :
    (sigKindRoArm S f).size ≤ 8 * bits (avlHeightCap f.kAvl) + 40 * bits f.kOn + 35000 := by
  have hRo := roParsedShadowAtomicC_size_le f
  unfold sigKindRoArm
  simp only [sigHasForgeryAtomicE, sigGetFgAtomicE, sigSetFgAtomicE, atomicRNoneE, runAt2,
    isSomeE, s1Forgery, saInner, saTP, s1Fg, s1Upd, s1Mk, s1Target, s1Pk, s1Budget, s1Base,
    compRename_size, exprRename_size, mapExpr_size, v_size, Comp.size, Expr.size,
    aop, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, bits_0, bits_1]
  simp only [v, exprLitSize, pqOpLitSize, Nat.add_zero, Nat.zero_add]
  omega

private theorem gdhKindRoArm_size_le (S : Setup) (f : KeyIndKFuels) :
    (gdhKindRoArm S f).size ≤ 8 * bits (avlHeightCap f.kAvl) + 40 * bits f.kOn + 35000 := by
  have hRo := roParsedShadowAtomicC_size_le f
  unfold gdhKindRoArm
  simp only [runAt2, compRename_size, exprRename_size, Comp.size, Expr.size, Expr.v0, Expr.v1,
    Expr.v2]
  omega

/-! ## 3. Shared `KeyInd` leg simp macro -/

local macro "keyInd_leg_simp1" : tactic => `(tactic|
  simp (config := { maxSteps := 2000000 }) only [
    fgPatchShadowC, bundleP8C, koskBundleOkPowsHC, koskSenderOkPowsHC, resolveSigPkHC,
    lookupSpkSkHC, honestPeerHC, checkProvHC, isGameSpkHC, isGameOpkHC, findHonestHC,
    chooseInitRandHC, chooseRespRandHC, recordRespHC, partnerHC, finishAcceptGdhHC,
    koskBundleOkPowsC, koskSenderOkPowsC, isAdvPowsE, isAdvRegC, resolveSigPkC, lookupSpkSkC,
    honestPeerC, checkProvC, isGameSpkC, isGameOpkC, findHonestC, chooseInitRandC,
    chooseRespRandC, recordRespC, partnerC, finishAcceptGdhC, hkdfOrRoC, acceptKeysC,
    computePosC, computeOptPosInitC, mkSecretPosC, mkPairPosC, entryMatchesC, ddhEqC, ddhEqOptC,
    saTP, saInner, s1Fg, s1Target, s1Pk, s1Budget, s1Forgery, s1Base, s1Mk, s1Upd,
    pa2Mk, pa2U, pa2V, pa2Up, pa2PrinTarget, pa2DhFlag, pa2EphTarget, pa2SpkTarget,
    pa2OpkMode, pa2OpkTarget, paU, paV, paUp, paPrinFlag, paPrinIdx, paSpkIdx, paOpkMode,
    paOpkIdx, paMode, paDhFlag, paEphIdx, ephSidMatchesE, optNatMatchesE,
    smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd])

local macro "keyInd_leg_simp2" : tactic => `(tactic|
  simp (config := { maxSteps := 2000000 }) only [
    stPrin, stSpks, stOpks, stSess, stResps, stUsedO, stUsedN, stKyb, stRo, stAdv, stSecb,
    stMk, stUpd, peSecIKA0, peIkAPk, peSecIKAsign, peIkSignPk, peCorrupted, peMk, peUpd,
    sbSpkSk, sbSpkPk, sbSpkSig, sbPqspkSk, sbPqspkPk, sbPqspkSig, sbRevealed, sbMk, sbUpd,
    oeOpkSk, oeOpkPk, oeConsumed, oeMk, oeUpd,
    buIkB, buSpkId, buSpkB, buSpkSig, buOpkB, buPqspkId, buPqspkB, buPqspkSig, buMk,
    hdIkAPk, hdEkAPk, hdSpkId, hdOpkId, hdPqspkId, hdKemCt, hdMk,
    seHonestPeer, sePeerIk, sePeerOpk, sePeerPqspk, seSpkHon, seOpkHon, sePqspkHon, seEkASk,
    seFresh, seDrReal, seDrRand, seTested, seRevealed, seSid, sePeerSpk, seHdr, seMk, seUpd,
    reSid, reRespIk, reSpk, reOpk, rePqspk, reHdr, reSenderHonest, reDrReal, reDrRand,
    reTested, reRevealed, reMk, reUpd, fePos1, fePos2, fePos3, fePos4, feSs, feDk, feMk,
    buildSecretsE, qK, qJ, qO, qHdr, qKJO, rs, slice32, freshE,
    rNone, rInitPrin, rPk, rCorr, rBundle, rHdr, rInitUnfresh, rAccFresh, rDrKey, rSpkSk, rDh])

local macro "keyInd_leg_simp3" : tactic => `(tactic| (
  simp (config := { maxSteps := 2000000 }) only [
    initSidE, isSomeE, optFst, optSnd, natEq, nat2Eq, nat3Eq, sidEq, optU32Eq, optBytesEq,
    getDBytes, kyberEq, kyberCheckE, nonZero32, orE, mulRight, eLet2,
    encEC_size, encKEM_size, widenEC_size, widenB_size', catB_size', consB_size',
    letV_size, bindV_size, caseOptV_size, caseSumV_size, findMV_size, anyMV_size,
    mapMV_size', foldMV_size',
    eLet_size, eCaseOpt_size, eCaseSum_size, eAny_size, eFind_size, eMap_size,
    sz_s1Prim, sz_gPrim, sz_liftBase, sz_liftGdhToSigDdh, sz_liftGdhComp,
    liftBase_size, gPrim_size, sigChalQ_dsl,
    litB_size, takeKB_size, dropB_size, lenB_size, eqB_size, u32OfNat_size, eqU32_size,
    sBool_size', sBytes32_size, sRandom64_size', sDrKey96_size, ddhQ_size,
    qX25519_size, qX25519Base_size, qIsCanonical_size, qPow8_size,
    qSigSign_size', qSigVerify_size, qSigDdhSign_size', qKemKeyGen_size',
    qKemEncaps_size, qKemDecaps_size, qHkdfDerive96_size', v_size, Comp.size, Expr.size,
    encEC_lit, encKEM_lit, widenEC_lit, widenB_lit, catB_lit, consB_lit,
    letV_lit, bindV_lit, caseOptV_lit, caseSumV_lit, findMV_lit, anyMV_lit, mapMV_lit, foldMV_lit,
    eLet_lit, eCaseOpt_lit, eCaseSum_lit, eAny_lit, eFind_lit, eMap_lit,
    lit_s1Prim, lit_gPrim, lit_liftBase, lit_liftGdhToSigDdh, lit_liftGdhComp,
    litB_lit, takeKB_lit, dropB_lit, lenB_lit, eqB_lit, u32OfNat_lit, eqU32_lit,
    sBool_lit, sBytes32_lit, sRandom64_lit, sDrKey96_lit, ddhQ_lit,
    qX25519_lit, qX25519Base_lit, qIsCanonical_lit, qPow8_lit,
    qSigSign_lit, qSigVerify_lit, qSigDdhSign_lit, qKemKeyGen_lit,
    qKemEncaps_lit, qKemDecaps_lit, qHkdfDerive96_lit, v_lit,
    compLitSize, exprLitSize, pqOpLitSize, sz_F_X25519_length,
    _root_.SignalPqxdh.TAG_EC_DJB, _root_.SignalPqxdh.TAG_KYBER_1024,
    bits_0, bits_1, bits_2, bits_3, bits_32, bits_64, bits_96, bits_128, bits_160, bits_192,
    bits_1568, ↓reduceIte, Bool.false_eq_true, pqxdhOps_opSize,
    List.length_nil, List.length_cons, List.length_replicate, Nat.add_zero, Nat.zero_add]))

local macro "keyInd_leg_simp" : tactic => `(tactic| (
  (try keyInd_leg_simp1); (try keyInd_leg_simp2); keyInd_leg_simp3))

local macro "keyInd_shallow_simp" : tactic => `(tactic| (
  (try simp (config := { maxSteps := 2000000 }) only [
    saTP, saInner, s1Fg, s1Target, s1Pk, s1Budget, s1Forgery, s1Base, s1Mk, s1Upd,
    pa2Mk, pa2U, pa2V, pa2Up, pa2PrinTarget, pa2DhFlag, pa2EphTarget, pa2SpkTarget,
    pa2OpkMode, pa2OpkTarget, paU, paV, paUp, paPrinFlag, paPrinIdx, paSpkIdx, paOpkMode,
    paOpkIdx, paMode, paDhFlag, paEphIdx, ephSidMatchesE, optNatMatchesE,
    smBase, smFgL, smRaw, smLog, smPows, smMk, smUpd])
  (try keyInd_leg_simp2)
  keyInd_leg_simp3))

section CompositionalHelpers
open _root_.SignalPqxdh.LegacyCosted (B U32)
open _root_.SignalPqxdh.Security.ReductionDsl.KeyInd (
  fgPosTy fgPatchEntryTy keyIndSessionEntryTy keyIndRespEntryTy accQTy initQTy
  principalEntryTy spkBundleEntryTy opkEntryTy drKeyTy preKeyBundleTy sessionIdTy)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (sig1KeyActiveStTy)

private theorem min_eq_natMin (a b : ℕ) : a.min b = min a b := rfl

set_option linter.unusedSimpArgs false in
private theorem findHonestHC_sz (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    (findHonestHC S K st ikP8).size = ikP8.size + bits (min K S.N_dh) + 17 := by
  unfold findHonestHC; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem findHonestHC_lit (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    compLitSize (findHonestHC S K st ikP8) = exprLitSize ikP8 := by
  unfold findHonestHC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem isGameSpkHC_sz (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    (isGameSpkHC S K st pkP8).size = pkP8.size + bits (min K S.N_dh) + 18 := by
  unfold isGameSpkHC; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem isGameSpkHC_lit (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    compLitSize (isGameSpkHC S K st pkP8) = exprLitSize pkP8 := by
  unfold isGameSpkHC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem isGameOpkHC_sz (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    (isGameOpkHC S K st pkP8).size = pkP8.size + bits (min K S.N_dh) + 19 := by
  unfold isGameOpkHC; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem isGameOpkHC_lit (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (pkP8 : Expr pqxdhOps Δ (B 32)) :
    compLitSize (isGameOpkHC S K st pkP8) = exprLitSize pkP8 := by
  unfold isGameOpkHC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem resolveSigPkHC_sz (S : Setup) (K : ℕ) {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Var Γ₁ (B 32)) (ik : Expr pqxdhOps Δ (B 32)) :
    (resolveSigPkHC S K st ikP8 ik).size = ik.size + bits (min K S.N_dh) + 31 := by
  unfold resolveSigPkHC; keyInd_shallow_simp; simp only [findHonestHC_sz, v_size]; omega

set_option linter.unusedSimpArgs false in
private theorem resolveSigPkHC_lit (S : Setup) (K : ℕ) {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Var Γ₁ (B 32)) (ik : Expr pqxdhOps Δ (B 32)) :
    compLitSize (resolveSigPkHC S K st ikP8 ik) = exprLitSize ik := by
  unfold resolveSigPkHC; keyInd_shallow_simp; simp only [findHonestHC_lit, v_lit, Nat.add_zero]

set_option linter.unusedSimpArgs false in
private theorem honestPeerHC_sz (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    (honestPeerHC S K st ikP8).size = ikP8.size + bits (min K S.N_dh) + 34 := by
  unfold honestPeerHC; keyInd_shallow_simp; simp only [findHonestHC_sz]

set_option linter.unusedSimpArgs false in
private theorem honestPeerHC_lit (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (ikP8 : Expr pqxdhOps Δ (B 32)) :
    compLitSize (honestPeerHC S K st ikP8) = exprLitSize ikP8 := by
  unfold honestPeerHC; keyInd_shallow_simp; simp only [findHonestHC_lit]

set_option linter.unusedSimpArgs false in
private theorem bundleP8C_sz {Γ : List PT} (bu : Expr pqxdhOps Γ preKeyBundleTy) :
    (bundleP8C bu).size = bu.size + 35 := by
  unfold bundleP8C; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem bundleP8C_lit {Γ : List PT} (bu : Expr pqxdhOps Γ preKeyBundleTy) :
    compLitSize (bundleP8C bu) = exprLitSize bu := by
  unfold bundleP8C; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem checkProvHC_sz (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ preKeyBundleTy)
    (ikP8 : Var Γ₃ (B 32)) (spkP8 : Var Γ₄ (B 32)) (opkP8 : Expr pqxdhOps Δ (.opt (B 32))) :
    (checkProvHC S K st bu ikP8 spkP8 opkP8).size =
      opkP8.size + 3 * bits (min K S.N_dh) + bits K + 119 := by
  unfold checkProvHC; keyInd_shallow_simp; simp only [findHonestHC_sz, v_size, min_eq_natMin]; omega

set_option linter.unusedSimpArgs false in
private theorem checkProvHC_lit (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy) (bu : Var Γ₂ preKeyBundleTy)
    (ikP8 : Var Γ₃ (B 32)) (spkP8 : Var Γ₄ (B 32)) (opkP8 : Expr pqxdhOps Δ (.opt (B 32))) :
    compLitSize (checkProvHC S K st bu ikP8 spkP8 opkP8) = exprLitSize opkP8 := by
  unfold checkProvHC; keyInd_shallow_simp; simp only [findHonestHC_lit, v_lit, Nat.add_zero]

set_option linter.unusedSimpArgs false in
private theorem koskBundleOkPowsHC_sz (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₂ (B 32)) (spkP8 : Var Γ₃ (B 32)) (opkP8 : Var Γ₄ (.opt (B 32))) :
    (koskBundleOkPowsHC S K st pows ikP8 spkP8 opkP8).size =
      pows.size + 3 * bits (min K S.N_dh) + 3 * bits K + 123 := by
  unfold koskBundleOkPowsHC; simp only [isAdvPowsE]; keyInd_shallow_simp
  simp only [findHonestHC_sz, isGameSpkHC_sz, isGameOpkHC_sz, v_size]; omega

set_option linter.unusedSimpArgs false in
private theorem koskBundleOkPowsHC_lit (S : Setup) (K : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (st : Var Γ₁ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₂ (B 32)) (spkP8 : Var Γ₃ (B 32)) (opkP8 : Var Γ₄ (.opt (B 32))) :
    compLitSize (koskBundleOkPowsHC S K st pows ikP8 spkP8 opkP8) = exprLitSize pows := by
  unfold koskBundleOkPowsHC; simp only [isAdvPowsE]; keyInd_shallow_simp
  simp only [findHonestHC_lit, isGameSpkHC_lit, isGameOpkHC_lit, v_lit, Nat.add_zero]

set_option linter.unusedSimpArgs false in
private theorem koskSenderOkPowsHC_sz (S : Setup) (K : ℕ) {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₁ (B 32)) :
    (koskSenderOkPowsHC S K st pows ikP8).size =
      pows.size + bits (min K S.N_dh) + bits K + 41 := by
  unfold koskSenderOkPowsHC; simp only [isAdvPowsE]; keyInd_shallow_simp
  simp only [findHonestHC_sz, v_size]; omega

set_option linter.unusedSimpArgs false in
private theorem koskSenderOkPowsHC_lit (S : Setup) (K : ℕ) {Γ Γ₁ Δ : List PT} [Ext Γ Δ] [Ext Γ₁ Δ]
    (st : Var Γ keyIndStateTy) (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (ikP8 : Var Γ₁ (B 32)) :
    compLitSize (koskSenderOkPowsHC S K st pows ikP8) = exprLitSize pows := by
  unfold koskSenderOkPowsHC; simp only [isAdvPowsE]; keyInd_shallow_simp
  simp only [findHonestHC_lit, v_lit, Nat.add_zero]

set_option linter.unusedSimpArgs false in
private theorem lookupSpkSkHC_sz (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (spkP8 : Expr pqxdhOps Δ (B 32)) :
    (lookupSpkSkHC S K st pows spkP8).size =
      pows.size + spkP8.size + bits (min K S.N_dh) + bits K + 43 := by
  unfold lookupSpkSkHC; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem lookupSpkSkHC_lit (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy)
    (pows : Expr pqxdhOps Δ (.list (.prod (B 32) (B 32))))
    (spkP8 : Expr pqxdhOps Δ (B 32)) :
    compLitSize (lookupSpkSkHC S K st pows spkP8) = exprLitSize pows + exprLitSize spkP8 := by
  unfold lookupSpkSkHC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem partnerHC_sz {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) :
    (partnerHC (Δ := Δ) s r).size = 189 := by
  unfold partnerHC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem partnerHC_lit {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (s : Var Γ₁ keyIndSessionEntryTy) (r : Var Γ₂ keyIndRespEntryTy) :
    compLitSize (partnerHC (Δ := Δ) s r) = 0 := by
  unfold partnerHC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem chooseRespRandHC_sz (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (r : Var Δ keyIndRespEntryTy) :
    (chooseRespRandHC S K st r).size = bits (min K S.N_dh) + 216 := by
  unfold chooseRespRandHC; keyInd_shallow_simp; simp only [partnerHC_sz, min_eq_natMin]; omega

set_option linter.unusedSimpArgs false in
private theorem chooseRespRandHC_lit (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (r : Var Δ keyIndRespEntryTy) :
    compLitSize (chooseRespRandHC S K st r) = 0 := by
  unfold chooseRespRandHC; keyInd_shallow_simp; simp only [partnerHC_lit]

set_option linter.unusedSimpArgs false in
private theorem chooseInitRandHC_sz (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (s : Var Δ keyIndSessionEntryTy) :
    (chooseInitRandHC S K st s).size = bits (min K S.N_sess_tot) + 213 := by
  unfold chooseInitRandHC; keyInd_shallow_simp; simp only [partnerHC_sz, min_eq_natMin]; omega

set_option linter.unusedSimpArgs false in
private theorem chooseInitRandHC_lit (S : Setup) (K : ℕ) {Γ Δ : List PT} [Ext Γ Δ]
    (st : Var Γ keyIndStateTy) (s : Var Δ keyIndSessionEntryTy) :
    compLitSize (chooseInitRandHC S K st s) = 0 := by
  unfold chooseInitRandHC; keyInd_shallow_simp; simp only [partnerHC_lit]

set_option linter.unusedSimpArgs false in
private theorem finishAcceptGdhHC_sz (S : Setup) (K : ℕ)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈ (B 32)) :
    (finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8).size =
      opkPkOpt.size + opks'.size + usedO'.size + usedN'.size + kyb'.size +
        2 * bits (min K S.N_dh) + 501 := by
  unfold finishAcceptGdhHC; cases hasOpk <;> {
    keyInd_shallow_simp; simp only [findHonestHC_sz, chooseRespRandHC_sz, v_size]; omega }

set_option linter.unusedSimpArgs false in
private theorem finishAcceptGdhHC_lit (S : Setup) (K : ℕ)
    {Γ₂ Γ₃ Γ₄ Γ₅ Γ₆ Γ₇ Γ₈ Δ : List PT}
    [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    [Ext Γ₅ Δ] [Ext Γ₆ Δ] [Ext Γ₇ Δ] [Ext Γ₈ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (hasOpk : Bool) (x : Var Γ₄ accQTy)
    (ke : Var Γ₅ (.prod .nat principalEntryTy))
    (be : Var Γ₆ (.prod (.prod .nat .nat) spkBundleEntryTy))
    (opkPkOpt : Expr pqxdhOps Δ (.opt (B 32)))
    (opks' : Expr pqxdhOps Δ (.list (.prod (.prod .nat (.prod .nat .nat)) opkEntryTy)))
    (usedO' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (usedN' : Expr pqxdhOps Δ (.list (.prod .nat (.prod .nat .nat))))
    (kyb' : Expr pqxdhOps Δ (.list (.prod .nat (.prod U32 (.prod U32 (B 32))))))
    (patchR : Var Γ₇ (.prod drKeyTy (.list fgPatchEntryTy))) (ikP8 : Var Γ₈ (B 32)) :
    compLitSize (finishAcceptGdhHC S K sm bSt hasOpk x ke be opkPkOpt opks' usedO' usedN' kyb' patchR ikP8) =
      exprLitSize opkPkOpt + exprLitSize opks' + exprLitSize usedO' + exprLitSize usedN' + exprLitSize kyb' := by
  unfold finishAcceptGdhHC; cases hasOpk <;> {
    keyInd_shallow_simp; simp only [findHonestHC_lit, chooseRespRandHC_lit, v_lit, Nat.add_zero, Nat.zero_add]; omega }

set_option linter.unusedSimpArgs false in
private theorem mkSecretPosC_sz {Γ : List PT} (z : Expr pqxdhOps Γ (B 32)) :
    (mkSecretPosC z).size = z.size + 10 := by
  unfold mkSecretPosC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem mkSecretPosC_lit {Γ : List PT} (z : Expr pqxdhOps Γ (B 32)) :
    compLitSize (mkSecretPosC z) = exprLitSize z := by
  unfold mkSecretPosC; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem computePosC_sz {Γ : List PT} (sk1 sk2 pk1 pk2 : Expr pqxdhOps Γ (B 32)) :
    (computePosC sk1 sk2 pk1 pk2).size =
      2 * sk1.size + 2 * sk2.size + 2 * pk1.size + 2 * pk2.size + 60 := by
  unfold computePosC mkPairPosC; keyInd_shallow_simp; simp only [mkSecretPosC_sz, v_size]; omega

set_option linter.unusedSimpArgs false in
private theorem computePosC_lit {Γ : List PT} (sk1 sk2 pk1 pk2 : Expr pqxdhOps Γ (B 32)) :
    compLitSize (computePosC sk1 sk2 pk1 pk2) =
      2 * exprLitSize sk1 + 2 * exprLitSize sk2 + 2 * exprLitSize pk1 + 2 * exprLitSize pk2 := by
  unfold computePosC mkPairPosC; keyInd_shallow_simp; simp only [mkSecretPosC_lit, v_lit, Nat.add_zero]; omega

set_option linter.unusedSimpArgs false in
private theorem computeOptPosInitC_sz {Γ : List PT} (sk1 pk1 : Expr pqxdhOps Γ (B 32))
    (opkB? : Expr pqxdhOps Γ (.opt (.prod U32 (B 32)))) :
    (computeOptPosInitC sk1 pk1 opkB?).size = sk1.size + pk1.size + opkB?.size + 93 := by
  unfold computeOptPosInitC; keyInd_shallow_simp; simp only [computePosC_sz, Expr.size, v_size, litB_size]; omega

set_option linter.unusedSimpArgs false in
private theorem computeOptPosInitC_lit {Γ : List PT} (sk1 pk1 : Expr pqxdhOps Γ (B 32))
    (opkB? : Expr pqxdhOps Γ (.opt (.prod U32 (B 32)))) :
    compLitSize (computeOptPosInitC sk1 pk1 opkB?) =
      exprLitSize sk1 + exprLitSize pk1 + exprLitSize opkB? := by
  unfold computeOptPosInitC; keyInd_shallow_simp
  simp only [computePosC_lit, exprLitSize, v_lit, litB_lit, List.length_nil, Nat.add_zero, Nat.zero_add]; omega

set_option linter.unusedSimpArgs false in
private theorem fgPatchShadowC_sz (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr).size =
      fgL.size + fgSess.size + ctr.size + bits kFg + 504 := by
  unfold fgPatchShadowC; keyInd_leg_simp; omega

set_option linter.unusedSimpArgs false in
private theorem fgPatchShadowC_lit (kFg : ℕ) {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (pos1 : Var Γ₁ fgPosTy) (pos2 : Var Γ₂ fgPosTy) (pos3 : Var Γ₃ fgPosTy)
    (pos4? : Var Γ₄ (.opt fgPosTy)) (ss : Var Γ₅ (B 32))
    (fgL : Expr pqxdhOps Δ (.list fgPatchEntryTy))
    (fgSess : Expr pqxdhOps Δ (.list seqFgEntryTy))
    (ctr : Expr pqxdhOps Δ .nat) :
    compLitSize (fgPatchShadowC kFg pos1 pos2 pos3 pos4? ss fgL fgSess ctr) =
      exprLitSize fgL + exprLitSize fgSess + exprLitSize ctr := by
  unfold fgPatchShadowC; keyInd_leg_simp; omega

set_option linter.unusedSimpArgs false in
private theorem extract1KeyActiveHC_sz (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) :
    (extract1KeyActiveHC S K (Δ := Δ) st bu).size = bits (min K S.N_dh) + 2 * bits K + 312 := by
  unfold extract1KeyActiveHC; keyInd_shallow_simp; simp only [honestPeerHC_sz, v_size]; omega

set_option linter.unusedSimpArgs false in
private theorem extract1KeyActiveHC_lit (S : Setup) (K : ℕ) {Γ₁ Γ₂ Δ : List PT}
    [Ext Γ₁ Δ] [Ext Γ₂ Δ] (st : Var Γ₁ sig1KeyActiveStTy) (bu : Var Γ₂ preKeyBundleTy) :
    compLitSize (extract1KeyActiveHC S K (Δ := Δ) st bu) = 4 := by
  unfold extract1KeyActiveHC; keyInd_shallow_simp; simp only [honestPeerHC_lit, v_lit]

set_option linter.unusedSimpArgs false in
private theorem corruptB_sz (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) :
    (corruptB K st u (Δ := Δ)).size = 2 * bits K + 148 := by
  unfold corruptB; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem corruptB_lit (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (u : Var Γ₂ .nat) :
    compLitSize (corruptB K st u (Δ := Δ)) = 0 := by
  unfold corruptB; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem testB_sz (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sessionIdTy) :
    (testB K st sid (Δ := Δ)).size = 6 * bits K + 1266 := by
  unfold testB; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem testB_lit (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sessionIdTy) :
    compLitSize (testB K st sid (Δ := Δ)) = 0 := by
  unfold testB; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem revealB_sz (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sessionIdTy) :
    (revealB K st sid (Δ := Δ)).size = 4 * bits K + 942 := by
  unfold revealB; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem revealB_lit (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (sid : Var Γ₂ sessionIdTy) :
    compLitSize (revealB K st sid (Δ := Δ)) = 0 := by
  unfold revealB; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem registerGdhB_sz {Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) :
    (registerGdhB sm bSt sk (Δ := Δ)).size = 143 := by
  unfold registerGdhB; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem registerGdhB_lit {Γ₂ Γ₃ Γ₄ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy) (sk : Var Γ₄ (B 32)) :
    compLitSize (registerGdhB sm bSt sk (Δ := Δ)) = 0 := by
  unfold registerGdhB; keyInd_shallow_simp

set_option linter.unusedSimpArgs false in
private theorem revealSpkB_sz (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) :
    (revealSpkB K st x (Δ := Δ)).size = 2 * bits K + 184 := by
  unfold revealSpkB; keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem revealSpkB_lit (K : ℕ) {Γ₁ Γ₂ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ]
    (st : Var Γ₁ keyIndStateTy) (x : Var Γ₂ (.prod .nat .nat)) :
    compLitSize (revealSpkB K st x (Δ := Δ)) = 0 := by
  unfold revealSpkB; keyInd_shallow_simp

end CompositionalHelpers

local macro "keyInd_comp_peel" : tactic => `(tactic|
  simp (config := { maxSteps := 2000000 }) only [
    letV_size, bindV_size, caseOptV_size, caseSumV_size, findMV_size, anyMV_size,
    mapMV_size', foldMV_size', ite_size', ret_size',
    sz_s1Prim, sz_gPrim, sz_liftBase, sz_liftGdhToSigDdh, sz_liftGdhComp,
    liftBase_size, gPrim_size, sigChalQ_dsl,
    letV_lit, bindV_lit, caseOptV_lit, caseSumV_lit, findMV_lit, anyMV_lit, mapMV_lit, foldMV_lit,
    ite_lit', ret_lit',
    lit_s1Prim, lit_gPrim, lit_liftBase, lit_liftGdhToSigDdh, lit_liftGdhComp,
    findHonestHC_sz, findHonestHC_lit, isGameSpkHC_sz, isGameSpkHC_lit,
    isGameOpkHC_sz, isGameOpkHC_lit, resolveSigPkHC_sz, resolveSigPkHC_lit,
    honestPeerHC_sz, honestPeerHC_lit, bundleP8C_sz, bundleP8C_lit,
    checkProvHC_sz, checkProvHC_lit, koskBundleOkPowsHC_sz, koskBundleOkPowsHC_lit,
    koskSenderOkPowsHC_sz, koskSenderOkPowsHC_lit, lookupSpkSkHC_sz, lookupSpkSkHC_lit,
    partnerHC_sz, partnerHC_lit, chooseRespRandHC_sz, chooseRespRandHC_lit,
    chooseInitRandHC_sz, chooseInitRandHC_lit, finishAcceptGdhHC_sz, finishAcceptGdhHC_lit,
    mkSecretPosC_sz, mkSecretPosC_lit, computePosC_sz, computePosC_lit,
    computeOptPosInitC_sz, computeOptPosInitC_lit, fgPatchShadowC_sz, fgPatchShadowC_lit,
    extract1KeyActiveHC_sz, extract1KeyActiveHC_lit,
    corruptB_sz, corruptB_lit, testB_sz, testB_lit, revealB_sz, revealB_lit,
    registerGdhB_sz, registerGdhB_lit, revealSpkB_sz, revealSpkB_lit,
    sBool_size', sBytes32_size, sRandom64_size', sDrKey96_size, ddhQ_size,
    qX25519_size, qX25519Base_size, qIsCanonical_size, qPow8_size,
    qSigSign_size', qSigVerify_size, qSigDdhSign_size', qKemKeyGen_size',
    qKemEncaps_size, qKemDecaps_size, qHkdfDerive96_size',
    sBool_lit, sBytes32_lit, sRandom64_lit, sDrKey96_lit, ddhQ_lit,
    qX25519_lit, qX25519Base_lit, qIsCanonical_lit, qPow8_lit,
    qSigSign_lit, qSigVerify_lit, qSigDdhSign_lit, qKemKeyGen_lit,
    qKemEncaps_lit, qKemDecaps_lit, qHkdfDerive96_lit])

local macro "keyInd_comp_simp" : tactic => `(tactic| (
  keyInd_comp_peel
  keyInd_shallow_simp))

set_option linter.unusedSimpArgs false in
private theorem acceptOpkGdhCoreShadowBH_sz_lit (S : Setup) (f : KeyIndKFuels)
    {Γ₁ Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₁ Δ] [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (opkModeB : Var Γ₁ .bool) (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy) :
    (acceptOpkGdhCoreShadowBH S f (Δ := Δ) opkModeB sm bSt fgSh x).size ≤
      36 * bits f.kOn + 2 * bits f.kFg + 5500 ∧
    compLitSize (acceptOpkGdhCoreShadowBH S f (Δ := Δ) opkModeB sm bSt fgSh x) ≤ 500 := by
  unfold acceptOpkGdhCoreShadowBH
  have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
  keyInd_comp_simp; exact ⟨by omega, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem acceptNoOpkGdhShadowBH_sz_lit (S : Setup) (f : KeyIndKFuels)
    {Γ₂ Γ₃ Γ₄ Γ₅ Δ : List PT} [Ext Γ₂ Δ] [Ext Γ₃ Δ] [Ext Γ₄ Δ] [Ext Γ₅ Δ]
    (sm : Var Γ₂ simTy) (bSt : Var Γ₃ keyIndStateTy)
    (fgSh : Var Γ₅ fgSessCtrTy) (x : Var Γ₄ _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy) :
    (acceptNoOpkGdhShadowBH S f (Δ := Δ) sm bSt fgSh x).size ≤
      20 * bits f.kOn + bits f.kFg + 3000 ∧
    compLitSize (acceptNoOpkGdhShadowBH S f (Δ := Δ) sm bSt fgSh x) ≤ 500 := by
  unfold acceptNoOpkGdhShadowBH
  have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
  keyInd_comp_simp; exact ⟨by omega, by omega⟩

/-! ## 4. Hoisted `Sig` size bound -/

set_option linter.unusedSimpArgs false in
private theorem sigNoFgLegs_size_le (K : ℕ) :
    (mapComp tlSigDdhKeyInd (sigKindInitPrinLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (sigWrapGdh2NoFgLeg fun pa sm bSt u =>
      wrapBase2 pa sm (corruptB K bSt u))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (sigKindGenSpkLegH K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (sigWrapGdh2NoFgLeg fun pa sm bSt x =>
      wrapSim2 pa (genOpkGdh2B K pa sm bSt x))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (sigWrapGdh2NoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (testB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (sigWrapGdh2NoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (revealB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (sigWrapGdh2NoFgLeg fun pa sm bSt sk =>
      wrapSim2 pa (registerGdhB sm bSt sk))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (sigWrapGdh2NoFgLeg fun pa sm bSt x =>
      wrapBase2 pa sm (revealSpkB K bSt x))).size ≤ 120 * bits K + 16000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp only [sigKindInitPrinLeg, sigKindGenSpkLegH, sigWrapGdh2NoFgLeg,
      sig1KeyActiveInitPrinB, sig1KeyTargetGenSpkBH, wrapBase2, wrapSim2,
      genSpkGdh2BH, genOpkGdh2B]
    keyInd_comp_simp; omega }

set_option linter.unusedSimpArgs false in
private theorem sigInitiateSessLegH_size_le (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    (mapComp tlSigDdhKeyInd (sigKindInitiateSessLegH S f hasOpk)).size ≤
      630 * bits f.kOn + 30 * bits f.kFg + 75000 := by
  cases hasOpk <;> {
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp only [sigKindInitiateSessLegH, initiateGdh2ShadowBH]
    keyInd_comp_simp
    have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h2 : bits (min f.kOn S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    omega }

set_option linter.unusedSimpArgs false in
private theorem sigAcceptOpkSessLegH_size_le (S : Setup) (f : KeyIndKFuels) :
    (mapComp tlSigDdhKeyInd (sigKindAcceptOpkSessLegH S f)).size ≤
      630 * bits f.kOn + 30 * bits f.kFg + 75000 := by
  refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
  unfold sigKindAcceptOpkSessLegH acceptOpkGdh2ShadowBH
  keyInd_comp_peel
  have hCore := acceptOpkGdhCoreShadowBH_sz_lit S f
    (Γ₁ := .bool :: keyIndStateTy :: simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₂ := simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₃ := keyIndStateTy :: simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₄ := [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₅ := fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Δ := .bool :: keyIndStateTy :: simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    .zero .zero .zero .zero (.succ .zero)
  generalize (acceptOpkGdhCoreShadowBH S f
      (Γ₁ := .bool :: keyIndStateTy :: simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₂ := simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₃ := keyIndStateTy :: simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₄ := [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₅ := fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Δ := .bool :: keyIndStateTy :: simTy :: params2Ty :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      .zero .zero .zero .zero (.succ .zero)) = core at hCore ⊢
  keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem sigAcceptNoOpkSessLegH_size_le (S : Setup) (f : KeyIndKFuels) :
    (mapComp tlSigDdhKeyInd (sigKindAcceptNoOpkSessLegH S f)).size ≤
      630 * bits f.kOn + 30 * bits f.kFg + 75000 := by
  refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
  unfold sigKindAcceptNoOpkSessLegH
  keyInd_comp_peel
  have hCore := acceptNoOpkGdhShadowBH_sz_lit S f
    (Γ₂ := simTy :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₃ := keyIndStateTy :: simTy :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₄ := [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₅ := fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Δ := keyIndStateTy :: simTy :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    .zero .zero .zero (.succ .zero)
  generalize (acceptNoOpkGdhShadowBH S f
      (Γ₂ := simTy :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₃ := keyIndStateTy :: simTy :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₄ := [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₅ := fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Δ := keyIndStateTy :: simTy :: _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.sig1KeyStTy :: fgSessCtrTy :: Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy :: [.prod Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs.sig1KeyActiveStTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      .zero .zero .zero (.succ .zero)) = core at hCore ⊢
  keyInd_shallow_simp; omega

private theorem sigSessLegsH_size_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (sigKindInitiateSessLegH S f hasOpk)).size ≤
      630 * bits f.kOn + 30 * bits f.kFg + 75000) ∧
    (mapComp tlSigDdhKeyInd (sigKindAcceptOpkSessLegH S f)).size ≤
      630 * bits f.kOn + 30 * bits f.kFg + 75000 ∧
    (mapComp tlSigDdhKeyInd (sigKindAcceptNoOpkSessLegH S f)).size ≤
      630 * bits f.kOn + 30 * bits f.kFg + 75000 :=
  ⟨sigInitiateSessLegH_size_le S f, sigAcceptOpkSessLegH_size_le S f,
    sigAcceptNoOpkSessLegH_size_le S f⟩

/-- Static size bound for the hoisted `sigKeyInd1KeyKindAtomicProgH`. -/
theorem sigKeyInd1KeyKindAtomicProgH_size_le (S : Setup) (b : QueryBudget) :
    (sigKeyInd1KeyKindAtomicProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let f := keyIndKFuelsOfBudget S b
  let A := Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs.sig1KeyActiveKindStTy
  rcases sigInitFinish_size_le S b with ⟨hInit, hFin⟩
  obtain ⟨hbSent, hbSig, hbOn, _, hbFg, _, _, hbAvl⟩ := bits_fuels_le_stepCostBudget S b
  obtain ⟨hP1, hPP, hPT, hPS, hPI1, hPA1, hPV0⟩ :=
    keyIndPayExprs_size_le S (A := A) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hPI2, hPA2, _⟩ :=
    keyIndPayExprs_size_le S (A := A) S.N_send_no_opk S.N_no_opk
  obtain ⟨hN1, hN2, hN3, hN4, hN9, hN12, hN13, hN14⟩ := sigNoFgLegs_size_le f.kOn
  obtain ⟨hSI, hSA1, hSA2⟩ := sigSessLegsH_size_le S f
  have hSI1 := hSI true; have hSI2 := hSI false
  have hRo := sigKindRoArm_size_le S f
  have hA1 := (liftSigDdhNoFgArm_size_le S (aop (.finVal S.N_id) .v0)
    (sigKindInitPrinLeg f.kOn)).trans (Nat.add_le_add_right (Nat.add_le_add hN1 hP1) 20)
  have hA2 := (liftSigDdhNoFgArm_size_le S (aop (.finVal S.N_id) .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN2 hP1) 20)
  have hA3 := (liftSigDdhNoFgArm_size_le S (finPairToNatE S.N_id S.N_recv .v0)
    (sigKindGenSpkLegH f.kOn)).trans (Nat.add_le_add_right (Nat.add_le_add hN3 hPP) 20)
  have hA4 := (liftSigDdhNoFgArm_size_le S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapSim2 pa (genOpkGdh2B f.kOn pa sm bSt x))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN4 hPT) 20)
  have hA5 := (liftSigDdhSessArm_size_le S (initPayToNatE S.N_send_opk S .v0)
    (sigKindInitiateSessLegH S f true)).trans (Nat.add_le_add_right (Nat.add_le_add hSI1 hPI1) 40)
  have hA6 := (liftSigDdhSessArm_size_le S (initPayToNatE S.N_send_no_opk S .v0)
    (sigKindInitiateSessLegH S f false)).trans (Nat.add_le_add_right (Nat.add_le_add hSI2 hPI2) 40)
  have hA7 := (liftSigDdhSessArm_size_le S (accPayToNatE S.N_opk S .v0)
    (sigKindAcceptOpkSessLegH S f)).trans (Nat.add_le_add_right (Nat.add_le_add hSA1 hPA1) 40)
  have hA8 := (liftSigDdhSessArm_size_le S (accPayToNatE S.N_no_opk S .v0)
    (sigKindAcceptNoOpkSessLegH S f)).trans (Nat.add_le_add_right (Nat.add_le_add hSA2 hPA2) 40)
  have hA9 := (liftSigDdhNoFgArm_size_le S (finSidToNatExpr S .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN9 hPS) 20)
  have hA11 : ((.ret (.pair atomicRNoneE .v1) :
      Comp pqAtomicOps pqSigAndDdhIface (.unit :: [A, (pqKeyIndCodec S).Q])
        (.prod ((pqKeyIndCodec S).R) A))).size ≤ 20 := by
    simp only [atomicRNoneE, Comp.size, Expr.size, Expr.v1]; omega
  have hA12 := (liftSigDdhNoFgArm_size_le S (finSidToNatExpr S .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN12 hPS) 20)
  have hA13 := (liftSigDdhNoFgArm_size_le S
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32))
    (sigWrapGdh2NoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN13 hPV0) 20)
  have hA14 := (liftSigDdhNoFgArm_size_le S (finPairToNatE S.N_id S.N_recv .v0)
    (sigWrapGdh2NoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN14 hPP) 20)
  have hHdl : (sig1KeyKindHandleCH S b).size ≤
      8 * bits (avlHeightCap f.kAvl) + 3520 * bits f.kOn + 120 * bits f.kFg + 465000 := by
    unfold sig1KeyKindHandleCH; dsimp only; rw [dispatchKeyIndQ_size_eq]
    have hv1 : (.v1 : Expr pqAtomicOps [A, (pqKeyIndCodec S).Q] _).size = 1 := rfl
    dsimp only [f, A] at *; omega
  have hRedB : 475000 ≤ reductionSizeBudget := by decide
  unfold CostedReduction.size sigKeyInd1KeyKindAtomicProgH; dsimp only [f] at *
  generalize bits (stepCostBudget S b) = bSB at *
  omega

/-! ## 5. Hoisted `GapDh` size bound -/

set_option linter.unusedSimpArgs false in
private theorem act_chooseArm2C_size_and_lit {Γ₁ Δ : List PT} [Ext Γ₁ Δ] {τ : PT}
    (w1 w2 : ℕ)
    (c1 c2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], Comp pqxdhOps pqGapDhIface Δ' τ)
    {B1 B2 L1 L2 : ℕ}
    (hc1 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c1 (Δ' := Δ')).size ≤ B1 ∧ compLitSize (c1 (Δ' := Δ')) ≤ L1)
    (hc2 : ∀ {Δ' : List PT} [Ext Γ₁ Δ'], (c2 (Δ' := Δ')).size ≤ B2 ∧ compLitSize (c2 (Δ' := Δ')) ≤ L2) :
    (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2).size ≤ B1 + B2 + 30 ∧
    compLitSize (chooseArm2C (Γ₁ := Γ₁) (Δ := Δ) w1 w2 c1 c2) ≤ L1 + L2 := by
  unfold chooseArm2C
  split_ifs
  · exact ⟨le_trans hc2.1 (by omega), le_trans hc2.2 (by omega)⟩
  · exact ⟨le_trans hc1.1 (by omega), le_trans hc1.2 (by omega)⟩
  · have hBern : (bernoulliRatioGdhC (Δ := Δ) w1 w2).size ≤ 25 ∧
        compLitSize (bernoulliRatioGdhC (Δ := Δ) w1 w2) = 0 := by
      unfold bernoulliRatioGdhC
      split_ifs <;> simp [bindV, sz_gPrim, lit_gPrim, gPrim, liftBase, sIndex, v,
        Comp.size, Expr.size, compLitSize, exprLitSize, bits_1]
    obtain ⟨hSz1, hLit1⟩ := hc1 (Δ' := .bool :: Δ)
    obtain ⟨hSz2, hLit2⟩ := hc2 (Δ' := .bool :: Δ)
    simp only [bindV, v, Comp.size, Expr.size, compLitSize, exprLitSize]
    exact ⟨by omega, by omega⟩

set_option linter.unusedSimpArgs false in
private theorem gdh1KeyKindInitC_size_le (S : Setup) (b : QueryBudget) :
    (gdh1KeyKindInitC S b).size ≤
      160 * bits (keyIndSentinel S b) + 10 * bits (activeSigBudget S b) + 5500 := by
  have hInitP : ∀ {Γ₁ Δ : List PT} [Ext Γ₁ Δ]
      (uv : Var Γ₁ (.prod (_root_.SignalPqxdh.LegacyCosted.B 32)
        (_root_.SignalPqxdh.LegacyCosted.B 32))),
      (initParams1KeyKindC S b (Δ := Δ) uv).size ≤ 16 * bits (keyIndSentinel S b) + 400 ∧
      compLitSize (initParams1KeyKindC S b (Δ := Δ) uv) ≤ 10 := by
    intro Γ₁ Δ _ uv
    unfold initParams1KeyKindC; dsimp only
    by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
    · simp only [h0, ↓reduceIte, paMk, v, Comp.size, Expr.size, compLitSize, exprLitSize, bits_0]
      exact ⟨by omega, by omega⟩
    · simp only [h0, ↓reduceIte]
      have hB : (4 * bits (keyIndSentinel S b) + 60) + (4 * bits (keyIndSentinel S b) + 60) + 30 +
          ((4 * bits (keyIndSentinel S b) + 60) + (4 * bits (keyIndSentinel S b) + 60) + 30) + 30 ≤
          16 * bits (keyIndSentinel S b) + 400 := by omega
      have hL : 0 + 0 + 0 + (0 + 0 + 0) + 0 ≤ 10 := by decide
      refine And.imp (fun h => Nat.le_trans h hB) (fun h => Nat.le_trans h hL) ?_
      refine act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ) _ _ _ _
        (B1 := (4 * bits (keyIndSentinel S b) + 60) + (4 * bits (keyIndSentinel S b) + 60) + 30)
        (B2 := (4 * bits (keyIndSentinel S b) + 60) + (4 * bits (keyIndSentinel S b) + 60) + 30)
        (L1 := 0) (L2 := 0) ?_ ?_
      · intro Δ' _
        refine act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _
          (B1 := 4 * bits (keyIndSentinel S b) + 60) (B2 := 4 * bits (keyIndSentinel S b) + 60)
          (L1 := 0) (L2 := 0) ?_ ?_
        · intro Δ'' _; split_ifs <;> simp only [paMk, bindV, sz_gPrim, lit_gPrim, gPrim, liftBase,
            sIndex, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0] <;>
            exact ⟨by omega, by omega⟩
        · intro Δ'' _; split_ifs <;> simp only [paMk, bindV, sz_gPrim, lit_gPrim, gPrim, liftBase,
            sIndex, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0,
            bits_1] <;> exact ⟨by omega, by omega⟩
      · intro Δ' _
        refine act_chooseArm2C_size_and_lit (Γ₁ := Γ₁) (Δ := Δ') _ _ _ _
          (B1 := 4 * bits (keyIndSentinel S b) + 60) (B2 := 4 * bits (keyIndSentinel S b) + 60)
          (L1 := 0) (L2 := 0) ?_ ?_
        · intro Δ'' _; split_ifs <;> simp only [paMk, bindV, sz_gPrim, lit_gPrim, gPrim, liftBase,
            sIndex, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0,
            bits_2] <;> exact ⟨by omega, by omega⟩
        · intro Δ'' _; split_ifs <;> simp only [paMk, bindV, sz_gPrim, lit_gPrim, gPrim, liftBase,
            sIndex, v, Comp.size, Expr.size, compLitSize, exprLitSize, pqOpLitSize, bits_0,
            bits_3] <;> exact ⟨by omega, by omega⟩
  obtain ⟨hP_sz, hP_lit⟩ := hInitP
    (Γ₁ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
            .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)])
    (Δ := [.prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32),
           .prod (_root_.SignalPqxdh.LegacyCosted.B 32) (_root_.SignalPqxdh.LegacyCosted.B 32)]) .zero
  have hBaseSz : (gdh1KeyKindBaseInit S b).size ≤
      16 * bits (keyIndSentinel S b) + bits (activeSigBudget S b) + 500 := by
    simp only [gdh1KeyKindBaseInit, emptySimE, smMk, emptyStE, stMk, letV, bindV,
      sz_liftGdhComp, sz_gPrim, sBool, v, Comp.size, Expr.size, bits_0]; omega
  have hBaseLit : compLitSize (gdh1KeyKindBaseInit S b) ≤ 100 := by
    simp only [gdh1KeyKindBaseInit, emptySimE, smMk, emptyStE, stMk, letV, bindV,
      lit_liftGdhComp, lit_gPrim, sBool, v, compLitSize, exprLitSize, pqOpLitSize,
      Nat.add_zero, Nat.zero_add]; omega
  have hMap := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe (gdh1KeyKindBaseInit S b)
  have hEmp : (emptyFgShadowE (Γ := [.prod .unit (embedTy gdh1KeyActiveStateTy),
      .prod (PB 32) (PB 32)])).size ≤ 200 := by
    simp only [emptyFgShadowE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlEmptyE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltB192E,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.dfltDrKeyE,
      Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK.dfltFgRoValE,
      aop, Expr.size, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize, bits_0, List.length_nil]
    omega
  unfold gdh1KeyKindInitC; simp only [Comp.size, Expr.size]; omega

set_option linter.unusedSimpArgs false in
private theorem gdhNoFgLegs_size_le (K : ℕ) :
    (mapComp tlSigDdhKeyInd (gdhKindInitPrinLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenSpkLegH K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindGenOpkLeg K)).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt u =>
      wrapBase2 pa sm (corruptB K bSt u))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (testB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sid =>
      wrapBase2 pa sm (revealB K bSt sid))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt sk =>
      wrapSim2 pa (registerGdhB sm bSt sk))).size ≤ 120 * bits K + 16000 ∧
    (mapComp tlSigDdhKeyInd (gdhWrapDelegNoFgLeg fun pa sm bSt x =>
      wrapBase2 pa sm (revealSpkB K bSt x))).size ≤ 120 * bits K + 16000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> {
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp only [gdhKindInitPrinLeg, gdhKindGenSpkLegH, gdhKindGenOpkLeg, gdhWrapDelegNoFgLeg,
      initPrin1KeyActiveGdhB, genSpk1KeyActiveGdhBH, genSpkGdhActiveBH, genOpkActiveGdhB,
      wrapBase2, wrapSim2]
    keyInd_comp_simp; omega }

set_option linter.unusedSimpArgs false in
private theorem gdh1KeyKindFinishCH_size_le (S : Setup) (b : QueryBudget) :
    let f := keyIndKFuelsOfBudget S b
    (gdh1KeyKindFinishCH S b).size ≤ 200 * bits f.kOff + 250 * bits f.kOn + 21000 := by
  intro f
  have hFin : 10 * (gdhFinishKH S f).size + compLitSize (gdhFinishKH S f) ≤
      200 * bits f.kOff + 250 * bits f.kOn + 20500 := by
    simp only [gdhFinishKH, extractMode0KCH, logFindC, spkPowsC, findMapStepC,
      initDh1CandHC, respDh1CandC, lookupFromPowsE, respBundleKeyE]
    keyInd_leg_simp
    have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h2 : bits (min f.kOn S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h1' : f.kOn.min S.N_dh = min f.kOn S.N_dh := rfl
    have h2' : f.kOn.min S.N_sess_tot = min f.kOn S.N_sess_tot := rfl
    omega
  have hMap := mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe (liftGdhComp (gdhFinishKH S f))
  rw [sz_liftGdhComp, lit_liftGdhComp] at hMap
  have hEq : f = keyIndKFuelsOfBudget S b := rfl
  unfold gdh1KeyKindFinishCH
  simp only [← hEq, runAt2, liftGdhAtomic, gdhLift1Key,
    Comp.size, compRename_size, exprRename_size, Expr.size, Expr.v0, Expr.v1]
  omega

set_option linter.unusedSimpArgs false in
private theorem gdhInitiateSessLegH_size_le (S : Setup) (f : KeyIndKFuels) (hasOpk : Bool) :
    (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLegH S f hasOpk)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 := by
  cases hasOpk <;> {
    refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
    simp only [gdhKindInitiateSessLegH, initiateGdhActiveShadowInnerBH]
    keyInd_comp_simp
    have h1 : bits (min f.kOn S.N_dh) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    have h2 : bits (min f.kOn S.N_sess_tot) ≤ bits f.kOn := bits_mono (Nat.min_le_left _ _)
    omega }

set_option linter.unusedSimpArgs false in
private theorem gdhAcceptOpkSessLegH_size_le (S : Setup) (f : KeyIndKFuels) :
    (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLegH S f)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 := by
  refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
  unfold gdhKindAcceptOpkSessLegH acceptOpkGdh2ShadowBH
  keyInd_comp_peel
  have hCore := acceptOpkGdhCoreShadowBH_sz_lit S f
    (Γ₁ := .bool :: keyIndStateTy :: simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₂ := simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₃ := keyIndStateTy :: simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₄ := [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₅ := fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Δ := .bool :: keyIndStateTy :: simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    .zero .zero .zero .zero (.succ .zero)
  generalize (acceptOpkGdhCoreShadowBH S f
      (Γ₁ := .bool :: keyIndStateTy :: simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₂ := simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₃ := keyIndStateTy :: simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₄ := [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₅ := fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Δ := .bool :: keyIndStateTy :: simTy :: params2Ty :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      .zero .zero .zero .zero (.succ .zero)) = core at hCore ⊢
  keyInd_shallow_simp; omega

set_option linter.unusedSimpArgs false in
private theorem gdhAcceptNoOpkSessLegH_size_le (S : Setup) (f : KeyIndKFuels) :
    (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLegH S f)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 := by
  refine (mapComp_size_le tlSigDdhKeyInd tlSigDdhKeyInd_sizeLe _).trans ?_
  unfold gdhKindAcceptNoOpkSessLegH
  keyInd_comp_peel
  have hCore := acceptNoOpkGdhShadowBH_sz_lit S f
    (Γ₂ := simTy :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₃ := keyIndStateTy :: simTy :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₄ := [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Γ₅ := fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    (Δ := keyIndStateTy :: simTy :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
    .zero .zero .zero (.succ .zero)
  generalize (acceptNoOpkGdhShadowBH S f
      (Γ₂ := simTy :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₃ := keyIndStateTy :: simTy :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₄ := [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Γ₅ := fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      (Δ := keyIndStateTy :: simTy :: paramsTy :: .prod (_root_.SignalPqxdh.Security.ReductionDsl.KeyInd.gdhStateTy) .nat :: fgSessCtrTy :: gdh1KeyActiveStateTy :: [.prod gdh1KeyActiveStateTy fgSessCtrTy, _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.accQTy])
      .zero .zero .zero (.succ .zero)) = core at hCore ⊢
  keyInd_shallow_simp; omega

private theorem gdhSessLegsH_size_le (S : Setup) (f : KeyIndKFuels) :
    (∀ hasOpk, (mapComp tlSigDdhKeyInd (gdhKindInitiateSessLegH S f hasOpk)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000) ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptOpkSessLegH S f)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 ∧
    (mapComp tlSigDdhKeyInd (gdhKindAcceptNoOpkSessLegH S f)).size ≤
      80 * bits f.kFg + 400 * bits f.kOn + 60000 :=
  ⟨gdhInitiateSessLegH_size_le S f, gdhAcceptOpkSessLegH_size_le S f,
    gdhAcceptNoOpkSessLegH_size_le S f⟩

/-- Static size bound for the hoisted `fgKeyInd1KeyGapDhKindAtomicProgH`. -/
theorem fgKeyInd1KeyGapDhKindAtomicProgH_size_le (S : Setup) (b : QueryBudget) :
    (fgKeyInd1KeyGapDhKindAtomicProgH S b).size ≤
      reductionSizeBudget + 2 ^ 12 * bits (stepCostBudget S b) := by
  let f := keyIndKFuelsOfBudget S b
  let A := gdh1KeyActiveKindStateTy
  have hInit := gdh1KeyKindInitC_size_le S b
  have hFin := gdh1KeyKindFinishCH_size_le S b
  obtain ⟨hbSent, hbSig, hbOn, hbOff, hbFg, _, _, hbAvl⟩ := bits_fuels_le_stepCostBudget S b
  have hRo := gdhKindRoArm_size_le S f
  obtain ⟨hN1, hN3, hN4, hN2, hN9, hN12, hN13, hN14⟩ := gdhNoFgLegs_size_le f.kOn
  obtain ⟨hSI, hSaO, hSaN⟩ := gdhSessLegsH_size_le S f
  have hS5 := hSI true; have hS6 := hSI false
  obtain ⟨hP1, hPP, hPT, hPS, hP5b, hP7b, hPV0⟩ :=
    keyIndPayExprs_size_le S (A := A) S.N_send_opk S.N_opk
  obtain ⟨_, _, _, _, hP6b, hP8b, _⟩ :=
    keyIndPayExprs_size_le S (A := A) S.N_send_no_opk S.N_no_opk
  have hA1 := (liftSigDdhNoFgArm_size_le S (aop (.finVal S.N_id) .v0)
    (gdhKindInitPrinLeg f.kOn)).trans (Nat.add_le_add_right (Nat.add_le_add hN1 hP1) 20)
  have hA2 := (liftSigDdhNoFgArm_size_le S (aop (.finVal S.N_id) .v0)
    (gdhWrapDelegNoFgLeg fun pa sm bSt u => wrapBase2 pa sm (corruptB f.kOn bSt u))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN2 hP1) 20)
  have hA3 := (liftSigDdhNoFgArm_size_le S (finPairToNatE S.N_id S.N_recv .v0)
    (gdhKindGenSpkLegH f.kOn)).trans (Nat.add_le_add_right (Nat.add_le_add hN3 hPP) 20)
  have hA4 := (liftSigDdhNoFgArm_size_le S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0)
    (gdhKindGenOpkLeg f.kOn)).trans (Nat.add_le_add_right (Nat.add_le_add hN4 hPT) 20)
  have hA5 := (liftSigDdhSessArm_size_le S (initPayToNatE S.N_send_opk S .v0)
    (gdhKindInitiateSessLegH S f true)).trans (Nat.add_le_add_right (Nat.add_le_add hS5 hP5b) 40)
  have hA6 := (liftSigDdhSessArm_size_le S (initPayToNatE S.N_send_no_opk S .v0)
    (gdhKindInitiateSessLegH S f false)).trans (Nat.add_le_add_right (Nat.add_le_add hS6 hP6b) 40)
  have hA7 := (liftSigDdhSessArm_size_le S (accPayToNatE S.N_opk S .v0)
    (gdhKindAcceptOpkSessLegH S f)).trans (Nat.add_le_add_right (Nat.add_le_add hSaO hP7b) 40)
  have hA8 := (liftSigDdhSessArm_size_le S (accPayToNatE S.N_no_opk S .v0)
    (gdhKindAcceptNoOpkSessLegH S f)).trans (Nat.add_le_add_right (Nat.add_le_add hSaN hP8b) 40)
  have hA9 := (liftSigDdhNoFgArm_size_le S (finSidToNatExpr S .v0)
    (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (testB f.kOn bSt sid))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN9 hPS) 20)
  have hA11 : (Comp.ret (I := pqSigAndDdhIface) (Γ := .unit :: [A, (pqKeyIndCodec S).Q])
      (.pair (atomicRNoneE (S := S)) .v1)).size ≤ 20 := by
    simp only [atomicRNoneE, Comp.size, Expr.size, Expr.v1, pqAtomicOps, atomicPureOps]; omega
  have hA12 := (liftSigDdhNoFgArm_size_le S (finSidToNatExpr S .v0)
    (gdhWrapDelegNoFgLeg fun pa sm bSt sid => wrapBase2 pa sm (revealB f.kOn bSt sid))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN12 hPS) 20)
  have hA13 := (liftSigDdhNoFgArm_size_le S
    (.v0 : Expr pqAtomicOps [PB 32, A, (pqKeyIndCodec S).Q] (PB 32))
    (gdhWrapDelegNoFgLeg fun pa sm bSt sk => wrapSim2 pa (registerGdhB sm bSt sk))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN13 hPV0) 20)
  have hA14 := (liftSigDdhNoFgArm_size_le S (finPairToNatE S.N_id S.N_recv .v0)
    (gdhWrapDelegNoFgLeg fun pa sm bSt x => wrapBase2 pa sm (revealSpkB f.kOn bSt x))).trans
    (Nat.add_le_add_right (Nat.add_le_add hN14 hPP) 20)
  have hHdl : (gdh1KeyKindHandleCH S b).size ≤
      8 * bits (avlHeightCap f.kAvl) + 320 * bits f.kFg + 2600 * bits f.kOn + 405000 := by
    unfold gdh1KeyKindHandleCH; dsimp only; rw [dispatchKeyIndQ_size_eq]
    have hv1 : (.v1 : Expr pqAtomicOps [A, (pqKeyIndCodec S).Q] _).size = 1 := rfl
    dsimp only [f, A] at *; omega
  have hBud : 450000 ≤ reductionSizeBudget := by decide
  dsimp only [CostedReduction.size, fgKeyInd1KeyGapDhKindAtomicProgH, f] at *
  generalize bits (stepCostBudget S b) = bSB at *
  omega

end

end Computational.Proofs.WordRAM.Form1.KeyIndKindHSize
