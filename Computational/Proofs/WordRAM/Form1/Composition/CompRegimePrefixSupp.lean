/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.AtomicLiftDefs
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.LocalSessionStep
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.DescBits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.FsSim2Base

/-!
# Unified Relational `SuppE`/`SuppC`/`SuppE2E`/`SuppC2E` Engine (`CompRegimePrefixSupp`)

Single-pass engine proving `PrefixKeyLenInv`, `PrefixListClamps`, `PrefixKiRespLenInv`,
`PrefixHandleAnsPost`, `E2EDrvShort`, `PromoteSlotKPost`, and `haltedStepLocalSmGenC_insts_len_le`
across all 13 PQXDH branches, all 7 driver subprograms, and all 4 phases of `redsHalted.prefixRed`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp

@[local simp] private theorem any_env_get_zero {S₀ : _root_.ReductionDsl.Sig}
    {a : _root_.ReductionDsl.Ty S₀} {Γ : List (_root_.ReductionDsl.Ty S₀)}
    (x : a.denote) (ρ : _root_.ReductionDsl.Env Γ) :
    (_root_.ReductionDsl.Env.cons x ρ).get .zero = x := rfl

@[local simp] private theorem any_env_get_succ {S₀ : _root_.ReductionDsl.Sig}
    {a b : _root_.ReductionDsl.Ty S₀} {Γ : List (_root_.ReductionDsl.Ty S₀)}
    (x : a.denote) (ρ : _root_.ReductionDsl.Env Γ) (w : _root_.ReductionDsl.Var Γ b) :
    (_root_.ReductionDsl.Env.cons x ρ).get (.succ w) = ρ.get w := rfl

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (Bytes Primitives QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var
  atomicBaseSamplers atomicE2EOps atomicPureOps atomicSig bits bundleOfV bundleT drKeyOfV drKeyT
  e2eSessionTargetIface findML get_top2Ren hdrOfV hdrT keyIndQT keyIndRT keyIndRdec liftRen
  prefixCtxT sidT smQT)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (BV256 E2ECryptoOp E2EPureOp FinT PB e2eOps e2ePureOps e2eSig)
open CryptoVerification.E2E.Costed renaming keyIndRT → kiRT, keyIndQT → kiQT, sidT → e2eSidT,
  hdrT → e2eHdrT, drKeyT → e2eDrKeyT, bundleT → e2eBndT, prefixCtxT → e2ePrefixCtxT,
  smQT → e2eSmQT, smRT → e2eSmRT, GhostStT → e2eGhostStT, e2eSessionTargetIface → e2eSessIface
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (haltedDrStepOps prefixSubprogramsHalted
  redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhBaseMirrorE bhE2EMirrorE drvBase drvCorrPrins
  drvRevSpks e2eDrvStateTy e2eMirrorBaseTy kqAsGenOPK? kqAsGenSPK? kqAsInitPrin? kqAsInitiateNoOPK?
  kqAsInitiateOPK? kqInitSend? kqR1 kqR2 kqR3 kqR4 kqR5 krAsBundleResp? krAsHdrResp?
  krAsInitPrinResp? krAsPkResp? krR1 krR2 krR3 krR4 krR5 mbBundles mbOpks mbPrins mbSends miSetGsE
  optSumLeft? optSumRight? optZipE sumLeft? sumRight?)
open Computational.Proofs.E2E.Dsl.E2EStateRepr renaming listGetOptE → reprListGetOptE
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListSetE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps atomicSmQT atomicSmRT
  haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftE)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (finishLocalSmE2EE finishLocalSmInTy
  prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy prepLocalSmOutTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvSetBitHaltedE drvTy emptyDrvStateHaltedE
  extSmStepHaltedC kiStepBodyClampedC kiStepHaltedClampedC localStartBodyClampedC
  localStartHaltedClampedC promoteSlotKHaltedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castExpr lift1Comp lift1Expr
  lift1Expr_eval liftE2EExpr liftE2EExpr_eval liftE2EOp liftSessionComp)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (emptySmRespE)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux renaming listGetOptE → locListGetOptE,
  listSetE → locListSetE
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetBitE drvSetStE e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealBodyClampedG pqxdh1KeyRealStepClampedC
  pqxdh1KeyRealStepClampedG pqxdhRevealSpkStepC pqxdhRevealSpkStepG pqxdhTestStepC pqxdhTestStepG)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel initiateNoOpkBFuel initiateOpkBFuel natEqE
  registerB revealBFuel revealDh1KeyRealB revealSpkBFuel ro1KeyRealB testBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (Ext acceptKeysC bePqPk bePqSig bePqSk beSetRevE
  beSpkPk beSpkSig beSpkSk bindV bndIkB bndOpkB bndPqB bndPqId bndSpkB bndSpkId caseOptV
  checkSeenEFuel e2eInitiatorEntryTy e2eKeyIndStateTy e2eRespEntryTy eCaseOpt eFind eLet eMap
  env_get_succ env_get_zero eval_v_cons eval_v_refl ext_refl_wk ext_step_wk finValE findMV hdrEkA
  hdrIkA hdrOpkId hdrPqId hdrSpkId ieEkSk ieFresh ieHdr ieHonPeer ieOpkHon iePeerIk iePeerOpk
  iePeerPq iePeerSpk iePqHon ieRand ieReal ieRev ieSetRandE ieSetRevE ieSetTestedE ieSid ieSpkHon
  stepAIface
  ieTested isNoneE isSomeE letV mkStepAPqxdhHooks oePk oeSetConsE optMapE partnerRandKeyCFuel peIkPk
  peSec0 peSecSign peSetCorrE peSignPk rAcceptFreshE rBundleE rCorrE rDrKeyE rHdrE rInitPrinE
  rInitUnfreshE rNoneE rPkE rSpkSkE reHdr reIk reOpk rePq reRand reReal reRev reSendHon reSetRandE
  reSetRevE reSetTestedE reSid reSpk reTested recordRespCFuel rsE sBytes32C sDrKey96C sKemKeyGenC
  setAcceptNoOpkE setAcceptOpkE setAdvE setOpkE setPrinE setRespE setSessE setSpkE stAdv stOpk
  stPrin stResp stSecb stSeen stSess stSpk v)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted
  prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (extSmStepC finishStartSpkC promoteSlotKE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhE2EGuardE drvB drvInstMeta drvInsts
  drvSetInstMetaE drvSetInstsAndMetaE drvSetInstsAndPausedE drvSt finishStartSlotE
  finishStartSpkGenE listSnocE miHdr miIdA miIdB miSid miSpkCoins optPu32EqE)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux renaming listSetE → startListSetE,
  miSetGsE → startMiSetGsE
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftEnv liftEnv_get liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar pullEnv renComp renExpr renExpr_eval wk1Comp wk1Expr
  wk1Ren)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree
  withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2ePbTake e2eRawTbl modelRawTbl pqxdhRawEntry
  pqxdhRawPost)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono bits_two_pow natToBits_length_le_bits)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (liftE_of_qFree
  qFree_castExpr qFree_renExpr)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindKeyIndCodecSat (encode_nat_len)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (bundle32OkPureE
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded pbytesLen32PureOp qEncBundle32OkPureE)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (PSuppNF
  gsupp_compUnInl2_inlR lowerPrefixOpC prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixKeyLenInv PrefixStateSem prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  liftVal_unliftVal unliftVal)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn liftPureRed2
  prefixLiftIface)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl wireEval_renameM)

/-! ## §1. Core Invariant Definitions & Relational `SuppE`/`SuppC` Engine -/

@[expose] def DrKeyLen32 (dk : List UInt8 × (List UInt8 × List UInt8)) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

@[expose] def PrefixListClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  s.1.2.2.2.1.length ≤ nInst + 1 ∧ s.1.2.2.2.2.1.length ≤ nInst + 1 ∧ s.2.length ≤ nInst + 1

@[expose] def DrvInstClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (d : (drvTy S ℓ Pt).denote) : Prop :=
  d.2.2.2.1.length ≤ nInst + 1 ∧ d.2.2.2.2.1.length ≤ nInst + 1

@[expose] def PrefixKeyLenAndClamps {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1 ∧
    PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst s

@[expose] def PrefixKiRespLenInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.1.length ≤ 32) ∧
    (∀ s ∈ st.2.2.2.2.1,
      DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
    (∀ r ∈ st.2.2.2.2.2.1,
      DrKeyLen32 r.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 r.2.2.2.2.2.2.2.2.1)

@[expose] def SigmaKiRespLenInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) s.1.2.2.2.2.2.1

@[expose] def PrefixKeyAndKiRespInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (nInst : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKeyLenAndClamps nInst s ∧ SigmaKiRespLenInv s

section SuppEngine

/-- Exact `gsupp` identity between all four active phases of `liftPureRed2 MP (withCodec2Sat w
(reSampR2 f R₀))` on `prefixLiftIface` and `lowerPrefixOpC` on `prefixOpIface`. -/
theorem liftPureRed2_phases_gsupp_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (R₀ : TwoStageCostedReduction
      (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) :
    let Rp := liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.init ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.init) ρ)) ∧
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.handlePre ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.handlePre) ρ)) ∧
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.resume ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.resume) ρ)) ∧
    (∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w hw0) A (wireEval Rp.handlePost ρ) =
      gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 R₀.handlePost) ρ)) :=
  ⟨fun ρ => gsupp_compUnInl2_inlR MP A _ ρ, fun ρ => gsupp_compUnInl2_inlR MP A _ ρ,
   fun ρ => gsupp_compUnInl2_inlR MP A _ ρ, fun ρ => gsupp_compUnInl2_inlR MP A _ ρ⟩

@[expose] def OpPostVal {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') (o : O.Op) (v : (O.cod o).denote) : Prop :=
  if h : (tbl o).isSome then
    ∃ (x : (O.dom o).denote) (r : ((tbl o).get h).raw.denote),
      v = ((tbl o).get h).post.eval (.cons r (.cons x .nil))
  else True

@[expose] def SuppEBy {S₀ : Sig} {O : Ops S₀}
    (isP : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool)
    (opPost : (o : O.Op) → (O.cod o).denote → Prop) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Expr O Γ t → Env Γ → t.denote → Prop
  | _, _, .var x, ρ, v => v = ρ.get x
  | _, _, .pair a b, ρ, v => ∃ va vb, SuppEBy isP opPost a ρ va ∧ SuppEBy isP opPost b ρ vb ∧ v = (va, vb)
  | _, _, .fst a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = va.1
  | _, _, .snd a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = va.2
  | _, _, .inl a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = .inl va
  | _, _, .inr a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = .inr va
  | _, _, .none, _, v => v = none
  | _, _, .some a, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ v = some va
  | _, _, .letE a b, ρ, v => ∃ va, SuppEBy isP opPost a ρ va ∧ SuppEBy isP opPost b (.cons va ρ) v
  | _, _, .ite c a b, ρ, v =>
      ∃ vc, SuppEBy isP opPost c ρ vc ∧ (if vc then SuppEBy isP opPost a ρ v else SuppEBy isP opPost b ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, SuppEBy isP opPost e ρ ve ∧ match ve with
        | none => SuppEBy isP opPost n ρ v
        | some x => SuppEBy isP opPost s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, SuppEBy isP opPost e ρ ve ∧ match ve with
        | .inl x => SuppEBy isP opPost l (.cons x ρ) v
        | .inr y => SuppEBy isP opPost r (.cons y ρ) v
  | _, _, .appendL K a b, ρ, v =>
      ∃ va vb, SuppEBy isP opPost a ρ va ∧ SuppEBy isP opPost b ρ vb ∧ v = (va ++ vb).take K
  | _, _, .op o a, ρ, v => if isP (.op o a) then v = (Expr.op o a).eval ρ else opPost o v
  | _, _, e, ρ, v => if isP e then v = e.eval ρ else True

abbrev SuppE {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  SuppEBy (fun e => qFree tbl e) (OpPostVal tbl) e ρ v

@[expose] def SuppCBy {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    (suppE : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → t.denote → Prop) :
    {Γ : List (Ty S₀)} → {t : Ty S₀} → Comp O I Γ t → Env Γ → t.denote → Prop
  | _, _, .ret e, ρ, v => suppE e ρ v
  | _, _, .bind c k, ρ, v => ∃ vc, SuppCBy suppE c ρ vc ∧ SuppCBy suppE k (.cons vc ρ) v
  | _, _, .ite b c d, ρ, v =>
      ∃ vb, suppE b ρ vb ∧ (if vb then SuppCBy suppE c ρ v else SuppCBy suppE d ρ v)
  | _, _, .caseOpt e n s, ρ, v =>
      ∃ ve, suppE e ρ ve ∧ match ve with
        | none => SuppCBy suppE n ρ v
        | some x => SuppCBy suppE s (.cons x ρ) v
  | _, _, .caseSum e l r, ρ, v =>
      ∃ ve, suppE e ρ ve ∧ match ve with
        | .inl x => SuppCBy suppE l (.cons x ρ) v
        | .inr y => SuppCBy suppE r (.cons y ρ) v
  | _, _, .findM K l _, ρ, v => ∃ vl, suppE l ρ vl ∧ ∀ x, v = some x → x ∈ vl.take K
  | _, _, _, _, _ => True

abbrev SuppC {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} (tbl : OpQTbl O T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  SuppCBy (SuppE tbl) c ρ v

section SuppDestructors
variable {S₀ : Sig} {O : Ops S₀}
  {isP : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool}
  {opPost : (o : O.Op) → (O.cod o).denote → Prop}

private theorem suppEBy_var {Γ t} {x : Var Γ t} {ρ : Env Γ} {v : t.denote}
    (h : SuppEBy isP opPost (.var x) ρ v) : v = ρ.get x := h

private theorem suppEBy_pair {Γ a b} {x : Expr O Γ a} {y : Expr O Γ b} {ρ : Env Γ} {v : (Ty.prod a b).denote}
    (h : SuppEBy isP opPost (.pair x y) ρ v) :
    ∃ va vb, SuppEBy isP opPost x ρ va ∧ SuppEBy isP opPost y ρ vb ∧ v = (va, vb) := h

private theorem suppEBy_fst {Γ a b} {x : Expr O Γ (.prod a b)} {ρ : Env Γ} {v : a.denote}
    (h : SuppEBy isP opPost (.fst x) ρ v) :
    ∃ va, SuppEBy isP opPost x ρ va ∧ v = va.1 := h

private theorem suppEBy_inl {Γ a b} {x : Expr O Γ a} {ρ : Env Γ} {v : (Ty.sum a b).denote}
    (h : SuppEBy isP opPost (.inl x) ρ v) :
    ∃ va, SuppEBy isP opPost x ρ va ∧ v = .inl va := h

private theorem suppEBy_inr {Γ a b} {x : Expr O Γ b} {ρ : Env Γ} {v : (Ty.sum a b).denote}
    (h : SuppEBy isP opPost (.inr x) ρ v) :
    ∃ va, SuppEBy isP opPost x ρ va ∧ v = .inr va := h

private theorem suppEBy_letE {Γ a b} {x : Expr O Γ a} {y : Expr O (a :: Γ) b} {ρ : Env Γ} {v : b.denote}
    (h : SuppEBy isP opPost (.letE x y) ρ v) :
    ∃ va, SuppEBy isP opPost x ρ va ∧ SuppEBy isP opPost y (.cons va ρ) v := h

private theorem suppEBy_ite {Γ t} {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : SuppEBy isP opPost (.ite c a b) ρ v) :
    ∃ vc, SuppEBy isP opPost c ρ vc ∧ (if vc then SuppEBy isP opPost a ρ v else SuppEBy isP opPost b ρ v) := h

private theorem suppEBy_caseOpt {Γ a t} {e : Expr O Γ (.opt a)} {n : Expr O Γ t} {s : Expr O (a :: Γ) t}
    {ρ : Env Γ} {v : t.denote} (h : SuppEBy isP opPost (.caseOpt e n s) ρ v) :
    ∃ ve, SuppEBy isP opPost e ρ ve ∧ match ve with
      | none => SuppEBy isP opPost n ρ v
      | some x => SuppEBy isP opPost s (.cons x ρ) v := h

private theorem suppEBy_caseSum {Γ a b t} {e : Expr O Γ (.sum a b)} {l : Expr O (a :: Γ) t}
    {r : Expr O (b :: Γ) t} {ρ : Env Γ} {v : t.denote} (h : SuppEBy isP opPost (.caseSum e l r) ρ v) :
    ∃ ve, SuppEBy isP opPost e ρ ve ∧ match ve with
      | .inl x => SuppEBy isP opPost l (.cons x ρ) v
      | .inr y => SuppEBy isP opPost r (.cons y ρ) v := h

private theorem suppCBy_ret {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {suppE : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → t.denote → Prop}
    {Γ t} {e : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : SuppCBy (I := I) suppE (.ret e) ρ v) : suppE e ρ v := h

private theorem suppCBy_bind {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {suppE : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → t.denote → Prop}
    {Γ a b} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {v : b.denote}
    (h : SuppCBy (I := I) suppE (.bind c k) ρ v) :
    ∃ vc, SuppCBy suppE c ρ vc ∧ SuppCBy suppE k (.cons vc ρ) v := h

private theorem suppCBy_ite {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {suppE : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → t.denote → Prop}
    {Γ t} {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {v : t.denote}
    (h : SuppCBy (I := I) suppE (.ite b c d) ρ v) :
    ∃ vb, suppE b ρ vb ∧ (if vb then SuppCBy suppE c ρ v else SuppCBy suppE d ρ v) := h

private theorem suppCBy_caseOpt {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {suppE : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → t.denote → Prop}
    {Γ a t} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ρ : Env Γ} {v : t.denote} (h : SuppCBy (I := I) suppE (.caseOpt e n s) ρ v) :
    ∃ ve, suppE e ρ ve ∧ match ve with
      | none => SuppCBy suppE n ρ v
      | some x => SuppCBy suppE s (.cons x ρ) v := h

private theorem suppCBy_caseSum {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {suppE : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Env Γ → t.denote → Prop}
    {Γ a b t} {e : Expr O Γ (.sum a b)} {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t}
    {ρ : Env Γ} {v : t.denote} (h : SuppCBy (I := I) suppE (.caseSum e l r) ρ v) :
    ∃ ve, suppE e ρ ve ∧ match ve with
      | .inl x => SuppCBy suppE l (.cons x ρ) v
      | .inr y => SuppCBy suppE r (.cons y ρ) v := h

end SuppDestructors

private theorem suppEBy_eq_eval_of_pure {S₀ : Sig} {O : Ops S₀}
    (isP : ∀ {Γ : List (Ty S₀)} {t : Ty S₀}, Expr O Γ t → Bool)
    (opPost : (o : O.Op) → (O.cod o).denote → Prop)
    (hPair : ∀ {Γ a b} (x : Expr O Γ a) (y : Expr O Γ b), isP (.pair x y) = (isP x && isP y))
    (hFst : ∀ {Γ a b} (x : Expr O Γ (.prod a b)), isP (.fst x) = isP x)
    (hSnd : ∀ {Γ a b} (x : Expr O Γ (.prod a b)), isP (.snd x) = isP x)
    (hInl : ∀ {Γ a b} (x : Expr O Γ a), isP (.inl (u := b) x) = isP x)
    (hInr : ∀ {Γ a b} (x : Expr O Γ b), isP (.inr (t := a) x) = isP x)
    (hSome : ∀ {Γ a} (x : Expr O Γ a), isP (.some x) = isP x)
    (hLet : ∀ {Γ a b} (x : Expr O Γ a) (y : Expr O (a :: Γ) b), isP (.letE x y) = (isP x && isP y))
    (hIte : ∀ {Γ t} (c : Expr O Γ .bool) (x y : Expr O Γ t), isP (.ite c x y) = (isP c && isP x && isP y))
    (hOpt : ∀ {Γ a t} (x : Expr O Γ (.opt a)) (n : Expr O Γ t) (s : Expr O (a :: Γ) t),
      isP (.caseOpt x n s) = (isP x && isP n && isP s))
    (hSum : ∀ {Γ a b t} (x : Expr O Γ (.sum a b)) (l : Expr O (a :: Γ) t) (r : Expr O (b :: Γ) t),
      isP (.caseSum x l r) = (isP x && isP l && isP r))
    (hApp : ∀ {Γ a} (K : ℕ) (x y : Expr O Γ (.list a)), isP (.appendL K x y) = (isP x && isP y)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote},
      isP e = true → SuppEBy isP opPost e ρ v → v = e.eval ρ := by
  intro Γ t e; induction e with
  | var _ | none => exact fun _ _ _ hv => hv
  | unit => exact fun _ _ _ _ => rfl
  | pair _ _ iha ihb =>
      intro ρ _ h hv; rw [hPair] at h; obtain ⟨_, _, hva, hvb, rfl⟩ := hv
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h; exact Prod.ext (iha ρ ha hva) (ihb ρ hb hvb)
  | fst _ ih => intro ρ _ h hv; rw [hFst] at h; obtain ⟨_, ha, rfl⟩ := hv; exact congrArg Prod.fst (ih ρ h ha)
  | snd _ ih => intro ρ _ h hv; rw [hSnd] at h; obtain ⟨_, ha, rfl⟩ := hv; exact congrArg Prod.snd (ih ρ h ha)
  | inl _ ih => intro ρ _ h hv; rw [hInl] at h; obtain ⟨_, ha, rfl⟩ := hv; exact congrArg Sum.inl (ih ρ h ha)
  | inr _ ih => intro ρ _ h hv; rw [hInr] at h; obtain ⟨_, ha, rfl⟩ := hv; exact congrArg Sum.inr (ih ρ h ha)
  | some _ ih => intro ρ _ h hv; rw [hSome] at h; obtain ⟨_, ha, rfl⟩ := hv; exact congrArg some (ih ρ h ha)
  | letE _ _ iha ihb =>
      intro ρ _ h ⟨_, ha, hb⟩; rw [hLet] at h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
      rw [iha ρ h1 ha] at hb; exact ihb _ h2 hb
  | ite _ _ _ ihc iha ihb =>
      intro ρ _ h ⟨_, hvc, hbr⟩; rw [hIte] at h
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hca
      rw [ihc ρ hc hvc] at hbr; dsimp only [Expr.eval]
      split_ifs at hbr ⊢ <;> [exact iha ρ ha hbr; exact ihb ρ hb hbr]
  | caseOpt e _ _ ihe ihn ihs =>
      intro ρ _ h ⟨_, hve, hbr⟩; rw [hOpt] at h
      obtain ⟨he0, hs⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.1 he0
      rw [ihe ρ he hve] at hbr; dsimp only [Expr.eval]
      cases h' : e.eval ρ <;> rw [h'] at hbr
      · exact ihn ρ hn hbr
      · exact ihs _ hs hbr
  | caseSum e _ _ ihe ihl ihr =>
      intro ρ _ h ⟨_, hve, hbr⟩; rw [hSum] at h
      obtain ⟨he0, hr⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨he, hl⟩ := Bool.and_eq_true_iff.1 he0
      rw [ihe ρ he hve] at hbr; dsimp only [Expr.eval]
      cases h' : e.eval ρ <;> rw [h'] at hbr
      · exact ihl _ hl hbr
      · exact ihr _ hr hbr
  | appendL _ _ _ iha ihb =>
      intro ρ _ h hv; rw [hApp] at h; obtain ⟨_, _, ha, hb, rfl⟩ := hv
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h; rw [iha ρ h1 ha, ihb ρ h2 hb]; rfl
  | op _ _ _ | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro _ _ h hv; simp only [SuppEBy, h, ↓reduceIte] at hv; exact hv

private theorem suppE_eval_of_qFree {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ),
      qFree tbl e = true → SuppE tbl e ρ (e.eval ρ)
  | _, _, .var _, _, _ | _, _, .none, _, _ => rfl
  | _, _, .pair a b, ρ, h | _, _, .appendL _ a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, b.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b ρ hb, rfl⟩
  | _, _, .fst a, ρ, h | _, _, .snd a, ρ, h | _, _, .inl a, ρ, h
  | _, _, .inr a, ρ, h | _, _, .some a, ρ, h => ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ h, rfl⟩
  | _, _, .letE a b, ρ, h => by
      obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.1 h
      exact ⟨a.eval ρ, suppE_eval_of_qFree tbl a ρ ha, suppE_eval_of_qFree tbl b _ hb⟩
  | _, _, .ite c a b, ρ, h => by
      obtain ⟨hca, hb⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.1 hca
      refine ⟨c.eval ρ, suppE_eval_of_qFree tbl c ρ hc, ?_⟩; dsimp only [Expr.eval]
      split_ifs <;> [exact suppE_eval_of_qFree tbl a ρ ha; exact suppE_eval_of_qFree tbl b ρ hb]
  | _, _, .caseOpt e n s, ρ, h => by
      obtain ⟨he0, hs⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨he, hn⟩ := Bool.and_eq_true_iff.1 he0
      refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ he, ?_⟩; dsimp only [Expr.eval]
      cases e.eval ρ <;> [exact suppE_eval_of_qFree tbl n ρ hn; exact suppE_eval_of_qFree tbl s _ hs]
  | _, _, .caseSum e l r, ρ, h => by
      obtain ⟨he0, hr⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨he, hl⟩ := Bool.and_eq_true_iff.1 he0
      refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ he, ?_⟩; dsimp only [Expr.eval]
      cases e.eval ρ <;> [exact suppE_eval_of_qFree tbl l _ hl; exact suppE_eval_of_qFree tbl r _ hr]
  | _, _, .op _ _, _, h | _, _, .unit, _, h | _, _, .bool _, _, h | _, _, .nat _, _, h
  | _, _, .nil, _, h | _, _, .add _ _, _, h | _, _, .sub _ _, _, h | _, _, .mulK _ _, _, h
  | _, _, .divK _ _, _, h | _, _, .modK _ _, _, h | _, _, .lt _ _, _, h | _, _, .eqN _ _, _, h
  | _, _, .not _, _, h | _, _, .and _ _, _, h | _, _, .cons _ _, _, h | _, _, .len _, _, h
  | _, _, .take _ _, _, h | _, _, .findB _ _ _, _, h | _, _, .anyB _ _ _, _, h
  | _, _, .mapB _ _ _, _, h | _, _, .foldrB _ _ _ _, _, h | _, _, .tconst _, _, h
  | _, _, .tget _ _, _, h | _, _, .tset _ _ _, _, h => by simp [SuppE, SuppEBy, h]

theorem suppE_eq_eval_of_qFree {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote}
    (h : qFree tbl e = true) (hv : SuppE tbl e ρ v) : v = e.eval ρ :=
  suppEBy_eq_eval_of_pure (fun e => qFree tbl e) (OpPostVal tbl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    e ρ h hv

section LiftSuppHelpers

variable {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
  (A₀ : AnsPred (withOpQ I E tbl stbl))

private theorem wireEval_wk1_eq {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a t : Ty S₀}
    (c : Comp O I₀ Γ t) (x : a.denote) (ρ : Env Γ) :
    wireEval (Comp.wk1 (a := a) c) (.cons x ρ) = wireEval c ρ :=
  wireEval_renameM c (fun _ _ => rfl)

private theorem wireEval_rn1_eq {I₀ : Iface S₀ T} {Γ : List (Ty S₀)} {a b t : Ty S₀}
    (c : Comp O I₀ (a :: Γ) t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    wireEval (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))) (.cons x (.cons y ρ)) = wireEval c (.cons x ρ) :=
  wireEval_renameM c (fun ⦃_⦄ w => by cases w <;> rfl)

private theorem gsupp_liftE_of_qFree_eq {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote} (hqf : qFree tbl e = true)
    (hv : v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ)) : SuppE tbl e ρ v := by
  rw [liftE_of_qFree I E tbl stbl e hqf] at hv; rw [mem_gsupp_pure hv]; exact suppE_eval_of_qFree tbl e ρ hqf

private theorem gsupp_liftE_sub_suppE :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ) → SuppE tbl e ρ v := by
  have hUn : ∀ {Γ a b} (e : Expr O Γ b) (aE : Expr O Γ a) (f : a.denote → b.denote) (ρ : Env Γ) {v},
      (qFree tbl e = false → wireEval (liftE I E tbl stbl e) ρ = (wireEval (liftE I E tbl stbl aE) ρ >>= fun va => pure (f va))) →
      (∀ va, SuppE tbl aE ρ va → v = f va → SuppE tbl e ρ v) →
      (∀ {va}, va ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl aE) ρ) → SuppE tbl aE ρ va) →
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ) → SuppE tbl e ρ v := by
    intro Γ a b e aE f ρ v hDef hPost iha hv
    by_cases hqf : qFree tbl e = true
    · exact gsupp_liftE_of_qFree_eq I E tbl stbl A₀ e ρ hqf hv
    · rw [hDef (Bool.eq_false_iff.mpr hqf)] at hv
      obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv; exact hPost va (iha hva) (mem_gsupp_pure hv)
  have hBin : ∀ {Γ a b c} (e : Expr O Γ c) (aE : Expr O Γ a) (bE : Expr O Γ b)
      (f : a.denote → b.denote → c.denote) (ρ : Env Γ) {v},
      (qFree tbl e = false → wireEval (liftE I E tbl stbl e) ρ =
        (wireEval (liftE I E tbl stbl aE) ρ >>= fun va => wireEval (liftE I E tbl stbl bE) ρ >>= fun vb => pure (f va vb))) →
      (∀ va vb, SuppE tbl aE ρ va → SuppE tbl bE ρ vb → v = f va vb → SuppE tbl e ρ v) →
      (∀ {va}, va ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl aE) ρ) → SuppE tbl aE ρ va) →
      (∀ {vb}, vb ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl bE) ρ) → SuppE tbl bE ρ vb) →
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ) → SuppE tbl e ρ v := by
    intro Γ a b c e aE bE f ρ v hDef hPost iha ihb hv
    by_cases hqf : qFree tbl e = true
    · exact gsupp_liftE_of_qFree_eq I E tbl stbl A₀ e ρ hqf hv
    · rw [hDef (Bool.eq_false_iff.mpr hqf)] at hv
      obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv; obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
      exact hPost va vb (iha hva) (ihb hvb) (mem_gsupp_pure hv)
  have hCatch : ∀ {Γ t} (e : Expr O Γ t) (ρ : Env Γ) {v},
      SuppE tbl e ρ v = (if qFree tbl e then v = e.eval ρ else True) →
      v ∈ gsupp (withOpQ I E tbl stbl) A₀ (wireEval (liftE I E tbl stbl e) ρ) → SuppE tbl e ρ v := by
    intro Γ t e ρ v hS hv
    rw [hS]; by_cases hqf : qFree tbl e = true
    · rw [liftE_of_qFree I E tbl stbl e hqf] at hv; simp only [hqf, ↓reduceIte]; exact mem_gsupp_pure hv
    · simp [hqf]
  intro Γ t e; induction e with
  | var _ | none => exact fun _ _ hv => mem_gsupp_pure hv
  | pair a b iha ihb =>
      exact fun ρ _ => hBin (.pair a b) a b Prod.mk ρ
        (fun h => by simp only [liftE, guardQ, h, Bool.false_eq_true, ↓reduceIte, wireEval, wireEval_wk1_eq, Expr.eval, Env.get])
        (fun va vb ha hb h => ⟨va, vb, ha, hb, h⟩) (iha ρ) (ihb ρ)
  | appendL K a b iha ihb =>
      exact fun ρ _ => hBin (.appendL K a b) a b (fun x y => (x ++ y).take K) ρ
        (fun h => by simp only [liftE, guardQ, h, Bool.false_eq_true, ↓reduceIte, wireEval, wireEval_wk1_eq, Expr.eval, Env.get])
        (fun va vb ha hb h => ⟨va, vb, ha, hb, h⟩) (iha ρ) (ihb ρ)
  | fst a ih | snd a ih | inl a ih | inr a ih | some a ih =>
      exact fun ρ _ => hUn _ a _ ρ
        (fun h => by simp only [liftE, guardQ, h, Bool.false_eq_true, ↓reduceIte, wireEval, Expr.eval, Env.get])
        (fun va ha h => ⟨va, ha, h⟩) (ih ρ)
  | letE a b iha ihb =>
      intro ρ _ hv; by_cases hqf : qFree tbl (.letE a b) = true
      · exact gsupp_liftE_of_qFree_eq I E tbl stbl A₀ _ ρ hqf hv
      · rw [liftE, guardQ, Bool.eq_false_iff.mpr hqf] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨va, hva, hv⟩ := mem_gsupp_bind hv; exact ⟨va, iha ρ hva, ihb (.cons va ρ) hv⟩
  | ite c a b ihc iha ihb =>
      intro ρ _ hv; by_cases hqf : qFree tbl (.ite c a b) = true
      · exact gsupp_liftE_of_qFree_eq I E tbl stbl A₀ _ ρ hqf hv
      · rw [liftE, guardQ, Bool.eq_false_iff.mpr hqf] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv; refine ⟨vc, ihc ρ hvc, ?_⟩
        cases vc <;> (simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢; rw [wireEval_wk1_eq] at hv)
        · exact ihb ρ hv
        · exact iha ρ hv
  | caseOpt e n s ihe ihn ihs =>
      intro ρ _ hv; by_cases hqf : qFree tbl (.caseOpt e n s) = true
      · exact gsupp_liftE_of_qFree_eq I E tbl stbl A₀ _ ρ hqf hv
      · rw [liftE, guardQ, Bool.eq_false_iff.mpr hqf] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv; refine ⟨ve, ihe ρ hve, ?_⟩
        cases ve <;> simp only [Expr.eval, Env.get] at hv
        · rw [wireEval_wk1_eq] at hv; exact ihn ρ hv
        · rw [wireEval_rn1_eq] at hv; exact ihs _ hv
  | caseSum e l r ihe ihl ihr =>
      intro ρ _ hv; by_cases hqf : qFree tbl (.caseSum e l r) = true
      · exact gsupp_liftE_of_qFree_eq I E tbl stbl A₀ _ ρ hqf hv
      · rw [liftE, guardQ, Bool.eq_false_iff.mpr hqf] at hv
        simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv; refine ⟨ve, ihe ρ hve, ?_⟩
        cases ve <;> (simp only [Expr.eval, Env.get] at hv; rw [wireEval_rn1_eq] at hv)
        · exact ihl _ hv
        · exact ihr _ hv
  | op o a _ =>
      intro ρ _ hv; by_cases hqf : qFree tbl (.op o a) = true
      · exact gsupp_liftE_of_qFree_eq I E tbl stbl A₀ _ ρ hqf hv
      · simp only [SuppE, SuppEBy, OpPostVal, hqf]; by_cases ho : (tbl o).isSome = true
        · rw [liftE] at hv; simp only [ho, ↓reduceDIte] at hv ⊢
          dsimp only [wireEval, withOpQ, OpQ.postE] at hv
          obtain ⟨va, -, hv⟩ := mem_gsupp_bind hv; obtain ⟨r, -, hv⟩ := mem_gsupp_bind hv
          exact ⟨va, r, (mem_gsupp_pure hv).trans (Expr.renameM_eval ((tbl o).get ho).post (get_top2Ren r va ρ))⟩
        · simp [ho]
  | unit | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      exact fun ρ _ hv => hCatch _ ρ rfl hv

end LiftSuppHelpers

private theorem mem_gsupp_findML_some {S₀ : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S₀ T} (A₀ : AnsPred I) {α : Type}
    (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (xs : List α) {v : Option α}, v ∈ gsupp I A₀ (findML p xs) → ∀ x, v = some x → x ∈ xs
  | [], _, hv, _, hEq0 => by have h := mem_gsupp_pure hv; rw [hEq0] at h; cases h
  | y :: xs, _, hv, x, hEq0 => by
      dsimp only [findML] at hv; obtain ⟨b, -, hbr⟩ := mem_gsupp_bind hv
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbr
      · exact List.mem_cons.mpr (Or.inr (mem_gsupp_findML_some A₀ p xs hbr x hEq0))
      · have hEq := mem_gsupp_pure hbr; rw [hEq0] at hEq
        injection hEq with hxy; exact List.mem_cons.mpr (Or.inl hxy)

theorem gsupp_liftC_reSampC_sub_suppC {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S₀ T} (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl (reSampI I f) T') (A₀ : AnsPred (withOpQ (reSampI I f) E tbl stbl)) :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ) {v : t.denote},
      v ∈ gsupp (withOpQ (reSampI I f) E tbl stbl) A₀
        (wireEval (liftC (reSampI I f) E tbl stbl (reSampC f c)) ρ) →
      SuppC tbl c ρ v
  | _, _, .ret e, ρ, _, hv => gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ e ρ hv
  | _, _, .bind c k, ρ, _, hv => by
      dsimp only [reSampC, liftC, wireEval] at hv; obtain ⟨vc, hvc, hv⟩ := mem_gsupp_bind hv
      exact ⟨vc, gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ c ρ hvc,
        gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ k (.cons vc ρ) hv⟩
  | _, _, .ite b c d, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv; by_cases hqf : qFree tbl b = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        refine ⟨b.eval ρ, suppE_eval_of_qFree tbl b ρ hqf, ?_⟩
        split_ifs at hv ⊢ <;>
          [exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ c ρ hv;
           exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ d ρ hv]
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vb, hvb, hv⟩ := mem_gsupp_bind hv
        refine ⟨vb, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ b ρ hvb, ?_⟩
        cases vb <;> (simp only [Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte] at hv ⊢; rw [wireEval_wk1_eq] at hv)
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ d ρ hv
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ c ρ hv
  | _, _, .caseOpt e n s, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv; by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hOpt : e.eval ρ <;> rw [hOpt] at hv
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ n ρ hv
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ s _ hv
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve <;> simp only [Expr.eval, Env.get] at hv
        · rw [wireEval_wk1_eq] at hv; exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ n ρ hv
        · rw [wireEval_rn1_eq] at hv; exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ s _ hv
  | _, _, .caseSum e l r, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv; by_cases hqf : qFree tbl e = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        refine ⟨e.eval ρ, suppE_eval_of_qFree tbl e ρ hqf, ?_⟩
        cases hSum : e.eval ρ <;> rw [hSum] at hv
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ l _ hv
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ r _ hv
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨ve, hve, hv⟩ := mem_gsupp_bind hv
        refine ⟨ve, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ e ρ hve, ?_⟩
        cases ve <;> (simp only [Expr.eval, Env.get] at hv; rw [wireEval_rn1_eq] at hv)
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ l _ hv
        · exact gsupp_liftC_reSampC_sub_suppC f E tbl stbl A₀ r _ hv
  | _, _, .findM K l _, ρ, _, hv => by
      dsimp only [reSampC, liftC] at hv; by_cases hqf : qFree tbl l = true
      · rw [hqf] at hv; simp only [↓reduceIte, wireEval] at hv
        exact ⟨l.eval ρ, suppE_eval_of_qFree tbl l ρ hqf, mem_gsupp_findML_some A₀ _ ((l.eval ρ).take K) hv⟩
      · rw [Bool.eq_false_iff.mpr hqf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, wireEval] at hv
        obtain ⟨vl, hvl, hv⟩ := mem_gsupp_bind hv
        exact ⟨vl, gsupp_liftE_sub_suppE (reSampI I f) E tbl stbl A₀ l ρ hvl, mem_gsupp_findML_some A₀ _ (vl.take K) hv⟩
  | _, _, .sample _ _, _, _, _ | _, _, .query _ _, _, _, _ | _, _, .iter _ _ _, _, _, _
  | _, _, .anyM _ _ _, _, _, _ | _, _, .mapM _ _ _, _, _, _
  | _, _, .consumeFirstM _ _ _ _, _, _, _ | _, _, .foldM _ _ _ _, _, _, _ => trivial

end SuppEngine

/-! ## §2. `SuppE2E` / `SuppC2E` & Lifting Bridges -/

section LiftE2ESupp

@[expose] def E2EPureExpr {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    {Γ : List (Ty (e2eSig ℓ))} → {t : Ty (e2eSig ℓ)} → Expr (e2eOps ℓ P C K decT encT) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op (Sum.inl _) a => E2EPureExpr a
  | _, _, .op (Sum.inr _) _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a => E2EPureExpr a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => E2EPureExpr a && E2EPureExpr b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => E2EPureExpr a && E2EPureExpr b && E2EPureExpr c

@[expose] def E2EOpPostVal {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (o : (e2eOps ℓ P C K decT encT).Op) → ((e2eOps ℓ P C K decT encT).cod o).denote → Prop
  | .inr (.inr .x25519Base), v => v.length ≤ 32
  | .inr (.inr .sigSign), v => v.length ≤ 64
  | .inr (.inr .kemKeyGen), v => v.1.length ≤ 1568 ∧ v.2.length ≤ 3168
  | .inr (.inr .kemEncaps), v => ∀ sc, v = some sc → sc.1.length ≤ 32 ∧ sc.2.length ≤ 1568
  | .inr (.inr .hkdfDerive96), v => DrKeyLen32 v
  | _, _ => True

abbrev SuppE2E {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  SuppEBy (fun e => E2EPureExpr e) E2EOpPostVal e ρ v

abbrev SuppC2E {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) I₀ Γ t) (ρ : Env Γ) (v : t.denote) : Prop :=
  SuppCBy (SuppE2E (Pt := Pt)) c ρ v

private theorem suppE2E_eq_eval_of_pure {ℓ : ℕ} {P : Primitives} {C : Crypto} {K : MlKem}
    {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) (ρ : Env Γ) {v : t.denote}
    (h : E2EPureExpr e = true) (hv : SuppE2E e ρ v) : v = e.eval ρ :=
  suppEBy_eq_eval_of_pure (fun e => E2EPureExpr e) E2EOpPostVal
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    e ρ h hv

section UnliftHelpers

variable {ℓ : ℕ} {Pt : Type}

private theorem unliftVal_id {t : Ty (e2eSig ℓ)} {x : (liftTy (Pt := Pt) t).denote}
    {y : t.denote} (h : HEq x y) : unliftVal (Pt := Pt) (t := t) x = y :=
  eq_of_heq ((cast_heq (liftTy_denote_eq (Pt := Pt) t) x).trans h)

private theorem unliftVal_liftVal {t : Ty (e2eSig ℓ)} (x : t.denote) :
    unliftVal (Pt := Pt) (liftVal (Pt := Pt) x) = x :=
  eq_of_heq ((cast_heq (liftTy_denote_eq t) (liftVal x)).trans (liftVal_heq x))

private theorem unliftVal_prod_fst {a b : Ty (e2eSig ℓ)} (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).1 = unliftVal (Pt := Pt) (t := a) p.1 := by
  have h := congrArg (fun z => unliftVal (Pt := Pt) (t := a) z.1) (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h; rw [unliftVal_liftVal] at h; exact h

private theorem unliftVal_prod_snd {a b : Ty (e2eSig ℓ)} (p : (liftTy (Pt := Pt) (.prod a b)).denote) :
    (unliftVal (Pt := Pt) (t := .prod a b) p).2 = unliftVal (Pt := Pt) (t := b) p.2 := by
  have h := congrArg (fun z => unliftVal (Pt := Pt) (t := b) z.2) (liftVal_unliftVal (Pt := Pt) (t := .prod a b) p)
  dsimp only [liftVal] at h; rw [unliftVal_liftVal] at h; exact h

private theorem unliftVal_prod_eta {a b : Ty (e2eSig ℓ)}
    (va : (liftTy (Pt := Pt) a).denote) (vb : (liftTy (Pt := Pt) b).denote) :
    unliftVal (Pt := Pt) (t := .prod a b) (va, vb) = (unliftVal va, unliftVal vb) :=
  Prod.ext (unliftVal_prod_fst (va, vb)) (unliftVal_prod_snd (va, vb))

private theorem unliftVal_appendL {a : Ty (e2eSig ℓ)} (K : ℕ)
    (va vb : (liftTy (Pt := Pt) (.list a)).denote) :
    unliftVal (Pt := Pt) (t := .list a) ((va ++ vb).take K) =
      (unliftVal (Pt := Pt) (t := .list a) va ++ unliftVal (Pt := Pt) (t := .list a) vb).take K := by
  conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) (t := .list a) va, ← liftVal_unliftVal (Pt := Pt) (t := .list a) vb]
  change unliftVal (Pt := Pt) (t := .list a) (List.take K ((unliftVal va).map liftVal ++ (unliftVal vb).map liftVal)) = _
  rw [← List.map_append, ← List.map_take]; exact unliftVal_liftVal (t := .list a) _

end UnliftHelpers

section RenSupp

variable {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')

private theorem pullEnv_eq_of_get :
    ∀ {Γ Δ : List (Ty S₀)} (f : ∀ {τ}, Var Γ τ → Var Δ τ) (ρ₁ : Env Γ) (ρ₂ : Env Δ),
      (∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) → pullEnv f ρ₂ = ρ₁
  | [], _, _, .nil, _, _ => rfl
  | _ :: _, _, f, .cons _ ρ₁, ρ₂, hf =>
      congrArg₂ Env.cons (hf .zero) (pullEnv_eq_of_get (fun x => f (.succ x)) ρ₁ ρ₂ fun y => hf (.succ y))

private theorem hf_cons {Γ Δ : List (Ty S₀)} {a : Ty S₀} {f : ∀ {τ}, Var Γ τ → Var Δ τ}
    {ρ₁ : Env Γ} {ρ₂ : Env Δ} (hf : ∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) (x : a.denote) :
    ∀ {τ} (z : Var (a :: Γ) τ),
      (Env.cons x ρ₂).get (Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftRen f z) =
        (Env.cons x ρ₁).get z
  | _, .zero => rfl
  | _, .succ y => hf y

private theorem suppE_renExpr_eq :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) {Δ : List (Ty S₀)}
      (f : ∀ {τ}, Var Γ τ → Var Δ τ) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
      (_ : ∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) (v : t.denote),
      SuppE tbl (renExpr f e) ρ₂ v ↔ SuppE tbl e ρ₁ v
  | _, _, .var x, _, f, _, _, hf, _ => by simp only [renExpr, SuppE, SuppEBy, hf x]
  | _, _, .none, _, _, _, _, _, _ => Iff.rfl
  | _, _, .pair a b, _, f, ρ₁, ρ₂, hf, _ | _, _, .appendL _ a b, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renExpr, SuppE, SuppEBy]
      exact exists_congr fun _ => exists_congr fun _ =>
        and_congr (suppE_renExpr_eq a f ρ₁ ρ₂ hf _) (and_congr (suppE_renExpr_eq b f ρ₁ ρ₂ hf _) Iff.rfl)
  | _, _, .fst a, _, f, ρ₁, ρ₂, hf, _ | _, _, .snd a, _, f, ρ₁, ρ₂, hf, _
  | _, _, .inl a, _, f, ρ₁, ρ₂, hf, _ | _, _, .inr a, _, f, ρ₁, ρ₂, hf, _
  | _, _, .some a, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renExpr, SuppE, SuppEBy]
      exact exists_congr fun _ => and_congr (suppE_renExpr_eq a f ρ₁ ρ₂ hf _) Iff.rfl
  | _, _, .letE a b, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renExpr, SuppE, SuppEBy]
      exact exists_congr fun va => and_congr (suppE_renExpr_eq a f ρ₁ ρ₂ hf va)
        (suppE_renExpr_eq b _ (.cons va ρ₁) (.cons va ρ₂) (hf_cons hf va) _)
  | _, _, .ite c a b, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      refine exists_congr fun vc => and_congr (suppE_renExpr_eq c f ρ₁ ρ₂ hf vc) ?_
      cases vc <;> [exact suppE_renExpr_eq b f ρ₁ ρ₂ hf v; exact suppE_renExpr_eq a f ρ₁ ρ₂ hf v]
  | _, _, .caseOpt e n s, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | none => exact suppE_renExpr_eq n f ρ₁ ρ₂ hf v
      | some x => exact suppE_renExpr_eq s _ (.cons x ρ₁) (.cons x ρ₂) (hf_cons hf x) v
  | _, _, .caseSum e l r, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | inl x => exact suppE_renExpr_eq l _ (.cons x ρ₁) (.cons x ρ₂) (hf_cons hf x) v
      | inr y => exact suppE_renExpr_eq r _ (.cons y ρ₁) (.cons y ρ₂) (hf_cons hf y) v
  | _, _, .op o a, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renExpr, SuppE, SuppEBy]
      have hq : qFree tbl (.op o (renExpr f a)) = qFree tbl (.op o a) := by simp only [qFree, qFree_renExpr]
      split_ifs with h1 h2 h2
      · rw [show (Expr.op o (renExpr f a)).eval ρ₂ = (renExpr f (.op o a)).eval ρ₂ from rfl,
          renExpr_eval f (.op o a) ρ₂, pullEnv_eq_of_get f ρ₁ ρ₂ hf]
      · exact absurd (hq.symm.trans h1) h2
      · exact absurd (hq.trans h2) h1
      · exact Iff.rfl
  | _, _, .unit, _, f, ρ₁, ρ₂, hf, _ | _, _, .bool _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .nat _, _, f, ρ₁, ρ₂, hf, _ | _, _, .nil, _, f, ρ₁, ρ₂, hf, _
  | _, _, .add _ _, _, f, ρ₁, ρ₂, hf, _ | _, _, .sub _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .mulK _ _, _, f, ρ₁, ρ₂, hf, _ | _, _, .divK _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .modK _ _, _, f, ρ₁, ρ₂, hf, _ | _, _, .lt _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .eqN _ _, _, f, ρ₁, ρ₂, hf, _ | _, _, .not _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .and _ _, _, f, ρ₁, ρ₂, hf, _ | _, _, .cons _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .len _, _, f, ρ₁, ρ₂, hf, _ | _, _, .take _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .findB _ _ _, _, f, ρ₁, ρ₂, hf, _ | _, _, .anyB _ _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .mapB _ _ _, _, f, ρ₁, ρ₂, hf, _ | _, _, .foldrB _ _ _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .tconst _, _, f, ρ₁, ρ₂, hf, _ | _, _, .tget _ _, _, f, ρ₁, ρ₂, hf, _
  | _, _, .tset _ _ _, _, f, ρ₁, ρ₂, hf, _ => by
      change (if qFree tbl (renExpr f _) then _ else True) ↔ (if qFree tbl _ then _ else True)
      rw [qFree_renExpr tbl f, renExpr_eval f _ ρ₂, pullEnv_eq_of_get f ρ₁ ρ₂ hf]

private theorem suppC_renComp_eq {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T} :
    ∀ {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) {Δ : List (Ty S₀)}
      (f : ∀ {τ}, Var Γ τ → Var Δ τ) (ρ₁ : Env Γ) (ρ₂ : Env Δ)
      (_ : ∀ {τ} (x : Var Γ τ), ρ₂.get (f x) = ρ₁.get x) (v : t.denote),
      SuppC tbl (renComp f c) ρ₂ v ↔ SuppC tbl c ρ₁ v
  | _, _, .ret e, _, f, ρ₁, ρ₂, hf, v => suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf v
  | _, _, .bind c k, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC, SuppCBy]
      exact exists_congr fun vc => and_congr (suppC_renComp_eq c f ρ₁ ρ₂ hf vc)
        (suppC_renComp_eq k _ (.cons vc ρ₁) (.cons vc ρ₂) (hf_cons hf vc) v)
  | _, _, .ite b c d, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC, SuppCBy]
      refine exists_congr fun vb => and_congr (suppE_renExpr_eq tbl b f ρ₁ ρ₂ hf vb) ?_
      cases vb <;> [exact suppC_renComp_eq d f ρ₁ ρ₂ hf v; exact suppC_renComp_eq c f ρ₁ ρ₂ hf v]
  | _, _, .caseOpt e n s, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC, SuppCBy]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | none => exact suppC_renComp_eq n f ρ₁ ρ₂ hf v
      | some x => exact suppC_renComp_eq s _ (.cons x ρ₁) (.cons x ρ₂) (hf_cons hf x) v
  | _, _, .caseSum e l r, _, f, ρ₁, ρ₂, hf, v => by
      dsimp only [renComp, SuppC, SuppCBy]
      refine exists_congr fun ve => and_congr (suppE_renExpr_eq tbl e f ρ₁ ρ₂ hf ve) ?_
      cases ve with
      | inl x => exact suppC_renComp_eq l _ (.cons x ρ₁) (.cons x ρ₂) (hf_cons hf x) v
      | inr y => exact suppC_renComp_eq r _ (.cons y ρ₁) (.cons y ρ₂) (hf_cons hf y) v
  | _, _, .findM _ l _, _, f, ρ₁, ρ₂, hf, _ => by
      dsimp only [renComp, SuppC, SuppCBy]
      exact exists_congr fun vl => and_congr (suppE_renExpr_eq tbl l f ρ₁ ρ₂ hf vl) Iff.rfl
  | _, _, .sample _ _, _, _, _, _, _, _ | _, _, .query _ _, _, _, _, _, _, _
  | _, _, .iter _ _ _, _, _, _, _, _, _ | _, _, .anyM _ _ _, _, _, _, _, _, _
  | _, _, .mapM _ _ _, _, _, _, _, _, _ | _, _, .consumeFirstM _ _ _ _, _, _, _, _, _, _
  | _, _, .foldM _ _ _ _, _, _, _, _, _, _ => Iff.rfl

end RenSupp

section LiftBridges

variable {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)

local notation "MT" => modelRawTbl ℓ Pt W MP
local notation "EO" => e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem qFree_liftE2EExpr :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr EO Γ t),
      qFree MT (liftE2EExpr (Pt := Pt) e) = E2EPureExpr e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha =>
      dsimp only [liftE2EExpr]; rw [qFree_castExpr, qFree, qFree_castExpr]
      rcases o with p | cc | c
      · have ho : (MT (liftE2EOp (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl p))).isSome = false := rfl
        simp only [ho, Bool.not_false, Bool.true_and, E2EPureExpr]; exact iha
      · cases cc <;> rfl
      · cases c <;> rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact ih
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb => dsimp only [liftE2EExpr, qFree, E2EPureExpr]; rw [iha, ihb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      dsimp only [liftE2EExpr, qFree, E2EPureExpr]; rw [iha, ihb, ihc]

private theorem suppE_liftE2EExpr_sub :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr EO Γ t) (ρ : Env Γ)
      {v : (liftTy (Pt := Pt) t).denote},
      SuppE MT (liftE2EExpr (Pt := Pt) e) (liftEnv (Pt := Pt) ρ) v →
      SuppE2E (Pt := Pt) e ρ (unliftVal (Pt := Pt) v) := by
  have hCatch : ∀ {Γ t} (e : Expr EO Γ t) (ρ : Env Γ) {v : (liftTy (Pt := Pt) t).denote},
      SuppE2E (Pt := Pt) e ρ (unliftVal v) = (if E2EPureExpr e then unliftVal v = e.eval ρ else True) →
      SuppE MT (liftE2EExpr (Pt := Pt) e) (liftEnv (Pt := Pt) ρ) v →
      SuppE2E (Pt := Pt) e ρ (unliftVal (Pt := Pt) v) := by
    intro Γ t e ρ v hS hv
    rw [hS]; by_cases hp : E2EPureExpr e = true
    · have hvEq := suppE_eq_eval_of_qFree MT _ _ (by rw [qFree_liftE2EExpr]; exact hp) hv
      rw [liftE2EExpr_eval] at hvEq; simp only [hp, ↓reduceIte, hvEq, unliftVal_liftVal]
    · simp [hp]
  intro Γ t e; induction e with
  | var x =>
      intro ρ v hv; have hvEq : v = (liftEnv (Pt := Pt) ρ).get (liftVar x) := hv
      rw [hvEq, liftEnv_get, unliftVal_liftVal]; rfl
  | @none _ a =>
      intro ρ v hv; have hvEq : v = liftVal (Pt := Pt) (t := .opt a) none := hv
      rw [hvEq, unliftVal_liftVal]; rfl
  | pair _ _ iha ihb =>
      intro ρ _ hv; obtain ⟨va, vb, ha, hb, rfl⟩ := hv
      exact ⟨unliftVal va, unliftVal vb, iha ρ ha, ihb ρ hb, unliftVal_prod_eta va vb⟩
  | fst _ ih => intro ρ _ hv; obtain ⟨va, ha, rfl⟩ := hv; exact ⟨unliftVal va, ih ρ ha, (unliftVal_prod_fst va).symm⟩
  | snd _ ih => intro ρ _ hv; obtain ⟨va, ha, rfl⟩ := hv; exact ⟨unliftVal va, ih ρ ha, (unliftVal_prod_snd va).symm⟩
  | inl _ ih =>
      intro ρ _ hv; obtain ⟨va, ha, rfl⟩ := hv; refine ⟨unliftVal va, ih ρ ha, ?_⟩
      conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) va]
      exact unliftVal_liftVal (Pt := Pt) (t := .sum _ _) (.inl (unliftVal va))
  | inr _ ih =>
      intro ρ _ hv; obtain ⟨va, ha, rfl⟩ := hv; refine ⟨unliftVal va, ih ρ ha, ?_⟩
      conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) va]
      exact unliftVal_liftVal (Pt := Pt) (t := .sum _ _) (.inr (unliftVal va))
  | some _ ih =>
      intro ρ _ hv; obtain ⟨va, ha, rfl⟩ := hv; refine ⟨unliftVal va, ih ρ ha, ?_⟩
      conv_lhs => rw [← liftVal_unliftVal (Pt := Pt) va]
      exact unliftVal_liftVal (Pt := Pt) (t := .opt _) (some (unliftVal va))
  | letE _ _ iha ihb =>
      intro ρ _ ⟨va, ha, hb⟩
      exact ⟨unliftVal va, iha ρ ha, ihb (.cons (unliftVal va) ρ) (by simpa only [liftEnv, liftVal_unliftVal] using hb)⟩
  | ite _ _ _ ihc iha ihb =>
      intro ρ _ ⟨vc, hvc, hbr⟩
      have hvc' := ihc ρ hvc; simp only [unliftVal, cast_eq] at hvc'
      refine ⟨vc, hvc', ?_⟩; cases vc <;> [exact ihb ρ hbr; exact iha ρ hbr]
  | @caseOpt _ a _ _ _ _ ihe ihn ihs =>
      intro ρ _ ⟨ve, hve, hbr⟩; refine ⟨unliftVal ve, ihe ρ hve, ?_⟩
      have hL := liftVal_unliftVal (Pt := Pt) (t := .opt a) ve
      rcases hOpt : unliftVal (Pt := Pt) (t := .opt a) ve with _ | x <;>
        (rw [hOpt] at hL; dsimp only [liftVal] at hL; rw [← hL] at hbr)
      · exact ihn ρ hbr
      · exact ihs (.cons x ρ) hbr
  | @caseSum _ a b _ _ _ _ ihe ihl ihr =>
      intro ρ _ ⟨ve, hve, hbr⟩; refine ⟨unliftVal ve, ihe ρ hve, ?_⟩
      have hL := liftVal_unliftVal (Pt := Pt) (t := .sum a b) ve
      rcases hSum : unliftVal (Pt := Pt) (t := .sum a b) ve with x | y <;>
        (rw [hSum] at hL; dsimp only [liftVal] at hL; rw [← hL] at hbr)
      · exact ihl (.cons x ρ) hbr
      · exact ihr (.cons y ρ) hbr
  | appendL K _ _ iha ihb =>
      intro ρ _ hv; obtain ⟨va, vb, ha, hb, rfl⟩ := hv
      exact ⟨unliftVal va, unliftVal vb, iha ρ ha, ihb ρ hb, unliftVal_appendL K va vb⟩
  | op o a _ =>
      intro ρ v hv; by_cases hp : E2EPureExpr (.op o a) = true
      · have hvEq := suppE_eq_eval_of_qFree MT _ _ (by rw [qFree_liftE2EExpr]; exact hp) hv
        rw [liftE2EExpr_eval] at hvEq; simp only [SuppE2E, SuppEBy, hp, ↓reduceIte, hvEq, unliftVal_liftVal]
      · simp only [SuppE2E, SuppEBy, hp]; rcases o with _ | _ | c
        · trivial
        · trivial
        · cases c <;> first | trivial |
            (dsimp only [liftE2EExpr, castExpr, liftE2EOp, SuppE, SuppEBy, qFree, modelRawTbl,
              e2eRawTbl, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, OpPostVal,
              Option.isSome_some, ↓reduceDIte, Option.get_some, pqxdhRawEntry, pqxdhRawPost,
              e2ePbTake, Expr.eval, Env.get, any_env_get_zero, atomicE2EOps,
              ReductionDsl.atomicAdapterOps, atomicPureOps, Ops.sum, AtomicPureOp.eval] at hv;
             obtain ⟨_, r, rfl⟩ := hv)
          · simp only [unliftVal]; exact List.length_take_le 32 r
          · simp only [unliftVal]; exact List.length_take_le 64 r
          · simp only [unliftVal]
            exact ⟨List.length_take_le 1568 r.1, List.length_take_le 3168 r.2⟩
          · rcases r with _ | ⟨ss, ct⟩ <;> intro sc hsc <;> simp only [unliftVal] at hsc
            · cases hsc
            · injection hsc with hEq; rw [← hEq]; exact ⟨List.length_take_le 32 ss, List.length_take_le 1568 ct⟩
          · simp only [unliftVal]
            exact ⟨List.length_take_le 32 r.1, List.length_take_le 32 r.2.1, List.length_take_le 32 r.2.2⟩
  | unit | bool _ | nat _ | nil | add _ _ | sub _ _ | mulK _ _ | divK _ _ | modK _ _ | lt _ _
  | eqN _ _ | not _ | and _ _ | cons _ _ | len _ | take _ _ | findB _ _ _ | anyB _ _ _
  | mapB _ _ _ | foldrB _ _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      exact fun ρ _ hv => hCatch _ ρ rfl hv

private theorem suppC_liftSessionComp_sub :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (c : Comp EO (e2eSessIface ℓ) Γ t) (ρ : Env Γ)
      {v : (liftTy (Pt := Pt) t).denote},
      SuppC MT (liftSessionComp (Pt := Pt) c) (liftEnv (Pt := Pt) ρ) v →
      SuppC2E (Pt := Pt) c ρ (unliftVal (Pt := Pt) v) := by
  intro Γ t c; induction c with
  | ret e => exact fun ρ _ hv => suppE_liftE2EExpr_sub MP e ρ hv
  | bind _ _ ihc ihk =>
      intro ρ _ ⟨vc, hvc, hvk⟩
      exact ⟨unliftVal vc, ihc ρ hvc, ihk (.cons (unliftVal vc) ρ) (by simpa only [liftEnv, liftVal_unliftVal] using hvk)⟩
  | ite b _ _ ihc ihd =>
      intro ρ _ ⟨vb, hvb, hbr⟩
      have hvb' := suppE_liftE2EExpr_sub MP b ρ hvb; simp only [unliftVal, cast_eq] at hvb'
      refine ⟨vb, hvb', ?_⟩; cases vb <;> [exact ihd ρ hbr; exact ihc ρ hbr]
  | @caseOpt _ a _ e _ _ ihn ihs =>
      intro ρ _ ⟨ve, hve, hbr⟩; refine ⟨unliftVal ve, suppE_liftE2EExpr_sub MP e ρ hve, ?_⟩
      have hL := liftVal_unliftVal (Pt := Pt) (t := .opt a) ve
      rcases hOpt : unliftVal (Pt := Pt) (t := .opt a) ve with _ | x <;>
        (rw [hOpt] at hL; dsimp only [liftVal] at hL; rw [← hL] at hbr)
      · exact ihn ρ hbr
      · exact ihs (.cons x ρ) hbr
  | @caseSum _ a b _ e _ _ ihl ihr =>
      intro ρ _ ⟨ve, hve, hbr⟩; refine ⟨unliftVal ve, suppE_liftE2EExpr_sub MP e ρ hve, ?_⟩
      have hL := liftVal_unliftVal (Pt := Pt) (t := .sum a b) ve
      rcases hSum : unliftVal (Pt := Pt) (t := .sum a b) ve with x | y <;>
        (rw [hSum] at hL; dsimp only [liftVal] at hL; rw [← hL] at hbr)
      · exact ihl (.cons x ρ) hbr
      · exact ihr (.cons y ρ) hbr
  | @findM _ a K l _ _ =>
      intro ρ v ⟨vl, hvl, hmem⟩; refine ⟨unliftVal vl, suppE_liftE2EExpr_sub MP l ρ hvl, fun x hx => ?_⟩
      have hvL := liftVal_unliftVal (Pt := Pt) (t := .opt a) v; rw [hx] at hvL; dsimp only [liftVal] at hvL
      have hIn := hmem (liftVal x) hvL.symm
      rw [← liftVal_unliftVal (Pt := Pt) (t := .list a) vl] at hIn
      change liftVal x ∈ ((unliftVal (Pt := Pt) (t := .list a) vl).map liftVal).take K at hIn
      rw [← List.map_take] at hIn; obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hIn
      have h1 := congrArg (unliftVal (Pt := Pt) (t := a)) hyEq
      rw [unliftVal_liftVal, unliftVal_liftVal] at h1; exact h1 ▸ hy
  | sample _ _ | query _ _ | iter _ _ _ | anyM _ _ _ | mapM _ _ _
  | consumeFirstM _ _ _ _ | foldM _ _ _ _ => exact fun _ _ _ => trivial

private theorem suppC_lift1Comp_sub {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) (body : Comp EO (e2eSessIface ℓ) [a] b)
    (ρ : Env Γ) {v : (liftTy (Pt := Pt) b).denote} (hv : SuppC MT (lift1Comp argE body) ρ v) :
    ∃ vArg : (liftTy (Pt := Pt) a).denote,
      SuppE MT argE ρ vArg ∧ SuppC2E (Pt := Pt) body (.cons (unliftVal vArg) .nil) (unliftVal v) := by
  dsimp only [lift1Comp, wk1Comp, SuppC, SuppCBy] at hv; obtain ⟨vArg, hvArg, hvBody⟩ := hv
  refine ⟨vArg, hvArg, ?_⟩
  have h1 := (suppC_renComp_eq MT (liftSessionComp (Pt := Pt) body) wk1Ren (.cons vArg .nil) (.cons vArg ρ)
    (fun {τ} z => by cases z with | zero => rfl | succ y => exact nomatch y) v).mp hvBody
  rw [show Env.cons vArg .nil = liftEnv (Pt := Pt) (.cons (unliftVal vArg) .nil) by
    simp only [liftEnv, liftVal_unliftVal]] at h1
  exact suppC_liftSessionComp_sub MP body (.cons (unliftVal vArg) .nil) h1

private theorem lifter_liftE2EExpr_eq {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e = liftE2EExpr (Pt := Pt) e := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ihe =>
      dsimp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr]; rw [ihe]
      rcases o with o | cc | c <;> [cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr, ih]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb | tget _ _ iha ihb
  | letE _ _ iha ihb =>
      simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr, iha, ihb]
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc
  | foldrB _ _ _ _ iha ihb ihc | tset _ _ _ iha ihb ihc =>
      simp only [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, liftE2EExpr, iha, ihb, ihc]

private theorem suppE_appLiftE_sub {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (f : Expr EO [a] b) (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a))
    (ρ : Env Γ) {v : (liftTy (Pt := Pt) b).denote} (hv : SuppE MT (appLiftE f argE) ρ v) :
    ∃ vArg : (liftTy (Pt := Pt) a).denote,
      SuppE MT argE ρ vArg ∧ SuppE2E (Pt := Pt) f (.cons (unliftVal vArg) .nil) (unliftVal v) := by
  dsimp only [appLiftE, wk1Expr, SuppE, SuppEBy] at hv; obtain ⟨vArg, hvArg, hvBody⟩ := hv
  refine ⟨vArg, hvArg, ?_⟩; rw [lifter_liftE2EExpr_eq] at hvBody
  have h1 := (suppE_renExpr_eq MT (liftE2EExpr (Pt := Pt) f) wk1Ren (.cons vArg .nil) (.cons vArg ρ)
    (fun {τ} z => by cases z with | zero => rfl | succ y => exact nomatch y) v).mp hvBody
  rw [show Env.cons vArg .nil = liftEnv (Pt := Pt) (.cons (unliftVal vArg) .nil) by
    simp only [liftEnv, liftVal_unliftVal]] at h1
  exact suppE_liftE2EExpr_sub MP f (.cons (unliftVal vArg) .nil) h1

private theorem qFree_lift1Expr {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (KO ℓ MP) Γ (liftTy (Pt := Pt) a)) (body : Expr EO [a] b) :
    qFree MT (lift1Expr argE body) = (qFree MT argE && E2EPureExpr body) := by
  dsimp only [lift1Expr, wk1Expr, qFree]; rw [qFree_renExpr, qFree_liftE2EExpr]

end LiftBridges

end LiftE2ESupp

/-! ## §3. Shared Short-Key Predicates, List Helpers, & Codec Bounds -/

local macro "ev_e2e" : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, Env.get,
    any_env_get_zero, any_env_get_succ, env_get_zero, env_get_succ])

local macro "ev_e2e_at " h:ident : tactic => `(tactic|
  dsimp only [v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk,
    Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, Env.get,
    any_env_get_zero, any_env_get_succ, env_get_zero, env_get_succ] at $h:ident)

section SharedSuppDefs

@[expose] def E2EKeyLenInv {S : Setup} {ℓ : ℕ} (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.2.1.length ≤ 32) ∧ (∀ b ∈ st.2.2.1, b.2.2.1.length ≤ 32) ∧
    (∀ o ∈ st.2.2.2.1, o.2.2.1.length ≤ 32) ∧ (∀ a ∈ st.2.2.2.2.2.2.2.2.2.2, a.2.length ≤ 32)

@[expose] def E2EKiRespLenInv {S : Setup} {ℓ : ℕ} (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.1.length ≤ 32 ∧ e.2.2.2.1.length ≤ 32) ∧
    (∀ b ∈ st.2.2.1, b.2.1.length ≤ 32) ∧
    (∀ s ∈ st.2.2.2.2.1,
      DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) ∧
    (∀ r ∈ st.2.2.2.2.2.1,
      DrKeyLen32 r.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 r.2.2.2.2.2.2.2.2.1)

@[expose] def E2EHdrShort {ℓ : ℕ} (h : (e2eHdrT (ℓ := ℓ)).denote) : Prop :=
  h.1.length ≤ 32 ∧ h.2.1.length ≤ 32 ∧ h.2.2.2.2.2.length ≤ 1568

@[expose] def E2EInitEntryShort {S : Setup} {ℓ : ℕ} (ie : (e2eInitiatorEntryTy ℓ S).denote) : Prop :=
  ie.2.2.1.length ≤ 32 ∧ ie.2.2.2.1.length ≤ 32 ∧ (∀ pk ∈ ie.2.2.2.2.1, pk.length ≤ 32) ∧
    ie.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧ DrKeyLen32 ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
    DrKeyLen32 ie.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧ E2EHdrShort (ℓ := ℓ) ie.2.2.2.2.2.2.2.2.2.2.2.2.2.1

@[expose] def E2ERespEntryShort {S : Setup} {ℓ : ℕ} (re : (e2eRespEntryTy ℓ S).denote) : Prop :=
  re.2.1.length ≤ 32 ∧ re.2.2.1.length ≤ 32 ∧ (∀ pk ∈ re.2.2.2.1, pk.length ≤ 32) ∧
    re.2.2.2.2.1.length ≤ 1568 ∧ (re.2.2.2.2.2.1.1.length ≤ 32 ∧ re.2.2.2.2.2.1.2.1.length ≤ 32) ∧
    DrKeyLen32 re.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 re.2.2.2.2.2.2.2.2.1

@[expose] def E2EMirrorShort {S : Setup} {ℓ : ℕ} (mb : (e2eMirrorBaseTy S ℓ).denote) : Prop :=
  (∀ e ∈ mb.1, e.2.length ≤ 32) ∧ (∀ e ∈ mb.2.1, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568) ∧
    (∀ e ∈ mb.2.2.1, e.2.length ≤ 32) ∧
    (∀ e ∈ mb.2.2.2, e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
      (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧ E2EHdrShort (ℓ := ℓ) e.2.2)

@[expose] def E2EInstsHdrShort {S : Setup} {ℓ : ℕ} (insts : List (e2eModelInstTy S ℓ).denote) : Prop :=
  ∀ d ∈ insts, E2EHdrShort (ℓ := ℓ) d.2.1

@[expose] def E2EStShort {S : Setup} {ℓ : ℕ} (st : (e2eKeyIndStateTy ℓ S).denote) : Prop :=
  (∀ e ∈ st.2.1, e.2.2.2.2.1.length ≤ 32) ∧
    (∀ e ∈ st.2.2.1, e.2.2.2.1.length ≤ 64 ∧ e.2.2.2.2.1.length ≤ 3168 ∧
      e.2.2.2.2.2.1.length ≤ 1568 ∧ e.2.2.2.2.2.2.1.length ≤ 64) ∧
    (∀ e ∈ st.2.2.2.1, e.2.1.length ≤ 32) ∧
    (∀ ie ∈ st.2.2.2.2.1, E2EInitEntryShort (S := S) (ℓ := ℓ) ie) ∧
    (∀ re ∈ st.2.2.2.2.2.1, E2ERespEntryShort (S := S) (ℓ := ℓ) re) ∧
    (∀ ke ∈ st.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32) ∧
    (∀ ae ∈ st.2.2.2.2.2.2.2.2.2.2, ae.1.length ≤ 32)

@[expose] def E2EDrvShort {S : Setup} {ℓ : ℕ} (d : (e2eDrvStateTy S ℓ).denote) : Prop :=
  E2EMirrorShort d.1 ∧ E2EInstsHdrShort d.2.2.2.1 ∧ E2EStShort d.2.2.2.2.2.1

@[expose] def E2EKiRespShort {ℓ : ℕ} : (kiRT (ℓ := ℓ)).denote → Prop
  | .inl () => True
  | .inr (.inl (ik, s)) => ik.length ≤ 32 ∧ s.length ≤ 32
  | .inr (.inr (.inl pk)) => pk.length ≤ 32
  | .inr (.inr (.inr (.inl (ik, s)))) => ik.length ≤ 32 ∧ s.length ≤ 32
  | .inr (.inr (.inr (.inr (.inl b)))) =>
      b.1.length ≤ 32 ∧ b.2.2.1.length ≤ 32 ∧ b.2.2.2.1.length ≤ 64 ∧
      (∀ opk, b.2.2.2.2.1 = some opk → opk.2.length ≤ 32) ∧
      b.2.2.2.2.2.2.1.length ≤ 1568 ∧ b.2.2.2.2.2.2.2.length ≤ 64
  | .inr (.inr (.inr (.inr (.inr (.inl h))))) => E2EHdrShort h
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, h))))))) => DrKeyLen32 dk ∧ E2EHdrShort h
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyLen32 dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ 32

@[expose] def E2EBndShort {ℓ : ℕ} (bnd : (e2eBndT (ℓ := ℓ)).denote) : Prop :=
  bnd.1.length ≤ 32 ∧ bnd.2.2.1.length ≤ 32 ∧ (∀ opk ∈ bnd.2.2.2.2.1, opk.2.length ≤ 32)

@[expose] def E2EBundleShortKQ {S : Setup} {ℓ : ℕ} : (kiQT (ℓ := ℓ) S).denote → Prop
  | .inr (.inr (.inr (.inr (.inl (_, (_, bnd)))))) => E2EBndShort bnd
  | .inr (.inr (.inr (.inr (.inr (.inl (_, (_, bnd))))))) => E2EBndShort bnd
  | _ => True

@[expose] def QBundleShort {S : Setup} {ℓ : ℕ} {Pt : Type} (q : (e2eTargetGameCodec S ℓ Pt).Q.denote) : Prop :=
  match q with
  | .inl (.inl kq) => E2EBundleShortKQ (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := kiQT S) kq)
  | _ => True

theorem drv_unlift_eq_self {S : Setup} {ℓ : ℕ} {Pt : Type} (d : (drvTy S ℓ Pt).denote) :
    unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d = d :=
  eq_of_heq (cast_heq (liftTy_denote_eq (e2eDrvStateTy S ℓ)) d)

private theorem kq_unlift_eq_self {S : Setup} {ℓ : ℕ} {Pt : Type} (kq : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote) :
    unliftVal (Pt := Pt) (t := kiQT S) kq = kq :=
  eq_of_heq (cast_heq (liftTy_denote_eq (kiQT S)) kq)

private theorem prefixKeyLenInv_iff_unlift {S : Setup} {ℓ : ℕ} {Pt : Type} (d : (drvTy S ℓ Pt).denote) :
    PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d.2.2.2.2.2.1 ↔
      E2EKeyLenInv (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 := by
  rw [drv_unlift_eq_self]; rfl

private theorem prefixKiRespLenInv_drv_iff_unlift {S : Setup} {ℓ : ℕ} {Pt : Type} (d : (drvTy S ℓ Pt).denote) :
    PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) d.2.2.2.2.2.1 ↔
      E2EKiRespLenInv (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.2.1 := by
  rw [drv_unlift_eq_self]; rfl

private theorem drvInstClamps_iff_unlift {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ) (d : (drvTy S ℓ Pt).denote) :
    DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt) nInst d ↔
      (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.1.length ≤ nInst + 1 ∧
        (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) d).2.2.2.2.1.length ≤ nInst + 1 := by
  rw [drv_unlift_eq_self]; rfl

section E2EHelpers

variable {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
  {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))}

local notation "E2EO" => e2eOps ℓ P C K decT encT
local notation "E2EE" => Expr (e2eOps ℓ P C K decT encT) Γ
local notation "stepH" => mkStepAPqxdhHooks ℓ P C K decT encT I₀

private theorem suppE2E_pure_eq {t : Ty (e2eSig ℓ)} {e : E2EE t} {ρ : Env Γ} {val : t.denote}
    (h : SuppE2E (Pt := Pt) e ρ val) (hp : E2EPureExpr (Pt := Pt) e = true) : val = e.eval ρ :=
  suppE2E_eq_eval_of_pure e ρ hp h

private theorem suppE2E_v_eq {Δ : List (Ty (e2eSig ℓ))} [Ext Γ Δ] {τ : Ty (e2eSig ℓ)}
    {x : Var Γ τ} {ρ' : Env Δ} {val : τ.denote}
    (h : SuppE2E (Pt := Pt) (v (O := E2EO) (Δ := Δ) x) ρ' val) : val = (v (O := E2EO) (Δ := Δ) x).eval ρ' := h

private theorem suppE2E_rsE_fst {rE : E2EE kiRT} {stE : E2EE (e2eKeyIndStateTy ℓ S)} {ρ : Env Γ}
    {out : (kiRT.prod (e2eKeyIndStateTy ℓ S)).denote} (h : SuppE2E (Pt := Pt) (rsE rE stE) ρ out) :
    SuppE2E (Pt := Pt) rE ρ out.1 := by obtain ⟨_, _, hr, -, rfl⟩ := h; exact hr

private theorem suppE2E_rsE_snd {rE : E2EE kiRT} {stE : E2EE (e2eKeyIndStateTy ℓ S)} {ρ : Env Γ}
    {out : (kiRT.prod (e2eKeyIndStateTy ℓ S)).denote} (h : SuppE2E (Pt := Pt) (rsE rE stE) ρ out) :
    SuppE2E (Pt := Pt) stE ρ out.2 := by obtain ⟨_, _, -, hst, rfl⟩ := h; exact hst

private theorem suppE2E_eFind_some_mem {K0 : ℕ} {τ : Ty (e2eSig ℓ)} {lE : E2EE (.list τ)}
    {p : Var (τ :: Γ) τ → Expr E2EO (τ :: Γ) .bool} {ρ : Env Γ} {x : τ.denote}
    (hve : SuppE2E (Pt := Pt) (eFind K0 lE p) ρ (some x))
    (hpure : E2EPureExpr (Pt := Pt) (eFind K0 lE p) = true) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (List.mem_of_find?_eq_some (suppE2E_pure_eq hve hpure).symm)

private theorem callPrim_supp_post (op : E2ECryptoOp)
    {argE : E2EE ((CryptoVerification.E2E.Costed.e2eCryptoOps ℓ P C K).dom op)} {ρ : Env Γ} {vOut : _}
    (h : SuppC2E (Pt := Pt) ((stepH).callPrim op argE) ρ vOut) :
    E2EOpPostVal (P := P) (C := C) (K := K) (Pt := Pt) (decT := decT) (encT := encT) (.inr (.inr op)) vOut := by
  dsimp only [mkStepAPqxdhHooks, e2eCryptoOp, SuppC2E, SuppCBy, SuppE2E, SuppEBy, E2EPureExpr,
    Bool.false_eq_true, ↓reduceIte] at h; exact h

private theorem sBytes32C_supp_len {ρ : Env Γ} {bs : Bytes} (hbs : SuppC2E (Pt := Pt) (sBytes32C stepH) ρ bs) :
    bs.length ≤ 32 := by
  unfold sBytes32C bindV at hbs; obtain ⟨_, -, hret⟩ := hbs
  have hEq := suppE2E_pure_eq hret rfl
  dsimp only [mkStepAPqxdhHooks, e2ePureOp, e2eOps, Ops.sum, e2ePureOps] at hEq
  ev_e2e_at hEq; dsimp only [E2EPureOp.eval] at hEq; rw [hEq]; simp [SignalPqxdh.word256ToBytes]

private theorem sDrKey96C_supp_len {ρ : Env Γ} {dk : (e2eDrKeyT (ℓ := ℓ)).denote}
    (hdk : SuppC2E (Pt := Pt) (sDrKey96C stepH) ρ dk) : DrKeyLen32 dk := by
  unfold sDrKey96C bindV at hdk; obtain ⟨_, hrk, _, hck, _, hpk, hret⟩ := hdk
  have hEq := suppE2E_pure_eq hret rfl; ev_e2e_at hEq; rw [hEq]
  exact ⟨sBytes32C_supp_len hrk, sBytes32C_supp_len hck, sBytes32C_supp_len hpk⟩

private theorem sKemKeyGenC_supp_len {ρ : Env Γ} {kp : Bytes × Bytes}
    (hkp : SuppC2E (Pt := Pt) (sKemKeyGenC stepH) ρ kp) : kp.1.length ≤ 1568 ∧ kp.2.length ≤ 3168 := by
  unfold sKemKeyGenC bindV at hkp; obtain ⟨_, -, hcall⟩ := hkp; exact callPrim_supp_post .kemKeyGen hcall

private theorem acceptKeysC_supp_len {ikBSk spkBSk : E2EE (PB 32)} {opkBSk? : E2EE (.opt (PB 32))}
    {pqspkBSk : E2EE (PB 3168)} {tp rp : E2EE .bool} {hdr : E2EE e2eHdrT}
    {ρ : Env Γ} {acc? : Option (e2eDrKeyT (ℓ := ℓ)).denote}
    (hacc : SuppC2E (Pt := Pt) (acceptKeysC stepH ikBSk spkBSk opkBSk? pqspkBSk tp rp hdr) ρ acc?) :
    ∀ dk, acc? = some dk → DrKeyLen32 dk := by
  have hNone : ∀ h : acc? = none, ∀ dk, acc? = some dk → DrKeyLen32 dk := fun h _ h2 => nomatch h.symm.trans h2
  unfold acceptKeysC letV bindV caseOptV at hacc
  obtain ⟨_, -, vc1, -, h1⟩ := hacc; cases vc1; swap; exact hNone h1
  obtain ⟨_, -, vc2, -, h2⟩ := h1; cases vc2; swap; exact hNone h2
  obtain ⟨_, -, vc3, -, h3⟩ := h2; cases vc3; swap; exact hNone h3
  obtain ⟨_, -, vc4, -, h4⟩ := h3; cases vc4; swap; exact hNone h4
  obtain ⟨_, -, vc5, -, h5⟩ := h4; cases vc5; swap; exact hNone h5
  obtain ⟨_, -, vo1, -, h6⟩ := h5; cases vo1; exact hNone h6
  obtain ⟨vc6, -, h7⟩ := h6; cases vc6; swap; exact hNone h7
  obtain ⟨vc7, -, h8⟩ := h7; cases vc7; swap; exact hNone h8
  obtain ⟨_, -, vo2, -, h9⟩ := h8; cases vo2; exact hNone h9
  obtain ⟨dk0, hdk0, vd, hvd, hEq⟩ := h9; have hvdEq : vd = dk0 := hvd; subst hvdEq; rw [hEq]
  intro dk hsome; injection hsome with hdkEq; exact hdkEq ▸ callPrim_supp_post .hkdfDerive96 hdk0

private theorem partnerRandKeyCFuel_supp_len (nFuel : ℕ) {rsE' : E2EE (.list (e2eRespEntryTy ℓ S))}
    {sE : E2EE (e2eInitiatorEntryTy ℓ S)} {ρ : Env Γ} {prk? : Option (e2eDrKeyT (ℓ := ℓ)).denote}
    (hSupp : SuppC2E (Pt := Pt) (partnerRandKeyCFuel (S := S) stepH nFuel rsE' sE) ρ prk?)
    (hrs : ∀ vrs, SuppE2E (Pt := Pt) rsE' ρ vrs → ∀ r ∈ vrs, DrKeyLen32 r.2.2.2.2.2.2.2.2.1) :
    ∀ rk, prk? = some rk → DrKeyLen32 rk := by
  unfold partnerRandKeyCFuel letV bindV findMV at hSupp
  obtain ⟨_, ⟨vrs, _, hvrs, -, rfl⟩, found, ⟨vl, hvl, hmem⟩, hret⟩ := hSupp
  have hvlEq : vl = vrs := suppE2E_pure_eq hvl rfl; subst vl
  have hprkEq := suppE2E_pure_eq hret rfl; dsimp only [optMapE, eCaseOpt, reRand] at hprkEq; ev_e2e_at hprkEq
  cases hFound : found <;> rw [hFound] at hprkEq <;> rw [hprkEq]
  · intro _ h; cases h
  · intro rk hrk; injection hrk with hrkEq; rw [← hrkEq]
    exact hrs vrs hvrs _ (List.mem_of_mem_take (hmem _ hFound))

private theorem foldr_step_cons_snd_length {α β : Type} (step : α → ℕ × List β → β) :
    ∀ (xs : List α), (xs.foldr (fun x (acc : ℕ × List β) => (acc.1 + 1, step x acc :: acc.2)) (0, [])).2.length = xs.length
  | [] => rfl
  | _ :: xs => by dsimp only [List.foldr, List.length_cons]; rw [foldr_step_cons_snd_length step xs]

private theorem foldGetStep_some_mem {α : Type} (p : ℕ → Bool) :
    ∀ (xs : List α) {y : α},
      (xs.foldr (fun x acc => (acc.1 + 1, if p acc.1 = true then some x else acc.2)) (0, none)).2 = some y → y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, _, h => by
      dsimp only [List.foldr] at h; split_ifs at h
      · injection h with hxy; exact List.mem_cons.2 (Or.inl hxy.symm)
      · exact List.mem_cons.2 (Or.inr (foldGetStep_some_mem p xs h))

private theorem foldSetStep_mem {α : Type} (p : ℕ → Bool) (val : α) :
    ∀ (xs : List α) {y : α},
      y ∈ (xs.foldr (fun x acc => (acc.1 + 1, (if p acc.1 = true then val else x) :: acc.2)) (0, [])).2 → y = val ∨ y ∈ xs
  | [], _, h => nomatch h
  | x :: xs, _, h => by
      dsimp only [List.foldr] at h; rcases List.mem_cons.1 h with rfl | hy
      · split_ifs <;> [exact Or.inl rfl; exact Or.inr List.mem_cons_self]
      · rcases foldSetStep_mem p val xs hy with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem x hmem)

private theorem start_listSetE_eval_mem {O : Ops (e2eSig ℓ)} {τ : Ty (e2eSig ℓ)} (N : ℕ)
    (l : Expr O Γ (.list τ)) (idx : Expr O Γ .nat) (val : Expr O Γ τ) (ρ : Env Γ) {y : τ.denote}
    (hy : y ∈ (startListSetE N l idx val).eval ρ) : y = val.eval ρ ∨ y ∈ l.eval ρ := by
  unfold startListSetE eLet at hy; ev_e2e_at hy
  rcases foldSetStep_mem (fun n => decide (idx.eval ρ + (n + 1) = (l.eval ρ).length))
      (val.eval ρ) ((l.eval ρ).take N) hy with rfl | hTake
  · exact Or.inl rfl
  · exact Or.inr (List.mem_of_mem_take hTake)

private theorem suppE2E_start_listSetE_len (N : ℕ) {τ : Ty (e2eSig ℓ)}
    (l : E2EE (.list τ)) (idx : E2EE .nat) (val : E2EE τ) (ρ : Env Γ) {vOut : (Ty.list τ).denote}
    (hl : E2EPureExpr (Pt := Pt) l = true) (hv : SuppE2E (Pt := Pt) (startListSetE N l idx val) ρ vOut) :
    vOut.length = ((l.eval ρ).take N).length := by
  unfold startListSetE eLet at hv; obtain ⟨_, ⟨vl, _, hvl, -, rfl⟩, hbody⟩ := hv
  rw [suppE2E_eq_eval_of_pure l ρ hl hvl] at hbody; rw [suppE2E_eq_eval_of_pure _ _ rfl hbody]
  ev_e2e; exact foldr_step_cons_snd_length _ ((l.eval ρ).take N)

private theorem local_listSetE_eval_len {O : Ops (e2eSig ℓ)} {t : Ty (e2eSig ℓ)} (N : ℕ)
    (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (valE : Expr O Γ t) (ρ : Env Γ) :
    ((locListSetE N lE iE valE).eval ρ).length = ((lE.eval ρ).take N).length := by
  unfold locListSetE; ev_e2e; exact foldr_step_cons_snd_length _ ((lE.eval ρ).take N)

private theorem suppE2E_local_listSetE_len (N : ℕ) {t : Ty (e2eSig ℓ)}
    (lE : E2EE (.list t)) (iE : E2EE .nat) (valE : E2EE t) (ρ : Env Γ) {vOut : (Ty.list t).denote}
    (hl : E2EPureExpr (Pt := Pt) lE = true) (hv : SuppE2E (Pt := Pt) (locListSetE N lE iE valE) ρ vOut) :
    vOut.length = ((lE.eval ρ).take N).length := by
  unfold locListSetE at hv; obtain ⟨_, ⟨vl, _, hvl, -, rfl⟩, _, -, hbody⟩ := hv
  rw [suppE2E_eq_eval_of_pure lE ρ hl hvl] at hbody; rw [suppE2E_eq_eval_of_pure _ _ rfl hbody]
  ev_e2e; exact foldr_step_cons_snd_length _ ((lE.eval ρ).take N)

private theorem suppE_atomicListSetE_len {S₀ : Sig} {O : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ' : List (Ty S₀)} {t : Ty S₀} (N : ℕ)
    (lE : Expr O Γ' (.list t)) (iE : Expr O Γ' .nat) (xE : Expr O Γ' t) (ρ : Env Γ')
    {vOut : (Ty.list t).denote} (hl : qFree tbl lE = true) (hv : SuppE tbl (atomicListSetE N lE iE xE) ρ vOut) :
    vOut.length = ((lE.eval ρ).take N).length := by
  unfold atomicListSetE at hv; obtain ⟨_, ⟨vl, _, hvl, -, rfl⟩, _, -, hbody⟩ := hv
  rw [suppE_eq_eval_of_qFree tbl lE ρ hl hvl] at hbody; rw [suppE_eq_eval_of_qFree tbl _ _ rfl hbody]
  dsimp only [Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get]
  exact foldr_step_cons_snd_length _ ((lE.eval ρ).take N)

section IrredBhMirror
attribute [local irreducible] SuppEBy SuppCBy

private theorem bhE2EMirrorE_supp_tail (σE : E2EE (e2eDrvStateTy S ℓ)) (kqE : E2EE (kiQT S))
    (krE : E2EE kiRT) (ρ : Env Γ) {d' : (e2eDrvStateTy S ℓ).denote}
    (hσPure : E2EPureExpr (Pt := Pt) σE = true) (hd' : SuppE2E (Pt := Pt) (bhE2EMirrorE σE kqE krE) ρ d') :
    d'.2.2.2 = (σE.eval ρ).2.2.2 := by
  unfold bhE2EMirrorE eLet at hd'
  obtain ⟨_, hP, hB⟩ := suppEBy_letE hd'
  obtain ⟨vσ, _, hvσ, -, rfl⟩ := suppEBy_pair hP
  obtain ⟨_, _, h2, h3, rfl⟩ := suppEBy_pair hB
  obtain ⟨_, _, -, h4, rfl⟩ := suppEBy_pair h3
  obtain ⟨_, vTail, -, hvTail, rfl⟩ := suppEBy_pair h4
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at hvTail; exact suppE2E_eq_eval_of_pure _ _ rfl hvTail

end IrredBhMirror

private theorem bhBaseMirrorE_pres_short {dsE : E2EE (e2eMirrorBaseTy S ℓ)} {kqE : E2EE (kiQT S)}
    {krE : E2EE kiRT} {ρ : Env Γ} {mb' : (e2eMirrorBaseTy S ℓ).denote}
    (hmb' : SuppE2E (Pt := Pt) (bhBaseMirrorE dsE kqE krE) ρ mb')
    (hdsPure : E2EPureExpr (Pt := Pt) dsE = true) (hkqPure : E2EPureExpr (Pt := Pt) kqE = true)
    (hkrPure : E2EPureExpr (Pt := Pt) krE = true) (hMir : E2EMirrorShort (dsE.eval ρ))
    (hkqShort : E2EBundleShortKQ (S := S) (ℓ := ℓ) (kqE.eval ρ))
    (hkrShort : E2EKiRespShort (ℓ := ℓ) (krE.eval ρ)) : E2EMirrorShort mb' := by
  have hpure : E2EPureExpr (Pt := Pt) (bhBaseMirrorE dsE kqE krE) = true := by
    simp [bhBaseMirrorE, kqInitSend?, kqAsInitPrin?, kqAsGenSPK?, kqAsGenOPK?, kqAsInitiateOPK?,
      kqAsInitiateNoOPK?, kqR1, kqR2, kqR3, kqR4, kqR5, krAsInitPrinResp?, krAsPkResp?,
      krAsBundleResp?, krAsHdrResp?, krR1, krR2, krR3, krR4, krR5, sumLeft?, sumRight?, optSumLeft?,
      optSumRight?, optZipE, optMapE, mbPrins, mbBundles, mbOpks, mbSends, bndSpkB, bndPqB, eLet,
      eCaseOpt, Expr.v0, v, Ext.wk, E2EPureExpr, hdsPure, hkqPure, hkrPure]
  rw [suppE2E_pure_eq hmb' hpure]; dsimp only [bhBaseMirrorE, eLet, Expr.eval]
  set kq0 := kqE.eval ρ; set kr0 := krE.eval ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [eLet, eCaseOpt, optZipE, kqAsInitPrin?, krAsInitPrinResp?, krR1, sumLeft?, sumRight?, optSumLeft?, mbPrins]; ev_e2e
    rcases kq0 with _ | _ <;> first | exact hMir.1 |
      rcases kr0 with _ | ⟨_, _⟩ | _ <;> first | exact hMir.1 |
        (intro e he; rcases List.mem_cons.mp he with rfl | hOld; exact hkrShort.1; exact hMir.1 e hOld)
  · dsimp only [eLet, eCaseOpt, optZipE, kqAsGenSPK?, kqR1, kqR2, krAsBundleResp?, krR1, krR2, krR3, krR4,
      sumLeft?, sumRight?, optSumLeft?, optSumRight?, mbBundles, bndSpkB, bndPqB]; ev_e2e
    rcases kq0 with _ | (_ | (_ | _)) <;> first | exact hMir.2.1 |
      rcases kr0 with _ | _ | _ | _ | _ | _ <;> first | exact hMir.2.1 |
        (intro e he; rcases List.mem_cons.mp he with rfl | hOld
         · exact ⟨hkrShort.2.1, hkrShort.2.2.2.2.1⟩
         · exact hMir.2.1 e hOld)
  · dsimp only [eLet, eCaseOpt, optZipE, kqAsGenOPK?, kqR1, kqR2, kqR3, krAsPkResp?, krR1, krR2,
      sumLeft?, sumRight?, optSumLeft?, optSumRight?, mbOpks]; ev_e2e
    rcases kq0 with _ | (_ | (_ | (_ | _))) <;> first | exact hMir.2.2.1 |
      rcases kr0 with _ | _ | _ | _ <;> first | exact hMir.2.2.1 |
        (intro e he; rcases List.mem_cons.mp he with rfl | hOld; exact hkrShort; exact hMir.2.2.1 e hOld)
  · dsimp only [eLet, eCaseOpt, optZipE, kqInitSend?, kqAsInitiateOPK?, kqAsInitiateNoOPK?, kqR1, kqR2,
      kqR3, kqR4, kqR5, krAsHdrResp?, krR1, krR2, krR3, krR4, krR5, sumLeft?, sumRight?, optSumLeft?,
      optSumRight?, optMapE, mbSends]; ev_e2e
    rcases kq0 with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> first | exact hMir.2.2.2 |
      rcases kr0 with _ | _ | _ | _ | _ | _ | _ <;> first | exact hMir.2.2.2 |
        (intro e he; rcases List.mem_cons.mp he with rfl | hOld
         · exact ⟨hkqShort.1, hkqShort.2.1, hkqShort.2.2, hkrShort⟩
         · exact hMir.2.2.2 e hOld)

section IrredBhMirrorShort
attribute [local irreducible] SuppEBy SuppCBy

private theorem bhE2EMirrorE_supp_short (σE : E2EE (e2eDrvStateTy S ℓ)) (kqE : E2EE (kiQT S))
    (krE : E2EE kiRT) (ρ : Env Γ) {d' : (e2eDrvStateTy S ℓ).denote}
    (hd' : SuppE2E (Pt := Pt) (bhE2EMirrorE σE kqE krE) ρ d')
    (hσPure : E2EPureExpr (Pt := Pt) σE = true) (hkqPure : E2EPureExpr (Pt := Pt) kqE = true)
    (hkrPure : E2EPureExpr (Pt := Pt) krE = true) (hMir : E2EMirrorShort (σE.eval ρ).1)
    (hkqShort : E2EBundleShortKQ (S := S) (ℓ := ℓ) (kqE.eval ρ))
    (hkrShort : E2EKiRespShort (ℓ := ℓ) (krE.eval ρ)) :
    E2EMirrorShort d'.1 ∧ d'.2.2.2 = (σE.eval ρ).2.2.2 := by
  unfold bhE2EMirrorE eLet at hd'
  obtain ⟨_, hP, hB⟩ := suppEBy_letE hd'
  obtain ⟨vσ, _, hvσ, hP2, rfl⟩ := suppEBy_pair hP
  obtain ⟨vkq, vkr, hvkq, hvkr, rfl⟩ := suppEBy_pair hP2
  obtain ⟨vBase, _, hBase, h3, rfl⟩ := suppEBy_pair hB
  obtain ⟨_, _, -, h4, rfl⟩ := suppEBy_pair h3
  obtain ⟨_, vTail, -, hvTail, rfl⟩ := suppEBy_pair h4
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ, suppE2E_eq_eval_of_pure kqE ρ hkqPure hvkq,
      suppE2E_eq_eval_of_pure krE ρ hkrPure hvkr] at hBase hvTail
  exact ⟨bhBaseMirrorE_pres_short hBase rfl rfl rfl (by dsimp only [drvBase]; ev_e2e; exact hMir)
      (by ev_e2e; exact hkqShort) (by ev_e2e; exact hkrShort), suppE2E_eq_eval_of_pure _ _ rfl hvTail⟩

end IrredBhMirrorShort

private theorem bhE2EGuardE_supp_some_hdr (qStart nPrins nBundles nOpks nSends : ℕ)
    {σE : E2EE (e2eDrvStateTy S ℓ)} {sidE : E2EE (e2eSidT S)} {ρ : Env Γ} {gHit : _}
    (hg : SuppE2E (Pt := Pt) (bhE2EGuardE qStart nPrins nBundles nOpks nSends σE sidE) ρ (some gHit))
    (hσPure : E2EPureExpr (Pt := Pt) σE = true) (hMir : E2EMirrorShort (σE.eval ρ).1) :
    E2EHdrShort gHit.1 := by
  unfold bhE2EGuardE eLet eCaseOpt at hg; obtain ⟨_, ⟨vσ, _, hvσ, -, rfl⟩, vc1, -, h1⟩ := hg
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at h1; cases vc1; swap; exact nomatch h1
  simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨vsbh, hvsbh, h2⟩ := h1; cases vsbh with
  | none => exact nomatch h2
  | some sbh =>
      have hsbhMem := suppE2E_eFind_some_mem hvsbh rfl
      dsimp only [mbSends, drvBase, v, Ext.wk, Ext.refl, Ext.step, ext_refl_wk, ext_step_wk,
        Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, Expr.eval, Env.get,
        any_env_get_zero, any_env_get_succ, env_get_zero, env_get_succ] at hsbhMem
      obtain ⟨vc2, -, h3⟩ := h2; cases vc2; swap; exact nomatch h3
      simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨vuj, -, h4⟩ := h3; cases vuj; exact nomatch h4
      obtain ⟨vc3, -, h5⟩ := h4; cases vc3; exact nomatch h5; simp only [↓reduceIte] at h5
      obtain ⟨_, ⟨vhdr, _, hvhdr, -, rfl⟩, hSome⟩ := h5; cases hSome
      rw [suppE2E_pure_eq hvhdr rfl]; exact (hMir.2.2.2 sbh hsbhMem).2.2.2

private theorem finishStartSlotE_supp_some_hdr
    {guardHitE : E2EE (.prod (e2eSidT S) (.prod e2eHdrT (.prod e2eBndT (.prod (FinT S.N_id) (FinT S.N_recv)))))}
    {argsE : E2EE (.prod kiRT (.prod kiRT (.prod BV256 (.opt .bool))))}
    {ρ : Env Γ} {slotPair : (e2eModelInstTy S ℓ).denote × (e2eInstMetaTy S ℓ).denote}
    (hs : SuppE2E (Pt := Pt) (finishStartSlotE guardHitE argsE) ρ (some slotPair))
    (hgPure : E2EPureExpr (Pt := Pt) guardHitE = true) (hHdr : E2EHdrShort (guardHitE.eval ρ).2.1) :
    E2EHdrShort slotPair.1.2.1 := by
  unfold finishStartSlotE eLet eCaseOpt at hs; obtain ⟨_, ⟨vgh, _, hvgh, -, rfl⟩, vdk, -, h1⟩ := hs
  rw [suppE2E_eq_eval_of_pure guardHitE ρ hgPure hvgh] at h1; cases vdk; exact nomatch h1
  obtain ⟨vsk, -, h2⟩ := h1; cases vsk; exact nomatch h2
  obtain ⟨_, -, _, ⟨_, _, ⟨_, _, -, ⟨vhdr, _, hvhdr, -, rfl⟩, rfl⟩, -, rfl⟩, hSome⟩ := h2
  cases hSome; rw [suppE2E_pure_eq hvhdr rfl]; exact hHdr

end E2EHelpers

private theorem drvSetBitHaltedE_supp_eq {S : Setup} {ℓ : ℕ} {Pt : Type}
    {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt)) (bE : Expr (KO ℓ MP) Γ .bool) (ρ : Env Γ)
    {d : (drvTy S ℓ Pt).denote} (hσ : qFree (modelRawTbl ℓ Pt W MP) σE = true)
    (hb : qFree (modelRawTbl ℓ Pt W MP) bE = true)
    (hd : SuppE (modelRawTbl ℓ Pt W MP) (drvSetBitHaltedE σE bE) ρ d) :
    d.1 = (σE.eval ρ).1 ∧ d.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
      d.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∧ d.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 := by
  have hqf : qFree (modelRawTbl ℓ Pt W MP) (drvSetBitHaltedE σE bE) = true := by
    unfold drvSetBitHaltedE; rw [qFree_lift1Expr]; simp [qFree, hσ, hb, drvSetBitE, E2EPureExpr]
  rw [suppE_eq_eval_of_qFree _ _ ρ hqf hd]
  let argTy : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) .bool
  let xArg := unliftVal (Pt := Pt) (t := argTy) (σE.eval ρ, bE.eval ρ)
  unfold drvSetBitHaltedE
  rw [lift1Expr_eval (a := argTy) (.pair σE bE) _ ρ xArg (liftVal_unliftVal (Pt := Pt) (t := argTy) _).symm]
  have hx1 : xArg.1 = unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ) :=
    unliftVal_prod_fst (Pt := Pt) (a := e2eDrvStateTy S ℓ) (b := .bool) (σE.eval ρ, bE.eval ρ)
  have hdLift := liftVal_unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) (σE.eval ρ)
  unfold drvSetBitE; dsimp only [Expr.v0, Expr.eval, any_env_get_zero, any_env_get_succ]; rw [hx1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ((conv_rhs => rw [← hdLift]); rfl)

private theorem bundle32OkPureE_true_imp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))} (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt)))
    (ρ : Env Γ) (h : (bundle32OkPureE ℓ Pt bE).eval ρ = true) : E2EBndShort (ℓ := ℓ) (bE.eval ρ) := by
  unfold bundle32OkPureE pbytesLen32PureOp at h
  dsimp only [Expr.eval, any_env_get_zero, atomicPureOps, AtomicPureOp.eval] at h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.1 h; obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h12
  refine ⟨(of_decide_eq_true h1).le, (of_decide_eq_true h2).le, fun opk hopk => ?_⟩
  rw [Option.mem_def] at hopk; rw [hopk] at h3; exact (of_decide_eq_true h3).le

theorem qBundleShort_of_guard_true {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {σ : Ty (atomicSig ℓ Pt)} (s : σ.denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote)
    (h : (qEncBundle32OkPureE S ℓ Pt (σ := σ)).eval (.cons s (.cons q .nil)) = true) :
    QBundleShort (S := S) (ℓ := ℓ) (Pt := Pt) q := by
  rcases q with (kq | _) | _ <;> first | trivial |
    (dsimp only [QBundleShort]; rw [kq_unlift_eq_self]
     rcases kq with _ | _ | _ | _ | _ | _ | _ <;> first | trivial |
       exact bundle32OkPureE_true_imp (ℓ := ℓ) (Pt := Pt) (.snd (.snd (.var .zero))) _ h)

private theorem encode_small_nat_le {v : ℕ} (hv : v ≤ 16) : (BitCodec.encode v).length ≤ 12 := by
  have hb : bits v ≤ 5 := by have h1 := bits_mono (show v ≤ 2 ^ 4 by omega); rw [bits_two_pow] at h1; exact h1
  have hl := natToBits_length_le_bits v; rw [encode_nat_len]; omega

private theorem encode_uint32_len (x : UInt32) : (BitCodec.encode x).length = 32 := List.length_ofFn

private theorem encode_opt_uint32_le (o : Option UInt32) : (BitCodec.encode o).length ≤ 33 := by
  rcases o with _ | x
  · decide
  · change (true :: BitCodec.encode x).length ≤ 33; simp only [List.length_cons, encode_uint32_len]; decide

private theorem encode_opt_opk_le (o : Option (UInt32 × List UInt8))
    (ho : ∀ opk, o = some opk → opk.2.length ≤ 32) : (BitCodec.encode o).length ≤ 322 := by
  rcases o with _ | ⟨oid, opk⟩
  · decide
  · have hlen := ho (oid, opk) rfl; dsimp only at hlen; have := encode_uint32_len oid; have := bytes_encode_length opk
    change (true :: (BitCodec.encode oid ++ BitCodec.encode opk)).length ≤ 322
    simp only [List.length_cons, List.length_append]; omega

private theorem encode_drKeyOfV_le {ℓ : ℕ} {Pt : Type}
    {dk : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote} (hdk : DrKeyLen32 dk) :
    (BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) dk)).length ≤ 867 := by
  rcases dk with ⟨k1, k2, k3⟩; obtain ⟨h1, h2, h3⟩ := hdk; dsimp only at h1 h2 h3
  have := bytes_encode_length k1; have := bytes_encode_length k2; have := bytes_encode_length k3
  change (BitCodec.encode k1 ++ BitCodec.encode k2 ++ BitCodec.encode k3).length ≤ 867
  simp only [List.length_append]; omega

private theorem encode_hdrOfV_le {ℓ : ℕ} {Pt : Type} {h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote}
    (h1 : h.1.length ≤ 32) (h2 : h.2.1.length ≤ 32) (h6 : h.2.2.2.2.2.length ≤ 1568) :
    (BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) h)).length ≤ 14788 := by
  rcases h with ⟨ikA, ekA, spkId, opkId?, pqId, kemCt⟩; dsimp only at h1 h2 h6
  have := bytes_encode_length ikA; have := bytes_encode_length ekA; have := encode_uint32_len spkId
  have := encode_opt_uint32_le opkId?; have := encode_uint32_len pqId; have := bytes_encode_length kemCt
  change (BitCodec.encode ikA ++ BitCodec.encode ekA ++ BitCodec.encode spkId ++
    BitCodec.encode opkId? ++ BitCodec.encode pqId ++ BitCodec.encode kemCt).length ≤ 14788
  simp only [List.length_append]; omega

private theorem encode_bundleOfV_le {ℓ : ℕ} {Pt : Type} {b : (bundleT (ℓ := ℓ) (Pt := Pt)).denote}
    (h1 : b.1.length ≤ 32) (h3 : b.2.2.1.length ≤ 32) (h4 : b.2.2.2.1.length ≤ 64)
    (h5 : ∀ opk, b.2.2.2.2.1 = some opk → opk.2.length ≤ 32)
    (h7 : b.2.2.2.2.2.2.1.length ≤ 1568) (h8 : b.2.2.2.2.2.2.2.length ≤ 64) :
    (BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) b)).length ≤ 16232 := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, opk?, pqId, pqB, pqSig⟩; dsimp only at h1 h3 h4 h5 h7 h8
  have := bytes_encode_length ikB; have := encode_uint32_len spkId; have := bytes_encode_length spkB
  have := bytes_encode_length spkSig; have := encode_opt_opk_le opk? h5; have := encode_uint32_len pqId
  have := bytes_encode_length pqB; have := bytes_encode_length pqSig
  change (BitCodec.encode ikB ++ BitCodec.encode spkId ++ BitCodec.encode spkB ++ BitCodec.encode spkSig ++
    BitCodec.encode opk? ++ BitCodec.encode pqId ++ BitCodec.encode pqB ++ BitCodec.encode pqSig).length ≤ 16232
  simp only [List.length_append]; omega

private theorem encode_keyIndRdec_liftVal_le {ℓ : ℕ} {Pt : Type}
    {kr0 : (kiRT (ℓ := ℓ)).denote} (hShort : E2EKiRespShort kr0) :
    (BitCodec.encode (keyIndRdec (ℓ := ℓ) (Pt := Pt) (liftVal (Pt := Pt) (t := kiRT (ℓ := ℓ)) kr0))).length ≤ 2 ^ 17 := by
  rw [eq_of_heq (liftVal_heq (Pt := Pt) (t := kiRT (ℓ := ℓ)) kr0)]
  have hT : ∀ k ≤ 16, (BitCodec.encode k).length ≤ 12 := fun _ h => encode_small_nat_le h
  rcases kr0 with ⟨⟩ | ⟨ik, s⟩ | pk | ⟨ik, s⟩ | b | h | ⟨dk, h⟩ | ⟨⟩ | dk | _ | sk
  · have := hT 0 (by decide); change (BitCodec.encode (0 : ℕ)).length ≤ _; omega
  · have := hT 1 (by decide); have := bytes_encode_length ik; have := bytes_encode_length s
    obtain ⟨_, _⟩ := hShort; change (BitCodec.encode (1 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length ≤ _
    simp only [List.length_append]; omega
  · have := hT 2 (by decide); have := bytes_encode_length pk; have : pk.length ≤ 32 := hShort
    change (BitCodec.encode (2 : ℕ) ++ BitCodec.encode pk).length ≤ _; simp only [List.length_append]; omega
  · have := hT 3 (by decide); have := bytes_encode_length ik; have := bytes_encode_length s
    obtain ⟨_, _⟩ := hShort; change (BitCodec.encode (3 : ℕ) ++ BitCodec.encode ik ++ BitCodec.encode s).length ≤ _
    simp only [List.length_append]; omega
  · have := hT 4 (by decide); obtain ⟨h1, h3, h4, h5, h7, h8⟩ := hShort
    have := encode_bundleOfV_le (ℓ := ℓ) (Pt := Pt) (b := b) h1 h3 h4 h5 h7 h8
    change (BitCodec.encode (4 : ℕ) ++ BitCodec.encode (bundleOfV (ℓ := ℓ) (Pt := Pt) b)).length ≤ _
    rw [List.length_append]; omega
  · have := hT 5 (by decide); obtain ⟨h1, h2, h6⟩ := hShort
    have := encode_hdrOfV_le (ℓ := ℓ) (Pt := Pt) (h := h) h1 h2 h6
    change (BitCodec.encode (5 : ℕ) ++ BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) h)).length ≤ _
    rw [List.length_append]; omega
  · have := hT 6 (by decide); obtain ⟨hdk, h1, h2, h6⟩ := hShort
    have := encode_drKeyOfV_le (ℓ := ℓ) (Pt := Pt) (dk := dk) hdk
    have := encode_hdrOfV_le (ℓ := ℓ) (Pt := Pt) (h := h) h1 h2 h6
    change (BitCodec.encode (6 : ℕ) ++ BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) dk) ++
      BitCodec.encode (hdrOfV (ℓ := ℓ) (Pt := Pt) h)).length ≤ _; simp only [List.length_append]; omega
  · have := hT 7 (by decide); change (BitCodec.encode (7 : ℕ)).length ≤ _; omega
  · have := hT 8 (by decide); have := encode_drKeyOfV_le (ℓ := ℓ) (Pt := Pt) (dk := dk) hShort
    change (BitCodec.encode (8 : ℕ) ++ BitCodec.encode (drKeyOfV (ℓ := ℓ) (Pt := Pt) dk)).length ≤ _
    rw [List.length_append]; omega
  · exact False.elim hShort
  · have := hT 10 (by decide); have := bytes_encode_length sk; have : sk.length ≤ 32 := hShort
    change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode sk).length ≤ _; simp only [List.length_append]; omega

private theorem of_false_eq_not {b : Bool} (h : false = !b) : b = true := by cases b; cases h; rfl

private theorem forall_mem_snd_ite_cons {α : Type} (c : Bool) (x : α) (xs : List α) (P : α → Prop)
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ (if c = true then (false, xs) else (true, x :: xs)).2, P y := by
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · intro y hy; rcases List.mem_cons.mp hy with rfl | hyOld; exact hx; exact hxs y hyOld
  · exact hxs

private theorem map_take_ite_pres {α : Type} {xs : List α} {n : ℕ} {p : α → Bool} {f : α → α}
    {Q : α → Prop} (hQ : ∀ a ∈ xs, Q a) (hf : ∀ a, Q a → Q (f a)) :
    ∀ a ∈ (xs.take n).map (fun x => if p x = true then f x else x), Q a := by
  intro a ha; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  have hxQ := hQ x (List.mem_of_mem_take hx); split_ifs; exact hf x hxQ; exact hxQ

private theorem suppC_congr_comp {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {tbl : OpQTbl O T'}
    {Γ : List (Ty S₀)} {t : Ty S₀} {c₁ c₂ : Comp O I Γ t} {ρ : Env Γ} {v : t.denote}
    (hc : c₁ = c₂) (h : SuppC tbl c₁ ρ v) : SuppC tbl c₂ ρ v := hc ▸ h

end SharedSuppDefs

/-! ## §4. Unified Single-Pass PQXDH 13-Branch Walk (`E2EStStepDelta`) -/

section PqxdhDeltaWalk

@[expose] def E2EStStepDelta {S : Setup} {ℓ : ℕ}
    (st st' : (e2eKeyIndStateTy ℓ S).denote) (kr : (kiRT (ℓ := ℓ)).denote) (kqShort : Prop) : Prop :=
  (E2EKeyLenInv st → E2EKeyLenInv st') ∧
  (E2EKiRespLenInv st → E2EKiRespLenInv st') ∧
  (E2EKeyLenInv st → E2EKiRespLenInv st → E2EKiRespShort kr) ∧
  (kqShort → E2EKeyLenInv st → E2EKiRespLenInv st → E2EStShort st → E2EStShort st')

variable {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
  {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {ι : Type} {T : OracleSpec ι} {I₀ : Iface (e2eSig ℓ) T} {Γ : List (Ty (e2eSig ℓ))}

local notation "E2EO" => e2eOps ℓ P C K decT encT
local notation "E2EE" => Expr (e2eOps ℓ P C K decT encT) Γ
local notation "stepH" => mkStepAPqxdhHooks ℓ P C K decT encT I₀

private theorem e2eStStepDelta_noop {st : (e2eKeyIndStateTy ℓ S).denote} {kqShort : Prop} :
    E2EStStepDelta st st (.inl ()) kqShort :=
  ⟨id, id, fun _ _ => trivial, fun _ _ _ hSt => hSt⟩

private theorem suppE2E_rsE_none_delta {Δ : List (Ty (e2eSig ℓ))} [Ext Γ Δ]
    {stV : Var Γ (e2eKeyIndStateTy ℓ S)} {ρ' : Env Δ} {out : _}
    {st0 : (e2eKeyIndStateTy ℓ S).denote} {kqShort : Prop}
    (h : SuppE2E (Pt := Pt) (rsE (rNoneE (O := E2EO)) (v (O := E2EO) stV)) ρ' out)
    (hEq : (v (O := E2EO) stV).eval ρ' = st0 := by simp only [eval_v_cons, eval_v_refl]) :
    E2EStStepDelta st0 out.2 out.1 kqShort := by
  rw [suppE2E_pure_eq (suppE2E_rsE_fst h) rfl, (suppE2E_v_eq (suppE2E_rsE_snd h)).trans hEq]
  exact e2eStStepDelta_noop

private theorem mem_cons_all {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (hx : P x) (hxs : ∀ y ∈ xs, P y) : ∀ y ∈ x :: xs, P y :=
  fun _ hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (hxs _)

private theorem suppE2E_set2_eq {a b c : Ty (e2eSig ℓ)} {e1 : E2EE a} {e2 : E2EE b}
    {body : Expr E2EO (.prod a b :: Γ) c} {f : a.denote → b.denote → c.denote} {ρ : Env Γ} {v : c.denote}
    (h : SuppE2E (Pt := Pt) (.letE (.pair e1 e2) body) ρ v) (hp : E2EPureExpr (Pt := Pt) body = true)
    (heq : ∀ x y, body.eval (.cons (x, y) ρ) = f x y) :
    ∃ x y, SuppE2E (Pt := Pt) e1 ρ x ∧ SuppE2E (Pt := Pt) e2 ρ y ∧ v = f x y := by
  obtain ⟨_, ⟨x, y, hx, hy, rfl⟩, hb⟩ := h; exact ⟨x, y, hx, hy, (suppE2E_pure_eq hb hp).trans (heq x y)⟩

private theorem suppE2E_setPrinE_eq {stE : E2EE (e2eKeyIndStateTy ℓ S)} {psE : _} {ρ : Env Γ} {st' : _}
    (h : SuppE2E (Pt := Pt) (setPrinE stE psE) ρ st') :
    ∃ vst vps, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) psE ρ vps ∧ st' = (vst.1, vps, vst.2.2) :=
  suppE2E_set2_eq h rfl fun _ _ => rfl

private theorem suppE2E_setSpkE_eq {stE : E2EE (e2eKeyIndStateTy ℓ S)} {bsE : _} {ρ : Env Γ} {st' : _}
    (h : SuppE2E (Pt := Pt) (setSpkE stE bsE) ρ st') :
    ∃ vst vbs, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) bsE ρ vbs ∧ st' = (vst.1, vst.2.1, vbs, vst.2.2.2) :=
  suppE2E_set2_eq h rfl fun _ _ => rfl

private theorem suppE2E_setOpkE_eq {stE : E2EE (e2eKeyIndStateTy ℓ S)} {osE : _} {ρ : Env Γ} {st' : _}
    (h : SuppE2E (Pt := Pt) (setOpkE stE osE) ρ st') :
    ∃ vst vos, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) osE ρ vos ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vos, vst.2.2.2.2) := suppE2E_set2_eq h rfl fun _ _ => rfl

private theorem suppE2E_setSessE_eq {stE : E2EE (e2eKeyIndStateTy ℓ S)} {ssE : _} {ρ : Env Γ} {st' : _}
    (h : SuppE2E (Pt := Pt) (setSessE stE ssE) ρ st') :
    ∃ vst vss, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) ssE ρ vss ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vss, vst.2.2.2.2.2) := suppE2E_set2_eq h rfl fun _ _ => rfl

private theorem suppE2E_setRespE_eq {stE : E2EE (e2eKeyIndStateTy ℓ S)} {rsE' : _} {ρ : Env Γ} {st' : _}
    (h : SuppE2E (Pt := Pt) (setRespE stE rsE') ρ st') :
    ∃ vst vrs, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) rsE' ρ vrs ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vst.2.2.2.2.1, vrs, vst.2.2.2.2.2.2) :=
  suppE2E_set2_eq h rfl fun _ _ => rfl

private theorem suppE2E_setAdvE_eq {stE : E2EE (e2eKeyIndStateTy ℓ S)} {akE : _} {ρ : Env Γ} {st' : _}
    (h : SuppE2E (Pt := Pt) (setAdvE stE akE) ρ st') :
    ∃ vst vak, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) akE ρ vak ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vst.2.2.2.2.1, vst.2.2.2.2.2.1,
        vst.2.2.2.2.2.2.1, vst.2.2.2.2.2.2.2.1, vst.2.2.2.2.2.2.2.2.1, vst.2.2.2.2.2.2.2.2.2.1, vak) :=
  suppE2E_set2_eq h rfl fun _ _ => rfl

private theorem recordRespCFuel_supp_eq (nFuel : ℕ)
    {stE : E2EE (e2eKeyIndStateTy ℓ S)} {rE : E2EE (e2eRespEntryTy ℓ S)} {ρ : Env Γ}
    {st' : (e2eKeyIndStateTy ℓ S).denote}
    (hSupp : SuppC2E (Pt := Pt) (recordRespCFuel (S := S) stepH nFuel stE rE) ρ st') :
    ∃ vst vr rk, SuppE2E (Pt := Pt) stE ρ vst ∧ SuppE2E (Pt := Pt) rE ρ vr ∧
      ((∀ s ∈ vst.2.2.2.2.1, DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) → DrKeyLen32 rk) ∧
      st' = (vst.1, vst.2.1, vst.2.2.1, vst.2.2.2.1, vst.2.2.2.2.1,
        (vr.1, vr.2.1, vr.2.2.1, vr.2.2.2.1, vr.2.2.2.2.1, vr.2.2.2.2.2.1,
         vr.2.2.2.2.2.2.1, vr.2.2.2.2.2.2.2.1, rk, vr.2.2.2.2.2.2.2.2.2.1,
         vr.2.2.2.2.2.2.2.2.2.2) :: vst.2.2.2.2.2.1, vst.2.2.2.2.2.2) := by
  unfold recordRespCFuel letV bindV caseOptV findMV at hSupp
  obtain ⟨_, ⟨vst, vr, hvst, hvr, rfl⟩, found, ⟨vl, hvl, hmem⟩, rk, ⟨vf, hvf, hcopt⟩, hret⟩ := hSupp
  have hvlEq : vl = vst.2.2.2.2.1 := suppE2E_pure_eq hvl rfl
  have hvfEq : vf = found := suppE2E_v_eq hvf; subst vf
  have hrk : (∀ s ∈ vst.2.2.2.2.1, DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) → DrKeyLen32 rk := by
    intro hKiSess; cases hFound : found <;> rw [hFound] at hcopt
    · exact sDrKey96C_supp_len hcopt
    · rw [suppE2E_pure_eq hcopt rfl]; exact hKiSess _ (List.mem_of_mem_take (hvlEq ▸ hmem _ hFound))
  obtain ⟨vst', vrs, hvst', hvrs, hstEq⟩ := suppE2E_setRespE_eq hret
  obtain ⟨_, hvp, rfl⟩ := hvst'; have hvpEq := suppE2E_v_eq hvp; simp only [eval_v_cons, eval_v_refl] at hvpEq
  have hvrsEq := suppE2E_pure_eq hvrs rfl
  dsimp only [reSetRandE, reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal, reTested, reRev, stResp, eLet] at hvrsEq
  ev_e2e_at hvrsEq; refine ⟨vst, vr, rk, hvst, hvr, hrk, ?_⟩; rw [hstEq, hvpEq, hvrsEq]; rfl

private theorem initPrin1KeyBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : E2EE (FinT S.N_id)} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (initPrin1KeyBFuel (S := S) stepH nFuel stV uE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold initPrin1KeyBFuel letV bindV at hout; obtain ⟨_, -, vc, -, hite⟩ := hout
  cases vc; swap; exact suppE2E_rsE_none_delta hite
  obtain ⟨sk, hsk, pk, hpk, hret⟩ := hite
  have hskLen := sBytes32C_supp_len hsk; have hpkLen := callPrim_supp_post .x25519Base hpk
  have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl; dsimp only [rInitPrinE] at hrEq; ev_e2e_at hrEq
  obtain ⟨vst, vps, hvst, hvps, hstEq⟩ := suppE2E_setPrinE_eq (suppE2E_rsE_snd hret)
  have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
  have hvpsEq := suppE2E_pure_eq hvps rfl; dsimp only [stPrin] at hvpsEq; ev_e2e_at hvpsEq
  rw [hrEq, hstEq, hvstEq, hvpsEq]
  exact ⟨fun hKey => ⟨mem_cons_all hpkLen hKey.1, hKey.2⟩, fun hKi => ⟨mem_cons_all ⟨hskLen, hskLen⟩ hKi.1, hKi.2⟩,
    fun _ _ => ⟨hpkLen, hpkLen⟩, fun _ _ _ hSt => ⟨mem_cons_all hpkLen hSt.1, hSt.2⟩⟩

private theorem corruptBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : E2EE (FinT S.N_id)} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (corruptBFuel (S := S) stepH nFuel stV uE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold corruptBFuel letV caseOptV at hout; obtain ⟨_, -, vopt, hvopt, hcopt⟩ := hout
  cases vopt with
  | none => exact suppE2E_rsE_none_delta hcopt
  | some found =>
      have hfMem0 := suppE2E_eFind_some_mem hvopt rfl; dsimp only [stPrin] at hfMem0; ev_e2e_at hfMem0
      have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hcopt) rfl; dsimp only [rCorrE, peSec0, peSecSign] at hrEq; ev_e2e_at hrEq
      obtain ⟨vst, vps, hvst, hvps, hstEq⟩ := suppE2E_setPrinE_eq (suppE2E_rsE_snd hcopt)
      have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
      have hvpsEq := suppE2E_pure_eq hvps rfl
      dsimp only [eMap, peSetCorrE, peSec0, peIkPk, peSecSign, peSignPk, eLet, stPrin, Expr.eval] at hvpsEq
      simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvpsEq
      rw [hrEq, hstEq, hvstEq, hvpsEq]
      exact ⟨fun hKey => ⟨map_take_ite_pres hKey.1 fun _ h => h, hKey.2⟩,
        fun hKi => ⟨map_take_ite_pres hKi.1 fun _ h => h, hKi.2⟩, fun _ hKi => hKi.1 found hfMem0,
        fun _ _ _ hSt => ⟨map_take_ite_pres hSt.1 fun _ h => h, hSt.2⟩⟩

private theorem genSpkBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : E2EE (FinT S.N_id)} {jE : E2EE (FinT S.N_recv)} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (genSpkBFuel (S := S) stepH nFuel stV uE jE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold genSpkBFuel letV caseOptV bindV at hout; obtain ⟨_, -, vc, -, hite⟩ := hout
  cases vc; swap; exact suppE2E_rsE_none_delta hite
  obtain ⟨vopt, hvopt, hcopt⟩ := hite; cases vopt with
  | none => exact suppE2E_rsE_none_delta hcopt
  | some uFound =>
      have huMem := suppE2E_eFind_some_mem hvopt rfl; dsimp only [stPrin] at huMem; ev_e2e_at huMem
      obtain ⟨_, hspkSk, _, hspkPk, _, -, _, hspkSig, _, hpqKp, _, -, _, hpqSig, hret⟩ := hcopt
      have hskLen := sBytes32C_supp_len hspkSk; have hpkLen := callPrim_supp_post .x25519Base hspkPk
      have hsig1Len := callPrim_supp_post .sigSign hspkSig; obtain ⟨hpqPkLen, hpqSkLen⟩ := sKemKeyGenC_supp_len hpqKp
      have hsig2Len := callPrim_supp_post .sigSign hpqSig
      have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
      dsimp only [rBundleE, peIkPk, mkStepAPqxdhHooks, e2ePureOp, eLet] at hrEq; ev_e2e_at hrEq
      obtain ⟨vst, vbs, hvst, hvbs, hstEq⟩ := suppE2E_setSpkE_eq (suppE2E_rsE_snd hret)
      have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
      have hvbsEq := suppE2E_pure_eq hvbs rfl; dsimp only [stSpk, Expr.eval] at hvbsEq
      simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvbsEq
      rw [hrEq, hstEq, hvstEq, hvbsEq]
      exact ⟨fun hKey => ⟨hKey.1, mem_cons_all hpkLen hKey.2.1, hKey.2.2⟩,
        fun hKi => ⟨hKi.1, mem_cons_all hskLen hKi.2.1, hKi.2.2⟩,
        fun hKey _ => ⟨hKey.1 uFound huMem, hpkLen, hsig1Len,
          fun _ h => Bool.noConfusion (congrArg Option.isSome h), hpqPkLen, hsig2Len⟩,
        fun _ _ _ hSt => ⟨hSt.1, mem_cons_all ⟨hsig1Len, hpqSkLen, hpqPkLen, hsig2Len⟩ hSt.2.1, hSt.2.2⟩⟩

private theorem genOpkBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : E2EE (FinT S.N_id)} {jE : E2EE (FinT S.N_recv)} {oE : E2EE (FinT S.N_opk)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (genOpkBFuel (S := S) stepH nFuel stV uE jE oE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold genOpkBFuel letV bindV at hout; obtain ⟨_, -, vc, -, hite⟩ := hout
  cases vc; swap; exact suppE2E_rsE_none_delta hite
  obtain ⟨_, hopkSk, _, hopkPk, hret⟩ := hite
  have hskLen := sBytes32C_supp_len hopkSk; have hpkLen := callPrim_supp_post .x25519Base hopkPk
  have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl; dsimp only [rPkE] at hrEq; ev_e2e_at hrEq
  obtain ⟨vst, vos, hvst, hvos, hstEq⟩ := suppE2E_setOpkE_eq (suppE2E_rsE_snd hret)
  have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
  have hvosEq := suppE2E_pure_eq hvos rfl; dsimp only [stOpk] at hvosEq; ev_e2e_at hvosEq
  rw [hrEq, hstEq, hvstEq, hvosEq]
  exact ⟨fun hKey => ⟨hKey.1, hKey.2.1, mem_cons_all hpkLen hKey.2.2.1, hKey.2.2.2⟩,
    id, fun _ _ => hpkLen, fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, mem_cons_all hskLen hSt.2.2.1, hSt.2.2.2⟩⟩

private theorem initiateCFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {sidE : E2EE (e2eSidT S)} {uE : E2EE (FinT S.N_id)} {bndE : E2EE e2eBndT}
    {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt) (initiateCFuel (S := S) stepH nFuel stV sidE uE bndE) ρ out)
    (hsPure : E2EPureExpr (Pt := Pt) sidE = true) (huPure : E2EPureExpr (Pt := Pt) uE = true)
    (hbPure : E2EPureExpr (Pt := Pt) bndE = true) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 (E2EBndShort (ℓ := ℓ) (bndE.eval ρ)) := by
  unfold initiateCFuel letV caseOptV bindV at hout; obtain ⟨vsub, hvsub, vc1, -, h1⟩ := hout
  have hbndEq : vsub.2.2 = bndE.eval ρ := congrArg (fun p => p.2.2) (suppE2E_pure_eq hvsub (by
    change (E2EPureExpr (Pt := Pt) sidE && (E2EPureExpr (Pt := Pt) uE && E2EPureExpr (Pt := Pt) bndE)) = true
    simp only [hsPure, huPure, hbPure, Bool.and_self]))
  cases vc1; swap; exact suppE2E_rsE_none_delta h1
  obtain ⟨vo1, hvo1, h2⟩ := h1; cases vo1 with
  | none => exact suppE2E_rsE_none_delta h2
  | some uFound =>
      have huMem := suppE2E_eFind_some_mem hvo1 rfl; dsimp only [stPrin] at huMem; ev_e2e_at huMem
      obtain ⟨_, -, vc2, -, h3⟩ := h2; cases vc2; swap; exact suppE2E_rsE_none_delta h3
      obtain ⟨_, hekASk, _, -, _, -, _, -, _, -, vc3, -, h4⟩ := h3
      have hekSkLen := sBytes32C_supp_len hekASk; cases vc3; swap; exact suppE2E_rsE_none_delta h4
      obtain ⟨enc?, henc?, vo2, hvo2, h5⟩ := h4; have hvo2Eq : vo2 = enc? := suppE2E_v_eq hvo2; subst vo2
      cases hEnc : enc? with
      | none => rw [hEnc] at h5; exact suppE2E_rsE_none_delta h5
      | some sc =>
          rw [hEnc] at h5; obtain ⟨_, hscCtLen⟩ := callPrim_supp_post .kemEncaps henc? sc hEnc
          obtain ⟨_, hekAPk, _, -, _, -, _, -, _, -, _, hdrKeyReal, _, -, _, -,
            hdrOut, hhdrOut, sessV, hsessV, prk?, hprk?, drKeyRand, ⟨vprk, hvprk, hcprk⟩, fh, -, hret⟩ := h5
          have hekLen := callPrim_supp_post .x25519Base hekAPk
          have hdrRealLen := callPrim_supp_post .hkdfDerive96 hdrKeyReal
          have hhdrEq := suppE2E_pure_eq hhdrOut rfl
          dsimp only [peIkPk, bndSpkId, bndOpkB, bndPqId, optMapE, eCaseOpt] at hhdrEq; ev_e2e_at hhdrEq
          have hsessEq := suppE2E_pure_eq hsessV rfl
          dsimp only [bndIkB, bndSpkB, bndOpkB, bndPqB, optMapE, eCaseOpt, isSomeE] at hsessEq; ev_e2e_at hsessEq
          have hvprkEq : vprk = prk? := suppE2E_v_eq hvprk; subst vprk
          have hdrRandOfKi : E2EKiRespLenInv (ρ.get stV) → DrKeyLen32 drKeyRand := fun hKi => by
            have hprkLen := partnerRandKeyCFuel_supp_len nFuel hprk? fun vrs hvrs r hr => by
              rw [suppE2E_pure_eq hvrs rfl] at hr; dsimp only [stResp, Expr.eval] at hr
              simp only [eval_v_cons, eval_v_refl] at hr; exact (hKi.2.2.2 r hr).2
            cases hPrk : prk? <;> rw [hPrk] at hcprk
            · exact sDrKey96C_supp_len hcprk
            · rw [suppE2E_v_eq hcprk]; exact hprkLen _ hPrk
          have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
          dsimp only [eCaseOpt, rInitUnfreshE, rHdrE] at hrEq; ev_e2e_at hrEq
          obtain ⟨vst, vss, hvst, hvss, hstEq⟩ := suppE2E_setSessE_eq (suppE2E_rsE_snd hret)
          have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
          have hvssEq := suppE2E_pure_eq hvss rfl
          dsimp only [ieSetRandE, ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq, ieSpkHon,
            ieOpkHon, iePqHon, ieEkSk, ieFresh, ieReal, ieHdr, ieTested, ieRev, stSess, eLet, Expr.eval] at hvssEq
          simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvssEq
          rw [hrEq, hstEq, hvstEq, hvssEq]
          refine ⟨id, fun hKi => ⟨hKi.1, hKi.2.1, mem_cons_all (by rw [hsessEq]; exact ⟨hdrRealLen, hdrRandOfKi hKi⟩) hKi.2.2.1, hKi.2.2.2⟩,
            fun hKey _ => by
              have hh : E2EHdrShort hdrOut := by rw [hhdrEq]; exact ⟨hKey.1 uFound huMem, hekLen, hscCtLen⟩
              cases fh <;> [exact ⟨hdrRealLen, hh⟩; exact hh],
            fun hbShort hKey hKi hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, mem_cons_all (by
              have hh : E2EHdrShort hdrOut := by rw [hhdrEq]; exact ⟨hKey.1 uFound huMem, hekLen, hscCtLen⟩
              rw [hsessEq, hbndEq]
              refine ⟨hbShort.1, hbShort.2.1, ?_, hekSkLen, hdrRealLen, hdrRandOfKi hKi, hh⟩
              rcases hOpt : (bndE.eval ρ).2.2.2.2.1 with _ | opk
              · intro _ h; cases Option.mem_def.mp h
              · intro pk hpk; rw [Option.mem_def] at hpk; injection hpk with hpkEq
                exact hpkEq ▸ hbShort.2.2 opk (Option.mem_def.2 hOpt)) hSt.2.2.2.1, hSt.2.2.2.2⟩⟩

private theorem accept_hdr_lens {b1 b2 b3 : Bool} {ik ek : Bytes}
    (h : false = !(b1 && (b2 && (b3 && (decide (ik.length = 32) && decide (ek.length = 32)))))) :
    ik.length ≤ 32 ∧ ek.length ≤ 32 := by
  obtain ⟨hIk, hEk⟩ := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1
    (Bool.and_eq_true_iff.1 (of_false_eq_not h)).2).2).2
  exact ⟨(of_decide_eq_true hIk).le, (of_decide_eq_true hEk).le⟩

private theorem accept_common_tail {Δ : List (Ty (e2eSig ℓ))} {st0 : (e2eKeyIndStateTy ℓ S).denote}
    {nFuel : ℕ} {ρ' : Env Δ} {out : (kiRT (ℓ := ℓ)).denote × (e2eKeyIndStateTy ℓ S).denote} {kqShort : Prop}
    {st1E : Expr E2EO Δ (e2eKeyIndStateTy ℓ S)} {rE : Expr E2EO Δ (e2eRespEntryTy ℓ S)}
    {drKey : (e2eDrKeyT (ℓ := ℓ)).denote} {st2 : (e2eKeyIndStateTy ℓ S).denote}
    (hdrLen : DrKeyLen32 drKey)
    (hst2 : SuppC2E (Pt := Pt) (recordRespCFuel (S := S) stepH nFuel st1E rE) ρ' st2)
    (hOut : out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl drKey)))))))) ∨
      out.1 = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))))
    (hst2Eq : out.2 = st2)
    (hSt1 : ∀ vst1, SuppE2E (Pt := Pt) st1E ρ' vst1 →
      vst1.2.1 = st0.2.1 ∧ vst1.2.2.1 = st0.2.2.1 ∧ vst1.2.2.2.2.1 = st0.2.2.2.2.1 ∧
      vst1.2.2.2.2.2.1 = st0.2.2.2.2.2.1 ∧ vst1.2.2.2.2.2.2.2.2.2.2 = st0.2.2.2.2.2.2.2.2.2.2 ∧
      ((∀ o ∈ st0.2.2.2.1, o.2.2.1.length ≤ 32) → ∀ o ∈ vst1.2.2.2.1, o.2.2.1.length ≤ 32) ∧
      ((∀ o ∈ st0.2.2.2.1, o.2.1.length ≤ 32) → ∀ o ∈ vst1.2.2.2.1, o.2.1.length ≤ 32) ∧
      ((∀ ke ∈ st0.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32) → ∀ ke ∈ vst1.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32))
    (hVr : ∀ vr, SuppE2E (Pt := Pt) rE ρ' vr →
      DrKeyLen32 vr.2.2.2.2.2.2.2.1 ∧
      (E2EKeyLenInv st0 → E2EStShort st0 →
        vr.2.1.length ≤ 32 ∧ vr.2.2.1.length ≤ 32 ∧ (∀ pk ∈ vr.2.2.2.1, pk.length ≤ 32) ∧
        vr.2.2.2.2.1.length ≤ 1568 ∧ vr.2.2.2.2.2.1.1.length ≤ 32 ∧ vr.2.2.2.2.2.1.2.1.length ≤ 32)) :
    E2EStStepDelta st0 out.2 out.1 kqShort := by
  obtain ⟨vst1, vr, rk, hvst1, hvr, hrk, hst2'⟩ := recordRespCFuel_supp_eq (I₀ := I₀) nFuel hst2
  obtain ⟨hP, hSp, hSe, hRe, hAd, hOk, hOs, hSn⟩ := hSt1 vst1 hvst1
  obtain ⟨hVrDr, hVrSh⟩ := hVr vr hvr
  rw [hst2Eq, hst2']
  refine ⟨fun hKey => ⟨hP ▸ hKey.1, hSp ▸ hKey.2.1, hOk hKey.2.2.1, hAd ▸ hKey.2.2.2⟩,
    fun hKi => ⟨hP ▸ hKi.1, hSp ▸ hKi.2.1, hSe ▸ hKi.2.2.1,
      mem_cons_all ⟨hVrDr, hrk (hSe ▸ fun s hs => (hKi.2.2.1 s hs).2)⟩ (hRe ▸ hKi.2.2.2)⟩,
    fun _ _ => by rcases hOut with h | h <;> rw [h]; exact hdrLen; trivial,
    fun _ hKey hKi hSt => ?_⟩
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := hVrSh hKey hSt
  exact ⟨hP ▸ hSt.1, hSp ▸ hSt.2.1, hOs hSt.2.2.1, hSe ▸ hSt.2.2.2.1,
    mem_cons_all ⟨v1, v2, v3, v4, ⟨v5, v6⟩, hVrDr, hrk (hSe ▸ fun s hs => (hKi.2.2.1 s hs).2)⟩ (hRe ▸ hSt.2.2.2.2.1),
    hSn hSt.2.2.2.2.2.1, hAd ▸ hSt.2.2.2.2.2.2⟩

private theorem acceptOpkBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {kE : E2EE (FinT S.N_id)} {jE : E2EE (FinT S.N_recv)} {oE : E2EE (FinT S.N_opk)}
    {hdrE : E2EE e2eHdrT} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (acceptOpkBFuel (S := S) stepH nFuel stV kE jE oE hdrE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold acceptOpkBFuel letV caseOptV bindV at hout
  obtain ⟨_, -, vc1, hvc1, h1⟩ := hout; cases vc1; swap; exact suppE2E_rsE_none_delta h1
  have hGF := suppE2E_pure_eq hvc1 rfl
  dsimp only [mkStepAPqxdhHooks, e2ePureOp, optPu32EqE, natEqE, hdrSpkId, hdrPqId, hdrOpkId,
    hdrIkA, hdrEkA, finValE, e2eOps, Ops.sum, e2ePureOps, E2EPureOp.eval] at hGF; ev_e2e_at hGF
  obtain ⟨hHdrIk, hHdrEk⟩ := accept_hdr_lens hGF
  obtain ⟨vc2, -, h2⟩ := h1; cases vc2; swap; exact suppE2E_rsE_none_delta h2
  obtain ⟨_, -, vc3, -, h3⟩ := h2; cases vc3; swap; exact suppE2E_rsE_none_delta h3
  obtain ⟨vo1, hvo1, h4⟩ := h3; cases vo1 with
  | none => exact suppE2E_rsE_none_delta h4
  | some kFound =>
      have hkMem := suppE2E_eFind_some_mem hvo1 rfl; dsimp only [stPrin] at hkMem; ev_e2e_at hkMem
      obtain ⟨vo2, hvo2, h5⟩ := h4; cases vo2 with
      | none => exact suppE2E_rsE_none_delta h5
      | some bFound =>
          have hbMem := suppE2E_eFind_some_mem hvo2 rfl; dsimp only [stSpk] at hbMem; ev_e2e_at hbMem
          obtain ⟨vo3, hvo3, h6⟩ := h5; cases vo3 with
          | none => exact suppE2E_rsE_none_delta h6
          | some oFound =>
              have hoMem := suppE2E_eFind_some_mem hvo3 rfl; dsimp only [stOpk] at hoMem; ev_e2e_at hoMem
              obtain ⟨vc4, -, h7⟩ := h6; cases vc4; swap; exact suppE2E_rsE_none_delta h7
              obtain ⟨seenRes, hseenRes, acc?, hacc?, vo4, hvo4, h8⟩ := h7
              have hseenEq := suppE2E_pure_eq hseenRes rfl; have hvo4Eq : vo4 = acc? := suppE2E_v_eq hvo4; subst vo4
              cases hAcc : acc? with
              | none => rw [hAcc] at h8; exact suppE2E_rsE_none_delta h8
              | some drKey =>
                  rw [hAcc] at h8; have hdrLen := acceptKeysC_supp_len hacc? drKey hAcc
                  obtain ⟨fh, -, st2, hst2, hret⟩ := h8
                  have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
                  dsimp only [eCaseOpt, rDrKeyE, rAcceptFreshE] at hrEq; ev_e2e_at hrEq
                  refine accept_common_tail hdrLen hst2 (by cases fh <;> [exact Or.inl hrEq; exact Or.inr hrEq])
                    (suppE2E_rsE_snd hret) (fun vst1 hvst1 => ?_) (fun vr hvr => ?_)
                  · obtain ⟨_, ⟨vst0, _, hvst0, ⟨vos, _, hvos, ⟨_, vseen, -, hvseen, rfl⟩, rfl⟩, rfl⟩, hb⟩ := hvst1
                    have hvst0Eq := suppE2E_v_eq hvst0; simp only [eval_v_cons, eval_v_refl] at hvst0Eq
                    have hvosEq := suppE2E_pure_eq hvos rfl
                    dsimp only [eMap, oeSetConsE, stOpk, eLet, Expr.eval] at hvosEq
                    simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvosEq
                    rw [suppE2E_pure_eq hb rfl, hvst0Eq, hvosEq]
                    refine ⟨rfl, rfl, rfl, rfl, rfl, fun h => map_take_ite_pres h fun _ x => x,
                      fun h => map_take_ite_pres h fun _ x => x, fun h ke hke => ?_⟩
                    rw [suppE2E_pure_eq hvseen rfl] at hke; dsimp only [Expr.eval] at hke
                    simp only [eval_v_cons, eval_v_refl] at hke; rw [hseenEq] at hke
                    dsimp only [checkSeenEFuel, stSeen, hdrPqId, hdrSpkId, hdrEkA, finValE,
                      mkStepAPqxdhHooks, e2ePureOp, eLet] at hke; ev_e2e_at hke
                    exact forall_mem_snd_ite_cons _ _ _ (fun ke => ke.2.2.2.length ≤ 32) hHdrEk h ke hke
                  · have hvrEq := suppE2E_pure_eq hvr rfl
                    dsimp only [peIkPk, beSpkPk, oePk, bePqPk, isSomeE] at hvrEq; ev_e2e_at hvrEq; rw [hvrEq]
                    exact ⟨hdrLen, fun hKey hSt => ⟨hKey.1 kFound hkMem, hKey.2.1 bFound hbMem,
                      fun pk hpk => by rw [Option.mem_def] at hpk; injection hpk with h; exact h ▸ hKey.2.2.1 oFound hoMem,
                      (hSt.2.1 bFound hbMem).2.2.1, hHdrIk, hHdrEk⟩⟩

private theorem acceptNoOpkBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {kE : E2EE (FinT S.N_id)} {jE : E2EE (FinT S.N_recv)} {lE : E2EE (FinT S.N_no_opk)}
    {hdrE : E2EE e2eHdrT} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (acceptNoOpkBFuel (S := S) stepH nFuel stV kE jE lE hdrE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold acceptNoOpkBFuel letV caseOptV bindV at hout
  obtain ⟨_, -, vc1, hvc1, h1⟩ := hout; cases vc1; swap; exact suppE2E_rsE_none_delta h1
  have hGF := suppE2E_pure_eq hvc1 rfl
  dsimp only [mkStepAPqxdhHooks, e2ePureOp, isNoneE, natEqE, hdrSpkId, hdrPqId, hdrOpkId,
    hdrIkA, hdrEkA, finValE, e2eOps, Ops.sum, e2ePureOps, E2EPureOp.eval] at hGF; ev_e2e_at hGF
  obtain ⟨hHdrIk, hHdrEk⟩ := accept_hdr_lens hGF
  obtain ⟨vc2, -, h2⟩ := h1; cases vc2; swap; exact suppE2E_rsE_none_delta h2
  obtain ⟨_, -, vc3, -, h3⟩ := h2; cases vc3; swap; exact suppE2E_rsE_none_delta h3
  obtain ⟨vo1, hvo1, h4⟩ := h3; cases vo1 with
  | none => exact suppE2E_rsE_none_delta h4
  | some kFound =>
      have hkMem := suppE2E_eFind_some_mem hvo1 rfl; dsimp only [stPrin] at hkMem; ev_e2e_at hkMem
      obtain ⟨vo2, hvo2, h5⟩ := h4; cases vo2 with
      | none => exact suppE2E_rsE_none_delta h5
      | some bFound =>
          have hbMem := suppE2E_eFind_some_mem hvo2 rfl; dsimp only [stSpk] at hbMem; ev_e2e_at hbMem
          obtain ⟨seenRes, hseenRes, acc?, hacc?, vo3, hvo3, h6⟩ := h5
          have hseenEq := suppE2E_pure_eq hseenRes rfl; have hvo3Eq : vo3 = acc? := suppE2E_v_eq hvo3; subst vo3
          cases hAcc : acc? with
          | none => rw [hAcc] at h6; exact suppE2E_rsE_none_delta h6
          | some drKey =>
              rw [hAcc] at h6; have hdrLen := acceptKeysC_supp_len hacc? drKey hAcc
              obtain ⟨fh, -, st2, hst2, hret⟩ := h6
              have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl
              dsimp only [eCaseOpt, rDrKeyE, rAcceptFreshE] at hrEq; ev_e2e_at hrEq
              refine accept_common_tail hdrLen hst2 (by cases fh <;> [exact Or.inl hrEq; exact Or.inr hrEq])
                (suppE2E_rsE_snd hret) (fun vst1 hvst1 => ?_) (fun vr hvr => ?_)
              · obtain ⟨_, ⟨vst0, _, hvst0, ⟨_, vseen, -, hvseen, rfl⟩, rfl⟩, hb⟩ := hvst1
                have hvst0Eq := suppE2E_v_eq hvst0; simp only [eval_v_cons, eval_v_refl] at hvst0Eq
                rw [suppE2E_pure_eq hb rfl, hvst0Eq]
                refine ⟨rfl, rfl, rfl, rfl, rfl, id, id, fun h ke hke => ?_⟩
                rw [suppE2E_pure_eq hvseen rfl] at hke; dsimp only [Expr.eval] at hke
                simp only [eval_v_cons, eval_v_refl] at hke; rw [hseenEq] at hke
                dsimp only [checkSeenEFuel, stSeen, hdrPqId, hdrSpkId, hdrEkA, finValE,
                  mkStepAPqxdhHooks, e2ePureOp, eLet] at hke; ev_e2e_at hke
                exact forall_mem_snd_ite_cons _ _ _ (fun ke => ke.2.2.2.length ≤ 32) hHdrEk h ke hke
              · have hvrEq := suppE2E_pure_eq hvr rfl
                dsimp only [peIkPk, beSpkPk, bePqPk, isSomeE] at hvrEq; ev_e2e_at hvrEq; rw [hvrEq]
                exact ⟨hdrLen, fun hKey hSt => ⟨hKey.1 kFound hkMem, hKey.2.1 bFound hbMem,
                  (fun _ h => by cases Option.mem_def.mp h), (hSt.2.1 bFound hbMem).2.2.1, hHdrIk, hHdrEk⟩⟩

private theorem delta_map_resp {st0 st' : (e2eKeyIndStateTy ℓ S).denote} {kr : (kiRT (ℓ := ℓ)).denote}
    {kqShort : Prop} {K0 : ℕ} {p : _ → Bool} {f : _ → _}
    (hst : st' = (st0.1, st0.2.1, st0.2.2.1, st0.2.2.2.1, st0.2.2.2.2.1,
      (st0.2.2.2.2.2.1.take K0).map (fun x => if p x = true then f x else x), st0.2.2.2.2.2.2))
    (hf1 : ∀ r, (DrKeyLen32 r.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 r.2.2.2.2.2.2.2.2.1) →
      DrKeyLen32 (f r).2.2.2.2.2.2.2.1 ∧ DrKeyLen32 (f r).2.2.2.2.2.2.2.2.1)
    (hf2 : ∀ r, E2ERespEntryShort r → E2ERespEntryShort (f r))
    (hKr : E2EKiRespLenInv st0 → E2EKiRespShort kr) : E2EStStepDelta st0 st' kr kqShort :=
  hst ▸ ⟨id, fun hKi => ⟨hKi.1, hKi.2.1, hKi.2.2.1, map_take_ite_pres hKi.2.2.2 hf1⟩,
    fun _ => hKr, fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, map_take_ite_pres hSt.2.2.2.2.1 hf2, hSt.2.2.2.2.2⟩⟩

private theorem delta_map_sess {st0 st' : (e2eKeyIndStateTy ℓ S).denote} {kr : (kiRT (ℓ := ℓ)).denote}
    {kqShort : Prop} {K0 : ℕ} {p : _ → Bool} {f : _ → _}
    (hst : st' = (st0.1, st0.2.1, st0.2.2.1, st0.2.2.2.1,
      (st0.2.2.2.2.1.take K0).map (fun x => if p x = true then f x else x), st0.2.2.2.2.2))
    (hf1 : ∀ s, (DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 s.2.2.2.2.2.2.2.2.2.2.2.2.1) →
      DrKeyLen32 (f s).2.2.2.2.2.2.2.2.2.2.2.1 ∧ DrKeyLen32 (f s).2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hf2 : ∀ s, E2EInitEntryShort s → E2EInitEntryShort (f s))
    (hKr : E2EKiRespLenInv st0 → E2EKiRespShort kr) : E2EStStepDelta st0 st' kr kqShort :=
  hst ▸ ⟨id, fun hKi => ⟨hKi.1, hKi.2.1, map_take_ite_pres hKi.2.2.1 hf1, hKi.2.2.2⟩,
    fun _ => hKr, fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, map_take_ite_pres hSt.2.2.2.1 hf2, hSt.2.2.2.2⟩⟩

private theorem testBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {sidE : E2EE (e2eSidT S)} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (testBFuel (S := S) stepH nFuel stV sidE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold testBFuel letV caseOptV at hout; obtain ⟨_, -, vc, -, h1⟩ := hout
  cases vc; swap; exact suppE2E_rsE_none_delta h1
  obtain ⟨vo1, hvo1, h2⟩ := h1; cases vo1 with
  | none =>
      obtain ⟨vo2, hvo2, h3⟩ := h2; cases vo2 with
      | none => exact suppE2E_rsE_none_delta h3
      | some rFound =>
          have hrMem := suppE2E_eFind_some_mem hvo2 rfl; dsimp only [stResp] at hrMem; ev_e2e_at hrMem
          have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h3) rfl
          simp only [rDrKeyE, stSecb, reReal, reRand, eval_v_cons, eval_v_refl, env_get_zero, Expr.eval] at hrEq
          obtain ⟨vst, vrs, hvst, hvrs, hstEq⟩ := suppE2E_setRespE_eq (suppE2E_rsE_snd h3)
          have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
          have hvrsEq := suppE2E_pure_eq hvrs rfl
          dsimp only [eMap, reSetTestedE, reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal, reRand, reRev, eLet, stResp, Expr.eval] at hvrsEq
          simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvrsEq
          subst hvstEq hvrsEq; exact delta_map_resp hstEq (fun _ h => h) (fun _ h => h) fun hKi => by
            rw [hrEq]; by_cases hb : (ρ.get stV).1 = true
            · simp only [hb, ↓reduceIte, E2EKiRespShort]; exact (hKi.2.2.2 rFound hrMem).1
            · simp only [hb, E2EKiRespShort]; exact (hKi.2.2.2 rFound hrMem).2
  | some eFound =>
      have heMem := suppE2E_eFind_some_mem hvo1 rfl; dsimp only [stSess] at heMem; ev_e2e_at heMem
      have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h2) rfl
      simp only [rDrKeyE, stSecb, ieReal, ieRand, eval_v_cons, eval_v_refl, env_get_zero, Expr.eval] at hrEq
      obtain ⟨vst, vss, hvst, hvss, hstEq⟩ := suppE2E_setSessE_eq (suppE2E_rsE_snd h2)
      have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
      have hvssEq := suppE2E_pure_eq hvss rfl
      dsimp only [eMap, ieSetTestedE, ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq,
        ieSpkHon, ieOpkHon, iePqHon, ieEkSk, ieFresh, ieReal, ieRand, ieHdr, ieRev, eLet, stSess, Expr.eval] at hvssEq
      simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvssEq
      subst hvstEq hvssEq; exact delta_map_sess hstEq (fun _ h => h) (fun _ h => h) fun hKi => by
        rw [hrEq]; by_cases hb : (ρ.get stV).1 = true
        · simp only [hb, ↓reduceIte, E2EKiRespShort]; exact (hKi.2.2.1 eFound heMem).1
        · simp only [hb, E2EKiRespShort]; exact (hKi.2.2.1 eFound heMem).2

private theorem ro1KeyRealB_supp_delta {stV : Var Γ (e2eKeyIndStateTy ℓ S)} {secE : E2EE (PB 192)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (ro1KeyRealB (S := S) stepH stV secE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold ro1KeyRealB bindV at hout; obtain ⟨_, hdk, hret⟩ := hout
  have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl; dsimp only [rDrKeyE] at hrEq; ev_e2e_at hrEq
  have hstEq : out.2 = ρ.get stV := by
    have h := suppE2E_rsE_snd hret; simpa only [SuppE2E, SuppEBy, v, Ext.wk, Ext.refl, Ext.step, env_get_succ] using h
  rw [hrEq, hstEq]; exact ⟨id, id, fun _ _ => callPrim_supp_post .hkdfDerive96 hdk, fun _ _ _ h => h⟩

private theorem revealBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {sidE : E2EE (e2eSidT S)} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (revealBFuel (S := S) stepH nFuel stV sidE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold revealBFuel letV caseOptV at hout; obtain ⟨_, -, vo1, hvo1, h1⟩ := hout
  cases vo1 with
  | none =>
      obtain ⟨vo2, hvo2, h2⟩ := h1; cases vo2 with
      | none => exact suppE2E_rsE_none_delta h2
      | some rFound =>
          have hrMem := suppE2E_eFind_some_mem hvo2 rfl; dsimp only [stResp] at hrMem; ev_e2e_at hrMem
          obtain ⟨vc, -, h3⟩ := h2; cases vc; swap; exact suppE2E_rsE_none_delta h3
          have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h3) rfl; dsimp only [rDrKeyE, reReal] at hrEq; ev_e2e_at hrEq
          obtain ⟨vst, vrs, hvst, hvrs, hstEq⟩ := suppE2E_setRespE_eq (suppE2E_rsE_snd h3)
          have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
          have hvrsEq := suppE2E_pure_eq hvrs rfl
          dsimp only [eMap, reSetRevE, reSid, reIk, reSpk, reOpk, rePq, reHdr, reSendHon, reReal, reRand, reTested, eLet, stResp, Expr.eval] at hvrsEq
          simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvrsEq
          subst hvstEq hvrsEq; exact delta_map_resp hstEq (fun _ h => h) (fun _ h => h)
            fun hKi => hrEq ▸ (hKi.2.2.2 rFound hrMem).1
  | some eFound =>
      have heMem := suppE2E_eFind_some_mem hvo1 rfl; dsimp only [stSess] at heMem; ev_e2e_at heMem
      obtain ⟨vc, -, h2⟩ := h1; cases vc; swap; exact suppE2E_rsE_none_delta h2
      have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h2) rfl; dsimp only [rDrKeyE, ieReal] at hrEq; ev_e2e_at hrEq
      obtain ⟨vst, vss, hvst, hvss, hstEq⟩ := suppE2E_setSessE_eq (suppE2E_rsE_snd h2)
      have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
      have hvssEq := suppE2E_pure_eq hvss rfl
      dsimp only [eMap, ieSetRevE, ieSid, ieHonPeer, iePeerIk, iePeerSpk, iePeerOpk, iePeerPq,
        ieSpkHon, ieOpkHon, iePqHon, ieEkSk, ieFresh, ieReal, ieRand, ieHdr, ieTested, eLet, stSess, Expr.eval] at hvssEq
      simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvssEq
      subst hvstEq hvssEq; exact delta_map_sess hstEq (fun _ h => h) (fun _ h => h)
        fun hKi => hrEq ▸ (hKi.2.2.1 eFound heMem).1

private theorem registerB_supp_delta {stV : Var Γ (e2eKeyIndStateTy ℓ S)} {skE : E2EE (PB 32)}
    {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (registerB (S := S) stepH stV skE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold registerB letV bindV at hout; obtain ⟨skV, -, vc, hvc, h1⟩ := hout
  cases vc; swap; exact suppE2E_rsE_none_delta h1
  have hGF := suppE2E_pure_eq hvc rfl
  dsimp only [mkStepAPqxdhHooks, e2ePureOp, natEqE, e2eOps, Ops.sum, e2ePureOps, E2EPureOp.eval] at hGF; ev_e2e_at hGF
  have hskLen : skV.length ≤ 32 := (of_decide_eq_true (of_false_eq_not hGF)).le
  obtain ⟨_, hpk, hret⟩ := h1; have hpkLen := callPrim_supp_post .x25519Base hpk
  have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst hret) rfl; dsimp only [rPkE] at hrEq; ev_e2e_at hrEq
  obtain ⟨vst, vak, hvst, hvak, hstEq⟩ := suppE2E_setAdvE_eq (suppE2E_rsE_snd hret)
  have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
  have hvakEq := suppE2E_pure_eq hvak rfl; dsimp only [stAdv] at hvakEq; ev_e2e_at hvakEq
  rw [hrEq, hstEq, hvstEq, hvakEq]
  exact ⟨fun hKey => ⟨hKey.1, hKey.2.1, hKey.2.2.1, mem_cons_all hpkLen hKey.2.2.2⟩, id, fun _ _ => hpkLen,
    fun _ _ _ hSt => ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, mem_cons_all hskLen hSt.2.2.2.2.2.2⟩⟩

private theorem revealSpkBFuel_supp_delta {nFuel : ℕ} {stV : Var Γ (e2eKeyIndStateTy ℓ S)}
    {uE : E2EE (FinT S.N_id)} {jE : E2EE (FinT S.N_recv)} {ρ : Env Γ} {out : _} {kqShort : Prop}
    (hout : SuppC2E (Pt := Pt) (revealSpkBFuel (S := S) stepH nFuel stV uE jE) ρ out) :
    E2EStStepDelta (ρ.get stV) out.2 out.1 kqShort := by
  unfold revealSpkBFuel letV caseOptV at hout; obtain ⟨_, -, vo, hvo, h1⟩ := hout
  cases vo with
  | none => exact suppE2E_rsE_none_delta h1
  | some bFound =>
      have hbMem := suppE2E_eFind_some_mem hvo rfl; dsimp only [stSpk] at hbMem; ev_e2e_at hbMem
      have hrEq := suppE2E_pure_eq (suppE2E_rsE_fst h1) rfl; dsimp only [rSpkSkE, beSpkSk] at hrEq; ev_e2e_at hrEq
      obtain ⟨vst, vbs, hvst, hvbs, hstEq⟩ := suppE2E_setSpkE_eq (suppE2E_rsE_snd h1)
      have hvstEq := suppE2E_v_eq hvst; simp only [eval_v_cons, eval_v_refl] at hvstEq
      have hvbsEq := suppE2E_pure_eq hvbs rfl
      dsimp only [eMap, beSetRevE, beSpkSk, beSpkPk, beSpkSig, bePqSk, bePqPk, bePqSig, eLet, stSpk, Expr.eval] at hvbsEq
      simp only [eval_v_cons, eval_v_refl, env_get_zero] at hvbsEq
      rw [hrEq, hstEq, hvstEq, hvbsEq]
      exact ⟨fun hKey => ⟨hKey.1, map_take_ite_pres hKey.2.1 fun _ h => h, hKey.2.2⟩,
        fun hKi => ⟨hKi.1, map_take_ite_pres hKi.2.1 fun _ h => h, hKi.2.2⟩, fun _ hKi => hKi.2.1 bFound hbMem,
        fun _ _ _ hSt => ⟨hSt.1, map_take_ite_pres hSt.2.1 fun _ h => h, hSt.2.2⟩⟩

section IrredKeyRealStep
attribute [local irreducible] SuppEBy SuppCBy

private theorem pqxdh1KeyRealStepClampedC_supp_delta {nAdv : ℕ}
    {stE : E2EE (e2eKeyIndStateTy ℓ S)} {qE : E2EE (kiQT S)} {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt) (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S P C K decT encT I₀ nAdv stE qE) ρ out)
    (hstPure : E2EPureExpr (Pt := Pt) stE = true) (hqPure : E2EPureExpr (Pt := Pt) qE = true) :
    E2EStStepDelta (stE.eval ρ) out.2 out.1 (E2EBundleShortKQ (S := S) (ℓ := ℓ) (qE.eval ρ)) := by
  unfold pqxdh1KeyRealStepClampedC pqxdh1KeyRealStepClampedG at hout
  obtain ⟨_, hP0, hB0⟩ := suppCBy_bind hout
  obtain ⟨va, vq, hva, hvq, rfl⟩ := suppEBy_pair (suppCBy_ret hP0)
  obtain ⟨_, hP1, hbody⟩ := suppCBy_bind hB0
  obtain ⟨_, hV1, rfl⟩ := suppEBy_fst (suppCBy_ret hP1)
  have hV1Eq := suppEBy_var hV1; subst hV1Eq
  rw [suppE2E_eq_eval_of_pure stE ρ hstPure hva, suppE2E_eq_eval_of_pure qE ρ hqPure hvq] at hbody
  unfold pqxdh1KeyRealBodyClampedG at hbody; obtain ⟨s1, hs1, hb⟩ := suppCBy_caseSum hbody
  have hs1Eq := suppE2E_eq_eval_of_pure _ _ rfl hs1; ev_e2e_at hs1Eq; subst s1
  rcases hq0 : qE.eval ρ with _ | r1; · rw [hq0] at hb; exact initPrin1KeyBFuel_supp_delta hb
  rw [hq0] at hb
  obtain ⟨s2, hs2, hb⟩ := suppCBy_caseSum hb; have _ : s2 = r1 := suppEBy_var hs2; subst s2; rcases r1 with _ | r2; · exact corruptBFuel_supp_delta hb
  obtain ⟨s3, hs3, hb⟩ := suppCBy_caseSum hb; have _ : s3 = r2 := suppEBy_var hs3; subst s3; rcases r2 with _ | r3; · exact genSpkBFuel_supp_delta hb
  obtain ⟨s4, hs4, hb⟩ := suppCBy_caseSum hb; have _ : s4 = r3 := suppEBy_var hs4; subst s4; rcases r3 with _ | r4; · exact genOpkBFuel_supp_delta hb
  obtain ⟨s5, hs5, hb⟩ := suppCBy_caseSum hb; have _ : s5 = r4 := suppEBy_var hs5; subst s5; rcases r4 with _ | r5
  · unfold initiateOpkBFuel at hb; obtain ⟨vb, -, hbr⟩ := suppCBy_ite hb
    cases vb <;> [exact initiateCFuel_supp_delta hbr rfl rfl rfl; exact suppE2E_rsE_none_delta (suppCBy_ret hbr) rfl]
  obtain ⟨s6, hs6, hb⟩ := suppCBy_caseSum hb; have _ : s6 = r5 := suppEBy_var hs6; subst s6; rcases r5 with _ | r6
  · unfold initiateNoOpkBFuel at hb; obtain ⟨vb, -, hbr⟩ := suppCBy_ite hb
    cases vb <;> [exact initiateCFuel_supp_delta hbr rfl rfl rfl; exact suppE2E_rsE_none_delta (suppCBy_ret hbr) rfl]
  obtain ⟨s7, hs7, hb⟩ := suppCBy_caseSum hb; have _ : s7 = r6 := suppEBy_var hs7; subst s7; rcases r6 with _ | r7; · exact acceptOpkBFuel_supp_delta hb
  obtain ⟨s8, hs8, hb⟩ := suppCBy_caseSum hb; have _ : s8 = r7 := suppEBy_var hs8; subst s8; rcases r7 with _ | r8; · exact acceptNoOpkBFuel_supp_delta hb
  obtain ⟨s9, hs9, hb⟩ := suppCBy_caseSum hb; have _ : s9 = r8 := suppEBy_var hs9; subst s9; rcases r8 with _ | r9; · exact testBFuel_supp_delta hb
  obtain ⟨s10, hs10, hb⟩ := suppCBy_caseSum hb; have _ : s10 = r9 := suppEBy_var hs10; subst s10; rcases r9 with _ | r10; · exact ro1KeyRealB_supp_delta hb
  obtain ⟨s11, hs11, hb⟩ := suppCBy_caseSum hb; have _ : s11 = r10 := suppEBy_var hs11; subst s11; rcases r10 with _ | r11; · unfold revealDh1KeyRealB at hb; exact suppE2E_rsE_none_delta (suppCBy_ret hb) rfl
  obtain ⟨s12, hs12, hb⟩ := suppCBy_caseSum hb; have _ : s12 = r11 := suppEBy_var hs12; subst s12; rcases r11 with _ | r12; · exact revealBFuel_supp_delta hb
  obtain ⟨s13, hs13, hb⟩ := suppCBy_caseSum hb; have _ : s13 = r12 := suppEBy_var hs13; subst s13; rcases r12 with _ | _
  · exact registerB_supp_delta hb
  · exact revealSpkBFuel_supp_delta hb

end IrredKeyRealStep

private theorem pqxdhTestStepC_supp_delta {nFuel : ℕ} {stE : E2EE (e2eKeyIndStateTy ℓ S)}
    {sidE : E2EE (e2eSidT S)} {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt) (pqxdhTestStepC (Pt := Pt) ℓ S P C K decT encT I₀ nFuel stE sidE) ρ out)
    (hstPure : E2EPureExpr (Pt := Pt) stE = true) : E2EStStepDelta (stE.eval ρ) out.2 out.1 True := by
  unfold pqxdhTestStepC pqxdhTestStepG at hout; obtain ⟨_, ⟨_, _, hva, -, rfl⟩, _, ⟨_, rfl, rfl⟩, hbody⟩ := hout
  rw [suppE2E_eq_eval_of_pure stE ρ hstPure hva] at hbody; exact testBFuel_supp_delta hbody

private theorem pqxdhRevealSpkStepC_supp_delta {nFuel : ℕ} {stE : E2EE (e2eKeyIndStateTy ℓ S)}
    {uE : E2EE (FinT S.N_id)} {jE : E2EE (FinT S.N_recv)} {ρ : Env Γ} {out : _}
    (hout : SuppC2E (Pt := Pt) (pqxdhRevealSpkStepC (Pt := Pt) ℓ S P C K decT encT I₀ nFuel stE uE jE) ρ out)
    (hstPure : E2EPureExpr (Pt := Pt) stE = true) : E2EStStepDelta (stE.eval ρ) out.2 out.1 True := by
  unfold pqxdhRevealSpkStepC pqxdhRevealSpkStepG at hout; obtain ⟨_, ⟨_, _, hva, -, rfl⟩, _, ⟨_, rfl, rfl⟩, hbody⟩ := hout
  rw [suppE2E_eq_eval_of_pure stE ρ hstPure hva] at hbody; exact revealSpkBFuel_supp_delta hbody

end PqxdhDeltaWalk

/-! ## §5. Unified Driver Subprogram Preservation & `PromoteSlotKPost` -/

/-- Output specification of `promoteSlotKHaltedC qSt kE idxOptE σE` on input `(k, idx?, d)`. -/
@[expose] def PromoteSlotKPost (S : Setup) (ℓ : ℕ) {Pt : Type}
    (k : ℕ) (idx? : Option ℕ) (d : (drvTy S ℓ Pt).denote)
    (out : (Ty.sum (.prod (.opt .nat) (drvTy S ℓ Pt))
      (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy S ℓ Pt)))).denote) : Prop :=
  match out with
  | .inl (idx', d') => idx' = idx? ∧ d' = d ∧ d.2.2.2.1.length ≤ k
  | .inr (_, (idx', d')) =>
      idx' = idx? ∧ k < d.2.2.2.1.length ∧ d'.2.2.2.2.2.1 = d.2.2.2.2.2.1 ∧
      d'.2.2.2.2.1 = d.2.2.2.2.1 ∧ d'.2.2.2.1.length ≤ d.2.2.2.1.length ∧
      (∀ inst ∈ d'.2.2.2.1, inst ∈ d.2.2.2.1 ∨ inst.2.2.2.2.2 = none)

section DriverSubprograms

variable {ℓ : ℕ} {S : Setup} {P : Primitives} {C : Crypto} {K : MlKem}
  {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {Γ : List (Ty (e2eSig ℓ))}

local notation "E2EO" => e2eOps ℓ P C K decT encT
local notation "E2EE" => Expr (e2eOps ℓ P C K decT encT) Γ

private theorem finishStartSpkGenE_supp_all (qStart nPrins nBundles nOpks nSends : ℕ)
    (bModeE : E2EE (.opt .bool)) (σE : E2EE (e2eDrvStateTy S ℓ))
    (argsE : E2EE (.prod (e2eSidT S) (.prod kiRT (.prod kiRT BV256)))) (ρ : Env Γ)
    {out : (Ty.prod (.opt .nat) (e2eDrvStateTy S ℓ)).denote} (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hout : SuppE2E (Pt := Pt) (finishStartSpkGenE qStart nPrins nBundles nOpks nSends bModeE σE argsE) ρ out) :
    out.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
      (out.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧ out.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∨
        out.2.2.2.2.1.length ≤ qStart + 1 ∧ out.2.2.2.2.2.1.length ≤ qStart + 1) ∧
      (E2EMirrorShort (σE.eval ρ).1 → E2EInstsHdrShort (σE.eval ρ).2.2.2.1 →
        E2EMirrorShort out.2.1 ∧ E2EInstsHdrShort out.2.2.2.2.1) := by
  unfold finishStartSpkGenE eLet eCaseOpt at hout
  obtain ⟨_, ⟨_, _, ⟨_, vσ, -, hvσ, rfl⟩, -, rfl⟩, vg, hvg, hc1⟩ := hout
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at hvg hc1
  cases vg with
  | none => rw [suppE2E_pure_eq hc1 rfl]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, fun hM hI => ⟨hM, hI⟩⟩
  | some _ =>
      obtain ⟨vs, hvs, hc2⟩ := hc1; cases vs with
      | none => rw [suppE2E_pure_eq hc2 rfl]; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, fun hM hI => ⟨hM, hI⟩⟩
      | some _ =>
          rw [suppE2E_pure_eq hc2 rfl]
          refine ⟨rfl, Or.inr ⟨List.length_take_le _ _, List.length_take_le _ _⟩, fun hMir hInst => ⟨hMir, ?_⟩⟩
          have hgHdr := bhE2EGuardE_supp_some_hdr qStart nPrins nBundles nOpks nSends hvg rfl (by ev_e2e; exact hMir)
          have hsHdr := finishStartSlotE_supp_some_hdr hvs rfl (by ev_e2e; exact hgHdr)
          intro d hd; dsimp only [drvSetInstsAndMetaE, drvBase, drvCorrPrins, drvRevSpks, drvInsts, listSnocE, eLet] at hd
          ev_e2e_at hd; rcases List.mem_append.1 (List.mem_of_mem_take hd) with hdOld | hdNew
          · exact hInst d hdOld
          · rcases List.mem_singleton.1 hdNew with rfl; exact hsHdr

private theorem promoteSlotKE_supp_all (nInsts : ℕ) (kE : E2EE .nat) (idxOptE : E2EE (.opt .nat))
    (σE : E2EE (e2eDrvStateTy S ℓ)) (ρ : Env Γ)
    {res : (Ty.sum (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.prod e2ePrefixCtxT (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))).denote}
    (hkPure : E2EPureExpr (Pt := Pt) kE = true) (hiPure : E2EPureExpr (Pt := Pt) idxOptE = true)
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hres : SuppE2E (Pt := Pt) (promoteSlotKE nInsts kE idxOptE σE) ρ res) :
    let d0 := σE.eval ρ
    PromoteSlotKPost S ℓ (Pt := Pt) (kE.eval ρ) (idxOptE.eval ρ) d0 res ∧
      (E2EDrvShort d0 → E2EDrvShort (Sum.elim (fun p => p.2) (fun p => p.2.2) res)) := by
  intro d0; unfold promoteSlotKE eLet eCaseOpt at hres
  obtain ⟨_, ⟨_, _, hvk, ⟨_, _, hvi, hvσ, rfl⟩, rfl⟩, vc, hvc, hite⟩ := hres
  rw [suppE2E_eq_eval_of_pure kE ρ hkPure hvk, suppE2E_eq_eval_of_pure idxOptE ρ hiPure hvi,
      suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at hvc hite
  have hvcEq : vc = decide (kE.eval ρ < d0.2.2.2.1.length) := suppE2E_pure_eq hvc rfl
  cases vc
  · rw [suppE2E_pure_eq hite rfl]; exact ⟨⟨rfl, rfl, Nat.not_lt.mp (of_decide_eq_false hvcEq.symm)⟩, id⟩
  · have hlt : kE.eval ρ < d0.2.2.2.1.length := of_decide_eq_true hvcEq.symm
    have hInr : ∀ {Δ} {ρ' : Env Δ} {cE : Expr E2EO Δ e2ePrefixCtxT} {iE : Expr E2EO Δ (.opt .nat)}
        {σ1E : Expr E2EO Δ (e2eDrvStateTy S ℓ)} {insE : Expr E2EO Δ (.list (e2eModelInstTy S ℓ))}
        {pE : Expr E2EO Δ .bool},
        SuppE2E (Pt := Pt) (.inr (.pair cE (.pair iE (drvSetInstsAndPausedE σ1E insE pE)))) ρ' res →
        E2EPureExpr (Pt := Pt) iE = true → iE.eval ρ' = idxOptE.eval ρ →
        E2EPureExpr (Pt := Pt) σ1E = true → σ1E.eval ρ' = d0 →
        (∀ vins, SuppE2E (Pt := Pt) insE ρ' vins →
          vins.length ≤ d0.2.2.2.1.length ∧
          (∀ d ∈ vins, d ∈ d0.2.2.2.1 ∨ d.2.2.2.2.2 = none) ∧
          (E2EInstsHdrShort d0.2.2.2.1 → E2EInstsHdrShort vins)) →
        PromoteSlotKPost S ℓ (Pt := Pt) (kE.eval ρ) (idxOptE.eval ρ) d0 res ∧
          (E2EDrvShort d0 → E2EDrvShort (Sum.elim (fun p => p.2) (fun p => p.2.2) res)) := by
      intro Δ ρ' cE iE σ1E insE pE hc hiP hiE hσP hσE hIns
      obtain ⟨_, ⟨_, _, -, ⟨vi', _, hvi', hd'Supp, rfl⟩, rfl⟩, rfl⟩ := hc
      unfold drvSetInstsAndPausedE eLet at hd'Supp
      obtain ⟨_, ⟨vσ1, _, hvσ1, ⟨vins, _, hvins, -, rfl⟩, rfl⟩, hbody⟩ := hd'Supp
      have hvσ1Eq : vσ1 = d0 := (suppE2E_eq_eval_of_pure σ1E ρ' hσP hvσ1).trans hσE; subst hvσ1Eq
      obtain ⟨hlen, hmem, hhdr⟩ := hIns vins hvins
      rw [(suppE2E_eq_eval_of_pure iE ρ' hiP hvi').trans hiE, suppE2E_pure_eq hbody rfl]
      exact ⟨⟨rfl, hlt, rfl, rfl, hlen, hmem⟩, fun h => ⟨h.1, hhdr h.2.1, h.2.2⟩⟩
    obtain ⟨vd, hvd, hcopt⟩ := hite; cases vd with
    | none =>
        refine hInr hcopt rfl (by ev_e2e) rfl (by ev_e2e) fun vins hvins => ?_
        have hEq := suppE2E_pure_eq hvins rfl; dsimp only [drvInsts] at hEq; ev_e2e_at hEq; rw [hEq]
        exact ⟨le_rfl, fun _ h => Or.inl h, id⟩
    | some dHit =>
        have hvdEq := (suppE2E_pure_eq hvd rfl).symm
        dsimp only [reprListGetOptE, drvInsts, eLet] at hvdEq; ev_e2e_at hvdEq
        have hdHitMem : dHit ∈ d0.2.2.2.1 :=
          List.mem_of_mem_take (foldGetStep_some_mem (fun n => decide (kE.eval ρ + (n + 1) = d0.2.2.2.1.length)) _ hvdEq)
        refine hInr hcopt rfl (by ev_e2e) rfl (by ev_e2e) fun vins hvins => ?_
        have hlen := suppE2E_start_listSetE_len nInsts _ _ _ _ rfl hvins
        have hvinsEq := suppE2E_pure_eq hvins rfl; dsimp only [drvInsts] at hlen; ev_e2e_at hlen
        have hMem : ∀ d ∈ vins, (d.2.2.2.2.2 = none ∧ d.2.1 = dHit.2.1) ∨ d ∈ d0.2.2.2.1 := fun d hd => by
          rw [hvinsEq] at hd; rcases start_listSetE_eval_mem nInsts _ _ _ _ hd with rfl | hOld
          · dsimp only [startMiSetGsE, miSid, miHdr, miIdA, miIdB, miSpkCoins, eLet]; ev_e2e; exact Or.inl ⟨rfl, rfl⟩
          · dsimp only [drvInsts] at hOld; ev_e2e_at hOld; exact Or.inr hOld
        exact ⟨hlen.trans_le (List.length_take_le' nInsts _),
          fun d hd => (hMem d hd).elim (fun h => Or.inr h.1) Or.inl,
          fun hI d hd => (hMem d hd).elim (fun h => h.2 ▸ hI dHit hdHitMem) (hI d)⟩

private theorem extSmStepC_supp_all (qStart nCorr nPrins : ℕ)
    (kE : E2EE .nat) (σE : E2EE (e2eDrvStateTy S ℓ)) (sqE : E2EE e2eSmQT) (ρ : Env Γ)
    {out : (Ty.prod (e2eSmRT e2eGhostStT) (e2eDrvStateTy S ℓ)).denote}
    (hσPure : E2EPureExpr (Pt := Pt) σE = true)
    (hout : SuppC2E (Pt := Pt) (extSmStepC qStart nCorr nPrins kE σE sqE) ρ out) :
    out.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧ out.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
      out.2.2.2.2.2.1.length ≤ (σE.eval ρ).2.2.2.2.1.length ∧ (E2EDrvShort (σE.eval ρ) → E2EDrvShort out.2) := by
  have hEarly : ∀ {Δ} {ρ' : Env Δ} {eσ : Expr E2EO Δ (e2eDrvStateTy S ℓ)},
      SuppE2E (Pt := Pt) (.pair (.pair .none (.pair .none .none)) eσ) ρ' out →
      E2EPureExpr (Pt := Pt) eσ = true → eσ.eval ρ' = σE.eval ρ →
      out.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧ out.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
        out.2.2.2.2.2.1.length ≤ (σE.eval ρ).2.2.2.2.1.length ∧ (E2EDrvShort (σE.eval ρ) → E2EDrvShort out.2) :=
    fun h heσ hEq => by obtain ⟨_, _, -, hd', rfl⟩ := h; rw [suppE2E_eq_eval_of_pure _ _ heσ hd', hEq]; exact ⟨rfl, rfl, le_rfl, id⟩
  have hSetMeta : ∀ {Δ} {ρ' : Env Δ} {eσ : Expr E2EO Δ (e2eDrvStateTy S ℓ)}
      {idxE : Expr E2EO Δ .nat} {valE : Expr E2EO Δ (e2eInstMetaTy S ℓ)} {d' : (e2eDrvStateTy S ℓ).denote},
      SuppE2E (Pt := Pt) (drvSetInstMetaE eσ (startListSetE qStart (drvInstMeta eσ) idxE valE)) ρ' d' →
      E2EPureExpr (Pt := Pt) eσ = true → eσ.eval ρ' = σE.eval ρ →
      d'.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧ d'.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧
        d'.2.2.2.2.1.length ≤ (σE.eval ρ).2.2.2.2.1.length ∧ (E2EDrvShort (σE.eval ρ) → E2EDrvShort d') := by
    intro Δ ρ' eσ idxE valE d' hd' heσ hEq; unfold drvSetInstMetaE eLet at hd'
    obtain ⟨_, ⟨vσ1, _, hvσ1, hvm1, rfl⟩, hbody⟩ := hd'
    have hvσ1Eq : vσ1 = σE.eval ρ := (suppE2E_eq_eval_of_pure eσ ρ' heσ hvσ1).trans hEq; subst hvσ1Eq
    have hlen := suppE2E_start_listSetE_len qStart (drvInstMeta eσ) idxE valE ρ' (by simp [drvInstMeta, E2EPureExpr, heσ]) hvm1
    rw [suppE2E_eq_eval_of_pure _ _ rfl hbody]
    dsimp only [drvBase, drvCorrPrins, drvRevSpks, drvInsts, drvInstMeta] at hlen ⊢; ev_e2e_at hlen; ev_e2e
    rw [hEq] at hlen; exact ⟨rfl, rfl, hlen.trans_le (List.length_take_le' qStart _), fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  unfold extSmStepC letV caseOptV bindV at hout
  obtain ⟨_, ⟨_, _, -, ⟨vσ, _, hvσ, -, rfl⟩, rfl⟩, vc1, -, h1⟩ := hout
  rw [suppE2E_eq_eval_of_pure σE ρ hσPure hvσ] at h1
  cases vc1; swap; exact hEarly h1 rfl rfl
  obtain ⟨vd, -, h2⟩ := h1; cases vd; exact hEarly h2 rfl rfl
  obtain ⟨vim, -, h3⟩ := h2; cases vim; exact hEarly h3 rfl rfl
  obtain ⟨vc2, -, h4⟩ := h3; cases vc2
  · obtain ⟨vsq', -, h5⟩ := h4; cases vsq'; exact hEarly h5 rfl rfl
    obtain ⟨_, -, _, _, -, hd', rfl⟩ := h5; exact hSetMeta hd' rfl rfl
  · obtain ⟨_, _, -, hd', rfl⟩ := h4; exact hSetMeta hd' rfl rfl

section IrredPrepLocalSm
attribute [local irreducible] SuppEBy SuppCBy

private theorem prepLocalSmE2EE_supp_all (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) {out : (prepLocalSmOutTy S ℓ).denote}
    (hsupp : SuppE2E (Pt := Pt) (prepLocalSmE2EE (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      qStart nCorr nPrins) (.cons x .nil) out) :
    Sum.elim
      (fun p => p.2.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 ∧ p.2.2.2.2.1 = x.1.2.2.2.1 ∧
        p.2.2.2.2.2.1.length ≤ x.1.2.2.2.2.1.length ∧ (E2EDrvShort x.1 → E2EDrvShort p.2))
      (fun y => E2EDrvShort x.1 → E2EHdrShort y.2.2.1.2.1) out := by
  have hEarly : ∀ {Δ} {ρ' : Env Δ} {eσ : Expr E2EO Δ (e2eDrvStateTy S ℓ)},
      SuppE2E (Pt := Pt) (.inl (.pair emptySmRespE eσ) : Expr E2EO Δ (prepLocalSmOutTy S ℓ)) ρ' out →
      E2EPureExpr (Pt := Pt) eσ = true → eσ.eval ρ' = x.1 →
      Sum.elim (fun p => p.2.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 ∧ p.2.2.2.2.1 = x.1.2.2.2.1 ∧
          p.2.2.2.2.2.1.length ≤ x.1.2.2.2.2.1.length ∧ (E2EDrvShort x.1 → E2EDrvShort p.2))
        (fun y => E2EDrvShort x.1 → E2EHdrShort y.2.2.1.2.1) out :=
    fun h heσ hEq => by
      obtain ⟨_, hP, rfl⟩ := suppEBy_inl h
      obtain ⟨_, _, -, hvd, rfl⟩ := suppEBy_pair hP
      dsimp only [Sum.elim]; rw [suppE2E_eq_eval_of_pure _ _ heσ hvd, hEq]; exact ⟨rfl, rfl, le_rfl, id⟩
  unfold prepLocalSmE2EE at hsupp; obtain ⟨vc1, -, h1⟩ := suppEBy_ite hsupp
  cases vc1; swap; exact hEarly h1 rfl rfl
  obtain ⟨vd, hvd, h2⟩ := suppEBy_caseOpt h1; cases vd with
  | none => exact hEarly h2 rfl rfl
  | some dHit =>
      have hvdEq := (suppE2E_pure_eq hvd rfl).symm; dsimp only [locListGetOptE] at hvdEq; ev_e2e_at hvdEq
      have hdHitMem : dHit ∈ x.1.2.2.2.1 :=
        List.mem_of_mem_take (foldGetStep_some_mem (fun n => decide (n + 1 + _ = _)) _ hvdEq)
      obtain ⟨vim, -, h3⟩ := suppEBy_caseOpt h2; cases vim; exact hEarly h3 rfl rfl
      obtain ⟨_, -, h3'⟩ := suppEBy_letE h3
      obtain ⟨vc2, -, h4⟩ := suppEBy_ite h3'; cases vc2
      · obtain ⟨vgs, -, h5⟩ := suppEBy_caseOpt h4; cases vgs; exact hEarly h5 rfl rfl
        obtain ⟨vqf, -, h6⟩ := suppEBy_caseOpt h5; cases vqf; exact hEarly h6 rfl rfl
        rw [suppE2E_pure_eq h6 rfl]; dsimp only [Sum.elim]; ev_e2e; exact fun hDrv => hDrv.2.1 dHit hdHitMem
      · obtain ⟨_, hP0, rfl⟩ := suppEBy_inl h4
        obtain ⟨_, _, -, hP1, rfl⟩ := suppEBy_pair hP0
        obtain ⟨vb, _, hvb, hP2, rfl⟩ := suppEBy_pair hP1
        obtain ⟨_, _, -, hP3, rfl⟩ := suppEBy_pair hP2
        obtain ⟨_, _, -, hP4, rfl⟩ := suppEBy_pair hP3
        obtain ⟨vi, _, hvi, hP5, rfl⟩ := suppEBy_pair hP4
        obtain ⟨vm, vt, hvm, hvt, rfl⟩ := suppEBy_pair hP5
        dsimp only [Sum.elim]
        have hvb' : vb = x.1.1 := suppE2E_pure_eq hvb rfl
        have hvi' : vi = x.1.2.2.2.1 := suppE2E_pure_eq hvi rfl
        have hvt' : vt = x.1.2.2.2.2.2 := suppE2E_pure_eq hvt rfl
        have hvmLen := suppE2E_local_listSetE_len qStart _ _ _ _ rfl hvm; ev_e2e_at hvmLen
        rw [hvb', hvi', hvt']
        exact ⟨rfl, rfl, hvmLen.trans_le (List.length_take_le' qStart _), fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end IrredPrepLocalSm

private theorem finishLocalSmE2EE_supp_all (qStart : ℕ)
    (x : (finishLocalSmInTy S ℓ).denote) {d' : (e2eDrvStateTy S ℓ).denote}
    (hsupp : SuppE2E (Pt := Pt) (finishLocalSmE2EE (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      qStart) (.cons x .nil) d') :
    d'.2.2.2.2.2.1 = x.1.2.2.2.2.2.1 ∧ d'.2.2.2.1.length = (x.1.2.2.2.1.take qStart).length ∧
      d'.2.2.2.2.1.length = (x.1.2.2.2.2.1.take qStart).length ∧
      (E2EDrvShort x.1 → E2EHdrShort x.2.2.1.1.2.1 → E2EDrvShort d') := by
  rw [suppE2E_pure_eq hsupp rfl]; unfold finishLocalSmE2EE; ev_e2e
  refine ⟨rfl, local_listSetE_eval_len qStart _ _ _ _, local_listSetE_eval_len qStart _ _ _ _,
    fun hDrv hCtxHdr => ⟨hDrv.1, fun d hd => ?_, hDrv.2.2⟩⟩
  dsimp only [locListSetE] at hd; ev_e2e_at hd
  rcases foldSetStep_mem (fun n => decide (n + 1 + _ = _)) _ _ hd with rfl | hdTake
  · exact hCtxHdr
  · exact hDrv.2.1 d (List.mem_of_mem_take hdTake)

end DriverSubprograms

/-! ## §6. Lowered Subprograms, Public Bridges, & Unified 4-Phase Dispatcher -/

section LoweredSubprogramsAndPhases

section LoweredPrivate

variable {S : Setup} {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW} (MP : ModelPrimArgs ℓ Pt)
  {Γ : List (Ty (atomicSig ℓ Pt))}

local notation "MT" => modelRawTbl ℓ Pt W MP
local notation "PKL" => PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
local notation "PKR" => PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)
local notation "DIC" => DrvInstClamps (S := S) (ℓ := ℓ) (Pt := Pt)
local notation "PLC" => PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt)
local notation "EDS" => E2EDrvShort (S := S) (ℓ := ℓ)
local notation "UNL" => unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ)

private theorem emptyDrvStateHaltedE_supp_all (nInst : ℕ) (bE : Expr (KO ℓ MP) Γ .bool) (ρ : Env Γ)
    {d : (drvTy S ℓ Pt).denote} (hb : qFree MT bE = true)
    (hd : SuppE MT (emptyDrvStateHaltedE (S := S) bE) ρ d) :
    PKL d.2.2.2.2.2.1 ∧ DIC nInst d ∧ PKR d.2.2.2.2.2.1 ∧ EDS (UNL d) := by
  have hqf : qFree MT (emptyDrvStateHaltedE (S := S) bE) = true := by simp [emptyDrvStateHaltedE, qFree, hb]
  rw [suppE_eq_eval_of_qFree _ _ ρ hqf hd, drv_unlift_eq_self]
  simp only [emptyDrvStateHaltedE, Expr.eval, PrefixKeyLenInv, DrvInstClamps, PrefixKiRespLenInv,
    E2EDrvShort, E2EMirrorShort, E2EInstsHdrShort, E2EStShort, List.not_mem_nil, IsEmpty.forall_iff,
    List.length_nil, Nat.zero_le, and_self, implies_true]

section IrredKiStep
attribute [local irreducible] SuppEBy SuppCBy

private theorem kiStepHaltedClampedC_supp_all [BitCodec Pt] (qStart : ℕ) (b : QueryBudget)
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt)) (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) {vOut : (Ty.prod (e2eTargetGameCodec S ℓ Pt).R (drvTy S ℓ Pt)).denote}
    (hσ : qFree MT σE = true) (hv : SuppC MT (kiStepHaltedClampedC qStart b σE kqE) ρ vOut) :
    vOut.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧ vOut.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∧
      (PKL (σE.eval ρ).2.2.2.2.2.1 → PKL vOut.2.2.2.2.2.2.1) ∧
      (PKL (σE.eval ρ).2.2.2.2.2.1 → PKR (σE.eval ρ).2.2.2.2.2.1 →
        PKR vOut.2.2.2.2.2.2.1 ∧ PrefixHandleAnsPost ℓ 0 vOut.1) ∧
      (qFree MT kqE = true → QBundleShort (S := S) (ℓ := ℓ) (Pt := Pt) (.inl (.inl (kqE.eval ρ))) →
        PKL (σE.eval ρ).2.2.2.2.2.1 → PKR (σE.eval ρ).2.2.2.2.2.1 →
        EDS (UNL (σE.eval ρ)) → EDS (UNL vOut.2)) := by
  unfold kiStepHaltedClampedC at hv; obtain ⟨r0, hr0, hvRet⟩ := suppCBy_bind hv
  rw [show vOut = (Sum.inl (Sum.inl r0.1), r0.2) from suppE_eq_eval_of_qFree MT _ _ rfl (suppCBy_ret hvRet)]
  obtain ⟨_, hP0, hBody⟩ := suppC_lift1Comp_sub MP _ _ ρ hr0
  obtain ⟨_, vkq, hvσ, hvkq, rfl⟩ := suppEBy_pair hP0
  rw [suppE_eq_eval_of_qFree MT σE ρ hσ hvσ,
    unliftVal_id (y := (σE.eval ρ, vkq)) HEq.rfl, unliftVal_id (y := r0) HEq.rfl] at hBody
  have hkrLift : liftVal (Pt := Pt) (t := kiRT (ℓ := ℓ)) r0.1 = r0.1 := eq_of_heq (liftVal_heq (Pt := Pt) (t := kiRT (ℓ := ℓ)) r0.1)
  have hCore : r0.2.2.2.2.1 = (σE.eval ρ).2.2.2.1 ∧ r0.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.1 ∧
      E2EStStepDelta (ℓ := ℓ) (σE.eval ρ).2.2.2.2.2.1 r0.2.2.2.2.2.2.1 r0.1 (E2EBundleShortKQ (S := S) (ℓ := ℓ) vkq) ∧
      (E2EBundleShortKQ (S := S) (ℓ := ℓ) vkq → E2EKeyLenInv (ℓ := ℓ) (σE.eval ρ).2.2.2.2.2.1 →
        E2EKiRespLenInv (ℓ := ℓ) (σE.eval ρ).2.2.2.2.2.1 → EDS (σE.eval ρ) → EDS r0.2) := by
    unfold kiStepBodyClampedC at hBody; obtain ⟨vc, -, hite⟩ := suppCBy_ite hBody; cases vc
    · have hEq := suppE2E_eq_eval_of_pure _ _ rfl (suppCBy_ret hite); ev_e2e_at hEq
      rw [congrArg Prod.fst hEq, congrArg Prod.snd hEq]; exact ⟨rfl, rfl, e2eStStepDelta_noop, fun _ _ _ hD => hD⟩
    · obtain ⟨_, hStep, hRet⟩ := suppCBy_bind hite
      obtain ⟨_, _, hvkr, hMir, hEq⟩ := suppEBy_pair (suppCBy_ret hRet)
      have hTail := bhE2EMirrorE_supp_tail _ _ _ _ rfl hMir; dsimp only [drvSetStE] at hTail; ev_e2e_at hTail
      have hDelta := pqxdh1KeyRealStepClampedC_supp_delta hStep rfl rfl; dsimp only [drvSt] at hDelta; ev_e2e_at hDelta
      rw [congrArg Prod.snd hEq, congrArg Prod.fst hEq, suppE2E_eq_eval_of_pure _ _ rfl hvkr]
      refine ⟨congrArg (·.1) hTail, congrArg (·.2.1) hTail, (congrArg (·.2.2.1) hTail).symm ▸ hDelta, fun hB hK hKi hD => ?_⟩
      have hMirS := bhE2EMirrorE_supp_short _ _ _ _ hMir rfl rfl rfl
        (by dsimp only [drvSetStE]; ev_e2e; exact hD.1) (by ev_e2e; exact hB) (by ev_e2e; exact hDelta.2.2.1 hK hKi)
      exact ⟨hMirS.1, (congrArg (·.1) hTail).symm ▸ hD.2.1, (congrArg (·.2.2.1) hTail).symm ▸ hDelta.2.2.2 hB hK hKi hD.2.2⟩
  obtain ⟨hI0, hM0, hDelta, hDrvS⟩ := hCore
  refine ⟨hI0, hM0, fun hK => hDelta.1 hK, fun hK hKi => ⟨hDelta.2.1 hKi, by
      dsimp only [PrefixHandleAnsPost]; rw [← hkrLift]; exact encode_keyIndRdec_liftVal_le (hDelta.2.2.1 hK hKi)⟩,
    fun hqk hQB hK hKi hD => ?_⟩
  have hvkqEq : vkq = kqE.eval ρ := suppE_eq_eval_of_qFree MT kqE ρ hqk hvkq
  subst vkq; dsimp only [QBundleShort] at hQB; rw [kq_unlift_eq_self] at hQB
  rw [drv_unlift_eq_self] at hD ⊢; exact hDrvS hQB hK hKi hD

end IrredKiStep

private theorem localStartBodyClampedC_supp_all {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} (b : QueryBudget) (qStart : ℕ) (bm : Bool)
    (d0 : (e2eDrvStateTy S ℓ).denote) (sid0 : (e2eSidT S).denote)
    {out : (Ty.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt BV256)).denote}
    (hBody : SuppC2E (Pt := Pt) (localStartBodyClampedC (S := S) (P := P) (C := C) (K := K)
      (decT := decT) (encT := encT) (Pt := Pt) b qStart bm) (.cons (d0, sid0) .nil) out) :
    let nInst := min qStart (min b.q_total S.N_send_tot)
    (E2EKeyLenInv d0.2.2.2.2.2.1 → E2EKeyLenInv out.1.2.2.2.2.2.2.1) ∧
    (out.1.2.2.2.2.1 = d0.2.2.2.1 ∧ out.1.2.2.2.2.2.1 = d0.2.2.2.2.1 ∨
      out.1.2.2.2.2.1.length ≤ nInst + 1 ∧ out.1.2.2.2.2.2.1.length ≤ nInst + 1) ∧
    (E2EKiRespLenInv d0.2.2.2.2.2.1 → E2EKiRespLenInv out.1.2.2.2.2.2.2.1) ∧
    (E2EKeyLenInv d0.2.2.2.2.2.1 → E2EKiRespLenInv d0.2.2.2.2.2.1 → EDS d0 → EDS out.1.2) := by
  intro nInst; unfold localStartBodyClampedC at hBody; obtain ⟨vp, -, hcp⟩ := hBody
  cases vp with
  | none =>
      have hEq := suppE2E_eq_eval_of_pure _ _ rfl hcp; ev_e2e_at hEq; rw [hEq]
      exact ⟨id, Or.inl ⟨rfl, rfl⟩, id, fun _ _ hD => hD⟩
  | some _ =>
      obtain ⟨_, hr1, bCond, -, hBranch⟩ := hcp; cases bCond with
      | true =>
          obtain ⟨_, hr2, _, -, rSpk, hrSpk, vrSpk, _, hvrSpk, -, hEqB⟩ := hBranch
          have hvrEq : vrSpk = rSpk := hvrSpk; rw [hEqB, hvrEq]; dsimp only; unfold finishStartSpkC at hrSpk
          obtain ⟨hStSpk, hLenSpk, hMirSpk⟩ := finishStartSpkGenE_supp_all nInst b.q_total
            (min b.q_total S.N_spk_tot) b.q_total b.q_total _ _ _ _ rfl hrSpk
          dsimp only [drvSetStE] at hStSpk hLenSpk hMirSpk; ev_e2e_at hStSpk; ev_e2e_at hLenSpk; ev_e2e_at hMirSpk
          have hD1 := pqxdhTestStepC_supp_delta hr1 rfl; dsimp only [drvSt] at hD1; ev_e2e_at hD1
          have hD2 := pqxdhRevealSpkStepC_supp_delta hr2 rfl; ev_e2e_at hD2
          refine ⟨fun hK => hStSpk.symm ▸ hD2.1 (hD1.1 hK), hLenSpk, fun hKi => hStSpk.symm ▸ hD2.2.1 (hD1.2.1 hKi),
            fun hK hKi hD => let ⟨hM', hI'⟩ := hMirSpk hD.1 hD.2.1
              ⟨hM', hI', hStSpk.symm ▸ hD2.2.2.2 trivial (hD1.1 hK) (hD1.2.1 hKi) (hD1.2.2.2 trivial hK hKi hD.2.2)⟩⟩
      | false =>
          have hEq := suppE2E_eq_eval_of_pure _ _ rfl hBranch; dsimp only [drvSetStE] at hEq; ev_e2e_at hEq; rw [hEq]
          have hD1 := pqxdhTestStepC_supp_delta hr1 rfl; dsimp only [drvSt] at hD1; ev_e2e_at hD1
          exact ⟨hD1.1, Or.inl ⟨rfl, rfl⟩, hD1.2.1, fun hK hKi hD => ⟨hD.1, hD.2.1, hD1.2.2.2 trivial hK hKi hD.2.2⟩⟩

private theorem localStartHaltedClampedC_supp_all (b : QueryBudget) (qStart : ℕ) (bm : Bool) (m : ℕ)
    (hm : min qStart (min b.q_total S.N_send_tot) ≤ m)
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S)) (ρ : Env Γ)
    {vOut : (Ty.prod (.opt .nat) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote}
    (hσH : qFree MT σHE = true) (hv : SuppC MT (localStartHaltedClampedC b qStart bm σHE sidE) ρ vOut) :
    (PKL (σHE.eval ρ).1.2.2.2.2.2.1 → PKL vOut.2.1.2.2.2.2.2.1) ∧
    (PLC m (σHE.eval ρ) → PLC m vOut.2) ∧
    (PKR (σHE.eval ρ).1.2.2.2.2.2.1 → PKR vOut.2.1.2.2.2.2.2.1) ∧
    (PKL (σHE.eval ρ).1.2.2.2.2.2.1 → PKR (σHE.eval ρ).1.2.2.2.2.2.1 → EDS (UNL (σHE.eval ρ).1) → EDS (UNL vOut.2.1)) := by
  set nInst := min qStart (min b.q_total S.N_send_tot)
  unfold localStartHaltedClampedC at hv; obtain ⟨_, ⟨_, _, hvσH, -, rfl⟩, rBody, hrBody, hvRet⟩ := hv
  have hvσHEq := suppE_eq_eval_of_qFree MT σHE ρ hσH hvσH; subst hvσHEq
  obtain ⟨_, ⟨_, _, hva1, -, rfl⟩, hBody⟩ := suppC_lift1Comp_sub MP _ _ _ hrBody
  have hva1Eq : _ = (σHE.eval ρ).1 := suppE_eq_eval_of_qFree _ _ _ rfl hva1; subst hva1Eq
  rw [unliftVal_prod_eta] at hBody
  obtain ⟨_, _, _, ⟨_, vshOut, hvdOut, hvshOut, rfl⟩, rfl⟩ := hvRet
  have hvdOutEq : _ = rBody.1.2 := suppE_eq_eval_of_qFree _ _ _ rfl hvdOut; subst hvdOutEq
  have hd1Eq : UNL rBody.1.2 = (unliftVal (Pt := Pt) rBody).1.2 := by rw [unliftVal_prod_fst, unliftVal_prod_snd]
  have hshLen : vshOut.length ≤ (σHE.eval ρ).2.length ∨ vshOut.length ≤ nInst + 1 := by
    obtain ⟨vc1, -, hc1⟩ := hvshOut; cases vc1 with
    | none => have hEq := suppE_eq_eval_of_qFree _ _ _ rfl hc1; ev_e2e_at hEq; exact Or.inl (by rw [hEq])
    | some _ =>
        obtain ⟨vc2, -, hc2⟩ := hc1; cases vc2 with
        | none => have hEq := suppE_eq_eval_of_qFree _ _ _ rfl hc2; ev_e2e_at hEq; exact Or.inl (by rw [hEq])
        | some _ => obtain ⟨_, _, -, -, hsnoc⟩ := hc2; rw [hsnoc]; exact Or.inr (List.length_take_le _ _)
  obtain ⟨hK', hLen', hKi', hShort'⟩ := localStartBodyClampedC_supp_all b qStart bm _ _ hBody
  refine ⟨fun hK => by rw [prefixKeyLenInv_iff_unlift, hd1Eq]; exact hK' ((prefixKeyLenInv_iff_unlift _).mp hK),
    fun ⟨hI, hM, hS⟩ => ?_,
    fun hKi => by rw [prefixKiRespLenInv_drv_iff_unlift, hd1Eq]; exact hKi' ((prefixKiRespLenInv_drv_iff_unlift _).mp hKi),
    fun hK hKi hD => by rw [hd1Eq]; exact hShort' ((prefixKeyLenInv_iff_unlift _).mp hK) ((prefixKiRespLenInv_drv_iff_unlift _).mp hKi) hD⟩
  have hIM : DIC m rBody.1.2 := by
    rw [drvInstClamps_iff_unlift, hd1Eq]; obtain ⟨hI0, hM0⟩ := (drvInstClamps_iff_unlift m (σHE.eval ρ).1).mp ⟨hI, hM⟩
    rcases hLen' with ⟨e1, e2⟩ | ⟨l1, l2⟩
    · exact ⟨e1.symm ▸ hI0, e2.symm ▸ hM0⟩
    · exact ⟨Nat.le_trans l1 (Nat.add_le_add_right hm 1), Nat.le_trans l2 (Nat.add_le_add_right hm 1)⟩
  exact ⟨hIM.1, hIM.2, hshLen.elim (fun hle => Nat.le_trans hle hS) (fun hle => Nat.le_trans hle (Nat.add_le_add_right hm 1))⟩

private theorem promoteSlotKHaltedC_supp_all (qStart : ℕ)
    (kE : Expr (KO ℓ MP) Γ .nat) (idxOptE : Expr (KO ℓ MP) Γ (.opt .nat))
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt)) (ρ : Env Γ)
    {vOut : (Ty.sum (.prod (.opt .nat) (drvTy S ℓ Pt)) (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy S ℓ Pt)))).denote}
    (hk : qFree MT kE = true) (hi : qFree MT idxOptE = true) (hσ : qFree MT σE = true)
    (hv : SuppC MT (promoteSlotKHaltedC qStart kE idxOptE σE) ρ vOut) :
    PromoteSlotKPost S ℓ (kE.eval ρ) (idxOptE.eval ρ) (σE.eval ρ) vOut ∧
      (EDS (UNL (σE.eval ρ)) → EDS (UNL (Sum.elim (fun p => p.2) (fun p => p.2.2) vOut))) := by
  unfold promoteSlotKHaltedC at hv
  obtain ⟨_, ⟨_, _, hvk, ⟨_, _, hvidx, hvσ, rfl⟩, rfl⟩, hBody⟩ := suppC_lift1Comp_sub MP _ _ ρ hv
  rw [suppE_eq_eval_of_qFree MT kE ρ hk hvk, suppE_eq_eval_of_qFree MT idxOptE ρ hi hvidx,
      suppE_eq_eval_of_qFree MT σE ρ hσ hvσ,
      unliftVal_id (y := (kE.eval ρ, idxOptE.eval ρ, σE.eval ρ)) HEq.rfl,
      unliftVal_id (y := vOut) HEq.rfl] at hBody
  obtain ⟨hPost, hShort⟩ := promoteSlotKE_supp_all (Pt := Pt) qStart _ _ _ _ rfl rfl rfl hBody
  exact ⟨hPost, fun hD => by rw [drv_unlift_eq_self] at hD ⊢; exact hShort hD⟩

private theorem extSmStepHaltedC_supp_all (b : QueryBudget) (qStart nInst : ℕ)
    (kE : Expr (KO ℓ MP) Γ .nat) (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (sqE : Expr (KO ℓ MP) Γ (smQT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    {vOut : (Ty.prod (ReductionDsl.smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT) (drvTy S ℓ Pt)).denote}
    (hσ : qFree MT σE = true) (hv : SuppC MT (extSmStepHaltedC b qStart kE σE sqE) ρ vOut) :
    vOut.2.2.2.2.2.2.1 = (σE.eval ρ).2.2.2.2.2.1 ∧
      (DIC nInst (σE.eval ρ) → DIC nInst vOut.2) ∧ (EDS (UNL (σE.eval ρ)) → EDS (UNL vOut.2)) := by
  unfold extSmStepHaltedC at hv
  obtain ⟨_, ⟨vk, _, -, ⟨_, vsq, hvσ, -, rfl⟩, rfl⟩, hBody⟩ := suppC_lift1Comp_sub MP _ _ ρ hv
  rw [suppE_eq_eval_of_qFree MT σE ρ hσ hvσ,
      unliftVal_id (y := (vk, σE.eval ρ, vsq)) HEq.rfl, unliftVal_id (y := vOut) HEq.rfl] at hBody
  obtain ⟨hSt, hI, hM, hShort⟩ := extSmStepC_supp_all qStart b.q_total b.q_total _ _ _ _ rfl hBody
  exact ⟨hSt, fun ⟨hI0, hM0⟩ => ⟨hI.symm ▸ hI0, Nat.le_trans hM hM0⟩,
    fun hD => by rw [drv_unlift_eq_self] at hD ⊢; exact hShort hD⟩

private theorem haltedStepLocalSmGenC_supp_all
    (ops : HaltedDrStepOps ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (hApp : ∀ {a b' Γ'} (f : Expr _ [a] b') (argE : Expr _ Γ' _), ops.appLiftE f argE = appLiftE f argE)
    (hSet : ∀ {Γ' t'} K (lE : Expr _ Γ' (.list t')) iE xE, ops.listSetE K lE iE xE = atomicListSetE K lE iE xE)
    {ι : Type} {T : OracleSpec ι} (I₀ : Iface (atomicSig ℓ Pt) T)
    (hsmp : I₀.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt)
    (b : QueryBudget) (qStart qInst qep nInst : ℕ)
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat) (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt)) (ρ : Env Γ)
    {vOut : (Ty.prod (atomicSmRT ℓ Pt) (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))).denote}
    (hσH : qFree MT σHE = true)
    (hv : SuppC MT (haltedStepLocalSmGenC ops I₀ hsmp b qStart qInst qep σHE idxE sqE) ρ vOut) :
    vOut.2.1.2.2.2.2.2.1 = (σHE.eval ρ).1.2.2.2.2.2.1 ∧
      vOut.2.1.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length ∧
      (PLC nInst (σHE.eval ρ) → PLC nInst vOut.2) ∧
      (EDS (UNL (σHE.eval ρ).1) → EDS (UNL vOut.2.1)) := by
  set K := min qStart (min b.q_total S.N_send_tot)
  unfold haltedStepLocalSmGenC at hv
  obtain ⟨_, ⟨vσH, vRest, hvσH, -, rfl⟩, vPrep, hvPrep, vcSum, hvcSum, hcs⟩ := hv
  have hvσHEq := suppE_eq_eval_of_qFree MT σHE ρ hσH hvσH; subst vσH
  rw [hApp] at hvPrep; obtain ⟨vPrepArg, hvPrepArg, hPrepSupp⟩ := suppE_appLiftE_sub MP _ _ _ hvPrep
  have hvPrepArgEq := suppE_eq_eval_of_qFree MT _ _ rfl hvPrepArg; subst vPrepArg
  have hvcSumEq : vcSum = vPrep := hvcSum; subst vcSum
  ev_e2e_at hPrepSupp
  rw [unliftVal_id (y := ((σHE.eval ρ).1, vRest)) HEq.rfl, unliftVal_id (y := vPrep) HEq.rfl] at hPrepSupp
  cases hSum : vPrep with
  | inl x =>
      rw [hSum] at hcs hPrepSupp; have hvOutEq := suppE_eq_eval_of_qFree MT _ _ rfl hcs; ev_e2e_at hvOutEq; rw [hvOutEq]
      obtain ⟨hSt, hInsts, hMetas, hShort⟩ := prepLocalSmE2EE_supp_all K b.q_total b.q_total _ hPrepSupp
      exact ⟨hSt, hInsts ▸ le_rfl, fun ⟨hI, hM, hS⟩ => ⟨hInsts.symm ▸ hI, Nat.le_trans hMetas hM, hS⟩,
        fun hD => by rw [drv_unlift_eq_self] at hD ⊢; exact hShort hD⟩
  | inr y =>
      rw [hSum] at hcs hPrepSupp
      have hCtxHdrOf : EDS (σHE.eval ρ).1 → E2EHdrShort y.2.2.1.2.1 := prepLocalSmE2EE_supp_all K b.q_total b.q_total _ hPrepSupp
      obtain ⟨_, -, vStep, -, _, _, -, ⟨vdFin, _, hvdFin, hvshFin, rfl⟩, rfl⟩ := hcs
      rw [hApp] at hvdFin; rw [hSet] at hvshFin
      obtain ⟨vFinArg, hvFinArg, hFinSupp⟩ := suppE_appLiftE_sub MP _ _ _ hvdFin
      have hvFinArgEq := suppE_eq_eval_of_qFree MT _ _ rfl hvFinArg; subst vFinArg
      ev_e2e_at hFinSupp
      rw [unliftVal_id (y := ((σHE.eval ρ).1, vRest.1, y.2.2, y.2.1, vStep.1, vStep.2.1)) HEq.rfl,
        drv_unlift_eq_self] at hFinSupp
      obtain ⟨hSt, hI1, hM1, hFinShort⟩ := finishLocalSmE2EE_supp_all K _ hFinSupp
      have hshLen := suppE_atomicListSetE_len MT K (.snd (.fst .v4)) (.fst (.snd .v4)) (.snd (.snd .v0)) _ rfl hvshFin
      ev_e2e_at hshLen
      have hILe : vdFin.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length := hI1.trans_le (List.length_take_le' K _)
      exact ⟨hSt, hILe,
        fun ⟨hI, hM, hS⟩ => ⟨hILe.trans hI, (hM1.trans_le (List.length_take_le' K _)).trans hM,
          (hshLen.trans_le (List.length_take_le' K _)).trans hS⟩,
        fun hD => by rw [drv_unlift_eq_self] at hD ⊢; exact hFinShort hD (hCtxHdrOf hD)⟩

end LoweredPrivate

-- Public bridges matching exact downstream signatures

theorem promoteSlotKHaltedC_prefixSem {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (qSt : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat) (idxOptE : Expr (KO ℓ MP) Γ (.opt .nat))
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true) {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P (promoteSlotKHaltedC qSt kE idxOptE σE)
      (fun ρ out => PromoteSlotKPost S ℓ (kE.eval ρ) (idxOptE.eval ρ) (σE.eval ρ) out) :=
  fun ρ _ _ hv =>
    (promoteSlotKHaltedC_supp_all MP qSt kE idxOptE σE ρ hqfK hqfI hqfS
      (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hv)).1

theorem haltedStepLocalSmGenC_insts_len_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) (b : QueryBudget) (qStart qInst qep : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (idxE : Expr (KO ℓ MP) Γ .nat) (sqE : Expr (KO ℓ MP) Γ (atomicSmQT ℓ Pt))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (_hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxE = true)
    (_hqfQ : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sqE = true) (P : Env Γ → Prop) :
    PSuppNF ℓ Pt MP w hw0 A P
      (haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl b qStart qInst qep σHE idxE sqE)
      (fun ρ y => y.2.1.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length) :=
  fun ρ _ _ hv =>
    (haltedStepLocalSmGenC_supp_all MP (stOps ℓ MP) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (e2eSessionTargetIface ℓ Pt) rfl b qStart qInst qep 0 σHE idxE sqE ρ hqfS
      (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hv)).2.1

theorem localStartHaltedClampedC_pres_keyLen_and_clamps {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (bm : Bool) (m : ℕ) (hm : min qStart (min b.q_total S.N_send_tot) ≤ m)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (ρ : Env Γ) (hσH : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl) :
    ∀ vOut ∈ gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 (localStartHaltedClampedC b qStart bm σHE sidE)) ρ),
      (PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 →
        PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) vOut.2.1.2.2.2.2.2.1) ∧
      (PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) m (σHE.eval ρ) →
        PrefixListClamps (S := S) (ℓ := ℓ) (Pt := Pt) m vOut.2) := fun _ hv =>
  let ⟨hK, hC, _, _⟩ := localStartHaltedClampedC_supp_all MP b qStart bm m hm σHE sidE ρ hσH
    (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hv)
  ⟨hK, hC⟩

theorem localStartHaltedClampedC_pres_kiRespLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (bm : Bool) (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hσH : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl) {P : Env Γ → Prop}
    (hKi : ∀ ρ, P ρ → PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1) :
    PSuppNF ℓ Pt MP w hw0 A P (localStartHaltedClampedC b qStart bm σHE sidE)
      (fun _ y => PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1) :=
  fun ρ hp _ hv =>
    (localStartHaltedClampedC_supp_all MP b qStart bm _ le_rfl σHE sidE ρ hσH
      (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hv)).2.2.1 (hKi ρ hp)

private theorem kiStepHaltedClampedC_prefixSem_anyA {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) {b : QueryBudget} {qStart u u' : ℕ}
    (hu : u ≤ u') (b_on : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl) {P : Env Γ → Prop}
    (hPre : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (σHE.eval ρ) ∧
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 ∧ KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w hw0 A P (kiStepHaltedClampedC qStart b_on (.fst σHE) kqE)
      (fun ρ y => y.2.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1 ∧ PrefixStateSem S ℓ b qStart u' (y.2, (σHE.eval ρ).2) ∧
        PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.2.2.2.2.2.1 ∧
        KindGsInv S ℓ (y.2, (σHE.eval ρ).2) ∧ PrefixHandleAnsPost ℓ u' y.1) := by
  intro ρ hp y hy; obtain ⟨hSem, hKi, hGs⟩ := hPre ρ hp
  have hSupp := gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ ρ hy
  obtain ⟨hInstEq, hMetaEq, hKeyStep, hKiAns, _⟩ := kiStepHaltedClampedC_supp_all MP qStart b_on (.fst σHE) kqE ρ hqfS hSupp
  obtain ⟨hKi', hAns0⟩ := hKiAns hSem.1 hKi; dsimp only [Expr.eval] at hInstEq hMetaEq
  have hSemMono := prefixStateSem_mono hu hSem
  refine ⟨hInstEq, ⟨hKeyStep hSem.1, hInstEq ▸ hSemMono.2.1,
      ⟨hInstEq ▸ hSemMono.2.2.1.1, hMetaEq ▸ hSemMono.2.2.1.2.1, hSemMono.2.2.1.2.2⟩, hSemMono.2.2.2⟩,
    hKi', by unfold KindGsInv at hGs ⊢; dsimp only; rw [hInstEq]; exact hGs, ?_⟩
  obtain ⟨r0, _, hvRet⟩ := hSupp
  have hvEq : y = (Sum.inl (Sum.inl r0.1), r0.2) := suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) _ _ rfl hvRet
  rw [hvEq] at hAns0 ⊢; exact hAns0

private theorem PSuppNF.bind_step {Pt : Type} [BitCodec Pt]
    {ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ a}
    {k : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) b}
    {Ra : Env Γ → a.denote → Prop} {R : Env Γ → b.denote → Prop}
    (hc : PSuppNF ℓ Pt MP w hw0 A P c Ra)
    (hk : ∀ (ρ : Env Γ) (x : a.denote), P ρ → Ra ρ x →
      PSuppNF ℓ Pt MP w hw0 A (fun ρ' => ρ' = .cons x ρ) k (fun _ y => R ρ y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.bind c k) R := fun ρ hp y hy =>
  let ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; hk ρ x hp (hc ρ hp x hx) (.cons x ρ) rfl y hyk

theorem prefixKiStepHaltedC_prefixSem_anyA {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)) {b : QueryBudget} {qStart u u' : ℕ}
    (hu : u ≤ u') (b_on : QueryBudget) {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true := by rfl) {P : Env Γ → Prop}
    (hPre : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (σHE.eval ρ) ∧
      PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) (σHE.eval ρ).1.2.2.2.2.2.1 ∧ KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w hw0 A P
      (prefixKiStepHaltedC (prefixSubprogramsHalted S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart) b_on σHE kqE)
      (fun ρ y => (y.2.1.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1 ∧ y.2.2 = (σHE.eval ρ).2) ∧
        (PrefixStateSem S ℓ b qStart u' y.2 ∧ PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt) y.2.1.2.2.2.2.2.1 ∧
          KindGsInv S ℓ y.2) ∧ PrefixHandleAnsPost ℓ u' y.1) := by
  refine PSuppNF.bind_step (a := .prod (PrefixExecSigmaTy S ℓ Pt) (keyIndQT (ℓ := ℓ) (Pt := Pt) S))
    (Ra := fun ρ vp => vp.1 = σHE.eval ρ) (fun ρ _ vp hvp => by
      obtain ⟨_, _, hvσ, -, rfl⟩ := gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) (.ret (.pair σHE kqE)) ρ hvp
      exact suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE ρ hqfS hvσ)
    fun ρ ⟨vσ, _⟩ hp hvp1 => ?_
  change vσ = σHE.eval ρ at hvp1; subst vσ
  refine PSuppNF.bind_step (a := .prod (e2eTargetGameCodec S ℓ Pt).R (drvTy S ℓ Pt))
    (kiStepHaltedClampedC_prefixSem_anyA S ℓ MP w hw0 A hu b_on (.fst .v0) (.snd .v0) rfl (by rintro _ rfl; exact hPre ρ hp)) ?_
  rintro _ vStep rfl ⟨hInstEq, hSem', hKi', hGs', hAns'⟩ _ rfl y hyRet
  have hyEq : y = (vStep.1, (vStep.2, (σHE.eval ρ).2)) :=
    suppE_eq_eval_of_qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) _ _ rfl (gsupp_liftC_reSampC_sub_suppC _ _ _ _ (AnsPred.inl A) _ _ hyRet)
  rw [hyEq]; exact ⟨⟨hInstEq, rfl⟩, ⟨hSem', hKi', hGs'⟩, hAns'⟩

@[simp] theorem guardPurePrefixRed2_sigma_eq {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    {J : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) J (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool) :
    (guardPurePrefixRed2 S ℓ w Rp).σ = Rp.σ := rfl

@[simp] theorem haltedPurePrefixRed2Sat_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).σ = PrefixExecSigmaTy S ℓ Pt := rfl

@[simp] theorem haltedPurePrefixRed2Guarded_sigma_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).σ = PrefixExecSigmaTy S ℓ Pt := rfl

@[expose] def PrefixAllSuppInv {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixKeyAndKiRespInv nInst s ∧ E2EDrvShort (S := S) (ℓ := ℓ) (unliftVal (Pt := Pt) (t := e2eDrvStateTy S ℓ) s.1)

section IrredPhasesAll
attribute [local irreducible] SuppEBy SuppCBy

theorem redsHalted_prefixRed_phases_supp_all {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    let tbl := modelRawTbl ℓ Pt (SessG ℓ) MP
    let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
    let R₀ := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
    (∀ out, SuppC tbl R₀.init (.cons () .nil) out → PrefixAllSuppInv nInst out.2) ∧
    (∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote),
      QBundleShort q → PrefixAllSuppInv nInst s →
      ∀ res, SuppC tbl R₀.handlePre (.cons s (.cons q .nil)) res →
        match res with | .inl rs => PrefixAllSuppInv nInst rs.2 | .inr cp => PrefixAllSuppInv nInst cp.2.2) ∧
    (∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (pv : Option ℕ) (flip : Bool), PrefixAllSuppInv nInst s →
      ∀ rs, SuppC tbl R₀.resume (.cons s (.cons pv (.cons flip .nil))) rs → PrefixAllSuppInv nInst rs.2) ∧
    (∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (q : (e2eTargetGameCodec S ℓ Pt).Q.denote),
      QBundleShort q → PrefixAllSuppInv nInst s →
      ∀ rs, SuppC tbl R₀.handlePost (.cons s (.cons q .nil)) rs → PrefixAllSuppInv nInst rs.2) := by
  set b_on : QueryBudget := { b with q_total := min b.q_on b.q_total }
  set nInst := min qStart (min b_on.q_total S.N_send_tot)
  have hKiPres : ∀ {Γ} {ρ : Env Γ} (s : (PrefixExecSigmaTy S ℓ Pt).denote) (kq : (keyIndQT (ℓ := ℓ) (Pt := Pt) S).denote)
      {σE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt)} {kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)},
      qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true → qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kqE = true →
      σE.eval ρ = s → kqE.eval ρ = kq → QBundleShort (S := S) (ℓ := ℓ) (Pt := Pt) (.inl (.inl kq)) →
      PrefixAllSuppInv nInst s → ∀ rs, SuppC (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (prefixKiStepHaltedC (prefixSubprogramsHalted S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart) b_on σE kqE) ρ rs →
        PrefixAllSuppInv nInst rs.2 := by
    intro Γ ρ s kq σE kqE hqS hqK hSE hKE hQB hs rs hc
    unfold prefixKiStepHaltedC at hc
    obtain ⟨_, hP0, hc1⟩ := suppCBy_bind hc
    obtain ⟨vσ, vkq, hvσ, hvkq, rfl⟩ := suppEBy_pair (suppCBy_ret hP0)
    obtain ⟨_, hrStep, hrKi⟩ := suppCBy_bind hc1
    have hvσEq : vσ = s := (suppE_eq_eval_of_qFree _ _ _ hqS hvσ).trans hSE; subst vσ
    have hvkqEq : vkq = kq := (suppE_eq_eval_of_qFree _ _ _ hqK hvkq).trans hKE; subst vkq
    have hrKiEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hrKi); ev_e2e_at hrKiEq; rw [hrKiEq]
    obtain ⟨hIEq, hMEq, hK', hKi', hSh'⟩ := kiStepHaltedClampedC_supp_all MP qStart b_on (.fst (.fst .v0)) (.snd .v0) _ rfl (suppC_congr_comp rfl hrStep)
    exact ⟨⟨⟨hK' hs.1.1.1, hIEq.symm ▸ hs.1.1.2.1, hMEq.symm ▸ hs.1.1.2.2.1, hs.1.1.2.2.2⟩, (hKi' hs.1.1.1 hs.1.2).1⟩,
      hSh' rfl hQB hs.1.1.1 hs.1.2 hs.2⟩
  have hSmPres : ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (iSq : (Ty.prod .nat (smQT (ℓ := ℓ) (Pt := Pt))).denote),
      PrefixAllSuppInv nInst s → ∀ vSm, SuppC (modelRawTbl ℓ Pt (SessG ℓ) MP)
        (haltedStepLocalSmGenC (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
          (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
        (.cons iSq (.cons s (.cons (t := (e2eTargetGameCodec S ℓ Pt).Q) (Sum.inr iSq) .nil))) vSm →
        PrefixAllSuppInv nInst vSm.2 := fun s _ hs _ hvSm => by
    obtain ⟨hStEq, _, hC', hSh'⟩ := haltedStepLocalSmGenC_supp_all MP
      (haltedDrStepOps (Pt := Pt) ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (e2eSessionTargetIface ℓ Pt) rfl b_on qStart qInst qep nInst .v1 (.fst .v0) (.snd .v0) _ rfl (suppC_congr_comp rfl hvSm)
    exact ⟨⟨⟨hStEq.symm ▸ hs.1.1.1, hC' hs.1.1.2⟩, show PrefixKiRespLenInv _ from hStEq.symm ▸ hs.1.2⟩, hSh' hs.2⟩
  refine ⟨fun out hSub => ?_, fun s q hQB hs res hSub => ?_, fun s pv flip hs rs hSub => ?_, fun s q hQB hs rs hSub => ?_⟩
  · dsimp only [redsHalted, prefixRedHalted, prefixSubprogramsHalted] at hSub
    obtain ⟨_, _, -, hP1, rfl⟩ := suppEBy_pair (suppCBy_ret hSub)
    obtain ⟨_, _, hvd, hvnil, rfl⟩ := suppEBy_pair hP1
    have hvnilEq := suppE_eq_eval_of_qFree _ .nil _ rfl hvnil
    obtain ⟨hK, ⟨hI, hM⟩, hKi, hSh⟩ := emptyDrvStateHaltedE_supp_all MP nInst (.bool false) _ rfl hvd
    exact ⟨⟨⟨hK, hI, hM, by rw [hvnilEq]; exact Nat.zero_le _⟩, hKi⟩, hSh⟩
  · dsimp only [redsHalted, prefixRedHalted, prefixHandlePreHalted] at hSub
    obtain ⟨vq, hqEq, hc1⟩ := suppCBy_caseSum hSub; have hqVal : vq = q := suppEBy_var hqEq; subst vq
    rcases q with kqOrCtl | iSq
    · obtain ⟨vkc, hvkcEq, hc2⟩ := suppCBy_caseSum hc1; have hvkcVal : vkc = kqOrCtl := suppEBy_var hvkcEq; subst vkc
      rcases kqOrCtl with kq | sid
      · obtain ⟨rKi, hrKi, hRet⟩ := suppCBy_bind hc2
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hRet); ev_e2e_at hRetEq; rw [hRetEq]
        exact hKiPres s kq rfl rfl rfl rfl hQB hs rKi hrKi
      · obtain ⟨vStart, hvStart, hc2a⟩ := suppCBy_bind hc2
        obtain ⟨vProm, hvProm, hc2b⟩ := suppCBy_bind hc2a
        obtain ⟨vcs, hvcsEq, hc3⟩ := suppCBy_caseSum hc2b
        obtain ⟨hK1, hC1, hKi1, hSh1⟩ := localStartHaltedClampedC_supp_all MP b_on qStart true nInst le_rfl .v2 .v0 _ rfl (suppC_congr_comp rfl hvStart)
        have hS1 : PrefixAllSuppInv nInst vStart.2 := ⟨⟨⟨hK1 hs.1.1.1, hC1 hs.1.1.2⟩, hKi1 hs.1.2⟩, hSh1 hs.1.1.1 hs.1.2 hs.2⟩
        have hvProm' : SuppC _ (.bind (.ret (.pair (.nat (min k nInst)) (.pair (.fst .v0) (.fst (.snd .v0)))))
            (.ite (.lt (.fst .v0) (.nat nInst)) (promoteSlotKHaltedC nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))
              (.ret (.inl (.pair (.fst (.snd .v0)) (.snd (.snd .v0))))))) _ vProm := suppC_congr_comp rfl hvProm
        obtain ⟨vpProm, hvpProm, hProm1⟩ := suppCBy_bind hvProm'
        obtain ⟨vcLt, -, hiteProm⟩ := suppCBy_ite hProm1
        have hvpPromEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hvpProm); ev_e2e_at hvpPromEq; subst vpProm
        have hPromAll : PrefixAllSuppInv nInst (Sum.elim (fun p => p.2) (fun p => p.2.2) vProm, vStart.2.2) := by
          cases vcLt
          · have hEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hiteProm); ev_e2e_at hEq; rw [hEq]; exact hS1
          · obtain ⟨hPost, hDSh⟩ := promoteSlotKHaltedC_supp_all MP nInst (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) _ rfl rfl rfl hiteProm
            rcases vProm with ⟨_, _⟩ | ⟨_, _, _⟩
            · obtain ⟨_, rfl, _⟩ := hPost; exact hS1
            · obtain ⟨_, _, hStEq, hMetaEq, hInstLe, _⟩ := hPost
              exact ⟨⟨⟨hStEq.symm ▸ hS1.1.1.1, hInstLe.trans hS1.1.1.2.1, hMetaEq.symm ▸ hS1.1.1.2.2.1, hS1.1.1.2.2.2⟩,
                show PrefixKiRespLenInv _ from hStEq.symm ▸ hS1.1.2⟩, hDSh hS1.2⟩
        have hvcsVal : vcs = vProm := suppEBy_var hvcsEq; subst vcs
        rcases vProm with ⟨_, _⟩ | ⟨_, _, _⟩ <;>
          (have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hc3); ev_e2e_at hRetEq; rw [hRetEq]; exact hPromAll)
    · obtain ⟨vSm, hvSm, hRet⟩ := suppCBy_bind hc1
      have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hRet); ev_e2e_at hRetEq; rw [hRetEq]; exact hSmPres s iSq hs vSm hvSm
  · dsimp only [redsHalted, prefixRedHalted, prefixSubprogramsHalted] at hSub
    obtain ⟨_, _, -, hP1, rfl⟩ := suppEBy_pair (suppCBy_ret hSub)
    obtain ⟨vd, vsh, hvd, hvsh, rfl⟩ := suppEBy_pair hP1
    have hvshEq : vsh = s.2 := suppE_eq_eval_of_qFree _ (.snd .v0) _ rfl hvsh
    obtain ⟨hEq1, hEq4, hEq5, hEq6⟩ := drvSetBitHaltedE_supp_eq MP (.fst .v0) .v2 _ rfl rfl hvd
    ev_e2e_at hEq1; ev_e2e_at hEq4; ev_e2e_at hEq5; ev_e2e_at hEq6
    exact ⟨⟨⟨hEq6.symm ▸ hs.1.1.1, hEq4.symm ▸ hs.1.1.2.1, hEq5.symm ▸ hs.1.1.2.2.1, hvshEq.symm ▸ hs.1.1.2.2.2⟩,
      show PrefixKiRespLenInv _ from hEq6.symm ▸ hs.1.2⟩,
      by have hD := hs.2; rw [drv_unlift_eq_self] at hD ⊢; exact ⟨hEq1.symm ▸ hD.1, hEq4.symm ▸ hD.2.1, hEq6.symm ▸ hD.2.2⟩⟩
  · dsimp only [redsHalted, prefixRedHalted, prefixHandlePostHalted] at hSub
    obtain ⟨vq, hqEq, hc1⟩ := suppCBy_caseSum hSub; have hqVal : vq = q := suppEBy_var hqEq; subst vq
    rcases q with kqOrCtl | iSq
    · obtain ⟨vkc, hvkcEq, hc2⟩ := suppCBy_caseSum hc1; have hvkcVal : vkc = kqOrCtl := suppEBy_var hvkcEq; subst vkc
      rcases kqOrCtl with kq | sid
      · exact hKiPres s kq rfl rfl rfl rfl hQB hs rs hc2
      · obtain ⟨vStart, hvStart, hRet⟩ := suppCBy_bind hc2
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hRet); ev_e2e_at hRetEq; rw [hRetEq]
        obtain ⟨hK1, hC1, hKi1, hSh1⟩ := localStartHaltedClampedC_supp_all MP b_on qStart false nInst le_rfl .v2 .v0 _ rfl (suppC_congr_comp rfl hvStart)
        exact ⟨⟨⟨hK1 hs.1.1.1, hC1 hs.1.1.2⟩, hKi1 hs.1.2⟩, hSh1 hs.1.1.1 hs.1.2 hs.2⟩
    · obtain ⟨vcEq, -, hite⟩ := suppCBy_ite hc1; cases vcEq
      · obtain ⟨vSm, hvSm, hRet⟩ := suppCBy_bind hite
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hRet); ev_e2e_at hRetEq; rw [hRetEq]; exact hSmPres s iSq hs vSm hvSm
      · obtain ⟨vExt, hvExt, hRet⟩ := suppCBy_bind hite
        have hRetEq := suppE_eq_eval_of_qFree _ _ _ rfl (suppCBy_ret hRet); ev_e2e_at hRetEq; rw [hRetEq]
        obtain ⟨hStEq, hDC, hDSh⟩ := extSmStepHaltedC_supp_all MP b_on nInst nInst (.nat (min k nInst)) (.fst .v1) (.snd .v0) _ rfl (suppC_congr_comp rfl hvExt)
        obtain ⟨hI', hM'⟩ := hDC ⟨hs.1.1.2.1, hs.1.1.2.2.1⟩
        exact ⟨⟨⟨hStEq.symm ▸ hs.1.1.1, hI', hM', hs.1.1.2.2.2⟩, show PrefixKiRespLenInv _ from hStEq.symm ▸ hs.1.2⟩, hDSh hs.2⟩

end IrredPhasesAll

end LoweredSubprogramsAndPhases

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp
