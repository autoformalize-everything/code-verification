/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`adapterBaseMP` in Regime A/B `X25519Pt` witnesses)
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
-- proof-setup: allow-public-import (`haltedPurePrefixRed2Sat`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
-- proof-setup: allow-public-import (`haltedPurePrefixRed2Guarded`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
-- proof-setup: allow-public-import (`SatPrefixWalkShp`, `GuardedPrefixWalkShp`, `GuardedPrefixReachOK`, `GuardedPrefixReachOKEx`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat
-- proof-setup: allow-public-import (`PrefixCanonicalInv`, `PrefixCanonicalPreInv`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem
-- proof-setup: allow-public-import (`PrefixLiftActiveTag` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
-- proof-setup: allow-public-import (`GsTight` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr
-- proof-setup: allow-public-import (`PausedT`, `PrefixReach1`, `PrefixReachP`, `PrefixReach2`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit
-- proof-setup: allow-public-import (`prefixHonestAnsPred`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem
-- proof-setup: allow-public-import (`prefixLiftQueryCodecSpecInst`)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
-- proof-setup: allow-public-import (`X25519Pt` in Regime A/B witnesses)
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Spec
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
import Computational.Proofs.WordRAM.Form1.Composition.CompGameDesSer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeSOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base

/-!
# Closed Track-A `compFitsW` + `reach_ok` for `haltedPurePrefixRed2{Sat,Guarded}`

Bridges `prefixReachShp` ↔ `prefixStepShp` (`Sat` ↔ `SatG`) and closes unconditional tight
6-phase `compFitsW` and 5-conjunct `reach_ok` (`prefixReachTight_reach_ok`, `tight_bundle_qcs`).
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose

open scoped BigOperators
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (GhostState)
open CryptoVerification.E2E (Bytes bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (BV256 FinT PB PU32 bundleT drKeyT e2eOps e2eSig hdrT keyIndRT)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open _root_.ReductionDsl (AtomicSort Comp Env Expr GhostStT Iface Ops Sig TwoStageCostedReduction Ty
  Var atomicE2EOps atomicPureOps atomicSig e2eSessionTargetIface keyIndQT prefixCtxT sidT smQT smRT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (e2eDrvStateTy e2eInstMetaTy e2eMirrorBaseTy
  e2eMirrorBundleEntryTy e2eMirrorOpkEntryTy e2eMirrorPrinEntryTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy localStartBodyClampedC
  localStartHaltedClampedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.M2Interfaces (e2eGsTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetStE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eInitiatorEntryTy e2eKeyIndStateTy
  e2eOpkEntryTy e2eRespEntryTy e2eSpkBundleEntryTy)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixHandlePostHalted prefixHandlePreHalted
  prefixKiStepHaltedC prefixRedHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (finishStartSpkC)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftRen liftTy wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (kemSessionTrackT kemTrackT)
open Computational.Proofs.ReductionDsl.OpQuery (liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2eIface e2eRest modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_bindE compFitsW_caseSumE
  compFitsW_iteE compFitsW_retE)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR2)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
  (mem_gsupp_caseOpt_none mem_gsupp_caseOpt_some mem_gsupp_of_comp_eq)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase
  (sokPre_defaultPrefixCtxHaltedE sokPre_drvSetBitHaltedE sokPre_emptyDrvStateHaltedE sokPre_var)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (encode_nat_length
  natToBits_length_le_iff prefixLiftAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (finishStartSpkGen_sem)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp (gsShpK)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp
  (prefixKiStepHaltedC_prefixSem_anyA)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeSOK (prefixRespShp
  sokPre_extSmStepHaltedC sokPre_finishPrefixHaltedClampedC sokPre_kiStepHaltedClampedC
  sokPre_localStartHaltedClampedC sokPre_promoteSlotKHaltedC)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compUnInl)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (stOps stepCtx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE qEncBundle32OkPureE_eval
  qEncBundle32OkPureE_exprFitsW)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit
  (PrefixInitEqFor PrefixInitInvOKFor PrefixResumeEqFor PrefixResumeInvExOKFor PrefixResumeInvOKFor
   guarded_init_gsupp_eq_empty guarded_init_reach1_with_inv guarded_resume_gsupp_eq_flip
   guarded_resume_reach2_and_ansPost_with_inv guarded_resume_reach2_and_ansPost_with_inv_ex)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (GuardedPostOnlySemFor
  GuardedPreOnlySemFor PrefixReach1Inv PrefixReach2Inv PrefixReachPInv PrefixReachPInvEx)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv
  PrefixCanonicalPreInv chDone_closed_reach1_to_reach2 drvFlipPres_canonicalInv
  emptyPrefixState_canonicalInv emptyPrefixState_canonicalPreInv guardedPostOnlySem_closed
  guardedPreOnlySem_closed)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
  (pSuppNF_renComp_liftRet_of_kESuppNF promoteSlotKC_clamped_prefixSem
    qStart_le_two_pow_32_add_prefixQTot_succ)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (EnvSatG
  PrefixLiftActiveTag SOKPre SatG compFitsW_anti_on_queriesIn compFitsW_compUnInl compFitsW_inlR
  ghostSnapWFW_mono_ep ghostSnapWFW_sat_2pow20 gsupp_inlR gsupp_mono_on_queriesIn
  queriesIn_prefixLiftActiveTag_inlR satG_mono sokPre_bind sokPre_caseSum_any sokPre_ite_any
  sokPre_mono sokPre_of_qFree_ret sokPre_ret_pair)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDDr (GsTight
  four_qTot_add_five_le_144 gsShpK_le gsTight_mono haltedStepLocalSmGenC_prefixReachShp_tight
  haltedStepLocalSmGenC_prefix_compFitsW_tight)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  drvStepShp drvStepShp_mono finFits32Lay_keyIndQLayA finFits32Lay_sidLayA gsStepShp
  initEntryStepShp instElStepShp mirSendElShp mirStepShp prefixHeadroom_of_hyps prefixStepShp
  qencTightShp respEntryStepShp satG_fin_of_le32 satG_qenc_of_qIn satG_smQenc_of_encode_le
  satG_wireTightShp_of_layEnc_le sessHStepShp sessHStepShp_mono sokPre_ret_fst sokPre_ret_inl
  sokPre_ret_inr sokPre_ret_snd stStepShp valFitsW_prefixStepShp valFitsW_qenc_of_qIn
  wireTightBaseShp wireTightBaseShp_mono wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  gsupp_compUnInl2_inlR gsupp_liftPureRed2_handlePre lowerPrefixOpC lowerPrefixOpC_bind
  lowerPrefixOpC_caseOpt_of_qFree lowerPrefixOpC_caseSum_of_qFree lowerPrefixOpC_ite_of_qFree
  lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PausedT
  PrefixKeyLenInv PrefixReach1 PrefixReach2 PrefixReachP PrefixStateSem prefixDrvWalkShp
  prefixReach1_iff prefixReach2_iff prefixReachP_iff prefixReachShp prefixReachShp_le
  prefixSessHWalkShp prefixUniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy
  prefixPauseShp uniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (MPrimGuardOn
  extSmStepHaltedC_drvPost pesupp_of_qFree pesupp_pair two_prefixQTot_add_two_le_144)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
  (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR liftPureRed2 prefixLiftIface)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (vector_bv8_length)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length aEnc_pbytes_length)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

section BridgePart

variable {Pt : Type}

/-! ## §1. Two-Way `wireTightShp` ↔ `prefixUniformShp` Combinators -/

private def TightAdmSort : AtomicSort → Prop
  | .fin m => m ≤ 2 ^ 32
  | .ghostSt | .pt | .binSt => False
  | _ => True

private def TightAdm {ℓ : ℕ} : Ty (atomicSig ℓ Pt) → Prop
  | .base bs => TightAdmSort bs
  | .unit | .bool | .nat => True
  | .opt t | .tbl t | .list t => TightAdm t
  | .prod t u | .sum t u => TightAdm t ∧ TightAdm u

private def noFinOrGhostTy {ℓ : ℕ} : Ty (atomicSig ℓ Pt) → Bool
  | .base (.fin _) | .base .ghostSt | .base .pt | .base .binSt => false
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .tbl t | .list t => noFinOrGhostTy t
  | .prod t u | .sum t u => noFinOrGhostTy t && noFinOrGhostTy u

private def noListTy {ℓ : ℕ} : Ty (atomicSig ℓ Pt) → Bool
  | .base _ | .unit | .bool | .nat => true
  | .list _ => false
  | .opt t | .tbl t => noListTy t
  | .prod t u | .sum t u => noListTy t && noListTy u

private def noPlainMin32Ty {ℓ : ℕ} : Ty (atomicSig ℓ Pt) → Bool
  | .base (.pbytes k) | .base (.bytes k) => Nat.ble 32 k.val
  | .base .plain | .base .ghostSt | .base .binSt => false
  | .base _ | .unit | .bool | .nat => true
  | .opt t | .tbl t | .list t => noPlainMin32Ty t
  | .prod t u | .sum t u => noPlainMin32Ty t && noPlainMin32Ty u

private theorem tightAdm_of_bool {ℓ : ℕ} :
    ∀ (t : Ty (atomicSig ℓ Pt)), noFinOrGhostTy t = true → TightAdm t
  | .base bs, h => by
      cases bs with
      | fin _ | ghostSt | pt | binSt => exact Bool.noConfusion h
      | _ => trivial
  | .unit, _ | .bool, _ | .nat, _ => trivial
  | .opt t, h | .tbl t, h | .list t, h => tightAdm_of_bool t h
  | .prod t u, h | .sum t u, h =>
      ⟨tightAdm_of_bool t (Bool.and_eq_true_iff.1 h).1,
       tightAdm_of_bool u (Bool.and_eq_true_iff.1 h).2⟩

private theorem tightAdm_sidT {ℓ : ℕ} {S : Setup} (hS : SetupFits32 S) :
    TightAdm (liftTy (ℓ := ℓ) (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  exact ⟨⟨h1, h5⟩, ⟨h1, h6⟩, ⟨h1, h2, h3⟩, ⟨h1, h2, h4⟩⟩

private theorem bytes_blocks_le_of_aEnc {k : PNat} {n bC : ℕ} (h9 : 9 * n + 1 ≤ bC) :
    (n + k.val - 1) / k.val ≤ (bC / 9) / k.val + 1 :=
  calc (n + k.val - 1) / k.val
      ≤ (bC / 9 + k.val) / k.val := Nat.div_le_div_right (by have := k.pos; omega)
    _ = (bC / 9) / k.val + 1 := Nat.add_div_right _ k.pos

section SatBridge
variable [BitCodec Pt]

private abbrev AE (ℓ : ℕ) := aEnc ℓ Pt
private abbrev SG (ℓ : ℕ) := SatG ℓ Pt
local notation "UShp" => prefixUniformShp
local notation "WT" => wireTightShp
local notation "WTB" => wireTightBaseShp

private theorem satG_wireTightBase_of_sat {ℓ wC bC : ℕ} {bs : AtomicSort}
    {v : (atomicSig ℓ Pt).den bs}
    (hs : Sat (AE ℓ) (.base bs) (wC, bC) v) (hadm : TightAdmSort bs) :
    SG ℓ (.base bs) (WTB ℓ bC bs) v := by
  cases bs with
  | pbytes k => exact ⟨bytes_blocks_le_of_aEnc (aEnc_pbytes_length ℓ Pt k v ▸ hs.2), hs.2⟩
  | bytes k => exact ⟨bytes_blocks_le_of_aEnc (aEnc_bytes_length ℓ Pt k v ▸ hs.2), hs.2⟩
  | fin m => exact satG_fin_of_le32 hadm v
  | ghostSt | pt | binSt => exact False.elim hadm
  | pu32 =>
      dsimp only [SG, SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks, AE, aEnc]
      exact ⟨by decide, by show (BitCodec.encode v.toBitVec).length ≤ 32; rw [encode_bv_length]⟩
  | u32 | u8 | u64 | bv128 | bv256 | bv512 =>
      dsimp only [SG, SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks, AE, aEnc]
      exact ⟨by decide, by rw [encode_bv_length]⟩
  | pk =>
      dsimp only [SG, SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks, AE, aEnc]
      exact ⟨by decide, by show (BitCodec.encode v.bytes).length ≤ 256; rw [vector_bv8_length]⟩
  | idKey =>
      dsimp only [SG, SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks, AE, aEnc]
      exact ⟨by decide, by show (BitCodec.encode v.publicKey.bytes).length ≤ 256; rw [vector_bv8_length]⟩
  | plain =>
      dsimp only [SG, SatG, Sat, wireTightBaseShp, atomicSig, AtomicSort.blocks, AE, aEnc]
      exact ⟨by omega, by rw [vector_bv8_length]⟩

private theorem satG_wireTight_of_unif {ℓ wC bC lC lOut nC : ℕ} :
    ∀ (t : Ty (atomicSig ℓ Pt)) (v : t.denote),
      Sat (AE ℓ) t (UShp wC bC lC nC t) v → TightAdm t → (lC ≤ lOut ∨ noListTy t = true) →
      SG ℓ t (WT ℓ nC lOut bC t) v
  | .base _, _, hs, hadm, _ => satG_wireTightBase_of_sat hs hadm
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, hs, _, _ => hs
  | .opt _, none, _, _, _ => trivial
  | .opt t, some x, hs, hadm, hl => satG_wireTight_of_unif t x hs hadm hl
  | .prod t u, (x, y), hs, hadm, hl =>
      ⟨satG_wireTight_of_unif t x hs.1 hadm.1 (hl.imp id fun h => (Bool.and_eq_true_iff.1 h).1),
       satG_wireTight_of_unif u y hs.2 hadm.2 (hl.imp id fun h => (Bool.and_eq_true_iff.1 h).2)⟩
  | .sum t _, .inl x, hs, hadm, hl =>
      satG_wireTight_of_unif t x hs hadm.1 (hl.imp id fun h => (Bool.and_eq_true_iff.1 h).1)
  | .sum _ u, .inr y, hs, hadm, hl =>
      satG_wireTight_of_unif u y hs hadm.2 (hl.imp id fun h => (Bool.and_eq_true_iff.1 h).2)
  | .list t, _, hs, hadm, .inl hle =>
      ⟨hs.1.trans hle, fun x hx => satG_wireTight_of_unif t x (hs.2 x hx) hadm (.inl hle)⟩
  | .list _, _, _, _, .inr hnl => Bool.noConfusion hnl
  | .tbl t, f, hs, hadm, hl => fun i => satG_wireTight_of_unif t (f i) (hs i) hadm hl

private theorem sat_unif_of_wireTight {ℓ wC bC l₀ lC nC : ℕ}
    (hwBlk : (bC / 9) / 32 + 1 ≤ wC) (hw32 : 32 ≤ wC) (hb512 : 512 ≤ bC) (hl : l₀ ≤ lC) :
    ∀ (t : Ty (atomicSig ℓ Pt)) (v : t.denote),
      SG ℓ t (WT ℓ nC l₀ bC t) v → noPlainMin32Ty t = true → Sat (AE ℓ) t (UShp wC bC lC nC t) v
  | .base bs, _, hs, hm => by
      cases bs with
      | pbytes k | bytes k =>
          have hdiv := Nat.div_le_div_left (a := bC / 9) (Nat.ble_eq ▸ hm : 32 ≤ k.val) (by decide)
          exact ⟨hs.1.trans ((Nat.add_le_add_right hdiv 1).trans hwBlk), hs.2⟩
      | plain | ghostSt | binSt => exact Bool.noConfusion hm
      | pu32 | u32 | u8 | u64 | bv128 | bv256 | bv512 | pk | idKey | fin _ | pt =>
          dsimp only [SG, SatG, Sat, wireTightShp, wireTightBaseShp] at hs
          dsimp only [AE, Sat, prefixUniformShp, uniformShp]
          exact ⟨hs.1.trans (by omega), hs.2.trans (by omega)⟩
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, _, hs, _ => hs
  | .opt _, none, _, _ => trivial
  | .opt t, some x, hs, hm => sat_unif_of_wireTight hwBlk hw32 hb512 hl t x hs hm
  | .prod t u, (x, y), hs, hm =>
      ⟨sat_unif_of_wireTight hwBlk hw32 hb512 hl t x hs.1 (Bool.and_eq_true_iff.1 hm).1,
       sat_unif_of_wireTight hwBlk hw32 hb512 hl u y hs.2 (Bool.and_eq_true_iff.1 hm).2⟩
  | .sum t _, .inl x, hs, hm =>
      sat_unif_of_wireTight hwBlk hw32 hb512 hl t x hs (Bool.and_eq_true_iff.1 hm).1
  | .sum _ u, .inr y, hs, hm =>
      sat_unif_of_wireTight hwBlk hw32 hb512 hl u y hs (Bool.and_eq_true_iff.1 hm).2
  | .list t, _, hs, hm =>
      ⟨hs.1.trans hl, fun x hx => sat_unif_of_wireTight hwBlk hw32 hb512 hl t x (hs.2 x hx) hm⟩
  | .tbl t, f, hs, hm => fun i => sat_unif_of_wireTight hwBlk hw32 hb512 hl t (f i) (hs i) hm

private theorem sat_big_of_tight {ℓ : ℕ} (nIO l₀ lC : ℕ) (hl : l₀ ≤ lC)
    (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hsv : SG ℓ t (WT ℓ (2 ^ 32) l₀ (9 * nIO + 2 ^ 17) t) v) (hm : noPlainMin32Ty t = true) :
    Sat (AE ℓ) t (UShp (nIO + 500) (9 * nIO + 2 ^ 17) lC (2 ^ 32) t) v :=
  sat_unif_of_wireTight (by omega) (by omega) (by omega) hl t v hsv hm

private theorem sat_small_of_tight0 {ℓ : ℕ} (u : ℕ) (t : Ty (atomicSig ℓ Pt)) {v : t.denote}
    (hsv : SG ℓ t (WT ℓ (2 ^ 32) 0 (2 ^ 17) t) v) (hm : noPlainMin32Ty t = true) :
    Sat (AE ℓ) t (UShp 500 (2 ^ 17) (2 * u) (2 ^ 32) t) v :=
  sat_unif_of_wireTight (by decide) (by decide) (by decide) (Nat.zero_le _) t v hsv hm

private theorem sat_trBase_of_le {ℓ w₀ b₀ : ℕ} {bs : AtomicSort} {x : (atomicSig ℓ Pt).den bs}
    (hx : Sat (AE ℓ) (.base bs) (w₀, b₀) x) (hw : w₀ ≤ 2 * ℓ + 130000) (hb : b₀ ≤ 18 * ℓ + 2 ^ 21) :
    Sat (AE ℓ) (.base bs) (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x := ⟨hx.1.trans hw, hx.2.trans hb⟩

private abbrev L {ℓ : ℕ} (t : Ty (e2eSig ℓ)) := liftTy (Pt := Pt) t

/-! ## §2. Forward Bridge (`PrefixReach → SatG prefixStepShp`) -/

private theorem spU {ℓ wC bC lC nC : ℕ} {a b : Ty (e2eSig ℓ)} {v : (L (Pt := Pt) (.prod a b)).denote}
    (h : Sat (AE ℓ) (L (.prod a b)) (UShp wC bC lC nC (L (.prod a b))) v) :
    Sat (AE ℓ) (L a) (UShp wC bC lC nC (L a)) v.1 ∧ Sat (AE ℓ) (L b) (UShp wC bC lC nC (L b)) v.2 := h

private theorem mkU {ℓ wC bC lC nC : ℕ} {a b : Ty (e2eSig ℓ)} {v : (L (Pt := Pt) (.prod a b)).denote}
    (h1 : Sat (AE ℓ) (L a) (UShp wC bC lC nC (L a)) v.1) (h2 : Sat (AE ℓ) (L b) (UShp wC bC lC nC (L b)) v.2) :
    Sat (AE ℓ) (L (.prod a b)) (UShp wC bC lC nC (L (.prod a b))) v := ⟨h1, h2⟩

private theorem sLU {ℓ wC bC lC nC : ℕ} {a : Ty (e2eSig ℓ)} {xs : List (L (Pt := Pt) a).denote}
    (h : Sat (AE ℓ) (L (.list a)) (UShp wC bC lC nC (L (.list a))) xs) :
    xs.length ≤ lC ∧ ∀ x ∈ xs, Sat (AE ℓ) (L a) (UShp wC bC lC nC (L a)) x := h

private theorem mkLU {ℓ wC bC lC nC : ℕ} {a : Ty (e2eSig ℓ)} {xs : List (L (Pt := Pt) a).denote}
    (hl : xs.length ≤ lC) (he : ∀ x ∈ xs, Sat (AE ℓ) (L a) (UShp wC bC lC nC (L a)) x) :
    Sat (AE ℓ) (L (.list a)) (UShp wC bC lC nC (L (.list a))) xs := ⟨hl, he⟩

private theorem spG {ℓ : ℕ} {a b : Ty (e2eSig ℓ)} {sa : Shp (L (Pt := Pt) a)} {sb : Shp (L (Pt := Pt) b)}
    {v : (L (Pt := Pt) (.prod a b)).denote} (h : SG ℓ (L (.prod a b)) (sa, sb) v) :
    SG ℓ (L a) sa v.1 ∧ SG ℓ (L b) sb v.2 := h

private theorem mkG {ℓ : ℕ} {a b : Ty (e2eSig ℓ)} {sa : Shp (L (Pt := Pt) a)} {sb : Shp (L (Pt := Pt) b)}
    {v : (L (Pt := Pt) (.prod a b)).denote} (h1 : SG ℓ (L a) sa v.1) (h2 : SG ℓ (L b) sb v.2) :
    SG ℓ (L (.prod a b)) (sa, sb) v := ⟨h1, h2⟩

private theorem sLG {ℓ lC : ℕ} {t : Ty (atomicSig ℓ Pt)} {s : Shp t} {xs : List t.denote}
    (h : SG ℓ (.list t) (lC, s) xs) : xs.length ≤ lC ∧ ∀ x ∈ xs, SG ℓ t s x := h

private theorem mkLG {ℓ lC : ℕ} {t : Ty (atomicSig ℓ Pt)} {s : Shp t} {xs : List t.denote}
    (hl : xs.length ≤ lC) (he : ∀ x ∈ xs, SG ℓ t s x) : SG ℓ (.list t) (lC, s) xs := ⟨hl, he⟩

private theorem satG_lift_bool {ℓ : ℕ} {b : Bool} : SG (Pt := Pt) ℓ (L (Pt := Pt) (ℓ := ℓ) .bool) () b := trivial

private abbrev sgBase {ℓ wC bC : ℕ} {Pt : Type} [BitCodec Pt] (bs : AtomicSort)
    {v : (atomicSig ℓ Pt).den bs} (hs : Sat (aEnc ℓ Pt) (.base bs) (wC, bC) v) (hadm : TightAdmSort bs := by trivial) :=
  satG_wireTightBase_of_sat (bs := bs) hs hadm

private theorem satG_gsStepShp_of_walk {ℓ u : ℕ} (hu191 : u ≤ 2 ^ 191)
    {gs : (L (Pt := Pt) (e2eGsTy ℓ)).denote}
    (hsg : Sat (AE ℓ) (L (e2eGsTy ℓ)) (UShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) (L (e2eGsTy ℓ))) gs)
    (hwfA : GhostSnapWFW u gs.1.1) (hwfB : GhostSnapWFW u gs.1.2) :
    SG ℓ (L (e2eGsTy ℓ)) (gsStepShp ℓ u Pt) gs := by
  have hgSat : ∀ g : GhostState Bytes, GhostSnapWFW u g → SG ℓ (.base .ghostSt) (2 ^ 20 + (4 * u + 4), 2 ^ 25) g := fun g hwf =>
    let hs20 := ghostSnapWFW_sat_2pow20 (ℓ := ℓ) (Pt := Pt) hu191 hwf
    ⟨hs20.2, fun _ => ⟨⟨hs20.1.trans (Nat.le_add_right _ _), hs20.2⟩, by
      change GhostSnapWFW ((2 ^ 20 + (4 * u + 4)) - 2 ^ 20) g
      rw [Nat.add_sub_cancel_left]; exact ghostSnapWFW_mono_ep (by omega) hwf⟩⟩
  dsimp only [e2eGsTy, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy] at hsg
  dsimp only [gsStepShp, e2eGsTy, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy]
  have p0 := spU hsg; have p1 := spU p0.2; have p2 := spU p1.2; have p3 := spU p2.2
  have p4 := spU p3.2; have p5 := spU p4.2; have p6 := spU p5.2; have htr := sLU p6.1
  have p7 := spU p6.2; have hch := sLU p7.1; have p8 := spU p7.2; have hcp := sLU p8.1
  have p9 := spU p8.2; have hmx := spU p9.1; have p10 := spU p9.2; have hca := sLU p10.1; have hct := sLU p10.2
  have htL' : SG ℓ (.opt .nat) (4 * u + 4 + 2 ^ 32) gs.2.2.2.2.2.1 := by
    cases h : gs.2.2.2.2.2.1 with | none => trivial | some _ => have h5 := p5.1; rw [h] at h5; exact h5
  have f6 := mkLG htr.1 fun r hr => by
    have sr0 := spU (htr.2 r hr); have sr1 := spU sr0.2; have sr2 := spU sr1.2
    exact mkG sr0.1 (mkG (sgBase .plain sr1.1) (mkG (sgBase (.bytes 32) sr2.1) satG_lift_bool))
  exact mkG (mkG (hgSat gs.1.1 hwfA) (hgSat gs.1.2 hwfB)) (mkG trivial (mkG trivial (mkG p3.1 (mkG p4.1
    (mkG htL' (mkG f6 (mkG (mkLG hch.1 hch.2) (mkG (mkLG hcp.1 hcp.2)
      (mkG (mkG (fun i => hmx.1 i) (fun i => hmx.2 i)) (mkG (mkLG hca.1 hca.2) (mkLG hct.1 hct.2)))))))))))

private abbrev wt0 {ℓ wC bC lC nC : ℕ} (t : Ty (e2eSig ℓ)) {x : (L (Pt := Pt) t).denote}
    (hs : Sat (AE ℓ) (L t) (UShp wC bC lC nC (L t)) x) (ha : TightAdm (L t))
    (hn : noListTy (L (Pt := Pt) t) = true := by rfl) :=
  satG_wireTight_of_unif (lOut := 0) (L t) x hs ha (.inr hn)

private abbrev wtL {ℓ wC bC lC nC : ℕ} (t : Ty (e2eSig ℓ)) {x : (L (Pt := Pt) t).denote}
    (hs : Sat (AE ℓ) (L t) (UShp wC bC lC nC (L t)) x) (ha : TightAdm (L t)) :=
  satG_wireTight_of_unif (L t) x hs ha (.inl le_rfl)

private theorem satG_stStepShp_of_walk {S : Setup} {ℓ nIO u : ℕ} (hS : SetupFits32 S)
    {st : (L (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote}
    (hst : Sat (AE ℓ) (L (e2eKeyIndStateTy ℓ S)) (UShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32) (L (e2eKeyIndStateTy ℓ S))) st)
    (hKeyLen : PrefixKeyLenInv (S := S) (ℓ := ℓ) (Pt := Pt) st) :
    SG ℓ (L (e2eKeyIndStateTy ℓ S)) (stStepShp S ℓ nIO u Pt) st := by
  have haSid := tightAdm_sidT (ℓ := ℓ) (Pt := Pt) hS
  dsimp only [e2eKeyIndStateTy] at hst
  dsimp only [stStepShp, initEntryStepShp, respEntryStepShp, e2eKeyIndStateTy]
  have ⟨_, r0⟩ := spU hst; have ⟨p1, r1⟩ := spU r0; have ⟨p2, r2⟩ := spU r1
  have ⟨p3, r3⟩ := spU r2; have ⟨p4, r4⟩ := spU r3; have ⟨p5, r5⟩ := spU r4
  have ⟨p6, r6⟩ := spU r5; have ⟨p7, r7⟩ := spU r6; have ⟨p8, r8⟩ := spU r7; have ⟨p9, p10⟩ := spU r8
  have ⟨h1l, h1e⟩ := sLU p1; have ⟨h2l, h2e⟩ := sLU p2; have ⟨h3l, h3e⟩ := sLU p3
  have ⟨h4l, h4e⟩ := sLU p4; have ⟨h5l, h5e⟩ := sLU p5; have ⟨h6l, h6e⟩ := sLU p6
  have ⟨h7l, h7e⟩ := sLU p7; have ⟨h10l, h10e⟩ := sLU p10
  refine ⟨trivial,
    ⟨h1l, fun e he => by
      have ⟨se0, sr0⟩ := spU (h1e e he); have ⟨se1, sr1⟩ := spU sr0; have ⟨_, sr2⟩ := spU sr1
      have ⟨se3, sr3⟩ := spU sr2; have ⟨se4, _⟩ := spU sr3
      have hikLen : e.2.2.1.length ≤ 32 := hKeyLen.1 e he
      have hikSat17 : Sat (AE ℓ) (.base (.pbytes 32)) (500, 2 ^ 17) e.2.2.1 :=
        ⟨by show (e.2.2.1.length + 31) / 32 ≤ 500; omega,
         by show (AE ℓ (.pbytes 32) e.2.2.1).length ≤ 2 ^ 17; rw [aEnc_pbytes_length]; omega⟩
      exact ⟨se0, sgBase (.pbytes 32) se1, sgBase (.pbytes 32) hikSat17,
        sgBase (.pbytes 32) se3, sgBase (.pbytes 32) se4, trivial⟩⟩,
    ⟨h2l, fun e he => ⟨(spU (h2e e he)).1, wt0 e2eSpkBundleEntryTy (spU (h2e e he)).2 (tightAdm_of_bool _ rfl)⟩⟩,
    ⟨h3l, fun e he => ⟨(spU (h3e e he)).1, wt0 e2eOpkEntryTy (spU (h3e e he)).2 (tightAdm_of_bool _ rfl)⟩⟩,
    ⟨h4l, fun e he => wt0 (e2eInitiatorEntryTy ℓ S) (h4e e he) ⟨haSid, tightAdm_of_bool _ rfl⟩⟩,
    ⟨h5l, fun e he => wt0 (e2eRespEntryTy ℓ S) (h5e e he) ⟨haSid, tightAdm_of_bool _ rfl⟩⟩,
    ⟨h6l, h6e⟩, ⟨h7l, h7e⟩,
    wtL (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32))))) p8 (tightAdm_of_bool _ rfl),
    wtL (.list (.prod (PB 192) drKeyT)) p9 (tightAdm_of_bool _ rfl),
    ⟨h10l, fun e he => ⟨sgBase (.pbytes 32) (spU (h10e e he)).1, sgBase (.pbytes 32) (spU (h10e e he)).2⟩⟩⟩

private theorem satG_sessHStepShp_of_walk {ℓ u : ℕ} {sh : (sessHTy ℓ Pt).denote}
    (hss : Sat (AE ℓ) (sessHTy ℓ Pt) (prefixSessHWalkShp ℓ u) sh)
    (hv1L : sh.1.2.2.1.1.length ≤ 2 ^ 17) (hv1R : sh.1.2.2.1.2.length ≤ 2 ^ 17) :
    SG ℓ (sessHTy ℓ Pt) (sessHStepShp ℓ u Pt) sh := by
  have hv1Sat : ∀ v : Bytes, v.length ≤ 2 ^ 17 → SG (Pt := Pt) ℓ (.base (.bytes 32)) (7737, 2 ^ 21) v := fun v hv =>
    ⟨by show (v.length + 31) / 32 ≤ 7737; omega,
     by show (AE (Pt := Pt) ℓ (.bytes 32) v).length ≤ 2 ^ 21; rw [AE, aEnc_bytes_length]; omega⟩
  dsimp only [prefixSessHWalkShp, sessHTy, kemSessionTrackT, kemTrackT] at hss
  dsimp only [sessHStepShp, sessHTy, kemSessionTrackT, kemTrackT]
  obtain ⟨⟨heS, hkcS, _, hsbS, hscS, hcdS⟩, hwS⟩ := hss
  refine ⟨⟨sgBase .u64 heS, ?_, ⟨hv1Sat _ hv1L, hv1Sat _ hv1R⟩,
    ⟨hsbS.1, fun se hse => let ⟨⟨s11, s12⟩, s2⟩ := hsbS.2 se hse
      ⟨⟨sgBase .u64 s11, sgBase (.bytes 64) s12⟩, sgBase .u32 s2⟩⟩, hscS, ?_⟩, hwS⟩
  · rcases hkc : sh.1.2.1 with _ | _ | ⟨_, _⟩ <;> try rw [hkc] at hkcS
    · trivial
    · exact sgBase .bv512 hkcS
    · exact ⟨sgBase .bv512 hkcS.1, sgBase .bv256 hkcS.2⟩
  · rcases hcd : sh.1.2.2.2.2.2 with _ | ⟨_, _⟩
    · trivial
    · rw [hcd] at hcdS; exact ⟨sgBase .bv512 hcdS.1, sgBase .bv256 hcdS.2⟩

/-- **Forward Bridge (`PrefixReach → SatG prefixStepShp`)**. -/
public theorem satG_prefixStepShp_of_reach {S : Setup} {ℓ nIO : ℕ} {b : QueryBudget} {qStart u : ℕ}
    (hS : SetupFits32 S) (hu191 : u ≤ 2 ^ 191) {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hSat : Sat (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) (prefixReachShp S ℓ nIO u) s)
    (hSem : PrefixStateSem S ℓ b qStart u s) :
    SatG ℓ Pt (PrefixExecSigmaTy S ℓ Pt) (prefixStepShp S ℓ Pt qStart nIO u) s := by
  have haSid := tightAdm_sidT (ℓ := ℓ) (Pt := Pt) hS
  have hNInst : min qStart (min (min b.q_on b.q_total) S.N_send_tot) + 1 ≤ qStart + 1 :=
    Nat.add_le_add_right (min_le_left _ _) 1
  obtain ⟨hKeyLen, hWfInst, ⟨hLenI, hLenM, hLenSh⟩, hSemSh⟩ := hSem
  dsimp only [PrefixExecSigmaTy, prefixReachShp, prefixDrvWalkShp, drvTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy, e2eDrvStateTy, e2eMirrorBaseTy] at hSat
  dsimp only [PrefixExecSigmaTy, prefixStepShp, drvStepShp, mirStepShp, mirSendElShp, drvTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy, e2eDrvStateTy, e2eMirrorBaseTy]
  obtain ⟨⟨⟨hm0, hm1, hm2, hm3⟩, d1, d2, d3, d4, d5, _, _⟩, shL⟩ := hSat
  refine ⟨⟨⟨wtL (.list (e2eMirrorPrinEntryTy S)) ⟨hm0.1, hm0.2⟩ ⟨hS.1, trivial⟩,
      wtL (.list (e2eMirrorBundleEntryTy S)) ⟨hm1.1, hm1.2⟩ ⟨⟨hS.1, hS.2.1⟩, trivial, trivial⟩,
      wtL (.list (e2eMirrorOpkEntryTy S)) ⟨hm2.1, hm2.2⟩ ⟨⟨hS.1, hS.2.1, hS.2.2.1⟩, trivial⟩,
      ⟨hm3.1, fun x hx => let ⟨sx1, sx21, sx22⟩ := hm3.2 x hx
        ⟨wt0 (CryptoVerification.E2E.Costed.sidT S) sx1 haSid,
         wt0 bundleT sx21 (tightAdm_of_bool _ rfl), wt0 hdrT sx22 (tightAdm_of_bool _ rfl)⟩⟩⟩,
    wtL (.list (FinT S.N_id)) ⟨d1.1, d1.2⟩ hS.1,
    ⟨wtL (.list (.prod (FinT S.N_id) (FinT S.N_recv))) ⟨d2.1.1, d2.1.2⟩ ⟨hS.1, hS.2.1⟩,
     wtL (.list (.prod (FinT S.N_id) (.prod (FinT S.N_recv) (FinT S.N_opk)))) ⟨d2.2.1, d2.2.2⟩ ⟨hS.1, hS.2.1, hS.2.2.1⟩⟩,
    ⟨le_min (hLenI.trans hNInst) d3.1, fun d hd => ?_⟩,
    ⟨le_min (hLenM.trans hNInst) d4.1, fun m hm => wt0 (e2eInstMetaTy S ℓ) (d4.2 m hm) ⟨trivial, trivial, hS.1, hS.2.1, trivial⟩⟩,
    satG_stStepShp_of_walk hS d5 hKeyLen, trivial, trivial⟩,
    ⟨le_min (hLenSh.trans hNInst) shL.1, fun sh hsh =>
      satG_sessHStepShp_of_walk (shL.2 sh hsh) (hSemSh sh hsh).1.1 (hSemSh sh hsh).1.2⟩⟩
  obtain ⟨sd0, sd1, sd2, sd3, sd4, sd5⟩ := d3.2 d hd
  refine ⟨wt0 _ sd0 haSid, wt0 _ sd1 (tightAdm_of_bool _ rfl),
    sgBase .idKey sd2, sgBase .idKey sd3, sgBase .bv256 sd4, ?_⟩
  rcases hgsOpt : d.2.2.2.2.2 with _ | gs
  · trivial
  · rw [hgsOpt] at sd5
    have hwf := hWfInst d hd gs (by simp [hgsOpt])
    exact satG_gsStepShp_of_walk hu191 sd5 hwf.1 hwf.2

/-! ## §3. Backward Bridge (`SatG prefixStepShp → Sat prefixReachShp`) -/

private theorem sat_gsWalk_of_satG {ℓ u : ℕ} (hE191 : 4 * u + 4 ≤ 2 ^ 191)
    {gs : (L (Pt := Pt) (e2eGsTy ℓ)).denote} (hsg : SG ℓ (L (e2eGsTy ℓ)) (gsStepShp ℓ u Pt) gs) :
    Sat (AE ℓ) (L (e2eGsTy ℓ)) (UShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) (L (e2eGsTy ℓ))) gs := by
  have hgOut : ∀ g : GhostState Bytes, SG (Pt := Pt) ℓ (.base .ghostSt) (2 ^ 20 + (4 * u + 4), 2 ^ 25) g →
      Sat (AE (Pt := Pt) ℓ) (.base .ghostSt) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g := fun g hg =>
    let h20 := ghostSnapWFW_sat_2pow20 (ℓ := ℓ) (Pt := Pt) hE191
      (by simpa only [Nat.add_sub_cancel_left] using (hg.2 le_rfl).2)
    ⟨h20.1.trans ((by decide : (2 : ℕ) ^ 20 ≤ 2 ^ 21).trans (Nat.le_add_left _ _)), h20.2.trans (Nat.le_add_left (2 ^ 25) (18 * ℓ))⟩
  dsimp only [gsStepShp, e2eGsTy, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy] at hsg
  dsimp only [e2eGsTy, Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eGsTy]
  have p0 := spG hsg; have hg0 := spG p0.1; have p1 := spG p0.2; have p2 := spG p1.2
  have p3 := spG p2.2; have p4 := spG p3.2; have p5 := spG p4.2; have p6 := spG p5.2
  have htr := sLG p6.1; have p7 := spG p6.2; have hch := sLG p7.1; have p8 := spG p7.2
  have hcp := sLG p8.1; have p9 := spG p8.2; have hmx := spG p9.1; have p10 := spG p9.2
  have hca := sLG p10.1; have hct := sLG p10.2
  have htL' : Sat (AE ℓ) (L (.opt .nat)) (UShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) (2 * u) (4 * u + 4 + 2 ^ 32) (L (.opt .nat))) gs.2.2.2.2.2.1 := by
    cases h : gs.2.2.2.2.2.1 with | none => trivial | some _ => have h5 := p5.1; rw [h] at h5; exact h5
  have hRecB_w : ((18 * ℓ + 2 ^ 25) / 9) / 32 + 1 ≤ 2 * ℓ + 2 ^ 21 := by omega
  have hPlain_w : ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21 := by omega
  have f6 := mkLU htr.1 fun r hr => by
    have sr0 := spG (htr.2 r hr); have sr1 := spG sr0.2; have sr2 := spG sr1.2
    have hrp : Sat (AE ℓ) (.base .plain) (ℓ / 32 + 1, 8 * ℓ) r.2.1 := sr1.1
    have hrb : Sat (AE ℓ) (.base (.bytes 32)) (((18 * ℓ + 2 ^ 25) / 9) / 32 + 1, 18 * ℓ + 2 ^ 25) r.2.2.1 := sr2.1
    exact mkU sr0.1 (mkU ⟨hrp.1.trans hPlain_w, hrp.2.trans ((Nat.mul_le_mul_right ℓ (by decide)).trans (Nat.le_add_right _ _))⟩
      (mkU ⟨hrb.1.trans hRecB_w, hrb.2⟩ trivial))
  exact mkU (mkU (hgOut gs.1.1 hg0.1) (hgOut gs.1.2 hg0.2)) (mkU trivial (mkU trivial (mkU p3.1 (mkU p4.1
    (mkU htL' (mkU f6 (mkU (mkLU hch.1 hch.2) (mkU (mkLU hcp.1 hcp.2)
      (mkU (mkU (fun i => hmx.1 i) (fun i => hmx.2 i)) (mkU (mkLU hca.1 hca.2) (mkLU hct.1 hct.2)))))))))))

private theorem sat_stWalk_of_satG {S : Setup} {ℓ nIO u : ℕ}
    {st : (L (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote}
    (hst : SG ℓ (L (e2eKeyIndStateTy ℓ S)) (stStepShp S ℓ nIO u Pt) st) :
    Sat (AE ℓ) (L (e2eKeyIndStateTy ℓ S)) (UShp (nIO + 500) (9 * nIO + 2 ^ 17) (4 * u) (2 ^ 32) (L (e2eKeyIndStateTy ℓ S))) st := by
  dsimp only [stStepShp, initEntryStepShp, respEntryStepShp, e2eKeyIndStateTy] at hst
  dsimp only [e2eKeyIndStateTy]
  have ⟨_, r0⟩ := spG hst; have ⟨p1, r1⟩ := spG r0; have ⟨p2, r2⟩ := spG r1
  have ⟨p3, r3⟩ := spG r2; have ⟨p4, r4⟩ := spG r3; have ⟨p5, r5⟩ := spG r4
  have ⟨p6, r6⟩ := spG r5; have ⟨p7, r7⟩ := spG r6; have ⟨p8, r8⟩ := spG r7; have ⟨p9, p10⟩ := spG r8
  have ⟨h1l, h1e⟩ := sLG p1; have ⟨h2l, h2e⟩ := sLG p2; have ⟨h3l, h3e⟩ := sLG p3
  have ⟨h4l, h4e⟩ := sLG p4; have ⟨h5l, h5e⟩ := sLG p5; have ⟨h10l, h10e⟩ := sLG p10
  have mkB := fun (t : Ty (atomicSig ℓ Pt)) {v} h hm =>
    sat_big_of_tight (Pt := Pt) nIO 0 (4 * u) (Nat.zero_le _) t (v := v) h hm
  refine ⟨trivial,
    ⟨h1l, fun e he => by
      have ⟨se0, sr0⟩ := spG (h1e e he); have ⟨se1, sr1⟩ := spG sr0; have ⟨se2, sr2⟩ := spG sr1
      have ⟨se3, sr3⟩ := spG sr2; have ⟨se4, _⟩ := spG sr3
      have hikBig : SG ℓ (.base (.pbytes 32)) (WTB ℓ (9 * nIO + 2 ^ 17) (.pbytes 32)) e.2.2.1 :=
        satG_mono (.base (.pbytes 32)) _ _ e.2.2.1 (wireTightBaseShp_mono (Nat.le_add_left _ _) (.pbytes 32)) se2
      exact ⟨se0, mkB _ se1 rfl, mkB _ hikBig rfl, mkB _ se3 rfl, mkB _ se4 rfl, trivial⟩⟩,
    ⟨h2l, fun e he => ⟨(spG (h2e e he)).1, mkB (L (ℓ := ℓ) e2eSpkBundleEntryTy) (spG (h2e e he)).2 rfl⟩⟩,
    ⟨h3l, fun e he => ⟨(spG (h3e e he)).1, mkB (L (ℓ := ℓ) e2eOpkEntryTy) (spG (h3e e he)).2 rfl⟩⟩,
    ⟨h4l, fun e he => mkB (L (e2eInitiatorEntryTy ℓ S)) (h4e e he) rfl⟩,
    ⟨h5l, fun e he => mkB (L (e2eRespEntryTy ℓ S)) (h5e e he) rfl⟩,
    p6, p7,
    sat_big_of_tight nIO (4 * u) (4 * u) le_rfl (L (ℓ := ℓ) (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32)))))) p8 rfl,
    sat_big_of_tight nIO (4 * u) (4 * u) le_rfl (L (ℓ := ℓ) (.list (.prod (PB 192) drKeyT))) p9 rfl,
    ⟨h10l, fun e he => ⟨mkB _ (spG (h10e e he)).1 rfl, mkB _ (spG (h10e e he)).2 rfl⟩⟩⟩

private theorem sat_sessHWalk_of_satG {ℓ u : ℕ} {sh : (sessHTy ℓ Pt).denote}
    (hss : SG ℓ (sessHTy ℓ Pt) (sessHStepShp ℓ u Pt) sh) :
    Sat (AE ℓ) (sessHTy ℓ Pt) (prefixSessHWalkShp ℓ u) sh := by
  dsimp only [sessHStepShp, sessHTy, kemSessionTrackT, kemTrackT, SatG, wireTightBaseShp] at hss
  dsimp only [prefixSessHWalkShp, sessHTy, kemSessionTrackT, kemTrackT]
  obtain ⟨⟨heG, hkcG, hv1G, hsbG, hscG, hcdG⟩, hwG⟩ := hss
  let tr {bs : AtomicSort} {w₀ b₀ : ℕ} {x : (atomicSig ℓ Pt).den bs}
      (hx : Sat (AE ℓ) (.base bs) (w₀, b₀) x)
      (hw : w₀ ≤ 2 * ℓ + 130000 := by omega) (hb : b₀ ≤ 18 * ℓ + 2 ^ 21 := by omega) :=
    sat_trBase_of_le hx hw hb
  refine ⟨⟨tr heG, ?_, ⟨tr hv1G.1, tr hv1G.2⟩,
    ⟨hsbG.1, fun se hse => let ⟨⟨s11, s12⟩, s2⟩ := hsbG.2 se hse
      ⟨⟨tr s11, tr s12 (hw := by change _ / 64 + 1 ≤ _; omega) (hb := le_rfl)⟩, tr s2⟩⟩, hscG, ?_⟩, hwG⟩
  · rcases hkc : sh.1.2.1 with _ | _ | ⟨_, _⟩ <;> try rw [hkc] at hkcG
    · trivial
    · exact tr hkcG
    · exact ⟨tr hkcG.1, tr hkcG.2⟩
  · rcases hcd : sh.1.2.2.2.2.2 with _ | ⟨_, _⟩
    · trivial
    · rw [hcd] at hcdG; exact ⟨tr hcdG.1, tr hcdG.2⟩

/-- **Backward Bridge (`SatG prefixStepShp → Sat prefixReachShp`)**. -/
public theorem sat_prefixReachShp_of_satG {S : Setup} {ℓ qStart nIO u : ℕ}
    (hE191 : 4 * u + 4 ≤ 2 ^ 191) {s : (PrefixExecSigmaTy S ℓ Pt).denote}
    (hs : SatG ℓ Pt (PrefixExecSigmaTy S ℓ Pt) (prefixStepShp S ℓ Pt qStart nIO u) s) :
    Sat (aEnc ℓ Pt) (PrefixExecSigmaTy S ℓ Pt) (prefixReachShp S ℓ nIO u) s := by
  dsimp only [PrefixExecSigmaTy, prefixStepShp, drvStepShp, mirStepShp, mirSendElShp, instElStepShp,
    drvTy, Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy, e2eDrvStateTy,
    e2eMirrorBaseTy] at hs
  dsimp only [PrefixExecSigmaTy, prefixReachShp, prefixDrvWalkShp, drvTy,
    Computational.Proofs.E2E.Dsl.M3Interfaces.e2eDrvStateTy, e2eDrvStateTy, e2eMirrorBaseTy]
  have mkS := fun (t : Ty (e2eSig ℓ)) {x} hx hm => sat_small_of_tight0 (Pt := Pt) u (L t) (v := x) hx hm
  obtain ⟨⟨⟨hm0, hm1, hm2, hm3⟩, hcG, ⟨hrG, hcoG⟩, hiG, hmtG, d5, _, _⟩, shG⟩ := hs
  refine ⟨⟨⟨⟨hm0.1, fun x hx => mkS _ (hm0.2 x hx) rfl⟩,
      ⟨hm1.1, fun x hx => mkS _ (hm1.2 x hx) rfl⟩,
      ⟨hm2.1, fun x hx => mkS _ (hm2.2 x hx) rfl⟩,
      ⟨hm3.1, fun x hx => let ⟨sx1, sx21, sx22⟩ := hm3.2 x hx
        ⟨mkS _ sx1 rfl, sat_big_of_tight nIO 0 (2 * u) (Nat.zero_le _) (L (ℓ := ℓ) bundleT) sx21 rfl, mkS _ sx22 rfl⟩⟩⟩,
    ⟨hcG.1, fun x hx => mkS _ (hcG.2 x hx) rfl⟩,
    ⟨⟨hrG.1, fun x hx => mkS _ (hrG.2 x hx) rfl⟩, ⟨hcoG.1, fun x hx => mkS _ (hcoG.2 x hx) rfl⟩⟩,
    ⟨hiG.1.trans (Nat.min_le_right _ _), fun d hd => ?_⟩,
    ⟨hmtG.1.trans (Nat.min_le_right _ _), fun m hm => mkS _ (hmtG.2 m hm) rfl⟩,
    sat_stWalk_of_satG d5, trivial, trivial⟩,
    ⟨shG.1.trans (Nat.min_le_right _ _), fun sh hsh => sat_sessHWalk_of_satG (shG.2 sh hsh)⟩⟩
  obtain ⟨sd0, sd1, sd2, sd3, sd4, sd5⟩ := hiG.2 d hd
  refine ⟨mkS _ sd0 rfl, mkS _ sd1 rfl, mkS _ sd2 rfl, mkS _ sd3 rfl, mkS _ sd4 rfl, ?_⟩
  rcases hgsOpt : d.2.2.2.2.2 with _ | gs
  · trivial
  · rw [hgsOpt] at sd5; exact sat_gsWalk_of_satG hE191 sd5

end SatBridge
end BridgePart

section ClosePart

public abbrev hwPos {w : ℕ} (hWin : RAMWordWindow w) : 0 < w :=
  lt_of_lt_of_le (by decide : 0 < 64) hWin.1

private abbrev KO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private abbrev SigT (S : Setup) (ℓ : ℕ) (Pt : Type) := PrefixExecSigmaTy S ℓ Pt

private abbrev PIf (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) := prefixLiftIface ℓ Pt MP w hw0

private abbrev POp (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) := prefixOpIface ℓ Pt MP w hw0

private abbrev LP (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ τ} c := lowerPrefixOpC ℓ Pt MP w hw0 (Γ := Γ) (t := τ) c

private abbrev Cd (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :=
  e2eTargetGameCodecSat S ℓ Pt w

private abbrev ActiveBound {ℓ w capS : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} (A : AnsPred (PIf ℓ Pt MP w hw0)) : Prop :=
  ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
    prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS g x y

private abbrev SE (ℓ : ℕ) (Pt : Type) [BitCodec Pt] := @sEnc (atomicSig ℓ Pt) _

private abbrev FitsG {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {hw0 : 0 < w} (A : AnsPred (PIf ℓ Pt MP w hw0)) {Γ τ}
    (c : Comp (KO ℓ MP) (POp ℓ Pt MP w hw0) Γ τ) (ρ : Env Γ) (P : τ.denote → Prop) : Prop :=
  compFitsW w (SE ℓ Pt) (AnsPred.inl A) c ρ ∧
    ∀ v ∈ gsupp (POp ℓ Pt MP w hw0) (AnsPred.inl A) (wireEval c ρ), P v

private abbrev rawPrefixRed {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qep : ℕ) (b : QueryBudget) (qStart qDR qInst k : ℕ) :=
  (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k

private abbrev prefixSubsClamped {Pt : Type} (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt)
    (qStart nInst : ℕ) :=
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  { subs0 with
    promoteSlotKC := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC nInst kE idxOptE σE
    promoteSlotKCost := fun _ => subs0.promoteSlotKCost nInst
    promoteSlotKSize := fun _ => subs0.promoteSlotKSize nInst
    promoteSlotKC_cost := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_cost nInst kE idxOptE σE
    promoteSlotKC_size := fun _ {_} kE idxOptE σE => subs0.promoteSlotKC_size nInst kE idxOptE σE
    promoteSlotKC_queries := fun _ {_} kE idxOptE σE w =>
      subs0.promoteSlotKC_queries nInst kE idxOptE σE w }

/-- Shared problem context for all Track-A tight closers. -/
private structure TightStepCtx (Pt : Type) [BitCodec Pt] [Inhabited Pt] [Zero Pt] : Type 1 where
  S : Setup
  ℓ : ℕ
  MP : ModelPrimArgs ℓ Pt
  qep : ℕ
  w : ℕ
  n : ℕ
  capS : ℕ
  hS : SetupFits32 S
  hWin : RAMWordWindow w
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  k : ℕ
  H : PrefixHeadroom S ℓ qep w n b qStart qs Pt
  hℓ : ℓ < 10 ^ 6
  hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS
  hcapFit : Fits w capS
  A : AnsPred (PIf ℓ Pt MP w (hwPos hWin))
  hA : ActiveBound (capS := capS) A

namespace TightStepCtx

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt] (c : TightStepCtx Pt)

abbrev hw0 : 0 < c.w := hwPos c.hWin
abbrev nIO : ℕ := sessionIOBound c.ℓ c.qep c.n
abbrev qDR : ℕ := ∑ i ∈ Finset.range c.qStart, c.qs i
abbrev qInst : ℕ := Finset.sup (Finset.range c.qStart) c.qs
abbrev qTot : ℕ := prefixQTot c.b c.qStart c.qs
abbrev bOn : QueryBudget := onlineClampedBudget c.b
abbrev nInst : ℕ := min c.qStart (min c.bOn.q_total c.S.N_send_tot)
abbrev subs0 := prefixSubprogramsHalted (Pt := Pt) c.S c.ℓ c.MP.P c.MP.sp.C c.MP.sp.K
  c.MP.sp.decT c.MP.sp.encT c.qStart
abbrev R0 := rawPrefixRed c.S c.ℓ c.MP c.qep c.b c.qStart c.qDR c.qInst c.k
abbrev ko := KO c.ℓ c.MP
abbrev sigT := SigT c.S c.ℓ Pt
abbrev pOp := POp c.ℓ Pt c.MP c.w c.hw0
abbrev lp {Γ τ} x := LP c.ℓ Pt c.MP c.w c.hw0 (Γ := Γ) (τ := τ) x
abbrev cd := Cd c.S c.ℓ Pt c.w
abbrev stepShp (u : ℕ) := prefixStepShp c.S c.ℓ Pt c.qStart c.nIO u
abbrev reachShp (u : ℕ) := prefixReachShp (Pt := Pt) c.S c.ℓ c.nIO u
abbrev gsT (u : ℕ) := GsTight (Pt := Pt) c.S c.ℓ u
abbrev sp {Γ τ} := SOKPre c.w c.ℓ c.capS c.MP c.H.hw0 (Γ := Γ) (t := τ)
abbrev fitsG {Γ τ} := FitsG (ℓ := c.ℓ) (w := c.w) (MP := c.MP) (hw0 := c.hw0) c.A (Γ := Γ) (τ := τ)
abbrev psupp {Γ τ} := PSuppNF c.ℓ Pt c.MP c.w c.hw0 c.A (Γ := Γ) (t := τ)
abbrev sv {Γ τ} (ε : AEnv Γ) (v : Var Γ τ) := sokPre_var (capS := c.capS) c.MP c.H.hw0 ε v
abbrev subsC := prefixSubsClamped c.S c.ℓ c.MP c.qStart c.nInst

theorem hMPrim : MPrimGuardOn c.A :=
  fun o ho x y hAx => c.hA (.inl (.inl ⟨o, ho⟩)) trivial x y hAx

theorem hbOn : c.bOn.q_total ≤ c.b.q_total := Nat.min_le_right c.b.q_on c.b.q_total
theorem hnInstLe : c.nInst ≤ c.qStart := Nat.min_le_left _ _
theorem hkMinLe : min c.k c.nInst ≤ c.qStart := (Nat.min_le_right _ _).trans c.hnInstLe

theorem hFitKMin : Fits c.w (min c.k c.nInst) :=
  c.H.fits_linear (by have := c.hkMinLe; omega)

theorem hE191_of_le {u : ℕ} (hu : u ≤ 2 * c.qTot + 2) : 4 * (u + 1) + 4 ≤ 2 ^ 191 := by
  have := four_qTot_add_five_le_144 c.H
  have : (2 ^ 144 : ℕ) ≤ 2 ^ 191 := Nat.pow_le_pow_right (by decide) (by decide)
  dsimp only [TightStepCtx.qTot] at hu; omega

end TightStepCtx

/-! ## §1. Public Definitions -/

public section

local notation "PfxIf" => prefixLiftIface
local notation "PfxS" => PrefixExecSigmaTy
local notation "PfxCd(" S ", " ℓ ", " Pt ", " w ")" => e2eTargetGameCodecSat S ℓ Pt w
local notation "PfxC(" ℓ ", " Pt ", " MP ", " w ", " hw0 ")" => Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)

@[expose] def PrefixPhasesCompFitsWFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (qTot : ℕ)
    (R1 : ℕ → (PfxS S ℓ Pt).denote → Prop) (RP : Option ℕ → (PfxS S ℓ Pt).denote → Prop)
    (R2 : ℕ → (PfxS S ℓ Pt).denote → Prop)
    (cInit : PfxC(ℓ, Pt, MP, w, hw0) [.unit] (.prod .unit (PfxS S ℓ Pt)))
    (cPre : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q]
      (.sum (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PfxS S ℓ Pt)))))
    (cCh : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cRes : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .opt .nat, .bool] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt)))
    (cPost : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt)))
    (cFin : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .bool, .bool] .bool) : Prop :=
  compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cInit (.cons () .nil) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R1 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPre (.cons s (.cons (PfxCd(S, ℓ, Pt, w).qenc t) .nil))) ∧
  (∀ m s (bOut : Bool), m ≤ qTot → R1 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cCh (.cons s (.cons bOut .nil))) ∧
  (∀ pv s (y : Bool), RP pv s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cRes (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R2 (m + 1) s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cPost (.cons s (.cons (PfxCd(S, ℓ, Pt, w).qenc t) .nil))) ∧
  (∀ m s (bOut y : Bool), m ≤ qTot → R2 m s →
    compFitsW w (@sEnc (atomicSig ℓ Pt) _) A cFin (.cons s (.cons bOut (.cons y .nil))))

@[expose] def HaltedPurePrefixRed2GuardedPhasesCompFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R1 : ℕ → (PfxS S ℓ Pt).denote → Prop) (RP : Option ℕ → (PfxS S ℓ Pt).denote → Prop)
    (R2 : ℕ → (PfxS S ℓ Pt).denote → Prop) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot R1 RP R2
    Rp'.init Rp'.handlePre Rp'.chDone Rp'.resume Rp'.handlePost Rp'.finish

@[expose] def PrefixReach1Tight (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot k : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PfxS S ℓ Pt).denote) : Prop :=
  PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart)
      (PrefixCanonicalPreInv S ℓ b qStart k) m s ∧ GsTight S ℓ (qTot - m) s

@[expose] def PrefixReachPTight (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (t : (BhG S ℓ).Domain) (pv : Option ℕ) (s : (PfxS S ℓ Pt).denote) : Prop :=
  PrefixReachPInv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) t pv s ∧ GsTight S ℓ (qTot + 1) s

@[expose] def PrefixReachPTightEx (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (pv : Option ℕ) (s : (PfxS S ℓ Pt).denote) : Prop :=
  PrefixReachPInvEx S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) pv s ∧ GsTight S ℓ (qTot + 1) s

@[expose] def PrefixReach2Tight (S : Setup) (ℓ nIO : ℕ) (b : QueryBudget) (qStart qTot : ℕ)
    {Pt : Type} [BitCodec Pt] (m : ℕ) (s : (PfxS S ℓ Pt).denote) : Prop :=
  PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixCanonicalInv S ℓ b qStart) m s ∧
    GsTight S ℓ (qTot + 1 + (qTot - m)) s

@[expose] def GuardedPrefixReachTightOKFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (b : QueryBudget) (qStart k qTot : ℕ)
    (cInit : PfxC(ℓ, Pt, MP, w, hw0) [.unit] (.prod .unit (PfxS S ℓ Pt)))
    (cPre : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q]
      (.sum (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PfxS S ℓ Pt)))))
    (cRes : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .opt .nat, .bool] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt)))
    (cPost : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))) : Prop :=
  let J := PfxIf ℓ Pt MP w hw0; let Cd := PfxCd(S, ℓ, Pt, w)
  let R1 := PrefixReach1Tight S ℓ nIO b qStart qTot k (Pt := Pt)
  let RP := PrefixReachPTight S ℓ nIO b qStart qTot (Pt := Pt)
  let R2 := PrefixReach2Tight S ℓ nIO b qStart qTot (Pt := Pt)
  (∀ v ∈ gsupp J A (wireEval cInit (.cons () .nil)), R1 qTot v.2) ∧
  (∀ m s, m < qTot → R1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => R1 m u.2) (fun u => RP t u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → R1 m s → R2 qTot s) ∧
  (∀ t pv s, PausedT t → (BitCodec.encode t).length ≤ nIO → RP t pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))), R2 qTot v.2) ∧
  (∀ m s, m < qTot → R2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPost (.cons s (.cons (Cd.qenc t) .nil))), R2 m v.2)

@[expose] def GuardedPrefixReachTightOKExFor {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (b : QueryBudget) (qStart k qTot : ℕ)
    (cInit : PfxC(ℓ, Pt, MP, w, hw0) [.unit] (.prod .unit (PfxS S ℓ Pt)))
    (cPre : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q]
      (.sum (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PfxS S ℓ Pt)))))
    (cRes : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, .opt .nat, .bool] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt)))
    (cPost : PfxC(ℓ, Pt, MP, w, hw0) [PfxS S ℓ Pt, PfxCd(S, ℓ, Pt, w).Q] (.prod PfxCd(S, ℓ, Pt, w).R (PfxS S ℓ Pt))) : Prop :=
  let J := PfxIf ℓ Pt MP w hw0; let Cd := PfxCd(S, ℓ, Pt, w)
  let R1 := PrefixReach1Tight S ℓ nIO b qStart qTot k (Pt := Pt)
  let RPEx := PrefixReachPTightEx S ℓ nIO b qStart qTot (Pt := Pt)
  let R2 := PrefixReach2Tight S ℓ nIO b qStart qTot (Pt := Pt)
  (∀ v ∈ gsupp J A (wireEval cInit (.cons () .nil)), R1 qTot v.2) ∧
  (∀ m s, m < qTot → R1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => R1 m u.2) (fun u => RPEx u.2.1 u.2.2) v) ∧
  (∀ m s, m ≤ qTot → R1 m s → R2 qTot s) ∧
  (∀ pv s, RPEx pv s → ∀ y : Bool,
    ∀ v ∈ gsupp J A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))), R2 qTot v.2) ∧
  (∀ m s, m < qTot → R2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ nIO →
    ∀ v ∈ gsupp J A (wireEval cPost (.cons s (.cons (Cd.qenc t) .nil))), R2 m v.2)

@[expose] def GuardedPrefixReachTightOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  GuardedPrefixReachTightOKFor S ℓ MP w nIO hw0 A b qStart k qTot Rp'.init Rp'.handlePre Rp'.resume Rp'.handlePost

@[expose] def GuardedPrefixReachTightOKEx {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (PfxIf ℓ Pt MP w hw0)) (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) : Prop :=
  let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
  GuardedPrefixReachTightOKExFor S ℓ MP w nIO hw0 A b qStart k qTot Rp'.init Rp'.handlePre Rp'.resume Rp'.handlePost

end

/-! ## §2. Lowering, Query-Shape, & Guard Helpers -/

section Helpers

private abbrev LiftOpC (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (w : ℕ) (hw0 : 0 < w) {Γ τ}
    (c : Comp (KO ℓ MP) (e2eSessionTargetIfaceR ℓ Pt w hw0) Γ τ) :=
  liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c

private abbrev PfxRed2T (S : Setup) (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt)
    (hw0 : 0 < w) :=
  TwoStageCostedReduction (KO ℓ MP) (e2eSessionTargetIfaceR ℓ Pt w hw0)
    (bhTargetGameSpec S ℓ (BitVec 512)) (Cd S ℓ Pt w) .unit .unit .bool
    (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool

variable {Pt : Type} [BitCodec Pt]

section LoweringHelpers
variable {w ℓ : ℕ} {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w} {A : AnsPred (PIf ℓ Pt MP w hw0)}

local notation "I0" => e2eSessionTargetIface ℓ Pt
local notation "KO0" => KO ℓ MP
local notation "LP0" => LP ℓ Pt MP w hw0
local notation "PS0" => PSuppNF ℓ Pt MP w hw0 A
local notation "MT0" => modelRawTbl ℓ Pt (SessG ℓ) MP
local notation "SE0" => SE ℓ Pt

private theorem sokPre_lowerPrefixOpC_ans {capS : ℕ} (hA : ActiveBound (capS := capS) A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ}
    {c₀ : Comp KO0 I0 Γ t} {U : Shp t} (hc : SOKPre w ℓ capS MP hw0 ε c₀ U)
    {ρ : Env Γ} (hF : EnvFitsW w (aEnc ℓ Pt) ρ) (hS : EnvSatG ℓ Pt ε ρ) :
    FitsG A (LP0 c₀) ρ (SatG ℓ Pt t U) := by
  obtain ⟨hf₀, hs₀⟩ := hc ρ hF hS
  have hQ := queriesIn_prefixLiftActiveTag_inlR MP w hw0 c₀
  have hf1 := compFitsW_anti_on_queriesIn w SE0 hA _ hQ ρ
    ((compFitsW_inlR _ _ w (aEnc ℓ Pt) _ _ ρ).2 hf₀)
  refine ⟨(compFitsW_inlR _ _ w SE0 A _ ρ).1 hf1, fun y hy => ?_⟩
  have hEqA := gsupp_inlR _ (e2eRest ℓ Pt (SessG ℓ)) A (LP0 c₀) ρ
  have hy2 := gsupp_mono_on_queriesIn hA _ hQ ρ y (hEqA.symm ▸ hy)
  have hEqL := gsupp_inlR _ (e2eRest ℓ Pt (SessG ℓ))
    (prefixLiftAnsPred ℓ Pt MP w hw0 (9 * ℓ + 2 ^ 23) capS) (LP0 c₀) ρ
  exact hs₀ y (hEqL ▸ hy2)

private theorem sokPre_lower_conj {capS : ℕ} (hA : ActiveBound (capS := capS) A)
    {Γ : List (Ty (atomicSig ℓ Pt))} {τ : Ty (atomicSig ℓ Pt)} {ε : AEnv Γ}
    {c₁ c₂ : Comp KO0 I0 Γ τ} {U : Shp τ} {P : τ.denote → Prop} {ρ : Env Γ}
    (hSOK : SOKPre w ℓ capS MP hw0 ε c₁ U)
    (hEnv : EnvFitsW w (aEnc ℓ Pt) ρ) (hSat : EnvSatG ℓ Pt ε ρ)
    (hc : c₁ = c₂) (hPost : ∀ v, SatG ℓ Pt τ U v → P v) : FitsG A (LP0 c₂) ρ P := by
  subst hc; have h := sokPre_lowerPrefixOpC_ans hA hSOK hEnv hSat
  exact ⟨h.1, fun v hv => hPost v (h.2 v hv)⟩

private theorem psuppNF_mono {Γ τ} {P P' : Env Γ → Prop}
    {c : Comp KO0 I0 Γ τ} {Q Q' : Env Γ → τ.denote → Prop}
    (h : PS0 P c Q) (hPre : ∀ ρ, P' ρ → P ρ) (hPost : ∀ ρ, P' ρ → ∀ y, Q ρ y → Q' ρ y) :
    PS0 P' c Q' :=
  fun ρ hp y hy => hPost ρ hp y (h ρ (hPre ρ hp) y hy)

private theorem psupp_caseOpt_triv {Γ a t} {P : Env Γ → Prop} (e : Expr KO0 Γ (.opt a))
    {n : Comp KO0 I0 Γ t} {s : Comp KO0 I0 (a :: Γ) t} {R : Env Γ → t.denote → Prop}
    (hn : PS0 P n R) (hs : PS0 (fun ρ' => P (envTl ρ')) s (fun ρ' y => R (envTl ρ') y)) :
    PS0 P (.caseOpt e n s) R := by
  by_cases hq : qFree MT0 e = true
  · intro ρ hP y hy
    have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_caseOpt_of_qFree ℓ Pt MP w hw0 e n s hq) hy
    dsimp only [wireEval] at hy'
    rcases hEv : e.eval ρ with _ | x <;> rw [hEv] at hy'
    · exact hn ρ hP y hy'
    · exact hs (.cons x ρ) hP y hy'
  · intro ρ hP y hy
    have hqf : qFree MT0 e = false := Bool.eq_false_iff.2 hq
    have hlow : LP0 (.caseOpt e n s) = .bind (LP0 (.ret e))
        (.caseOpt (.var .zero) (LP0 n).wk1
          ((LP0 s).renameM (_root_.ReductionDsl.liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [LP, lowerPrefixOpC, Computational.Proofs.WordRAM.Compile.ReSamp.reSampC,
        Computational.Proofs.ReductionDsl.OpQuery.liftC]
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨optVal, _, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    rcases optVal with _ | x
    · exact hn ρ hP y (mem_gsupp_caseOpt_none hy1)
    · exact hs (.cons x ρ) hP y (mem_gsupp_caseOpt_some hy1)

private theorem psupp_ite_triv {Γ t} {P : Env Γ → Prop} (c : Expr KO0 Γ .bool)
    {a b : Comp KO0 I0 Γ t} {R : Env Γ → t.denote → Prop}
    (hq : qFree MT0 c = true) (ha : PS0 P a R) (hb : PS0 P b R) : PS0 P (.ite c a b) R :=
  fun ρ hP y hy => by
    have hy' := mem_gsupp_of_comp_eq (lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 c a b hq) hy
    dsimp only [wireEval] at hy'
    cases hEv : c.eval ρ <;> rw [hEv] at hy'
    · exact hb ρ hP y hy'
    · exact ha ρ hP y hy'

private theorem gsTight_bind_ret {Γ a b} {P : Env Γ → Prop}
    {c : Comp KO0 I0 Γ a} {e : Expr KO0 (a :: Γ) b}
    {R : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop}
    (hc : PS0 P c R) (hq : qFree MT0 e = true)
    (hPost : ∀ ρ, P ρ → ∀ x, R ρ x → Q ρ (e.eval (.cons x ρ))) :
    PS0 P (.bind c (.ret e)) Q := fun ρ hP v hv => by
  have hEq : LP0 (.bind c (.ret e)) = .bind (LP0 c) (.ret e) := by
    dsimp only [LP]; rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree ℓ Pt MP w hw0 _ hq]
  obtain ⟨x, hx, hv''⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hEq hv)
  rw [mem_gsupp_pure hv'']; exact hPost ρ hP x (hc ρ hP x hx)

private theorem fitsG_bind_ret_psupp {Γ a b}
    {c : Comp KO0 I0 Γ a} {e : Expr KO0 (a :: Γ) b}
    {ρ : Env Γ} {P : Env Γ → Prop} {Q : Env Γ → a.denote → Prop} {R : b.denote → Prop}
    (hEnv : EnvFitsW w SE0 ρ) (hFits : compFitsW w SE0 (AnsPred.inl A) (LP0 c) ρ)
    (hP : P ρ) (hSupp : PS0 P c Q)
    (he : ∀ x, Q ρ x → EnvFitsW w SE0 (.cons x ρ) → exprFitsW w SE0 e (.cons x ρ))
    (hPost : ∀ x, Q ρ x → R (e.eval (.cons x ρ))) : FitsG A (.bind (LP0 c) (.ret e)) ρ R := by
  refine ⟨compFitsW_bindE hEnv hFits fun x hx hEnv' => compFitsW_retE (he x (hSupp ρ hP x hx) hEnv'),
    fun v hv => ?_⟩
  obtain ⟨x, hx, hv'⟩ := mem_gsupp_bind hv
  rw [mem_gsupp_pure hv']; exact hPost x (hSupp ρ hP x hx)

end LoweringHelpers

private theorem compFitsW_compUnInl2_inlR {ℓ w : ℕ} {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (e2eIface ℓ Pt W MP I)) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (withOpQ I (modelE ℓ Pt W) (modelRawTbl ℓ Pt W MP) (noStbl I)) Γ t)
    {h1 h2} (ρ : Env Γ) :
    compFitsW w (SE ℓ Pt) A
      (compUnInl (compUnInl (Computational.Proofs.ReductionDsl.OpQuery.Comp.inlR _ (e2eRest ℓ Pt W) c) h1) h2) ρ ↔
      compFitsW w (SE ℓ Pt) (AnsPred.inl A) c ρ := by
  rw [compFitsW_compUnInl, compFitsW_compUnInl, compFitsW_inlR]; rfl

private theorem guard_ite_mem_gsupp (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (PIf ℓ Pt MP w hw0)) {σ τ : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicPureOps ℓ Pt) (PIf ℓ Pt MP w hw0) [σ, (Cd S ℓ Pt w).Q] τ)
    (d : Expr (atomicPureOps ℓ Pt) [σ, (Cd S ℓ Pt w).Q] τ) (s : σ.denote) (t : (BhG S ℓ).Domain) {v : τ.denote}
    (hv : v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval (.ite (qEncBundle32OkPureE S ℓ Pt) c (.ret d))
        (.cons s (.cons ((Cd S ℓ Pt w).qenc t) .nil)))) :
    (Bundle32OkProp t ∧ v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval c (.cons s (.cons ((Cd S ℓ Pt w).qenc t) .nil)))) ∨
    (¬ Bundle32OkProp t ∧ v = d.eval (.cons s (.cons ((Cd S ℓ Pt w).qenc t) .nil))) := by
  change v ∈ gsupp _ _ (if (qEncBundle32OkPureE S ℓ Pt).eval (.cons s (.cons ((Cd S ℓ Pt w).qenc t) .nil)) = true
    then wireEval c _ else pure (d.eval _)) at hv
  rw [qEncBundle32OkPureE_eval (Pt := Pt) (σ := σ) S ℓ w s t] at hv
  by_cases hb : Bundle32OkProp t
  · simp only [decide_eq_true hb, ↓reduceIte] at hv; exact Or.inl ⟨hb, hv⟩
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte] at hv; exact Or.inr ⟨hb, mem_gsupp_pure hv⟩

private theorem satG_keyIndQenc_of_qIn {S : Setup} {ℓ nIO : ℕ} (hS : SetupFits32 S) {kq : (keyIndSpec S).Domain}
    (ht : (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO) :
    SatG ℓ Pt (keyIndQT (ℓ := ℓ) (Pt := Pt) S)
      (wireTightShp ℓ (2 ^ 32) 0 nIO (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))
      (_root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq) := by
  have hklen : (BitCodec.encode kq).length ≤ nIO := by
    change (false :: false :: BitCodec.encode kq).length ≤ nIO at ht
    simpa using le_trans (Nat.le_succ _) (Nat.le_of_succ_le ht)
  rw [← CompGameDesSer.keyIndQLayA_layEnc (ℓ := ℓ) (Pt := Pt) S kq] at hklen
  exact satG_wireTightShp_of_layEnc_le _ _ (finFits32Lay_keyIndQLayA hS) hklen

private theorem satG_sidV_of_setupFits32 {S : Setup} {ℓ : ℕ} (hS : SetupFits32 S) (sid : SignalPqxdh.SessionId S) :
    SatG ℓ Pt (sidT (ℓ := ℓ) (Pt := Pt) S)
      (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))
      (_root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid) := by
  have hlen : (BitCodec.encode sid).length ≤ 2 ^ 17 := by
    have hNat : ∀ k : ℕ, k < 2 ^ 32 → (SignalPqxdh.NativeCodecs.enc k).length ≤ 66 := fun k hk => by
      change (BitCodec.encode k).length ≤ 66; rw [encode_nat_length]; have := (natToBits_length_le_iff 32 k).2 hk; omega
    have hfin : ∀ {N : ℕ} (x : Fin N), N ≤ 2 ^ 32 → (SignalPqxdh.NativeCodecs.enc x).length ≤ 66 :=
      fun x hN => hNat x.val (lt_of_lt_of_le x.isLt hN)
    rcases sid with ⟨u, j⟩ | ⟨u, j⟩ | ⟨u, j, o⟩ | ⟨u, j, l⟩ <;> simp only [BitCodec.encode, List.length_append]
    · have := hNat 0 (by decide); have := hfin u hS.1; have := hfin j hS.2.2.2.2.1; omega
    · have := hNat 1 (by decide); have := hfin u hS.1; have := hfin j hS.2.2.2.2.2; omega
    · have := hNat 2 (by decide); have := hfin u hS.1; have := hfin j hS.2.1; have := hfin o hS.2.2.1; omega
    · have := hNat 3 (by decide); have := hfin u hS.1; have := hfin j hS.2.1; have := hfin l hS.2.2.2.1; omega
  rw [← CompGameDesSer.sidLayA_layEnc (ℓ := ℓ) (Pt := Pt) S sid] at hlen
  exact satG_wireTightShp_of_layEnc_le _ _ (finFits32Lay_sidLayA hS) hlen

private theorem satG_smQenc_of_qIn {S : Setup} {ℓ nIO i : ℕ} {sq : (SessG ℓ).Domain}
    (ht : (BitCodec.encode (Sum.inr ⟨i, sq⟩ : (BhG S ℓ).Domain)).length ≤ nIO) :
    SatG ℓ Pt (smQT (ℓ := ℓ) (Pt := Pt)) (wireTightShp ℓ (2 ^ 32) 0 nIO (smQT (ℓ := ℓ) (Pt := Pt)))
      (_root_.ReductionDsl.smQenc (ℓ := ℓ) (Pt := Pt) sq) :=
  satG_smQenc_of_encode_le (by
    change (true :: (BitCodec.encode i ++ BitCodec.encode sq)).length ≤ nIO at ht
    simp only [List.length_cons, List.length_append] at ht; omega)

private theorem sokPre_prefixKiStepHaltedC [Inhabited Pt] [Zero Pt] (c : TightStepCtx Pt)
    {Γ : List (Ty (atomicSig c.ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σHE : Expr c.ko Γ c.sigT} {kqE : Expr c.ko Γ (keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S)}
    (hu : u ≤ 2 * c.qTot + 2)
    (hσH : c.sp ε (.ret σHE) (c.stepShp u))
    (hkq : c.sp ε (.ret kqE)
      (wireTightShp c.ℓ (2 ^ 32) 0 c.nIO (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT c.S)))) :
    c.sp ε (prefixKiStepHaltedC c.subsC c.bOn σHE kqE)
      (prefixRespShp c.w c.ℓ c.qStart c.nIO c.capS c.S Pt, c.stepShp (u + 1)) := by
  unfold prefixKiStepHaltedC; dsimp only [TightStepCtx.subsC, prefixSubsClamped, prefixSubprogramsHalted, Expr.v0, Expr.v1]
  refine sokPre_bind (sokPre_ret_pair hσH hkq) (sokPre_bind (sokPre_kiStepHaltedClampedC c.MP c.H c.hcap8ℓ c.hcapFit c.hbOn hu
    (sokPre_ret_fst (sokPre_ret_fst (c.sv _ .zero)))
    (sokPre_ret_snd (c.sv _ .zero))) ?_)
  exact sokPre_ret_pair (sokPre_ret_fst (c.sv _ .zero))
    (sokPre_ret_pair (sokPre_ret_snd (c.sv _ .zero))
      (sokPre_mono (U₁ := (min (c.qStart + 1) u, sessHStepShp c.ℓ u Pt))
        ⟨min_le_min_left _ (Nat.le_succ u), sessHStepShp_mono (Nat.le_succ u)⟩
        (sokPre_ret_snd (sokPre_ret_fst (c.sv _ (.succ .zero))))))

private theorem sokPre_promoteSlotKC_clamped [Inhabited Pt] [Zero Pt] (c : TightStepCtx Pt)
    {Γ : List (Ty (atomicSig c.ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {kE : Expr c.ko Γ .nat} {idxOptE : Expr c.ko Γ (.opt .nat)}
    {σE : Expr c.ko Γ (drvTy c.S c.ℓ Pt)}
    (hk : c.sp ε (.ret kE) (min c.k c.nInst))
    (hidx : c.sp ε (.ret idxOptE) (prefixPauseShp c.qStart))
    (hσ : c.sp ε (.ret σE) (drvStepShp c.S c.ℓ Pt c.qStart c.nIO u)) :
    let drvS := drvStepShp c.S c.ℓ Pt c.qStart c.nIO u
    let ctxS : Shp (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) := ((2, 256), ((2, 256), (1, 256)))
    c.sp ε (c.subs0.promoteSlotKC c.nInst kE idxOptE σE)
      ((prefixPauseShp c.qStart, drvS), (ctxS, (prefixPauseShp c.qStart, drvS))) := by
  intro drvS ctxS; dsimp only [TightStepCtx.subs0, prefixSubprogramsHalted, Expr.v0]
  have hFitQ : Fits c.w c.nInst := c.H.fits_linear (by have := c.hnInstLe; omega)
  refine sokPre_bind (sokPre_ret_pair hk (sokPre_ret_pair hidx hσ)) (sokPre_ite_any
    (sokPre_of_qFree_ret (by simp only [qFree, Bool.and_self])
      fun _ _ _ => ⟨by simp only [exprFitsW]; exact ⟨trivial, hFitQ⟩, trivial⟩)
    (sokPre_promoteSlotKHaltedC c.MP c.H c.hcap8ℓ c.hcapFit c.hnInstLe c.hkMinLe
      (sokPre_ret_fst (c.sv _ .zero))
      (sokPre_ret_fst (sokPre_ret_snd (c.sv _ .zero)))
      (sokPre_ret_snd (sokPre_ret_snd (c.sv _ .zero))))
    (sokPre_ret_inl (sokPre_ret_pair (sokPre_ret_fst (sokPre_ret_snd (c.sv _ .zero)))
      (sokPre_ret_snd (sokPre_ret_snd (c.sv _ .zero))))))

private theorem fitsG_caseSum {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {a b t : Ty S} {e : Expr O Γ (.sum a b)}
    {k₁ : Comp O I (a :: Γ) t} {k₂ : Comp O I (b :: Γ) t} {ρ : Env Γ} {P : t.denote → Prop}
    (hEnv : EnvFitsW w enc ρ) (he : exprFitsW w enc e ρ)
    (h1 : ∀ x, e.eval ρ = .inl x →
      compFitsW w enc A k₁ (.cons x ρ) ∧ ∀ v ∈ gsupp I A (wireEval k₁ (.cons x ρ)), P v)
    (h2 : ∀ y, e.eval ρ = .inr y →
      compFitsW w enc A k₂ (.cons y ρ) ∧ ∀ v ∈ gsupp I A (wireEval k₂ (.cons y ρ)), P v) :
    compFitsW w enc A (.caseSum e k₁ k₂) ρ ∧
      ∀ v ∈ gsupp I A (wireEval (.caseSum e k₁ k₂) ρ), P v := by
  refine ⟨compFitsW_caseSumE hEnv he (fun x hx _ => (h1 x hx).1) (fun y hy _ => (h2 y hy).1),
    fun v hv => ?_⟩
  rcases hEv : e.eval ρ with x | y
  · exact (h1 x hEv).2 v (by simpa only [wireEval, hEv] using hv)
  · exact (h2 y hEv).2 v (by simpa only [wireEval, hEv] using hv)

private theorem fitsG_ite {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {c : Expr O Γ .bool} {k₁ k₂ : Comp O I Γ t} {ρ : Env Γ}
    {P : t.denote → Prop} (hc : exprFitsW w enc c ρ)
    (hT : c.eval ρ = true → compFitsW w enc A k₁ ρ ∧ ∀ v ∈ gsupp I A (wireEval k₁ ρ), P v)
    (hF : c.eval ρ = false → compFitsW w enc A k₂ ρ ∧ ∀ v ∈ gsupp I A (wireEval k₂ ρ), P v) :
    compFitsW w enc A (.ite c k₁ k₂) ρ ∧ ∀ v ∈ gsupp I A (wireEval (.ite c k₁ k₂) ρ), P v := by
  refine ⟨compFitsW_iteE hc (fun ht => (hT ht).1) (fun hf => (hF hf).1), fun v hv => ?_⟩
  cases hb : c.eval ρ
  · exact (hF hb).2 v (by simpa only [wireEval, hb, Bool.false_eq_true, ↓reduceIte] using hv)
  · exact (hT hb).2 v (by simpa only [wireEval, hb, ↓reduceIte] using hv)

end Helpers

/-! ## §3. `GsTight` Preservation Across `localStartHaltedClampedC` -/

section LocalStartGsTight

private abbrev E2EO (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private abbrev E2EI (ℓ : ℕ) := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ

private theorem sat_gsShpK0_of_initGs {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {gs : (gsAtomicTy ℓ Pt).denote}
    (hg1 : GhostSnapWFW 0 gs.1.1) (hg2 : GhostSnapWFW 0 gs.1.2)
    (htail : gs.2.2 = (false, ((0, 0), ((0, 0), (none, ([], ([], ([],
      ((fun _ => 0, fun _ => 0), ([], [])))))))))) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt 0) gs := by
  have mkG : ∀ g, GhostSnapWFW 0 g →
      Sat (aEnc ℓ Pt) (.base .ghostSt) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g := fun g hg =>
    let h := ghostSnapWFW_sat_2pow20 (by decide) hg
    ⟨h.1.trans (by dsimp only; omega), h.2.trans (by dsimp only; omega)⟩
  rcases gs with ⟨⟨gA, gB⟩, b2, tail⟩
  dsimp only at htail; subst htail
  exact ⟨⟨mkG gA hg1, mkG gB hg2⟩, trivial, trivial, ⟨Nat.zero_le _, Nat.zero_le _⟩,
    ⟨Nat.zero_le _, Nat.zero_le _⟩, trivial, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩,
    ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩,
    ⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨Nat.zero_le _, fun _ h => nomatch h⟩⟩

private theorem localStartHaltedClampedC_gsTight {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (c : TightStepCtx Pt) (bm : Bool) {u u' : ℕ} (hu : u ≤ u')
    {Γ : List (Ty (atomicSig c.ℓ Pt))}
    (σHE : Expr c.ko Γ c.sigT) (sidE : Expr c.ko Γ (sidT (ℓ := c.ℓ) (Pt := Pt) c.S))
    (hqfS : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) σHE = true)
    (hqfSid : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) sidE = true)
    {P : Env Γ → Prop} (hTight : ∀ ρ, P ρ → c.gsT u (σHE.eval ρ)) :
    c.psupp P (localStartHaltedClampedC c.bOn c.qStart bm σHE sidE) (fun _ y => c.gsT u' y.2) := by
  let nSpk_on := min c.bOn.q_total c.S.N_spk_tot
  let InstPost : (drvTy c.S c.ℓ Pt).denote → (drvTy c.S c.ℓ Pt).denote → Prop := fun d0 d' =>
    ∀ inst ∈ d'.2.2.2.1, inst ∈ d0.2.2.2.1 ∨
      ∀ gs ∈ inst.2.2.2.2.2, Sat (aEnc c.ℓ Pt) (gsAtomicTy c.ℓ Pt) (gsShpK c.ℓ Pt 0) gs
  have hqfPair : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) (.pair σHE sidE) = true := by
    simp only [qFree, hqfS, hqfSid, Bool.and_self]
  let τp0 : Ty (atomicSig c.ℓ Pt) := .prod c.sigT (sidT (ℓ := c.ℓ) (Pt := Pt) c.S)
  let τout : Ty (atomicSig c.ℓ Pt) := liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy c.S c.ℓ)) (.opt BV256))
  have hbind : ∀ {Γ' : List (Ty (atomicSig c.ℓ Pt))} {a b0 : Ty (atomicSig c.ℓ Pt)}
      {P' : Env Γ' → Prop} {x : Comp c.ko (e2eSessionTargetIface c.ℓ Pt) Γ' a}
      {k : Comp c.ko (e2eSessionTargetIface c.ℓ Pt) (a :: Γ') b0}
      {Ra : Env Γ' → a.denote → Prop} {R' : Env Γ' → b0.denote → Prop},
      c.psupp P' x Ra → c.psupp (fun ρ' => P' (envTl ρ') ∧ Ra (envTl ρ') (envHd ρ')) k (fun ρ' y => R' (envTl ρ') y) →
      c.psupp P' (.bind x k) R' := fun hx hk => CSuppNF.bind hx hk
  unfold localStartHaltedClampedC
  refine hbind (Γ' := Γ) (a := τp0) (Ra := fun ρ p0 => p0.1 = σHE.eval ρ) (pesupp_of_qFree hqfPair fun _ _ => rfl) ?_
  refine hbind (Γ' := τp0 :: Γ) (a := τout) (Ra := fun ρ1 rBody => InstPost (envHd ρ1).1.1 rBody.1.2) ?_ ?_
  · unfold lift1Comp wk1Comp localStartBodyClampedC
    refine hbind (Γ' := τp0 :: Γ)
      (a := liftTy (Pt := Pt) (.prod (e2eDrvStateTy c.S c.ℓ) (CryptoVerification.E2E.Costed.sidT c.S)))
      (Ra := fun ρ1 argVal => argVal.1 = (envHd ρ1).1.1)
      (pesupp_of_qFree rfl fun ρ1 _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl) ?_
    refine psupp_caseOpt_triv _ ?_ ?_
    · exact pesupp_of_qFree rfl fun ρ2 h => by rcases ρ2 with _ | ⟨_, _⟩; exact fun _ hi => Or.inl (h.2 ▸ hi)
    · refine hbind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
      refine psupp_ite_triv _ rfl ?_ ?_
      · refine hbind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
        refine hbind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
        let τ0 : Ty (e2eSig c.ℓ) := .prod (e2eDrvStateTy c.S c.ℓ) (CryptoVerification.E2E.Costed.sidT c.S)
        let τr : Ty (e2eSig c.ℓ) := .prod keyIndRT (e2eKeyIndStateTy c.ℓ c.S)
        let Γ_fin0 : List (Ty (e2eSig c.ℓ)) := [BV256, τr, τr, .prod (FinT c.S.N_id) (FinT c.S.N_recv), τ0]
        let σMidE : Expr (E2EO c.ℓ c.MP) Γ_fin0 (e2eDrvStateTy c.S c.ℓ) :=
          drvSetStE (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ .zero)))
        let argsFinE : Expr (E2EO c.ℓ c.MP) Γ_fin0
            (.prod (CryptoVerification.E2E.Costed.sidT c.S) (.prod keyIndRT (.prod keyIndRT BV256))) :=
          .pair (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
            (.pair (.fst (.var (.succ (.succ .zero)))) (.pair (.fst (.var (.succ .zero))) (.var .zero)))
        refine hbind (Γ' := liftCtx (Pt := Pt) Γ_fin0 ++ τp0 :: Γ)
          (a := liftTy (Pt := Pt) (.prod (.opt .nat) (e2eDrvStateTy c.S c.ℓ)))
          (Ra := fun ρ6 rFin0 => InstPost (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1.1 rFin0.2) ?_ ?_
        · unfold finishStartSpkC
          refine pSuppNF_renComp_liftRet_of_kESuppNF c.S c.ℓ c.w (2 ^ 17) c.hw0 c.MP c.hMPrim
            (Γ₁ := Γ_fin0) (t := .prod (.opt .nat) (e2eDrvStateTy c.S c.ℓ)) _ _ (fun _ => True)
            (fun ρs rFin0 => InstPost (ρs.get (.succ (.succ (.succ (.succ .zero))))).1 rFin0.2) ?_ fun ρ6 hp => ?_
          · refine KESuppNF.conseq
              (finishStartSpkGen_sem (S := c.S) (MP := c.MP) (cap := 2 ^ 17) (Γ := Γ_fin0)
                c.hWin (epMax := 0) (Nat.zero_le _) c.nInst c.bOn.q_total nSpk_on c.bOn.q_total
                c.bOn.q_total (.some (.bool bm)) σMidE argsFinE rfl)
              (fun _ _ => trivial) fun ρs rFin0 _ hShp => ?_
            have hInstMid : ((Computational.Proofs.E2E.Dsl.HaltedStartSessionSim.liftE2EExpr (Pt := Pt)
                σMidE).eval ρs).2.2.2.1 = (ρs.get (.succ (.succ (.succ (.succ .zero))))).1.2.2.2.1 := rfl
            rcases hShp with hEqD | ⟨x, _, hEqD, -, -, hx⟩
            · intro inst hinst; rw [hEqD, hInstMid] at hinst; exact Or.inl hinst
            · intro inst hinst; rw [hEqD, hInstMid] at hinst
              rcases List.mem_append.1 (List.mem_of_mem_take hinst) with hOld | hNew
              · exact Or.inl hOld
              · rw [List.mem_singleton] at hNew; subst hNew
                exact Or.inr fun gs hgs => let ⟨hg1, hg2, htail⟩ := hx gs hgs; sat_gsShpK0_of_initGs hg1 hg2 htail
          · rcases ρ6 with _ | ⟨ac, _ | ⟨r2, _ | ⟨r1, _ | ⟨uj', _ | ⟨argVal, ρ1⟩⟩⟩⟩⟩
            simp only [envHd_cons, envTl_cons] at hp ⊢
            refine ⟨.cons ac (.cons r2 (.cons r1 (.cons uj' (.cons argVal .nil)))), trivial,
              (fun _ v => by rcases v with _ | (_ | (_ | (_ | (_ | v)))) <;> first | rfl | exact nomatch v),
              (fun rFin0 hr => by change InstPost argVal.1 rFin0.2 at hr; rwa [hp.1.1.1.2] at hr)⟩
        · refine (pesupp_pair (pesupp_of_qFree (R := fun ρ7 x => x = envHd ρ7) rfl
              fun ρ7 _ => by rcases ρ7 with _ | ⟨_, _⟩; rfl) (fun _ _ _ _ => trivial)).conseq
            (fun _ h => h) fun ρ7 y hp ⟨hx, _⟩ => ?_
          rcases ρ7 with _ | ⟨_, _⟩; simp only [envHd_cons, envTl_cons] at hp hx ⊢; rw [hx]; exact hp.2
      · exact pesupp_of_qFree rfl fun ρ4 h => by
          rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact fun _ hi => Or.inl (h.1.2 ▸ hi)
  · refine (pesupp_pair (fun _ _ _ _ => trivial) (pesupp_pair
        (pesupp_of_qFree (Γ := τout :: τp0 :: Γ) (R := fun ρ2 d => d = (envHd ρ2).1.2) rfl
          fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl)
        (fun _ _ _ _ => trivial))).conseq (fun _ h => h) fun ρ2 y hp ⟨_, hy1, _⟩ => ?_
    rcases ρ2 with _ | ⟨rBody, _ | ⟨p0, ρ⟩⟩
    simp only [envHd_cons, envTl_cons] at hp hy1 ⊢
    obtain ⟨⟨hP, hp0⟩, hInstPost⟩ := hp
    intro inst hinst gs hgs; rw [hy1] at hinst
    rcases hInstPost inst hinst with hOld | hNew
    · rw [hp0] at hOld
      exact sat_mono (aEnc c.ℓ Pt) _ _ _ _ (gsShpK_le c.ℓ Pt (by omega)) (hTight ρ hP inst hOld gs hgs)
    · exact sat_mono (aEnc c.ℓ Pt) _ _ _ _ (gsShpK_le c.ℓ Pt (Nat.zero_le _)) (hNew gs hgs)

end LocalStartGsTight

/-! ## §4. Core 6-Phase `compFitsW` & Walker-Shape / `GsTight` Step Closers -/

section CoreClosers

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt] (c : TightStepCtx Pt)

private abbrev QEnvR (S : Setup) (ℓ w : ℕ) {Pt : Type} [BitCodec Pt] {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (t : (BhG S ℓ).Domain) : Env [σ, (Cd S ℓ Pt w).Q] :=
  .cons s (.cons ((Cd S ℓ Pt w).qenc t) .nil)

private abbrev QT (c : TightStepCtx Pt) : Ty (atomicSig c.ℓ Pt) :=
  ((keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S).sum (sidT (ℓ := c.ℓ) (Pt := Pt) c.S)).sum (.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt)))

private abbrev KiCtx (c : TightStepCtx Pt) : List (Ty (atomicSig c.ℓ Pt)) :=
  [keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S,
    .sum (keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S) (sidT (ℓ := c.ℓ) (Pt := Pt) c.S), c.sigT, QT c]

private abbrev StCtx (c : TightStepCtx Pt) : List (Ty (atomicSig c.ℓ Pt)) :=
  [sidT (ℓ := c.ℓ) (Pt := Pt) c.S,
    .sum (keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S) (sidT (ℓ := c.ℓ) (Pt := Pt) c.S), c.sigT, QT c]

private abbrev SmCtx (c : TightStepCtx Pt) : List (Ty (atomicSig c.ℓ Pt)) :=
  stepCtx c.S c.ℓ Pt [QT c]

private abbrev KiShp (c : TightStepCtx Pt) (u : ℕ) : AEnv (KiCtx c) :=
  .cons (wireTightShp c.ℓ (2 ^ 32) 0 c.nIO (keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S))
    (.cons (wireTightShp c.ℓ (2 ^ 32) 0 c.nIO (keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S),
      wireTightShp c.ℓ (2 ^ 32) 0 (2 ^ 17) (sidT (ℓ := c.ℓ) (Pt := Pt) c.S))
      (.cons (c.stepShp u) (.cons (qencTightShp c.S c.ℓ c.w c.nIO Pt) .nil)))

private abbrev StShp (c : TightStepCtx Pt) (u : ℕ) : AEnv (StCtx c) :=
  .cons (wireTightShp c.ℓ (2 ^ 32) 0 (2 ^ 17) (sidT (ℓ := c.ℓ) (Pt := Pt) c.S))
    (.cons (wireTightShp c.ℓ (2 ^ 32) 0 c.nIO (keyIndQT (ℓ := c.ℓ) (Pt := Pt) c.S),
      wireTightShp c.ℓ (2 ^ 32) 0 (2 ^ 17) (sidT (ℓ := c.ℓ) (Pt := Pt) c.S))
      (.cons (c.stepShp u) (.cons (qencTightShp c.S c.ℓ c.w c.nIO Pt) .nil)))

private abbrev SmShp (c : TightStepCtx Pt) (u : ℕ) : AEnv (SmCtx c) :=
  .cons (2 ^ (c.w - 2), wireTightShp c.ℓ (2 ^ 32) 0 c.nIO (smQT (ℓ := c.ℓ) (Pt := Pt)))
    (.cons (c.stepShp u) (.cons (qencTightShp c.S c.ℓ c.w c.nIO Pt) .nil))

private abbrev PostOutT (c : TightStepCtx Pt) : Ty (atomicSig c.ℓ Pt) :=
  .prod ((_root_.ReductionDsl.keyIndRT.sum (.opt .nat)).sum (smRT GhostStT)) c.sigT

private abbrev PreOutT (c : TightStepCtx Pt) : Ty (atomicSig c.ℓ Pt) :=
  .sum (PostOutT c) (.prod (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) (.prod (.opt .nat) c.sigT))

local notation "AE" => aEnc c.ℓ Pt
local notation "I0" => e2eSessionTargetIface c.ℓ Pt
local notation "SE0" => SE c.ℓ Pt
local notation "CF" => compFitsW c.w (SE c.ℓ Pt) (AnsPred.inl c.A)
local notation "QE" => QEnvR c.S c.ℓ c.w
local notation "PR1" => PrefixReach1 c.S c.ℓ c.nIO c.b c.qStart c.qTot
local notation "PR2" => PrefixReach2 c.S c.ℓ c.nIO c.b c.qStart c.qTot
local notation "PRP" => PrefixReachP c.S c.ℓ c.nIO c.b c.qStart c.qTot
local notation "PSem" => PrefixStateSem c.S c.ℓ c.b c.qStart
local notation "rPair" => sokPre_ret_pair
local notation "rFst" => sokPre_ret_fst
local notation "rSnd" => sokPre_ret_snd
local notation "rInl" => sokPre_ret_inl
local notation "rInr" => sokPre_ret_inr
local notation "sokP" f:arg => f c.MP c.H c.hcap8ℓ c.hcapFit
local notation "qInl" => e2eTargetGameCodecSat_qenc_inl c.S c.ℓ Pt c.w
local notation "qInr" => e2eTargetGameCodecSat_qenc_inr c.S c.ℓ Pt c.w

private theorem sat_pure4_compFitsW :
    CF (c.lp c.R0.init) (.cons () .nil) ∧
    (∀ m s (bOut : Bool), m ≤ c.qTot → PR1 m s → CF (c.lp c.R0.chDone) (.cons s (.cons bOut .nil))) ∧
    (∀ pv s (y : Bool), (∃ t₀, PRP t₀ pv s) → CF (c.lp c.R0.resume) (.cons s (.cons pv (.cons y .nil)))) ∧
    (∀ m s (bOut y : Bool), m ≤ c.qTot → PR2 m s → CF (c.lp c.R0.finish) (.cons s (.cons bOut (.cons y .nil)))) := by
  have h2q191 : 2 * c.qTot + 2 ≤ 2 ^ 191 := by
    have := c.hE191_of_le (u := 2 * c.qTot + 2) le_rfl; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sokPre_lowerPrefixOpC_ans c.hA (Γ := [.unit]) (ε := .cons () .nil)
      (U := ((), c.stepShp 0)) ?_ (ρ := .cons () .nil) ⟨trivial, trivial⟩ ⟨trivial, trivial⟩).1
    dsimp only [TightStepCtx.R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted]
    exact rPair (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩)
      (rPair ((sokP sokPre_emptyDrvStateHaltedE) (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩))
        (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, Nat.zero_le _, fun _ hm => nomatch hm⟩))
  · intro m s bOut hm hR1
    have h1 := (prefixReach1_iff c.S c.ℓ c.nIO c.b c.qStart c.qTot m s).1 hR1
    have hSatG := satG_prefixStepShp_of_reach c.hS (by omega) h1.1 h1.2.2
    refine (sokPre_lowerPrefixOpC_ans c.hA (Γ := [c.sigT, .bool])
      (ε := .cons (c.stepShp (c.qTot - m)) (.cons () .nil)) (U := ((2, 256), ((2, 256), (1, 256)))) ?_
      (ρ := .cons s (.cons bOut .nil)) ⟨valFitsW_prefixStepShp c.H (by dsimp only [TightStepCtx.qTot, prefixQTot] at *; omega) hSatG, trivial, trivial⟩
      ⟨hSatG, trivial, trivial⟩).1
    dsimp only [TightStepCtx.R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted]
    exact sokP sokPre_defaultPrefixCtxHaltedE
  · intro pv s y ⟨t₀, hRP⟩
    have h1 := (prefixReachP_iff c.S c.ℓ c.nIO c.b c.qStart c.qTot t₀ pv s).1 hRP
    have hSatG := satG_prefixStepShp_of_reach c.hS (by omega) h1.1.2 h1.2.2.2
    have hFitQ1 : Fits c.w (c.qStart + 1) := c.H.fits_linear (by omega)
    refine (sokPre_lowerPrefixOpC_ans c.hA (Γ := [c.sigT, .opt .nat, .bool])
      (ε := .cons (c.stepShp (c.qTot + 1)) (.cons (prefixPauseShp c.qStart) (.cons () .nil)))
      (U := (prefixRespShp c.w c.ℓ c.qStart c.nIO c.capS c.S Pt, c.stepShp (c.qTot + 1))) ?_
      (ρ := .cons s (.cons pv (.cons y .nil)))
      ⟨valFitsW_prefixStepShp c.H (by dsimp only [TightStepCtx.qTot, prefixQTot] at *; omega) hSatG,
        by cases pv with | none => trivial | some _ => exact lt_of_le_of_lt h1.1.1 hFitQ1, trivial, trivial⟩
      ⟨hSatG, by cases pv with | none => trivial | some _ => exact h1.1.1, trivial, trivial⟩).1
    dsimp only [TightStepCtx.R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted,
      prefixRespShp, Expr.v0, Expr.v1, Expr.v2]
    exact rPair (rInl (rInr (c.sv _ (.succ .zero))))
      (rPair ((sokP sokPre_drvSetBitHaltedE) (rFst (c.sv _ .zero)) (c.sv _ (.succ (.succ .zero)))) (rSnd (c.sv _ .zero)))
  · intro m s bOut y hm hR2
    have h1 := (prefixReach2_iff c.S c.ℓ c.nIO c.b c.qStart c.qTot m s).1 hR2
    have hSatG := satG_prefixStepShp_of_reach c.hS (by omega) h1.1 h1.2.2
    let u := c.qTot + 1 + (c.qTot - m)
    have hu : u ≤ 2 * c.qTot + 2 := by dsimp only [u]; omega
    refine (sokPre_lowerPrefixOpC_ans c.hA (Γ := [c.sigT, .bool, .bool])
      (ε := .cons (c.stepShp u) (.cons () (.cons () .nil))) (U := ()) ?_
      (ρ := .cons s (.cons bOut (.cons y .nil)))
      ⟨valFitsW_prefixStepShp c.H hu hSatG, trivial, trivial, trivial⟩ ⟨hSatG, trivial, trivial, trivial⟩).1
    dsimp only [TightStepCtx.R0, rawPrefixRed, redsHalted, prefixRedHalted, prefixSubprogramsHalted,
      Expr.v0, Expr.v1, Expr.v2]
    exact (sokP sokPre_finishPrefixHaltedClampedC) c.hbOn hu
      (rFst (c.sv _ .zero)) (c.sv _ (.succ .zero)) (c.sv _ (.succ (.succ .zero)))

private theorem sat_handle_dispatch {u : ℕ} (huBound : u ≤ 2 * c.qTot + 2)
    {s : c.sigT.denote} {t : (BhG c.S c.ℓ).Domain}
    (hShp : Sat AE _ (c.reachShp u) s) (hSem : PSem u s) (ht : (BitCodec.encode t).length ≤ c.nIO)
    {τOut : Ty (atomicSig c.ℓ Pt)} {P : τOut.denote → Prop}
    (cKi : Comp c.ko I0 (KiCtx c) τOut) (cStart : Comp c.ko I0 (StCtx c) τOut) (cSm : Comp c.ko I0 (SmCtx c) τOut)
    (hKi : ∀ ρ2, EnvFitsW c.w AE ρ2 → EnvSatG c.ℓ Pt (KiShp c u) ρ2 → c.fitsG (c.lp cKi) ρ2 P)
    (hStart : ∀ ρ2, EnvFitsW c.w AE ρ2 → EnvSatG c.ℓ Pt (StShp c u) ρ2 → c.fitsG (c.lp cStart) ρ2 P)
    (hSm : ∀ v : (Ty.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt))).denote, c.cd.qenc t = .inr v →
      EnvFitsW c.w SE0 (.cons v (.cons s (.cons (.inr v) .nil)) : Env (SmCtx c)) →
      EnvSatG c.ℓ Pt (SmShp c u) (.cons v (.cons s (.cons (.inr v) .nil)) : Env (SmCtx c)) →
      c.fitsG (c.lp cSm) (.cons v (.cons s (.cons (.inr v) .nil)) : Env (SmCtx c)) P) :
    c.fitsG (c.lp (.caseSum (.var (.succ .zero)) (.caseSum (.var .zero) cKi cStart) cSm)) (QE s t) P := by
  have hSatG := satG_prefixStepShp_of_reach c.hS (by have := c.hE191_of_le huBound; omega) hShp hSem
  have hFitsS := valFitsW_prefixStepShp c.H huBound hSatG
  have hFitsQ := valFitsW_qenc_of_qIn c.hS c.H ht
  have hSatQ := satG_qenc_of_qIn (Pt := Pt) (w := c.w) c.hS ht
  dsimp only [TightStepCtx.lp, LP]
  rw [lowerPrefixOpC_caseSum_of_qFree c.ℓ Pt c.MP c.w c.hw0 (.var (.succ .zero)) _ _ rfl,
    lowerPrefixOpC_caseSum_of_qFree c.ℓ Pt c.MP c.w c.hw0 (.var .zero) _ _ rfl]
  refine fitsG_caseSum ⟨hFitsS, hFitsQ, trivial⟩ trivial (fun x hx => ?_) (fun y hy => ?_)
  · rcases t with (kq | ctl) | ⟨idx, sq⟩
    · have hqEq := qInl (.inl kq)
      change c.cd.qenc (.inl (.inl kq)) = .inl x at hx
      rw [hqEq] at hx hFitsQ; injection hx with hx; subst hx
      refine fitsG_caseSum ⟨hFitsQ, hFitsS, hFitsQ, trivial⟩ trivial (fun x' hx' => ?_) (fun _ hy => by cases hy)
      injection hx' with hx'; subst hx'
      exact hKi _ ⟨hFitsQ, hFitsQ, hFitsS, hFitsQ, trivial⟩
        ⟨satG_keyIndQenc_of_qIn (Pt := Pt) c.hS ht, satG_keyIndQenc_of_qIn (Pt := Pt) c.hS ht, hSatG, hSatQ, trivial⟩
    · cases ctl with | startDR sid =>
      have hqEq := qInl (.inr (.startDR sid))
      change c.cd.qenc (.inl (.inr (.startDR sid))) = .inl x at hx
      rw [hqEq] at hx hFitsQ; injection hx with hx; subst hx
      refine fitsG_caseSum ⟨hFitsQ, hFitsS, hFitsQ, trivial⟩ trivial (fun _ hx' => by cases hx') (fun y' hy' => ?_)
      injection hy' with hy'; subst hy'
      exact hStart _ ⟨hFitsQ, hFitsQ, hFitsS, hFitsQ, trivial⟩
        ⟨satG_sidV_of_setupFits32 (Pt := Pt) (ℓ := c.ℓ) c.hS sid,
         satG_sidV_of_setupFits32 (Pt := Pt) (ℓ := c.ℓ) c.hS sid, hSatG, hSatQ, trivial⟩
    · change c.cd.qenc (.inr ⟨idx, sq⟩) = .inl x at hx; rw [qInr idx sq] at hx; cases hx
  · rcases t with (kq | ctl) | ⟨idx, sq⟩
    · change c.cd.qenc (.inl (.inl kq)) = .inr y at hy; rw [qInl (.inl kq)] at hy; cases hy
    · cases ctl with | startDR sid =>
      change c.cd.qenc (.inl (.inr (.startDR sid))) = .inr y at hy; rw [qInl (.inr (.startDR sid))] at hy; cases hy
    · have hqEq := qInr idx sq
      change c.cd.qenc (.inr ⟨idx, sq⟩) = .inr y at hy
      rw [hqEq] at hy; injection hy with hy; subst hy
      have hFitsV : ValFitsW c.w SE0 (.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt)))
          (min idx (2 ^ (c.w - 2)), _root_.ReductionDsl.smQenc (ℓ := c.ℓ) (Pt := Pt) sq) := by
        rw [hqEq] at hFitsQ; exact hFitsQ
      have hSatQ' : SatG c.ℓ Pt (QT c) (qencTightShp c.S c.ℓ c.w c.nIO Pt)
          (.inr (min idx (2 ^ (c.w - 2)), _root_.ReductionDsl.smQenc (ℓ := c.ℓ) (Pt := Pt) sq)) := by
        change SatG c.ℓ Pt (e2eTargetGameCodecSat c.S c.ℓ Pt c.w).Q (qencTightShp c.S c.ℓ c.w c.nIO Pt)
          ((e2eTargetGameCodec c.S c.ℓ Pt).qenc (.inr (min idx (2 ^ (c.w - 2)), sq)))
        rw [← hqEq]; exact hSatQ
      have hRes := hSm _ hqEq ⟨hFitsV, hFitsS, hFitsV, trivial⟩
        ⟨⟨Nat.min_le_right _ _, satG_smQenc_of_qIn (Pt := Pt) ht⟩, hSatG, hSatQ', trivial⟩
      dsimp only [QEnvR]
      exact (congrArg (fun q => c.fitsG (c.lp cSm)
        (.cons (min idx (2 ^ (c.w - 2)), _root_.ReductionDsl.smQenc (ℓ := c.ℓ) (Pt := Pt) sq) (.cons s (.cons q .nil))) P) hqEq).mpr hRes

section
attribute [local irreducible] wireEval gsupp compFitsW lowerPrefixOpC SOKPre haltedStepLocalSmGenC

private theorem sat_localSm_arm {u : ℕ} (huBound : u ≤ 2 * c.qTot + 2)
    {s : c.sigT.denote} {t : (BhG c.S c.ℓ).Domain}
    (hShp : Sat AE _ (c.reachShp u) s) (hSem : PSem u s) (hGs : KindGsInv c.S c.ℓ s)
    (hTight : c.gsT u s) (ht : (BitCodec.encode t).length ≤ c.nIO)
    {v : (Ty.prod .nat (smQT (ℓ := c.ℓ) (Pt := Pt))).denote} (hqEq : c.cd.qenc t = .inr v)
    (hEnv1 : EnvFitsW c.w SE0 (.cons v (.cons s (.cons (.inr v) .nil)) : Env (SmCtx c)))
    {τOut : Ty (atomicSig c.ℓ Pt)} {P : τOut.denote → Prop}
    (eRet : Expr c.ko ((.prod (smRT (ℓ := c.ℓ) (Pt := Pt) GhostStT) c.sigT) :: SmCtx c) τOut)
    (hqf : qFree (modelRawTbl c.ℓ Pt (SessG c.ℓ) c.MP) eRet = true)
    (he : ∀ x ρ', exprFitsW c.w SE0 eRet (.cons x ρ'))
    (hPost : ∀ x, Sat AE _ (c.reachShp (u + 1)) x.2 →
      P (eRet.eval (.cons x (.cons v (.cons s (.cons (.inr v) .nil)))))) :
    let cLoc := haltedStepLocalSmGenC (stOps c.ℓ c.MP) I0 rfl
      c.bOn c.qStart c.qInst c.qep (Γ := SmCtx c) .v1 (.fst .v0) (.snd .v0)
    c.fitsG (c.lp (.bind cLoc (.ret eRet))) (.cons v (.cons s (.cons (.inr v) .nil)) : Env (SmCtx c)) P := by
  intro cLoc; dsimp only [TightStepCtx.lp, LP]
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_ret_of_qFree c.ℓ Pt c.MP c.w c.hw0 _ hqf]
  exact fitsG_bind_ret_psupp hEnv1
    (haltedStepLocalSmGenC_prefix_compFitsW_tight c.MP c.hWin c.H c.hℓ c.hMPrim huBound
      (Γ' := [c.cd.Q]) _ hEnv1 hShp hSem hGs hTight ⟨t, ht, hqEq⟩)
    ⟨hShp, hSem, hGs, hTight⟩
    (haltedStepLocalSmGenC_prefixReachShp_tight c.MP c.hWin c.H c.hMPrim huBound (Γ' := [c.cd.Q]))
    (fun x _ _ => he x _) (fun x hy => hPost x hy.1)

/-- Tight Stage-1 `Rp.handlePre` step closer (0 `maxHeartbeats`). -/
private theorem sat_handlePre_tight_step {m : ℕ} (hm : m < c.qTot)
    {s : c.sigT.denote} {t : (BhG c.S c.ℓ).Domain}
    (hShp : Sat AE _ (c.reachShp (c.qTot - (m + 1))) s) (hSem : PSem (c.qTot - (m + 1)) s)
    (hGs : KindGsInv c.S c.ℓ s) (hTight : c.gsT (c.qTot - (m + 1)) s)
    (ht : (BitCodec.encode t).length ≤ c.nIO) :
    c.fitsG (c.lp c.R0.handlePre) (QE s t)
      (fun res => match res with
        | .inl rs => Sat AE _ (c.reachShp (c.qTot - m)) rs.2
        | .inr cp => Sat AE _ (c.reachShp (c.qTot + 1)) cp.2.2) := by
  let u := c.qTot - (m + 1); have hu1 : u + 1 = c.qTot - m := by omega
  have huBound : u ≤ 2 * c.qTot + 2 := by omega
  have hE191 := c.hE191_of_le huBound
  let UPre : Shp (PreOutT c) :=
    ((prefixRespShp c.w c.ℓ c.qStart c.nIO c.capS c.S Pt, c.stepShp (u + 1)),
     (((2, 256), ((2, 256), (1, 256))), (prefixPauseShp c.qStart, c.stepShp (u + 1))))
  have hOut : ∀ res, SatG c.ℓ Pt (PreOutT c) UPre res → match res with
      | .inl rs => Sat AE _ (c.reachShp (c.qTot - m)) rs.2
      | .inr cp => Sat AE _ (c.reachShp (c.qTot + 1)) cp.2.2 := by
    rintro (⟨_, _⟩ | _) hSatRes
    · exact hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
    · exact sat_mono AE _ _ _ _ (prefixReachShp_le c.S c.ℓ c.nIO (by omega))
        (sat_prefixReachShp_of_satG hE191 hSatRes.2.2)
  have hcEq : prefixHandlePreHalted c.subsC c.bOn c.qStart c.qInst c.qep (min c.k c.nInst) = c.R0.handlePre := rfl
  rw [← hcEq]; dsimp only [prefixHandlePreHalted, Expr.v0, Expr.v1, Expr.v2]
  refine sat_handle_dispatch c huBound hShp hSem ht _ _ _ ?_ ?_ ?_
  · exact fun _ hEnv2 hSatEnv2 => sokPre_lower_conj c.hA (U := UPre)
      (sokPre_bind (sokPre_prefixKiStepHaltedC c huBound (c.sv _ (.succ (.succ .zero))) (c.sv _ .zero))
        (rInl (c.sv _ .zero))) hEnv2 hSatEnv2 rfl hOut
  · refine fun _ hEnv2 hSatEnv2 => sokPre_lower_conj c.hA (U := UPre) (?_ : c.sp _ _ _) hEnv2 hSatEnv2
      (by dsimp only [TightStepCtx.subsC, prefixSubsClamped, TightStepCtx.subs0, TightStepCtx.bOn,
            TightStepCtx.nInst, onlineClampedBudget]; rfl) hOut
    refine sokPre_bind ((sokP sokPre_localStartHaltedClampedC) true c.hbOn (c.sv _ (.succ (.succ .zero))) (c.sv _ .zero))
      (sokPre_bind (sokPre_promoteSlotKC_clamped c (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨c.hFitKMin, le_rfl⟩)
          (rFst (c.sv _ .zero)) (rFst (rSnd (c.sv _ .zero)))) ?_)
    dsimp only [UPre, prefixRespShp, TightStepCtx.stepShp, prefixStepShp]
    exact sokPre_caseSum_any (c.sv _ .zero)
      (rInl (rPair (rInl (rInr (rFst (c.sv _ .zero))))
        (rPair (rSnd (c.sv _ .zero)) (rSnd (rSnd (c.sv _ (.succ (.succ .zero))))))))
      (rInr (rPair (rFst (c.sv _ .zero))
        (rPair (rFst (rSnd (c.sv _ .zero)))
          (rPair (rSnd (rSnd (c.sv _ .zero))) (rSnd (rSnd (c.sv _ (.succ (.succ .zero)))))))))
  · exact fun v hqEq hEnv1 _ => sat_localSm_arm c huBound hShp hSem hGs hTight ht hqEq hEnv1
      (.inl (.pair (.inr (.fst (.var .zero))) (.snd (.var .zero))))
      (by simp [qFree]) (fun _ _ => ⟨trivial, trivial⟩) (fun _ h => hu1 ▸ h)

/-- Tight Stage-2 `Rp.handlePost` step closer (0 `maxHeartbeats`). -/
private theorem sat_handlePost_tight_step {m : ℕ} (hm : m < c.qTot)
    {s : c.sigT.denote} {t : (BhG c.S c.ℓ).Domain}
    (hShp : Sat AE _ (c.reachShp (c.qTot + 1 + (c.qTot - (m + 1)))) s)
    (hSem : PSem (c.qTot + 1 + (c.qTot - (m + 1))) s)
    (hGs : KindGsInv c.S c.ℓ s) (hTight : c.gsT (c.qTot + 1 + (c.qTot - (m + 1))) s)
    (ht : (BitCodec.encode t).length ≤ c.nIO) :
    c.fitsG (c.lp c.R0.handlePost) (QE s t)
      (fun rs => Sat AE _ (c.reachShp (c.qTot + 1 + (c.qTot - m))) rs.2) := by
  let u := c.qTot + 1 + (c.qTot - (m + 1)); have hu1 : u + 1 = c.qTot + 1 + (c.qTot - m) := by omega
  have huBound : u ≤ 2 * c.qTot + 2 := by omega
  have hE191 := c.hE191_of_le huBound
  let UPost : Shp (PostOutT c) := (prefixRespShp c.w c.ℓ c.qStart c.nIO c.capS c.S Pt, c.stepShp (u + 1))
  have hcEq : (prefixHandlePostHalted c.subsC c.bOn c.qStart c.qInst c.qep (min c.k c.nInst) :
      Comp c.ko I0 [c.sigT, c.cd.Q] (PostOutT c)) = c.R0.handlePost := rfl
  rw [← hcEq]; dsimp only [prefixHandlePostHalted, Expr.v0, Expr.v1, Expr.v2]
  refine sat_handle_dispatch c huBound hShp hSem ht (τOut := PostOutT c) _ _ _ ?_ ?_ ?_
  · exact fun _ hEnv2 hSatEnv2 => sokPre_lower_conj c.hA (U := UPost)
      (sokPre_prefixKiStepHaltedC c huBound (c.sv _ (.succ (.succ .zero))) (c.sv _ .zero))
      hEnv2 hSatEnv2 rfl fun _ hSatRes => hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
  · refine fun _ hEnv2 hSatEnv2 => sokPre_lower_conj c.hA (U := UPost) (?_ : c.sp _ _ _) hEnv2 hSatEnv2
      (by dsimp only [TightStepCtx.subsC, prefixSubsClamped, TightStepCtx.subs0, TightStepCtx.bOn,
            onlineClampedBudget]; rfl)
      fun _ hSatRes => hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
    refine sokPre_bind ((sokP sokPre_localStartHaltedClampedC) false c.hbOn (c.sv _ (.succ (.succ .zero))) (c.sv _ .zero)) ?_
    dsimp only [UPost, prefixRespShp]
    exact rPair (rInl (rInr (rFst (c.sv _ .zero)))) (rSnd (c.sv _ .zero))
  · intro v hqEq hEnv1 hSatEnv1
    change c.fitsG (c.lp
      (.ite (.eqN (.fst .v0) (.nat (min c.k c.nInst)))
        (.bind (c.subs0.extSmStepC c.bOn c.qStart (.nat (min c.k c.nInst)) (.fst .v1) (.snd .v0))
          (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
        (.bind (c.subs0.haltedStepLocalSmC c.bOn c.qStart c.qInst c.qep .v1 (.fst .v0) (.snd .v0))
          (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))))) _ _
    dsimp only [TightStepCtx.lp, LP]
    rw [lowerPrefixOpC_ite_of_qFree c.ℓ Pt c.MP c.w c.hw0 (.eqN (.fst .v0) (.nat (min c.k c.nInst))) _ _ rfl]
    refine fitsG_ite ⟨trivial, c.hFitKMin⟩ (fun _ => ?_)
      (fun _ => sat_localSm_arm c huBound hShp hSem hGs hTight ht hqEq hEnv1
        (.pair (.inr (.fst (.var .zero))) (.snd (.var .zero)))
        (by simp [qFree]) (fun _ _ => ⟨trivial, trivial⟩) (fun _ h => hu1 ▸ h))
    refine sokPre_lower_conj c.hA (U := UPost) (?_ : c.sp _ _ _) hEnv1 hSatEnv1
      (by dsimp only [TightStepCtx.subsC, prefixSubsClamped, TightStepCtx.subs0, TightStepCtx.bOn,
            TightStepCtx.nInst, onlineClampedBudget]; rfl)
      fun _ hSatRes => hu1 ▸ sat_prefixReachShp_of_satG hE191 hSatRes.2
    refine sokPre_bind ((sokP sokPre_extSmStepHaltedC) c.hbOn c.hnInstLe c.hkMinLe
      (sokPre_of_qFree_ret rfl fun _ _ _ => ⟨c.hFitKMin, le_rfl⟩)
      (rFst (c.sv _ (.succ .zero))) (rSnd (c.sv _ .zero))) ?_
    dsimp only [UPost, prefixRespShp, TightStepCtx.stepShp, prefixStepShp, prefixSubprogramsHalted]
    exact rPair (rInr (rFst (c.sv _ .zero)))
      (rPair (sokPre_mono (drvStepShp_mono c.S c.ℓ c.qStart c.nIO Pt (Nat.le_succ u))
          (rSnd (c.sv _ .zero)))
        (sokPre_mono (U₁ := (min (c.qStart + 1) u, sessHStepShp c.ℓ u Pt))
          ⟨min_le_min_left _ (Nat.le_succ u), sessHStepShp_mono (Nat.le_succ u)⟩
          (rSnd (c.sv _ (.succ (.succ .zero))))))

end

private theorem gsupp_handle_dispatch {s : c.sigT.denote} {t : (BhG c.S c.ℓ).Domain}
    {τOut : Ty (atomicSig c.ℓ Pt)} {P : τOut.denote → Prop}
    (cKi : Comp c.ko I0 (KiCtx c) τOut) (cStart : Comp c.ko I0 (StCtx c) τOut)
    (cSm : Comp c.ko I0 (stepCtx c.S c.ℓ Pt [(e2eTargetGameCodec c.S c.ℓ Pt).Q]) τOut)
    (hKi : c.psupp (fun ρ => ρ.get (.succ (.succ .zero)) = s) cKi (fun _ => P))
    (hStart : c.psupp (fun ρ => ρ.get (.succ (.succ .zero)) = s) cStart (fun _ => P))
    (hSm : c.psupp (fun ρ => ρ.get (.succ .zero) = s) cSm (fun _ => P)) :
    ∀ v ∈ gsupp c.pOp (AnsPred.inl c.A)
      (wireEval (c.lp (.caseSum (.var (.succ .zero)) (.caseSum (.var .zero) cKi cStart) cSm)) (QE s t)), P v := by
  let q' : (e2eTargetGameCodec c.S c.ℓ Pt).Q.denote := c.cd.qenc t
  change ∀ v ∈ gsupp _ _ (wireEval _ (.cons s (.cons q' .nil))), _
  intro v hv'
  generalize hB : (AnsPred.inl c.A : AnsPred c.pOp) = B at hv'
  have hBoth : c.lp (.caseSum (.var (.succ .zero)) (.caseSum (.var .zero) cKi cStart) cSm) =
      .caseSum (.var (.succ .zero)) (.caseSum (.var .zero) (c.lp cKi) (c.lp cStart)) (c.lp cSm) :=
    (lowerPrefixOpC_caseSum_of_qFree c.ℓ Pt c.MP c.w c.hw0 (.var (.succ .zero))
      (.caseSum (.var .zero) cKi cStart) cSm rfl).trans
      (congrArg (Comp.caseSum (.var (.succ .zero)) · _)
        (lowerPrefixOpC_caseSum_of_qFree c.ℓ Pt c.MP c.w c.hw0 (.var .zero) cKi cStart rfl))
  rw [hBoth] at hv'; subst hB
  rcases q' with (q1 | q2) | q3
  · exact hKi _ rfl v hv'
  · exact hStart _ rfl v hv'
  · exact hSm _ rfl v hv'

private theorem gsTight_ki_arm {u u' : ℕ} (hu : u ≤ u') {s : c.sigT.denote}
    (hSem : PSem u s) (hCan : PrefixCanonicalInv c.S c.ℓ c.b c.qStart s) (hTight : c.gsT u s) :
    c.psupp (fun ρ => ρ.get (.succ (.succ .zero)) = s)
      (prefixKiStepHaltedC c.subsC c.bOn (Γ := KiCtx c) .v2 .v0) (fun _ y => c.gsT u' y.2) := by
  have hKiEq : prefixKiStepHaltedC c.subsC c.bOn (Γ := KiCtx c) .v2 .v0 =
      prefixKiStepHaltedC c.subs0 c.bOn .v2 .v0 := by unfold prefixKiStepHaltedC; rfl
  rw [hKiEq]
  refine psuppNF_mono
    (prefixKiStepHaltedC_prefixSem_anyA c.S c.ℓ c.MP c.w c.hw0 c.A (b := c.b) (qStart := c.qStart)
      (u := u) (u' := u') hu c.bOn .v2 .v0 rfl
      (P := fun ρ' => ρ'.get (.succ (.succ .zero)) = s)
      (fun ρ' hρ' => by dsimp only [Expr.v2, Expr.eval]; rw [hρ']; exact ⟨hSem, hCan.2.2, hCan.1⟩))
    (fun _ h => h) fun ρ hρ y hKi d hd gs hgs => ?_
  have hInstEq : y.2.1.2.2.2.1 = s.1.2.2.2.1 := by
    have h1 := hKi.1.1; dsimp only [Expr.v2, Expr.eval] at h1; rwa [hρ] at h1
  rw [hInstEq] at hd
  exact sat_mono AE _ _ _ _ (gsShpK_le c.ℓ Pt (by omega)) (hTight d hd gs hgs)

private theorem gsTight_startProm_arm {u' uPause : ℕ}
    {cStart : Comp c.ko I0 (StCtx c) (.prod (.opt .nat) c.sigT)}
    {cProm : Comp c.ko I0 (.prod (.opt .nat) c.sigT :: StCtx c)
      (.sum (.prod (.opt .nat) (drvTy c.S c.ℓ Pt))
        (.prod (prefixCtxT (ℓ := c.ℓ) (Pt := Pt)) (.prod (.opt .nat) (drvTy c.S c.ℓ Pt))))}
    {P : Env (StCtx c) → Prop} (hStart : c.psupp P cStart fun _ y => c.gsT u' y.2)
    (hProm : c.psupp (Γ := .prod (.opt .nat) c.sigT :: StCtx c)
      (fun ρ' => c.gsT u' (ρ'.get .zero).2) cProm fun ρ' y =>
      match y with
      | .inl p => c.gsT u' (p.2, (ρ'.get .zero).2.2)
      | .inr p => c.gsT uPause (p.2.2, (ρ'.get .zero).2.2)) :
    c.psupp P
      ((.bind cStart (.bind cProm (.caseSum (.var .zero)
        (.ret (.inl (.pair (.inl (.inr (.fst (.var .zero))))
          (.pair (.snd (.var .zero)) (.snd (.snd (.var (.succ (.succ .zero)))))))))
        (.ret (.inr (.pair (.fst (.var .zero))
          (.pair (.fst (.snd (.var .zero)))
            (.pair (.snd (.snd (.var .zero))) (.snd (.snd (.var (.succ (.succ .zero))))))))))))) :
        Comp c.ko I0 (StCtx c) (PreOutT c))
      fun _ v => match v with | .inl rs => c.gsT u' rs.2 | .inr cp => c.gsT uPause cp.2.2 := by
  intro ρ hρ v hv
  rw [lowerPrefixOpC_bind, lowerPrefixOpC_bind,
    lowerPrefixOpC_caseSum_of_qFree c.ℓ Pt c.MP c.w c.hw0 (.var .zero) _ _ rfl,
    lowerPrefixOpC_ret_of_qFree c.ℓ Pt c.MP c.w c.hw0 _ rfl,
    lowerPrefixOpC_ret_of_qFree c.ℓ Pt c.MP c.w c.hw0 _ rfl] at hv
  obtain ⟨yStart, hyStart, hv1⟩ := mem_gsupp_bind hv
  obtain ⟨yProm, hyProm, hv2⟩ := mem_gsupp_bind hv1
  have hP := hProm (.cons yStart ρ) (hStart ρ hρ yStart hyStart) yProm hyProm
  dsimp only [wireEval, Expr.eval, Env.get] at hv2
  rcases yProm with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rw [mem_gsupp_pure hv2] <;> exact hP

private theorem gsTight_handlePre_lower {m : ℕ} (hm : m < c.qTot)
    {s : c.sigT.denote} {t : (BhG c.S c.ℓ).Domain}
    (hShp : Sat AE _ (c.reachShp (c.qTot - (m + 1))) s) (hSem : PSem (c.qTot - (m + 1)) s)
    (hCan : PrefixCanonicalInv c.S c.ℓ c.b c.qStart s) (hTight : c.gsT (c.qTot - (m + 1)) s) :
    ∀ v ∈ gsupp c.pOp (AnsPred.inl c.A) (wireEval (c.lp c.R0.handlePre) (QE s t)),
      match v with | .inl rs => c.gsT (c.qTot - m) rs.2 | .inr cp => c.gsT (c.qTot + 1) cp.2.2 := by
  let u := c.qTot - (m + 1); have hu : u ≤ 2 * c.qTot + 2 := by omega
  have hu' : u + 1 = c.qTot - m := by omega
  have hcEq : (prefixHandlePreHalted c.subsC c.bOn c.qStart c.qInst c.qep (min c.k c.nInst) :
      Comp c.ko I0 [c.sigT, (e2eTargetGameCodec c.S c.ℓ Pt).Q] (PreOutT c)) = c.R0.handlePre := rfl
  rw [← hcEq]; dsimp only [prefixHandlePreHalted, Expr.v0, Expr.v1, Expr.v2]
  refine gsupp_handle_dispatch c (τOut := PreOutT c) _ _ _ ?_ ?_ ?_
  · exact gsTight_bind_ret (gsTight_ki_arm c (by omega) hSem hCan hTight) rfl fun _ _ _ h => h
  · dsimp only [TightStepCtx.subsC, prefixSubsClamped]
    refine gsTight_startProm_arm c
      (localStartHaltedClampedC_gsTight c true (u := u) (u' := c.qTot - m) (by omega)
        .v2 .v0 rfl rfl (P := fun ρ' => ρ'.get (.succ (.succ .zero)) = s)
        (fun ρ' hρ' => by dsimp only [Expr.v2, Expr.eval]; rw [hρ']; exact hTight)) ?_
    refine psuppNF_mono
      (promoteSlotKC_clamped_prefixSem c.S c.ℓ c.w c.hw0 c.MP c.A c.qStart c.nInst
        (.nat (min c.k c.nInst)) (.fst .v0) (.fst (.snd .v0)) rfl rfl rfl
        (P := fun (ρ' : Env (.prod (.opt .nat) c.sigT :: StCtx c)) => c.gsT (c.qTot - m) (ρ'.get .zero).2))
      (fun _ h => h) fun ρ' hTightStart yProm hPromPost => ?_
    rcases yProm with ⟨_, _⟩ | ⟨_, _, _⟩
    · intro inst hinst gs hgs
      have hInstEq := hPromPost.2.1; dsimp only [Expr.v0, Expr.eval] at hInstEq
      rw [hInstEq] at hinst; exact hTightStart inst hinst gs hgs
    · intro inst hinst gs hgs
      have hInstMem := hPromPost.2.2.2.2.2.2 inst hinst; dsimp only [Expr.v0, Expr.eval] at hInstMem
      rcases hInstMem with hOld | hNone
      · exact sat_mono AE _ _ _ _ (gsShpK_le c.ℓ Pt (by omega)) (hTightStart inst hOld gs hgs)
      · rw [hNone] at hgs; exact nomatch hgs
  · dsimp only [TightStepCtx.subsC, prefixSubsClamped]
    exact gsTight_bind_ret
      (psuppNF_mono (haltedStepLocalSmGenC_prefixReachShp_tight c.MP c.hWin c.H c.hMPrim hu
          (Γ' := [(e2eTargetGameCodec c.S c.ℓ Pt).Q]))
        (fun ρ hρ => by rw [hρ]; exact ⟨hShp, hSem, hCan.1, hTight⟩)
        (fun _ _ y hy => by rw [← hu']; exact hy.2))
      rfl fun _ _ _ h => h

private theorem gsTight_handlePost_lower {m : ℕ} (hm : m < c.qTot)
    {s : c.sigT.denote} {t : (BhG c.S c.ℓ).Domain}
    (hShp : Sat AE _ (c.reachShp (c.qTot + 1 + (c.qTot - (m + 1)))) s)
    (hSem : PSem (c.qTot + 1 + (c.qTot - (m + 1))) s)
    (hCan : PrefixCanonicalInv c.S c.ℓ c.b c.qStart s)
    (hTight : c.gsT (c.qTot + 1 + (c.qTot - (m + 1))) s) :
    ∀ v ∈ gsupp c.pOp (AnsPred.inl c.A) (wireEval (c.lp c.R0.handlePost) (QE s t)),
      c.gsT (c.qTot + 1 + (c.qTot - m)) v.2 := by
  let u := c.qTot + 1 + (c.qTot - (m + 1)); have hu : u ≤ 2 * c.qTot + 2 := by omega
  have hu' : u + 1 = c.qTot + 1 + (c.qTot - m) := by omega
  have hcEq : (prefixHandlePostHalted c.subsC c.bOn c.qStart c.qInst c.qep (min c.k c.nInst) :
      Comp c.ko I0 [c.sigT, (e2eTargetGameCodec c.S c.ℓ Pt).Q] (PostOutT c)) = c.R0.handlePost := rfl
  rw [← hcEq]; dsimp only [prefixHandlePostHalted, Expr.v0, Expr.v1, Expr.v2]
  refine gsupp_handle_dispatch c (τOut := PostOutT c) _ _ _ ?_ ?_ ?_
  · exact gsTight_ki_arm c (by omega) hSem hCan hTight
  · dsimp only [TightStepCtx.subsC, prefixSubsClamped]
    exact gsTight_bind_ret
      (localStartHaltedClampedC_gsTight c false (u := u) (u' := c.qTot + 1 + (c.qTot - m)) (by omega)
        .v2 .v0 rfl rfl (P := fun ρ' => ρ'.get (.succ (.succ .zero)) = s)
        (fun ρ' hρ' => by dsimp only [Expr.v2, Expr.eval]; rw [hρ']; exact hTight))
      rfl fun _ _ _ h => h
  · dsimp only [TightStepCtx.subsC, prefixSubsClamped]
    refine psupp_ite_triv _ rfl ?_ ?_
    · refine gsTight_bind_ret
        (extSmStepHaltedC_drvPost c.A c.bOn c.nInst (.nat (min c.k c.nInst)) (.fst .v1) (.snd .v0)
          rfl rfl rfl (P := fun ρ' => ρ'.get (.succ .zero) = s))
        rfl fun ρ hρ yExt hExt d hd gs hgs => ?_
      change d ∈ yExt.2.2.2.2.1 at hd
      have hInstEq : yExt.2.2.2.2.1 = s.1.2.2.2.1 := by
        have h1 := hExt.2.2.2.1; dsimp only [Expr.v1, Expr.eval] at h1; rwa [hρ] at h1
      rw [hInstEq] at hd
      exact sat_mono AE _ _ _ _ (gsShpK_le c.ℓ Pt (by omega)) (hTight d hd gs hgs)
    · exact gsTight_bind_ret
        (psuppNF_mono (haltedStepLocalSmGenC_prefixReachShp_tight c.MP c.hWin c.H c.hMPrim hu
            (Γ' := [(e2eTargetGameCodec c.S c.ℓ Pt).Q]))
          (fun ρ hρ => by rw [hρ]; exact ⟨hShp, hSem, hCan.1, hTight⟩)
          (fun _ _ y hy => by rw [← hu']; exact hy.2))
        rfl fun _ _ _ h => h

end CoreClosers

/-! ## §5. Unconditional Tight API (ZERO `8 * qTot + 13 ≤ 2 ^ 144` Ceiling Across All `64 ≤ w ≤ 192`) -/

section TightAPI

private theorem guardPrePost_mem_gsupp_liftPureRed2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt) (R : PfxRed2T S ℓ w Pt MP hw0)
    (A : AnsPred (PIf ℓ Pt MP w hw0)) :
    (∀ (s : R.σ.denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval (guardPurePrefixRed2 S ℓ w (liftPureRed2 MP R)).handlePre (QEnvR S ℓ w s t)) →
      (Bundle32OkProp t ∧ v ∈ gsupp (POp ℓ Pt MP w hw0) (AnsPred.inl A) (wireEval (LiftOpC ℓ Pt MP w hw0 R.handlePre) (QEnvR S ℓ w s t))) ∨
      (¬ Bundle32OkProp t ∧ v = .inl (.inl (.inl (.inl ())), s))) ∧
    (∀ (s : R.σ.denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval (guardPurePrefixRed2 S ℓ w (liftPureRed2 MP R)).handlePost (QEnvR S ℓ w s t)) →
      (Bundle32OkProp t ∧ v ∈ gsupp (POp ℓ Pt MP w hw0) (AnsPred.inl A) (wireEval (LiftOpC ℓ Pt MP w hw0 R.handlePost) (QEnvR S ℓ w s t))) ∨
      (¬ Bundle32OkProp t ∧ v = (.inl (.inl (.inl ())), s))) :=
  ⟨fun s t {_} hv => (guard_ite_mem_gsupp S ℓ w hw0 MP A _ _ s t hv).imp_left
      (fun ⟨hb, hv1⟩ => ⟨hb, gsupp_liftPureRed2_handlePre MP R A _ ▸ hv1⟩),
   fun s t {_} hv => (guard_ite_mem_gsupp S ℓ w hw0 MP A _ _ s t hv).imp_left
      (fun ⟨hb, hv1⟩ => ⟨hb, gsupp_compUnInl2_inlR MP A R.handlePost _ ▸ hv1⟩)⟩

private theorem guardPrePost_mem_gsupp_of_raw_eq {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (R0 : TwoStageCostedReduction (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (Rp' : TwoStageCostedReduction (atomicPureOps ℓ Pt) (PIf ℓ Pt MP w hw0)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (Cd S ℓ Pt w) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (hRp : Rp' = guardPurePrefixRed2 S ℓ w (liftPureRed2 MP
      (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0))))
    (A : AnsPred (PIf ℓ Pt MP w hw0)) :
    (∀ (s : Rp'.σ.denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.handlePre (QEnvR S ℓ w s t)) →
      (Bundle32OkProp t ∧
        (congrArg (fun X => (((Cd S ℓ Pt w).R.prod X.σ).sum
            ((prefixCtxT (ℓ := ℓ) (Pt := Pt)).prod (X.π.prod X.σ))).denote) hRp ▸ v) ∈
          gsupp (POp ℓ Pt MP w hw0) (AnsPred.inl A)
            (wireEval (LP ℓ Pt MP w hw0 R0.handlePre)
              (QEnvR S ℓ w (congrArg (fun X => X.σ.denote) hRp ▸ s) t))) ∨
      (¬ Bundle32OkProp t ∧ v = .inl (.inl (.inl (.inl ())), s))) ∧
    (∀ (s : Rp'.σ.denote) (t : (BhG S ℓ).Domain) {v},
      v ∈ gsupp (PIf ℓ Pt MP w hw0) A (wireEval Rp'.handlePost (QEnvR S ℓ w s t)) →
      (Bundle32OkProp t ∧
        (congrArg (fun X => ((Cd S ℓ Pt w).R.prod X.σ).denote) hRp ▸ v) ∈
          gsupp (POp ℓ Pt MP w hw0) (AnsPred.inl A)
            (wireEval (LP ℓ Pt MP w hw0 R0.handlePost)
              (QEnvR S ℓ w (congrArg (fun X => X.σ.denote) hRp ▸ s) t))) ∨
      (¬ Bundle32OkProp t ∧ v = (.inl (.inl (.inl ())), s))) := by
  subst hRp
  exact guardPrePost_mem_gsupp_liftPureRed2 S ℓ w hw0 MP
    (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0)) A

private abbrev PhasesFitsW6 {Pt : Type} [BitCodec Pt] {S : Setup} {ℓ w : ℕ}
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (nIO qTot : ℕ) (A : AnsPred I) {σ π : Ty (atomicSig ℓ Pt)}
    (R1 : ℕ → σ.denote → Prop) (RP : π.denote → σ.denote → Prop) (R2 : ℕ → σ.denote → Prop)
    (cInit : Comp O I [.unit] (.prod .unit σ))
    (cPre : Comp O I [σ, (Cd S ℓ Pt w).Q] (.sum (.prod (Cd S ℓ Pt w).R σ) (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod π σ))))
    (cCh : Comp O I [σ, .bool] (prefixCtxT (ℓ := ℓ) (Pt := Pt)))
    (cRes : Comp O I [σ, π, .bool] (.prod (Cd S ℓ Pt w).R σ))
    (cPost : Comp O I [σ, (Cd S ℓ Pt w).Q] (.prod (Cd S ℓ Pt w).R σ))
    (cFin : Comp O I [σ, .bool, .bool] .bool) : Prop :=
  compFitsW w (SE ℓ Pt) A cInit (.cons () .nil) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R1 (m + 1) s →
    compFitsW w (SE ℓ Pt) A cPre (QEnvR S ℓ w s t)) ∧
  (∀ m s (bOut : Bool), m ≤ qTot → R1 m s → compFitsW w (SE ℓ Pt) A cCh (.cons s (.cons bOut .nil))) ∧
  (∀ pv s (y : Bool), RP pv s → compFitsW w (SE ℓ Pt) A cRes (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ m t s, (BitCodec.encode t).length ≤ nIO → m < qTot → R2 (m + 1) s →
    compFitsW w (SE ℓ Pt) A cPost (QEnvR S ℓ w s t)) ∧
  (∀ m s (bOut y : Bool), m ≤ qTot → R2 m s → compFitsW w (SE ℓ Pt) A cFin (.cons s (.cons bOut (.cons y .nil))))

private theorem guarded_phases_compFitsW_of_sat_for {Pt : Type} [BitCodec Pt]
    {S : Setup} {ℓ w nIO : ℕ} {hw0 : 0 < w} {MP : ModelPrimArgs ℓ Pt}
    {A : AnsPred (PIf ℓ Pt MP w hw0)} {qTot : ℕ}
    {R1 : ℕ → (SigT S ℓ Pt).denote → Prop} {RP : Option ℕ → (SigT S ℓ Pt).denote → Prop}
    {R2 : ℕ → (SigT S ℓ Pt).denote → Prop}
    {gE : Expr (atomicPureOps ℓ Pt) [SigT S ℓ Pt, (Cd S ℓ Pt w).Q] .bool}
    {cInit cPre cPreG cCh cRes cPost cPostG cFin}
    (hgFits : ∀ (s : (SigT S ℓ Pt).denote) (t : (BhG S ℓ).Domain), (BitCodec.encode t).length ≤ nIO →
      exprFitsW w (@sEnc (atomicSig ℓ Pt) _) gE (QEnvR S ℓ w s t))
    (hPreG : cPreG = .ite gE cPre (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))))
    (hPostG : cPostG = .ite gE cPost (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hSat : PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot R1 RP R2 cInit cPre cCh cRes cPost cFin) :
    PrefixPhasesCompFitsWFor S ℓ w nIO hw0 MP A qTot R1 RP R2 cInit cPreG cCh cRes cPostG cFin := by
  subst hPreG hPostG; obtain ⟨hInit, hPre, hCh, hRes, hPost, hFin⟩ := hSat
  exact ⟨hInit, fun m t s ht hm h1 => compFitsW_iteE (hgFits s t ht) (fun _ => hPre m t s ht hm h1)
      (fun _ => compFitsW_retE ⟨trivial, trivial⟩),
    hCh, hRes, fun m t s ht hm h2 => compFitsW_iteE (hgFits s t ht) (fun _ => hPost m t s ht hm h2)
      (fun _ => compFitsW_retE ⟨trivial, trivial⟩), hFin⟩

private theorem liftPureRed2_phases_of_raw {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w nIO : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (R0 : TwoStageCostedReduction (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      (CryptoVerification.E2E.bhTargetGameSpec S ℓ (BitVec 512))
      (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (A : AnsPred (PIf ℓ Pt MP w hw0)) (qTot : ℕ)
    (R1 : ℕ → R0.σ.denote → Prop) (RP : R0.π.denote → R0.σ.denote → Prop) (R2 : ℕ → R0.σ.denote → Prop)
    (hL : PhasesFitsW6 (S := S) (ℓ := ℓ) (w := w) nIO qTot (AnsPred.inl A) R1 RP R2
      (LP ℓ Pt MP w hw0 R0.init) (LP ℓ Pt MP w hw0 R0.handlePre)
      (LP ℓ Pt MP w hw0 R0.chDone) (LP ℓ Pt MP w hw0 R0.resume)
      (LP ℓ Pt MP w hw0 R0.handlePost) (LP ℓ Pt MP w hw0 R0.finish)) :
    let R := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R0)
    PhasesFitsW6 (S := S) (ℓ := ℓ) (w := w) nIO qTot A R1 RP R2
      (liftPureRed2 MP R).init (liftPureRed2 MP R).handlePre (liftPureRed2 MP R).chDone
      (liftPureRed2 MP R).resume (liftPureRed2 MP R).handlePost (liftPureRed2 MP R).finish :=
  let lift := fun {Γ τ} {c : Comp _ _ Γ τ} {h1 h2} {ρ} h => (compFitsW_compUnInl2_inlR MP A c (h1 := h1) (h2 := h2) ρ).2 h
  ⟨lift hL.1, fun m t s ht hm h1 => lift (hL.2.1 m t s ht hm h1),
   fun m s bOut hm h1 => lift (hL.2.2.1 m s bOut hm h1),
   fun pv s y hP => lift (hL.2.2.2.1 pv s y hP),
   fun m t s ht hm h2 => lift (hL.2.2.2.2.1 m t s ht hm h2),
   fun m s bOut y hm h2 => lift (hL.2.2.2.2.2 m s bOut y hm h2)⟩

section TightReachFor
variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt] (c : TightStepCtx Pt)

local notation "J0" => PIf c.ℓ Pt c.MP c.w c.hw0
local notation "CanI" => PrefixCanonicalInv c.S c.ℓ c.b c.qStart
local notation "CanPI" => PrefixCanonicalPreInv c.S c.ℓ c.b c.qStart c.k
local notation "QE" => QEnvR c.S c.ℓ c.w

private theorem prefixReachTight_reach_ok_for
    {cInit : Comp (atomicPureOps c.ℓ Pt) J0 [.unit] (.prod .unit c.sigT)}
    {cPre : Comp (atomicPureOps c.ℓ Pt) J0 [c.sigT, c.cd.Q] (PreOutT c)}
    {cRes : Comp (atomicPureOps c.ℓ Pt) J0 [c.sigT, .opt .nat, .bool] (PostOutT c)}
    {cPost : Comp (atomicPureOps c.ℓ Pt) J0 [c.sigT, c.cd.Q] (PostOutT c)}
    (hInitInv : PrefixInitInvOKFor c.S c.ℓ c.MP c.w c.nIO c.hw0 c.b c.qStart c.qTot CanI CanPI cInit)
    (hInitEq : PrefixInitEqFor c.S c.ℓ c.MP c.w c.hw0 cInit)
    (hResInv : PrefixResumeInvOKFor c.S c.ℓ c.MP c.w c.nIO c.hw0 c.b c.qStart c.qTot CanI cRes)
    (hResExInv : PrefixResumeInvExOKFor c.S c.ℓ c.MP c.w c.nIO c.hw0 c.b c.qStart c.qTot CanI cRes)
    (hResEq : PrefixResumeEqFor c.S c.ℓ c.MP c.w c.hw0 cRes)
    (hPreSem : GuardedPreOnlySemFor c.S c.ℓ c.MP c.w c.nIO c.hw0 c.A c.b c.qStart c.qTot CanI CanPI cPre)
    (hPostSem : GuardedPostOnlySemFor c.S c.ℓ c.MP c.w c.nIO c.hw0 c.A c.b c.qStart c.qTot CanI cPost)
    (hGPre : ∀ (s : c.sigT.denote) (t : (BhG c.S c.ℓ).Domain) {v},
      v ∈ gsupp J0 c.A (wireEval cPre (QE s t)) →
      (Bundle32OkProp t ∧ v ∈ gsupp c.pOp (AnsPred.inl c.A) (wireEval (c.lp c.R0.handlePre) (QE s t))) ∨
      (¬ Bundle32OkProp t ∧ v = .inl (.inl (.inl (.inl ())), s)))
    (hGPost : ∀ (s : c.sigT.denote) (t : (BhG c.S c.ℓ).Domain) {v},
      v ∈ gsupp J0 c.A (wireEval cPost (QE s t)) →
      (Bundle32OkProp t ∧ v ∈ gsupp c.pOp (AnsPred.inl c.A) (wireEval (c.lp c.R0.handlePost) (QE s t))) ∨
      (¬ Bundle32OkProp t ∧ v = (.inl (.inl (.inl ())), s))) :
    GuardedPrefixReachTightOKFor c.S c.ℓ c.MP c.w c.nIO c.hw0 c.A c.b c.qStart c.k c.qTot cInit cPre cRes cPost ∧
      GuardedPrefixReachTightOKExFor c.S c.ℓ c.MP c.w c.nIO c.hw0 c.A c.b c.qStart c.k c.qTot cInit cPre cRes cPost := by
  let R1 := PrefixReach1Tight c.S c.ℓ c.nIO c.b c.qStart c.qTot c.k (Pt := Pt)
  let RP := PrefixReachPTight c.S c.ℓ c.nIO c.b c.qStart c.qTot (Pt := Pt)
  let R2 := PrefixReach2Tight c.S c.ℓ c.nIO c.b c.qStart c.qTot (Pt := Pt)
  let r1i := prefixReach1_iff (Pt := Pt) c.S c.ℓ c.nIO c.b c.qStart c.qTot
  let r2i := prefixReach2_iff (Pt := Pt) c.S c.ℓ c.nIO c.b c.qStart c.qTot
  have hInit : ∀ v ∈ gsupp J0 c.A (wireEval cInit (.cons () .nil)), R1 c.qTot v.2 :=
    fun v hv => ⟨hInitInv c.A v hv, fun d hd => by have hEq := hInitEq c.A v hv; subst hEq; exact nomatch hd⟩
  have hPre : ∀ m s, m < c.qTot → R1 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ c.nIO →
      ∀ v ∈ gsupp J0 c.A (wireEval cPre (QE s t)),
        Sum.elim (fun u => R1 m u.2) (fun u => RP t u.2.1 u.2.2) v := by
    intro m s hm ⟨hR1, hTight⟩ t ht v hv
    have hSemOut := hPreSem m s t hm hR1 ht v hv
    rcases hGPre s t hv with ⟨_, hv'⟩ | ⟨_, hEq⟩
    · obtain ⟨hShp, hSem⟩ := (r1i (m + 1) s).1 hR1.1
      have hSat := (sat_handlePre_tight_step c hm hShp hSem.2 hR1.2.1.1 hTight ht).2 v hv'
      have hGs := gsTight_handlePre_lower c hm hShp hSem.2 hR1.2.1 hTight v hv'
      rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
      · exact ⟨⟨(r1i m s').2 ⟨hSat, hSemOut.1⟩, hSemOut.2⟩, hGs⟩
      · refine ⟨⟨(prefixReachP_iff c.S c.ℓ c.nIO c.b c.qStart c.qTot t pv s').2 ⟨⟨?_, hSat⟩, hSemOut.1⟩, hSemOut.2⟩, hGs⟩
        cases pv with
        | none => trivial
        | some i0 => exact Nat.le_succ_of_le (Nat.le_of_lt (lt_of_lt_of_le (hSemOut.1.2.1 i0 rfl) (min_le_left _ _)))
    · subst hEq
      exact ⟨⟨(r1i m s).2 ⟨sat_mono (aEnc c.ℓ Pt) _ _ _ _ (prefixReachShp_le c.S c.ℓ c.nIO (by omega))
          ((r1i (m + 1) s).1 hR1.1).1, hSemOut.1⟩, hSemOut.2⟩, gsTight_mono (by omega) hTight⟩
  have hCh : ∀ m (s : c.sigT.denote), m ≤ c.qTot → R1 m s → R2 c.qTot s :=
    fun _ _ hm ⟨hR1, hTight⟩ => ⟨chDone_closed_reach1_to_reach2 hm hR1, gsTight_mono (by omega) hTight⟩
  have hResTight : ∀ pv s (y : Bool) v, c.gsT (c.qTot + 1) s →
      v ∈ gsupp J0 c.A (wireEval cRes (.cons s (.cons pv (.cons y .nil)))) →
      c.gsT (c.qTot + 1 + (c.qTot - c.qTot)) v.2 := fun pv s y v hTight hv d hd gs hgs => by
    have hEq := hResEq c.A s pv y v hv; subst hEq
    exact sat_mono (aEnc c.ℓ Pt) _ _ _ _ (gsShpK_le c.ℓ Pt (by omega)) (hTight d hd gs hgs)
  have hPost : ∀ m s, m < c.qTot → R2 (m + 1) s → ∀ t, (BitCodec.encode t).length ≤ c.nIO →
      ∀ v ∈ gsupp J0 c.A (wireEval cPost (QE s t)), R2 m v.2 := by
    intro m s hm ⟨hR2, hTight⟩ t ht v hv
    have hSemOut := hPostSem m s t hm hR2 ht v hv
    rcases hGPost s t hv with ⟨_, hv'⟩ | ⟨_, hEq⟩
    · obtain ⟨hShp, hSem⟩ := (r2i (m + 1) s).1 hR2.1
      exact ⟨⟨(r2i m v.2).2 ⟨(sat_handlePost_tight_step c hm hShp hSem.2 hR2.2.1 hTight ht).2 v hv', hSemOut.1⟩,
        hSemOut.2⟩, gsTight_handlePost_lower c hm hShp hSem.2 hR2.2 hTight v hv'⟩
    · subst hEq
      exact ⟨⟨(r2i m s).2 ⟨sat_mono (aEnc c.ℓ Pt) _ _ _ _ (prefixReachShp_le c.S c.ℓ c.nIO (by omega))
          ((r2i (m + 1) s).1 hR2.1).1, hSemOut.1⟩, hSemOut.2⟩, gsTight_mono (by omega) hTight⟩
  exact ⟨⟨hInit, hPre, hCh,
      fun t pv s _ _ ⟨hRP, hTight⟩ y v hv => ⟨(hResInv c.A t pv s y hRP v hv).1, hResTight pv s y v hTight hv⟩,
      hPost⟩,
    ⟨hInit, fun m s hm h1 t ht v hv => by
        have hvOut := hPre m s hm h1 t ht v hv
        rcases v with _ | _; exact hvOut; exact ⟨⟨⟨t, hvOut.1.1⟩, hvOut.1.2⟩, hvOut.2⟩,
      hCh, fun pv s ⟨hRPEx, hTight⟩ y v hv => ⟨(hResExInv c.A pv s y hRPEx v hv).1, hResTight pv s y v hTight hv⟩,
      hPost⟩⟩

end TightReachFor

section
attribute [local irreducible] wireEval gsupp compFitsW lowerPrefixOpC

/-- **Unconditional (ZERO-`h8Q`) 5-conjunct `reach_ok`** across all `64 ≤ w ≤ 192`. -/
public theorem prefixReachTight_reach_ok {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n capS : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (hA : ∀ g, PrefixLiftActiveTag g → ∀ x y, A g x y →
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) capS g x y) :
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    GuardedPrefixReachTightOK S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot ∧
      GuardedPrefixReachTightOKEx S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot :=
  let c : TightStepCtx Pt :=
    ⟨S, ℓ, MP, qep, w, n, capS, hS, hWin, b, qStart, qs, k,
      prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW, hℓ, hcap8ℓ, hcapFit, A, hA⟩
  let h144 := two_prefixQTot_add_two_le_144 S ℓ qep w n b qStart qs hWin hW
  let hqStart := qStart_le_two_pow_32_add_prefixQTot_succ b qStart qs
  let hGP := guardPrePost_mem_gsupp_of_raw_eq S ℓ w c.hw0 MP c.R0
    (haltedPurePrefixRed2Guarded S ℓ MP qep w c.hw0 b qStart c.qDR c.qInst k) rfl A
  prefixReachTight_reach_ok_for c
    (guarded_init_reach1_with_inv S ℓ MP qep w c.nIO c.hw0 b qStart c.qDR c.qInst k c.qTot
      (emptyPrefixState_canonicalInv S ℓ b qStart Pt) (emptyPrefixState_canonicalPreInv S ℓ b qStart k Pt))
    (guarded_init_gsupp_eq_empty S ℓ MP qep w c.hw0 b qStart c.qDR c.qInst k)
    (guarded_resume_reach2_and_ansPost_with_inv S ℓ MP qep w c.nIO c.hw0 b qStart c.qDR c.qInst k c.qTot
      hqStart (drvFlipPres_canonicalInv S ℓ b qStart))
    (guarded_resume_reach2_and_ansPost_with_inv_ex S ℓ MP qep w c.nIO c.hw0 b qStart c.qDR c.qInst k c.qTot
      hqStart (drvFlipPres_canonicalInv S ℓ b qStart))
    (guarded_resume_gsupp_eq_flip S ℓ MP qep w c.hw0 b qStart c.qDR c.qInst k)
    (guardedPreOnlySem_closed S ℓ MP qep w c.nIO hWin c.hMPrim b qStart c.qDR c.qInst k c.qTot
      (by dsimp only [c, TightStepCtx.qTot]; omega))
    (guardedPostOnlySem_closed S ℓ MP qep w c.nIO hWin c.hMPrim b qStart c.qDR c.qInst k c.qTot h144)
    hGP.1 hGP.2

/-- Unconditional tight 6-phase `compFitsW` on `Rp'` at `qcs.A`. -/
public theorem tight_bundle_qcs {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
    (hPtW : ∃ kPt ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = kPt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n)))
      (sessionIOBound ℓ qep n))
    (hℓ : ℓ < 10 ^ 6) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := prefixQTot b qStart qs
    HaltedPurePrefixRed2GuardedPhasesCompFitsW S ℓ MP qep w nIO (hwPos hWin) qcs.A
      b qStart qDR qInst k qTot
      (PrefixReach1Tight S ℓ nIO b qStart qTot k)
      (PrefixReachPTightEx S ℓ nIO b qStart qTot)
      (PrefixReach2Tight S ℓ nIO b qStart qTot) := by
  let H := prefixHeadroom_of_hyps S ℓ qep w n hS hWin b qStart qs hPtW hW
  let c : TightStepCtx Pt :=
    ⟨S, ℓ, MP, qep, w, n, sessionIOBound ℓ qep n, hS, hWin, b, qStart, qs, k, H, hℓ, H.cap8ℓ, H.hnIO_fit,
      prefixLiftAnsPred ℓ Pt MP w (hwPos hWin) (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n), fun _ _ _ _ h => h⟩
  let R1 := PrefixReach1Tight S ℓ c.nIO b qStart c.qTot k (Pt := Pt)
  let RP := PrefixReachPTightEx S ℓ c.nIO b qStart c.qTot (Pt := Pt)
  let R2 := PrefixReach2Tight S ℓ c.nIO b qStart c.qTot (Pt := Pt)
  obtain ⟨hInit, hCh, hRes, hFin⟩ := sat_pure4_compFitsW c
  have hIO512 : 512 ≤ c.nIO := by dsimp only [c, TightStepCtx.nIO]; have := H.hnIO_18; omega
  have h16 : 16 * w * (c.nIO + 3) < 2 ^ w := by
    dsimp only [c, TightStepCtx.nIO]; exact H.fits_opIo (io := sessionIOBound ℓ qep n + 2) (by omega)
  have hSat :
      let Rs := haltedPurePrefixRed2Sat S ℓ MP qep w c.hw0 b qStart c.qDR c.qInst k
      PrefixPhasesCompFitsWFor S ℓ w c.nIO c.hw0 MP c.A c.qTot R1 RP R2
        Rs.init Rs.handlePre Rs.chDone Rs.resume Rs.handlePost Rs.finish :=
    liftPureRed2_phases_of_raw S ℓ w c.nIO c.hw0 MP c.R0 c.A c.qTot R1 RP R2
      ⟨hInit,
       fun m t s ht hm ⟨hR1, hTight⟩ => by
         obtain ⟨hShp, hSem⟩ := (prefixReach1_iff S ℓ c.nIO b qStart c.qTot (m + 1) s).1 hR1.1
         exact (sat_handlePre_tight_step c hm hShp hSem.2 hR1.2.1.1 hTight ht).1,
       fun m s bOut hm ⟨hR1, _⟩ => hCh m s bOut hm hR1.1,
       fun pv s y ⟨hRP, _⟩ => hRes pv s y hRP.1,
       fun m t s ht hm ⟨hR2, hTight⟩ => by
         obtain ⟨hShp, hSem⟩ := (prefixReach2_iff S ℓ c.nIO b qStart c.qTot (m + 1) s).1 hR2.1
         exact (sat_handlePost_tight_step c hm hShp hSem.2 hR2.2.1 hTight ht).1,
       fun m s bOut y hm ⟨hR2, _⟩ => hFin m s bOut y hm hR2.1⟩
  change HaltedPurePrefixRed2GuardedPhasesCompFitsW S ℓ MP qep w c.nIO c.hw0 c.A
    b qStart c.qDR c.qInst k c.qTot R1 RP R2
  dsimp only [HaltedPurePrefixRed2GuardedPhasesCompFitsW, haltedPurePrefixRed2Guarded, guardPurePrefixRed2]
  exact guarded_phases_compFitsW_of_sat_for (gE := qEncBundle32OkPureE S ℓ Pt)
    (fun s t ht => qEncBundle32OkPureE_exprFitsW S hS ℓ w c.nIO hWin.1 hIO512 h16 s t ht) rfl rfl hSat

end

end TightAPI

end ClosePart

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDClose
