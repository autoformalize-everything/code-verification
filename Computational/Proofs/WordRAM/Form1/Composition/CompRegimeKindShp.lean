/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Session.SpkSessOKLib  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux
import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl
import Computational.Proofs.E2E.Dsl.LocalSessionStepAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlinePlainOps
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrReceiveClosed
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.RouterMacroCerts
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Unified Halted-Kind Step Shape Regime (`CompRegimeKindShp`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates all 12
`HaltedKindStepShp*` modules (`StepShp`, `Ch`, `Cr`, `Dl`, `Fin`, `Glue`, `Ij`, `Inl`, `RecvTail`,
`Tr`, `TrGs`, `TrSh`) into a single parameterized shape-preservation functor:
1. Unified arm-shape schema, monotonicity, BitVec/Bytes bounds, & `KESuppNF.pair_reassoc` (§1);
2. Shared `e2eEpMgmtE` / `e2eRecordE` / `e2eAcceptE` & tracker deliver-tail shapes (§2);
3. Receive-tail arms (`dlArmShp`, `ijArmShp`, `crArmShp`, `recvTailShp_full`) via unified
   `runCore6_ksupp` (§3);
4. Shared send-stage & tracker arms (`finishHaltedSendBody_shShp`, `trArmShp`, `chArmShp`) (§4);
5. Pre-side glue, `inlRetE_sat`, and `finRetE_shp` (§5).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.SignalPqxdh (QueryBudget Setup)
open _root_.CryptoGames.LibsignalSession (Crypto GhostState PublicKey)
open _root_.CryptoGames.SM (leN maxAccGet maxAccSet maxN maxOptE pGet pSet posEpoch posIdx posTy
  sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (e2eOps e2eSig)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Iface Ops PlainT Sig Ty U32 U64
  Var atomicE2EOps atomicSig e2eKeyIndTargetIface smRT)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC drDlArmC drIjArmC)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eCompContainsE e2eDeleteE e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch
  e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin
  e2eInTransitE e2eLeakE e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecTy e2eRecordE
  e2eSafeChE recvResultRejE smRCorrE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (atomicListGetOptE atomicListSetE
  liftE2ECoinComp liftE2EExpr)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (HaltedDrStepOps)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftC appLiftE appLiftE_eval gsAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimDispatch (chArgAtomicTy finishLocalSmE2EE
  finishLocalSmInTy prepLocalSmCtxTy prepLocalSmE2EE prepLocalSmInTy trArgAtomicTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimRecvSteps (crCoreUnlifted dlCoreUnlifted
  dummyR1E dummyR2E dummyR3E dummySmQE e2eDlArgT e2eR1T e2eR2T e2eR3T e2eTTop haltedDrCrArmC
  haltedDrDlArmC haltedDrIjArmC haltedDrRecvTailC ijCoreUnlifted runLiftedCrCore runLiftedIjCore
  smRecvTailTy wk5Ren wk6Ren)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimSteps (finishHaltedSendBodyC haltedDrChArmC
  haltedDrTrArmC sendJoinedTy)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimStepsAux (drChSendStageC drSendStageCallC
  drTrSendStageC e2eChInTy e2eCoinsBadT e2eSendCallInTy e2eSendStageOutTy e2eTrInTy)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (kemOnDeliverPostAtomicE
  prependHonestWireAtomicE stepKemFailSendAtomicC)
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (drvTy sessHTy)
open Computational.Proofs.E2E.Dsl.LocalSessionStepAux (listSetE setInstMetaAcceptE)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eInstMetaTy e2eModelInstTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (orE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy
  liftTy_denote_eq liftVal liftVal_heq liftVar renComp wk1Comp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailTrackDslBase (e2eEmbed honestWireEntryT
  initKemFailSessionTrackE initKemFailTrackE initV1BraidStE kemCoinsT kemOnDeliverPostE
  kemSentEntryT kemTrackT prependHonestWireE stepKemFailDeliverE stepKemFailSendC
  stepKemFailSendPairC stepPostKemSendE trCandIsSomeE trE_c trE_cand trE_e trE_sendCtr
  trE_sentB trE_st trMk)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp Shp.Le le_refl sat_mono)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (DrReceiveSemNF drOO
  env_get_succ env_get_zero eval_lift_letE_pair keCaseOptT kePairL kePairR ksBindT ksCaseOptT
  ksIteT ksRetNone qFree_lift_noOp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (GsWFW ShTrackWF
  keCaseSumT recv_reachNF runCore5_ksupp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (drSend_wire)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindDrSimSOKD (ghostSnapWFW_sat_ghostSt)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (DrSendWireHyp
  TrV1OK drSendStageCall_wire)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (bytes_len_le_of_sat
  v1_len_le_of_cap20)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF KSuppNF
  KSuppNF.and KSuppNF.bind KSuppNF.conseq KSuppNF.true_post env_eta_cons)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.tabledOp_ans)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.caseOpt
  KESuppNF.pair KSuppNF.caseOpt KSuppNF.ite KSuppNF.ret)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF.letE
  KESuppNF.none KESuppNF.of_qFree KESuppNF.snd eval_mem_supp_of_qFree mem_supp_of_qFree)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KSuppNF.appLiftC
  liftE2ECoinComp_wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KSuppNF.renComp
  KSuppNF.wk1Comp)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (appLiftPrep_inr_mem
  listGetOptE_eval_mem)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindDrSem (KindReachSem
  kindDrvShpK kindReachShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase (lowerKindE
  lowerKindE_pair_nq)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (kindSessHShp
  kindSessHShp_le kindUniformShp kindUniformShp_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (StepArmPre armCtx
  finRetE inlRetE nInstOf prepE stOps stepCtx stepOutT stepArmPre_cons topE trackE trkCtx)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface hwPos)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons
  wireEval_renameM)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (sat_u64)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length ofCapAndNat)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

/-! ## §1. Shapes, Monotonicity, BitVec/Bytes Helpers, & `KESuppNF.pair_reassoc` -/

@[expose] def gsShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (gsAtomicTy ℓ Pt) :=
  kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) k (k + 2 ^ 32) _

@[expose] def trShpK (ℓ : ℕ) (Pt : Type) (k : ℕ) : Shp (kemTrackT ℓ Pt) :=
  kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) _

abbrev KemTailTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (.list (kemSentEntryT ℓ Pt))
    (.prod (.prod (.tbl .nat) (.tbl .nat))
      (.opt (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))))

@[expose] def KemTailShp (ℓ k : ℕ) {Pt : Type} [BitCodec Pt] (tr : (kemTrackT ℓ Pt).denote) :
    Prop :=
  Sat (aEnc ℓ Pt) (KemTailTy ℓ Pt)
    (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) k (k + 2 ^ 32) (KemTailTy ℓ Pt))
    tr.2.2.2

@[expose] def ArmShpIn (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (gs : (gsAtomicTy ℓ Pt).denote) (sh : (sessHTy ℓ Pt).denote) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs ∧ GsWFW k gs) ∧
    (Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh ∧ ShTrackWF ℓ sh)

@[expose] def ArmShpIn3 (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (K u k_sh : ℕ)
    (gs : (gsAtomicTy ℓ Pt).denote) (sh : (sessHTy ℓ Pt).denote) : Prop :=
  (Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) gs ∧ GsWFW u gs) ∧
    (Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k_sh) sh ∧ ShTrackWF ℓ sh)

@[expose] def ArmShpPost (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (y : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)))
      (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt))).denote) : Prop :=
  (GsWFW (k + 1) y.2.1 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2.1) ∧
    (ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) y.2.2)

theorem gsWFW_sat_ghostSt {ℓ k : ℕ} {Pt : Type} [BitCodec Pt] (hk : k ≤ 2 ^ 144)
    {g : GhostState Bytes} (hg : GhostSnapWFW k g) :
    Sat (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g :=
  sat_mono (aEnc ℓ Pt) (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 20, 2 ^ 25)
    (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) g ⟨by dsimp; omega, by dsimp; omega⟩
    (ghostSnapWFW_sat_ghostSt hk hg)

section BasicSat
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

theorem sat_gsShpK_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {gs : (gsAtomicTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k₁) gs) : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k₂) gs :=
  sat_mono (aEnc ℓ Pt) _ _ _ gs
    (kindUniformShp_le le_rfl le_rfl hk (Nat.add_le_add_right hk (2 ^ 32)) _) h

theorem sat_kindSessHShp_succ {k : ℕ} {sh : (sessHTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh) :
    Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) sh :=
  sat_mono (aEnc ℓ Pt) _ _ _ sh (kindSessHShp_le ℓ (Nat.le_succ k)) h

theorem kemTailShp_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {tr : (kemTrackT ℓ Pt).denote}
    (h : KemTailShp ℓ k₁ tr) : KemTailShp ℓ k₂ tr :=
  sat_mono (aEnc ℓ Pt) (KemTailTy ℓ Pt) _ _ tr.2.2.2
    (kindUniformShp_le le_rfl le_rfl hk (Nat.add_le_add_right hk (2 ^ 32)) _) h

private theorem sat_u32_kem (x : BitVec 32) : Sat (aEnc ℓ Pt) (U32 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega, by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_u64_kem (x : BitVec 64) : Sat (aEnc ℓ Pt) (U64 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega, by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_bv256_kem (x : BitVec 256) : Sat (aEnc ℓ Pt) (BV256 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 1 ≤ 2 * ℓ + 130000; omega, by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem sat_bv512_kem (x : BitVec 512) : Sat (aEnc ℓ Pt) (BV512 (ℓ := ℓ) (Pt := Pt)) (2 * ℓ + 130000, 18 * ℓ + 2 ^ 21) x :=
  ⟨by show 2 ≤ 2 * ℓ + 130000; omega, by change (BitCodec.encode x).length ≤ 18 * ℓ + 2 ^ 21; rw [encode_bv_length]; omega⟩

private theorem blocks_le_self (n : ℕ) (w : ℕ+) : (n + (w : ℕ) - 1) / (w : ℕ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Nat.div_eq_of_lt (by have := w.pos; omega)).le
  · obtain ⟨a, ha⟩ : ∃ a, (w : ℕ) = a + 1 := ⟨(w : ℕ) - 1, by have := w.pos; omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    rw [ha]; apply Nat.div_le_of_le_mul
    have : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
    omega

private theorem sat_bytes_gen {w' : ℕ+} {sz bt : ℕ}
    (x : (B (ℓ := ℓ) (Pt := Pt) w').denote) (hsz : x.length ≤ sz) (hbt : 9 * x.length + 1 ≤ bt) :
    Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) w') (sz, bt) x :=
  ⟨(blocks_le_self x.length w').trans hsz,
   by show (aEnc ℓ Pt (.bytes w') x).length ≤ bt; rw [aEnc_bytes_length]; exact hbt⟩

private theorem sat_bytes32_kem {m b : ℕ} (bs : Bytes) (h : bs.length ≤ m)
    (hm : (m + 31) / 32 ≤ 2 * ℓ + 130000) (hb : 9 * m + 1 ≤ b) :
    Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) 32) (2 * ℓ + 130000, b) bs :=
  ⟨by show (bs.length + 32 - 1) / 32 ≤ 2 * ℓ + 130000; omega,
   by show (aEnc ℓ Pt (.bytes 32) bs).length ≤ b; rw [aEnc_bytes_length]; omega⟩

private theorem sat_coins_kem {L N : ℕ} (c : (kemCoinsT ℓ Pt).denote) :
    Sat (aEnc ℓ Pt) (kemCoinsT ℓ Pt) (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) L N _) c := by
  rcases c with _ | s | ⟨s, r⟩
  · exact trivial
  · exact sat_bv512_kem s
  · exact ⟨sat_bv512_kem s, sat_bv256_kem r⟩

private theorem sat_cand_kem {L N : ℕ}
    (cd : (Ty.opt (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))).denote) :
    Sat (aEnc ℓ Pt) (.opt (.prod BV512 BV256))
      (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) L N _) cd := by
  rcases cd with _ | ⟨s, r⟩
  · exact trivial
  · exact ⟨sat_bv512_kem s, sat_bv256_kem r⟩

theorem sat_kindSessHShp_of_tail_and_wf {k : ℕ} {tr : (kemTrackT ℓ Pt).denote}
    {hwL : List (honestWireEntryT ℓ Pt).denote}
    (htail : KemTailShp ℓ (k + 1) tr) (hhwLen : hwL.length ≤ k + 1) (hwf : ShTrackWF ℓ (tr, hwL)) :
    Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) (tr, hwL) :=
  ⟨⟨sat_u64_kem tr.1, sat_coins_kem tr.2.1,
    ⟨sat_bytes32_kem tr.2.2.1.1 hwf.1.1 (by omega) (by omega),
     sat_bytes32_kem tr.2.2.1.2 hwf.1.2 (by omega) (by omega)⟩, htail⟩,
   ⟨hhwLen, fun e he => ⟨sat_bytes32_kem e.1 (hwf.2 e he) (by omega) le_rfl, trivial⟩⟩⟩

omit [BitCodec Pt] in
private theorem encode_plain_len (x : List.Vector (BitVec 8) ℓ) :
    (BitCodec.encode x).length = 8 * ℓ := by
  obtain ⟨l, hl⟩ := x
  change (List.flatMap BitCodec.encode l).length = 8 * ℓ
  rw [List.length_flatMap]
  have hb : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := fun _ => by simp [BitCodec.encode]
  simp only [hb, List.map_const', List.sum_replicate, hl, smul_eq_mul]; omega

private theorem sat_plain_gs (m : (PlainT (ℓ := ℓ) (Pt := Pt)).denote) :
    Sat (aEnc ℓ Pt) PlainT (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) m :=
  ⟨by show ℓ / 32 + 1 ≤ 2 * ℓ + 2 ^ 21; omega,
   by show (BitCodec.encode (α := List.Vector (BitVec 8) ℓ) m).length ≤ 18 * ℓ + 2 ^ 25
      rw [encode_plain_len]; omega⟩

private theorem sat_wire_gs (x : (B (ℓ := ℓ) (Pt := Pt) 32).denote) (h : x.length ≤ 2 * ℓ + 130000) :
    Sat (aEnc ℓ Pt) (B (ℓ := ℓ) (Pt := Pt) 32) (2 * ℓ + 2 ^ 21, 18 * ℓ + 2 ^ 25) x :=
  ⟨by show (x.length + 32 - 1) / 32 ≤ 2 * ℓ + 2 ^ 21; omega,
   by show (aEnc ℓ Pt (.bytes 32) x).length ≤ 18 * ℓ + 2 ^ 25; rw [aEnc_bytes_length]; omega⟩

end BasicSat

section ArmStmts
variable (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (MP : ModelPrimArgs ℓ Pt) (w : ℕ)
  (hWin : RAMWordWindow w) (cap : ℕ)

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KA" => compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap

/-- Unified arm shape-preservation schema parameterized by `k`, argument type, and arm compiler. -/
abbrev ArmShpFor (k : ℕ) (argT : Ty (atomicSig ℓ Pt))
    (mkC : ∀ {Γ : List (Ty (atomicSig ℓ Pt))},
      Expr KO Γ (gsAtomicTy ℓ Pt) → Expr KO Γ (sessHTy ℓ Pt) → Expr KO Γ argT →
      Comp KO (e2eKeyIndTargetIface S ℓ Pt) Γ (stepOutT ℓ Pt)) : Prop :=
  cap ≤ 2 ^ 17 → k + 1 ≤ 2 ^ 144 →
  ∀ (Γ : List (Ty (atomicSig ℓ Pt))) (P : Env Γ → Prop)
    (gsE : Expr KO Γ (gsAtomicTy ℓ Pt)) (shE : Expr KO Γ (sessHTy ℓ Pt)) (argE : Expr KO Γ argT),
    KESuppNF S ℓ MP w (hwPos hWin) KA P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2) →
    KSuppNF S ℓ MP w (hwPos hWin) KA P (mkC gsE shE argE) (fun _ y => ArmShpPost ℓ k y)

@[expose] def TrArmShp : Prop :=
  ∀ k q qep, ArmShpFor S ℓ Pt MP w hWin cap k (trArgAtomicTy ℓ Pt)
    (fun gsE shE argE => haltedDrTrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)

@[expose] def ChArmShp : Prop :=
  ∀ k q qep, ArmShpFor S ℓ Pt MP w hWin cap k (chArgAtomicTy ℓ Pt)
    (fun gsE shE argE => haltedDrChArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q (2 + 1) qep gsE shE argE)

@[expose] def DlArmShp : Prop :=
  ∀ k q, ArmShpFor S ℓ Pt MP w hWin cap k (.prod .bool (B 32))
    (fun gsE shE argE => haltedDrDlArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)

@[expose] def IjArmShp : Prop :=
  ∀ k q qep, ArmShpFor S ℓ Pt MP w hWin cap k (.prod .bool (B 32))
    (fun gsE shE argE => haltedDrIjArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE argE)

@[expose] def CrArmShp : Prop :=
  ∀ k q, ArmShpFor S ℓ Pt MP w hWin cap k .bool
    (fun gsE shE argE => haltedDrCrArmC (e2eKeyIndTargetIface S ℓ Pt) rfl q gsE shE argE)

@[expose] def RecvTailShp : Prop :=
  ∀ k q qep, ArmShpFor S ℓ Pt MP w hWin cap k (smRecvTailTy ℓ Pt)
    (fun gsE shE tailE => haltedDrRecvTailC (e2eKeyIndTargetIface S ℓ Pt) rfl q qep gsE shE tailE)

end ArmStmts

theorem recvTailShp_of_arms {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hWin : RAMWordWindow w} {cap : ℕ}
    (hDl : DlArmShp S ℓ Pt MP w hWin cap) (hIj : IjArmShp S ℓ Pt MP w hWin cap)
    (hCr : CrArmShp S ℓ Pt MP w hWin cap) :
    RecvTailShp S ℓ Pt MP w hWin cap := by
  intro k q qep hcap hk Γ P gsE shE tailE hin
  unfold haltedDrRecvTailC
  refine KSuppNF.bind (KESuppNF.pair hin (fun _ _ _ _ => trivial)
    (R := fun _ (x : (Ty.prod (.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)) (smRecvTailTy ℓ Pt)).denote) =>
      ArmShpIn ℓ k x.1.1 x.1.2) fun _ _ _ _ h _ => h) ?_
  refine KSuppNF.caseSum_pure (.snd .v0) (by simp [ExprOps, Expr.v0])
    (hDl k q hcap hk _ _ _ _ _ (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ _), ⟨⟨_, hx⟩, _⟩ => hx)) ?_
  exact KSuppNF.caseSum_pure .v0 (by simp [ExprOps, Expr.v0])
    (hIj k q qep hcap hk _ _ _ _ _ (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx))
    (hCr k q hcap hk _ _ _ _ _ (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => hx))

section PairReassoc
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "AT" => Ty (atomicSig ℓ Pt)
local notation "KES" => KESuppNF S ℓ MP w hw A

private theorem mem_gsupp_bind_of_mem {S₀ : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}
    {A₀ : AnsPred I} {α β : Type} {oa : OracleComp (unifSpec + wireSpec I) α}
    {f : α → OracleComp (unifSpec + wireSpec I) β} {x : α} {y : β}
    (hx : x ∈ gsupp I A₀ oa) (hy : y ∈ gsupp I A₀ (f x)) : y ∈ gsupp I A₀ (oa >>= f) := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_bind, OptionT.run_bind, Option.elimM] at hx hy ⊢
  exact (mem_support_bind_iff _ _ _).2 ⟨some x, hx, hy⟩

private theorem mem_supp_pair_iff {Γ : List AT} {a b : AT} (ea : Expr KO Γ a) (eb : Expr KO Γ b)
    (ρ : Env Γ) (z : (Ty.prod a b).denote) :
    z ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw (.pair ea eb)) ρ) ↔
      z.1 ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw ea) ρ) ∧
      z.2 ∈ gsupp (compKindIface S ℓ Pt MP w hw) A (wireEval (lowerKindE S ℓ MP w hw eb) ρ) := by
  by_cases hq : qFree (modelRawTbl ℓ Pt (SignalPqxdh.keyIndSpec S) MP) (.pair ea eb) = true
  · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hq
    refine ⟨fun hz => by
      rw [mem_supp_of_qFree hq hz]
      exact ⟨eval_mem_supp_of_qFree hqa ρ, eval_mem_supp_of_qFree hqb ρ⟩, fun ⟨h1, h2⟩ => by
      obtain ⟨za, zb⟩ := z; dsimp only at h1 h2
      rw [mem_supp_of_qFree hqa h1, mem_supp_of_qFree hqb h2]
      exact eval_mem_supp_of_qFree hq ρ⟩
  · rw [lowerKindE_pair_nq S ℓ MP w hw ea eb (Bool.eq_false_iff.2 hq)]
    have hwk : ∀ (xa : a.denote), wireEval (lowerKindE S ℓ MP w hw eb).wk1 (.cons xa ρ) =
        wireEval (lowerKindE S ℓ MP w hw eb) ρ := fun xa =>
      wireEval_renameM (lowerKindE S ℓ MP w hw eb) (fun ⦃_⦄ v => .succ v) ρ (.cons xa ρ)
        fun _ _ => rfl
    refine ⟨fun hz => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · obtain ⟨xa, hxa, hrest⟩ := mem_gsupp_bind hz
      obtain ⟨xb, hxb, hret⟩ := mem_gsupp_bind hrest
      rw [hwk xa] at hxb
      have heq := eq_of_mem_gsupp_retW A hret
      simp only [Expr.eval, Env.get] at heq
      exact heq ▸ ⟨hxa, hxb⟩
    · obtain ⟨za, zb⟩ := z; dsimp only at h1 h2
      refine mem_gsupp_bind_of_mem h1 (mem_gsupp_bind_of_mem (by rw [hwk za]; exact h2) ?_)
      simp [wireEval, gsupp, Expr.eval]

theorem KESuppNF.pair_reassoc {Γ : List AT} {a b c : AT} {P : Env Γ → Prop}
    {ea : Expr KO Γ a} {eb : Expr KO Γ b} (ec : Expr KO Γ c)
    {R : Env Γ → (Ty.prod a b).denote → Prop} (hab : KES P (.pair ea eb) R) :
    KES P (.pair ea (.pair eb ec)) (fun ρ z => R ρ (z.1, z.2.1)) := by
  intro ρ hP z hz
  obtain ⟨hza, hzbc⟩ := (mem_supp_pair_iff ea (.pair eb ec) ρ z).1 hz
  obtain ⟨hzb, -⟩ := (mem_supp_pair_iff eb ec ρ z.2).1 hzbc
  exact hab ρ hP (z.1, z.2.1) ((mem_supp_pair_iff ea eb ρ (z.1, z.2.1)).2 ⟨hza, hzb⟩)

private theorem pair_armShpIn_reassoc {k : ℕ} {Γ : List AT} {c : AT} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)} (argE : Expr KO Γ c)
    (hin : KES P (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2)) :
    KES P (.pair gsE (.pair shE argE)) (fun _ z => ArmShpIn ℓ k z.1 z.2.1) :=
  KESuppNF.pair_reassoc argE hin

end PairReassoc

/-! ## §2. Shared Bookkeeping (`e2eEpMgmtE`, `e2eRecordE`, `e2eAcceptE`) & Tracker Deliver Tail -/

/-- Shape of the intermediate game state `s1` produced by `e2eEpMgmtE` from a `gsShpK ℓ Pt k`
input. -/
@[expose] def EpMgmtShp (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (s1 : (gsAtomicTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) s1 ∧
    (s1.2.2.2.2.1.1 ≤ k + 2 ^ 32 ∧ s1.2.2.2.2.1.2 ≤ k + 2 ^ 32) ∧
    s1.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.1.length ≤ k ∧
    s1.2.2.2.2.2.2.2.2.1.length ≤ k

section Bookkeeping
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt]

private theorem satU_gs_mono {t : Ty (atomicSig ℓ Pt)} {v : t.denote} {L L' N N' : ℕ}
    (hL : L ≤ L') (hN : N ≤ N')
    (h : Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L N t) v) :
    Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 2 ^ 21) (18 * ℓ + 2 ^ 25) L' N' t) v :=
  sat_mono (aEnc ℓ Pt) t _ _ v (kindUniformShp_le le_rfl le_rfl hL hN t) h

private theorem cap_le_succ {x k C : ℕ} (h : x ≤ k + C) : x ≤ k + 1 + C := by omega
private theorem cap_succ_le_succ {x k C : ℕ} (h : x ≤ k + C) : x + 1 ≤ k + 1 + C := by omega

theorem sat_e2eEpMgmtE {MP : ModelPrimArgs ℓ Pt} {k : ℕ} (Δ qep : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (pE badE : Expr (drOO ℓ MP) Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    {sOut : (gsAtomicTy ℓ Pt).denote}
    (heval : (liftE2EExpr (Pt := Pt) (e2eEpMgmtE Δ qep sE pE badE)).eval ρ = some sOut) :
    EpMgmtShp ℓ k sOut := by
  unfold e2eEpMgmtE at heval
  simp only [sendsInE, pGet, pSet, e2eLeakE, maxOptE, maxN, leN, e2eGsMk, e2eGsSt, e2eGsB,
    e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
    e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, liftE2EExpr, liftVar, Expr.eval, Env.get] at heval
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = g at hgs0 heval
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = pb at heval
  obtain ⟨⟨stA, stB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tl, tr, ch, co, ma, lk, cr⟩ := g
  change ℕ at eA eB iA iB; change Option ℕ at tl; change List ℕ at lk
  dsimp only [gsShpK, gsAtomicTy, liftTy, e2eGsTy, kindUniformShp] at hgs0
  obtain ⟨hst, -, -, hep, hidx, htl, htr, hch, hco, hma, hlk, hcr⟩ := hgs0
  simp only [Sat] at hep hidx; obtain ⟨hepA, hepB⟩ := hep; obtain ⟨hidxA, hidxB⟩ := hidx
  simp only at heval
  cases pb <;> cases tl <;> simp only [Bool.false_eq_true, ↓reduceIte] at heval
  all_goals repeat' split at heval
  all_goals simp only [Option.some.injEq, reduceCtorEq] at heval
  all_goals subst heval
  all_goals dsimp only [EpMgmtShp, gsShpK, gsAtomicTy, liftTy, e2eGsTy, kindUniformShp]
  all_goals refine ⟨⟨hst, trivial, trivial, ?_, ?_, ?_,
    satU_gs_mono (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) htr,
    satU_gs_mono (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) hch,
    satU_gs_mono (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) hco,
    ⟨satU_gs_mono (L := k) (L' := k + 1) (Nat.le_succ k)
        (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) hma.1,
      satU_gs_mono (L := k) (L' := k + 1) (Nat.le_succ k)
        (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) hma.2⟩, ?_,
    satU_gs_mono (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)) hcr⟩,
    ?_, htr.1, hch.1, hco.1⟩
  all_goals simp only [Sat, List.length_cons, List.mem_cons, forall_eq_or_imp] at hlk htl ⊢
  all_goals repeat' apply And.intro
  all_goals first
    | exact Nat.zero_le _ | omega
    | (intro x hx; exact cap_le_succ (hlk.2 x hx))
    | exact cap_succ_le_succ hepA | exact cap_succ_le_succ hepB
    | exact cap_le_succ hepA | exact cap_le_succ hepB
    | exact cap_le_succ hidxA | exact cap_le_succ hidxB | exact cap_le_succ htl

private theorem sat_e2eRecordE {MP : ModelPrimArgs ℓ Pt} {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q Δ : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE : Expr (drOO ℓ MP) Γ .bool) (stE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr (drOO ℓ MP) Γ posTy) (msgE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.PlainT)
    (ctE : Expr (drOO ℓ MP) Γ (CryptoVerification.E2E.Costed.B 32))
    (isChallE : Expr (drOO ℓ MP) Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs1 : EpMgmtShp ℓ k ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hposEp : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.1 ≤ (k + 1) + 2 ^ 32)
    (hposIdx : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.2 ≤ (k + 1) + 2 ^ 32)
    (hct : ((liftE2EExpr (Pt := Pt) ctE).eval ρ).length ≤ 2 * ℓ + 130000)
    (hWFW : GsWFW (k + 1)
      ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ sE pE stE posE msgE ctE isChallE)).eval ρ)) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1))
      ((liftE2EExpr (Pt := Pt) (e2eRecordE q Δ sE pE stE posE msgE ctE isChallE)).eval ρ) := by
  have hp6 : (liftE2EExpr (Pt := Pt)
      (.pair pE (.pair stE (.pair posE (.pair msgE (.pair ctE isChallE)))))).eval ρ =
      ((liftE2EExpr (Pt := Pt) pE).eval ρ, ((liftE2EExpr (Pt := Pt) stE).eval ρ,
        ((liftE2EExpr (Pt := Pt) posE).eval ρ, ((liftE2EExpr (Pt := Pt) msgE).eval ρ,
          ((liftE2EExpr (Pt := Pt) ctE).eval ρ, (liftE2EExpr (Pt := Pt) isChallE).eval ρ))))) := rfl
  unfold e2eRecordE at hWFW ⊢; rw [eval_lift_letE_pair, hp6] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hs1 hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) stE).eval ρ = st0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0 at hposEp hposIdx hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) msgE).eval ρ = msg0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) ctE).eval ρ = ct0 at hct hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) isChallE).eval ρ = ch0 at hWFW ⊢
  rw [eval_lift_letE_pair] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) (e2eSafeChE Δ (.fst .v0) (.fst (.snd .v0)))).eval _ =
    safe0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT)
    (e2eCompContainsE q (.fst .v0) (.fst (.snd (.snd (.snd .v0)))))).eval _ = inComp0 at hWFW ⊢
  obtain ⟨⟨-, hb, hwin, hep, ⟨hidx1A, hidx1B⟩, htL, ⟨-, htrElems⟩, ⟨-, hchElems⟩, ⟨-, hcpElems⟩,
    hma, hleaks, hcorrs⟩, -, htrLen, hchLen, hcpLen⟩ := hs1
  refine ⟨⟨gsWFW_sat_ghostSt hk hWFW.1, gsWFW_sat_ghostSt hk hWFW.2⟩, ?_⟩
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, e2eRecMk, e2eRecPos, e2eRecMsg,
    e2eRecCt, e2eRecComp, pSet, posIdx, orE, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0,
    Expr.v1, Expr.v2, liftVar, env_get_zero, env_get_succ]
  have hposSat : Sat (aEnc ℓ Pt) (liftTy (Pt := Pt) posTy)
      ((), ((k + 1) + 2 ^ 32, (k + 1) + 2 ^ 32)) pos0 := ⟨trivial, hposEp, hposIdx⟩
  refine ⟨hb, hwin, hep, ?_, htL, ?_, ?_, ?_, hma, hleaks, hcorrs⟩
  · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      [exact ⟨hposIdx, hidx1B⟩; exact ⟨hidx1A, hposIdx⟩]
  · refine ⟨by change _ ≤ k + 1; simp only [List.length_cons, List.length_map]
               have := List.length_take_le' q s0.2.2.2.2.2.2.1; omega, fun z hz => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨hposSat, sat_plain_gs msg0, sat_wire_gs ct0 hct, trivial⟩
    · obtain ⟨r, hrTake, rfl⟩ := List.mem_map.1 hz
      have hr := htrElems r (List.mem_of_mem_take hrTake)
      exact ⟨hr.1, hr.2.1, hr.2.2.1, trivial⟩
  · cases ch0 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hchLen.trans (Nat.le_succ k), hchElems⟩
    · exact ⟨Nat.succ_le_succ hchLen, fun z hz => (List.mem_cons.1 hz).elim (· ▸ hposSat) (hchElems z)⟩
  · cases safe0
    · cases inComp0
      · exact ⟨Nat.succ_le_succ hcpLen, fun z hz => (List.mem_cons.1 hz).elim (· ▸ hposSat) (hcpElems z)⟩
      · exact ⟨hcpLen.trans (Nat.le_succ k), hcpElems⟩
    · exact ⟨hcpLen.trans (Nat.le_succ k), hcpElems⟩

private theorem foldr_filter_len_and_mem {α : Type} (p : α → List α → Bool) :
    ∀ ys : List α,
      (ys.foldr (fun x acc => if p x acc = true then x :: acc else acc) []).length ≤ ys.length ∧
      ∀ z ∈ ys.foldr (fun x acc => if p x acc = true then x :: acc else acc) [], z ∈ ys
  | [] => ⟨le_rfl, fun _ h => nomatch h⟩
  | x :: ys => by
    obtain ⟨ihL, ihM⟩ := foldr_filter_len_and_mem p ys
    dsimp only [List.foldr]; split_ifs
    · exact ⟨Nat.succ_le_succ ihL, fun z hz => (List.mem_cons.1 hz).elim
        (fun h => h ▸ List.mem_cons_self) (fun hz => List.mem_cons_of_mem x (ihM z hz))⟩
    · exact ⟨ihL.trans (Nat.le_succ _), fun z hz => List.mem_cons_of_mem x (ihM z hz)⟩

private theorem sat_list_foldr_filter {S₀ : Sig} {enc : (b : S₀.Base) → S₀.den b → List Bool}
    {t : Ty S₀} {k : ℕ} {sh : Shp t} {xs : List t.denote}
    (hxs : Sat enc (.list t) (k, sh) xs) (q : ℕ) (p : t.denote → List t.denote → Bool) :
    Sat enc (.list t) (k, sh)
      ((xs.take q).foldr (fun x acc => if p x acc = true then x :: acc else acc) []) := by
  obtain ⟨hL, hM⟩ := foldr_filter_len_and_mem p (xs.take q)
  exact ⟨hL.trans ((List.length_take_le' q xs).trans hxs.1),
    fun z hz => hxs.2 z (List.mem_of_mem_take (hM z hz))⟩

private theorem sat_e2eDeleteE {MP : ModelPrimArgs ℓ Pt} {k : ℕ} (q : ℕ) {Γ : List (Ty (e2eSig ℓ))}
    (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ)) (posE : Expr (drOO ℓ MP) Γ posTy)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ)) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k)
      ((liftE2EExpr (Pt := Pt) (e2eDeleteE q sE posE)).eval ρ) := by
  unfold e2eDeleteE; rw [eval_lift_letE_pair]
  generalize (liftE2EExpr (Pt := Pt) sE).eval ρ = s0 at hgs0 ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, liftE2EExpr, Expr.eval, Expr.v0,
    Expr.v1, Expr.v2, liftVar, Env.get]
  exact ⟨hgs0.1, hgs0.2.1, hgs0.2.2.1, hgs0.2.2.2.1, hgs0.2.2.2.2.1, hgs0.2.2.2.2.2.1,
    sat_list_foldr_filter hgs0.2.2.2.2.2.2.1 q _,
    sat_list_foldr_filter hgs0.2.2.2.2.2.2.2.1 q _,
    sat_list_foldr_filter hgs0.2.2.2.2.2.2.2.2.1 q _,
    hgs0.2.2.2.2.2.2.2.2.2.1, hgs0.2.2.2.2.2.2.2.2.2.2.1, hgs0.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem sat_e2eAcceptE {MP : ModelPrimArgs ℓ Pt} {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} (sE : Expr (drOO ℓ MP) Γ (e2eGsTy ℓ))
    (pE : Expr (drOO ℓ MP) Γ .bool) (stE : Expr (drOO ℓ MP) Γ CryptoVerification.E2E.Costed.GhostStT)
    (posE : Expr (drOO ℓ MP) Γ posTy) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hgs0 : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) ((liftE2EExpr (Pt := Pt) sE).eval ρ))
    (hposEp : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.1 ≤ (k + 1) + 2 ^ 32)
    (hposIdx : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.2 ≤ (k + 1) + 2 ^ 32)
    (hWFW : GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ)) :
    Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1))
      ((liftE2EExpr (Pt := Pt) (e2eAcceptE q sE pE stE posE)).eval ρ) := by
  have hs1 := sat_gsShpK_mono (Nat.le_succ k) (sat_e2eDeleteE q sE posE ρ hgs0)
  have hp2 : (liftE2EExpr (Pt := Pt) (.pair pE (.pair stE posE))).eval ρ =
      ((liftE2EExpr (Pt := Pt) pE).eval ρ,
       ((liftE2EExpr (Pt := Pt) stE).eval ρ, (liftE2EExpr (Pt := Pt) posE).eval ρ)) := rfl
  unfold e2eAcceptE at hWFW ⊢; rw [eval_lift_letE_pair, hp2] at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) (e2eDeleteE q sE posE)).eval ρ = s1 at hs1 hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) pE).eval ρ = p0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) stE).eval ρ = st0 at hWFW ⊢
  generalize (liftE2EExpr (Pt := Pt) posE).eval ρ = pos0 at hposEp hposIdx hWFW ⊢
  obtain ⟨-, hb, hwin, ⟨hepA, hepB⟩, hidx, htL, htrans, hchall, hcomp, ⟨hmaA, hmaB⟩,
    hleaks, hcorrs⟩ := hs1
  change s1.2.2.2.1.1 ≤ (k + 1) + 2 ^ 32 at hepA
  change s1.2.2.2.1.2 ≤ (k + 1) + 2 ^ 32 at hepB
  change ∀ t, s1.2.2.2.2.2.2.2.2.2.1.1 t ≤ (k + 1) + 2 ^ 32 at hmaA
  change ∀ t, s1.2.2.2.2.2.2.2.2.2.1.2 t ≤ (k + 1) + 2 ^ 32 at hmaB
  refine ⟨⟨gsWFW_sat_ghostSt hk hWFW.1, gsWFW_sat_ghostSt hk hWFW.2⟩, ?_⟩
  dsimp only [e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, maxAccSet, maxAccGet, pSet, pGet,
    posEpoch, posIdx, maxN, leN, liftE2EExpr, liftCtx, liftTy, Expr.eval, Expr.v0, Expr.v1,
    Expr.v2, liftVar, env_get_zero, env_get_succ]
  refine ⟨hb, hwin, ?_, hidx, htL, htrans, hchall, hcomp, ?_, hleaks, hcorrs⟩
  · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨?_, ?_⟩ <;>
      change _ ≤ (k + 1) + 2 ^ 32 <;> (try split_ifs) <;> omega
  · cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> refine ⟨fun t => ?_, fun t => ?_⟩
    · change _ ≤ (k + 1) + 2 ^ 32; dsimp only
      have := hmaA t; have := hmaA pos0.2.1; split_ifs <;> omega
    · exact hmaB t
    · exact hmaA t
    · change _ ≤ (k + 1) + 2 ^ 32; dsimp only
      have := hmaB t; have := hmaB pos0.2.1; split_ifs <;> omega

theorem kemOnDeliverPost_tailShp {S : Setup} {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw : 0 < w}
    {A : AnsPred (compKindIface S ℓ Pt MP w hw)} (L k : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop}
    (qBE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ .bool)
    (jOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .nat))
    (rrOptE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.opt (_root_.ReductionDsl.recvResultT (ℓ := ℓ) (Pt := Pt))))
    (trE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (kemTrackT ℓ Pt))
    (htr : KESuppNF S ℓ MP w hw A P trE (fun _ tr => KemTailShp ℓ k tr)) :
    KESuppNF S ℓ MP w hw A P
      (kemOnDeliverPostAtomicE (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) L qBE jOptE rrOptE trE)
      (fun _ tr' => KemTailShp ℓ k tr') := by
  unfold kemOnDeliverPostAtomicE kemOnDeliverPostE
  refine KESuppNF.letE (kePairR (kePairR (kePairR htr))) ?_
  refine keCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) ?_
  refine keCaseSumT (KESuppNF.of_qFree rfl fun ρ hp => by
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2) ?_
  refine keCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by
    rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2) ?_
  unfold stepKemFailDeliverE
  refine KESuppNF.letE (kePairL (KESuppNF.of_qFree (R := fun _ tr => KemTailShp ℓ k tr) rfl
    fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.2)) ?_
  refine keCaseOptT (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2) ?_
  exact keCaseOptT
    (KESuppNF.of_qFree rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2)
    (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2)

end Bookkeeping

/-! ## §3. Receive-Tail Arms (`dlArmShp`, `ijArmShp`, `crArmShp`, `recvTailShp_full`) -/

theorem get_wk5Ren {S₀ : Sig} {a b c d e : Ty S₀} {Γ : List (Ty S₀)}
    (ρ' : Env (a :: b :: c :: d :: e :: Γ)) :
    ∀ ⦃u⦄ (v : Var [a, b, c, d, e] u),
      ρ'.get (wk5Ren v) =
        (Env.cons (envHd ρ') (.cons (envHd (envTl ρ'))
          (.cons (envHd (envTl (envTl ρ')))
            (.cons (envHd (envTl (envTl (envTl ρ'))))
              (.cons (envHd (envTl (envTl (envTl (envTl ρ'))))) .nil))))).get v := by
  rcases ρ' with _ | ⟨va, _ | ⟨vb, _ | ⟨vc, _ | ⟨vd, _ | ⟨ve, ρ⟩⟩⟩⟩⟩
  exact CompRegimeKindDrSem.get_wk5Ren va vb vc vd ve ρ

section RecvTailArms
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
  {w : ℕ} {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt

private theorem dlCore_shp {k : ℕ} (hk : k + 1 ≤ 2 ^ 144) (q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ5 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl ρ5)))).1)
      (liftE2ECoinComp KI rfl (dlCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => GsWFW (k + 1) y.2 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  dsimp only [dlCoreUnlifted, drDlArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt)
      (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (KESuppNF.of_qFree rfl fun ρ h => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact h) ?_
  refine ksIteT (KESuppNF.of_qFree rfl fun ρ hp _ => by
      cases ρ; exact sat_gsShpK_mono (Nat.le_succ k) hp.2) ?_
  refine KSuppNF.caseOpt
    (Re := fun _ (o : Option (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) =>
      ∀ r, o = some r → r.1.2.1 ≤ k + 2 ^ 32 ∧ r.1.2.2 ≤ k + 2 ^ 32)
    (KESuppNF.of_qFree rfl fun ρ hp r hr => by
      rw [env_eta_cons ρ] at hr
      dsimp only [e2eInTransitE, e2eGsTrans, liftE2EExpr, Expr.eval, Expr.v0, liftVar, Env.get] at hr
      have hrec := hp.2.2.2.2.2.2.2.1.2 r (List.mem_of_mem_take (List.mem_of_find?_eq_some hr))
      exact ⟨hrec.1.2.1, hrec.1.2.2⟩)
    (KESuppNF.of_qFree rfl fun ρ hp _ => by
      cases ρ; exact sat_gsShpK_mono (Nat.le_succ k) hp.1.2) (ksBindT (ksBindT ?_))
  let Γd : List (Ty (e2eSig ℓ)) :=
    [.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod .nat (.prod .nat CryptoVerification.E2E.Costed.PlainT)),
    drRecvOutT ℓ, CryptoVerification.E2E.Costed.BV256, e2eRecTy ℓ, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
    e2eDlArgT ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]
  refine ksCaseOptT
    (KESuppNF.of_qFree rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      exact sat_gsShpK_mono (Nat.le_succ k) hp.1.2)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp hWFW => by
      obtain ⟨hep, hidx⟩ := hp.2 (envHd (envTl (envTl (envTl ρ)))) rfl
      have hpos : ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (e2eRecPos .v3)).eval ρ).2.1 ≤
          (k + 1) + 2 ^ 32 ∧
        ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (Γ := Γd) (e2eRecPos .v3)).eval ρ).2.2 ≤
          (k + 1) + 2 ^ 32 := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
        exact ⟨hep.trans (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32)),
          hidx.trans (Nat.add_le_add_right (Nat.le_succ k) (2 ^ 32))⟩
      have hhx : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k)
          ((liftE2EExpr (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
            (encT := MP.sp.encT) (Γ := Γd) (.fst .v4)).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp.1.2
      exact sat_e2eAcceptE (MP := MP) (Γ := Γd) hk q (.fst .v4) (.fst (.snd .v4)) (.fst .v0)
        (e2eRecPos .v3) ρ hhx hpos.1 hpos.2 hWFW)

theorem dlArmShp {hWin : RAMWordWindow w} {cap : ℕ} : DlArmShp S ℓ Pt MP w hWin cap := by
  intro k q _ hk Γ P gsE shE argE hin
  unfold haltedDrDlArmC
  refine KSuppNF.bind (pair_armShpIn_reassoc argE hin) (ksBindT ?_)
  refine KSuppNF.bind (runCore5_ksupp _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.2.1.1) (dlCore_shp hk q)) ?_
  dsimp only [ArmShpPost]
  refine KSuppNF.ret (kePairR (Rb := fun _ (b : (Ty.prod (gsAtomicTy ℓ Pt) (sessHTy ℓ Pt)).denote) =>
    (GsWFW (k + 1) b.1 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) b.1) ∧
    (ShTrackWF ℓ b.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) b.2)) ?_)
  refine KESuppNF.pair
    (Ra := fun _ (g : (gsAtomicTy ℓ Pt).denote) =>
      GsWFW (k + 1) g → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) g)
    (Rb := fun _ (sh : (sessHTy ℓ Pt).denote) =>
      ShTrackWF ℓ sh → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) sh)
    (KESuppNF.of_qFree rfl fun ρ hp => by cases ρ; exact hp.2)
    (KESuppNF.pair (Ra := fun _ tr => KemTailShp ℓ k tr) (Rb := fun _ (ws : List _) => ws.length ≤ k)
      (kemOnDeliverPost_tailShp q k _ _ _ _ (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.2.2.1.1.2.2.2))
      (KESuppNF.of_qFree rfl fun ρ hp => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.2.2.1.2.1)
      fun _ _ _ _ htail hhwLen hwf =>
        sat_kindSessHShp_of_tail_and_wf (kemTailShp_mono (Nat.le_succ k) htail)
          (hhwLen.trans (Nat.le_succ k)) hwf)
    fun _ _ _ _ h1 h2 => ⟨h1, h2⟩

private theorem runCore6_arm {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {argT_e2e : Ty (e2eSig ℓ)} {outT : Ty (atomicSig ℓ Pt)}
    {Qgs : (gsAtomicTy ℓ Pt).denote → Prop} {Qout : outT.denote → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {argE : Expr KO Γ (liftTy (Pt := Pt) argT_e2e)}
    (hgs : KESuppNF S ℓ MP w hw A P gsE (fun _ gs => Qgs gs))
    (core : Comp KO KI
      (liftCtx (Pt := Pt) [argT_e2e, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) outT)
    (hCore : KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt)
          [argT_e2e, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        Qgs (envHd (envTl (envTl (envTl (envTl ρ6))))).1) core (fun _ y => Qout y)) :
    KSuppNF S ℓ MP w hw A P
      (.bind (.ret (.pair gsE argE)) (.bind (.ret (.pair (.fst .v0) dummySmQE))
        (.bind (.ret .v0) (.bind (.ret dummyR1E) (.bind (.ret dummyR2E)
          (.bind (.ret dummyR3E) (.bind (.ret (.snd .v5)) (renComp wk6Ren core))))))))
      (fun _ y => Qout y) := by
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt)
      (liftTy (Pt := Pt) argT_e2e)).denote) => Qgs x.1)
    (KESuppNF.pair hgs (fun _ _ _ _ => trivial) fun _ _ _ _ h _ => h) ?_
  refine KSuppNF.bind (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eTTop ℓ)).denote) => Qgs x.1)
    (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx) ?_
  refine KSuppNF.bind (Ra := fun _ (x : (liftTy (Pt := Pt) (e2eTTop ℓ)).denote) => Qgs x.1)
    (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hv1⟩ => hv1) ?_
  iterate 4
    refine KSuppNF.bind (Ra := fun _ _ => True)
      (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_
  exact KSuppNF.renComp wk6Ren hCore fun
    | .cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 (.cons _ _)))))),
        ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h3⟩, _⟩, _⟩, _⟩, _⟩ =>
      ⟨.cons b (.cons r3 (.cons r2 (.cons r1 (.cons a2 (.cons a1 .nil))))), h3,
        CompRegimeKindDrSem.get_wk6Ren b r3 r2 r1 a2 a1 _, fun _ hy => hy⟩

private theorem ijCore_shp (hRecv : DrReceiveSemNF S ℓ Pt MP w hw A) (k q qep : ℕ)
    (hk : k + 1 ≤ 2 ^ 144) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ,
          e2eTTop ℓ]) =>
        Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ6))))).1 ∧
          GsWFW k (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp KI rfl (ijCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q qep))
      (fun _ y => GsWFW (k + 1) y.2 → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  simp only [ijCoreUnlifted, drIjArmC, liftE2ECoinComp]
  refine KSuppNF.bind
    (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) (liftTy (Pt := Pt) (e2eDlArgT ℓ))).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1 ∧ GsWFW k x.1)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => h) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨⟨_, hx⟩, _⟩, _ => sat_gsShpK_mono (Nat.le_succ k) hx.1) ?_
  refine KSuppNF.bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
  refine KSuppNF.bind (recv_reachNF hRecv hk
    (Γ := [CryptoVerification.E2E.Costed.BV256, .prod (e2eGsTy ℓ) (e2eDlArgT ℓ),
      e2eDlArgT ℓ, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) _ rfl fun
      | .cons _ (.cons ⟨⟨⟨_, _⟩, _⟩, p, _⟩ _), ⟨⟨⟨_, hx⟩, _⟩, _⟩ => by
        dsimp only [liftE2EExpr, Expr.eval, pGet, e2eGsSt, Expr.v1, liftVar, Env.get]
        cases p <;> [exact hx.2.1; exact hx.2.2]) ?_
  refine KSuppNF.caseOpt
    (Re := fun _ (o : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) => ∀ v, o = some v →
      GhostSnapWFW (k + 1) v.1 ∧ v.2.1 ≤ k + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hy⟩ => hy)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), ⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _ =>
        sat_gsShpK_mono (Nat.le_succ k) hx.1) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _ =>
        sat_gsShpK_mono (Nat.le_succ k) hx.1) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun
      | .cons v (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, hv⟩, _⟩, _⟩, hW => ?_
    obtain ⟨-, hv2, hv3⟩ := hv v rfl
    exact sat_e2eAcceptE (MP := MP) hk q _ _ _ _ _ hx.1
      (Nat.le_trans hv2 (Nat.le_add_right _ _)) (Nat.le_trans hv3 (Nat.le_add_left _ _)) hW
  · refine KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ _))), ⟨⟨⟨⟨⟨⟨⟨_, hx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _ => ?_
    dsimp only [liftE2EExpr, Expr.eval, recvResultRejE, e2eGsSetWin, e2eGsSt, e2eGsMk, e2eGsB,
      e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
      e2eGsLeaks, e2eGsCorrs, liftVar, Env.get, Expr.v0, Expr.v1, Expr.v2, Expr.v3]
    have h' := sat_gsShpK_mono (Nat.le_succ k) hx.1
    exact ⟨h'.1, h'.2.1, trivial, h'.2.2.2⟩

theorem ijArmShp {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    IjArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  unfold haltedDrIjArmC runLiftedIjCore
  refine KSuppNF.bind (pair_armShpIn_reassoc argE hin) ?_
  refine KSuppNF.bind
    (runCore6_arm (argT_e2e := e2eDlArgT ℓ)
      (Qgs := fun gs => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) gs ∧ GsWFW k gs)
      (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx.1) _
      (ijCore_shp hRecv k q qep hk)) ?_
  exact KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => ⟨hy, fun _ => sat_kindSessHShp_succ hx.2.1⟩

private theorem sat_gsShpK_afterCorr {k : ℕ} {g : (gsAtomicTy ℓ Pt).denote}
    (h : Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) g) {m e : ℕ} (pb : Bool)
    (hm : m ≤ k + 1 + 2 ^ 32) (he : e ≤ k + 1 + 2 ^ 32) :
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1))
      (g.1, g.2.1, g.2.2.1, g.2.2.2.1, g.2.2.2.2.1, some m, g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.1,
        g.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.1, m :: g.2.2.2.2.2.2.2.2.2.2.1,
        (pb, e) :: g.2.2.2.2.2.2.2.2.2.2.2) := by
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8, h9, h10, -, -⟩ := sat_gsShpK_mono (Nat.le_succ k) h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨hl1, hl2⟩, ⟨hc1, hc2⟩⟩ := h
  refine ⟨h1, h2, h3, h4, h5, hm, h7, h8, h9, h10, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals dsimp only [gsShpK, kindUniformShp] at hl1 hl2 hc1 hc2 ⊢
  · simp only [List.length_cons]; omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hm
    · exact Nat.le_trans (hl2 x hx) (by omega : k + 2 ^ 32 ≤ k + 1 + 2 ^ 32)
  · simp only [List.length_cons]; omega
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨trivial, he⟩
    · exact ⟨trivial, Nat.le_trans (hc2 x hx).2 (by omega : k + 2 ^ 32 ≤ k + 1 + 2 ^ 32)⟩

private theorem crCore_shp (k q : ℕ) :
    KSuppNF S ℓ MP w hw A
      (fun ρ6 : Env (liftCtx (Pt := Pt) [.bool, e2eR3T ℓ, e2eR2T ℓ, e2eR1T ℓ, e2eTTop ℓ, e2eTTop ℓ]) =>
        Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) (envHd (envTl (envTl (envTl (envTl ρ6))))).1)
      (liftE2ECoinComp KI rfl (crCoreUnlifted ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q))
      (fun _ y => Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) y.2) := by
  simp only [crCoreUnlifted, drCrArmC, liftE2ECoinComp]
  refine KSuppNF.bind (Ra := fun _ (x : (Ty.prod (gsAtomicTy ℓ Pt) .bool).denote) =>
      Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt k) x.1)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))), h => h) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (fun _ _ _ _ => trivial)
    (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨⟨_, hx⟩, _⟩ => sat_gsShpK_mono (Nat.le_succ k) hx) ?_
  refine KESuppNF.of_qFree rfl fun ρ h => ?_
  match ρ, h with
  | .cons ⟨⟨⟨gA, gB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, trs, chall, comp, mx, leaks, corrs⟩, p⟩ _,
      ⟨⟨_, hx⟩, _⟩ =>
    simp only [liftE2EExpr, Expr.eval, smRCorrE, pGet, e2eGsSt, Expr.v0, Expr.v1,
      e2eAfterCorrAllowedE, e2eLeakE, e2eGsMk, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
      e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, liftVar, Env.get,
      maxOptE, maxN, leN]
    obtain ⟨hA, hB⟩ : eA ≤ k + 2 ^ 32 ∧ eB ≤ k + 2 ^ 32 := hx.2.2.2.1
    have hk1 : k + 2 ^ 32 ≤ k + 1 + 2 ^ 32 := Nat.add_le_add_right (Nat.le_succ k) _
    have hA' := Nat.le_trans hA hk1; have hB' := Nat.le_trans hB hk1
    refine sat_gsShpK_afterCorr hx p ?_ ?_
    · rcases tL with _ | x
      · dsimp only; split <;> first | exact hA' | exact hB'
      · have hX := Nat.le_trans hx.2.2.2.2.2.1 hk1
        dsimp only; split_ifs <;> first | exact hA' | exact hB' | exact hX
    · split <;> first | exact hA' | exact hB'

theorem crArmShp {hWin : RAMWordWindow w} {cap : ℕ} : CrArmShp S ℓ Pt MP w hWin cap := by
  intro k q _ _ Γ P gsE shE argE hin
  unfold haltedDrCrArmC runLiftedCrCore
  refine KSuppNF.bind (pair_armShpIn_reassoc argE hin) ?_
  refine KSuppNF.bind
    (runCore6_arm (argT_e2e := .bool)
      (KESuppNF.of_qFree rfl fun | .cons _ _, ⟨_, hx⟩ => hx.1.1) _
      (crCore_shp k q)) ?_
  exact KESuppNF.of_qFree rfl fun
    | .cons _ (.cons _ _), ⟨⟨_, hx⟩, hy⟩ => ⟨fun _ => hy, fun _ => sat_kindSessHShp_succ hx.2.1⟩

theorem recvTailShp {hWin : RAMWordWindow w} {cap : ℕ}
    (hRecv : DrReceiveSemNF S ℓ Pt MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)) :
    RecvTailShp S ℓ Pt MP w hWin cap :=
  recvTailShp_of_arms dlArmShp (ijArmShp hRecv) crArmShp

theorem recvTailShp_full {hWin : RAMWordWindow w} {cap : ℕ} : RecvTailShp S ℓ Pt MP w hWin cap :=
  recvTailShp HaltedKindDrReceiveClosed.drReceiveSemNF_full

end RecvTailArms

/-! ## §4. Unified Send-Stage & Tracker Arms (`finishHaltedSendBody_shShp`, `trArmShp`, `chArmShp`) -/

section SendArms
variable {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {w cap : ℕ}

local notation "KO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "KI" => e2eKeyIndTargetIface S ℓ Pt
local notation "EB" => CryptoVerification.E2E.Costed.B
local notation "EG" => CryptoVerification.E2E.Costed.GhostStT
local notation "EP" => CryptoVerification.E2E.Costed.PlainT

local notation "AnsT" => Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32)
  (Ty.prod (U64 (ℓ := ℓ) (Pt := Pt))
    (Ty.prod (Ty.opt (Ty.prod (U64 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))))
      (B (ℓ := ℓ) (Pt := Pt) 64)))

private theorem kT {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (c : Comp KO KI Γ t) : KSuppNF S ℓ MP w hw A P c (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem kET {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (e : Expr KO Γ t) : KESuppNF S ℓ MP w hw A P e (fun _ _ => True) := fun _ _ _ _ => trivial

private theorem sat_trCand {k : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr)
    (cd : (Ty.opt (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))).denote) :
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpK ℓ Pt (k + 1))
      (tr.1, tr.2.1, tr.2.2.1, tr.2.2.2.1, tr.2.2.2.2.1, cd) :=
  let hm := sat_mono (aEnc ℓ Pt) _ _ _ tr
    (kindUniformShp_le le_rfl le_rfl (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) _) _) h
  ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, sat_cand_kem cd⟩

private theorem tset_le {N : ℕ} (m : ℕ → ℕ) (hm : ∀ j, m j ≤ N) (I j : ℕ) :
    (if j = I then m I + 1 else m j) ≤ N + 1 := by
  split
  · exact Nat.succ_le_succ (hm I)
  · exact (hm j).trans (Nat.le_succ N)

private theorem sat_trFull {k K : ℕ} (tr : (kemTrackT ℓ Pt).denote)
    (h : Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr) (c' : (kemCoinsT ℓ Pt).denote)
    (st' : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)).denote)
    (hst : st'.1.length ≤ 2 ^ 17 ∧ st'.2.length ≤ 2 ^ 17)
    (ep : (U64 (ℓ := ℓ) (Pt := Pt)).denote) (pay : (B (ℓ := ℓ) (Pt := Pt) 64).denote)
    (hpay : (aEnc ℓ Pt (.bytes 64) pay).length ≤ 2 ^ 20)
    (ctr : (U32 (ℓ := ℓ) (Pt := Pt)).denote)
    (sc' : (Ty.prod (.tbl .nat) (.tbl .nat) : Ty (atomicSig ℓ Pt)).denote)
    (hsc : ∀ j, sc'.1 j ≤ k + 2 ^ 32 + 1 ∧ sc'.2 j ≤ k + 2 ^ 32 + 1)
    (cd : (Ty.opt (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))).denote) :
    Sat (aEnc ℓ Pt) (kemTrackT ℓ Pt) (trShpK ℓ Pt (k + 1))
      (tr.1, c', st', (tr.2.2.2.1 ++ [((ep, pay), ctr)]).take K, sc', cd) := by
  have hm := sat_mono (aEnc ℓ Pt) _ _ _ tr
    (kindUniformShp_le le_rfl le_rfl (Nat.le_succ k) (Nat.add_le_add_right (Nat.le_succ k) _) _) h
  rw [aEnc_bytes_length] at hpay
  refine ⟨hm.1, sat_coins_kem c',
    ⟨sat_bytes32_kem _ hst.1 (by omega) (by omega), sat_bytes32_kem _ hst.2 (by omega) (by omega)⟩,
    ⟨(List.length_take_le' _ _).trans
      (by rw [List.length_append, List.length_singleton]; exact Nat.succ_le_succ h.2.2.2.1.1),
     fun x hx => ?_⟩,
    ⟨fun j => (hsc j).1.trans (Nat.add_right_comm k (2 ^ 32) 1).le,
     fun j => (hsc j).2.trans (Nat.add_right_comm k (2 ^ 32) 1).le⟩, sat_cand_kem cd⟩
  rcases List.mem_append.1 (List.mem_of_mem_take hx) with hx | hx
  · exact hm.2.2.2.1.2 x hx
  · rw [List.mem_singleton] at hx; subst hx
    exact ⟨⟨sat_u64_kem ep, sat_bytes_gen pay (by omega) (by omega)⟩, sat_u32_kem ctr⟩

private theorem stepPostKemSend_shp (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (qBE : Expr KO Γ .bool) (rqE : Expr KO Γ (BV512 (ℓ := ℓ) (Pt := Pt)))
    (candE : Expr KO Γ (.opt (.prod (BV512 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt)))))
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr)) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepPostKemSendE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) q
        trE qBE rqE candE)
      (fun _ y => (TrV1OK y.1 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.1) ∧
        (TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2)) := by
  unfold stepPostKemSendE
  refine KESuppNF.letE (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) _).denote) =>
      Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1)
    (KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h) ?_
  refine KESuppNF.caseOpt
    (Re := fun _ (o : Option (AnsT).denote) =>
      ∀ a, o = some a → Sat (aEnc ℓ Pt) AnsT (ofCapAndNat (2 ^ 20) 0 AnsT) a)
    (KESuppNF.snd (@KESuppNF.tabledOp_ans S ℓ w Pt _ MP ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ cap hWin _ _
      _ rfl _ (by exact trivial) _ _ (kET _)
      fun _ _ _ _ y hy a ha => by obtain ⟨_, _⟩ := y; dsimp only at ha; subst ha; exact (hy rfl).2.2))
    (KESuppNF.pair
      (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
      (Rb := fun _ (t : (kemTrackT ℓ Pt).denote) => TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
      (KESuppNF.of_qFree rfl fun | .cons ⟨tr, _, _, cd⟩ _, hp, _ => sat_trCand tr hp.1.2 cd)
      (KESuppNF.of_qFree rfl fun | .cons ⟨tr, _, _, cd⟩ _, hp, _ => sat_trCand tr hp.1.2 cd)
      fun _ _ _ _ h1 h2 => ⟨h1, h2⟩) ?_
  refine KESuppNF.pair
    (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
    (Rb := fun _ (t : (kemTrackT ℓ Pt).denote) => TrV1OK t → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) t)
    (KESuppNF.of_qFree rfl fun | .cons v (.cons ⟨tr, qb, _, _⟩ _), hp, hV => ?_)
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons ⟨tr, _, _, cd⟩ _), hp, _ => sat_trCand tr hp.1.2 cd)
    fun _ _ _ _ h1 h2 => ⟨h1, h2⟩
  have hv := hp.2 v rfl; have htr0 := hp.1.2; have hsc := htr0.2.2.2.2.1
  cases qb
  · refine sat_trFull tr htr0 _ _ hV _ _ hv.2.2.2.2 _ _ ?_ _
    exact fun j => ⟨tset_le _ hsc.1 _ j, (hsc.2 j).trans (Nat.le_succ _)⟩
  · refine sat_trFull tr htr0 _ _ hV _ _ hv.2.2.2.2 _ _ ?_ _
    exact fun j => ⟨(hsc.1 j).trans (Nat.le_succ _), tset_le _ hsc.2 _ j⟩

private theorem stepKemFailSend_shp (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {Pre : Env Γ → Prop} (trE : Expr KO Γ (kemTrackT ℓ Pt))
    (qBE : Expr KO Γ .bool) (rqE : Expr KO Γ (BV512 (ℓ := ℓ) (Pt := Pt)))
    (htr : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre trE
      (fun _ tr => Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) tr)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (stepKemFailSendAtomicC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) q (I := KI) trE qBE rqE)
      (fun _ y => TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2) := by
  unfold stepKemFailSendAtomicC stepKemFailSendC stepKemFailSendPairC
  refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)).denote) =>
      (TrV1OK y.1 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.1) ∧
        (TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2))
    (KSuppNF.bind (Ra := fun _ (x : (Ty.prod (kemTrackT ℓ Pt) _).denote) =>
        Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt k) x.1)
      (KSuppNF.ret (KESuppNF.pair htr (kET _) fun _ _ _ _ h _ => h))
      (KSuppNF.bind (Ra := fun _ _ => True) (kT _)
        (KSuppNF.ret (stepPostKemSend_shp hWin q k _ _ _ _
          (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => hp.1.2))))) ?_
  exact KSuppNF.ret (KESuppNF.of_qFree rfl fun
    | .cons ⟨⟨_, _, _, _, _, none⟩, _⟩ _, ⟨_, h1, _⟩ => h1
    | .cons ⟨⟨_, _, _, _, _, some _⟩, _⟩ _, ⟨_, _, h2⟩ => h2)

theorem finishHaltedSendBody_shShp (hWin : RAMWordWindow w) (q k : ℕ)
    {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) (envHd ρ).2.2.1 ∧
      ShTrackWF ℓ (envHd ρ).2.2.1) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => ShTrackWF ℓ y.2.2 → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) y.2.2) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun | .cons _ _, _ => rfl)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ _, hp, _ => sat_kindSessHShp_succ (hPre _ hp.1).1)) ?_
  refine KSuppNF.bind (Ra := fun _ (y : (Ty.prod Ty.bool (kemTrackT ℓ Pt)).denote) =>
      TrV1OK y.2 → Sat (aEnc ℓ Pt) _ (trShpK ℓ Pt (k + 1)) y.2)
    (stepKemFailSend_shp hWin q k _ _ _
      (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => (hPre _ hp.1).1.1)) ?_
  refine KSuppNF.ite (Rb := fun _ _ => True) (kET _)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), hp, hwf =>
        have hs := (hPre _ hp.1.1.1).1; ⟨hp.1.2 hwf.1, hs.2.1.trans (Nat.le_succ k), hs.2.2⟩))
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), hp, hwf =>
        have hs := (hPre _ hp.1.1.1).1
        ⟨hp.1.2 hwf.1, Nat.succ_le_succ hs.2.1, fun e he =>
          ⟨sat_bytes_gen e.1 (hwf.2 e he) (by have := hwf.2 e he; omega), trivial⟩⟩))

private theorem finishHaltedSendBody_gsShp {hw : 0 < w} {A : AnsPred (compKindIface S ℓ Pt MP w hw)}
    (q k : ℕ) {Δctx : List (Ty (atomicSig ℓ Pt))} {Pre : Env (sendJoinedTy ℓ Pt :: Δctx) → Prop}
    (hPre : ∀ ρ, Pre ρ →
      (∀ v, (envHd ρ).1 = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) ∧
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).2.1) :
    KSuppNF S ℓ MP w hw A Pre
      (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K) (decT := MP.sp.decT)
        (encT := MP.sp.encT) KI q (Δctx := Δctx))
      (fun _ y => GsWFW (k + 1) y.2.1 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) y.2.1) := by
  unfold finishHaltedSendBodyC
  refine KSuppNF.caseOpt (Re := fun (ρ : Env (sendJoinedTy ℓ Pt :: Δctx)) o => o = (envHd ρ).1)
    (KESuppNF.of_qFree rfl fun | .cons _ _, _ => rfl)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ _, hp, _ => sat_gsShpK_mono (Nat.le_succ k) (hPre _ hp.1).2)) ?_
  exact KSuppNF.bind (Ra := fun _ _ => True) (kT _) (KSuppNF.ite (Rb := fun _ _ => True) (kET _)
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), hp, _ => sat_gsShpK_mono (Nat.le_succ k) (hPre _ hp.1.1.1).2))
    (KSuppNF.ret (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons v (.cons _ _)), hp => (hPre _ hp.1.1.1).1 v hp.1.1.2.symm)))

/-- Shared send-arm closure: given a stage `gsShp` bound, finishes both `gs` and `sh` shapes. -/
private theorem sendArm_close (hWin : RAMWordWindow w) (q k : ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {restT : Ty (e2eSig ℓ)} {P : Env Γ → Prop}
    {gsE : Expr KO Γ (gsAtomicTy ℓ Pt)} {shE : Expr KO Γ (sessHTy ℓ Pt)}
    {argE : Expr KO Γ (liftTy (Pt := Pt) (.prod .bool restT))}
    (hin : KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (.pair gsE shE) (fun _ x => ArmShpIn ℓ k x.1 x.2))
    (stageC : Comp (drOO ℓ MP)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.stepAIface ℓ
        (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.emptyTargetE2EIface ℓ))
      [.prod (e2eGsTy ℓ) (.prod .bool restT)] (e2eSendStageOutTy ℓ))
    (hStage : KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fun (ρ : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool restT))]) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) (envHd ρ).1)
      (liftE2ECoinComp KI rfl stageC)
      (fun _ (o : Option (BitVec 512 × (Bytes × (gsAtomicTy ℓ Pt).denote))) =>
        ∀ v, o = some v → GsWFW (k + 1) v.2.2 →
          Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (.bind (.ret (.pair gsE (.pair shE argE)))
        (.bind (appLiftC KI rfl stageC (.pair (.fst .v0) (.snd (.snd .v0))))
          (.bind (.ret (.pair .v0 (.pair (.fst .v1)
              (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))))))
            (finishHaltedSendBodyC (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) KI q))))
      (fun _ y => ArmShpPost ℓ k y) := by
  refine KSuppNF.bind (pair_armShpIn_reassoc argE hin) ?_
  refine KSuppNF.bind
    (Ra := fun _ (o : Option (BitVec 512 × (Bytes × (gsAtomicTy ℓ Pt).denote))) =>
      ∀ v, o = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2)
    (KSuppNF.appLiftC
      (Ra := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool restT))).denote) =>
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) x.1)
      (KESuppNF.of_qFree rfl fun | .cons _ _, hp => hp.2.1.1)
      (KSuppNF.conseq hStage (fun _ ⟨_, _, h⟩ => h) fun _ _ _ h => h)
      fun _ _ _ _ _ h => h) ?_
  refine KSuppNF.bind
    (Ra := fun _ (j : (sendJoinedTy ℓ Pt).denote) =>
      ((∀ v, j.1 = some v → GsWFW (k + 1) v.2.2 →
        Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) ∧
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt k) j.2.1) ∧
      (Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) j.2.2.1 ∧ ShTrackWF ℓ j.2.2.1))
    (KESuppNF.of_qFree rfl fun | .cons _ (.cons _ _), hp => ⟨⟨hp.2, hp.1.2.1.1⟩, hp.1.2.2⟩) ?_
  exact KSuppNF.and
    (finishHaltedSendBody_gsShp q k fun _ hp => hp.2.1)
    (finishHaltedSendBody_shShp hWin q k fun _ hp => hp.2.2)

private theorem drSendStage_pos_bounds {k : ℕ} {s1 : (gsAtomicTy ℓ Pt).denote}
    (hs1 : EpMgmtShp ℓ k s1) (p0 : Bool) :
    (if p0 = true then s1.2.2.2.1.2 else s1.2.2.2.1.1) ≤ (k + 1) + 2 ^ 32 ∧
    (if p0 = true then s1.2.2.2.2.1.2 else s1.2.2.2.2.1.1) + 1 ≤ (k + 1) + 2 ^ 32 := by
  have hep := hs1.1.2.2.2.1; have hidx := hs1.2.1
  cases p0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    [exact ⟨hep.1, cap_succ_le_succ hidx.1⟩; exact ⟨hep.2, cap_succ_le_succ hidx.2⟩]

private theorem drSendStage_call_shp (hWin : RAMWordWindow w) {inT : Ty (e2eSig ℓ)} (k : ℕ)
    (P : Env (liftCtx (Pt := Pt) [e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, inT]) → Prop)
    (recE : Expr (drOO ℓ MP) [.prod EG (EB 32), e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, inT] (e2eGsTy ℓ))
    (hqf : qFree (modelRawTbl ℓ Pt (_root_.SignalPqxdh.keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (.some (.pair (.fst .v3) (.pair (.snd .v0) recE)))) = true)
    (hrec : ∀ ρ, P (envTl ρ) →
      ((liftE2EExpr (Pt := Pt) (.snd (.v0 : Expr (drOO ℓ MP)
        [.prod EG (EB 32), e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, inT] (.prod EG (EB 32))))).eval ρ).length ≤
        2 * ℓ + 130000 →
      GsWFW (k + 1) ((liftE2EExpr (Pt := Pt) recE).eval ρ) →
      Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) ((liftE2EExpr (Pt := Pt) recE).eval ρ)) :
    KSuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (.bind (liftE2ECoinComp KI rfl (wk1Comp (drSendStageCallC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)))
        (.ret (liftE2EExpr (Pt := Pt) (.some (.pair (.fst .v3) (.pair (.snd .v0) recE))))))
      (fun _ (o : Option (BitVec 512 × (Bytes × (gsAtomicTy ℓ Pt).denote))) =>
        ∀ v, o = some v → GsWFW (k + 1) v.2.2 → Sat (aEnc ℓ Pt) (gsAtomicTy ℓ Pt) (gsShpK ℓ Pt (k + 1)) v.2.2) := by
  refine KSuppNF.bind (Ra := fun _ (y : (liftTy (Pt := Pt) (.prod EG (EB 32))).denote) =>
      y.2.length ≤ 2 * ℓ + 130000) ?_ ?_
  · rw [liftE2ECoinComp_wk1Comp KI rfl]
    exact (KSuppNF.wk1Comp (drSendStageCall_wire
      (fun P e => @drSend_wire S ℓ w Pt _ MP cap ⟨MP.sp.lam⟩ ⟨MP.sp.lam⟩ hWin _ P e)
      (P := fun _ => True))).conseq (fun _ _ => trivial) fun _ _ _ h => h
  · exact KESuppNF.of_qFree hqf fun ρ hp v hv hWFW => by
      have hvv : v.2.2 = (liftE2EExpr (Pt := Pt) recE).eval ρ := by cases hv; rfl
      rw [hvv] at hWFW ⊢
      exact hrec ρ hp.1 (by cases ρ; exact hp.2) hWFW

theorem trArmShp [Inhabited Pt] [Zero Pt] {hWin : RAMWordWindow w} :
    TrArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  unfold haltedDrTrArmC
  refine sendArm_close hWin q k hin (drTrSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep) ?_
  dsimp only [drTrSendStageC, liftE2ECoinComp]
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt
    (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 → EpMgmtShp ℓ k s1)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp s1 hs1 =>
      sat_e2eEpMgmtE (MP := MP) (2 + 1) qep (Γ := [e2eCoinsBadT ℓ, e2eTrInTy ℓ])
        (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ (by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp) hs1)
    ksRetNone (ksBindT (drSendStage_call_shp hWin k _ _ (qFree_lift_noOp _ rfl) fun ρ hp hct hWFW => by
      let Γr : List (Ty (e2eSig ℓ)) := [.prod EG (EB 32), e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eTrInTy ℓ]
      let posE : Expr (drOO ℓ MP) Γr posTy := .pair (.fst (.snd .v4))
        (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4))) (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1)))
      have hs1 : EpMgmtShp ℓ k ((liftE2EExpr (Pt := Pt) (.v2 : Expr (drOO ℓ MP) Γr (e2eGsTy ℓ))).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2 _ rfl
      have hpos : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.1 ≤ (k + 1) + 2 ^ 32 ∧
          ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.2 ≤ (k + 1) + 2 ^ 32 := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨c, _⟩⟩⟩⟩⟩; exact drSendStage_pos_bounds hs1 c.2.1
      exact sat_e2eRecordE (MP := MP) (Γ := Γr) hk q (2 + 1) .v2 (.fst (.snd .v4)) (.fst .v0)
        posE (.fst (.snd (.snd .v4))) (.snd .v0) (.bool false) ρ hs1 hpos.1 hpos.2 hct hWFW))))

theorem chArmShp {hWin : RAMWordWindow w} : ChArmShp S ℓ Pt MP w hWin cap := by
  intro k q qep _ hk Γ P gsE shE argE hin
  unfold haltedDrChArmC
  refine sendArm_close hWin q k hin (drChSendStageC MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT q (2 + 1) qep) ?_
  dsimp only [drChSendStageC, liftE2ECoinComp]
  refine ksIteT ksRetNone (ksBindT (KSuppNF.caseOpt
    (Re := fun _ (o : Option (gsAtomicTy ℓ Pt).denote) => ∀ s1, o = some s1 → EpMgmtShp ℓ k s1)
    (KESuppNF.of_qFree (qFree_lift_noOp _ rfl) fun ρ hp s1 hs1 =>
      sat_e2eEpMgmtE (MP := MP) (2 + 1) qep (Γ := [e2eCoinsBadT ℓ, e2eChInTy ℓ])
        (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ (by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp) hs1)
    ksRetNone (ksIteT ksRetNone (ksBindT (drSendStage_call_shp hWin k _ _ (qFree_lift_noOp _ rfl) fun ρ hp hct hWFW => by
      let Γr : List (Ty (e2eSig ℓ)) := [.prod EG (EB 32), e2eSendCallInTy ℓ, e2eGsTy ℓ, e2eCoinsBadT ℓ, e2eChInTy ℓ]
      let posE : Expr (drOO ℓ MP) Γr posTy := .pair (.fst (.snd .v4))
        (.pair (pGet (e2eGsEpoch .v2) (.fst (.snd .v4))) (.add (pGet (e2eGsIdx .v2) (.fst (.snd .v4))) (.nat 1)))
      have hs1 : EpMgmtShp ℓ k ((liftE2EExpr (Pt := Pt) (.v2 : Expr (drOO ℓ MP) Γr (e2eGsTy ℓ))).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2 _ rfl
      have hpos : ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.1 ≤ (k + 1) + 2 ^ 32 ∧
          ((liftE2EExpr (Pt := Pt) posE).eval ρ).2.2 ≤ (k + 1) + 2 ^ 32 := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨c, _⟩⟩⟩⟩⟩; exact drSendStage_pos_bounds hs1 c.2.1
      exact sat_e2eRecordE (MP := MP) (Γ := Γr) hk q (2 + 1) .v2 (.fst (.snd .v4)) (.fst .v0)
        posE (.ite (e2eGsB (.fst .v4)) (.fst (.snd (.snd (.snd .v4)))) (.fst (.snd (.snd .v4))))
        (.snd .v0) (.bool true) ρ hs1 hpos.1 hpos.2 hct hWFW)))))

end SendArms

/-! ## §5. Pre-Side Glue, `inlRetE_sat`, & `finRetE_shp` -/

section GlueInlFin

private theorem foldr_opt_mem {α β : Type} (f : α → β → β) (g : β → Option α) (init : β)
    (hinit : g init = none) (hf : ∀ x acc, g (f x acc) = some x ∨ g (f x acc) = g acc) :
    ∀ (xs : List α) (y : α), g (xs.foldr f init) = some y → y ∈ xs
  | [], _, h => by simp only [List.foldr_nil, hinit] at h; cases h
  | x :: xs, y, h => by
    rw [List.foldr_cons] at h
    rcases hf x (xs.foldr f init) with hx | hx <;> rw [hx] at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (foldr_opt_mem f g init hinit hf xs y h)

private theorem ite_some_or {α : Type} (c : Prop) [Decidable c] (x : α) (o : Option α) :
    (if c then some x else o) = some x ∨ (if c then some x else o) = o := by
  by_cases hc : c <;> simp [hc]

private theorem atomicListGetOptE_mem {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (ρ : Env Γ) {x : t.denote}
    (h : (atomicListGetOptE K lE iE).eval ρ = some x) : x ∈ lE.eval ρ :=
  List.mem_of_mem_take (foldr_opt_mem _ Prod.snd _ rfl (fun _ _ => ite_some_or _ _ _) _ x h)

@[expose] def SessArmOK (ℓ : ℕ) {Pt : Type} [BitCodec Pt] (k : ℕ)
    (sh : (sessHTy ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ k) sh ∧ ShTrackWF ℓ sh

@[expose] def StepShpPre3 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (K u k_sh : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  (∀ d ∈ s.1.2.2.2.1, ∀ gs ∈ d.2.2.2.2.2,
    Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt K) gs ∧ GsWFW u gs) ∧
  (∀ sh ∈ s.2, SessArmOK ℓ k_sh sh)

@[expose] def StepShpPre (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (k : ℕ)
    (s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote) : Prop :=
  StepShpPre3 S ℓ Pt k k k s

theorem stepShpPre_of_reach {S : Setup} {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {nIO : ℕ} {b : QueryBudget} {qS qTot m : ℕ}
    {s : (drvTy S ℓ Pt).denote × List (sessHTy ℓ Pt).denote}
    (hS : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (qTot - m)) s)
    (hR : KindReachSem S ℓ b qS qTot m s) : StepShpPre S ℓ Pt (qTot - m) s := by
  obtain ⟨-, hgs, -, hsh⟩ := hR
  refine ⟨fun d hd gs hg => ⟨?_, hgs d hd gs hg⟩, fun sh h => ⟨hS.2.2 sh h, hsh sh h⟩⟩
  have hd' := (hS.1.2.2.2.1.2 d hd).2.2.2.2.2
  rw [Option.mem_def] at hg; rw [hg] at hd'; exact hd'

section TrackGlue
variable {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
  {MP : ModelPrimArgs ℓ Pt}

private def trk0 (t : Ty (atomicSig ℓ Pt)) (v : t.denote) : Prop :=
  Sat (aEnc ℓ Pt) t (kindUniformShp (2 * ℓ + 130000) (18 * ℓ + 2 ^ 21) 0 (0 + 2 ^ 32) t) v

private theorem initV1Atomic_len (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (isAlice : Bool)
    (pqrKeyE : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (BV256 (ℓ := ℓ) (Pt := Pt))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (initV1BraidStE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) isAlice pqrKeyE)
      (fun _ y => y.length ≤ 2 ^ 17) := by
  unfold initV1BraidStE
  refine KESuppNF.caseOpt
    (Re := fun _ (o : (Ty.opt (Ty.opt (B (ℓ := ℓ) (Pt := Pt) 32))).denote) =>
      ∀ bs, o = some (some bs) → bs.length ≤ 2 ^ 17) ?_
    (KESuppNF.of_qFree rfl fun _ _ => Nat.zero_le _)
    (KESuppNF.of_qFree rfl fun | .cons none _, _ => Nat.zero_le _ | .cons (some bs) _, h => h.2 bs rfl)
  refine KESuppNF.snd (KESuppNF.tabledOp_ans hWin
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl .spqrNegotiateInit)))) rfl _ (by trivial) (kET _)
      fun _ _ _ _ y hy bs hbs => ?_)
  obtain ⟨_, _⟩ := y; change _ = some (some bs) at hbs; subst hbs
  exact v1_len_le_of_cap20 (bytes_len_le_of_sat (ℓ := ℓ) (Pt := Pt) bs (hy rfl).2.2)

private theorem initTrackZero_shp (hWin : RAMWordWindow w) {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      ((stOps ℓ MP).initTrackZeroE (Γ := Γ))
      (fun _ sh => Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ 0) sh ∧ ShTrackWF ℓ sh) := by
  change KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
    (initKemFailSessionTrackE (e2eEmbed ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) _) _
  unfold initKemFailSessionTrackE initKemFailTrackE
  refine KESuppNF.pair
    (Ra := fun _ (t : (kemTrackT ℓ Pt).denote) => trk0 _ t ∧ (t.2.2.1.1.length ≤ 2 ^ 17 ∧ t.2.2.1.2.length ≤ 2 ^ 17))
    (Rb := fun _ l => l = []) ?_ (KESuppNF.of_qFree rfl fun _ _ => rfl)
    fun _ _ _ _ ha hb => by
      subst hb; exact ⟨⟨ha.1, Nat.zero_le _, fun _ h => nomatch h⟩, ha.2, fun _ h => nomatch h⟩
  refine KESuppNF.letE (Ra := fun _ _ => True) (kET _) ?_
  refine KESuppNF.pair (Ra := fun _ => trk0 _)
    (Rb := fun _ (t : (Ty.prod _ (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32)
      (B (ℓ := ℓ) (Pt := Pt) 32)) _)).denote) =>
      trk0 _ t ∧ (t.2.1.1.length ≤ 2 ^ 17 ∧ t.2.1.2.length ≤ 2 ^ 17))
    (KESuppNF.of_qFree rfl fun _ _ => sat_u64_kem _) ?_ fun _ _ _ _ ha hb => ⟨⟨ha, hb.1⟩, hb.2⟩
  refine KESuppNF.pair (Ra := fun _ => trk0 _)
    (Rb := fun _ (t : (Ty.prod (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)) _).denote) =>
      trk0 _ t ∧ (t.1.1.length ≤ 2 ^ 17 ∧ t.1.2.length ≤ 2 ^ 17))
    (KESuppNF.of_qFree rfl fun _ _ => trivial) ?_ fun _ _ _ _ ha hb => ⟨⟨ha, hb.1⟩, hb.2⟩
  refine KESuppNF.pair
    (Ra := fun _ (t : (Ty.prod (B (ℓ := ℓ) (Pt := Pt) 32) (B (ℓ := ℓ) (Pt := Pt) 32)).denote) =>
      trk0 _ t ∧ (t.1.length ≤ 2 ^ 17 ∧ t.2.length ≤ 2 ^ 17))
    (Rb := fun _ => trk0 _) ?_
    (KESuppNF.of_qFree rfl fun _ _ =>
      ⟨⟨Nat.zero_le _, fun _ h => nomatch h⟩, ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩, trivial⟩)
    fun _ _ _ _ ha hb => ⟨⟨ha.1, hb⟩, ha.2⟩
  exact KESuppNF.pair (initV1Atomic_len hWin true _) (initV1Atomic_len hWin false _)
    fun _ _ _ _ h₁ h₂ => ⟨⟨sat_bytes32_kem _ h₁ (by omega) (by omega),
      sat_bytes32_kem _ h₂ (by omega) (by omega)⟩, h₁, h₂⟩

theorem trackE_shp (hWin : RAMWordWindow w) {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget)
    (qSt k : ℕ) (Q : Env (trkCtx S ℓ Pt Γ') → Prop)
    (hQ : ∀ ρ3, Q ρ3 → ∀ sh ∈ (envHd (envTl (envTl ρ3))).1.2, SessArmOK ℓ k sh) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) Q
      (trackE (MP := MP) Γ' b qSt) (fun _ sh => SessArmOK ℓ k sh) := by
  unfold trackE
  exact KESuppNF.caseOpt
    (Re := fun (ρ : Env (trkCtx S ℓ Pt Γ')) (o : Option (sessHTy ℓ Pt).denote) =>
      ∀ x, o = some x → x ∈ (envHd (envTl (envTl ρ))).1.2)
    (KESuppNF.of_qFree rfl fun
      | .cons _ (.cons _ (.cons _ _)), _, _, hx => atomicListGetOptE_mem _ _ _ _ hx)
    ((initTrackZero_shp hWin).conseq (fun _ _ => trivial) fun _ _ _ h =>
      ⟨sat_mono (aEnc ℓ Pt) _ _ _ _ (kindSessHShp_le ℓ (Nat.zero_le k)) h.1, h.2⟩)
    (KESuppNF.of_qFree rfl fun | .cons x ρ, h => hQ ρ h.1 x (h.2 x rfl))

theorem trackE_shp_step3 (hWin : RAMWordWindow w) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (b : QueryBudget) (qSt K u k_sh : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → StepShpPre3 S ℓ Pt K u k_sh (envHd (envTl ρ))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fun ρ3 => ((P (envTl (envTl (envTl ρ3))) ∧
          envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
        envHd (envTl ρ3) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl ρ3))) ∧
        envHd (envTl ρ3) = .inr (envHd ρ3))
      (trackE (MP := MP) Γ' b qSt) (fun _ sh => SessArmOK ℓ k_sh sh) := by
  refine trackE_shp hWin b qSt k_sh _ fun
    | .cons _ (.cons _ (.cons top ρ)), ⟨⟨⟨hPρ, htop⟩, _⟩, _⟩ => by
      change top = (topE (MP := MP) Γ').eval ρ at htop; subst htop
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact (hP _ hPρ).2

theorem trackE_shp_step (hWin : RAMWordWindow w) {Γ' : List (Ty (atomicSig ℓ Pt))}
    (b : QueryBudget) (qSt k : ℕ) (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → StepShpPre S ℓ Pt k (envHd (envTl ρ))) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap)
      (fun ρ3 => ((P (envTl (envTl (envTl ρ3))) ∧
          envHd (envTl (envTl ρ3)) = (topE (MP := MP) Γ').eval (envTl (envTl (envTl ρ3)))) ∧
        envHd (envTl ρ3) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl ρ3))) ∧
        envHd (envTl ρ3) = .inr (envHd ρ3))
      (trackE (MP := MP) Γ' b qSt) (fun _ sh => SessArmOK ℓ k sh) :=
  trackE_shp_step3 hWin b qSt k k k P hP

omit [Inhabited Pt] [Zero Pt] in
theorem armShpIn3_of_stepArmPre {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt K u k_sh : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → StepShpPre3 S ℓ Pt K u k_sh (envHd (envTl ρ)))
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h : StepArmPre (MP := MP) P (fun _ sh => SessArmOK ℓ k_sh sh) b qSt ρ4) :
    ArmShpIn3 ℓ K u k_sh (envHd (envTl ρ4)).1 (envHd ρ4) := by
  rcases ρ4 with _ | ⟨sh, _ | ⟨act, _ | ⟨po, _ | ⟨top, ρ⟩⟩⟩⟩
  obtain ⟨hPρ, htop, hpo, hinr, hsh⟩ := (stepArmPre_cons P _ b qSt sh act po top ρ).1 h
  obtain ⟨hmem, hg⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act (hpo.symm.trans hinr)
  subst htop; rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
  exact ⟨(hP _ hPρ).1 _ hmem act.1 hg, hsh⟩

omit [Inhabited Pt] [Zero Pt] in
theorem armShpIn_of_stepArmPre {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt k : ℕ)
    (P : Env (stepCtx S ℓ Pt Γ') → Prop)
    (hP : ∀ ρ, P ρ → StepShpPre S ℓ Pt k (envHd (envTl ρ)))
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (h : StepArmPre (MP := MP) P (fun _ sh => SessArmOK ℓ k sh) b qSt ρ4) :
    ArmShpIn ℓ k (envHd (envTl ρ4)).1 (envHd ρ4) :=
  armShpIn3_of_stepArmPre b qSt k k k P hP ρ4 h

end TrackGlue

private theorem foldr_set_sub {α : Type} (val : α) (F : α → ℕ × List α → ℕ × List α)
    (hF : ∀ x acc, ∃ z, F x acc = (acc.1 + 1, z :: acc.2) ∧ (z = x ∨ z = val)) :
    ∀ xs : List α, (xs.foldr F (0, [])).2.length = xs.length ∧
      ∀ z ∈ (xs.foldr F (0, [])).2, z ∈ xs ∨ z = val
  | [] => ⟨rfl, fun _ h => nomatch h⟩
  | x :: xs => by
    obtain ⟨ih1, ih2⟩ := foldr_set_sub val F hF xs
    obtain ⟨z, hz, hzx⟩ := hF x (xs.foldr F (0, []))
    rw [List.foldr_cons, hz]
    refine ⟨by simp only [List.length_cons, ih1], fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases hzx with rfl | rfl
      · exact Or.inl List.mem_cons_self
      · exact Or.inr rfl
    · exact (ih2 u hu).imp_left (List.mem_cons_of_mem _)

private theorem foldr_take_set_sub {α : Type} (K : ℕ) (L : List α) (val : α)
    (F : α → ℕ × List α → ℕ × List α)
    (hF : ∀ x acc, ∃ z, F x acc = (acc.1 + 1, z :: acc.2) ∧ (z = x ∨ z = val)) :
    ((L.take K).foldr F (0, [])).2.length ≤ L.length ∧
      ∀ z ∈ ((L.take K).foldr F (0, [])).2, z ∈ L ∨ z = val := by
  obtain ⟨h1, h2⟩ := foldr_set_sub val F hF (L.take K)
  exact ⟨by rw [h1, List.length_take]; omega, fun z hz => (h2 z hz).imp_left List.mem_of_mem_take⟩

private theorem ite_bool_or {α : Type} (c : Bool) (a b : α) :
    (if c = true then a else b) = b ∨ (if c = true then a else b) = a := by
  cases c <;> simp

theorem atomicListSetE_sub {S₀ : Sig} {O : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (xE : Expr O Γ t) (ρ : Env Γ) :
    ((atomicListSetE K lE iE xE).eval ρ).length ≤ (lE.eval ρ).length ∧
      ∀ z ∈ (atomicListSetE K lE iE xE).eval ρ, z ∈ lE.eval ρ ∨ z = xE.eval ρ := by
  dsimp only [atomicListSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get]
  exact foldr_take_set_sub K (lE.eval ρ) (xE.eval ρ) _ (fun _ _ => ⟨_, rfl, ite_bool_or _ _ _⟩)

section InlFin
variable {S : Setup} {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

private theorem listSetE_sub {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (K : ℕ) (lE : Expr O Γ (.list t)) (iE : Expr O Γ .nat) (valE : Expr O Γ t) (ρ : Env Γ) :
    ((listSetE K lE iE valE).eval ρ).length ≤ (lE.eval ρ).length ∧
      ∀ z ∈ (listSetE K lE iE valE).eval ρ, z ∈ lE.eval ρ ∨ z = valE.eval ρ := by
  dsimp only [listSetE, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.eval, Env.get]
  exact foldr_take_set_sub K (lE.eval ρ) (valE.eval ρ) _ (fun _ _ => ⟨_, rfl, ite_bool_or _ _ _⟩)

private theorem ite_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ} {v : t.denote}
    (h : (Expr.ite c a b).eval ρ = v) : a.eval ρ = v ∨ b.eval ρ = v := by
  change (if c.eval ρ then a.eval ρ else b.eval ρ) = v at h
  cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact Or.inr h
  · exact Or.inl h

private theorem caseOpt_inv {O : Ops (e2eSig ℓ)} {Γ : List (Ty (e2eSig ℓ))} {t u : Ty (e2eSig ℓ)}
    {o : Expr O Γ (.opt t)} {n : Expr O Γ u} {sE : Expr O (t :: Γ) u} {ρ : Env Γ} {v : u.denote}
    (h : (Expr.caseOpt o n sE).eval ρ = v) :
    n.eval ρ = v ∨ ∃ y, o.eval ρ = some y ∧ sE.eval (.cons y ρ) = v := by
  cases ho : o.eval ρ with
  | none => left; simpa only [Expr.eval, ho] using h
  | some y => right; exact ⟨y, rfl, by simpa only [Expr.eval, ho] using h⟩

private def unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) : t.denote :=
  cast (liftTy_denote_eq t) y

private theorem liftVal_unliftVal {t : Ty (e2eSig ℓ)} (y : (liftTy (Pt := Pt) t).denote) :
    liftVal (Pt := Pt) (unliftVal y) = y :=
  eq_of_heq ((liftVal_heq (unliftVal y)).trans (cast_heq (liftTy_denote_eq t) y))

private theorem liftVal_fst {t u : Ty (e2eSig ℓ)} (p : (Ty.prod t u).denote) :
    (liftVal (Pt := Pt) p).1 = liftVal (Pt := Pt) p.1 := by obtain ⟨_, _⟩ := p; rfl

private theorem liftVal_snd {t u : Ty (e2eSig ℓ)} (p : (Ty.prod t u).denote) :
    (liftVal (Pt := Pt) p).2 = liftVal (Pt := Pt) p.2 := by obtain ⟨_, _⟩ := p; rfl

private theorem liftVal_list {t : Ty (e2eSig ℓ)} (l : (Ty.list t).denote) :
    liftVal (Pt := Pt) l = l.map (liftVal (Pt := Pt)) := rfl

private theorem kindDrvShpK_le (S : Setup) (ℓ nIO : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {Pt : Type} :
    Shp.Le (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k₁) (kindDrvShpK S ℓ nIO k₂) :=
  let hs := fun t : Ty (atomicSig ℓ Pt) => kindUniformShp_le (S₀ := atomicSig ℓ Pt) le_rfl le_rfl hk le_rfl t
  let hw := fun t : Ty (atomicSig ℓ Pt) => kindUniformShp_le (S₀ := atomicSig ℓ Pt) le_rfl le_rfl hk le_rfl t
  let hg := fun t : Ty (atomicSig ℓ Pt) =>
    kindUniformShp_le (S₀ := atomicSig ℓ Pt) le_rfl le_rfl hk (Nat.add_le_add_right hk (2 ^ 32)) t
  let h0 := fun t : Ty (atomicSig ℓ Pt) => kindUniformShp_le (S₀ := atomicSig ℓ Pt) le_rfl le_rfl le_rfl le_rfl t
  ⟨⟨⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _⟩, ⟨hk, hs _, hw _, hs _⟩⟩,
    ⟨hk, hs _⟩, ⟨⟨hk, hs _⟩, ⟨hk, hs _⟩⟩, ⟨hk, hs _, hs _, hs _, hs _, hs _, hg _⟩,
    ⟨hk, hs _⟩, h0 _, trivial, trivial⟩

theorem finish_eval_facts (nI : ℕ) (x : (finishLocalSmInTy S ℓ).denote)
    (r : (e2eDrvStateTy S ℓ).denote)
    (hr : (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) nI).eval (.cons x .nil) = r) :
    r.1 = x.1.1 ∧ r.2.1 = x.1.2.1 ∧ r.2.2.1 = x.1.2.2.1 ∧ r.2.2.2.2.2 = x.1.2.2.2.2.2 ∧
      (r.2.2.2.1.length ≤ x.1.2.2.2.1.length ∧
        ∀ z ∈ r.2.2.2.1, z ∈ x.1.2.2.2.1 ∨
          z = (x.2.2.1.1.1, (x.2.2.1.1.2.1, (x.2.2.1.1.2.2.1, (x.2.2.1.1.2.2.2.1,
            (x.2.2.1.1.2.2.2.2.1, some x.2.2.2.2.2)))))) ∧
      (r.2.2.2.2.1.length ≤ x.1.2.2.2.2.1.length ∧
        ∀ z ∈ r.2.2.2.2.1, z ∈ x.1.2.2.2.2.1 ∨ z = x.2.2.1.2.1 ∨
          z = (true, (x.2.2.1.2.2, x.2.2.1.2.1.2.2))) := by
  subst hr
  refine ⟨rfl, rfl, rfl, rfl, listSetE_sub _ _ _ _ _, (listSetE_sub _ _ _ _ _).1, fun z hz => ?_⟩
  rcases (listSetE_sub _ _ _ _ _).2 z hz with h | rfl
  · exact Or.inl h
  · exact Or.inr (ite_bool_or _ _ _)

private theorem prepLocalSmE2EE_eval_inr_meta_mem (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote) (p : (Ty.prod (e2eGsTy ℓ)
      (.prod CryptoVerification.E2E.Costed.smQT (prepLocalSmCtxTy S ℓ))).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inr p) :
    p.2.2.2.1 ∈ x.1.2.2.2.2.1 := by
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, hmt, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases ite_inv h with h | h; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · exact (Sum.inl_ne_inr h).elim
  obtain rfl := Sum.inr.inj h
  exact listGetOptE_eval_mem _ _ _ _ hmt

theorem appLiftPrep_inr_meta_mem (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (e2eGsTy ℓ)
      (.prod CryptoVerification.E2E.Costed.smQT (prepLocalSmCtxTy S ℓ)))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inr pa) :
    pa.2.2.2.1 ∈ (argE.eval ρ).1.2.2.2.2.1 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h; rw [← hx]
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h ⊢
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inl _ => rw [hr] at h; cases h
  | inr p =>
    rw [hr] at h; obtain rfl := Sum.inr.inj h
    have hmem := prepLocalSmE2EE_eval_inr_meta_mem qStart nCorr nPrins x p hr
    obtain ⟨_, _, _, _, _⟩ := p; obtain ⟨⟨_, _, _, _, _, _⟩, _⟩ := x
    exact List.mem_map_of_mem hmem

@[expose] def InlSt (S : Setup) (ℓ : ℕ) (s st : (e2eDrvStateTy S ℓ).denote) : Prop :=
  ∃ ms : List (e2eInstMetaTy S ℓ).denote,
    st = (s.1, (s.2.1, (s.2.2.1, (s.2.2.2.1, (ms, s.2.2.2.2.2))))) ∧
    ms.length ≤ s.2.2.2.2.1.length ∧
    ∀ z ∈ ms, z ∈ s.2.2.2.2.1 ∨ ∃ im ∈ s.2.2.2.2.1, z = (true, (true, im.2.2))

theorem prepLocalSmE2EE_eval_inl_st (qStart nCorr nPrins : ℕ)
    (x : (prepLocalSmInTy S ℓ).denote)
    (p : (Ty.prod (CryptoVerification.E2E.Costed.smRT CryptoVerification.E2E.Costed.GhostStT)
      (e2eDrvStateTy S ℓ)).denote)
    (h : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) = .inl p) :
    InlSt S ℓ x.1 p.2 := by
  have hRefl : ∀ s, InlSt S ℓ s s := fun s => ⟨_, rfl, le_rfl, fun _ hz => Or.inl hz⟩
  unfold prepLocalSmE2EE at h
  rcases ite_inv h with h | h; · obtain rfl := Sum.inl.inj h; exact hRefl _
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; exact hRefl _
  rcases caseOpt_inv h with h | ⟨mt, hmt, h⟩; · obtain rfl := Sum.inl.inj h; exact hRefl _
  rcases ite_inv h with h | h
  · obtain rfl := Sum.inl.inj h
    obtain ⟨hlen, hsub⟩ := listSetE_sub qStart _ _
      (setInstMetaAcceptE (S := S) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
        .v1 (.bool true)) _
    exact ⟨_, rfl, hlen, fun z hz => (hsub z hz).imp id fun h => ⟨mt, listGetOptE_eval_mem _ _ _ _ hmt, h⟩⟩
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; exact hRefl _
  rcases caseOpt_inv h with h | ⟨_, -, h⟩; · obtain rfl := Sum.inl.inj h; exact hRefl _
  exact (Sum.inr_ne_inl h).elim

private theorem appLiftPrep_inl_sat [BitCodec Pt] (ops : HaltedDrStepOps ℓ Pt P C K decT encT)
    {Γ : List (Ty (atomicSig ℓ Pt))} (qStart nCorr nPrins nIO k : ℕ)
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) (prepLocalSmInTy S ℓ)))
    (ρ : Env Γ)
    (pa : (liftTy (Pt := Pt) (Ty.prod (CryptoVerification.E2E.Costed.smRT
      CryptoVerification.E2E.Costed.GhostStT) (e2eDrvStateTy S ℓ))).denote)
    (h : (ops.appLiftE (prepLocalSmE2EE (S := S) qStart nCorr nPrins) argE).eval ρ = .inl pa)
    (hs : Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k) (argE.eval ρ).1) :
    Sat (aEnc ℓ Pt) (drvTy S ℓ Pt) (kindDrvShpK S ℓ nIO k) pa.2 := by
  have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ)
  rw [ops.appLiftE_eval _ argE ρ (unliftVal (argE.eval ρ)) hx.symm] at h; rw [← hx] at hs
  generalize unliftVal (Pt := Pt) (argE.eval ρ) = x at h hs
  cases hr : (prepLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) qStart nCorr nPrins).eval (.cons x .nil) with
  | inr _ => rw [hr] at h; cases h
  | inl p =>
    rw [hr] at h; obtain rfl := Sum.inl.inj h
    obtain ⟨ms, hst, hlen, hmem⟩ := prepLocalSmE2EE_eval_inl_st qStart nCorr nPrins x p hr
    obtain ⟨_, _⟩ := p; obtain ⟨⟨_, _, _, _, metas, _⟩, _⟩ := x
    dsimp only at hst hlen hmem; subst hst
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, hs.2.2.2.2.2⟩
    obtain ⟨hl, he⟩ := hs.2.2.2.2.1
    simp only [liftVal, List.length_map] at hl he ⊢
    refine ⟨by simpa only [List.length_map] using hlen.trans hl, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rcases hmem y hy with h | ⟨⟨_, _, _⟩, him, rfl⟩
    · exact he _ (List.mem_map_of_mem h)
    · exact ⟨trivial, trivial, (he _ (List.mem_map_of_mem him)).2.2⟩

theorem inlRetE_sat [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt} {Γ' : List (Ty (atomicSig ℓ Pt))}
    (nIO : ℕ) (b : QueryBudget) (qSt k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (ans po top)
    (ρ : Env (stepCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k₁) (ρ.get (.succ .zero)))
    (htop : top = (topE (MP := MP) Γ').eval ρ)
    (hpo : po = (prepE (MP := MP) Γ' b qSt).eval (.cons top ρ)) (hinl : po = .inl ans) :
    Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k₂)
      ((inlRetE (MP := MP) Γ').eval (.cons ans (.cons po (.cons top ρ)))).2 := by
  refine sat_mono (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k₁) (kindReachShp S ℓ nIO k₂) _
    ⟨kindDrvShpK_le S ℓ nIO hk, hk, kindSessHShp_le ℓ hk⟩ ?_
  subst htop; rw [hinl] at hpo
  exact ⟨appLiftPrep_inl_sat _ _ _ _ nIO k₁ _ _ ans hpo.symm hσ.1, hσ.2⟩

private theorem fin_core [BitCodec Pt] (nI nIO k : ℕ) (b : QueryBudget) (qStart qTot m : ℕ)
    (hk : qTot - m = k + 1) (x : (finishLocalSmInTy S ℓ).denote)
    (σ : (drvTy S ℓ Pt).denote) (sess : List (sessHTy ℓ Pt).denote)
    (c : (liftTy (Pt := Pt) (prepLocalSmCtxTy S ℓ)).denote) (G : (gsAtomicTy ℓ Pt).denote)
    (hx1 : liftVal (Pt := Pt) x.1 = σ) (hxc : liftVal (Pt := Pt) x.2.2.1 = c)
    (hxg : liftVal (Pt := Pt) x.2.2.2.2.2 = G)
    (hd : c.1 ∈ σ.2.2.2.1) (hm : c.2.1 ∈ σ.2.2.2.2.1)
    (sh' : (sessHTy ℓ Pt).denote) (sess' : List (sessHTy ℓ Pt).denote)
    (hsl : sess'.length ≤ sess.length) (hsm : ∀ z ∈ sess', z ∈ sess ∨ z = sh')
    (hσ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k) (σ, sess))
    (hG : GsWFW (k + 1) G → Sat (aEnc ℓ Pt) _ (gsShpK ℓ Pt (k + 1)) G)
    (hS : ShTrackWF ℓ sh' → Sat (aEnc ℓ Pt) _ (kindSessHShp ℓ (k + 1)) sh')
    (Fv : (drvTy S ℓ Pt).denote)
    (hFv : Fv = liftVal (Pt := Pt) ((finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C)
      (K := K) (decT := decT) (encT := encT) nI).eval (.cons x .nil))) :
    KindReachSem S ℓ b qStart qTot m (Fv, sess') →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (k + 1)) (Fv, sess') := by
  rintro ⟨-, hgs, -, htr⟩; rw [hk] at hgs
  generalize hr : (finishLocalSmE2EE (S := S) (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
    (encT := encT) nI).eval (.cons x .nil) = r at hFv
  obtain ⟨hF1, hF2, hF3, hF6, ⟨hIl, hI⟩, ⟨hMl, hM⟩⟩ := finish_eval_facts nI x r hr
  subst hFv hx1 hxc hxg; obtain ⟨hσd, hσs⟩ := hσ
  have hle : k ≤ k + 1 := Nat.le_succ k
  have hσd' := sat_mono (aEnc ℓ Pt) _ _ _ _ (kindDrvShpK_le S ℓ nIO hle) hσd
  obtain ⟨hA, hCp, hAdv, ⟨hIl', hI'⟩, ⟨hMl', hM'⟩, hT⟩ := hσd'
  dsimp only [kindReachShp]
  refine ⟨⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩,
    hsl.trans (hσs.1.trans hle), fun z hz => (hsm z hz).elim
      (fun h => sat_mono (aEnc ℓ Pt) _ _ _ z (kindSessHShp_le ℓ hle) (hσs.2 z h))
      (fun h => by subst h; exact hS (htr z hz))⟩
  · simpa only [liftVal_fst, hF1] using hA
  · simpa only [liftVal_fst, liftVal_snd, hF2] using hCp
  · simpa only [liftVal_fst, liftVal_snd, hF3] using hAdv
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.length_map] at hIl' ⊢; exact hIl.trans hIl'
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.mem_map]
    rintro z ⟨w, hw, rfl⟩
    rcases hI w hw with h | rfl
    · exact hI' _ (by simp only [liftVal_fst, liftVal_snd, liftVal_list]; exact List.mem_map_of_mem h)
    · have hD' := sat_mono (aEnc ℓ Pt) _ _ _ _
        (kindDrvShpK_le S ℓ nIO hle (Pt := Pt)).2.2.2.1.2 (hσd.2.2.2.1.2 _ hd)
      rw [liftVal_fst] at hD'
      refine ⟨hD'.1, hD'.2.1, hD'.2.2.1, hD'.2.2.2.1, hD'.2.2.2.2.1, hG ?_⟩
      exact hgs _ (by simp only [liftVal_snd, liftVal_fst, liftVal_list]; exact List.mem_map_of_mem hw)
        _ rfl
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.length_map] at hMl' ⊢; exact hMl.trans hMl'
  · simp only [liftVal_fst, liftVal_snd, liftVal_list, List.mem_map]
    rintro z ⟨w, hw, rfl⟩
    rcases hM w hw with h | rfl | rfl
    · exact hM' _ (by simp only [liftVal_fst, liftVal_snd, liftVal_list]; exact List.mem_map_of_mem h)
    · exact hM' _ hm
    · have hM0' := sat_mono (aEnc ℓ Pt) _ _ _ _
        (kindDrvShpK_le S ℓ nIO hle (Pt := Pt)).2.2.2.2.1.2 (hσd.2.2.2.2.1.2 _ hm)
      rw [liftVal_snd, liftVal_fst] at hM0'; exact ⟨trivial, trivial, hM0'.2.2⟩
  · simpa only [liftVal_snd, hF6] using hT

theorem finRetE_shp [BitCodec Pt] {MP : ModelPrimArgs ℓ Pt}
    {Γ' : List (Ty (atomicSig ℓ Pt))} (b : QueryBudget) (qSt nIO k : ℕ) (bR : QueryBudget)
    (qStart qTot m : ℕ) (hk : qTot - m = k + 1) (y : (stepOutT ℓ Pt).denote)
    (ρ4 : Env (armCtx S ℓ Pt Γ'))
    (hσ : Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO k) (envHd (envTl (envTl (envTl ρ4)))).1)
    (hpo : envHd (envTl (envTl ρ4)) = (prepE (MP := MP) Γ' b qSt).eval (envTl (envTl (envTl ρ4))))
    (hinr : envHd (envTl (envTl ρ4)) = .inr (envHd (envTl ρ4)))
    (hpost : ArmShpPost ℓ k y) :
    KindReachSem S ℓ bR qStart qTot m ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 →
      Sat (aEnc ℓ Pt) _ (kindReachShp S ℓ nIO (k + 1))
        ((finRetE (MP := MP) Γ' b qSt).eval (.cons y ρ4)).2 := by
  match ρ4, hσ, hpo, hinr with
  | .cons sh (.cons act (.cons po (.cons top ρ))), hσ, hpo, hinr =>
    dsimp only [envHd_cons, envTl_cons] at hσ hpo hinr
    have hpre : (prepE (MP := MP) (S := S) Γ' b qSt).eval (.cons top ρ) = .inr act :=
      hpo.symm.trans hinr
    obtain ⟨hd, -⟩ := appLiftPrep_inr_mem (stOps ℓ MP) _ _ _ _ _ act hpre
    have hm := appLiftPrep_inr_meta_mem (stOps ℓ MP) _ _ _ _ _ act hpre
    let argE : Expr (HaltedKindStepWalk.KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ')
        (liftTy (Pt := Pt) (finishLocalSmInTy S ℓ)) :=
      .pair (.fst (.fst .v4)) (.pair (.fst (.snd .v4))
        (.pair (.snd (.snd .v2)) (.pair (.fst (.snd .v2)) (.pair (.fst .v0) (.fst (.snd .v0))))))
    let ρ5 := Env.cons y (.cons sh (.cons act (.cons po (.cons top ρ))))
    have hx := liftVal_unliftVal (Pt := Pt) (argE.eval ρ5)
    have hF := (stOps ℓ MP).appLiftE_eval (finishLocalSmE2EE (S := S) (nInstOf S b qSt))
      argE ρ5 _ hx.symm
    have hL := atomicListSetE_sub (nInstOf S b qSt)
      (.snd (.fst .v4) : Expr (HaltedKindStepWalk.KO ℓ MP) (stepOutT ℓ Pt :: armCtx S ℓ Pt Γ') _)
      (.fst (.snd .v4)) (.snd (.snd .v0)) ρ5
    generalize unliftVal _ = x at hx hF
    have hx1 : liftVal (Pt := Pt) x.1 = top.1.1 := by
      have h := congrArg Prod.fst hx; rwa [liftVal_fst] at h
    have hxc : liftVal (Pt := Pt) x.2.2.1 = act.2.2 := by
      have h := congrArg (fun p => p.2.2.1) hx; simp only [liftVal_fst, liftVal_snd] at h; exact h
    have hxg : liftVal (Pt := Pt) x.2.2.2.2.2 = y.2.1 := by
      have h := congrArg (fun p => p.2.2.2.2.2) hx; simp only [liftVal_snd] at h; exact h
    exact fin_core (nInstOf S b qSt) nIO k bR qStart qTot m hk x top.1.1 top.1.2 act.2.2 y.2.1
      hx1 hxc hxg hd hm y.2.2 _ hL.1 hL.2 hσ hpost.1 hpost.2 _ hF

end InlFin

end GlueInlFin

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindShp
