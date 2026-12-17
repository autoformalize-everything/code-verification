/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness -- proof-setup: allow-public-import HaltedTargetAdvPerInstanceBounded appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap -- proof-setup: allow-public-import hndlCliWireBound, hndlKeyIndAnsBudget appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase -- proof-setup: allow-public-import HndlKindChainWithin, HndlKindObsChain, hndlWrapKindRed appear in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase -- proof-setup: allow-public-import hndlKindWrapTransducer appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import AllBhKiQueriesFit, deqOnAnsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit -- proof-setup: allow-public-import compTwoOpsInst appears in public signatures
public import Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes -- proof-setup: allow-public-import hndlKindRes17 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations -- proof-setup: allow-public-import KindP6Obligations appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr -- proof-setup: allow-public-import compKindQueryCodecSpec17 appears in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight -- proof-setup: allow-public-import relocTransducer1BitsTight appears in public signatures

import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets
import Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.Guard
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Simulation
import Computational.Proofs.WordRAM.Compile.Transducer
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.ReSampModelLink
import Computational.Proofs.WordRAM.Form1.RestrictSupport
import Computational.Proofs.WordRAM.Link.NativePhaseReloc
import Computational.Proofs.WordRAM.Link.TransducerLink1
import Computational.Proofs.WordRAM.Session.WireTransport

/-!
# HNDL Stage-2 Kind Transducer Chain, Observation & Kernel Coupling (`HndlKindWrap`)

Unified proof of `HndlKindChainWithin`, `HndlKindObsChain`, and exact `eqOnAnsAt` kernel
coupling for `hndlKindWrapTransducer`, sharing one `ansChal` phase transfer and one
`revDhHandlerCode_exec` instantiation across all three certificates, exporting
`hndlKindWrapTransducer_bundle` for `HndlKindRam`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap

open scoped ENNReal BigOperators
open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMCfg RAMMacros RAMProgram RAMSnapshot
  OracleRAMTransducer AllGameQueriesFit Fits RAMWidthOK RAMWordWindow ShortAnsAt
  RAMPhaseHaltsStepAt RAMPhaseCanonQueriesWhere ramRunHaltsAt ramCanonQueriesWhere ramLoad
  ramRunWithin ramRunPhase evalRAMPhase runRAMHandleLoop packBits writeWords wordsFor
  stepFuel ramTime ansBudgetSum restrictAnsAt eqOnAnsAt decodeOrDefault)
open _root_.MainSecurity.RAMBound (ramTimeK ramQueryIOK ramTime0 ramKindIO)
open _root_.ReductionDsl (Env e2eKeyIndTargetIface smQenc)
open _root_.SignalPqxdh (Setup QueryBudget Primitives KeyIndQuery KeyIndResponse KeyIndAdversary
  CryptoWellFormedPrimitivesδ keyIndSpec QueryBounded)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget SpqrOutBounded SetupFits32)
open _root_.CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhKindCounts bhQueryKind bhE2ECostBudgetByKindN
  keyIndReductionBudget)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle SessionGroupAndKemOK
  modelStepCostMin mprimAnsBudget simMPrimAdv sessionIOBound)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs bhGame modelWireMin modelRAMTime
  modelRAMTimeByKind kindWire)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlHop1Wrap (hndlCliWireBound hndlKeyIndAnsBudget
  hndlBhAnsBudget bhAnsBudgetTight_le_hndlBhAnsBudget)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase (hndlKeyIndAnsChal
  hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal hndlKeyIndAnsChal_eq_classic_of_ne
  hndlKeyIndAnsBudget_eq_classic_of_ne HndlKindLoopWithin HndlKindChainWithin HndlKindObsLoop
  HndlKindObsChain ramRun_transfer_of_noBadQuery evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery
  ramMPrim_zero_of_noFalseHead ramMPrim_of_pureExec ramMPrim_shiftLift8 hndlWrapKindImpl
  hndlWrapKindRed deqOnAnsAt_hndlWrapKindRed_reSampR hndlWrapKindRed_redsHalted_queryBounded
  hndlWrapKindRed_redsHalted_allQueriesFit shortAnsAt_keyInd_noneResp)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrapBase (Q_noRevDh hndlKindStepSlack
  hndlKindStepSlack_bounds hndlKindWrapBaseTransducer hndlKindWrapTransducer
  hndlKindWrapTransducer_relocBitsTight_le compKindExactBuf_noRevDh_imp_ne
  compKindExactBuf_noRevDh_imp_kindQBufOK rBase_noRevDh_canon kindInvN_preserved_of_lowMem
  hndlKindPrologue_dispatch stepFuel_hndlWrap_eq support_restrictAnsAt_eq_of_noBadQuery
  eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki eval_lowerKindC_sim wireEval_compKindIso_eq_eval
  ramMPrimCountAt_mono_rem ramMPrimWordsAt_mono_rem hndlKind_mprim_short
  mem_supportWhere_evalRAMPhase_of_simMPrim evalRAMPhase_post_of_haltsStepAt
  stepFuel_bhGame_two_le_loc mem_gsupp_of_answersIn_loc
  isRight_bound_of_bhTargetAdvPerInstanceBounded_loc ramLoad_proj8_lift ramLoad_proj8_unlift
  hndlKindWrap_slices hndlKind_nio_fits_and_mMax_lt hndlKind_phaseOK_from_sim
  reSampC_haltedStepLocalSmGenC_eval_of_ge_loc optionT_lift_bind simulateQ_liftImpl
  coup_lift_sim coup_noBad coup_mapL coup_eq_liftBool castKi_restrict)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets (proj8 encInRevDhBits encInRevDhBits_len
  encOutRevDhKiBits encOutRevDhKiBits_len encOutRevDhKiBits_nat)
open Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgetsExec (PureExec unproj8 proj8_unproj8
  revDhHandlerCode_exec evalRAMPhase_shiftLift8_restrictHonest eqOnAnsAt_to_restrictHonest)
open Computational.Proofs.MainSecurity.BitCodecProofs (lawfulBitCodec_sum)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval wireSpec numRegs)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (writeWords_input_ge)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat
  RAMPhaseMPrimWordsAt bhAnsBudgetTight deqOnAnsAt ramMPrimWordsAt)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySerCanon (compKindExactBuf)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain (RAMPhaseMPrimCountAt
  mpArgsOfBundle phaseOK_support_of_answersIn phaseOKG_support_of_answersIn ramMPrimCountAt
  ramPhaseHaltsStepAt_mono haltedPureKindRedSat_eq_cd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst
  haltedKindWideBaseTransducer ramPhaseHaltsStepAt_with_memOK)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (haltedPureKindRedSat
  e2eTargetGameCodecSat e2eTargetGameCodecSat_qenc_inr_eq_of_le e2eTargetGameCodecSat_qenc_inr)
open Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindRes (hndlKindRes17 hndlKindRes17_rc
  hndlKindRes17_InvN hndlKindRes17_Reach)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimBase
  (haltedPureKindRedSat_phases_eq_lowerKindC)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindSimExpr (compKindQueryCodecSpec17)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (compNatHB)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindIface compKindIso
  compKindSampCode hwPos zeroStepAtZero zeroStepAtZero_total)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF)
open Computational.Proofs.WordRAM.Form1.FlatLink.RelocTight (relocTransducer1BitsTight)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery
  lawful_keyIndResponse)
open Computational.Proofs.WordRAM.Form1.ReSampModelLink (atomicSampFn atomicSampFn_deq)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (packBits_length wordsFor_le_self)
open Computational.Proofs.WordRAM.Link.TransducerLink1 (restrictHonest)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted haltedDrStepOps)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)

private instance instBitCodecWChalRevDh {Pt : Type} (S : Setup) (ℓ : ℕ) :
    BitCodec ((MPrimGA ℓ Pt + keyIndSpec S).Range (.inr .revealDhSecrets)) :=
  inferInstanceAs (BitCodec KeyIndResponse)

private theorem shortAnsAt_sum_ansB_to_ansChal {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (b_ki : QueryBudget)
    (q : (MPrimGA ℓ Pt + keyIndSpec S).Domain) (a : (MPrimGA ℓ Pt + keyIndSpec S).Range q)
    (ha : ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki)) q a) :
    ShortAnsAt (MPrimGA ℓ Pt + keyIndSpec S)
      (ansBudgetSum (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S b_ki)) q a := by
  rcases q with _ | kq
  · exact ha
  · exact (Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
      (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsChal S b_ki) kq a).mpr
      (le_trans ((Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
        (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) (hndlKeyIndAnsBudget S b_ki) kq a).mp ha)
        (Nat.add_le_add_left (hndlKeyIndAnsBudget_le_hndlKeyIndAnsChal S b_ki kq) _))

private abbrev KindQBufOK (S : Setup) : ℕ → List Bool → Prop := fun _ qbs =>
  match qbs with
  | false :: _ => True
  | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq

/-- Bundled problem parameters for the Stage-2 HNDL wrapper proofs. -/
private structure WrapCtx where
  Pt : Type
  [decPt : DecidableEq Pt]
  [zeroPt : Zero Pt]
  [sampPt : SampleableType Pt]
  [codecPt : BitCodec Pt]
  [inhPt : Inhabited Pt]
  S : Setup
  ℓ : ℕ
  hLaw : LawfulBitCodec Pt
  hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k
  hS : SetupFits32 S
  MP : ModelPrimBundle ℓ Pt
  hP : CryptoWellFormedPrimitivesδ MP.P
  hSpqr : SpqrOutBounded MP.P
  qep : ℕ
  b : QueryBudget
  qStart : ℕ
  qs : ℕ → ℕ
  w : ℕ
  n : ℕ
  hWin : RAMWordWindow w
  hW : RAMWidthOK w
    (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)) +
      modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))))
    (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))
  hObl : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations.KindP6Obligations
    S ℓ MP qep w (hndlCliWireBound S b qStart n) hWin b qStart qs (compTwoOpsInst ℓ Pt w hWin)
    (compKindQueryCodecSpec17 S ℓ qep w (hndlCliWireBound S b qStart n)
      (mpArgsOfBundle MP) hWin hLaw hPtWidth)

attribute [local instance] WrapCtx.decPt WrapCtx.zeroPt WrapCtx.sampPt WrapCtx.codecPt WrapCtx.inhPt

namespace WrapCtx

private abbrev n_h (X : WrapCtx) := hndlCliWireBound X.S X.b X.qStart X.n
private abbrev nIO (X : WrapCtx) := sessionIOBound X.ℓ X.qep X.n_h
private abbrev qDR (X : WrapCtx) := ∑ k ∈ Finset.range X.qStart, X.qs k
private abbrev qInst (X : WrapCtx) := Finset.sup (Finset.range X.qStart) X.qs
private abbrev qTot (X : WrapCtx) := X.b.q_total + X.qStart + X.qDR
private abbrev cnt (X : WrapCtx) := bhKindCounts X.b X.qStart X.qDR
private abbrev c_min (X : WrapCtx) := modelStepCostMin X.S X.ℓ X.qep X.b X.qStart X.qs
private abbrev b_ki (X : WrapCtx) := keyIndReductionBudget X.S X.qStart X.b
private abbrev MP_args (X : WrapCtx) := mpArgsOfBundle X.MP
private abbrev qcs (X : WrapCtx) :=
  compKindQueryCodecSpec17 X.S X.ℓ X.qep X.w X.n_h X.MP_args X.hWin X.hLaw X.hPtWidth
private abbrev Rk (X : WrapCtx) :=
  Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.kindRedSat
    X.S X.ℓ X.MP X.qep X.w X.hWin X.b X.qStart X.qs
private noncomputable abbrev res (X : WrapCtx) :=
  hndlKindRes17 X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs X.hLaw X.hPtWidth X.hS X.hW X.hObl
private noncomputable abbrev R_base (X : WrapCtx) :=
  haltedKindWideBaseTransducer X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs
    (compTwoOpsInst X.ℓ X.Pt X.w X.hWin) X.qcs X.res
private noncomputable abbrev R_wrapBase (X : WrapCtx) :=
  hndlKindWrapBaseTransducer X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs
    X.hLaw X.hPtWidth X.res
private noncomputable abbrev R_wrap (X : WrapCtx) :=
  hndlKindWrapTransducer X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs
    X.hLaw X.hPtWidth X.res
private abbrev S_R (X : WrapCtx) :=
  2 * (modelRAMTime X.S X.ℓ X.qep X.b X.qStart X.qs X.nIO +
    modelRAMTimeByKind X.S X.ℓ X.qep X.b X.qStart X.qs X.nIO) + X.nIO + 2
private abbrev memOK (X : WrapCtx) : Finset ℕ → Prop := fun touched => ∀ a ∈ touched, a < X.S_R
private abbrev W_chal (X : WrapCtx) := MPrimGA X.ℓ X.Pt + keyIndSpec X.S
private abbrev ansChal (X : WrapCtx) : X.W_chal.Domain → ℕ :=
  ansBudgetSum (mprimAnsBudget X.ℓ) (hndlKeyIndAnsChal X.S X.b_ki)
private abbrev implObs (X : WrapCtx) :=
  restrictAnsAt (spec := keyIndSpec X.S) (keyIndAnsBudget X.S) ∘ₛ
    simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S)
private abbrev evalW (X : WrapCtx) {r : ℕ} (p : RAMProgram r) (t : ℕ) (snap : RAMSnapshot r) (bs : List Bool) :=
  evalRAMPhase (spec := X.W_chal) X.w RAMMacros.none p t snap bs
private abbrev simMP (X : WrapCtx) {α : Type} (m : OracleComp (unifSpec + X.W_chal) α) :=
  simulateQ (simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S)) m
private abbrev rKi (X : WrapCtx) {α : Type} (m : OracleComp (unifSpec + keyIndSpec X.S) α) :=
  simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)) m
private abbrev Re (X : WrapCtx) :=
  redsHalted (Pt := X.Pt) X.S X.ℓ X.MP.P X.MP.sP.C X.MP.sP.K X.qep X.MP.sP.decT X.MP.sP.encT
    X.b X.qStart X.qDR X.qInst
private abbrev R_rs (X : WrapCtx) :=
  reSampR (I := e2eKeyIndTargetIface X.S X.ℓ X.Pt) (atomicSampFn X.ℓ X.Pt X.w (hwPos X.hWin)) X.Re.kindRed

private abbrev PhaseQuad (X : WrapCtx) {r : ℕ} (p : RAMProgram r) (t cR wR : ℕ)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseHaltsStepAt X.W_chal X.w p t t X.S_R X.ansChal X.memOK post snap bs ∧
  RAMPhaseCanonQueriesWhere X.W_chal X.w (KindQBufOK X.S) p t X.ansChal snap bs ∧
  RAMPhaseMPrimCountAt X.W_chal X.w p t cR X.ansChal snap bs ∧
  RAMPhaseMPrimWordsAt X.W_chal X.w p t wR X.ansChal snap bs

private abbrev StepPost (X : WrapCtx) (m : ℕ) (gq : (BhGA X.S X.ℓ).Domain)
    (outBits : List Bool) (snap' : RAMSnapshot X.R_wrapBase.r) : Prop :=
  outBits ≠ [] →
    (∃ ans : (BhGA X.S X.ℓ).Range gq,
      BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA X.S X.ℓ).Domain, (BhGA X.S X.ℓ).Range q) =
        BitCodec.encode gq ++ outBits) ∧
    outBits.length ≤ hndlBhAnsBudget X.S X.ℓ X.b X.qStart gq ∧
    BhAnsWordWFSat X.w X.S X.ℓ gq ((bhGame X.S X.ℓ).decR gq outBits) ∧
    ∃ s', X.res.InvN m (proj8 snap') s' ∧ X.res.Reach m s'

private structure PhaseCerts (X : WrapCtx) : Prop where
  wrapInit : X.PhaseQuad X.R_wrapBase.initP X.R_wrapBase.tInit X.res.cInit X.res.wInit
    (fun _ s₀ => ∃ s, X.res.InvN X.qTot (proj8 s₀) s ∧ X.res.Reach X.qTot s)
    (RAMSnapshot.empty X.R_wrapBase.r) (BitCodec.encode ())
  wrapFin : ∀ m (snap : RAMSnapshot X.R_wrapBase.r) s (b_out : Bool),
    m ≤ X.qTot → X.res.InvN m (proj8 snap) s → X.res.Reach m s → X.memOK snap.touched →
    X.PhaseQuad X.R_wrapBase.finishP X.R_wrapBase.tFin X.res.cFin X.res.wFin (fun _ _ => True)
      snap (BitCodec.encode b_out)
  wrapStep : ∀ m (snap : RAMSnapshot X.R_wrapBase.r) s (gq : (BhGA X.S X.ℓ).Domain),
    m < X.qTot → X.res.InvN (m + 1) (proj8 snap) s → X.res.Reach (m + 1) s →
    (BitCodec.encode gq).length ≤ X.nIO → X.memOK snap.touched →
    X.PhaseQuad X.R_wrapBase.handleP (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq)
      (X.res.cStepK (bhQueryKind gq)) (X.res.wStepK (bhQueryKind gq)) (X.StepPost m gq) snap (BitCodec.encode gq)
  evalInit : eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
    (X.simMP (X.evalW X.R_wrapBase.initP X.R_wrapBase.tInit (RAMSnapshot.empty X.R_wrapBase.r) (BitCodec.encode ())))
    ((fun (o, s₀) => (o, unproj8 (RAMSnapshot.empty X.R_wrapBase.r).data.regs s₀)) <$>
      X.simMP (X.evalW X.R_base.initP X.R_base.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ())))
  evalFin : ∀ m (snap : RAMSnapshot X.R_wrapBase.r) s (b_out : Bool),
    m ≤ X.qTot → X.res.InvN m (proj8 snap) s → X.res.Reach m s → X.memOK snap.touched →
    eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
      (X.simMP (X.evalW X.R_wrapBase.finishP X.R_wrapBase.tFin snap (BitCodec.encode b_out)))
      ((fun (o, s₀) => (o, unproj8 snap.data.regs s₀)) <$>
        X.simMP (X.evalW X.R_base.finishP X.R_base.tFin (proj8 snap) (BitCodec.encode b_out)))
  evalNoRev : ∀ m (snap : RAMSnapshot X.R_wrapBase.r) s (gq : (BhGA X.S X.ℓ).Domain),
    m < X.qTot → X.res.InvN (m + 1) (proj8 snap) s → X.res.Reach (m + 1) s →
    (BitCodec.encode gq).length ≤ X.nIO → X.memOK snap.touched → gq ≠ .inl (.inl .revealDhSecrets) →
    ∃ regs_s : Fin (X.R_base.r + 8) → ℕ,
      eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
        (X.simMP (X.evalW X.R_wrapBase.handleP
          (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq) snap (BitCodec.encode gq)))
        ((fun (o, s₀) => (o, unproj8 regs_s s₀)) <$>
          X.simMP (X.evalW X.R_base.handleP
            (stepFuel X.w X.R_base.tStep X.R_base.tStepK (bhGame X.S X.ℓ) gq) (proj8 snap) (BitCodec.encode gq)))

private structure PhaseOKCerts (X : WrapCtx) : Prop where
  initOK : PhaseOK X.w RAMMacros.none (@sEnc _ _) X.qcs.A X.R_base.initP X.R_base.tInit
    (RAMSnapshot.empty numRegs) ((kindWire X.S X.ℓ X.Pt).cIn.encode ()) X.Rk.init (.cons () .nil) id
    (fun p q => (kindWire X.S X.ℓ X.Pt).cAIn.decodeOut p.1 = q.1 ∧ X.res.InvN X.qTot p.2 q.2)
  stepOK : ∀ m t snap s, m < X.qTot → (BitCodec.encode t).length ≤ X.nIO →
    X.res.InvN (m + 1) snap s → X.res.Reach (m + 1) s →
    PhaseOKG X.w RAMMacros.none (@sEnc _ _) X.qcs.A X.R_base.handleP
      (stepFuel X.w X.R_base.tStep X.R_base.tStepK (bhGame X.S X.ℓ) t) snap ((kindWire X.S X.ℓ X.Pt).game.encQ t)
      X.Rk.handle (.cons s (.cons ((e2eTargetGameCodecSat X.S X.ℓ X.Pt X.w).qenc t) .nil)) id
      (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindStepRelCanon
        X.S X.ℓ X.MP_args X.w (hwPos X.hWin) X.Rk t (X.res.InvN m))
  finOK : ∀ m snap s bOut, m ≤ X.qTot → X.res.InvN m snap s → X.res.Reach m s →
    PhaseOKG X.w RAMMacros.none (@sEnc _ _) X.qcs.A X.R_base.finishP X.R_base.tFin snap
      ((kindWire X.S X.ℓ X.Pt).cAOut.encode bOut) X.Rk.finish (.cons s (.cons bOut .nil)) id
      (fun p o => (kindWire X.S X.ℓ X.Pt).cOut.decodeOut p.1 = o)
  ansObs : Computational.Proofs.WordRAM.Compile.Guard.AnswersIn
    (X.implObs ∘ₛ (compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)).impl) X.qcs.A

private theorem pt_le (X : WrapCtx) (p : X.Pt) : (BitCodec.encode p).length ≤ 512 :=
  (Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst.ptWidth_eq_and_le X.hPtWidth).2.2 p

private theorem lawW (X : WrapCtx) : LawfulBitCodec X.W_chal.Domain :=
  lawfulBitCodec_sum
    (Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful.lawful_mPrimG_domain
      (ℓ := X.ℓ) (Pt := X.Pt) X.hLaw)
    (lawful_keyIndQuery X.S)

private theorem kiLe20 (X : WrapCtx) (kq : KeyIndQuery X.S) : keyIndAnsBudget X.S kq ≤ 2 ^ 20 := by
  unfold keyIndAnsBudget; omega

private theorem kiEqHndl (X : WrapCtx) (kq : KeyIndQuery X.S) (hne : kq ≠ .revealDhSecrets) :
    keyIndAnsBudget X.S kq = hndlKeyIndAnsBudget X.S X.b_ki kq :=
  (hndlKeyIndAnsBudget_eq_classic_of_ne X.S X.b_ki hne).symm

/-- Single unified `revDhHandlerCode_exec` instantiation at `ansChal`, yielding BOTH the
`HndlKindChainWithin` certificates AND the `eqOnAnsAt` equivalence at `hndlKeyIndAnsBudget`. -/
private theorem revDh_step (X : WrapCtx) {m : ℕ} (snap : RAMSnapshot X.R_wrapBase.r)
    (s : X.Rk.σ.denote) (hI : X.res.InvN (m + 1) (proj8 snap) s)
    (hR : X.res.Reach (m + 1) s) (hM : X.memOK snap.touched) :
    let gq : (BhGA X.S X.ℓ).Domain := .inl (.inl .revealDhSecrets)
    let tH := stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq
    X.PhaseQuad X.R_wrapBase.handleP tH (X.res.cStepK (bhQueryKind gq)) (X.res.wStepK (bhQueryKind gq))
      (X.StepPost m gq) snap (BitCodec.encode gq) ∧
    (∃ snapOf : KeyIndResponse → RAMSnapshot X.R_wrapBase.r,
      (∀ ans, ShortAnsAt (keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki) .revealDhSecrets ans →
        X.memOK (snapOf ans).touched ∧ X.res.InvN m (proj8 (snapOf ans)) s ∧ X.res.Reach m s) ∧
      eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
        (X.simMP (X.evalW X.R_wrapBase.handleP tH snap (BitCodec.encode gq)))
        (query (spec := unifSpec + keyIndSpec X.S) (.inr .revealDhSecrets) >>=
          fun (ans : KeyIndResponse) => pure (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans))) := by
  intro gq tH
  have hw0 : 0 < X.w := hwPos X.hWin
  have hPow64 : 2 ^ 64 ≤ 2 ^ X.w := Nat.pow_le_pow_right (by decide) X.hWin.1
  let Δ_step := hndlKindStepSlack X.S X.b_ki X.w
  let mMax := max 1 (wordsFor X.w (11 + hndlKeyIndAnsChal X.S X.b_ki .revealDhSecrets))
  have htHEq : tH = stepFuel X.w X.R_base.tStep X.R_base.tStepK (bhGame X.S X.ℓ) gq + Δ_step :=
    stepFuel_hndlWrap_eq X.w X.R_base Δ_step gq
  have hDeltaGe52 : 52 ≤ Δ_step := by dsimp only [Δ_step, hndlKindStepSlack]; omega
  obtain ⟨hChalLeIO, hmMaxLtHB, hDeltaLeIO⟩ :=
    hndlKindStepSlack_bounds X.S X.ℓ X.qep X.b X.qStart X.n X.w X.hWin.1
  obtain ⟨hNioFits, hmMaxLtSR⟩ :=
    hndlKind_nio_fits_and_mMax_lt X.S X.ℓ X.qep X.w X.n X.hWin X.b X.qStart X.qs X.hW
  have hInvNEq := hndlKindRes17_InvN X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs
    X.hLaw X.hPtWidth X.hS X.hW X.hObl
  have hReachEq := hndlKindRes17_Reach X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs
    X.hLaw X.hPtWidth X.hS X.hW X.hObl
  have hPack1 : (packBits X.w (BitCodec.encode gq)).length = 1 := by
    rw [packBits_length hw0]; change wordsFor X.w encInRevDhBits.length = 1
    rw [encInRevDhBits_len]; unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    rw [show 12 + X.w - 1 = 11 + 1 * X.w by omega, Nat.add_mul_div_right _ _ hw0,
      Nat.div_eq_of_lt (by have := X.hWin.1; omega)]
  have hFit12 : Fits X.w (BitCodec.encode gq).length := by
    change Fits X.w encInRevDhBits.length; rw [encInRevDhBits_len]
    exact lt_of_lt_of_le (by decide) hPow64
  have hFitPack2 : Fits X.w ((packBits X.w (BitCodec.encode gq)).length + 1) := by
    rw [hPack1]; exact lt_of_lt_of_le (by decide) hPow64
  set c₀ : RAMCfg X.R_wrapBase.r := ⟨0, ⟨snap.data.regs, writeWords snap.data.mem 0
    ((BitCodec.encode gq).length :: packBits X.w (BitCodec.encode gq))⟩,
    0, 0, snap.touched ∪ Finset.range ((packBits X.w (BitCodec.encode gq)).length + 1)⟩
  have hL0 : ramLoad X.w snap (BitCodec.encode gq) = some c₀ := by
    unfold ramLoad; simp only [hFit12, hFitPack2, and_self, ↓reduceIte]; rfl
  obtain ⟨c₁, hL1, _⟩ := ramLoad_proj8_unlift snap _ c₀ hL0
  have hTch0Sub : c₀.touched ⊆ Finset.range X.S_R := by
    intro a ha; simp only [c₀, Finset.mem_union, Finset.mem_range] at ha ⊢
    rcases ha with h1 | h2
    · exact hM a h1
    · rw [hPack1] at h2; have : 1 ≤ mMax := le_max_left _ _
      dsimp only [S_R, nIO, n_h] at hmMaxLtSR ⊢; clear * - h2 this hmMaxLtSR; omega
  obtain ⟨cP, hPE, hpcP, htP, hqP, hmemP, hembP, htchP⟩ :=
    (hndlKindPrologue_dispatch (T := tH) (S_mem := X.S_R) X.hWin.1 X.R_base.handleP X.memOK snap gq hL0 hL1
      (by clear * - htHEq hDeltaGe52; omega)
      ((Finset.card_le_card hTch0Sub).trans (by simp))
      (fun a ha => Finset.mem_range.mp (hTch0Sub ha))).1 rfl
  have hQ0Enc : BitCodec.encode (.inr .revealDhSecrets : X.W_chal.Domain) = encOutRevDhKiBits := rfl
  have hQ0Dec : BitCodec.decode (α := X.W_chal.Domain)
      (BitCodec.encode (.inr .revealDhSecrets : X.W_chal.Domain)) = some (.inr .revealDhSecrets, []) := by
    simpa using X.lawW (.inr .revealDhSecrets) []
  have hPairEnc : ∀ ans : KeyIndResponse,
      (BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : X.W_chal.Domain, X.W_chal.Range q')).drop 11 =
        BitCodec.encode ans ∧
      11 ≤ (BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : X.W_chal.Domain, X.W_chal.Range q')).length := by
    intro ans
    have hE : BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : X.W_chal.Domain, X.W_chal.Range q') =
        BitCodec.encode (.inr .revealDhSecrets : X.W_chal.Domain) ++ BitCodec.encode ans := rfl
    rw [hE, hQ0Enc]
    exact ⟨by rw [List.drop_append_of_le_length (by rw [encOutRevDhKiBits_len]),
        List.drop_eq_nil_of_le (by rw [encOutRevDhKiBits_len]), List.nil_append],
      by simp [encOutRevDhKiBits_len]⟩
  have hExec := revDhHandlerCode_exec (W := X.W_chal) (w := X.w) (qConst := 443) (qLen := 11)
    (basePC := 10) (T := tH) (Q := tH) (S := X.S_R) (fuel := tH - 8)
    (memOK := X.memOK) (fun _ _ hSub hm' a ha => hm' a (hSub ha))
    (ansW := X.ansChal) (qBufOK := fun _ bs => bs = BitCodec.encode (.inr .revealDhSecrets : X.W_chal.Domain))
    (post := fun o sp => X.memOK sp.touched ∧ X.res.InvN m (proj8 sp) s ∧ X.res.Reach m s ∧ X.StepPost m gq o sp)
    X.R_wrapBase.handleP (hndlKindWrap_slices (w := X.w) X.R_base.handleP).2.2 (by decide) (by have := X.hWin.1; omega)
    (.inr .revealDhSecrets) (by rw [hQ0Enc]; exact encOutRevDhKiBits_len)
    (by rw [hQ0Enc]; exact encOutRevDhKiBits_nat) hQ0Dec rfl hPairEnc cP hpcP mMax le_rfl
    (Finset.range X.S_R) (by simp) (fun a ha => Finset.mem_range.mp ha)
    (Finset.range_mono (by dsimp only [S_R, nIO, n_h] at hmMaxLtSR ⊢; exact Nat.le_of_lt hmMaxLtSR))
    (by rw [htchP]; exact hTch0Sub)
    (lt_of_lt_of_le (by decide) hPow64) (lt_of_lt_of_le (by have := X.hWin.2; omega) hPow64)
    (lt_of_le_of_lt (by
      change 11 + hndlKeyIndAnsChal X.S X.b_ki .revealDhSecrets + X.w - 1 ≤ X.nIO + 2 ^ 20 + X.w
      dsimp only [b_ki, nIO, n_h] at hChalLeIO ⊢; clear * - hChalLeIO; omega) hNioFits)
    (lt_of_le_of_lt (by
      have h1 : 22 * mMax + 30 ≤ X.nIO + 1 := hDeltaLeIO
      dsimp only [nIO, n_h] at h1 ⊢; clear * - h1; omega) hNioFits)
    (by clear * - htHEq hDeltaGe52 hqP; omega)
    (by have : Δ_step = 22 * mMax + 30 := rfl; clear * - htHEq htP this; omega)
    (by have : Δ_step = 22 * mMax + 30 := rfl; clear * - htHEq this; omega)
    (fun (ans : KeyIndResponse) c' hSh hMemHi hRegsC hTchC _ => by
      have hLenOut : (BitCodec.encode ans).length ≤ hndlKeyIndAnsChal X.S X.b_ki .revealDhSecrets := by
        have hE : (BitCodec.encode (⟨.inr .revealDhSecrets, ans⟩ : Σ q' : X.W_chal.Domain, X.W_chal.Range q')).length =
            11 + (BitCodec.encode ans).length := by
          change (BitCodec.encode (.inr .revealDhSecrets : X.W_chal.Domain) ++ BitCodec.encode ans).length = _
          rw [List.length_append, hQ0Enc, encOutRevDhKiBits_len]
        have hSh' : 11 + (BitCodec.encode ans).length ≤ 11 + hndlKeyIndAnsChal X.S X.b_ki .revealDhSecrets := by
          rw [← hE]; exact hSh
        clear * - hSh'; omega
      have hRegsEq : (proj8 ⟨c'.data, c'.touched⟩).data.regs = (proj8 snap).data.regs := by
        funext j; exact (hRegsC j).trans (hembP j)
      have hMemHiSnap : ∀ a ≥ compNatHB X.nIO,
          (proj8 ⟨c'.data, c'.touched⟩).data.mem a = (proj8 snap).data.mem a := by
        intro a ha
        have h3 : c₀.data.mem a = snap.data.mem a := by
          dsimp only [c₀]; apply writeWords_input_ge; rw [hPack1]; unfold compNatHB at ha; omega
        exact (hMemHi a (le_trans (Nat.le_of_lt hmMaxLtHB) ha)).trans ((congrFun hmemP a).trans h3)
      rw [hInvNEq] at hI; rw [hReachEq] at hR
      obtain ⟨hI', hR'⟩ := kindInvN_preserved_of_lowMem X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs
        X.hLaw X.hPtWidth hI hR hRegsEq hMemHiSnap
      rw [← hInvNEq] at hI'; rw [← hReachEq] at hR'
      exact ⟨fun a ha => Finset.mem_range.mp (hTchC ha), hI', hR', fun _ => ⟨⟨ans, rfl⟩, hLenOut, trivial, s, hI', hR'⟩⟩)
  have hfEq : 8 + (tH - 8) = tH := Nat.add_sub_cancel' (by clear * - htHEq hDeltaGe52; omega)
  have hHaltAll := hPE.ramRunHaltsAt (Nat.zero_le _)
    (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.ramRunHaltsAt_mono
      le_rfl le_rfl (fun _ h => h) (fun _ _ hp => hp.2.2.2) hExec.1)
  rw [hfEq] at hHaltAll
  have hCanAll := hPE.ramCanonQueriesWhere hExec.2.1; rw [hfEq] at hCanAll
  have hMpZero := ramMPrim_zero_of_noFalseHead
    (fun _ bs hbs => by rw [hbs]; simp [hQ0Enc, encOutRevDhKiBits]) hCanAll
  obtain ⟨snapOf, hSnapPost, hEqRev⟩ := hExec.2.2
  refine ⟨⟨⟨c₀, hL0, hHaltAll⟩,
    fun c hl => by
      have := Option.some.inj (hl.symm.trans hL0); subst this
      exact Computational.Proofs.WordRAM.Compile.CanonQueries.ramCanonQueriesWhere_mono
        X.W_chal (fun _ bs hbs => by rw [hbs]; exact ⟨.revealDhSecrets, rfl⟩) _ _ _ _ _ hCanAll,
    fun c hl => by have := Option.some.inj (hl.symm.trans hL0); subst this; exact ramMPrimCountAt_mono_rem (Nat.zero_le _) hMpZero.1,
    fun c hl => by have := Option.some.inj (hl.symm.trans hL0); subst this; exact ramMPrimWordsAt_mono_rem (Nat.zero_le _) hMpZero.2⟩,
    snapOf, fun ans hans => by
      have hP' := hSnapPost ans (shortAnsAt_sum_ansB_to_ansChal X.S X.ℓ X.b_ki (.inr .revealDhSecrets) ans
        ((Computational.Proofs.WordRAM.Abstract.ShortAnsWitness.shortAnsAt_sum_inr_iff
          (MPrimGA X.ℓ X.Pt) (keyIndSpec X.S) (mprimAnsBudget X.ℓ) (hndlKeyIndAnsBudget X.S X.b_ki)
          .revealDhSecrets ans).mpr hans))
      exact ⟨hP'.1, hP'.2.1, hP'.2.2.1⟩, ?_⟩
  let ansB : X.W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget X.ℓ) (hndlKeyIndAnsBudget X.S X.b_ki)
  have hEqH := eqOnAnsAt_to_restrictHonest (P := ShortAnsAt X.W_chal ansB)
    (shortAnsAt_sum_ansB_to_ansChal X.S X.ℓ X.b_ki) hEqRev
  have hEvalEq : X.evalW X.R_wrapBase.handleP tH snap (BitCodec.encode gq) =
      (fun o => match o with | some p => p | none => ([], RAMSnapshot.empty X.R_wrapBase.r)) <$>
        ((fun o => o.map fun (out, c') => (out, (⟨c'.data, c'.touched⟩ : RAMSnapshot X.R_wrapBase.r))) <$>
          ramRunWithin (spec := X.W_chal) X.w RAMMacros.none X.R_wrapBase.handleP tH (tH - 8) cP) := by
    unfold evalW evalRAMPhase ramRunPhase; rw [hL0]; dsimp only
    have hP := hPE.ramRunWithin (W := X.W_chal) (fuel := tH - 8); rw [hfEq] at hP
    refine (congrArg (· >>= _) hP).trans ?_
    rw [Functor.map_map, map_eq_bind_pure_comp]; congr 1; funext o; cases o <;> rfl
  have hLHS_H : simulateQ (restrictHonest (ShortAnsAt X.W_chal ansB))
      (X.evalW X.R_wrapBase.handleP tH snap (BitCodec.encode gq)) =
      simulateQ (restrictHonest (ShortAnsAt X.W_chal ansB))
        ((fun o => match o with | some p => p | none => ([], RAMSnapshot.empty X.R_wrapBase.r)) <$>
          (do let ans ← (query (spec := unifSpec + X.W_chal) (.inr (.inr .revealDhSecrets)) :
                  OracleComp (unifSpec + X.W_chal) (X.W_chal.Range (.inr .revealDhSecrets)))
              pure (some (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans)))) := by
    rw [hEvalEq]
    conv_lhs => rw [simulateQ_map]
    conv_rhs => rw [simulateQ_map]
    exact congrArg _ hEqH
  have hRHS_eq : X.simMP ((fun o => match o with | some p => p | none => ([], RAMSnapshot.empty X.R_wrapBase.r)) <$>
        (do let ans ← (query (spec := unifSpec + X.W_chal) (.inr (.inr .revealDhSecrets)) :
                OracleComp (unifSpec + X.W_chal) (X.W_chal.Range (.inr .revealDhSecrets)))
            pure (some (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans)))) =
      (query (spec := unifSpec + keyIndSpec X.S) (.inr .revealDhSecrets) >>=
        fun (ans : KeyIndResponse) => pure (BitCodec.encode (α := KeyIndResponse) ans, snapOf ans)) := by
    simp only [map_bind, map_pure, simulateQ_bind, simulateQ_pure]; rfl
  exact (eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki X.S X.ℓ X.pt_le X.MP X.hP X.hSpqr
    (hndlKeyIndAnsBudget X.S X.b_ki) hLHS_H).trans (congrArg X.rKi hRHS_eq)

/-- Shared phase-level certificates for `X.R_wrapBase`, computing the `ansChal` transfer ONCE. -/
private theorem mkPhaseCerts (X : WrapCtx) : X.PhaseCerts := by
  have hw0 : 0 < X.w := hwPos X.hWin
  let Δ_step := hndlKindStepSlack X.S X.b_ki X.w
  have hDeltaGe52 : 52 ≤ Δ_step := by dsimp only [Δ_step, hndlKindStepSlack]; omega
  obtain ⟨hHInit, hHStep, hHFin⟩ := X.res.phases_halt
  obtain ⟨hCanInit0, hCanStepNoRev, hCanFin0⟩ :=
    rBase_noRevDh_canon X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs X.hLaw X.hPtWidth X.hW X.res
  let ansCl : X.W_chal.Domain → ℕ := ansBudgetSum (mprimAnsBudget X.ℓ) (fun _ => 2 ^ 20)
  have transferNoBad : ∀ {r : ℕ} (p : RAMProgram r) (t cR wR : ℕ)
      (qBuf : ℕ → List Bool → Prop) (post : List Bool → RAMSnapshot r → Prop)
      (snap : RAMSnapshot r) (bs : List Bool),
      (∀ rawLen qbs, qBuf rawLen qbs → ∃ q : X.W_chal.Domain, qbs = BitCodec.encode q ∧ ansCl q = X.ansChal q) →
      (∀ rawLen qbs, qBuf rawLen qbs → KindQBufOK X.S rawLen qbs) →
      RAMPhaseCanonQueriesWhere X.W_chal X.w qBuf p t ansCl snap bs →
      (RAMPhaseHaltsStepAt X.W_chal X.w p t t X.S_R ansCl X.memOK post snap bs ∧
        RAMPhaseMPrimCountAt X.W_chal X.w p t cR ansCl snap bs ∧
        RAMPhaseMPrimWordsAt X.W_chal X.w p t wR ansCl snap bs) →
      X.PhaseQuad p t cR wR post snap bs := by
    intro r p t cR wR qBuf post snap bs hEq hMono hCan ⟨⟨c₀, hl₀, hH₀⟩, hMC, hMW⟩
    have hTr := fun c hl => ramRun_transfer_of_noBadQuery (Q := t) (S := X.S_R) (ans₂ := X.ansChal)
      (memOK := X.memOK) (post := post) X.lawW hEq (c_rem := cR) (W_rem := wR) (hCan c hl)
    exact ⟨⟨c₀, hl₀, (hTr c₀ hl₀).2.1 hH₀⟩,
      fun c hl => Computational.Proofs.WordRAM.Compile.CanonQueries.ramCanonQueriesWhere_mono
        X.W_chal hMono _ _ _ _ _ (hTr c hl).1,
      fun c hl => (hTr c hl).2.2.1 (hMC c hl), fun c hl => (hTr c hl).2.2.2 (hMW c hl)⟩
  have hBufEqNoRev : ∀ rawLen bs,
      compKindExactBuf X.S X.MP_args hw0 (Q_noRevDh X.S X.ℓ X.w X.MP_args hw0) rawLen bs →
      ∃ q : X.W_chal.Domain, bs = BitCodec.encode q ∧ ansCl q = X.ansChal q := by
    intro _ _ hbuf
    obtain ⟨q, hbs, hqne⟩ := compKindExactBuf_noRevDh_imp_ne X.S X.ℓ X.w X.MP_args hw0 hbuf
    refine ⟨q, hbs, ?_⟩
    rcases q with _ | kq
    · rfl
    · exact (hndlKeyIndAnsChal_eq_classic_of_ne X.S X.b_ki (fun h => hqne (congrArg Sum.inr h))).symm
  have hSliceLift := fun (p₀ : RAMProgram X.R_base.r) => (hndlKindWrap_slices (w := X.w) p₀).1
  have hSliceHandle := (hndlKindWrap_slices (w := X.w) X.R_base.handleP).2.1
  have liftZeroPhase : ∀ (p₀ : RAMProgram X.R_base.r) (t cR wR : ℕ)
      (post : List Bool → RAMSnapshot X.R_base.r → Prop) (snap : RAMSnapshot X.R_wrapBase.r) (bs : List Bool),
      X.PhaseQuad p₀ t cR wR post (proj8 snap) bs →
      X.PhaseQuad (Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.liftRegs8 p₀) t cR wR
        (fun o s' => post o (proj8 s')) snap bs ∧
      eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
        (X.simMP (X.evalW (Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.liftRegs8 p₀) t snap bs))
        ((fun (o, s₀) => (o, unproj8 snap.data.regs s₀)) <$> X.simMP (X.evalW p₀ t (proj8 snap) bs)) := by
    intro p₀ t cR wR post snap bs ⟨⟨c₁, hL1, hH1⟩, hC1, hM1, hW1⟩
    obtain ⟨c₀, hL0, hRel0⟩ := ramLoad_proj8_lift snap bs c₁ hL1
    have hc0regs : c₀.data.regs = snap.data.regs := by
      unfold ramLoad at hL0; dsimp only at hL0; split_ifs at hL0; injection hL0 with h; rw [← h]
    have hEqH := evalRAMPhase_shiftLift8_restrictHonest (hSliceLift p₀) le_rfl
      (P := ShortAnsAt X.W_chal (ansBudgetSum (mprimAnsBudget X.ℓ) (hndlKeyIndAnsBudget X.S X.b_ki)))
      (shortAnsAt_sum_ansB_to_ansChal X.S X.ℓ X.b_ki) hL0 hL1 (PureExec.refl c₀) hRel0 hH1
    rw [hc0regs, ← simulateQ_map] at hEqH
    have hEq := eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki X.S X.ℓ X.pt_le X.MP X.hP X.hSpqr
      (hndlKeyIndAnsBudget X.S X.b_ki) hEqH
    rw [simulateQ_map] at hEq
    refine ⟨⟨⟨c₀, hL0, Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramRunHaltsAt_shiftLift8
        (off := 0) (Δt := 0) (hSliceLift p₀) le_rfl t t le_rfl hRel0 hH1⟩,
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := ramLoad_proj8_unlift snap bs c hl
        exact Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramCanonQueriesWhere_shiftLift8
          (off := 0) (Δt := 0) (hSliceLift p₀) le_rfl le_rfl t hRel' (hC1 c' hl'),
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := ramLoad_proj8_unlift snap bs c hl
        have := Option.some.inj (hl'.symm.trans hL1); subst this
        exact (ramMPrim_shiftLift8 (off := 0) (steps := 0) (W_rem := 0)
          (hSliceLift p₀) le_rfl le_rfl hRel' hH1).1 (hM1 c' hl'),
      fun c hl => by
        obtain ⟨c', hl', hRel'⟩ := ramLoad_proj8_unlift snap bs c hl
        have := Option.some.inj (hl'.symm.trans hL1); subst this
        exact (ramMPrim_shiftLift8 (off := 0) (steps := 0) (c_rem := 0)
          (hSliceLift p₀) le_rfl le_rfl hRel' hH1).2 (hW1 c' hl')⟩,
      hEq.trans (by congr 2)⟩
  have hInitL := liftZeroPhase X.R_base.initP X.R_base.tInit X.res.cInit X.res.wInit _
    (RAMSnapshot.empty X.R_wrapBase.r) (BitCodec.encode ())
    (transferNoBad _ _ _ _ _ _ _ _ (fun _ _ hf => hf.elim) (fun _ _ hf => hf.elim) hCanInit0
      ⟨hHInit.1, hHInit.2.2.1, hHInit.2.2.2⟩)
  have hFinL := fun m snap s b_out hm hI hR hM =>
    liftZeroPhase X.R_base.finishP X.R_base.tFin X.res.cFin X.res.wFin _ snap (BitCodec.encode b_out)
      (transferNoBad _ _ _ _ _ _ _ _ (fun _ _ hf => hf.elim) (fun _ _ hf => hf.elim)
        (hCanFin0 m (proj8 snap) s b_out hm hI hR)
        (let hF := hHFin m (proj8 snap) s b_out hm hI hR hM; ⟨hF.1, hF.2.2.1, hF.2.2.2⟩))
  have hNoRevAll : ∀ m (snap : RAMSnapshot X.R_wrapBase.r) s (gq : (BhGA X.S X.ℓ).Domain),
      m < X.qTot → X.res.InvN (m + 1) (proj8 snap) s → X.res.Reach (m + 1) s →
      (BitCodec.encode gq).length ≤ X.nIO → X.memOK snap.touched → gq ≠ .inl (.inl .revealDhSecrets) →
      let tH := stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq
      X.PhaseQuad X.R_wrapBase.handleP tH (X.res.cStepK (bhQueryKind gq)) (X.res.wStepK (bhQueryKind gq))
        (X.StepPost m gq) snap (BitCodec.encode gq) ∧
      ∃ regs_s : Fin (X.R_base.r + 8) → ℕ,
        eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
          (X.simMP (X.evalW X.R_wrapBase.handleP tH snap (BitCodec.encode gq)))
          ((fun (o, s₀) => (o, unproj8 regs_s s₀)) <$>
            X.simMP (X.evalW X.R_base.handleP (stepFuel X.w X.R_base.tStep X.R_base.tStepK (bhGame X.S X.ℓ) gq)
              (proj8 snap) (BitCodec.encode gq))) := by
    intro m snap s gq hm hI hR hgq hM hRev tH
    let tH_base := stepFuel X.w X.R_base.tStep X.R_base.tStepK (bhGame X.S X.ℓ) gq
    have htHEq : tH = tH_base + Δ_step := stepFuel_hndlWrap_eq X.w X.R_base Δ_step gq
    obtain ⟨⟨c₁, hL1, hH1⟩, hC1, hM1, hW1⟩ :=
      transferNoBad _ _ _ _ _ _ _ _ hBufEqNoRev
        (fun rawLen bs hbuf => by
          rcases bs with _ | ⟨_ | _, _⟩ <;>
            exact compKindExactBuf_noRevDh_imp_kindQBufOK X.S X.ℓ X.w X.MP_args hw0 (rawLen := rawLen) hbuf)
        (hCanStepNoRev m (proj8 snap) s gq hm hI hR hgq hRev)
        (let hS := hHStep m (proj8 snap) s gq hm hI hR hgq hM; ⟨hS.1, hS.2.2.1, hS.2.2.2⟩)
    obtain ⟨c₀, hL0, _⟩ := ramLoad_proj8_lift snap (BitCodec.encode gq) c₁ hL1
    have hTch0Sub : c₀.touched ⊆ Finset.range X.S_R := by
      unfold ramLoad at hL0; dsimp only at hL0
      split_ifs at hL0; injection hL0 with hc0; rw [← hc0]
      intro a ha; simp only [Finset.mem_union, Finset.mem_range] at ha ⊢
      rcases ha with h1 | h2
      · exact hM a h1
      · have hPL : (packBits X.w (BitCodec.encode gq)).length ≤ X.nIO := by
          rw [packBits_length hw0]; exact (wordsFor_le_self X.w _).trans hgq
        dsimp only [S_R]; clear * - h2 hPL; omega
    have hc0q : c₀.queries = 0 := by
      unfold ramLoad at hL0; dsimp only at hL0; split_ifs at hL0; injection hL0 with hc0; rw [← hc0]
    obtain ⟨steps, cP, hStepsLe, hPE, hRelP⟩ :=
      (hndlKindPrologue_dispatch (T := tH) (S_mem := X.S_R) X.hWin.1 X.R_base.handleP X.memOK snap gq hL0 hL1
        (by clear * - htHEq hDeltaGe52; omega)
        ((Finset.card_le_card hTch0Sub).trans (by simp))
        (fun a ha => Finset.mem_range.mp (hTch0Sub ha))).2 hRev
    have hfEq : steps + (tH - steps) = tH := Nat.add_sub_cancel' (by clear * - htHEq hDeltaGe52 hStepsLe; omega)
    have hStepLeT : tH_base + steps ≤ tH := by clear * - htHEq hDeltaGe52 hStepsLe; omega
    have hBaseLeRem : tH_base ≤ tH - steps := by clear * - htHEq hDeltaGe52 hStepsLe; omega
    have hHaltPostW : ramRunHaltsAt X.W_chal X.w X.R_wrapBase.handleP tH tH X.S_R X.ansChal X.memOK
        (X.StepPost m gq) (tH - steps) cP :=
      Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.ramRunHaltsAt_mono
        (by clear * - htHEq hDeltaGe52; omega : tH_base ≤ tH) le_rfl (fun _ h => h)
        (fun _ _ hp hne => ⟨(hp hne).1, (hp hne).2.1.trans (bhAnsBudgetTight_le_hndlBhAnsBudget X.S X.ℓ X.b X.qStart gq),
          (hp hne).2.2.1, (hp hne).2.2.2⟩)
        (Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramRunHaltsAt_shiftLift8
          hSliceHandle hStepLeT tH_base (tH - steps) hBaseLeRem hRelP hH1)
    have hHaltAll := hPE.ramRunHaltsAt (by rw [hc0q]; exact Nat.zero_le _) hHaltPostW; rw [hfEq] at hHaltAll
    have hCanAll : ramCanonQueriesWhere X.W_chal X.w (KindQBufOK X.S) X.R_wrapBase.handleP tH X.ansChal tH c₀ := by
      have h := hPE.ramCanonQueriesWhere
        (Computational.Proofs.Hndl.WordRAM.CompCli.RamGadgets.ramCanonQueriesWhere_shiftLift8_of_halts
          hSliceHandle hStepLeT tH_base (tH - steps) hBaseLeRem hRelP hH1 (hC1 c₁ hL1))
      rwa [hfEq] at h
    have hMpCAll : ramMPrimCountAt X.W_chal X.w X.R_wrapBase.handleP tH X.ansChal tH
        (X.res.cStepK (bhQueryKind gq)) c₀ := by
      have h := (ramMPrim_of_pureExec (W_rem := 0) hPE).1
        ((ramMPrim_shiftLift8 (W_rem := 0) hSliceHandle hStepLeT hBaseLeRem hRelP hH1).1 (hM1 c₁ hL1))
      rwa [hfEq] at h
    have hMpWAll : ramMPrimWordsAt X.W_chal X.w X.R_wrapBase.handleP tH X.ansChal tH
        (X.res.wStepK (bhQueryKind gq)) c₀ := by
      have h := (ramMPrim_of_pureExec (c_rem := 0) hPE).2
        ((ramMPrim_shiftLift8 (c_rem := 0) hSliceHandle hStepLeT hBaseLeRem hRelP hH1).2 (hW1 c₁ hL1))
      rwa [hfEq] at h
    have hEqH := evalRAMPhase_shiftLift8_restrictHonest hSliceHandle hStepLeT
      (P := ShortAnsAt X.W_chal (ansBudgetSum (mprimAnsBudget X.ℓ) (hndlKeyIndAnsBudget X.S X.b_ki)))
      (shortAnsAt_sum_ansB_to_ansChal X.S X.ℓ X.b_ki) hL0 hL1 hPE hRelP hH1
    rw [← simulateQ_map] at hEqH
    have hEq := eqOnAnsAt_simMPrimAdv_of_restrictHonest_ki X.S X.ℓ X.pt_le X.MP X.hP X.hSpqr
      (hndlKeyIndAnsBudget X.S X.b_ki) hEqH
    rw [simulateQ_map] at hEq
    refine ⟨⟨⟨c₀, hL0, hHaltAll⟩,
      fun c hl => by have := Option.some.inj (hl.symm.trans hL0); subst this; exact hCanAll,
      fun c hl => by have := Option.some.inj (hl.symm.trans hL0); subst this; exact hMpCAll,
      fun c hl => by have := Option.some.inj (hl.symm.trans hL0); subst this; exact hMpWAll⟩,
      cP.data.regs, hEq.trans (by congr 2)⟩
  refine ⟨hInitL.1, fun m snap s b_out hm hI hR hM => (hFinL m snap s b_out hm hI hR hM).1,
    fun m snap s gq hm hI hR hgq hM => ?_, hInitL.2,
    fun m snap s b_out hm hI hR hM => (hFinL m snap s b_out hm hI hR hM).2,
    fun m snap s gq hm hI hR hgq hM hRev => (hNoRevAll m snap s gq hm hI hR hgq hM hRev).2⟩
  by_cases hRev : gq = .inl (.inl .revealDhSecrets)
  · subst hRev; exact (X.revDh_step snap s hI hR hM).1
  · exact (hNoRevAll m snap s gq hm hI hR hgq hM hRev).1

/-- Assemble `HndlKindChainWithin` from `X.PhaseCerts`. -/
private theorem mkChain (X : WrapCtx) (C : X.PhaseCerts) :
    HndlKindChainWithin (Pt := X.Pt) X.S X.ℓ X.b X.b_ki X.qStart X.w X.nIO X.qTot (X.cnt 0) (X.cnt 1)
      X.S_R (ramTime X.c_min X.qTot X.nIO + X.qTot * (X.nIO + 1)) X.c_min
      (21800 * X.c_min + 32 * (X.qTot * (X.nIO + 1))) X.R_wrap := by
  let twoOps := compTwoOpsInst X.ℓ X.Pt X.w X.hWin
  let E := compFullEMF X.ℓ X.Pt X.w (extraTblOfTwoOps twoOps)
  let sc := compKindSampCode X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)
  let Δ_step := hndlKindStepSlack X.S X.b_ki X.w
  let T_R_wrap := ramTime X.c_min X.qTot X.nIO + X.qTot * (X.nIO + 1)
  let W_R_exec := 21800 * X.c_min + 32 * (X.qTot * (X.nIO + 1))
  have hDeltaLeIO := (hndlKindStepSlack_bounds X.S X.ℓ X.qep X.b X.qStart X.n X.w X.hWin.1).2.2
  have hcc64 : (e2eTargetGameCodecSat X.S X.ℓ X.Pt X.w).codecCost ≤ 64 := by
    simp only [e2eTargetGameCodecSat, CryptoVerification.E2E.e2eTargetGameCodec]; decide
  obtain ⟨⟨hBK_u, hcW_u, hc0_u⟩, hover_u⟩ := X.res.over_unif
  have hTimeCd := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds.haltedPureKindRedCd_time_le_modelRAMTime_sessionIO
    X.S X.ℓ X.Pt X.MP_args 35 X.qep X.w X.n_h (hwPos X.hWin) X.b X.qStart X.qs
    (e2eTargetGameCodecSat X.S X.ℓ X.Pt X.w) rfl rfl hcc64
    E (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc X.qcs.qc)
    X.res.rc [X.res.f0, X.res.f1] hover_u hBK_u hcW_u hc0_u
  dsimp only at hTimeCd
  rw [← haltedPureKindRedSat_eq_cd X.S X.ℓ X.MP_args X.qep X.w X.hWin X.b X.qStart X.qDR X.qInst] at hTimeCd
  obtain ⟨hB_k, hXF_k, hf0_k, hf1_k, hXF_sc, hXa_sc, hXb_sc, hk_sum, hk0⟩ := X.res.kind_params
  obtain ⟨hKB_base, _⟩ := Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit.ramKindBudget_wide_sessionIO
    X.S X.ℓ X.MP X.res.B_orig X.res.cXF X.qep X.w X.n_h X.hWin.1 X.hWin X.b X.qStart X.qs E
    (Computational.Proofs.WordRAM.Compile.ExtAssembleC.concreteExtCodeC sc X.qcs.qc)
    X.res.rc X.res.f0 X.res.f1 hB_k hXF_k hf0_k hf1_k hXF_sc hXa_sc hXb_sc hk_sum hk0
  obtain ⟨hUnCostU, hUnCostK⟩ :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.redsHalted_kindRed_unlifted_costs_le
      (Pt := X.Pt) X.S X.ℓ X.MP.P X.MP.sP.C X.MP.sP.K X.qep X.MP.sP.decT X.MP.sP.encT X.b X.qStart X.qs
  obtain ⟨hcI, hcF, hcS0, hcS1, hwI, hwF, hwS0, hwS1⟩ := X.res.cw_caps_le
  have hLoopGen : ∀ (RemOK : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop),
      (∀ m k0 k1 Tr cr Wr, RemOK m k0 k1 Tr cr Wr → X.R_wrapBase.tFin ≤ Tr ∧ X.res.cFin ≤ cr ∧ X.res.wFin ≤ Wr) →
      (∀ m k0 k1 Tr cr Wr (gq : (BhGA X.S X.ℓ).Domain),
        RemOK (m + 1) k0 k1 Tr cr Wr → (BitCodec.encode gq).length ≤ X.nIO →
        (if bhQueryKind gq = 1 then 0 < k1 else 0 < k0) →
        let tH := stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq
        let ki := bhQueryKind gq
        tH ≤ Tr ∧ X.res.cStepK ki ≤ cr ∧ X.res.wStepK ki ≤ Wr ∧
          RemOK m (if ki = 1 then k0 else k0 - 1) (if ki = 1 then k1 - 1 else k1)
            (Tr - tH) (cr - X.res.cStepK ki) (Wr - X.res.wStepK ki)) →
      ∀ m k0 k1 Tr cr Wr (snap : RAMSnapshot X.R_wrapBase.r) (s : X.Rk.σ.denote),
        m ≤ X.qTot → RemOK m k0 k1 Tr cr Wr → X.memOK snap.touched → X.res.InvN m (proj8 snap) s → X.res.Reach m s →
        HndlKindLoopWithin (Pt := X.Pt) X.S X.ℓ X.b X.b_ki X.qStart X.w X.nIO X.S_R X.R_wrapBase m k0 k1 Tr cr Wr snap := by
    intro RemOK hFinB hStepB m
    induction m with
    | zero =>
        intro k0 k1 Tr cr Wr snap s hle hRem hm hI hR b_out
        obtain ⟨hSF, hCF, hCntF, hWF⟩ := C.wrapFin 0 snap s b_out hle hI hR hm
        obtain ⟨hT, hC, hW'⟩ := hFinB 0 k0 k1 Tr cr Wr hRem
        exact ⟨X.R_wrapBase.tFin, X.res.cFin, X.res.wFin, le_rfl, hT, hC, hW', hSF, hCF, hCntF, hWF⟩
    | succ m ih =>
        intro k0 k1 Tr cr Wr snap s hle hRem hm hI hR
        refine ⟨fun b_out => ?_, fun gq hlen hkpos => ?_⟩
        · obtain ⟨hSF, hCF, hCntF, hWF⟩ := C.wrapFin (m + 1) snap s b_out hle hI hR hm
          obtain ⟨hT, hC, hW'⟩ := hFinB (m + 1) k0 k1 Tr cr Wr hRem
          exact ⟨X.R_wrapBase.tFin, X.res.cFin, X.res.wFin, le_rfl, hT, hC, hW', hSF, hCF, hCntF, hWF⟩
        · obtain ⟨hSH, hCH, hCntH, hWH⟩ := C.wrapStep m snap s gq (by omega) hI hR hlen hm
          obtain ⟨hT, hC, hW', hRem'⟩ := hStepB m k0 k1 Tr cr Wr gq hRem hlen hkpos
          refine ⟨_, X.res.cStepK (bhQueryKind gq), X.res.wStepK (bhQueryKind gq), le_rfl, hT, hC, hW',
            ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ (ramPhaseHaltsStepAt_with_memOK hSH),
            hCH, hCntH, hWH⟩
          intro outBits snap' ⟨hm', hp⟩ hne'
          obtain ⟨hAns, hBud, hWF, s', hI', hR'⟩ := hp hne'
          exact ⟨hAns, hBud, hWF, ih _ _ _ _ _ snap' s' (by omega) hRem' hm' hI' hR'⟩
  have hBaseTot : X.R_base.tInit + X.qTot * X.R_base.tStep + X.R_base.tFin ≤
      ramTime (CryptoVerification.E2E.bhE2ECostBudgetMin X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ) X.qTot X.nIO := by
    have h0 := hTimeCd.2; rwa [zeroStepAtZero_total] at h0
  have hBaseKBTot : X.R_base.tInit +
      (X.cnt 0 * (X.res.f0 + ramKindIO X.w X.nIO) + X.cnt 1 * (X.res.f1 + ramKindIO X.w X.nIO)) +
      X.R_base.tFin ≤ ramTime (bhE2ECostBudgetByKindN X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ) X.qTot X.nIO := by
    have hsum := hKB_base.2; rwa [Fin.sum_univ_two] at hsum
  have hInitM := ramPhaseHaltsStepAt_with_memOK C.wrapInit.1
  have hWrapBaseIF : X.R_wrapBase.tInit = X.R_base.tInit ∧ X.R_wrapBase.tFin = X.R_base.tFin := ⟨rfl, rfl⟩
  rcases Nat.eq_zero_or_pos X.qTot with hq0 | hqPos
  · have hWrapZ : X.R_wrap = { X.R_wrapBase with tStep := 0 } := by
      dsimp only [R_wrap, hndlKindWrapTransducer, zeroStepAtZero]
      change (if X.qTot = 0 then { X.R_wrapBase with tStep := 0 } else X.R_wrapBase) = _
      simp only [hq0, ↓reduceIte]
    have hZBud : X.R_wrapBase.tInit + X.R_wrapBase.tFin ≤ T_R_wrap ∧
        X.res.cInit + X.res.cFin ≤ X.c_min ∧ X.res.wInit + X.res.wFin ≤ W_R_exec := by
      rw [hWrapBaseIF.1, hWrapBaseIF.2]
      dsimp only [T_R_wrap, W_R_exec, c_min, modelStepCostMin]
      rcases Nat.le_total (CryptoVerification.E2E.bhE2ECostBudgetMin X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ)
          (bhE2ECostBudgetByKindN X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ) with hle | hle
      · rw [min_eq_left hle]
        dsimp only [qTot, qDR, qInst, cnt, nIO, n_h] at hBaseTot hcI hcF hwI hwF hUnCostU ⊢
        exact ⟨by clear * - hBaseTot; omega, by clear * - hcI hcF hUnCostU; omega, by clear * - hwI hwF hUnCostU; omega⟩
      · rw [min_eq_right hle]
        dsimp only [qTot, qDR, qInst, cnt, nIO, n_h] at hBaseKBTot hcI hcF hwI hwF hUnCostK ⊢
        exact ⟨by clear * - hBaseKBTot; omega, by clear * - hcI hcF hUnCostK; omega, by clear * - hwI hwF hUnCostK; omega⟩
    obtain ⟨hZT, hZC, hZW⟩ := hZBud
    rw [hWrapZ]; unfold HndlKindChainWithin; rw [hq0]
    dsimp only [T_R_wrap, W_R_exec] at hZT hZW
    rw [hq0] at hZT hZW
    refine ⟨X.R_wrapBase.tInit, X.res.cInit, X.res.wInit, le_rfl,
      by clear * - hZT; omega, by clear * - hZC; omega, by clear * - hZW; omega,
      ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ hInitM,
      C.wrapInit.2.1, C.wrapInit.2.2.1, C.wrapInit.2.2.2⟩
    rintro _ snap₀ ⟨hm₀, s₀, hI₀, hR₀⟩ b_out; rw [hq0] at hI₀ hR₀
    obtain ⟨hSF, hCF, hCntF, hWF⟩ := C.wrapFin 0 snap₀ s₀ b_out (by omega) hI₀ hR₀ hm₀
    exact ⟨X.R_wrapBase.tFin, X.res.cFin, X.res.wFin, le_rfl,
      by clear * - hZT; omega, by clear * - hZC; omega, by clear * - hZW; omega, hSF, hCF, hCntF, hWF⟩
  · have hWrapEq : X.R_wrap = X.R_wrapBase := by
      have hne : X.qTot ≠ 0 := Nat.ne_of_gt hqPos
      dsimp only [R_wrap, hndlKindWrapTransducer, zeroStepAtZero]
      change (if X.qTot = 0 then { X.R_wrapBase with tStep := 0 } else X.R_wrapBase) = X.R_wrapBase
      simp only [hne, ↓reduceIte]
    rw [hWrapEq]
    rcases Nat.le_total (CryptoVerification.E2E.bhE2ECostBudgetMin X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ)
        (bhE2ECostBudgetByKindN X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ) with hle | hle
    · have hcmin_eq : X.c_min = CryptoVerification.E2E.bhE2ECostBudgetMin X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ :=
        min_eq_left hle
      let cS := X.Re.kindRed.handle.cost
      let wS := 21800 * X.Re.kindRed.handle.cost + 16 * (X.nIO + 1)
      have hWrapTime : X.R_wrapBase.tInit + X.qTot * X.R_wrapBase.tStep + X.R_wrapBase.tFin ≤ T_R_wrap := by
        change X.R_base.tInit + X.qTot * (X.R_base.tStep + Δ_step) + X.R_base.tFin ≤ _
        have hMul : X.qTot * (X.R_base.tStep + Δ_step) = X.qTot * X.R_base.tStep + X.qTot * Δ_step := by ring
        have hQDelta : X.qTot * Δ_step ≤ X.qTot * (X.nIO + 1) := Nat.mul_le_mul_left X.qTot hDeltaLeIO
        dsimp only [T_R_wrap]; rw [hcmin_eq]; clear * - hBaseTot hMul hQDelta; omega
      have hcSum : X.res.cInit + X.qTot * cS + X.res.cFin ≤ X.c_min := by
        rw [hcmin_eq]; dsimp only [cS, Re, qTot, qDR, qInst] at *
        clear * - hcI hcF hUnCostU; omega
      have hwSum : X.res.wInit + X.qTot * wS + X.res.wFin ≤ W_R_exec := by
        have hmul : X.qTot * wS = 21800 * (X.qTot * X.Re.kindRed.handle.cost) + 16 * (X.qTot * (X.nIO + 1)) := by
          dsimp only [wS]; ring
        dsimp only [W_R_exec]; rw [hcmin_eq]; dsimp only [Re, qTot, qDR, qInst] at hmul hUnCostU ⊢
        clear * - hwI hwF hmul hUnCostU; omega
      refine ⟨X.R_wrapBase.tInit, X.res.cInit, X.res.wInit, le_rfl,
        by clear * - hWrapTime; omega, by clear * - hcSum; omega, by clear * - hwSum; omega,
        ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ hInitM,
        C.wrapInit.2.1, C.wrapInit.2.2.1, C.wrapInit.2.2.2⟩
      rintro _ snap₀ ⟨hm₀, s₀, hI₀, hR₀⟩
      refine hLoopGen (fun m _ _ Tr cr Wr =>
          X.R_wrapBase.tFin + m * X.R_wrapBase.tStep ≤ Tr ∧ X.res.cFin + m * cS ≤ cr ∧ X.res.wFin + m * wS ≤ Wr)
        (fun _ _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨by omega, by omega, by omega⟩)
        (fun m _ _ Tr cr Wr gq ⟨hT, hC, hW'⟩ _ _ => by
          have htLe : stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq ≤ X.R_wrapBase.tStep :=
            Nat.min_le_left _ _
          have hkiC : X.res.cStepK (bhQueryKind gq) ≤ cS := by
            rcases hki : bhQueryKind gq with ⟨_ | ⟨_ | _⟩, _⟩
            · exact hcS0
            · exact hcS1.trans (Nat.min_le_left _ _)
            · omega
          have hkiW : X.res.wStepK (bhQueryKind gq) ≤ wS := by
            rcases hki : bhQueryKind gq with ⟨_ | ⟨_ | _⟩, _⟩
            · exact hwS0
            · exact hwS1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 21800 (Nat.min_le_left _ _)) _)
            · omega
          rw [Nat.succ_mul] at hT hC hW'; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
        X.qTot (X.cnt 0) (X.cnt 1) _ _ _ snap₀ s₀ le_rfl
        ⟨by clear * - hWrapTime; omega, by clear * - hcSum; omega, by clear * - hwSum; omega⟩ hm₀ hI₀ hR₀
    · have hcmin_eq : X.c_min = bhE2ECostBudgetByKindN X.S X.b X.qStart X.qDR X.qInst X.qep X.ℓ := min_eq_right hle
      have hWrapKB : X.R_wrapBase.tInit + X.cnt 0 * (X.res.f0 + ramKindIO X.w X.nIO) +
          X.cnt 1 * (X.res.f1 + ramKindIO X.w X.nIO) + X.qTot * Δ_step + X.R_wrapBase.tFin ≤ T_R_wrap := by
        rw [hWrapBaseIF.1, hWrapBaseIF.2]
        have hQDelta : X.qTot * Δ_step ≤ X.qTot * (X.nIO + 1) := Nat.mul_le_mul_left X.qTot hDeltaLeIO
        dsimp only [T_R_wrap]; rw [hcmin_eq]; clear * - hBaseKBTot hQDelta; omega
      have hcSum : X.res.cInit + X.cnt 0 * X.res.cStepK 0 + X.cnt 1 * X.res.cStepK 1 + X.res.cFin ≤ X.c_min := by
        have h0 := Nat.mul_le_mul_left (X.cnt 0) hcS0
        have h1 := Nat.mul_le_mul_left (X.cnt 1) (hcS1.trans (Nat.min_le_right _ _))
        rw [hcmin_eq]; dsimp only [cnt, qDR, qInst] at h0 h1 hUnCostK ⊢
        clear * - hcI hcF h0 h1 hUnCostK; omega
      have hwSum : X.res.wInit + X.cnt 0 * X.res.wStepK 0 + X.cnt 1 * X.res.wStepK 1 + X.res.wFin ≤ W_R_exec := by
        have h0 := Nat.mul_le_mul_left (X.cnt 0) hwS0
        have h1 := Nat.mul_le_mul_left (X.cnt 1)
          (hwS1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 21800 (Nat.min_le_right _ _)) _))
        have hio0 : X.cnt 0 * (X.nIO + 1) ≤ X.qTot * (X.nIO + 1) :=
          Nat.mul_le_mul_right _ (by dsimp only [cnt, bhKindCounts, qTot, qDR]; clear * -; omega)
        have hio1 : X.cnt 1 * (X.nIO + 1) ≤ X.qTot * (X.nIO + 1) :=
          Nat.mul_le_mul_right _ (by dsimp only [cnt, bhKindCounts, qTot, qDR]; clear * -; omega)
        have hmul0 : X.cnt 0 * (21800 * X.Re.kindRed.handle.cost + 16 * (X.nIO + 1)) =
            21800 * (X.cnt 0 * X.Re.kindRed.handle.cost) + 16 * (X.cnt 0 * (X.nIO + 1)) := by ring
        have hmul1 : X.cnt 1 * (21800 * (2 * _root_.ReductionDsl.bits (onlineClampedBudget X.b).q_total + 1610) +
            16 * (X.nIO + 1)) =
            21800 * (X.cnt 1 * (2 * _root_.ReductionDsl.bits (onlineClampedBudget X.b).q_total + 1610)) +
              16 * (X.cnt 1 * (X.nIO + 1)) := by ring
        dsimp only [W_R_exec]; rw [hcmin_eq]
        dsimp only [Re, cnt, qTot, qDR, qInst, nIO, n_h] at hwI hwF h0 h1 hio0 hio1 hmul0 hmul1 hUnCostK ⊢
        clear * - hwI hwF h0 h1 hio0 hio1 hmul0 hmul1 hUnCostK; omega
      refine ⟨X.R_wrapBase.tInit, X.res.cInit, X.res.wInit, le_rfl,
        by clear * - hWrapKB; omega, by clear * - hcSum; omega, by clear * - hwSum; omega,
        ramPhaseHaltsStepAt_mono le_rfl le_rfl (fun _ h => h) ?_ hInitM,
        C.wrapInit.2.1, C.wrapInit.2.2.1, C.wrapInit.2.2.2⟩
      rintro _ snap₀ ⟨hm₀, s₀, hI₀, hR₀⟩
      refine hLoopGen (fun m k0 k1 Tr cr Wr =>
          k0 * (X.res.f0 + ramKindIO X.w X.nIO) + k1 * (X.res.f1 + ramKindIO X.w X.nIO) + m * Δ_step + X.R_wrapBase.tFin ≤ Tr ∧
          k0 * X.res.cStepK 0 + k1 * X.res.cStepK 1 + X.res.cFin ≤ cr ∧
          k0 * X.res.wStepK 0 + k1 * X.res.wStepK 1 + X.res.wFin ≤ Wr)
        (fun _ _ _ _ _ _ ⟨h1, h2, h3⟩ => ⟨by omega, by omega, by omega⟩)
        (fun m k0 k1 Tr cr Wr gq ⟨hT, hC, hW'⟩ hlen hkpos => by
          have htB := stepFuel_bhGame_two_le_loc X.w X.R_base.tStep X.res.f0 X.res.f1 X.nIO gq hlen
          have htEq : stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq =
              stepFuel X.w X.R_base.tStep [X.res.f0, X.res.f1] (bhGame X.S X.ℓ) gq + Δ_step :=
            stepFuel_hndlWrap_eq X.w X.R_base Δ_step gq
          have hmD : (m + 1) * Δ_step = m * Δ_step + Δ_step := Nat.succ_mul m Δ_step
          rcases hki : bhQueryKind gq with ⟨_ | ⟨_ | _⟩, hklt⟩
          · have hne : (0 : Fin 2) ≠ 1 := by decide
            have hki0 : bhQueryKind gq = 0 := hki
            dsimp only at hkpos htB ⊢
            rw [hki0] at hkpos htB
            rw [show (⟨0, hklt⟩ : Fin 2) = 0 from rfl]
            simp only [hne, ↓reduceIte] at hkpos htB ⊢
            have hm0 := Nat.add_mul (k0 - 1) 1 (X.res.f0 + ramKindIO X.w X.nIO)
            have hmc := Nat.add_mul (k0 - 1) 1 (X.res.cStepK 0)
            have hmw := Nat.add_mul (k0 - 1) 1 (X.res.wStepK 0)
            rw [show k0 - 1 + 1 = k0 by omega, one_mul] at hm0 hmc hmw
            exact ⟨by rw [htEq]; clear * - hT htB hmD hm0; omega, by clear * - hC hmc; omega,
              by clear * - hW' hmw; omega, by rw [htEq]; clear * - hT htB hmD hm0; omega,
              by clear * - hC hmc; omega, by clear * - hW' hmw; omega⟩
          · have hki1 : bhQueryKind gq = 1 := hki
            dsimp only at hkpos htB ⊢
            rw [hki1] at hkpos htB
            rw [show (⟨0 + 1, hklt⟩ : Fin 2) = 1 from rfl]
            simp only [↓reduceIte] at hkpos htB ⊢
            have hm1 := Nat.add_mul (k1 - 1) 1 (X.res.f1 + ramKindIO X.w X.nIO)
            have hmc := Nat.add_mul (k1 - 1) 1 (X.res.cStepK 1)
            have hmw := Nat.add_mul (k1 - 1) 1 (X.res.wStepK 1)
            rw [show k1 - 1 + 1 = k1 by omega, one_mul] at hm1 hmc hmw
            exact ⟨by rw [htEq]; clear * - hT htB hmD hm1; omega, by clear * - hC hmc; omega,
              by clear * - hW' hmw; omega, by rw [htEq]; clear * - hT htB hmD hm1; omega,
              by clear * - hC hmc; omega, by clear * - hW' hmw; omega⟩
          · omega)
        X.qTot (X.cnt 0) (X.cnt 1) _ _ _ snap₀ s₀ le_rfl
        ⟨by clear * - hWrapKB; omega, by clear * - hcSum; omega, by clear * - hwSum; omega⟩ hm₀ hI₀ hR₀

/-- Inductive loop invariant for `HndlKindObsLoop` (split out to keep heartbeat usage small). -/
private theorem mkObsLoop (X : WrapCtx) (C : X.PhaseCerts) (P : X.PhaseOKCerts) :
    ∀ m k0 k1 (snap : RAMSnapshot X.R_wrapBase.r) (s : X.Rk.σ.denote),
      m ≤ X.qTot → X.memOK snap.touched → X.res.InvN m (proj8 snap) s → X.res.Reach m s →
      HndlKindObsLoop X.S X.ℓ X.MP X.b X.b_ki X.qStart X.w X.nIO X.R_wrapBase m k0 k1 snap := by
  have hShortMPrim := hndlKind_mprim_short X.S X.ℓ X.pt_le X.MP X.hP X.hSpqr
  obtain ⟨_, hHStep, _⟩ := X.res.phases_halt
  obtain ⟨_, hRstep⟩ := X.res.reach_ok
  obtain ⟨_, hCanStepNoRev, _⟩ :=
    rBase_noRevDh_canon X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs X.hLaw X.hPtWidth X.hW X.res
  let eW := compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ _; trivial
  | succ m ih =>
      intro k0 k1 snap s hle hM hI hR
      dsimp only [HndlKindObsLoop]; intro gq hlen _ p hp
      have hmLt : m < X.qTot := by omega
      by_cases hRev : gq = .inl (.inl .revealDhSecrets)
      · subst hRev
        obtain ⟨snapOf, hPostRev, hEqRev⟩ := (X.revDh_step snap s hI hR hM).2
        unfold eqOnAnsAt at hEqRev; rw [hEqRev] at hp
        simp only [simulateQ_bind, simulateQ_pure, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hp
        rcases hp with ⟨ans, hans, rfl⟩
        have hQ : simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
            (query (spec := unifSpec + keyIndSpec X.S) (.inr .revealDhSecrets)) =
            restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki) (.inr .revealDhSecrets) := by
          simp [OracleSpec.query]
        rw [hQ] at hans; simp only [restrictAnsAt, support_map, Set.mem_image] at hans
        rcases hans with ⟨⟨(ans' : KeyIndResponse), hAnsShort⟩, _, rfl⟩
        obtain ⟨hM', hI', hR'⟩ := hPostRev ans' hAnsShort
        have hNonEmpty : BitCodec.encode (α := KeyIndResponse) ans' ≠ [] := by
          intro hNil; have hL := lawful_keyIndResponse ans' []
          rw [hNil, List.nil_append] at hL
          have : BitCodec.decode (α := KeyIndResponse) [] = none := rfl
          rw [this] at hL; cases hL
        have hDec : (bhGame X.S X.ℓ).decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode ans') = ans' := by
          change decodeOrDefault _ (BitCodec.encode ans') = ans'; unfold decodeOrDefault
          have hL := lawful_keyIndResponse ans' []; simp only [List.append_nil] at hL; rw [hL]
        have hLenAns : (BitCodec.encode ans').length ≤
            hndlBhAnsBudget X.S X.ℓ X.b X.qStart (.inl (.inl .revealDhSecrets)) := by
          unfold ShortAnsAt at hAnsShort
          have hE : (BitCodec.encode (⟨.revealDhSecrets, ans'⟩ : Σ q', (keyIndSpec X.S).Range q')).length =
              (BitCodec.encode (KeyIndQuery.revealDhSecrets : KeyIndQuery X.S)).length +
                (BitCodec.encode ans').length := List.length_append
          rw [hE] at hAnsShort; dsimp only [hndlBhAnsBudget, hndlKeyIndAnsBudget, b_ki] at hAnsShort ⊢
          clear * - hAnsShort; omega
        exact ⟨hNonEmpty, ⟨ans', rfl, hDec⟩, hLenAns, trivial,
          ih _ _ (snapOf ans') s (by omega) hM' hI' hR'⟩
      · obtain ⟨regs_s, hEqW⟩ := C.evalNoRev m snap s gq hmLt hI hR hlen hM hRev
        unfold eqOnAnsAt at hEqW; rw [hEqW, simulateQ_map, support_map, Set.mem_image] at hp
        rcases hp with ⟨⟨outBits, snapB⟩, hmemB, rfl⟩
        have hNB := evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery (Bad := (· = .revealDhSecrets))
          X.lawW X.MP X.kiLe20 hShortMPrim
          (fun _ _ hbuf => by
            obtain ⟨q, hbs, hqne⟩ := compKindExactBuf_noRevDh_imp_ne X.S X.ℓ X.w X.MP_args (hwPos X.hWin) hbuf
            exact ⟨q, hbs, fun kq hk hEq => hqne (by rw [hk, hEq])⟩)
          (hCanStepNoRev m (proj8 snap) s gq hmLt hI hR hlen hRev)
        dsimp only [simMP, evalW] at hmemB
        have hmemB' := Eq.mp (congrArg ((outBits, snapB) ∈ ·)
          (support_restrictAnsAt_eq_of_noBadQuery X.kiEqHndl _ hNB)) hmemB
        obtain ⟨v, hv, _, hneOut, hEnc, hDec, hTight, hWF, hI'⟩ :=
          phaseOKG_support_of_answersIn eW X.w RAMMacros.none (@sEnc _ _) X.qcs.A _ _ _ _ _ _ _ _
            (P.stepOK m gq (proj8 snap) s hmLt hlen hI hR) X.implObs P.ansObs (outBits, snapB)
            (by dsimp only [implObs]; rw [QueryImpl.simulateQ_compose]; exact hmemB')
        have hM' : X.memOK (unproj8 regs_s snapB).touched :=
          (evalRAMPhase_post_of_haltsStepAt
            (ramPhaseHaltsStepAt_with_memOK (hHStep m (proj8 snap) s gq hmLt hI hR hlen hM).1)
            (mem_supportWhere_evalRAMPhase_of_simMPrim hShortMPrim X.kiLe20 hmemB')).1
        exact ⟨hneOut, ⟨(e2eTargetGameCodecSat X.S X.ℓ X.Pt X.w).rdec gq v.1, hEnc, hDec⟩,
          hTight.trans (bhAnsBudgetTight_le_hndlBhAnsBudget X.S X.ℓ X.b X.qStart gq),
          by rw [hDec]; exact hWF,
          ih _ _ (unproj8 regs_s snapB) v.2 (by omega) hM'
            ((congrArg (fun x => X.res.InvN m x v.2) (proj8_unproj8 regs_s snapB)).mpr hI')
            (hRstep m s hmLt hR gq hlen v hv)⟩

section
attribute [local irreducible] wireEval Computational.Proofs.WordRAM.Compile.Interface.gsupp

/-- Assemble `HndlKindObsChain` from `X.PhaseCerts` and `X.PhaseOKCerts`. -/
private theorem mkObs (X : WrapCtx) (C : X.PhaseCerts) (P : X.PhaseOKCerts) :
    HndlKindObsChain X.S X.ℓ X.MP X.b X.b_ki X.qStart X.w X.nIO X.qTot (X.cnt 0) (X.cnt 1) X.R_wrap := by
  rcases Nat.eq_zero_or_pos X.qTot with hq0 | hqPos
  · dsimp only [HndlKindObsChain]; rw [hq0]; intro _ _; trivial
  · have hWrapEq : X.R_wrap = X.R_wrapBase := by
      have hne : X.qTot ≠ 0 := Nat.ne_of_gt hqPos
      dsimp only [R_wrap, hndlKindWrapTransducer, zeroStepAtZero]
      change (if X.qTot = 0 then { X.R_wrapBase with tStep := 0 } else X.R_wrapBase) = X.R_wrapBase
      simp only [hne, ↓reduceIte]
    rw [hWrapEq]
    have hShortMPrim := hndlKind_mprim_short X.S X.ℓ X.pt_le X.MP X.hP X.hSpqr
    have hHInit := X.res.phases_halt.1
    have hRinit := X.res.reach_ok.1
    have hCanInit0 :=
      (rBase_noRevDh_canon X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs X.hLaw X.hPtWidth X.hW X.res).1
    let eW := compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)
    dsimp only [HndlKindObsChain]; intro p hp
    have hEvalInit := C.evalInit; unfold eqOnAnsAt at hEvalInit
    rw [hEvalInit, simulateQ_map, support_map, Set.mem_image] at hp
    rcases hp with ⟨⟨outBits, snapB⟩, hmemB, rfl⟩
    have hNB := evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery (Bad := (· = .revealDhSecrets))
      X.lawW X.MP X.kiLe20 hShortMPrim (fun _ _ hf => False.elim hf) hCanInit0
    dsimp only [simMP, evalW] at hmemB
    have hmemB' := Eq.mp (congrArg ((outBits, snapB) ∈ ·)
      (support_restrictAnsAt_eq_of_noBadQuery X.kiEqHndl _ hNB)) hmemB
    obtain ⟨v, hv, _, _, hI₀⟩ := phaseOK_support_of_answersIn eW X.w RAMMacros.none (@sEnc _ _) X.qcs.A
      _ _ _ _ _ _ _ _ P.initOK X.implObs P.ansObs (outBits, snapB)
      (by dsimp only [implObs]; rw [QueryImpl.simulateQ_compose]; exact hmemB')
    have hM₀ : X.memOK (unproj8 (RAMSnapshot.empty X.R_wrapBase.r).data.regs snapB).touched :=
      (evalRAMPhase_post_of_haltsStepAt (ramPhaseHaltsStepAt_with_memOK hHInit.1)
        (mem_supportWhere_evalRAMPhase_of_simMPrim hShortMPrim X.kiLe20 hmemB')).1
    exact X.mkObsLoop C P X.qTot (X.cnt 0) (X.cnt 1) _ v.2 le_rfl hM₀
      ((congrArg (fun x => X.res.InvN X.qTot x v.2) (proj8_unproj8 _ snapB)).mpr hI₀) (hRinit v hv)

private theorem handleSat_eq (X : WrapCtx) (m : ℕ) (s : X.Rk.σ.denote) (gq : (BhGA X.S X.ℓ).Domain)
    (hR : X.res.Reach (m + 1) s) :
    X.R_rs.handle.eval (.cons s (.cons ((e2eTargetGameCodecSat X.S X.ℓ X.Pt X.w).qenc gq) .nil)) =
      X.R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).qenc gq) .nil)) := by
  have hwInst : min X.qStart (min (min X.b.q_on X.b.q_total) X.S.N_send_tot) + 1 ≤ 2 ^ (X.w - 2) :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedInst.nInst_succ_le_two_pow_of_ramWidthOK X.hWin X.hW
  rcases gq with (kq | cq) | ⟨i, sq⟩
  · rfl
  · rfl
  · by_cases hi : i ≤ 2 ^ (X.w - 2)
    · rw [e2eTargetGameCodecSat_qenc_inr_eq_of_le X.S X.ℓ X.Pt X.w hi sq]
    · rw [e2eTargetGameCodecSat_qenc_inr]
      have hR' : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindReachInst.kindReach
          X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs (m + 1) s := by rwa [hndlKindRes17_Reach] at hR
      have hi1 : s.1.2.2.2.1.length ≤ min i (2 ^ (X.w - 2)) := by
        rw [Nat.min_eq_right (Nat.le_of_not_le hi)]
        exact (le_trans hR'.1.2.1.2.2.2.1.1 (Nat.min_le_left _ _)).trans hwInst
      have hSm1 := reSampC_haltedStepLocalSmGenC_eval_of_ge_loc
        (haltedDrStepOps (Pt := X.Pt) X.ℓ X.MP.P X.MP.sP.C X.MP.sP.K X.MP.sP.decT X.MP.sP.encT)
        (e2eKeyIndTargetIface X.S X.ℓ X.Pt) rfl (atomicSampFn X.ℓ X.Pt X.w (hwPos X.hWin))
        (onlineClampedBudget X.b) X.qStart X.qInst X.qep .v1 (.fst .v0) (.snd .v0)
        (.cons (min i (2 ^ (X.w - 2)), smQenc sq)
          (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).qenc
            (.inr (min i (2 ^ (X.w - 2)), sq))) .nil)))
        (by dsimp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0,
          _root_.ReductionDsl.Expr.v1, Env.get]; exact hi1)
      have hSm2 := reSampC_haltedStepLocalSmGenC_eval_of_ge_loc
        (haltedDrStepOps (Pt := X.Pt) X.ℓ X.MP.P X.MP.sP.C X.MP.sP.K X.MP.sP.decT X.MP.sP.encT)
        (e2eKeyIndTargetIface X.S X.ℓ X.Pt) rfl (atomicSampFn X.ℓ X.Pt X.w (hwPos X.hWin))
        (onlineClampedBudget X.b) X.qStart X.qInst X.qep .v1 (.fst .v0) (.snd .v0)
        (.cons (i, smQenc sq)
          (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).qenc (.inr (i, sq))) .nil)))
        (by dsimp only [_root_.ReductionDsl.Expr.eval, _root_.ReductionDsl.Expr.v0,
          _root_.ReductionDsl.Expr.v1, Env.get]; exact hi1.trans (Nat.min_le_left _ _))
      exact congrArg (fun m => m >>= fun v =>
        pure ((.inr v.1 : (CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).R.denote), v.2))
        (hSm1.trans hSm2.symm)

private theorem eval_sim_of_comp_eq {S₀ : _root_.ReductionDsl.Sig} {O : _root_.ReductionDsl.Ops S₀}
    {ι₀ : Type} {T₀ : OracleSpec ι₀} {I : _root_.ReductionDsl.Iface S₀ T₀}
    {Γ : List (_root_.ReductionDsl.Ty S₀)} {a : _root_.ReductionDsl.Ty S₀}
    {ι : Type} {W : OracleSpec ι}
    (sim : QueryImpl T₀ (OracleComp W))
    {c₁ c₂ : _root_.ReductionDsl.Comp O I Γ a} (h : c₁ = c₂) (ρ : Env Γ) :
    simulateQ sim (c₁.eval ρ) = simulateQ sim (c₂.eval ρ) := h ▸ rfl

private theorem liftPhaseCoup (X : WrapCtx)
    {Γ : List (_root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig X.ℓ X.Pt))}
    {t : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig X.ℓ X.Pt)}
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {cm : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps X.ℓ X.Pt)
      (compKindIface X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)) Γ t} {ρ : Env Γ}
    {oaW : OracleComp (unifSpec + keyIndSpec X.S) t.denote}
    {R : List Bool × RAMSnapshot numRegs → t.denote → Prop}
    (hC : Coup R
      (simulateQ (liftImpl (X.implObs ∘ₛ (compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)).impl))
        (evalRAMPhase (spec := wireSpec (compKindIface X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)))
          X.w RAMMacros.none p fuel snap bs))
      (simulateQ (liftImpl (X.implObs ∘ₛ (compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)).impl))
        (id <$> wireEval cm ρ)))
    (hWireEq : simulateQ (X.MP_args.sim (keyIndSpec X.S)) (cm.eval ρ) = oaW)
    (hNB1 : (simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (keyIndAnsBudget X.S))
      (X.simMP (X.evalW p fuel snap bs))).IsQueryBoundP (HndlKindBase.badSumPred (· = .revealDhSecrets)) 0) :
    (∀ v, v ∈ support (X.rKi oaW) →
      v ∈ support (simulateQ (X.implObs ∘ₛ (compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)).impl)
        (wireEval cm ρ))) ∧
    Coup R (OptionT.lift (X.rKi (X.simMP (X.evalW p fuel snap bs)))) (OptionT.lift (X.rKi oaW)) := by
  let eW := compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)
  obtain ⟨castKi, hCastRestrict⟩ := castKi_restrict X.kiEqHndl (shortAnsAt_keyInd_noneResp X.S .revealDhSecrets)
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  have hSimPhase : simulateQ (X.implObs ∘ₛ eW.impl)
      (evalRAMPhase (spec := wireSpec (compKindIface X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)))
        X.w RAMMacros.none p fuel snap bs) =
      simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (keyIndAnsBudget X.S)) (X.simMP (X.evalW p fuel snap bs)) := by
    rw [QueryImpl.simulateQ_compose, ← Computational.Proofs.WordRAM.Session.WireTransport.evalRAMPhase_transport eW]
    simp only [implObs, QueryImpl.simulateQ_compose]
  have hSimWire : simulateQ (X.implObs ∘ₛ eW.impl) (id <$> wireEval cm ρ) =
      simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (keyIndAnsBudget X.S)) oaW := by
    rw [id_map, QueryImpl.simulateQ_compose]; dsimp only [implObs]
    rw [QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose (simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S)) eW.impl,
      wireEval_compKindIso_eq_eval X.S X.ℓ X.MP X.w (hwPos X.hWin) cm ρ, hWireEq]
  have hC1 := Eq.mp (congrArg₂ (Coup R) (congrArg OptionT.lift hSimPhase) (congrArg OptionT.lift hSimWire)) hC
  have hNB2 := coup_noBad (HndlKindBase.badSumPred (· = .revealDhSecrets)) hC1 hNB1
  refine ⟨fun v hv => ?_, Eq.mp (congrArg₂ (Coup R)
    (congrArg OptionT.lift (hCastRestrict _ hNB1)) (congrArg OptionT.lift (hCastRestrict _ hNB2))) (coup_lift_sim castKi hC1)⟩
  have hv' := Eq.mp (congrArg (v ∈ ·) (support_restrictAnsAt_eq_of_noBadQuery X.kiEqHndl _ hNB2)) hv
  rw [← hSimWire, id_map] at hv'; exact hv'

private theorem loopCoup (X : WrapCtx) (C : X.PhaseCerts) (P : X.PhaseOKCerts)
    (C_adv : OracleComp (unifSpec + BhG X.S X.ℓ) Bool) :
    ∀ (m : ℕ) (snap : RAMSnapshot X.R_wrapBase.r) (s : X.Rk.σ.denote),
      m ≤ X.qTot → C_adv.IsQueryBoundP (fun q => q.isRight = true) m → AllGameQueriesFit X.nIO C_adv →
      X.memOK snap.touched → X.res.InvN m (proj8 snap) s → X.res.Reach m s →
      Coup (· = ·)
        (OptionT.lift (X.rKi (X.simMP
          (do let p ← runRAMHandleLoop (W_chal := X.W_chal) X.w RAMMacros.none X.R_wrapBase.handleP
                (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ))
                (kindWire X.S X.ℓ X.Pt).game (kindWire X.S X.ℓ X.Pt).cAOut C_adv m snap
              let fout ← X.evalW X.R_wrapBase.finishP X.R_wrapBase.tFin p.2 ((kindWire X.S X.ℓ X.Pt).cAOut.encode p.1)
              pure ((kindWire X.S X.ℓ X.Pt).cOut.decodeOut fout.1)))))
        (OptionT.lift (X.rKi
          (do let p ← (simulateQ (hndlWrapKindImpl X.R_rs) C_adv).run s
              X.R_rs.finish.eval (.cons p.2 (.cons p.1 .nil))))) := by
  let hw0 : 0 < X.w := hwPos X.hWin
  let eW := compKindIso X.S X.ℓ X.Pt X.MP_args X.w hw0
  let spec2 := unifSpec + _root_.MainSecurity.specAnsAt (keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
  have hShortMPrim := hndlKind_mprim_short X.S X.ℓ X.pt_le X.MP X.hP X.hSpqr
  have hHStep := X.res.phases_halt.2.1
  have hRstep := X.res.reach_ok.2
  have hCan := rBase_noRevDh_canon X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs X.hLaw X.hPtWidth X.hW X.res
  have hCanStepNoRev := hCan.2.1
  have hCanFin0 := hCan.2.2
  have hRkEq := haltedPureKindRedSat_phases_eq_lowerKindC X.S X.ℓ X.MP_args X.qep X.w X.hWin X.b X.qStart X.qDR X.qInst
  have hRkH := hRkEq.2.1
  have hRkF := hRkEq.2.2
  let runL : OracleComp (unifSpec + BhG X.S X.ℓ) Bool → ℕ → RAMSnapshot X.R_wrapBase.r →
      OracleComp spec2 Bool := fun ca m snap =>
    X.rKi (X.simMP (do
      let p ← runRAMHandleLoop (W_chal := X.W_chal) X.w RAMMacros.none X.R_wrapBase.handleP
        (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ))
        (kindWire X.S X.ℓ X.Pt).game (kindWire X.S X.ℓ X.Pt).cAOut ca m snap
      let fout ← X.evalW X.R_wrapBase.finishP X.R_wrapBase.tFin p.2 ((kindWire X.S X.ℓ X.Pt).cAOut.encode p.1)
      pure ((kindWire X.S X.ℓ X.Pt).cOut.decodeOut fout.1)))
  let runR : OracleComp (unifSpec + BhG X.S X.ℓ) Bool → X.Rk.σ.denote → OracleComp spec2 Bool := fun ca s =>
    X.rKi (do let p ← (simulateQ (hndlWrapKindImpl X.R_rs) ca).run s
              X.R_rs.finish.eval (.cons p.2 (.cons p.1 .nil)))
  change ∀ m snap s, _ → _ → _ → _ → _ → _ → Coup (· = ·) (OptionT.lift (runL C_adv m snap)) (OptionT.lift (runR C_adv s))
  induction C_adv using OracleComp.inductionOn with
  | pure b_out =>
      intro m snap s hm _ _ hM hI hR
      change Coup (· = ·) (OptionT.lift (simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
        (simulateQ (simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S))
          (pure (b_out, snap) >>= fun p =>
            evalRAMPhase (spec := X.W_chal) X.w RAMMacros.none X.R_wrapBase.finishP X.R_wrapBase.tFin
              p.2 ((kindWire X.S X.ℓ X.Pt).cAOut.encode p.1) >>= fun fout =>
            pure ((kindWire X.S X.ℓ X.Pt).cOut.decodeOut fout.1))))) _
      dsimp only [runR]
      simp only [simulateQ_pure, pure_bind, simulateQ_bind]
      have hEqFinW := C.evalFin m snap s b_out hm hI hR hM; unfold eqOnAnsAt at hEqFinW
      have hMapFin : (simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
            (simulateQ (simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S))
              (evalRAMPhase (spec := X.W_chal) X.w RAMMacros.none X.R_wrapBase.finishP X.R_wrapBase.tFin snap
                ((kindWire X.S X.ℓ X.Pt).cAOut.encode b_out))) >>=
            fun fout => pure ((kindWire X.S X.ℓ X.Pt).cOut.decodeOut fout.1)) =
          (fun p : List Bool × RAMSnapshot numRegs => (kindWire X.S X.ℓ X.Pt).cOut.decodeOut p.1) <$>
            X.rKi (X.simMP (X.evalW X.R_base.finishP X.R_base.tFin (proj8 snap) (BitCodec.encode b_out))) := by
        rw [show (kindWire X.S X.ℓ X.Pt).cAOut.encode b_out = BitCodec.encode b_out from rfl]
        dsimp only [rKi, simMP, evalW] at hEqFinW ⊢
        rw [hEqFinW, simulateQ_map]
        simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]; rfl
      rw [hMapFin]
      have hC2 := (X.liftPhaseCoup
        (Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup X.w RAMMacros.none (@sEnc _ _) X.qcs.A
          X.R_base.finishP X.R_base.tFin (proj8 snap) ((kindWire X.S X.ℓ X.Pt).cAOut.encode b_out)
          X.Rk.finish (.cons s (.cons b_out .nil)) id
          (fun p o => (kindWire X.S X.ℓ X.Pt).cOut.decodeOut p.1 = o) (P.finOK m (proj8 snap) s b_out hm hI hR)
          (X.implObs ∘ₛ eW.impl) P.ansObs)
        (hRkF.symm ▸ eval_lowerKindC_sim X.S X.ℓ X.MP_args X.w hw0 _ _)
        (evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery (Bad := (· = .revealDhSecrets))
          X.lawW X.MP X.kiLe20 hShortMPrim (fun _ _ hf => False.elim hf) (hCanFin0 m (proj8 snap) s b_out hm hI hR))).2
      exact coup_mapL (fun p : List Bool × RAMSnapshot numRegs => (kindWire X.S X.ℓ X.Pt).cOut.decodeOut p.1)
        hC2 (fun _ _ hRel _ _ => hRel)
  | query_bind t mx ih =>
      intro m snap s hm hQb hFit hM hI hR
      rcases t with u | gq
      · have hQ1 : simulateQ (simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S))
            (query (spec := unifSpec + X.W_chal) (.inl u)) =
            query (spec := unifSpec + keyIndSpec X.S) (.inl u) := by simp [simMPrimAdv, OracleSpec.query]
        have hQ2 : simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
            (query (spec := unifSpec + keyIndSpec X.S) (.inl u)) =
            query (spec := spec2) (.inl u) := by simp [restrictAnsAt, OracleSpec.query]
        have hL : runL (liftM ((unifSpec + BhG X.S X.ℓ).query (.inl u)) >>= mx) m snap =
            (query (spec := spec2) (.inl u) : OracleComp spec2 (unifSpec.Range u)) >>= fun v => runL (mx v) m snap := by
          dsimp only [runL, rKi, simMP]
          change simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
            (simulateQ (simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S))
              (((query (spec := unifSpec + X.W_chal) (.inl u) >>= fun r =>
                  runRAMHandleLoop (W_chal := X.W_chal) X.w RAMMacros.none X.R_wrapBase.handleP
                    (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ))
                    (kindWire X.S X.ℓ X.Pt).game (kindWire X.S X.ℓ X.Pt).cAOut (mx r) m snap) >>= _))) = _
          simp only [bind_assoc, simulateQ_bind]; rw [hQ1, hQ2]; rfl
        have hR' : runR (liftM ((unifSpec + BhG X.S X.ℓ).query (.inl u)) >>= mx) s =
            (query (spec := spec2) (.inl u) : OracleComp spec2 (unifSpec.Range u)) >>= fun v => runR (mx v) s := by
          dsimp only [runR]; rw [simulateQ_query_bind]
          change simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
            ((query (spec := unifSpec + keyIndSpec X.S) (.inl u) >>=
              fun v => (simulateQ (hndlWrapKindImpl X.R_rs) (mx v)).run s) >>= _) = _
          simp only [bind_assoc, simulateQ_bind]; rw [hQ2]; rfl
        rw [hL, hR', ← optionT_lift_bind, ← optionT_lift_bind]
        exact (Coup.refl _).bind fun v₁ v₂ (hv : v₁ = v₂) => by
          subst hv
          exact ih v₁ m snap s hm
            (by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).mp hQb).2 v₁) (hFit v₁) hM hI hR
      · have hQb_split := (isQueryBoundP_query_bind_iff _ _ _ _).mp hQb
        have hmPos : 0 < m := hQb_split.1.resolve_left (by simp)
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hmLt : m' < X.qTot := by omega
        have hQb' : ∀ a, (mx a).IsQueryBoundP (fun q => q.isRight = true) m' := fun a => by
          simpa using hQb_split.2 a
        by_cases hRev : gq = .inl (.inl .revealDhSecrets)
        · subst hRev
          obtain ⟨snapOf, hPostRev, hEqRev⟩ := (X.revDh_step snap s hI hR hM).2
          unfold eqOnAnsAt at hEqRev
          have hQRev : simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
              (query (spec := unifSpec + keyIndSpec X.S) (.inr .revealDhSecrets)) =
              Subtype.val <$> query (spec := spec2) (.inr .revealDhSecrets) := by simp [restrictAnsAt, OracleSpec.query]
          have hL : runL (liftM ((unifSpec + BhG X.S X.ℓ).query (.inr (.inl (.inl .revealDhSecrets)))) >>= mx)
                (m' + 1) snap =
              (query (spec := spec2) (.inr .revealDhSecrets) >>= fun a => runL (mx a.1) m' (snapOf a.1)) := by
            dsimp only [runL]
            change simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
              (simulateQ (simMPrimAdv X.ℓ X.Pt X.MP (keyIndSpec X.S))
                ((X.evalW X.R_wrapBase.handleP
                    (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) (.inl (.inl .revealDhSecrets)))
                    snap ((kindWire X.S X.ℓ X.Pt).game.encQ (.inl (.inl .revealDhSecrets))) >>= fun out =>
                  runRAMHandleLoop (W_chal := X.W_chal) X.w RAMMacros.none X.R_wrapBase.handleP
                    (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ))
                    (kindWire X.S X.ℓ X.Pt).game (kindWire X.S X.ℓ X.Pt).cAOut
                    (mx ((kindWire X.S X.ℓ X.Pt).game.decR (.inl (.inl .revealDhSecrets)) out.1)) m' out.2) >>= _)) = _
            simp only [bind_assoc, simulateQ_bind]
            rw [show (kindWire X.S X.ℓ X.Pt).game.encQ (.inl (.inl .revealDhSecrets)) =
                BitCodec.encode (.inl (.inl .revealDhSecrets) : (BhGA X.S X.ℓ).Domain) from rfl, hEqRev]
            simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]; rw [hQRev, bind_map_left]
            refine bind_congr fun a => ?_
            have hDec : (kindWire X.S X.ℓ X.Pt).game.decR (.inl (.inl .revealDhSecrets)) (BitCodec.encode a.1) = a.1 := by
              change decodeOrDefault _ (BitCodec.encode a.1) = a.1; unfold decodeOrDefault
              have hL := lawful_keyIndResponse a.1 []; simp only [List.append_nil] at hL; rw [hL]
            rw [hDec]
          have hR' : runR (liftM ((unifSpec + BhG X.S X.ℓ).query (.inr (.inl (.inl .revealDhSecrets)))) >>= mx) s =
              (query (spec := spec2) (.inr .revealDhSecrets) >>= fun a => runR (mx a.1) s) := by
            dsimp only [runR]; rw [simulateQ_query_bind]
            change simulateQ (restrictAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki))
              (((query (spec := unifSpec + keyIndSpec X.S) (.inr .revealDhSecrets) >>= fun kr => pure (kr, s)) >>=
                fun a => (simulateQ (hndlWrapKindImpl X.R_rs) (mx a.1)).run a.2) >>= _) = _
            simp only [bind_assoc, pure_bind, simulateQ_bind]; rw [hQRev, bind_map_left]; rfl
          rw [hL, hR', ← optionT_lift_bind, ← optionT_lift_bind]
          exact (Coup.refl _).bind fun a₁ a₂ (ha : a₁ = a₂) => by
            subst ha; obtain ⟨hM', hI', hR'⟩ := hPostRev a₁.1 a₁.2
            exact ih a₁.1 m' (snapOf a₁.1) s (by omega) (hQb' a₁.1) (hFit.2 a₁.1) hM' hI' hR'
        · obtain ⟨regs_s, hEqW⟩ := C.evalNoRev m' snap s gq hmLt hI hR hFit.1 hM hRev
          unfold eqOnAnsAt at hEqW
          have hNB_step := evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery (Bad := (· = .revealDhSecrets))
            X.lawW X.MP X.kiLe20 hShortMPrim
            (fun _ _ hbuf => by
              obtain ⟨q, hbs, hqne⟩ := compKindExactBuf_noRevDh_imp_ne X.S X.ℓ X.w X.MP_args hw0 hbuf
              exact ⟨q, hbs, fun kq hk hEq => hqne (by rw [hk, hEq])⟩)
            (hCanStepNoRev m' (proj8 snap) s gq hmLt hI hR hFit.1 hRev)
          obtain ⟨hSuppW, hC2⟩ := X.liftPhaseCoup
            (Computational.Proofs.WordRAM.Compile.CompileSim.phaseOKG_coup X.w RAMMacros.none (@sEnc _ _) X.qcs.A
              X.R_base.handleP (stepFuel X.w X.R_base.tStep X.R_base.tStepK (bhGame X.S X.ℓ) gq)
              (proj8 snap) ((kindWire X.S X.ℓ X.Pt).game.encQ gq) X.Rk.handle
              (.cons s (.cons ((e2eTargetGameCodecSat X.S X.ℓ X.Pt X.w).qenc gq) .nil)) id
              (Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.KindStepRelCanon
                X.S X.ℓ X.MP_args X.w hw0 X.Rk gq (X.res.InvN m'))
              (P.stepOK m' gq (proj8 snap) s hmLt hFit.1 hI hR) (X.implObs ∘ₛ eW.impl) P.ansObs)
            (((eval_sim_of_comp_eq (X.MP_args.sim (keyIndSpec X.S)) hRkH _).trans
              (eval_lowerKindC_sim X.S X.ℓ X.MP_args X.w hw0 _ _)).trans (X.handleSat_eq m' s gq hR))
            hNB_step
          have hC_step : Coup
              (fun (p : List Bool × RAMSnapshot X.R_wrapBase.r)
                   (v : (CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).R.denote × X.Rk.σ.denote) =>
                (kindWire X.S X.ℓ X.Pt).game.decR gq p.1 =
                  (CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).rdec gq v.1 ∧
                X.memOK p.2.touched ∧ X.res.InvN m' (proj8 p.2) v.2 ∧ X.res.Reach m' v.2)
              (OptionT.lift (X.rKi (X.simMP (X.evalW X.R_wrapBase.handleP
                (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq)
                snap ((kindWire X.S X.ℓ X.Pt).game.encQ gq)))))
              (OptionT.lift (X.rKi (X.R_rs.handle.eval
                (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).qenc gq) .nil))))) := by
            dsimp only [rKi, simMP, evalW] at hEqW ⊢
            rw [show (kindWire X.S X.ℓ X.Pt).game.encQ gq = BitCodec.encode gq from rfl, hEqW, simulateQ_map]
            refine coup_mapL (fun p : List Bool × RAMSnapshot numRegs => (p.1, unproj8 regs_s p.2)) hC2 ?_
            intro a v hRel hMem1 hMem2
            have hMem1' := Eq.mp (congrArg (a ∈ ·) (support_restrictAnsAt_eq_of_noBadQuery X.kiEqHndl _ hNB_step)) hMem1
            have hM' : X.memOK (unproj8 regs_s a.2).touched :=
              (evalRAMPhase_post_of_haltsStepAt
                (ramPhaseHaltsStepAt_with_memOK (hHStep m' (proj8 snap) s gq hmLt hI hR hFit.1 hM).1)
                (mem_supportWhere_evalRAMPhase_of_simMPrim hShortMPrim X.kiLe20 hMem1')).1
            have hR' : X.res.Reach m' v.2 :=
              hRstep m' s hmLt hR gq hFit.1 v
                (mem_gsupp_of_answersIn_loc (X.implObs ∘ₛ eW.impl) X.qcs.A P.ansObs _ v (hSuppW v hMem2))
            exact ⟨hRel.2.2.1, hM',
              Eq.mp (congrArg (fun x => X.res.InvN m' x v.2) (proj8_unproj8 regs_s a.2).symm) hRel.2.2.2.2.2, hR'⟩
          have hL : runL (liftM ((unifSpec + BhG X.S X.ℓ).query (.inr gq)) >>= mx) (m' + 1) snap =
              X.rKi (X.simMP (X.evalW X.R_wrapBase.handleP
                (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq)
                snap ((kindWire X.S X.ℓ X.Pt).game.encQ gq))) >>= fun p =>
                runL (mx ((kindWire X.S X.ℓ X.Pt).game.decR gq p.1)) m' p.2 := by
            dsimp only [runL]
            change X.rKi (X.simMP ((X.evalW X.R_wrapBase.handleP
                (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ) gq)
                snap ((kindWire X.S X.ℓ X.Pt).game.encQ gq) >>= fun out =>
              runRAMHandleLoop (W_chal := X.W_chal) X.w RAMMacros.none X.R_wrapBase.handleP
                (stepFuel X.w X.R_wrapBase.tStep X.R_wrapBase.tStepK (bhGame X.S X.ℓ))
                (kindWire X.S X.ℓ X.Pt).game (kindWire X.S X.ℓ X.Pt).cAOut
                (mx ((kindWire X.S X.ℓ X.Pt).game.decR gq out.1)) m' out.2) >>= _)) = _
            simp only [bind_assoc, simulateQ_bind]
          have hImplNe : (hndlWrapKindImpl X.R_rs (.inr gq)).run s =
              (X.R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).qenc gq) .nil)) >>=
                fun v => pure ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).rdec gq v.1, v.2)) := by
            rcases gq with (kq | cq) | sm
            · cases kq with | revealDhSecrets => exact absurd rfl hRev | _ => rfl
            · rfl
            · rfl
          have hR' : runR (liftM ((unifSpec + BhG X.S X.ℓ).query (.inr gq)) >>= mx) s =
              X.rKi (X.R_rs.handle.eval (.cons s (.cons ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).qenc gq) .nil))) >>=
                fun v => runR (mx ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).rdec gq v.1)) v.2 := by
            dsimp only [runR]; rw [simulateQ_query_bind]
            change X.rKi (((hndlWrapKindImpl X.R_rs (.inr gq)).run s >>=
              fun a => (simulateQ (hndlWrapKindImpl X.R_rs) (mx a.1)).run a.2) >>= _) = _
            rw [hImplNe]; simp only [bind_assoc, pure_bind, simulateQ_bind]
          rw [hL, hR', ← optionT_lift_bind, ← optionT_lift_bind]
          exact hC_step.bind fun p v ⟨hDecEq, hM', hI', hR'⟩ => by
            rw [hDecEq]
            exact ih ((CryptoVerification.E2E.e2eTargetGameCodec X.S X.ℓ X.Pt).rdec gq v.1)
              m' p.2 v.2 (by omega) (hQb' _) (hFit.2 _) hM' hI' hR'

private theorem init_eval_eq (X : WrapCtx) :
    simulateQ (X.MP_args.sim (keyIndSpec X.S)) (X.Rk.init.eval (.cons () .nil)) =
      X.R_rs.init.eval (.cons () .nil) := by
  let hw0 : 0 < X.w := hwPos X.hWin
  obtain ⟨hRkI, _, _⟩ :=
    haltedPureKindRedSat_phases_eq_lowerKindC X.S X.ℓ X.MP_args X.qep X.w X.hWin X.b X.qStart X.qDR X.qInst
  exact (eval_sim_of_comp_eq (X.MP_args.sim (keyIndSpec X.S)) hRkI _).trans
    (eval_lowerKindC_sim X.S X.ℓ X.MP_args X.w hw0 _ _)

/-- Opaque-`cm`/`oaW` init-phase coupling helper (avoids unfolding `haltedPureKindRedSat`/`reSampR` during tactics). -/
private theorem initCoup_gen (X : WrapCtx)
    {σ : _root_.ReductionDsl.Ty (_root_.ReductionDsl.atomicSig X.ℓ X.Pt)}
    (cm : _root_.ReductionDsl.Comp (_root_.ReductionDsl.atomicPureOps X.ℓ X.Pt)
      (compKindIface X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)) [.unit] (.prod .unit σ))
    (oaW : OracleComp (unifSpec + keyIndSpec X.S) (Unit × σ.denote))
    (Inv0 : RAMSnapshot numRegs → σ.denote → Prop) (Reach0 : σ.denote → Prop)
    (hInitOK : PhaseOK X.w RAMMacros.none (@sEnc _ _) X.qcs.A X.R_base.initP X.R_base.tInit
      (RAMSnapshot.empty numRegs) ((kindWire X.S X.ℓ X.Pt).cIn.encode ()) cm (.cons () .nil) id
      (fun p q => (kindWire X.S X.ℓ X.Pt).cAIn.decodeOut p.1 = q.1 ∧ Inv0 p.2 q.2))
    (hAnsObs : Computational.Proofs.WordRAM.Compile.Guard.AnswersIn
      (X.implObs ∘ₛ (compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)).impl) X.qcs.A)
    (hEvalEq : simulateQ (X.MP_args.sim (keyIndSpec X.S)) (cm.eval (.cons () .nil)) = oaW)
    (hEvalInit : eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
      (X.simMP (X.evalW X.R_wrapBase.initP X.R_wrapBase.tInit (RAMSnapshot.empty X.R_wrapBase.r) (BitCodec.encode ())))
      ((fun (o, s₀) => (o, unproj8 (RAMSnapshot.empty X.R_wrapBase.r).data.regs s₀)) <$>
        X.simMP (X.evalW X.R_base.initP X.R_base.tInit (RAMSnapshot.empty numRegs) (BitCodec.encode ()))))
    (hHInit : RAMPhaseHaltsStepAt X.W_chal X.w X.R_base.initP X.R_base.tInit X.R_base.tInit X.S_R
      (ansBudgetSum (mprimAnsBudget X.ℓ) (fun _ => 2 ^ 20)) X.memOK
      (fun _ snap₀ => ∃ s₀, Inv0 snap₀ s₀ ∧ Reach0 s₀) (RAMSnapshot.empty numRegs) (BitCodec.encode ()))
    (hCanInit0 : RAMPhaseCanonQueriesWhere X.W_chal X.w (fun _ _ => False) X.R_base.initP X.R_base.tInit
      (ansBudgetSum (mprimAnsBudget X.ℓ) (fun _ => 2 ^ 20)) (RAMSnapshot.empty numRegs) (BitCodec.encode ()))
    (hRinit : ∀ v ∈ gsupp (compKindIface X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)) X.qcs.A
      (wireEval cm (.cons () .nil)), Reach0 v.2) :
    Coup
      (fun (p : List Bool × RAMSnapshot X.R_wrapBase.r) (q : Unit × σ.denote) =>
        X.memOK p.2.touched ∧ Inv0 (proj8 p.2) q.2 ∧ Reach0 q.2)
      (OptionT.lift (X.rKi (X.simMP (X.evalW X.R_wrapBase.initP X.R_wrapBase.tInit
        (RAMSnapshot.empty X.R_wrapBase.r) ((kindWire X.S X.ℓ X.Pt).cIn.encode ())))))
      (OptionT.lift (X.rKi oaW)) := by
  let eW := compKindIso X.S X.ℓ X.Pt X.MP_args X.w (hwPos X.hWin)
  have hShortMPrim := hndlKind_mprim_short X.S X.ℓ X.pt_le X.MP X.hP X.hSpqr
  have hNB_init := evalRAMPhase_simMPrim_restrictAnsAt_noBadQuery (Bad := (· = .revealDhSecrets))
    X.lawW X.MP X.kiLe20 hShortMPrim (fun _ _ hf => False.elim hf) hCanInit0
  obtain ⟨hSuppInitW, hC_init2⟩ := X.liftPhaseCoup
    (Computational.Proofs.WordRAM.Compile.Transducer.phaseOK_coup X.w RAMMacros.none
      (@sEnc _ _) X.qcs.A X.R_base.initP X.R_base.tInit (RAMSnapshot.empty numRegs)
      ((kindWire X.S X.ℓ X.Pt).cIn.encode ()) cm (.cons () .nil) id
      (fun p q => (kindWire X.S X.ℓ X.Pt).cAIn.decodeOut p.1 = q.1 ∧ Inv0 p.2 q.2)
      hInitOK (X.implObs ∘ₛ eW.impl) hAnsObs)
    hEvalEq hNB_init
  rw [show (kindWire X.S X.ℓ X.Pt).cIn.encode () = BitCodec.encode () from rfl] at hC_init2 ⊢
  unfold eqOnAnsAt at hEvalInit
  dsimp only [rKi, simMP, evalW] at hEvalInit hC_init2 ⊢
  rw [hEvalInit, simulateQ_map]
  refine coup_mapL (fun (o, s₀) => (o, unproj8 (RAMSnapshot.empty X.R_wrapBase.r).data.regs s₀)) hC_init2 ?_
  rintro ⟨o, a2⟩ q hRel hMem1 hMem2
  have hMem1' := Eq.mp (congrArg ((o, a2) ∈ ·) (support_restrictAnsAt_eq_of_noBadQuery X.kiEqHndl _ hNB_init)) hMem1
  have hM₀ : X.memOK (unproj8 (RAMSnapshot.empty X.R_wrapBase.r).data.regs a2).touched :=
    (evalRAMPhase_post_of_haltsStepAt (ramPhaseHaltsStepAt_with_memOK hHInit)
      (mem_supportWhere_evalRAMPhase_of_simMPrim hShortMPrim X.kiLe20 hMem1')).1
  exact ⟨hM₀, Eq.mp (congrArg (fun x => Inv0 x q.2) (proj8_unproj8 _ a2).symm) hRel.2,
    hRinit q (mem_gsupp_of_answersIn_loc (X.implObs ∘ₛ eW.impl) X.qcs.A hAnsObs _ q (hSuppInitW q hMem2))⟩

private theorem initCoup (X : WrapCtx) (C : X.PhaseCerts) (P : X.PhaseOKCerts) :
    Coup
      (fun (p : List Bool × RAMSnapshot X.R_wrapBase.r) (q : Unit × X.Rk.σ.denote) =>
        X.memOK p.2.touched ∧ X.res.InvN X.qTot (proj8 p.2) q.2 ∧ X.res.Reach X.qTot q.2)
      (OptionT.lift (X.rKi (X.simMP (X.evalW X.R_wrapBase.initP X.R_wrapBase.tInit
        (RAMSnapshot.empty X.R_wrapBase.r) ((kindWire X.S X.ℓ X.Pt).cIn.encode ())))))
      (OptionT.lift (X.rKi (X.R_rs.init.eval (.cons () .nil)))) :=
  X.initCoup_gen X.Rk.init (X.R_rs.init.eval (.cons () .nil)) (X.res.InvN X.qTot) (X.res.Reach X.qTot)
    P.initOK P.ansObs X.init_eval_eq C.evalInit X.res.phases_halt.1.1
    (rBase_noRevDh_canon X.S X.ℓ X.MP X.qep X.w X.n_h X.hWin X.b X.qStart X.qs X.hLaw X.hPtWidth X.hW X.res).1
    X.res.reach_ok.1

end

/-- Kernel coupling (`eqOnAnsAt (hndlKeyIndAnsBudget X.S X.b_ki)`) between `X.R_wrap.evalKernel`
and `hndlWrapKindRed (reSampR ... Re.kindRed) B_A`. -/
private theorem mkKernelCoup (X : WrapCtx) (C : X.PhaseCerts) (P : X.PhaseOKCerts)
    (hnMin : modelWireMin ≤ X.n) (B_A : OracleComp (unifSpec + BhG X.S X.ℓ) Bool)
    (hBh : Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.HaltedTargetAdvPerInstanceBounded
      B_A X.b X.qStart X.qs)
    (hFitIO : AllGameQueriesFit X.nIO B_A)
    (hFitKi : Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit
      X.S X.ℓ X.n_h B_A) :
    ∃ oa_resamp : OracleComp (unifSpec + keyIndSpec X.S) Bool,
      QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary X.S) X.b_ki ∧
      AllGameQueriesFit X.n_h oa_resamp ∧
      eqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki) oa_resamp
        (X.simMP (X.R_wrap.evalKernel X.w RAMMacros.none (kindWire X.S X.ℓ X.Pt) (fun _ => B_A) () X.qTot)) ∧
      deqOnAnsAt (spec := keyIndSpec X.S) (hndlKeyIndAnsBudget X.S X.b_ki)
        (hndlWrapKindRed X.Re.kindRed B_A) oa_resamp := by
  let hw0 : 0 < X.w := hwPos X.hWin
  let fSamp := atomicSampFn X.ℓ X.Pt X.w hw0
  let oa_resamp := hndlWrapKindRed X.R_rs B_A
  refine ⟨oa_resamp,
    (Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase.hndlWrapKindRed_reSampR_queryBounded_iff
      fSamp (atomicSampFn_deq X.ℓ X.Pt X.w hw0) X.Re.kindRed B_A X.b_ki).mpr
      (hndlWrapKindRed_redsHalted_queryBounded X.S X.ℓ X.MP.P X.MP.sP.C X.MP.sP.K X.qep X.MP.sP.decT
        X.MP.sP.encT X.hP.toWellFormedPrimitivesδ X.b X.qStart X.qs B_A hBh),
    (Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindBase.hndlWrapKindRed_reSampR_allQueriesFit_iff
      fSamp (atomicSampFn_deq X.ℓ X.Pt X.w hw0) X.Re.kindRed B_A X.n_h).mpr
      (hndlWrapKindRed_redsHalted_allQueriesFit X.S X.ℓ X.MP.P X.MP.sP.C X.MP.sP.K X.qep X.MP.sP.decT
        X.MP.sP.encT X.hP.toWellFormedPrimitivesδ X.b X.qStart X.qs
        (by unfold _root_.SignalPqxdh.Security.Abstract.ramWireMin; unfold modelWireMin at hnMin
            dsimp only [n_h, hndlCliWireBound]; omega) X.hS B_A hBh hFitKi),
    ?_,
    (deqOnAnsAt_hndlWrapKindRed_reSampR fSamp (atomicSampFn_deq X.ℓ X.Pt X.w hw0)
      X.Re.kindRed B_A (hndlKeyIndAnsBudget X.S X.b_ki)).symm⟩
  have hFinalCoup := (X.initCoup C P).bind fun p q ⟨hM₀, hI₀, hR₀⟩ =>
    X.loopCoup C P B_A X.qTot p.2 q.2 le_rfl (isRight_bound_of_bhTargetAdvPerInstanceBounded_loc hBh)
      hFitIO hM₀ hI₀ hR₀
  have hEqBase :
      X.rKi (X.simMP (X.R_wrapBase.evalKernel X.w RAMMacros.none (kindWire X.S X.ℓ X.Pt) (fun _ => B_A) () X.qTot)) =
      X.rKi oa_resamp := by
    refine coup_eq_liftBool ?_
    rw [optionT_lift_bind, optionT_lift_bind] at hFinalCoup
    simp only [simulateQ_bind] at hFinalCoup
    unfold OracleRAMTransducer.evalKernel; dsimp only [oa_resamp, hndlWrapKindRed]
    simp only [simulateQ_bind]; exact hFinalCoup
  have hKernelZero :=
    Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain.zeroStepAtZero_evalKernel
      X.qTot X.w RAMMacros.none X.R_wrapBase (kindWire X.S X.ℓ X.Pt) (fun _ => B_A) ()
  unfold eqOnAnsAt; dsimp only [R_wrap, hndlKindWrapTransducer, rKi] at hEqBase ⊢
  rw [hKernelZero, hEqBase]

end WrapCtx

/-- **Master HNDL Stage-2 Transducer Bundle (`hndlKindWrapTransducer_bundle`):**
proves `R_wrap.r ≤ 256`, `relocTransducer1BitsTight R_wrap ≤ 341_000_000`, phase-length sum
`≤ 600_300`, `S_R`, `T_R_wrap`, `c_R_exec`, `W_R_exec` satisfying the EXACT same slack bound
`2 * T_R_wrap + 12 * W_R_exec + 128 * c_R_exec ≤ 4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min`
as `haltedKindWideTransducer_bundle`, `HndlKindChainWithin`, `HndlKindObsChain`, AND exact
`eqOnAnsAt (hndlKeyIndAnsBudget S bK)` coupling of `R_wrap.evalKernel` to
`hndlWrapKindRed (reSampR ... Re.kindRed) B_A` (plus `deqOnAnsAt` to `hndlWrapKindRed Re.kindRed B_A`,
`QueryBounded` at `b_ki`, and `AllGameQueriesFit n_h`). -/
theorem hndlKindWrapTransducer_bundle {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ)
    (hLaw : LawfulBitCodec Pt)
    (hPtWidth : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hS : SetupFits32 S)
    (P : Primitives) (C : Crypto) (K : MlKem) (qep : ℕ)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (δ_dh : ℝ≥0∞)
    (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P)
    (_hSess : SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    (w n : ℕ) (hWin : RAMWordWindow w) (hnMin : modelWireMin ≤ n)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)) +
        modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n))))
      (sessionIOBound ℓ qep (hndlCliWireBound S b qStart n)))
    (hObl : Computational.Proofs.WordRAM.Form1.Composition.HaltedKindP6Obligations.KindP6Obligations
      S ℓ ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩ qep w (hndlCliWireBound S b qStart n) hWin
      b qStart qs (compTwoOpsInst ℓ Pt w hWin)
      (compKindQueryCodecSpec17 S ℓ qep w (hndlCliWireBound S b qStart n)
        (mpArgsOfBundle ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩) hWin hLaw hPtWidth)) :
    let n_h := hndlCliWireBound S b qStart n
    let nIO := sessionIOBound ℓ qep n_h
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    let c_min := modelStepCostMin S ℓ qep b qStart qs
    let MP : ModelPrimBundle ℓ Pt := ⟨P, ⟨C, K, Dh, encPt, encT, decT, 0⟩⟩
    let b_ki := keyIndReductionBudget S qStart b
    let Re := redsHalted (Pt := Pt) S ℓ P C K qep decT encT b qStart qDR qInst
    let res := hndlKindRes17 S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl
    let R_wrap := hndlKindWrapTransducer S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth res
    ∃ (S_R T_R_wrap c_R_exec W_R_exec : ℕ),
      R_wrap.r ≤ 256 ∧
      relocTransducer1BitsTight R_wrap ≤ 341000000 ∧
      R_wrap.initP.length + R_wrap.handleP.length + R_wrap.finishP.length ≤ 600300 ∧
      S_R ≤ 2 * (modelRAMTime S ℓ qep b qStart qs nIO +
        modelRAMTimeByKind S ℓ qep b qStart qs nIO) + nIO + 2 ∧
      c_R_exec ≤ c_min ∧
      2 * T_R_wrap + 12 * W_R_exec + 128 * c_R_exec ≤
        4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min ∧
      HndlKindChainWithin (Pt := Pt) S ℓ b b_ki qStart w nIO qTot (cnt 0) (cnt 1)
        S_R T_R_wrap c_R_exec W_R_exec R_wrap ∧
      HndlKindObsChain S ℓ MP b b_ki qStart w nIO qTot (cnt 0) (cnt 1) R_wrap ∧
      ∀ (B_A : OracleComp (unifSpec + BhG S ℓ) Bool),
        Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.HaltedTargetAdvPerInstanceBounded B_A b qStart qs →
        AllGameQueriesFit nIO B_A →
        Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge.AllBhKiQueriesFit S ℓ n_h B_A →
        ∃ oa_resamp : OracleComp (unifSpec + keyIndSpec S) Bool,
          QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki ∧
          AllGameQueriesFit n_h oa_resamp ∧
          eqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki) oa_resamp
            (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
              (R_wrap.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) ∧
          deqOnAnsAt (spec := keyIndSpec S) (hndlKeyIndAnsBudget S b_ki)
            (hndlWrapKindRed Re.kindRed B_A) oa_resamp := by
  intro n_h nIO qDR qInst qTot cnt c_min MP b_ki Re res R_wrap
  let X : WrapCtx := ⟨Pt, S, ℓ, hLaw, hPtWidth, hS, MP, hP, hSpqr, qep, b, qStart, qs, w, n, hWin, hW, hObl⟩
  obtain ⟨hrWrap, hRelocWrap, hLenWrap⟩ :=
    hndlKindWrapTransducer_relocBitsTight_le S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hW res
      (hndlKindRes17_rc S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hS hW hObl)
  have hC : X.PhaseCerts := X.mkPhaseCerts
  obtain ⟨hInitOK, hStepOK, hFinOK⟩ :=
    hndlKind_phaseOK_from_sim S ℓ MP qep w n_h hWin b qStart qs hLaw hPtWidth hW res
  have hP' : X.PhaseOKCerts := ⟨hInitOK, hStepOK, hFinOK, by
    intro g z y hy; rw [QueryImpl.apply_compose] at hy; simp [WireIso.impl] at hy
    obtain ⟨a, ha, rfl⟩ := hy; exact X.qcs.honest_to_A_sessionIO hWin X.pt_le hP hSpqr g z a ha⟩
  have hBudWrap : 2 * (ramTime c_min qTot nIO + qTot * (nIO + 1)) +
      12 * (21800 * c_min + 32 * (qTot * (nIO + 1))) + 128 * c_min ≤
      4 * ramTime c_min qTot nIO + 2 ^ 17 * c_min := by
    have hqLe : qTot * (nIO + 1) ≤ (qTot + 1) * (nIO + 1) := by
      have h := Nat.mul_le_mul_right (nIO + 1) (Nat.le_succ qTot)
      rwa [Nat.succ_eq_add_one] at h
    have hRamGe : 65536 * c_min + 1024 * ((qTot + 1) * (nIO + 1)) ≤ ramTime c_min qTot nIO := by
      unfold ramTime ramTimeK ramQueryIOK ramTime0; clear * -; omega
    clear * - hqLe hRamGe; omega
  exact ⟨_, _, _, _, hrWrap, hRelocWrap, hLenWrap, le_rfl, le_rfl, hBudWrap,
    X.mkChain hC, X.mkObs hC hP', X.mkKernelCoup hC hP' hnMin⟩

end Computational.Proofs.Hndl.WordRAM.CompCli.HndlKindWrap
