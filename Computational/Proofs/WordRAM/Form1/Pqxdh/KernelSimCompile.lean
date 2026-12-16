/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.Pqxdh.HeadlineRAM
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Desc  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuelSim2  -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.StepSimUnder
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim  -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElimQueryBound  -- proof-setup: allow-public-import
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
public import Computational.Specifications.LibsignalCli.ElfNative  -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.Kyber1024KeyGen  -- proof-setup: allow-public-import
import ProofLib.Solvers

/-!
# Native macro-free `ExtCodeC`, `KernelSim` compile bridges, & `w`-free `Auth` links (L3)

Untrusted, proof-side only (L3). Supplies:
1. Native re-sampled macro-free `ExtCodeC` bundles (`pqECNat*`) and `ExtWC`/`ExtLC`/`ExtRC` (§1).
2. `reSamp` / `canonAuthPrimR2` `redOps*B` invariance (§2).
3. `compileRedB` / `withKindFuels` → `KernelSim1` / `KernelSim2` / `KernelSim2Q` bridges (§3).
4. Query-conditioned `RunEqD` / `RunEqD2` bridges & `AuthCanonKernelSim` / `AuthCanonKernelSimAns` (§4–§5).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMMacros RAMSnapshot RAMTransducerMid
  TargetWireBridge TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec capQ capQ₀ stepFuel)
open _root_.ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ DdhQuery
  GapSigEufCma KemShCr PrfHmacQuery PrfMsgKeysQuery PrimBaseSpec PrimQuery Primitives QueryBudget
  Setup SigQuery isDdhChalQuery isPrimQuery isPrimQuery₀ isSigChalQuery prfHmacSpec prfMsgKeysSpec
  primBaseImpl sigAndDdhSpec)
open _root_.SignalPqxdh.Costed (AuthPTag pqAuthPrimIface pqAuthSigAndDdhIface pqPrfHmacIface
  pqPrfMkIface)
open _root_.SignalPqxdh.Security (authGdhQueryBudget gdhPrimQueryBudget primQueryBudget)
open _root_.SignalPqxdh.Security.RAM (authGame ckWire cpaWire gdhWire intWire mkWire shcrWire
  sigWire)
open Computational.Proofs.ReductionDsl.StepSimUnder (simulateQ_simulateQ_of_absorb)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindShcrPrimBoundsH
  (shcrAuth1KeyKindProgH_q_prim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (absorb_primBaseImpl absorb_primBaseImpl_liftTarget_add primElim0 primElimL primImpl_eq_pure
   primVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArms
  (shcrAuth1KeyKindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH
   shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhK (a1s2KindProg)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKHRefine
  (a1s2KindProgH_elim)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthShcrKHRefine
  (shcrAuth1KeyKindProgH_eval1_elim shcrAuth1KeyKindProgH_eval2_elim)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireBridge
  wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl simulateQ_liftImpl wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA unguard
  unguard_compose)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtLC ExtWC)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtRC)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryL QueryR asmExtCodeC asmExtLC asmExtRC
  asmExtWC concreteCompMapCfmCode concreteCompMapCfmCode_L concreteCompMapCfmCode_R
  concreteCompMapCfmCode_W)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK RedCode compilePhase phaseFuel
  phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ DesSerOKG
  GuardedQueriesWithin PhaseOKG RedGenOK1 WireQueriesWithin compQFit compileRedB phaseOKG_of_genOKC
  run_eq_of_implA_q simulateQ_ansGuard_run_qinv wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (MidRelQ ReachOK2QY RedGenOK compileRed2B
  answersInOpt_liftImpl simOpt)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel simulateQ_wireEval1 simulateQ_wireEval2
  wireEval1 wireEval2)
open Computational.Proofs.WordRAM.Compile.UnifSamp (wordCap)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR atomicSampCodeR_R
  atomicSampCodeR_W)
open Computational.Proofs.WordRAM.Compile.PqSampR (atomicSampCodeR_L64 pqSampR)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif run_liftImpl)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthPrimAnsBridge
  pqAuthSigDdhAnsBridge pqPrfHmacAnsBridge pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer pqAuthPrimQuerySer
  pqAuthSigDdhQuerySer pqPrfHmacQuerySer pqPrfMkQuerySer)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport
  eval_transport)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (BridgeCompatJ)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels withKindFuels2)
open Computational.Proofs.WordRAM.Form1.TruncKindTransfer
  (withKindFuels_compileRedB_kernel_eq_of_phases)
open Computational.Proofs.WordRAM.Form1.KindFuelSim2 (eval1Kernel_coup_phases_kind
  eval2Kernel_eq_phases_kind)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort IntCacheShort MkCacheShort
  authBg authBg_aeadDec_of authBg_aeadEnc_of authBg_chainKdfNext authBg_chainKdfSeed authBg_default
  authBg_deriveMsgKeys authBg_primVal_inl authBg_rootCreateChain authBg_spqrInitRecv_of
  authBg_spqrInitSend_of authChalBg authChalBg_hm_default authChalBg_intReal_inr
  authChalBg_mk_default authChalBg_mkReal_inr authSigDdhBg authSigDdhBg_default
  authSigDdhBg_gdhReal_inr authSigDdhBg_sigReal_inr capDefault intCacheShort_nil
  intReal_preserves_short mkCacheShort_nil mkReal_preserves_short)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (answersInSInv_capChal capChal
  capQ_eq_self simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferS (answersInSInv_capChalS
  simulateQ_capQ_run_eq_of_stateful)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer2 (mem_support_simOpt' simOpt_lift'
  simOpt_map')
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrim (PrimFree PrimOnly)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (implS_prim_liftTarget_add
  runEqD2_reSampR2 runEqD_capQ_primElim)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD RunEqD2 capChalS
  gapSigEufCma_eq_of_runEqD_base gdhReal intReal kemShCr_eq_of_runEqD2 mkReal shcrYOK sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (CkInHonest GdhInHonest
  ShcrIn₁Honest SigInHonest authNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim2 WireCompat
  a1s2KindProgH_sig_ddh_caps authSigGdhHPrimCap_proved capQ₀_eq_capQ coinUnif_primBaseImpl
  coinUnif_sigReal pqBaseSampFn pqBaseSampFn_deq primBaseImpl_inl reSampR2_authPrim_primBounded
  runEqD_of_authCoinDropRel_primElimL runEqD_of_primElim0 runEqD_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonWidths QueriesArgIn ansBridgeReSamp
  canonAuthPrimC_pqMFOpB canonAuthPrimR canonAuthPrimR2 canonAuthSigDdhR canonPrfHmacR canonPrfMkR
  pqAuthPrimW_bridgeCompat pqAuthPrimWireSecW pqAuthSigDdhWireSecW pqPrfHmacWireSecW pqPrfMkWireSecW
  querySerReSamp tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (reSampR2_canonAuthPrimR2_runEqD2
  shcrAH_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_of_shcrYOK
  clampFixedBounded_shcr1 clampIn1 clampIn2 redQueriesIn2_clampIn2 runEqD2_clampIn2
  totalQueries_clampIn2)

/-! ## 1. Native re-sampled macro-free `ExtCodeC` bundles (`pqECNat*`) and resource bounds -/

section ExtCodeNat

/-- Generic native re-sampled macro-free `ExtCodeC` bundle. -/
@[expose] def pqECNatReSamp {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI I f) :=
  asmExtCodeC (atomicSampCodeR w hw hI) ((querySerReSamp Sr f).nativeQueryCode hw cap)
    concreteCompMapCfmCode

@[expose] def pqECNatAuthPrim (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqAuthPrimQuerySer hw) cap

@[expose] def pqECNatAuthSigDdh (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqAuthSigDdhQuerySer hw) cap

@[expose] def pqECNatPrfMk (w : Nat) (hw6 : 6 ≤ w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfMkIface (pqBaseSampFn w (by bound_solve))) :=
  pqECNatReSamp w (by bound_solve) (pqBaseSampFn w (by bound_solve)) rfl (pqPrfMkQuerySer hw6) cap

@[expose] def pqECNatPrfHmac (w : Nat) (hw : 0 < w) (cap : Nat) :
    ExtCodeC pqAtomicOps (reSampI pqPrfHmacIface (pqBaseSampFn w hw)) :=
  pqECNatReSamp w hw (pqBaseSampFn w hw) rfl (pqPrfHmacQuerySer hw) cap

section Bounds

variable {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T} {W : OracleSpec ιW}
  [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {B : PqIfaceAnsBridge I W}

theorem pqECNatReSamp_sampX (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat)
    (s : (reSampI I f).smp.Samp) (x : ((reSampI I f).smp.sDom s).denote) :
    (pqECNatReSamp w hw f hI Sr cap).sampX s x = 6 := by
  change (atomicSampCodeR w hw hI).XS s x + 6 = 6
  generalize reSampI I f = J at hI s x; cases J; dsimp only [pqSampR] at hI; subst hI; rfl

theorem pqECNatReSamp_queryX_bits_le (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat)
    (g : I.Tag) (x : (I.dom g).denote) :
    (pqECNatReSamp w hw f hI Sr cap).queryX g x ≤
      49 * (BitCodec.encode (B.toQ g x)).length + 68 * cap + w + 14306 := by
  have hxq := (querySerReSamp Sr f).XQ_bits_le hw cap g x
  change ((querySerReSamp Sr f).nativeQueryCode hw cap).XQ g x + 6 ≤ _
  exact le_trans (Nat.add_le_add_right hxq 6) (by dsimp only [ansBridgeReSamp] at hxq ⊢; bound_solve)

theorem pqECNatReSamp_extWC {N w cap : Nat} (hw : 0 < w) (hN : 512 ≤ N) (hwN : w ≤ N)
    (hwc : wordCap w ≤ N) (hcap : cap ≤ N) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) :
    ExtWC N (pqECNatReSamp w hw f hI Sr cap) :=
  asmExtWC _ _ _ (by bound_solve) (atomicSampCodeR_W hw (by bound_solve) hwc hN hI)
    ((querySerReSamp Sr f).queryW hw (by bound_solve) hwN hcap)
    (concreteCompMapCfmCode_W (by bound_solve))

theorem pqECNatReSamp_extLC {C w cap : Nat} (hw64 : 64 ≤ w) (hC : 1145 ≤ C) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w (by bound_solve)) (Sr : PqIfaceQuerySer B w) :
    ExtLC C (pqECNatReSamp w (by bound_solve) f hI Sr cap) := by
  have hqL1145 := (querySerReSamp Sr f).queryL (by bound_solve) cap
  have hqLC : QueryL C ((querySerReSamp Sr f).nativeQueryCode (by bound_solve) cap) :=
    ⟨fun g => le_trans (hqL1145.len_le g) hC⟩
  exact asmExtLC _ _ _ (by bound_solve) (atomicSampCodeR_L64 hw64 (by bound_solve) hI) hqLC
    (concreteCompMapCfmCode_L (by bound_solve))

theorem pqECNatReSamp_extRC (w : Nat) (hw : 0 < w) (f : SampFn I)
    (hI : (reSampI I f).smp = pqSampR w hw) (Sr : PqIfaceQuerySer B w) (cap : Nat) :
    ExtRC 7 (pqECNatReSamp w hw f hI Sr cap) := by
  have hqR7 : QueryR 7 ((querySerReSamp Sr f).nativeQueryCode hw cap) :=
    ⟨fun g => le_trans (((querySerReSamp Sr f).queryR hw cap).req_le g) (by decide)⟩
  exact asmExtRC _ _ _ (by decide) (atomicSampCodeR_R hw (by decide) hI) hqR7
    (concreteCompMapCfmCode_R le_rfl)

end Bounds

end ExtCodeNat

/-! ## 2. `reSamp` / `canonAuthPrimR2` `compOpsB`/`redOps*B` invariance -/

section CanonRedGen

@[simp] theorem compOpsB_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (p : O.Op → Bool) (f : SampFn I) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) :
    compOpsB p (reSampC f c) = compOpsB p c := by
  induction c <;> simp_all [reSampC, compOpsB] <;> rfl

@[simp] theorem redOpsB_reSampR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (p : O.Op → Bool) (f : SampFn I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    redOpsB p (reSampR f R) = redOpsB p R := by simp [redOpsB, reSampR]

@[simp] theorem redOps2B_reSampR2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (p : O.Op → Bool) (f : SampFn I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B p (reSampR2 f R) = redOps2B p R := by simp [redOps2B, reSampR2]

@[simp] theorem redOps2B_canonAuthPrimR2 {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig} (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqMFOpB (canonAuthPrimR2 W R) = redOps2B pqMFOpB R := by
  dsimp only [redOps2B, canonAuthPrimR2, CanonComp.mapQueryRed2]
  rw [← canonAuthPrimC_pqMFOpB W R.init, ← canonAuthPrimC_pqMFOpB W R.handlePre,
    ← canonAuthPrimC_pqMFOpB W R.chDone, ← canonAuthPrimC_pqMFOpB W R.resume,
    ← canonAuthPrimC_pqMFOpB W R.handlePost, ← canonAuthPrimC_pqMFOpB W R.finish]; rfl

end CanonRedGen

/-! ## 3. `compileRedB` / `withKindFuels` → `KernelSim1` & `KernelSim2` / `KernelSim2Q` bridges -/

section KernelSimBridges

/-- Query-conditioned 2-stage `KernelSim2` over `B : WireSec W T I` and `reSampR2 f Rd`. -/
@[expose] def KernelSim2Q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop :=
  letI := (B.reSamp f).domCodec; letI := (B.reSamp f).pairCodec
  ∃ RelMid : RAMTransducerMid G Bool R.r →
      Mid G Bool (reSampR2 f Rd).π.denote (reSampR2 f Rd).σ.denote ch.denote → Prop,
    Coup (fun p q => p.1 = q.1 ∧ RelMid p.2 q.2)
      (simulateQ (liftImpl (implA (reSampI I f) Ans))
        (R.eval1Kernel w RAMMacros.none
          (wire.withBridges (wireBridgeT (reSampI I f)) (wireBridgeT (reSampI I f)))
          (fun _ => oa) x qFuel))
      (simulateQ (liftImpl (implA (reSampI I f) Ans))
        (wireEval1 (reSampR2 f Rd) (fun _ => oa) x qFuel wire.cAOut.defaultVal)) ∧
    GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
      (wireEval1 (reSampR2 f Rd) (fun _ => oa) x qFuel wire.cAOut.defaultVal) ∧
    (∀ mid m, RelMid mid m → ∀ y : rIn2.denote, YOK y →
      GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
        (wireEval2 (reSampR2 f Rd) m y qFuel wire.cAOut.defaultVal) ∧
      simulateQ (implA (reSampI I f) Ans)
          (R.eval2Kernel w RAMMacros.none
            (wire.withBridges (wireBridgeT (reSampI I f)) (wireBridgeT (reSampI I f)))
            mid y qFuel) =
        simulateQ (implA (reSampI I f) Ans)
          (wireEval2 (reSampR2 f Rd) m y qFuel wire.cAOut.defaultVal))

/-- 1-stage non-step compiler holes consumed by `kernelSim1_withKindFuels_holes`. -/
structure RedInitFinHolesRB {S : Sig} {O : Ops S} {ιG ιT : Type} {T : OracleSpec ιT}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {G : OracleSpec ιG} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK1 B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b, n ≤ qFuel → InvN n snap s →
    Reach n s → X (.cons s (.cons b .nil)) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
  dsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b) R.finish
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

theorem kernelSim1_withKindFuels_holes {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote)
    {Bm w qFuel : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {Q_in : G.Domain → Prop} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    (rc : RedCode) (ks : List Nat)
    (InvN : Nat → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (Reach : Nat → Rd.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hHoles : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      RedInitFinHolesRB (I := reSampI I f) Bm w RAMMacros.none enc Ans Q_in E EC (reSampR f Rd) rc
        (wire.withBridge (wireBridgeT (reSampI I f))) InvN Reach x qFuel)
    (hB : 28 ≤ Bm) (hw : 23 * w + 30 ≤ 128 * Bm) (fS : G.Domain → Nat)
    (hfS : ∀ t : G.Domain, Q_in t →
      fS t ≤ stepFuel w (phaseFuel Bm rc.step (reSampR f Rd).handle) ks wire.game t)
    (hstep : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          (compilePhase w E EC rc.step (reSampR f Rd).handle)
          (fS t) snap (wire.game.encQ t) (reSampR f Rd).handle (.cons s (.cons (Cd.qenc t) .nil))
          id (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × Rd.σ.denote) =>
            wire.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2))
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel)
    (hG : AllGameQueries Q_in oa) :
    KernelSim1 B_ws f Ans Rd wire
      (withKindFuels (compileRedB Bm w E EC (reSampR f Rd) rc) ks) w qFuel oa x :=
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  by
    obtain ⟨XI, hXI, bXI⟩ := hHoles.xInit; obtain ⟨XF, hXF, bXF⟩ := hHoles.xFin
    exact withKindFuels_compileRedB_kernel_eq_of_phases (reSampR f Rd) rc ks
      (wire.withBridge (wireBridgeT (reSampI I f))) InvN Reach x qFuel fS hfS
      hHoles.reachInit hHoles.reachStep
      (phaseOK_of_genOKC ((hHoles.gen hB hw).init hXI) rc.init hHoles.reqInit _ _ _ bXI _ _
        hHoles.dsInit hHoles.fitsInit)
      hstep
      (fun n snap s b hn hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).finish hXF) rc.fin
        hHoles.reqFin _ _ _ (bXF n snap s b hn hs hr) _ _ (hHoles.dsFin n snap s b hn hs hr)
        (hHoles.fitsFin n snap s b hn hs hr))
      (fun _ => oa) (fun _ => hQ) (fun _ => hG)

/-- 2-stage non-step compiler holes consumed by `kernelSim2_withKindFuels2_holes`. -/
structure RedNonStepHoles2NYB {S : Sig} {O : Ops S} {ιG ιT : Type} {T : OracleSpec ιT}
    {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {G : OracleSpec ιG} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop) (ReachP : R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gen : 28 ≤ B → 23 * w + 30 ≤ 128 * B → RedGenOK B w M enc A E EC R
  xInit : ∃ X, CompXB A E EC R.init X ∧ X (.cons x .nil) ≤ rc.init.xMax
  xCD : ∃ X, CompXB A E EC R.chDone X ∧ ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    X (.cons s (.cons b .nil)) ≤ rc.cd.xMax
  xRes : ∃ X, CompXB A E EC R.resume X ∧ ∀ snap pv s y, YOK y → InvP snap pv s → ReachP pv s →
    X (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax
  xFin : ∃ X, CompXB A E EC R.finish X ∧ ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s →
    Reach2 n s → X (.cons s (.cons b (.cons y .nil))) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqCD : compReq E EC R.chDone ≤ rc.cd.room
  reqRes : compReq E EC R.resume ≤ rc.res.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2)
  dsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    DesSerOKG I w M enc A rc.cd (compilePhase w E EC rc.cd R.chDone) (compLen E EC R.chDone)
      (B * R.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode b) R.chDone
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
        ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s)
  dsRes : ∀ snap pv s (t : ιG) y, Q_in t → YOK y → InvP snap pv s → ReachP pv s →
    DesSerOKG I w M enc A rc.res (compilePhase w E EC rc.res R.resume) (compLen E EC R.resume)
      (B * R.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) R.resume
      (.cons s (.cons pv (.cons y .nil)) : Env [R.σ, R.π, rIn2]) (fun p => (Cd.rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2)
  dsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b ++ ws.cIn₂.encode y) R.finish
      (.cons s (.cons b (.cons y .nil)) : Env [R.σ, aOut, rIn2]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ snap pv s y, YOK y → InvP snap pv s → ReachP pv s →
    compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QY R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x

theorem kernelSim2_withKindFuels2_holes {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B_ws : WireSec W T I) (f : SampFn I) (Ans : AnsPred I)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    {Bm w qFuel : ℕ} {enc : (b : pqAtomicSig.Base) → pqAtomicSig.den b → List Bool}
    {Q_in : G.Domain → Prop} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    (rc : RedCode2) (ksPre ksPost : List Nat)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (InvP : RAMSnapshot numRegs → Rd.π.denote → Rd.σ.denote → Prop)
    (Reach1 Reach2 : Nat → Rd.σ.denote → Prop) (ReachP : Rd.π.denote → Rd.σ.denote → Prop)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hHoles : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      RedNonStepHoles2NYB (I := reSampI I f) Bm w RAMMacros.none enc Ans Q_in YOK E EC
        (reSampR2 f Rd) rc (wire.withBridges (wireBridgeT (reSampI I f)) (wireBridgeT (reSampI I f)))
        Inv1 Inv2 InvP Reach1 Reach2 ReachP qFuel qFuel x)
    (hB : 28 ≤ Bm) (hw : 23 * w + 30 ≤ 128 * Bm) (fP fO : G.Domain → Nat)
    (hfP : ∀ t : G.Domain, Q_in t →
      fP t ≤ stepFuel w (phaseFuel Bm rc.pre (reSampR2 f Rd).handlePre) ksPre wire.game t)
    (hfO : ∀ t : G.Domain, Q_in t →
      fO t ≤ stepFuel w (phaseFuel Bm rc.post (reSampR2 f Rd).handlePost) ksPost wire.game t)
    (hpre : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ n t snap s, Q_in t → n < qFuel → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          (compilePhase w E EC rc.pre (reSampR2 f Rd).handlePre) (fP t) snap (wire.game.encQ t)
          (reSampR2 f Rd).handlePre (.cons s (.cons (Cd.qenc t) .nil)) id
          (PreRel (reSampR2 f Rd) t wire.game wire.cCh (Inv1 n) InvP))
    (hpost : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      ∀ n t snap s, Q_in t → n < qFuel → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
        PhaseOKG (I := reSampI I f) w RAMMacros.none enc Ans
          (compilePhase w E EC rc.post (reSampR2 f Rd).handlePost) (fO t) snap (wire.game.encQ t)
          (reSampR2 f Rd).handlePost (.cons s (.cons (Cd.qenc t) .nil))
          (fun p => (Cd.rdec t p.1, p.2))
          (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × Rd.σ.denote) =>
            wire.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2))
    (hG : AllGameQueries Q_in oa) :
    KernelSim2 B_ws f Ans Rd YOK wire
      (withKindFuels2 (compileRed2B Bm w E EC (reSampR2 f Rd) rc) ksPre ksPost) w qFuel oa x :=
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI I f
    obtain ⟨XI, hXI, bXI⟩ := hHoles.xInit; obtain ⟨XC, hXC, bXC⟩ := hHoles.xCD
    obtain ⟨XR, hXR, bXR⟩ := hHoles.xRes; obtain ⟨XF, hXF, bXF⟩ := hHoles.xFin
    refine ⟨MidRelQ (reSampR2 f Rd) Q_in
        (fun snap s => Inv2 qFuel snap s ∧ Reach2 qFuel s)
        (fun snap pv s => InvP snap pv s ∧ ReachP pv s),
      eval1Kernel_coup_phases_kind (reSampR2 f Rd) _ _ _ _ _ _ _ _ _ _ _ _ ksPre ksPost
        (wire.withBridges (wireBridgeT J) (wireBridgeT J))
        Inv1 Inv2 InvP Reach1 Reach2 ReachP qFuel qFuel x fP hfP
        hHoles.reach.rInit hHoles.reach.rPre hHoles.reach.rCD
        (phaseOK_of_genOKC ((hHoles.gen hB hw).init hXI) rc.init hHoles.reqInit _ _ _ bXI _ _
          hHoles.dsInit hHoles.fitsInit)
        hpre
        (fun n snap s b hn hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).chDone hXC) rc.cd
          hHoles.reqCD _ _ _ (bXC n snap s b hn hs hr) _ _ (hHoles.dsCD n snap s b hn hs hr)
          (hHoles.fitsCD n snap s b hn hs hr))
        (liftImpl (implA J Ans)) (answersInOpt_liftImpl _ Ans (answersIn_implA Ans))
        (fun _ => oa) (fun _ => hG),
      fun mid m hm y hy => eval2Kernel_eq_phases_kind (reSampR2 f Rd) _ _ _ _ _ _ _ _ _ _ _ _
        ksPre ksPost (wire.withBridges (wireBridgeT J) (wireBridgeT J))
        Inv2 InvP Reach2 ReachP qFuel fO hfO hHoles.reach.rRes hHoles.reach.rPost
        (fun snap pv s t y' ht hy' hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).resume hXR)
          rc.res hHoles.reqRes _ _ _ (bXR snap pv s y' hy' hs hr) _ _
          (hHoles.dsRes snap pv s t y' ht hy' hs hr) (hHoles.fitsRes snap pv s y' hy' hs hr))
        hpost
        (fun n snap s b y' hy' hn hs hr => phaseOKG_of_genOKC ((hHoles.gen hB hw).finish hXF)
          rc.fin hHoles.reqFin _ _ _ (bXF n snap s b y' hy' hn hs hr) _ _
          (hHoles.dsFin n snap s b y' hy' hn hs hr) (hHoles.fitsFin n snap s b y' hy' hn hs hr))
        mid m hm y hy⟩

end KernelSimBridges

/-! ## 4. Query-conditioned `RunEqD` / `RunEqD2` bridges & `SpqrOutBounded2` -/

section QueryConditionedWire

theorem wireQueriesWithin_map_iff {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → Nat} {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) α) (rem : Nat) :
    WireQueriesWithin I Q wt (f <$> oa) rem ↔ WireQueriesWithin I Q wt oa rem := by
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a => simp [WireQueriesWithin]
  | query_bind t mx ih =>
    rw [map_eq_bind_pure_comp, bind_assoc]
    simp only [← map_eq_bind_pure_comp, WireQueriesWithin, construct_query_bind]
    rcases t with u | ⟨g, x⟩
    · exact forall_congr' fun v => ih v rem
    · exact and_congr_right fun _ => and_congr_right fun _ =>
        forall_congr' fun y => ih y (rem - wt g)

theorem answersInSInvQ_of_imp {S : Sig} {ι ι' : Type} {T : OracleSpec ι} {I : Iface S T}
    {spec' : OracleSpec ι'} {σ : Type}
    {impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec'))}
    {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {A : AnsPred I} {Inv : σ → Prop}
    (h : AnswersInSInv impl (fun g x y => Q g x → A g x y) Inv) (wt : I.Tag → Nat) :
    AnswersInSInvQ impl Q wt A (fun _ => Inv) :=
  ⟨fun _ u s hs p hp => h.1 u s hs p hp,
   fun _ g x s _ hqx hs p hp => let hp' := h.2 g x s hs p hp; ⟨hp'.1 hqx, hp'.2⟩⟩

theorem bind_run'_evalDistEq_of_coup_implA_q {S : Sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [OracleSpec.AnswerMeasure spec']
    {σ : Type} (impl : QueryImpl (unifSpec + wireSpec I) (StateT σ (OracleComp spec')))
    (Inv : σ → Prop) (hA : AnswersInSInv impl (fun g x y => Q g x → A g x y) Inv)
    {α β γ : Type} {Rel : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec I) α} {Y : OracleComp (unifSpec + wireSpec I) β}
    (hC : Coup Rel (simulateQ (liftImpl (implA I A)) X) (simulateQ (liftImpl (implA I A)) Y))
    (hQY : GuardedQueriesWithin I A Q (fun _ => 0) 0 Y)
    (s : σ) (hs : Inv s) (f : α → OracleComp spec' γ) (g : β → OracleComp spec' γ)
    (hfg : ∀ a b, Rel a b → f a =ᵈ g b) :
    ((simulateQ impl X).run' s >>= f) =ᵈ ((simulateQ impl Y).run' s >>= g) := by
  have hAQ := answersInSInvQ_of_imp hA (fun _ => 0)
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hC
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  let K : OracleComp (unifSpec + wireSpec I) (Option (α × β)) := (simOpt (unguard I A) J).run
  have hproj : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      Option.map pr <$> K = (simulateQ (ansGuard I A) Z0).run := by
    intro δ pr Z0 hpr
    have h1 : pr <$> simOpt (unguard I A) J = simulateQ (ansGuard I A) Z0 := by
      rw [simOpt_map', hpr, simOpt_lift', ← QueryImpl.simulateQ_compose, unguard_compose]
    have h2 := congrArg OptionT.run h1; rwa [OptionT.run_map] at h2
  have hQK : WireQueriesWithin I Q (fun _ => 0) K 0 :=
    (wireQueriesWithin_map_iff (Option.map Prod.snd) K 0).mp (by rw [hproj Prod.snd Y hJ2]; exact hQY)
  have hQX : GuardedQueriesWithin I A Q (fun _ => 0) 0 X := by
    unfold GuardedQueriesWithin; rw [← hproj Prod.fst X hJ1]
    exact (wireQueriesWithin_map_iff (Option.map Prod.fst) K 0).mpr hQK
  let Z := (simulateQ impl K).run s
  have hZ : ∀ {δ : Type} (pr : α × β → δ) (Z0 : OracleComp (unifSpec + wireSpec I) δ),
      pr <$> J = OptionT.lift (simulateQ (implA I A) Z0) →
      GuardedQueriesWithin I A Q (fun _ => 0) 0 Z0 →
      (fun z : Option (α × β) × σ => (z.1.map pr, z.2)) <$> Z =
        (fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s := by
    intro δ pr Z0 hpr hQZ
    have h := congrArg (fun z => (simulateQ impl z).run s) (hproj pr Z0 hpr)
    simp only [simulateQ_map, StateT.run_map] at h
    rw [h, simulateQ_ansGuard_run_qinv impl Q (fun _ => 0) A (fun _ => Inv) hAQ Z0 hQZ s hs]
  have hZX := hZ Prod.fst X hJ1 hQX; have hZY := hZ Prod.snd Y hJ2 hQY
  have hrw : ∀ {δ : Type} (Z0 : OracleComp (unifSpec + wireSpec I) δ) (h : δ → OracleComp spec' γ)
      (D : OracleComp spec' γ),
      (simulateQ impl Z0).run' s >>= h =
        ((fun p => (some p.1, p.2)) <$> (simulateQ impl Z0).run s) >>=
          fun o : Option δ × σ => o.1.elim D h := fun _ _ _ => by
    rw [StateT.run'_eq, bind_map_left, bind_map_left]; rfl
  let D : OracleComp spec' γ := (simulateQ impl X).run' s >>= f
  rw [hrw X f D, hrw Y g D, ← hZX, ← hZY, bind_map_left, bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  rcases hzo : z.1 with _ | ⟨a, b⟩
  · exfalso
    have hm : (z.1.map Prod.fst, z.2) ∈
        support ((fun z : Option (α × β) × σ => (z.1.map Prod.fst, z.2)) <$> Z) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hz
    rw [hZX, support_map] at hm; obtain ⟨p, -, hp⟩ := hm; rw [hzo] at hp; simp at hp
  · have hzK : z.1 ∈ support K := by
      have hz' : z.1 ∈ support ((simulateQ impl K).run' s) := by
        rw [StateT.run'_eq, support_map]; exact Set.mem_image_of_mem _ hz
      exact support_simulateQ_run'_subset (n := OracleComp spec') impl K s hz'
    rw [hzo] at hzK
    exact hfg a b (hJR (a, b) (mem_support_simOpt' (unguard I A) J hzK))

theorem runEqD_wire_of_kernelSim1_q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote) (hw_br : wire.bridge = br)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f Ans Rd wire R w qFuel oa x)
    (hQW : GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
      (wireRedR (reSampR f Rd) (fun _ => oa) x))
    {Good : ImplClass T}
    (hGood : ∀ σ (chal : QueryImpl T (StateT σ ProbComp)) s, Good σ chal s →
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI I f))
        (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s) :
    RunEqD Good (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR f Rd).eval (fun _ => oa) x) :=
  letI := (B.reSamp f).domCodec; letI := (B.reSamp f).pairCodec
  by
    let J := reSampI I f
    have hcompat : BridgeCompatJ (B.reSamp f).wireIso wire.bridge := hw_br ▸ B.reSamp_bridgeCompat f hB
    refine RunEqD.of_run_eq fun σ chal s hg => ?_
    obtain ⟨Inv, hA, hs⟩ := hGood σ chal s hg
    have htr : R.eval w RAMMacros.none wire (fun _ => oa) x qFuel =
        R.eval w RAMMacros.none (wire.withBridge (wireBridgeT J)) (fun _ => oa) x qFuel :=
      eval_transport (B.reSamp f).wireIso R w RAMMacros.none wire _ (fun _ => oa) x qFuel
        fun q => by rw [hcompat q, wireBridgeT_toQueryImpl]
    rw [htr]
    have hEq := run_eq_of_implA_q (I := J) Ans Q (fun _ => 0) 0 (chal ∘ₛ wireBridge J)
      (fun _ => Inv) (answersInSInvQ_of_imp hA (fun _ => 0)) wire.cOut.defaultVal hSim hQW s hs
    rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose,
      Computational.Proofs.WordRAM.Compile.Simulation.simulateQ_wireRedR] at hEq
    rw [OracleRAMTransducer.eval, show (wire.withBridge (wireBridgeT J)).bridge.toQueryImpl =
      wireBridge J from wireBridgeT_toQueryImpl J]
    exact hEq

theorem runEqD2_wire_of_kernelSim2Q {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br) (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (hw₁ : wire.bridge₁ = br) (hw₂ : wire.bridge₂ = br)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim2Q B f Ans Q Rd YOK wire R w qFuel oa x)
    {k : ℕ} (ps : Fin k → ιT → Bool) (b₁ b₂ : Fin k → ℕ) (d : (i : ιT) → T i)
    {Good₁ : QueryImpl T ProbComp → Prop} {Good₂ : ImplClass T}
    (hd : ∀ g x', Q g x' → Ans g x' ((reSampI I f).dec g x' (d ((reSampI I f).enc g x'))))
    (hG₁ : ∀ impl, Good₁ impl → ∀ g x' u, Q g x' →
      u ∈ support (impl ((reSampI I f).enc g x')) → Ans g x' ((reSampI I f).dec g x' u))
    (hG₂ : ∀ σ (impl₂ : QueryImpl T (StateT σ ProbComp)) s, Good₂ σ impl₂ s →
      ∃ Inv, AnswersInSInv (capChalS ps d impl₂ ∘ₛ wireBridge (reSampI I f))
        (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv (b₂, s))
    (hY₁ : ∀ j, IsQueryBoundP ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun i => ps j i = true) (b₁ j))
    (hY₂ : ∀ m y, YOK y → ∀ j,
      IsQueryBoundP ((reSampR2 f Rd).eval2 m y qFuel wire.cAOut.defaultVal)
        (fun i => ps j i = true) (b₂ j)) :
    RunEqD2 Good₁ Good₂ YOK
      (capQ ps b₁ d (R.eval1 w RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun mid y => capQ ps b₂ d (R.eval2 w RAMMacros.none wire mid y qFuel))
      ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal)
      (fun m y => (reSampR2 f Rd).eval2 m y qFuel wire.cAOut.defaultVal) :=
  letI := (B.reSamp f).domCodec; letI := (B.reSamp f).pairCodec
  by
    let J := reSampI I f
    have hc₁ : BridgeCompatJ (B.reSamp f).wireIso wire.bridge₁ := hw₁ ▸ B.reSamp_bridgeCompat f hB
    have hc₂ : BridgeCompatJ (B.reSamp f).wireIso wire.bridge₂ := hw₂ ▸ B.reSamp_bridgeCompat f hB
    obtain ⟨RelMid, hK₁, hQW₁, hK₂⟩ := hSim
    intro impl hg₁ β Φ hΦ
    have hev₁ := eval1_transport (B.reSamp f).wireIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
      (R := R) (wd := w) (M := RAMMacros.none) (w := wire)
      (fun q => by rw [hc₁ q, wireBridgeT_toQueryImpl]) (fun _ => oa) x qFuel
    have hev₂ : ∀ mid y, R.eval2 w RAMMacros.none wire mid y qFuel =
        R.eval2 w RAMMacros.none (wire.withBridges (wireBridgeT J) (wireBridgeT J)) mid y qFuel :=
      fun mid y => eval2_transport (B.reSamp f).wireIso (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
        (R := R) (wd := w) (M := RAMMacros.none) (w := wire)
        (fun q => by rw [hc₂ q, wireBridgeT_toQueryImpl]) mid y qFuel
    simp only [hev₁, hev₂]
    let ws' := wire.withBridges (wireBridgeT J) (wireBridgeT J)
    have hA₁ : AnswersInSInv (capChal ps d impl ∘ₛ wireBridge J)
        (fun g x' y => Q g x' → Ans g x' y) (fun _ => True) :=
      answersInSInv_capChal ps d impl (fun g x' y => Q g x' → Ans g x' y)
        (fun g x' hq => hd g x' hq) (fun g x' u hu hq => hG₁ impl hg₁ g x' u hq hu)
    have hL : simulateQ impl (capQ ps b₁ d (R.eval1 w RAMMacros.none ws' (fun _ => oa) x qFuel)) =
        (simulateQ (capChal ps d impl ∘ₛ wireBridge J)
          (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) x qFuel)).run' b₁ := by
      rw [simulateQ_capQ, QueryImpl.simulateQ_compose]
      change (simulateQ (capChal ps d impl) (simulateQ ws'.bridge₁.toQueryImpl
        (R.eval1Kernel w RAMMacros.none ws' (fun _ => oa) x qFuel))).run' b₁ = _
      dsimp only [ws', TwoStageWireSpec.withBridges]; rw [wireBridgeT_toQueryImpl]
    have hR : simulateQ impl ((reSampR2 f Rd).eval1 (fun _ => oa) x qFuel wire.cAOut.defaultVal) =
        (simulateQ (capChal ps d impl ∘ₛ wireBridge J)
          (wireEval1 (reSampR2 f Rd) (fun _ => oa) x qFuel wire.cAOut.defaultVal)).run' b₁ := by
      conv_lhs => rw [← capQ_eq_self ps b₁ d _ hY₁]
      rw [simulateQ_capQ, QueryImpl.simulateQ_compose, simulateQ_wireEval1]
    rw [hL, hR]
    refine bind_run'_evalDistEq_of_coup_implA_q (I := J) Ans Q _ (fun _ => True) hA₁ hK₁ hQW₁ b₁
      trivial _ _ fun p q hpq => ?_
    rw [hpq.1]
    refine hΦ q.1 _ _ fun y hy => RunEqD.of_run_eq fun σ impl₂ s hg₂ => ?_
    obtain ⟨Inv, hA₂, hs⟩ := hG₂ σ impl₂ s hg₂
    obtain ⟨hQW₂, hK₂eq⟩ := hK₂ p.2 q.2 hpq.2 y hy
    refine simulateQ_capQ_run_eq_of_stateful ps b₂ d impl₂ _ _ s ?_ (hY₂ q.2 y hy)
    have hRun := run_eq_of_implA_q (I := J) Ans Q (fun _ => 0) 0
      (capChalS ps d impl₂ ∘ₛ wireBridge J) (fun _ => Inv) (answersInSInvQ_of_imp hA₂ (fun _ => 0))
      ws'.cOut.defaultVal hK₂eq hQW₂ (b₂, s) hs
    rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hRun
    change (simulateQ (capChalS ps d impl₂) (simulateQ ws'.bridge₂.toQueryImpl
      (R.eval2Kernel w RAMMacros.none ws' p.2 y qFuel))).run (b₂, s) = _
    dsimp only [ws', TwoStageWireSpec.withBridges]; rwa [wireBridgeT_toQueryImpl]

theorem queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    cm.queries (fun _ => 0) (fun _ => 0) = 0 := by induction cm <;> simp_all [Comp.queries]

theorem compQFit_of_queriesArgIn {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) {Q : (g : I.Tag) → (I.dom g).denote → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      QueriesArgIn Q cm → ∀ ρ : Env Γ, compQFit A Q cm ρ := by
  intro Γ t cm; induction cm with
  | ret _ | sample _ _ => intro _ _; trivial
  | query _ _ => intro h ρ; exact h ρ
  | bind _ _ ih1 ih2 => intro h ρ; exact ⟨ih1 h.1 ρ, fun x _ => ih2 h.2 (.cons x ρ)⟩
  | ite _ _ _ ih1 ih2 => intro h ρ; dsimp only [compQFit]; split_ifs <;> [exact ih1 h.1 ρ; exact ih2 h.2 ρ]
  | caseOpt e _ _ ih1 ih2 =>
      intro h ρ; dsimp only [compQFit]; cases e.eval ρ <;> [exact ih1 h.1 ρ; exact ih2 h.2 _]
  | caseSum e _ _ ih1 ih2 =>
      intro h ρ; dsimp only [compQFit]; cases e.eval ρ <;> [exact ih1 h.1 _; exact ih2 h.2 _]
  | iter _ _ _ ih => intro hb ρ _ _ a _; exact ih hb (.cons a ρ)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro hp ρ x _; exact ih hp (.cons x ρ)
  | foldM _ _ _ _ ih => intro hf ρ _ _ x _ acc _; exact ih hf (.cons x (.cons acc ρ))

theorem wireEval_queriesWithin_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ) (h : compQFit A Q cm ρ) :
    GuardedQueriesWithin I A Q (fun _ => 0) 0 (wireEval cm ρ) := by
  have h0 := wireEval_queriesWithin A Q (fun _ => 0) (fun _ => 0) cm ρ h
  rwa [queries_zero] at h0

/-- Two-parameter SPQR output-byte bound separating `pqMsg` cap `B_msg` from state cap `B_st`. -/
@[expose] def SpqrOutBounded2 (P : Primitives) (B_msg B_st : Nat) : Prop :=
  (∀ k r stA salt? pqMsg, k.length ≤ 32 → r.length ≤ 32 →
    P.spqrInitSend k r = some (stA, salt?, pqMsg) → stA.length ≤ B_st ∧ pqMsg.length ≤ B_msg) ∧
  (∀ k m stB salt?, k.length ≤ 32 → m.length ≤ B_msg →
    P.spqrInitRecv k m = some (stB, salt?) → stB.length ≤ B_st)

end QueryConditionedWire

/-! ## 5. Cap/absorption helpers, `AuthCanonKernelSim*`, and standalone `Auth` arm links -/

section ReadyLinks

theorem sigCap_coin_false' :
    ∀ (j : Fin 3) (n : ℕ),
      (![isSigChalQuery, isDdhChalQuery, isPrimQuery] j)
        (Sum.inl (Sum.inl n) : (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery)) = false :=
  Link.sigCap_coin_false

theorem gdhCap_split' :
    ∀ j : Fin 3,
      PrimOnly (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j) ∨
        PrimFree (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j) := Link.gdhCap_split

theorem gdhCap_coin_false' :
    ∀ (j : Fin 3) (n : ℕ),
      (![isDdhChalQuery, isSigChalQuery, isPrimQuery] j)
        (Sum.inl (Sum.inl n) : (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery)) = false :=
  Link.gdhCap_coin_false

theorem prim0Cap_coin_false' :
    ∀ (j : Fin 1) (n : ℕ), (![isPrimQuery₀] j) (Sum.inl n : ℕ ⊕ PrimQuery) = false := by
  intro j n; fin_cases j; rfl

theorem prfCap_split' {ιX : Type} :
    ∀ j : Fin 2,
      PrimOnly (![(fun q : (ℕ ⊕ PrimQuery) ⊕ ιX => q.isRight), isPrimQuery] j) ∨
        PrimFree (![(fun q : (ℕ ⊕ PrimQuery) ⊕ ιX => q.isRight), isPrimQuery] j) := by
  intro j; fin_cases j
  · exact Or.inr fun _ => rfl
  · exact Or.inl Link.primOnly_isPrimQuery

theorem prfCap_coin_false' {ιX : Type} :
    ∀ (j : Fin 2) (n : ℕ),
      (![(fun q : (ℕ ⊕ PrimQuery) ⊕ ιX => q.isRight), isPrimQuery] j)
        (Sum.inl (Sum.inl n)) = false := by
  intro j n; fin_cases j <;> rfl

abbrev liftImplS {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec ProbComp) : QueryImpl spec (StateT Unit ProbComp) :=
  Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl impl

theorem absorb_liftImpl_primBaseImpl' (P : Primitives) (t : PrimBaseSpec.Domain) :
    simulateQ (liftImplS (primBaseImpl P)) (primElim0 P t) =
      liftImplS (primBaseImpl P) t := by
  apply StateT.ext; intro u
  rw [run_liftImpl, absorb_primBaseImpl P t]
  dsimp only [liftImplS, Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl]
  rw [StateT.run_lift]; simp only [map_eq_bind_pure_comp, Function.comp_def]

theorem absorb_liftImpl_gdhReal' (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes)
    (t : ((ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery))) :
    simulateQ (liftImplS (gdhReal P isValidDhTriple sc))
        (primElimL sigAndDdhSpec P t) =
      liftImplS (gdhReal P isValidDhTriple sc) t :=
  Link.absorb_liftImpl_gdhReal P isValidDhTriple sc t

theorem implS_prim_liftImpl_gdhReal' (P : Primitives)
    (isValidDhTriple : Bytes → Bytes → Bytes → Bool) (sc : Bytes) (q : PrimQuery) :
    liftImplS (gdhReal P isValidDhTriple sc) (Sum.inl (Sum.inr q)) = pure (primVal P q) :=
  Link.implS_prim_liftImpl_gdhReal P isValidDhTriple sc q

theorem simulateQ_query_eq' {ι : Type} {spec : OracleSpec ι} {M : Type → Type}
    [Monad M] [LawfulMonad M] (impl : QueryImpl spec M) (q : spec.Domain) :
    simulateQ impl (query (spec := spec) q) = impl q := by
  change simulateQ impl (liftM (OracleSpec.query q)) = impl q; simp

@[expose] def AuthSigDdhDomShort (B_msg B_pt B_ct : Nat) :
    (g : pqAuthSigAndDdhIface.Tag) → (pqAuthSigAndDdhIface.dom g).denote → Prop
  | .inl t, x => AuthDomShort B_msg B_pt B_ct t x
  | .inr _, _ => True

@[expose] def AuthMkDomShort (B_msg B_pt B_ct : Nat) :
    (g : pqPrfMkIface.Tag) → (pqPrfMkIface.dom g).denote → Prop
  | .inl t, x => AuthDomShort B_msg B_pt B_ct t x
  | .inr _, _ => True

@[expose] def AuthHmDomShort (B_msg B_pt B_ct : Nat) :
    (g : pqPrfHmacIface.Tag) → (pqPrfHmacIface.dom g).denote → Prop
  | .inl t, x => AuthDomShort B_msg B_pt B_ct t x
  | .inr _, _ => True

/-- Structure-wrapped 1-stage `GuardedQueriesWithin` along `wireRedR (reSampR f Rd)`. -/
structure CanonDom1 {ιG ιT : Type} {G : OracleSpec.{0, 0} ιG} {T : OracleSpec.{0, 0} ιT}
    {I : Iface pqAtomicSig T} (f : SampFn I) (Ans : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote) : Prop where
  out : GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0
    (wireRedR (reSampR f Rd) (fun _ => oa) x)

/-- Canonicalized `Auth` kernel simulation bundle (`tightWidths`, `nativeAnsA nAns`). -/
structure AuthCanonKernelSim (S : Setup) (b : QueryBudget) (w n nAns B_msg B_pt B_ct : ℕ)
    (hw : 0 < w) (R : AuthReds) (A : BoundedAdv (AuthAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b)))
        (sigWire (authGame S)) R.sig w b.q_total A.1.run pk
  sig_dom :
    ∀ pk : Bytes, SigInHonest pk →
      CanonDom1 (pqBaseSampFn w hw) (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthPrimAnsBridge.nativeAnsA nAns) (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk)
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b)))
        (gdhWire (authGame S)) R.gdh w b.q_total A.1.run (U, V)
  gdh_dom :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      CanonDom1 (pqBaseSampFn w hw) (pqAuthSigDdhAnsBridge.nativeAnsA nAns)
        (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V)
  ck_kernel :
    ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        (pqAuthPrimAnsBridge.nativeAnsA nAns)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
        (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c)
  ck_dom :
    ∀ a c : Bytes, CkInHonest (a, c) →
      CanonDom1 (pqBaseSampFn w hw) (pqAuthPrimAnsBridge.nativeAnsA nAns)
        (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a, c)
  mk_kernel :
    KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w hw)
      (pqPrfMkAnsBridge.nativeAnsA nAns)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S)) R.msgk w b.q_total A.1.run ()
  mk_dom :
    CanonDom1 (pqBaseSampFn w hw) (pqPrfMkAnsBridge.nativeAnsA nAns)
      (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run ()
  cpa_kernel :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
      (pqAuthPrimAnsBridge.nativeAnsA nAns) (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ()
  int_kernel :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw)
      (pqPrfHmacAnsBridge.nativeAnsA nAns)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ()
  int_dom :
    CanonDom1 (pqBaseSampFn w hw) (pqPrfHmacAnsBridge.nativeAnsA nAns)
      (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ()

theorem authPrim_capChalS_of {k : ℕ} {P : Primitives} {B_msg B_pt B_ct : ℕ}
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hDef : ∀ g x, AuthDomShort B_msg B_pt B_ct g x →
      AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))))
    (hImp : ∀ g x u, AuthDomShort B_msg B_pt B_ct g x →
      u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x)) →
      AnsPrim g x (pqAuthPrimIface.dec g x u))
    (ps : Fin k → ℕ ⊕ PrimQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault PrimBaseSpec)
      (liftImplS (primBaseImpl P)) ∘ₛ wireBridge pqAuthPrimIface)
      (fun g x y => AuthDomShort B_msg B_pt B_ct g x → AnsPrim g x y) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (liftImplS (primBaseImpl P)) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial) hDef (fun g x s _ p hp hx => ?_)
  dsimp only [liftImplS, Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl] at hp
  rw [StateT.run_lift] at hp
  obtain ⟨u, hu, rfl⟩ := by simpa [map_eq_bind_pure_comp] using hp
  exact hImp g x u hx hu

theorem runEqD_wire_canon1 {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW} {T : OracleSpec.{0, 0} ιT}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) {br : TargetWireBridge W T}
    (hB : WireCompat B br) (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (RdC Rd0 : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote) (hw_br : wire.bridge = br)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f Ans RdC wire R w qFuel oa x)
    (hQW : CanonDom1 f Ans Q RdC oa x)
    (hEv : (reSampR f RdC).eval (fun _ => oa) x = (reSampR f Rd0).eval (fun _ => oa) x) :
    RunEqD
      (fun _ chal s =>
        CoinUnif (fun m => (reSampI I f).fwdU m) chal ∧
          ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI I f))
            (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      (Rd0.eval (fun _ => oa) x) := by
  have hWire : RunEqD
      (fun _ chal s =>
        CoinUnif (fun m => (reSampI I f).fwdU m) chal ∧
          ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI I f))
            (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR f RdC).eval (fun _ => oa) x) :=
    runEqD_wire_of_kernelSim1_q B hB f Ans Q RdC wire hw_br R w qFuel oa x hSim hQW.out
      (fun _ _ _ hg => hg.2)
  rw [hEv] at hWire
  exact hWire.trans (runEqD_reSampR f hf Rd0 oa x (fun _ _ _ hg => hg.1))

/-- Tight `w = 1` per-tag `wordCodec 1` bit cap on `AuthPTag`. -/
@[expose] def auBg1 (nAns : ℕ) : AuthPTag → ℕ
  | .inr (.spqrInitSend _ _) | .inr (.spqrInitRecv _ _)
  | .inr (.aeadEnc _ _ _) | .inr (.aeadDec _ _ _) => nAns
  | t => authBg 1 (2 ^ 17) t

private theorem authBg_2pow17_le_auBg1 {nAns : ℕ} (h17 : 2 ^ 17 ≤ nAns) (t : AuthPTag) :
    authBg 1 (2 ^ 17) t ≤ auBg1 nAns t := by
  rcases t with t0 | t0 <;> cases t0 <;> first | exact le_rfl | (dsimp only [auBg1, authBg]; bound_solve)

private theorem authPrim_auBg1_primVal {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {nAns B_msg B_st B_pt B_ct : ℕ} (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (hx : AuthDomShort B_msg B_pt B_ct g x) :
    (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1)
      (pqAuthPrimIface.dec g x (primVal P (AuthPTag.enc g x)))).length ≤ auBg1 nAns g := by
  have h12 : 12 * 1 ≤ 2 ^ 17 := by decide
  have h16 : 2 ^ 16 ≤ 2 ^ 17 := by decide
  rcases g with t | t
  · exact authBg_primVal_inl hP Nat.one_pos h12 h16 t x
  · cases t with
    | rootCreateChain => exact authBg_rootCreateChain hP Nat.one_pos h12 h16 x
    | chainKdfSeed => exact authBg_chainKdfSeed hP Nat.one_pos h12 h16 x
    | chainKdfNext => exact authBg_chainKdfNext hP Nat.one_pos h12 h16 x
    | deriveMsgKeys s => exact authBg_deriveMsgKeys hP Nat.one_pos h12 h16 s x
    | spqrInitSend p c =>
      exact authBg_spqrInitSend_of hP Nat.one_pos p c x B_st B_msg (by bound_solve)
        (fun stA salt? pqMsg hs => hSpqr.1 x.1 x.2 stA salt? pqMsg hx.1 hx.2 hs)
    | spqrInitRecv p c =>
      exact authBg_spqrInitRecv_of hP Nat.one_pos p c x B_st (by bound_solve)
        (fun stB salt? hr => hSpqr.2 x.1 x.2 stB salt? hx.1 hx.2 hr)
    | aeadEnc a m c => exact authBg_aeadEnc_of hP Nat.one_pos a m c x B_pt hx (by bound_solve)
    | aeadDec a c m => exact authBg_aeadDec_of hP Nat.one_pos a c m x B_ct hx (by bound_solve)

/-- Per-tag `AnsPred`-parameterized `Auth` kernel simulation bundle. -/
structure AuthCanonKernelSimAns (S : Setup) (b : QueryBudget) (w n B_msg B_pt B_ct : ℕ)
    (hw : 0 < w) (AnsPrim : AnsPred pqAuthPrimIface) (AnsSigDdh : AnsPred pqAuthSigAndDdhIface)
    (AnsMk : AnsPred pqPrfMkIface) (AnsHm : AnsPred pqPrfHmacIface)
    (R : AuthReds) (A : BoundedAdv (AuthAdversary S) b) : Prop where
  sig_kernel :
    ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) AnsSigDdh
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b)))
        (sigWire (authGame S)) R.sig w b.q_total A.1.run pk
  sig_dom :
    ∀ pk : Bytes, SigInHonest pk →
      CanonDom1 (pqBaseSampFn w hw) AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk
  shcr_kernel :
    ∀ (pk sk : Bytes), ShcrIn₁Honest (pk, sk) → ∀ (P : Primitives), CryptoWellFormedPrimitivesδ P →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) R.shcr w b.q_total A.1.run (pk, sk)
  gdh_kernel :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) AnsSigDdh
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b)))
        (gdhWire (authGame S)) R.gdh w b.q_total A.1.run (U, V)
  gdh_dom :
    ∀ U V : Bytes, GdhInHonest (U, V) →
      CanonDom1 (pqBaseSampFn w hw) AnsSigDdh (AuthSigDdhDomShort B_msg B_pt B_ct)
        (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b))) A.1.run (U, V)
  ck_kernel :
    ∀ a c : Bytes, CkInHonest (a, c) →
      KernelSim1 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
        (ckWire (authGame S)) R.ck w b.q_total A.1.run (a, c)
  ck_dom :
    ∀ a c : Bytes, CkInHonest (a, c) →
      CanonDom1 (pqBaseSampFn w hw) AnsPrim (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b))) A.1.run (a, c)
  mk_kernel :
    KernelSim1 (pqPrfMkWireSecW tightWidths) (pqBaseSampFn w hw) AnsMk
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
      (mkWire (authGame S)) R.msgk w b.q_total A.1.run ()
  mk_dom :
    CanonDom1 (pqBaseSampFn w hw) AnsMk (AuthMkDomShort B_msg B_pt B_ct)
      (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b)) A.1.run ()
  cpa_kernel :
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw) AnsPrim
      (AuthDomShort B_msg B_pt B_ct)
      (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
      (fun c? => ((cpaWire (authGame S)).cIn₂.encode c?).length ≤ authNIO n)
      (cpaWire (authGame S)) R.cpa w b.q_total A.1.run ()
  int_kernel :
    KernelSim1 (pqPrfHmacWireSecW tightWidths) (pqBaseSampFn w hw) AnsHm
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
      (intWire (authGame S)) R.int w b.q_total A.1.run ()
  int_dom :
    CanonDom1 (pqBaseSampFn w hw) AnsHm (AuthHmDomShort B_msg B_pt B_ct)
      (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b)) A.1.run ()

theorem authAns_primDef {nAns B_msg B_pt B_ct : ℕ} (h17 : 2 ^ 17 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (_ : AuthDomShort B_msg B_pt B_ct g x) :
    AnsPrim g x (pqAuthPrimIface.dec g x (capDefault PrimBaseSpec (pqAuthPrimIface.enc g x))) :=
  hPrim g x _ (le_trans (authBg_default Nat.one_pos (by decide) (by decide) g x)
    (authBg_2pow17_le_auBg1 h17 g))

theorem authAns_primImp {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    {nAns B_msg B_st B_pt B_ct : ℕ} (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (_h17 : 2 ^ 17 ≤ nAns) (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
    (u : PrimBaseSpec.Range (pqAuthPrimIface.enc g x))
    (hx : AuthDomShort B_msg B_pt B_ct g x)
    (hu : u ∈ support (primBaseImpl P (pqAuthPrimIface.enc g x))) :
    AnsPrim g x (pqAuthPrimIface.dec g x u) := by
  have heq : primBaseImpl P (pqAuthPrimIface.enc g x) = pure (primVal P (AuthPTag.enc g x)) :=
    primImpl_eq_pure P _
  rw [heq, support_pure, Set.mem_singleton_iff] at hu; subst hu
  exact hPrim g x _ (authPrim_auBg1_primVal hP hSpqr hB_spqr hB_pt hB_ct g x hx)

private theorem authChalS_capChalS_of {k : ℕ} {P : Primitives} {B_msg B_pt B_ct : ℕ}
    {C : _root_.SignalPqxdh.Costed.ChallengerOracle} {σ : Type}
    (d : ∀ i, (PrimBaseSpec + C.spec).Range i)
    (chal : QueryImpl (PrimBaseSpec + C.spec) (StateT σ ProbComp))
    (InvS : σ → Prop)
    (hPres : ∀ q s, InvS s → ∀ p ∈ support ((chal q).run s), InvS p.2)
    (hPrimEq : ∀ t x s, (chal ((_root_.SignalPqxdh.Costed.pqAuthChalIface C).enc (.inl t) x)).run s =
      pure (primVal P (AuthPTag.enc t x), s))
    {Ans : AnsPred (_root_.SignalPqxdh.Costed.pqAuthChalIface C)}
    (hDef : ∀ g x, Ans g x ((_root_.SignalPqxdh.Costed.pqAuthChalIface C).dec g x
      (d ((_root_.SignalPqxdh.Costed.pqAuthChalIface C).enc g x))))
    (hPrim : ∀ t x, AuthDomShort B_msg B_pt B_ct t x →
      Ans (.inl t) x (pqAuthPrimIface.dec t x (primVal P (AuthPTag.enc t x))))
    (hInr : ∀ c x s, InvS s → ∀ p,
      p ∈ support ((chal ((_root_.SignalPqxdh.Costed.pqAuthChalIface C).enc (.inr c) x)).run s) →
      Ans (.inr c) x ((_root_.SignalPqxdh.Costed.pqAuthChalIface C).dec (.inr c) x p.1))
    {Q : ∀ g : (_root_.SignalPqxdh.Costed.pqAuthChalIface C).Tag,
      ((_root_.SignalPqxdh.Costed.pqAuthChalIface C).dom g).denote → Prop}
    (hQ : ∀ t x, Q (.inl t) x → AuthDomShort B_msg B_pt B_ct t x)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ C.ι → Bool) :
    AnswersInSInv (capChalS ps d chal ∘ₛ
      wireBridge (_root_.SignalPqxdh.Costed.pqAuthChalIface C))
      (fun g x y => Q g x → Ans g x y) (fun bs => InvS bs.2) := by
  refine answersInSInv_capChalS ps d chal _ InvS hPres (fun g x _ => hDef g x)
    (fun g x s hs p hp hx => ?_)
  rcases g with t | c
  · rw [hPrimEq t x s, support_pure, Set.mem_singleton_iff] at hp; subst hp
    exact hPrim t x (hQ t x hx)
  · exact hInr c x s hs p hp

theorem authAns_sigReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sk : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    (hSigDdh : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      AnsSigDdh g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P isValidDhTriple sk) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y) (fun _ => True) :=
  authChalS_capChalS_of (C := _root_.SignalPqxdh.Costed.sigAndDdhOracle)
    (capDefault (PrimBaseSpec + sigAndDdhSpec)) (sigReal P isValidDhTriple sk)
    (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun t x s => by
      change (StateT.lift (SignalPqxdh.primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind])
    (fun g x => hSigDdh g x _ (by
      have hd := authSigDdhBg_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _ <;> [exact le_trans hd (authBg_2pow17_le_auBg1 h17 t); exact hd]))
    (fun t x hx => hSigDdh (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr hB_spqr hB_pt hB_ct t x hx))
    (fun c x s _ p hp => hSigDdh (.inr c) x _
      (authSigDdhBg_sigReal_inr hP isValidDhTriple sk Nat.one_pos (by decide) (by decide) c x s p hp))
    (fun _ _ h => h) ps

theorem authAns_gdhReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (sc : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsSigDdh : AnsPred pqAuthSigAndDdhIface}
    (hSigDdh : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      AnsSigDdh g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ (SigQuery ⊕ DdhQuery) → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (liftImplS (gdhReal P isValidDhTriple sc)) ∘ₛ wireBridge pqAuthSigAndDdhIface)
      (fun g x y => AuthSigDdhDomShort B_msg B_pt B_ct g x → AnsSigDdh g x y) (fun _ => True) := by
  refine answersInSInv_capChalS ps _ (liftImplS (gdhReal P isValidDhTriple sc)) _ (fun _ => True)
    (fun _ _ _ _ _ => trivial)
    (fun g x _ => hSigDdh g x _ (by
      have hd := authSigDdhBg_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _ <;> [exact le_trans hd (authBg_2pow17_le_auBg1 h17 t); exact hd]))
    (fun g x s _ p hp hx => ?_)
  dsimp only [liftImplS, Computational.Proofs.WordRAM.Compile.ReSampDist.liftImpl] at hp
  rw [StateT.run_lift] at hp
  obtain ⟨u, hu, rfl⟩ := by simpa [map_eq_bind_pure_comp] using hp
  change u ∈ support (gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc g x)) at hu
  rcases g with t | c
  · have heq : gdhReal P isValidDhTriple sc (pqAuthSigAndDdhIface.enc (.inl t) x) =
        pure (primVal P (AuthPTag.enc t x)) := primImpl_eq_pure P _
    rw [heq, support_pure, Set.mem_singleton_iff] at hu; subst hu
    exact hSigDdh (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr hB_spqr hB_pt hB_ct t x hx)
  · exact hSigDdh (.inr c) x _
      (authSigDdhBg_gdhReal_inr hP isValidDhTriple sc Nat.one_pos (by decide) (by decide) c x u hu)

theorem authAns_mkReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (c : Bool) (mkSeed : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsMk : AnsPred pqPrfMkIface}
    (hMk : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfMkIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr s => authChalBg 1 (2 ^ 17) (.inr s)) →
      AnsMk g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfMsgKeysQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfMsgKeysSpec))
      (mkReal P c mkSeed) ∘ₛ wireBridge pqPrfMkIface)
      (fun g x y => AuthMkDomShort B_msg B_pt B_ct g x → AnsMk g x y)
      (fun bs => MkCacheShort bs.2) :=
  authChalS_capChalS_of (C := _root_.SignalPqxdh.Costed.msgKeyPrfOracle)
    (capDefault (PrimBaseSpec + prfMsgKeysSpec)) (mkReal P c mkSeed) MkCacheShort
    (mkReal_preserves_short P c mkSeed)
    (fun t x s => by
      change (StateT.lift (SignalPqxdh.primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind])
    (fun g x => hMk g x _ (by
      have hd := authChalBg_mk_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _ <;> [exact le_trans hd (authBg_2pow17_le_auBg1 h17 t); exact hd]))
    (fun t x hx => hMk (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr hB_spqr hB_pt hB_ct t x hx))
    (fun sTag x s hs p hp => hMk (.inr sTag) x _
      (authChalBg_mkReal_inr hP c mkSeed Nat.one_pos (by decide) (by decide) sTag x s hs p hp))
    (fun _ _ h => h) ps

theorem authAns_intReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {nAns B_msg B_st B_pt B_ct : ℕ}
    (hSpqr : SpqrOutBounded2 P B_msg B_st) (c : Bool) (key : Bytes) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsHm : AnsPred pqPrfHmacIface}
    (hHm : ∀ g x y,
      (@BitCodec.encode _ ((pqPrfHmacIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 nAns t | .inr m => authChalBg 1 (2 ^ 17) (.inr m)) →
      AnsHm g x y)
    (ps : Fin k → (ℕ ⊕ PrimQuery) ⊕ PrfHmacQuery → Bool) :
    AnswersInSInv (capChalS ps (capDefault (PrimBaseSpec + prfHmacSpec))
      (intReal P c key) ∘ₛ wireBridge pqPrfHmacIface)
      (fun g x y => AuthHmDomShort B_msg B_pt B_ct g x → AnsHm g x y)
      (fun bs => IntCacheShort bs.2) :=
  authChalS_capChalS_of (C := _root_.SignalPqxdh.Costed.hmacPrfOracle)
    (capDefault (PrimBaseSpec + prfHmacSpec)) (intReal P c key) IntCacheShort
    (intReal_preserves_short P c key)
    (fun t x s => by
      change (StateT.lift (SignalPqxdh.primImpl P (AuthPTag.enc t x))).run s = _
      rw [primImpl_eq_pure, StateT.run_lift, pure_bind])
    (fun g x => hHm g x _ (by
      have hd := authChalBg_hm_default Nat.one_pos (by decide : 12 * 1 ≤ 2 ^ 17) (by decide) g x
      rcases g with t | _ <;> [exact le_trans hd (authBg_2pow17_le_auBg1 h17 t); exact hd]))
    (fun t x hx => hHm (.inl t) x _ (authPrim_auBg1_primVal hP hSpqr hB_spqr hB_pt hB_ct t x hx))
    (fun mTag x s hs p hp => hHm (.inr mTag) x _
      (authChalBg_intReal_inr P c key Nat.one_pos (by decide) (by decide) mTag x s hs p hp))
    (fun _ _ h => h) ps

theorem authAns_sig_adv_eq {S : Setup} {b : QueryBudget} {w : ℕ}
    {GoodSig : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    {Rsig : OracleRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSigWS : ∀ pk : Bytes, SigInHonest pk →
      RunEqD GoodSig
        (Rsig.eval w RAMMacros.none (sigWire (authGame S)) (fun _ => A.1.run) pk b.q_total)
        ((a1s2KindProgH S b).eval (fun _ => A.1.run) pk))
    (hSigG : ∀ sk : Bytes,
      GoodSig ((Fin 3 → ℕ) × List Bytes)
        (capChalS ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
          (capDefault (PrimBaseSpec + sigAndDdhSpec)) (sigReal P P.isValidDhTriple sk))
        (![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b], [])) :
    GapSigEufCma P P.isValidDhTriple
        (_root_.SignalPqxdh.Security.RAM.sigAdvOf w Rsig (authGame S) A.1.run b.q_total
          (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)) =
      GapSigEufCma P P.isValidDhTriple ((auth1KeyKindDslFamily S).R.eval.sig b A) := by
  let Gs : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun σ impl s =>
    ∃ sk, HEq σ (List Bytes) ∧ HEq impl (sigReal P P.isValidDhTriple sk) ∧ HEq s ([] : List Bytes)
  refine gapSigEufCma_eq_of_runEqD_base (Good := Gs) P hP _ _ _ (fun pk hpk => ?_)
    (fun sk => ⟨sk, .rfl, .rfl, .rfl⟩)
  have hpkLen : pk.length ≤ 32 := by
    obtain ⟨sk0, hsk0⟩ := hpk; exact hsk0 ▸ (hP.x25519Base_len sk0).le
  obtain ⟨hSigCap, hDdhCap⟩ := a1s2KindProgH_sig_ddh_caps P S b A hP pk hpk
  change RunEqD Gs
    (capQ₀ ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
      ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
      (Rsig.eval w RAMMacros.none (sigWire (authGame S)) (fun _ => A.1.run) pk b.q_total))
    ((a1s2KindProg S b).eval (fun _ => A.1.run) pk)
  rw [capQ₀_eq_capQ]
  refine runEqD_capQ_primElim P ![isSigChalQuery, isDdhChalQuery, isPrimQuery]
    ![2 * min S.N_spk_tot S.N_recv, authGdhQueryBudget S b, gdhPrimQueryBudget S b]
    (capDefault (PrimBaseSpec + sigAndDdhSpec)) (hSigWS pk hpkLen) ?_ ?_ Link.sigCap_split ?_ ?_ ?_
  · rintro σ impl s ⟨sk, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs; exact hSigG sk
  · rintro σ impl s ⟨sk, hσ, himpl, hs⟩; cases hσ; cases himpl; cases hs
    exact implS_prim_liftTarget_add P _
  · intro j hj; fin_cases j
    · rcases hj (.inr (.inl (.sign []))) rfl with ⟨_, h⟩; cases h
    · rcases hj (.inr (.inr ([], [], []))) rfl with ⟨_, h⟩; cases h
    · exact (authSigGdhHPrimCap_proved S b A).sig_prim pk
  · intro j hj; fin_cases j
    · exact hSigCap
    · exact hDdhCap
    · exfalso; exact Bool.noConfusion (hj (.x25519Base []))
  · refine runEqD_of_authCoinDropRel_primElimL P
      (fun σ impl s ⟨sk, hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact absorb_primBaseImpl_liftTarget_add P _)
      (fun σ impl s ⟨sk, hσ, himpl, hs⟩ => by
        cases hσ; cases himpl; cases hs; exact coinUnif_sigReal P P.isValidDhTriple sk)
      (a1s2KindProgH_elim S b P hP (fun _ => A.1.run) pk hpk)

theorem authAns_shcr_adv_eq {S : Setup} {b : QueryBudget}
    {w nAns B_msg B_st B_pt B_ct : ℕ} (hw : 0 < w) (h17 : 2 ^ 17 ≤ nAns)
    (hB_spqr : 9 * (B_st + B_msg) + 296 ≤ nAns)
    (hB_pt : 9 * (B_pt + 24) + 2 ≤ nAns) (hB_ct : 9 * B_ct + 3 ≤ nAns)
    {AnsPrim : AnsPred pqAuthPrimIface}
    (hPrim : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthPrimIface.cod g).wordCodec 1) y).length ≤ auBg1 nAns g →
      AnsPrim g x y)
    {Rshcr : TwoStageRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded2 P B_msg B_st)
    (hSim : ∀ pk sk, ShcrIn₁Honest (pk, sk) →
      KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw)
        AnsPrim (AuthDomShort B_msg B_pt B_ct)
        (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b))) (shcrYOK P)
        (shcrWire (authGame S)) Rshcr w b.q_total A.1.run (pk, sk)) :
    KemShCr P (_root_.SignalPqxdh.Security.RAM.shcrAdvOf w Rshcr (authGame S) A.1.run b.q_total
        (primQueryBudget S b)) =
      KemShCr P ((auth1KeyKindDslFamily S).R.eval.shcr b A) := by
  let Gp : ImplClass PrimBaseSpec := fun σ impl s =>
    HEq σ Unit ∧ HEq impl (liftImplS (primBaseImpl P)) ∧ HEq s ()
  refine kemShCr_eq_of_runEqD2 (Good₂ := Gp) P hP _ _ (fun pk sk hkp => ?_) ⟨.rfl, .rfl, .rfl⟩
  let fp : SampFn pqAuthPrimIface := pqBaseSampFn w hw
  let Rd0 := clampIn2 (shcrAuth1KeyKindProgH S b)
  let RdC := canonAuthPrimR2 tightWidths Rd0
  have hDef := authAns_primDef (B_msg := B_msg) (B_pt := B_pt) (B_ct := B_ct) h17 hPrim
  have hImp := authAns_primImp hP hSpqr h17 hB_spqr hB_pt hB_ct hPrim
  obtain ⟨hY₁, hY₂⟩ := reSampR2_authPrim_primBounded (q := b.q_total)
    (q_prim := primQueryBudget S b) fp RdC
    ((CanonComp.canonAuthPrimR2_totalQueries tightWidths (fun _ => rfl) Rd0 b.q_total).le.trans
      ((totalQueries_clampIn2 _ _ _ _).le.trans (shcrAuth1KeyKindProgH_q_prim S b)))
  have hStage := runEqD2_wire_of_kernelSim2Q (Good₁ := fun impl => impl = primBaseImpl P)
    (Good₂ := Gp) (pqAuthPrimWireSecW tightWidths) (pqAuthPrimW_bridgeCompat tightWidths) fp
    AnsPrim (AuthDomShort B_msg B_pt B_ct) RdC (shcrYOK P) (shcrWire (authGame S)) rfl rfl Rshcr w
    b.q_total A.1.run (pk, sk) (hSim pk sk hkp)
    ![isPrimQuery₀] ![primQueryBudget S b] ![primQueryBudget S b] (capDefault PrimBaseSpec)
    hDef (fun impl himpl g x' u hx hu => by subst himpl; exact hImp g x' u hx hu)
    (fun σ impl₂ s ⟨hσ, himpl, hs⟩ => by
      cases hσ; cases himpl; cases hs
      exact ⟨fun _ => True, authPrim_capChalS_of hDef hImp _, trivial⟩)
    (fun j => by fin_cases j; exact hY₁ _ _) (fun m y _ j => by fin_cases j; exact hY₂ m y)
  have hCanon2 := reSampR2_canonAuthPrimR2_runEqD2 (Good₁ := fun impl => impl = primBaseImpl P)
    (Good₂ := Gp) (YOK := shcrYOK P) tightWidths fp Rd0
    (redQueriesIn2_clampIn2 _ _ (shcrAH_inRange S b)) (fun _ => A.1.run) (pk, sk) b.q_total
    b.q_total false
  have hSamp2 := runEqD2_reSampR2 (Good₁ := fun impl => impl = primBaseImpl P) (Good₂ := Gp)
    (YOK := shcrYOK P) fp (pqBaseSampFn_deq w hw)
    (fun impl himpl m => by subst himpl; dsimp only; rw [simulateQ_query_eq', primBaseImpl_inl])
    (fun σ impl s ⟨hσ, himpl, hs⟩ => by cases hσ; cases himpl; cases hs; exact coinUnif_primBaseImpl P)
    Rd0 (fun _ => A.1.run) (pk, sk) b.q_total b.q_total false
  have hClamp2 := runEqD2_clampIn2 (Good₁ := fun impl => impl = primBaseImpl P) (Good₂ := Gp)
    (fun _ hy => clampFixedBounded_of_shcrYOK hP hy) (shcrAuth1KeyKindProgH S b)
    (fun _ => A.1.run) (clampFixedBounded_shcr1 (ps := (pk, sk)) hkp) b.q_total b.q_total false
  have hElim2 : RunEqD2 (fun impl => impl = primBaseImpl P) Gp (shcrYOK P)
      ((shcrAuth1KeyKindProgH S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrAuth1KeyKindProgH S b).eval2 m y b.q_total false)
      ((shcrAuth1KeyKindProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false)
      (fun m y => (shcrAuth1KeyKindProg S b).eval2 m y b.q_total false) := by
    intro impl himpl β Φ hΦ; subst himpl
    have h1 : simulateQ (primBaseImpl P)
        ((shcrAuth1KeyKindProgH S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false) =
      simulateQ (primBaseImpl P)
        ((shcrAuth1KeyKindProg S b).eval1 (fun _ => A.1.run) (pk, sk) b.q_total false) :=
      ((simulateQ_simulateQ_of_absorb (primElim0 P) (primBaseImpl P)
          (absorb_primBaseImpl P) _).symm.trans
        (congrArg (simulateQ (primBaseImpl P))
          (shcrAuth1KeyKindProgH_eval1_elim S b P (fun _ => A.1.run) (pk, sk)
            b.q_total false))).trans
        (simulateQ_simulateQ_of_absorb (primElim0 P) (primBaseImpl P) (absorb_primBaseImpl P) _)
    rw [h1]
    refine EvalDistEq.bind_right _ fun cm => hΦ cm.1 _ _ fun y _ => ?_
    exact runEqD_of_primElim0 P
      (fun σ impl₂ s ⟨hσ, himpl₂, hs⟩ t => by
        cases hσ; cases himpl₂; cases hs; exact absorb_liftImpl_primBaseImpl' P t)
      (shcrAuth1KeyKindProgH_eval2_elim S b P (pk, sk) cm.2 y b.q_total false)
  exact (((hStage.trans hCanon2).trans hSamp2).trans hClamp2).trans hElim2

end ReadyLinks

end Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
