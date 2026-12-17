/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt -- proof-setup: allow-public-import
public import Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
import Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32
import Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Compile.PqMFTightLink
import Computational.Proofs.WordRAM.Compile.PqMFTightReloc
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# Tight `2 ^ 27` Hybrid `KemShCr` Native Linker (`ClampResp`)

Untrusted, proof-side only (`std3` axioms only, `0 sorry`). Builds on `ClampRespBase`
(§§1–3) to close §§4–7: worst-case halting and honest response fit at
`ansA := hybridShcrAnsBudget S`, total `primQueryBudget S b` query cap (`clampShcr_hQCap`),
direct `CoupPure` honest `KemShCr` advantage equality (`clampShcr_kemShCr_eq`), and the
tight `2 ^ 27` hybrid `shcr` native linker (`hybrid_shcr_link_tight`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampResp

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec Fits GameAdvRAMWithinBudget
  RAMCfg RAMMacros RAMProgram RAMSnapshot RAMStep RAMTransducerMid
  RAMWidthOK ShortAnsAt TwoStageRAMTransducer eqOnAnsAt evalRAMPhase
  ramInstrPreCost ramKindIO ramLoad ramProgramBits ramRunPhase ramRunWithin ramStep
  ramStepWithin restrictAnsAt runRAMHandleLoop runRAMStage1Loop specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor)
open _root_.ReductionDsl (Comp Env Iface Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open _root_.SignalPqxdh (BoundedAdv Bytes CryptoWellFormedPrimitivesδ KemShCr KemShCrAdv
  KeyIndAdversary KeyIndQuery KeyIndResponse Primitives QueryBudget Setup
  keyIndSpec primBaseImpl primImpl primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (PB)
open _root_.SignalPqxdh.Security (authPrimIfacePrimQueryWeight keyIndKindCounts keyIndQueryKind
  primIfacePrimQueryWeight samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (keyIndGame shcrAdvOf shcrWire)
open _root_.SignalPqxdh.Security.Abstract (KemShCrNativeRAMWithin SpqrOutBounded
  pqxdhAddrBudget pqxdhDescH pqxdhTimeH ramWireMin)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiHonAt (hybridShcrAnsBudget
  hybridShcrAnsBudget_le_n two_le_hybridShcrAnsBudget)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CanonKiShcrHon32 (KiPauseHon32 KiStHon32
  kiShcr_honestStep32_at)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampRespBase (ClampPostRel HasDesPrologue SnapAgree
  castProg_field_eq clampPhase clampPhase_agree_coup_query clampPhase_agree_coup_resume
  clampShcrTransducer clampShcr_rawStats2 coupPure_refl_mem encode_keyIndNoneResp
  kiShcr_arm2T_hasDesPrologue mkPrimLink2Params_desc_le_tight_local
  plainPhase_agree_coup pqCanonTSplit_shift_le_ramTimeSplit pqCanonTUnif_shift_le_ramTime
  ramWidthOK_mul_lt_local snapAgree_refl stepFuel_add_40 support_simulateQ_nonempty)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Link2At (RAMStage1ChainHaltsByKindAt
  RAMStage1ChainHonestRespAt RAMStage1LoopHaltsByKindAt RAMStage1LoopHonestRespAt
  RAMStage2PostLoopHaltsByKindAt RAMStage2PostLoopHonestRespAt shcrAdvOf_eq_uncapped
  shcrUncapped shcr_exec_thm_at shcr_in1_honest_and_len shcr_in2_honest_and_len)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ shcrKindStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndShcrKHProgRefine
  (shcrKeyInd1KeyKindAtomicProgH_q_prim)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (primImpl_shortAnsAt)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin PhaseOKG
  gsupp_bind_elim wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqMFTightReloc (RawStats2)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_keyIndQuery)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkIntRes (guardedQueriesWithin_mono
  phaseOKG_where_halts_and_sub_guarded)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2
  canonAuthPrimR2_totalQueries tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (shcrKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT (canonKeyIndHeadlineRedsT
  canonKeyIndHeadlineRedsT_of_ge64 canonKeyIndHeadlineRedsT_shcr_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqPrimToAuthR2_totalQueries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (ramPhaseHaltsAt_wireIso
  shortAnsAt_wireIso_iff touched_card_le_of_lt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2 totalQueries_clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere
  supportHonest_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (keyIndNIO_ge_n ki_shcr_fuels_ok)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndHeadlineReds canonKeyIndHeadlineReds_of_ge64 canonKeyIndSplitNums canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace shcrIn₁_fit shcrIn₂_fit)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrHeadline (kiShcrQC_closed)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag
  compQFit_of_queriesIn kiShcr_honestAns_to_nativeAnsA kiShcr_hw0 kiShcr_shortAns_to_nativeAnsA
  queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose (KiShcrWidthHyps
  gsupp_canonKiPrim_subset)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResFinal (KiHonPull kiShcr_queries_at
  kiShcr_strongPhasesQ_at kiShcr_touched_at)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (isQueryBoundP_query_one
  isQueryBoundP_query_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (KeyIndBudgetClamped
  keyIndAdvOK_clampBudget pqCanonQFix pqCanonQKind pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of keyIndAnsCap
  keyIndPqMFRedsOf)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
  (canonSpace_lt_two_pow_w_of_ramWidthOK wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded KeyIndAdvOK
  PrimAnsHonest RAMPhaseHaltsAt RAMStage2DoneHaltsByKind ShcrIn₁Honest ShcrIn₂Honest UnboundedSide
  isGameKind keyIndBoundedAdv_advGameBounded keyIndNIO pqPrimAnsBudget
  pqxdhRAMTimeMin supportHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Link.PqxdhLink2Witness (kemShCr_eq_of_primBaseImpl_coup
  linkChooseW linkFindW mkPrimLink2Params mkShcrNat mkShcrNat_bounded p_length_lt_pow_of_bits
  pqPrimAnsBudget_eq_primAnsBudget)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure linkProg1 linkProg2)
open Computational.Proofs.WordRAM.Link.TransducerLink2Coupling (shortAnsNonemptyAt_pqPrim)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (keyIndGame_decR_encode)
open Computational.Proofs.WordRAM.Session.WireTransport (evalRAMPhase_transport)

/-! ## §4. Worst-Case Halting (`RAMStage1ChainHaltsByKindAt`) & Honest Response Fit -/

private abbrev isR {α β : Type} (q : α ⊕ β) : Prop := q.isRight = true
private abbrev snapOf {r : ℕ} (c : RAMCfg r) : RAMSnapshot r := ⟨c.data, c.touched⟩
private abbrev kiW (S : Setup) := shcrWire (keyIndGame S)
private abbrev kiAns := pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap
private abbrev kiImpl := restrictAnsAt (spec := primSpec) pqPrimAnsBudget
private abbrev kiSim (P : Primitives) {α : Type} := simulateQ (primBaseImpl P) (α := α)
private abbrev kiEval {r : ℕ} (w T : ℕ) (p : RAMProgram r) := evalRAMPhase (spec := primSpec) w RAMMacros.none p T
private abbrev kiPostLoop {S : Setup} {r : ℕ} (w : ℕ) (p : RAMProgram r) (tF : KeyIndQuery S → ℕ) :=
  runRAMHandleLoop (W_chal := primSpec) w RAMMacros.none p tF (keyIndGame S) (kiW S).cAOut
private abbrev kiPreLoop {S : Setup} {r : ℕ} (w : ℕ) (p : RAMProgram r) (tF : KeyIndQuery S → ℕ)
    (cd : RAMProgram r) (tCD : ℕ) :=
  runRAMStage1Loop (W_chal₁ := primSpec) w RAMMacros.none p tF cd tCD (keyIndGame S) (kiW S).cCh (kiW S).cAOut
private abbrev kiQ {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig}
    (c : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) : ℕ := c.queries (fun _ => 1) (fun _ => 0)
private abbrev clRd (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) := canonKiShcrHR2 S b w hw0

private abbrev clPostH (S : Setup) (R : TwoStageRAMTransducer) (w : ℕ) (qPostK : Fin 2 → ℕ) (qFin n S_mem : ℕ) :=
  RAMStage2PostLoopHaltsByKindAt (kiW S) R w RAMMacros.none 2 qPostK qFin n S_mem (hybridShcrAnsBudget S) pqPrimAnsBudget

private abbrev clLoopH (S : Setup) (R : TwoStageRAMTransducer) (w qTot qCD qRes qFin : ℕ)
    (qPreK qPostK : Fin 2 → ℕ) (n nIO S_mem : ℕ) :=
  RAMStage1LoopHaltsByKindAt (kiW S) R w RAMMacros.none 2 qTot qCD qRes qFin qPreK qPostK n nIO S_mem
    (hybridShcrAnsBudget S) pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)

private abbrev clChainH (S : Setup) (R : TwoStageRAMTransducer) (w qTot : ℕ) (rem₀ : Fin 2 → ℕ)
    (qI qCD qRes qFin : ℕ) (qPreK qPostK : Fin 2 → ℕ) (n nIO S_mem : ℕ) :=
  RAMStage1ChainHaltsByKindAt (kiW S) R w RAMMacros.none 2 qTot qTot rem₀ qI qCD qRes qFin qPreK qPostK n nIO S_mem
    (hybridShcrAnsBudget S) pqPrimAnsBudget pqPrimAnsBudget (fun _ => True)

private theorem canonSpace_add_one_lt_two_pow_w {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) :
    let capAddr := canonSpace S b b.q_ro (keyIndNIO n)
    1 < capAddr ∧ Fits w (capAddr + 1) := by
  intro capAddr
  have hrt : ∀ c : ℕ, 32000 * c + 500 * ((b.q_total + 1) * (keyIndNIO n + 1)) + 1 ≤
      _root_.MainSecurity.RAMBound.ramTime c b.q_total (keyIndNIO n) := fun c => by
    simp only [_root_.MainSecurity.RAMBound.ramTime, _root_.MainSecurity.RAMBound.ramTimeK,
      _root_.MainSecurity.RAMBound.ramQueryIOK, _root_.MainSecurity.RAMBound.ramTime0]; omega
  have hMin : min (pqCanonTUnif S b (keyIndNIO n)) (pqCanonTSplit S b b.q_ro (keyIndNIO n)) + 1 ≤
      pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) :=
    le_min (Nat.le_trans (Nat.add_le_add_right (Nat.min_le_left _ _) 1) (hrt _))
      (Nat.le_trans (Nat.add_le_add_right (Nat.min_le_right _ _) 1) (hrt _))
  have hCapLe : capAddr ≤ 2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1 := by
    dsimp only [capAddr]; unfold canonSpace; omega
  have hMulLt := ramWidthOK_mul_lt_local h.widthOK; have hw64 := h.hw64
  refine ⟨Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 _), ?_⟩
  unfold Fits
  have h2 : 2 * (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) ≤
      (2 * pqxdhRAMTimeMin S b b.q_ro (keyIndNIO n) + keyIndNIO n + 1) * (w + 1) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  omega

private theorem keyIndGame_decR_noneResp (S : Setup) (t : KeyIndQuery S) :
    [false, false] = BitCodec.encode ((keyIndGame S).decR t [false, false]) := by
  rw [← encode_keyIndNoneResp, keyIndGame_decR_encode]

private theorem clamp_decR_eq (S : Setup) (t : KeyIndQuery S) {cap : ℕ} {out' out : List Bool}
    (hPR : out = BitCodec.encode ((keyIndGame S).decR t out))
    (hLe : out.length ≤ cap → out' = out) (hGt : cap < out.length → out' = [false, false]) :
    out' = BitCodec.encode ((keyIndGame S).decR t out') := by
  by_cases h : out.length ≤ cap
  · rw [hLe h]; exact hPR
  · rw [hGt (by omega)]; exact keyIndGame_decR_noneResp S t

private theorem not_inr_mem_gsupp_wrapInl {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Ans : AnsPred I} {Γ : List (Ty pqAtomicSig)}
    {A B : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ A) (ρ : Env Γ) (y : B.denote) :
    Sum.inr y ∉ gsupp I Ans (wireEval (.bind c (.ret (.inl .v0))) ρ) := fun h => by
  obtain ⟨_, _, hu⟩ := gsupp_bind_elim h
  simp [wireEval, gsupp, OptionT.run_pure, _root_.ReductionDsl.Expr.eval] at hu

private theorem wireEval_wk1_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A B : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {R : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (A :: Γ) R) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (Computational.Proofs.SignalPqxdh.AtomicLift.compRename
        Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.wkRen1 c)
        (.cons a (.cons b ρ)) =
      wireEval c (.cons a ρ) :=
  wireEval_rename c _ _ _ (fun v => by cases v <;> rfl)

private theorem wireEval_caseSum_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {Γ : List (Ty pqAtomicSig)} {A B R : Ty pqAtomicSig}
    (e : _root_.ReductionDsl.Expr pqAtomicOps Γ (.sum A B)) (cl : Comp pqAtomicOps I (A :: Γ) R)
    (cr : Comp pqAtomicOps I (B :: Γ) R) (ρ : Env Γ) :
    wireEval (.caseSum e cl cr) ρ =
      match e.eval ρ with
      | .inl a => wireEval cl (.cons a ρ)
      | .inr b => wireEval cr (.cons b ρ) := by
  cases h : e.eval ρ <;> simp [wireEval, h]

section
attribute [local irreducible] wireEval gsupp

private theorem dispatchKeyIndQ_pause_only_init {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} {Ans : AnsPred I} (S : Setup) {A B : Ty pqAtomicSig}
    {a1 a2 a3 a4 a7 a8 a9 a10 a11 a12 a13 a14 : Comp pqAtomicOps I _ A}
    {a5 a6 : Comp pqAtomicOps I _ (.sum A B)}
    {s : shcrKindStTy.denote} {t : KeyIndQuery S} {y : B.denote}
    (hv : Sum.inr y ∈ gsupp I Ans
      (wireEval (dispatchKeyIndQ S .v1
        (.bind a1 (.ret (.inl .v0))) (.bind a2 (.ret (.inl .v0)))
        (.bind a3 (.ret (.inl .v0))) (.bind a4 (.ret (.inl .v0))) a5 a6
        (.bind a7 (.ret (.inl .v0))) (.bind a8 (.ret (.inl .v0)))
        (.bind a9 (.ret (.inl .v0))) (.bind a10 (.ret (.inl .v0)))
        (.bind a11 (.ret (.inl .v0))) (.bind a12 (.ret (.inl .v0)))
        (.bind a13 (.ret (.inl .v0))) (.bind a14 (.ret (.inl .v0))))
        (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    hybridShcrAnsBudget S t = 2 ^ 15 := by
  cases t <;> (
    dsimp only [dispatchKeyIndQ, pqKeyIndCodec, _root_.ReductionDsl.keyIndCodec,
      _root_.ReductionDsl.keyIndQenc] at hv
    simp only [wireEval_caseSum_loc, wireEval_wk1_loc] at hv
    first | rfl | exact absurd hv (not_inr_mem_gsupp_wrapInl _ _ y))

end

private theorem kiShcr_handlePre_pause_budget (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (s : (canonKiShcrHR2 S b w hw0).σ.denote) (t : KeyIndQuery S)
    {ch : Bytes} {pv : (canonKiShcrHR2 S b w hw0).π.denote} {s' : (canonKiShcrHR2 S b w hw0).σ.denote}
    (hv : Sum.inr (ch, pv, s') ∈ gsupp (kiPrJ w hw0) kiAns
      (wireEval (canonKiShcrHR2 S b w hw0).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)))) :
    hybridShcrAnsBudget S t = 2 ^ 15 := by
  have hv0 := gsupp_canonKiPrim_subset hw0 keyIndAnsCap (shcrKeyInd1KeyKindAtomicProgH S b).handlePre
    (shcrKH_toAuth_inRange S b).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) hv
  dsimp only [shcrKeyInd1KeyKindAtomicProgH,
    Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH.shcr1KeyKindHandlePreCH,
    Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKH.shcrKindHandlePreCH] at hv0
  exact dispatchKeyIndQ_pause_only_init S
    (A := .prod ((pqKeyIndCodec S).R) shcrKindStTy)
    (B := .prod (PB 1568) (.prod (Computational.Proofs.SignalPqxdh.AtomicLift.embedTy
      _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.pauseTy) shcrKindStTy)) hv0

private theorem kiShcr_queriesIn_loc (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    let Rd := clRd S b hw0
    QueriesIn (KiPrimInlTag tightWidths) Rd.init ∧ QueriesIn (KiPrimInlTag tightWidths) Rd.chDone ∧
    QueriesIn (KiPrimInlTag tightWidths) Rd.finish ∧ QueriesIn (KiPrimInlTag tightWidths) Rd.handlePre ∧
    QueriesIn (KiPrimInlTag tightWidths) Rd.resume ∧ QueriesIn (KiPrimInlTag tightWidths) Rd.handlePost :=
  let R0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  ⟨queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.init,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.chDone,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.finish,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePre,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.resume,
   queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw0) R0.handlePost⟩

section HaveILetISec

set_option linter.style.haveILetI false

private abbrev kiRunW {w : ℕ} (hw0 : 0 < w) (p : RAMProgram numRegs) (T : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p T snap bs

private abbrev shcrWireAns {w : ℕ} (hw0 : 0 < w) : AnsPred (kiPrJ w hw0) :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  fun g x y => ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y ∧ kiAns g x y

private abbrev kiPhaseOK {w : ℕ} (hw0 : 0 < w) (p : RAMProgram numRegs) (T : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty pqAtomicSig)}
    {τ : Ty pqAtomicSig} {β : Type} (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ)
    (ρ : Env Γ) (m : τ.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc kiAns p T snap bs cm ρ m Rel

private abbrev kiGQ {w : ℕ} (hw0 : 0 < w) (Q : ℕ) {Γ : List (Ty pqAtomicSig)}
    {τ : Ty pqAtomicSig} (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) (ρ : Env Γ) : Prop :=
  GuardedQueriesWithin (kiPrJ w hw0) (shcrWireAns hw0)
    (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) Q (wireEval cm ρ)

private abbrev kiTchPost {w : ℕ} (hw0 : 0 < w) (capAddr T : ℕ) (p : RAMProgram numRegs)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (PostRaw : List Bool → Prop) : Prop :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  ∀ {out c_end}, some (out, c_end) ∈ supportWhere (wireAnsPred kiAns) (kiRunW hw0 p T snap bs) →
    (∀ a ∈ c_end.touched, a < capAddr) ∧ PostRaw out

private theorem gq_of_static_loc {w : ℕ} (hw0 : 0 < w)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ) {Q : ℕ}
    (hQin : QueriesIn (KiPrimInlTag tightWidths) cm)
    (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q) : kiGQ hw0 Q cm ρ :=
  guardedQueriesWithin_mono _ _ _ _ hle
    (wireEval_queriesWithin _ _ (fun _ => 1) (fun _ => 0) cm ρ
      (compQFit_of_queriesIn _ cm hQin ρ))

private abbrev kiWImpl {w : ℕ} (hw0 : 0 < w) :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  restrictAnsAt (spec := wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ)

private theorem restrictAnsAt_wire_nonempty {w : ℕ} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
    ∀ q, (support (kiWImpl hw0 q)).Nonempty := by
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  rintro (u | gq)
  · exact ⟨⟨0, Nat.succ_pos u⟩, by simp [kiWImpl, restrictAnsAt]⟩
  · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_pqPrim ((kiPrWS w hw0).wireIso.toQ gq)
    have haW := (shortAnsAt_wireIso_iff (kiPrWS w hw0).wireIso pqPrimAnsBudget gq a).mp ha
    exact ⟨(kiPrWS w hw0).wireIso.ansBack gq a, by
      simp only [kiWImpl, restrictAnsAt, support_map, Set.mem_image]; exact ⟨⟨_, haW⟩, by simp, rfl⟩⟩

section PhaseHaltsSec

variable {w T Q capAddr S_mem : ℕ} {p : RAMProgram numRegs}
  {snap_c snap_o : RAMSnapshot numRegs} {bs : List Bool}
  {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}

/-- Unified `RAMPhaseHaltsAt primSpec` transport across any `CoupPure` simulation against shadow `snap_o`. -/
private theorem phase_halts_prim_of_coup {T' : ℕ} (hw0 : 0 < w) {p' : RAMProgram numRegs}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hOK : kiPhaseOK hw0 p T snap_o bs cm ρ m Rel) (hGQ : kiGQ hw0 Q cm ρ)
    {PostRaw : List Bool → Prop} (hTch : kiTchPost hw0 capAddr T p snap_o bs PostRaw)
    {R_run : Option (List Bool × RAMCfg numRegs) → Option (List Bool × RAMCfg numRegs) → Prop}
    (hCoup : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      (∀ o ∈ support (simulateQ (kiWImpl hw0) (kiRunW hw0 p T snap_o bs)),
        ∃ out c_o, o = some (out, c_o) ∧ ∀ a ∈ c_o.touched, a < capAddr) →
      CoupPure R_run (simulateQ (kiWImpl hw0) (kiRunW hw0 p' T' snap_c bs))
        (simulateQ (kiWImpl hw0) (kiRunW hw0 p T snap_o bs)))
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : ∀ o' o, R_run o' o →
      ∀ out c_o (v : τ.denote), o = some (out, c_o) → c_o.time ≤ T → c_o.queries ≤ Q →
        (∀ a ∈ c_o.touched, a < capAddr) → v ∈ gsupp (kiPrJ w hw0) kiAns (wireEval cm ρ) →
        Rel (out, snapOf c_o) (m v) → PostRaw out →
        ∃ out' c_c, o' = some (out', c_c) ∧ c_c.time ≤ T' ∧ c_c.queries ≤ Q ∧
          c_c.touched.card ≤ S_mem ∧ post out' (snapOf c_c)) :
    RAMPhaseHaltsAt primSpec w RAMMacros.none p' T' Q S_mem pqPrimAnsBudget post snap_c bs := by
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hRaw : ∀ o ∈ support (simulateQ (kiWImpl hw0) (kiRunW hw0 p T snap_o bs)),
      ∃ out c_o, o = some (out, c_o) ∧ c_o.time ≤ T ∧ c_o.queries ≤ Q ∧
        (∀ a ∈ c_o.touched, a < capAddr) ∧ PostRaw out ∧
        ∃ v ∈ gsupp (kiPrJ w hw0) kiAns (wireEval cm ρ), Rel (out, snapOf c_o) (m v) := fun o ho => by
    have hoW : o ∈ supportWhere (ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ))
        (kiRunW hw0 p T snap_o bs) := by rwa [← supportAnsAt_eq_supportWhere]
    obtain ⟨hoAns, out, c_o, rfl, hTm, hQ, v, -, hvG, hRel⟩ :=
      phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc kiAns
        (fun g _ => KiPrimInlTag tightWidths g) p T Q snap_o bs cm ρ m Rel hOK _ (kiShcr_shortAns_to_nativeAnsA hw0) hGQ o hoW
    obtain ⟨hTc, hPR⟩ := hTch hoAns; exact ⟨out, c_o, rfl, hTm, hQ, hTc, hPR, v, hvG, hRel⟩
  obtain ⟨J, hJ1, hJ2, hJR⟩ := hCoup fun o ho => by
    obtain ⟨out, c_o, hEq, -, -, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩
  refine ramPhaseHaltsAt_wireIso (kiPrWS w hw0).wireIso fun o' ho' => ?_
  change o' ∈ support (simulateQ (kiWImpl hw0) _) at ho'; rw [← hJ1, support_map, Set.mem_image] at ho'
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := ho'
  have hb : b ∈ support (simulateQ (kiWImpl hw0) (kiRunW hw0 p T snap_o bs)) := by rw [← hJ2, support_map]; exact ⟨(a, b), hab, rfl⟩
  obtain ⟨out, c_o, hEq, hTm, hQ, hTc, hPR, v, hvG, hRel⟩ := hRaw b hb
  exact hPost a b (hJR _ hab) out c_o v hEq hTm hQ hTc hvG hRel hPR

section PhaseHalts64

variable (hw64 : 64 ≤ w) (hCapLeS : capAddr + 1 ≤ S_mem)
  (cm : Comp pqAtomicOps (kiPrJ w (kiShcr_hw0 hw64)) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
  (Rel : List Bool × RAMSnapshot numRegs → β → Prop) {PostRaw : List Bool → Prop}
include hCapLeS

private theorem plainPhase_halts_prim
    (hOK : kiPhaseOK (kiShcr_hw0 hw64) p T snap_o bs cm ρ m Rel)
    (hGQ : kiGQ (kiShcr_hw0 hw64) Q cm ρ) (hTch : kiTchPost (kiShcr_hw0 hw64) capAddr T p snap_o bs PostRaw)
    (hCapPos : 1 < capAddr) (hDes : HasDesPrologue p)
    (hAg : SnapAgree capAddr snap_c snap_o) {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : ∀ out (c_c c_o : RAMCfg numRegs) (v : τ.denote),
      SnapAgree capAddr (snapOf c_c) (snapOf c_o) → (∀ a ∈ c_o.touched, a < capAddr) →
      v ∈ gsupp (kiPrJ w (kiShcr_hw0 hw64)) kiAns (wireEval cm ρ) →
      Rel (out, snapOf c_o) (m v) → PostRaw out → post out (snapOf c_c)) :
    RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S_mem pqPrimAnsBudget post snap_c bs := by
  let hw0 := kiShcr_hw0 hw64; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  exact phase_halts_prim_of_coup hw0 cm ρ m Rel hOK hGQ hTch
    (fun hRaw => plainPhase_agree_coup _ (restrictAnsAt_wire_nonempty hw0) p bs hw64 hCapPos hDes hAg hRaw)
    fun _ _ hRel out c_o v hEq hTm hQ hTc hvG hR hPR => by
      obtain ⟨_, c_c, _, rfl, hEq', hTmEq, hQEq, hAg'⟩ := hRel
      rw [hEq] at hEq'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq')
      exact ⟨out, c_c, rfl, hTmEq ▸ hTm, hQEq ▸ hQ, touched_card_le_of_lt hAg'.2.2 hCapLeS,
        hPost out c_c c_o v hAg' hTc hvG hR hPR⟩

private theorem clampPhase_halts_prim_of_coup {isPre isResume : Bool} {capVal : ℕ}
    (hOK : kiPhaseOK (kiShcr_hw0 hw64) p T snap_o bs cm ρ m Rel)
    (hGQ : kiGQ (kiShcr_hw0 hw64) Q cm ρ) (hTch : kiTchPost (kiShcr_hw0 hw64) capAddr T p snap_o bs PostRaw)
    (hCoup : let hw0 := kiShcr_hw0 hw64; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      (∀ o ∈ support (simulateQ (kiWImpl hw0) (kiRunW hw0 p T snap_o bs)),
        ∃ out c_o, o = some (out, c_o) ∧ ∀ a ∈ c_o.touched, a < capAddr) →
      CoupPure (fun o' o => ∃ out' c_end' out c_h, o' = some (out', c_end') ∧ o = some (out, c_h) ∧
          ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h)
        (simulateQ (kiWImpl hw0) (kiRunW hw0 (clampPhase capAddr isPre isResume p) (T + 40) snap_c bs))
        (simulateQ (kiWImpl hw0) (kiRunW hw0 p T snap_o bs)))
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : ∀ out' (c_end' : RAMCfg numRegs) out (c_h : RAMCfg numRegs) (v : τ.denote),
      ClampPostRel T capAddr isPre isResume capVal out' c_end' out c_h → (∀ a ∈ c_h.touched, a < capAddr) →
      v ∈ gsupp (kiPrJ w (kiShcr_hw0 hw64)) kiAns (wireEval cm ρ) →
      Rel (out, snapOf c_h) (m v) → PostRaw out → post out' (snapOf c_end')) :
    RAMPhaseHaltsAt primSpec w RAMMacros.none (clampPhase capAddr isPre isResume p) (T + 40) Q S_mem
      pqPrimAnsBudget post snap_c bs :=
  phase_halts_prim_of_coup (kiShcr_hw0 hw64) cm ρ m Rel hOK hGQ hTch hCoup
    fun _ _ hRel out c_o v hEq _ hQ hTc hvG hR hPR => by
      obtain ⟨out', c_end', _, _, rfl, hEq', hRelC⟩ := hRel
      rw [hEq] at hEq'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq')
      exact ⟨out', c_end', rfl, hRelC.1, hRelC.2.1 ▸ hQ,
        touched_card_le_of_lt hRelC.2.2.1.2.2 hCapLeS, hPost out' c_end' out c_o v hRelC hTc hvG hR hPR⟩

end PhaseHalts64

end PhaseHaltsSec

private theorem headline_shcr_eq_arm2T (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 := kiShcr_hw0 hw; let F := canonKeyIndHeadlineFuels S b n
    (canonKeyIndHeadlineReds S b w n).shcr =
      arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
        (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost := by
  rw [canonKeyIndHeadlineReds_of_ge64 S b hw n]; rfl

private abbrev clCap (S : Setup) (b : QueryBudget) (n : ℕ) : ℕ :=
  canonSpace S b b.q_ro (keyIndNIO n)

private abbrev clR0 (S : Setup) (b : QueryBudget) (w n : ℕ) : TwoStageRAMTransducer :=
  (canonKeyIndHeadlineReds S b w n).shcr

private theorem clHR {S : Setup} {b : QueryBudget} {w n : ℕ} (hw : 64 ≤ w) :
    (clR0 S b w n).r = numRegs := by
  dsimp only [clR0]; rw [headline_shcr_eq_arm2T S b hw n]; rfl

private abbrev clTrans (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    TwoStageRAMTransducer :=
  clampShcrTransducer (clCap S b n) (clR0 S b w n) (clHR hw)

private abbrev clArm (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    TwoStageRAMTransducer :=
  let hw0 := kiShcr_hw0 hw; let F := canonKeyIndHeadlineFuels S b n
  arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap)
    (canonKiShcrHR2 S b w hw0) (canonKiShcrHNatRC2Of S b hw n F) F.shcrKsPre F.shcrKsPost

private theorem clampShcr_proj_eq (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let capAddr := clCap S b n; let T_arm := clArm S b hw n; let R' := clTrans S b hw n
    (R'.initP = T_arm.initP ∧ R'.tInit = T_arm.tInit) ∧
    (R'.chDoneP = T_arm.chDoneP ∧ R'.tCD = T_arm.tCD) ∧
    (R'.finishP = T_arm.finishP ∧ R'.tFin = T_arm.tFin) ∧
    (R'.handlePreP = clampPhase capAddr true false T_arm.handlePreP ∧
      ∀ t, stepFuel w R'.tPre R'.tPreK (keyIndGame S) t =
        stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S) t + 40) ∧
    (R'.resumeP = clampPhase capAddr false true T_arm.resumeP ∧ R'.tRes = T_arm.tRes + 40) ∧
    (R'.handlePostP = clampPhase capAddr false false T_arm.handlePostP ∧
      ∀ t, stepFuel w R'.tPost R'.tPostK (keyIndGame S) t =
        stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S) t + 40) := by
  have hE : clR0 S b w n = clArm S b hw n := headline_shcr_eq_arm2T S b hw n
  refine ⟨⟨castProg_field_eq hE (clHR hw) rfl (·.initP), congrArg (·.tInit) hE⟩,
    ⟨castProg_field_eq hE (clHR hw) rfl (·.chDoneP), congrArg (·.tCD) hE⟩,
    ⟨castProg_field_eq hE (clHR hw) rfl (·.finishP), congrArg (·.tFin) hE⟩,
    ⟨congrArg (clampPhase _ _ _) (castProg_field_eq hE (clHR hw) rfl (·.handlePreP)),
     fun t => by dsimp only [clTrans, clampShcrTransducer]
                 rw [stepFuel_add_40, congrArg (·.tPre) hE, congrArg (·.tPreK) hE]⟩,
    ⟨congrArg (clampPhase _ _ _) (castProg_field_eq hE (clHR hw) rfl (·.resumeP)),
     congrArg (·.tRes + 40) hE⟩,
    ⟨congrArg (clampPhase _ _ _) (castProg_field_eq hE (clHR hw) rfl (·.handlePostP)),
     fun t => by dsimp only [clTrans, clampShcrTransducer]
                 rw [stepFuel_add_40, congrArg (·.tPost) hE, congrArg (·.tPostK) hE]⟩⟩

private def KiStHon32R {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).σ.denote → Prop := KiStHon32

private def KiPauseHon32R {S : Setup} {b : QueryBudget} {w : ℕ} (hw0 : 0 < w) :
    (canonKiShcrHR2 S b w hw0).π.denote → Prop := KiPauseHon32

private theorem canonKiShcrHR2_totalQueries_le (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) :
    let Rd := canonKiShcrHR2 S b w hw0
    kiQ hw0 Rd.init + b.q_total * max (kiQ hw0 Rd.handlePre) (kiQ hw0 Rd.handlePost) +
      max (kiQ hw0 Rd.chDone) (kiQ hw0 Rd.resume) + kiQ hw0 Rd.finish ≤ primQueryBudget S b := by
  let Rd0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  have hQ0 : Rd0.totalQueries primIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤
      primQueryBudget S b :=
    (totalQueries_clampIn2 _ _ _ _).le.trans (shcrKeyInd1KeyKindAtomicProgH_q_prim S b)
  have h1 := totalQueries_reSampR2 (f := pqBaseSampFn w hw0) (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 Rd0))
    authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total
  have h2 := canonAuthPrimR2_totalQueries tightWidths
    (wt := authPrimIfacePrimQueryWeight) (ws := samplerZeroQueryWeight) (fun _ => rfl)
    (pqPrimToAuthR2 Rd0) b.q_total
  exact le_trans (le_of_eq (h1.trans (h2.trans (pqPrimToAuthR2_totalQueries Rd0 b.q_total)))) hQ0

private theorem kiShcr_queries_at_R (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0))
    (U : (g : (kiPrJ w hw0).Tag) → ((kiPrJ w hw0).dom g).denote → Prop) :
    let Rd := canonKiShcrHR2 S b w hw0
    let Gq := fun {α : Type} => GuardedQueriesWithin (kiPrJ w hw0) A U (fun _ => 1) (pqCanonQKind S b b.q_ro 1) (α := α)
    kiQ hw0 Rd.init ≤ pqCanonQFix S b b.q_ro ∧ kiQ hw0 Rd.chDone ≤ pqCanonQFix S b b.q_ro ∧
    kiQ hw0 Rd.finish ≤ pqCanonQFix S b b.q_ro ∧ kiQ hw0 Rd.resume ≤ pqCanonQFix S b b.q_ro ∧
    kiQ hw0 Rd.handlePre ≤ pqCanonQKind S b b.q_ro 0 ∧ kiQ hw0 Rd.handlePost ≤ pqCanonQKind S b b.q_ro 0 ∧
    ∀ (s : Rd.σ.denote) (t : KeyIndQuery S), (keyIndGame S).kind t = 1 →
      Gq (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) ∧
      Gq (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) :=
  kiShcr_queries_at S b hw0 A U

section
attribute [local irreducible] wireEval gsupp supportWhere KiHonPull

private theorem kiShcr_honestStep32_at_R {S : Setup} {b : QueryBudget} {w n nQ : ℕ}
    (h : KiShcrWidthHyps S b w n) (hnQ : nQ ≤ 2 ^ 20) :
    let hw0 := kiShcr_hw0 h.hw64; let Rd := canonKiShcrHR2 S b w hw0
    (∀ (x : Bytes × Bytes) v,
      v ∈ gsupp (kiPrJ w hw0) kiAns (wireEval Rd.init (.cons x .nil)) → KiStHon32R hw0 v.2) ∧
    (∀ (s : Rd.σ.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32R hw0 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) kiAns (wireEval Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        match v with
        | .inl (r, s') =>
            (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 s'
        | .inr (_, pv, s') =>
            KiPauseHon32R hw0 pv ∧ KiStHon32R hw0 s' ∧ hybridShcrAnsBudget S t = 2 ^ 15) ∧
    (∀ (pv : Rd.π.denote) (s : Rd.σ.denote) (t : KeyIndQuery S) (y : Bytes × Bytes),
      KiStHon32R hw0 s → KiPauseHon32R hw0 pv → hybridShcrAnsBudget S t = 2 ^ 15 →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))),
        v ∈ gsupp (kiPrJ w hw0) kiAns (wireEval Rd.resume (.cons s (.cons pv (.cons y .nil)))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 v.2) ∧
    (∀ (s : Rd.σ.denote) (t : KeyIndQuery S), ((keyIndGame S).encQ t).length ≤ nQ → KiStHon32R hw0 s →
      ∀ v ∈ supportWhere (KiHonPull hw0) (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))),
        v ∈ gsupp (kiPrJ w hw0) kiAns (wireEval Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))) →
        (BitCodec.encode ((pqKeyIndCodec S).rdec t v.1)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 v.2) :=
  kiShcr_honestStep32_at h hnQ

end

attribute [local irreducible] canonKiShcrHR2

private structure ClampQSpec (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) where
  qI : ℕ
  qCD : ℕ
  qRes : ℕ
  qFin : ℕ
  qPreK : Fin 2 → ℕ
  qPostK : Fin 2 → ℕ
  hqI : kiQ hw0 (clRd S b hw0).init ≤ qI
  hqCD : kiQ hw0 (clRd S b hw0).chDone ≤ qCD
  hqRes : kiQ hw0 (clRd S b hw0).resume ≤ qRes
  hqFin : kiQ hw0 (clRd S b hw0).finish ≤ qFin
  hqPre : ∀ (s : (clRd S b hw0).σ.denote) (t : KeyIndQuery S) (kk : Fin 2),
    (keyIndGame S).kind t = kk.val → kiGQ hw0 (qPreK kk) (clRd S b hw0).handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))
  hqPost : ∀ (s : (clRd S b hw0).σ.denote) (t : KeyIndQuery S) (kk : Fin 2),
    (keyIndGame S).kind t = kk.val → kiGQ hw0 (qPostK kk) (clRd S b hw0).handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil))

section ClampHaltsSec

variable {S : Setup} {b : QueryBudget} {w n : ℕ}
  (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n)
  (S_mem : ℕ) (hCapLeS : canonSpace S b b.q_ro (keyIndNIO n) + 1 ≤ S_mem)
include hn hn_io hCapLeS

private theorem clampShcr_postLoopHaltsAt (qs : ClampQSpec S b (kiShcr_hw0 h.hw64)) (x₂ : Bytes × Bytes) :
    let hw0 := kiShcr_hw0 h.hw64; let P0 := kiShcr_strongPhasesQ_at h hn hn_io
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap_c snap_o : RAMSnapshot numRegs) (s : (clRd S b hw0).σ.denote),
      SnapAgree (clCap S b n) snap_c snap_o → (∀ a ∈ snap_o.touched, a < clCap S b n) →
      P0.Inv₂ x₂ k rem snap_o s → P0.Reach₂ x₂ k rem s →
      clPostH S (clTrans S b h.hw64 n) w qs.qPostK qs.qFin n S_mem x₂ k rem snap_c := by
  intro hw0 P0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; let Rd := clRd S b hw0
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨-, -, hPFin, -, -, hPPost⟩ := clampShcr_proj_eq S b h.hw64 n
  obtain ⟨-, hDesFin, -, -, hDesPost⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨-, -, qiFin, -, -, -⟩ := kiShcr_queriesIn_loc S b hw0; have hTch := kiShcr_touched_at h hn hn_io
  have hFinPhase : ∀ k rem snap_c snap_o s, SnapAgree (clCap S b n) snap_c snap_o →
      (∀ a ∈ snap_o.touched, a < clCap S b n) → P0.Inv₂ x₂ k rem snap_o s → P0.Reach₂ x₂ k rem s →
      ∀ (c₀ : Bool), ((kiW S).cAOut.encode c₀).length ≤ n →
        RAMPhaseHaltsAt primSpec w RAMMacros.none (clTrans S b h.hw64 n).finishP (clTrans S b h.hw64 n).tFin qs.qFin S_mem pqPrimAnsBudget
          (fun outBits snap' => (∀ a ∈ snap'.touched, a < S_mem) ∧ ∃ out tail, (kiW S).cOut.decode outBits = some (out, tail))
          snap_c ((kiW S).cAOut.encode c₀ ++ (kiW S).cIn₂.encode x₂) := fun k rem _ _ s hAg hTo hI hRc c₀ _ => by
    rw [hPFin.1, hPFin.2]
    exact plainPhase_halts_prim h.hw64 hCapLeS Rd.finish (.cons s (.cons c₀ (.cons x₂ .nil))) _ _
      (P0.postFin x₂ k rem _ s hI hRc c₀) (gq_of_static_loc hw0 Rd.finish _ qiFin qs.hqFin)
      (fun ho => hTch.2.2.2.2.2.1 x₂ k rem _ s hI hRc hTo c₀ ho) hCapPos hDesFin hAg
      (fun _ _ _ _ hAg' _ _ _ hPR => ⟨fun a ha => lt_of_lt_of_le (hAg'.2.2 a ha) hCapLeS, hPR⟩)
  intro k; induction k with
  | zero => exact hFinPhase 0
  | succ k ih =>
      intro rem snap_c snap_o s hAg hTo hI hRc
      refine ⟨hFinPhase (k + 1) rem snap_c snap_o s hAg hTo hI hRc, fun t kk hk hrem hq => ?_⟩
      dsimp only [kiW, shcrWire]; rw [hPPost.1, hPPost.2 t]
      exact clampPhase_halts_prim_of_coup (isPre := false) (isResume := false) (capVal := hybridShcrAnsBudget S t)
        h.hw64 hCapLeS Rd.handlePost (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _ _
        (P0.post x₂ k rem snap_o s t kk hk hrem hq hI hRc) (qs.hqPost s t kk hk)
        (fun ho => hTch.2.2.2.2.2.2 x₂ k rem snap_o s t kk hk hrem hq hI hRc hTo ho)
        (fun hRaw => clampPhase_agree_coup_query _ (restrictAnsAt_wire_nonempty hw0) (isPre := false)
          _ t h.hw64 hCapFit hCapPos hDesPost hAg hRaw)
        (fun _ c_end' _ c_h v hC hTc hvG hRel hPR =>
          ⟨fun a ha => lt_of_lt_of_le (hC.2.2.1.2.2 a ha) hCapLeS,
           clamp_decR_eq S t hPR (fun hL => hC.2.2.2.1 (by simpa using hL)) (fun hG => hC.2.2.2.2.2 (by simpa using hG)),
           hC.2.2.2.2.1, ih _ (snapOf c_end') (snapOf c_h) v.2 hC.2.2.1 hTc hRel.2 (P0.reachPost x₂ k rem s t kk hk hrem hq hRc v hvG)⟩)

private theorem clampShcr_stage1LoopHaltsAt (qs : ClampQSpec S b (kiShcr_hw0 h.hw64)) :
    let hw0 := kiShcr_hw0 h.hw64; let P0 := kiShcr_strongPhasesQ_at h hn hn_io
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (snap_c snap_o : RAMSnapshot numRegs) (s : (clRd S b hw0).σ.denote),
      SnapAgree (clCap S b n) snap_c snap_o → (∀ a ∈ snap_o.touched, a < clCap S b n) →
      P0.Inv₁ k rem snap_o s → P0.Reach₁ k rem s →
      clLoopH S (clTrans S b h.hw64 n) w b.q_total qs.qCD qs.qRes qs.qFin qs.qPreK qs.qPostK n (keyIndNIO n) S_mem k rem snap_c := by
  intro hw0 P0; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec; let Rd := clRd S b hw0
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨-, hPCD, hPFin, hPPre, hPRes, -⟩ := clampShcr_proj_eq S b h.hw64 n
  obtain ⟨hDesCD, hDesFin, hDesRes, hDesPre, -⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨-, qiCD, qiFin, -, qiRes, -⟩ := kiShcr_queriesIn_loc S b hw0; have hTch := kiShcr_touched_at h hn hn_io
  have hChDone : ∀ k rem snap_c snap_o s, SnapAgree (clCap S b n) snap_c snap_o →
      (∀ a ∈ snap_o.touched, a < clCap S b n) → P0.Inv₁ k rem snap_o s → P0.Reach₁ k rem s →
      ∀ (c₀ : Bool), ((kiW S).cAOut.encode c₀).length ≤ n →
        RAMPhaseHaltsAt primSpec w RAMMacros.none (clTrans S b h.hw64 n).chDoneP (clTrans S b h.hw64 n).tCD qs.qCD S_mem pqPrimAnsBudget
          (fun chBits snap' => (∀ a ∈ snap'.touched, a < S_mem) ∧ (∃ ch tail, (kiW S).cCh.decode chBits = some (ch, tail) ∧ True) ∧
            RAMStage2DoneHaltsByKind (kiW S) (clTrans S b h.hw64 n) w RAMMacros.none qs.qFin (keyIndNIO n) S_mem pqPrimAnsBudget c₀ snap')
          snap_c ((kiW S).cAOut.encode c₀) := fun k rem _ _ s hAg hTo hI hRc c₀ _ => by
    rw [hPCD.1, hPCD.2]
    refine plainPhase_halts_prim h.hw64 hCapLeS Rd.chDone (.cons s (.cons c₀ .nil)) _ _
      (P0.cd k rem _ s hI hRc c₀) (gq_of_static_loc hw0 Rd.chDone _ qiCD qs.hqCD)
      (fun ho => hTch.2.1 k rem _ s hI hRc hTo c₀ ho) hCapPos hDesCD hAg
      fun _ _ c_o v hAg' hTc' hvG hRel ⟨ch, tail, hDec⟩ =>
        ⟨fun a ha => lt_of_lt_of_le (hAg'.2.2 a ha) hCapLeS, ⟨ch, tail, hDec, trivial⟩, fun x₂ hx₂ => by
          have hRD := P0.reachCD k rem s c₀ hRc v hvG; rw [hPFin.1, hPFin.2]
          exact plainPhase_halts_prim h.hw64 hCapLeS Rd.finish (.cons s (.cons c₀ (.cons x₂ .nil))) _ _
            (P0.done c₀ (snapOf c_o) s hRel.2 hRD x₂ hx₂) (gq_of_static_loc hw0 Rd.finish _ qiFin qs.hqFin)
            (fun ho => hTch.2.2.1 c₀ (snapOf c_o) s hRel.2 hRD hTc' x₂ hx₂ ho) hCapPos hDesFin hAg'
            (fun _ _ _ _ hAgF _ _ _ hPRF => ⟨fun a ha => lt_of_lt_of_le (hAgF.2.2 a ha) hCapLeS, hPRF⟩)⟩
  intro k; induction k with
  | zero => exact hChDone 0
  | succ k ih =>
      intro rem snap_c snap_o s hAg hTo hI hRc
      refine ⟨hChDone (k + 1) rem snap_c snap_o s hAg hTo hI hRc, fun t kk hk hrem hq => ?_⟩
      dsimp only [kiW, shcrWire]; rw [hPPre.1, hPPre.2 t]
      exact clampPhase_halts_prim_of_coup (isPre := true) (isResume := false) (capVal := hybridShcrAnsBudget S t + 1)
        h.hw64 hCapLeS Rd.handlePre (.cons s (.cons ((pqKeyIndCodec S).qenc t) .nil)) _ _
        (P0.pre k rem snap_o s t kk hk hrem hq hI hRc) (qs.hqPre s t kk hk)
        (fun ho => hTch.2.2.2.1 k rem snap_o s t kk hk hrem hq hI hRc hTo ho)
        (fun hRaw => clampPhase_agree_coup_query _ (restrictAnsAt_wire_nonempty hw0) (isPre := true)
          _ t h.hw64 hCapFit hCapPos hDesPre hAg hRaw)
        (fun _ c_end' _ c_h v hC hTc hvG hRel hPR => by
          have hReach := P0.reachPre k rem s t kk hk hrem hq hRc v hvG
          refine ⟨fun a ha => lt_of_lt_of_le (hC.2.2.1.2.2 a ha) hCapLeS, ?_⟩
          rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
          · obtain ⟨resp, rfl, -, hInv1⟩ := hRel
            have hPostPre := hC.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre
            have hNext := ih _ (snapOf c_end') (snapOf c_h) s' hC.2.2.1 hTc hInv1 hReach
            by_cases hLe : resp.length + 1 ≤ hybridShcrAnsBudget S t + 1
            · rw [hPostPre.1 hLe]; exact ⟨hPR, by omega, hNext⟩
            · rw [hPostPre.2 (by simp only [List.length_cons]; omega)]
              exact ⟨keyIndGame_decR_noneResp S t, two_le_hybridShcrAnsBudget S t, hNext⟩
          · obtain ⟨chBits, rfl, -, hInvP⟩ := hRel
            have hPostPre := hC.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre
            rw [hPostPre]; obtain ⟨ch', tail, hDec⟩ := hPR; have hBud := kiShcr_handlePre_pause_budget S b hw0 s t hvG
            refine ⟨⟨ch', tail, hDec, trivial⟩, fun x₂ hx₂ => ?_⟩
            rw [hPRes.1, hPRes.2]
            exact clampPhase_halts_prim_of_coup (isPre := false) (isResume := true) (capVal := 2 ^ 15)
              h.hw64 hCapLeS Rd.resume (.cons s' (.cons pv (.cons x₂ .nil))) _ _
              (P0.res _ t (snapOf c_h) pv s' hInvP hReach x₂ hx₂) (gq_of_static_loc hw0 Rd.resume _ qiRes qs.hqRes)
              (fun ho => hTch.2.2.2.2.1 _ t (snapOf c_h) pv s' hInvP hReach hTc x₂ hx₂ ho)
              (fun hRaw => clampPhase_agree_coup_resume _ (restrictAnsAt_wire_nonempty hw0) _ _ h.hw64 hCapFit hCapPos hDesRes hC.2.2.1 hRaw)
              (fun _ c_endR _ c_hR vR hCR hTcR hvGR hRelR hPRR =>
                ⟨fun a ha => lt_of_lt_of_le (hCR.2.2.1.2.2 a ha) hCapLeS,
                 clamp_decR_eq S t hPRR hCR.2.2.2.1 hCR.2.2.2.2.2, hBud ▸ hCR.2.2.2.2.1,
                 clampShcr_postLoopHaltsAt h hn hn_io S_mem hCapLeS qs x₂ b.q_total _
                   (snapOf c_endR) (snapOf c_hR) vR.2 hCR.2.2.1 hTcR hRelR.2 (P0.reachRes _ t pv s' hReach x₂ hx₂ vR hvGR)⟩))

private theorem clampShcr_chainHaltsAt_gen (qs : ClampQSpec S b (kiShcr_hw0 h.hw64)) :
    clChainH S (clTrans S b h.hw64 n) w b.q_total (keyIndKindCounts b) qs.qI qs.qCD qs.qRes qs.qFin
      qs.qPreK qs.qPostK n (keyIndNIO n) S_mem := by
  intro x₁ hx₁; let hw0 := kiShcr_hw0 h.hw64; let P0 := kiShcr_strongPhasesQ_at h hn hn_io
  obtain ⟨hPInit, -⟩ := clampShcr_proj_eq S b h.hw64 n; obtain ⟨qiI, -⟩ := kiShcr_queriesIn_loc S b hw0
  rw [hPInit.1, hPInit.2]
  exact phase_halts_prim_of_coup hw0 (clRd S b hw0).init (.cons x₁ .nil) _ _ (P0.init x₁ hx₁)
    (gq_of_static_loc hw0 _ _ qiI qs.hqI) (fun ho => ⟨(kiShcr_touched_at h hn hn_io).1 x₁ hx₁ ho, trivial⟩)
    (fun _ => CoupPure.refl _)
    fun _ _ hEq out c0 v hO hTm hQ hT0 hvG hRel _ => by
      subst hEq
      exact ⟨out, c0, hO, hTm, hQ, touched_card_le_of_lt (fun a ha => Nat.lt_succ_of_lt (hT0 a ha)) hCapLeS,
        fun a ha => lt_of_lt_of_le (Nat.lt_succ_of_lt (hT0 a ha)) hCapLeS, ⟨(), out, rfl⟩,
        clampShcr_stage1LoopHaltsAt h hn hn_io S_mem hCapLeS qs b.q_total (keyIndKindCounts b)
          (snapOf c0) (snapOf c0) v.2 (snapAgree_refl hT0) hT0 hRel.2 (P0.reachInit x₁ hx₁ v hvG)⟩

private theorem clampShcr_chainHaltsAt :
    clChainH S (clTrans S b h.hw64 n) w b.q_total (keyIndKindCounts b)
      (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
      (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro) n (keyIndNIO n) S_mem := by
  let hw0 := kiShcr_hw0 h.hw64; obtain ⟨-, -, -, qiPre, -, qiPost⟩ := kiShcr_queriesIn_loc S b hw0
  obtain ⟨qI, qCD, qFin, qRes, qPre0, qPost0, qKind1⟩ := kiShcr_queries_at_R S b hw0 (shcrWireAns hw0) (fun g _ => KiPrimInlTag tightWidths g)
  exact clampShcr_chainHaltsAt_gen h hn hn_io S_mem hCapLeS
    ⟨_, _, _, _, _, _, qI, qCD, qRes, qFin,
     fun s t kk hk => by fin_cases kk; exact gq_of_static_loc hw0 _ _ qiPre qPre0; exact (qKind1 s t hk).1,
     fun s t kk hk => by fin_cases kk; exact gq_of_static_loc hw0 _ _ qiPost qPost0; exact (qKind1 s t hk).2⟩

end ClampHaltsSec

private theorem supportHonest_prim_subset_ansAt {α : Type} (oa : OracleComp (unifSpec + primSpec) α) :
    supportHonest PrimAnsHonest oa ⊆ supportAnsAt (spec := primSpec) pqPrimAnsBudget oa := by
  rw [supportAnsAt_eq_supportWhere, supportHonest_eq_supportWhere]
  induction oa using OracleComp.inductionOn with
  | pure _ => exact Set.Subset.rfl
  | query_bind q _ ih =>
      rcases q with _ | gq
      · intro y hy; simp only [supportWhere, construct_query_bind, Set.mem_iUnion] at hy ⊢
        obtain ⟨v, hv⟩ := hy; exact ⟨v, ih v hv⟩
      · intro y hy; simp only [supportWhere, construct_query_bind, Set.mem_iUnion] at hy ⊢
        obtain ⟨a, ⟨P, hP, hSpqr, ha⟩, hy'⟩ := hy
        exact ⟨a, pqPrimAnsBudget_eq_primAnsBudget ▸ primImpl_shortAnsAt hP hSpqr gq a ha, ih a hy'⟩

private theorem evalRAMPhase_supportAnsAt_post {r w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    ∀ pr ∈ support (simulateQ kiImpl (kiEval w T p snap bs)), post pr.1 pr.2 := by
  intro pr hpr; dsimp only [kiEval, kiImpl] at hpr
  unfold evalRAMPhase at hpr; rw [simulateQ_bind, mem_support_bind_iff] at hpr
  obtain ⟨o, ho, hpr'⟩ := hpr; obtain ⟨_, _, rfl, -, -, -, hP⟩ := hH o ho
  simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hpr'
  subst hpr'; exact hP

private theorem evalRAMPhase_honest_of_halts {r w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    ∀ pr ∈ supportHonest PrimAnsHonest (kiEval w T p snap bs), post pr.1 pr.2 :=
  fun pr hpr => evalRAMPhase_supportAnsAt_post hH pr (supportHonest_prim_subset_ansAt _ hpr)

private theorem clampShcr_honestRespAt {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n) :
    RAMStage1ChainHonestRespAt (kiW S) (clTrans S b h.hw64 n) w RAMMacros.none 2 b.q_total b.q_total
      (keyIndKindCounts b) n (hybridShcrAnsBudget S) ShcrIn₁Honest ShcrIn₂Honest PrimAnsHonest PrimAnsHonest (fun _ => True) := by
  let R' := clTrans S b h.hw64 n; let W := kiW S
  have hChain := clampShcr_chainHaltsAt h hn hn_io (clCap S b n + 1) le_rfl
  have hPostLoop : ∀ k rem snap x₂,
      clPostH S R' w (pqCanonQKind S b b.q_ro) (pqCanonQFix S b b.q_ro) n (clCap S b n + 1) x₂ k rem snap →
      RAMStage2PostLoopHonestRespAt W R' w RAMMacros.none 2 n (hybridShcrAnsBudget S) PrimAnsHonest k rem snap := by
    intro k; induction k with
    | zero => exact fun _ _ _ _ => trivial
    | succ k ih =>
        intro rem snap x₂ ⟨_, hStep⟩ t kk hk hrem hq p hp
        obtain ⟨-, hDec, hLen, hNext⟩ := evalRAMPhase_honest_of_halts (hStep t kk hk hrem hq) p hp
        exact ⟨hDec, hLen, ih _ p.2 x₂ hNext⟩
  have hLoop : ∀ k rem snap,
      clLoopH S R' w b.q_total (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro) (pqCanonQFix S b b.q_ro)
        (pqCanonQKind S b b.q_ro) (pqCanonQKind S b b.q_ro) n (keyIndNIO n) (clCap S b n + 1) k rem snap →
      RAMStage1LoopHonestRespAt W R' w RAMMacros.none 2 b.q_total n (hybridShcrAnsBudget S) ShcrIn₂Honest
        PrimAnsHonest PrimAnsHonest (fun _ => True) k rem snap := by
    intro k; induction k with
    | zero => exact fun _ _ _ _ _ _ _ => trivial
    | succ k ih =>
        intro rem snap ⟨_, hPre⟩
        refine ⟨fun _ _ _ _ => trivial, fun t kk hk hrem hq ⟨out, snap'⟩ hp => ?_⟩
        obtain ⟨-, hOut⟩ := evalRAMPhase_honest_of_halts (hPre t kk hk hrem hq) (out, snap') hp
        rcases out with _ | ⟨b0, tl⟩
        · exact hOut
        · cases b0 with
          | false => exact ⟨hOut.1, hOut.2.1, ih _ snap' hOut.2.2⟩
          | true =>
              refine ⟨trivial, fun x₂ hx₂ p₁ hp₁ => ?_⟩
              obtain ⟨-, hDec, hLen, hPost⟩ :=
                evalRAMPhase_honest_of_halts (hOut.2 x₂ (shcrIn₂_fit (keyIndGame S) n _ x₂ hx₂)) p₁ hp₁
              exact ⟨hDec, hLen, hPostLoop b.q_total _ p₁.2 x₂ hPost⟩
  exact fun x₁ hx₁ p₀ hp₀ => hLoop b.q_total (keyIndKindCounts b) p₀.2
    (evalRAMPhase_honest_of_halts (hChain x₁ (shcrIn₁_fit (keyIndGame S) n x₁ hx₁)) p₀ hp₀).2.2

/-! ## §5. Total `primQueryBudget S b` Query Cap (`clampShcr_hQCap`) -/

private theorem isQueryBoundP_inl_bind {ι : Type} {W : OracleSpec ι} {α : Type}
    (u : unifSpec.Domain) (f : unifSpec.Range u → OracleComp (unifSpec + W) α) {m : ℕ}
    (h : ∀ v, IsQueryBoundP (f v) isR m) :
    IsQueryBoundP (query (spec := unifSpec + W) (.inl u) >>= f) isR m :=
  (isQueryBoundP_bind (n := 0) (m := m)
    (isQueryBoundP_query_zero (unifSpec + W) isR (.inl u) (by simp [isR])) fun v _ => h v).mono (by omega)

section QBSec

variable {r w T : ℕ} {p : RAMProgram r}

private theorem ramStepWithin_qb_step (c : RAMCfg r) :
    ∃ d : ℕ, IsQueryBoundP (simulateQ kiImpl (ramStepWithin (spec := primSpec) w RAMMacros.none T p c)) isR d ∧
      ∀ st ∈ support (simulateQ kiImpl (ramStepWithin (spec := primSpec) w RAMMacros.none T p c)),
        match st with | .fault => True | .next c' | .halt _ c' => c'.queries = c.queries + d := by
  let clamp : RAMStep r → OracleComp (unifSpec + primSpec) (RAMStep r) := fun st => match st with
    | .next c' => if c'.time ≤ T then pure (.next c') else pure .fault
    | .halt out c' => if c'.time ≤ T then pure (.halt out c') else pure .fault
    | .fault => pure .fault
  have hPost : ∀ {d : ℕ} {mx : OracleComp (unifSpec + primSpec) (RAMStep r)},
      IsQueryBoundP (simulateQ kiImpl mx) isR d →
      (∀ st ∈ support (simulateQ kiImpl mx),
        match st with | .fault => True | .next c' | .halt _ c' => c'.queries = c.queries + d) →
      IsQueryBoundP (simulateQ kiImpl (mx >>= clamp)) isR d ∧
      ∀ st ∈ support (simulateQ kiImpl (mx >>= clamp)),
        match st with | .fault => True | .next c' | .halt _ c' => c'.queries = c.queries + d := fun hQB hS => by
    rw [simulateQ_bind]
    refine ⟨(isQueryBoundP_bind (n := _) (m := 0) hQB fun st _ => by
      cases st <;> (dsimp only [clamp]; repeat' split_ifs) <;> simp).mono (by omega), fun st hst => ?_⟩
    obtain ⟨st₀, hst₀, hst⟩ := (mem_support_bind_iff _ _ _).1 hst; have hq := hS st₀ hst₀
    cases st₀ <;> (dsimp only [clamp] at hst hq; repeat' split_ifs at hst) <;>
      (simp at hst; subst hst; first | exact hq | trivial)
  have hFault : ∀ {mx : OracleComp (unifSpec + primSpec) (RAMStep r)}, mx = pure .fault →
      IsQueryBoundP (simulateQ kiImpl mx) isR 0 ∧
      ∀ st ∈ support (simulateQ kiImpl mx), match st with | .fault => True | .next c' | .halt _ c' => c'.queries = c.queries + 0 :=
    fun h => h ▸ ⟨by simp, fun _ hs => by simp at hs; subst hs; trivial⟩
  unfold ramStepWithin; rcases hp : p[c.pc]? with _ | instr
  · exact ⟨0, hFault rfl⟩
  · simp only; by_cases hPre : c.time + ramInstrPreCost w RAMMacros.none instr c.data.regs ≤ T
    · simp only [hPre, ↓reduceIte]; unfold ramStep; rw [hp]
      cases instr with
      | const _ _ | copy _ _ | bin _ _ _ _ | load _ _ | store _ _ | jump _ | branch _ _ | halt _ _ | «macro» _ _ _ _ _ =>
          exact ⟨0, hPost (by dsimp only [RAMMacros.none]; (repeat split_ifs) <;> simp) fun st hst => by
            dsimp only [RAMMacros.none] at hst; repeat split_ifs at hst
            all_goals (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; first | rfl | trivial)⟩
      | rand _ _ =>
          refine ⟨0, hPost (by rw [simulateQ_bind]; exact isQueryBoundP_inl_bind _ _ fun _ => by simp) fun st hst => ?_⟩
          rw [simulateQ_bind, mem_support_bind_iff] at hst; obtain ⟨_, _, hst⟩ := hst
          simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; split_ifs <;> first | rfl | trivial
      | query ptr len _ _ =>
          dsimp only; by_cases hFQ : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len))
          · simp only [hFQ, ↓reduceIte]
            rcases hDec : BitCodec.decode (α := primSpec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, _⟩
            · exact ⟨0, hPost (hFault rfl).1 (hFault rfl).2⟩
            · refine ⟨1, hPost (by
                rw [simulateQ_bind]
                have hQB1 : IsQueryBoundP (kiImpl (.inr q)) isR 1 := by
                  change IsQueryBoundP (Subtype.val <$> query (spec := unifSpec + specAnsAt primSpec pqPrimAnsBudget) (.inr q)) _ 1
                  rw [map_eq_bind_pure_comp]
                  exact (isQueryBoundP_bind (n := 1) (m := 0)
                    (isQueryBoundP_query_one (unifSpec + specAnsAt primSpec pqPrimAnsBudget) _ (.inr q)) fun _ _ => by simp).mono (by omega)
                exact (isQueryBoundP_bind (n := 1) (m := 0) hQB1 fun _ _ => by split_ifs <;> simp).mono (by omega))
                fun st hst => by
                  rw [simulateQ_bind, mem_support_bind_iff] at hst; obtain ⟨_, _, hst⟩ := hst
                  split_ifs at hst <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hst; subst hst; first | rfl | trivial)⟩
          · exact ⟨0, hPost (hFault (by simp [hFQ])).1 (hFault (by simp [hFQ])).2⟩
    · exact ⟨0, hFault (by simp [hPre])⟩

private theorem ramRunWithin_queries_le :
    ∀ (fuel : ℕ) (c : RAMCfg r) {out : List Bool} {c_h : RAMCfg r},
      some (out, c_h) ∈ support (simulateQ kiImpl (ramRunWithin (spec := primSpec) w RAMMacros.none p T fuel c)) →
      c.queries ≤ c_h.queries
  | 0, _, _, _, h => by simp [ramRunWithin] at h
  | fuel + 1, c, _, _, h => by
      obtain ⟨_, _, hSt⟩ := ramStepWithin_qb_step (w := w) (T := T) (p := p) c
      dsimp only [ramRunWithin] at h; rw [simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨st, hst, hcont⟩ := h; have hq := hSt st hst
      cases st with
      | fault => simp at hcont
      | halt _ _ => simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hcont; obtain ⟨_, rfl⟩ := hcont; omega
      | next c' => have := ramRunWithin_queries_le fuel c' hcont; omega

private theorem ramRunWithin_isQueryBoundP_of_halts {Q : ℕ} :
    ∀ (fuel : ℕ) (c : RAMCfg r),
      (∀ o ∈ support (simulateQ kiImpl (ramRunWithin (spec := primSpec) w RAMMacros.none p T fuel c)),
        ∃ out c_h, o = some (out, c_h) ∧ c_h.queries ≤ Q) →
      IsQueryBoundP (simulateQ kiImpl (ramRunWithin (spec := primSpec) w RAMMacros.none p T fuel c)) isR (Q - c.queries)
  | 0, _, hH => by obtain ⟨_, _, hEq, _⟩ := hH none (by simp [ramRunWithin]); cases hEq
  | fuel + 1, c, hH => by
      let run := ramRunWithin (spec := primSpec) w RAMMacros.none p T
      let step := ramStepWithin (spec := primSpec) w RAMMacros.none T p c
      have hNEimpl : ∀ q, (support (kiImpl q)).Nonempty := by
        rintro (u | gq)
        · exact ⟨⟨0, Nat.succ_pos u⟩, by simp [kiImpl, restrictAnsAt]⟩
        · obtain ⟨a, ha⟩ := shortAnsNonemptyAt_pqPrim gq
          exact ⟨a, by simp only [kiImpl, restrictAnsAt, support_map, Set.mem_image]; exact ⟨⟨a, ha⟩, by simp, rfl⟩⟩
      obtain ⟨d, hQB, hSt⟩ := ramStepWithin_qb_step (w := w) (T := T) (p := p) c
      let cont : RAMStep r → OracleComp (unifSpec + primSpec) (Option (List Bool × RAMCfg r)) := fun st =>
        match st with | .next c' => run fuel c' | .halt out c' => pure (some (out, c')) | .fault => pure none
      have hStepMem : ∀ st ∈ support (simulateQ kiImpl step), ∀ o ∈ support (simulateQ kiImpl (cont st)),
          o ∈ support (simulateQ kiImpl (run (fuel + 1) c)) :=
        fun st hst o ho => by dsimp only [run, step, ramRunWithin]; rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨st, hst, ho⟩
      have hNoFault : ∀ st ∈ support (simulateQ kiImpl step), st ≠ .fault :=
        fun _ hst hF => by subst hF; obtain ⟨_, _, hEq, _⟩ := hH none (hStepMem .fault hst none (by simp [cont])); cases hEq
      have hQStep : c.queries + d ≤ Q := by
        obtain ⟨st₀, hst₀⟩ := support_simulateQ_nonempty kiImpl hNEimpl step
        have hq₀ := hSt st₀ hst₀
        cases st₀ with
        | fault => exact (hNoFault _ hst₀ rfl).elim
        | halt out c_h =>
            obtain ⟨_, _, hEq, hQ⟩ := hH (some (out, c_h)) (hStepMem (.halt out c_h) hst₀ (some (out, c_h)) (by simp [cont]))
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hEq); omega
        | next c' =>
            obtain ⟨o, ho⟩ := support_simulateQ_nonempty kiImpl hNEimpl (run fuel c')
            obtain ⟨_, _, rfl, hQ⟩ := hH o (hStepMem (.next c') hst₀ o ho)
            have := ramRunWithin_queries_le fuel c' ho; omega
      dsimp only [ramRunWithin]; rw [simulateQ_bind]
      refine (isQueryBoundP_bind (n := d) (m := Q - (c.queries + d)) hQB fun st hst => ?_).mono (by omega)
      have hq := hSt st hst
      cases st with
      | fault => exact (hNoFault _ hst rfl).elim
      | halt _ _ => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
      | next c' => rw [← hq]; exact ramRunWithin_isQueryBoundP_of_halts fuel c' fun o ho => hH o (hStepMem (.next c') hst o ho)

end QBSec

private theorem evalRAMPhase_isQueryBoundP_of_halts {r w T Q S : ℕ} {p : RAMProgram r}
    {post : List Bool → RAMSnapshot r → Prop} {snap : RAMSnapshot r} {bs : List Bool}
    (hH : RAMPhaseHaltsAt primSpec w RAMMacros.none p T Q S pqPrimAnsBudget post snap bs) :
    IsQueryBoundP (simulateQ kiImpl (kiEval w T p snap bs)) isR Q := by
  dsimp only [kiEval]
  cases hl : ramLoad w snap bs with
  | none => exfalso; obtain ⟨_, _, hEq, -⟩ := hH none (by simp [supportAnsAt, ramRunPhase, hl]); cases hEq
  | some c₀ =>
      have hc0q : c₀.queries = 0 := by unfold ramLoad at hl; dsimp only at hl; split_ifs at hl; cases hl; rfl
      unfold evalRAMPhase ramRunPhase; rw [hl]; dsimp only; rw [simulateQ_bind]
      refine (isQueryBoundP_bind (n := Q) (m := 0) ?_ fun o _ => by cases o <;> simp).mono (by omega)
      simpa [hc0q] using ramRunWithin_isQueryBoundP_of_halts T c₀ fun o ho => by
        obtain ⟨out, c_h, hEq, -, hQ, -⟩ := hH o (by simpa [supportAnsAt, kiImpl, ramRunPhase, hl] using ho)
        exact ⟨out, c_h, hEq, hQ⟩

private theorem advGameBounded_inl {S : Setup} {qrem n : ℕ} {rem : Fin 2 → ℕ}
    {u : unifSpec.Domain} {mx : (unifSpec + keyIndSpec S).Range (.inl u) → OracleComp (unifSpec + keyIndSpec S) Bool}
    (hB : AdvGameBounded (kiW S).game qrem rem n (OracleComp.queryBind (.inl u) mx))
    (v : (unifSpec + keyIndSpec S).Range (.inl u)) : AdvGameBounded (kiW S).game qrem rem n (mx v) :=
  ⟨by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hB.1).2 v,
   fun kk => by simpa [isGameKind] using ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hB.2.1 kk)).2 v, hB.2.2 v⟩

private theorem advGameBounded_inr_pos {S : Setup} {n : ℕ} {rem : Fin 2 → ℕ}
    {t : KeyIndQuery S} {mx : (unifSpec + keyIndSpec S).Range (.inr t) → OracleComp (unifSpec + keyIndSpec S) Bool}
    (hB : AdvGameBounded (kiW S).game 0 rem n (OracleComp.queryBind (.inr t) mx)) : False := by
  have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 hB.1).1; simp at h1

private theorem advGameBounded_inr_step {S : Setup} {qrem' n : ℕ} {rem : Fin 2 → ℕ}
    {t : KeyIndQuery S} {mx : (unifSpec + keyIndSpec S).Range (.inr t) → OracleComp (unifSpec + keyIndSpec S) Bool}
    (hB : AdvGameBounded (kiW S).game (qrem' + 1) rem n (OracleComp.queryBind (.inr t) mx)) :
    let kk : Fin 2 := keyIndQueryKind t
    0 < rem kk ∧ ((keyIndGame S).encQ t).length ≤ n ∧
    ∀ a, AdvGameBounded (kiW S).game qrem' (Function.update rem kk (rem kk - 1)) n (mx a) := by
  intro kk; have hk : (keyIndGame S).kind t = kk.val := rfl
  refine ⟨?_, hB.2.2.1, fun a => ⟨by simpa using ((isQueryBoundP_query_bind_iff _ _ _ _).1 hB.1).2 a,
    fun j => ?_, hB.2.2.2 a⟩⟩
  · have h1 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hB.2.1 kk)).1
    have hK : isGameKind (kiW S).game kk (.inr t) = true := by simp [isGameKind, kiW, shcrWire, hk]
    simp only [hK, not_true_eq_false, false_or] at h1; exact h1
  · have h2 := ((isQueryBoundP_query_bind_iff _ _ _ _).1 (hB.2.1 j)).2 a
    by_cases hj : j = kk
    · subst hj; simpa [isGameKind, kiW, shcrWire, hk, Function.update_self] using h2
    · have hK : isGameKind (kiW S).game j (.inr t) = false := by
        simp only [isGameKind, kiW, shcrWire, hk, decide_eq_false_iff_not]; exact fun hEq => hj (Fin.ext hEq.symm)
      simpa [hK, Function.update_of_ne hj] using h2

private theorem isQueryBoundP_of_stage1ChainHaltsAt {S : Setup} {w n nIO S_mem qTot : ℕ}
    {R : TwoStageRAMTransducer} {qI qCD qRes qFin qPre qPost : ℕ} {rem₀ : Fin 2 → ℕ} (h1 : 1 ≤ n)
    (hChain : clChainH S R w qTot rem₀ qI qCD qRes qFin (fun _ => qPre) (fun _ => qPost) n nIO S_mem)
    {x₁ x₂ : Bytes × Bytes} (hx₁ : (BitCodec.encode x₁).length ≤ nIO) (hx₂ : (BitCodec.encode x₂).length ≤ nIO)
    {oa' : OracleComp (unifSpec + keyIndSpec S) Bool} (hAGB : AdvGameBounded (kiW S).game qTot rem₀ n oa') :
    IsQueryBoundP (simulateQ kiImpl do
        let (_, mid) ← R.eval1Kernel w RAMMacros.none (kiW S) (fun _ => oa') x₁ qTot
        R.eval2Kernel w RAMMacros.none (kiW S) mid x₂ qTot) isR (qI + qTot * max qPre qPost + max qCD qRes + qFin) := by
  let s2L := kiPostLoop (S := S) w R.handlePostP (stepFuel w R.tPost R.tPostK (keyIndGame S))
  let s1L := kiPreLoop (S := S) w R.handlePreP (stepFuel w R.tPre R.tPreK (keyIndGame S)) R.chDoneP R.tCD
  have hStage2 : ∀ (oa2 : OracleComp (unifSpec + keyIndSpec S) Bool) {qrem f2 : ℕ} (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r), qrem ≤ f2 → AdvGameBounded (kiW S).game qrem rem n oa2 →
      clPostH S R w (fun _ => qPost) qFin n S_mem x₂ f2 rem snap →
      IsQueryBoundP (simulateQ kiImpl (do
        let (b2, snapF) ← s2L oa2 f2 snap
        let (outBits, _) ← kiEval w R.tFin R.finishP snapF ((kiW S).cAOut.encode b2 ++ (kiW S).cIn₂.encode x₂)
        pure ((kiW S).cOut.decodeOut outBits))) isR (qrem * qPost + qFin) := by
    intro oa2; induction oa2 using OracleComp.inductionOn with
    | pure b2 =>
        intro _ f2 _ _ _ _ hLoop
        simp only [s2L, runRAMHandleLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind]
        have hFin := match f2, hLoop with | 0, hL => hL b2 h1 | _ + 1, hL => hL.1 b2 h1
        exact (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hFin) (m := 0) fun _ _ => by simp).mono (by omega)
    | query_bind q _ ih =>
        intro qrem f2 rem snap hLe hB hLoop; rcases q with u | t
        · simp only [s2L, runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          exact isQueryBoundP_inl_bind u _ fun v => by
            simpa only [s2L, runRAMHandleLoop, simulateQ_bind] using ih v rem snap hLe (advGameBounded_inl hB v) hLoop
        · rcases qrem with _ | qrem'; · exact (advGameBounded_inr_pos hB).elim
          rcases f2 with _ | f2'; · omega
          obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB; have hPostH := hLoop.2 t (keyIndQueryKind t) rfl hrem hq
          simp only [s2L, runRAMHandleLoop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hPostH)
            (m := qrem' * qPost + qFin) fun pr hpr => ?_).mono (by dsimp only; rw [Nat.succ_mul]; omega)
          simpa only [s2L, runRAMHandleLoop, simulateQ_bind] using
            ih ((keyIndGame S).decR t pr.1) _ pr.2 (by omega) (hB' _) (evalRAMPhase_supportAnsAt_post hPostH pr hpr).2.2.2
  have hStage12 : ∀ (oa1 : OracleComp (unifSpec + keyIndSpec S) Bool) {qrem f1 : ℕ} (rem : Fin 2 → ℕ)
      (snap : RAMSnapshot R.r), qrem ≤ f1 → qrem ≤ qTot → AdvGameBounded (kiW S).game qrem rem n oa1 →
      clLoopH S R w qTot qCD qRes qFin (fun _ => qPre) (fun _ => qPost) n nIO S_mem f1 rem snap →
      IsQueryBoundP (simulateQ kiImpl (do let (_, mid) ← s1L oa1 f1 snap; R.eval2Kernel w RAMMacros.none (kiW S) mid x₂ qTot))
        isR (qrem * max qPre qPost + max qCD qRes + qFin) := by
    intro oa1; induction oa1 using OracleComp.inductionOn with
    | pure b1 =>
        intro _ f1 _ _ _ _ _ hLoop
        simp only [s1L, runRAMStage1Loop, OracleComp.construct_pure, bind_assoc, pure_bind,
          TwoStageRAMTransducer.eval2Kernel, simulateQ_bind]
        have hCD := match f1, hLoop with | 0, hL => hL b1 h1 | _ + 1, hL => hL.1 b1 h1
        refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hCD) (m := qFin) fun pr hpr => ?_).mono
          (by have := le_max_left qCD qRes; omega)
        exact (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts
          ((evalRAMPhase_supportAnsAt_post hCD pr hpr).2.2 x₂ hx₂)) (m := 0) fun _ _ => by simp).mono (by omega)
    | query_bind q mx ih =>
        intro qrem f1 rem snap hLe hLeTot hB hLoop; rcases q with u | t
        · simp only [s1L, runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          exact isQueryBoundP_inl_bind u _ fun v => by
            simpa only [s1L, runRAMStage1Loop, simulateQ_bind] using ih v rem snap hLe hLeTot (advGameBounded_inl hB v) hLoop
        · rcases qrem with _ | qrem'; · exact (advGameBounded_inr_pos hB).elim
          rcases f1 with _ | f1'; · omega
          obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB; have hPreH := hLoop.2 t (keyIndQueryKind t) rfl hrem hq
          simp only [s1L, runRAMStage1Loop, OracleComp.construct_query_bind, bind_assoc, simulateQ_bind]
          refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hPreH)
            (m := qrem' * max qPre qPost + max qCD qRes + qFin) fun ⟨out', snap'⟩ hpr => ?_).mono
            (by dsimp only; have := le_max_left qPre qPost; rw [Nat.succ_mul]; omega)
          have hCase := (evalRAMPhase_supportAnsAt_post hPreH (out', snap') hpr).2
          rcases out' with _ | ⟨b0, tl⟩
          · exact hCase.elim
          · cases b0 with
            | false =>
                simpa only [s1L, runRAMStage1Loop, simulateQ_bind] using
                  ih ((keyIndGame S).decR t tl) _ snap' (by omega) (by omega) (hB' _) hCase.2.2
            | true =>
                simp only [simulateQ_pure, pure_bind, TwoStageRAMTransducer.eval2Kernel, simulateQ_bind]
                have hResH := hCase.2 x₂ hx₂
                refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hResH)
                  (m := qrem' * qPost + qFin) fun pr1 hpr1 => ?_).mono
                  (by have := le_max_right qCD qRes; have := Nat.mul_le_mul_left qrem' (le_max_right qPre qPost); omega)
                simpa only [s2L, runRAMHandleLoop, simulateQ_bind, simulateQ_pure, kiW, shcrWire, kiEval] using
                  hStage2 (mx ((keyIndGame S).decR t pr1.1)) _ pr1.2 (by omega) (hB' _)
                    (evalRAMPhase_supportAnsAt_post hResH pr1 hpr1).2.2.2
  dsimp only [TwoStageRAMTransducer.eval1Kernel]; simp only [bind_assoc, simulateQ_bind]
  have hInitH := hChain x₁ hx₁
  refine (isQueryBoundP_bind (evalRAMPhase_isQueryBoundP_of_halts hInitH)
    (m := qTot * max qPre qPost + max qCD qRes + qFin) fun pr0 hpr0 => ?_).mono (by omega)
  simpa only [s1L, kiPreLoop, kiW, shcrWire, simulateQ_bind] using
    hStage12 oa' rem₀ pr0.2 le_rfl le_rfl hAGB (evalRAMPhase_supportAnsAt_post hInitH pr0 hpr0).2.2

private theorem clampShcr_hQCap {S : Setup} {b : QueryBudget} {w n : ℕ}
    (h : KiShcrWidthHyps S b w n) (h1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n)
    (x₁ x₂ : Bytes × Bytes) (hx₁ : (BitCodec.encode x₁).length ≤ keyIndNIO n)
    (hx₂ : (BitCodec.encode x₂).length ≤ keyIndNIO n)
    (oa' : OracleComp (unifSpec + keyIndSpec S) Bool)
    (hAGB : AdvGameBounded (kiW S).game b.q_total (keyIndKindCounts b) n oa') :
    IsQueryBoundP (simulateQ kiImpl do
        let (_, mid) ← (clTrans S b h.hw64 n).eval1Kernel w RAMMacros.none (kiW S) (fun _ => oa') x₁ b.q_total
        (clTrans S b h.hw64 n).eval2Kernel w RAMMacros.none (kiW S) mid x₂ b.q_total) isR (primQueryBudget S b) := by
  let hw0 := kiShcr_hw0 h.hw64; let Rd := canonKiShcrHR2 S b w hw0
  obtain ⟨-, -, -, qiPre, -, qiPost⟩ := kiShcr_queriesIn_loc S b hw0
  have hChain := clampShcr_chainHaltsAt_gen h hn hn_io (clCap S b n + 1) le_rfl
    ⟨_, _, _, _, fun _ => _, fun _ => _, le_rfl, le_rfl, le_rfl, le_rfl,
     fun _ _ _ _ => gq_of_static_loc hw0 Rd.handlePre _ qiPre le_rfl,
     fun _ _ _ _ => gq_of_static_loc hw0 Rd.handlePost _ qiPost le_rfl⟩
  exact (isQueryBoundP_of_stage1ChainHaltsAt h1 hChain hx₁ hx₂ hAGB).mono
    (canonKiShcrHR2_totalQueries_le S b hw0)

/-! ## §6. Direct `CoupPure` Honest `KemShCr` Equality (`clampShcr_kemShCr_eq`) -/

private theorem support_simulateQ_subset_supportWhere {ι : Type} {S₀ : OracleSpec ι}
    (P : ∀ q : S₀.Domain, S₀.Range q → Prop) (impl : QueryImpl (unifSpec + S₀) ProbComp)
    (hP : ∀ q a, a ∈ support (impl (.inr q)) → P q a) {α : Type} :
    ∀ (oa : OracleComp (unifSpec + S₀) α), support (simulateQ impl oa) ⊆ supportWhere P oa := by
  intro oa; induction oa using OracleComp.inductionOn with
  | pure _ => exact Set.Subset.rfl
  | query_bind q _ ih =>
      intro y hy; rw [simulateQ_bind, mem_support_bind_iff] at hy
      obtain ⟨v, hv, hyv⟩ := hy; rcases q with _ | gq
      · simp only [supportWhere, construct_query_bind, Set.mem_iUnion]; exact ⟨v, ih v hyv⟩
      · simp only [supportWhere, construct_query_bind, Set.mem_iUnion]
        rw [simulateQ_spec_query] at hv; exact ⟨v, hP gq v hv, ih v hyv⟩

private theorem evalRAMPhase_mem_support_elim {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {r w T : ℕ} (impl : QueryImpl (unifSpec + W) ProbComp)
    (p : RAMProgram r) (snap : RAMSnapshot r) (bs : List Bool) (pr : List Bool × RAMSnapshot r)
    (h : pr ∈ support (simulateQ impl (evalRAMPhase (spec := W) w RAMMacros.none p T snap bs))) :
    ∃ o ∈ support (simulateQ impl (ramRunPhase (spec := W) w RAMMacros.none p T snap bs)),
      pr = match o with | some (out, c) => (out, ⟨c.data, c.touched⟩) | none => ([], RAMSnapshot.empty r) := by
  unfold evalRAMPhase at h; rw [simulateQ_bind, mem_support_bind_iff] at h
  obtain ⟨o, ho, hp⟩ := h
  cases o <;> (simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hp; exact ⟨_, ho, hp⟩)

private theorem coupPure_congr {α β : Type} {Rel : α → β → Prop} {p₁ p₂ : ProbComp α} {q₁ q₂ : ProbComp β}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (hC : CoupPure Rel p₂ q₂) : CoupPure Rel p₁ q₁ := by
  subst hp; subst hq; exact hC

private abbrev honestWireImpl {w : ℕ} (hw0 : 0 < w) (P : Primitives) :
    QueryImpl (unifSpec + wireSpec (kiPrJ w hw0)) ProbComp :=
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  (primBaseImpl P) ∘ₛ (kiPrWS w hw0).wireIso.impl

section HonestStepSec

variable {w capAddr T_p : ℕ} {P : Primitives} {p : RAMProgram numRegs}
  {snap_c snap_o : RAMSnapshot numRegs} {bs : List Bool}
  {Γ : List (Ty pqAtomicSig)} {τ : Ty pqAtomicSig} {β : Type}

private theorem honest_supp_r0 (hw0 : 0 < w) (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBounded P) (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) (ρ : Env Γ)
    (m : τ.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    {PostRaw : List Bool → Prop} (hQin : QueriesIn (KiPrimInlTag tightWidths) cm)
    (hOK : kiPhaseOK hw0 p T_p snap_o bs cm ρ m Rel)
    (hTc : kiTchPost hw0 capAddr T_p p snap_o bs PostRaw) :
    letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
    ∀ o ∈ support (simulateQ (honestWireImpl hw0 P) (kiRunW hw0 p T_p snap_o bs)),
      ∃ out c_o, o = some (out, c_o) ∧ (∀ a ∈ c_o.touched, a < capAddr) ∧ PostRaw out ∧
        ∃ v ∈ supportWhere (KiHonPull hw0) (wireEval cm ρ),
          v ∈ gsupp (kiPrJ w hw0) kiAns (wireEval cm ρ) ∧ Rel (out, ⟨c_o.data, c_o.touched⟩) (m v) := by
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  intro o ho
  have hHonW : ∀ q a, a ∈ support (honestWireImpl hw0 P (.inr q)) → KiHonPull hw0 q a := fun ⟨g, x⟩ y hy => by
    simp only [honestWireImpl, QueryImpl.apply_compose,
      Computational.Proofs.WordRAM.Session.WireTransport.WireIso.impl, simulateQ_map,
      primBaseImpl, support_map, Set.mem_image] at hy
    obtain ⟨a', ha', rfl⟩ := hy
    rw [show simulateQ (QueryImpl.ofLift unifSpec ProbComp + primImpl P)
        (query (Sum.inr ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩))) =
        primImpl P ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩) by simp] at ha'
    exact ⟨a', ⟨P, hP, hSpqr, ha'⟩, rfl⟩
  have hoW := support_simulateQ_subset_supportWhere (KiHonPull hw0) (honestWireImpl hw0 P) hHonW _ ho
  have hHonPA : ∀ g x y, KiPrimInlTag tightWidths g → KiHonPull hw0 ⟨g, x⟩ y → kiAns g x y :=
    fun g x y hg ⟨a', ha', he⟩ => he ▸ kiShcr_honestAns_to_nativeAnsA hw0 g x a' hg ha'
  have hGQ := wireEval_queriesWithin (I := kiPrJ w hw0) (fun g x y => KiHonPull hw0 ⟨g, x⟩ y ∧ kiAns g x y)
    (fun g _ => KiPrimInlTag tightWidths g) (fun _ => 1) (fun _ => 0) cm ρ (compQFit_of_queriesIn _ cm hQin ρ)
  obtain ⟨hoAns, out, c_o, rfl, -, -, v, hvH, hvG, hRel⟩ :=
    phaseOKG_where_halts_and_sub_guarded (I := kiPrJ w hw0) w RAMMacros.none sEnc kiAns
      (fun g _ => KiPrimInlTag tightWidths g) p T_p (cm.queries (fun _ => 1) (fun _ => 0))
      snap_o bs cm ρ m Rel hOK (KiHonPull hw0) hHonPA hGQ o hoW
  obtain ⟨hT0, hPR⟩ := hTc hoAns; exact ⟨out, c_o, rfl, hT0, hPR, v, hvH, hvG, hRel⟩

private theorem honest_lift_eval {T₁ T₂ : ℕ} (hw0 : 0 < w) {p₁ p₂ : RAMProgram numRegs}
    {s₁ s₂ : RAMSnapshot numRegs}
    {R_run : Option (List Bool × RAMCfg numRegs) → Option (List Bool × RAMCfg numRegs) → Prop}
    {R_out : List Bool × RAMSnapshot numRegs → List Bool × RAMSnapshot numRegs → Prop}
    (hC : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      CoupPure R_run (simulateQ (honestWireImpl hw0 P) (kiRunW hw0 p₁ T₁ s₁ bs))
        (simulateQ (honestWireImpl hw0 P) (kiRunW hw0 p₂ T₂ s₂ bs)))
    (hImp : letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      ∀ o₁ o₂, R_run o₁ o₂ → o₂ ∈ support (simulateQ (honestWireImpl hw0 P) (kiRunW hw0 p₂ T₂ s₂ bs)) →
        ∃ out₁ c₁ out₂ c₂, o₁ = some (out₁, c₁) ∧ o₂ = some (out₂, c₂) ∧
          R_out (out₁, ⟨c₁.data, c₁.touched⟩) (out₂, ⟨c₂.data, c₂.touched⟩)) :
    CoupPure R_out (kiSim P (kiEval w T₁ p₁ s₁ bs)) (kiSim P (kiEval w T₂ p₂ s₂ bs)) := by
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  dsimp only [kiSim, kiEval, honestWireImpl, kiRunW] at hC hImp ⊢
  rw [evalRAMPhase_transport (kiPrWS w hw0).wireIso, evalRAMPhase_transport (kiPrWS w hw0).wireIso,
    ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  unfold evalRAMPhase; rw [simulateQ_bind, simulateQ_bind]; obtain ⟨J, hJ1, hJ2, hJR⟩ := hC
  have hC' : CoupPure
      (fun o₁ o₂ => R_run o₁ o₂ ∧ o₂ ∈ support (simulateQ ((primBaseImpl P) ∘ₛ (kiPrWS w hw0).wireIso.impl)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₂ T₂ s₂ bs)))
      (simulateQ ((primBaseImpl P) ∘ₛ (kiPrWS w hw0).wireIso.impl)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₁ T₁ s₁ bs))
      (simulateQ ((primBaseImpl P) ∘ₛ (kiPrWS w hw0).wireIso.impl)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none p₂ T₂ s₂ bs)) :=
    ⟨J, hJ1, hJ2, fun pr hpr => ⟨hJR pr hpr, by rw [← hJ2, support_map]; exact ⟨pr, hpr, rfl⟩⟩⟩
  exact CoupPure.bind hC' fun o₁ o₂ ⟨hR12, ho₂⟩ => by
    obtain ⟨out₁, c₁, out₂, c₂, rfl, rfl, hRo⟩ := hImp o₁ o₂ hR12 ho₂
    simp only [simulateQ_pure]; exact CoupPure.pure hRo

section HonestStep64

variable (hw64 : 64 ≤ w) (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
  (cm : Comp pqAtomicOps (kiPrJ w (kiShcr_hw0 hw64)) Γ τ) (ρ : Env Γ) (m : τ.denote → β)
  (Rel : List Bool × RAMSnapshot numRegs → β → Prop) {PostRaw : List Bool → Prop}
  (hQin : QueriesIn (KiPrimInlTag tightWidths) cm)
  {R_out : List Bool × RAMSnapshot numRegs → List Bool × RAMSnapshot numRegs → Prop}
include hP hSpqr hQin

private theorem honest_plain_step
    (hOK : kiPhaseOK (kiShcr_hw0 hw64) p T_p snap_o bs cm ρ m Rel)
    (hTc : kiTchPost (kiShcr_hw0 hw64) capAddr T_p p snap_o bs PostRaw)
    (hCapPos : 1 < capAddr) (hDes : HasDesPrologue p)
    (hAg : SnapAgree capAddr snap_c snap_o)
    (hPost : ∀ out (c_c c_o : RAMCfg numRegs) (v : τ.denote),
      SnapAgree capAddr ⟨c_c.data, c_c.touched⟩ ⟨c_o.data, c_o.touched⟩ → (∀ a ∈ c_o.touched, a < capAddr) →
      v ∈ gsupp (kiPrJ w (kiShcr_hw0 hw64)) kiAns (wireEval cm ρ) →
      Rel (out, ⟨c_o.data, c_o.touched⟩) (m v) → R_out (out, ⟨c_c.data, c_c.touched⟩) (out, ⟨c_o.data, c_o.touched⟩)) :
    CoupPure R_out (kiSim P (kiEval w T_p p snap_c bs)) (kiSim P (kiEval w T_p p snap_o bs)) := by
  let hw0 := kiShcr_hw0 hw64; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hRaw := honest_supp_r0 hw0 hP hSpqr cm ρ m Rel hQin hOK hTc
  exact honest_lift_eval hw0
    (plainPhase_agree_coup _ (fun _ => OracleComp.support_nonempty _) p bs hw64 hCapPos hDes hAg
      (fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩))
    (fun o₁ o₂ ⟨out, c_c, c_o, h1, h2, _, _, hAg'⟩ ho₂ => by
      obtain ⟨_, _, hEq, hTc, -, v, -, hvG, hRel⟩ := hRaw o₂ ho₂
      rw [h2] at hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      exact ⟨out, c_c, out, c_o, h1, h2, hPost out c_c c_o v hAg' hTc hvG hRel⟩)

private theorem honest_clamp_step {capVal : ℕ} {isPre isResume : Bool}
    (hOK : kiPhaseOK (kiShcr_hw0 hw64) p T_p snap_o bs cm ρ m Rel)
    (hTc : kiTchPost (kiShcr_hw0 hw64) capAddr T_p p snap_o bs PostRaw)
    (hCoup : let hw0 := kiShcr_hw0 hw64; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
      (∀ o ∈ support (simulateQ (honestWireImpl hw0 P) (kiRunW hw0 p T_p snap_o bs)),
        ∃ out c_o, o = some (out, c_o) ∧ ∀ a ∈ c_o.touched, a < capAddr) →
      CoupPure (fun o' o => ∃ out' c_end' out c_h, o' = some (out', c_end') ∧ o = some (out, c_h) ∧
          ClampPostRel T_p capAddr isPre isResume capVal out' c_end' out c_h)
        (simulateQ (honestWireImpl hw0 P) (kiRunW hw0 (clampPhase capAddr isPre isResume p) (T_p + 40) snap_c bs))
        (simulateQ (honestWireImpl hw0 P) (kiRunW hw0 p T_p snap_o bs)))
    (hPost : ∀ out' (c_end' : RAMCfg numRegs) out (c_o : RAMCfg numRegs) (v : τ.denote),
      ClampPostRel T_p capAddr isPre isResume capVal out' c_end' out c_o →
      (∀ a ∈ c_o.touched, a < capAddr) → PostRaw out →
      v ∈ supportWhere (KiHonPull (kiShcr_hw0 hw64)) (wireEval cm ρ) →
      v ∈ gsupp (kiPrJ w (kiShcr_hw0 hw64)) kiAns (wireEval cm ρ) →
      Rel (out, ⟨c_o.data, c_o.touched⟩) (m v) →
      R_out (out', ⟨c_end'.data, c_end'.touched⟩) (out, ⟨c_o.data, c_o.touched⟩)) :
    CoupPure R_out (kiSim P (kiEval w (T_p + 40) (clampPhase capAddr isPre isResume p) snap_c bs))
      (kiSim P (kiEval w T_p p snap_o bs)) := by
  let hw0 := kiShcr_hw0 hw64; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hRaw := honest_supp_r0 hw0 hP hSpqr cm ρ m Rel hQin hOK hTc
  exact honest_lift_eval hw0
    (hCoup fun o ho => by obtain ⟨out, c_o, hEq, hTc, -⟩ := hRaw o ho; exact ⟨out, c_o, hEq, hTc⟩)
    (fun o₁ o₂ ⟨out', c_end', out, c_h, h1, h2, hC⟩ ho₂ => by
      obtain ⟨_, _, hEq, hTc, hPR, v, hvH, hvG, hRel⟩ := hRaw o₂ ho₂
      rw [h2] at hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      exact ⟨out', c_end', out, c_h, h1, h2, hPost out' c_end' out c_h v hC hTc hPR hvH hvG hRel⟩)

end HonestStep64

end HonestStepSec

section HonestLoopSec

variable {S : Setup} {b : QueryBudget} {w n : ℕ}
  (h : KiShcrWidthHyps S b w n) (hn : n ≤ 2 ^ 20) (hn_io : n ≤ keyIndNIO n)

private def ClampMidRel (_ : Bytes) (m_c m_o : RAMTransducerMid (keyIndSpec S) Bool numRegs) : Prop :=
  let hw0 := kiShcr_hw0 h.hw64; let P0 := kiShcr_strongPhasesQ_at h hn hn_io
  match m_c, m_o with
  | .done b_c snap_c, .done b_o snap_o =>
      b_c = b_o ∧ SnapAgree (clCap S b n) snap_c snap_o ∧ (∀ a ∈ snap_o.touched, a < clCap S b n) ∧
      ∃ s, P0.InvD b_o snap_o s ∧ P0.ReachD b_o s
  | .paused t_c snap_c k_c, .paused t_o snap_o k_o =>
      ∃ (rem : Fin 2 → ℕ) (qrem : ℕ) (pv : (clRd S b hw0).π.denote) (s : (clRd S b hw0).σ.denote),
        t_c = t_o ∧ HEq k_c k_o ∧ qrem ≤ b.q_total ∧ (∀ a, AdvGameBounded (kiW S).game qrem rem n (k_o a)) ∧
        SnapAgree (clCap S b n) snap_c snap_o ∧ (∀ a ∈ snap_o.touched, a < clCap S b n) ∧
        P0.InvP rem t_o snap_o pv s ∧ P0.ReachP rem t_o pv s ∧ KiPauseHon32R hw0 pv ∧ KiStHon32R hw0 s ∧ hybridShcrAnsBudget S t_o = 2 ^ 15
  | _, _ => False

variable {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
include hP hSpqr

private theorem clampShcr_postLoop_coup (x₂ : Bytes × Bytes) :
    let hw0 := kiShcr_hw0 h.hw64; let P0 := kiShcr_strongPhasesQ_at h hn hn_io; let T_arm := clArm S b h.hw64 n
    ∀ (oa2 : OracleComp (unifSpec + keyIndSpec S) Bool) {qr f2 : ℕ} (rm : Fin 2 → ℕ)
      (sc so : RAMSnapshot numRegs) (st : (clRd S b hw0).σ.denote),
      qr ≤ f2 → AdvGameBounded (kiW S).game qr rm n oa2 →
      SnapAgree (clCap S b n) sc so → (∀ a ∈ so.touched, a < clCap S b n) →
      P0.Inv₂ x₂ f2 rm so st → P0.Reach₂ x₂ f2 rm st → KiStHon32R hw0 st →
      CoupPure (fun x y => x.1 = y.1 ∧ SnapAgree (clCap S b n) x.2 y.2 ∧ (∀ a ∈ y.2.touched, a < clCap S b n) ∧
          ∃ k' rm' s', P0.Inv₂ x₂ k' rm' y.2 s' ∧ P0.Reach₂ x₂ k' rm' s')
        (kiSim P (kiPostLoop w (clampPhase (clCap S b n) false false T_arm.handlePostP)
          (fun t => stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S) t + 40) oa2 f2 sc))
        (kiSim P (kiPostLoop w T_arm.handlePostP (stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S)) oa2 f2 so)) := by
  intro hw0 P0 T_arm oa2; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨-, -, -, -, hDesPost⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨-, -, -, -, -, qiPost⟩ := kiShcr_queriesIn_loc S b hw0
  obtain ⟨-, -, -, hHonPost⟩ := kiShcr_honestStep32_at_R h hn
  have hTch := kiShcr_touched_at h hn hn_io
  induction oa2 using OracleComp.inductionOn with
  | pure _ =>
      intro _ f2 rm _ _ st _ _ hAg2 hTo2 hI2 hRc2 _
      simp only [kiSim, runRAMHandleLoop, OracleComp.construct_pure, simulateQ_pure]
      exact CoupPure.pure ⟨rfl, hAg2, hTo2, f2, rm, st, hI2, hRc2⟩
  | query_bind q _ ih =>
      intro qr f2 rm sc so st hLe2 hB2 hAg2 hTo2 hI2 hRc2 hsH2; rcases q with _ | t
      · simp only [kiSim, runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind, primBaseImpl]
        exact CoupPure.bind (coupPure_refl_mem _) fun v _ ⟨rfl, _⟩ =>
          ih v rm sc so st hLe2 (advGameBounded_inl hB2 v) hAg2 hTo2 hI2 hRc2 hsH2
      · rcases qr with _ | qr'; · exact (advGameBounded_inr_pos hB2).elim
        rcases f2 with _ | f2'; · omega
        set kk : Fin 2 := keyIndQueryKind t; have hk : (keyIndGame S).kind t = kk.val := rfl
        obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB2
        simp only [kiSim, runRAMHandleLoop, OracleComp.construct_query_bind, simulateQ_bind]
        refine CoupPure.bind (honest_clamp_step (isPre := false) (isResume := false) (capVal := hybridShcrAnsBudget S t)
          h.hw64 hP hSpqr _ _ _ _ qiPost (P0.post x₂ f2' rm so st t kk hk hrem hq hI2 hRc2)
          (fun ho => hTch.2.2.2.2.2.2 x₂ f2' rm so st t kk hk hrem hq hI2 hRc2 hTo2 ho)
          (fun hRaw => clampPhase_agree_coup_query _ (fun _ => OracleComp.support_nonempty _) (isPre := false)
            (T := stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S) t) T_arm.handlePostP t h.hw64 hCapFit hCapPos hDesPost hAg2 hRaw)
          (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree (clCap S b n) pr_c.2 pr_o.2 ∧
            (∀ a ∈ pr_o.2.touched, a < clCap S b n) ∧
            ∃ s', P0.Inv₂ x₂ f2' (Function.update rm kk (rm kk - 1)) pr_o.2 s' ∧
              P0.Reach₂ x₂ f2' (Function.update rm kk (rm kk - 1)) s' ∧ KiStHon32R hw0 s')
          (fun _ _ _ _ v hC hTc hPR hvH hvG hRel => by
            have h32 := hHonPost st t hq hsH2 v hvH hvG
            exact ⟨hC.2.2.2.1 (by rw [hPR, hRel.1]; exact h32.1),
              hC.2.2.1, hTc, v.2, hRel.2, P0.reachPost x₂ f2' rm st t kk hk hrem hq hRc2 v hvG, h32.2⟩))
          fun pr_c pr_o ⟨hOutEq, hAg', hTc, s', hI', hRc', hsH'⟩ => by
            rw [hOutEq]; exact ih _ _ pr_c.2 pr_o.2 s' (by omega) (hB' _) hAg' hTc hI' hRc' hsH'

private theorem clampShcr_stage1Loop_coup :
    let hw0 := kiShcr_hw0 h.hw64; let P0 := kiShcr_strongPhasesQ_at h hn hn_io; let T_arm := clArm S b h.hw64 n
    ∀ (oa1 : OracleComp (unifSpec + keyIndSpec S) Bool) {qrem f1 : ℕ} (rem : Fin 2 → ℕ)
      (snap_c snap_o : RAMSnapshot numRegs) (s : (clRd S b hw0).σ.denote),
      qrem ≤ f1 → qrem ≤ b.q_total → AdvGameBounded (kiW S).game qrem rem n oa1 →
      SnapAgree (clCap S b n) snap_c snap_o → (∀ a ∈ snap_o.touched, a < clCap S b n) →
      P0.Inv₁ f1 rem snap_o s → P0.Reach₁ f1 rem s → KiStHon32R hw0 s →
      CoupPure (fun x y => x.1 = y.1 ∧ ClampMidRel h hn hn_io x.1 x.2 y.2)
        (kiSim P (kiPreLoop w (clampPhase (clCap S b n) true false T_arm.handlePreP)
          (fun t => stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S) t + 40) T_arm.chDoneP T_arm.tCD oa1 f1 snap_c))
        (kiSim P (kiPreLoop w T_arm.handlePreP (stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S))
          T_arm.chDoneP T_arm.tCD oa1 f1 snap_o)) := by
  intro hw0 P0 T_arm oa1; letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨hDesCD, -, -, hDesPre, -⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨-, qiCD, -, qiPre, -, -⟩ := kiShcr_queriesIn_loc S b hw0
  obtain ⟨-, hHonPre, -, -⟩ := kiShcr_honestStep32_at_R h hn
  have hTch := kiShcr_touched_at h hn hn_io
  induction oa1 using OracleComp.inductionOn with
  | pure b1 =>
      intro _ f1 rem _ snap_o s _ _ _ hAg hTo hI hRc _
      simp only [kiSim, kiPreLoop, runRAMStage1Loop, OracleComp.construct_pure, simulateQ_bind, simulateQ_pure]
      refine CoupPure.bind (honest_plain_step h.hw64 hP hSpqr _ _ _ _ qiCD
        (P0.cd f1 rem snap_o s hI hRc b1) (fun ho => hTch.2.1 f1 rem snap_o s hI hRc hTo b1 ho) hCapPos hDesCD hAg
        (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree (clCap S b n) pr_c.2 pr_o.2 ∧
          (∀ a ∈ pr_o.2.touched, a < clCap S b n) ∧ ∃ s1, P0.InvD b1 pr_o.2 s1 ∧ P0.ReachD b1 s1)
        (fun _ _ _ v hAg' hTc hvG hRel => ⟨rfl, hAg', hTc, s, hRel.2, P0.reachCD f1 rem s b1 hRc v hvG⟩))
        fun _ _ ⟨hOutEq, hAg', hTc, s1, hID, hRD⟩ => by rw [hOutEq]; exact CoupPure.pure ⟨rfl, rfl, hAg', hTc, s1, hID, hRD⟩
  | query_bind q _ ih =>
      intro qrem f1 rem snap_c snap_o s hLe hLeTot hB hAg hTo hI hRc hsH; rcases q with _ | t
      · simp only [kiSim, kiPreLoop, runRAMStage1Loop, OracleComp.construct_query_bind, simulateQ_bind, primBaseImpl]
        exact CoupPure.bind (coupPure_refl_mem _) fun v _ ⟨rfl, _⟩ =>
          ih v rem snap_c snap_o s hLe hLeTot (advGameBounded_inl hB v) hAg hTo hI hRc hsH
      · rcases qrem with _ | qrem'; · exact (advGameBounded_inr_pos hB).elim
        rcases f1 with _ | f1'; · omega
        set kk : Fin 2 := keyIndQueryKind t; have hk : (keyIndGame S).kind t = kk.val := rfl
        obtain ⟨hrem, hq, hB'⟩ := advGameBounded_inr_step hB
        simp only [kiSim, kiPreLoop, runRAMStage1Loop, OracleComp.construct_query_bind, simulateQ_bind]
        refine CoupPure.bind (honest_clamp_step (isPre := true) (isResume := false) (capVal := hybridShcrAnsBudget S t + 1)
          h.hw64 hP hSpqr _ _ _ _ qiPre (P0.pre f1' rem snap_o s t kk hk hrem hq hI hRc)
          (fun ho => hTch.2.2.2.1 f1' rem snap_o s t kk hk hrem hq hI hRc hTo ho)
          (fun hRaw => clampPhase_agree_coup_query _ (fun _ => OracleComp.support_nonempty _) (isPre := true)
            (T := stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S) t) T_arm.handlePreP t h.hw64 hCapFit hCapPos hDesPre hAg hRaw)
          (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree (clCap S b n) pr_c.2 pr_o.2 ∧
            (∀ a ∈ pr_o.2.touched, a < clCap S b n) ∧
            ∃ v, PreRel (canonKiShcrHR2 S b w hw0) t (keyIndGame S) (kiW S).cCh
                (P0.Inv₁ f1' (Function.update rem kk (rem kk - 1)))
                (P0.InvP (Function.update rem kk (rem kk - 1)) t) pr_o v ∧
              (match v with
              | .inl (_, s') => P0.Reach₁ f1' (Function.update rem kk (rem kk - 1)) s'
              | .inr (_, pv, s') => P0.ReachP (Function.update rem kk (rem kk - 1)) t pv s') ∧
              (match v with
              | .inl (r, s') => (BitCodec.encode ((pqKeyIndCodec S).rdec t r)).length ≤ hybridShcrAnsBudget S t ∧ KiStHon32R hw0 s'
              | .inr (_, pv, s') => KiPauseHon32R hw0 pv ∧ KiStHon32R hw0 s' ∧ hybridShcrAnsBudget S t = 2 ^ 15))
          (fun out' _ out _ v hC hTc hPR hvH hvG hRel => by
            have h32 := hHonPre s t hq hsH v hvH hvG
            have hOutEq : out' = out := by
              rcases v with ⟨r, s'⟩ | ⟨ch, pv, s'⟩
              · obtain ⟨resp, rfl, hDec, -⟩ := hRel
                exact hC.2.2.2.1 (by simp only [List.length_cons]; rw [show resp = BitCodec.encode ((keyIndGame S).decR t resp) from hPR, hDec]; have := h32.1; omega)
              · obtain ⟨_, rfl, -, -⟩ := hRel
                have hPostPre := hC.2.2.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hPostPre; exact hPostPre
            exact ⟨hOutEq, hC.2.2.1, hTc, v, hRel, P0.reachPre f1' rem s t kk hk hrem hq hRc v hvG, h32⟩))
          fun pr_c pr_o ⟨hOutEq, hAg', hTc, v, hRel, hRch, h32⟩ => by
            rw [hOutEq]
            rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
            · obtain ⟨resp, hEqR', -, hInv1⟩ := hRel; rw [hEqR']
              exact ih ((keyIndGame S).decR t resp) _ pr_c.2 pr_o.2 s' (by omega) (by omega) (hB' _) hAg' hTc hInv1 hRch h32.2
            · obtain ⟨_, hEqR', -, hInvP⟩ := hRel; rw [hEqR']; simp only [simulateQ_pure]
              exact CoupPure.pure ⟨rfl, Function.update rem kk (rem kk - 1), qrem', pv, s',
                rfl, HEq.rfl, by omega, hB', hAg', hTc, hInvP, hRch, h32.1, h32.2.1, h32.2.2⟩

end HonestLoopSec

private theorem clampShcr_kemShCr_eq {S : Setup} {b : QueryBudget} {w n : ℕ}
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (A : BoundedAdv (KeyIndAdversary S) b) (hFit : AllGameQueriesFit n A.1.run) :
    KemShCr P (shcrAdvOf w (clR0 S b w n) (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)) =
      KemShCr P (shcrAdvOf w (clTrans S b hs.1.1 n) (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)) := by
  let h := KiShcrWidthHyps.ofUnboundedSide hs hb
  have hn : n ≤ 2 ^ 20 := hs.2.2.1; have hn_io : n ≤ keyIndNIO n := keyIndNIO_ge_n n
  have hAGB := keyIndBoundedAdv_advGameBounded A hFit
  let R' := clTrans S b h.hw64 n; let hw0 := kiShcr_hw0 h.hw64
  let P0 := kiShcr_strongPhasesQ_at h hn hn_io; let T_arm := clArm S b h.hw64 n
  obtain ⟨hCapPos, hCapFit⟩ := canonSpace_add_one_lt_two_pow_w h
  obtain ⟨-, hDesFin, hDesRes, -, -⟩ := kiShcr_arm2T_hasDesPrologue S b h.hw64 n
  obtain ⟨qiI, -, qiFin, -, qiRes, -⟩ := kiShcr_queriesIn_loc S b hw0
  obtain ⟨hHonI, -, hHonRes, -⟩ := kiShcr_honestStep32_at_R h hn
  have hTch := kiShcr_touched_at h hn hn_io
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hWireLe : ramWireMin ≤ keyIndNIO n := by have := hs.2.1; unfold ramWireMin at this ⊢; unfold keyIndNIO; omega
  rw [shcrAdvOf_eq_uncapped hP hSpqr hWireLe (clR0 S b w n) (keyIndGame S) A.1.run (fun x₁ x₂ hx₁ hx₂ =>
        (kiShcrQC_closed S b w n hs hb).queryCaps x₁ x₂ hx₁ hx₂ A.1.run hAGB (keyIndAdvOK_clampBudget A.2)),
      shcrAdvOf_eq_uncapped hP hSpqr hWireLe R' (keyIndGame S) A.1.run (fun x₁ x₂ hx₁ hx₂ =>
        clampShcr_hQCap h (by have := hs.2.1; change 2 ^ 16 ≤ n at this; omega) hn hn_io x₁ x₂ hx₁ hx₂ A.1.run hAGB),
      congrArg (fun R => KemShCr P (shcrUncapped w R (keyIndGame S) A.1.run b.q_total (primQueryBudget S b))) (headline_shcr_eq_arm2T S b h.hw64 n)]
  symm
  obtain ⟨hPInit, hPCD, hPFin, hPPre, hPRes, hPPost⟩ := clampShcr_proj_eq S b h.hw64 n
  refine kemShCr_eq_of_primBaseImpl_coup P _ _ (ClampMidRel h hn hn_io) ?_ ?_
  · intro pk sk hks
    have hx₁ : ((kiW S).cIn₁.encode (pk, sk)).length ≤ keyIndNIO n := le_trans (shcr_in1_honest_and_len hP hks).2 hWireLe
    dsimp only [shcrUncapped, TwoStageRAMTransducer.eval1Kernel, kiSim]
    refine coupPure_congr (simulateQ_bind _ _ _) (simulateQ_bind _ _ _) ?_
    have hInitEq : kiSim P (kiEval w R'.tInit R'.initP (RAMSnapshot.empty R'.r) ((kiW S).cIn₁.encode (pk, sk))) =
        kiSim P (kiEval w T_arm.tInit T_arm.initP (RAMSnapshot.empty T_arm.r) ((kiW S).cIn₁.encode (pk, sk))) :=
      congrArg (kiSim P) (congrArg₂ (fun p t => kiEval w t p (RAMSnapshot.empty numRegs) ((kiW S).cIn₁.encode (pk, sk)))
        hPInit.1 hPInit.2)
    have hRawI := honest_supp_r0 hw0 hP hSpqr _ _ _ _ qiI (P0.init (pk, sk) hx₁)
      (fun ho => ⟨hTch.1 (pk, sk) hx₁ ho, trivial⟩)
    refine CoupPure.bind (coupPure_congr hInitEq rfl (coupPure_refl_mem _))
      fun (pr₀ : List Bool × RAMSnapshot numRegs) _ ⟨hPrEq, hpr₀⟩ => ?_
    subst hPrEq
    have hTransI : kiSim P (kiEval w T_arm.tInit T_arm.initP (RAMSnapshot.empty numRegs) ((kiW S).cIn₁.encode (pk, sk))) =
        simulateQ (honestWireImpl hw0 P) (evalRAMPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none
          T_arm.initP T_arm.tInit (RAMSnapshot.empty numRegs) ((kiW S).cIn₁.encode (pk, sk))) := by
      dsimp only [kiSim, kiEval, honestWireImpl]
      exact (congrArg (simulateQ (primBaseImpl P))
        (evalRAMPhase_transport (kiPrWS w hw0).wireIso w RAMMacros.none T_arm.initP T_arm.tInit
          (RAMSnapshot.empty numRegs) ((kiW S).cIn₁.encode (pk, sk)))).trans (QueryImpl.simulateQ_compose _ _ _).symm
    obtain ⟨o0, ho0, hpr0'⟩ := evalRAMPhase_mem_support_elim (r := numRegs) _ T_arm.initP _ _ pr₀ (hTransI ▸ hpr₀)
    obtain ⟨_, c0, rfl, hT0, -, v0, -, hv0G, hRel0⟩ := hRawI o0 ho0; subst hpr0'
    have hL1Eq : kiPreLoop w R'.handlePreP (stepFuel w R'.tPre R'.tPreK (keyIndGame S)) R'.chDoneP R'.tCD A.1.run b.q_total (snapOf c0) =
        kiPreLoop w (clampPhase (clCap S b n) true false T_arm.handlePreP)
          (fun t => stepFuel w T_arm.tPre T_arm.tPreK (keyIndGame S) t + 40) T_arm.chDoneP T_arm.tCD A.1.run b.q_total (snapOf c0) := by
      dsimp only [R', T_arm]; rw [hPPre.1, funext hPPre.2, hPCD.1, hPCD.2]; rfl
    exact coupPure_congr (congrArg (kiSim P) hL1Eq) rfl
      (clampShcr_stage1Loop_coup h hn hn_io hP hSpqr A.1.run (keyIndKindCounts b)
        ⟨c0.data, c0.touched⟩ ⟨c0.data, c0.touched⟩ v0.2 le_rfl le_rfl hAGB (snapAgree_refl hT0) hT0
        hRel0.2 (P0.reachInit (pk, sk) hx₁ v0 hv0G) (hHonI (pk, sk) v0 hv0G))
  · intro _ _ _ st_c st_o _ ss ct _ _ hMid _ hEnc
    have hx₂ : ((kiW S).cIn₂.encode (ss, ct)).length ≤ keyIndNIO n := le_trans (shcr_in2_honest_and_len hP hEnc).2 hWireLe
    have hFinCoup : ∀ {snap_c snap_o : RAMSnapshot numRegs} {bs : List Bool} {ρ : Env _}
        {Rel : List Bool × RAMSnapshot numRegs → Bytes → Prop} {PostRaw : List Bool → Prop},
        SnapAgree (clCap S b n) snap_c snap_o →
        kiPhaseOK hw0 T_arm.finishP T_arm.tFin snap_o bs (canonKiShcrHR2 S b w hw0).finish ρ id Rel →
        kiTchPost hw0 (clCap S b n) T_arm.tFin T_arm.finishP snap_o bs PostRaw →
        CoupPure (· = ·)
          (kiSim P (kiEval w T_arm.tFin T_arm.finishP snap_c bs) >>= fun x => kiSim P (pure ((kiW S).cOut.decodeOut x.1)))
          (kiSim P (kiEval w T_arm.tFin T_arm.finishP snap_o bs) >>= fun x => kiSim P (pure ((kiW S).cOut.decodeOut x.1))) :=
      fun hAg hOK hTc =>
        CoupPure.bind (honest_plain_step h.hw64 hP hSpqr _ _ _ _ qiFin hOK hTc hCapPos hDesFin hAg
          (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1) (fun _ _ _ _ _ _ _ _ => rfl)) fun _ _ hEqO => by
          dsimp only [kiSim]; simp only [simulateQ_pure]; rw [hEqO]; exact CoupPure.pure rfl
    refine CoupPure.eq ?_
    cases st_c with
    | done b_c snap_c =>
        cases st_o with
        | paused _ _ _ => exact hMid.elim
        | done b_o snap_o =>
            obtain ⟨rfl, hAg, hTo, s, hID, hRD⟩ := hMid
            dsimp only [shcrUncapped, TwoStageRAMTransducer.eval2Kernel, kiSim]; rw [hPFin.1, hPFin.2, simulateQ_bind, simulateQ_bind]
            exact hFinCoup hAg (P0.done b_c snap_o s hID hRD (ss, ct) hx₂)
              (fun ho => hTch.2.2.1 b_c snap_o s hID hRD hTo (ss, ct) hx₂ ho)
    | paused t_c snap_c k_c =>
        cases st_o with
        | done _ _ => exact hMid.elim
        | paused t_o snap_o k_o =>
            obtain ⟨rem, qrem, pv, s, rfl, hKeq, hQle, hBk, hAg, hTo, hIP, hRP, hpH, hsH, hBud⟩ := hMid
            cases hKeq
            dsimp only [shcrUncapped, TwoStageRAMTransducer.eval2Kernel, kiSim]; simp only [simulateQ_bind]; rw [hPRes.1, hPRes.2]
            refine CoupPure.bind (honest_clamp_step (isPre := false) (isResume := true) (capVal := 2 ^ 15)
              h.hw64 hP hSpqr _ _ _ _ qiRes (P0.res rem t_c snap_o pv s hIP hRP (ss, ct) hx₂)
              (fun ho => hTch.2.2.2.2.1 rem t_c snap_o pv s hIP hRP hTo (ss, ct) hx₂ ho)
              (fun hRaw => clampPhase_agree_coup_resume _ (fun _ => OracleComp.support_nonempty _) (T := T_arm.tRes)
                T_arm.resumeP _ h.hw64 hCapFit hCapPos hDesRes hAg hRaw)
              (R_out := fun pr_c pr_o => pr_c.1 = pr_o.1 ∧ SnapAgree (clCap S b n) pr_c.2 pr_o.2 ∧
                (∀ a ∈ pr_o.2.touched, a < clCap S b n) ∧
                ∃ s1, P0.Inv₂ (ss, ct) b.q_total rem pr_o.2 s1 ∧ P0.Reach₂ (ss, ct) b.q_total rem s1 ∧ KiStHon32R hw0 s1)
              (fun _ _ _ _ v hC hTc hPR hvH hvG hRel => by
                have h32 := hHonRes pv s t_c (ss, ct) hsH hpH hBud v hvH hvG
                exact ⟨hC.2.2.2.1 (by rw [hPR, hRel.1, ← hBud]; exact h32.1),
                  hC.2.2.1, hTc, v.2, hRel.2, P0.reachRes rem t_c pv s hRP (ss, ct) hx₂ v hvG, h32.2⟩))
              fun pr_c pr_o ⟨hOutEq, hAg1, hTc1, s1, hI1, hRc1, hsH1⟩ => ?_
            have hPostLoopEq : kiPostLoop w R'.handlePostP (stepFuel w R'.tPost R'.tPostK (keyIndGame S))
                  (k_c ((keyIndGame S).decR t_c pr_o.1)) b.q_total pr_c.2 =
                kiPostLoop w (clampPhase (clCap S b n) false false T_arm.handlePostP)
                  (fun t => stepFuel w T_arm.tPost T_arm.tPostK (keyIndGame S) t + 40)
                  (k_c ((keyIndGame S).decR t_c pr_o.1)) b.q_total pr_c.2 := by
              dsimp only [R', T_arm]; rw [hPPost.1, funext hPPost.2]; rfl
            rw [hOutEq]
            refine CoupPure.bind (coupPure_congr (congrArg (kiSim P) hPostLoopEq) rfl
                (clampShcr_postLoop_coup h hn hn_io hP hSpqr (ss, ct)
                  (k_c ((keyIndGame S).decR t_c pr_o.1)) rem pr_c.2 pr_o.2 s1 hQle (hBk _) hAg1 hTc1 hI1 hRc1 hsH1))
              fun f_c f_o ⟨hBEq, hAg2, hTc2, k', rm', s', hI2, hRc2⟩ => ?_
            rw [hBEq, hPFin.1, hPFin.2]
            exact hFinCoup hAg2 (P0.postFin (ss, ct) k' rm' f_o.2 s' hI2 hRc2 f_o.1)
              (fun ho => hTch.2.2.2.2.2.1 (ss, ct) k' rm' f_o.2 s' hI2 hRc2 hTc2 f_o.1 ho)

end HaveILetISec

/-! ## §7. Tight `2 ^ 27` Hybrid `shcr` Native Linker (`hybrid_shcr_link_tight`) -/

/-- **Tight `2 ^ 27` hybrid `shcr` native linker** at `ansA := hybridShcrAnsBudget S`,
`nIO := keyIndNIO n`, with `0 B` diff across `Computational/Proofs/WordRAM/Link/**`. -/
theorem hybrid_shcr_link_tight
    {S : Setup} {P : Primitives} {b : QueryBudget} {w n T_A D_A : ℕ}
    (hs : UnboundedSide S b w n) (hb : KeyIndBudgetClamped b)
    (hP : CryptoWellFormedPrimitivesδ P) (hSpqr : SpqrOutBounded P)
    (hOK : RAMWidthOK w (16 * pqxdhAddrBudget S b T_A (keyIndNIO n)) (keyIndNIO n))
    (hDA : Fits w D_A) (A : BoundedAdv (KeyIndAdversary S) b)
    (hA : GameAdvRAMWithinBudget (keyIndSpec S) w n (hybridShcrAnsBudget S)
      T_A b.q_total D_A A.1.run) :
    let R_shcr := (canonKeyIndHeadlineRedsT S b w n).shcr
    ∃ shcrNat : KemShCrAdv,
      (shcrNat.Bounded ∧ shcrNat.q_prim ≤ primQueryBudget S b) ∧
      KemShCrNativeRAMWithin w (2 * pqxdhTimeH S b b.q_ro T_A (keyIndNIO n))
        (pqxdhDescH (2 ^ 27) D_A) shcrNat ∧
      KemShCr P (shcrAdvOf w R_shcr (keyIndGame S) A.1.run b.q_total (primQueryBudget S b)) ≤
        KemShCr P shcrNat := by
  intro R_shcr
  let R0 := clR0 S b w n; let R' := clTrans S b hs.1.1 n
  have hR0T : R_shcr = R0 := canonKeyIndHeadlineRedsT_shcr_eq S b hs.1.1 n
  let h := KiShcrWidthHyps.ofUnboundedSide hs hb
  have hn_io : n ≤ keyIndNIO n := keyIndNIO_ge_n n
  have hCapLt192 : clCap S b n < 2 ^ 192 :=
    lt_of_lt_of_le (canonSpace_lt_two_pow_w_of_ramWidthOK h.widthOK) (Nat.pow_le_pow_right (by decide) hs.1.2)
  obtain ⟨⟨_, r_A, p_A, dAOut, hBitsA, hRunA0⟩, hFit⟩ := hA
  have hRunA := hRunA0 () (by decide)
  have hPLen : p_A.length < 2 ^ w := p_length_lt_pow_of_bits p_A hDA (by omega)
  let dAnsBits := BitCodec.encode KeyIndResponse.noneResp
  let dCh : Bytes := []; let dOut : Bytes := []
  let T_H := pqxdhTimeH S b b.q_ro T_A (keyIndNIO n)
  let P_lk := mkPrimLink2Params w n (keyIndNIO n) b.q_total (primQueryBudget S b)
    dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut)
  let T_unif := pqCanonTUnif S b (keyIndNIO n) + 80 * (b.q_total + 1)
  let T_split := pqCanonTSplit S b b.q_ro (keyIndNIO n) + 80 * (b.q_total + 1)
  have hF0 := ki_shcr_fuels_ok S b hs (canonKeyIndSplitNums S b) (canonKeyIndSplitOK S b).shcr
  have hEqR : R0 = (keyIndPqMFRedsOf S b hs.1.1 n (canonKeyIndHeadlineFuels S b n)).shcr :=
    congrArg (·.shcr) (canonKeyIndHeadlineReds_of_ge64 S b hs.1.1 n)
  have hF : R0.tPre ≤ pqCanonTUnif S b (keyIndNIO n) ∧
      R0.tPost ≤ pqCanonTUnif S b (keyIndNIO n) ∧
      R0.tInit + R0.tCD + R0.tRes + R0.tFin + b.q_total * max R0.tPre R0.tPost ≤ pqCanonTUnif S b (keyIndNIO n) ∧
      (R0.tPreK.length = 2 ∧ R0.tPostK.length = 2 ∧
        R0.tInit + R0.tCD + R0.tRes + R0.tFin +
          ∑ k : Fin 2, keyIndKindCounts b k * (max (R0.tPreK.getD k.val 0) (R0.tPostK.getD k.val 0) + ramKindIO w n) ≤
          pqCanonTSplit S b b.q_ro (keyIndNIO n)) := by
    rw [hEqR]; exact hF0
  have hTotUnif : R'.tInit + R'.tCD + R'.tRes + R'.tFin + b.q_total * max R'.tPre R'.tPost ≤ T_unif := by
    dsimp only [R', clTrans, clampShcrTransducer, T_unif]; change R0.tInit + R0.tCD + (R0.tRes + 40) + R0.tFin + b.q_total * max (R0.tPre + 40) (R0.tPost + 40) ≤ _
    rw [show max (R0.tPre + 40) (R0.tPost + 40) = max R0.tPre R0.tPost + 40 by omega, Nat.mul_add]
    have := hF.2.2.1; omega
  have hKind2 : R'.tPreK.length = 2 ∧ R'.tPostK.length = 2 ∧
      R'.tInit + R'.tCD + R'.tRes + R'.tFin +
        ∑ k : Fin 2, keyIndKindCounts b k * (max (R'.tPreK.getD k.val 0) (R'.tPostK.getD k.val 0) + ramKindIO w n) ≤ T_split := by
    obtain ⟨hL1, hL2, hSum0⟩ := hF.2.2.2
    refine ⟨by simpa [R', clTrans, clampShcrTransducer, R0] using hL1,
      by simpa [R', clTrans, clampShcrTransducer, R0] using hL2, ?_⟩
    dsimp only [R', clTrans, clampShcrTransducer, T_split]; dsimp only [R0] at hL1 hL2 hSum0
    have hGet : ∀ (l : List ℕ) k, k < l.length → (l.map (· + 40)).getD k 0 = l.getD k 0 + 40 :=
      fun l k hk => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hK : ∀ i : Fin 2, keyIndKindCounts b i * (max ((clR0 S b w n).tPreK.getD i.val 0 + 40)
          ((clR0 S b w n).tPostK.getD i.val 0 + 40) + ramKindIO w n) =
        keyIndKindCounts b i * (max ((clR0 S b w n).tPreK.getD i.val 0) ((clR0 S b w n).tPostK.getD i.val 0) +
          ramKindIO w n) + keyIndKindCounts b i * 40 := fun i => by
      rw [show max ((clR0 S b w n).tPreK.getD i.val 0 + 40) ((clR0 S b w n).tPostK.getD i.val 0 + 40) =
            max ((clR0 S b w n).tPreK.getD i.val 0) ((clR0 S b w n).tPostK.getD i.val 0) + 40 by omega]; ring
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hSum0 ⊢
    rw [hGet _ 0 (by omega), hGet _ 0 (by omega), hGet _ 1 (by omega), hGet _ 1 (by omega)]
    have hK0 := hK 0; have hK1 := hK 1; dsimp only [Fin.val_zero, Fin.val_one] at hK0 hK1
    have : keyIndKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
    have : keyIndKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _; omega
  have hCapLeS : clCap S b n + 1 ≤ min T_unif T_split + keyIndNIO n + 2 := by
    dsimp only [clCap, T_unif, T_split]; unfold canonSpace
    generalize pqCanonTUnif S b (keyIndNIO n) = u
    generalize pqCanonTSplit S b b.q_ro (keyIndNIO n) = sp
    generalize keyIndNIO n = nio; omega
  have hdAns8 : dAnsBits.length ≤ 8 := by dsimp only [dAnsBits]; rw [encode_keyIndNoneResp]; decide
  have hEncPos : ∀ t : KeyIndQuery S, 1 ≤ (BitCodec.encode t).length := fun t => by
    cases t <;> (simp only [BitCodec.encode, SignalPqxdh.NativeCodecs.enc,
      List.length_append, List.length_cons, List.length_nil]; omega)
  have hNPos : 1 ≤ n := by have := hs.2.1; change 2 ^ 16 ≤ n at this; omega
  have hNIO10 : 2 ^ 18 + 10 ≤ keyIndNIO n := by have := hs.2.1; change 2 ^ 16 ≤ n at this; unfold keyIndNIO; omega
  obtain ⟨⟨Sp, hHalts⟩, hAdvLe⟩ := shcr_exec_thm_at S hP hSpqr dAnsBits (hybridShcrAnsBudget S)
    (R := R') (advOK := KeyIndAdvOK S b)
    (lawful_keyIndQuery S) hEncPos (fun _ _ => rfl) rfl (fun t => (keyIndQueryKind t).isLt)
    ⟨fun _ => .noneResp, fun _ => rfl⟩ (hybridShcrAnsBudget_le_n hs.2.1)
    (fun t => by rw [show dAnsBits.length = 2 by dsimp [dAnsBits]; rw [encode_keyIndNoneResp]; rfl]; exact two_le_hybridShcrAnsBudget S t)
    hs.1 hs.2.1 hs.2.2.1 le_rfl (Nat.le_add_right b.q_ro b.q_roRoot) hOK hPLen hdAns8
    ⟨hRunA.1, hRunA.2.1, hRunA.2.2, keyIndBoundedAdv_advGameBounded A hFit, A.2,
      fun _ hM => ⟨hM _ _ A.2.1, hM _ _ A.2.2.1, hM _ _ A.2.2.2.1, hM _ _ A.2.2.2.2.1, hM _ _ A.2.2.2.2.2⟩⟩
    (pqCanonTUnif_shift_le_ramTime S b b.q_ro hNIO10)
    (pqCanonTSplit_shift_le_ramTimeSplit S b b.q_ro hNIO10 le_rfl le_rfl)
    (by change R0.tPre + 40 ≤ T_unif; have := hF.1; omega) hTotUnif hKind2
    (clampShcr_chainHaltsAt h hs.2.2.1 hn_io (min T_unif T_split + keyIndNIO n + 2) hCapLeS)
    (clampShcr_honestRespAt h hs.2.2.1 hn_io)
    (fun x₁ x₂ hx₁ hx₂ oa' hBnd _ => clampShcr_hQCap h hNPos hs.2.2.1 hn_io x₁ x₂ hx₁ hx₂ oa' hBnd)
  have hRaw' : RawStats2 (2 ^ 20) 14501 458000 12101 65000 409000 16001 42204000 172 168 178 175 0 R' := by
    have hC : ∀ {R₁ R₂ : TwoStageRAMTransducer} (hEq : R₁ = R₂) (h1 : R₁.r = numRegs) (h2 : R₂.r = numRegs),
        clampShcrTransducer (clCap S b n) R₁ h1 = clampShcrTransducer (clCap S b n) R₂ h2 := fun hEq _ _ => by subst hEq; rfl
    dsimp only [R', clTrans]
    rw [← hC hR0T (by dsimp only [R_shcr]; rw [canonKeyIndHeadlineRedsT_of_ge64 S b hs.1.1 n]; rfl) (clHR hs.1.1)]
    exact clampShcr_rawStats2 hs hCapLt192
  have hDesc : ramProgramBits (linkProg1 P_lk R' p_A) + ramProgramBits (linkProg2 P_lk R' p_A) +
      (BitCodec.encode dCh).length + (BitCodec.encode dOut).length ≤ pqxdhDescH (2 ^ 27) D_A :=
    mkPrimLink2Params_desc_le_tight_local hRaw' hs.1 hs.2.2.1 (Nat.le_max_left _ _) hOK hDA hBitsA
      ⟨by decide, by decide, le_trans hdAns8 (by decide)⟩
  refine ⟨mkShcrNat P_lk R' p_A T_H (primQueryBudget S b),
    ⟨mkShcrNat_bounded w n (keyIndNIO n) b.q_total (primQueryBudget S b) (by have := hs.1.1; omega)
      dAOut dAnsBits (BitCodec.encode dCh) (BitCodec.encode dOut) R' p_A T_H, le_rfl⟩,
    ⟨linkChooseW P_lk R' p_A dCh T_H, linkFindW P_lk R' p_A dOut T_H,
      ⟨_root_.Computational.Proofs.WordRAM.Link.NativePhaseReloc.linkRegs R'.r (r_A + 2),
        linkProg1 P_lk R' p_A, linkProg2 P_lk R' p_A, dCh, dOut, id, T_H, T_H, Sp, by omega, hDesc,
        fun x₁ hx₁ => ⟨hHalts x₁ hx₁, by unfold eqOnAnsAt; dsimp only [mkShcrNat, linkChooseW, P_lk, mkPrimLink2Params]; rw [Functor.map_map]; rfl⟩,
        fun _ _ _ => rfl⟩,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ?_⟩
  rw [hR0T, clampShcr_kemShCr_eq hP hSpqr hs hb A hFit]; exact hAdvLe

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ClampResp
