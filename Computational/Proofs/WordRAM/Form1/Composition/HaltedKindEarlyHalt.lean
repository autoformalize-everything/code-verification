/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`RAMPhaseHaltsAt`, `ShortAnsAt`, `WireIso`, `WCost` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt
-- proof-setup: allow-public-import (`RAMPhaseMPrimWordsAt`, `compKindExactBuf` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindPhaseBase
-- proof-setup: allow-public-import (`compKindExtCodeC`, `compKindWireShortAns`, `InvKindT` in statements)
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose
import Computational.Proofs.WordRAM.Compile.CanonQueries
import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompConsumeFirst
import Computational.Proofs.WordRAM.Compile.CompFoldM
import Computational.Proofs.WordRAM.Compile.CompGen
import Computational.Proofs.WordRAM.Compile.CompIter
import Computational.Proofs.WordRAM.Compile.CompListLoop
import Computational.Proofs.WordRAM.Compile.CompLoop
import Computational.Proofs.WordRAM.Compile.CompLoops
import Computational.Proofs.WordRAM.Compile.CompMapM
import Computational.Proofs.WordRAM.Compile.Compose
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import Computational.Proofs.WordRAM.Compile.MacroWord.Nav
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.PhaseSim
import Computational.Proofs.WordRAM.Compile.Prims
import Computational.Proofs.WordRAM.Compile.SpecG
import Computational.Proofs.WordRAM.Compile.Templates.Branch
import Computational.Proofs.WordRAM.Compile.Templates.Common
import Computational.Proofs.WordRAM.Compile.Templates.Comp
import Computational.Proofs.WordRAM.Compile.Templates.Scalar
import Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.PhaseFromSpec
import Computational.Proofs.WordRAM.Native.BitsRdBase
import Computational.Proofs.WordRAM.Native.DesCost
import Computational.Proofs.WordRAM.Native.Layout
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SerI
import Computational.Proofs.WordRAM.Native.SessAnsBridge
import Computational.Proofs.WordRAM.Native.SessLay
import Computational.Proofs.WordRAM.Native.SessQuerySer
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Run

/-!
# Early-Halt Phase & `WCost` Bridge Without `hPA` (`HaltedKindEarlyHalt`, D1)

Untrusted, proofs only. Closes the Catch-C gap on `R_base.handleP` where challenger answers satisfy
`ShortAnsAt W_chal ansChal` while `qcs.A = compKindAnsPred` guards `MPrimG` answers.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits LawfulBitCodec RAMBinOp RAMCfg RAMCond RAMData RAMInstr
  RAMMacros RAMProgram RAMSnapshot RAMStep ShortAnsAt packBits ramInstrPreCost ramLoad ramRunPhase
  ramRunWithin ramStep ramStepWithin supportAnsAt unpackWords wordsFor writeWords)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty anyML atomicE2EOps atomicSig consumeFirstML
  findML foldML iterM keyIndRdec mapML)
open _root_.SignalPqxdh (Setup keyIndSpec)
open CryptoVerification.E2E.RAM (ModelPrimArgs)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_pc adv_time condHolds goto goto_data
  goto_pc goto_time queryCfg queryIn queryOK ramStep_bin ramStep_branch ramStep_const ramStep_jump
  ramStep_query)
open Computational.Proofs.WordRAM.RamLib.Run (InR mem_support_obind
  mem_support_ramStep_of_ramStepWithin obind obind_congr obind_pure_none obind_pure_some
  ramInstrPreCost_le_of_next ramRunWithin_succ ramRunWithin_zero runIn runInK runIn_deadline
  runIn_out runIn_step runIn_sub)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt BlockSpec blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW FrameDiscipline Repr Slots
  ValFitsW exprFitsW guardRun gsupp numRegs regFp regHp wireEval wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (regC regT regX)
open Computational.Proofs.WordRAM.Compile.PhaseSim (codeSpec_ramRunWithin_eq_sim haltOut
  ramLoad_pc ramLoad_time ramRunWithin_halt)
open Computational.Proofs.WordRAM.Compile.Prims (Safe SafeAll exec execs loadSlot storeSlot)
open Computational.Proofs.WordRAM.Compile.Compose (FramePre.mono_head Mid disc_repr pre_of_mid
  seq_det straight_det)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Spec (ExprOK FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.SpecG (AnsBits CompOKG CompOKGAt CompOKG_ret JSpec
  guardRun_obind guardRun_pure map_obind obind_map obind_pure_comp)
open Computational.Proofs.WordRAM.Compile.Templates.Common (block_mono det_seq)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin copyFin_length fits_one
  pre_fits r2 r3 r4)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (caseOptArm caseSumArm framePre_congr
  iteHead iteHead_facts iteHead_length iteHead_safe payloadCopy payloadCopy_length
  payloadCopy_spec repr_opt_some repr_sum_inl repr_sum_inr sumHead sumHead_facts sumHead_length
  sumHead_safe)
open Computational.Proofs.WordRAM.Compile.Templates.Comp (CompOKG_bind_of CompOKG_caseOpt_of
  CompOKG_caseSum_of CompOKG_ite_of armBindModel bindModel bind_keyK caseGenModel caseOptModel
  caseSumModel fits_bind iteModel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode Gen GenOK blockAt_cast codeCaseOpt
  codeCaseSum codeIte codeLet loopX)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn compileExpr_okOn)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompGen (codePrim eq_of_mem_gsupp_ret)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode SampCode SampCodeOK asmExtCodeC
  concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (mkExtCodeC)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompLoop (condHolds_goto loopT)
open Computational.Proofs.WordRAM.Compile.CompIter (CompOKG_iter_of IterInv JSpec_loopN codeIter
  fits_iter iterDec iterDec_length iterInit iterInit_length iterModel iterRound iterRound_JSpec
  iter_bodyPre iter_init loopN loopT_const)
open Computational.Proofs.WordRAM.Compile.CompListLoop (ChainAt cntDec cntDec_facts cntDec_length
  cntDec_safe drop_sub_succ listLoopInit listLoopInit_length listLoopInit_chain loopT_loopX
  roundTime stepCursor stepCursor_chain stepCursor_length)
open Computational.Proofs.WordRAM.Compile.CompFoldM (CompOKG_foldM_of FoldInv codeFoldM fits_foldM
  foldMLen foldMModel foldMReq foldRound foldRound_JSpec foldStep fold_bodyFits fold_init
  fold_pre_body fold_pre_z)
open Computational.Proofs.WordRAM.Compile.CompLoops (CompOKG_anyM_of CompOKG_findM_of LoopMInv
  anyMModel bodyT codeAnyM codeFindM codeLoopM codeLoopM_blocks findMModel loopMModel loopM_body
  loopM_bodyIn loopM_bodyPre loopM_init loopM_time_le loopMdl loopPost loopPre loopPre_length rN
  rOne stepFB)
open Computational.Proofs.WordRAM.Compile.CompMapM (CompOKG_mapM_of JSpec_midLoopN MapInv MapPreJ
  codeMapM fits_mapM mapMExitCode mapMInitPre mapMInitPre_length mapMLen mapMModel mapMPostA
  mapMPostA_length mapMPre mapMPre_length mapMPre_safe mapMPushTail mapMPushTail_length
  mapMRound_JSpec mapMReq mapM_bodyPre mapM_init mapM_push mapRound mapStep map_sum_le_add midLoopN)
open Computational.Proofs.WordRAM.Compile.CompConsumeFirst (CfmSearchInv CompOKG_consumeFirstM_of
  cfmCopyInit cfmCopyInit_length cfmCopyInit_safe cfmListTime cfmListTime_le cfmLoopModel
  cfmSearchTime cfmSearch_jspec cfm_falseNext cfm_stepPre codeConsumeFirstM consumeFirstMLen
  consumeFirstMModel consumeFirstMReq expr_cost_pos foundTail foundTailG listLoopInit_r4 nfCore
  nfCore_length)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG GuardedQueriesWithin
  WireQueriesWithin run_simulateQ_ansGuard_inl run_simulateQ_ansGuard_inr)
open Computational.Proofs.WordRAM.Compile.CanonQueries (NoInrQ ansGuard_run_of_noInrQ
  guardRun_of_noInrQ noInrQ_map_iff noInrQ_of_guardRun noInrQ_wireCoins)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (HaltOrExit mem_supportWhere_map
  mem_supportWhere_runInOrHalt_inl_iff none_mem_supportWhere_runIn_of_inr projInl
  ramInstrPreCost_pos ramStepWithin_ge_maxTime runInOrHalt runInOrHaltK runInOrHalt_branch
  runInOrHalt_deadline runInOrHalt_jump runInOrHalt_out runInOrHalt_step runInOrHalt_sub
  runIn_eq_map_runInOrHalt)
open Computational.Proofs.WordRAM.Compile.QueryG (TailPost TailPre envHead envHead_cons
  framePre_head mem_gsupp_query qEnc queryCfg_regs_ne queryCfg_regs_outLen regD regQ
  runIn_none_of_block unpackWords_writeWords_take wordsAt_writeWords)
open Computational.Proofs.WordRAM.Compile.QueryGN (DesFOKN qSeg3N)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_of det_straight)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono rD rX)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (DetB.len_eq det_param)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length packBits_length_le
  packBits_spec)
open Computational.Proofs.WordRAM.Native.BitsRdBase (wordsFor_le_self)
open Computational.Proofs.WordRAM.Native.DesCost (layK ndesTD ndesTD_mono)
open Computational.Proofs.WordRAM.Native.SerI (SerKeepN)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLay (sLay sLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessAnsBridge (adm_noTbl sessCodLay_layEnc)
open Computational.Proofs.WordRAM.Native.SessQuerySer (lawful_wireBij_domCodec regQ_ge13)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (eq_of_mem_gsupp_of_pureEval?)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (implWhere mem_supportWhere_bind
  supportWhere supportWhere_eq_support_simulateQ supportWhere_mono supportWhere_pure
  supportWhere_subset_support)
open Computational.Proofs.WordRAM.Form1.PhaseFromSpec (haltCfg)
open Computational.Proofs.WordRAM.Session.WireTransport (WireIso ramRunPhase_transport)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (RAMPhaseHaltsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonExecBridge (supportAnsAt_eq_supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff
  supportWhere_wireIso_subset)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (compKindBij compKindIface
  e2eKeyIndTargetIfaceR e2eKeyIndWireBijR)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eActiveTag isNonHmacE2EOp)
open Computational.Proofs.WordRAM.Form1.CompositionCodecsLawful (lawful_kindWire_domain)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (AGuardOKAt NSerS SerFSPost
  SerFSPre codeQueryNS codeQueryNS_length compKindAnsPred compKindBij_sigma_split compKindQueryCode
  compKindRawShortAns compKindRawShortAns_of_ansPred desFOKN_drop_fits e2eOpCod_adm
  e2eOpCod_noNatTag e2eOpGuardCap e2eOpGuardCap_le_rawExt e2eOpRawExt e2eOpSer e2eOpSer_bits
  instBitCodecCompKindDom instBitCodecCompKindPair isDynAnsE2EOp isPow8E2EOp isPow8E2EOp_eq_iff
  keyIndChalSer keyIndChalSer_bits keyIndRespDesCode_length keyIndRespLay keyIndResp_desFOKN
  kindWireAnsEnc mem_eq_writeWords_self nwSerCodeS nwSerCodeS_length nwSer_serFSOK_of
  pqxdhOp_layEnc ptWidth qSeg1S qSeg1S_exec qSeg1S_length qSeg1S_safe queryPrimOKN_stk
  queryTailN_at sLayKDesCode_length sLayK_desFOKN_of_fits shortAnsAt_kindWire_iff shortAnsAt_mono
  wordBaseDesCode_length wordBaseTD wordBaseTD_mono wordBase_desFOKN_cap17 zeroLenGuardBlk
  zeroLenGuardBlk_length zeroLenGuardOKAt)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (GenOKF compCostAtL
  compCostAtL_le_cost compileExpr_okAtL)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindPhaseHalt (WCost
  mem_supportWhere_query_inr_bind wCost_map_iff wCost_mono wCost_pure)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedTouchedClose (compKindWireShortAns)

/-! ## §1. Universal `ramRunWithin` Invariants, `CleanExit`, & `BlockExitsClean` -/

section CoreClean

theorem touched_card_le_of_lt {s : Finset ℕ} {S_R : ℕ} (h : ∀ a ∈ s, a < S_R) : s.card ≤ S_R :=
  (Finset.card_le_card fun a ha => Finset.mem_range.2 (h a ha)).trans (by simp)

theorem ramLoad_queries_zero {r w : ℕ} {snap : RAMSnapshot r} {bs : List Bool} {c : RAMCfg r}
    (h : ramLoad w snap bs = some c) : c.queries = 0 := by
  unfold ramLoad at h; dsimp only at h; split_ifs at h; cases h; rfl

private theorem ramStep_queries_le_time {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} {M : RAMMacros} {p : RAMProgram r} {c : RAMCfg r} (hq : c.queries ≤ c.time) :
    ∀ s ∈ support (ramStep (spec := spec) w M p c),
      (∀ c', s = .next c' → c'.queries ≤ c'.time) ∧
      (∀ out c', s = .halt out c' → c'.queries ≤ c'.time) := by
  intro s hs; unfold ramStep at hs
  have hF : s = .fault → (∀ c', s = .next c' → c'.queries ≤ c'.time) ∧ (∀ out c', s = .halt out c' → c'.queries ≤ c'.time) :=
    fun h => h ▸ ⟨(fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  have hN : ∀ c', s = .next c' → c'.queries ≤ c'.time → (∀ c'', s = .next c'' → c''.queries ≤ c''.time) ∧ (∀ out c'', s = .halt out c'' → c''.queries ≤ c''.time) :=
    fun _ h hle => h ▸ ⟨(fun _ h => by cases h; exact hle), (fun _ _ h => nomatch h)⟩
  rcases hp : p[c.pc]? with _ | instr
  · simp [hp] at hs; exact hF hs
  · simp only [hp] at hs
    cases instr with
    | const _ _ | bin _ _ _ _ =>
      dsimp only at hs; split_ifs at hs <;> simp at hs <;> first | exact hN _ hs (by dsimp; omega) | exact hF hs
    | load _ _ | store _ _ | copy _ _ | branch _ _ | jump _ =>
      simp at hs; exact hN _ hs (by dsimp; omega)
    | halt _ _ =>
      dsimp only at hs; split_ifs at hs <;> simp at hs
      · subst hs; exact ⟨(fun _ h => nomatch h), fun _ _ h => by cases h; dsimp; omega⟩
      · exact hF hs
    | rand _ _ =>
      obtain ⟨_, -, hs⟩ := (mem_support_bind_iff _ _ _).1 hs
      split_ifs at hs <;> simp at hs <;> first | exact hN _ hs (by dsimp; omega) | exact hF hs
    | query ptr len _ _ =>
      dsimp only at hs; split_ifs at hs
      · rcases hd : BitCodec.decode (α := spec.Domain)
            (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with _ | ⟨q, _⟩
        · simp [hd] at hs; exact hF hs
        · simp only [hd] at hs; obtain ⟨_, -, hs⟩ := (mem_support_bind_iff _ _ _).1 hs
          split_ifs at hs <;> simp at hs <;> first | exact hN _ hs (by dsimp; omega) | exact hF hs
      · simp at hs; exact hF hs
    | «macro» _ _ =>
      dsimp only at hs; split_ifs at hs
      · obtain ⟨_ | _, -, hs⟩ := (mem_support_bind_iff _ _ _).1 hs
        · simp at hs; exact hF hs
        · dsimp only at hs; split_ifs at hs <;> simp at hs <;> first | exact hN _ hs (by dsimp; omega) | exact hF hs
      · simp at hs; exact hF hs

private theorem ramRunWithin_time_and_queries_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (M : RAMMacros) (p : RAMProgram r) (maxTime : ℕ) :
    ∀ (F : ℕ) (c : RAMCfg r) {out : List Bool} {c_end : RAMCfg r},
      c.queries ≤ c.time →
      some (out, c_end) ∈ support (ramRunWithin (spec := spec) w M p maxTime F c) →
      c_end.time ≤ maxTime ∧ c_end.queries ≤ c_end.time
  | 0, _, _, _, _, hm => by rw [ramRunWithin_zero] at hm; simp at hm
  | F + 1, c, out, c_end, hq, hm => by
    rw [ramRunWithin_succ, mem_support_bind_iff] at hm; obtain ⟨s, hs, hk⟩ := hm
    unfold ramStepWithin at hs
    rcases hp : p[c.pc]? with _ | instr
    · simp [hp] at hs; subst hs; simp at hk
    · simp only [hp] at hs; split_ifs at hs
      · obtain ⟨s0, hs0, hs1⟩ := (mem_support_bind_iff _ _ _).1 hs
        have hsq := ramStep_queries_le_time hq s0 hs0
        cases s0 with
        | next c₁ =>
          dsimp only at hs1; split_ifs at hs1 <;> simp at hs1 <;> subst hs1
          · exact ramRunWithin_time_and_queries_le M p maxTime F c₁ (hsq.1 c₁ rfl) hk
          · simp at hk
        | halt out₁ c₁ =>
          dsimp only at hs1; split_ifs at hs1 with ht1 <;> simp at hs1 <;> subst hs1
          · simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨ht1, hsq.2 out c_end rfl⟩
          · simp at hk
        | fault => simp at hs1; subst hs1; simp at hk
      · simp at hs; subst hs; simp at hk

private theorem ramRunPhase_time_and_queries_le {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w : ℕ} (M : RAMMacros) (p : RAMProgram r) (fuel : ℕ)
    (snap : RAMSnapshot r) (bs : List Bool) {out : List Bool} {c_end : RAMCfg r}
    (hm : some (out, c_end) ∈ support (ramRunPhase (spec := spec) w M p fuel snap bs)) :
    c_end.time ≤ fuel ∧ c_end.queries ≤ fuel := by
  unfold ramRunPhase at hm
  rcases hload : ramLoad w snap bs with _ | c₀
  · simp [hload] at hm
  · rw [hload] at hm
    obtain ⟨ht, hq⟩ := ramRunWithin_time_and_queries_le M p fuel fuel c₀
      (by rw [ramLoad_queries_zero hload, ramLoad_time hload]) hm
    exact ⟨ht, hq.trans ht⟩

/-- Outcome of `runInOrHalt` is clean: never `none`, every `.inl c'` exit lands at `pc_exit`
within `t_exit`, and every internal `.inr (out, _)` halt outputs `[]`. -/
@[expose] def CleanExit {r : ℕ} (pc_exit t_exit : ℕ) : Option (HaltOrExit r) → Prop
  | none => False
  | some (.inl c') => c'.pc = pc_exit ∧ c'.time ≤ t_exit
  | some (.inr (out, _)) => out = []

/-- Halt-clean block contract on `[o, o + len)` within `t` steps under `supportWhere P`. -/
@[expose] def BlockExitsClean {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
    (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (o len : ℕ)
    (Pre : RAMCfg r → Prop) (t : ℕ) : Prop :=
  ∀ (T : ℕ) (c : RAMCfg r), c.pc = o → Pre c → c.time + t ≤ T →
    ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p o (o + len) T c),
      CleanExit (o + len) (c.time + t) o_res

section CleanCombinators

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r : ℕ}
  {P : ∀ q : spec.Domain, spec.Range q → Prop}
  {w : ℕ} {M : RAMMacros} {p : RAMProgram r}

private theorem CleanExit.mono_time {pc_exit t₁ t₂ : ℕ} {o_res : Option (HaltOrExit r)}
    (h : CleanExit pc_exit t₁ o_res) (ht : t₁ ≤ t₂) : CleanExit pc_exit t₂ o_res := by
  rcases o_res with _ | (c' | ⟨_, _⟩)
  · exact h
  · exact ⟨h.1, h.2.trans ht⟩
  · exact h

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
private theorem cleanExit_obind {pc₁ t₁ pc₂ t₂ : ℕ}
    {X : OracleComp (unifSpec + spec) (Option (HaltOrExit r))}
    {K : HaltOrExit r → OracleComp (unifSpec + spec) (Option (HaltOrExit r))}
    (hX : ∀ o_res ∈ supportWhere P X, CleanExit pc₁ t₁ o_res)
    (hInl : ∀ c₁, some (.inl c₁) ∈ supportWhere P X → c₁.pc = pc₁ → c₁.time ≤ t₁ →
      ∀ o_res ∈ supportWhere P (K (.inl c₁)), CleanExit pc₂ t₂ o_res)
    (hInr : ∀ oc, K (.inr oc) = pure (some (.inr oc))) :
    ∀ o_res ∈ supportWhere P (obind X K), CleanExit pc₂ t₂ o_res := by
  intro o_res hm
  obtain ⟨r₁, hr₁, hk⟩ := (mem_supportWhere_bind P).1 hm
  have hc₁ := hX r₁ hr₁
  rcases r₁ with _ | (c₁ | ⟨_, _⟩)
  · exact False.elim hc₁
  · exact hInl c₁ hr₁ hc₁.1 hc₁.2 o_res hk
  · dsimp only [Option.elimM] at hk
    rw [hInr, supportWhere_pure, Set.mem_singleton_iff] at hk
    exact hk ▸ hc₁

theorem BlockExitsClean.mono {o len t t' : ℕ} {Pre Pre' : RAMCfg r → Prop}
    (h : BlockExitsClean (spec := spec) P w M p o len Pre t)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c) (ht : t ≤ t') :
    BlockExitsClean (spec := spec) P w M p o len Pre' t' :=
  fun T c hpc hc hT o_res hm =>
    (h T c hpc (hPre c hpc hc) (by omega) o_res hm).mono_time (by omega)

private theorem blockExitsClean_of_spec_total {o len t : ℕ} {Pre Pre' : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t f)
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c ∧ none ∉ supportWhere P (f c)) :
    BlockExitsClean (spec := spec) P w M p o len Pre t := by
  intro T c hpc hc hT o_res hm
  obtain ⟨hpre', hnn⟩ := hPre c hpc hc
  rcases o_res with _ | (c' | oc)
  · apply hnn
    rw [← hSpec.run c ⟨hpc, hpre'⟩ T hT, runIn_eq_map_runInOrHalt, mem_supportWhere_map]
    exact ⟨none, hm, rfl⟩
  · have hc' := supportWhere_subset_support P _
      ((mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + len) T c c').1 hm)
    rw [hSpec.run c ⟨hpc, hpre'⟩ T hT] at hc'
    have hp := hSpec.post c ⟨hpc, hpre'⟩ c' hc'
    exact ⟨hp.1.1, hp.2⟩
  · exact absurd (hSpec.run c ⟨hpc, hpre'⟩ T hT ▸
      none_mem_supportWhere_runIn_of_inr P w M p o (o + len) T c hm) hnn

theorem blockExitsClean_of_det {o len t : ℕ} {Pre Pre' : RAMCfg r → Prop}
    {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (hSpec : BlockSpec (spec := spec) w M p o len Pre' Post t (fun c => pure (some (g c))))
    (hPre : ∀ c, c.pc = o → Pre c → Pre' c) :
    BlockExitsClean (spec := spec) P w M p o len Pre t :=
  blockExitsClean_of_spec_total hSpec fun c hpc hc => ⟨hPre c hpc hc, by simp⟩

/-- Pointwise clean-exit predicate on region `[lo, hi)` at deadline `T`. -/
private abbrev CleanAt (P : ∀ q : spec.Domain, spec.Range q → Prop)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (lo hi T t_end : ℕ) (c : RAMCfg r) : Prop :=
  ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p lo hi T c),
    CleanExit hi t_end o_res

private theorem cleanAt_sub_out {lo hi a b T tA t_end : ℕ} {c : RAMCfg r}
    (hsub : lo ≤ a ∧ b ≤ hi) (hb : b = hi) (ht : c.time + tA ≤ t_end)
    (hA : ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p a b T c),
      CleanExit b (c.time + tA) o_res) :
    CleanAt (spec := spec) P w M p lo hi T t_end c := by
  intro o_res hm
  rw [runInOrHalt_sub (spec := spec) w M p (a := a) (b := b) T hsub c] at hm
  refine cleanExit_obind hA (fun c₁ _ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
  dsimp only at hm₂
  rw [runInOrHalt_out w M p lo hi T c₁ (by simp only [InR]; omega),
    supportWhere_pure, Set.mem_singleton_iff] at hm₂
  subst hm₂; exact ⟨by omega, by omega⟩

theorem blockExitsClean_seq {o la lb tA tB : ℕ} {PreA PreA' PreB : RAMCfg r → Prop}
    {PostA : RAMCfg r → RAMCfg r → Prop}
    {fA : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hSA : BlockSpec (spec := spec) w M p o la PreA' PostA tA fA)
    (hCA : BlockExitsClean (spec := spec) P w M p o la PreA tA)
    (hCB : BlockExitsClean (spec := spec) P w M p (o + la) lb PreB tB)
    (hPreA : ∀ c, c.pc = o → PreA c → PreA' c)
    (hmid : ∀ c c₁, c.pc = o → PreA c → c₁.pc = o + la →
      some c₁ ∈ supportWhere P (fA c) → PostA c c₁ → PreB c₁) :
    BlockExitsClean (spec := spec) P w M p o (la + lb) PreA (tA + tB) := by
  intro T c hpc hc hT o_res hm
  rw [runInOrHalt_sub (spec := spec) w M p (a := o) (b := o + la) T ⟨le_rfl, by omega⟩ c] at hm
  refine cleanExit_obind (hCA T c hpc hc (by omega))
    (fun c₁ hr₁ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
  have hc₁_w := (mem_supportWhere_runInOrHalt_inl_iff P w M p o (o + la) T c c₁).1 hr₁
  rw [hSA.run c ⟨hpc, hPreA c hpc hc⟩ T (by omega)] at hc₁_w
  obtain ⟨⟨_, hpA⟩, -⟩ :=
    hSA.post c ⟨hpc, hPreA c hpc hc⟩ c₁ (supportWhere_subset_support P _ hc₁_w)
  exact cleanAt_sub_out ⟨by omega, by omega⟩ (by omega) (by omega)
    (hCB T c₁ hpc₁ (hmid c c₁ hpc hc hpc₁ hc₁_w hpA) (by omega)) o_res₂ hm₂

private theorem runInOrHalt_eq_pure_of_runIn {lo hi T : ℕ} {c c' : RAMCfg r}
    (h : runIn (spec := spec) w M p lo hi T c = pure (some c')) :
    runInOrHalt (spec := spec) w M p lo hi T c = pure (some (.inl c')) := by
  rw [runIn_eq_map_runInOrHalt] at h
  generalize hq : runInOrHalt (spec := spec) w M p lo hi T c = oa at h ⊢
  induction oa using OracleComp.inductionOn with
  | pure o =>
    rcases o with _ | (c'' | _) <;> simp [projInl] at h
    subst h; rfl
  | query_bind _ _ _ => have h1 := congrArg OracleComp.isPure h; simp [map_bind] at h1

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
private theorem obind_eq_cancel {α β : Type} {x : OracleComp (unifSpec + spec) (Option α)}
    {f g : α → OracleComp (unifSpec + spec) (Option β)}
    (h : obind x f = obind x g) {a : α} (ha : some a ∈ support x) : f a = g a := by
  induction x using OracleComp.inductionOn with
  | pure _ => simp only [support_pure, Set.mem_singleton_iff] at ha; subst ha; simpa using h
  | query_bind _ _ ih =>
    obtain ⟨u, -, hu⟩ := (mem_support_bind_iff _ _ _).1 ha
    let getCont : OracleComp (unifSpec + spec) (Option β) →
        Option (Σ q : (unifSpec + spec).Domain,
          (unifSpec + spec).Range q → OracleComp (unifSpec + spec) (Option β)) :=
      OracleComp.construct (fun _ => none) (fun q k _ => some ⟨q, k⟩)
    have h1 := congrArg getCont h
    simp only [getCont, obind, bind_assoc, OracleComp.construct_query_bind] at h1
    have h2 := Option.some.inj h1; injection h2 with _ hfun
    exact ih u (congrFun hfun u) hu

private theorem cleanAt_of_pure_runIn {lo hi T t_end : ℕ} {c c' : RAMCfg r}
    (h : runIn (spec := spec) w M p lo hi T c = pure (some c'))
    (hpc : c'.pc = hi) (htm : c'.time ≤ t_end) :
    CleanAt (spec := spec) P w M p lo hi T t_end c := by
  intro o_res hm
  rw [runInOrHalt_eq_pure_of_runIn h, supportWhere_pure, Set.mem_singleton_iff] at hm
  exact hm ▸ ⟨hpc, htm⟩

private theorem mem_support_of_inl_runIn {α : Type} {a b T : ℕ} {c c₁ : RAMCfg r}
    {F : OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    (hRun : runIn (spec := spec) w M p a b T c = Option.map Prod.snd <$> F)
    (hr₁ : some (.inl c₁) ∈ supportWhere P (runInOrHalt (spec := spec) w M p a b T c)) :
    ∃ v, some (v, c₁) ∈ support F := by
  have hc₁ := supportWhere_subset_support P _ ((mem_supportWhere_runInOrHalt_inl_iff P w M p a b T c c₁).1 hr₁)
  rw [hRun, support_map] at hc₁
  obtain ⟨_ | ⟨v, c₁'⟩, ho', he⟩ := hc₁
  · cases he
  · exact Option.some.inj he ▸ ⟨v, ho'⟩

private theorem cleanAt_step_sub {α β : Type} {lo hi a b T tA t_end : ℕ} {c : RAMCfg r}
    {A : OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    {B : α × RAMCfg r → OracleComp (unifSpec + spec) (Option (β × RAMCfg r))}
    (hsub : lo ≤ a ∧ b ≤ hi)
    (hCleanA : ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p a b T c),
      CleanExit b (c.time + tA) o_res)
    (hRunA : runIn (spec := spec) w M p a b T c = Option.map Prod.snd <$> A)
    (hRunAll : runIn (spec := spec) w M p lo hi T c = Option.map Prod.snd <$> obind A B)
    (hCont : ∀ v c₁, some (v, c₁) ∈ support A → c₁.pc = b → c₁.time ≤ c.time + tA →
      runIn (spec := spec) w M p lo hi T c₁ = Option.map Prod.snd <$> B (v, c₁) →
      CleanAt (spec := spec) P w M p lo hi T t_end c₁) :
    CleanAt (spec := spec) P w M p lo hi T t_end c := by
  intro o_res hm
  rw [runInOrHalt_sub (spec := spec) w M p (a := a) (b := b) T hsub c] at hm
  refine cleanExit_obind hCleanA (fun c₁ hr₁ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
  obtain ⟨v, ho'⟩ := mem_support_of_inl_runIn hRunA hr₁
  have heq : obind A (fun x => runIn (spec := spec) w M p lo hi T x.2) =
      obind A (fun x => Option.map Prod.snd <$> B x) := by
    rw [← obind_map Prod.snd A (runIn w M p lo hi T), ← hRunA, ← runIn_sub w M p T hsub c,
      hRunAll, map_obind]
  exact hCont v c₁ ho' hpc₁ htm₁ (obind_eq_cancel heq ho') o_res₂ hm₂

/-- Step `CleanAt` across a sub-block `[a, b)` followed by a pure deterministic tail in `JSpec`. -/
private theorem cleanAt_step_tail {α β : Type} {lo len a b T tA tS t_end : ℕ}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → β → RAMCfg r → Prop} {c c0 : RAMCfg r}
    {A : OracleComp (unifSpec + spec) (Option (α × RAMCfg r))}
    {f : α × RAMCfg r → β} {g : α × RAMCfg r → RAMCfg r}
    {F0 : RAMCfg r → OracleComp (unifSpec + spec) (Option (β × RAMCfg r))}
    (hsub : lo ≤ a ∧ b ≤ lo + len)
    (hCleanA : ∀ o_res ∈ supportWhere P (runInOrHalt (spec := spec) w M p a b T c),
      CleanExit b (c.time + tA) o_res)
    (hRunA : runIn (spec := spec) w M p a b T c = Option.map Prod.snd <$> A)
    (hRunAll : runIn (spec := spec) w M p lo (lo + len) T c =
      Option.map Prod.snd <$> obind A fun x => pure (some (f x, g x)))
    (hSpec : JSpec (spec := spec) w M p lo len Pre Post tS F0)
    (hpc0 : c0.pc = lo) (hPre0 : Pre c0) (ht : c0.time + tS ≤ t_end)
    (hmem : ∀ x, some x ∈ support A → some (f x, g x) ∈ support (F0 c0)) :
    CleanAt (spec := spec) P w M p lo (lo + len) T t_end c :=
  cleanAt_step_sub (P := P) hsub hCleanA hRunA hRunAll fun v c₁ hv _ _ hRun₁ =>
    let ⟨hpc_e, htm_e, _⟩ := hSpec.post c0 hpc0 hPre0 (f (v, c₁)) (g (v, c₁)) (hmem (v, c₁) hv)
    cleanAt_of_pure_runIn (by simpa using hRun₁) hpc_e (htm_e.trans ht)

private theorem cleanAt_det_sub {lo hi a la tA T t_end : ℕ}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (hsub : lo ≤ a ∧ a + la ≤ hi)
    (hSpec : BlockSpec (spec := spec) w M p a la Pre Post tA (fun c => pure (some (g c))))
    {c : RAMCfg r} (hpc : c.pc = a) (hPre : Pre c) (htA : c.time + tA ≤ T)
    (hNext : (g c).pc = a + la → (g c).time ≤ c.time + tA → Post c (g c) →
      CleanAt (spec := spec) P w M p lo hi T t_end (g c)) :
    CleanAt (spec := spec) P w M p lo hi T t_end c := by
  intro o_res hm
  rw [runInOrHalt_sub (spec := spec) w M p (a := a) (b := a + la) T hsub c,
    runInOrHalt_eq_pure_of_runIn (hSpec.run c ⟨hpc, hPre⟩ T htA), obind_pure_some] at hm
  have hp := hSpec.post c ⟨hpc, hPre⟩ (g c) (by simp)
  exact hNext hp.1.1 hp.2 hp.1.2 o_res hm

/-- Deterministic sub-block step that simultaneously peels `hRun : runIn lo hi T c = rhs`. -/
private theorem cleanAt_det_sub_run {lo hi a la tA T t_end : ℕ}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    {rhs : OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (hsub : lo ≤ a ∧ a + la ≤ hi)
    (hSpec : BlockSpec (spec := spec) w M p a la Pre Post tA (fun c => pure (some (g c))))
    {c : RAMCfg r} (hpc : c.pc = a) (hPre : Pre c) (htA : c.time + tA ≤ T)
    (hRun : runIn (spec := spec) w M p lo hi T c = rhs)
    (hNext : (g c).pc = a + la → (g c).time ≤ c.time + tA → Post c (g c) →
      runIn (spec := spec) w M p lo hi T (g c) = rhs →
      CleanAt (spec := spec) P w M p lo hi T t_end (g c)) :
    CleanAt (spec := spec) P w M p lo hi T t_end c :=
  cleanAt_det_sub (P := P) hsub hSpec hpc hPre htA fun hpc' htm' hpost =>
    hNext hpc' htm' hpost (by
      rw [← hRun, runIn_sub (spec := spec) w M p (a := a) (b := a + la) T hsub c,
        hSpec.run c ⟨hpc, hPre⟩ T htA, obind_pure_some])

private theorem blockExitsClean_ite {o le lt tT tE t : ℕ} (cnd : RAMCond r)
    {Pre PreT PreE : RAMCfg r → Prop}
    (hbr : p[o]? = some (.branch cnd (o + le + 2)))
    (hj : p[o + 1 + le]? = some (.jump (o + (le + 2 + lt))))
    (hCT : BlockExitsClean (spec := spec) P w M p (o + le + 2) lt PreT tT)
    (hCE : BlockExitsClean (spec := spec) P w M p (o + 1) le PreE tE)
    (hPT : ∀ c, c.pc = o → Pre c → condHolds c cnd = true →
      PreT (goto c (o + le + 2)) ∧ tT + 1 ≤ t)
    (hPE : ∀ c, c.pc = o → Pre c → condHolds c cnd = false →
      PreE (goto c (o + 1)) ∧ tE + 2 ≤ t) :
    BlockExitsClean (spec := spec) P w M p o (le + 2 + lt) Pre t := by
  intro T c hpc hc hT o_res hm
  have hR : InR o (o + (le + 2 + lt)) c.pc := by simp only [InR]; omega
  cases hcnd : condHolds c cnd
  · obtain ⟨hpreE, htE⟩ := hPE c hpc hc hcnd
    rw [runInOrHalt_branch w M p hR (by omega) (hpc ▸ hbr), hcnd] at hm
    simp only [Bool.false_eq_true, ↓reduceIte, hpc] at hm
    rw [runInOrHalt_sub (spec := spec) w M p (a := o + 1) (b := o + 1 + le) T
      ⟨by omega, by omega⟩ _] at hm
    refine cleanExit_obind (hCE T (goto c (o + 1)) rfl hpreE (by simp [goto_time]; omega))
      (fun c₁ _ hpc₁ htm₁ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm
    simp only [goto_time] at htm₁; dsimp only at hm₂
    rw [runInOrHalt_jump w M p (by simp only [InR]; omega) (by omega) (hpc₁ ▸ hj),
      runInOrHalt_out w M p o (o + (le + 2 + lt)) T _ (by simp only [InR, goto_pc]; omega),
      supportWhere_pure, Set.mem_singleton_iff] at hm₂
    exact hm₂ ▸ ⟨rfl, by simp only [goto_time]; omega⟩
  · obtain ⟨hpreT, htT⟩ := hPT c hpc hc hcnd
    rw [runInOrHalt_branch w M p hR (by omega) (hpc ▸ hbr), hcnd] at hm
    simp only [↓reduceIte, hpc] at hm
    exact cleanAt_sub_out ⟨by omega, by omega⟩ (by omega) (by simp [goto_time]; omega)
      (hCT T (goto c (o + le + 2)) rfl hpreT (by simp [goto_time]; omega)) o_res hm

private theorem loopT_pos (tB : ℕ → ℕ) : ∀ k, 1 ≤ loopT tB k
  | 0 => by simp [loopT]
  | k + 1 => by simp [loopT]; omega

/-- Unified `midLoop` clean exit (subsumes `blockExitsClean_loop` at `lP = 0, gP = id`). -/
private theorem blockExitsClean_midLoop {σ : Type} {o lP lb K : ℕ} (cnd : RAMCond r)
    {PreJ Inv : ℕ → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {gP : RAMCfg r → RAMCfg r}
    {tB : ℕ → ℕ}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hP_spec : ∀ k s, BlockSpec (spec := spec) w M p o lP (PreJ k s)
      (fun c c' => c' = gP c ∧ Inv k s c') lP (fun c => pure (some (gP c))))
    (hbr : p[o + lP]? = some (.branch cnd (o + (lP + lb + 2))))
    (hjmp : p[o + lP + 1 + lb]? = some (.jump o))
    (hPreData : ∀ k s c c', c.data = c'.data → PreJ k s c → PreJ k s c')
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB_spec : ∀ k s, JSpec (spec := spec) w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => PreJ k s' c') (tB k) (FB s))
    (hB_clean : ∀ k s, BlockExitsClean (spec := spec) P w M p (o + lP + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (tB k)) :
    BlockExitsClean (spec := spec) P w M p o (lP + lb + 2)
      (fun c => PreJ K (s0 c) c) (lP + loopT (fun k => tB k + lP) K) := by
  suffices hcore : ∀ k s T c, c.pc = o → PreJ k s c →
      c.time + (lP + loopT (fun k => tB k + lP) k) ≤ T →
      CleanAt (spec := spec) P w M p o (o + (lP + lb + 2)) T
        (c.time + (lP + loopT (fun k => tB k + lP) k)) c from
    fun T c hpc hc hT => hcore K (s0 c) T c hpc hc hT
  intro k
  induction k with
  | zero =>
    intro s T c hpc hPre hT
    simp only [loopT] at hT ⊢
    refine cleanAt_det_sub (P := P) ⟨le_rfl, by omega⟩ (hP_spec 0 s) hpc hPre (by omega)
      fun hpcP htmP ⟨_, hI⟩ o_res hm₂ => ?_
    rw [runInOrHalt_branch w M p (by simp only [InR]; omega) (by omega) (hpcP ▸ hbr),
      h0 s (gP c) hI] at hm₂
    simp only [↓reduceIte] at hm₂
    rw [runInOrHalt_out w M p o (o + (lP + lb + 2)) T _ (by simp only [InR, goto_pc]; omega),
      supportWhere_pure, Set.mem_singleton_iff] at hm₂
    exact hm₂ ▸ ⟨rfl, by simp [goto_time]; omega⟩
  | succ k ih =>
    intro s T c hpc hPre hT
    simp only [loopT] at hT ⊢
    have hpos := loopT_pos (fun k => tB k + lP) k
    refine cleanAt_det_sub (P := P) ⟨le_rfl, by omega⟩ (hP_spec (k + 1) s) hpc hPre (by omega)
      fun hpcP htmP ⟨_, hI⟩ o_res hm₂ => ?_
    rw [runInOrHalt_branch w M p (by simp only [InR]; omega) (by omega) (hpcP ▸ hbr)] at hm₂
    cases hcnd : condHolds (gP c) cnd
    · simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hpcP] at hm₂
      have hpreB : Inv (k + 1) s (goto (gP c) (o + lP + 1)) ∧
          condHolds (goto (gP c) (o + lP + 1)) cnd = false :=
        ⟨hInvData _ _ (gP c) _ rfl hI, by rw [condHolds_goto]; exact hcnd⟩
      rw [runInOrHalt_sub (spec := spec) w M p (a := o + lP + 1) (b := (o + lP + 1) + lb) T
        ⟨by omega, by omega⟩ _] at hm₂
      refine cleanExit_obind
        (hB_clean k s T (goto (gP c) (o + lP + 1)) rfl hpreB (by simp [goto_time]; omega))
        (fun c₁ hr₁ _ _ o_res₃ hm₃ => ?_) (fun _ => rfl) o_res hm₂
      obtain ⟨s', ho'⟩ := mem_support_of_inl_runIn
        ((hB_spec k s).run (goto (gP c) (o + lP + 1)) rfl hpreB T (by simp [goto_time]; omega)) hr₁
      obtain ⟨hpc₁, htm₁, hPreNext⟩ :=
        (hB_spec k s).post (goto (gP c) (o + lP + 1)) rfl hpreB s' c₁ ho'
      simp only [goto_time] at htm₁; dsimp only at hm₃
      rw [runInOrHalt_jump w M p (by simp only [InR]; omega) (by omega)
        (by rw [show c₁.pc = o + lP + 1 + lb by omega]; exact hjmp)] at hm₃
      exact (ih s' T (goto c₁ o) rfl (hPreData _ _ c₁ _ rfl hPreNext)
        (by simp [goto_time]; omega) o_res₃ hm₃).mono_time (by simp [goto_time]; omega)
    · simp only [hcnd, ↓reduceIte] at hm₂
      rw [runInOrHalt_out w M p o (o + (lP + lb + 2)) T _ (by simp only [InR, goto_pc]; omega),
        supportWhere_pure, Set.mem_singleton_iff] at hm₂
      exact hm₂ ▸ ⟨rfl, by simp [goto_time]; omega⟩

private theorem blockExitsClean_loop {σ : Type} {o lb K : ℕ} (cnd : RAMCond r)
    {Inv : ℕ → σ → RAMCfg r → Prop} {s0 : RAMCfg r → σ} {tB : ℕ → ℕ}
    {FB : σ → RAMCfg r → OracleComp (unifSpec + spec) (Option (σ × RAMCfg r))}
    (hbr : p[o]? = some (.branch cnd (o + lb + 2)))
    (hjmp : p[o + lb + 1]? = some (.jump o))
    (hInvData : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c')
    (h0 : ∀ s c, Inv 0 s c → condHolds c cnd = true)
    (hB_spec : ∀ k s, JSpec (spec := spec) w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false)
      (fun _ s' c' => Inv k s' c') (tB k) (FB s))
    (hB_clean : ∀ k s, BlockExitsClean (spec := spec) P w M p (o + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c cnd = false) (tB k)) :
    BlockExitsClean (spec := spec) P w M p o (lb + 2) (fun c => Inv K (s0 c) c) (loopT tB K) := by
  simpa only [Nat.zero_add, Nat.add_zero] using
    blockExitsClean_midLoop (P := P) (lP := 0) (gP := id) (PreJ := Inv) (Inv := Inv) (s0 := s0)
      (tB := tB) (FB := FB) cnd
      (fun k s => ⟨fun c ⟨hpc, _⟩ T _ => runIn_out w M p o (o + 0) T c (by simp only [InR]; omega),
        fun c ⟨hpc, hI⟩ c' hc' => by
          simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
          subst hc'; exact ⟨⟨by omega, rfl, hI⟩, le_rfl⟩⟩)
      (by simpa [Nat.add_assoc] using hbr) (by simpa [Nat.add_assoc, Nat.add_comm 1 lb] using hjmp)
      hInvData hInvData h0 hB_spec hB_clean

private theorem ramRunWithin_runInOrHalt_sim {ι' : Type} {spec' : OracleSpec ι'}
    (impl : QueryImpl (unifSpec + spec) (OracleComp spec'))
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (lo hi T maxTime K : ℕ)
    (hmax : T ≤ maxTime) {β : Type}
    (φ : Option (List Bool × RAMCfg r) → Option β)
    (g : RAMCfg r → OracleComp (unifSpec + spec) (Option β)) :
    ∀ (c : RAMCfg r) (F : ℕ), T - c.time + K ≤ F →
      none ∉ support (simulateQ impl (runInOrHalt (spec := spec) w M p lo hi T c)) →
      (∀ c', some (.inl c') ∈
          support (simulateQ impl (runInOrHalt (spec := spec) w M p lo hi T c)) →
        ∀ F', K ≤ F' → simulateQ impl (φ <$> ramRunWithin (spec := spec) w M p maxTime F' c') =
          simulateQ impl (g c')) →
      simulateQ impl (φ <$> ramRunWithin (spec := spec) w M p maxTime F c) =
        simulateQ impl (obind (runInOrHalt w M p lo hi T c) fun res => match res with
          | .inl c' => g c'
          | .inr oc => pure (φ (some oc))) := by
  intro c
  induction h : T - c.time using Nat.strong_induction_on generalizing c with
  | _ _ ih =>
    intro F hF hnn hg
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < T
      · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
        have hstep := runInOrHalt_step (spec := spec) w M p lo hi T c hR hT
        rw [hstep] at hnn hg; rw [ramRunWithin_succ, hstep]
        unfold obind ramStepWithin at *
        rcases hp : p[c.pc]? with _ | instr
        · exact False.elim (hnn (by simp [hp, runInOrHaltK]))
        · simp only [hp] at hnn hg ⊢
          by_cases hpT : c.time + ramInstrPreCost w M instr c.data.regs ≤ T
          · have hpM : c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime := by omega
            simp only [hpT, hpM, ite_true, bind_assoc, map_bind, simulateQ_bind] at hnn hg ⊢
            refine bind_congr_of_forall_mem_support _ fun s hs => ?_
            cases s with
            | next c₁ =>
              by_cases hc₁T : c₁.time ≤ T
              · have hc₁M : c₁.time ≤ maxTime := by omega
                simp only [hc₁T, hc₁M, ite_true, pure_bind, runInOrHaltK, simulateQ_pure]
                have hnn' : none ∉ support (simulateQ impl
                    (if c.time < c₁.time then runInOrHalt w M p lo hi T c₁ else pure none)) :=
                  fun hc => hnn ((mem_support_bind_iff _ _ _).2 ⟨.next c₁, hs, by
                    simpa only [hc₁T, ite_true, pure_bind, runInOrHaltK, simulateQ_pure] using hc⟩)
                split_ifs at hnn' ⊢ with ht
                · simpa [obind] using ih (T - c₁.time) (by omega) c₁ rfl F (by omega) hnn'
                    fun c' hc' => hg c' ((mem_support_bind_iff _ _ _).2 ⟨.next c₁, hs, by
                      simpa only [hc₁T, ite_true, pure_bind, runInOrHaltK, simulateQ_pure, ht]
                        using hc'⟩)
                · simp at hnn'
              · exact False.elim (hnn ((mem_support_bind_iff _ _ _).2
                  ⟨.next c₁, hs, by simp [hc₁T, runInOrHaltK]⟩))
            | halt out c₁ =>
              by_cases hc₁T : c₁.time ≤ T
              · have hc₁M : c₁.time ≤ maxTime := by omega
                simp [hc₁T, hc₁M, runInOrHaltK]
              · exact False.elim (hnn ((mem_support_bind_iff _ _ _).2
                  ⟨.halt out c₁, hs, by simp [hc₁T, runInOrHaltK]⟩))
            | fault =>
              exact False.elim (hnn ((mem_support_bind_iff _ _ _).2
                ⟨.fault, hs, by simp [runInOrHaltK]⟩))
          · exact False.elim (hnn (by simp [hpT, runInOrHaltK]))
      · rw [runInOrHalt_deadline w M p lo hi T c hR hT] at hnn; simp at hnn
    · rw [runInOrHalt_out w M p lo hi T c hR] at hg ⊢
      rw [obind_pure_some]; exact hg c (by simp) F (by omega)

end CleanCombinators
end CoreClean

/-! ## §2. `AlreadyGuarded` (`guardRun I A oa = oa`), `guardRun_idem`, & `WCost` Without `hPA` -/

section AlreadyGuardedSec

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private theorem guardRun_map_eq {A : AnsPred I} {α β : Type} (f : α → β)
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A (Option.map f <$> oa) = Option.map f <$> guardRun I A oa := by
  rw [← obind_pure_comp f oa, guardRun_obind]; simp only [guardRun_pure, obind_pure_comp]

private theorem guardRun_obind_eq {A : AnsPred I} {α β : Type}
    {x : OracleComp (unifSpec + wireSpec I) (Option α)}
    {g : α → OracleComp (unifSpec + wireSpec I) (Option β)}
    (hx : guardRun I A x = x) (hg : ∀ a, guardRun I A (g a) = g a) :
    guardRun I A (obind x g) = obind x g := by
  rw [guardRun_obind, hx]; exact obind_congr _ fun a _ => hg a

open Classical in
private theorem guardRun_query_inl {A : AnsPred I} {α : Type} (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A (liftM ((unifSpec + wireSpec I).query (.inl u)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inl u)) >>= fun v => guardRun I A (mx v) := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inl, bind_assoc]

open Classical in
private theorem guardRun_query_inr {A : AnsPred I} {α : Type} (g : I.Tag) (x : (I.dom g).denote)
    (mx : (unifSpec + wireSpec I).Range (.inr ⟨g, x⟩) → OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= mx) =
      liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) >>= fun a =>
        if A g x a then guardRun I A (mx a) else pure none := by
  unfold guardRun; rw [run_simulateQ_ansGuard_inr, bind_assoc]
  exact bind_congr fun a => by by_cases ha : A g x a <;> simp [ha]

open Classical in
private theorem guardRun_idem {A : AnsPred I} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) :
    guardRun I A (guardRun I A oa) = guardRun I A oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [guardRun_pure]
  | query_bind t _ ih =>
    rcases t with u | ⟨g, x⟩
    · rw [guardRun_query_inl, guardRun_query_inl]; exact bind_congr fun v => ih v
    · rw [guardRun_query_inr, guardRun_query_inr]
      exact bind_congr fun a => by by_cases ha : A g x a <;> simp [ha, ih a]

open Classical in
private theorem support_guardRun_subset {A : AnsPred I} {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) (Option α)) {x : α}
    (hx : some x ∈ support (guardRun I A oa)) : some x ∈ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => rwa [guardRun_pure] at hx
  | query_bind t _ ih =>
    rcases t with u | ⟨g, qx⟩
    · rw [guardRun_query_inl, mem_support_bind_iff] at hx
      obtain ⟨v, hv, hmx⟩ := hx; exact (mem_support_bind_iff _ _ _).2 ⟨v, hv, ih v hmx⟩
    · rw [guardRun_query_inr, mem_support_bind_iff] at hx
      obtain ⟨a, ha, hmx⟩ := hx
      split_ifs at hmx with hA
      · exact (mem_support_bind_iff _ _ _).2 ⟨a, ha, ih a hmx⟩
      · simp at hmx

private theorem guardRun_loopN_eq {A : AnsPred I} {σ : Type} (o lb : ℕ)
    (FB : σ → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (σ × RAMCfg numRegs)))
    (hFB : ∀ s c, guardRun I A (FB s c) = FB s c) :
    ∀ k s c, guardRun I A (loopN (spec := wireSpec I) o lb FB k s c) = loopN o lb FB k s c
  | 0, _, _ => by simp [loopN]
  | k + 1, s, c => guardRun_obind_eq (hFB s _) fun sc => guardRun_loopN_eq o lb FB hFB k sc.1 _

private theorem guardRun_midLoopN_eq {A : AnsPred I} {σ : Type} (o lP lb : ℕ)
    (gP : RAMCfg numRegs → RAMCfg numRegs)
    (FB : σ → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (σ × RAMCfg numRegs)))
    (hFB : ∀ s c, guardRun I A (FB s c) = FB s c) :
    ∀ k s c, guardRun I A (midLoopN (spec := wireSpec I) o lP lb gP FB k s c) =
      midLoopN o lP lb gP FB k s c
  | 0, _, _ => by simp [midLoopN]
  | k + 1, s, c => guardRun_obind_eq (hFB s _) fun sc => guardRun_midLoopN_eq o lP lb gP FB hFB k sc.1 _

private theorem guardRun_loopMdl_eq {A : AnsPred I} {α : Type} (o lb : ℕ)
    (Fp : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (post : RAMCfg numRegs → RAMCfg numRegs) (hFp : ∀ x c, guardRun I A (Fp x c) = Fp x c) :
    ∀ (xs : List α) c,
      guardRun I A (loopMdl (spec := wireSpec I) o lb Fp post xs c) = loopMdl o lb Fp post xs c
  | [], _ => by simp [loopMdl]
  | x :: xs, _ =>
    guardRun_obind_eq (hFp x _) fun bc => by
      cases bc.1 <;> [exact guardRun_loopMdl_eq o lb Fp post hFp xs _; simp]

private theorem guardRun_cfmLoopModel_eq {A : AnsPred I} {α : Type} (dst o_loop lp lm : ℕ)
    (Fp : α → RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (Bool × RAMCfg numRegs)))
    (gM : α → RAMCfg numRegs → RAMCfg numRegs) (mark : α → α)
    (hFp : ∀ u c, guardRun I A (Fp u c) = Fp u c) :
    ∀ (xs : List α) (pref : List α) (y : α) (c : RAMCfg numRegs),
      guardRun I A (cfmLoopModel dst o_loop lp lm Fp gM mark pref y xs c) =
        cfmLoopModel dst o_loop lp lm Fp gM mark pref y xs c
  | [], _, y, _ => guardRun_obind_eq (hFp y _) fun bc => by cases bc.1 <;> simp
  | z :: zs, pref, y, _ =>
    guardRun_obind_eq (hFp y _) fun bc => by
      cases bc.1
      · exact guardRun_cfmLoopModel_eq dst o_loop lp lm Fp gM mark hFp zs (pref ++ [y]) z _
      · simp

private theorem wireQueriesWithin_imp_wCost {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {wt : I.Tag → ℕ} (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop) {α : Type}
    (oa : OracleComp (unifSpec + wireSpec I) α) :
    ∀ rem, WireQueriesWithin I Q wt oa rem → WCost P (fun q => wt q.1) oa rem := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; simp [WCost]
  | query_bind t _ ih =>
    intro rem h
    simp only [WireQueriesWithin, WCost, construct_query_bind] at h ⊢
    rcases t with u | ⟨g, x⟩
    · exact fun v => ih v rem (h v)
    · exact ⟨h.1, fun y _ => ih y _ (h.2.2 y)⟩

/-- Additive congruence/monotonicity of `WCost` across `bind` along `supportWhere Ok`. -/
theorem wCost_bind_add_where {ι' : Type} {spec' : OracleSpec ι'}
    {Ok : ∀ q : spec'.Domain, spec'.Range q → Prop} {wt : spec'.Domain → ℕ}
    {α β γ : Type} (oa : OracleComp (unifSpec + spec') α)
    (f : α → OracleComp (unifSpec + spec') β)
    (g : α → OracleComp (unifSpec + spec') γ) (rem₂ : ℕ)
    (hfg : ∀ a ∈ supportWhere Ok oa, ∀ r, WCost Ok wt (f a) r → WCost Ok wt (g a) (r + rem₂)) :
    ∀ rem₁, WCost Ok wt (oa >>= f) rem₁ → WCost Ok wt (oa >>= g) (rem₁ + rem₂) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro rem₁ h; exact hfg a (by simp [supportWhere]) rem₁ (by simpa using h)
  | query_bind t _ ih =>
    intro rem₁ h
    rw [bind_assoc] at h ⊢
    simp only [WCost, construct_query_bind] at h ⊢
    rcases t with u | q
    · exact fun v => ih v (fun a ha => hfg a (by
        simp only [supportWhere, construct_query_bind, Set.mem_iUnion]; exact ⟨v, ha⟩)) rem₁ (h v)
    · have hwt : wt q ≤ rem₁ := h.1
      refine ⟨by omega, fun y hy => ?_⟩
      rw [show rem₁ + rem₂ - wt q = (rem₁ - wt q) + rem₂ by omega]
      exact ih y (fun a ha => hfg a (by
        simp only [supportWhere, construct_query_bind, Set.mem_iUnion, exists_prop]; exact ⟨y, hy, ha⟩))
        (rem₁ - wt q) (h.2 y hy)

/-- Transfer `WCost` from `runIn` on `[lo, hi)` (`rem₁`) plus tail `ramRunWithin` on normal exits
(`rem₂`) to `ramRunWithin` (`rem₁ + rem₂`). -/
theorem wCost_ramRunWithin_of_runIn_add {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)] {r : ℕ}
    (Ok : ∀ q : spec'.Domain, spec'.Range q → Prop) (wt : spec'.Domain → ℕ)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (lo hi maxTime : ℕ) :
    ∀ (F : ℕ) (c : RAMCfg r) (rem₁ rem₂ : ℕ),
      WCost Ok wt (runIn (spec := spec') w M p lo hi maxTime c) rem₁ →
      (∀ c₁, some c₁ ∈ supportWhere Ok (runIn (spec := spec') w M p lo hi maxTime c) →
        ∀ F', WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F' c₁) rem₂) →
      WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F c) (rem₁ + rem₂)
  | 0, _, rem₁, rem₂, _, _ => by rw [ramRunWithin_zero]; exact wCost_pure none (rem₁ + rem₂)
  | F + 1, c, rem₁, rem₂, hRun, hTail => by
    by_cases hR : InR lo hi c.pc
    · by_cases hT : c.time < maxTime
      · rw [ramRunWithin_succ]; rw [runIn_step w M p lo hi maxTime c hR hT] at hRun hTail
        refine wCost_bind_add_where (ramStepWithin w M maxTime p c) _ _ rem₂
          (fun s hs r hr => ?_) rem₁ hRun
        cases s with
        | fault => exact wCost_pure none (r + rem₂)
        | halt out c' => exact wCost_pure (some (out, c')) (r + rem₂)
        | next c₁ =>
          obtain ⟨hst, -⟩ :=
            mem_support_ramStep_of_ramStepWithin w M maxTime p c c₁ (supportWhere_subset_support Ok _ hs)
          have hlt : c.time < c₁.time := by
            rcases hp : p[c.pc]? with _ | instr
            · simp [ramStep, hp] at hst
            · have := ramInstrPreCost_le_of_next w M p hp hst
              have := ramInstrPreCost_pos w M instr c.data.regs; omega
          dsimp only [runInK] at hr
          rw [ite_eq_left hlt] at hr
          exact wCost_ramRunWithin_of_runIn_add Ok wt w M p lo hi maxTime F c₁ r rem₂ hr
            fun c₂ hc₂ F' => hTail c₂ ((mem_supportWhere_bind Ok).2 ⟨.next c₁, hs, by
              simpa only [runInK, ite_eq_left hlt] using hc₂⟩) F'
      · rw [ramRunWithin_succ, ramStepWithin_ge_maxTime w M maxTime p c hT, pure_bind]
        exact wCost_pure none (rem₁ + rem₂)
    · rw [runIn_out w M p lo hi maxTime c hR] at hTail
      exact wCost_mono (hTail c (by simp [supportWhere]) (F + 1)) (Nat.le_add_left rem₂ rem₁)

/-- Transfer `WCost` from `runIn` on `[lo, hi)` to `ramRunWithin` when normal exits spend `0` weight. -/
theorem wCost_ramRunWithin_of_runIn {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)] {r : ℕ}
    (Ok : ∀ q : spec'.Domain, spec'.Range q → Prop) (wt : spec'.Domain → ℕ)
    (w : ℕ) (M : RAMMacros) (p : RAMProgram r) (lo hi maxTime F : ℕ) (c : RAMCfg r) (rem : ℕ)
    (hRun : WCost Ok wt (runIn (spec := spec') w M p lo hi maxTime c) rem)
    (hTail : ∀ c₁, some c₁ ∈ supportWhere Ok (runIn (spec := spec') w M p lo hi maxTime c) →
      ∀ F', WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F' c₁) 0) :
    WCost Ok wt (ramRunWithin (spec := spec') w M p maxTime F c) rem := by
  simpa only [Nat.add_zero] using
    wCost_ramRunWithin_of_runIn_add Ok wt w M p lo hi maxTime F c rem 0 hRun hTail

end AlreadyGuardedSec

/-! ## §3. Compiler Lift `CompOKGClean` / `GenOKCClean` / `GenOKCFClean` (`compCostAtL`) -/

section CompilerClean

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Halt-clean + `AlreadyGuarded` strengthened computation contract. -/
@[expose] def CompOKGClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (p : RAMProgram numRegs) (o len : ℕ) (cm : Comp O I Γ t)
    (offs : Slots) (dst room : ℕ) (time : Env Γ → ℕ) : Prop :=
  (∀ ρ hb, ∃ F, (∀ c, guardRun I A (F c) = F c) ∧
    CompOKGAt w M enc A p o len cm offs dst room time ρ hb F) ∧
  ∀ ρ hb, BlockExitsClean (spec := wireSpec I) P w M p o len
    (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ) (time ρ)

/-- `GenOKCF` upgraded to `CompOKGClean P`. -/
@[expose] def GenOKCFClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (F : Env Γ → ℕ)
    (cm : Comp O I Γ t) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∃ time : Env Γ → ℕ, (∀ ρ, time ρ ≤ F ρ) ∧
    ∀ (p : RAMProgram numRegs) offs dst room o, req ≤ room → BlockAt p o (g offs dst o) →
      CompOKGClean P w M enc A p o len cm offs dst room time

/-- `GenOKC` upgraded to `CompOKGClean P`. -/
abbrev GenOKCClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (B : ℕ)
    {Γ : List (Ty S)} {t : Ty S} (g : Gen) (len req : ℕ) (X : Env Γ → ℕ)
    (cm : Comp O I Γ t) : Prop :=
  GenOKCFClean P w M enc A g len req (fun ρ => B * cm.cost + X ρ) cm

/-- `PrimOKC` upgraded to `CompOKGClean P`. -/
@[expose] def PrimOKCClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    {d u : Ty S} (g : Gen) (len req : ℕ)
    (cm : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (Y : d.denote → ℕ) : Prop :=
  (∀ offs dst o, (g offs dst o).length = len) ∧
  ∀ (Δ : List (Ty S)), ∃ time : Env (d :: Δ) → ℕ, (∀ x ρ, time (.cons x ρ) ≤ Y x) ∧
    ∀ (p : RAMProgram numRegs) offs dst room o, req ≤ room → BlockAt p o (g offs dst o) →
      CompOKGClean P w M enc A p o len (cm Δ) offs dst room time

/-- Tag-relativized `QueryCode` clean contract. -/
@[expose] def QueryCodeCleanOn
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w : ℕ) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : ℕ) (U : I.Tag → Prop) (qc : QueryCode I) : Prop :=
  ∀ g, U g → PrimOKCClean (O := O) P w M enc A (qc.gQ g) (qc.lQ g) (qc.rQ g)
    (fun _ => Comp.query g (.var .zero)) (fun x => B * I.qCost g + qc.XQ g x)

section CleanRules

variable (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
  {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  {p : RAMProgram numRegs}

private theorem ba_split {o o' la : ℕ} {a b : List (RAMInstr numRegs)}
    (h : BlockAt p o (a ++ b)) (ha : a.length = la) (ho : o + la = o' := by omega) :
    BlockAt p o a ∧ BlockAt p o' b :=
  ⟨h.left, blockAt_cast o' h.right (by rw [ha, ho])⟩

private theorem ba_cons {o o' : ℕ} {i : RAMInstr numRegs} {b : List (RAMInstr numRegs)}
    (h : BlockAt p o (i :: b)) (ho : o + 1 = o' := by omega) :
    p[o]? = some i ∧ BlockAt p o' b :=
  ⟨by simpa using h 0 (Nat.zero_lt_succ _),
   fun k hk => by simpa [← ho, Nat.add_assoc, Nat.add_comm 1 k] using h (k + 1) (Nat.succ_lt_succ hk)⟩

private theorem compOKGClean_of_both {Γ : List (Ty S)} {t : Ty S} {o len : ℕ} {cm : Comp O I Γ t}
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : ∀ ρ hb,
      (∃ F, (∀ c, guardRun I A (F c) = F c) ∧ CompOKGAt w M enc A p o len cm offs dst room time ρ hb F) ∧
      BlockExitsClean (spec := wireSpec I) P w M p o len
        (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc A cm ρ) (time ρ)) :
    CompOKGClean P w M enc A p o len cm offs dst room time :=
  ⟨fun ρ hb => (h ρ hb).1, fun ρ hb => (h ρ hb).2⟩

private theorem straight_det_len (w' : ℕ) (M' : RAMMacros) {o l : ℕ} (is : List (RAMInstr numRegs))
    (hb : BlockAt p o is) (hl : is.length = l) :
    let _ := P
    BlockSpec (spec := wireSpec I) w' M' p o l (fun c => SafeAll w' is c)
      (fun c c' => c' = execs is c ∧ True) l (fun c => pure (some (execs is c))) := by
  have h := straight_det (spec := wireSpec I) (w := w') (M := M') is hb; rwa [hl] at h

theorem GenOKCFClean.mono {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {Γ : List (Ty S)} {t : Ty S} {g : Gen} {len req : ℕ} {F F' : Env Γ → ℕ} {cm : Comp O I Γ t}
    (h : GenOKCFClean P' w M enc A g len req F cm) (hF : ∀ ρ, F ρ ≤ F' ρ) :
    GenOKCFClean P' w M enc A g len req F' cm :=
  ⟨h.1, let ⟨tm, hb, ok⟩ := h.2; ⟨tm, fun ρ => (hb ρ).trans (hF ρ), ok⟩⟩

theorem PrimOKCClean.mono_time {P' : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    {d u : Ty S} {g : Gen} {len req : ℕ}
    {cm : (Δ : List (Ty S)) → Comp O I (d :: Δ) u} {Y Y' : d.denote → ℕ}
    (h : PrimOKCClean P' w M enc A g len req cm Y) (hY : ∀ x, Y x ≤ Y' x) :
    PrimOKCClean P' w M enc A g len req cm Y' :=
  ⟨h.1, fun Δ => let ⟨tm, hb, ok⟩ := h.2 Δ; ⟨tm, fun x ρ => (hb x ρ).trans (hY x), ok⟩⟩

private theorem CompOKGClean.mono_time {Γ : List (Ty S)} {t : Ty S} {o len : ℕ}
    {cm : Comp O I Γ t} {offs : Slots} {dst room : ℕ} {time time' : Env Γ → ℕ}
    (h : CompOKGClean P w M enc A p o len cm offs dst room time) (ht : ∀ ρ, time ρ ≤ time' ρ) :
    CompOKGClean P w M enc A p o len cm offs dst room time' := by
  refine ⟨fun ρ hb => ?_, fun ρ hb =>
    (h.2 ρ hb).mono (fun _ _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩) (ht ρ)⟩
  obtain ⟨F, hAG, hEq, hJ⟩ := h.1 ρ hb
  exact ⟨F, hAG, hEq, hJ.mono (fun _ hc => ⟨FramePre.mono_head hc.1 (ht ρ), hc.2⟩)
    (fun _ _ _ _ ⟨hd, hv⟩ => ⟨(Mid.ofDisc hd).discipline (ht ρ) hd.2.2.2.1, hv⟩) (ht ρ)⟩

private theorem CompOKGClean.congr {Γ : List (Ty S)} {t : Ty S} {o len : ℕ}
    {cm₁ cm₂ : Comp O I Γ t} {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : CompOKGClean P w M enc A p o len cm₁ offs dst room time)
    (hW : ∀ ρ, wireEval cm₁ ρ = wireEval cm₂ ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A cm₂ ρ → compFitsW w enc A cm₁ ρ) :
    CompOKGClean P w M enc A p o len cm₂ offs dst room time := by
  refine ⟨fun ρ hb => ?_, fun ρ hb =>
    (h.2 ρ hb).mono (fun _ _ hc => ⟨hc.1, hfit ρ hc.1.2.2.2.2.2.2 hc.2⟩) le_rfl⟩
  obtain ⟨F, hAG, hEq, hJ⟩ := h.1 ρ hb
  exact ⟨F, hAG, fun c => by simp only [wireEvalA, ← hW ρ]; exact hEq c,
    hJ.mono (fun _ hc => ⟨hc.1, hfit ρ hc.1.2.2.2.2.2.2 hc.2⟩)
      (fun _ _ _ _ ⟨hd, hv⟩ => ⟨hd, by rwa [← hW ρ]⟩) le_rfl⟩

private theorem compOKGClean_of_compOKG_noInrQ {Γ : List (Ty S)} {t : Ty S} {o len : ℕ}
    {cm : Comp O I Γ t} {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (hok : CompOKG w M enc A p o len cm offs dst room time)
    (hno : ∀ ρ, NoInrQ (spec := wireSpec I) (wireEval cm ρ)) :
    CompOKGClean P w M enc A p o len cm offs dst room time := by
  have hAux : ∀ ρ hb, ∃ F, (∀ c, guardRun I A (F c) = F c) ∧ (∀ c, none ∉ support (F c)) ∧
      CompOKGAt w M enc A p o len cm offs dst room time ρ hb F := by
    intro ρ hb
    obtain ⟨F, hEq, hJ⟩ := hok ρ hb
    have hW : wireEvalA I A cm ρ = some <$> wireEval cm ρ := ansGuard_run_of_noInrQ I _ (hno ρ)
    have hNoF : ∀ c, NoInrQ (spec := wireSpec I) (F c) := fun c =>
      noInrQ_of_guardRun I _ ((noInrQ_map_iff (Option.map Prod.fst) _).1
        (by rw [hEq c, hW]; exact (noInrQ_map_iff some _).2 (hno ρ)))
    have hAG : ∀ c, guardRun I A (F c) = F c := fun c => guardRun_of_noInrQ I _ (hNoF c)
    refine ⟨F, hAG, fun c hn => ?_, hEq, hJ⟩
    have hm : none ∈ support (Option.map Prod.fst <$> guardRun I A (F c)) := by
      rw [hAG c, support_map]; exact ⟨none, hn, rfl⟩
    rw [hEq c, hW, support_map] at hm; obtain ⟨_, -, he⟩ := hm; cases he
  refine ⟨fun ρ hb => let ⟨F, hAG, _, hAt⟩ := hAux ρ hb; ⟨F, hAG, hAt⟩, fun ρ hb => ?_⟩
  obtain ⟨F, _, hnn, _, hJ⟩ := hAux ρ hb
  exact blockExitsClean_of_spec_total hJ.toBlockSpec fun c _ hc =>
    ⟨hc, fun hn => by
      have hn' := supportWhere_subset_support P _ hn; rw [support_map] at hn'
      obtain ⟨_ | _, ho', he⟩ := hn'
      · exact hnn c ho'
      · cases he⟩

private theorem CompOKGClean_ret {Γ : List (Ty S)} {t : Ty S} {o len : ℕ} (e : Expr O Γ t)
    {offs : Slots} {dst room : ℕ} {time : Env Γ → ℕ}
    (h : ExprOK w M enc p o len e offs dst room time) :
    CompOKGClean P w M enc A p o len (Comp.ret e : Comp O I Γ t) offs dst room time :=
  compOKGClean_of_compOKG_noInrQ P (CompOKG_ret e h) fun _ => trivial

private theorem pre_sub {Γ : List (Ty S)} {ρ : Env Γ} {offs : Slots} {hb dst room T T' : ℕ}
    {c : RAMCfg numRegs} (hP : FramePre w enc ρ offs hb dst room T c) (hr : 1 ≤ room) (ht : T' ≤ T) :
    FramePre w enc ρ offs hb (dst + 1) (room - 1) T' c :=
  FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1) hP
    (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) ht

/-- `bind` clean compiler rule. -/
private theorem genCFClean_bind {Γ : List (Ty S)} {t u : Ty S} (c : Comp O I Γ t)
    (k : Comp O I (t :: Γ) u) {gc gk : Gen} {lc lk rc rk : ℕ}
    {Fc : Env Γ → ℕ} {Fk : Env (t :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hC : GenOKCFClean P w M enc A gc lc rc Fc c)
    (hK : GenOKCFClean P w M enc A gk lk rk Fk k)
    (hY : ∀ ρ, ∀ x ∈ gsupp I A (wireEval c ρ), Fk (.cons x ρ) ≤ Y ρ) :
    GenOKCFClean P w M enc A (codeLet gc gk lc lk) (lc + lk + 6)
      (max 3 (max (rc + 1) (rk + 2))) (fun ρ => Fc ρ + Y ρ + 6) (Comp.bind c k) := by
  obtain ⟨hlC, tc, hbC, okC⟩ := hC
  obtain ⟨hlK, tk, hbK, okK⟩ := hK
  refine ⟨fun offs dst o => by simp [codeLet, hlC, hlK, copyFin_length]; omega,
    fun ρ => tc ρ + Y ρ + 6, fun ρ => by have := hbC ρ; dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeLet, List.append_assoc] at hblk
  obtain ⟨bC, hblk⟩ := ba_split hblk (hlC _ _ _) (o' := o + lc)
  obtain ⟨bK, hfin⟩ := ba_split hblk (hlK _ _ _) (o' := o + lc + lk)
  have hc := okC p offs (dst + 1) (room - 1) o (by omega) bC
  have hk := okK p ((dst + 1) :: offs) (dst + 2) (room - 2) (o + lc) (by omega) bK
  have htk : ∀ ρ x, x ∈ gsupp I A (wireEval c ρ) → tk (.cons x ρ) ≤ Y ρ :=
    fun ρ x hx => (hbK (.cons x ρ)).trans (hY ρ x hx)
  refine compOKGClean_of_both P fun ρ hb => ?_
  obtain ⟨Fc', hAGc, hAtc⟩ := hc.1 ρ hb
  choose Fk' hAGk hAtk using fun x : t.denote => hk.1 (.cons x ρ) hb
  have hAt := CompOKG_bind_of c k offs dst room o lc lk tc tk Y (by omega) htk ρ hb hAtc hAtk hfin
  refine ⟨⟨bindModel dst Fc' Fk', fun c₀ =>
      guardRun_obind_eq (hAGc c₀) fun xc => guardRun_obind_eq (hAGk xc.1 xc.2) fun _ =>
        guardRun_pure A _, hAt⟩, fun T c₀ hpc₀ ⟨hP₀, hfit₀⟩ hT => ?_⟩
  have hPc : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tc ρ) c₀ ∧ compFitsW w enc A c ρ :=
    ⟨pre_sub hP₀ (by omega) (by omega), (fits_bind.1 hfit₀).1⟩
  refine cleanAt_step_sub (P := P) ⟨le_rfl, by omega⟩
    ((hc.2 ρ hb) T c₀ hpc₀ hPc (by omega)) (hAtc.2.run c₀ hpc₀ hPc T (by omega))
    (hAt.2.run c₀ hpc₀ ⟨hP₀, hfit₀⟩ T hT) fun x c₁ hxc₁ hpc₁ htm₁ hRun₁ => ?_
  obtain ⟨_, -, hdc, hga⟩ := hAtc.2.post c₀ hpc₀ hPc x c₁ hxc₁
  have hv := (fits_bind.1 hfit₀).2 x hga; have htx := htk ρ x hga
  have hPk : FramePre w enc (.cons x ρ) ((dst + 1) :: offs) hb (dst + 2) (room - 2)
      (tk (.cons x ρ)) c₁ ∧ compFitsW w enc A k (.cons x ρ) :=
    ⟨bind_keyK (tB := tk (.cons x ρ)) (by omega) (by omega) hP₀ hdc hv.1, hv.2⟩
  exact cleanAt_step_tail (P := P) ⟨by omega, by omega⟩
    ((hk.2 (.cons x ρ) hb) T c₁ hpc₁ hPk (by omega)) ((hAtk x).2.run c₁ hpc₁ hPk T (by omega))
    hRun₁ hAt.2 hpc₀ ⟨hP₀, hfit₀⟩ le_rfl fun vc hvc =>
      (mem_support_bind_iff _ _ _).2 ⟨some (x, c₁), hxc₁,
        (mem_support_bind_iff _ _ _).2 ⟨some vc, hvc, by simp⟩⟩

/-- Generic binder arm (`payloadCopy` + `s` + `copyFin`) clean transfer. -/
private theorem armBindC_exitsClean {Γ : List (Ty S)} {t u : Ty S} (ρ : Env Γ) (hb : ℕ)
    (v : t.denote) (cm : Comp O I Γ u) (s : Comp O I (t :: Γ) u)
    (offs : Slots) (dst room o i ls T : ℕ) (tS : Env (t :: Γ) → ℕ)
    (Q : RAMCfg numRegs → Prop) (hroom : 4 ≤ room) (hi : i ≤ 1) (hT : 9 + tS (.cons v ρ) + 6 ≤ T)
    (hQ : ∀ c, Q c → c.data.mem (c.data.regs regFp + (dst + 1)) + i + 1 ≤ c.data.regs regHp ∧
      Repr w enc hb (c.data.regs regHp) c.data.mem t v
        (c.data.mem (c.data.mem (c.data.regs regFp + (dst + 1)) + i)))
    (hv : ∀ c, Q c → compFitsW w enc A cm ρ → EnvFitsW w enc ρ → ValFitsW w enc t v)
    (hs : ∀ c, Q c → compFitsW w enc A cm ρ → compFitsW w enc A s (.cons v ρ))
    (hpc : BlockAt p o (payloadCopy dst i 2))
    (hS : CompOKGClean P w M enc A p (o + 9) ls s ((dst + 2) :: offs) (dst + 3) (room - 3) tS)
    (hfin : BlockAt p (o + 9 + ls) (copyFin (dst + 3) dst)) :
    BlockExitsClean (spec := wireSpec I) P w M p o (9 + ls + 6)
      (fun c => FramePre w enc ρ offs hb dst room T c ∧ compFitsW w enc A cm ρ ∧ Q c) T := by
  have hP0 := straight_det_len P w M (payloadCopy dst i 2) hpc (payloadCopy_length dst i 2)
  have hfinRaw := straight_det_len P w M (copyFin (dst + 3) dst) (by simpa [Nat.add_assoc] using hfin)
    (copyFin_length (dst + 3) dst)
  intro Tlim c hpc0 ⟨hF, hfit, hq⟩ hTlim
  have hpf := pre_fits hF; obtain ⟨hxh, hrx⟩ := hQ c hq
  obtain ⟨hsafePC, hm, hr⟩ := payloadCopy_spec dst room i 2 hb v c (by omega) (by omega) hpf.1
    hpf.2.2.2.1 hpf.2.2.2.2 (by have := fits_one hF; unfold Fits at this ⊢; omega)
    (by have := hpf.2.1 0 (Nat.zero_le _); unfold Fits at this ⊢; omega) hrx
  refine cleanAt_det_sub (P := P) ⟨le_rfl, by omega⟩ hP0 hpc0 hsafePC (by omega)
    fun hpc1 htm1 _ => ?_
  set c₁ := execs (payloadCopy dst i 2) c
  have hP' := pre_of_mid (dst' := dst + 3) (room' := room - 3) hF hm (by omega) (by omega) (by omega)
  obtain ⟨-, ho, -, -, -, hfit_hp0, henv0⟩ := hF
  obtain ⟨hF1, -, hb1, hw1, hbh1, hfit1, henv1⟩ := hP'
  have hFP1 : FramePre w enc (.cons v ρ) ((dst + 2) :: offs) hb (dst + 3) (room - 3)
      (tS (.cons v ρ)) c₁ :=
    ⟨⟨hr, hF1⟩, fun o' ho' => by
      rcases List.mem_cons.1 ho' with rfl | ho'
      · omega
      · have := ho o' ho'; omega,
      hb1, hw1, hbh1, Nat.lt_of_le_of_lt (by omega) hfit1, ⟨hv c hq hfit henv0, henv1⟩⟩
  have hfits1 : compFitsW w enc A s (.cons v ρ) := hs c hq hfit
  obtain ⟨Fs, _, _, hJs⟩ := hS.1 (.cons v ρ) hb
  intro o_res hm1
  rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := o + 9) (b := o + 9 + ls) Tlim
    ⟨by omega, by omega⟩ c₁] at hm1
  refine cleanExit_obind ((hS.2 (.cons v ρ) hb) Tlim c₁ hpc1 ⟨hFP1, hfits1⟩ (by omega))
    (fun c₂ hr₂ hpc₂ htm₂ o_res₂ hm₂ => ?_) (fun _ => rfl) o_res hm1
  obtain ⟨w', ho'⟩ := mem_support_of_inl_runIn (hJs.run c₁ hpc1 ⟨hFP1, hfits1⟩ Tlim (by omega)) hr₂
  obtain ⟨_, -, hds, _⟩ := hJs.post c₁ hpc1 ⟨hFP1, hfits1⟩ w' c₂ ho'
  have hsafeF : SafeAll w (copyFin (dst + 3) dst) c₂ := by
    have hfp_eq := hds.1; have hhp_le := hds.2.1; have hhp_ub := hds.2.2.1
    have hFhp : Fits w (c₂.data.regs regHp + 6) := fits_mono hfit_hp0 (by have := hm.2.2.1; omega)
    simp only [regFp] at hw1 hfp_eq
    simp [copyFin, loadSlot, storeSlot, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, r2, r4, regFp, hfp_eq]
    exact ⟨fits_mono hFhp (by omega), fits_mono hFhp (by omega), fits_mono hFhp (by omega), fits_mono hFhp (by omega)⟩
  exact cleanAt_det_sub (P := P) ⟨by omega, le_rfl⟩ hfinRaw (by omega) hsafeF (by omega)
    (fun hpc3 htm3 _ o_res₃ hm₃ => by
      rw [show o + (9 + ls) + 6 = o + (9 + ls + 6) by omega] at hm₃
      rw [runInOrHalt_out w M p o (o + (9 + ls + 6)) Tlim _ (by simp only [InR]; omega),
        supportWhere_pure, Set.mem_singleton_iff] at hm₃
      exact hm₃ ▸ ⟨by omega, by omega⟩) o_res₂ hm₂

/-- Generic two-way case (`e` + `head` + `branch` + arms) for `BlockExitsClean P`. -/
private theorem caseGenC_clean {Γ : List (Ty S)} {ts t : Ty S} (cm : Comp O I Γ t)
    (e : Expr O Γ ts) (bsel : Env Γ → Bool) (head : List (RAMInstr numRegs))
    (dec : (ℕ → ℕ) → ℕ → ℕ) (offs : Slots) (dst room o ls hl le lt : ℕ)
    (tS tArm : Env Γ → ℕ) (hroom : 2 ≤ room)
    (hfits : ∀ ρ, compFitsW w enc A cm ρ → exprFitsW w enc e ρ)
    (hS : ExprOK w M enc p o ls e offs (dst + 1) (room - 1) tS)
    (hhead : BlockAt p (o + ls) head) (hhl : head.length = hl)
    (hmem : ∀ c : RAMCfg numRegs, (execs head c).data.mem = c.data.mem)
    (hfp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regFp = c.data.regs regFp)
    (hhp : ∀ c : RAMCfg numRegs, (execs head c).data.regs regHp = c.data.regs regHp)
    (h3 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r3 = 0)
    (h2 : ∀ c : RAMCfg numRegs, (execs head c).data.regs r2 = dec c.data.mem (c.data.regs regFp))
    (hdec : ∀ (ρ : Env Γ) (hb : ℕ) (c : RAMCfg numRegs),
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      (0 < dec c.data.mem (c.data.regs regFp) ↔ bsel ρ = true))
    (hsafe : ∀ (ρ : Env Γ) (hb : ℕ) (c : RAMCfg numRegs),
      FramePre w enc ρ offs hb dst room hl c →
      Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
        (c.data.mem (c.data.regs regFp + (dst + 1))) →
      SafeAll w head c)
    (hbr : p[o + (ls + hl)]? = some (.branch (.lt r3 r2) (o + (ls + hl) + le + 2)))
    (hE : ∀ (ρ : Env Γ) (hb : ℕ), bsel ρ = false →
      BlockExitsClean (spec := wireSpec I) P w M p (o + (ls + hl) + 1) le
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1)))) (tArm ρ))
    (hj : p[o + (ls + hl) + 1 + le]? = some (.jump (o + (ls + hl) + (le + 2 + lt))))
    (hT : ∀ (ρ : Env Γ) (hb : ℕ), bsel ρ = true →
      BlockExitsClean (spec := wireSpec I) P w M p (o + (ls + hl) + le + 2) lt
        (fun c => FramePre w enc ρ offs hb dst room (tArm ρ) c ∧ compFitsW w enc A cm ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ts (e.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1)))) (tArm ρ)) :
    ∀ ρ hb, BlockExitsClean (spec := wireSpec I) P w M p o (ls + hl + (le + 2 + lt))
      (fun c => FramePre w enc ρ offs hb dst room (tS ρ + (hl + (tArm ρ + 2))) c ∧
        compFitsW w enc A cm ρ) (tS ρ + (hl + (tArm ρ + 2))) := by
  intro ρ hb Tlim c hpc ⟨hP, hfit⟩ hTlim
  obtain ⟨gS, hSSpec⟩ := hS ρ hb (spec := wireSpec I)
  have hHSpec := straight_det (spec := wireSpec I) (w := w) (M := M) head hhead
  rw [hhl] at hHSpec
  have hPreS : FramePre w enc ρ offs hb (dst + 1) (room - 1) (tS ρ) c ∧ exprFitsW w enc e ρ :=
    ⟨pre_sub hP (by omega) (by omega), hfits ρ hfit⟩
  refine cleanAt_det_sub (P := P) ⟨le_rfl, by omega⟩ hSSpec hpc hPreS (by omega)
    fun hpc1 htm1 ⟨_, _, hdS⟩ => ?_
  have hm := (Mid.ofDisc hdS).widen (dst := dst) (room := room) (by omega) (by omega)
  have hF1 : FramePre w enc ρ offs hb dst room (hl + (tArm ρ + 2)) (gS c) :=
    FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega)
  have hr1 := disc_repr hdS
  refine cleanAt_det_sub (P := P) ⟨by omega, by omega⟩ hHSpec hpc1
    (hsafe ρ hb (gS c) (FramePre.mono_head hF1 (by omega)) hr1) (by omega)
    fun hpc2 htm2 _ => ?_
  set c₂ := execs head (gS c)
  have hF2 : FramePre w enc ρ offs hb dst room (tArm ρ + 2) c₂ :=
    FramePre.mono_head (framePre_congr (hfp _) (hhp _) (hmem _) hF1) (by omega)
  have hr2 : Repr w enc hb (c₂.data.regs regHp) c₂.data.mem ts (e.eval ρ)
      (c₂.data.mem (c₂.data.regs regFp + (dst + 1))) := by rw [hhp, hmem, hfp]; exact hr1
  let ArmP : Bool → RAMCfg numRegs → Prop := fun b d =>
    bsel ρ = b ∧ FramePre w enc ρ offs hb dst room (tArm ρ) d ∧ compFitsW w enc A cm ρ ∧
      Repr w enc hb (d.data.regs regHp) d.data.mem ts (e.eval ρ)
        (d.data.mem (d.data.regs regFp + (dst + 1)))
  have hBr := blockExitsClean_ite (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
    (o := o + (ls + hl)) (le := le) (lt := lt) (tT := tArm ρ) (tE := tArm ρ) (t := tArm ρ + 2)
    (.lt r3 r2) (Pre := fun d => d = c₂) (PreT := ArmP true) (PreE := ArmP false) hbr hj
    (fun T' d hd ⟨hbs, h⟩ hTd => (hT ρ hb hbs) T' d hd h hTd)
    (fun T' d hd ⟨hbs, h⟩ hTd => (hE ρ hb hbs) T' d hd h hTd)
    (fun d _ hd hcnd => by
      subst hd; simp only [c₂, condHolds, h3 _, h2 _, decide_eq_true_eq] at hcnd
      exact ⟨⟨(hdec ρ hb (gS c) hr1).1 hcnd, FramePre.mono_head hF2 (by omega), hfit, hr2⟩, by omega⟩)
    (fun d _ hd hcnd => by
      subst hd; simp only [c₂, condHolds, h3 _, h2 _, decide_eq_false_iff_not] at hcnd
      have hbs : bsel ρ = false := by
        cases h : bsel ρ <;> [rfl; exact absurd ((hdec ρ hb (gS c) hr1).2 h) hcnd]
      exact ⟨⟨hbs, FramePre.mono_head hF2 (by omega), hfit, hr2⟩, by omega⟩)
  exact cleanAt_sub_out ⟨by omega, by omega⟩ (by omega) (by omega)
    (hBr Tlim c₂ (by omega) rfl (by omega))

private theorem genCFClean_ite {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool)
    (c d : Comp O I Γ t) {gb gc gd : Gen} {lb rb lc rc ld rd : ℕ}
    {Fb Fc Fd : Env Γ → ℕ} (hB6 : 6 ≤ B)
    (hB : GenOKF w M enc gb lb rb Fb b)
    (hC : GenOKCFClean P w M enc A gc lc rc Fc c)
    (hD : GenOKCFClean P w M enc A gd ld rd Fd d) :
    GenOKCFClean P w M enc A (codeIte gb gc gd lb lc ld) (lb + 4 + (ld + 2 + lc))
      (max 2 (max (rb + 1) (max rc rd)))
      (fun ρ => Fb ρ + (if b.eval ρ then Fc ρ else Fd ρ) + B) (Comp.ite b c d) := by
  obtain ⟨hlB, tB, hbB, okB⟩ := hB
  obtain ⟨hlC, tC, hbC, okC⟩ := hC
  obtain ⟨hlD, tD, hbD, okD⟩ := hD
  refine ⟨fun offs dst o => by simp [codeIte, hlB, hlC, hlD, iteHead_length]; omega,
    fun ρ => tB ρ + (if b.eval ρ then tC ρ else tD ρ) + 6,
    fun ρ => by have := hbB ρ; have := hbC ρ; have := hbD ρ; dsimp only; split_ifs <;> omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeIte, List.append_assoc, List.singleton_append] at hblk
  obtain ⟨b1, hblk⟩ := ba_split hblk (hlB _ _ _) (o' := o + lb)
  obtain ⟨h2, hblk⟩ := ba_split hblk (iteHead_length dst) (o' := o + (lb + 4))
  obtain ⟨h3, hblk⟩ := ba_cons hblk (o' := o + (lb + 4) + 1)
  obtain ⟨b4, hblk⟩ := ba_split hblk (hlD _ _ _) (o' := o + (lb + 4) + 1 + ld)
  obtain ⟨h5, b6⟩ := ba_cons hblk (o' := o + (lb + 4) + ld + 2)
  have h1 := okB p offs (dst + 1) (room - 1) o (by omega) b1
  have h4 := okD p offs dst room (o + (lb + 4) + 1) (by omega) b4
  have h6 := okC p offs dst room (o + (lb + 4) + ld + 2) (by omega) b6
  refine CompOKGClean.mono_time P (time := fun ρ => tB ρ + (4 + ((if b.eval ρ then tC ρ else tD ρ) + 2)))
    ⟨fun ρ hb => ?_, ?_⟩ fun _ => by omega
  · obtain ⟨gX, hgX⟩ := h1 ρ hb (spec := wireSpec I)
    obtain ⟨FA, hAGA, hAtA⟩ := h6.1 ρ hb; obtain ⟨FB, hAGB, hAtB⟩ := h4.1 ρ hb
    have hAt0 := CompOKG_ite_of b c d offs dst room o lb lc ld tB tC tD (by omega) ρ hb
      hgX h2 h3 hAtB h5 hAtA
    refine ⟨iteModel dst o lb lc ld (b.eval ρ) gX FA FB, fun _ => ?_, hAt0.1,
      hAt0.2.mono (fun _ hc => ⟨FramePre.mono_head hc.1 (by dsimp only; omega), hc.2⟩)
        (fun _ _ _ _ ⟨hd, hv⟩ => ⟨(Mid.ofDisc hd).discipline (by dsimp only; omega) hd.2.2.2.1, hv⟩)
        (by dsimp only; omega)⟩
    unfold iteModel; cases b.eval ρ
    · exact guardRun_obind_eq (hAGB _) fun _ => guardRun_pure A _
    · exact hAGA _
  · refine caseGenC_clean P (Comp.ite b c d) b (fun ρ => b.eval ρ) (iteHead dst)
      (fun mem fp => mem (fp + (dst + 1))) offs dst room o lb 4 ld lc tB
      (fun ρ => if b.eval ρ then tC ρ else tD ρ) (by omega) (fun _ h => h.1) h1 h2 (iteHead_length dst)
      (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
      (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2) (fun c => (iteHead_facts dst c).2.2.2.1)
      (fun ρ _ c hr => by cases hx : b.eval ρ <;> rw [hx] at hr <;> simp [Computational.Proofs.WordRAM.Compile.Interface.Repr] at hr <;> simp [hr])
      (fun _ _ c hF _ => let hpf := pre_fits hF; iteHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega))
      h3 (fun ρ hb hx => (h4.2 ρ hb).mono (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [hx] using hF, by simpa [hx] using hfit.2⟩) (by simp [hx]))
      h5 (fun ρ hb hx => (h6.2 ρ hb).mono (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [hx] using hF, by simpa [hx] using hfit.2⟩) (by simp [hx]))

private theorem genCFClean_caseOpt {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (e : Expr O Γ (.opt t))
    (n : Comp O I Γ u) (s : Comp O I (t :: Γ) u) {ge gn gs : Gen} {le re ln rn ls rs : ℕ}
    {Fe Fn : Env Γ → ℕ} {Fs : Env (t :: Γ) → ℕ} (hB21 : 21 ≤ B)
    (hE : GenOKF w M enc ge le re Fe e)
    (hN : GenOKCFClean P w M enc A gn ln rn Fn n)
    (hS : GenOKCFClean P w M enc A gs ls rs Fs s) :
    GenOKCFClean P w M enc A (codeCaseOpt ge gn gs le ln ls)
      (le + 4 + (ln + 2 + (9 + ls + 6))) (max 4 (max (re + 1) (max rn (rs + 3))))
      (fun ρ => Fe ρ + (e.eval ρ).elim (Fn ρ) (fun x => Fs (.cons x ρ)) + B)
      (Comp.caseOpt e n s) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlN, tN, hbN, okN⟩ := hN
  obtain ⟨hlS, tS, hbS, okS⟩ := hS
  refine ⟨fun offs dst o => by
      simp [codeCaseOpt, hlE, hlN, hlS, iteHead_length, payloadCopy_length, copyFin_length]; omega,
    fun ρ => tE ρ + (4 + (caseOptArm e tN tS ρ + 2)),
    fun ρ => by
      have := hbE ρ; have := hbN ρ
      rcases he : e.eval ρ with _ | x
      · simp only [caseOptArm, he, Option.elim]; omega
      · have := hbS (.cons x ρ); simp only [caseOptArm, he, Option.elim]; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeCaseOpt, List.append_assoc, List.singleton_append] at hblk
  obtain ⟨b1, hblk⟩ := ba_split hblk (hlE _ _ _) (o' := o + le)
  obtain ⟨h2, hblk⟩ := ba_split hblk (iteHead_length dst) (o' := o + (le + 4))
  obtain ⟨h3, hblk⟩ := ba_cons hblk (o' := o + (le + 4) + 1)
  obtain ⟨b4, hblk⟩ := ba_split hblk (hlN _ _ _) (o' := o + (le + 4) + 1 + ln)
  obtain ⟨h5, hblk⟩ := ba_cons hblk (o' := o + (le + 4) + ln + 2)
  obtain ⟨h6, hblk⟩ := ba_split hblk (payloadCopy_length dst 0 2) (o' := o + (le + 4) + ln + 2 + 9)
  obtain ⟨b7, h8⟩ := ba_split hblk (hlS _ _ _) (o' := o + (le + 4) + ln + 2 + 9 + ls)
  have h1 := okE p offs (dst + 1) (room - 1) o (by omega) b1
  have h4 := okN p offs dst room (o + (le + 4) + 1) (by omega) b4
  have h7 := okS p ((dst + 2) :: offs) (dst + 3) (room - 3) (o + (le + 4) + ln + 2 + 9) (by omega) b7
  refine ⟨fun ρ hb => ?_, ?_⟩
  · obtain ⟨gS, hgS⟩ := h1 ρ hb (spec := wireSpec I)
    obtain ⟨FN, hAGN, hAtN⟩ := h4.1 ρ hb
    choose FB hAGB hAtB using fun v : t.denote => h7.1 (.cons v ρ) hb
    refine ⟨caseOptModel dst o le ln ls (e.eval ρ) gS FN FB, fun _ => ?_,
      CompOKG_caseOpt_of e n s offs dst room o le ln ls tE tN tS (by omega) ρ hb
        hgS h2 h3 hAtN h5 h6 hAtB h8⟩
    unfold caseOptModel caseGenModel armBindModel
    rcases e.eval ρ with _ | v
    · exact guardRun_obind_eq (hAGN _) fun _ => guardRun_pure A _
    · exact guardRun_obind_eq (hAGB v _) fun _ => guardRun_pure A _
  · exact caseGenC_clean P (Comp.caseOpt e n s) e (fun ρ => (e.eval ρ).isSome) (iteHead dst)
      (fun mem fp => mem (fp + (dst + 1))) offs dst room o le 4 ln (9 + ls + 6) tE
      (caseOptArm e tN tS) (by omega) (fun _ h => h.1) h1 h2 (iteHead_length dst)
      (fun c => (iteHead_facts dst c).1) (fun c => (iteHead_facts dst c).2.1)
      (fun c => (iteHead_facts dst c).2.2.1) (fun c => (iteHead_facts dst c).2.2.2.2) (fun c => (iteHead_facts dst c).2.2.2.1)
      (fun ρ _ c hr => by
        rcases hev : e.eval ρ with _ | v <;> rw [hev] at hr
        · have : c.data.mem (c.data.regs regFp + (dst + 1)) = 0 := hr; simp [this]
        · have := (repr_opt_some hr).1; simp [this])
      (fun _ _ c hF _ => let hpf := pre_fits hF; iteHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
        (by have := fits_one hF; unfold Fits at this ⊢; omega))
      h3 (fun ρ hb hx => by
        rcases hev : e.eval ρ with _ | v
        · exact (h4.2 ρ hb).mono (fun _ _ ⟨hF, hfit, _⟩ => ⟨by simpa [caseOptArm, hev] using hF,
            by simp only [compFitsW, hev] at hfit; exact hfit.2⟩) (by simp [caseOptArm, hev])
        · simp [hev] at hx)
      h5 (fun ρ hb hx => by
        rcases hev : e.eval ρ with _ | v
        · simp [hev] at hx
        · exact armBindC_exitsClean P ρ hb v (Comp.caseOpt e n s) s offs dst room (o + (le + 4) + ln + 2) 0 ls
            (caseOptArm e tN tS ρ) tS (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.opt t) (some v)
              (c.data.mem (c.data.regs regFp + (dst + 1)))) (by omega) (Nat.zero_le _) (by simp [caseOptArm, hev]; omega)
            (fun _ hq => let ⟨_, _, hxh, hrx⟩ := repr_opt_some hq; ⟨by omega, by simpa using hrx⟩)
            (fun _ _ hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rwa [hev] at h1)
            (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2) h6 h7 h8)

private theorem genCFClean_caseSum {B : ℕ} {Γ : List (Ty S)} {t u v : Ty S}
    (e : Expr O Γ (.sum t u)) (l : Comp O I (t :: Γ) v) (r : Comp O I (u :: Γ) v)
    {ge gl gr : Gen} {le re ll rl lr rr : ℕ} {Fe : Env Γ → ℕ}
    {Fl : Env (t :: Γ) → ℕ} {Fr : Env (u :: Γ) → ℕ} (hB24 : 24 ≤ B)
    (hE : GenOKF w M enc ge le re Fe e)
    (hL : GenOKCFClean P w M enc A gl ll rl Fl l)
    (hR : GenOKCFClean P w M enc A gr lr rr Fr r) :
    GenOKCFClean P w M enc A (codeCaseSum ge gl gr le ll lr)
      (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3))))
      (fun ρ => Fe ρ + (e.eval ρ).elim (fun x => Fl (.cons x ρ)) (fun y => Fr (.cons y ρ)) + B)
      (Comp.caseSum e l r) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlR, tR, hbR, okR⟩ := hR
  refine ⟨fun offs dst o => by
      simp [codeCaseSum, hlE, hlL, hlR, sumHead_length, payloadCopy_length, copyFin_length]; omega,
    fun ρ => tE ρ + (7 + (caseSumArm e tL tR ρ + 2)),
    fun ρ => by
      have := hbE ρ
      rcases he : e.eval ρ with x | y
      · have := hbL (.cons x ρ); simp only [caseSumArm, he, Sum.elim_inl]; omega
      · have := hbR (.cons y ρ); simp only [caseSumArm, he, Sum.elim_inr]; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeCaseSum, List.append_assoc, List.singleton_append] at hblk
  obtain ⟨b1, hblk⟩ := ba_split hblk (hlE _ _ _) (o' := o + le)
  obtain ⟨h2, hblk⟩ := ba_split hblk (sumHead_length dst) (o' := o + (le + 7))
  obtain ⟨h3, hblk⟩ := ba_cons hblk (o' := o + (le + 7) + 1)
  obtain ⟨h4, hblk⟩ := ba_split hblk (payloadCopy_length dst 1 2) (o' := o + (le + 7) + 1 + 9)
  obtain ⟨b5, hblk⟩ := ba_split hblk (hlL _ _ _) (o' := o + (le + 7) + 1 + 9 + ll)
  obtain ⟨h6, hblk⟩ := ba_split hblk (copyFin_length (dst + 3) dst) (o' := o + (le + 7) + 1 + (9 + ll + 6))
  obtain ⟨h7, hblk⟩ := ba_cons hblk (o' := o + (le + 7) + (9 + ll + 6) + 2)
  obtain ⟨h8, hblk⟩ := ba_split hblk (payloadCopy_length dst 1 2) (o' := o + (le + 7) + (9 + ll + 6) + 2 + 9)
  obtain ⟨b9, h10⟩ := ba_split hblk (hlR _ _ _) (o' := o + (le + 7) + (9 + ll + 6) + 2 + 9 + lr)
  have h1 := okE p offs (dst + 1) (room - 1) o (by omega) b1
  have h5 := okL p ((dst + 2) :: offs) (dst + 3) (room - 3) (o + (le + 7) + 1 + 9) (by omega) b5
  have h9 := okR p ((dst + 2) :: offs) (dst + 3) (room - 3) (o + (le + 7) + (9 + ll + 6) + 2 + 9) (by omega) b9
  refine ⟨fun ρ hb => ?_, ?_⟩
  · obtain ⟨gS, hgS⟩ := h1 ρ hb (spec := wireSpec I)
    choose FL hAGL hAtL using fun x : t.denote => h5.1 (.cons x ρ) hb
    choose FR hAGR hAtR using fun y : u.denote => h9.1 (.cons y ρ) hb
    refine ⟨caseSumModel dst o le ll lr (e.eval ρ) gS FL FR, fun _ => ?_,
      CompOKG_caseSum_of e l r offs dst room o le ll lr tE tL tR (by omega) ρ hb
        hgS h2 h3 h4 hAtL h6 h7 h8 hAtR h10⟩
    unfold caseSumModel caseGenModel armBindModel
    rcases e.eval ρ with x | y
    · exact guardRun_obind_eq (guardRun_obind_eq (hAGL x _) fun _ => guardRun_pure A _)
        fun _ => guardRun_pure A _
    · exact guardRun_obind_eq (hAGR y _) fun _ => guardRun_pure A _
  · exact caseGenC_clean P (Comp.caseSum e l r) e (fun ρ => (e.eval ρ).isRight) (sumHead dst)
      (fun mem fp => mem (mem (fp + (dst + 1)))) offs dst room o le 7 (9 + ll + 6) (9 + lr + 6)
      tE (caseSumArm e tL tR) (by omega) (fun _ h => h.1) h1 h2 (sumHead_length dst)
      (fun c => (sumHead_facts dst c).1) (fun c => (sumHead_facts dst c).2.1)
      (fun c => (sumHead_facts dst c).2.2.1) (fun c => (sumHead_facts dst c).2.2.2.2)
      (fun c => (sumHead_facts dst c).2.2.2.1)
      (fun ρ _ c hr => by
        rcases hev : e.eval ρ with x | y <;> rw [hev] at hr
        · have := (repr_sum_inl hr).2.2.2.1; simp [this]
        · have := (repr_sum_inr hr).2.2.2.1; simp [this])
      (fun ρ _ c hF hr =>
        let hpf := pre_fits hF
        sumHead_safe dst c (hpf.1 1 (by omega)).1 (hpf.1 1 (by omega)).2
          (by have := fits_one hF; unfold Fits at this ⊢; omega)
          (fits_mono (hpf.2.1 0 (Nat.zero_le _)) (by
            rcases hev : e.eval ρ with x | y <;> rw [hev] at hr
            · have := (repr_sum_inl hr).2.2.1; omega
            · have := (repr_sum_inr hr).2.2.1; omega)))
      h3 (fun ρ hb hx => by
        rcases hev : e.eval ρ with x | y
        · exact armBindC_exitsClean P ρ hb x (Comp.caseSum e l r) l offs dst room
            (o + (le + 7) + 1) 1 ll (caseSumArm e tL tR ρ) tL
            (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inl x)
              (c.data.mem (c.data.regs regFp + (dst + 1))))
            (by omega) le_rfl (by simp [caseSumArm, hev]; omega)
            (fun _ hq => let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inl hq; ⟨hxh, hrx⟩)
            (fun _ _ hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rwa [hev] at h1)
            (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2) h4 h5 h6
        · simp [hev] at hx)
      h7 (fun ρ hb hx => by
        rcases hev : e.eval ρ with x | y
        · simp [hev] at hx
        · exact armBindC_exitsClean P ρ hb y (Comp.caseSum e l r) r offs dst room
            (o + (le + 7) + (9 + ll + 6) + 2) 1 lr (caseSumArm e tL tR ρ) tR
            (fun c => Repr w enc hb (c.data.regs regHp) c.data.mem (.sum t u) (.inr y)
              (c.data.mem (c.data.regs regFp + (dst + 1))))
            (by omega) le_rfl (by simp [caseSumArm, hev]; omega)
            (fun _ hq => let ⟨_, _, hxh, _, hrx⟩ := repr_sum_inr hq; ⟨hxh, hrx⟩)
            (fun _ _ hfit henv => by have h1 := exprFitsW_val w enc e ρ henv hfit.1; rwa [hev] at h1)
            (fun _ _ hfit => by simp only [compFitsW, hev] at hfit; exact hfit.2) h8 h9 h10)

private theorem genCClean_prim {B : ℕ} {Γ : List (Ty S)} {d u : Ty S} (e : Expr O Γ d)
    (f : (Δ : List (Ty S)) → Comp O I (d :: Δ) u) (c : Comp O I Γ u)
    {ge gf : Gen} {le re lf rf : ℕ} {Xe Xc : Env Γ → ℕ} {Y : d.denote → ℕ}
    (hE : GenOK w M enc B ge le re Xe e) (hF : PrimOKCClean P w M enc A gf lf rf f Y)
    (hW : ∀ ρ, wireEval (Comp.bind (Comp.ret e) (f Γ)) ρ = wireEval c ρ)
    (hfit : ∀ ρ, EnvFitsW w enc ρ → compFitsW w enc A c ρ →
      compFitsW w enc A (Comp.bind (Comp.ret e) (f Γ)) ρ)
    (hT : ∀ ρ, B * e.cost + Xe ρ + Y (e.eval ρ) + 6 ≤ B * c.cost + Xc ρ) :
    GenOKCClean P w M enc A B (codePrim ge le gf) (le + lf + 6)
      (max 3 (max (re + 1) (rf + 2))) Xc c := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlF, hΔ⟩ := hF; obtain ⟨tF, hbF, okF⟩ := hΔ Γ
  have hC : GenOKCFClean P w M enc A ge le re (fun ρ => B * e.cost + Xe ρ) (Comp.ret e) :=
    ⟨hlE, tE, hbE, fun p offs dst room o hr hblk => CompOKGClean_ret P e (okE p offs dst room o hr hblk)⟩
  have hK : GenOKCFClean P w M enc A gf lf rf (fun ρ => Y (envHead ρ)) (f Γ) :=
    ⟨hlF, tF, fun (.cons x ρ) => hbF x ρ, okF⟩
  obtain ⟨hl, tm, htm, ok⟩ := genCFClean_bind P (Comp.ret e) (f Γ) (fun ρ => Y (e.eval ρ)) hC hK
    fun _ _ hx => by obtain rfl := eq_of_mem_gsupp_ret hx; exact le_rfl
  exact ⟨hl, tm, fun ρ => (htm ρ).trans (by have := hT ρ; dsimp only at this ⊢; omega),
    fun p offs dst room o hr hblk => (ok p offs dst room o hr hblk).congr P hW hfit⟩

private theorem genCClean_sample {B : ℕ} {sc : SampCode I}
    (hsc : SampCodeOK (O := O) w M enc A B sc) {Γ : List (Ty S)} (s : I.smp.Samp)
    (e : Expr O Γ (I.smp.sDom s)) {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ}
    (hE : GenOK w M enc B ge le re Xe e) :
    GenOKCClean P w M enc A B (codePrim ge le (sc.gS s)) (le + sc.lS s + 6)
      (max 3 (max (re + 1) (sc.rS s + 2))) (fun ρ => Xe ρ + (sc.XS s (e.eval ρ) + 6))
      (Comp.sample s e) := by
  obtain ⟨hlS, hΔ⟩ := hsc s
  have hP : PrimOKCClean (O := O) P w M enc A (sc.gS s) (sc.lS s) (sc.rS s)
      (fun _ => Comp.sample s (.var .zero)) (fun x => B * I.smp.sCost s + sc.XS s x) :=
    ⟨hlS, fun Δ => let ⟨tm, hb, ok⟩ := hΔ Δ; ⟨tm, hb, fun p offs dst room o hr hblk =>
      compOKGClean_of_compOKG_noInrQ P (ok p offs dst room o hr hblk) fun _ => noInrQ_wireCoins I _⟩⟩
  exact genCClean_prim P e (fun _ => Comp.sample s (.var .zero)) (Comp.sample s e) hE hP
    (fun _ => by simp only [wireEval, Expr.eval]; rfl)
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun x hxs => by
      obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun ρ => by simp only [Comp.cost, Nat.mul_add]; omega)

private theorem genCClean_query_on {B : ℕ} {U : I.Tag → Prop} {qc : QueryCode I}
    {Γ : List (Ty S)} (g : I.Tag) (e : Expr O Γ (I.dom g))
    (hqc : QueryCodeCleanOn (O := O) P w M enc A B U qc) (hg : U g)
    {ge : Gen} {le re : ℕ} {Xe : Env Γ → ℕ} (hE : GenOK w M enc B ge le re Xe e) :
    GenOKCClean P w M enc A B (codePrim ge le (qc.gQ g)) (le + qc.lQ g + 6)
      (max 3 (max (re + 1) (qc.rQ g + 2))) (fun ρ => Xe ρ + (qc.XQ g (e.eval ρ) + 6))
      (Comp.query g e) :=
  genCClean_prim P e (fun _ => Comp.query g (.var .zero)) (Comp.query g e) hE (hqc g hg)
    (fun _ => by simp only [wireEval, Expr.eval]; rfl)
    (fun ρ he ⟨hx, hs⟩ => ⟨hx, fun x hxs => by
      obtain rfl := eq_of_mem_gsupp_ret hxs; exact ⟨exprFitsW_val w enc e ρ he hx, trivial, hs⟩⟩)
    (fun ρ => by simp only [Comp.cost, Nat.mul_add]; omega)

/-- `iter` clean compiler rule. -/
private theorem genCClean_iter {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t)
    (body : Comp O I (t :: Γ) t) {ge gb : Gen} {le re lb rb : ℕ} {Xe : Env Γ → ℕ}
    {Xb : Env (t :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hE : GenOK w M enc B ge le re Xe e) (hB : GenOKCClean P w M enc A B gb lb rb Xb body)
    (hY : ∀ ρ, ∀ k < n, ∀ a ∈ gsupp I A
      (iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)), Xb (.cons a ρ) ≤ Y ρ)
    (hB17 : 17 ≤ B) :
    GenOKCClean P w M enc A B (codeIter n ge le gb lb) (le + lb + 28)
      (max 3 (max (re + 1) (rb + 3))) (fun ρ => Xe ρ + n * Y ρ) (Comp.iter n e body) := by
  obtain ⟨hlE, tE, hbE, okE⟩ := hE
  obtain ⟨hlB, tb, hbB, okB⟩ := hB
  let tK : Env Γ → ℕ := fun ρ => B * body.cost + Y ρ
  refine ⟨fun offs dst o => by simp [codeIter, hlE, hlB, copyFin_length]; omega,
    fun ρ => tE ρ + n * (tK ρ + 17) + 12,
    fun ρ => by
      have := hbE ρ
      have hn : n * (tK ρ + 17) ≤ n * (B * body.cost + B) + n * Y ρ := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left n (by dsimp only [tK]; omega)
      have key : B * (Comp.iter n e body).cost = B * e.cost + n * (B * body.cost + B) + B := by
        simp only [Comp.cost]; ring
      dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeIter, List.append_assoc, List.singleton_append] at hblk
  obtain ⟨b1, hblk⟩ := ba_split hblk (hlE _ _ _) (o' := o + le)
  obtain ⟨hinit, hblk⟩ := ba_split hblk (iterInit_length n dst) (o' := o + (le + 5))
  obtain ⟨hbr, hblk⟩ := ba_cons hblk (o' := o + (le + 5) + 1)
  obtain ⟨bBd, hblk⟩ := ba_split hblk (hlB _ _ _) (o' := o + (le + 5) + 1 + lb)
  rw [← List.append_assoc] at hblk
  obtain ⟨hstp, hblk⟩ := ba_split hblk (la := 15) (by simp [copyFin_length, iterDec_length])
    (o' := o + (le + 5) + (lb + 15) + 1)
  obtain ⟨hjmp, hfin⟩ := ba_cons hblk (o' := o + (le + 5) + (lb + 15 + 2))
  have h1 := okE p offs (dst + 1) (room - 1) o (by omega) b1
  have hBd := okB p ((dst + 1) :: offs) (dst + 3) (room - 3) (o + (le + 5) + 1) (by omega) bBd
  have htk : ∀ ρ, ∀ j < n, ∀ a ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
      tb (.cons a ρ) ≤ tK ρ := fun ρ j hj a ha =>
    (hbB (.cons a ρ)).trans (by have := hY ρ j hj a ha; dsimp only [tK]; omega)
  refine compOKGClean_of_both P fun ρ hb => ?_
  obtain ⟨gE, hgE⟩ := h1 ρ hb (spec := wireSpec I)
  choose Fb hAGb hAtb using fun s : t.denote => hBd.1 (.cons s ρ) hb
  have hOf := CompOKG_iter_of n e body offs dst room o le lb tE tb tK (by omega) htk ρ hb hgE
    hinit hbr hAtb hstp hjmp hfin
  refine ⟨⟨_, fun _ => guardRun_obind_eq
      (guardRun_loopN_eq (o + (le + 5)) (lb + 15) (iterRound dst Fb)
        (fun s d => guardRun_obind_eq (hAGb s d) fun _ => guardRun_pure A _) n _ _)
      fun _ => guardRun_pure A _, hOf.1⟩, fun T c₀ hpc₀ ⟨hP₀, hfit₀⟩ hT => ?_⟩
  obtain ⟨hn, hfe, hfb⟩ := fits_iter.1 hfit₀
  let fsem := fun a : t.denote => wireEval body (.cons a ρ)
  have hPe := pre_sub hP₀ (by omega) (by omega : tE ρ ≤ _)
  have hInRaw := straight_det_len P w M (iterInit n dst) hinit (iterInit_length n dst)
  have hRoundSpec := iterRound_JSpec n e body offs dst room o le lb tE tb tK (by omega) htk hstp
    ρ hb c₀ hP₀ hfit₀ hAtb
  have hRoundClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (o + (le + 5) + 1)
      (lb + 15) (fun c => IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀
        (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (tK ρ + 15) := by
    intro k s T' c hpc ⟨hI, hcnd⟩ hT'
    obtain ⟨hk, hs, -⟩ := id hI; obtain ⟨hvs, hcs⟩ := hfb (n - (k + 1)) (by omega) s hs
    have htb := htk ρ _ (by omega) s hs
    have hPreB : FramePre w enc (.cons s ρ) ((dst + 1) :: offs) hb (dst + 3) (room - 3)
        (tb (.cons s ρ)) c ∧ compFitsW w enc A body (.cons s ρ) :=
      ⟨iter_bodyPre (X := tK ρ + 17) (by omega) (by omega) (by omega) hP₀ hI hvs, hcs⟩
    exact cleanAt_step_tail (P := P) ⟨le_rfl, by omega⟩
      ((hBd.2 (.cons s ρ) hb) T' c hpc hPreB (by omega)) ((hAtb s).2.run c hpc hPreB T' (by omega))
      ((hRoundSpec k s).run c hpc ⟨hI, hcnd⟩ T' hT') (hRoundSpec k s) hpc ⟨hI, hcnd⟩ le_rfl
      fun vc hvc => (mem_support_bind_iff _ _ _).2 ⟨some vc, hvc, by simp⟩
  let Inv := IterInv w enc A fsem (e.eval ρ) n hb dst room (tE ρ) (tK ρ + 17) c₀
  have hID : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c' := fun _ _ _ _ hc h => IterInv.data hc h
  have hC0 : ∀ s c, Inv 0 s c → condHolds c (.eq r2 r3) = true := fun _ _ h => by
    obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]
  have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := o + (le + 5))
    (lb := lb + 15) (K := n) (cnd := .eq r2 r3) (Inv := Inv) (s0 := fun _ => e.eval ρ)
    (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb) hbr hjmp hID hC0
    (fun _ _ _ h => by obtain ⟨-, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hRoundSpec
  have hLoopClean := blockExitsClean_loop (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
    (o := o + (le + 5)) (lb := lb + 15) (K := n) (.eq r2 r3) (Inv := Inv) (s0 := fun _ => e.eval ρ)
    (tB := fun _ => tK ρ + 15) (FB := iterRound dst Fb) hbr hjmp hID hC0 hRoundSpec hRoundClean
  have hRunAll := hOf.1.2.run c₀ hpc₀ ⟨hP₀, hfit₀⟩ T hT
  dsimp only [iterModel] at hRunAll
  refine cleanAt_det_sub_run (P := P) ⟨le_rfl, by omega⟩ hgE hpc₀ ⟨hPe, hfe⟩ (by omega) hRunAll
    fun hpc1 htm1 ⟨_, _, hd⟩ hRun1 => ?_
  have hsafeI := (iter_init (A := A) fsem (X := tK ρ + 17) (by omega) (by omega) hn hP₀ hd).1
  refine cleanAt_det_sub_run (P := P) ⟨by omega, by omega⟩ hInRaw hpc1 hsafeI (by omega) hRun1
    fun hpc2 htm2 _ hRun2 => ?_
  have hInv0 := hOf.2 c₀ hpc₀ hP₀ hfit₀
  have hlt_eq : loopT (fun _ => tK ρ + 15) n = n * (tK ρ + 17) + 1 := by
    rw [loopT_const, show tK ρ + 15 + 2 = tK ρ + 17 by omega]; omega
  exact cleanAt_step_tail (P := P) ⟨by omega, by omega⟩
    (hLoopClean T _ (by omega) hInv0 (by rw [hlt_eq]; omega))
    (hLoopSpec.run _ (by omega) hInv0 T (by rw [hlt_eq]; omega))
    hRun2 hOf.1.2 hpc₀ ⟨hP₀, hfit₀⟩ le_rfl
    fun sc hsc => (mem_support_bind_iff _ _ _).2 ⟨some sc, hsc, by simp⟩

/-- `foldM` clean compiler rule. -/
private theorem genCClean_foldM {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (z : Expr O Γ u) (f : Comp O I (t :: u :: Γ) u)
    {gl gz gf : Gen} {ll rl lz rz lf rf : ℕ} {Xl Xz : Env Γ → ℕ}
    {Xf : Env (t :: u :: Γ) → ℕ} (Y : Env Γ → ℕ)
    (hL : GenOK w M enc B gl ll rl Xl l) (hZ : GenOK w M enc B gz lz rz Xz z)
    (hF : GenOKCClean P w M enc A B gf lf rf Xf f)
    (hY : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      Xf (.cons x (.cons acc ρ)) ≤ Y ρ)
    (hB26 : 26 ≤ B) :
    GenOKCClean P w M enc A B (codeFoldM K gl ll gz lz gf lf) (foldMLen K ll lz lf)
      (foldMReq K rl rz rf) (fun ρ => Xl ρ + Xz ρ + K * Y ρ) (Comp.foldM K l z f) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlZ, tZ, hbZ, okZ⟩ := hZ
  obtain ⟨hlF, tf, hbF, okF⟩ := hF
  let tK : Env Γ → ℕ := fun ρ => B * f.cost + Y ρ
  refine ⟨fun offs dst o => by simp [codeFoldM, foldMLen, hlL, hlZ, hlF, copyFin_length]; omega,
    fun ρ => tL ρ + tZ ρ + ((l.eval ρ).take K).length * (tK ρ + 26) + 22,
    fun ρ => by
      have := hbL ρ; have := hbZ ρ
      have hmul : ((l.eval ρ).take K).length * (tK ρ + 26) ≤ K * (B * f.cost + B) + K * Y ρ :=
        (Nat.mul_le_mul_right _ (List.length_take_le K (l.eval ρ))).trans
          ((Nat.mul_le_mul_left K (by dsimp only [tK]; omega)).trans (Nat.mul_add _ _ _).le)
      have key : B * (Comp.foldM K l z f).cost =
          B * l.cost + B * z.cost + K * (B * f.cost + B) + B := by simp only [Comp.cost]; ring
      dsimp only; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeFoldM, foldMReq, List.append_assoc, List.singleton_append] at hr hblk
  obtain ⟨b1, hblk⟩ := ba_split hblk (hlL _ _ _) (o' := o + ll)
  obtain ⟨b2, hblk⟩ := ba_split hblk (hlZ _ _ _) (o' := o + (ll + lz))
  obtain ⟨hinit, hblk⟩ := ba_split hblk (listLoopInit_length K (dst + 1) (dst + 3)) (o' := o + (ll + lz + 15))
  obtain ⟨hbr, hblk⟩ := ba_cons hblk (o' := o + (ll + lz + 15) + 1)
  obtain ⟨hpre, hblk⟩ := ba_split hblk (stepCursor_length (dst + 1) (dst + 4)) (o' := o + (ll + lz + 15) + 12)
  obtain ⟨bFb, hblk⟩ := ba_split hblk (hlF _ _ _) (o' := o + (ll + lz + 15) + 12 + lf)
  rw [← List.append_assoc] at hblk
  obtain ⟨hstp, hblk⟩ := ba_split hblk (la := 13) (by simp [copyFin_length, cntDec_length])
    (o' := o + (ll + lz + 15) + (11 + lf + 13) + 1)
  obtain ⟨hjmp, hfin⟩ := ba_cons hblk (o' := o + (ll + lz + 15) + (11 + lf + 13 + 2))
  have h1 := okL p offs (dst + 1) (room - 1) o (by omega) b1
  have h2 := okZ p offs (dst + 2) (room - 2) (o + ll) (by omega) b2
  have hFb := okF p ((dst + 4) :: (dst + 2) :: offs) (dst + 5) (room - 5) (o + (ll + lz + 15) + 12)
    (by omega) bFb
  have htk : ∀ ρ, ∀ j < K, ∀ x ∈ (l.eval ρ).take K, ∀ acc ∈ gsupp I A
      (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take j)),
      tf (.cons x (.cons acc ρ)) ≤ tK ρ := fun ρ j hj x hx acc hacc =>
    (hbF (.cons x (.cons acc ρ))).trans (by have := hY ρ j hj x hx acc hacc; dsimp only [tK]; omega)
  simp only [foldMLen]
  refine compOKGClean_of_both P fun ρ hb => ?_
  obtain ⟨gL, hgL⟩ := h1 ρ hb (spec := wireSpec I)
  obtain ⟨gZ, hgZ⟩ := h2 ρ hb (spec := wireSpec I)
  choose Fb hAGb hAtb using fun (x : t.denote) (acc : u.denote) =>
    hFb.1 (.cons x (.cons acc ρ)) hb
  have hOf := CompOKG_foldM_of K l z f offs dst room o ll lz lf tL tZ tf tK (by omega) htk ρ hb
    hgL hgZ hinit hbr hpre hAtb hstp hjmp hfin
  refine ⟨⟨_, fun _ => guardRun_obind_eq
      (guardRun_loopN_eq (o + (ll + lz + 15)) (11 + lf + 13) (foldStep Fb _ _)
        (fun s _ => match s with
          | (_, []) => guardRun_pure A none
          | (acc, x :: _) => guardRun_obind_eq (hAGb x acc _) fun _ => guardRun_pure A _)
        _ _ _)
      fun _ => guardRun_pure A _, hOf.1⟩, fun T c₀ hpc₀ ⟨hP₀, hfit₀⟩ hT => ?_⟩
  set L := (l.eval ρ).take K
  obtain ⟨hK_fit, hfl, hfz, -⟩ := fits_foldM.1 hfit₀
  let fsem := fun (x : t.denote) (acc : u.denote) => wireEval f (.cons x (.cons acc ρ))
  have hPl := pre_sub hP₀ (by omega) (by omega : tL ρ ≤ _)
  have hInRaw := straight_det_len P w M (listLoopInit K (dst + 1) (dst + 3)) hinit (listLoopInit_length K _ _)
  have hStepRaw := straight_det_len P w M (stepCursor (dst + 1) (dst + 4)) hpre (stepCursor_length _ _)
  have hRoundSpec := foldRound_JSpec K l z f offs dst room o ll lz lf tL tZ tf tK (by omega) htk
    hpre hstp ρ hb c₀ hP₀ hfit₀ hAtb
  let Inv := FoldInv w enc A fsem L (z.eval ρ) hb dst room (tL ρ + tZ ρ) (tK ρ + 26) c₀
  let FB := foldStep Fb (execs (stepCursor (dst + 1) (dst + 4))) (execs (copyFin (dst + 5) (dst + 2) ++ cntDec (dst + 3)))
  have hRoundClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (o + (ll + lz + 15) + 1)
      (11 + lf + 13) (fun c => Inv (k + 1) s c ∧ condHolds c (.eq r2 r3) = false) (11 + tK ρ + 13) := by
    intro k s T' c hpc ⟨hI, hcnd⟩ hT'
    rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
    · have hxs := hI.2.1; dsimp only at hxs; rw [drop_sub_succ L hI.1] at hxs; cases hxs
    · obtain ⟨hvx, hvacc, hcf, htf_le⟩ := fold_bodyFits htk hP₀ hfit₀ hI
      obtain ⟨hsafe1, hFP1, -, -, -⟩ := fold_pre_body (tf_val := tf (.cons x (.cons acc ρ)))
        (by omega) (by omega) (by omega) hP₀ hI hvx hvacc
      have hRunR := (hRoundSpec k (acc, x :: xs)).run c hpc ⟨hI, hcnd⟩ T' hT'
      dsimp only [foldRound, foldStep] at hRunR
      refine cleanAt_det_sub_run (P := P) ⟨le_rfl, by omega⟩ hStepRaw hpc hsafe1 (by omega) hRunR
        fun hpc1 htm1 _ hRun1 => cleanAt_step_tail (P := P) ⟨by omega, by omega⟩
          ((hFb.2 (.cons x (.cons acc ρ)) hb) T' _ (by omega) ⟨hFP1, hcf⟩ (by omega))
          ((hAtb x acc).2.run _ (by omega) ⟨hFP1, hcf⟩ T' (by omega))
          hRun1 (hRoundSpec k (acc, x :: xs)) hpc ⟨hI, hcnd⟩ le_rfl
          fun vc hvc => (mem_support_bind_iff _ _ _).2 ⟨some vc, hvc, by simp⟩
  have hID : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c' := fun _ _ _ _ hc h => FoldInv.data hc h
  have hC0 : ∀ s c, Inv 0 s c → condHolds c (.eq r2 r3) = true := fun _ _ h => by
    obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]
  have hLoopSpec := JSpec_loopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := o + (ll + lz + 15))
    (lb := 11 + lf + 13) (K := L.length) (cnd := .eq r2 r3) (Inv := Inv) (s0 := fun _ => (z.eval ρ, L))
    (tB := fun _ => 11 + tK ρ + 13) (FB := FB) hbr hjmp hID hC0
    (fun _ _ _ h => by obtain ⟨-, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hRoundSpec
  have hLoopClean := blockExitsClean_loop (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
    (o := o + (ll + lz + 15)) (lb := 11 + lf + 13) (K := L.length) (.eq r2 r3) (Inv := Inv)
    (s0 := fun _ => (z.eval ρ, L)) (tB := fun _ => 11 + tK ρ + 13) (FB := FB) hbr hjmp hID hC0 hRoundSpec hRoundClean
  have hRunAll := hOf.1.2.run c₀ hpc₀ ⟨hP₀, hfit₀⟩ T hT
  dsimp only [foldMModel, foldRound] at hRunAll
  refine cleanAt_det_sub_run (P := P) ⟨le_rfl, by omega⟩ hgL hpc₀ ⟨hPl, hfl⟩ (by omega) hRunAll
    fun hpc1 htm1 ⟨_, _, hdL⟩ hRun1 => ?_
  have hPz := fold_pre_z (tZ := tZ ρ) (by omega) (by omega) hP₀ hdL
  refine cleanAt_det_sub_run (P := P) ⟨by omega, by omega⟩ hgZ hpc1 ⟨hPz, hfz⟩ (by omega) hRun1
    fun hpc2 htm2 ⟨_, _, hdZ⟩ hRun2 => ?_
  have hsafeI := (fold_init (A := A) fsem (X := tK ρ + 26) (by omega) hK_fit
    (by dsimp only [L] at hT ⊢; omega) hP₀ hdL hdZ).1
  refine cleanAt_det_sub_run (P := P) ⟨by omega, by omega⟩ hInRaw (by omega) hsafeI (by omega) hRun2
    fun hpc3 htm3 _ hRun3 => ?_
  have hInv0 := hOf.2 c₀ hpc₀ hP₀ hfit₀
  have hlt_eq : loopT (fun _ => 11 + tK ρ + 13) L.length = L.length * (tK ρ + 26) + 1 := by
    rw [loopT_const, show 11 + tK ρ + 13 + 2 = tK ρ + 26 by omega]; omega
  exact cleanAt_step_tail (P := P) ⟨by omega, by omega⟩
    (hLoopClean T _ (by omega) hInv0 (by rw [hlt_eq]; omega))
    (hLoopSpec.run _ (by omega) hInv0 T (by rw [hlt_eq]; omega))
    (by simpa only [L] using hRun3) hOf.1.2 hpc₀ ⟨hP₀, hfit₀⟩ le_rfl
    fun sc hsc => (mem_support_bind_iff _ _ _).2 ⟨some sc, hsc, by simp⟩

/-- Shared `BlockExitsClean P` for `findM` and `anyM`. -/
private theorem loopM_blockExitsClean {Γ : List (Ty S)} {t : Ty S} (isFind : Bool)
    (K : ℕ) (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool)
    (offs : Slots) (dst room o ll lp : ℕ) (tl : Env Γ → ℕ) (tq : Env (t :: Γ) → ℕ)
    (hroom : 6 ≤ room)
    (hL : ExprOK w M enc p o ll l offs (dst + 1) (room - 1) tl)
    (hpre : BlockAt p (o + ll) (loopPre K dst))
    (hbr : p[o + (ll + 21)]? = some (.branch (.lt rN rOne) (o + (ll + 21) + (lp + 24) + 2)))
    (hQ : CompOKGClean P w M enc A p (o + (ll + 21) + 1) lp q ((dst + 4) :: offs) (dst + 5)
      (room - 5) tq)
    (hpost : BlockAt p (o + (ll + 21) + 1 + lp) (loopPost isFind dst))
    (hjmp : p[o + (ll + 21) + (lp + 24) + 1]? = some (.jump (o + (ll + 21))))
    (ρ : Env Γ) (hb : ℕ) :
    let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
    BlockExitsClean (spec := wireSpec I) P w M p o (ll + lp + 47)
      (fun c => FramePre w enc ρ offs hb dst room Td c ∧
        (Fits w K ∧ exprFitsW w enc l ρ ∧
          ∀ x ∈ (l.eval ρ).take K, compFitsW w enc A q (.cons x ρ))) Td := by
  dsimp only
  let Td := tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26)
  let Lt := (l.eval ρ).take K
  let tp0 : t.denote → ℕ := fun x => tq (.cons x ρ)
  let f : t.denote → OracleComp (unifSpec + wireSpec I) Bool := fun x => wireEval q (.cons x ρ)
  let oL := o + (ll + 21); let lb := lp + 24
  intro T c₀ hpc₀ ⟨hP0, hK, hfl, hfq⟩ hT
  have hTd_sum : tl ρ + (Lt.map tp0).sum ≤ Td := by
    have := Computational.Proofs.WordRAM.Compile.CompLoops.sum_map_le_add tp0 26 Lt
    dsimp only [Td, Lt, loopX, tp0, Ty.denote] at this ⊢; omega
  have hKLt : Lt.length ≤ K := by simp [Lt]
  have hvLt : ∀ x ∈ Lt, ValFitsW w enc t x :=
    fun x hx => (exprFitsW_val w enc l ρ hP0.2.2.2.2.2.2 hfl).2 x (List.mem_of_mem_take hx)
  obtain ⟨gL, hgL⟩ := hL ρ hb (spec := wireSpec I)
  choose Fq _ hAtq using fun x : t.denote => hQ.1 (.cons x ρ) hb
  have hJq := fun x => (hAtq x).2
  have hPre_l := pre_sub hP0 (by omega) (by omega : tl ρ ≤ _)
  have hPreRaw := straight_det (spec := wireSpec I) (w := w) (M := M) (loopPre K dst) hpre
  rw [loopPre_length] at hPreRaw
  let Inv := LoopMInv w enc A isFind f Lt tp0 hb dst room (tl ρ) c₀
  have hBodySpec := loopM_body isFind K q ρ offs Lt tp0 hroom hTd_sum hK hKLt hP0 hvLt hfq hJq hpost
  have hBodyClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (oL + 1) lb
      (fun c => Inv (k + 1) s c ∧ condHolds c (.lt rN rOne) = false) (bodyT tp0 Lt k) := by
    intro k ⟨xs, r⟩ T' c hpc ⟨hI, hcnd⟩ hT'
    rcases r with _ | _
    · rcases xs with _ | ⟨x, xs'⟩
      · have := hI.1; simp at this
      · obtain ⟨_, _, he, hx, hbt⟩ := loopM_bodyIn hI hcnd
        obtain ⟨⟨rfl, rfl⟩, -⟩ := by simpa only [Prod.mk.injEq, List.cons.injEq] using he
        have hPreQ : FramePre w enc (.cons x ρ) ((dst + 4) :: offs) hb (dst + 5) (room - 5)
            (tp0 x) c ∧ compFitsW w enc A q (.cons x ρ) :=
          ⟨loopM_bodyPre hroom hTd_sum hP0 hI (hvLt x hx), hfq x hx⟩
        exact cleanAt_step_tail (P := P) ⟨le_rfl, by omega⟩
          ((hQ.2 (.cons x ρ) hb) T' c hpc hPreQ (by rw [hbt] at hT'; dsimp only [tp0] at hT' ⊢; omega))
          ((hJq x).run c hpc hPreQ T' (by rw [hbt] at hT'; dsimp only [tp0] at hT' ⊢; omega))
          ((hBodySpec k (x :: xs', none)).run c hpc ⟨hI, hcnd⟩ T' hT')
          (hBodySpec k (x :: xs', none)) hpc ⟨hI, hcnd⟩ le_rfl
          fun bc hbc => (mem_support_bind_iff _ _ _).2 ⟨some bc, hbc, by simp⟩
    · obtain ⟨-, -, ho1, hrN, -⟩ := hI; simp [condHolds, hrN, ho1] at hcnd
  have hLoopClean := blockExitsClean_loop (spec := wireSpec I) (P := P) (w := w) (M := M)
    (p := p) (o := oL) (lb := lb) (K := Lt.length) (.lt rN rOne)
    (Inv := Inv) (s0 := fun _ => (Lt, none)) (tB := bodyT tp0 Lt)
    (FB := stepFB Fq (execs (loopPost isFind dst)))
    hbr hjmp (fun _ _ _ _ hc h => LoopMInv.data hc h)
    (fun s c h => by rcases s with ⟨_, _ | _⟩ <;> (obtain ⟨-, -, ho1, hrN, -⟩ := h; simp [condHolds, hrN, ho1]))
    hBodySpec hBodyClean
  have ht_eq : tl ρ + 21 + loopT (bodyT tp0 Lt) Lt.length = Td := by
    rw [Computational.Proofs.WordRAM.Compile.CompLoops.loopT_bodyT]; simp only [Td, Lt, loopX, tp0]; omega
  refine cleanAt_det_sub (P := P) ⟨le_rfl, by omega⟩ hgL hpc₀ ⟨hPre_l, hfl⟩ (by omega)
    fun hpc1 htm1 ⟨_, _, hdL⟩ => ?_
  obtain ⟨hsafeP, hInv0⟩ := loopM_init (A := A) isFind f tp0 hroom (by omega) hK hP0 hdL
  exact cleanAt_det_sub (P := P) ⟨by omega, by omega⟩ hPreRaw hpc1 hsafeP (by omega)
    fun hpc2 htm2 _ => cleanAt_sub_out ⟨by simp only [oL]; omega, by simp only [oL, lb]; omega⟩
      (by simp only [oL, lb]; omega) (by omega)
      (hLoopClean T _ (by simp only [oL]; omega) hInv0 (by omega))

private theorem genCClean_loopM {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (isFind : Bool) (K : ℕ)
    (l : Expr O Γ (.list t)) (q : Comp O I (t :: Γ) .bool) {gl gp : Gen}
    {ll rl lp rp : ℕ} {Xl : Env Γ → ℕ} {Xq : Env (t :: Γ) → ℕ}
    (hL : GenOK w M enc B gl ll rl Xl l) (hQ : GenOKCClean P w M enc A B gp lp rp Xq q)
    (hB26 : 26 ≤ B) :
    GenOKCClean P w M enc A B (codeLoopM isFind K gl ll gp lp) (ll + lp + 47)
      (max 6 (max (rl + 1) (rp + 5)))
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xq (.cons x ρ)))
      (Bool.casesOn (motive := fun b => Comp O I Γ (if b then .opt t else .bool)) isFind
        (Comp.anyM K l q) (Comp.findM K l q)) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL
  obtain ⟨hlQ, tq, hbQ, okQ⟩ := hQ
  refine ⟨fun offs dst o => by simp [codeLoopM, hlL, hlQ]; omega,
    fun ρ => tl ρ + 22 + loopX K (l.eval ρ) (fun x => tq (.cons x ρ) + 26),
    fun ρ => by cases isFind <;> exact loopM_time_le (l.eval ρ) ρ (hbL ρ) (fun x => hbQ (.cons x ρ)) hB26, ?_⟩
  intro p offs dst room o hr hblk
  obtain ⟨bL, bpre, bbr, bQ, bpost, bjmp⟩ := codeLoopM_blocks hlL hlQ hblk
  have h1 := okL p offs (dst + 1) (room - 1) o (by omega) bL
  have h2 := okQ p ((dst + 4) :: offs) (dst + 5) (room - 5) (o + (ll + 21) + 1) (by omega) bQ
  cases isFind <;>
    refine ⟨fun ρ hb => ?_, loopM_blockExitsClean P _ K l q offs dst room o ll lp tl tq
      (by omega) h1 bpre bbr h2 bpost bjmp⟩
  · obtain ⟨gL, hgL⟩ := h1 ρ hb (spec := wireSpec I)
    choose Fq hAGq hAtq using fun x : t.denote => h2.1 (.cons x ρ) hb
    exact ⟨anyMModel K dst o ll lp ((l.eval ρ).take K) gL Fq,
      fun _ => by unfold anyMModel loopMModel; rw [guardRun_map_eq, guardRun_loopMdl_eq _ _ Fq _ hAGq],
      CompOKG_anyM_of K l q offs dst room o ll lp tl tq (by omega) ρ hb hgL bpre bbr hAtq bpost bjmp⟩
  · obtain ⟨gL, hgL⟩ := h1 ρ hb (spec := wireSpec I)
    choose Fq hAGq hAtq using fun x : t.denote => h2.1 (.cons x ρ) hb
    exact ⟨findMModel K dst o ll lp ((l.eval ρ).take K) gL Fq,
      fun _ => guardRun_loopMdl_eq _ _ Fq _ hAGq _ _,
      CompOKG_findM_of K l q offs dst room o ll lp tl tq (by omega) ρ hb hgL bpre bbr hAtq bpost bjmp⟩

/-- `mapM` clean compiler rule. -/
private theorem genCClean_mapM {B : ℕ} {Γ : List (Ty S)} {t u : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (f : Comp O I (t :: Γ) u) {gl gf : Gen} {ll rl lf rf : ℕ}
    {Xl : Env Γ → ℕ} {Xf : Env (t :: Γ) → ℕ}
    (hL : GenOK w M enc B gl ll rl Xl l) (hF : GenOKCClean P w M enc A B gf lf rf Xf f)
    (hB35 : 35 ≤ B) :
    GenOKCClean P w M enc A B (codeMapM K gl ll gf lf) (mapMLen K ll lf) (mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f) := by
  obtain ⟨hlL, tl, hbL, okL⟩ := hL
  obtain ⟨hlF, tf, hbF, okF⟩ := hF
  refine ⟨fun offs dst o => by simp [codeMapM, mapMLen, hlL, hlF]; omega,
    fun ρ => tl ρ + 35 * ((l.eval ρ).take K).length +
      loopX K (l.eval ρ) (fun x => tf (.cons x ρ)) + 35,
    fun ρ => by
      have := hbL ρ; have hlen := List.length_take_le K (l.eval ρ)
      have hsum := map_sum_le_add (fun x => tf (.cons x ρ)) (fun x => Xf (.cons x ρ))
        (B * f.cost) (fun x => hbF (.cons x ρ)) ((l.eval ρ).take K)
      have hmul1 : ((l.eval ρ).take K).length * (B * f.cost) ≤ K * (B * f.cost) :=
        Nat.mul_le_mul_right _ hlen
      have hmul2 : 35 * ((l.eval ρ).take K).length ≤ K * B :=
        (Nat.mul_le_mul_right _ hB35).trans ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_right _ hlen))
      have key : B * (Comp.mapM K l f).cost = B * l.cost + K * (B * f.cost) + K * B + B := by
        simp only [Comp.cost]; ring
      dsimp only [loopX, Ty.denote] at hsum ⊢; omega, ?_⟩
  intro p offs dst room o hr hblk
  simp only [codeMapM, mapMReq, List.append_assoc, List.singleton_append] at hr hblk
  obtain ⟨b1, hblk⟩ := ba_split hblk (hlL _ _ _) (o' := o + ll)
  obtain ⟨hinit, hblk⟩ := ba_split hblk (mapMInitPre_length K dst) (o' := o + (ll + 15))
  obtain ⟨hpush, hblk⟩ := ba_split hblk mapMPushTail_length (o' := o + (ll + 15) + 8)
  obtain ⟨hbr, hblk⟩ := ba_cons hblk (o' := o + (ll + 15) + 9)
  obtain ⟨hpre, hblk⟩ := ba_split hblk mapMPre_length (o' := o + (ll + 15) + 11)
  obtain ⟨b2, hblk⟩ := ba_split hblk (hlF _ _ _) (o' := o + (ll + 15) + 11 + lf)
  obtain ⟨hpost, hblk⟩ := ba_split hblk (mapMPostA_length dst) (o' := o + (ll + 15) + 9 + (2 + lf + 14))
  obtain ⟨hjmp, hexit⟩ := ba_cons hblk (o' := o + (ll + 15) + (lf + 26))
  have h1 := okL p offs dst room o (by omega) b1
  have h2 := okF p ((dst + 3) :: offs) (dst + 4) (room - 4) (o + (ll + 15) + 11) (by omega) b2
  simp only [mapMLen]
  refine compOKGClean_of_both P fun ρ hb => ?_
  obtain ⟨gL, hgL⟩ := h1 ρ hb (spec := wireSpec I)
  choose Fb hAGb hAtb using fun x : t.denote => h2.1 (.cons x ρ) hb
  have hOf := CompOKG_mapM_of K l f offs dst room o ll lf tl tf (by omega) ρ hb hgL hinit hpush
    hbr hpre hAtb hpost hjmp hexit
  refine ⟨⟨mapMModel K dst o ll lf ((l.eval ρ).take K) gL Fb, fun _ => guardRun_obind_eq
      (guardRun_midLoopN_eq _ 8 _ _ (mapRound dst Fb)
        (fun s _ => match s with
          | (_, []) => guardRun_pure A none
          | (_, x :: _) => guardRun_obind_eq (hAGb x _) fun _ => guardRun_pure A _) _ _ _)
      fun _ => guardRun_pure A _, hOf.1⟩, fun T c₀ hpc₀ ⟨hP₀, hfit₀⟩ hT => ?_⟩
  set L := (l.eval ρ).take K; set n := L.length
  set fM := fun x : t.denote => wireEval f (.cons x ρ)
  set tfM := fun x : t.denote => tf (.cons x ρ)
  set oJ := o + (ll + 15); set lb := (2 + lf) + 14; set oE := oJ + (8 + lb + 2)
  have hoE_eq : o + (ll + 15) + (lf + 26) = oE := by simp only [oE, oJ, lb]; omega
  have hT_bound : tl ρ + (L.map tfM).sum + L.length * 4 + 4 ≤
      tl ρ + 35 * n + loopX K (l.eval ρ) tfM + 35 := by simp only [n, L, loopX]; omega
  obtain ⟨hK_fit, hfl, _⟩ := fits_mapM.1 hfit₀
  have hPl : FramePre w enc ρ offs hb dst room (tl ρ) c₀ := FramePre.mono_head hP₀ (by omega)
  have hInRaw := straight_det_len P w M (mapMInitPre K dst) hinit (mapMInitPre_length K dst)
  have hPushRaw := straight_det_len P w M mapMPushTail hpush mapMPushTail_length
  have hPushB : ∀ k s, BlockSpec (spec := wireSpec I) w M p oJ 8
      (MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀ k s)
      (fun c c' => c' = execs mapMPushTail c ∧
        MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ k s c') 8
      (fun c => pure (some (execs mapMPushTail c))) := fun k s =>
    block_mono hPushRaw (fun _ _ h => (mapM_push (by omega) (by omega) hP₀ h).1)
      (fun _ _ _ h _ hq => ⟨hq.1, hq.1 ▸ (mapM_push (by omega) (by omega) hP₀ h).2⟩) le_rfl
  have hBodySpec := mapMRound_JSpec K l f offs dst room o ll lf tl tf (by omega) hpre hpost
    ρ hb c₀ hP₀ hfit₀ hAtb
  have hPreRaw := straight_det_len P w M mapMPre (blockAt_cast (oJ + 8 + 1) hpre (by simp only [oJ])) mapMPre_length
  have hBodyClean : ∀ k s, BlockExitsClean (spec := wireSpec I) P w M p (oJ + 8 + 1) lb
      (fun c => MapInv w enc A fM L tfM hb dst room (tl ρ) c₀ (k + 1) s c ∧
        condHolds c (.eq r2 r3) = false) (roundTime L tfM 16 k) := by
    intro k s T' c hpc ⟨hI, hcnd⟩ hT'
    rcases s with ⟨acc, _ | ⟨x, xs⟩⟩
    · have hxs := hI.2.2.1; dsimp only at hxs; rw [drop_sub_succ L hI.1] at hxs; cases hxs
    · have hd_eq := drop_sub_succ L hI.1
      have hlt_idx : L.length - (k + 1) < L.length := by have := hI.1; omega
      have hx_eq : x = L[L.length - (k + 1)]'hlt_idx := by
        have hxs := hI.2.2.1; dsimp only at hxs; rw [hd_eq] at hxs; exact (List.cons.inj hxs).1
      have hrt_x : roundTime L tfM 16 k = 2 + tfM x + 14 := by
        simp only [roundTime, hd_eq, ← hx_eq]; omega
      obtain ⟨_, _, hFP_b, hcf_b, -⟩ :=
        mapM_bodyPre (by omega) (by dsimp only [L] at hT_bound; omega) hP₀ hfit₀ hI
      have hRunR := (hBodySpec k (acc, x :: xs)).run c hpc ⟨hI, hcnd⟩ T' hT'
      dsimp only [mapRound, mapStep] at hRunR
      refine cleanAt_det_sub_run (P := P) ⟨le_rfl, by simp only [lb]; omega⟩ hPreRaw hpc
        (mapMPre_safe c) (by omega) hRunR fun hpc1 htm1 _ hRun1 =>
        cleanAt_step_tail (P := P) ⟨by simp only [oJ]; omega, by simp only [oJ, lb]; omega⟩
          ((h2.2 (.cons x ρ) hb) T' _ (by simp only [oJ] at hpc1 ⊢; omega) ⟨hFP_b, hcf_b⟩
            (by rw [hrt_x] at hT'; dsimp only [tfM] at hT' ⊢; omega))
          ((hAtb x).2.run _ (by simp only [oJ] at hpc1 ⊢; omega) ⟨hFP_b, hcf_b⟩ T'
            (by rw [hrt_x] at hT'; dsimp only [tfM] at hT' ⊢; omega))
          hRun1 (hBodySpec k (acc, x :: xs)) hpc ⟨hI, hcnd⟩ le_rfl
          fun vc hvc => (mem_support_bind_iff _ _ _).2 ⟨some vc, hvc, by simp⟩
  have hbr' : p[oJ + 8]? = some (.branch (.eq r2 r3) (oJ + (8 + lb + 2))) := by
    simpa only [oJ, oE, hoE_eq] using hbr
  have hjmp' : p[oJ + 8 + 1 + lb]? = some (.jump oJ) :=
    (show o + (ll + 15) + 9 + (2 + lf + 14) = oJ + 8 + 1 + lb by simp only [oJ, lb]) ▸ hjmp
  let PreJ := MapPreJ w enc A fM L tfM hb dst room (tl ρ) c₀
  let Inv := MapInv w enc A fM L tfM hb dst room (tl ρ) c₀
  have hPD : ∀ k s c c', c.data = c'.data → PreJ k s c → PreJ k s c' := fun _ _ _ _ hc h => MapPreJ.data hc h
  have hID : ∀ k s c c', c.data = c'.data → Inv k s c → Inv k s c' := fun _ _ _ _ hc h => MapInv.data hc h
  have hC0 : ∀ s c, Inv 0 s c → condHolds c (.eq r2 r3) = true := fun _ _ h => by
    obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]
  have hLoopSpec := JSpec_midLoopN (spec := wireSpec I) (w := w) (M := M) (p := p) (o := oJ)
    (lP := 8) (lb := lb) (K := n) (cnd := .eq r2 r3) (PreJ := PreJ) (Inv := Inv)
    (s0 := fun _ => ([], L)) (gP := execs mapMPushTail) (tB := roundTime L tfM 16) (FB := mapRound dst Fb)
    hPushB hbr' hjmp' hPD hID hC0
    (fun _ _ _ h => by obtain ⟨-, -, -, -, -, h2, h3, -⟩ := h; simp [condHolds, h2, h3]) hBodySpec
  have hLoopClean := blockExitsClean_midLoop (spec := wireSpec I) (P := P) (w := w) (M := M) (p := p)
    (o := oJ) (lP := 8) (lb := lb) (K := n) (.eq r2 r3) (PreJ := PreJ) (Inv := Inv)
    (s0 := fun _ => ([], L)) (gP := execs mapMPushTail) (tB := roundTime L tfM 16) (FB := mapRound dst Fb)
    hPushB hbr' hjmp' hPD hID hC0 hBodySpec hBodyClean
  have hloop_tm : loopT (fun k => roundTime L tfM 16 k + 8) n =
      1 + n * 26 + loopX K (l.eval ρ) tfM := by
    have : (fun k => roundTime L tfM 16 k + 8) = roundTime L tfM 24 := by
      funext k; unfold roundTime; split <;> omega
    rw [this]; exact loopT_loopX K (l.eval ρ) tfM 24
  have hRunAll := hOf.1.2.run c₀ hpc₀ ⟨hP₀, hfit₀⟩ T hT
  dsimp only [mapMModel] at hRunAll
  refine cleanAt_det_sub_run (P := P) ⟨le_rfl, by omega⟩ hgL hpc₀ ⟨hPl, hfl⟩ (by omega) hRunAll
    fun hpc1 htm1 ⟨_, _, hdL⟩ hRun1 => ?_
  have hsafeI := (mapM_init (A := A) (u := u) fM tfM (by omega) (by omega) hK_fit hP₀ hdL).1
  refine cleanAt_det_sub_run (P := P) ⟨by omega, by omega⟩ hInRaw hpc1 hsafeI (by omega) hRun1
    fun hpc2 htm2 _ hRun2 => ?_
  have hInv0 := hOf.2 c₀ hpc₀ hP₀ hfit₀
  exact cleanAt_step_tail (P := P) ⟨by simp only [oJ]; omega, by simp only [oJ, lb]; omega⟩
    (hLoopClean T _ (by simp only [oJ]; omega) hInv0 (by rw [hloop_tm]; omega))
    (hLoopSpec.run _ (by simp only [oJ]; omega) hInv0 T (by rw [hloop_tm]; omega))
    hRun2 hOf.1.2 hpc₀ ⟨hP₀, hfit₀⟩ le_rfl
    fun sc hsc => (mem_support_bind_iff _ _ _).2 ⟨some sc, hsc, by simp⟩

/-- `consumeFirstM` clean compiler rule. -/
private theorem genCClean_consumeFirstM {B : ℕ} {Γ : List (Ty S)} {t : Ty S} (K : ℕ)
    (l : Expr O Γ (.list t)) (pComp : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t)
    {gl gp gm : Gen} {ll rl lp rp lm rm : ℕ} {Xl : Env Γ → ℕ}
    {Xp Xm : Env (t :: Γ) → ℕ}
    (hL : GenOK w M enc B gl ll rl Xl l) (hP : GenOKCClean P w M enc A B gp lp rp Xp pComp)
    (hM : GenOK w M enc B gm lm rm Xm mk) (hB35 : 35 ≤ B) :
    GenOKCClean P w M enc A B (codeConsumeFirstM K gl ll gp lp gm lm)
      (consumeFirstMLen K ll lp lm) (consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l pComp mk) := by
  obtain ⟨hlL, tL, hbL, okL⟩ := hL
  obtain ⟨hlP, tp, hbP, okP⟩ := hP
  obtain ⟨hlM, tm, hbM, okM⟩ := hM
  refine ⟨fun offs dst o => by simp [codeConsumeFirstM, consumeFirstMLen, hlL, hlP, hlM]; omega,
    fun ρ => tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
      ((l.eval ρ).take K),
    fun ρ => by
      have h1 := hbL ρ
      have h2 := cfmListTime_le K (l.eval ρ) (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
        (fun u => Xp (.cons u ρ)) (fun u => Xm (.cons u ρ)) B pComp.cost mk.cost hB35
        (expr_cost_pos mk) (fun u _ => ⟨hbP (.cons u ρ), hbM (.cons u ρ)⟩)
      have key : B * (Comp.consumeFirstM K l pComp mk).cost =
          B * l.cost + K * (B * (pComp.cost + mk.cost + 1)) + B := by simp only [Comp.cost]; ring
      dsimp only [Ty.denote] at h2 ⊢; omega, ?_⟩
  intro prog offs dst room o hr hblk
  simp only [consumeFirstMReq, codeConsumeFirstM, List.append_assoc, List.singleton_append] at hr hblk
  obtain ⟨b1r, hblk⟩ := ba_split hblk (hlL _ _ _) (o' := o + ll)
  obtain ⟨b2, hblk⟩ := ba_split hblk (listLoopInit_length K (dst + 1) (dst + 2)) (o' := o + ll + 15)
  obtain ⟨b3, hblk⟩ := ba_cons hblk (o' := o + ll + 16)
  obtain ⟨b4, hblk⟩ := ba_split hblk cfmCopyInit_length (o' := o + ll + 23)
  obtain ⟨b5, hblk⟩ := ba_split hblk (stepCursor_length (dst + 3) (dst + 5)) (o' := o + ll + 34)
  obtain ⟨b6r, hblk⟩ := ba_split hblk (hlP _ _ _) (o' := o + ll + 34 + lp)
  obtain ⟨b7, hblk⟩ := ba_split hblk (iteHead_length (dst + 5)) (o' := o + ll + 38 + lp)
  obtain ⟨b8, hblk⟩ := ba_cons hblk (o' := o + ll + 39 + lp)
  obtain ⟨b9, hblk⟩ := ba_split hblk (cntDec_length (dst + 4)) (o' := o + ll + 46 + lp)
  obtain ⟨b10, hblk⟩ := ba_cons hblk (o' := o + ll + 47 + lp)
  obtain ⟨b11, hblk⟩ := ba_split hblk (nfCore_length dst) (o' := o + ll + 64 + lp)
  obtain ⟨b12, hblk⟩ := ba_cons hblk (o' := o + ll + 65 + lp)
  obtain ⟨b13r, b14⟩ := ba_split hblk (hlM _ _ _) (o' := o + ll + 65 + lp + lm)
  have b1 := okL prog offs (dst + 1) (room - 1) o (by omega) b1r
  have b6 := okP prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 34) (by omega) b6r
  have b13 := okM prog ((dst + 5) :: offs) (dst + 6) (room - 6) (o + ll + 65 + lp) (by omega) b13r
  simp only [consumeFirstMLen]
  refine compOKGClean_of_both P fun ρ hb => ?_
  obtain ⟨gL, hgL⟩ := b1 ρ hb (spec := wireSpec I)
  choose Fp hAGp hAtp using fun u : t.denote => b6.1 (.cons u ρ) hb
  choose gM hgM using fun u : t.denote => b13 (.cons u ρ) hb (spec := wireSpec I)
  have hOf := CompOKG_consumeFirstM_of K l pComp mk offs dst room o ll lp lm tL tp tm (by omega)
    ρ hb hgL b2 b3 b4 b5 hAtp b7 b8 b9 b10 b11 b12 hgM b14
  refine ⟨⟨consumeFirstMModel K dst o ll lp lm ((l.eval ρ).take K) gL Fp gM
      (fun u => mk.eval (.cons u ρ)), fun _ => by
      unfold consumeFirstMModel
      rcases (l.eval ρ).take K with _ | ⟨y, xs⟩
      · exact guardRun_pure A _
      · exact guardRun_cfmLoopModel_eq dst _ lp lm Fp gM _ hAGp xs [] y _, hOf.1⟩,
    fun T c₀ hpc₀ ⟨hPre0, hfit0⟩ hT => ?_⟩
  set L := (l.eval ρ).take K
  set Td := tL ρ + cfmListTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ)) L
  set o_loop := o + ll + 23; set o_end := o + (ll + lp + lm + 104)
  have hRunAll := hOf.1.2.run c₀ hpc₀ ⟨hPre0, hfit0⟩ T hT
  rcases hLk : L with _ | ⟨y0, xs0⟩
  · simp only [consumeFirstMModel, hLk] at hRunAll
    have hmem : some ((false, []),
        goto (execs (nfCore dst) (goto (execs (listLoopInit K (dst + 1) (dst + 2)) (gL c₀))
          (o + ll + 47 + lp))) o_end) ∈
        support (consumeFirstMModel K dst o ll lp lm L gL Fp gM (fun u => mk.eval (.cons u ρ)) c₀) := by
      simp [consumeFirstMModel, hLk, o_end]
    obtain ⟨hpc_e, htm_e, -⟩ := hOf.1.2.post c₀ hpc₀ ⟨hPre0, hfit0⟩ _ _ hmem
    exact cleanAt_of_pure_runIn (by simpa [o_end] using hRunAll) hpc_e htm_e
  · have hJp' : ∀ u : t.denote, JSpec (spec := wireSpec I) w M prog (o_loop + 11) lp
        (fun c' => FramePre w enc (.cons u ρ) ((dst + 5) :: offs) hb (dst + 6) (room - 6)
          (tp (.cons u ρ)) c' ∧ compFitsW w enc A pComp (.cons u ρ))
        (fun c' v c'' => FrameDiscipline w enc .bool hb (dst + 6) (room - 6) (tp (.cons u ρ))
          c' v c'' ∧ v ∈ gsupp I A (wireEval pComp (.cons u ρ))) (tp (.cons u ρ)) (Fp u) :=
      fun u => by rw [show o_loop + 11 = o + ll + 34 by simp only [o_loop]]; exact (hAtp u).2
    have hSearchSpec := cfmSearch_jspec pComp mk tp tm Fp gM ρ offs hb dst room Td o_loop lp lm
      c₀ (by omega) b5 hJp' (blockAt_cast (o_loop + 11 + lp) b7 (by simp only [o_loop]))
      (by rw [show o_loop + 15 + lp = o + ll + 38 + lp by simp only [o_loop]]; exact b8)
      (blockAt_cast (o_loop + 16 + lp) b9 (by simp only [o_loop]))
      (by rw [show o_loop + 23 + lp = o + ll + 46 + lp by simp only [o_loop]]; exact b10)
      (blockAt_cast (o_loop + 24 + lp) b11 (by simp only [o_loop]))
      (by rw [show o_loop + 41 + lp = o + ll + 64 + lp by simp only [o_loop],
            show o_loop + (lp + lm + 81) = o_end by simp only [o_loop, o_end]; omega]; exact b12)
      (fun u => by rw [show o_loop + 42 + lp = o + ll + 65 + lp by simp only [o_loop]]; exact hgM u)
      (by rw [show o_loop + 42 + lp + lm = o + ll + 65 + lp + lm by simp only [o_loop]]; exact b14)
    have hScRaw := straight_det_len P w M (stepCursor (dst + 3) (dst + 5)) b5 (stepCursor_length _ _)
    have hIteRaw := straight_det_len P w M (iteHead (dst + 5)) b7 (iteHead_length _)
    have hDecRaw := straight_det_len P w M (cntDec (dst + 4)) b9 (cntDec_length _)
    have hSearchClean : ∀ (n : ℕ) (xs pref : List t.denote) (y : t.denote) (s : ℕ) (c : RAMCfg numRegs),
        xs.length = n → c.pc = o_loop →
        CfmSearchInv (w := w) (enc := enc) (A := A) pComp mk tp tm ρ offs hb dst room s Td
          pref y xs c₀ c →
        c.time + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
          pref.length y xs ≤ T →
        CleanAt (spec := wireSpec I) P w M prog o_loop o_end T
          (c.time + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
            pref.length y xs) c := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro xs pref y s c hlen hpc hInv hTs
        obtain ⟨_, hm, hs, hfitL, _, hs4, _, hc_cur, -⟩ := id hInv
        obtain ⟨hc₁_pc, hPre_p, hcp_y⟩ := cfm_stepPre (by omega) hpc hInv
        obtain ⟨hsafe_sc, hm₁, -, -, hfp₁, -, -, hoth₁⟩ :=
          stepCursor_chain (curSlot := dst + 3) (elemSlot := dst + 5) (T := Td)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hPre0 hm hc_cur
        have hRunS := (hSearchSpec xs pref y s).run c hpc hInv T hTs
        rw [show o_loop + (lp + lm + 81) = o_end by simp only [o_loop, o_end]; omega] at hRunS
        have hTs16 : 16 + tp (.cons y ρ) ≤ cfmSearchTime (fun u => tp (.cons u ρ))
            (fun u => tm (.cons u ρ)) pref.length y xs := by cases xs <;> simp [cfmSearchTime]
        refine cleanAt_det_sub_run (P := P) ⟨le_rfl, by simp only [o_loop, o_end]; omega⟩
          hScRaw hpc hsafe_sc (by omega) hRunS fun hsc_pc hsc_tm _ hRun1 => ?_
        have hRun1' : runIn (spec := wireSpec I) w M prog o_loop o_end T
            (execs (stepCursor (dst + 3) (dst + 5)) c) =
            Option.map Prod.snd <$> obind (Fp y (execs (stepCursor (dst + 3) (dst + 5)) c))
              (fun bc => if bc.1 then pure (some ((true, pref ++ mk.eval (.cons y ρ) :: xs),
                  foundTailG dst (o_loop + 42 + lp + lm)
                    (gM y (goto (execs (iteHead (dst + 5)) bc.2) (o_loop + 42 + lp)))))
                else match xs with
                  | [] => pure (some ((false, pref ++ [y]),
                      goto (execs (nfCore dst) (goto (execs (cntDec (dst + 4))
                        (goto (execs (iteHead (dst + 5)) bc.2) (o_loop + 16 + lp))) (o_loop + 24 + lp)))
                        (o_loop + (lp + lm + 81))))
                  | z :: zs => cfmLoopModel dst o_loop lp lm Fp gM (fun u => mk.eval (.cons u ρ))
                      (pref ++ [y]) z zs (goto (execs (cntDec (dst + 4))
                        (goto (execs (iteHead (dst + 5)) bc.2) (o_loop + 16 + lp))) o_loop)) := by
          cases xs <;> exact hRun1
        refine cleanAt_step_sub (P := P) ⟨by omega, by simp only [o_end]; omega⟩
          ((b6.2 (.cons y ρ) hb) T _ (by simp only [o_loop] at hc₁_pc ⊢; omega) ⟨hPre_p, hcp_y⟩ (by omega))
          ((hAtp y).2.run _ (by simp only [o_loop] at hc₁_pc ⊢; omega) ⟨hPre_p, hcp_y⟩ T (by omega))
          hRun1' fun b c_p hbp hp_pc hp_tm hRunP => ?_
        cases b with
        | true =>
          simp only [↓reduceIte, map_pure, Option.map_some] at hRunP
          have hmem : some ((true, pref ++ mk.eval (.cons y ρ) :: xs),
              foundTailG dst (o_loop + 42 + lp + lm)
                (gM y (goto (execs (iteHead (dst + 5)) c_p) (o_loop + 42 + lp)))) ∈
              support (cfmLoopModel dst o_loop lp lm Fp gM (fun u => mk.eval (.cons u ρ))
                pref y xs c) := by
            cases xs <;> exact (mem_support_bind_iff _ _ _).2 ⟨some (true, c_p), hbp, by simp⟩
          obtain ⟨hpc_e, htm_e, -⟩ := (hSearchSpec xs pref y s).post c hpc hInv _ _ hmem
          exact cleanAt_of_pure_runIn hRunP (by simp only [o_loop, o_end] at hpc_e ⊢; omega) htm_e
        | false =>
          rcases xs with _ | ⟨z, zs⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, map_pure, Option.map_some] at hRunP
            have hmem : some ((false, pref ++ [y]),
                goto (execs (nfCore dst) (goto (execs (cntDec (dst + 4))
                  (goto (execs (iteHead (dst + 5)) c_p) (o_loop + 16 + lp))) (o_loop + 24 + lp)))
                  (o_loop + (lp + lm + 81))) ∈
                support (cfmLoopModel dst o_loop lp lm Fp gM (fun u => mk.eval (.cons u ρ))
                  pref y [] c) :=
              (mem_support_bind_iff _ _ _).2 ⟨some (false, c_p), hbp, by simp⟩
            obtain ⟨hpc_e, htm_e, -⟩ := (hSearchSpec [] pref y s).post c hpc hInv _ _ hmem
            exact cleanAt_of_pure_runIn hRunP (by simp only [o_loop, o_end] at hpc_e ⊢; omega) htm_e
          · simp only [List.length_cons] at hlen
            simp only [cfmSearchTime] at hs hTs ⊢
            have hmx2 : 8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
                (pref.length + 1) z zs ≤
                max (tm (.cons y ρ) + 30 + 10 * pref.length)
                  (8 + cfmSearchTime (fun u => tp (.cons u ρ)) (fun u => tm (.cons u ρ))
                    (pref.length + 1) z zs) := le_max_right _ _
            obtain ⟨_, -, hd_p, -⟩ :=
              (hAtp y).2.post _ (by simp only [o_loop] at hc₁_pc ⊢; omega) ⟨hPre_p, hcp_y⟩ false c_p hbp
            have hm_p := Mid.ofDisc hd_p
            have hm_cp : Mid dst room (s + tp (.cons y ρ)) c₀ c_p :=
              hm₁.trans (hm_p.widen (by omega) (by omega))
            have hP_cp := pre_of_mid hPre0 hm_cp (by omega) le_rfl le_rfl
            have hpf_cp := pre_fits hP_cp
            have hsafe_ite : SafeAll w (iteHead (dst + 5)) c_p :=
              iteHead_safe (dst + 5) c_p (hpf_cp.1 6 (by omega)).1 (hpf_cp.1 6 (by omega)).2
                (by have := fits_one hP_cp; unfold Fits at this ⊢; omega)
            refine cleanAt_det_sub (P := P) ⟨by simp only [o_loop]; omega, by simp only [o_end]; omega⟩
              hIteRaw hp_pc hsafe_ite (by omega) fun hite_pc hite_tm _ o_res₃ hm_ite => ?_
            set c₂ := execs (iteHead (dst + 5)) c_p
            obtain ⟨im, ifp, ihp, ir2, ir3⟩ := iteHead_facts (dst + 5) c_p
            have hslot6 : c_p.data.mem (c_p.data.regs regFp + ((dst + 5) + 1)) = 0 := by
              rw [show (dst + 5) + 1 = dst + 6 by omega]; exact disc_repr hd_p
            have hcndF : condHolds c₂ (.lt r3 r2) = false := by
              simp [c₂, condHolds, ir2, ir3, hslot6]
            rw [runInOrHalt_branch w M prog (by simp only [InR, o_loop, o_end]; omega) (by omega)
              (by rw [show c₂.pc = o + ll + 38 + lp by omega]; exact b8), hcndF] at hm_ite
            simp only [Bool.false_eq_true, ↓reduceIte] at hm_ite
            rw [show c₂.pc + 1 = o + ll + 39 + lp by omega] at hm_ite
            set c₃_pre := goto c₂ (o + ll + 39 + lp)
            have hm₂ : Mid dst room (s + tp (.cons y ρ)) c₀ c₂ :=
              ⟨ifp.trans hm_cp.1, by rw [ihp]; exact hm_cp.2.1, by rw [ihp]; exact hm_cp.2.2.1,
                fun a ha hw => by rw [im]; exact hm_cp.2.2.2 a ha hw⟩
            have hP_c₂ := pre_of_mid hPre0 hm₂ (by omega) le_rfl le_rfl
            have hpf_c₂ := pre_fits hP_c₂
            have hs4₂ : c₂.data.mem (c₂.data.regs regFp + (dst + 4)) = (y :: z :: zs).length := by
              obtain ⟨-, -, -, hw_p, hbh_p, -, -⟩ := hPre_p
              have hs4₁ : (execs (stepCursor (dst + 3) (dst + 5)) c).data.mem
                  ((execs (stepCursor (dst + 3) (dst + 5)) c).data.regs regFp + (dst + 4)) =
                  (y :: z :: zs).length := by rw [hfp₁, hoth₁ _ (by omega) (by omega), hs4]
              rw [im, ifp, hm_p.1, hm_p.2.2.2 _ (by omega) (Or.inl (by omega)), hs4₁]
            have hsafe_dec : SafeAll w (cntDec (dst + 4)) c₃_pre :=
              cntDec_safe (dst + 4) c₃_pre (hpf_c₂.1 4 (by omega)).1 (hpf_c₂.1 4 (by omega)).2
                (fits_one hP_c₂) (by change Fits w (c₂.data.mem (c₂.data.regs regFp + (dst + 4)))
                                     rw [hs4₂]; exact fits_mono hfitL (by simp))
            refine cleanAt_det_sub (P := P) ⟨by simp only [o_loop]; omega, by simp only [o_end]; omega⟩
              hDecRaw rfl hsafe_dec (by simp [c₃_pre, goto_time]; omega)
              (fun hdec_pc hdec_tm _ o_res₄ hm_dec => ?_) o_res₃ hm_ite
            set c₃ := execs (cntDec (dst + 4)) c₃_pre
            obtain ⟨_, _, _, dr2, dr3⟩ := cntDec_facts (dst + 4) c₃_pre
            have hcndB : condHolds c₃ (.lt r3 r2) = true := by
              have : c₃_pre.data.mem (c₃_pre.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length := by
                change c₂.data.mem (c₂.data.regs regFp + (dst + 4)) - 1 = (z :: zs).length
                rw [hs4₂]; simp
              simp [c₃, condHolds, dr2, dr3, this]
            rw [runInOrHalt_branch w M prog (by simp only [InR, o_loop, o_end]; omega)
              (by simp [c₃_pre, goto_time] at hdec_tm ⊢; omega)
              (by rw [show c₃.pc = o + ll + 46 + lp by omega]; exact b10), hcndB] at hm_dec
            simp only [↓reduceIte] at hm_dec
            have hNext := cfm_falseNext (by omega) hJp' hpc hInv hbp
            have hc₃_eq : c₃ = execs (cntDec (dst + 4)) (goto c₂ (o_loop + 16 + lp)) := by
              simp only [c₃, c₃_pre, o_loop, show o + ll + 23 + 16 + lp = o + ll + 39 + lp by omega]
            rw [hc₃_eq] at hm_dec hdec_tm
            have hj_eq : (pref ++ [y]).length = pref.length + 1 := by simp
            have hSub := ih zs.length (by omega) zs (pref ++ [y]) z (s + tp (.cons y ρ)) _ rfl hNext.1 hNext.2
              (by rw [hj_eq]; simp [c₃_pre, goto_time] at hdec_tm ⊢; omega) o_res₄ hm_dec
            rw [hj_eq] at hSub
            exact hSub.mono_time (by simp [c₃_pre, goto_time] at hdec_tm ⊢; omega)
    have ⟨hK_fit, hfl, _⟩ := hfit0
    have hPl := pre_sub hPre0 (by omega) (by omega : tL ρ ≤ _)
    have hInitRaw := straight_det_len P w M (listLoopInit K (dst + 1) (dst + 2)) b2 (listLoopInit_length K _ _)
    have hCopyRaw := straight_det_len P w M cfmCopyInit b4 cfmCopyInit_length
    have hTd_ne : Td = tL ρ + (23 + cfmSearchTime (fun u => tp (.cons u ρ))
        (fun u => tm (.cons u ρ)) 0 y0 xs0) := by simp [Td, hLk, cfmListTime]
    refine cleanAt_det_sub (P := P) ⟨le_rfl, by simp only [o_end]; omega⟩ hgL hpc₀ ⟨hPl, hfl⟩
      (by omega) fun hl_pc hl_tm ⟨_, _, hdL⟩ => ?_
    have hmL := (Mid.ofDisc hdL).widen (dst := dst) (room := room) (by omega) (by omega)
    obtain ⟨hsafe_init, hmid_i, -, -, hr2_i, hr3_i, -⟩ :=
      listLoopInit_chain (K := K) (curSlot := dst + 1) (cntSlot := dst + 2) hK_fit (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) hPre0 hmL (disc_repr hdL)
    refine cleanAt_det_sub (P := P) ⟨by omega, by simp only [o_end]; omega⟩ hInitRaw hl_pc
      hsafe_init (by omega) fun hi_pc hi_tm _ o_res hm_i => ?_
    set c_i := execs (listLoopInit K (dst + 1) (dst + 2)) (gL c₀)
    have hcnd0 : condHolds c_i (.eq r2 r3) = false := by
      have : 0 < c_i.data.regs r2 := by rw [hr2_i]; simp [L, hLk]
      simp [condHolds, hr3_i]; omega
    rw [runInOrHalt_branch w M prog (by simp only [InR, o_end]; omega) (by omega)
      (by rw [show c_i.pc = o + ll + 15 by omega]; exact b3), hcnd0] at hm_i
    simp only [Bool.false_eq_true, ↓reduceIte] at hm_i
    rw [show c_i.pc + 1 = o + ll + 16 by omega] at hm_i
    set c_cp0 := goto c_i (o + ll + 16)
    have hP_cp0 := pre_of_mid hPre0 hmid_i (by omega) le_rfl le_rfl
    have hpf_cp0 := pre_fits hP_cp0
    have hsafe_cp : SafeAll w cfmCopyInit c_cp0 :=
      cfmCopyInit_safe c_cp0
        (by simp only [c_cp0, goto_data, hmid_i.1.trans hmL.1.symm]; exact listLoopInit_r4 K (dst + 1) (dst + 2) (gL c₀))
        (fits_one hP_cp0) (by simpa [c_cp0, goto_data] using (hpf_cp0.1 4 (by omega)).2)
    refine cleanAt_det_sub (P := P) ⟨by omega, by simp only [o_end]; omega⟩ hCopyRaw rfl
      hsafe_cp (by simp [c_cp0, goto_time]; omega) (fun hcp_pc hcp_tm _ => ?_) o_res hm_i
    obtain ⟨hc_loop_pc, hInv0⟩ := hOf.2 c₀ y0 xs0 hpc₀ hPre0 hfit0 hLk
    exact cleanAt_sub_out ⟨by simp only [o_loop]; omega, le_rfl⟩ rfl
      (by have hcp_t : c_cp0.time = c_i.time + 1 := goto_time c_i _
          dsimp only [List.length]; omega)
      (hSearchClean xs0.length xs0 [] y0 (tL ρ) (execs cfmCopyInit c_cp0) rfl hc_loop_pc hInv0
        (by dsimp only [List.length]; simp [c_cp0, goto_time] at hcp_tm ⊢; omega))

/-! ### Top-level `concreteExtCodeC` compiler lifts (`GenOKCFClean` at `compCostAtL` & `GenOKCClean`) -/

/-- Branch-dynamic `compCostAtL` companion (`GenOKCFClean` at `fun ρ => B * compCostAtL cm ρ + X ρ`). -/
theorem concreteCompileComp_cleanAtL_on {B w : ℕ} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn Uo w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeCleanOn (O := O) P w M enc A B Uq qc)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenOKCFClean P w M enc A (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm)
      (fun ρ => B * compCostAtL cm ρ + X ρ) cm := by
  have hExpr := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okOn (M := M) (enc := enc) E hE (by omega) hw e he
  have hExprAt := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') (he : ExprOps Uo e) =>
    compileExpr_okAtL (M := M) (enc := enc) E hE (by omega) hw e he
  have toC : ∀ {Γ' : List (Ty S)} {t' : Ty S} {g : Gen} {l rq : ℕ} {cm' : Comp O I Γ' t'}
      {X' : Env Γ' → ℕ},
      GenOKCFClean P w M enc A g l rq (fun ρ => B * compCostAtL cm' ρ + X' ρ) cm' →
      GenOKCClean P w M enc A B g l rq X' cm' := fun h =>
    h.mono fun ρ => Nat.add_le_add_right (Nat.mul_le_mul_left B (compCostAtL_le_cost _ ρ)) _
  revert hO hU
  induction hX with
  | ret e X h =>
    intro hO _
    obtain ⟨hl, time, hb, ok⟩ := hExprAt e hO
    exact ⟨hl, time, fun ρ => by
        have := hb ρ; have := h ρ; dsimp only at *
        simp only [compCostAtL, Nat.mul_add, Nat.mul_one]; omega,
      fun p offs dst room o hr hblk => CompOKGClean_ret P e (ok p offs dst room o hr hblk)⟩
  | bind c k Xc Xk X _ _ h ihc ihk =>
    intro hO hU
    refine (genCFClean_bind P c k (fun ρ => B * (match c.pureEval? ρ with
        | some x => compCostAtL k (.cons x ρ)
        | none => k.cost) + (X ρ - Xc ρ)) (ihc hO.1 hU.1) (ihk hO.2 hU.2) ?_).mono ?_
    · intro ρ x hx
      have h2 := (h ρ).2 x hx
      rcases hp : c.pureEval? ρ with _ | x0
      · have := Nat.mul_le_mul_left B (compCostAtL_le_cost k (.cons x ρ)); dsimp only; omega
      · obtain rfl := eq_of_mem_gsupp_of_pureEval? A hp hx; dsimp only; omega
    · intro ρ
      have h1 := (h ρ).1
      rcases hp : c.pureEval? ρ with _ | x0 <;>
        simp only [compCostAtL, hp, Nat.mul_add, Nat.mul_one] <;> omega
  | ite b c d Xc Xd X _ _ h ihc ihd =>
    intro hO hU
    refine (genCFClean_ite P (B := B) b c d (by omega) (hExprAt b hO.1)
      (ihc hO.2.1 hU.1) (ihd hO.2.2 hU.2)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]
    split_ifs at h1 ⊢ <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseOpt e n s Xn Xs X _ _ h ihn ihs =>
    intro hO hU
    refine (genCFClean_caseOpt P (B := B) e n s (by omega) (hExprAt e hO.1)
      (ihn hO.2.1 hU.1) (ihs hO.2.2 hU.2)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]
    rcases he : e.eval ρ with _ | x <;> simp only [he, Option.elim] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | caseSum e l r Xl Xr X _ _ h ihl ihr =>
    intro hO hU
    refine (genCFClean_caseSum P (B := B) e l r (by omega) (hExprAt e hO.1)
      (ihl hO.2.1 hU.1) (ihr hO.2.2 hU.2)).mono fun ρ => ?_
    have h1 := h ρ; dsimp only [compCostAtL]
    rcases he : e.eval ρ with x | y <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h1 ⊢ <;>
      simp only [Nat.mul_add, Nat.mul_one] <;> omega
  | sample s e X h =>
    intro hO _
    exact (genCClean_sample P hsc s e (hExpr e hO)).mono fun ρ => by
      have := h ρ; dsimp only [compCostAtL, concreteExtCodeC, asmExtCodeC, mkExtCodeC] at this ⊢; omega
  | query g e X h =>
    intro hO hU
    exact (genCClean_query_on P g e hqc hU (hExpr e hO)).mono fun ρ => by
      have := h ρ; dsimp only [compCostAtL, concreteExtCodeC, asmExtCodeC, mkExtCodeC] at this ⊢; omega
  | iter n e body Xb Y X _ hY h ihb =>
    intro hO hU
    exact (genCClean_iter P n e body Y (hExpr e hO.1) (toC (ihb hO.2 hU)) hY (by omega)).mono fun ρ => by
      have := h ρ; dsimp only [compCostAtL]; omega
  | findM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genCClean_loopM P true K l p (hExpr l hO.1) (toC (ihp hO.2 hU)) (by omega)).mono fun ρ => by
      have := h ρ; dsimp only [compCostAtL]; omega
  | anyM K l p Xp X _ h ihp =>
    intro hO hU
    exact (genCClean_loopM P false K l p (hExpr l hO.1) (toC (ihp hO.2 hU)) (by omega)).mono fun ρ => by
      have := h ρ; dsimp only [compCostAtL]; omega
  | mapM K l f Xf X _ h ihf =>
    intro hO hU
    exact (genCClean_mapM P K l f (hExpr l hO.1) (toC (ihf hO.2 hU)) hB).mono fun ρ => by
      have := h ρ; dsimp only [compCostAtL]; omega
  | consumeFirstM K l p mk Xp X _ h ihp =>
    intro hO hU
    exact (genCClean_consumeFirstM P K l p mk (hExpr l hO.1) (toC (ihp hO.2.1 hU)) (hExpr mk hO.2.2) hB).mono
      fun ρ => by have := h ρ; dsimp only [compCostAtL]; omega
  | foldM K l z f Xf Y X _ hY h ihf =>
    intro hO hU
    exact (genCClean_foldM P K l z f Y (hExpr l hO.1) (hExpr z hO.2.1) (toC (ihf hO.2.2 hU)) hY (by omega)).mono
      fun ρ => by have := h ρ; dsimp only [compCostAtL]; omega

theorem concreteCompileComp_cleanOn_on {B w : ℕ} {Uo : O.Op → Prop} {Uq : I.Tag → Prop}
    (E : ExtCode O) (sc : SampCode I) (qc : QueryCode I)
    (hE : ExtOKOn Uo w M enc B E) (hsc : SampCodeOK (O := O) w M enc A B sc)
    (hqc : QueryCodeCleanOn (O := O) P w M enc A B Uq qc)
    (hB : 35 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {X : Env Γ → ℕ}
    (hX : CompXB A E (concreteExtCodeC sc qc) cm X) (hO : CompOps Uo cm) (hU : QueriesIn Uq cm) :
    GenOKCClean P w M enc A B (compileComp w E (concreteExtCodeC sc qc) cm)
      (compLen E (concreteExtCodeC sc qc) cm) (compReq E (concreteExtCodeC sc qc) cm) X cm :=
  (concreteCompileComp_cleanAtL_on P E sc qc hE hsc hqc hB hw hX hO hU).mono fun ρ =>
    Nat.add_le_add_right (Nat.mul_le_mul_left B (compCostAtL_le_cost cm ρ)) (X ρ)

end CleanRules

/-! ### `zeroLenGuardBlk` & `queryPrimOKN_stk_clean` & `compKindQueryCode_cleanOn_wire_gen` -/

section QueryClean

private theorem runInOrHalt_next_step {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)]
    {w lo hi T : ℕ} {M : RAMMacros} {p : RAMProgram numRegs} {c c' : RAMCfg numRegs}
    (hR : InR lo hi c.pc) (hT : c.time < T)
    (hstep : ramStep (spec := spec') w M p c = pure (.next c'))
    (hpre : ∀ instr, p[c.pc]? = some instr → c.time + ramInstrPreCost w M instr c.data.regs ≤ T)
    (ht1 : c'.time ≤ T) (hlt : c.time < c'.time) :
    runInOrHalt (spec := spec') w M p lo hi T c = runInOrHalt w M p lo hi T c' := by
  rw [runInOrHalt_step w M p lo hi T c hR hT]; unfold ramStepWithin
  rcases hp : p[c.pc]? with _ | instr
  · rw [ramStep] at hstep; simp [hp] at hstep
  · simp only [ite_eq_left (hpre instr hp), hstep, pure_bind, ite_eq_left ht1,
      runInOrHaltK, ite_eq_left hlt]

private theorem runInOrHalt_const_step {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)]
    {w lo hi T : ℕ} {M : RAMMacros} {p : RAMProgram numRegs} {c : RAMCfg numRegs}
    {dst : Fin numRegs} {v : ℕ} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some (.const dst v)) (hf : Fits w v) :
    runInOrHalt (spec := spec') w M p lo hi T c =
      runInOrHalt w M p lo hi T (adv c (c.data.set dst v) c.touched) :=
  runInOrHalt_next_step hR hT (ramStep_const w M p c dst v hp hf)
    (fun _ hi => by rw [hp] at hi; cases hi; simp [ramInstrPreCost]; omega)
    (by simp [adv_time]; omega) (by simp [adv_time])

private theorem runInOrHalt_halt_zero {ι' : Type} {spec' : OracleSpec ι'}
    [BitCodec spec'.Domain] [BitCodec (Σ q : spec'.Domain, spec'.Range q)]
    {w lo hi T : ℕ} (hw : 0 < w) {M : RAMMacros} {p : RAMProgram numRegs} {c : RAMCfg numRegs}
    {rZ : Fin numRegs} (hR : InR lo hi c.pc) (hT : c.time < T)
    (hp : p[c.pc]? = some (.halt rZ rZ)) (h0 : c.data.regs rZ = 0) :
    ∃ c_end, runInOrHalt (spec := spec') w M p lo hi T c = pure (some (.inr ([], c_end))) := by
  have hwf0 : wordsFor w 0 = 0 := by
    simp [wordsFor, show w ≠ 0 by omega, Nat.div_eq_of_lt (show w - 1 < w by omega)]
  have hpre : c.time + ramInstrPreCost w M (.halt rZ rZ) c.data.regs ≤ T := by
    simp [ramInstrPreCost, h0, hwf0]; omega
  refine ⟨{ c with time := c.time + 1 + 0, touched := c.touched ∪ Finset.Ico 0 (0 + 0) }, ?_⟩
  rw [runInOrHalt_step w M p lo hi T c hR hT]; unfold ramStepWithin ramStep
  simp [hp, hpre, h0, hwf0, show Fits w (0 + 0) from Nat.two_pow_pos w,
    show unpackWords w c.data.mem 0 0 = [] by simp [unpackWords],
    show c.time + 1 ≤ T by omega, runInOrHaltK]

/-- Guard block clean contract: on `A g x y` it exits cleanly at `o + lG` within `tG |aEnc|`;
on `¬ A g x y` (with `Fits w |aEnc|`) it halts cleanly with `out = []` within `tG |aEnc|`. -/
@[expose] def AGuardClean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    (w ext : ℕ) (M : RAMMacros) (A : AnsPred I) (g : I.Tag)
    (p : RAMProgram numRegs) (o len : ℕ) (qlen out outLen : Fin numRegs) (tG : ℕ → ℕ) : Prop :=
  AGuardOKAt w M ext A g p o len qlen out outLen tG ∧
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote), P ⟨g, x⟩ y →
    (A g x y →
      BlockExitsClean (spec := wireSpec I) P w M p o len
        (fun c => AnsBits w out outLen c
            (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
              (wireSpec I).Range q)) ∧
          c.data.regs qlen = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length ∧
          Fits w (c.data.regs out + c.data.regs qlen + ext))
        (tG (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
          (wireSpec I).Range q)).length)) ∧
    (¬ A g x y →
      ∀ (T : ℕ) (c : RAMCfg numRegs),
        c.pc = o →
        AnsBits w out outLen c
          (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
            (wireSpec I).Range q)) →
        c.data.regs qlen = (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length →
        Fits w (c.data.regs outLen) →
        Fits w (c.data.regs out + c.data.regs qlen + ext) →
        c.time + tG (BitCodec.encode (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote),
          (wireSpec I).Range q)).length ≤ T →
        ∀ o_res ∈ supportWhere P (runInOrHalt (spec := wireSpec I) w M p o (o + len) T c),
          CleanExit (o + len) (c.time + tG (BitCodec.encode (⟨⟨g, x⟩, y⟩ :
            Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length) o_res ∧
          ∀ c', o_res ≠ some (.inl c'))

open Classical in
/-- `zeroLenGuardBlk cap` satisfies `AGuardClean P` for **every** `P` (`0 < w`, NO `hPA`!). -/
theorem zeroLenGuardClean_any
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w cap ext : ℕ} {M : RAMMacros} {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (ansLen : (I.dom g).denote → (I.cod g).denote → ℕ)
    (hA : ∀ x y, A g x y ↔ ansLen x y ≤ cap)
    (hsplit : ∀ x y,
      (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length =
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + ansLen x y)
    (hext : cap ≤ ext) {p : RAMProgram numRegs} {o : ℕ}
    (hblk : BlockAt p o (zeroLenGuardBlk cap o)) :
    AGuardClean P w ext M A g p o 6 regQ regC regT (fun _ => 5) := by
  have hOK := zeroLenGuardOKAt (w := w) (M := M) g ansLen hA hsplit hext hblk
  refine ⟨hOK, fun x y _ => ⟨fun hAy => ?_, fun hnA T c hpc hAns hq hFitT hFext hT o_res hm => ?_⟩⟩
  · obtain ⟨gG, hGB⟩ := hOK x y (spec := wireSpec I)
    exact blockExitsClean_of_det
      (hGB.congr_f (f' := fun c => pure (some (gG c))) fun _ _ => by simp [hAy]) fun _ _ hc => hc
  · dsimp only at hT
    have h0 : p[c.pc]? = some (.bin .sub rD regT regQ) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 0 (by simp [zeroLenGuardBlk])
    have h1 : p[c.pc + 1]? = some (.const rX cap) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 1 (by simp [zeroLenGuardBlk])
    have h2 : p[c.pc + 1 + 1]? = some (.branch (.lt rX rD) (o + 4)) := by
      simpa [hpc, zeroLenGuardBlk] using hblk 2 (by simp [zeroLenGuardBlk])
    have h4 : p[o + 4]? = some (.const rD 0) := by
      simpa [zeroLenGuardBlk] using hblk 4 (by simp [zeroLenGuardBlk])
    have h5 : p[o + 4 + 1]? = some (.halt rD rD) := by
      simpa [zeroLenGuardBlk] using hblk 5 (by simp [zeroLenGuardBlk])
    have hd0 : c.data.regs regT - c.data.regs regQ = ansLen x y := by
      have := hsplit x y; rw [hAns.1, hq]; omega
    have hcap : Fits w cap := fits_mono hFext (by omega)
    have hF0 : Fits w 0 := fits_mono hcap (Nat.zero_le cap)
    have hfitSub : Fits w (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ)) :=
      fits_mono hFitT (by simp [RAMBinOp.eval])
    set c₁ := adv c (c.data.set rD (RAMBinOp.sub.eval (c.data.regs regT) (c.data.regs regQ))) c.touched
    set c₂ := adv c₁ (c₁.data.set rX cap) c₁.touched
    have hlt : cap < ansLen x y := by have := mt (hA x y).2 hnA; omega
    have hcnd : condHolds c₂ (.lt rX rD) = true := by
      simp [c₂, c₁, condHolds, RAMData.set, RAMBinOp.eval, hd0, hlt]
    rw [runInOrHalt_next_step (by simp only [InR]; omega) (by omega)
      (ramStep_bin w M p c .sub rD regT regQ h0 hfitSub)
      (fun _ hi => by rw [h0] at hi; cases hi; simp [ramInstrPreCost]; omega)
      (by simp [adv_time]; omega) (by simp [adv_time])] at hm
    rw [runInOrHalt_const_step (by simp only [InR, adv_pc]; omega) (by simp [adv_time]; omega)
      (by simpa [c₁] using h1) hcap] at hm
    rw [runInOrHalt_branch w M p (by simp only [InR, adv_pc]; omega) (by simp [adv_time]; omega)
      (by simpa [c₂, c₁] using h2), hcnd] at hm
    simp only [↓reduceIte] at hm
    set c₃ := goto c₂ (o + 4)
    rw [runInOrHalt_const_step (by simp only [InR, c₃, goto_pc]; omega)
      (by simp [c₃, c₂, c₁, adv_time, goto_time]; omega) (by simpa [c₃] using h4) hF0] at hm
    set c₄ := adv c₃ (c₃.data.set rD 0) c₃.touched
    obtain ⟨_, hHalt⟩ := runInOrHalt_halt_zero (spec' := wireSpec I) hw
      (lo := o) (hi := o + 6) (T := T) (M := M) (p := p) (c := c₄) (rZ := rD)
      (by simp only [InR, c₄, c₃, adv_pc, goto_pc]; omega)
      (by simp [c₄, c₃, c₂, c₁, adv_time, goto_time]; omega)
      (by simpa [c₄, c₃] using h5) (by simp [c₄, RAMData.set])
    rw [hHalt, supportWhere_pure, Set.mem_singleton_iff] at hm
    exact hm ▸ ⟨rfl, fun _ h => by cases h⟩

open Classical in
/-- **`PrimOKCClean P` upgrade of `queryPrimOKN_stk`**. -/
theorem queryPrimOKN_stk_clean
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w stk ext : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} (hw : 0 < w) (g : I.Tag)
    (S0 : NSerS w enc regQ stk (I.dom g) [])
    {guardC desC : ℕ → List (RAMInstr numRegs)} {lG lD : ℕ}
    (hlG : ∀ o, (guardC o).length = lG) (hlD : ∀ o, (desC o).length = lD)
    {L LAns : (I.dom g).denote → ℕ} {tG tD : ℕ → ℕ}
    {KeepD : Fin numRegs → Prop} (hKD : KeepD regFp)
    (hbits : ∀ x, S0.bits x = BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote))
    (hdec : ∀ x, BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : ℕ), BlockAt p o (guardC o) →
      AGuardClean P w ext M A g p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : ℕ), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ LAns x ∧
      BitCodec.encode
          (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++ bs)
    (hL : ∀ x y, A g x y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hLP : ∀ x y, P ⟨g, x⟩ y → (BitCodec.encode
        (⟨⟨g, x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q)).length ≤ L x)
    (hmG : Monotone tG) (hmD : Monotone tD) :
    let lS := 5 + S0.len + 5
    let tS := fun x => 5 + S0.time x + 5
    PrimOKCClean (O := O) P w M enc A (codeQueryNS stk (nwSerCodeS S0 regX) guardC desC lS lG)
      (lS + lG + lD + 14) 1 (fun _ => Comp.query g (.var .zero))
      (fun x => stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14) := by
  dsimp only
  let lS := 5 + S0.len + 5; let tS : (I.dom g).denote → ℕ := fun x => 5 + S0.time x + 5
  let aEncI := @Computational.Proofs.WordRAM.Compile.QueryG.aEnc S ι T
  have hBase := queryPrimOKN_stk (O := O) hw g S0 hlG hlD hKD hbits hdec
    (fun p o hb => (hG p o hb).1) hD hsplitN hL hmG hmD
  have hlS : ∀ o, (nwSerCodeS S0 regX o).length = lS := nwSerCodeS_length S0 regX
  refine ⟨codeQueryNS_length hlS hlG hlD,
    fun Δ => ⟨fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext +
      tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14, fun _ _ => le_rfl, ?_⟩⟩
  intro p offs dst room o hroom hblk
  obtain ⟨tm0, htm0, hok0⟩ := hBase.2 Δ
  have hCompOK := (hok0 p offs dst room o hroom hblk).mono_time
    (time' := fun ρ => stk + 2 * tS (envHead ρ) + L (envHead ρ) + ext +
      tG (L (envHead ρ)) + tD (LAns (envHead ρ)) + 14) fun (.cons x ρ) => htm0 x ρ
  have hoG : o + 6 + lS + 1 = o + (6 + lS) + 1 := by omega
  simp only [codeQueryNS, List.append_assoc, List.singleton_append] at hblk; rw [hoG] at hblk
  obtain ⟨hB1, hblk⟩ := ba_split hblk (qSeg1S_length stk (offs.headD 0)) (o' := o + 6)
  obtain ⟨hBS, hblk⟩ := ba_split hblk (hlS (o + 6)) (o' := o + (6 + lS))
  obtain ⟨hIQ, hblk⟩ := ba_cons hblk (o' := o + (6 + lS) + 1)
  obtain ⟨hBG, hblk⟩ := ba_split hblk (hlG _) (o' := o + (6 + lS) + 1 + lG)
  obtain ⟨hB3, hblk⟩ := ba_split hblk (la := 4) (by simp [qSeg3N]) (o' := o + (6 + lS) + 1 + (lG + 4))
  obtain ⟨hBD, hB4⟩ := ba_split hblk (hlD _) (o' := o + (6 + lS) + 1 + (lG + 4 + lD))
  rw [show o + (6 + lS) + 1 + lG + 4 = o + (6 + lS) + 1 + (lG + 4) by omega] at hBD
  let OutS : ℕ → List ℕ → (I.dom g).denote → Prop :=
    fun n ws v => ws = packBits w (S0.bits v) ∧ n = (S0.bits v).length
  have h13Q : 13 ≤ regQ.val := by decide
  have hKeepFp : SerKeepN regQ regFp :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hne : ∀ (c : RAMCfg numRegs) (x : (I.dom g).denote) (a : (I.cod g).denote) (i : Fin numRegs),
      i ≠ regT → (queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a).data.regs i =
        c.data.regs i := fun _ _ _ _ hi => queryCfg_regs_ne hi
  refine compOKGClean_of_both P fun ρ hb => ?_
  cases ρ with | cons x ρ' =>
  dsimp only [CompOKGAt, envHead_cons]
  let Y1 := 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14
  let Y := stk + Y1
  rw [show stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14 = Y by dsimp only [Y, Y1]; omega]
  have key : ∀ a : (I.cod g).denote, ∃ bs : List Bool, A g x a → In bs a ∧
      bs.length ≤ LAns x ∧ aEncI I g x a = qEnc I g x ++ bs := fun a =>
    if ha : A g x a then let ⟨bs, h⟩ := hsplitN x a ha; ⟨bs, fun _ => h⟩
    else ⟨[], fun h => absurd h ha⟩
  choose bsf hbsf using key
  have hH1d : DetB (spec := wireSpec I) w M p o 6
      (FramePre w enc (Env.cons x ρ') offs hb dst room Y)
      (execs (qSeg1S stk (offs.headD 0)))
      (fun c _ => FramePre w enc (Env.cons x ρ') offs hb dst room Y c) 6 :=
    DetB.len_eq ((det_straight (spec := wireSpec I) (w := w) (M := M) (p := p)
      (qSeg1S stk (offs.headD 0)) o hB1).mono'
      (fun c hc => by
        obtain ⟨-, _⟩ := framePre_head hc; obtain ⟨-, -, -, _, _, hfit, -⟩ := hc
        exact qSeg1S_safe stk _ c (fits_mono hfit (by omega))
          (fits_mono hfit (by dsimp only [Y]; omega)))
      (fun _ _ hc _ => hc) le_rfl) (qSeg1S_length _ _)
  obtain ⟨gS, hSd⟩ := det_param (spec := wireSpec I) (w := w) (M := M) (p := p)
    (o := o + 6) (len := lS) (t := tS x)
    (fun d => ∃ H0, d.data.regs regHp = H0 + stk ∧ SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
    (fun d => d.data.regs regHp - stk)
    (fun H0 d => d.data.regs regHp = H0 + stk ∧ SerFSPre w enc stk hb H0 regX (tS x) (I.dom g) x d)
    (SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x)
    (fun d ⟨H0, h1, h2⟩ => ⟨by omega, by rw [show d.data.regs regHp - stk = H0 by omega]; exact h2⟩)
    (fun H0 => by
      obtain ⟨g1, hg1⟩ := nwSer_serFSOK_of (spec := wireSpec I) hw h13Q S0 M p (o + 6) hb H0 regX
        (Keep := SerKeepN regQ) (tS := tS) (Out := OutS)
        (fun _ h => h) (fun _ => le_rfl) (fun _ => ⟨rfl, rfl⟩) hBS x
      exact ⟨g1, (det_of hg1).mono' (fun _ h => h.2) (fun _ _ _ hq _ => hq) le_rfl⟩)
  let PreQ : RAMCfg numRegs → Prop := fun c =>
    (∃ mem0 ws, OutS (c.data.regs regQ) ws x ∧ c.data.mem = writeWords mem0 (c.data.regs regHp) ws) ∧
    c.data.regs regQ = (qEnc I g x).length ∧
    c.data.regs regC = c.data.regs regHp + (packBits w (qEnc I g x)).length ∧
    (qEnc I g x).length ≤ tS x ∧ (packBits w (qEnc I g x)).length ≤ tS x ∧
    0 < hb ∧ hb + stk ≤ c.data.regs regHp ∧ c.data.regs regFp + dst < hb ∧ Fits w (c.data.regs regHp + Y1)
  have hHeadPreQ : ∀ c, FramePre w enc (.cons x ρ') offs hb dst room Y c →
      SerFSPost regQ stk (SerKeepN regQ) (tS x) OutS x (execs (qSeg1S stk (offs.headD 0)) c)
        (gS (execs (qSeg1S stk (offs.headD 0)) c)) →
      PreQ (gS (execs (qSeg1S stk (offs.headD 0)) c)) := by
    intro c hFP hd2
    obtain ⟨ws, ⟨hws, hn⟩, hwsl, hW1, _, hcur, hhp, _, hKp⟩ := hd2
    obtain ⟨-, _, h0, hwin, hbhp, hfit, -⟩ := hFP
    obtain ⟨_, hC1, hHp1, hFp1, _⟩ := qSeg1S_exec stk (offs.headD 0) c
    have hfp : (gS (execs (qSeg1S stk (offs.headD 0)) c)).data.regs regFp = c.data.regs regFp := by
      rw [hKp _ hKeepFp, hFp1]
    have hhp' : (gS (execs (qSeg1S stk (offs.headD 0)) c)).data.regs regHp = c.data.regs regHp + stk := by
      rw [hhp, hHp1]
    have hb_time := S0.bits_le_time x
    rw [hbits x] at hb_time; change (qEnc I g x).length ≤ S0.time x at hb_time
    refine ⟨⟨(gS (execs (qSeg1S stk (offs.headD 0)) c)).data.mem, ws, ⟨hws, hn⟩,
        by rw [hhp', ← hC1]; exact mem_eq_writeWords_self hW1⟩,
      by rw [hn, hbits x], by rw [hcur, hC1, hhp', hws, hbits x],
      by dsimp only [tS]; omega, by unfold qEnc; rw [← hbits x, ← hws]; exact hwsl,
      h0, by rw [hhp']; omega, by rw [hfp]; omega,
      by rw [hhp', show c.data.regs regHp + stk + Y1 = c.data.regs regHp + Y by
        dsimp only [Y]; omega]; exact hfit⟩
  have hGuard := hG p (o + (6 + lS) + 1) hBG
  have hDes := hD p (o + (6 + lS) + 1 + (lG + 4)) hb hBD
  have hHead_spec := det_seq hH1d hSd fun c _ _ _ hc => by
    obtain ⟨hR, _⟩ := framePre_head hc.2; obtain ⟨-, -, -, -, -, hfit, -⟩ := hc.2
    obtain ⟨hX, hC, hHp, _, hM⟩ := qSeg1S_exec stk (offs.headD 0) c
    exact ⟨c.data.regs regHp, hHp, by rw [hX, hM]; exact hR, by rw [hC],
      by rw [hC]; exact fits_mono hfit (by dsimp only [Y, Y1]; omega)⟩
  let oQ := o + (6 + lS); let lK := lG + 4 + lD + 3
  let tQ := tS x + L x + ext + tG (L x) + tD (LAns x) + 8
  -- Shared query-instruction setup from `PreQ c`
  have hQStep : ∀ (c : RAMCfg numRegs) (T : ℕ), c.pc = oQ → PreQ c → c.time + tQ ≤ T →
      ramStepWithin (spec := wireSpec I) w M T p c =
        (liftM ((unifSpec + wireSpec I).query (.inr ⟨g, x⟩)) :
            OracleComp (unifSpec + wireSpec I) ((unifSpec + wireSpec I).Range (.inr ⟨g, x⟩))) >>=
          fun a => if queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a then
            let qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
            pure (if qc.time ≤ T then .next qc else .fault) else pure .fault := by
    intro c T hpc ⟨⟨_, ws, ⟨hws, hn⟩, hm_w⟩, hQ, _, _, hle, _, _, _, hF⟩ hT
    have hwf : wordsFor w (c.data.regs regQ) = ws.length := by rw [hQ, ← packBits_length hw, hws, hbits x]
    have hpreT : c.time + ramInstrPreCost w M (.query regHp regQ regC regT) c.data.regs ≤ T := by
      simp [ramInstrPreCost, hQ, ← packBits_length hw]; dsimp only [tQ] at hT; omega
    have hfitQ : Fits w (c.data.regs regHp + wordsFor w (c.data.regs regQ)) := by
      rw [hQ, ← packBits_length hw]; exact fits_mono hF (by dsimp only [Y1]; omega)
    have hinQ : queryIn (spec := wireSpec I) w c regHp regQ = some (⟨g, x⟩, []) := by
      unfold queryIn; rw [hm_w, unpackWords_writeWords_take _ _ _ hwf, hws, hn, hbits x]
      obtain ⟨_, -, he⟩ := packBits_spec hw (qEnc I g x); rw [he]; simpa using hdec x
    unfold ramStepWithin
    rw [show p[c.pc]? = some (.query regHp regQ regC regT) from hpc ▸ hIQ]
    dsimp only
    rw [ite_eq_left hpreT, ramStep_query w M c regHp regQ regC regT p (hpc ▸ hIQ),
      ite_eq_left hfitQ, hinQ, bind_assoc]
    exact bind_congr fun a => by split_ifs <;> simp_all
  -- Shared post-query facts for any answer `a` with `|aEnc| ≤ L x`
  have hQAns : ∀ (c : RAMCfg numRegs) (T : ℕ) (a : (I.cod g).denote),
      PreQ c → c.time + tQ ≤ T → (aEncI I g x a).length ≤ L x →
      let qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
      queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a ∧ qc.time ≤ T ∧
        AnsBits w regC regT qc (aEncI I g x a) ∧ qc.data.regs regQ = (qEnc I g x).length ∧
        Fits w (qc.data.regs regC + qc.data.regs regQ + ext) ∧
        (A g x a → TailPre w (aEncI I g x a) (qEnc I g x) hb dst (tD (bsf a).length) qc ∧
          Fits w (qc.data.regs regC + (qEnc I g x).length + ext) ∧
          qc.time + (tG (aEncI I g x a).length + 4 + tD (bsf a).length + 3) ≤ T) := by
    intro c T a ⟨_, hQ, hC, hqle, hle, h0, hbhp, hfd, hF⟩ hT hLa
    have hPkA := packBits_length_le hw (aEncI I g x a)
    have hWfA := wordsFor_le_self hw (aEncI I g x a).length
    dsimp only [aEncI, Compile.QueryG.aEnc] at hLa hPkA hWfA
    have hok' : queryOK (spec := wireSpec I) w c regC ⟨g, x⟩ a :=
      ⟨fits_mono hF (by dsimp only [Y1]; omega), fits_mono hF (by rw [hC]; dsimp only [Y1]; omega)⟩
    set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
    have hr : ∀ {r}, r ≠ regT → qc.data.regs r = c.data.regs r := fun h => queryCfg_regs_ne h
    have hqcT : qc.time ≤ T := by
      simp only [qc, queryCfg]; rw [hQ, ← packBits_length hw]; dsimp only [tQ] at hT; omega
    have hAns : AnsBits w regC regT qc (aEncI I g x a) :=
      ⟨queryCfg_regs_outLen, by rw [hr (by decide)]; exact wordsAt_writeWords _ _ _,
       by rw [hr (by decide)]; exact hok'.2⟩
    have hql : qc.data.regs regQ = (qEnc I g x).length := by rw [hr (by decide)]; exact hQ
    have hFext : Fits w (qc.data.regs regC + qc.data.regs regQ + ext) := by
      rw [hr (by decide), hr (by decide), hC, hQ]; exact fits_mono hF (by dsimp only [Y1, tS] at *; omega)
    refine ⟨hok', hqcT, hAns, hql, hFext, fun ha => ?_⟩
    obtain ⟨_, hbsL, _⟩ := hbsf a ha; have hmG_le := hmG hLa; have hmD_le := hmD hbsL
    refine ⟨⟨hAns, hql, by rw [hr (by decide), hr (by decide)]; exact hC,
        h0, by rw [hr (by decide)]; omega, by rw [hr (by decide)]; exact hfd,
        by rw [hr (by decide), hC]; exact fits_mono hF (by dsimp only [Y1, aEncI, Compile.QueryG.aEnc] at *; omega)⟩,
      by rwa [← hql], by
        simp only [qc, queryCfg]; rw [hQ, ← packBits_length hw]
        dsimp only [tQ, aEncI, Compile.QueryG.aEnc] at hT ⊢; omega⟩
  refine ⟨?_, ?_⟩
  · -- Part 1: lift `F` from `queryPrimOKN_stk` via `F' c := guardRun I A (F c)`
    obtain ⟨F, hEq, hJ⟩ := hCompOK (.cons x ρ') hb
    simp only [envHead] at hJ
    rw [show stk + 2 * tS x + L x + ext + tG (L x) + tD (LAns x) + 14 = Y by dsimp only [Y, Y1]; omega] at hJ
    refine ⟨fun c => guardRun I A (F c), fun c => guardRun_idem (F c),
      fun c => by rw [guardRun_idem]; exact hEq c,
      ⟨fun c hpc hc T hT => ?_, fun c hpc hc v c' hv =>
        hJ.post c hpc hc v c' (support_guardRun_subset (F c) hv)⟩⟩
    rw [← guardRun_map_eq, ← hJ.run c hpc hc T hT,
      show lS + lG + lD + 14 = (6 + lS) + (1 + lK) by dsimp only [lK]; omega,
      runIn_sub (spec := wireSpec I) w M p (a := o) (b := o + (6 + lS)) T ⟨le_rfl, by omega⟩ c,
      hHead_spec.run c ⟨hpc, hc.1⟩ T (by dsimp only [Y, Y1] at hT; omega), obind_pure_some]
    set cQ := gS (execs (qSeg1S stk (offs.headD 0)) c)
    obtain ⟨⟨hpcQ, _, _, _, hd2⟩, htmQ⟩ := hHead_spec.post c ⟨hpc, hc.1⟩ cQ (by simp [cQ])
    have hPreQc : PreQ cQ := hHeadPreQ c hc.1 hd2
    have hTQ : cQ.time + tQ ≤ T := by dsimp only [Y, Y1, tQ] at hT ⊢; omega
    rw [runIn_step w M p o (o + ((6 + lS) + (1 + lK))) T cQ (by simp only [InR]; omega)
        (by dsimp only [tQ] at hTQ; omega), hQStep cQ T hpcQ hPreQc hTQ, bind_assoc,
      guardRun_query_inr]
    refine bind_congr fun a => ?_
    by_cases ha : A g x a
    · simp only [ha, ↓reduceIte]
      obtain ⟨hok', hqcT, _, _, _, hTail⟩ := hQAns cQ T a hPreQc hTQ (hL x a ha)
      obtain ⟨hPK, hFext', hTtail⟩ := hTail ha
      set qc := queryCfg (spec := wireSpec I) w cQ regHp regQ regC regT ⟨g, x⟩ a
      have htt : cQ.time < qc.time := by simp [qc, queryCfg]; omega
      simp only [hok', hqcT, ↓reduceIte, pure_bind, runInK, htt]
      obtain ⟨hIn, _, hsp⟩ := hbsf a ha
      obtain ⟨gK, hgK⟩ := queryTailN_at hw g x a ha hGuard.1 hB3 hKD hDes hB4 _ _ _ hIn rfl rfl hsp
      have hpc1 : qc.pc = oQ + 1 := by simp only [qc, queryCfg, oQ, hpcQ]
      have hExit : runIn (spec := wireSpec I) w M p o (o + ((6 + lS) + (1 + lK))) T qc =
          pure (some (gK qc)) := by
        rw [runIn_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lK) T
          ⟨by simp only [oQ]; omega, by simp only [oQ]; omega⟩ qc,
          hgK.run qc ⟨hpc1, hPK, hFext'⟩ T hTtail, obind_pure_some]
        have hpK := hgK.post qc ⟨hpc1, hPK, hFext'⟩ (gK qc) (by simp)
        exact runIn_out w M p o (o + ((6 + lS) + (1 + lK))) T (gK qc) (by simp only [InR] at hpK ⊢; omega)
      rw [hExit, guardRun_pure]
    · simp only [ha, ↓reduceIte]
      split_ifs with hok' hqcT
      · set qc := queryCfg (spec := wireSpec I) w cQ regHp regQ regC regT ⟨g, x⟩ a
        have htt : cQ.time < qc.time := by simp [qc, queryCfg]; omega
        simp only [pure_bind, runInK, htt, ↓reduceIte]
        obtain ⟨_, hQ, hC, _, _, _, _, _, hF⟩ := hPreQc
        obtain ⟨gG, hGB⟩ := hGuard.1 x a (spec := wireSpec I)
        have hGnone : runIn (spec := wireSpec I) w M p (oQ + 1) (oQ + 1 + lG) T qc = pure none :=
          runIn_none_of_block (hGB.congr_f (f' := fun _ => pure none) fun _ _ => by simp [ha])
            le_rfl qc (by simp only [qc, queryCfg, hpcQ])
            ⟨⟨queryCfg_regs_outLen, by rw [hne cQ x a regC (by decide)]; exact wordsAt_writeWords _ _ _,
              by rw [hne cQ x a regC (by decide)]; exact hok'.2⟩,
             by rw [hne cQ x a regQ (by decide)]; exact hQ,
             by rw [hne cQ x a regC (by decide), hne cQ x a regQ (by decide), hC, hQ]
                exact fits_mono hF (by dsimp only [Y1, tS] at *; omega)⟩ T
        rw [runIn_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lG) T
          ⟨by simp only [oQ]; omega, by simp only [oQ, lK]; omega⟩ qc, hGnone, obind_pure_none]
      · simp [runInK]
      · simp [runInK]
  · -- Part 2: `BlockExitsClean P` for `codeQueryNS`
    have hQC : BlockExitsClean (spec := wireSpec I) P w M p oQ (1 + lK) PreQ tQ := by
      intro T c hpc hc hT o_res hm
      rw [runInOrHalt_step w M p oQ (oQ + (1 + lK)) T c (by simp only [InR]; omega)
        (by dsimp only [tQ] at hT; omega), hQStep c T hpc hc hT, bind_assoc] at hm
      obtain ⟨a, hPa, hk⟩ := (mem_supportWhere_query_inr_bind (⟨g, x⟩ : (wireSpec I).Domain)).1 hm
      have hLaP := hLP x a hPa
      obtain ⟨hok', hqcT, hAns, hql, hFext, hTail⟩ := hQAns c T a hc hT hLaP
      set qc := queryCfg (spec := wireSpec I) w c regHp regQ regC regT ⟨g, x⟩ a
      have htt : c.time < qc.time := by simp [qc, queryCfg]; omega
      simp only [hok', hqcT, ↓reduceIte, pure_bind, runInOrHaltK, htt] at hk
      have hpc1 : qc.pc = oQ + 1 := by simp [qc, queryCfg, hpc]
      obtain ⟨_, hQ, _, _, hle, _, _, _, _⟩ := hc
      have hPkA := packBits_length_le hw (aEncI I g x a)
      by_cases ha : A g x a
      · obtain ⟨hPK, hFext', hqc_tail_T⟩ := hTail ha
        obtain ⟨hIn, hbsL, hsp⟩ := hbsf a ha
        obtain ⟨gK, hgK⟩ := queryTailN_at hw g x a ha hGuard.1 hB3 hKD hDes hB4 _ _ _ hIn rfl rfl hsp
        have hmG_le := hmG hLaP; have hmD_le := hmD hbsL
        exact cleanAt_sub_out ⟨by omega, by omega⟩ (by omega)
          (by simp only [qc, queryCfg]; rw [hQ, ← packBits_length hw]
              dsimp only [tQ, aEncI, Compile.QueryG.aEnc] at hLaP hPkA hmG_le ⊢
              omega)
          ((blockExitsClean_of_det (P := P) hgK fun _ _ h => h) T qc hpc1 ⟨hPK, hFext'⟩ hqc_tail_T)
          o_res hk
      · have hmG_le := hmG hLaP
        have hqc_g_T : qc.time + tG (aEncI I g x a).length ≤ T := by
          simp only [qc, queryCfg]; rw [hQ, ← packBits_length hw]
          dsimp only [tQ, aEncI, Compile.QueryG.aEnc] at hT hLaP hPkA hmG_le ⊢; omega
        rw [runInOrHalt_sub (spec := wireSpec I) w M p (a := oQ + 1) (b := oQ + 1 + lG) T
          ⟨by omega, by dsimp only [lK]; omega⟩ qc] at hk
        obtain ⟨r₁, hr₁, hcont⟩ := (mem_supportWhere_bind P).1 hk
        obtain ⟨hCl, hNoInl⟩ :=
          (hGuard.2 x a hPa).2 ha T qc hpc1 hAns hql (hAns.1 ▸ hok'.1) hFext hqc_g_T r₁ hr₁
        rcases r₁ with _ | (c₁ | ⟨_, _⟩)
        · exact False.elim hCl
        · exact absurd rfl (hNoInl c₁)
        · dsimp only [Option.elimM] at hcont
          rw [supportWhere_pure, Set.mem_singleton_iff] at hcont; exact hcont ▸ hCl
    let PreAll : RAMCfg numRegs → Prop := fun c =>
      FramePre w enc (.cons x ρ') offs hb dst room Y c ∧
        compFitsW w enc A (Comp.query g (.var .zero) : Comp O I (_ :: _) _) (.cons x ρ')
    have hAll := blockExitsClean_seq (PreA := PreAll) hHead_spec
      ((blockExitsClean_of_det (P := P) hHead_spec fun _ _ h => h).mono (fun _ _ hc => hc.1) le_rfl)
      hQC (fun _ _ hc => hc.1)
      fun c c₂ _ ⟨hFP, _⟩ _ _ ⟨_, e2, _, hd2⟩ => by subst e2; exact hHeadPreQ c hFP hd2
    rw [show lS + lG + lD + 14 = (6 + lS) + (1 + lK) by dsimp only [lK]; omega]
    exact hAll.mono (fun _ _ h => h) (by dsimp only [Y, Y1, tQ]; omega)

end QueryClean
end CompilerClean

section CompKindQueryClean

private theorem self_le_ndesTD {S : Sig} {t : Ty S} (L : Lay t) (w m : ℕ) : m ≤ ndesTD L w m := by
  unfold ndesTD
  have : 1 * (m + 1) ≤ (layK L + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (Nat.succ_pos _)
  omega

theorem e2eOp_layEnc_kindWire {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩))).denote) :
    layEnc (aEnc ℓ Pt) (sLay ℓ Pt ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩)))
      (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) y =
    kindWireAnsEnc S ℓ Pt ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)
      ((compKindBij S ℓ Pt MP w hw).ansFwd (.inl (.inl ⟨o, ho⟩)) x y) := by
  rcases o with (_ | (_ | _)) | ((⟨⟩ | ⟨⟩) | os | (osp | op))
  · exact Bool.noConfusion ho
  · exact sessCodLay_layEnc (.curve .decEncCheck) y
  · exact sessCodLay_layEnc (.curve .checkRatchetKeyOnCurve) y
  · exact sessCodLay_layEnc .ptEnc y
  · exact sessCodLay_layEnc .ptDec y
  · exact sessCodLay_layEnc (.sym os) y
  · exact sessCodLay_layEnc (.spqr osp) y
  · exact pqxdhOp_layEnc ℓ Pt op x y

theorem e2eOpRawExt_dyn {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdyn : isDynAnsE2EOp o = true) (n : ℕ) :
    e2eOpRawExt ℓ o n = n + (18 * ℓ + 2 ^ 18) := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (_ | _)) <;> try exact Bool.noConfusion hdyn
  cases os <;> first | exact Bool.noConfusion hdyn | (dsimp only [e2eOpRawExt]; omega)

theorem e2eOpRawExt_stat {ℓ : ℕ} {Pt : Type} {MP : ModelPrimArgs ℓ Pt}
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (hdynF : isDynAnsE2EOp o = false) (n : ℕ) :
    e2eOpRawExt ℓ o n = e2eOpRawExt ℓ o 0 := by
  rcases o with (_ | (_ | _)) | ((_ | _) | os | (osp | op)) <;> try rfl
  · cases os <;> first | exact Bool.noConfusion hdynF | rfl
  · cases osp <;> rfl

private theorem compKind_sigma_len_le {S : Setup} {ℓ w : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w) (g : (compKindIface S ℓ Pt MP w hw).Tag)
    (x : ((compKindIface S ℓ Pt MP w hw).dom g).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod g).denote) {cap : ℕ}
    (h : (kindWireAnsEnc S ℓ Pt ((compKindBij S ℓ Pt MP w hw).toQ g x)
      ((compKindBij S ℓ Pt MP w hw).ansFwd g x y)).length ≤ cap) :
    (BitCodec.encode (⟨⟨g, x⟩, y⟩ :
      Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote),
        (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length ≤
    (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ g x)).length + cap := by
  rw [compKindBij_sigma_split S ℓ Pt MP w hw g x y, List.length_append]
  exact Nat.add_le_add_left h _

theorem e2eOp_sigma_len_le {S : Setup} {ℓ w capRaw : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (o : (atomicE2EOps ℓ (Pt := Pt) MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op)
    (ho : (modelRawTbl ℓ Pt (keyIndSpec S) MP o).isSome = true) (hnh : isNonHmacE2EOp o = true)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inl ⟨o, ho⟩))).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inl ⟨o, ho⟩))).denote)
    (hR : compKindRawShortAns S ℓ Pt MP w hw capRaw (.inl (.inl ⟨o, ho⟩)) x y) :
    (BitCodec.encode (⟨⟨.inl (.inl ⟨o, ho⟩), x⟩, y⟩ :
      Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote),
        (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length ≤
    (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)).length +
      e2eOpRawExt ℓ o (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inl ⟨o, ho⟩)) x)).length := by
  dsimp only [compKindRawShortAns] at hR
  exact compKind_sigma_len_le MP hw _ x y ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 (hR hnh))

theorem keyInd_sigma_len_le {S : Setup} {ℓ w capRaw : ℕ} {Pt : Type} [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw : 0 < w)
    (x : ((compKindIface S ℓ Pt MP w hw).dom (.inl (.inr (.inr .keyInd)))).denote)
    (y : ((compKindIface S ℓ Pt MP w hw).cod (.inl (.inr (.inr .keyInd)))).denote)
    (hR : compKindRawShortAns S ℓ Pt MP w hw capRaw (.inl (.inr (.inr .keyInd))) x y) :
    (BitCodec.encode (⟨⟨.inl (.inr (.inr .keyInd)), x⟩, y⟩ :
      Σ q : (Σ g' : (compKindIface S ℓ Pt MP w hw).Tag,
        ((compKindIface S ℓ Pt MP w hw).dom g').denote),
        (wireSpec (compKindIface S ℓ Pt MP w hw)).Range q)).length ≤
    (BitCodec.encode ((compKindBij S ℓ Pt MP w hw).toQ (.inl (.inr (.inr .keyInd))) x)).length +
      capRaw := by
  dsimp only [compKindRawShortAns] at hR
  exact compKind_sigma_len_le MP hw _ x y ((shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hR)

/-- Parametric **`QueryCodeCleanOn` under `compKindWireShortAns`**. -/
theorem compKindQueryCode_cleanOn_wire_gen {S : Setup} {ℓ w B capGuard capRaw extraKi : ℕ}
    {Pt : Type} [BitCodec Pt] [Inhabited Pt] {O : Ops (atomicSig ℓ Pt)}
    {M : RAMMacros} {MP : ModelPrimArgs ℓ Pt} {hw : 0 < w}
    (hLaw : LawfulBitCodec Pt) (hPt : ∀ p : Pt, (BitCodec.encode p).length = ptWidth Pt)
    (hw4 : 4 ≤ w) (hCapLe : capGuard ≤ capRaw)
    (hPA_raw : ∀ g x y, e2eActiveTag g → compKindWireShortAns S ℓ Pt MP w hw ⟨g, x⟩ y →
      compKindRawShortAns S ℓ Pt MP w hw capRaw g x y)
    (qc : QueryCode (compKindIface S ℓ Pt MP w hw))
    (hgQ : qc.gQ = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).gQ)
    (hlQ : qc.lQ = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).lQ)
    (hrQ : qc.rQ = (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).rQ)
    (hXQ_op : ∀ o ho x,
      (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).XQ (.inl (.inl ⟨o, ho⟩)) x ≤
        qc.XQ (.inl (.inl ⟨o, ho⟩)) x)
    (hXQ_ki : ∀ x,
      (compKindQueryCode S ℓ Pt MP w hw hw4 capGuard).XQ (.inl (.inr (.inr .keyInd))) x + extraKi ≤
        qc.XQ (.inl (.inr (.inr .keyInd))) x)
    (hExtraKi : 2 * capRaw ≤ 2 * capGuard + extraKi) :
    QueryCodeCleanOn (O := O) (compKindWireShortAns S ℓ Pt MP w hw) w M (aEnc ℓ Pt)
      (compKindAnsPred S ℓ Pt MP w hw capGuard) B e2eActiveTag qc := by
  let P := compKindWireShortAns S ℓ Pt MP w hw
  let KI := compKindIface S ℓ Pt MP w hw; let Bij := compKindBij S ℓ Pt MP w hw
  have hDomLaw : @LawfulBitCodec (Σ g : KI.Tag, (KI.dom g).denote) (instBitCodecCompKindDom S ℓ Pt MP w hw) :=
    lawful_wireBij_domCodec Bij (lawful_kindWire_domain S ℓ Pt hLaw)
  have hSplit (g0 : KI.Tag) (x : (KI.dom g0).denote) (y : (KI.cod g0).denote) :
      (BitCodec.encode (⟨⟨g0, x⟩, y⟩ : Σ q : (Σ g' : KI.Tag, (KI.dom g').denote), (wireSpec KI).Range q)).length =
      (BitCodec.encode (⟨g0, x⟩ : Σ g' : KI.Tag, (KI.dom g').denote)).length +
        (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length := by
    rw [compKindBij_sigma_split S ℓ Pt MP w hw g0 x y, List.length_append]
  intro g hg
  refine PrimOKCClean.mono_time ?_ (fun _ => Nat.le_add_left _ (B * KI.qCost g))
  rcases g with (⟨o, ho⟩ | (s | gK)) | _
  · have hnh : isNonHmacE2EOp o = true := hg
    let S0 := e2eOpSer MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw) w o ho hnh
    let g0 : KI.Tag := .inl (.inl ⟨o, ho⟩); let gCap := e2eOpGuardCap ℓ o
    have hbits := e2eOpSer_bits MP (e2eKeyIndTargetIfaceR S ℓ Pt w hw) (e2eKeyIndWireBijR S ℓ Pt w hw) w o ho hnh
    have hlay := e2eOp_layEnc_kindWire MP hw o ho
    have hLP_fn := e2eOp_sigma_len_le (capRaw := capRaw) MP hw o ho hnh
    have hG_iff : ∀ x y, compKindAnsPred S ℓ Pt MP w hw capGuard g0 x y ↔
        (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length ≤ gCap := fun x y => by
      dsimp only [compKindAnsPred, g0, gCap]; rw [shortAnsAt_kindWire_iff]
      exact ⟨fun h => h hnh, fun h _ => h⟩
    refine PrimOKCClean.mono_time ?_ (hXQ_op o ho)
    rw [congrFun hgQ g0, congrFun hlQ g0, congrFun hrQ g0]
    by_cases hpow : isPow8E2EOp o = true
    · obtain rfl := (isPow8E2EOp_eq_iff o).1 hpow
      have hpowT : isPow8E2EOp (ℓ := ℓ) (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
          (decT := MP.sp.decT) (encT := MP.sp.encT) (.inr (.inr (.inr (.inr .pow8)))) = true := rfl
      simp only [compKindQueryCode, g0, hnh, ↓reduceDIte, hpowT, ↓reduceIte, e2eOpRawExt, e2eOpGuardCap]
      exact queryPrimOKN_stk_clean (O := O) P (ext := 2 ^ 17) (KeepD := (· = regFp)) hw g0 S0.2
        (zeroLenGuardBlk_length (2 ^ 17)) (wordBaseDesCode_length w)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + 2 ^ 17)
        (LAns := fun _ => 2 ^ 17) (tG := fun _ => 5) (tD := wordBaseTD w)
        rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardClean_any P hw g0 _ hG_iff (hSplit g0) le_rfl hblk)
        (fun p off hb hblk => wordBase_desFOKN_cap17 hw (aEnc ℓ Pt) (.pbytes 32) M p off hb hblk)
        (fun x y hA => let h := (hG_iff x y).1 hA; ⟨_, ⟨(hlay x y).symm.trans (sLay_layEnc _ _ y), h⟩,
          h, compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
        (fun x y hA => hLP_fn x y (compKindRawShortAns_of_ansPred (cap := capGuard) MP hw g0 x y hA))
        (fun x y hP => hLP_fn x y (hPA_raw g0 x y hg hP)) (fun _ _ _ => le_rfl) (wordBaseTD_mono w)
    · have hpowF : isPow8E2EOp o = false := Bool.eq_false_iff.2 hpow
      obtain ⟨ext0, hCapLe', hExtLe⟩ : ∃ ext0, gCap ≤ ext0 ∧
          ∀ x, e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length + ext0 ≤
            2 * e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length := by
        by_cases hdyn : isDynAnsE2EOp o = true
        · refine ⟨18 * ℓ + 2 ^ 18, ?_, fun x => ?_⟩
          · have := e2eOpRawExt_dyn (MP := MP) o hdyn 0
            have := e2eOpGuardCap_le_rawExt ℓ o 0; dsimp only [gCap]; omega
          · have := e2eOpRawExt_dyn (MP := MP) o hdyn (BitCodec.encode (Bij.toQ g0 x)).length; omega
        · exact ⟨e2eOpRawExt ℓ o 0, e2eOpGuardCap_le_rawExt ℓ o 0, fun x => by
            rw [e2eOpRawExt_stat (MP := MP) o (Bool.eq_false_iff.2 hdyn)]; omega⟩
      simp only [compKindQueryCode, g0, hnh, ↓reduceDIte, hpowF, Bool.false_eq_true, ↓reduceIte]
      refine PrimOKCClean.mono_time
        (queryPrimOKN_stk_clean (O := O) P (ext := ext0) (KeepD := (· = regFp)) hw g0 S0.2
          (zeroLenGuardBlk_length gCap) (sLayKDesCode_length ℓ (ptWidth Pt) w Pt hw _ _)
          (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length +
            e2eOpRawExt ℓ o (BitCodec.encode (Bij.toQ g0 x)).length)
          (LAns := fun _ => gCap) (tG := fun _ => 5)
          (tD := ndesTD (sLay ℓ Pt _ (adm_noTbl _ (e2eOpCod_adm MP _ o ho))) w)
          rfl hbits (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
          (fun p off hblk => zeroLenGuardClean_any P hw g0 _ hG_iff (hSplit g0) hCapLe' hblk)
          (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
            (sLayK_desFOKN_of_fits hw hPt (KI.cod g0)
              (e2eOpCod_adm MP _ o ho) (e2eOpCod_noNatTag MP _ o ho) M p off hb hblk))
          (fun x y hA => ⟨_, (hlay x y).symm, (hG_iff x y).1 hA,
            compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
          (fun x y hA => hLP_fn x y (compKindRawShortAns_of_ansPred (cap := capGuard) MP hw g0 x y hA))
          (fun x y hP => hLP_fn x y (hPA_raw g0 x y hg hP)) (fun _ _ _ => le_rfl) (ndesTD_mono _ w))
        fun x => by have := hExtLe x; dsimp only [Bij, g0, gCap, S0] at this ⊢; omega
  · nomatch s
  · cases gK
    let S0 := NSerS.ofNSerI (keyIndChalSer (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true])
    let g0 : KI.Tag := .inl (.inr (.inr .keyInd))
    refine PrimOKCClean.mono_time ?_ hXQ_ki
    rw [congrFun hgQ g0, congrFun hlQ g0, congrFun hrQ g0]; simp only [compKindQueryCode, g0]
    have hL_fn := keyInd_sigma_len_le (S := S) (capRaw := capRaw) MP hw
    refine PrimOKCClean.mono_time
      (queryPrimOKN_stk_clean (O := O) P (ext := capRaw) (KeepD := (· = regFp)) hw g0 S0
        (zeroLenGuardBlk_length capGuard) (keyIndRespDesCode_length ℓ w Pt hw4)
        (L := fun x => (BitCodec.encode (Bij.toQ g0 x)).length + capRaw)
        (LAns := fun _ => capGuard) (tG := fun _ => 5) (tD := ndesTD (keyIndRespLay ℓ Pt) w)
        rfl (fun x => keyIndChalSer_bits (ℓ := ℓ) (Pt := Pt) S w regQ_ge13 [true] x)
        (fun x => by simpa using hDomLaw ⟨g0, x⟩ [])
        (fun p off hblk => zeroLenGuardClean_any P hw g0
          (fun x y => (kindWireAnsEnc S ℓ Pt (Bij.toQ g0 x) (Bij.ansFwd g0 x y)).length)
          (fun x y => by dsimp only [compKindAnsPred, g0]; rw [shortAnsAt_kindWire_iff])
          (hSplit g0) hCapLe hblk)
        (fun p off hb hblk => desFOKN_drop_fits (self_le_ndesTD _ w)
          (keyIndResp_desFOKN hw4 M p off hb hblk))
        (fun x y hA => by
          dsimp only [compKindAnsPred, g0] at hA
          exact ⟨BitCodec.encode (keyIndRdec y), rfl, (shortAnsAt_kindWire_iff S ℓ Pt _ _ _).1 hA,
            compKindBij_sigma_split S ℓ Pt MP w hw g0 x y⟩)
        (fun x y hA => by
          dsimp only [compKindAnsPred, g0] at hA
          exact hL_fn x y (by dsimp only [compKindRawShortAns, g0]; exact shortAnsAt_mono hA hCapLe))
        (fun x y hP => hL_fn x y (hPA_raw g0 x y hg hP)) (fun _ _ _ => le_rfl) (ndesTD_mono _ w))
      fun x => by dsimp only [Bij, g0, S0]; omega
  · exact hg.elim

end CompKindQueryClean

/-! ## §4. Phase-Level `WCost` & `RAMPhaseHaltsAt` (`outBits ≠ [] → ...`) Without `hPA` -/

section PhaseBridge

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

private theorem phaseProg_halt_at (pc : PhaseCode) (body : List (RAMInstr numRegs)) {lB : ℕ}
    (hlen : body.length = lB) :
    (phaseProg pc body)[pc.pre.length + lB + pc.suf.length]? = some (.halt pc.ptr pc.len) := by
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0 by omega]

private theorem phase_body_post {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Ans : AnsPred I} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t}
    {p : RAMProgram numRegs} {o lB hb : ℕ} {offs : Slots} {dst room T : ℕ} {time : Env Γ → ℕ}
    {ρ : Env Γ} {c₁ c₂ : RAMCfg numRegs}
    {F : RAMCfg numRegs → OracleComp (unifSpec + wireSpec I) (Option (t.denote × RAMCfg numRegs))}
    (hJ : JSpec (spec := wireSpec I) w M p o lB
      (fun c => FramePre w enc ρ offs hb dst room (time ρ) c ∧ compFitsW w enc Ans cm ρ)
      (fun c v c' => FrameDiscipline w enc t hb dst room (time ρ) c v c' ∧
        v ∈ gsupp I Ans (wireEval cm ρ)) (time ρ) F)
    (hpc₁ : c₁.pc = o) (hpre : FramePre w enc ρ offs hb dst room (time ρ) c₁)
    (hfits : compFitsW w enc Ans cm ρ) (hT : c₁.time + time ρ ≤ T)
    (hc₂ : some c₂ ∈ support (runIn (spec := wireSpec I) w M p o (o + lB) T c₁)) :
    ∃ v, c₂.pc = o + lB ∧ c₂.time ≤ c₁.time + time ρ ∧
      FrameDiscipline w enc t hb dst room (time ρ) c₁ v c₂ ∧ v ∈ gsupp I Ans (wireEval cm ρ) := by
  rw [hJ.run c₁ hpc₁ ⟨hpre, hfits⟩ T hT, support_map] at hc₂
  obtain ⟨_ | ⟨v, c₂'⟩, ho', he⟩ := hc₂
  · cases he
  · have hcc : c₂' = c₂ := Option.some.inj he; subst c₂'
    exact ⟨v, hJ.post c₁ hpc₁ ⟨hpre, hfits⟩ v c₂ ho'⟩

/-- **Phase `WCost` without `hPA`** from `DesSerOKG` + `GenOKCFClean`. -/
theorem phase_clean_wCost
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F_time ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel)
    (hfits : compFitsW w enc Ans cm ρ)
    {Q_dom : ∀ g : I.Tag, (I.dom g).denote → Prop} {wt : I.Tag → ℕ} {B : ℕ}
    (hGQ : GuardedQueriesWithin I Ans Q_dom wt B (wireEval cm ρ)) :
    WCost P (fun q => wt q.1)
      (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
        fuel snap bs) B := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)
  have htm : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  obtain ⟨F, hAG, hEqA, hJ⟩ := hok.1 ρ hb
  have hhalt := phaseProg_halt_at pc (g pc.offs pc.dst pc.pre.length) (hl _ _ _)
  have hc0_pc : c0.pc = 0 := ramLoad_pc hload; have hc0_t : c0.time = 0 := ramLoad_time hload
  have hpP := hP.post c0 ⟨hc0_pc, rfl⟩ (gP c0) (by simp)
  have hgP_pc : (gP c0).pc = pc.pre.length := by have := hpP.1.1; omega
  have hgP_t : (gP c0).time ≤ tP := by omega
  have hpre_tm : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    FramePre.mono_head hpre htm
  have hW_F : WCost P (fun q => wt q.1) (F (gP c0)) B := by
    rw [← hAG (gP c0), ← wCost_map_iff (Option.map Prod.fst), hEqA (gP c0)]
    exact wireQueriesWithin_imp_wCost P _ B hGQ
  have hRunBody := hJ.run (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ fuel (by omega)
  have hP0_run : runIn (spec := wireSpec I) w M Pprog 0 pc.pre.length fuel c0 = pure (some (gP c0)) := by
    simpa [Nat.zero_add] using hP.run c0 ⟨hc0_pc, rfl⟩ fuel (by omega)
  unfold ramRunPhase; rw [hload]
  refine (Nat.zero_add B ▸ wCost_ramRunWithin_of_runIn_add P (fun q => wt q.1) w M Pprog
    0 pc.pre.length fuel fuel c0 0 B (by rw [hP0_run]; exact wCost_pure _ 0) fun c₁ hc₁ F' => ?_)
  have hc₁_raw := supportWhere_subset_support P _ hc₁
  rw [hP0_run, support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_raw; subst hc₁_raw
  refine wCost_ramRunWithin_of_runIn P (fun q => wt q.1) w M Pprog pc.pre.length
    (pc.pre.length + lB) fuel F' (gP c0) B (by rw [hRunBody, wCost_map_iff]; exact hW_F) fun c₂ hc₂ F'' => ?_
  obtain ⟨v, hpc₂, htm₂, hd, hv⟩ :=
    phase_body_post hJ hgP_pc hpre_tm hfits (by omega) (supportWhere_subset_support P _ hc₂)
  obtain ⟨hPreS, hFitH, hWordsH, -⟩ := hsuf (time ρ) htm v c₂ hpc₂ hd hv
  refine wCost_ramRunWithin_of_runIn P (fun q => wt q.1) w M Pprog (pc.pre.length + lB)
    (pc.pre.length + lB + pc.suf.length) fuel F'' c₂ 0
    (by rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega)]; exact wCost_pure _ 0) fun c₃ hc₃ F''' => ?_
  have hc₃_raw := supportWhere_subset_support P _ hc₃
  rw [hS.run c₂ ⟨hpc₂, hPreS⟩ fuel (by omega), support_pure, Set.mem_singleton_iff,
    Option.some.injEq] at hc₃_raw; subst hc₃_raw
  have hpS := hS.post c₂ ⟨hpc₂, hPreS⟩ (gS c₂) (by simp)
  cases F''' with
  | zero => rw [ramRunWithin_zero]; exact wCost_pure none 0
  | succ F'''' =>
    rw [ramRunWithin_halt w M Pprog fuel (gS c₂) pc.ptr pc.len
      (by rw [hpS.1.1]; exact hhalt) hFitH (by omega) F'''']
    exact wCost_pure _ 0

/-- **Core wire-level halting without `hPA`** from `DesSerOKG` + `GenOKCFClean`. -/
theorem phase_clean_haltsAt_core
    (P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F_time ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel)
    (hfits : compFitsW w enc Ans cm ρ) :
    ∀ o ∈ supportWhere P
        (ramRunPhase (spec := wireSpec I) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
          fuel snap bs),
      ∃ out c_end, o = some (out, c_end) ∧ c_end.time ≤ fuel ∧ c_end.queries ≤ fuel ∧
        (out ≠ [] → ∃ v ∈ gsupp I Ans (wireEval cm ρ),
          Rel (out, ⟨c_end.data, c_end.touched⟩) (m v)) := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  have hok := ok Pprog pc.offs pc.dst pc.room pc.pre.length hreq (blockAt_append _ _ _)
  have htm : time ρ ≤ tB := (htb ρ).trans htB
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  obtain ⟨F, _, _, hJ⟩ := hok.1 ρ hb
  have hhalt := phaseProg_halt_at pc (g pc.offs pc.dst pc.pre.length) (hl _ _ _)
  have hc0_pc : c0.pc = 0 := ramLoad_pc hload; have hc0_t : c0.time = 0 := ramLoad_time hload
  have hpP := hP.post c0 ⟨hc0_pc, rfl⟩ (gP c0) (by simp)
  have hgP_pc : (gP c0).pc = pc.pre.length := by have := hpP.1.1; omega
  have hgP_t : (gP c0).time ≤ tP := by omega
  have hpre_tm : FramePre w enc ρ pc.offs hb pc.dst pc.room (time ρ) (gP c0) :=
    FramePre.mono_head hpre htm
  let T_body := (gP c0).time + time ρ
  have hCleanBody := (hok.2 ρ hb) T_body (gP c0) hgP_pc ⟨hpre_tm, hfits⟩ le_rfl
  let tailModel : HaltOrExit numRegs →
      OracleComp (unifSpec + wireSpec I) (Option (List Bool × RAMCfg numRegs)) := fun res =>
    match res with
    | .inl c₂ => pure (some (haltOut w pc.ptr pc.len (gS c₂), haltCfg w pc.ptr pc.len (gS c₂)))
    | .inr oc => pure (some oc)
  have hBodyInl : ∀ c₂, some (.inl c₂) ∈ supportWhere P
      (runInOrHalt (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB) T_body (gP c0)) →
      ∃ v, c₂.pc = pc.pre.length + lB ∧ c₂.time ≤ (gP c0).time + time ρ ∧
        v ∈ gsupp I Ans (wireEval cm ρ) ∧
        (PreS c₂ ∧ Fits w ((gS c₂).data.regs pc.ptr + wordsFor w ((gS c₂).data.regs pc.len)) ∧
          wordsFor w ((gS c₂).data.regs pc.len) ≤ hw ∧
          Rel (haltOut w pc.ptr pc.len (gS c₂), ⟨(haltCfg w pc.ptr pc.len (gS c₂)).data,
            (haltCfg w pc.ptr pc.len (gS c₂)).touched⟩) (m v)) := by
    intro c₂ hc₂
    obtain ⟨v, hpc₂, htm₂, hd, hv⟩ := phase_body_post hJ hgP_pc hpre_tm hfits le_rfl
      (supportWhere_subset_support P _ ((mem_supportWhere_runInOrHalt_inl_iff P w M Pprog
        pc.pre.length (pc.pre.length + lB) T_body (gP c0) c₂).1 hc₂))
    exact ⟨v, hpc₂, htm₂, hv, hsuf (time ρ) htm v c₂ hpc₂ hd hv⟩
  have hBodySim : ∀ F₁, time ρ + tS + 1 ≤ F₁ →
      simulateQ (implWhere P) (id <$> ramRunWithin (spec := wireSpec I) w M Pprog fuel F₁ (gP c0)) =
      simulateQ (implWhere P)
        (obind (runInOrHalt w M Pprog pc.pre.length (pc.pre.length + lB) T_body (gP c0)) tailModel) :=
    fun F₁ hF₁ => (ramRunWithin_runInOrHalt_sim (implWhere P) w M Pprog pc.pre.length
      (pc.pre.length + lB) T_body fuel (tS + 1) (by dsimp only [T_body]; omega) id
      (fun c₂ => pure (some (haltOut w pc.ptr pc.len (gS c₂), haltCfg w pc.ptr pc.len (gS c₂))))
      (gP c0) F₁ (by dsimp only [T_body]; omega)
      (by rw [← supportWhere_eq_support_simulateQ]; exact fun hn => hCleanBody none hn)
      fun c₂ hc₂ F₂ hF₂ => by
        rw [← supportWhere_eq_support_simulateQ] at hc₂
        obtain ⟨_, hpc₂, htm₂, _, hPreS, hFitH, hWordsH, -⟩ := hBodyInl c₂ hc₂
        simpa [obind] using codeSpec_ramRunWithin_eq_sim (implWhere P) hS (c := c₂) ⟨hpc₂, hPreS⟩
          (by simp) id (fun c₃ => pure (some (haltOut w pc.ptr pc.len c₃, haltCfg w pc.ptr pc.len c₃)))
          fuel 1 (by omega) (fun c₃ hc₃ F₃ hF₃ => by
            have hc₃_raw := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hc₃
            simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₃_raw; subst hc₃_raw
            have hpS := hS.post c₂ ⟨hpc₂, hPreS⟩ (gS c₂) (by simp)
            obtain ⟨F₃', rfl⟩ : ∃ F₃', F₃ = F₃' + 1 := ⟨F₃ - 1, by omega⟩
            rw [ramRunWithin_halt w M Pprog fuel (gS c₂) pc.ptr pc.len
              (by rw [hpS.1.1]; exact hhalt) hFitH (by omega) F₃']
            simp [haltOut, haltCfg]) F₂ (by omega)).trans
      (congrArg _ (obind_congr _ fun res _ => by cases res <;> rfl))
  have hPhaseSim : simulateQ (implWhere P) (ramRunPhase (spec := wireSpec I) w M Pprog fuel snap bs) =
      simulateQ (implWhere P)
        (obind (runInOrHalt w M Pprog pc.pre.length (pc.pre.length + lB) T_body (gP c0)) tailModel) := by
    have hrun : ramRunPhase (spec := wireSpec I) w M Pprog fuel snap bs =
        id <$> ramRunWithin w M Pprog fuel fuel c0 := by unfold ramRunPhase; rw [hload]; simp
    have hPreSim := codeSpec_ramRunWithin_eq_sim (implWhere P) hP (c := c0) ⟨hc0_pc, rfl⟩ (by simp) id
      (fun _ => obind (runInOrHalt w M Pprog pc.pre.length (pc.pre.length + lB) T_body (gP c0)) tailModel)
      fuel (time ρ + tS + 1) (by omega)
      (fun c₁ hc₁ F₁ hF₁ => by
        have hc₁_raw := Computational.Proofs.WordRAM.Compile.PhaseSim.support_simulateQ_subset (implWhere P) _ hc₁
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc₁_raw
        subst hc₁_raw; exact hBodySim F₁ hF₁) fuel (by omega)
    rw [hrun, hPreSim]; simp [obind]
  intro o ho
  have ho_raw : o ∈ supportWhere P
      (obind (runInOrHalt (spec := wireSpec I) w M Pprog pc.pre.length (pc.pre.length + lB)
        T_body (gP c0)) tailModel) := by
    rw [supportWhere_eq_support_simulateQ] at ho ⊢; rwa [← hPhaseSim]
  obtain ⟨r₁, hr₁, htail⟩ := (mem_supportWhere_bind P).1 ho_raw
  have hcl := hCleanBody r₁ hr₁
  rcases r₁ with _ | (c₂ | ⟨out_e, c_e⟩)
  · exact False.elim hcl
  · dsimp only [Option.elimM, tailModel] at htail
    rw [supportWhere_pure, Set.mem_singleton_iff] at htail; subst htail
    obtain ⟨ht_le, hq_le⟩ := ramRunPhase_time_and_queries_le M Pprog fuel snap bs (supportWhere_subset_support P _ ho)
    obtain ⟨v, -, -, hv, -, -, -, hRel⟩ := hBodyInl c₂ hr₁
    exact ⟨_, _, rfl, ht_le, hq_le, fun _ => ⟨v, hv, hRel⟩⟩
  · dsimp only [Option.elimM, tailModel] at htail
    rw [supportWhere_pure, Set.mem_singleton_iff] at htail; subst htail
    obtain ⟨ht_le, hq_le⟩ := ramRunPhase_time_and_queries_le M Pprog fuel snap bs (supportWhere_subset_support P _ ho)
    exact ⟨out_e, c_e, rfl, ht_le, hq_le, fun hne => absurd hcl hne⟩

/-- **`WireIso` transport of `phase_clean_haltsAt_core` into `RAMPhaseHaltsAt` on `W`**. -/
theorem ramPhaseHaltsAt_of_clean_wireIso {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (e : WireIso (wireSpec I) W) (ansW : W.Domain → ℕ)
    {P : ∀ q : (wireSpec I).Domain, (wireSpec I).Range q → Prop}
    (hP : ∀ q a, ShortAnsAt (wireSpec I) (ansW ∘ e.toQ) q a → P q a)
    {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {Ans : AnsPred I}
    {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req tB : ℕ} {F_time : Env Γ → ℕ}
    (hg : GenOKCFClean P w M enc Ans g lB req F_time cm)
    (pc : PhaseCode) (hreq : req ≤ pc.room) (fuel S_R : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (htB : F_time ρ ≤ tB) (hfuel : pc.tPre + tB + pc.tSuf + 1 ≤ fuel)
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (hds : DesSerOKG I w M enc Ans pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB
      snap bs cm ρ m Rel)
    (hfits : compFitsW w enc Ans cm ρ)
    (hTchW : ∀ {out : List Bool} {c_end : RAMCfg numRegs},
      some (out, c_end) ∈ supportWhere (ShortAnsAt W ansW)
        (ramRunPhase (spec := W) w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
          fuel snap bs) →
      ∀ a ∈ c_end.touched, a < S_R)
    {post : List Bool → RAMSnapshot numRegs → Prop}
    (hPost : ∀ out snap' v, v ∈ gsupp I Ans (wireEval cm ρ) → Rel (out, snap') (m v) →
      post out snap') :
    RAMPhaseHaltsAt W w M (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      fuel fuel S_R ansW (fun out snap' => out ≠ [] → post out snap') snap bs := by
  let Pprog := phaseProg pc (g pc.offs pc.dst pc.pre.length)
  intro o ho
  rw [supportAnsAt_eq_supportWhere] at ho
  have ho_wire : o ∈ supportWhere P (ramRunPhase (spec := wireSpec I) w M Pprog fuel snap bs) := by
    have ho_tr := ho; rw [ramRunPhase_transport e] at ho_tr
    exact supportWhere_mono hP _ (supportWhere_wireIso_subset e
      (ShortAnsAt (wireSpec I) (ansW ∘ e.toQ)) (ShortAnsAt W ansW)
      (fun q a ha => (shortAnsAt_wireIso_iff e ansW q a).1 ha) _ ho_tr)
  obtain ⟨out, c_end, rfl, ht_le, hq_le, hrel_imp⟩ :=
    phase_clean_haltsAt_core P hg pc hreq fuel snap bs ρ htB hfuel hds hfits o ho_wire
  exact ⟨out, c_end, rfl, ht_le, hq_le, touched_card_le_of_lt (hTchW ho),
    fun hne => let ⟨v, hv, hRel⟩ := hrel_imp hne; hPost out ⟨c_end.data, c_end.touched⟩ v hv hRel⟩

end PhaseBridge

end Computational.Proofs.WordRAM.Form1.Composition.HaltedKindEarlyHalt
