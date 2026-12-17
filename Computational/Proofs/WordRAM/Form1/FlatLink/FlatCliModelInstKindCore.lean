/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Specifications.MainSecurity.RAMAdversaryNative
public import Computational.Specifications.Pqxdh.Game
public import Computational.Specifications.Pqxdh.Security.NativeCodecs
public import Computational.Specifications.Pqxdh.Security.AbstractInSec
public import Computational.Proofs.IntermediateSpecs.Composition.HeadlineRAM
public import Computational.Specifications.Composition.AbstractInSec
public import Computational.Proofs.E2E.Dsl.M4ReductionsIface -- proof-setup: allow-public-import BhTargetAdvPerInstanceBounded appears in kiKindEval_adv_eq
public import Computational.Proofs.WordRAM.Link.NativeRelocCap -- proof-setup: allow-public-import ProgAt, ramExec appear in kiCap5GuardCode_exec
public import Computational.Proofs.WordRAM.Link.NativePhaseReloc -- proof-setup: allow-public-import ShortAnsNonemptyAt, linkRegs, fR appear in public signatures
public import Computational.Proofs.WordRAM.Link.TransducerLink2 -- proof-setup: allow-public-import ProgAllowed appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainLink -- proof-setup: allow-public-import HubCtx appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainExec -- proof-setup: allow-public-import BankGeom, GlobalStateInv, ProgSmallC, rChain, embStage appear in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStep -- proof-setup: allow-public-import IsSavedBelow appears in public signatures
public import Computational.Proofs.WordRAM.Link.BankedChainStages -- proof-setup: allow-public-import AllGameQueriesShortWhere appears in public signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge -- proof-setup: allow-public-import deqOnAnsAt, deqOnAnsPred, bhAnsBudgetTight, ramMPrimWordsAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat -- proof-setup: allow-public-import KindChainWithin, KindObsChain, ramMPrimCountAt appear in public signatures
public import Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker -- proof-setup: allow-public-import bhGoodAns appears in kiKindEval_adv_eq
public import Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore -- proof-setup: allow-public-import KiSavedAbove, KiPrimEnv appear in public signatures
public import Computational.Proofs.WordRAM.Link.RelocCallUnit2 -- proof-setup: allow-public-import relocCallUnit2, relocCallDispPC2, callOff2 appear in KiKindPhaseEnv
import Computational.Proofs.WordRAM.Compile.ReSampDist
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.SessionCodecsLawful
import Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
import Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep
import Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
import ProofLib.Solvers

/-!
# Flat-Link Stage-2 Core: 5-Cap `KeyIndQuery` Guard, `kiFilterTree`, & Semantic Bridge

Reusable Stage-2 (`R_kind` / `haltedKindWideTransducer`) building blocks shared across Model (`j = 0`)
and CLI (`j = 1`): 5-cap guard gadgets (`§1`), semantic filters and observational bridge (`§2`), and
the resumable Stage-2 phase execution engine (`§3`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit AllQueriesFit BitCodec Fits LawfulBitCodec
  OracleRAMTransducer RAMBinOp RAMCfg RAMCond RAMData RAMInstr RAMMacros
  RAMPhaseCanonQueriesWhere RAMPhaseHaltsStepAt RAMProgram RAMSnapshot RAMStep
  ShortAnsAt TransducerWireSpec ansBudgetSum decodeOrDefault eqOnAnsAt
  evalRAMPhase natFieldBits packBits ramCanonQueriesWhere ramInstrBits ramInstrPreCost
  ramLoad ramRunHaltsAt ramStep ramStepWithin restrictAnsAt specAnsAt stepFuel
  supportAnsAt unpackWords wordsFor writeWords)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ KeyIndAdversary KeyIndQuery KeyIndResponse
  Primitives QueryBounded QueryBudget Setup isGameQuery isKeyIndOnlineQuery isKeyIndRecvQuery
  isKeyIndRoQuery isKeyIndSendQuery keyIndSpec)
open Computational.Proofs.WordRAM.Form1.SessionCodecsLawful (lawful_identityKey lawful_party
  lawful_publicKey)
open Computational.Proofs.WordRAM.Link.BankedChainStages (support_restrictAnsAt_ramExec_of_halts)
open _root_.SignalPqxdh.Security.Abstract (keyIndAnsBudget)
open CryptoVerification.E2E (bhKindCounts bhQueryKind)
open CryptoVerification.E2E.Abstract (BhGA MPrimGA ModelPrimBundle mprimAnsBudget simMPrimAdv)
open CryptoVerification.E2E.RAM (BhG bhGame kindWire)
open Computational.Proofs.E2E.Dsl.M4ReductionsIface (BhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS)
open Computational.Proofs.WordRAM.Session.MapsCongr (advCoin)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (RAMPhaseMPrimWordsAt
  bhAnsBudgetTight deqOnAnsAt deqOnAnsAt_stateT_of_deqOnAnsPred deqOnAnsPred
  keyInd1KeyRo_advantage_eq_of_deqOnAnsAt ramMPrimWordsAt restrictAnsPred specAnsPred)
open Computational.Proofs.WordRAM.Form1.FlatLink.LegacyCompat (KindChainWithin KindLoopWithin
  KindObsChain KindObsLoop RAMPhaseMPrimCountAt ramMPrimCountAt)
open Computational.Proofs.WordRAM.Form1.Composition.PrefixSessLinker
  (bhDfltWF bhDfltWF_short_and_wf)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatPrefixBCap
  (advGameBounded_of_bhTargetAdvPerInstanceBounded)
open Computational.Proofs.WordRAM.Form1.Cli.CliHop1Linker (bhGoodAns)
open Computational.Proofs.WordRAM.Form1.FlatLink.FlatKeyIndCore (CoupPureQB4 KiCfg KiLocalPres
  KiOutComp KiParentPres KiPrimEnv KiProg KiReg KiSavedAbove KiSimOut KiStepGameFn
  embStage_fR_val embStage_val isHubSavedReg_of_kiSavedAbove kiFold kiFold_bind
  kiFold_congr_support kiFold_pure kiSavedAbove_mono kiStagePhase_disp_pres kiStagePhase_mkGInv
  kiStagePhase_ret_step kiStage_haltInv kiStage_midMPrim_step kiStage_rawBridge_step kiStage_stepInv
  ki_capReg_ne_sys ki_capReg_not_mem_qRegs ki_capReg_not_mem_retRegs ki_capReg_not_mem_upRegs
  ki_fR_not_mem_qRegs ki_fR_not_mem_retRegs ki_fR_not_mem_upRegs ki_mkGInv_frame
  ki_not_mem_sys_fR ki_ramRunHaltsAt_mono ki_ramRunHaltsAt_out_fits ki_regHubCaller_val
  ki_savedAbove_ne_ctrl ki_savedAbove_ne_hubCaller ki_savedAbove_ne_sSavePh ki_savedAbove_ne_sys
  ki_savedAbove_not_mem_qRegs ki_savedAbove_not_mem_retRegs ki_savedAbove_not_mem_upRegs
  ki_savedBelow_ne_ctrl ki_savedBelow_ne_hubCaller ki_savedBelow_ne_sSavePh
  ki_savedBelow_not_mem_qRegs ki_savedBelow_not_mem_retRegs ki_savedBelow_not_mem_upRegs mprimCls
  ramDataFits_of_stepWithin_ki ramExec_query_step_eq ramPhaseToPair ramQueryNextCfg
  relocCallUnit2_exec_gen sBank_val sBit_val sFuel1_val sFuel2_val sMode_val sSaveOut_val
  sSavePh_val sSaveQLen_val sSaveRet_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkStep (capReg_val fA_val fR_val
  reg_ne_of_val sysReg_val)
open Computational.Proofs.WordRAM.Form1.FlatLink.AutoFlatlinkQuery
  (aflIsQueryBoundP_bind_add aflIsQueryBoundP_mono_pred aflIsQueryBoundP_of_ramMPrimCountAt)
open Computational.Proofs.WordRAM.Link.NativeRelocCap (ProgAt isQueryBoundP_mono_nat liftPred ramExec
  ramExec_step ramRunPhase_eq_ramExec)
open Computational.Proofs.WordRAM.Link.NativePhaseReloc (CapMode ModeSpec RAMDataFits
  ShortAnsNonemptyAt capReg capReg_ne_fR fR fR_injective fR_ne_fA isProtectedCapReg linkRegs
  not_isProtectedCapReg_fR not_isProtectedCapReg_sys packBits_length queryDispatchLen
  ramDataFits_ramLoad regALen regAOut regAPtr regOne regOutLen regOutPtr regRetIdx regSrcB regTmp1
  regTmp2 regW regZero sysReg sysReg_ne sysReg_ne_fR unpackWords_congr unpackWords_getElem
  unpackWords_length wordsFor_mono writeWords_in writeWords_out)
open Computational.Proofs.WordRAM.Link.TransducerLink2 (CoupPure InstrAllowed ProgAllowed
  advDispFuel advQuerySitesAux)
open Computational.Proofs.WordRAM.Link.TransducerCompose (regHubCaller shortAnsAt_sum_inl_iff
  shortAnsAt_sum_inr_iff)
open Computational.Proofs.WordRAM.Link.BankedChainLink (HubCtx IsHubSavedReg RegSmall
  isHubSavedReg_fR regSmall_sys)
open Computational.Proofs.WordRAM.Link.BankedChainExec (BankGeom GlobalStateInv InstrSmallC
  ProgSmallC bankSz embStage embStage_injective hrChain hubBuf1Addr hubBuf2Addr immCapC rChain
  regSmall_fR_chain sBit sFuel1 sFuel2 sMode sRawQSlot sSaveOut sSavePh sSaveQLen sSaveRet slotBase
  stageBank)
open Computational.Proofs.WordRAM.Link.BankedChainStep (IsSavedBelow IsSavedMemBelow
  isSavedBelow_mono isSavedBelow_ne_sys isSavedMemBelow_mono upGQSlot)
open Computational.Proofs.WordRAM.Link.RelocCallUnit2 (callOff2 callOff2_zero relocCallDisp2_exec
  relocCallDispPC2 relocCallUnit2)
open Computational.Proofs.WordRAM.Link.BankedChainStages (AllGameQueriesShortWhere sBank
  stagePhaseRouterCode stagePhaseRouterCode_exec stageRawQBridgeAndRetCode)

/-! ## §1. 5-Cap `KeyIndQuery` Registers, Bit-Mask Classification, & Guard Gadgets -/

attribute [local supp_simp] mem_support_bind_iff support_pure support_map Set.mem_singleton_iff

section KiCap5Guard

/-- Five per-stage `KeyIndQuery` cap registers `(q_total, q_on, q_ro, N_send, N_recv)`. -/
@[expose] def kiCapReg {r_A : ℕ} (j : Fin 8) (c : Fin 5) : KiReg r_A :=
  fR ⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩

theorem kiCapReg_val {r_A : ℕ} (j : Fin 8) (c : Fin 5) :
    (kiCapReg (r_A := r_A) j c).val = 22 + (128 + 256 * j.val + 200 + c.val) := by
  simp [kiCapReg, fR_val]

end KiCap5Guard

local macro "kikc_val" : tactic =>
  `(tactic| (
    have _ : rChain = 2176 := rfl
    simp only [regZero, regOne, regW, regAPtr, regALen, regAOut, regRetIdx,
      regOutPtr, regOutLen, regTmp1, regTmp2, regSrcB,
      sFuel1_val, sFuel2_val, sMode_val, sBit_val, sBank_val, sSaveOut_val, sSaveRet_val,
      sSavePh_val, sSaveQLen_val, embStage_fR_val, embStage_val, ki_regHubCaller_val, kiCapReg_val,
      sysReg_val, capReg_val, fA_val, fR_val, Fin.val_mk]
    first | decide | omega))

local macro "kikc_ne" : tactic => `(tactic| exact reg_ne_of_val (by kikc_val))

section KiCap5Guard2
variable {r_A : ℕ}

private theorem kiCapReg_injective (j : Fin 8) :
    Function.Injective (kiCapReg (r_A := r_A) j) := fun _ _ h =>
  Fin.ext (by have hv := congrArg Fin.val (fR_injective h); dsimp [kiCapReg] at hv; omega)

theorem kiCapReg_ne_embStage {r₀ : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 160) (c : Fin 5) (i : Fin r₀) :
    kiCapReg (r_A := r_A) j c ≠ fR (embStage j (by omega : r₀ ≤ 256) i) :=
  reg_ne_of_val (by kikc_val)

private theorem kiCapReg_ne_sys (j : Fin 8) (c : Fin 5) (k : ℕ) (hk : k < 22) :
    kiCapReg (r_A := r_A) j c ≠ sysReg k hk := (sysReg_ne_fR k hk _).symm

private theorem kiCapReg_ne_ctrl (j : Fin 8) (c : Fin 5) {i : Fin rChain} (hi : i.val < 128) :
    kiCapReg (r_A := r_A) j c ≠ fR i := reg_ne_of_val (by kikc_val)

private theorem isProtectedCapReg_kiCapReg (j : Fin 8) (c : Fin 5) :
    isProtectedCapReg (kiCapReg (r_A := r_A) j c) = false := not_isProtectedCapReg_fR _

private theorem regSmall_kiCapReg (j : Fin 8) (c : Fin 5) :
    RegSmall (kiCapReg (r_A := r_A) j c) = true := regSmall_fR_chain _

theorem kiSavedAbove_kiCapReg (j : Fin 8) (c : Fin 5) :
    KiSavedAbove j.val (kiCapReg (r_A := r_A) j c) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩,
    Or.inr (by dsimp; omega), rfl⟩))), (capReg_ne_fR 1 _).symm⟩

private theorem isSavedBelow_kiCapReg (j : Fin 8) (c : Fin 5) :
    IsSavedBelow (j.val + 1) (kiCapReg (r_A := r_A) j c) :=
  Or.inr ⟨⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩,
    Or.inr ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩

theorem kiSavedAbove_succ_ne_kiCapReg (j : Fin 8) (c : Fin 5) {rg : KiReg r_A}
    (h : KiSavedAbove (j.val + 1) rg) : rg ≠ kiCapReg (r_A := r_A) j c := by
  rintro rfl
  rcases h.1 with h0 | h1 | h2 | ⟨cls, _, h3⟩ | ⟨i, hi, h4⟩
  · exact sysReg_ne_fR 0 (by decide) _ h0.symm
  · exact sysReg_ne_fR 1 (by decide) _ h1.symm
  · exact sysReg_ne_fR 2 (by decide) _ h2.symm
  · exact capReg_ne_fR cls _ h3.symm
  · have hv := congrArg Fin.val (fR_injective h4); dsimp [kiCapReg] at hv
    rcases hi with ⟨_, hlt⟩ | hge <;> omega

theorem isSavedBelow_ne_kiCapReg (j : Fin 8) (c : Fin 5) {rg : KiReg r_A}
    (h : IsSavedBelow j.val rg) : rg ≠ kiCapReg (r_A := r_A) j c := by
  rintro rfl
  rcases h with ⟨k, hA⟩ | ⟨i, hi, hR⟩
  · exact fR_ne_fA _ k hA
  · have hv := congrArg Fin.val (fR_injective hR); dsimp [kiCapReg] at hv
    rcases hi with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega

private theorem isHubSavedReg_kiCapReg (j : Fin 8) (c : Fin 5) (cls : Fin 4) :
    IsHubSavedReg (r_A := r_A) hrChain cls (kiCapReg j c) :=
  isHubSavedReg_fR hrChain cls ⟨128 + 256 * j.val + 200 + c.val, by unfold rChain; omega⟩
    (by dsimp; omega) (by dsimp; omega)

private theorem mem_testBit_of_unpackWords {w addr len i : ℕ} {mem : ℕ → ℕ} {bs : List Bool}
    (hiw : i < w) (hibs : i < bs.length) (hUnp : unpackWords w mem addr len = bs) :
    (mem addr).testBit i = bs[i] := by
  have hw0 : 0 < w := by omega
  have hLen : len = bs.length := by
    have := congrArg List.length hUnp; rw [unpackWords_length hw0] at this; exact this
  have hGet := unpackWords_getElem hw0 mem addr len i (by omega)
  simp only [Nat.div_eq_of_lt hiw, Nat.add_zero, Nat.mod_eq_of_lt hiw] at hGet
  simpa only [hUnp] using hGet.symm

private def kiMaskPfxCheck (pfx : List Bool) (k mask pat : ℕ) (b : Bool) : Bool :=
  if b then
    pfx.length == k &&
      (List.range k).all fun i => (pfx[i]?.getD false && mask.testBit i) == pat.testBit i
  else
    (List.range pfx.length).any fun i =>
      (pfx[i]?.getD false && mask.testBit i) != pat.testBit i

private theorem kiMaskPfxCheck_iff {w : ℕ} {mem : ℕ → ℕ} {addr len k mask pat : ℕ}
    {pfx tl : List Bool} {b : Bool} (_hkw : k ≤ w) (hLw : pfx.length ≤ w)
    (hU : unpackWords w mem addr len = pfx ++ tl)
    (hm : mask < 2 ^ k) (hv : pat < 2 ^ k) (hChk : kiMaskPfxCheck pfx k mask pat b = true) :
    mem addr &&& mask = pat ↔ b = true := by
  cases b with
  | false =>
      simp only [kiMaskPfxCheck, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
        List.mem_range, bne_iff_ne, ne_eq] at hChk
      obtain ⟨i, hi, hne⟩ := hChk
      refine ⟨fun hEq => ?_, fun h => by cases h⟩
      have htb := congrArg (fun n => n.testBit i) hEq
      rw [Nat.testBit_and, mem_testBit_of_unpackWords (i := i) (by omega) (by simp; omega) hU,
        List.getElem_append_left hi] at htb
      exact (hne (by simpa [List.getElem?_eq_getElem hi] using htb)).elim
  | true =>
      simp only [kiMaskPfxCheck, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        List.mem_range] at hChk
      obtain ⟨hlen, hall⟩ := hChk
      refine ⟨fun _ => rfl, fun _ => Nat.eq_of_testBit_eq fun i => ?_⟩
      rw [Nat.testBit_and]
      by_cases hi : i < k
      · rw [mem_testBit_of_unpackWords (i := i) (by omega) (by simp [hlen]; omega) hU,
          List.getElem_append_left (by omega)]
        simpa [List.getElem?_eq_getElem (by omega : i < pfx.length)] using hall i hi
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (by bound_solve)),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (by bound_solve)), Bool.and_false]

/-- Exact `w ≥ 11` word-0 bit-mask classification across all 14 `KeyIndQuery S` constructors. -/
private theorem ki_mask_classify_canon {S : Setup} {w : ℕ} {mem : ℕ → ℕ} {addr len : ℕ}
    (hw : 11 ≤ w) (kq : KeyIndQuery S)
    (hUnp : unpackWords w mem addr len = true :: BitCodec.encode kq) :
    (mem addr &&& 2047 = 431 ↔ isKeyIndRoQuery (.inr kq)) ∧
    (mem addr &&& 507 = 107 ↔ isKeyIndSendQuery (.inr kq)) ∧
    (mem addr &&& 507 = 123 ↔ isKeyIndRecvQuery (.inr kq)) := by
  have go : ∀ pfx tl r s rv, pfx.length ≤ 11 → true :: BitCodec.encode kq = pfx ++ tl →
      kiMaskPfxCheck pfx 11 2047 431 r = true → kiMaskPfxCheck pfx 9 507 107 s = true →
      kiMaskPfxCheck pfx 9 507 123 rv = true →
      (mem addr &&& 2047 = 431 ↔ if r then True else False) ∧
      (mem addr &&& 507 = 107 ↔ if s then True else False) ∧
      (mem addr &&& 507 = 123 ↔ if rv then True else False) := fun pfx tl r s rv hL hE hr hs hrv => by
    have hU := hUnp.trans hE
    have h1 := kiMaskPfxCheck_iff hw (by omega) hU (by decide) (by decide) hr
    have h2 := kiMaskPfxCheck_iff (by omega) (by omega) hU (by decide) (by decide) hs
    have h3 := kiMaskPfxCheck_iff (by omega) (by omega) hU (by decide) (by decide) hrv
    refine ⟨?_, ?_, ?_⟩ <;> [cases r; cases s; cases rv] <;> simp_all
  have hTag : ∃ (t : Fin 14) (tl : List Bool), true :: BitCodec.encode kq = (true :: SignalPqxdh.NativeCodecs.enc t.val) ++ tl ∧
      (isKeyIndRoQuery (.inr kq) ↔ t.val = 9) ∧
      (isKeyIndSendQuery (.inr kq) ↔ t.val = 4 ∨ t.val = 5) ∧
      (isKeyIndRecvQuery (.inr kq) ↔ t.val = 6 ∨ t.val = 7) := by
    refine ⟨match kq with
      | .initPrin _ => ⟨0, by decide⟩ | .corruptIK _ => ⟨1, by decide⟩ | .genSPK _ _ => ⟨2, by decide⟩
      | .genOPK _ _ _ => ⟨3, by decide⟩ | .initiateOPK _ _ _ => ⟨4, by decide⟩
      | .initiateNoOPK _ _ _ => ⟨5, by decide⟩ | .acceptOPK _ _ _ _ => ⟨6, by decide⟩
      | .acceptNoOPK _ _ _ _ => ⟨7, by decide⟩ | .testSession _ => ⟨8, by decide⟩
      | .roQuery _ => ⟨9, by decide⟩ | .revealDhSecrets => ⟨10, by decide⟩
      | .revealSessionKey _ => ⟨11, by decide⟩ | .registerKey _ => ⟨12, by decide⟩
      | .revealSpkSk _ _ => ⟨13, by decide⟩, ?_⟩
    cases kq <;> exact ⟨_, by simp [BitCodec.encode, List.append_assoc]; rfl,
      by simp [isKeyIndRoQuery], by simp [isKeyIndSendQuery], by simp [isKeyIndRecvQuery]⟩
  obtain ⟨t, tl, hE, hR, hS, hRv⟩ := hTag
  have hChk : ∀ n : Fin 14,
      let pfx := true :: SignalPqxdh.NativeCodecs.enc n.val
      pfx.length ≤ 11 ∧ kiMaskPfxCheck pfx 11 2047 431 (n.val == 9) = true ∧
      kiMaskPfxCheck pfx 9 507 107 (n.val == 4 || n.val == 5) = true ∧
      kiMaskPfxCheck pfx 9 507 123 (n.val == 6 || n.val == 7) = true := fun n => by
    fin_cases n <;> (dsimp only; simp [SignalPqxdh.NativeCodecs.enc, BitCodec.encode, MainSecurity.natToBits]; decide)
  obtain ⟨hL, hr, hs, hrv⟩ := hChk t
  have h1 := go _ tl _ _ _ hL hE hr hs hrv
  rw [hR, hS, hRv]; fin_cases t <;> simpa using h1

/-- 5-cap vector `(cTot, cOn, cRo, cSend, cRecv)` enforced on `KeyIndQuery S` emissions. -/
abbrev KiCaps := Fin 5 → ℕ

/-- Initial 5-cap vector from `(S, b_ki)`. -/
@[expose] def kiInitCaps (S : Setup) (b_ki : QueryBudget) : KiCaps :=
  ![b_ki.q_total, min b_ki.q_on b_ki.q_total, min b_ki.q_ro b_ki.q_total,
    min S.N_send_tot b_ki.q_total, min S.N_recv_tot b_ki.q_total]

theorem kiInitCaps_le_q_total (S : Setup) (b_ki : QueryBudget) (k : Fin 5) :
    kiInitCaps S b_ki k ≤ b_ki.q_total := by fin_cases k <;> simp [kiInitCaps]

/-- Exact 1-step semantic transition of `kiCap5GuardCode` on `KeyIndQuery S`. -/
@[expose] def kiCapStep {S : Setup} (nMax : ℕ) (caps : KiCaps) (kq : KeyIndQuery S) :
    Option KiCaps :=
  if (BitCodec.encode kq).length ≤ nMax then
    if caps 0 = 0 then none
    else
      let c0 := Function.update caps 0 (caps 0 - 1)
      if isKeyIndRoQuery (.inr kq) then
        if c0 2 = 0 then none else some (Function.update c0 2 (c0 2 - 1))
      else if c0 1 = 0 then none
      else
        let c1 := Function.update c0 1 (c0 1 - 1)
        if isKeyIndSendQuery (.inr kq) then
          if c1 3 = 0 then none else some (Function.update c1 3 (c1 3 - 1))
        else if isKeyIndRecvQuery (.inr kq) then
          if c1 4 = 0 then none else some (Function.update c1 4 (c1 4 - 1))
        else some c1
  else none

private theorem kiCapStep_le_and_dec {S : Setup} {nMax : ℕ} {caps caps' : KiCaps} {kq : KeyIndQuery S}
    (h : kiCapStep nMax caps kq = some caps') :
    (BitCodec.encode kq).length ≤ nMax ∧ 0 < caps 0 ∧ caps' 0 = caps 0 - 1 ∧
    (∀ i : Fin 5, caps' i ≤ caps i) ∧
    (isKeyIndRoQuery (.inr kq) → 0 < caps 2 ∧ caps' 2 = caps 2 - 1) ∧
    (isKeyIndOnlineQuery (.inr kq) → 0 < caps 1 ∧ caps' 1 = caps 1 - 1) ∧
    (isKeyIndSendQuery (.inr kq) → 0 < caps 3 ∧ caps' 3 = caps 3 - 1) ∧
    (isKeyIndRecvQuery (.inr kq) → 0 < caps 4 ∧ caps' 4 = caps 4 - 1) := by
  unfold kiCapStep at h; dsimp only at h
  split_ifs at h with hLen hZ0 hRo hZ2 hZ1 hSend hZ3 hRecv hZ4
  all_goals try cases h
  all_goals refine ⟨hLen, by omega, by simp, fun i => by fin_cases i <;> simp, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro _; exact ⟨by simp_all; omega, by simp⟩)
    | (intro h'; exact absurd h' (by assumption))
    | (intro h'; cases kq <;>
        simp [isKeyIndRoQuery, isKeyIndOnlineQuery, isKeyIndSendQuery, isKeyIndRecvQuery] at *)

/-- 5-instruction initializer for `kiCapReg j 0..4`. -/
@[expose] def kiCap5InitCode (j : Fin 8) (caps : KiCaps) : KiProg r_A :=
  [ .const (kiCapReg j 0) (caps 0), .const (kiCapReg j 1) (caps 1),
    .const (kiCapReg j 2) (caps 2), .const (kiCapReg j 3) (caps 3),
    .const (kiCapReg j 4) (caps 4) ]

@[simp] theorem kiCap5InitCode_length (j : Fin 8) (caps : KiCaps) :
    (kiCap5InitCode (r_A := r_A) j caps).length = 5 := rfl

theorem kiCap5InitCode_progAllowed {tgtOK : ℕ → Prop} (j : Fin 8) (caps : KiCaps) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK (kiCap5InitCode j caps) := by
  simp [kiCap5InitCode, ProgAllowed, InstrAllowed, isProtectedCapReg_kiCapReg]

theorem kiCap5InitCode_progSmallC (j : Fin 8) (caps : KiCaps)
    (hSmall : ∀ c : Fin 5, caps c < immCapC) :
    ProgSmallC (kiCap5InitCode (r_A := r_A) j caps) := by
  simp [kiCap5InitCode, ProgSmallC, InstrSmallC, regSmall_kiCapReg, hSmall]

theorem kiCap5InitCode_exec {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {w maxTime basePC : ℕ} {p : KiProg r_A} (j : Fin 8) (caps : KiCaps)
    (hFit : ∀ c : Fin 5, Fits w (caps c)) (hProg : ProgAt p basePC (kiCap5InitCode j caps))
    (c : KiCfg r_A) (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hTime : c.time + 5 ≤ maxTime) :
    ∃ c' : KiCfg r_A,
      ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
      GlobalStateInv w c' ∧ c'.pc = basePC + 5 ∧
      (∀ k : Fin 5, c'.data.regs (kiCapReg j k) = caps k) ∧
      c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time = c.time + 5 ∧
      (∀ rg : KiReg r_A, (∀ k : Fin 5, rg ≠ kiCapReg j k) → c'.data.regs rg = c.data.regs rg) := by
  let pairs : List (KiReg r_A × ℕ) :=
    [(kiCapReg j 0, caps 0), (kiCapReg j 1, caps 1), (kiCapReg j 2, caps 2),
     (kiCapReg j 3, caps 3), (kiCapReg j 4, caps 4)]
  have hD := AutoFlatlinkStep.constInstrs_dnq (w := w) (maxTime := maxTime) pairs c hProg hpc
    (by simp [pairs, hFit]) hTime
  have hNe : ∀ a b : Fin 5, a ≠ b → kiCapReg (r_A := r_A) j a ≠ kiCapReg j b :=
    fun _ _ h => (kiCapReg_injective j).ne h
  have hFr : ∀ rg : KiReg r_A, (∀ k : Fin 5, rg ≠ kiCapReg j k) →
      AutoFlatlinkStep.applyConsts c.data.regs pairs rg = c.data.regs rg := fun rg hrg =>
    AutoFlatlinkStep.applyConsts_eq_of_not_mem c.data.regs pairs rg (by
      rintro ⟨a, v⟩ hm
      simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hrg _)
  refine ⟨_, hD.ramExec_eq,
    ki_mkGInv_frame (P := fun rg => ∀ k : Fin 5, rg ≠ kiCapReg j k) hGInv hFr
      (fun _ => reg_ne_of_val (by kikc_val)) (fun _ => reg_ne_of_val (by kikc_val))
      (fun _ => reg_ne_of_val (by kikc_val)) (fun cls _ => capReg_ne_fR cls _)
      hGInv.hMemFits hGInv.hTouched, rfl, fun k => ?_, rfl, rfl, rfl, hFr⟩
  fin_cases k <;> simp [pairs, AutoFlatlinkStep.applyConsts, Function.update_of_ne, hNe]

/-- 28-instruction 5-cap + wire-length guard for `KeyIndQuery S` at stage `j` (`≤ 21` steps). -/
@[expose] def kiCap5GuardCode (j : Fin 8) (nMax basePC abortPC passPC : ℕ) : KiProg r_A :=
  [ .const regTmp1 (nMax + 1), .branch (.lt regTmp1 regALen) abortPC,
    .branch (.eq (kiCapReg j 0) regZero) abortPC,
    .bin .sub (kiCapReg j 0) (kiCapReg j 0) regOne,
    .load regTmp1 regAPtr, .const regTmp2 2047, .bin .and regTmp2 regTmp1 regTmp2,
    .const regTmp1 431, .branch (.eq regTmp2 regTmp1) (basePC + 25),
    .branch (.eq (kiCapReg j 1) regZero) abortPC,
    .bin .sub (kiCapReg j 1) (kiCapReg j 1) regOne,
    .load regTmp1 regAPtr, .const regTmp2 507, .bin .and regTmp2 regTmp1 regTmp2,
    .const regTmp1 107, .branch (.eq regTmp2 regTmp1) (basePC + 22),
    .const regTmp1 123, .branch (.eq regTmp2 regTmp1) (basePC + 19), .jump passPC,
    .branch (.eq (kiCapReg j 4) regZero) abortPC,
    .bin .sub (kiCapReg j 4) (kiCapReg j 4) regOne, .jump passPC,
    .branch (.eq (kiCapReg j 3) regZero) abortPC,
    .bin .sub (kiCapReg j 3) (kiCapReg j 3) regOne, .jump passPC,
    .branch (.eq (kiCapReg j 2) regZero) abortPC,
    .bin .sub (kiCapReg j 2) (kiCapReg j 2) regOne, .jump passPC ]

@[simp] theorem kiCap5GuardCode_length (j : Fin 8) (nMax basePC abortPC passPC : ℕ) :
    (kiCap5GuardCode (r_A := r_A) j nMax basePC abortPC passPC).length = 28 := rfl

theorem kiCap5GuardCode_progAllowed {tgtOK : ℕ → Prop} (j : Fin 8) (nMax basePC abortPC passPC : ℕ)
    (hAb : tgtOK abortPC) (hPass : tgtOK passPC)
    (h19 : tgtOK (basePC + 19)) (h22 : tgtOK (basePC + 22)) (h25 : tgtOK (basePC + 25)) :
    ProgAllowed (fun rg : KiReg r_A => !isProtectedCapReg rg) tgtOK
      (kiCap5GuardCode j nMax basePC abortPC passPC) := by
  simp [kiCap5GuardCode, ProgAllowed, InstrAllowed, regTmp1, regTmp2, not_isProtectedCapReg_sys,
    isProtectedCapReg_kiCapReg, hAb, hPass, h19, h22, h25]

theorem kiCap5GuardCode_progSmallC (j : Fin 8) (nMax basePC abortPC passPC : ℕ)
    (hN : nMax + 1 < immCapC) (hEnd : basePC + 28 < immCapC)
    (hAb : abortPC < immCapC) (hPass : passPC < immCapC) :
    ProgSmallC (kiCap5GuardCode (r_A := r_A) j nMax basePC abortPC passPC) := by
  have hC : ∀ n < 2048, n < immCapC := fun n hn => by unfold immCapC; omega
  simp [kiCap5GuardCode, ProgSmallC, InstrSmallC, regSmall_sys, regSmall_kiCapReg, hN,
    hC 2047 (by decide), hC 431 (by decide), hC 507 (by decide), hC 107 (by decide),
    hC 123 (by decide), hAb, hPass, show basePC + 19 < immCapC by omega,
    show basePC + 22 < immCapC by omega, show basePC + 25 < immCapC by omega]

private abbrev KiCap5Goal {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {r_A w maxTime nMax abortPC passPC : ℕ} (p : KiProg r_A) (j : Fin 8)
    (kq : KeyIndQuery S) (caps : KiCaps) (c : KiCfg r_A) : Prop :=
  ∃ c' : KiCfg r_A,
    ramExec (spec := spec) w p maxTime c = ramExec (spec := spec) w p maxTime c' ∧
    GlobalStateInv w c' ∧
    (match kiCapStep nMax caps kq with
     | some caps' => c'.pc = passPC ∧ ∀ k : Fin 5, c'.data.regs (kiCapReg j k) = caps' k
     | none => c'.pc = abortPC) ∧
    c'.data.mem = c.data.mem ∧ c'.queries = c.queries ∧ c'.time ≤ c.time + 21 ∧
    (∀ rg : KiReg r_A, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ k : Fin 5, rg ≠ kiCapReg j k) →
      c'.data.regs rg = c.data.regs rg)

/-- Exact execution theorem for `kiCap5GuardCode` (`≤ 21` steps on every path). -/
private theorem kiCap5GuardCode_exec {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {S : Setup} {w slotWords maxTime nMax basePC abortPC passPC : ℕ} {p : KiProg r_A}
    (j : Fin 8) (G_geom : BankGeom w slotWords) (hFitN1 : Fits w (nMax + 1))
    (hProg : ProgAt p basePC (kiCap5GuardCode j nMax basePC abortPC passPC))
    (kq : KeyIndQuery S) (caps : KiCaps) (c : KiCfg r_A)
    (hpc : c.pc = basePC) (hGInv : GlobalStateInv w c)
    (hCaps : ∀ k : Fin 5, c.data.regs (kiCapReg j k) = caps k)
    (hFitCaps : ∀ k : Fin 5, Fits w (caps k))
    (hALen : c.data.regs regALen = (BitCodec.encode kq).length + 1)
    (hAPFit : c.data.regs regAPtr < 15 * bankSz w)
    (hUnp : unpackWords w c.data.mem (c.data.regs regAPtr) (c.data.regs regALen) =
      true :: BitCodec.encode kq)
    (hTime : c.time + 21 ≤ maxTime) :
    KiCap5Goal (spec := spec) (w := w) (maxTime := maxTime) (nMax := nMax) (abortPC := abortPC)
      (passPC := passPC) p j kq caps c := by
  have hw64 : 64 ≤ w := G_geom.hw_lo
  have hFitC : ∀ {v : ℕ}, v < 2 ^ 64 → Fits w v :=
    fun hv => lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hw64)
  have hFitSub1 : ∀ a : ℕ, Fits w a → Fits w (a - 1) := fun _ ha => by unfold Fits at ha ⊢; omega
  have hAt : ∀ (i : ℕ) (hi : i < 28 := by decide),
      p[basePC + i]? = some (kiCap5GuardCode (r_A := r_A) j nMax basePC abortPC passPC)[i] :=
    fun i hi => by simpa [kiCap5GuardCode] using hProg i hi
  obtain ⟨hRoIff, hSendIff, hRecvIff⟩ := ki_mask_classify_canon (by omega) kq hUnp
  have hNeCap : ∀ a b : Fin 5, a ≠ b → kiCapReg (r_A := r_A) j a ≠ kiCapReg j b :=
    fun _ _ h => (kiCapReg_injective j).ne h
  have hT12 : (regTmp1 (r_R := rChain) (r_A := r_A)) ≠ regTmp2 := sysReg_ne (by decide)
  let BaseInv (cur : KiCaps) (dt : ℕ) (cIn : KiCfg r_A) : Prop :=
    AutoFlatlinkStep.DetNonQuery w p maxTime c cIn ∧
    cIn.data.mem = c.data.mem ∧ cIn.queries = c.queries ∧ cIn.time ≤ c.time + dt ∧
    (∀ a ∈ cIn.touched, a < 15 * bankSz w) ∧
    (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) → cIn.data.regs rg = c.data.regs rg) ∧
    (∀ m : Fin 5, cIn.data.regs (kiCapReg j m) = cur m)
  have mkGInv : ∀ {cur dt cIn}, BaseInv cur dt cIn → GlobalStateInv w cIn :=
    fun ⟨_, hm, _, _, ht, hfr, _⟩ =>
      ki_mkGInv_frame (P := fun rg => rg ≠ regTmp1 ∧ rg ≠ regTmp2 ∧ ∀ k : Fin 5, rg ≠ kiCapReg j k)
        hGInv (fun rg h => hfr rg h.1 h.2.1 h.2.2)
        ⟨by kikc_ne, by kikc_ne, fun _ => by kikc_ne⟩ ⟨by kikc_ne, by kikc_ne, fun _ => by kikc_ne⟩
        ⟨by kikc_ne, by kikc_ne, fun _ => by kikc_ne⟩ (fun cls => ⟨by kikc_ne, by kikc_ne, fun _ => capReg_ne_fR cls _⟩)
        (hm ▸ hGInv.hMemFits) ht
  have hSysOf : ∀ {cur dt cIn}, BaseInv cur dt cIn →
      cIn.data.regs regZero = 0 ∧ cIn.data.regs regOne = 1 ∧ cIn.data.regs regAPtr = c.data.regs regAPtr :=
    fun ⟨_, _, _, _, _, hFr, _⟩ =>
      ⟨(hFr regZero (by kikc_ne) (by kikc_ne) fun _ => by kikc_ne).trans hGInv.hZero,
       (hFr regOne (by kikc_ne) (by kikc_ne) fun _ => by kikc_ne).trans hGInv.hOne,
       hFr regAPtr (by kikc_ne) (by kikc_ne) fun _ => by kikc_ne⟩
  have hRetAb : ∀ {cur dt c'}, BaseInv cur dt c' → dt ≤ 21 → c'.pc = abortPC → kiCapStep nMax caps kq = none →
      KiCap5Goal (spec := spec) (maxTime := maxTime) (nMax := nMax) (abortPC := abortPC) (passPC := passPC) p j kq caps c :=
    fun hB hdt hpc' hSt =>
      ⟨_, hB.1.ramExec_eq, mkGInv hB, by rw [hSt]; exact hpc', hB.2.1, hB.2.2.1, le_trans hB.2.2.2.1 (by omega), hB.2.2.2.2.2.1⟩
  let w0 := c.data.mem (c.data.regs regAPtr)
  have loadMask : ∀ {cur dt cIn} (off mask cmp : ℕ), BaseInv cur dt cIn → dt + 4 ≤ 21 →
      p[basePC + off]? = some (.load regTmp1 regAPtr) → p[basePC + (off + 1)]? = some (.const regTmp2 mask) →
      p[basePC + (off + 2)]? = some (.bin .and regTmp2 regTmp1 regTmp2) → p[basePC + (off + 3)]? = some (.const regTmp1 cmp) →
      Fits w mask → Fits w cmp → cIn.pc = basePC + off →
      ∃ cOut, BaseInv cur (dt + 4) cOut ∧ cOut.pc = basePC + (off + 4) ∧
        cOut.data.regs regTmp1 = cmp ∧ cOut.data.regs regTmp2 = w0 &&& mask := by
    intro cur dt cIn off mask cmp hB hdt hP0 hP1 hP2 hP3 hFm hFc hpcI
    have hAPI := (hSysOf hB).2.2; obtain ⟨hRun, hmI, hqI, htmI, htI, hFrI, hCapsI⟩ := hB
    have d0123 :=
      ((((AutoFlatlinkStep.dnq_load (w := w) (maxTime := maxTime) cIn (hpcI ▸ hP0) hAPI (by rw [hmI]) (by omega)).trans
        (AutoFlatlinkStep.dnq_const _ (by dsimp; rw [hpcI, Nat.add_assoc]; exact hP1) hFm (by dsimp; omega))).trans
        (AutoFlatlinkStep.dnq_bin (v := w0 &&& mask) _ (by dsimp; rw [hpcI, Nat.add_assoc]; exact hP2)
          (by simp [RAMData.set, Function.update_of_ne hT12, RAMBinOp.eval, w0])
          (lt_of_le_of_lt Nat.and_le_right hFm) (by dsimp; omega))).trans
        (AutoFlatlinkStep.dnq_const _ (by dsimp; rw [hpcI, Nat.add_assoc]; exact hP3) hFc (by dsimp; omega)))
    refine ⟨_, ⟨hRun.trans d0123, hmI, hqI, by dsimp; omega,
      fun a ha => by rcases Finset.mem_insert.1 ha with rfl | h; exact hAPFit; exact htI a h,
      fun rg h1 h2 hm => by simp [RAMData.set, Function.update_of_ne h1, Function.update_of_ne h2, hFrI rg h1 h2 hm],
      fun m => by simp [RAMData.set, Function.update_of_ne (kiCapReg_ne_sys j m 16 (by decide)),
        Function.update_of_ne (kiCapReg_ne_sys j m 17 (by decide)), hCapsI m]⟩,
      by simp [hpcI]; omega, by simp [RAMData.set], by simp [RAMData.set, Function.update_of_ne hT12.symm]⟩
  have hCapsUpd : ∀ {cur dt cIn} (k : Fin 5), BaseInv cur dt cIn →
      (∀ rg, rg ≠ regTmp1 → rg ≠ regTmp2 → (∀ m : Fin 5, rg ≠ kiCapReg j m) →
        (cIn.data.set (kiCapReg j k) (cur k - 1)).regs rg = c.data.regs rg) ∧
      (∀ m : Fin 5, (cIn.data.set (kiCapReg j k) (cur k - 1)).regs (kiCapReg j m) =
        Function.update cur k (cur k - 1) m) := fun k ⟨_, _, _, _, _, hFrI, hCapsI⟩ =>
    ⟨fun rg h1 h2 hm => by simp [RAMData.set, Function.update_of_ne (hm k), hFrI rg h1 h2 hm],
     fun m => by
       by_cases hmk : m = k
       · subst hmk; simp [RAMData.set]
       · simp [RAMData.set, Function.update_of_ne (hNeCap m k hmk), Function.update_of_ne hmk, hCapsI m]⟩
  have finishTail : ∀ {cur dt cIn} (k : Fin 5) (off : ℕ), BaseInv cur dt cIn → dt + 3 ≤ 21 →
      p[basePC + off]? = some (.branch (.eq (kiCapReg j k) regZero) abortPC) →
      p[basePC + (off + 1)]? = some (.bin .sub (kiCapReg j k) (kiCapReg j k) regOne) →
      p[basePC + (off + 2)]? = some (.jump passPC) → cIn.pc = basePC + off → Fits w (cur k - 1) →
      kiCapStep nMax caps kq = (if cur k = 0 then none else some (Function.update cur k (cur k - 1))) →
      KiCap5Goal (spec := spec) (w := w) (maxTime := maxTime) (nMax := nMax) (abortPC := abortPC) (passPC := passPC) p j kq caps c := by
    intro cur dt cIn k off hB hdt hP0 hP1 hP2 hpcI hFk hStep
    obtain ⟨hZ, h1, _⟩ := hSysOf hB; have hUpd := hCapsUpd k hB; obtain ⟨hRun, hmI, hqI, htmI, htI, hFrI, hCapsI⟩ := hB
    have hPT : ProgAt p (basePC + off) [.branch (.eq (kiCapReg j k) regZero) abortPC,
        .bin .sub (kiCapReg j k) (kiCapReg j k) regOne, .jump passPC] := fun idx hi => by
      simp only [List.length_cons, List.length_nil] at hi; interval_cases idx <;> simp [Nat.add_assoc, hP0, hP1, hP2]
    have hDec := AutoFlatlinkStep.capDecJump_dnq (maxTime := maxTime) (kiCapReg j k) regZero regOne
      cIn hPT hpcI hZ h1 (by rw [hCapsI k]; exact hFk) (by omega)
    rw [hCapsI k] at hDec
    by_cases hZk : cur k = 0 <;> simp only [hZk, ↓reduceIte] at hDec hStep
    · exact hRetAb ⟨hRun.trans hDec, hmI, hqI, by dsimp; omega, htI, hFrI, hCapsI⟩ hdt rfl hStep
    · have hB' : BaseInv (Function.update cur k (cur k - 1)) (dt + 3) _ :=
        ⟨hRun.trans hDec, hmI, hqI, by dsimp; omega, htI, hUpd.1, hUpd.2⟩
      exact ⟨_, hB'.1.ramExec_eq, mkGInv hB', by rw [hStep]; exact ⟨rfl, hUpd.2⟩, hmI, hqI, le_trans hB'.2.2.2.1 (by omega), hUpd.1⟩
  have stepFall : ∀ {cur dt cIn} (k : Fin 5) (off : ℕ), BaseInv cur dt cIn → dt + 2 ≤ 21 →
      p[basePC + off]? = some (.branch (.eq (kiCapReg j k) regZero) abortPC) →
      p[basePC + (off + 1)]? = some (.bin .sub (kiCapReg j k) (kiCapReg j k) regOne) →
      cIn.pc = basePC + off → Fits w (cur k - 1) →
      (cur k = 0 → ∃ c', BaseInv cur (dt + 2) c' ∧ c'.pc = abortPC) ∧
      (cur k ≠ 0 → ∃ c', BaseInv (Function.update cur k (cur k - 1)) (dt + 2) c' ∧ c'.pc = basePC + (off + 2)) := by
    intro cur dt cIn k off hB hdt hP0 hP1 hpcI hFk
    obtain ⟨hZ, h1, _⟩ := hSysOf hB; have hUpd := hCapsUpd k hB; obtain ⟨hRun, hmI, hqI, htmI, htI, hFrI, hCapsI⟩ := hB
    have hPT : ProgAt p (basePC + off) [.branch (.eq (kiCapReg j k) regZero) abortPC,
        .bin .sub (kiCapReg j k) (kiCapReg j k) regOne] := fun idx hi => by
      simp only [List.length_cons, List.length_nil] at hi; interval_cases idx <;> simp [Nat.add_assoc, hP0, hP1]
    have hDec := AutoFlatlinkStep.capDecFall_dnq (w := w) (maxTime := maxTime) (abortPC := abortPC)
      (kiCapReg j k) regZero regOne cIn hPT hpcI hZ h1 (by rw [hCapsI k]; exact hFk) (by omega)
    rw [hCapsI k] at hDec
    exact ⟨fun hZk => by simp only [hZk, ↓reduceIte] at hDec; exact ⟨_, ⟨hRun.trans hDec, hmI, hqI, by dsimp; omega, htI, hFrI, hCapsI⟩, rfl⟩,
      fun hNZ => by simp only [hNZ, ↓reduceIte] at hDec; exact ⟨_, ⟨hRun.trans hDec, hmI, hqI, by dsimp; omega, htI, hUpd.1, hUpd.2⟩, by simp [Nat.add_assoc]⟩⟩
  have branchEq : ∀ {cur dt cIn} (off cmp tgt : ℕ), BaseInv cur dt cIn → dt + 1 ≤ 21 →
      p[basePC + off]? = some (.branch (.eq regTmp2 regTmp1) tgt) → cIn.pc = basePC + off → cIn.data.regs regTmp1 = cmp →
      (cIn.data.regs regTmp2 = cmp → ∃ c', BaseInv cur (dt + 1) c' ∧ c'.pc = tgt) ∧
      (cIn.data.regs regTmp2 ≠ cmp → ∃ c', BaseInv cur (dt + 1) c' ∧ c'.pc = basePC + (off + 1) ∧ c'.data.regs regTmp2 = cIn.data.regs regTmp2) :=
    fun {_ dt cIn} off cmp tgt hB hdt hP hpcI hT1 =>
      ⟨fun hEq => ⟨_, ⟨hB.1.trans (AutoFlatlinkStep.dnq_branch_eq_true cIn (hpcI ▸ hP) (hEq.trans hT1.symm)
          (by have := hB.2.2.2.1; omega)), hB.2.1, hB.2.2.1, by have := hB.2.2.2.1; dsimp; omega, hB.2.2.2.2⟩, rfl⟩,
       fun hNe => ⟨_, ⟨hB.1.trans (AutoFlatlinkStep.dnq_branch_eq_false cIn (hpcI ▸ hP) (hT1 ▸ hNe)
          (by have := hB.2.2.2.1; omega)), hB.2.1, hB.2.2.1, by have := hB.2.2.2.1; dsimp; omega, hB.2.2.2.2⟩, by simp [hpcI, Nat.add_assoc], rfl⟩⟩
  have d0 := AutoFlatlinkStep.dnq_const (maxTime := maxTime) c (hpc ▸ hAt 0) hFitN1 (by omega)
  let c1 : KiCfg r_A := ⟨c.pc + 1, c.data.set regTmp1 (nMax + 1), c.time + 1, c.queries, c.touched⟩
  have hB1 : BaseInv caps 1 c1 :=
    ⟨d0, rfl, rfl, le_rfl, hGInv.hTouched, fun rg h1 _ _ => by simp [c1, RAMData.set, Function.update_of_ne h1],
      fun m => by simp [c1, RAMData.set, Function.update_of_ne (kiCapReg_ne_sys j m 16 (by decide)), hCaps m]⟩
  have hAL1 : c1.data.regs regALen = (BitCodec.encode kq).length + 1 :=
    (hB1.2.2.2.2.2.1 regALen (by kikc_ne) (by kikc_ne) fun _ => by kikc_ne).trans hALen
  by_cases hLen : (BitCodec.encode kq).length ≤ nMax
  · have d1 := AutoFlatlinkStep.dnq_branch_lt_false (w := w) (maxTime := maxTime) c1
      (by simp [c1, hpc]; exact hAt 1) (by rw [hAL1]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    have hF0 := stepFall (dt := 2) 0 2 ⟨d0.trans d1, rfl, rfl, by dsimp [c1]; omega, hB1.2.2.2.2⟩ (by decide)
      (hAt 2) (hAt 3) (by simp [c1, hpc]) (hFitSub1 _ (hFitCaps 0))
    by_cases hZ0 : caps 0 = 0
    · obtain ⟨_, hB', hpc'⟩ := hF0.1 hZ0; exact hRetAb hB' (by decide) hpc' (by simp [kiCapStep, hLen, hZ0])
    · obtain ⟨c4, hB4, hpc4⟩ := hF0.2 hZ0
      let cap0 : KiCaps := Function.update caps 0 (caps 0 - 1)
      obtain ⟨c8, hB8, hpc8, hT1_8, hT2_8⟩ := loadMask 4 2047 431 hB4 (by decide)
        (hAt 4) (hAt 5) (hAt 6) (hAt 7) (hFitC (by decide)) (hFitC (by decide)) hpc4
      have hBr8 := branchEq 8 431 (basePC + 25) hB8 (by decide) (hAt 8) hpc8 hT1_8
      by_cases hRo : isKeyIndRoQuery (.inr kq)
      · obtain ⟨c25, hB25, hpc25⟩ := hBr8.1 (hT2_8.trans (hRoIff.2 hRo))
        exact finishTail 2 25 hB25 (by decide) (hAt 25) (hAt 26) (hAt 27) hpc25
          (hFitSub1 _ (by simpa [cap0] using hFitCaps 2)) (by unfold kiCapStep; simp only [hLen, hZ0, hRo, ↓reduceIte])
      · obtain ⟨c9, hB9, hpc9, _⟩ := hBr8.2 (fun h => hRo (hRoIff.1 (hT2_8.symm.trans h)))
        have hF1 := stepFall 1 9 hB9 (by decide) (hAt 9) (hAt 10) hpc9 (hFitSub1 _ (by simpa [cap0] using hFitCaps 1))
        have hStep1 : kiCapStep nMax caps kq = if cap0 1 = 0 then none else
            let c1 := Function.update cap0 1 (cap0 1 - 1)
            if isKeyIndSendQuery (.inr kq) then if c1 3 = 0 then none else some (Function.update c1 3 (c1 3 - 1))
            else if isKeyIndRecvQuery (.inr kq) then if c1 4 = 0 then none else some (Function.update c1 4 (c1 4 - 1))
            else some c1 := by unfold kiCapStep; simp only [hLen, hZ0, hRo, ↓reduceIte]; rfl
        by_cases hZ1 : cap0 1 = 0
        · obtain ⟨_, hB', hpc'⟩ := hF1.1 hZ1; exact hRetAb hB' (by decide) hpc' (by rw [hStep1]; simp [hZ1])
        · obtain ⟨c11, hB11, hpc11⟩ := hF1.2 hZ1
          let cap1 : KiCaps := Function.update cap0 1 (cap0 1 - 1)
          obtain ⟨c15, hB15, hpc15, hT1_15, hT2_15⟩ := loadMask 11 507 107 hB11 (by decide)
            (hAt 11) (hAt 12) (hAt 13) (hAt 14) (hFitC (by decide)) (hFitC (by decide)) hpc11
          have hBr15 := branchEq 15 107 (basePC + 22) hB15 (by decide) (hAt 15) hpc15 hT1_15
          by_cases hSend : isKeyIndSendQuery (.inr kq)
          · obtain ⟨c22, hB22, hpc22⟩ := hBr15.1 (hT2_15.trans (hSendIff.2 hSend))
            exact finishTail 3 22 hB22 (by decide) (hAt 22) (hAt 23) (hAt 24) hpc22
              (hFitSub1 _ (by simpa [cap1, cap0] using hFitCaps 3)) (by rw [hStep1]; simp only [hZ1, hSend, ↓reduceIte]; rfl)
          · obtain ⟨c16, hB16, hpc16, hT2_16⟩ := hBr15.2 (fun h => hSend (hSendIff.1 (hT2_15.symm.trans h)))
            have d16 := AutoFlatlinkStep.dnq_const (w := w) (maxTime := maxTime) (d := regTmp1) (v := 123)
              c16 (hpc16 ▸ hAt 16) (hFitC (by decide)) (by have := hB16.2.2.2.1; omega)
            have hB17 : BaseInv cap1 17 ⟨c16.pc + 1, c16.data.set regTmp1 123, c16.time + 1, c16.queries, c16.touched⟩ :=
              ⟨hB16.1.trans d16, hB16.2.1, hB16.2.2.1, by have := hB16.2.2.2.1; dsimp; omega, hB16.2.2.2.2.1,
                fun rg h1 h2 hm => (Function.update_of_ne h1 123 c16.data.regs).trans (hB16.2.2.2.2.2.1 rg h1 h2 hm),
                fun m => (Function.update_of_ne (kiCapReg_ne_sys j m 16 (by decide)) 123 c16.data.regs).trans (hB16.2.2.2.2.2.2 m)⟩
            have hBr17 := branchEq 17 123 (basePC + 19) hB17 (by decide) (hAt 17)
              (by simp [hpc16, Nat.add_assoc]) (by simp [RAMData.set])
            have hT2_17 : (c16.data.set regTmp1 123).regs regTmp2 = w0 &&& 507 := by
              simp [RAMData.set, Function.update_of_ne hT12.symm, hT2_16, hT2_15]
            by_cases hRecv : isKeyIndRecvQuery (.inr kq)
            · obtain ⟨c19, hB19, hpc19⟩ := hBr17.1 (hT2_17.trans (hRecvIff.2 hRecv))
              exact finishTail 4 19 hB19 (by decide) (hAt 19) (hAt 20) (hAt 21) hpc19
                (hFitSub1 _ (by simpa [cap1, cap0] using hFitCaps 4)) (by rw [hStep1]; simp only [hZ1, hSend, hRecv, ↓reduceIte]; rfl)
            · obtain ⟨c18, hB18, hpc18, _⟩ := hBr17.2 (fun h => hRecv (hRecvIff.1 (hT2_17.symm.trans h)))
              have d18 := AutoFlatlinkStep.dnq_jump (w := w) (maxTime := maxTime) c18 (hpc18 ▸ hAt 18) (by have := hB18.2.2.2.1; omega)
              have hB19 : BaseInv cap1 19 _ := ⟨hB18.1.trans d18, hB18.2.1, hB18.2.2.1, by have := hB18.2.2.2.1; dsimp; omega, hB18.2.2.2.2⟩
              exact ⟨_, hB19.1.ramExec_eq, mkGInv hB19,
                by rw [hStep1]; simp only [hZ1, hSend, hRecv, ↓reduceIte]; exact ⟨trivial, hB18.2.2.2.2.2.2⟩,
                hB18.2.1, hB18.2.2.1, le_trans hB19.2.2.2.1 (by omega), hB18.2.2.2.2.2.1⟩
  · have d1 := AutoFlatlinkStep.dnq_branch_lt_true (w := w) (maxTime := maxTime) c1
      (by simp [c1, hpc]; exact hAt 1) (by rw [hAL1]; simp [c1, RAMData.set]; omega) (by dsimp [c1]; omega)
    exact hRetAb (dt := 2) ⟨d0.trans d1, rfl, rfl, by dsimp [c1]; omega, hB1.2.2.2.2⟩ (by decide) rfl (by simp [kiCapStep, hLen])

end KiCap5Guard2

/-! ## §2. Semantic `kiFilterTree`, `kindUnfilteredEval`, `kiKindEval`, & Observational Bridge -/

section KiFilterSemantics

abbrev MpKIComp (ℓ : ℕ) (Pt : Type) (S : Setup) :=
  OracleComp (unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))

abbrev KIComp (S : Setup) := OracleComp (unifSpec + keyIndSpec S)

abbrev MpBhComp (ℓ : ℕ) (Pt : Type) (S : Setup) :=
  OracleComp (unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ))

abbrev BhComp (S : Setup) (ℓ : ℕ) := OracleComp (unifSpec + BhG S ℓ)

private theorem lawful_bhRange_ki (S : Setup) (ℓ : ℕ) (t : (BhG S ℓ).Domain) :
    @LawfulBitCodec ((BhG S ℓ).Range t) (_root_.MainSecurity.OracleRangeCodec.codec t) := by
  have := lawful_party; have := lawful_publicKey; have := lawful_identityKey
  rcases t with (kq | ⟨_⟩) | ⟨_, (((_ | _) | _) | _) | _⟩
  · exact Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.lawful_keyIndResponse
  all_goals lawful_codec

private theorem bhGA_pair_encode_eq_append (S : Setup) (ℓ : ℕ)
    (gq : (BhGA S ℓ).Domain) (ans : (BhGA S ℓ).Range gq) :
    BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
      BitCodec.encode gq ++ @BitCodec.encode _ (_root_.MainSecurity.OracleRangeCodec.codec gq) ans := by
  rcases gq with (kq | ⟨_⟩) | ⟨i, sq⟩
  · rfl
  · rfl
  · rcases sq with (((_ | _) | _) | _) | _ <;>
      simp only [BitCodec.encode, List.cons_append, List.append_assoc]

theorem bhGame_decR_of_pair_encode {S : Setup} {ℓ : ℕ}
    {gq : (BhGA S ℓ).Domain} {ans : (BhGA S ℓ).Range gq} {outBits : List Bool}
    (hEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q : (BhGA S ℓ).Domain, (BhGA S ℓ).Range q) =
      BitCodec.encode gq ++ outBits) :
    (bhGame S ℓ).decR gq outBits = ans := by
  rw [bhGA_pair_encode_eq_append] at hEnc
  rw [(List.append_cancel_left hEnc).symm]
  have hDec := @Computational.Proofs.WordRAM.Form1.NativeCodecsLawful.dec_enc
    ((BhG S ℓ).Range gq) (_root_.MainSecurity.OracleRangeCodec.codec gq)
    (lawful_bhRange_ki S ℓ gq) ans []
  rw [List.append_nil] at hDec
  dsimp only [bhGame, MainSecurity.nativeGameCodecR, MainSecurity.nativeGameCodec,
    MainSecurity.nativeWire, MainSecurity.WireCodec.decodeOut]
  rw [hDec]

/-! ### 2A. 5-Cap Semantic Filters (`kiFilterTree` & `kiFilterKI`) -/

section FilterDefs
variable {ℓ : ℕ} {Pt : Type} {S : Setup} {α β γ : Type}

/-- Semantic 5-cap + `nMax`-length filter over `unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)`. -/
@[expose] def kiFilterTree (nMax : ℕ) (dflt : β) (t : MpKIComp ℓ Pt S α) :
    KiCaps → (α → KiCaps → MpKIComp ℓ Pt S β) → MpKIComp ℓ Pt S β :=
  t.construct (fun a caps K => K a caps) (fun q _ ih caps K => match q with
    | .inl u => (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
        MpKIComp ℓ Pt S _) >>= fun v => ih v caps K
    | .inr (.inl mp) => (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
        (.inr (.inl mp))) : MpKIComp ℓ Pt S _) >>= fun a => ih a caps K
    | .inr (.inr kq) => match kiCapStep nMax caps kq with
      | none => pure dflt
      | some caps' => (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
          (.inr (.inr kq))) : MpKIComp ℓ Pt S _) >>= fun a => ih a caps' K)

@[simp] theorem kiFilterTree_pure (nMax : ℕ) (dflt : β) (a : α) (caps : KiCaps)
    (K : α → KiCaps → MpKIComp ℓ Pt S β) :
    kiFilterTree (ℓ := ℓ) (Pt := Pt) (S := S) nMax dflt (pure a) caps K = K a caps := rfl

theorem kiFilterTree_bind (nMax : ℕ) (dflt : γ) (t : MpKIComp ℓ Pt S α)
    (f : α → MpKIComp ℓ Pt S β) (caps : KiCaps) (K : β → KiCaps → MpKIComp ℓ Pt S γ) :
    kiFilterTree (ℓ := ℓ) (Pt := Pt) (S := S) nMax dflt (t >>= f) caps K =
      kiFilterTree nMax dflt t caps (fun a caps' => kiFilterTree nMax dflt (f a) caps' K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => rfl
  | query_bind q mx ih =>
      rcases q with u | (mp | kq)
      · simp only [bind_assoc, kiFilterTree, OracleComp.construct_query_bind]
        exact bind_congr fun v => ih v caps
      · simp only [bind_assoc, kiFilterTree, OracleComp.construct_query_bind]
        exact bind_congr fun a => ih a caps
      · simp only [bind_assoc, kiFilterTree, OracleComp.construct_query_bind]
        cases kiCapStep nMax caps kq with
        | none => rfl
        | some caps' => exact bind_congr fun a => ih a caps'

theorem kiFilterTree_allGameQueriesShortWhere [BitCodec Pt] (ansG : KeyIndQuery S → ℕ)
    (nMax : ℕ) (dflt : β) (t : MpKIComp ℓ Pt S α) (caps : KiCaps)
    (K : α → KiCaps → MpKIComp ℓ Pt S β)
    (hK : ∀ a caps', AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S)
      (mprimAnsBudget ℓ) ansG nMax (fun _ => True) (K a caps')) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S)
      (mprimAnsBudget ℓ) ansG nMax (fun _ => True) (kiFilterTree nMax dflt t caps K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hK a caps
  | query_bind q mx ih =>
      rcases q with u | (mp | kq)
      · simp only [kiFilterTree, OracleComp.construct_query_bind]; exact fun v => ih v caps
      · simp only [kiFilterTree, OracleComp.construct_query_bind]; exact fun a _ => ih a caps
      · simp only [kiFilterTree, OracleComp.construct_query_bind]
        cases hSt : kiCapStep nMax caps kq with
        | none => simp [AllGameQueriesShortWhere]
        | some caps' =>
            simp only [AllGameQueriesShortWhere, OracleComp.construct_query_bind]
            exact ⟨trivial, (kiCapStep_le_and_dec hSt).1, fun a _ => ih a caps'⟩

/-- Pure `keyIndSpec S` counterpart of `kiFilterTree`. -/
private def kiFilterKI (nMax : ℕ) (dflt : β) (t : KIComp S α) :
    KiCaps → (α → KiCaps → KIComp S β) → KIComp S β :=
  t.construct (fun a caps K => K a caps) (fun q _ ih caps K => match q with
    | .inl u => (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) :
        KIComp S _) >>= fun v => ih v caps K
    | .inr kq => match kiCapStep nMax caps kq with
      | none => pure dflt
      | some caps' => (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) :
          KIComp S _) >>= fun a => ih a caps' K)

@[simp] private theorem kiFilterKI_pure (nMax : ℕ) (dflt : β) (a : α) (caps : KiCaps)
    (K : α → KiCaps → KIComp S β) :
    kiFilterKI (S := S) nMax dflt (pure a) caps K = K a caps := rfl

private theorem kiFilterKI_bind (nMax : ℕ) (dflt : γ) (t : KIComp S α)
    (f : α → KIComp S β) (caps : KiCaps) (K : β → KiCaps → KIComp S γ) :
    kiFilterKI (S := S) nMax dflt (t >>= f) caps K =
      kiFilterKI nMax dflt t caps (fun a caps' => kiFilterKI nMax dflt (f a) caps' K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => rfl
  | query_bind q mx ih =>
      rcases q with u | kq
      · simp only [bind_assoc, kiFilterKI, OracleComp.construct_query_bind]
        exact bind_congr fun v => ih v caps
      · simp only [bind_assoc, kiFilterKI, OracleComp.construct_query_bind]
        cases kiCapStep nMax caps kq with
        | none => rfl
        | some caps' => exact bind_congr fun a => ih a caps'

private theorem kiFilterKI_query_bind_inl (nMax : ℕ) (dflt : β) (u : ℕ)
    (mx : Fin (u + 1) → KIComp S α) (caps : KiCaps) (K : α → KiCaps → KIComp S β) :
    kiFilterKI (S := S) nMax dflt
      ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : KIComp S _) >>= mx)
      caps K =
      (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : KIComp S _) >>=
        fun v => kiFilterKI nMax dflt (mx v) caps K := rfl

private theorem kiFilterKI_query_bind_inr (nMax : ℕ) (dflt : β) (kq : KeyIndQuery S)
    (mx : KeyIndResponse → KIComp S α) (caps : KiCaps) (K : α → KiCaps → KIComp S β) :
    kiFilterKI (S := S) nMax dflt
      ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : KIComp S _) >>= mx)
      caps K =
      match kiCapStep nMax caps kq with
      | none => pure dflt
      | some caps' =>
          (liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inr kq)) : KIComp S _) >>=
            fun a => kiFilterKI nMax dflt (mx a) caps' K := rfl

private theorem kiFilterKI_of_probComp (nMax : ℕ) (dflt : β) (oa : ProbComp α)
    (caps : KiCaps) (K : α → KiCaps → KIComp S β) :
    kiFilterKI nMax dflt (liftM oa : KIComp S α) caps K =
      ((liftM oa : KIComp S α) >>= fun a => K a caps) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind u mx ih =>
      rw [liftM_bind, bind_assoc]
      change kiFilterKI nMax dflt
        ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : KIComp S _) >>=
          fun v => (liftM (mx v) : KIComp S α)) caps K = _
      rw [kiFilterKI_query_bind_inl]
      exact bind_congr fun v => ih v

private theorem kiFilterTree_simMPrimAdv [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    [BitCodec Pt] [Inhabited Pt] (MP : ModelPrimBundle ℓ Pt) (nMax : ℕ) (dflt : β)
    (t : MpKIComp ℓ Pt S α) (caps : KiCaps) (K : α → KiCaps → MpKIComp ℓ Pt S β) :
    simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (kiFilterTree nMax dflt t caps K) =
      kiFilterKI nMax dflt (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) t) caps
        (fun a caps' => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (K a caps')) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => rfl
  | query_bind q mx ih =>
      rcases q with u | (mp | kq)
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simMPrimAdv]
        change (liftM ((unifSpec + keyIndSpec S).query (.inl u)) >>= _) =
          kiFilterKI nMax dflt ((liftM ((unifSpec + keyIndSpec S).query (.inl u)) : KIComp S _) >>=
            fun v => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx v)) caps _
        rw [kiFilterKI_query_bind_inl]; exact bind_congr fun v => ih v caps
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simMPrimAdv]
        rw [kiFilterKI_bind]
        rcases mp with pq | spq <;> (simp only [kiFilterKI_of_probComp]; exact bind_congr fun a => ih a caps)
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind,
          simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, simMPrimAdv]
        change _ = kiFilterKI nMax dflt ((liftM ((unifSpec + keyIndSpec S).query (.inr kq)) : KIComp S _) >>=
          fun a => simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S)) (mx a)) caps _
        rw [kiFilterKI_query_bind_inr]
        cases kiCapStep nMax caps kq with
        | none => simp
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, simMPrimAdv]
            exact bind_congr fun a => ih a caps'

private theorem kiFilterKI_isQueryBoundP_aux (nMax : ℕ) (dflt : β) (idx : Fin 5)
    (P : (unifSpec + keyIndSpec S).Domain → Prop) [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u))
    (hPDec : ∀ caps caps' kq, kiCapStep nMax caps kq = some caps' →
      (P (.inr kq) → 0 < caps idx ∧ caps' idx = caps idx - 1) ∧ caps' idx ≤ caps idx)
    (t : KIComp S α) (caps : KiCaps) (K : α → KiCaps → KIComp S β)
    (hK : ∀ a caps', IsQueryBoundP (K a caps') P (caps' idx)) :
    IsQueryBoundP (kiFilterKI nMax dflt t caps K) P (caps idx) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hK a caps
  | query_bind q mx ih =>
      rcases q with u | kq
      · simp only [kiFilterKI, OracleComp.construct_query_bind, isQueryBoundP_query_bind_iff,
          hPUnif u, not_false_eq_true, true_or, ↓reduceIte, true_and]
        exact fun v => ih v caps
      · simp only [kiFilterKI, OracleComp.construct_query_bind]
        cases hSt : kiCapStep nMax caps kq with
        | none => exact isQueryBoundP_pure _ _ _
        | some caps' =>
            obtain ⟨hDec, hLe⟩ := hPDec caps caps' kq hSt
            rw [isQueryBoundP_query_bind_iff]
            by_cases hP : P (.inr kq)
            · obtain ⟨hPos, hEq⟩ := hDec hP
              simp only [hP, not_true_eq_false, false_or, ↓reduceIte]
              exact ⟨hPos, fun a => hEq ▸ ih a caps'⟩
            · simp only [hP, not_false_eq_true, true_or, ↓reduceIte, true_and]
              exact fun a => isQueryBoundP_mono_nat (ih a caps') hLe

private theorem kiFilterKI_queryBounded (b_ki : QueryBudget) (nMax : ℕ) (t : KIComp S Bool) :
    QueryBounded (⟨kiFilterKI nMax false t (kiInitCaps S b_ki) (fun b _ => pure b)⟩ :
      KeyIndAdversary S) b_ki := by
  have hAux : ∀ (idx : Fin 5) (P : (unifSpec + keyIndSpec S).Domain → Prop) [DecidablePred P],
      (∀ u, ¬ P (.inl u)) →
      (∀ caps caps' kq, kiCapStep nMax caps kq = some caps' →
        (P (.inr kq) → 0 < caps idx ∧ caps' idx = caps idx - 1) ∧ caps' idx ≤ caps idx) →
      IsQueryBoundP (kiFilterKI nMax false t (kiInitCaps S b_ki) (fun b _ => pure b)) P
        (kiInitCaps S b_ki idx) := fun idx P _ hU hD =>
    kiFilterKI_isQueryBoundP_aux nMax false idx P hU hD t _ _ fun _ _ => isQueryBoundP_pure _ _ _
  refine ⟨
    isQueryBoundP_mono_nat (hAux 2 isKeyIndRoQuery (fun _ => by simp [isKeyIndRoQuery])
      fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.1, (kiCapStep_le_and_dec h).2.2.2.1 2⟩) (Nat.min_le_left _ _),
    isQueryBoundP_mono_nat (hAux 3 isKeyIndSendQuery (fun _ => by simp [isKeyIndSendQuery])
      fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.2.2.1, (kiCapStep_le_and_dec h).2.2.2.1 3⟩) (Nat.min_le_left _ _),
    isQueryBoundP_mono_nat (hAux 4 isKeyIndRecvQuery (fun _ => by simp [isKeyIndRecvQuery])
      fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.2.2.2, (kiCapStep_le_and_dec h).2.2.2.1 4⟩) (Nat.min_le_left _ _),
    hAux 0 (fun q => isGameQuery q = true) (fun _ => by simp [isGameQuery])
      fun _ _ _ h => ⟨fun _ => ⟨(kiCapStep_le_and_dec h).2.1, (kiCapStep_le_and_dec h).2.2.1⟩,
        (kiCapStep_le_and_dec h).2.2.2.1 0⟩,
    isQueryBoundP_mono_nat (hAux 1 isKeyIndOnlineQuery (fun _ => by simp [isKeyIndOnlineQuery])
      fun _ _ _ h => ⟨(kiCapStep_le_and_dec h).2.2.2.2.2.1, (kiCapStep_le_and_dec h).2.2.2.1 1⟩) (Nat.min_le_left _ _)⟩

private theorem kiFilterKI_allQueriesFit (nMax : ℕ) (dflt : β) (t : KIComp S α) (caps : KiCaps)
    (K : α → KiCaps → KIComp S β) (hK : ∀ a caps', AllQueriesFit nMax (K a caps')) :
    AllQueriesFit nMax (kiFilterKI nMax dflt t caps K) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hK a caps
  | query_bind q mx ih =>
      rcases q with u | kq
      · simp only [kiFilterKI, OracleComp.construct_query_bind, AllQueriesFit]
        exact fun v => ih v caps
      · simp only [kiFilterKI, OracleComp.construct_query_bind]
        cases hSt : kiCapStep nMax caps kq with
        | none => simp [AllQueriesFit]
        | some caps' =>
            simp only [AllQueriesFit, OracleComp.construct_query_bind]
            exact ⟨(kiCapStep_le_and_dec hSt).1, fun a => ih a caps'⟩

private theorem kiFilterKI_eq_id_of_bounds (nMax : ℕ) (dflt : Bool) (oa : KIComp S Bool)
    (caps : KiCaps)
    (hTot : IsQueryBoundP oa (fun q => isGameQuery q = true) (caps 0))
    (hOn : IsQueryBoundP oa isKeyIndOnlineQuery (caps 1))
    (hRo : IsQueryBoundP oa isKeyIndRoQuery (caps 2))
    (hSend : IsQueryBoundP oa isKeyIndSendQuery (caps 3))
    (hRecv : IsQueryBoundP oa isKeyIndRecvQuery (caps 4))
    (hFit : AllGameQueriesFit nMax oa) :
    kiFilterKI nMax dflt oa caps (fun b _ => pure b) = oa := by
  induction oa using OracleComp.inductionOn generalizing caps with
  | pure b => rfl
  | query_bind q mx ih =>
      rw [isQueryBoundP_query_bind_iff] at hTot hOn hRo hSend hRecv
      rcases q with u | kq
      · simp only [isGameQuery, isKeyIndOnlineQuery, isKeyIndRoQuery, isKeyIndSendQuery,
          isKeyIndRecvQuery, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte,
          true_and] at hTot hOn hRo hSend hRecv
        simp only [AllGameQueriesFit, kiFilterKI, OracleComp.construct_query_bind] at hFit ⊢
        exact bind_congr fun v => ih v caps (hTot v) (hOn v) (hRo v) (hSend v) (hRecv v) (hFit v)
      · simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
        obtain ⟨hLen, hFit'⟩ := hFit
        have hG : isGameQuery (Sum.inr kq : (unifSpec + keyIndSpec S).Domain) = true := rfl
        simp only [hG, not_true_eq_false, false_or, ↓reduceIte] at hTot
        simp only [kiFilterKI, OracleComp.construct_query_bind]
        have hAt : ∀ {P : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred P] {k : ℕ},
            (¬ P (.inr kq) ∨ 0 < k) ∧ (∀ a, IsQueryBoundP (mx a) P (if P (.inr kq) then k - 1 else k)) →
            (P (.inr kq) → 0 < k ∧ ∀ a, IsQueryBoundP (mx a) P (k - 1)) ∧
            (¬ P (.inr kq) → ∀ a, IsQueryBoundP (mx a) P k) := fun {_} _ _ h =>
          ⟨fun hp => ⟨by simpa [hp] using h.1, fun a => by simpa [hp] using h.2 a⟩,
           fun hp a => by simpa [hp] using h.2 a⟩
        have hDisj : (isKeyIndRoQuery (.inr kq) →
              ¬ isKeyIndOnlineQuery (.inr kq) ∧ ¬ isKeyIndSendQuery (.inr kq) ∧ ¬ isKeyIndRecvQuery (.inr kq)) ∧
            (¬ isKeyIndRoQuery (.inr kq) → isKeyIndOnlineQuery (.inr kq)) ∧
            (isKeyIndSendQuery (.inr kq) → ¬ isKeyIndRecvQuery (.inr kq)) := by
          cases kq <;> simp [isKeyIndRoQuery, isKeyIndOnlineQuery, isKeyIndSendQuery, isKeyIndRecvQuery]
        have hStep : ∃ caps' : KiCaps, kiCapStep nMax caps kq = some caps' ∧
            ∀ a, IsQueryBoundP (mx a) (fun q => isGameQuery q = true) (caps' 0) ∧
              IsQueryBoundP (mx a) isKeyIndOnlineQuery (caps' 1) ∧
              IsQueryBoundP (mx a) isKeyIndRoQuery (caps' 2) ∧
              IsQueryBoundP (mx a) isKeyIndSendQuery (caps' 3) ∧
              IsQueryBoundP (mx a) isKeyIndRecvQuery (caps' 4) := by
          unfold kiCapStep; simp only [hLen, ↓reduceIte]
          split_ifs with hZ0 hRo' hZ2 hZ1 hSnd' hZ3 hRcv' hZ4
          · exact absurd hTot.1 (by omega)
          · have := ((hAt hRo).1 hRo').1; simp only [Function.update_of_ne (by decide : (2 : Fin 5) ≠ 0)] at hZ2; omega
          · exact ⟨_, rfl, fun a => ⟨by simpa using hTot.2 a, by simpa using (hAt hOn).2 (hDisj.1 hRo').1 a,
              by simpa using ((hAt hRo).1 hRo').2 a, by simpa using (hAt hSend).2 (hDisj.1 hRo').2.1 a,
              by simpa using (hAt hRecv).2 (hDisj.1 hRo').2.2 a⟩⟩
          · have := ((hAt hOn).1 (hDisj.2.1 hRo')).1; simp only [Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0)] at hZ1; omega
          · have := ((hAt hSend).1 hSnd').1; simp only [Function.update_of_ne (by decide : (3 : Fin 5) ≠ 1), Function.update_of_ne (by decide : (3 : Fin 5) ≠ 0)] at hZ3; omega
          · exact ⟨_, rfl, fun a => ⟨by simpa using hTot.2 a, by simpa using ((hAt hOn).1 (hDisj.2.1 hRo')).2 a,
              by simpa using (hAt hRo).2 hRo' a, by simpa using ((hAt hSend).1 hSnd').2 a,
              by simpa using (hAt hRecv).2 (hDisj.2.2 hSnd') a⟩⟩
          · have := ((hAt hRecv).1 hRcv').1; simp only [Function.update_of_ne (by decide : (4 : Fin 5) ≠ 1), Function.update_of_ne (by decide : (4 : Fin 5) ≠ 0)] at hZ4; omega
          all_goals exact ⟨_, rfl, fun a => ⟨by simpa using hTot.2 a, by simpa using ((hAt hOn).1 (hDisj.2.1 hRo')).2 a,
            by simpa using (hAt hRo).2 hRo' a, by simpa using (hAt hSend).2 hSnd' a,
            by first | simpa using ((hAt hRecv).1 hRcv').2 a | simpa using (hAt hRecv).2 hRcv' a⟩⟩
        obtain ⟨caps', hSt, hNext⟩ := hStep; rw [hSt]
        exact bind_congr fun a =>
          let ⟨b0, b1, b2, b3, b4⟩ := hNext a; ih a caps' b0 b1 b2 b3 b4 (hFit' a)

end FilterDefs

/-! ### 2B. Stage-2 Semantic Evaluator (`kindUnfilteredLoop`, `kindUnfilteredEval`, `kiKindEval`) -/

section Stage2Eval
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}

/-- Unfiltered Stage-2 `R_kind` handle loop with `(qTot, c0, c1)` enforcement and `outBits = []`
abort semantics. -/
@[expose] def kindUnfilteredLoop (w nIO : ℕ) (R : OracleRAMTransducer) :
    MpBhComp ℓ Pt S Bool → ℕ → ℕ → ℕ → RAMSnapshot R.r →
    MpKIComp ℓ Pt S (Option (Bool × RAMSnapshot R.r))
  | oa => oa.construct (fun b _ _ _ snap => pure (some (b, snap)))
      (fun q _ ih fuel c0 c1 snap => match q with
        | .inl u => (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
            (.inl u)) : MpKIComp ℓ Pt S _) >>= fun v => ih v fuel c0 c1 snap
        | .inr (.inl mp) => (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S))
            (.inr (.inl mp))) : MpKIComp ℓ Pt S _) >>= fun a => ih a fuel c0 c1 snap
        | .inr (.inr gq) => match fuel with
          | 0 => pure none
          | fuel' + 1 =>
              if (BitCodec.encode gq).length ≤ nIO ∧
                  (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) then
                let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
                let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                  R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                  (BitCodec.encode gq) >>= fun res =>
                if res.1 = [] then pure none
                else ih ((bhGame S ℓ).decR gq res.1) fuel' c0' c1' res.2
              else pure none)

/-- Unfiltered Stage-2 `R_kind` evaluator (init → `kindUnfilteredLoop` → finish). -/
@[expose] def kindUnfilteredEval (w nIO : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ)
    (oa : MpBhComp ℓ Pt S Bool) : MpKIComp ℓ Pt S Bool :=
  evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.initP R.tInit
      (RAMSnapshot.empty R.r) [] >>= fun res₀ =>
  kindUnfilteredLoop w nIO R oa qTot cnt0 cnt1 res₀.2 >>= fun res =>
  match res with
  | none => pure false
  | some (bOut, snapF) =>
      evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.finishP R.tFin
          snapF [bOut] >>= fun resF => pure (decodeOrDefault false resF.1)

private theorem kindUnfilteredLoop_query_bind_inl (w nIO : ℕ) (R : OracleRAMTransducer) (u : ℕ)
    (mx : Fin (u + 1) → MpBhComp ℓ Pt S Bool) (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) :
    kindUnfilteredLoop w nIO R
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u)) :
        MpBhComp ℓ Pt S _) >>= mx) fuel c0 c1 snap =
      (liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)) (.inl u)) :
        MpKIComp ℓ Pt S _) >>= fun v => kindUnfilteredLoop w nIO R (mx v) fuel c0 c1 snap := rfl

private theorem kindUnfilteredLoop_query_bind_inr (w nIO : ℕ) (R : OracleRAMTransducer)
    (gq : (BhGA S ℓ).Domain) (mx : (BhGA S ℓ).Range gq → MpBhComp ℓ Pt S Bool)
    (fuel c0 c1 : ℕ) (snap : RAMSnapshot R.r) :
    kindUnfilteredLoop w nIO R
      ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inr (.inr gq))) :
        MpBhComp ℓ Pt S _) >>= mx) fuel c0 c1 snap =
      match fuel with
      | 0 => pure none
      | fuel' + 1 =>
          if (BitCodec.encode gq).length ≤ nIO ∧
              (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) then
            let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
            let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
            evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
              R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
              (BitCodec.encode gq) >>= fun res =>
            if res.1 = [] then pure none
            else kindUnfilteredLoop w nIO R (mx ((bhGame S ℓ).decR gq res.1)) fuel' c0' c1' res.2
          else pure none := rfl

/-- 5-cap + `nMax`-filtered Stage-2 `R_kind` evaluator. -/
@[expose] def kiKindEval (w nIO nMax : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ)
    (caps : KiCaps) (oa : MpBhComp ℓ Pt S Bool) : MpKIComp ℓ Pt S Bool :=
  kiFilterTree nMax false (kindUnfilteredEval w nIO R qTot cnt0 cnt1 oa) caps (fun b _ => pure b)

theorem kiKindEval_allGameQueriesShortWhere (ansG : KeyIndQuery S → ℕ)
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ) (caps : KiCaps)
    (oa : MpBhComp ℓ Pt S Bool) :
    AllGameQueriesShortWhere (MPrimGA ℓ Pt) (keyIndSpec S) (mprimAnsBudget ℓ) ansG nMax
      (fun _ => True) (kiKindEval w nIO nMax R qTot cnt0 cnt1 caps oa) :=
  kiFilterTree_allGameQueriesShortWhere ansG nMax false _ caps _
    (fun _ _ => by simp [AllGameQueriesShortWhere])

theorem kiKindEval_queryBounded_and_fit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimBundle ℓ Pt) (b_ki : QueryBudget) (w nIO nMax : ℕ)
    (R : OracleRAMTransducer) (qTot cnt0 cnt1 : ℕ) (oa : MpBhComp ℓ Pt S Bool) :
    let B : KeyIndAdversary S :=
      ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (kiKindEval w nIO nMax R qTot cnt0 cnt1 (kiInitCaps S b_ki) oa)⟩
    QueryBounded B b_ki ∧ AllQueriesFit nMax B.run := by
  dsimp only [kiKindEval]; rw [kiFilterTree_simMPrimAdv]
  exact ⟨by simpa only [simulateQ_pure] using kiFilterKI_queryBounded b_ki nMax _,
    by simpa only [simulateQ_pure] using
      kiFilterKI_allQueriesFit nMax false _ (kiInitCaps S b_ki) (fun b _ => pure b)
        (fun _ _ => by simp [AllQueriesFit])⟩

end Stage2Eval

/-! ### 2C. `MPrimGA` Query-Count Bound from `KindChainWithin` -/

section RamMonoKI
variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem simulateQ_restrictAnsAt_inl_ki (ansB : spec.Domain → ℕ) (u : ℕ) :
    simulateQ (restrictAnsAt (spec := spec) ansB)
      (query (spec := unifSpec + spec) (.inl u) : OracleComp _ _) =
      (query (spec := unifSpec + specAnsAt spec ansB) (.inl u) : OracleComp _ _) := rfl

private theorem simulateQ_restrictAnsAt_inr_ki (ansB : spec.Domain → ℕ) (q : spec.Domain) :
    simulateQ (restrictAnsAt (spec := spec) ansB)
      (query (spec := unifSpec + spec) (.inr q) : OracleComp _ _) =
      Subtype.val <$> (query (spec := unifSpec + specAnsAt spec ansB) (.inr q) : OracleComp _ _) := rfl

private theorem supportAnsAt_mono_ans_ki {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {α : Type} (oa : OracleComp (unifSpec + spec) α) {x : α}
    (hx : x ∈ supportAnsAt (spec := spec) ans₁ oa) :
    x ∈ supportAnsAt (spec := spec) ans₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hx
  | query_bind q mx ih =>
      unfold supportAnsAt at hx ⊢
      rw [simulateQ_bind, mem_support_bind_iff] at hx ⊢
      obtain ⟨v, hv, h2⟩ := hx
      rcases q with u | s
      · exact ⟨v, hv, ih v h2⟩
      · change v ∈ support (simulateQ (restrictAnsAt (spec := spec) ans₁)
            (query (spec := unifSpec + spec) (.inr s) : OracleComp _ _)) at hv
        rw [simulateQ_restrictAnsAt_inr_ki, support_map, Set.mem_image] at hv
        obtain ⟨⟨a', hSh⟩, _, rfl⟩ := hv
        refine ⟨a', ?_, ih a' h2⟩
        change a' ∈ support (simulateQ (restrictAnsAt (spec := spec) ans₂)
            (query (spec := unifSpec + spec) (.inr s) : OracleComp _ _))
        rw [simulateQ_restrictAnsAt_inr_ki, support_map, Set.mem_image]
        have := hLe s; exact ⟨⟨a', le_trans hSh (by bound_solve)⟩, by simp, rfl⟩

private theorem ramRunHaltsAt_mono_ans_ki {r w T Q Sp : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q)
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop} :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T Q Sp ans₂ memOK post fuel c →
      ramRunHaltsAt spec w p T Q Sp ans₁ memOK post fuel c
  | 0, _, hH => hH
  | _ + 1, _, ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1, h2, h3, h4, h5, fun st hst => by
        have h' := h6 st (supportAnsAt_mono_ans_ki hLe _ hst)
        cases st with | next _ => exact ramRunHaltsAt_mono_ans_ki hLe h' | _ => exact h'⟩

private theorem ramMPrimCountAt_mono_ans_ki {r w T : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel c_rem : ℕ} {c : RAMCfg r},
      ramMPrimCountAt spec w p T ans₂ fuel c_rem c → ramMPrimCountAt spec w p T ans₁ fuel c_rem c
  | 0, _, _, _ => trivial
  | _ + 1, _, c, hCnt => fun st hst => by
      have h' := hCnt st (supportAnsAt_mono_ans_ki hLe _ hst)
      rcases st with c' | _ | _
      · rcases hp : p[c.pc]? with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp only [hp] at h' ⊢
        all_goals try exact ramMPrimCountAt_mono_ans_ki hLe h'
        split_ifs at h' ⊢
        · exact ⟨h'.1, ramMPrimCountAt_mono_ans_ki hLe h'.2⟩
        · exact ramMPrimCountAt_mono_ans_ki hLe h'
      all_goals trivial

private theorem ramMPrimWordsAt_mono_ans_ki {r w T : ℕ} {p : RAMProgram r}
    {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel W_rem : ℕ} {c : RAMCfg r},
      ramMPrimWordsAt spec w p T ans₂ fuel W_rem c → ramMPrimWordsAt spec w p T ans₁ fuel W_rem c
  | 0, _, _, _ => trivial
  | _ + 1, _, c, hW => fun st hst => by
      have h' := hW st (supportAnsAt_mono_ans_ki hLe _ hst)
      rcases st with c' | _ | _
      · rcases hp : p[c.pc]? with _ | (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> simp only [hp] at h' ⊢
        all_goals try exact ramMPrimWordsAt_mono_ans_ki hLe h'
        split_ifs at h' ⊢
        · exact ⟨h'.1, ramMPrimWordsAt_mono_ans_ki hLe h'.2⟩
        · exact ramMPrimWordsAt_mono_ans_ki hLe h'
      all_goals trivial

private theorem ramCanonQueriesWhere_mono_ans_ki {r w T : ℕ} {p : RAMProgram r}
    {qBufOK : ℕ → List Bool → Prop} {ans₁ ans₂ : spec.Domain → ℕ} (hLe : ∀ q, ans₁ q ≤ ans₂ q) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramCanonQueriesWhere spec w qBufOK p T ans₂ fuel c →
      ramCanonQueriesWhere spec w qBufOK p T ans₁ fuel c
  | 0, _, _ => trivial
  | _ + 1, _, ⟨h1, h2⟩ =>
      ⟨h1, fun st hst => by
        have h' := h2 st (supportAnsAt_mono_ans_ki hLe _ hst)
        cases st with | next _ => exact ramCanonQueriesWhere_mono_ans_ki hLe h' | _ => trivial⟩

private theorem ramStepWithin_pure_mono_ki {r w T₁ T₂ : ℕ} {p : RAMProgram r} {c : RAMCfg r}
    {st : RAMStep r} (hLe : T₁ ≤ T₂)
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T₁ p c = pure st) (hNF : st ≠ .fault) :
    ramStepWithin (spec := spec) w RAMMacros.none T₂ p c = pure st := by
  unfold ramStepWithin at hSW ⊢
  cases hp : p[c.pc]? with
  | none => simp only [hp] at hSW; injection hSW with hEq; exact absurd hEq.symm hNF
  | some ins =>
      simp only [hp] at hSW ⊢
      split_ifs at hSW with h1
      · simp only [le_trans h1 hLe, ↓reduceIte]
        cases hRS : ramStep (spec := spec) w RAMMacros.none p c with
        | pure s =>
            have hP : (PFunctor.FreeM.pure s : OracleComp (unifSpec + spec) (RAMStep r)) = pure s := rfl
            rw [hRS] at hSW; rw [hP, pure_bind] at hSW ⊢
            cases s with
            | fault => dsimp only at hSW; injection hSW with hEq; exact absurd hEq.symm hNF
            | _ =>
                dsimp only at hSW ⊢
                split_ifs at hSW with h2
                · simp only [le_trans h2 hLe, ↓reduceIte]; exact hSW
                · injection hSW with hEq; exact absurd hEq.symm hNF
        | queryBind q mx => rw [hRS] at hSW; cases hSW
      · injection hSW with hEq; exact absurd hEq.symm hNF

private theorem ramExec_eq_of_time_mono_ki {r w T₁ T₂ Q Sp : ℕ} {p : RAMProgram r}
    {ansB : spec.Domain → ℕ} {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    (hLe : T₁ ≤ T₂) :
    ∀ {fuel : ℕ} {c : RAMCfg r},
      ramRunHaltsAt spec w p T₁ Q Sp ansB memOK post fuel c →
      simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T₂ c) =
      simulateQ (restrictAnsAt (spec := spec) ansB) (ramExec (spec := spec) w p T₁ c)
  | 0, _, hH => False.elim hH
  | _ + 1, c, hH => by
      have hNoFault : ∀ {st : RAMStep r},
          ramStepWithin (spec := spec) w RAMMacros.none T₁ p c = pure st → st ≠ .fault :=
        fun hSW hEq => hH.2.2.2.2.2 .fault (by rw [hEq] at hSW; rw [hSW]; simp [supportAnsAt])
      have hLt₁ : c.time < T₁ := by
        by_contra hGe
        exact hNoFault (Computational.Proofs.WordRAM.Link.NativeRelocCap.ramStepWithin_eq_fault_of_le
          (Nat.le_of_not_lt hGe)) rfl
      rw [ramExec_step w p T₂ c (lt_of_lt_of_le hLt₁ hLe), ramExec_step w p T₁ c hLt₁,
        simulateQ_bind, simulateQ_bind]
      have hStepEq :
          simulateQ (restrictAnsAt (spec := spec) ansB) (ramStepWithin (spec := spec) w RAMMacros.none T₂ p c) =
          simulateQ (restrictAnsAt (spec := spec) ansB) (ramStepWithin (spec := spec) w RAMMacros.none T₁ p c) := by
        have hpc_lt := Computational.Proofs.WordRAM.Link.TransducerLink2.pc_lt_length_of_ramRunHaltsAt spec hH
        have hp_eq : p[c.pc]? = some p[c.pc] := List.getElem?_eq_getElem hpc_lt
        cases hIns : p[c.pc] with
        | query ptr len outR outLen =>
            have hp : p[c.pc]? = some (.query ptr len outR outLen) := hIns ▸ hp_eq
            have h1 : c.time + (1 + wordsFor w (c.data.regs len)) ≤ T₁ := by
              by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h]) rfl
            have hFitIn : Fits w (c.data.regs ptr + wordsFor w (c.data.regs len)) := by
              by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h1, h]) rfl
            cases hDec : BitCodec.decode (α := spec.Domain)
                (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
            | none => exact False.elim (hNoFault (by
                unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h1, hFitIn, hDec]) rfl)
            | some qr =>
                rcases qr with ⟨q, rem⟩
                unfold ramStepWithin ramStep
                simp only [hp, ramInstrPreCost, h1, le_trans h1 hLe, hFitIn, hDec, ↓reduceIte,
                  simulateQ_bind, simulateQ_restrictAnsAt_inr_ki, map_eq_bind_pure_comp,
                  bind_assoc, Function.comp_apply, pure_bind]
                refine bind_congr fun a => ?_
                let bits := BitCodec.encode (⟨q, a.1⟩ : Σ q', spec.Range q')
                have hCond : Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length) ∧
                    c.time + 1 + wordsFor w (c.data.regs len) + (packBits w bits).length ≤ T₁ := by
                  by_contra hBad
                  refine hH.2.2.2.2.2 .fault ?_
                  unfold supportAnsAt ramStepWithin ramStep
                  simp only [hp, ramInstrPreCost, h1, hFitIn, hDec, ↓reduceIte, bind_assoc,
                    simulateQ_bind, simulateQ_restrictAnsAt_inr_ki, map_eq_bind_pure_comp,
                    Function.comp_apply, pure_bind, mem_support_bind_iff]
                  refine ⟨a, by simp, ?_⟩
                  by_cases hF1 : Fits w bits.length ∧ Fits w (c.data.regs outR + (packBits w bits).length)
                  · simp [bits, hF1.1, hF1.2, show ¬ (c.time + 1 + wordsFor w (c.data.regs len) +
                      (packBits w bits).length ≤ T₁) from fun hT => hBad ⟨hF1.1, hF1.2, hT⟩]
                  · simp [bits, hF1]
                simp only [bits, hCond.1, hCond.2.1, and_self, ↓reduceIte, simulateQ_pure, pure_bind,
                  hCond.2.2, le_trans hCond.2.2 hLe]
        | rand d s =>
            have hp : p[c.pc]? = some (.rand d s) := hIns ▸ hp_eq
            have h1 : c.time + 1 ≤ T₁ := by
              by_contra h; exact hNoFault (by unfold ramStepWithin ramStep; simp [hp, ramInstrPreCost, h]) rfl
            unfold ramStepWithin ramStep
            simp only [hp, ramInstrPreCost, h1, le_trans h1 hLe, ↓reduceIte, bind_assoc, simulateQ_bind,
              simulateQ_restrictAnsAt_inl_ki]
            exact bind_congr fun v => by split_ifs <;> simp only [simulateQ_pure, pure_bind, h1, le_trans h1 hLe, ↓reduceIte]
        | _ =>
            have hPure : ∃ st : RAMStep r, ramStepWithin (spec := spec) w RAMMacros.none T₁ p c = pure st := by
              rw [hIns] at hp_eq; unfold ramStepWithin ramStep
              cases hIns' : p[c.pc] <;> simp [hIns] at hIns'
              simp only [hp_eq]; repeat (first | exact ⟨_, rfl⟩ | split_ifs | simp only [pure_bind])
            obtain ⟨st, hSW⟩ := hPure
            rw [ramStepWithin_pure_mono_ki hLe hSW (hNoFault hSW), hSW]
      rw [hStepEq]
      refine bind_congr_of_forall_mem_support _ fun st hst => ?_
      have hH' := hH.2.2.2.2.2 st hst
      cases st with
      | next _ => exact ramExec_eq_of_time_mono_ki hLe hH'
      | halt _ _ => rfl
      | fault => exact False.elim hH'

end RamMonoKI

section MPrimBound
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}

local notation:max "KIW" => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "BhW" => MPrimGA ℓ Pt + BhGA S ℓ
local notation:max "BhAns" => ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
local notation:max "IsMP" => fun q => q matches .inr (.inl _)

private theorem kiFilterTree_mprim_bound {α β : Type} {ansG : KeyIndQuery S → ℕ}
    {P : (unifSpec + specAnsAt KIW (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop} [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u)) (hPGame : ∀ kq, ¬ P (.inr (.inr kq)))
    (nMax : ℕ) (dflt : β) (t : MpKIComp ℓ Pt S α) (caps : KiCaps)
    (K : α → KiCaps → MpKIComp ℓ Pt S β) {c₁ c₂ : ℕ}
    (ht : IsQueryBoundP (simulateQ (restrictAnsAt (spec := KIW) (ansBudgetSum (mprimAnsBudget ℓ) ansG)) t) P c₁)
    (hK : ∀ a ∈ support (simulateQ (restrictAnsAt (spec := KIW) (ansBudgetSum (mprimAnsBudget ℓ) ansG)) t), ∀ caps',
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := KIW) (ansBudgetSum (mprimAnsBudget ℓ) ansG)) (K a caps')) P c₂) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := KIW) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
      (kiFilterTree nMax dflt t caps K)) P (c₁ + c₂) := by
  let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansG
  induction t using OracleComp.inductionOn generalizing caps c₁ with
  | pure a => exact isQueryBoundP_mono_nat (hK a (by simp only [simulateQ_pure]; supp_solve) caps) (Nat.le_add_left c₂ c₁)
  | query_bind q mx ih =>
      have hKLift : ∀ (v : (unifSpec + KIW).Range q),
          v ∈ support (simulateQ (restrictAnsAt (spec := KIW) ansB) (query (spec := unifSpec + KIW) q : MpKIComp ℓ Pt S _)) →
          ∀ a ∈ support (simulateQ (restrictAnsAt (spec := KIW) ansB) (mx v)), ∀ caps',
          IsQueryBoundP (simulateQ (restrictAnsAt (spec := KIW) ansB) (K a caps')) P c₂ :=
        fun v hv a ha => hK a (by rw [simulateQ_bind]; supp_solve)
      rcases q with u | (mp | kq)
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt] at ht ⊢
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inl u)) >>= _) P c₁ at ht
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inl u)) >>= _) P (c₁ + c₂)
        rw [isQueryBoundP_query_bind_iff] at ht ⊢
        simp only [hPUnif u, not_false_eq_true, true_or, ↓reduceIte, true_and] at ht ⊢
        exact fun v => ih v caps (ht v) (hKLift v (by simp [restrictAnsAt]))
      · simp only [kiFilterTree, OracleComp.construct_query_bind, simulateQ_bind, simulateQ_query,
          OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp,
          bind_assoc, Function.comp_apply, pure_bind] at ht ⊢
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inl mp))) >>= _) P c₁ at ht
        change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inl mp))) >>= _) P (c₁ + c₂)
        rw [isQueryBoundP_query_bind_iff] at ht ⊢
        by_cases hP : P (.inr (.inl mp))
        · simp only [hP, not_true_eq_false, false_or, ↓reduceIte] at ht ⊢
          exact ⟨by omega, fun a => by rw [show c₁ + c₂ - 1 = (c₁ - 1) + c₂ by omega]; exact ih a.1 caps (ht.2 a) (hKLift a.1 (by simp [restrictAnsAt]))⟩
        · simp only [hP, not_false_eq_true, true_or, ↓reduceIte, true_and] at ht ⊢
          exact fun a => ih a.1 caps (ht a) (hKLift a.1 (by simp [restrictAnsAt]))
      · simp only [kiFilterTree, OracleComp.construct_query_bind]
        cases kiCapStep nMax caps kq with
        | none => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
        | some caps' =>
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at ht ⊢
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inr kq))) >>= _) P c₁ at ht
            change IsQueryBoundP (liftM ((unifSpec + specAnsAt _ ansB).query (.inr (.inr kq))) >>= _) P (c₁ + c₂)
            rw [isQueryBoundP_query_bind_iff] at ht ⊢
            simp only [hPGame kq, not_false_eq_true, true_or, ↓reduceIte, true_and] at ht ⊢
            exact fun a => ih a.1 caps' (ht a) (hKLift a.1 (by simp [restrictAnsAt]))

private theorem evalRAMPhase_mprim_bound_and_post_ki {r w T_act T_decl Q Sp c_mp : ℕ}
    {p : RAMProgram r} {ansG : KeyIndQuery S → ℕ}
    (hAnsLe : ∀ kq, ansG kq ≤ 2 ^ 20)
    (hNE : ShortAnsNonemptyAt KIW (ansBudgetSum (mprimAnsBudget ℓ) ansG))
    {memOK : Finset ℕ → Prop} {post : List Bool → RAMSnapshot r → Prop}
    {snap : RAMSnapshot r} {bs : List Bool} (hTLe : T_act ≤ T_decl)
    (hHalts : RAMPhaseHaltsStepAt KIW w p T_act Q Sp (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) memOK post snap bs)
    (hCnt : RAMPhaseMPrimCountAt KIW w p T_act c_mp (ansBudgetSum (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => 2 ^ 20)) snap bs)
    {P : (unifSpec + specAnsAt KIW (ansBudgetSum (mprimAnsBudget ℓ) ansG)).Domain → Prop} [DecidablePred P]
    (hPUnif : ∀ u, ¬ P (.inl u)) (hPGame : ∀ kq, ¬ P (.inr (.inr kq))) :
    let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansG
    let phase := simulateQ (restrictAnsAt (spec := KIW) ansB) (evalRAMPhase (spec := KIW) w RAMMacros.none p T_decl snap bs)
    IsQueryBoundP phase P c_mp ∧ ∀ res ∈ support phase, post res.1 res.2 := by
  intro ansB phase
  have hLeB : ∀ q, ansB q ≤ ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20) q :=
    fun | .inl _ => le_rfl | .inr kq => hAnsLe kq
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts; have hH_ans := ramRunHaltsAt_mono_ans_ki hLeB hH₀
  have hPhaseEq : phase =
      ((fun o => match o with | some (out, cEnd) => (out, ⟨cEnd.data, cEnd.touched⟩) | none => ([], RAMSnapshot.empty r)) <$>
        simulateQ (restrictAnsAt (spec := KIW) ansB) (ramExec (spec := KIW) w p T_act c₀)) := by
    dsimp only [phase]; unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]
    simp only [simulateQ_bind, map_eq_bind_pure_comp]; rw [ramExec_eq_of_time_mono_ki hTLe hH_ans]
    exact bind_congr fun o => by cases o <;> simp
  refine ⟨by rw [hPhaseEq, isQueryBoundP_map_iff]
             exact aflIsQueryBoundP_of_ramMPrimCountAt hNE hPUnif hPGame hH_ans (ramMPrimCountAt_mono_ans_ki hLeB (hCnt c₀ hLoad)),
    fun res hRes => by
      rw [hPhaseEq, support_map, Set.mem_image] at hRes; obtain ⟨o, ho, rfl⟩ := hRes
      obtain ⟨out, cEnd, rfl, hPost⟩ := support_restrictAnsAt_ramExec_of_halts hH_ans o ho
      exact hPost⟩

private theorem zeroMPrim_query_bind_step {q : (unifSpec + BhW).Domain} {mx : (unifSpec + BhW).Range q → MpBhComp ℓ Pt S Bool}
    (hZ : IsQueryBoundP (simulateQ (restrictAnsAt (spec := BhW) BhAns) (OracleSpec.query q >>= mx)) IsMP 0) :
    match q with
    | .inl _ => ∀ v, IsQueryBoundP (simulateQ (restrictAnsAt (spec := BhW) BhAns) (mx v)) IsMP 0
    | .inr (.inl _) => False
    | .inr (.inr gq) => ∀ a : { a : (BhGA S ℓ).Range gq // ShortAnsAt BhW BhAns (.inr gq) a },
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := BhW) BhAns) (mx a.1)) IsMP 0 := by
  let specBh := unifSpec + specAnsAt BhW BhAns
  rcases q with u | (mp | gq)
  · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, restrictAnsAt] at hZ
    change IsQueryBoundP ((liftM (specBh.query (.inl u)) : OracleComp _ _) >>= _) _ 0 at hZ
    rw [isQueryBoundP_query_bind_iff] at hZ; simpa using hZ
  · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZ
    change IsQueryBoundP ((liftM (specBh.query (.inr (.inl mp))) : OracleComp _ _) >>= _) _ 0 at hZ
    rw [isQueryBoundP_query_bind_iff] at hZ; simp only [↓reduceIte, not_true_eq_false, false_or] at hZ; omega
  · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind] at hZ
    change IsQueryBoundP ((liftM (specBh.query (.inr (.inr gq))) : OracleComp _ _) >>= _) _ 0 at hZ
    rw [isQueryBoundP_query_bind_iff] at hZ; simpa using hZ

private theorem shortAnsAt_bh_of_pair_ki {gq : (BhGA S ℓ).Domain} {outBits : List Bool}
    {ans : (BhGA S ℓ).Range gq}
    (hPairEnc : BitCodec.encode (⟨gq, ans⟩ : Σ q, (BhGA S ℓ).Range q) = BitCodec.encode gq ++ outBits)
    (hOutLen : outBits.length ≤ bhAnsBudgetTight S ℓ gq) :
    ShortAnsAt (MPrimGA ℓ Pt + BhGA S ℓ)
      (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))
      (.inr gq) ((bhGame S ℓ).decR gq outBits) := by
  rw [bhGame_decR_of_pair_encode hPairEnc]; unfold ShortAnsAt
  change (true :: BitCodec.encode (⟨gq, ans⟩ : Σ q, (BhGA S ℓ).Range q)).length ≤
    (true :: BitCodec.encode gq).length + bhAnsBudgetTight S ℓ gq
  rw [hPairEnc, List.length_cons, List.length_cons, List.length_append]; omega

/-- **`MPrimGA` query-count bound for `kiKindEval`.** -/
theorem kiKindEval_mprim_bound {w nIO nMax qTot cnt0 cnt1 S_R T_R c_R W_R : ℕ}
    {R : OracleRAMTransducer} {ansG : KeyIndQuery S → ℕ}
    (hAnsLe : ∀ kq, ansG kq ≤ 2 ^ 20)
    (hNE : ShortAnsNonemptyAt (MPrimGA ℓ Pt + keyIndSpec S) (ansBudgetSum (mprimAnsBudget ℓ) ansG))
    (hChain : KindChainWithin (Pt := Pt) S ℓ w nIO qTot cnt0 cnt1 S_R T_R c_R W_R R)
    (caps : KiCaps) (oa : MpBhComp ℓ Pt S Bool)
    (hZeroOA : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) oa)
      (fun q => q matches .inr (.inl _)) 0) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S)
        (ansBudgetSum (mprimAnsBudget ℓ) ansG))
      (kiKindEval w nIO nMax R qTot cnt0 cnt1 caps oa))
      (fun q => q matches .inr (.inl _)) c_R := by
  let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) ansG
  let P : (unifSpec + specAnsAt (MPrimGA ℓ Pt + keyIndSpec S) ansB).Domain → Prop :=
    fun q => q matches .inr (.inl _)
  have hPUnif : ∀ u, ¬ P (.inl u) := fun _ => by simp [P]
  have hPGame : ∀ kq, ¬ P (.inr (.inr kq)) := fun _ => by simp [P]
  suffices hUnf : IsQueryBoundP
      (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
        (kindUnfilteredEval w nIO R qTot cnt0 cnt1 oa)) P c_R by
    have hRes := kiFilterTree_mprim_bound (ansG := ansG) (P := P) (c₂ := 0) hPUnif hPGame nMax false
      _ caps (fun b _ => pure b) hUnf (fun _ _ _ => by simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ 0)
    rw [Nat.add_zero] at hRes
    exact aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | (_ | _) <;> exact hq) _ hRes
  obtain ⟨tI, cI, wI, htILe, _, hcILe, _, hHI, _, hCntI, _⟩ := hChain
  rw [show BitCodec.encode () = ([] : List Bool) from rfl] at hHI hCntI
  obtain ⟨hQBI, hPostI⟩ := evalRAMPhase_mprim_bound_and_post_ki hAnsLe hNE htILe hHI hCntI hPUnif hPGame
  dsimp only [kindUnfilteredEval]; rw [simulateQ_bind]
  have hLoopAndFin : ∀ (X : MpBhComp ℓ Pt S Bool) {fuel c0 c1 T_rem c_rem W_rem : ℕ}
      {snap : RAMSnapshot R.r},
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) X)
        (fun q => q matches .inr (.inl _)) 0 →
      KindLoopWithin (Pt := Pt) S ℓ w nIO S_R R fuel c0 c1 T_rem c_rem W_rem snap →
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + keyIndSpec S) ansB)
          (kindUnfilteredLoop w nIO R X fuel c0 c1 snap >>= fun res => match res with
            | none => pure false
            | some (bOut, snapF) =>
                evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.finishP R.tFin
                    snapF [bOut] >>= fun resF => pure (decodeOrDefault false resF.1)))
        P c_rem := by
    intro X; induction X using OracleComp.inductionOn with
    | pure bOut =>
        intro fuel c0 c1 T_rem c_rem W_rem snap _ hLoop
        simp only [kindUnfilteredLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind]
        obtain ⟨tF, cF, _, htFLe, _, hcFLe, _, hHF, _, hCntF, _⟩ :=
          match fuel, hLoop with | 0, h => h bOut | _ + 1, h => h.1 bOut
        rw [show BitCodec.encode bOut = [bOut] from rfl] at hHF hCntF
        obtain ⟨hQBF, _⟩ := evalRAMPhase_mprim_bound_and_post_ki hAnsLe hNE htFLe hHF hCntF hPUnif hPGame
        simpa only [Nat.add_zero, simulateQ_pure] using isQueryBoundP_mono_nat
          (aflIsQueryBoundP_bind_add (f := fun resF : List Bool × RAMSnapshot R.r =>
              (pure (decodeOrDefault false resF.1) : OracleComp _ Bool)) (n₂ := 0) hQBF
            (fun _ _ => isQueryBoundP_pure _ _ 0)) hcFLe
    | query_bind q mx ih =>
        intro fuel c0 c1 T_rem c_rem W_rem snap hZ hLoop
        have hZs := zeroMPrim_query_bind_step hZ
        rcases q with u | (mp | gq)
        · rw [kindUnfilteredLoop_query_bind_inl, bind_assoc, simulateQ_bind]
          change IsQueryBoundP ((liftM ((unifSpec + specAnsAt _ ansB).query (.inl u)) : OracleComp _ _) >>= _) P c_rem
          rw [isQueryBoundP_query_bind_iff]
          simp only [hPUnif u, not_false_eq_true, true_or, ↓reduceIte, true_and]
          exact fun v => ih v (hZs v) hLoop
        · exact False.elim hZs
        · rw [kindUnfilteredLoop_query_bind_inr]
          cases fuel with
          | zero => simp only [pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
          | succ fuel' =>
              by_cases hCond : (BitCodec.encode gq).length ≤ nIO ∧
                  (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0)
              · simp only [hCond.1, hCond.2, and_self, ↓reduceIte]
                obtain ⟨tH, cH, _, htHLe, _, hcHLe, _, hHH, _, hCntH, _⟩ := hLoop.2 gq hCond.1 hCond.2
                obtain ⟨hQBH, hPostH⟩ := evalRAMPhase_mprim_bound_and_post_ki hAnsLe hNE htHLe hHH hCntH hPUnif hPGame
                rw [bind_assoc, simulateQ_bind]
                refine isQueryBoundP_mono_nat
                  (aflIsQueryBoundP_bind_add (n₂ := c_rem - cH) hQBH fun res hRes => ?_) (by omega)
                by_cases hNil : res.1 = []
                · simp only [hNil, ↓reduceIte, pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
                · simp only [hNil, ↓reduceIte]
                  obtain ⟨⟨ans, hPairEnc⟩, hOutLen, _, hLoop'⟩ := hPostH res hRes hNil
                  exact ih ((bhGame S ℓ).decR gq res.1)
                    (hZs ⟨_, shortAnsAt_bh_of_pair_ki hPairEnc hOutLen⟩) hLoop'
              · simp only [hCond, ↓reduceIte, pure_bind, simulateQ_pure]; exact isQueryBoundP_pure _ _ _
  exact isQueryBoundP_mono_nat
    (aflIsQueryBoundP_bind_add (n₂ := c_R - cI) hQBI fun res₀ hRes₀ => hLoopAndFin oa hZeroOA (hPostI res₀ hRes₀))
    (by omega)

end MPrimBound

/-! ### 2D. Observational Bridge (`kiObsState` + `deqOnAnsAt_stateT_of_deqOnAnsPred`) -/

section ObsBridge

private theorem deqS_coin_const_ki {ι : Type} (W' : OracleSpec.{0, 0} ι) {α : Type} (n : ℕ) (v₀ : α) :
    DEqS (advCoin W')
      ((OracleSpec.query (spec := unifSpec + W') (.inl n) :
        OracleComp (unifSpec + W') (Fin (n + 1))) >>= fun _ => pure v₀) (pure v₀) := by
  intro σ impl hc s
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_pure]
  have hc_n : (impl (.inl n)).run s =ᵈ ((fun u => (u, s)) <$> $[0..n]) := by
    have hcu := hc n s; rw [advCoin, simulateQ_HasQuery_query] at hcu; exact hcu
  exact (EvalDistEq.bind hc_n fun p => EvalDistEq.refl (pure (v₀, p.2) : ProbComp _)).trans
    (by simp only [bind_map_left]; exact OracleComp.EvalDistEq.bind_const _ _)

private theorem deqS_stateT_absorbing_const_ki {ι₁ ι₂ τ α β : Type}
    {G' : OracleSpec.{0, 0} ι₁} {W' : OracleSpec.{0, 0} ι₂}
    (H_abs : QueryImpl G' (StateT τ (OracleComp (unifSpec + W'))))
    (s_abs : τ) (dflt : (gq : G'.Domain) → G'.Range gq)
    (hAbsH : ∀ gq, (H_abs gq).run s_abs = pure (dflt gq, s_abs))
    {K_abs : α × τ → OracleComp (unifSpec + W') β}
    (v₀ : β) (hAbsK : ∀ a, K_abs (a, s_abs) = pure v₀) (X_rem : OracleComp (unifSpec + G') α) :
    DEqS (advCoin W') (pure v₀)
      (((simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W'))).liftTarget
            (StateT τ (OracleComp (unifSpec + W'))) + H_abs) X_rem).run s_abs) >>= K_abs) := by
  induction X_rem using OracleComp.inductionOn with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, pure_bind, hAbsK]; exact DEqS.refl _
  | query_bind q mx ih =>
      rcases q with n | gq
      · simp [StateT.run_monadLift, bind_assoc]
        exact (deqS_coin_const_ki W' n v₀).symm.trans (DEqS.bind (DEqS.refl _) fun u => ih u)
      · simp [hAbsH]; exact ih (dflt gq)

private abbrev KiObsState (R : OracleRAMTransducer) :=
  Option (RAMSnapshot R.r × KiCaps × ℕ × ℕ × ℕ)

private theorem isQueryBoundP_min {ι : Type} {G : OracleSpec.{0, 0} ι} {α : Type}
    {X : OracleComp (unifSpec + G) α} {P : (unifSpec + G).Domain → Prop} [DecidablePred P]
    {k₁ k₂ : ℕ} (h1 : IsQueryBoundP X P k₁) (h2 : IsQueryBoundP X P k₂) :
    IsQueryBoundP X P (min k₁ k₂) := by
  rcases le_total k₁ k₂ with h | h <;> [rwa [Nat.min_eq_left h]; rwa [Nat.min_eq_right h]]

section WithObsCtx
variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt]
  [Inhabited Pt]

private def kiObsInv (S : Setup) (MP : ModelPrimBundle ℓ Pt) (w nIO : ℕ)
    (R : OracleRAMTransducer) : KiObsState R → Prop
  | none => True
  | some (snap, _, fuel, c0, c1) => KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap

private def kiObsInit (S : Setup) (MP : ModelPrimBundle ℓ Pt) (w nMax qTot cnt0 cnt1 : ℕ)
    (R : OracleRAMTransducer) (initCaps : KiCaps) : KIComp S (KiObsState R) :=
  kiFilterKI nMax none
    (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
      (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none R.initP R.tInit
        (RAMSnapshot.empty R.r) []))
    initCaps (fun p caps₁ => pure (some (p.2, caps₁, qTot, cnt0, cnt1)))

private def kiObsHandle (S : Setup) (MP : ModelPrimBundle ℓ Pt) (w nIO nMax : ℕ)
    (R : OracleRAMTransducer) : QueryImpl (BhG S ℓ) (StateT (KiObsState R) (KIComp S)) :=
  fun gq => StateT.mk fun st => match st with
    | none => pure (bhDfltWF S ℓ gq, none)
    | some (snap, caps, fuel, c0, c1) => match fuel with
      | 0 => pure (bhDfltWF S ℓ gq, none)
      | fuel' + 1 =>
          if (BitCodec.encode gq).length ≤ nIO ∧
              (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0) then
            let c0' := if bhQueryKind gq = 1 then c0 else c0 - 1
            let c1' := if bhQueryKind gq = 1 then c1 - 1 else c1
            kiFilterKI nMax (bhDfltWF S ℓ gq, none)
              (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
                (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                  R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap
                  (BitCodec.encode gq)))
              caps (fun p caps' =>
                if p.1 = [] then pure (bhDfltWF S ℓ gq, none)
                else pure ((bhGame S ℓ).decR gq p.1, some (p.2, caps', fuel', c0', c1')))
          else pure (bhDfltWF S ℓ gq, none)

private def kiObsFin (S : Setup) (MP : ModelPrimBundle ℓ Pt) (w nMax : ℕ)
    (R : OracleRAMTransducer) : Bool × KiObsState R → KIComp S Bool
  | (_, none) => pure false
  | (bOut, some (snap, caps, _, _, _)) =>
      kiFilterKI nMax false
        (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
            R.finishP R.tFin snap [bOut]))
        caps (fun p _ => pure (decodeOrDefault false p.1))

private def kiObsRun (S : Setup) (MP : ModelPrimBundle ℓ Pt) (w nIO nMax : ℕ)
    (R : OracleRAMTransducer) (X : BhComp S ℓ Bool) (st : KiObsState R) : KIComp S Bool :=
  ((simulateQ ((QueryImpl.ofLift unifSpec (KIComp S)).liftTarget (StateT (KiObsState R) (KIComp S)) +
      kiObsHandle S MP w nIO nMax R) X).run st) >>= kiObsFin S MP w nMax R

private theorem support_restrictAnsAt_kiFilterKI_subset {S : Setup} {α β : Type}
    (ansK : KeyIndQuery S → ℕ) (nMax : ℕ) (dflt : β) (t : KIComp S α) (caps : KiCaps)
    (K : α → KiCaps → KIComp S β) {y : β}
    (hy : y ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
      (kiFilterKI nMax dflt t caps K))) :
    y = dflt ∨ ∃ a ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t),
      ∃ caps', y ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (K a caps')) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact Or.inr ⟨a, by simp only [simulateQ_pure]; supp_solve, caps, hy⟩
  | query_bind q mx ih =>
      rcases q with u | kq
      · rw [kiFilterKI_query_bind_inl, simulateQ_bind, mem_support_bind_iff] at hy
        obtain ⟨v, hv, h2⟩ := hy
        rcases ih v caps h2 with rfl | ⟨a, ha, caps', hK⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨a, by rw [simulateQ_bind]; supp_solve, caps', hK⟩
      · rw [kiFilterKI_query_bind_inr] at hy
        cases hSt : kiCapStep nMax caps kq with
        | none => simp only [hSt, simulateQ_pure] at hy; supp_norm; exact Or.inl trivial
        | some caps' =>
            simp only [hSt, simulateQ_bind, mem_support_bind_iff] at hy
            obtain ⟨a, ha, h2⟩ := hy
            rcases ih a caps' h2 with rfl | ⟨b, hb, caps'', hK⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨b, by rw [simulateQ_bind]; supp_solve, caps'', hK⟩

private theorem simulateQ_restrictAnsAt_kiFilterKI_bind_deq {S : Setup} {α β γ : Type}
    (ansK : KeyIndQuery S → ℕ) (nMax : ℕ) (dflt₁ : β) (dflt₂ : γ)
    (t : KIComp S α) (caps : KiCaps) (K₁ : α → KiCaps → KIComp S β)
    (F : β → KIComp S γ) (K₂ : α → KiCaps → KIComp S γ)
    (hDflt : DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
      (pure dflt₂) (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (F dflt₁)))
    (hCont : ∀ a ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t), ∀ caps',
      DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (K₂ a caps'))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (K₁ a caps' >>= F))) :
    DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (kiFilterKI nMax dflt₂ t caps K₂))
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (kiFilterKI nMax dflt₁ t caps K₁ >>= F)) := by
  induction t using OracleComp.inductionOn generalizing caps with
  | pure a => exact hCont a (by simp only [simulateQ_pure]; supp_solve) caps
  | query_bind q mx ih =>
      rcases q with u | kq
      · rw [kiFilterKI_query_bind_inl, kiFilterKI_query_bind_inl, bind_assoc,
          simulateQ_bind, simulateQ_bind]
        exact DEqS.bind (DEqS.refl _) fun v =>
          ih v caps fun a ha => hCont a (by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨v, by simp [restrictAnsAt], ha⟩)
      · rw [kiFilterKI_query_bind_inr, kiFilterKI_query_bind_inr]
        cases kiCapStep nMax caps kq with
        | none => simp only [pure_bind, simulateQ_pure]; exact hDflt
        | some caps' =>
            simp only [bind_assoc, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, restrictAnsAt, map_eq_bind_pure_comp,
              Function.comp_apply, pure_bind, id_eq]
            refine DEqS.bind (DEqS.refl _) fun a => ?_
            rw [← simulateQ_bind]
            exact ih a.1 caps' fun b hb => hCont b
              (by rw [simulateQ_bind, mem_support_bind_iff]; exact ⟨a.1, by simp [restrictAnsAt], hb⟩)

omit [Inhabited Pt] in
private theorem kiObs_none_absorbing (S : Setup) (MP : ModelPrimBundle ℓ Pt)
    (w nIO nMax : ℕ) (R : OracleRAMTransducer) (X : BhComp S ℓ Bool) :
    DEqS (advCoin (specAnsAt (keyIndSpec S) (keyIndAnsBudget S))) (pure false)
      (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
        (kiObsRun S MP w nIO nMax R X none)) := by
  let ansK := keyIndAnsBudget S
  let W' := specAnsAt (keyIndSpec S) ansK
  let H_k : QueryImpl (BhG S ℓ) (StateT (KiObsState R) (OracleComp (unifSpec + W'))) :=
    fun gq => StateT.mk fun st =>
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) ((kiObsHandle S MP w nIO nMax R gq).run st)
  have hPush : ∀ (Y : BhComp S ℓ Bool) (st : KiObsState R),
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        ((simulateQ ((QueryImpl.ofLift unifSpec (KIComp S)).liftTarget
            (StateT (KiObsState R) (KIComp S)) + kiObsHandle S MP w nIO nMax R) Y).run st) =
      ((simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + W'))).liftTarget
            (StateT (KiObsState R) (OracleComp (unifSpec + W'))) + H_k) Y).run st) := by
    intro Y; induction Y using OracleComp.inductionOn with
    | pure b => intro st; simp
    | query_bind q mx ih =>
        intro st; rcases q with u | gq
        · simp [StateT.run_monadLift, restrictAnsAt, OracleComp.liftM_eq_liftM_liftM]
          exact bind_congr fun v => ih v st
        · simp [H_k]; exact bind_congr fun p => ih p.1 p.2
  dsimp only [kiObsRun]; rw [simulateQ_bind, hPush X none]
  exact deqS_stateT_absorbing_const_ki H_k none (bhDfltWF S ℓ)
    (fun gq => by simp [H_k, kiObsHandle]) false (fun b => by simp [kiObsFin]) X

private theorem kiObsInit_inv {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w nIO nMax qTot cnt0 cnt1 : ℕ} {R : OracleRAMTransducer} {initCaps : KiCaps}
    (hObs : KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R) {st : KiObsState R}
    (hst : st ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R initCaps))) : kiObsInv S MP w nIO R st := by
  rcases support_restrictAnsAt_kiFilterKI_subset (keyIndAnsBudget S) nMax none _ initCaps _ hst with
    rfl | ⟨p, hp, caps₁, hK⟩
  · trivial
  · simp only [simulateQ_pure] at hK; supp_norm; exact hObs p hp

private theorem kiObsHandle_fit_inv {S : Setup} {MP : ModelPrimBundle ℓ Pt}
    {w nIO nMax : ℕ} {R : OracleRAMTransducer} (gq : (BhG S ℓ).Domain) (st : KiObsState R)
    (hInv : kiObsInv S MP w nIO R st) :
    ∀ x ∈ support (simulateQ (restrictAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S))
      ((kiObsHandle S MP w nIO nMax R gq).run st)),
      bhGoodAns w S ℓ gq x.1 ∧ kiObsInv S MP w nIO R x.2 := by
  have hDflt := bhDfltWF_short_and_wf w S ℓ gq
  intro x hx
  rcases st with _ | ⟨snap, caps, fuel, c0, c1⟩
  · simp only [kiObsHandle, StateT.run_mk, simulateQ_pure] at hx; supp_norm; exact ⟨hDflt, trivial⟩
  · cases fuel with
    | zero =>
        simp only [kiObsHandle, StateT.run_mk, simulateQ_pure] at hx; supp_norm; exact ⟨hDflt, trivial⟩
    | succ fuel' =>
        dsimp only [kiObsHandle, StateT.run_mk] at hx
        by_cases hCond : (BitCodec.encode gq).length ≤ nIO ∧
            (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0)
        · simp only [hCond.1, hCond.2, and_self, ↓reduceIte] at hx
          rcases support_restrictAnsAt_kiFilterKI_subset (keyIndAnsBudget S) nMax _ _ caps _ hx with
            rfl | ⟨p, hp, caps', hK⟩
          · exact ⟨hDflt, trivial⟩
          · by_cases hNil : p.1 = []
            · simp only [hNil, ↓reduceIte, simulateQ_pure] at hK; supp_norm; exact ⟨hDflt, trivial⟩
            · simp only [hNil, ↓reduceIte, simulateQ_pure] at hK; supp_norm
              obtain ⟨_, ⟨ans, hPairEnc, hDecEq⟩, hOLe, hWF, hLoop'⟩ := hInv gq hCond.1 hCond.2 p hp
              exact ⟨⟨by unfold ShortAnsAt; rw [hDecEq, hPairEnc, List.length_append]; omega, hWF⟩, hLoop'⟩
        · simp only [hCond, ↓reduceIte, simulateQ_pure] at hx; supp_norm; exact ⟨hDflt, trivial⟩

private theorem kiKindEval_deq_kiObs {S : Setup} (MP : ModelPrimBundle ℓ Pt)
    {w nIO nMax qTot cnt0 cnt1 : ℕ} {R : OracleRAMTransducer} {initCaps : KiCaps}
    (hObs : KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R) (oa : MpBhComp ℓ Pt S Bool)
    (hZeroOA : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) oa)
      (fun q => q matches .inr (.inl _)) 0) :
    deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (kiKindEval w nIO nMax R qTot cnt0 cnt1 initCaps oa))
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R initCaps >>= fun st₀ =>
        kiObsRun S MP w nIO nMax R (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) oa) st₀) := by
  let ansK := keyIndAnsBudget S
  let simKI := simMPrimAdv ℓ Pt MP (keyIndSpec S)
  let simBh := simMPrimAdv ℓ Pt MP (BhGA S ℓ)
  have hLoopDeq : ∀ (X : MpBhComp ℓ Pt S Bool) {fuel c0 c1 : ℕ} {snap : RAMSnapshot R.r}
      {caps : KiCaps},
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
          (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) X)
        (fun q => q matches .inr (.inl _)) 0 →
      KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap →
      DEqS (advCoin (specAnsAt (keyIndSpec S) ansK))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (kiFilterKI nMax false (simulateQ simKI
              (kindUnfilteredLoop w nIO R X fuel c0 c1 snap >>= fun res => match res with
                | none => pure false
                | some (bOut, snapF) =>
                    evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                        R.finishP R.tFin snapF [bOut] >>= fun resF =>
                    pure (decodeOrDefault false resF.1)))
            caps (fun b _ => pure b)))
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
          (kiObsRun S MP w nIO nMax R (simulateQ simBh X) (some (snap, caps, fuel, c0, c1)))) := by
    intro X; induction X using OracleComp.inductionOn with
    | pure bOut =>
        intro fuel c0 c1 snap caps _ _
        simp only [kindUnfilteredLoop, OracleComp.construct_pure, pure_bind, simulateQ_bind,
          simulateQ_pure, kiFilterKI_bind, kiFilterKI_pure, kiObsRun, StateT.run_pure, kiObsFin]
        exact DEqS.refl _
    | query_bind q mx ih =>
        intro fuel c0 c1 snap caps hZ hObsL
        have hZs := zeroMPrim_query_bind_step hZ
        rcases q with u | (mp | gq)
        · rw [kindUnfilteredLoop_query_bind_inl, bind_assoc, simulateQ_bind]
          change DEqS _ (simulateQ _ (kiFilterKI nMax false
            ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : KIComp S _) >>= _) _ _)) _
          rw [kiFilterKI_query_bind_inl]
          have hRhsU : kiObsRun S MP w nIO nMax R
              (simulateQ simBh ((liftM (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u)) :
                MpBhComp ℓ Pt S _) >>= mx)) (some (snap, caps, fuel, c0, c1)) =
              ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : KIComp S _) >>=
                fun v => kiObsRun S MP w nIO nMax R (simulateQ simBh (mx v)) (some (snap, caps, fuel, c0, c1))) := by
            simp only [kiObsRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, simBh, simMPrimAdv, StateT.run_bind, bind_assoc]
            have hStepU : (simulateQ ((QueryImpl.ofLift unifSpec (KIComp S)).liftTarget
                  (StateT (KiObsState R) (KIComp S)) + kiObsHandle S MP w nIO nMax R)
                (query (spec := unifSpec + BhG S ℓ) (.inl u) : BhComp S ℓ _)).run (some (snap, caps, fuel, c0, c1)) =
                ((liftM (OracleSpec.query (spec := unifSpec + keyIndSpec S) (.inl u)) : KIComp S _) >>=
                  fun v => pure (v, some (snap, caps, fuel, c0, c1))) := by simp [map_eq_bind_pure_comp]; rfl
            rw [hStepU]; simp only [bind_assoc, pure_bind]
          rw [hRhsU, simulateQ_bind, simulateQ_bind]
          exact DEqS.bind (DEqS.refl _) fun v => ih v (hZs v) hObsL
        · exact False.elim hZs
        · have hRhsQ : kiObsRun S MP w nIO nMax R
              (simulateQ simBh (OracleSpec.query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ))
                (.inr (.inr gq)) >>= mx)) (some (snap, caps, fuel, c0, c1)) =
              ((kiObsHandle S MP w nIO nMax R gq).run (some (snap, caps, fuel, c0, c1)) >>=
                fun p => kiObsRun S MP w nIO nMax R (simulateQ simBh (mx p.1)) p.2) := by
            simp only [kiObsRun, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
              OracleQuery.cont_query, id_map, simBh, simMPrimAdv, StateT.run_bind, bind_assoc]
            rw [show simulateQ ((QueryImpl.ofLift unifSpec (KIComp S)).liftTarget
                (StateT (KiObsState R) (KIComp S)) + kiObsHandle S MP w nIO nMax R)
              (query (spec := unifSpec + BhG S ℓ) (.inr gq) : BhComp S ℓ _) =
              kiObsHandle S MP w nIO nMax R gq by simp]
            congr 1
          rw [hRhsQ, kindUnfilteredLoop_query_bind_inr]
          cases fuel with
          | zero =>
              simp only [pure_bind, simulateQ_pure, kiFilterKI_pure, kiObsHandle, StateT.run_mk]
              exact kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq)))
          | succ fuel' =>
              by_cases hCond : (BitCodec.encode gq).length ≤ nIO ∧
                  (if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0)
              · simp only [hCond.1, hCond.2, and_self, ↓reduceIte, kiObsHandle, StateT.run_mk]
                rw [bind_assoc, simulateQ_bind, kiFilterKI_bind]
                refine simulateQ_restrictAnsAt_kiFilterKI_bind_deq ansK nMax (bhDfltWF S ℓ gq, none) false _ caps _ _ _
                  (kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq)))) fun p hp caps' => ?_
                obtain ⟨hNe, ⟨ans, hPairEnc, _⟩, hOLe, _, hObs'⟩ := hObsL gq hCond.1 hCond.2 p hp
                simp only [hNe, ↓reduceIte, pure_bind]
                exact ih ((bhGame S ℓ).decR gq p.1) (hZs ⟨_, shortAnsAt_bh_of_pair_ki hPairEnc hOLe⟩) hObs'
              · simp only [hCond, ↓reduceIte, pure_bind, simulateQ_pure, kiFilterKI_pure, kiObsHandle, StateT.run_mk]
                exact kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh (mx (bhDfltWF S ℓ gq)))
  unfold deqOnAnsAt; dsimp only [kiKindEval, kindUnfilteredEval, kiObsInit]
  rw [kiFilterTree_simMPrimAdv, simulateQ_bind, kiFilterKI_bind]; simp only [simulateQ_pure]
  refine simulateQ_restrictAnsAt_kiFilterKI_bind_deq ansK nMax none false _ initCaps _
    (fun st₀ => kiObsRun S MP w nIO nMax R (simulateQ simBh oa) st₀) _
    (kiObs_none_absorbing S MP w nIO nMax R (simulateQ simBh oa)) fun p₀ hp₀ caps₁ => ?_
  simp only [pure_bind]; exact hLoopDeq oa hZeroOA (hObs p₀ hp₀)

private def liftBhToMPrim {S : Setup} :
    QueryImpl (unifSpec + BhGA S ℓ) (MpBhComp ℓ Pt S)
  | .inl u => (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inl u) : MpBhComp ℓ Pt S _)
  | .inr gq => (query (spec := unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)) (.inr (.inr gq)) : MpBhComp ℓ Pt S _)

private theorem kiObs_B_A_eq_evalKernel {S : Setup} (MP : ModelPrimBundle ℓ Pt)
    {w nIO nMax qTot cnt0 cnt1 : ℕ} {R : OracleRAMTransducer} (b_ki : QueryBudget)
    (hObs : KindObsChain S ℓ MP w nIO qTot cnt0 cnt1 R) (B_A : BhComp S ℓ Bool)
    (hQTot : IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) qTot)
    (hK1 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) cnt1)
    (hK0 : IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) cnt0)
    (hFitIO : AllGameQueriesFit nIO B_A) (oa_resamp : KIComp S Bool)
    (hQB_res : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit_res : AllGameQueriesFit nMax oa_resamp)
    (hEq_res : eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (R.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot))) :
    deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R (kiInitCaps S b_ki) >>= fun st₀ =>
        kiObsRun S MP w nIO nMax R B_A st₀) oa_resamp := by
  let ansK := keyIndAnsBudget S
  let simKI := simMPrimAdv ℓ Pt MP (keyIndSpec S)
  let liftB : MpBhComp ℓ Pt S Bool := simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) B_A
  have hSimLift : simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) liftB = B_A := by
    suffices hAll : ∀ X : BhComp S ℓ Bool,
        simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) (simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) X) = X from hAll B_A
    intro X; induction X using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q mx ih =>
        rcases q with u | gq <;>
          (simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, liftBhToMPrim]
           exact bind_congr fun v => ih v)
  have hZeroLift : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) liftB)
      (fun q => q matches .inr (.inl _)) 0 := by
    let ansBh := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := BhGA S ℓ) (mprimAnsBudget ℓ (Pt := Pt)) (bhAnsBudgetTight S ℓ)
    let specBh := unifSpec + specAnsAt (MPrimGA ℓ Pt + BhGA S ℓ) ansBh
    suffices hAll : ∀ X : BhComp S ℓ Bool,
        IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ) ansBh)
          (simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) X)) (fun q => q matches .inr (.inl _)) 0 from hAll B_A
    intro X; induction X using OracleComp.inductionOn with
    | pure _ => simp only [simulateQ_pure]; exact isQueryBoundP_pure _ _ _
    | query_bind q mx ih =>
        rcases q with u | gq
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, liftBhToMPrim, simulateQ_restrictAnsAt_inl_ki]
          change IsQueryBoundP ((liftM (specBh.query (.inl u)) : OracleComp _ _) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]; simpa using ih
        · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
            liftBhToMPrim, simulateQ_restrictAnsAt_inr_ki, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
          change IsQueryBoundP ((liftM (specBh.query (.inr (.inr gq))) : OracleComp _ _) >>= _) _ 0
          rw [isQueryBoundP_query_bind_iff]
          simp only [Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and]
          exact fun a => ih a.1
  have h1 : deqOnAnsAt (spec := keyIndSpec S) ansK
      (kiObsInit S MP w nMax qTot cnt0 cnt1 R (kiInitCaps S b_ki) >>= fun st₀ =>
        kiObsRun S MP w nIO nMax R B_A st₀)
      (simulateQ simKI (kiKindEval w nIO nMax R qTot cnt0 cnt1 (kiInitCaps S b_ki) liftB)) := by
    rw [← hSimLift]; exact (kiKindEval_deq_kiObs MP hObs liftB hZeroLift).symm
  have hUnfEq :
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simulateQ simKI (kindUnfilteredEval w nIO R qTot cnt0 cnt1 liftB)) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK)
        (simulateQ simKI (R.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) () qTot)) := by
    have hLoopEq : ∀ (X : BhComp S ℓ Bool) {fuel c0 c1 : ℕ} {snap : RAMSnapshot R.r},
        IsQueryBoundP X (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) fuel →
        IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) c1 →
        IsQueryBoundP X (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) c0 →
        AllGameQueriesFit nIO X → KindObsLoop S ℓ MP w nIO R fuel c0 c1 snap →
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (simulateQ simKI
            (kindUnfilteredLoop w nIO R (simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) X) fuel c0 c1 snap >>= fun res =>
              match res with
              | none => pure false
              | some (bOut, snapF) =>
                  evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                      R.finishP R.tFin snapF [bOut] >>= fun resF => pure (decodeOrDefault false resF.1))) =
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (simulateQ simKI
            (MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ)
                (kindWire S ℓ Pt).cAOut X fuel snap >>= fun p =>
              evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                  R.finishP R.tFin p.2 ((kindWire S ℓ Pt).cAOut.encode p.1) >>= fun resF =>
              pure ((kindWire S ℓ Pt).cOut.decodeOut resF.1))) := by
      intro X; induction X using OracleComp.inductionOn with
      | pure bOut =>
          intro fuel c0 c1 snap _ _ _ _ _
          simp only [simulateQ_pure, kindUnfilteredLoop, MainSecurity.runRAMHandleLoop,
            OracleComp.construct_pure, pure_bind]; rfl
      | query_bind q mx ih =>
          intro fuel c0 c1 snap hQT hQ1 hQ0 hFit hObsL
          rw [isQueryBoundP_query_bind_iff] at hQT hQ1 hQ0
          rcases q with u | gq
          · simp only [isGameQuery, liftPred, Bool.false_eq_true, not_false_eq_true, true_or,
              ↓reduceIte, true_and] at hQT hQ1 hQ0
            simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
            change simulateQ _ (simulateQ _ (kindUnfilteredLoop w nIO R
                ((liftM ((unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)).query (.inl u)) : MpBhComp ℓ Pt S _) >>=
                  fun v => simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) (mx v)) fuel c0 c1 snap >>= _)) = _
            rw [kindUnfilteredLoop_query_bind_inl]
            change _ = simulateQ _ (simulateQ _
              (((liftM ((unifSpec + (MPrimGA ℓ Pt + keyIndSpec S)).query (.inl u)) : MpKIComp ℓ Pt S _) >>=
                fun v => MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                  R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ)) (bhGame S ℓ)
                  (kindWire S ℓ Pt).cAOut (mx v) fuel snap) >>= _))
            rw [bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind, simulateQ_bind, simulateQ_bind]
            exact bind_congr fun v => ih v (hQT v) (hQ1 v) (hQ0 v) (hFit v) hObsL
          · have hIGg : (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) (.inr gq) = true := rfl
            simp only [hIGg, not_true_eq_false, false_or, ↓reduceIte] at hQT
            simp only [AllGameQueriesFit, OracleComp.construct_query_bind] at hFit
            obtain ⟨hLen, hFit'⟩ := hFit
            cases fuel with
            | zero => exact absurd hQT.1 (by omega)
            | succ fuel' =>
                change simulateQ _ (simulateQ _ (kindUnfilteredLoop w nIO R
                    ((liftM ((unifSpec + (MPrimGA ℓ Pt + BhGA S ℓ)).query (.inr (.inr gq))) : MpBhComp ℓ Pt S _) >>=
                      fun a => simulateQ (liftBhToMPrim (ℓ := ℓ) (Pt := Pt) (S := S)) (mx a))
                    (fuel' + 1) c0 c1 snap >>= _)) = _
                rw [kindUnfilteredLoop_query_bind_inr]
                change _ = simulateQ _ (simulateQ _
                  ((evalRAMPhase (spec := MPrimGA ℓ Pt + keyIndSpec S) w RAMMacros.none
                      R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ) gq) snap ((bhGame S ℓ).encQ gq) >>=
                    fun res => MainSecurity.runRAMHandleLoop (W_chal := MPrimGA ℓ Pt + keyIndSpec S)
                      w RAMMacros.none R.handleP (stepFuel w R.tStep R.tStepK (bhGame S ℓ))
                      (bhGame S ℓ) (kindWire S ℓ Pt).cAOut (mx ((bhGame S ℓ).decR gq res.1))
                      fuel' res.2) >>= _))
                have hPos : if bhQueryKind gq = 1 then 1 ≤ c1 else 1 ≤ c0 := by
                  by_cases hk : bhQueryKind gq = 1
                  · simp only [liftPred, hk, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hQ1
                    simp only [hk, ↓reduceIte]; omega
                  · simp only [liftPred, hk, ne_eq, not_false_eq_true, decide_true,
                      not_true_eq_false, false_or, ↓reduceIte] at hQ0
                    simp only [hk, ↓reduceIte]; omega
                simp only [hLen, hPos, and_self, ↓reduceIte]
                have hEncEq : (bhGame S ℓ).encQ gq = BitCodec.encode gq := rfl
                rw [hEncEq, bind_assoc, bind_assoc, simulateQ_bind, simulateQ_bind,
                  simulateQ_bind, simulateQ_bind]
                refine bind_congr_of_forall_mem_support _ fun res hRes => ?_
                obtain ⟨hNe, _, _, _, hObs'⟩ := hObsL gq hLen hPos res hRes
                simp only [hNe, ↓reduceIte]
                exact ih ((bhGame S ℓ).decR gq res.1) (hQT.2 _)
                  (by by_cases hk : bhQueryKind gq = 1
                      · simp only [liftPred, hk, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hQ1 ⊢; exact hQ1.2 _
                      · simp only [liftPred, hk, decide_false, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hQ1 ⊢; exact hQ1 _)
                  (by by_cases hk : bhQueryKind gq = 1
                      · simp only [liftPred, hk, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true, true_or, ↓reduceIte, true_and] at hQ0 ⊢; exact hQ0 _
                      · simp only [liftPred, hk, ne_eq, not_false_eq_true, decide_true, not_true_eq_false, false_or, ↓reduceIte] at hQ0 ⊢; exact hQ0.2 _)
                  (hFit' _) hObs'
    dsimp only [kindUnfilteredEval, OracleRAMTransducer.evalKernel]
    rw [show (kindWire S ℓ Pt).cIn.encode () = [] from rfl,
      simulateQ_bind, simulateQ_bind, simulateQ_bind, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun res₀ hRes₀ => ?_
    rw [show (kindWire S ℓ Pt).game = bhGame S ℓ from rfl]
    exact hLoopEq B_A hQTot hK1 hK0 hFitIO (hObs res₀ hRes₀)
  have hFilterEqOn : ∀ (t₁ t₂ : KIComp S Bool) (caps : KiCaps),
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t₁ =
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t₂ →
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (kiFilterKI nMax false t₁ caps (fun b _ => pure b)) =
      simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (kiFilterKI nMax false t₂ caps (fun b _ => pure b)) := by
    have hComm : ∀ (t : KIComp S Bool) (caps : KiCaps),
        simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) (kiFilterKI nMax false t caps (fun b _ => pure b)) =
        (simulateQ (restrictAnsAt (spec := keyIndSpec S) ansK) t).construct (fun b _ => pure b)
          (fun q _ ih caps' => match q with
            | .inl u => (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) ansK) (.inl u)) :
                OracleComp _ _) >>= fun v => ih v caps'
            | .inr kq => match kiCapStep nMax caps' kq with
              | none => pure false
              | some caps'' => (liftM (OracleSpec.query (spec := unifSpec + specAnsAt (keyIndSpec S) ansK) (.inr kq)) :
                  OracleComp _ _) >>= fun a => ih a caps'') caps := by
      intro t; induction t using OracleComp.inductionOn with
      | pure b => intro caps; simp
      | query_bind q mx ih =>
          intro caps; rcases q with u | kq
          · rw [kiFilterKI_query_bind_inl]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, restrictAnsAt]
            exact bind_congr fun v => ih v caps
          · rw [kiFilterKI_query_bind_inr]
            simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
              restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, id_eq]
            cases hSt : kiCapStep nMax caps kq with
            | none =>
                simp only [simulateQ_pure]
                change pure false = match kiCapStep nMax caps kq with | none => pure false | some _ => _
                rw [hSt]
            | some caps' =>
                simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
                  restrictAnsAt, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind, id_eq]
                change ((liftM ((unifSpec + specAnsAt (keyIndSpec S) ansK).query (.inr kq)) : OracleComp _ _) >>= _) =
                  match kiCapStep nMax caps kq with
                  | none => pure false
                  | some _ => (liftM ((unifSpec + specAnsAt (keyIndSpec S) ansK).query (.inr kq)) : OracleComp _ _) >>= _
                rw [hSt]; exact bind_congr fun a => ih a.1 caps'
    intro t₁ t₂ caps hEq; rw [hComm t₁ caps, hComm t₂ caps, hEq]
  have h2 : eqOnAnsAt (spec := keyIndSpec S) ansK
      (simulateQ simKI (kiKindEval w nIO nMax R qTot cnt0 cnt1 (kiInitCaps S b_ki) liftB)) oa_resamp := by
    unfold eqOnAnsAt; dsimp only [kiKindEval]; rw [kiFilterTree_simMPrimAdv]; simp only [simulateQ_pure]
    rw [hFilterEqOn _ oa_resamp (kiInitCaps S b_ki) (hUnfEq.trans hEq_res.symm)]
    have hSubG : ∀ {P : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred P],
        (∀ q, P q → isGameQuery q = true) → IsQueryBoundP oa_resamp P b_ki.q_total :=
      fun hImp => aflIsQueryBoundP_mono_pred hImp oa_resamp hQB_res.2.2.2.1
    rw [kiFilterKI_eq_id_of_bounds nMax false oa_resamp (kiInitCaps S b_ki) hQB_res.2.2.2.1
      (isQueryBoundP_min hQB_res.2.2.2.2 (hSubG fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndOnlineQuery] at hq; rfl]))
      (isQueryBoundP_min hQB_res.1 (hSubG fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndRoQuery] at hq; rfl]))
      (isQueryBoundP_min hQB_res.2.1 (hSubG fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndSendQuery] at hq; rfl]))
      (isQueryBoundP_min hQB_res.2.2.1 (hSubG fun q hq => by rcases q with _ | _ <;> [simp [isKeyIndRecvQuery] at hq; rfl]))
      hFit_res]
  exact h1.trans (deqOnAnsAt.of_eqOnAnsAt h2)

/-- **Master Semantic Advantage Theorem (`kiKindEval_adv_eq`)**. -/
theorem kiKindEval_adv_eq {S : Setup} (MP : ModelPrimBundle ℓ Pt)
    (hP : CryptoWellFormedPrimitivesδ MP.P) {w nIO nMax : ℕ} {b : QueryBudget} {qStart : ℕ}
    {qs : ℕ → ℕ} {R : OracleRAMTransducer} (b_ki : QueryBudget)
    (hObs : KindObsChain S ℓ MP w nIO
      (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 0)
      (bhKindCounts b qStart (∑ k ∈ Finset.range qStart, qs k) 1) R)
    (oa_in : MpBhComp ℓ Pt S Bool)
    (hZeroOA : IsQueryBoundP (simulateQ (restrictAnsAt (spec := MPrimGA ℓ Pt + BhGA S ℓ)
        (ansBudgetSum (mprimAnsBudget ℓ) (bhAnsBudgetTight S ℓ))) oa_in)
      (fun q => q matches .inr (.inl _)) 0)
    (B_A : BhComp S ℓ Bool) (hBh : BhTargetAdvPerInstanceBounded S B_A b qStart qs)
    (hFitIO : AllGameQueriesFit nIO B_A)
    (hDeqBA : deqOnAnsPred (spec := BhG S ℓ) (bhGoodAns w S ℓ)
      B_A (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) oa_in))
    (oa_resamp oa_re : KIComp S Bool)
    (hQB_res : QueryBounded (⟨oa_resamp⟩ : KeyIndAdversary S) b_ki)
    (hFit_res : AllGameQueriesFit nMax oa_resamp)
    (hEq_res : eqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_resamp
      (simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
        (R.evalKernel w RAMMacros.none (kindWire S ℓ Pt) (fun _ => B_A) ()
          (b.q_total + qStart + ∑ k ∈ Finset.range qStart, qs k))))
    (hDeqRe : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S) oa_re oa_resamp) :
    let qDR := ∑ k ∈ Finset.range qStart, qs k
    let qTot := b.q_total + qStart + qDR
    let cnt := bhKindCounts b qStart qDR
    _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P
        ⟨simulateQ (simMPrimAdv ℓ Pt MP (keyIndSpec S))
          (kiKindEval w nIO nMax R qTot (cnt 0) (cnt 1) (kiInitCaps S b_ki) oa_in)⟩ =
      _root_.SignalPqxdh.KeyInd1KeyRoAdvantage S MP.P ⟨oa_re⟩ := by
  intro qDR qTot cnt
  have hAGB := advGameBounded_of_bhTargetAdvPerInstanceBounded (Pt := Pt) S ℓ b qStart qs nIO hBh hFitIO
  have hQBA :
      IsQueryBoundP B_A (fun q => (isGameQuery : ℕ ⊕ (BhG S ℓ).Domain → Bool) q = true) qTot ∧
      IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq = 1)) q = true) (cnt 1) ∧
      IsQueryBoundP B_A (fun q => liftPred (fun gq => decide (bhQueryKind gq ≠ 1)) q = true) (cnt 0) :=
    ⟨aflIsQueryBoundP_mono_pred (fun q hq => by rcases q with _ | _ <;> simp [isGameQuery] at hq ⊢) B_A hAGB.1,
     aflIsQueryBoundP_mono_pred (fun q hq => by
       rcases q with _ | gq
       · simp [liftPred] at hq
       · simp only [liftPred, decide_eq_true_eq] at hq
         change decide (bhQueryKind gq = (1 : Fin 2)) = true
         simp only [decide_eq_true_eq]; exact hq) B_A (hAGB.2.1 1),
     aflIsQueryBoundP_mono_pred (fun q hq => by
       rcases q with _ | gq
       · simp [liftPred] at hq
       · simp only [liftPred, decide_eq_true_eq] at hq
         change decide (bhQueryKind gq = (0 : Fin 2)) = true
         have hlt := (bhQueryKind gq).isLt
         simp only [decide_eq_true_eq]; exact Fin.ext (by omega)) B_A (hAGB.2.1 0)⟩
  have h1 := kiKindEval_deq_kiObs MP (nMax := nMax) (initCaps := kiInitCaps S b_ki) hObs oa_in hZeroOA
  have h2 : deqOnAnsAt (spec := keyIndSpec S) (keyIndAnsBudget S)
      (kiObsInit S MP w nMax qTot (cnt 0) (cnt 1) R (kiInitCaps S b_ki) >>= fun st₀ =>
        kiObsRun S MP w nIO nMax R B_A st₀)
      (kiObsInit S MP w nMax qTot (cnt 0) (cnt 1) R (kiInitCaps S b_ki) >>= fun st₀ =>
        kiObsRun S MP w nIO nMax R (simulateQ (simMPrimAdv ℓ Pt MP (BhGA S ℓ)) oa_in) st₀) := by
    have hDeqBindSupp : ∀ {ι : Type} {α β : Type} {T : OracleSpec.{0, 0} ι}
        {coin : QueryImpl unifSpec (OracleComp T)} (x : OracleComp T α) {f g : α → OracleComp T β},
        (∀ a ∈ support x, DEqS coin (f a) (g a)) → DEqS coin (x >>= f) (x >>= g) := by
      intro ι α β T coin x f g hfg
      induction x using OracleComp.inductionOn with
      | pure a => simp only [pure_bind]; exact hfg a (by supp_solve)
      | query_bind q mx ih =>
          rw [bind_assoc, bind_assoc]
          exact DEqS.bind (DEqS.refl _) fun v => ih v fun a ha =>
            hfg a (by supp_norm; exact ⟨v, by simp, ha⟩)
    unfold deqOnAnsAt; rw [simulateQ_bind, simulateQ_bind]
    refine hDeqBindSupp _ fun st₀ hst₀ =>
      deqOnAnsAt_stateT_of_deqOnAnsPred (bhGoodAns w S ℓ) (keyIndAnsBudget S)
        (kiObsInv S MP w nIO R) (kiObsHandle S MP w nIO nMax R)
        (kiObsHandle_fit_inv (w := w) (nIO := nIO) (nMax := nMax) (R := R))
        hDeqBA st₀ (kiObsInit_inv hObs hst₀) (fun _ _ => DEqS.refl _)
  have h3 := kiObs_B_A_eq_evalKernel MP b_ki hObs B_A hQBA.1 hQBA.2.1 hQBA.2.2 hFitIO
    oa_resamp hQB_res hFit_res hEq_res
  exact keyInd1KeyRo_advantage_eq_of_deqOnAnsAt hP ((h1.trans h2.symm).trans (h3.trans hDeqRe.symm))

end WithObsCtx

end ObsBridge

end KiFilterSemantics

/-! ## §3. Resumable 5-Cap + `MPrim`-Words Stage-2 Phase Execution Engine (`kiKindPhase_*`) -/

section KindPhaseExec

/-- Canonical query-buffer predicate exported by `KindChainWithin` / `KindLoopWithin`. -/
@[expose] def kiKindQBufOK (S : Setup) : ℕ → List Bool → Prop :=
  fun _ qbs => match qbs with | false :: _ => True | _ => ∃ kq : KeyIndQuery S, qbs = true :: BitCodec.encode kq

/-- Per-`KeyIndQuery` glue budget at stage `j`. -/
@[expose] def kiGameQueryGlue (w dfMax nMax : ℕ) : ℕ := 26 * nMax + 42 * w + 2 * dfMax + 160

/-- Per-phase non-game execution budget from `(tRem, cRem, wRem)`. -/
@[expose] def kiPhaseOwnBudget (_w subNumCallers dfMax tRem cRem wRem : ℕ) : ℕ :=
  2 * tRem + cRem * (180 + 2 * (subNumCallers + 6) + 2 * dfMax) + 34 * wRem + 80

private theorem ramStepWithin_pure_next_not_query {ι : Type} {spec : OracleSpec.{0, 0} ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r w T : ℕ} {p : RAMProgram r} {c c' : RAMCfg r}
    (hSW : ramStepWithin (spec := spec) w RAMMacros.none T p c = pure (.next c'))
    (ptr len outR outLen : Fin r) : p[c.pc]? ≠ some (.query ptr len outR outLen) := by
  intro hp; unfold ramStepWithin ramStep at hSW; simp only [hp, ramInstrPreCost] at hSW
  split_ifs at hSW with h1 h2
  · cases hDec : BitCodec.decode (α := spec.Domain)
        (unpackWords w c.data.mem (c.data.regs ptr) (c.data.regs len)) with
    | none => simp [hDec] at hSW
    | some _ => simp only [hDec] at hSW; cases hSW
  all_goals simp at hSW

private theorem decode_inl_head_false_ki {α β : Type} [BitCodec α] [BitCodec β]
    {bs rem : List Bool} {a : α}
    (hDec : BitCodec.decode (α := α ⊕ β) bs = some (.inl a, rem)) :
    ∃ tl : List Bool, bs = false :: tl := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at hDec
  · cases b0
    · exact ⟨tl, rfl⟩
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
      obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec; cases hEq

private theorem decode_inr_of_kiKindQBufOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    (hLawOut : LawfulBitCodec (KeyIndQuery S)) {rawLen : ℕ} {bs rem : List Bool} {kq : KeyIndQuery S}
    (hQB : kiKindQBufOK S rawLen bs)
    (hDec : BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain) bs = some (.inr kq, rem)) :
    bs = true :: BitCodec.encode kq ∧ rem = [] := by
  rcases bs with _ | ⟨b0, tl⟩
  · simp [BitCodec.decode] at hDec
  · cases b0
    · simp only [BitCodec.decode, Option.map_eq_some_iff] at hDec
      obtain ⟨⟨_, _⟩, _, hEq⟩ := hDec; cases hEq
    · obtain ⟨kq', hEq⟩ := hQB; injection hEq with _ hTl; subst hTl
      change Option.map (fun p : KeyIndQuery S × List Bool => (Sum.inr p.1, p.2))
        (BitCodec.decode (α := KeyIndQuery S) (BitCodec.encode kq')) = some (.inr kq, rem) at hDec
      have hLaw := hLawOut kq' []; rw [List.append_nil] at hLaw; rw [hLaw] at hDec
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq] at hDec
      obtain ⟨rfl, rfl⟩ := hDec; exact ⟨rfl, rfl⟩

/-- Paused mid-phase state context for a Stage-2 `R_kind` phase at `qUpPC`. -/
structure KiKindPhasePausedCtx (r₀ : ℕ) where
  c₀ : RAMCfg r₀
  ptr : Fin r₀
  len : Fin r₀
  outR : Fin r₀
  outLen : Fin r₀
  k : ℕ
  cRem : ℕ
  wRem : ℕ
  capsKi : KiCaps

section PausedDefs
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}

/-- Paused Stage-2 phase invariant (`kiKindPhasePaused`). -/
@[expose] def kiKindPhasePaused
    (nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀ : ℕ)
    {r₀ r_A : ℕ} (j : Fin 8) (hr₀ : r₀ ≤ 160) (p₀ : RAMProgram r₀)
    (post₀ : List Bool → RAMSnapshot r₀ → Prop) (postReserve : ℕ)
    (localInv : KiCfg r_A → Prop) (K_tree : (List Bool × RAMSnapshot r₀) → KiCaps → MpKIComp ℓ Pt S Bool)
    (kq : KeyIndQuery S) (cont : (keyIndSpec S).Range kq → MpKIComp ℓ Pt S Bool)
    (bRem : ℕ) (ctx : KiKindPhasePausedCtx r₀) (c : KiCfg r_A) : Prop :=
  let ansB := ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S) (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => nMax)
  let qBits := BitCodec.encode kq
  ∃ (hk : ctx.k < (advQuerySitesAux 0 p₀).length),
    (advQuerySitesAux 0 p₀)[ctx.k]? = some (ctx.c₀.pc, ctx.ptr, ctx.len, ctx.outR, ctx.outLen) ∧
    p₀[ctx.c₀.pc]? = some (.query ctx.ptr ctx.len ctx.outR ctx.outLen) ∧
    RAMDataFits w ctx.c₀.data ∧ ctx.c₀.time + 1 + wordsFor w (ctx.c₀.data.regs ctx.len) ≤ T_act ∧
    ctx.cRem ≤ c_act ∧ ctx.wRem ≤ w_act ∧ ctx.capsKi 0 + 1 ≤ qKi₀ ∧ qBits.length ≤ nMax ∧
    BitCodec.decode (α := (MPrimGA ℓ Pt + keyIndSpec S).Domain)
      (unpackWords w ctx.c₀.data.mem (ctx.c₀.data.regs ctx.ptr) (ctx.c₀.data.regs ctx.len)) =
      some (.inr kq, []) ∧
    (∀ x ∈ Finset.Ico (ctx.c₀.data.regs ctx.ptr)
      (ctx.c₀.data.regs ctx.ptr + wordsFor w (ctx.c₀.data.regs ctx.len)), x < bankSz w) ∧
    (∀ ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a },
      let bits := BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q' : (MPrimGA ℓ Pt + keyIndSpec S).Domain,
          (MPrimGA ℓ Pt + keyIndSpec S).Range q')
      let cNext := ramQueryNextCfg (spec := MPrimGA ℓ Pt + keyIndSpec S) w
        ctx.c₀ ctx.ptr ctx.len ctx.outR ctx.outLen (.inr kq) ans.1
      cNext.time ≤ T_act ∧ Fits w bits.length ∧
      (∀ x ∈ Finset.Ico (ctx.c₀.data.regs ctx.outR)
        (ctx.c₀.data.regs ctx.outR + (packBits w bits).length), x < bankSz w) ∧
      (∃ fuelNext : ℕ, RAMDataFits w cNext.data ∧
        ramRunHaltsAt (MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_act Q₀ Sp₀ ansB
          (fun s => ∀ x ∈ s, x < bankSz w) post₀ fuelNext cNext ∧
        ramCanonQueriesWhere (MPrimGA ℓ Pt + keyIndSpec S) w (kiKindQBufOK S) p₀ T_act ansB fuelNext cNext ∧
        ramMPrimCountAt (MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_act ansB fuelNext ctx.cRem cNext ∧
        ramMPrimWordsAt (MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_act ansB fuelNext ctx.wRem cNext) ∧
      cont ans.1 = kiFilterTree nMax false
        (ramExec (spec := MPrimGA ℓ Pt + keyIndSpec S) w p₀ T_decl cNext)
        ctx.capsKi (fun o c' => K_tree (ramPhaseToPair o) c')) ∧
    c.data.regs (sBank j) = stageBank w j ∧ c.data.regs (sSavePh j) = phIdx ∧
    c.data.regs (sSaveQLen j) = qBits.length ∧
    c.data.regs (sSaveOut j) =
      (if ctx.c₀.data.regs ctx.outR < bankSz w then ctx.c₀.data.regs ctx.outR + stageBank w j
       else stageBank w j) ∧
    c.data.regs (sSaveRet j) = ctx.k ∧
    (∀ k : Fin 5, c.data.regs (kiCapReg j k) = ctx.capsKi k) ∧
    (∀ k : Fin 5, Fits w (ctx.capsKi k)) ∧
    unpackWords w c.data.mem (sRawQSlot w slotWords j) qBits.length = qBits ∧
    (∀ idx : Fin r₀, c.data.regs (fR (embStage j (by omega : r₀ ≤ 256) idx)) = ctx.c₀.data.regs idx) ∧
    (∀ u < bankSz w, c.data.mem (stageBank w j + u) = ctx.c₀.data.mem u) ∧ localInv c ∧
    bRem = kiPhaseOwnBudget w subNumCallers dfMax (T_act - ctx.c₀.time) ctx.cRem ctx.wRem +
      ctx.capsKi 0 * kiGameQueryGlue w dfMax nMax + (24 * nMax + 21 * w + 2 * dfMax + 60) + postReserve

theorem kiKindPhasePaused_ext
    {nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀ : ℕ}
    {r₀ r_A : ℕ} {j : Fin 8} {hr₀ : r₀ ≤ 160} {p₀ : RAMProgram r₀}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop} {postReserve : ℕ}
    {localInv : KiCfg r_A → Prop} {K_tree : (List Bool × RAMSnapshot r₀) → KiCaps → MpKIComp ℓ Pt S Bool}
    (hSlotOut : wordsFor w nMax ≤ slotWords) (hLocalPres : KiLocalPres w slotWords j localInv)
    {kq cont bRem ctx c₁ c₂}
    (hP : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem ctx c₁)
    (hReg : ∀ rg, IsSavedBelow (j.val + 1) rg → c₂.data.regs rg = c₁.data.regs rg)
    (hMem : ∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → c₂.data.mem addr = c₁.data.mem addr) :
    kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem ctx c₂ := by
  have hj8 := j.isLt
  have hCtrl : ∀ i : Fin rChain, 3 ≤ i.val → i.val < 16 + 12 * (j.val + 1) →
      c₂.data.regs (fR i) = c₁.data.regs (fR i) := fun i h1 h2 =>
    hReg (fR i) (Or.inr ⟨i, Or.inl ⟨h1, h2⟩, rfl⟩)
  obtain ⟨hk, h1, h2, h3, h4, h5, h6, h7, hQL, h8, h9, h10,
    hBk, hPh, hSL, hSO, hSR, hCapsKi, hFitCapsKi, hRaw, hEmb, hBm, hLoc, hBR⟩ := hP
  refine ⟨hk, h1, h2, h3, h4, h5, h6, h7, hQL, h8, h9, h10,
    (hCtrl _ (by dsimp [sBank]; omega) (by dsimp [sBank]; omega)).trans hBk,
    (hCtrl _ (by dsimp [sSavePh]; omega) (by dsimp [sSavePh]; omega)).trans hPh,
    (hCtrl _ (by dsimp [sSaveQLen]; omega) (by dsimp [sSaveQLen]; omega)).trans hSL,
    (hCtrl _ (by dsimp [sSaveOut]; omega) (by dsimp [sSaveOut]; omega)).trans hSO,
    (hCtrl _ (by dsimp [sSaveRet]; omega) (by dsimp [sSaveRet]; omega)).trans hSR,
    fun k => (hReg (kiCapReg j k) (isSavedBelow_kiCapReg j k)).trans (hCapsKi k), hFitCapsKi,
    (unpackWords_congr w (sRawQSlot w slotWords j) (BitCodec.encode kq).length fun idx hidx =>
      hMem _ (Or.inr ⟨by unfold sRawQSlot slotBase; omega, by
        unfold sRawQSlot slotBase
        have h1' : idx < slotWords := lt_of_lt_of_le hidx (le_trans (wordsFor_mono w hQL) hSlotOut)
        have h2' : (4 + 3 * j.val + 1) * slotWords ≤ (3 + 3 * (j.val + 1)) * slotWords := by bound_solve
        rw [Nat.add_mul, Nat.one_mul] at h2'; omega⟩)).trans hRaw,
    fun idx => by
      have hi := idx.isLt
      rw [hReg (fR (embStage j (by omega : r₀ ≤ 256) idx))
        (Or.inr ⟨embStage j (by omega : r₀ ≤ 256) idx, Or.inr ⟨by dsimp [embStage]; omega, by dsimp [embStage]; omega⟩, rfl⟩), hEmb idx],
    fun u hu => by
      have hBelow1 : IsSavedMemBelow w slotWords (j.val + 1) (stageBank w j + u) := by
        left; unfold stageBank
        have : (4 + j.val) * bankSz w + bankSz w = (4 + (j.val + 1)) * bankSz w := by nat_ring
        omega
      rw [hMem _ hBelow1, hBm u hu],
    hLocalPres hLoc (fun rg hB => hReg rg (isSavedBelow_mono (Nat.le_succ _) hB))
      (fun addr hM => hMem addr (isSavedMemBelow_mono (Nat.le_succ _) hM))
      (hCtrl _ (by dsimp [sFuel1]; omega) (by dsimp [sFuel1]; omega))
      (hCtrl _ (by dsimp [sFuel2]; omega) (by dsimp [sFuel2]; omega))
      (hCtrl _ (by dsimp [sMode]; omega) (by dsimp [sMode]; omega))
      (hCtrl _ (by dsimp [sBit]; omega) (by dsimp [sBit]; omega)), hBR⟩

theorem kiKindPhasePaused_bRem_le
    {nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀ : ℕ}
    {r₀ r_A : ℕ} {j : Fin 8} {hr₀ : r₀ ≤ 160} {p₀ : RAMProgram r₀}
    {post₀ : List Bool → RAMSnapshot r₀ → Prop} {postReserve : ℕ}
    {localInv : KiCfg r_A → Prop} {K_tree : (List Bool × RAMSnapshot r₀) → KiCaps → MpKIComp ℓ Pt S Bool}
    {kq cont bRem ctx c}
    (hP : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem ctx c) :
    bRem ≤ kiPhaseOwnBudget w subNumCallers dfMax T_act c_act w_act +
      qKi₀ * kiGameQueryGlue w dfMax nMax + postReserve := by
  obtain ⟨_, _, _, _, _, hCLe, hWLe, hQLe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBR⟩ := hP
  have h1 : ctx.cRem * (180 + 2 * (subNumCallers + 6) + 2 * dfMax) ≤
      c_act * (180 + 2 * (subNumCallers + 6) + 2 * dfMax) := by bound_solve
  have h2 : (ctx.capsKi 0 + 1) * kiGameQueryGlue w dfMax nMax ≤
      qKi₀ * kiGameQueryGlue w dfMax nMax := by bound_solve
  rw [Nat.add_mul, Nat.one_mul] at h2
  unfold kiPhaseOwnBudget at hBR ⊢
  unfold kiGameQueryGlue at hBR h2 ⊢; omega

end PausedDefs

/-- Bundled phase-execution environment for Stage-2 `R_kind`. -/
structure KiKindPhaseEnv {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
    {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
    [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
    {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
    (PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP)
    {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type} where
  hLawOut : LawfulBitCodec (KeyIndQuery S)
  hNE_mp : ∀ mpq : (MPrimGA ℓ Pt).Domain, ∃ a, ShortAnsAt (MPrimGA ℓ Pt) (mprimAnsBudget ℓ) mpq a
  abortPC : ℕ
  dPC : ℕ
  faultPC : ℕ
  unitPC : ℕ
  routerPC : ℕ
  cap5GuardPC : ℕ
  stageAbortPC : ℕ
  rawBridgePC : ℕ
  qUpPC : ℕ
  exitPC : ℕ
  subNumCallers : ℕ
  dfMax : ℕ
  phIdx : ℕ
  nMax : ℕ
  T_act : ℕ
  T_decl : ℕ
  Q₀ : ℕ
  Sp₀ : ℕ
  c_act : ℕ
  w_act : ℕ
  qKi₀ : ℕ
  phaseDispPCs : List ℕ
  subRets : List ℕ
  extraRets : List ℕ
  p : KiProg r_A
  j : Fin 8
  hr₀ : r₀ ≤ 160
  p₀ : RAMProgram r₀
  post₀ : List Bool → RAMSnapshot r₀ → Prop
  G_geom : BankGeom w slotWords
  hMode : ModeSpec mode spec_out w clsP
  hSubRetsLen : subRets.length = subNumCallers
  hPhLt : phIdx < phaseDispPCs.length
  hPhLe6 : phaseDispPCs.length ≤ 6
  hPhDisp : phaseDispPCs[phIdx]'hPhLt = relocCallDispPC2 unitPC p₀
  H : HubCtx hrChain w maxTime abortPC dPC mode (hubBuf1Addr w) (hubBuf2Addr w) (bankSz w)
    ((subRets ++ phaseDispPCs) ++ extraRets) faultPC p
  hCallerFit : Fits w ((subNumCallers + phaseDispPCs.length) + extraRets.length)
  hSitesLt : (advQuerySitesAux 0 p₀).length < 2 ^ w
  hDf : advDispFuel (advQuerySitesAux 0 p₀).length ≤ dfMax
  hT₀Bank : T_act ≤ bankSz w
  hwT₀ : w * T_act < 2 ^ w
  hTLe : T_act ≤ T_decl
  hSlotOut : wordsFor w nMax ≤ slotWords
  hFitTotOut : Fits w (2 * nMax + 1)
  hBufOut : wordsFor w (2 * nMax) ≤ bankSz w
  hProgUnit : ProgAt p unitPC
    (relocCallUnit2 (r_A := r_A) (embStage j (by omega : r₀ ≤ 256)) (sBank j) (stageBank w j)
      (bankSz w) unitPC routerPC exitPC faultPC p₀)
  hProgRouter : ProgAt p routerPC
    (stagePhaseRouterCode j phIdx (subNumCallers + phIdx)
      (PE.midPrimHubPC (dPC + queryDispatchLen mode)) cap5GuardPC)
  hProgCap5 : ProgAt p cap5GuardPC (kiCap5GuardCode j nMax cap5GuardPC stageAbortPC rawBridgePC)
  hProgRawBr : ProgAt p rawBridgePC
    (stageRawQBridgeAndRetCode w slotWords j rawBridgePC qUpPC phaseDispPCs faultPC)
  Rel_final : Option (List Bool × KiCfg r_A) → β → Prop
  parentReserve : σ_ext → ℕ
  parentInv : σ_ext → KiCfg r_A → Prop
  hParentPres : KiParentPres w slotWords (j.val + 1) parentInv
  localInv : KiCfg r_A → Prop
  hLocalPres : KiLocalPres w slotWords j localInv
  K_tree : (List Bool × RAMSnapshot r₀) → KiCaps → MpKIComp ℓ Pt S Bool
  postReserve : ℕ
  stepGame : KiStepGameFn ℓ Pt (keyIndSpec S) spec_out (fun _ => nMax) ansOut Bool σ_ext β
  K_final : Bool → σ_ext → KiOutComp spec_out ansOut β
  hAbort : ∀ (st : σ_ext) (caps : Fin 4 → ℕ) (c_ab : KiCfg r_A),
    GlobalStateInv w c_ab → parentInv st c_ab →
    (∀ cls : Fin 4, c_ab.data.regs (capReg cls) = caps cls) →
    c_ab.pc = stageAbortPC → c_ab.time + 20 + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime c_ab) (K_final false st)
  hStepGame : ∀ (kq : KeyIndQuery S) (cont : (keyIndSpec S).Range kq → MpKIComp ℓ Pt S Bool)
    (st : σ_ext) (caps : Fin 4 → ℕ) (bRem : ℕ) (pCtx : KiKindPhasePausedCtx r₀) (c_up : KiCfg r_A)
    (K_after : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a } →
      σ_ext → KiOutComp spec_out ansOut β),
    (BitCodec.encode kq).length ≤ nMax → GlobalStateInv w c_up → parentInv st c_up →
    kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      nMax w slotWords subNumCallers dfMax phIdx T_act T_decl Q₀ Sp₀ c_act w_act qKi₀
      j hr₀ p₀ post₀ postReserve localInv K_tree kq cont bRem pCtx c_up →
    (∀ cls : Fin 4, c_up.data.regs (capReg cls) = caps cls) → c_up.pc = qUpPC →
    c_up.data.regs regOutPtr = upGQSlot w slotWords (j.val + 1) →
    c_up.data.regs regOutLen = (BitCodec.encode kq).length →
    unpackWords w c_up.data.mem (upGQSlot w slotWords (j.val + 1)) (BitCodec.encode kq).length =
      BitCodec.encode kq →
    c_up.time + bRem + parentReserve st ≤ maxTime →
    (∀ (ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => nMax) kq a })
       (ansBits : List Bool) (st' : σ_ext) (caps' : Fin 4 → ℕ) (cRet : KiCfg r_A),
      BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = BitCodec.encode kq ++ ansBits →
      ansBits.length ≤ nMax → GlobalStateInv w cRet → parentInv st' cRet →
      (∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps' cls) →
      cRet.pc = rawBridgePC + 58 → cRet.data.regs regALen = ansBits.length →
      unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits →
      (4 + (j.val + 1)) * bankSz w ≤ cRet.data.regs regAPtr →
      (cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
        (slotBase w slotWords (4 + 3 * (j.val + 1)) ≤ cRet.data.regs regAPtr ∧
          cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w)) →
      (∀ rg, IsSavedBelow (j.val + 1) rg → cRet.data.regs rg = c_up.data.regs rg) →
      (∀ addr, IsSavedMemBelow w slotWords (j.val + 1) addr → cRet.data.mem addr = c_up.data.mem addr) →
      cRet.time + bRem + parentReserve st' ≤ maxTime →
      CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
        (KiSimOut spec_out ansOut w p maxTime cRet) (K_after ans st')) →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps
      (KiSimOut spec_out ansOut w p maxTime c_up) (stepGame kq cont st K_after)
  hExit : ∀ (out₀ : List Bool) (snap' : RAMSnapshot r₀) (caps_ki' : KiCaps)
    (st : σ_ext) (caps' : Fin 4 → ℕ) (c_ex : KiCfg r_A),
    RAMDataFits w snap'.data → post₀ out₀ snap' → GlobalStateInv w c_ex → parentInv st c_ex →
    localInv c_ex → (∀ cls : Fin 4, c_ex.data.regs (capReg cls) = caps' cls) →
    (∀ k : Fin 5, c_ex.data.regs (kiCapReg j k) = caps_ki' k) →
    (∀ k : Fin 5, Fits w (caps_ki' k)) → caps_ki' 0 ≤ qKi₀ →
    c_ex.data.regs (sBank j) = stageBank w j → c_ex.pc = exitPC →
    (c_ex.data.regs regALen = out₀.length ∧ Fits w out₀.length) →
    stageBank w j ≤ c_ex.data.regs regAPtr →
    c_ex.data.regs regAPtr + wordsFor w out₀.length ≤ stageBank w j + bankSz w →
    unpackWords w c_ex.data.mem (c_ex.data.regs regAPtr) out₀.length = out₀ →
    (∀ i : Fin r₀, c_ex.data.regs (fR (embStage j (by omega : r₀ ≤ 256) i)) = snap'.data.regs i) →
    (∀ u < bankSz w, c_ex.data.mem (stageBank w j + u) = snap'.data.mem u) →
    c_ex.time + caps_ki' 0 * kiGameQueryGlue w dfMax nMax + postReserve + parentReserve st ≤ maxTime →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) Rel_final caps'
      (KiSimOut spec_out ansOut w p maxTime c_ex)
      (kiFold PE.simMPrim stepGame K_final (K_tree (out₀, snap') caps_ki') st)

private theorem kiKind_bankEnd12 {w : ℕ} (j : Fin 8) :
    stageBank w j + bankSz w ≤ 12 * bankSz w := by
  have hj8 := j.isLt
  calc stageBank w j + bankSz w = (4 + j.val + 1) * bankSz w := by unfold stageBank; nat_ring
    _ ≤ 12 * bankSz w := by bound_solve

section WithEnv
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] {S : Setup}
  {ιOut : Type} {spec_out : OracleSpec.{0, 0} ιOut}
  [BitCodec spec_out.Domain] [BitCodec (Σ q : spec_out.Domain, spec_out.Range q)]
  {ansOut : spec_out.Domain → ℕ} {mode : CapMode} {clsP : Fin 4 → spec_out.Domain → Bool}
  {PE : KiPrimEnv ℓ Pt spec_out ansOut mode clsP}
  {r₀ r_A w slotWords maxTime : ℕ} {σ_ext β : Type}

local notation:max "KPE" =>
  KiKindPhaseEnv (S := S) PE (r₀ := r₀) (r_A := r_A) (w := w) (slotWords := slotWords)
    (maxTime := maxTime) (σ_ext := σ_ext) (β := β)
local notation:max "KIW" => MPrimGA ℓ Pt + keyIndSpec S
local notation:max "KIAns" =>
  fun nMax : ℕ => ansBudgetSum (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
    (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => nMax)
local notation:max "KI20" =>
  ansBudgetSum (mprimAnsBudget ℓ (Pt := Pt)) (fun _ : KeyIndQuery S => 2 ^ 20)

private theorem kiKind_ret_to_disp (E : KPE)
    {kq : KeyIndQuery S} {cont : (keyIndSpec S).Range kq → MpKIComp ℓ Pt S Bool}
    {bRem : ℕ} {pCtx : KiKindPhasePausedCtx r₀}
    {ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => E.nMax) kq a }}
    {ansBits : List Bool} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {cRet : KiCfg r_A}
    (hPairEnc : BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = BitCodec.encode kq ++ ansBits)
    (hAnsBitsLe : ansBits.length ≤ E.nMax) (hGRet : GlobalStateInv w cRet) (hPRet : E.parentInv st₀ cRet)
    (hPaused : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      E.nMax w slotWords E.subNumCallers E.dfMax E.phIdx E.T_act E.T_decl E.Q₀ E.Sp₀ E.c_act E.w_act E.qKi₀
      E.j E.hr₀ E.p₀ E.post₀ E.postReserve E.localInv E.K_tree kq cont bRem pCtx cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps₀ cls)
    (hpcRet : cRet.pc = E.rawBridgePC + 58) (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (E.j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hTimeRet : cRet.time + bRem + E.parentReserve st₀ ≤ maxTime) :
    let cNext := ramQueryNextCfg (spec := KIW) w pCtx.c₀ pCtx.ptr pCtx.len pCtx.outR pCtx.outLen (.inr kq) ans.1
    let bits := BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q', (KIW).Range q')
    ∃ (c_d : KiCfg r_A) (hk : pCtx.k < (advQuerySitesAux 0 E.p₀).length) (fuelNext : ℕ),
      (advQuerySitesAux 0 E.p₀)[pCtx.k]'hk = (pCtx.c₀.pc, pCtx.ptr, pCtx.len, pCtx.outR, pCtx.outLen) ∧
      ramExec (spec := spec_out) w E.p maxTime cRet = ramExec (spec := spec_out) w E.p maxTime c_d ∧
      RAMDataFits w cNext.data ∧
      ramRunHaltsAt KIW w E.p₀ E.T_act E.Q₀ E.Sp₀ (KIAns E.nMax) (fun s => ∀ x ∈ s, x < bankSz w) E.post₀ fuelNext cNext ∧
      ramCanonQueriesWhere KIW w (kiKindQBufOK S) E.p₀ E.T_act (KIAns E.nMax) fuelNext cNext ∧
      ramMPrimCountAt KIW w E.p₀ E.T_act (KIAns E.nMax) fuelNext pCtx.cRem cNext ∧
      ramMPrimWordsAt KIW w E.p₀ E.T_act (KIAns E.nMax) fuelNext pCtx.wRem cNext ∧
      pCtx.cRem ≤ E.c_act ∧ pCtx.wRem ≤ E.w_act ∧ pCtx.capsKi 0 ≤ E.qKi₀ ∧ (∀ k' : Fin 5, Fits w (pCtx.capsKi k')) ∧
      GlobalStateInv w c_d ∧ E.parentInv st₀ c_d ∧ E.localInv c_d ∧
      (∀ cls : Fin 4, c_d.data.regs (capReg cls) = caps₀ cls) ∧
      (∀ k' : Fin 5, c_d.data.regs (kiCapReg E.j k') = pCtx.capsKi k') ∧
      c_d.data.regs (sBank E.j) = stageBank w E.j ∧ c_d.pc = relocCallDispPC2 E.unitPC E.p₀ ∧
      c_d.data.regs regOutLen = bits.length ∧ c_d.data.regs regRetIdx = pCtx.k ∧
      (∀ i : Fin r₀, c_d.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = pCtx.c₀.data.regs i) ∧
      (∀ u < bankSz w, c_d.data.mem (stageBank w E.j + u) = cNext.data.mem u) ∧
      c_d.time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) +
        kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - cNext.time) pCtx.cRem pCtx.wRem +
        pCtx.capsKi 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime ∧
      cont ans.1 = kiFilterTree E.nMax false (ramExec (spec := KIW) w E.p₀ E.T_decl cNext)
        pCtx.capsKi (fun o c' => E.K_tree (ramPhaseToPair o) c') := by
  have hr₀ := E.hr₀; have hr256 : r₀ ≤ 256 := by omega
  have hFitPh : Fits w E.phIdx := by have hCF := E.hCallerFit; have hPL := E.hPhLt; unfold Fits at hCF ⊢; omega
  obtain ⟨hk, hSite?, _, _, _, hCLe, hWLe, hQLe, hQLenLe, _, _, hAnsAll,
    hBkRet, hPhRet, hSLRet, hSORet, hSRRet, hKiCapsRet, hFitCapsKi, hRawSaveRet, hEmbRet,
    hBankMemRet, hLRet, hBR⟩ := hPaused
  have hSite : (advQuerySitesAux 0 E.p₀)[pCtx.k]'hk = (pCtx.c₀.pc, pCtx.ptr, pCtx.len, pCtx.outR, pCtx.outLen) := by
    rw [List.getElem?_eq_getElem hk] at hSite?; exact Option.some.inj hSite?
  obtain ⟨_, _, hIcoAns, ⟨fuelNext, hFitsNext, hHNext, hCNext, hCntNext, hWNext⟩, hContEq⟩ := hAnsAll ans
  let qBits := BitCodec.encode kq
  let bits := BitCodec.encode (⟨.inr kq, ans.1⟩ : Σ q', (KIW).Range q')
  have hBitsEq : bits = true :: (qBits ++ ansBits) := by
    change true :: BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = _; rw [hPairEnc]
  obtain ⟨c_d, hExRet, hGD, hpcD, hOLD, hRID, hMemBankD, hPD, hLD, hCapsD, hBkD, htD, hFrD⟩ :=
    kiStagePhase_ret_step (spec_out := spec_out) (maxTime := maxTime) (parentInv := E.parentInv)
      E.j qBits ansBits bits E.G_geom E.hPhLt hFitPh E.hProgRawBr E.hParentPres E.hLocalPres
      hBitsEq hpcRet hGRet hPRet hLRet (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl, rfl, rfl, rfl⟩
      hCapsRet hBkRet hPhRet hRawSaveRet hSLRet hSORet hALRet hUnpRet hAnsLoc hBankMemRet hIcoAns
      (le_trans (wordsFor_mono w hQLenLe) E.hSlotOut)
      (by have := E.hFitTotOut; dsimp only [qBits]; unfold Fits at this ⊢; omega)
      (le_trans (wordsFor_mono w (by dsimp only [qBits]; omega)) E.hBufOut)
      (by rw [hBR] at hTimeRet; have := E.hPhLt; have := E.hPhLe6; dsimp only [qBits]; omega)
  have hTSubLe : E.T_act - (ramQueryNextCfg (spec := KIW) w pCtx.c₀ pCtx.ptr pCtx.len pCtx.outR pCtx.outLen (.inr kq) ans.1).time ≤
      E.T_act - pCtx.c₀.time := Nat.sub_le_sub_left (by dsimp [ramQueryNextCfg]; omega) E.T_act
  refine ⟨c_d, hk, fuelNext, hSite, hExRet, hFitsNext, hHNext, hCNext, hCntNext, hWNext,
    hCLe, hWLe, by omega, hFitCapsKi, hGD, hPD, hLD, hCapsD,
    fun k' => (hFrD (kiCapReg E.j k') (ki_fR_not_mem_retRegs _)).trans (hKiCapsRet k'),
    hBkD, hpcD.trans E.hPhDisp, hOLD, hRID.trans hSRRet,
    fun i => (hFrD _ (ki_fR_not_mem_retRegs _)).trans (hEmbRet i), hMemBankD,
    by rw [hBR] at hTimeRet; unfold kiPhaseOwnBudget at hTimeRet ⊢
       have := E.hPhLt; have := E.hPhLe6; have := E.hDf; dsimp only [qBits] at htD; omega, hContEq⟩

private abbrev KiKindPhaseState (σ_ext : Type) := ℕ × ℕ × KiCaps × σ_ext

private def kiKindPhaseInv (E : KPE) (f : ℕ) (c₀' : RAMCfg r₀) (s : KiKindPhaseState σ_ext)
    (caps : Fin 4 → ℕ) (c : KiCfg r_A) : Prop :=
  ramCanonQueriesWhere KIW w (kiKindQBufOK S) E.p₀ E.T_act (KIAns E.nMax) f c₀' ∧
  ramMPrimCountAt KIW w E.p₀ E.T_act (KIAns E.nMax) f s.1 c₀' ∧
  ramMPrimWordsAt KIW w E.p₀ E.T_act (KIAns E.nMax) f s.2.1 c₀' ∧
  s.1 ≤ E.c_act ∧ s.2.1 ≤ E.w_act ∧ s.2.2.1 0 ≤ E.qKi₀ ∧ (∀ k : Fin 5, Fits w (s.2.2.1 k)) ∧
  GlobalStateInv w c ∧ E.parentInv s.2.2.2 c ∧ E.localInv c ∧
  (∀ cls : Fin 4, c.data.regs (capReg cls) = caps cls) ∧
  (∀ k : Fin 5, c.data.regs (kiCapReg E.j k) = s.2.2.1 k) ∧
  c.data.regs (sBank E.j) = stageBank w E.j ∧
  c.time + kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - c₀'.time) s.1 s.2.1 +
    s.2.2.1 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve s.2.2.2 ≤ maxTime

private def kiKindPhaseRHS (E : KPE) (c₀' : RAMCfg r₀) (s : KiKindPhaseState σ_ext) : KiOutComp spec_out ansOut β :=
  kiFold PE.simMPrim E.stepGame E.K_final
    (kiFilterTree E.nMax false (ramExec (spec := KIW) w E.p₀ E.T_decl c₀')
      s.2.2.1 (fun o c' => E.K_tree (ramPhaseToPair o) c')) s.2.2.2

private structure KiQSite (E : KPE) (f : ℕ) (c₀_q : RAMCfg r₀) (cRem' wRem' : ℕ) (caps_ki : KiCaps)
    (st : σ_ext) (caps : Fin 4 → ℕ) (c_L c_q : KiCfg r_A) (ptr len outR outLen : Fin r₀)
    (k : ℕ) (q_src : (KIW).Domain) (rem : List Bool) : Prop where
  hInv : kiKindPhaseInv E (f + 1) c₀_q (cRem', wRem', caps_ki, st) caps c_L
  hp₀Q : E.p₀[c₀_q.pc]? = some (.query ptr len outR outLen)
  hPreTQ : c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) ≤ E.T_act
  hFitInQ : Fits w (c₀_q.data.regs ptr + wordsFor w (c₀_q.data.regs len))
  hDecQ : BitCodec.decode (α := (KIW).Domain) (unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)) = some (q_src, rem)
  hAnsQ : ∀ a, ShortAnsAt KIW (KIAns E.nMax) q_src a →
    let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (KIW).Range q')
    let cNext := ramQueryNextCfg (spec := KIW) w c₀_q ptr len outR outLen q_src a
    Fits w bits.length ∧ Fits w (c₀_q.data.regs outR + (packBits w bits).length) ∧
    c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length ≤ E.T_act ∧
    (∀ x ∈ Finset.Ico (c₀_q.data.regs outR) (c₀_q.data.regs outR + (packBits w bits).length), x < bankSz w) ∧
    RAMDataFits w cNext.data ∧
    RAMStep.next cNext ∈ supportAnsAt (KIAns E.nMax) (ramStepWithin (spec := KIW) w RAMMacros.none E.T_act E.p₀ c₀_q) ∧
    ramRunHaltsAt KIW w E.p₀ E.T_act E.Q₀ E.Sp₀ (KIAns E.nMax)
      (fun s => ∀ x ∈ s, x < bankSz w) (fun out snap => Fits w out.length ∧ E.post₀ out snap) f cNext
  hpcQ : c_q.pc = E.routerPC
  hALQ : c_q.data.regs regALen = c₀_q.data.regs len
  hAPHiQ : c_q.data.regs regAPtr + wordsFor w (c_q.data.regs regALen) ≤ stageBank w E.j + bankSz w
  hUnpQ : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) =
    unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)
  hAOQ : c_q.data.regs regAOut = if c₀_q.data.regs outR < bankSz w then c₀_q.data.regs outR + stageBank w E.j else stageBank w E.j
  hRIQ : c_q.data.regs regRetIdx = k
  hRegsQ : ∀ i : Fin r₀, c_q.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = c₀_q.data.regs i
  hMemBankQ : ∀ u < bankSz w, c_q.data.mem (stageBank w E.j + u) = c₀_q.data.mem u
  htQ : c_q.time ≤ c_L.time + 11
  htcQ : c_q.touched = c_L.touched
  hmemQ : c_q.data.mem = c_L.data.mem
  hFrQ : ∀ rg, rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _) → c_q.data.regs rg = c_L.data.regs rg
  hCont : ∀ (a : { a : (KIW).Range q_src // ShortAnsAt KIW (KIAns E.nMax) q_src a })
    (st' : KiKindPhaseState σ_ext) (caps' : Fin 4 → ℕ) (c_d : KiCfg r_A),
    let cNext := ramQueryNextCfg (spec := KIW) w c₀_q ptr len outR outLen q_src a.1
    c_d.pc = relocCallDispPC2 E.unitPC E.p₀ → c_d.data.regs regZero = 0 →
    c_d.data.regs regOutLen = (BitCodec.encode (⟨q_src, a.1⟩ : Σ q', (KIW).Range q')).length →
    c_d.data.regs regRetIdx = k →
    (∀ i : Fin r₀, c_d.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = c₀_q.data.regs i) →
    (∀ u < bankSz w, c_d.data.mem (stageBank w E.j + u) = cNext.data.mem u) →
    c_d.time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) ≤ maxTime →
    (∀ c_L' : KiCfg r_A, c_L'.time ≤ c_d.time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) →
      c_L'.queries = c_d.queries → c_L'.touched = c_d.touched → c_L'.data.mem = c_d.data.mem →
      (∀ rg, rg ≠ regTmp1 → rg ≠ fR (embStage E.j (by have := E.hr₀; omega) outLen) →
        c_L'.data.regs rg = c_d.data.regs rg) → kiKindPhaseInv E f cNext st' caps' c_L') →
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps'
      (KiSimOut spec_out ansOut w E.p maxTime c_d) (kiKindPhaseRHS E cNext st')

private theorem kiKindPhase_condShort {E : KPE} {f cRem' wRem' k : ℕ} {c₀_q : RAMCfg r₀}
    {caps_ki : KiCaps} {st : σ_ext} {caps : Fin 4 → ℕ} {c_L c_q : KiCfg r_A}
    {ptr len outR outLen : Fin r₀} {q_src : (KIW).Domain} {rem : List Bool}
    (Q : KiQSite E f c₀_q cRem' wRem' caps_ki st caps c_L c_q ptr len outR outLen k q_src rem)
    (a : (KIW).Range q_src) (ha : ShortAnsAt KIW (KIAns E.nMax) q_src a) :
    (let bits := BitCodec.encode (⟨q_src, a⟩ : Σ q', (KIW).Range q')
     let tNext := c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length
     if Fits w bits.length ∧ Fits w (c₀_q.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
       ramExec (spec := KIW) w E.p₀ E.T_decl (ramQueryNextCfg (spec := KIW) w c₀_q ptr len outR outLen q_src a)
     else pure none) =
    ramExec (spec := KIW) w E.p₀ E.T_decl (ramQueryNextCfg (spec := KIW) w c₀_q ptr len outR outLen q_src a) := by
  obtain ⟨hFB, hFO, hTA, _⟩ := Q.hAnsQ a ha
  simp only [hFB, hFO, le_trans hTA E.hTLe, and_self, ↓reduceIte]

private theorem kiKindPhase_mprim_arm (E : KPE) {f : ℕ} {c₀_q : RAMCfg r₀} {cRem' wRem' : ℕ} {caps_ki : KiCaps}
    {st : σ_ext} {caps : Fin 4 → ℕ} {c_L c_q : KiCfg r_A} {ptr len outR outLen : Fin r₀}
    {k : ℕ} {mpq : (MPrimGA ℓ Pt).Domain} {rem : List Bool}
    (Q : KiQSite E f c₀_q cRem' wRem' caps_ki st caps c_L c_q ptr len outR outLen k (.inl mpq) rem) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps
      (KiSimOut spec_out ansOut w E.p maxTime c_q) (kiKindPhaseRHS E c₀_q (cRem', wRem', caps_ki, st)) := by
  have hCondShort := kiKindPhase_condShort Q
  obtain ⟨hInv, hp₀Q, hPreTQ, hFitInQ, hDecQ, hAnsQ, hpcQ, hALQ, hAPHiQ, hUnpQ,
    hAOQ, hRIQ, hRegsQ, hMemBankQ, htQ, htcQ, hmemQ, hFrQ, hCont⟩ := Q
  let c₀_next := fun a => ramQueryNextCfg (spec := KIW) w c₀_q ptr len outR outLen (.inl mpq) a
  have hr₀ := E.hr₀; have hr256 : r₀ ≤ 256 := by omega
  obtain ⟨hCN, hCt, hWd, hCLe', hWLe', hQKiLe', hFitKi, hGPre, hPPre, hLPre, hCapsPre, hKiPre, hBkPre, hTPre⟩ := hInv
  dsimp only at hCt hWd hCLe' hWLe' hQKiLe' hFitKi hPPre hKiPre hTPre
  have hEx₀ := ramExec_query_step_eq hp₀Q (le_trans hPreTQ E.hTLe) hFitInQ hDecQ
  dsimp only [kiKindPhaseRHS]; rw [hEx₀]
  obtain ⟨tl_mp, hBsFalse⟩ := decode_inl_head_false_ki hDecQ
  have hHdFalse : (unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)).head? = some false := by
    rw [hBsFalse]; rfl
  obtain ⟨a₀_mp, ha₀_mp⟩ := E.hNE_mp mpq
  have hS0 := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
    (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) mpq a₀_mp).2 ha₀_mp
  obtain ⟨_, _, _, _, _, hMem0, _⟩ := hAnsQ a₀_mp hS0
  have hCnt0 := hCt (.next (c₀_next a₀_mp)) hMem0; simp only [hp₀Q, hHdFalse, ↓reduceIte] at hCnt0
  have hW0 := hWd (.next (c₀_next a₀_mp)) hMem0; simp only [hp₀Q, hHdFalse, ↓reduceIte] at hW0
  have hcRemPos : 1 ≤ cRem' := hCnt0.1
  have hReqWordsLeW : wordsFor w (c₀_q.data.regs len) ≤ wRem' := by
    have h1 := hW0.1; dsimp only [c₀_next, ramQueryNextCfg] at h1; omega
  have hCSplit : cRem' * (180 + 2 * (E.subNumCallers + 6) + 2 * E.dfMax) =
      (cRem' - 1) * (180 + 2 * (E.subNumCallers + 6) + 2 * E.dfMax) +
      (180 + 2 * (E.subNumCallers + 6) + 2 * E.dfMax) := by
    cases cRem' with | zero => omega | succ m => simp [Nat.succ_mul]
  change CoupPureQB4 _ E.Rel_final caps _
    (PE.simMPrim mpq >>= fun ans =>
      kiFold PE.simMPrim E.stepGame E.K_final
        (kiFilterTree E.nMax false
          (let bits := BitCodec.encode (⟨.inl mpq, ans.1⟩ : Σ q', (KIW).Range q')
           let tNext := c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length
           if Fits w bits.length ∧ Fits w (c₀_q.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
             ramExec (spec := KIW) w E.p₀ E.T_decl (c₀_next ans.1)
           else pure none) caps_ki (fun o c' => E.K_tree (ramPhaseToPair o) c')) st)
  intro hQB; obtain ⟨hCapPos, hNextQB⟩ := PE.hSimQB mpq _ caps hQB
  obtain ⟨nextC, hSimP, hPropsP⟩ := kiStage_midMPrim_step (G_out := keyIndSpec S) (parentInv := E.parentInv)
    PE E.j hr256 E.p₀ E.G_geom E.hMode E.hSubRetsLen E.hPhLt E.hPhDisp E.H E.hCallerFit
    E.hT₀Bank E.hwT₀ E.hProgRouter E.hParentPres E.hLocalPres hGPre hPPre hLPre hCapsPre hBkPre
    hCapPos hpcQ hALQ hAPHiQ hAOQ (by rw [hUnpQ]; exact hDecQ) (hUnpQ.trans hBsFalse)
    hRegsQ hMemBankQ htcQ hmemQ hFrQ hPreTQ
    (by unfold kiPhaseOwnBudget at hTPre; omega) (by unfold kiPhaseOwnBudget at hTPre; omega)
    (fun a ha => by
      have hS := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
        (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) mpq a).2 ha
      obtain ⟨_, _, hTAns, hIcoAns, _, hMemA, _⟩ := hAnsQ a hS
      have hWa := hWd (.next (c₀_next a)) hMemA; simp only [hp₀Q, hHdFalse, ↓reduceIte] at hWa
      have hWUse : wordsFor w (c₀_q.data.regs len) +
          (packBits w (BitCodec.encode (⟨.inl mpq, a⟩ : Σ q', (KIW).Range q'))).length ≤ wRem' := by
        have h1 := hWa.1; dsimp only [c₀_next, ramQueryNextCfg] at h1; omega
      exact ⟨hTAns, hIcoAns, by unfold kiPhaseOwnBudget at hTPre; have := E.hPhLt; have := E.hPhLe6; omega⟩)
  rw [hSimP]
  refine CoupPure.bind (CoupPure.refl (PE.simMPrim mpq)) fun ans₁ ans₂ hEqAns => ?_
  subst hEqAns
  have hS₁ := (shortAnsAt_sum_inl_iff (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
    (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) mpq ans₁.1).2 ans₁.2
  obtain ⟨hGNext, hpcNext, hOLNext, hRINext, hPNext, hLNext, hCapsNext, hBkNext, hRegsNext, hMemNext, htNext, hExtra⟩ := hPropsP ans₁
  obtain ⟨_, _, _, _, _, hMemAns, _⟩ := hAnsQ ans₁.1 hS₁
  have hCnt1 := hCt (.next (c₀_next ans₁.1)) hMemAns; simp only [hp₀Q, hHdFalse, ↓reduceIte] at hCnt1
  have hW1 := hWd (.next (c₀_next ans₁.1)) hMemAns; simp only [hp₀Q, hHdFalse, ↓reduceIte] at hW1
  let bits := BitCodec.encode (⟨.inl mpq, ans₁.1⟩ : Σ q', (KIW).Range q')
  let usedW := wordsFor w (c₀_q.data.regs len) + (packBits w bits).length
  have hUsedWEq : (c₀_next ans₁.1).time - c₀_q.time - 1 = usedW := by dsimp only [c₀_next, ramQueryNextCfg, usedW, bits]; omega
  have hUsedWLe : usedW ≤ wRem' := by rw [← hUsedWEq]; exact hW1.1
  have hTSubLeP : E.T_act - (c₀_next ans₁.1).time ≤ E.T_act - c₀_q.time :=
    Nat.sub_le_sub_left (by dsimp [c₀_next, ramQueryNextCfg]; omega) E.T_act
  have hTimeNext : (nextC ans₁).time + (2 * advDispFuel (advQuerySitesAux 0 E.p₀).length + 2) +
      kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - (c₀_next ans₁.1).time) (cRem' - 1) (wRem' - usedW) +
      caps_ki 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st ≤ maxTime := by
    unfold kiPhaseOwnBudget at hTPre ⊢; rw [hCSplit] at hTPre
    dsimp only [usedW, bits] at hUsedWLe htNext hTPre ⊢
    have h1 := E.hPhLt; have h2 := E.hPhLe6; have h3 := E.hDf; clear * - hTPre htQ htNext hUsedWLe hTSubLeP h1 h2 h3; omega
  have hKiNext : ∀ k' : Fin 5, (nextC ans₁).data.regs (kiCapReg E.j k') = caps_ki k' := fun k' =>
    (hExtra (kiCapReg E.j k') (isHubSavedReg_kiCapReg E.j k' (mprimCls mpq))
      (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val))
      (kiCapReg_ne_sys E.j k' 16 (by decide)) (ki_fR_not_mem_qRegs _)).trans (hKiPre k')
  have hNQ := hNextQB ans₁
  have hCS := hCondShort ans₁.1 hS₁; dsimp only at hCS hNQ ⊢; rw [hCS] at hNQ ⊢
  exact hCont ⟨ans₁.1, hS₁⟩ (cRem' - 1, wRem' - usedW, caps_ki, st)
    (Function.update caps (mprimCls mpq) (caps (mprimCls mpq) - 1)) (nextC ans₁)
    hpcNext hGNext.hZero hOLNext (hRINext.trans hRIQ) hRegsNext hMemNext (by omega)
    (fun c_L' htL' _ htcL' hmemL' hFrL' => by
      obtain ⟨hGL', hPL', hLL', hCapsL', hBkL'⟩ := kiStagePhase_disp_pres (parentInv := E.parentInv) E.j hr256 outLen
        E.hParentPres E.hLocalPres hGNext hPNext hLNext hCapsNext hBkNext htcL' hmemL' hFrL'
      exact ⟨hCN.2 (.next _) hMemAns, hCnt1.2, by rw [← hUsedWEq]; exact hW1.2,
        by dsimp only; omega, by dsimp only; omega, hQKiLe', hFitKi, hGL', hPL', hLL', hCapsL',
        fun k' => (hFrL' (kiCapReg E.j k') (kiCapReg_ne_sys E.j k' 16 (by decide))
          (kiCapReg_ne_embStage E.j hr₀ k' outLen)).trans (hKiNext k'),
        hBkL', by dsimp only [c₀_next] at hTimeNext ⊢; clear * - hTimeNext htL'; omega⟩) hNQ

private theorem kiKindPhase_keyInd_arm (E : KPE) {f : ℕ} {c₀_q : RAMCfg r₀} {cRem' wRem' : ℕ} {caps_ki : KiCaps}
    {st : σ_ext} {caps : Fin 4 → ℕ} {c_L c_q : KiCfg r_A} {ptr len outR outLen : Fin r₀}
    {k : ℕ} {kq : KeyIndQuery S} {rem : List Bool}
    (Q : KiQSite E f c₀_q cRem' wRem' caps_ki st caps c_L c_q ptr len outR outLen k (.inr kq) rem)
    (hFitsQ : RAMDataFits w c₀_q.data) (hk : k < (advQuerySitesAux 0 E.p₀).length)
    (hSiteQ : (advQuerySitesAux 0 E.p₀)[k]'hk = (c₀_q.pc, ptr, len, outR, outLen))
    (hIcoInQ : ∀ x ∈ Finset.Ico (c₀_q.data.regs ptr) (c₀_q.data.regs ptr + wordsFor w (c₀_q.data.regs len)), x < bankSz w) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps
      (KiSimOut spec_out ansOut w E.p maxTime c_q) (kiKindPhaseRHS E c₀_q (cRem', wRem', caps_ki, st)) := by
  have hCondShort := kiKindPhase_condShort Q
  obtain ⟨hInv, hp₀Q, hPreTQ, hFitInQ, hDecQ, hAnsQ, hpcQ, hALQ, hAPHiQ, hUnpQ,
    hAOQ, hRIQ, hRegsQ, hMemBankQ, htQ, htcQ, hmemQ, hFrQ, hCont⟩ := Q
  let c₀_next := fun a => ramQueryNextCfg (spec := KIW) w c₀_q ptr len outR outLen (.inr kq) a
  have hw0 : 0 < w := by have := E.G_geom.hw_lo; omega
  have hr₀ := E.hr₀; have hr256 : r₀ ≤ 256 := by omega
  have hBankEnd12 := kiKind_bankEnd12 (w := w) E.j
  have hFitCaller : Fits w (E.subNumCallers + E.phIdx) := by have hCF := E.hCallerFit; have hPL := E.hPhLt; unfold Fits at hCF ⊢; omega
  have hFitPh : Fits w E.phIdx := by unfold Fits at hFitCaller ⊢; omega
  have hFitN1 : Fits w (E.nMax + 1) := by have := E.hFitTotOut; unfold Fits at this ⊢; omega
  obtain ⟨hCN, hCt, hWd, hCLe', hWLe', hQKiLe', hFitKi, hGPre, hPPre, hLPre, hCapsPre, hKiPre, hBkPre, hTPre⟩ := hInv
  dsimp only at hCt hWd hCLe' hWLe' hQKiLe' hFitKi hPPre hKiPre hTPre
  have hQBQ : kiKindQBufOK S (c₀_q.data.regs len) (unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)) := by
    unfold ramCanonQueriesWhere at hCN; rw [hp₀Q] at hCN; exact hCN.1 hPreTQ
  have hRawLen := unpackWords_length hw0 c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)
  have hEx₀ := ramExec_query_step_eq hp₀Q (le_trans hPreTQ E.hTLe) hFitInQ hDecQ
  dsimp only [kiKindPhaseRHS]; rw [hEx₀]
  obtain ⟨hBsTrue, rfl⟩ := decode_inr_of_kiKindQBufOK E.hLawOut hQBQ hDecQ
  let qBits := BitCodec.encode kq
  have hHdTrue : (unpackWords w c₀_q.data.mem (c₀_q.data.regs ptr) (c₀_q.data.regs len)).head? = some true := by rw [hBsTrue]; rfl
  have hUnpQTrue : unpackWords w c_q.data.mem (c_q.data.regs regAPtr) (c_q.data.regs regALen) = true :: qBits := hUnpQ.trans hBsTrue
  have hALQEq : c_q.data.regs regALen = qBits.length + 1 := by rw [hALQ, ← hRawLen, hBsTrue, List.length_cons]
  have hWFPosG : 1 ≤ wordsFor w (c_q.data.regs regALen) := by
    unfold wordsFor; simp only [show ¬ w = 0 by omega, ↓reduceIte]; exact Nat.div_pos (by omega) hw0
  have hGQ := ki_mkGInv_frame (P := fun rg => rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1] : List _))
    hGPre hFrQ (by simp [sysReg, Fin.ext_iff]) (by simp [sysReg, Fin.ext_iff]) (by simp [sysReg, Fin.ext_iff])
    ki_capReg_not_mem_qRegs (by rw [hmemQ]; exact hGPre.hMemFits) (by rw [htcQ]; exact hGPre.hTouched)
  obtain ⟨c_rt, hExRt, hGRt, hpcRt, hPhRt, _, hFrRt, hmemRt, _, htRt⟩ :=
    stagePhaseRouterCode_exec (spec := spec_out) (maxTime := maxTime) E.j E.G_geom hFitPh hFitCaller
      E.hProgRouter c_q hpcQ hGQ (by clear * - hAPHiQ hBankEnd12 hWFPosG; omega) hUnpQTrue
      (by unfold kiPhaseOwnBudget at hTPre; omega)
  simp only [↓reduceIte] at hpcRt
  have hFrRtQ : ∀ rg : KiReg r_A,
      rg ∉ ([regAPtr, regALen, regAOut, regRetIdx, regTmp1, sSavePh E.j, regHubCaller hrChain] : List _) →
      c_rt.data.regs rg = c_L.data.regs rg := fun rg hrg => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hrg
    exact (hFrRt rg hrg.2.2.2.2.2.1 hrg.2.2.2.2.2.2 hrg.2.2.2.2.1).trans (hFrQ rg (by simp [hrg]))
  have hAPRt := hFrRt regAPtr (by kikc_ne) (by kikc_ne) (by kikc_ne)
  have hALRt : c_rt.data.regs regALen = qBits.length + 1 := (hFrRt regALen (by kikc_ne) (by kikc_ne) (by kikc_ne)).trans hALQEq
  have hAORt := hFrRt regAOut (by kikc_ne) (by kikc_ne) (by kikc_ne)
  have hRIRt := hFrRt regRetIdx (by kikc_ne) (by kikc_ne) (by kikc_ne)
  have hCapsRt : ∀ cls : Fin 4, c_rt.data.regs (capReg cls) = caps cls := fun cls =>
    (hFrRtQ (capReg cls) (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by kikc_ne, by kikc_ne, by kikc_ne, by kikc_ne, by kikc_ne, capReg_ne_fR cls _, capReg_ne_fR cls _⟩)).trans (hCapsPre cls)
  have hKiCapsRt : ∀ k' : Fin 5, c_rt.data.regs (kiCapReg E.j k') = caps_ki k' := fun k' =>
    (hFrRtQ (kiCapReg E.j k') (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨by kikc_ne, by kikc_ne, by kikc_ne, by kikc_ne, by kikc_ne, by kikc_ne, by kikc_ne⟩)).trans (hKiPre k')
  obtain ⟨c_gd, hExGd, hGGd, hStepGd, hmemGd, _, htGd, hFrGd⟩ :=
    kiCap5GuardCode_exec (spec := spec_out) (maxTime := maxTime) E.j E.G_geom hFitN1 E.hProgCap5
      kq caps_ki c_rt hpcRt hGRt hKiCapsRt hFitKi hALRt
      (by rw [hAPRt]; clear * - hAPHiQ hBankEnd12 hWFPosG; omega)
      (by rw [hmemRt, hAPRt, hALRt, ← hALQEq]; exact hUnpQTrue) (by unfold kiPhaseOwnBudget at hTPre; omega)
  have hPGd : E.parentInv st c_gd := E.hParentPres hPPre
    (fun rg hS => (hFrGd rg (ki_savedAbove_ne_sys hS (by decide) (by decide))
        (ki_savedAbove_ne_sys hS (by decide) (by decide)) (fun k' => kiSavedAbove_succ_ne_kiCapReg E.j k' hS)).trans
      ((hFrRt rg (ki_savedAbove_ne_sSavePh hS) (ki_savedAbove_ne_hubCaller hS)
        (ki_savedAbove_ne_sys hS (by decide) (by decide))).trans (hFrQ rg (ki_savedAbove_not_mem_qRegs hS))))
    (fun _ _ => by rw [hmemGd, hmemRt, hmemQ])
  have hCapsGd : ∀ cls : Fin 4, c_gd.data.regs (capReg cls) = caps cls := fun cls =>
    (hFrGd (capReg cls) (by kikc_ne) (by kikc_ne) (fun _ => capReg_ne_fR cls _)).trans (hCapsRt cls)
  change CoupPureQB4 _ E.Rel_final caps _
    (kiFold PE.simMPrim E.stepGame E.K_final (match kiCapStep E.nMax caps_ki kq with
      | none => pure false
      | some caps' => (liftM (OracleSpec.query (spec := unifSpec + KIW) (.inr (.inr kq))) : MpKIComp ℓ Pt S _) >>= fun a =>
          kiFilterTree E.nMax false
            (let bits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (KIW).Range q')
             let tNext := c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length
             if Fits w bits.length ∧ Fits w (c₀_q.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
               ramExec (spec := KIW) w E.p₀ E.T_decl (c₀_next a) else pure none) caps' (fun o c' => E.K_tree (ramPhaseToPair o) c')) st)
  cases hCapSt : kiCapStep E.nMax caps_ki kq with
  | none =>
      rw [hCapSt] at hStepGd; dsimp only [KiSimOut] at hStepGd ⊢; rw [hExRt, hExGd, kiFold_pure]
      exact E.hAbort st caps c_gd hGGd hPGd hCapsGd hStepGd (by unfold kiPhaseOwnBudget at hTPre; omega)
  | some caps_ki' =>
      rw [hCapSt] at hStepGd; obtain ⟨hpcGd, hKiCapsGd⟩ := hStepGd
      obtain ⟨hQLenLe, hCap0Pos, hCap0Dec, hCapLe⟩ := kiCapStep_le_and_dec hCapSt
      have hFitCapsKi' : ∀ k' : Fin 5, Fits w (caps_ki' k') := fun k' => by
        have h1 := hFitKi k'; have h2 := hCapLe.1 k'; unfold Fits at h1 ⊢; omega
      have hQKiSplit : caps_ki 0 * kiGameQueryGlue w E.dfMax E.nMax =
          caps_ki' 0 * kiGameQueryGlue w E.dfMax E.nMax + kiGameQueryGlue w E.dfMax E.nMax := by
        rw [show caps_ki 0 = caps_ki' 0 + 1 by omega]; change (_ + 1) * _ = _; nat_ring
      have hCtrlGd : ∀ r : Fin rChain, r.val < 128 → r.val ≠ 16 + 12 * E.j.val + 5 → r.val ≠ 0 →
          c_gd.data.regs (fR r) = c_L.data.regs (fR r) := fun r hr h5 h0 =>
        (hFrGd (fR r) (by kikc_ne) (by kikc_ne) (fun k' => (kiCapReg_ne_ctrl E.j k' hr).symm)).trans
          ((hFrRt (fR r) (by kikc_ne) (by kikc_ne) (by kikc_ne)).trans (hFrQ (fR r) (ki_fR_not_mem_qRegs r)))
      have hLGd : E.localInv c_gd := E.hLocalPres hLPre
        (fun rg hB => (hFrGd rg (isSavedBelow_ne_sys hB (by decide)) (isSavedBelow_ne_sys hB (by decide))
            (fun k' => isSavedBelow_ne_kiCapReg E.j k' hB)).trans
          ((hFrRt rg (ki_savedBelow_ne_sSavePh hB) (ki_savedBelow_ne_hubCaller hB)
            (isSavedBelow_ne_sys hB (by decide))).trans (hFrQ rg (ki_savedBelow_not_mem_qRegs hB))))
        (fun _ _ => by rw [hmemGd, hmemRt, hmemQ])
        (hCtrlGd _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (hCtrlGd _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (hCtrlGd _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
        (hCtrlGd _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
      have hAPGd := (hFrGd regAPtr (by kikc_ne) (by kikc_ne) (fun _ => by kikc_ne)).trans hAPRt
      have hALGd : c_gd.data.regs regALen = qBits.length + 1 := (hFrGd regALen (by kikc_ne) (by kikc_ne) (fun _ => by kikc_ne)).trans hALRt
      have hAOGd := (hFrGd regAOut (by kikc_ne) (by kikc_ne) (fun _ => by kikc_ne)).trans hAORt
      have hRIGd := (hFrGd regRetIdx (by kikc_ne) (by kikc_ne) (fun _ => by kikc_ne)).trans hRIRt
      obtain ⟨c_up, hExBr, hGUp, hpcUp, hSOUp, hSRUp, hSLUp, hOPUp, hOLUp, hRawUnpUp, hUpUnpUp,
        hPUp, hLUp, hCapsUp, hBkUp, hPhUp, hEmbUp, hBankMemUp, htUp, hFrUp⟩ :=
        kiStage_rawBridge_step (spec_out := spec_out) (maxTime := maxTime) (parentInv := E.parentInv)
          E.j hr256 qBits E.G_geom E.hProgRawBr E.hParentPres E.hLocalPres hpcGd hGGd hPGd hLGd hCapsGd
          ((hCtrlGd _ (by dsimp [sBank]; omega) (by dsimp [sBank]; omega) (by dsimp [sBank]; omega)).trans hBkPre)
          ((hFrGd (sSavePh E.j) (by kikc_ne) (by kikc_ne) (fun k' => (kiCapReg_ne_ctrl E.j k' (by dsimp; omega)).symm)).trans hPhRt)
          hALGd (by rw [hmemGd, hmemRt, hAPGd, ← hALQEq]; exact hUnpQTrue)
          (by rw [hAPGd, ← hALQEq]; exact le_trans hAPHiQ hBankEnd12)
          (fun idx => (hFrGd _ (by kikc_ne) (by kikc_ne) (fun k' => (kiCapReg_ne_embStage E.j hr₀ k' idx).symm)).trans
            ((hFrRt _ (by kikc_ne) (by kikc_ne) (by kikc_ne)).trans (hRegsQ idx)))
          (fun u hu => by rw [hmemGd, hmemRt]; exact hMemBankQ u hu)
          (by have hF := E.hFitTotOut; unfold Fits at hF ⊢; dsimp only [qBits]; omega)
          (le_trans (wordsFor_mono w hQLenLe) E.hSlotOut)
          (by rw [hQKiSplit] at hTPre; unfold kiGameQueryGlue at hTPre; dsimp only [qBits] at hQLenLe ⊢; omega)
      let bRem := kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - c₀_q.time) cRem' wRem' +
        caps_ki' 0 * kiGameQueryGlue w E.dfMax E.nMax + (24 * E.nMax + 21 * w + 2 * E.dfMax + 60) + E.postReserve
      let pCtx : KiKindPhasePausedCtx r₀ := ⟨c₀_q, ptr, len, outR, outLen, k, cRem', wRem', caps_ki'⟩
      let contF : (keyIndSpec S).Range kq → MpKIComp ℓ Pt S Bool := fun a => kiFilterTree E.nMax false
        (let bits := BitCodec.encode (⟨.inr kq, a⟩ : Σ q', (KIW).Range q')
         let tNext := c₀_q.time + 1 + wordsFor w (c₀_q.data.regs len) + (packBits w bits).length
         if Fits w bits.length ∧ Fits w (c₀_q.data.regs outR + (packBits w bits).length) ∧ tNext ≤ E.T_decl then
           ramExec (spec := KIW) w E.p₀ E.T_decl (c₀_next a) else pure none) caps_ki' (fun o c' => E.K_tree (ramPhaseToPair o) c')
      have hPausedUp : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
          E.nMax w slotWords E.subNumCallers E.dfMax E.phIdx E.T_act E.T_decl E.Q₀ E.Sp₀ E.c_act E.w_act E.qKi₀
          E.j E.hr₀ E.p₀ E.post₀ E.postReserve E.localInv E.K_tree kq contF bRem pCtx c_up :=
        ⟨hk, by rw [List.getElem?_eq_getElem hk, hSiteQ], hp₀Q, hFitsQ, hPreTQ,
          hCLe', hWLe', by dsimp only [pCtx]; omega, hQLenLe, hDecQ, hIcoInQ,
          fun ans => by
            have hS := (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
              (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) kq ans.1).2 ans.2
            obtain ⟨hFB, _, hTA, hIco, hFN_fits, hMemAns, hHAns⟩ := hAnsQ ans.1 hS
            have hCntA := hCt (.next (c₀_next ans.1)) hMemAns; simp only [hp₀Q, hHdTrue] at hCntA
            have hWA := hWd (.next (c₀_next ans.1)) hMemAns; simp only [hp₀Q, hHdTrue] at hWA
            exact ⟨hTA, hFB, hIco, ⟨f, hFN_fits, ki_ramRunHaltsAt_mono (fun _ _ h => h.2) hHAns,
              hCN.2 (.next (c₀_next ans.1)) hMemAns, hCntA, hWA⟩,
              congrArg (fun t => kiFilterTree E.nMax false t caps_ki' (fun o c' => E.K_tree (ramPhaseToPair o) c')) (hCondShort ans.1 hS)⟩,
          hBkUp, hPhUp, hSLUp, by rw [hSOUp, hAOGd, hAOQ], by rw [hSRUp, hRIGd, hRIQ],
          fun k' => (hFrUp (kiCapReg E.j k') (ki_fR_not_mem_upRegs E.j _
            (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)) (reg_ne_of_val (by kikc_val)))).trans (hKiCapsGd k'),
          hFitCapsKi', hRawUnpUp, hEmbUp, hBankMemUp, hLUp, rfl⟩
      dsimp only [KiSimOut]; rw [hExRt, hExGd, hExBr]
      change CoupPureQB4 _ E.Rel_final caps _ (E.stepGame kq contF st fun ans st' => kiFold PE.simMPrim E.stepGame E.K_final (contF ans.1) st')
      refine E.hStepGame kq contF st caps bRem pCtx c_up _ hQLenLe hGUp hPUp hPausedUp hCapsUp hpcUp hOPUp hOLUp hUpUnpUp
        (by rw [hQKiSplit] at hTPre; dsimp only [bRem]; unfold kiGameQueryGlue at hTPre ⊢; dsimp only [qBits] at hQLenLe htUp ⊢; omega)
        fun ans ansBits st' caps' cRet hPairEnc hAnsBitsLe hGRet hPRet hCapsRet hpcRet
          hALRet hUnpRet _ hAnsLoc hSavedBRet hSavedMBRet hTimeRet => ?_
      have hS := (shortAnsAt_sum_inr_iff (W₁ := MPrimGA ℓ Pt) (W₂ := keyIndSpec S)
        (mprimAnsBudget ℓ) (fun _ : KeyIndQuery S => E.nMax) kq ans.1).2 ans.2
      obtain ⟨c_d, _, _, _, hExRet, _, _, _, _, _, _, _, _, _, hGD, hPD, hLD, hCapsD, hKiD,
        hBkD, hpcD, hOLD, hRID, hEmbD, hMemBankD, hTimeD, hContEq⟩ :=
        kiKind_ret_to_disp E hPairEnc hAnsBitsLe hGRet hPRet
          (kiKindPhasePaused_ext E.hSlotOut E.hLocalPres hPausedUp hSavedBRet hSavedMBRet)
          hCapsRet hpcRet hALRet hUnpRet hAnsLoc hTimeRet
      obtain ⟨_, _, _, _, _, hMemAns, _⟩ := hAnsQ ans.1 hS
      have hCntA := hCt (.next (c₀_next ans.1)) hMemAns; simp only [hp₀Q, hHdTrue] at hCntA
      have hWA := hWd (.next (c₀_next ans.1)) hMemAns; simp only [hp₀Q, hHdTrue] at hWA
      dsimp only [KiSimOut]; rw [hExRet, hContEq]
      exact hCont ⟨ans.1, hS⟩ (cRem', wRem', caps_ki', st') caps' c_d hpcD hGD.hZero hOLD hRID hEmbD hMemBankD (by omega)
        (fun c_L' htL' _ htcL' hmemL' hFrL' => by
          obtain ⟨hGL', hPL', hLL', hCapsL', hBkL'⟩ := kiStagePhase_disp_pres (parentInv := E.parentInv) E.j hr256 outLen
            E.hParentPres E.hLocalPres hGD hPD hLD hCapsD hBkD htcL' hmemL' hFrL'
          exact ⟨hCN.2 (.next _) hMemAns, hCntA, hWA, hCLe', hWLe', by dsimp only; omega, hFitCapsKi', hGL', hPL', hLL', hCapsL',
            fun k' => (hFrL' (kiCapReg E.j k') (kiCapReg_ne_sys E.j k' 16 (by decide))
              (kiCapReg_ne_embStage E.j hr₀ k' outLen)).trans (hKiD k'),
            hBkL', by dsimp only [pCtx, c₀_next] at hTimeD ⊢; clear * - hTimeD htL'; omega⟩)

/-- Resumable Stage-2 `R_kind` phase engine (`kiKindPhase_exec_from`). -/
private theorem kiKindPhase_exec_from (E : KPE)
    {fuel cRem wRem : ℕ} {caps_ki₀ : KiCaps} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ}
    {c₀ : RAMCfg r₀} {c_start : KiCfg r_A} (hFits₀ : RAMDataFits w c₀.data)
    (hHalts : ramRunHaltsAt KIW w E.p₀ E.T_act E.Q₀ E.Sp₀ (KIAns E.nMax) (fun s => ∀ x ∈ s, x < bankSz w) E.post₀ fuel c₀)
    (hCanon : ramCanonQueriesWhere KIW w (kiKindQBufOK S) E.p₀ E.T_act (KIAns E.nMax) fuel c₀)
    (hCnt : ramMPrimCountAt KIW w E.p₀ E.T_act (KIAns E.nMax) fuel cRem c₀)
    (hWords : ramMPrimWordsAt KIW w E.p₀ E.T_act (KIAns E.nMax) fuel wRem c₀)
    (hCLe : cRem ≤ E.c_act) (hWLe : wRem ≤ E.w_act) (hQKiLe : caps_ki₀ 0 ≤ E.qKi₀)
    (hFitCapsKi : ∀ k : Fin 5, Fits w (caps_ki₀ k))
    (hGStart : GlobalStateInv w c_start) (hPStart : E.parentInv st₀ c_start) (hLStart : E.localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hKiCapsStart : ∀ k : Fin 5, c_start.data.regs (kiCapReg E.j k) = caps_ki₀ k)
    (hBankStart : c_start.data.regs (sBank E.j) = stageBank w E.j)
    (hpcStart : c_start.pc = E.unitPC + callOff2 E.p₀ c₀.pc)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = c₀.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w E.j + u) = c₀.data.mem u)
    (hTimeStart : c_start.time +
      kiPhaseOwnBudget w E.subNumCallers E.dfMax (E.T_act - c₀.time) cRem wRem +
      caps_ki₀ 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps₀
      (KiSimOut spec_out ansOut w E.p maxTime c_start)
      (kiFold PE.simMPrim E.stepGame E.K_final
        (kiFilterTree E.nMax false (ramExec (spec := KIW) w E.p₀ E.T_decl c₀)
          caps_ki₀ (fun o c' => E.K_tree (ramPhaseToPair o) c')) st₀) := by
  have hw1 : 1 ≤ w := by have := E.G_geom.hw_lo; omega
  have hw0 : 0 < w := by omega
  have hj8 := E.j.isLt; have hr₀ := E.hr₀; have hr256 : r₀ ≤ 256 := by omega
  have hPow := E.G_geom.pow_eq; have hBankEnd12 := kiKind_bankEnd12 (w := w) E.j
  let emb := embStage E.j hr256; have hBSzPos : 0 < bankSz w := Nat.two_pow_pos (w - 4)
  refine relocCallUnit2_exec_gen (spec_src := KIW) (spec_out := spec_out)
    (ansSrc := KIAns E.nMax) (ansOut := ansOut) (clsP := clsP) (st := (cRem, wRem, caps_ki₀, st₀))
    emb (embStage_injective E.j hr256) (sBank E.j) (stageBank w E.j) (bankSz w)
    E.unitPC E.routerPC E.exitPC E.faultPC E.p₀ (kiKindPhaseInv E) (kiKindPhaseRHS E) E.Rel_final
    hw1 (by omega) (by unfold Fits; omega) (by unfold Fits; omega) E.hSitesLt E.hProgUnit
    (fun h => h.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2; unfold kiPhaseOwnBudget at this; omega)
    ?_ ?_ ?_ ?_ hFits₀ (ki_ramRunHaltsAt_out_fits hw0 hFits₀ hHalts) hpcStart hGStart.hZero
    hRegsStart hMemStart
    ⟨hCanon, hCnt, hWords, hCLe, hWLe, hQKiLe, hFitCapsKi, hGStart, hPStart, hLStart,
      hCapsStart, hKiCapsStart, hBankStart, hTimeStart⟩
  · -- 1. `detStep`
    intro f c₀_d c₀' st_d caps c_L c_L' _ hF' hSW hMemS hcTLt hts _ hInv htL' _ hTcL' hFrR hMemO hMem'
    obtain ⟨hCN, hCt, hWd, hC1, hW1, hQ1, hFK1, hG1, hP1, hL1, hCaps1, hKi1, hBk1, hT1⟩ := hInv
    have hEx₀ : ramExec (spec := KIW) w E.p₀ E.T_decl c₀_d = ramExec (spec := KIW) w E.p₀ E.T_decl c₀' := by
      rw [ramExec_step w E.p₀ E.T_decl c₀_d (lt_of_lt_of_le hcTLt E.hTLe), ramStepWithin_pure_mono_ki E.hTLe hSW (by simp), pure_bind]
    have hCtWd : ramMPrimCountAt KIW w E.p₀ E.T_act (KIAns E.nMax) f st_d.1 c₀' ∧
        ramMPrimWordsAt KIW w E.p₀ E.T_act (KIAns E.nMax) f st_d.2.1 c₀' := by
      have h1 := hCt (.next c₀') hMemS; have h2 := hWd (.next c₀') hMemS
      rcases hp : E.p₀[c₀_d.pc]? with _ | ins
      · exact ⟨by simpa [hp] using h1, by simpa [hp] using h2⟩
      · cases ins with
        | query ptr len outR outLen => exact absurd hp (ramStepWithin_pure_next_not_query hSW ptr len outR outLen)
        | _ => exact ⟨by simpa [hp] using h1, by simpa [hp] using h2⟩
    obtain ⟨hG2, hP2, hL2, hCaps2, hBk2⟩ := kiStage_stepInv (parentInv := E.parentInv) E.j hr256
      E.hParentPres E.hLocalPres hF' hG1 hP1 hL1 hCaps1 hBk1
      (fun a ha => by rcases Finset.mem_union.1 (hTcL' ha) with ha0 | haI; exact hG1.hTouched a ha0; simp only [Finset.mem_Ico] at haI; omega)
      hFrR hMemO hMem'
    exact ⟨by dsimp [kiKindPhaseRHS]; rw [hEx₀], hCN.2 (.next c₀') hMemS, hCtWd.1, hCtWd.2, hC1, hW1, hQ1, hFK1,
      hG2, hP2, hL2, hCaps2,
      fun k => (hFrR (kiCapReg E.j k) (kiCapReg_ne_sys E.j k 16 (by decide)) (fun idx => kiCapReg_ne_embStage E.j hr₀ k idx)).trans (hKi1 k),
      hBk2, by unfold kiPhaseOwnBudget at hT1 ⊢; omega⟩
  · -- 2. `randStep`
    intro f c₀_r st_r caps c_L d s c₀_next c_L_next _ hp₀ hPre0 hSW hTQv hFitsv hMemSv hBrL hInv
    obtain ⟨hCN, hCt, hWd, hC1, hW1, hQ1, hFK1, hG1, hP1, hL1, hCaps1, hKi1, hBk1, hT1⟩ := hInv
    have hSW_decl : ramStepWithin (spec := KIW) w RAMMacros.none E.T_decl E.p₀ c₀_r =
        (liftM (OracleSpec.query (spec := unifSpec + KIW) (.inl (c₀_r.data.regs s))) >>= fun v => pure (RAMStep.next (c₀_next v))) := by
      have hSW' := hSW; unfold ramStepWithin MainSecurity.ramStep at hSW' ⊢
      simp only [hp₀, MainSecurity.ramInstrPreCost, hPre0, show c₀_r.time + 1 ≤ E.T_decl by have := E.hTLe; omega,
        ↓reduceIte, bind_assoc, pure_bind] at hSW' ⊢
      rw [← hSW']; exact bind_congr fun v => by by_cases hv : Fits w v.val <;> simp only [hv, ↓reduceIte, hPre0, show c₀_r.time + 1 ≤ E.T_decl by have := E.hTLe; omega]
    have hEx₀ : ramExec (spec := KIW) w E.p₀ E.T_decl c₀_r =
        ((liftM (OracleSpec.query (spec := unifSpec + KIW) (.inl (c₀_r.data.regs s))) : MpKIComp ℓ Pt S _) >>=
          fun v => ramExec (spec := KIW) w E.p₀ E.T_decl (c₀_next v)) := by
      rw [ramExec_step w E.p₀ E.T_decl c₀_r (by have := E.hTLe; omega), hSW_decl, bind_assoc]; simp only [pure_bind]
    refine ⟨by dsimp [kiKindPhaseRHS]; rw [hEx₀]; rfl, fun v => ?_⟩
    obtain ⟨htLv, _, hTcLv, hMemv, hFrv, hMemBankv⟩ := hBrL v
    obtain ⟨hG2, hP2, hL2, hCaps2, hBk2⟩ := kiStage_stepInv (parentInv := E.parentInv) E.j hr256
      E.hParentPres E.hLocalPres (hFitsv v) hG1 hP1 hL1 hCaps1 hBk1
      (by rw [hTcLv]; exact hG1.hTouched) (fun rg _ hNE => hFrv rg hNE) (fun _ _ => by rw [hMemv]) hMemBankv
    exact ⟨hCN.2 (.next (c₀_next v)) (hMemSv v), by simpa [hp₀] using hCt (.next (c₀_next v)) (hMemSv v),
      by simpa [hp₀] using hWd (.next (c₀_next v)) (hMemSv v), hC1, hW1, hQ1, hFK1, hG2, hP2, hL2, hCaps2,
      fun k => (hFrv (kiCapReg E.j k) (fun idx => kiCapReg_ne_embStage E.j hr₀ k idx)).trans (hKi1 k),
      hBk2, by have := (hTQv v).1; unfold kiPhaseOwnBudget at hT1 ⊢; omega⟩
  · -- 3. `querySite`
    intro f c₀_q ⟨cRem', wRem', caps_ki, st⟩ caps c_L c_q ptr len outR outLen k q_src rem c₀_next hFitsQ hInv hk hSiteQ hp₀Q
      _ hPreTQ hFitInQ hIcoInQ hDecQ hAnsQ _ hpcQ _ hALQ _ hAPHiQ hUnpQ hAOQ hRIQ hRegsQ hMemBankQ
      htQ _ htcQ hmemQ hFrQ hCont
    let Q : KiQSite E f c₀_q cRem' wRem' caps_ki st caps c_L c_q ptr len outR outLen k q_src rem :=
      ⟨hInv, hp₀Q, hPreTQ, hFitInQ, hDecQ, hAnsQ, hpcQ, hALQ, hAPHiQ, hUnpQ, hAOQ, hRIQ, hRegsQ, hMemBankQ, htQ, htcQ, hmemQ, hFrQ, hCont⟩
    rcases q_src with mpq | kq
    · exact kiKindPhase_mprim_arm E Q
    · exact kiKindPhase_keyInd_arm E Q hFitsQ hk hSiteQ hIcoInQ
  · -- 4. `haltSite`
    intro f c₀_h ⟨_, _, caps_ki, st⟩ caps c_L c_ex ptr len outBits c₀' hFitsH hInv _ hSW _ hcT' _ hcData ⟨hFitOut, hPostEnd⟩
      hpcEx _ hALEx hAPLoEx hAPHiEx hUnpEx hRegsEx hMemBankEx htEx _ htcEx hmemEx hFrEx
    obtain ⟨_, _, _, _, _, hQKiLe', hFitKi, hGPre, hPPre, hLPre, hCapsPre, hKiPre, hBkPre, hTPre⟩ := hInv
    have hSimH : ramExec (spec := KIW) w E.p₀ E.T_decl c₀_h = pure (some (outBits, c₀')) := by
      rw [ramExec_step w E.p₀ E.T_decl c₀_h (by have := E.hTLe; omega), ramStepWithin_pure_mono_ki E.hTLe hSW (by simp)]; simp
    dsimp only [kiKindPhaseRHS]; rw [hSimH, kiFilterTree_pure]
    obtain ⟨hGEx, hPEx, hLEx, hCapsEx, hBkEx⟩ := kiStage_haltInv (parentInv := E.parentInv) E.j
      E.hParentPres E.hLocalPres hGPre hPPre hLPre hCapsPre hBkPre htcEx hmemEx hFrEx
    exact E.hExit outBits ⟨c₀'.data, c₀'.touched⟩ caps_ki st caps c_ex (hcData ▸ hFitsH) hPostEnd hGEx hPEx hLEx hCapsEx
      (fun k' => (hFrEx (kiCapReg E.j k') (ki_not_mem_sys_fR _ (by simp [regAPtr, regALen, sysReg, Fin.ext_iff]; omega))).trans (hKiPre k'))
      hFitKi hQKiLe' hBkEx hpcEx ⟨hALEx, hFitOut⟩ hAPLoEx (by rw [← hALEx]; exact hAPHiEx)
      (by rw [← hALEx]; exact hUnpEx) hRegsEx hMemBankEx (by dsimp only at hTPre; unfold kiPhaseOwnBudget at hTPre; omega)

/-- Start-of-phase Stage-2 `R_kind` runner, downgrading `2 ^ 20` answer budget to `E.nMax`. -/
theorem kiKindPhase_exec (E : KPE) (hnMax20 : E.nMax ≤ 2 ^ 20)
    {snap : RAMSnapshot r₀} {bs : List Bool} {caps_ki₀ : KiCaps} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ}
    {c_start : KiCfg r_A} (hSnapFits : RAMDataFits w snap.data)
    (hHalts : RAMPhaseHaltsStepAt KIW w E.p₀ E.T_act E.Q₀ E.Sp₀ KI20 (fun s => ∀ x ∈ s, x < bankSz w) E.post₀ snap bs)
    (hCanon : RAMPhaseCanonQueriesWhere KIW w (kiKindQBufOK S) E.p₀ E.T_act KI20 snap bs)
    (hCnt : RAMPhaseMPrimCountAt KIW w E.p₀ E.T_act E.c_act KI20 snap bs)
    (hWords : RAMPhaseMPrimWordsAt KIW w E.p₀ E.T_act E.w_act KI20 snap bs)
    (hQKiLe : caps_ki₀ 0 ≤ E.qKi₀) (hFitCapsKi : ∀ k : Fin 5, Fits w (caps_ki₀ k))
    (hGStart : GlobalStateInv w c_start) (hPStart : E.parentInv st₀ c_start) (hLStart : E.localInv c_start)
    (hCapsStart : ∀ cls : Fin 4, c_start.data.regs (capReg cls) = caps₀ cls)
    (hKiCapsStart : ∀ k : Fin 5, c_start.data.regs (kiCapReg E.j k) = caps_ki₀ k)
    (hBankStart : c_start.data.regs (sBank E.j) = stageBank w E.j) (hpcStart : c_start.pc = E.unitPC)
    (hRegsStart : ∀ i : Fin r₀, c_start.data.regs (fR (embStage E.j (by have := E.hr₀; omega) i)) = snap.data.regs i)
    (hMemStart : ∀ u < bankSz w, c_start.data.mem (stageBank w E.j + u) =
      (writeWords snap.data.mem 0 (bs.length :: packBits w bs)) u)
    (hTimeStart : c_start.time + kiPhaseOwnBudget w E.subNumCallers E.dfMax E.T_act E.c_act E.w_act +
      caps_ki₀ 0 * kiGameQueryGlue w E.dfMax E.nMax + E.postReserve + E.parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps₀
      (KiSimOut spec_out ansOut w E.p maxTime c_start)
      (kiFold PE.simMPrim E.stepGame E.K_final
        (kiFilterTree E.nMax false (evalRAMPhase (spec := KIW) w RAMMacros.none E.p₀ E.T_decl snap bs)
          caps_ki₀ E.K_tree) st₀) := by
  have hAnsLe : ∀ q : (KIW).Domain, KIAns E.nMax q ≤ KI20 q := fun | .inl _ => le_rfl | .inr _ => hnMax20
  obtain ⟨c₀, hLoad, hH₀⟩ := hHalts
  have hc₀Props : c₀.pc = 0 ∧ c₀.time = 0 ∧ c₀.data.regs = snap.data.regs ∧
      c₀.data.mem = writeWords snap.data.mem 0 (bs.length :: packBits w bs) := by
    unfold ramLoad at hLoad; dsimp only at hLoad; split_ifs at hLoad
    injection hLoad with hEq; subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩
  have hEvalEq : evalRAMPhase (spec := KIW) w RAMMacros.none E.p₀ E.T_decl snap bs =
      (ramExec (spec := KIW) w E.p₀ E.T_decl c₀ >>= fun o => pure (ramPhaseToPair o)) := by
    unfold evalRAMPhase; rw [ramRunPhase_eq_ramExec, hLoad]; dsimp only
    exact bind_congr fun o => by cases o <;> rfl
  rw [hEvalEq, kiFilterTree_bind]
  have hKeq : (fun o c' => kiFilterTree E.nMax false (pure (ramPhaseToPair o)) c' E.K_tree) =
      (fun o c' => E.K_tree (ramPhaseToPair o) c') := by funext o c'; exact kiFilterTree_pure ..
  rw [hKeq]
  exact kiKindPhase_exec_from E (ramDataFits_ramLoad hSnapFits hLoad)
    (ramRunHaltsAt_mono_ans_ki hAnsLe hH₀) (ramCanonQueriesWhere_mono_ans_ki hAnsLe (hCanon c₀ hLoad))
    (ramMPrimCountAt_mono_ans_ki hAnsLe (hCnt c₀ hLoad)) (ramMPrimWordsAt_mono_ans_ki hAnsLe (hWords c₀ hLoad))
    le_rfl le_rfl hQKiLe hFitCapsKi hGStart hPStart hLStart hCapsStart hKiCapsStart hBankStart
    (by rw [hc₀Props.1, callOff2_zero, Nat.add_zero]; exact hpcStart)
    (fun i => by rw [hc₀Props.2.2.1]; exact hRegsStart i)
    (fun u hu => by rw [hc₀Props.2.2.2]; exact hMemStart u hu) (by rw [hc₀Props.2.1, Nat.sub_zero]; exact hTimeStart)

/-- Cross-program Stage-2 phase resume (`kiKindPhase_resume`). -/
theorem kiKindPhase_resume (E : KPE)
    {kq : KeyIndQuery S} {cont : (keyIndSpec S).Range kq → MpKIComp ℓ Pt S Bool}
    {bRem : ℕ} {pCtx : KiKindPhasePausedCtx r₀}
    {ans : { a : (keyIndSpec S).Range kq // ShortAnsAt (keyIndSpec S) (fun _ => E.nMax) kq a }}
    {ansBits : List Bool} {st₀ : σ_ext} {caps₀ : Fin 4 → ℕ} {cRet : KiCfg r_A}
    (hPairEnc : BitCodec.encode (⟨kq, ans.1⟩ : Σ q', (keyIndSpec S).Range q') = BitCodec.encode kq ++ ansBits)
    (hAnsBitsLe : ansBits.length ≤ E.nMax) (hGRet : GlobalStateInv w cRet) (hPRet : E.parentInv st₀ cRet)
    (hPaused : kiKindPhasePaused (ℓ := ℓ) (Pt := Pt) (S := S)
      E.nMax w slotWords E.subNumCallers E.dfMax E.phIdx E.T_act E.T_decl E.Q₀ E.Sp₀ E.c_act E.w_act E.qKi₀
      E.j E.hr₀ E.p₀ E.post₀ E.postReserve E.localInv E.K_tree kq cont bRem pCtx cRet)
    (hCapsRet : ∀ cls : Fin 4, cRet.data.regs (capReg cls) = caps₀ cls)
    (hpcRet : cRet.pc = E.rawBridgePC + 58) (hALRet : cRet.data.regs regALen = ansBits.length)
    (hUnpRet : unpackWords w cRet.data.mem (cRet.data.regs regAPtr) ansBits.length = ansBits)
    (hAnsLoc : cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 12 * bankSz w ∨
      (slotBase w slotWords (4 + 3 * (E.j.val + 1)) ≤ cRet.data.regs regAPtr ∧
        cRet.data.regs regAPtr + wordsFor w ansBits.length ≤ 15 * bankSz w))
    (hTimeRet : cRet.time + bRem + E.parentReserve st₀ ≤ maxTime) :
    CoupPureQB4 (fun cls => liftPred (clsP cls)) E.Rel_final caps₀
      (KiSimOut spec_out ansOut w E.p maxTime cRet)
      (kiFold PE.simMPrim E.stepGame E.K_final (cont ans.1) st₀) := by
  have hr₀ := E.hr₀; have hr256 : r₀ ≤ 256 := by omega
  obtain ⟨c_d, hk, _, hSite, hExRet, hFitsN, hHN, hCN, hCntN, hWN, hCLe, hWLe, hQLe, hFitKi,
    hGD, hPD, hLD, hCapsD, hKiD, hBkD, hpcD, hOLD, hRID, hEmbD, hMemBankD, hTimeD, hContEq⟩ :=
    kiKind_ret_to_disp E hPairEnc hAnsBitsLe hGRet hPRet hPaused hCapsRet hpcRet hALRet hUnpRet hAnsLoc hTimeRet
  obtain ⟨c_L', hExDisp, hpcDisp, hmemDisp, _, htcDisp, htDisp, hOLSet, hFrDisp⟩ :=
    relocCallDisp2_exec (spec := spec_out) (maxTime := maxTime) (embStage E.j hr256) (sBank E.j) (stageBank w E.j) (bankSz w)
      E.unitPC E.routerPC E.exitPC E.faultPC E.p₀ E.hProgUnit hk hSite (by unfold Fits; exact E.hSitesLt) c_d hpcD hRID (by omega)
  obtain ⟨hG', hP', hL', hCaps', hBk'⟩ := kiStagePhase_disp_pres (parentInv := E.parentInv) E.j hr256 pCtx.outLen
    E.hParentPres E.hLocalPres hGD hPD hLD hCapsD hBkD htcDisp hmemDisp hFrDisp
  dsimp only [KiSimOut]; rw [hExRet, hExDisp, hContEq]
  exact kiKindPhase_exec_from E hFitsN hHN hCN hCntN hWN hCLe hWLe hQLe hFitKi hG' hP' hL' hCaps'
    (fun k' => (hFrDisp (kiCapReg E.j k') (kiCapReg_ne_sys E.j k' 16 (by decide))
      (kiCapReg_ne_embStage E.j hr₀ k' pCtx.outLen)).trans (hKiD k'))
    hBk' hpcDisp
    (fun i => by
      by_cases hi : i = pCtx.outLen
      · subst hi; rw [hOLSet, hOLD]; simp [ramQueryNextCfg]
      · rw [hFrDisp (fR (embStage E.j hr256 i)) (sysReg_ne_fR 16 (by decide) _).symm
            ((fR_injective.comp (embStage_injective E.j hr256)).ne hi), hEmbD i]
        simp [ramQueryNextCfg, Function.update_of_ne hi])
    (fun u hu => by rw [hmemDisp]; exact hMemBankD u hu) (by clear * - hTimeD htDisp; omega)

end WithEnv

end KindPhaseExec

end Computational.Proofs.WordRAM.Form1.FlatLink.FlatCliModelInstKindCore
